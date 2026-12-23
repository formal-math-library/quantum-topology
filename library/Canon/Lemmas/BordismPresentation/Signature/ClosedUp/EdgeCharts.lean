/-
Charts of closed-up manifolds along the edges of a cylinder.
-/
import Canon.Lemmas.Bordism.BoundarylessEnds
import Canon.Lemmas.Bordism.ExtendedThreeManifold
import Canon.Lemmas.Bordism.GluingFields
import Canon.Lemmas.Bordism.GluingMaps
import Canon.Lemmas.BordismPresentation.Signature.ClosedUp.Charts
import Canon.Lemmas.BordismPresentation.Signature.ClosedUp.JoinedSmooth
import Canon.Lemmas.BordismPresentation.Signature.ClosedUp.Rim
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# Charts along the edges of a cylinder

A cylinder over the bounding surface `F` of an end lies in a closed-up 3-manifold with three
kinds of edges: its two ends, along which it meets the fillings, and its side, along which it
meets the bordism.  Near an end the chart across the closed-up surface, and near the side the
chart across the side, meet the cylinder exactly in their half towards it.  The same is true of
`F` in the closed-up surface, near its boundary.

## Main definitions

* `BordismPresentation.Signature.IsEndChart`, `IsSideChart`, `IsEdgeBicollar`.

## Main results

* `BordismB.CSig.IsClosedUpBordism.exists_isEndChart_source`, `exists_isEndChart_target`,
  `exists_isSideChart_out`,
  `exists_isSideChart_in`.
* `BordismB.CSig.Hom.exists_isEdgeBicollar_out`, `exists_isEdgeBicollar_in`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter
open Manifold (halfLineMk halfLineCoord halfLineCoord_mk_of_nonneg halfLineMk_coord
  isLocalDiffeomorphAt_congr_of_eventuallyEq)

noncomputable section

namespace BordismPresentation.Signature

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {C : Type} [TopologicalSpace C] [ChartedSpace H C]
  {E₁ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {S : Type} [TopologicalSpace S] [ChartedSpace H₁ S]

/-- An open set containing the height `0` contains all small heights. -/
theorem exists_slab_subset [CompactSpace S] {W : Set (ℝ × S)} (hW : IsOpen W)
    (h : ∀ z, ((0 : ℝ), z) ∈ W) : ∃ δ : ℝ, 0 < δ ∧ ∀ p : ℝ × S, |p.1| < δ → p ∈ W := by
  obtain ⟨u, v, hu, -, h0, hv, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ)))
    (isCompact_univ (X := S)) hW (fun p hp => by
      have h' := h p.2
      rwa [← (Prod.ext hp.1 rfl : p = ((0 : ℝ), p.2))] at h')
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hu 0 (h0 rfl)
  exact ⟨δ, hδ, fun p hp => huv ⟨hball (by simpa using hp), hv (mem_univ _)⟩⟩

/-- A local diffeomorphism at the height `0` is one at all small heights. -/
theorem exists_slab [CompactSpace S] {σ : ℝ × S → C}
    (hσ : ∀ z, IsLocalDiffeomorphAt (𝓘(ℝ).prod I₁) I ∞ σ (0, z)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : ℝ × S, |p.1| < δ → IsLocalDiffeomorphAt (𝓘(ℝ).prod I₁) I ∞ σ p :=
  exists_slab_subset (isOpen_iff_mem_nhds.2 fun _ ⟨Φ, hp, he⟩ =>
    mem_of_superset (Φ.open_source.mem_nhds hp) fun _ hp' => ⟨Φ, hp', he⟩) hσ

variable {T SX F : Type}

variable (I₁ I) in
/-- A chart `σ` across a face `S` at an end of a piece `ι`, of half width `δ`: on the side `s ≤ 0`
it is the collar `fill`, on the other side it is the collar `ce` of the end of the piece over the
part `κ` of the face, and the collar `bord` over the part `ib`; it meets the piece only there. -/
structure IsEndChart (δ : ℝ) (σ : ℝ × S → C) (ι : F → C) (ce : EuclideanHalfSpace 1 × T → F)
    (κ : T → S) (fill : EuclideanHalfSpace 1 × S → C) (ib : SX → S)
    (bord : EuclideanHalfSpace 1 × SX → C) : Prop where
  pos : 0 < δ
  isLocalDiffeomorphAt : ∀ p : ℝ × S, |p.1| < δ →
    IsLocalDiffeomorphAt (𝓘(ℝ).prod I₁) I ∞ σ p
  fill_eq : ∀ s z, s ≤ 0 → σ (s, z) = fill (halfLineMk (-s), z)
  piece_eq : ∀ s q, 0 ≤ s → s < δ → σ (s, κ q) = ι (ce (halfLineMk s, q))
  bord_eq : ∀ s b, 0 ≤ s → s < δ → σ (s, ib b) = bord (halfLineMk s, b)
  mem : ∀ p : ℝ × S, |p.1| < δ → σ p ∈ range ι → 0 ≤ p.1 ∧ p.2 ∈ range κ

/-- An end chart with a smaller width. -/
theorem IsEndChart.mono {δ δ' : ℝ} {σ : ℝ × S → C} {ι : F → C}
    {ce : EuclideanHalfSpace 1 × T → F} {κ : T → S} {fill : EuclideanHalfSpace 1 × S → C}
    {ib : SX → S} {bord : EuclideanHalfSpace 1 × SX → C}
    (h : IsEndChart I I₁ δ σ ι ce κ fill ib bord) (h0 : 0 < δ') (hle : δ' ≤ δ) :
    IsEndChart I I₁ δ' σ ι ce κ fill ib bord :=
  ⟨h0, fun p hp => h.isLocalDiffeomorphAt p (hp.trans_le hle), h.fill_eq,
    fun s q hs hs' => h.piece_eq s q hs (hs'.trans_le hle),
    fun s b hs hs' => h.bord_eq s b hs (hs'.trans_le hle),
    fun p hp => h.mem p (hp.trans_le hle)⟩

/-- **An end chart from a chart at height `0`**, injective there and meeting the piece at its end
only. -/
theorem exists_isEndChart [CompactSpace S] [T2Space C] [TopologicalSpace F] [CompactSpace F]
    [TopologicalSpace T] {σ : ℝ × S → C} {ι : F → C} {ce : EuclideanHalfSpace 1 × T → F}
    {κ : T → S} {fill : EuclideanHalfSpace 1 × S → C} {ib : SX → S}
    {bord : EuclideanHalfSpace 1 × SX → C} {ε : ℝ} (hε : 0 < ε)
    (hσ : ∀ z, IsLocalDiffeomorphAt (𝓘(ℝ).prod I₁) I ∞ σ (0, z))
    (hfill : ∀ s z, s ≤ 0 → σ (s, z) = fill (halfLineMk (-s), z))
    (hpiece : ∀ s q, 0 ≤ s → s < ε → σ (s, κ q) = ι (ce (halfLineMk s, q)))
    (hbord : ∀ s b, 0 ≤ s → s < ε → σ (s, ib b) = bord (halfLineMk s, b))
    (hce : IsOpenMap ce) (hι : Continuous ι)
    (hinj : Injective fun z => fill (halfLineMk 0, z))
    (hmeet : ∀ z q, fill (halfLineMk 0, z) = ι q → ∃ a, q = ce (halfLineMk 0, a)) :
    ∃ δ, IsEndChart I I₁ δ σ ι ce κ fill ib bord := by
  obtain ⟨δ₁, hδ₁, hd⟩ := exists_slab hσ
  have h0 : ∀ z, σ (0, z) = fill (halfLineMk 0, z) := fun z => by
    rw [hfill 0 z le_rfl, neg_zero]
  have hi : InjOn σ ({(0 : ℝ)} ×ˢ univ) := by
    rintro ⟨s, z⟩ ⟨rfl : s = 0, -⟩ ⟨s', z'⟩ ⟨rfl : s' = 0, -⟩ h
    rw [h0, h0] at h
    rw [hinj h]
  obtain ⟨N, hN, hNi⟩ := hi.exists_mem_nhdsSet (isCompact_singleton.prod isCompact_univ)
    (fun p hp =>
      (hd p (by rw [show p.1 = 0 from hp.1, abs_zero]; exact hδ₁)).contMDiffAt.continuousAt)
    (fun p hp => by
      obtain ⟨Φ, hpΦ, he⟩ := hd p (by rw [show p.1 = 0 from hp.1, abs_zero]; exact hδ₁)
      exact ⟨Φ.source, Φ.open_source.mem_nhds hpΦ, fun a ha b hb h =>
        Φ.toPartialEquiv.injOn ha hb ((he ha).symm.trans (h.trans (he hb)))⟩)
  obtain ⟨O, hO, hOsub, hON⟩ := mem_nhdsSet_iff_exists.1 hN
  obtain ⟨δ₂, hδ₂, hO₂⟩ := exists_slab_subset hO fun z => hOsub ⟨rfl, mem_univ z⟩
  set ε' := min (min ε δ₁) δ₂ with hε'
  have hε'0 : 0 < ε' := lt_min (lt_min hε hδ₁) hδ₂
  set P : Set F := (ce '' {p | halfLineCoord p.1 < ε'})ᶜ
  have hPc : IsClosed (ι '' P) := ((hce _ (isOpen_lt
    (Manifold.continuous_halfLineCoord.comp continuous_fst)
    continuous_const)).isClosed_compl.isCompact.image hι).isClosed
  have hV : IsOpen ({p : ℝ × S | |p.1| < δ₁} ∩ σ ⁻¹' (ι '' P)ᶜ) :=
    (continuousOn_of_forall_continuousAt fun p hp =>
      (hd p hp).contMDiffAt.continuousAt).isOpen_inter_preimage
        (isOpen_lt continuous_fst.abs continuous_const) hPc.isOpen_compl
  obtain ⟨δ₃, hδ₃, hV₃⟩ := exists_slab_subset hV fun z => by
    refine ⟨by simpa using hδ₁, ?_⟩
    rintro ⟨q, hq, he⟩
    obtain ⟨a, rfl⟩ := hmeet z q ((h0 z).symm.trans he.symm)
    exact hq ⟨_, (halfLineCoord_mk_of_nonneg (le_refl (0 : ℝ))).trans_lt hε'0, rfl⟩
  have hle : min δ₃ ε' ≤ ε ∧ min δ₃ ε' ≤ δ₁ ∧ min δ₃ ε' ≤ δ₂ :=
    ⟨(min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨min δ₃ ε', lt_min hδ₃ hε'0, fun p hp => hd p (hp.trans_le hle.2.1), hfill,
    fun s q hs hs' => hpiece s q hs (hs'.trans_le hle.1),
    fun s b hs hs' => hbord s b hs (hs'.trans_le hle.1), ?_⟩
  rintro ⟨s, z⟩ hp ⟨q, hq⟩
  have hq' : q ∈ ce '' {p | halfLineCoord p.1 < ε'} := by
    by_contra hq'
    exact (hV₃ (s, z) (hp.trans_le (min_le_left _ _))).2 ⟨q, hq', hq⟩
  obtain ⟨⟨t, a⟩, ht : halfLineCoord t < ε', rfl⟩ := hq'
  have ht0 := Manifold.halfLineCoord_nonneg t
  have he : σ (halfLineCoord t, κ a) = σ (s, z) := by
    rw [hpiece _ a ht0 (ht.trans_le ((min_le_left _ _).trans (min_le_left _ _))),
      halfLineMk_coord, hq]
  have he' := hNi (hON (hO₂ _ (show |halfLineCoord t| < δ₂ by
    rw [abs_of_nonneg ht0]; exact ht.trans_le (min_le_right _ _))))
    (hON (hO₂ _ (hp.trans_le hle.2.2))) he
  exact ⟨(congrArg Prod.fst he').symm ▸ ht0, a, congrArg Prod.snd he'⟩

variable {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {H₀ : Type} [TopologicalSpace H₀]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H₀ Y]

/-- A two-sided collar `b` of the common boundary `Y` of two parts `κ`, `ib` of a surface, of half
width `δ`, meeting the part `κ` only in the half towards it. -/
structure IsEdgeBicollar (I₁ : ModelWithCorners ℝ E₁ H₁) (I₀ : ModelWithCorners ℝ E₀ H₀) (δ : ℝ)
    (b : ℝ × Y → S) (κ : T → S) (co : EuclideanHalfSpace 1 × Y → T) (ib : SX → S)
    (oc : EuclideanHalfSpace 1 × Y → SX) : Prop where
  pos : 0 < δ
  isLocalDiffeomorphAt : ∀ p : ℝ × Y, |p.1| < δ →
    IsLocalDiffeomorphAt (𝓘(ℝ).prod I₀) I₁ ∞ b p
  piece_eq : ∀ v y, 0 ≤ v → b (v, y) = κ (co (halfLineMk v, y))
  bord_eq : ∀ v y, v ≤ 0 → b (v, y) = ib (oc (halfLineMk (-v), y))
  mem : ∀ p : ℝ × Y, |p.1| < δ → b p ∈ range κ → 0 ≤ p.1

/-- A bicollar of an edge with a smaller width. -/
theorem IsEdgeBicollar.mono {I₀ : ModelWithCorners ℝ E₀ H₀} {δ δ' : ℝ} {b : ℝ × Y → S} {κ : T → S}
    {co : EuclideanHalfSpace 1 × Y → T} {ib : SX → S} {oc : EuclideanHalfSpace 1 × Y → SX}
    (h : IsEdgeBicollar I₁ I₀ δ b κ co ib oc) (h0 : 0 < δ') (hle : δ' ≤ δ) :
    IsEdgeBicollar I₁ I₀ δ' b κ co ib oc :=
  ⟨h0, fun p hp => h.isLocalDiffeomorphAt p (hp.trans_le hle), h.piece_eq, h.bord_eq,
    fun p hp => h.mem p (hp.trans_le hle)⟩

variable {E₂ : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type} [TopologicalSpace H₂]
  {W : Type} [TopologicalSpace W] [ChartedSpace H₂ W]

/-- A chart `τ` across the side `W` of a piece `ι`, at the points of `G`, of half width `ε`: the
half `0 ≤ s` is the collar `sc` of the side in the piece, the other half the collar `bord`, and
does not meet the piece. -/
structure IsSideChart (I : ModelWithCorners ℝ E H) (I₂ : ModelWithCorners ℝ E₂ H₂) (G : Set W)
    (ε : ℝ) (τ : ℝ × W → C) (ι : F → C) (sc : EuclideanHalfSpace 1 × W → F)
    (bord : EuclideanHalfSpace 1 × W → C) : Prop where
  pos : 0 < ε
  isLocalDiffeomorphAt : ∀ c ∈ G, IsLocalDiffeomorphAt (𝓘(ℝ).prod I₂) I ∞ τ (0, c)
  piece_eq : ∀ s c, 0 ≤ s → τ (s, c) = ι (sc (halfLineMk s, c))
  bord_eq : ∀ s c, s ≤ 0 → -ε < s → τ (s, c) = bord (halfLineMk (-s), c)
  notMem : ∀ s c, s < 0 → -ε < s → τ (s, c) ∉ range ι

/-- Changing the sign of the height keeps a local diffeomorphism one. -/
theorem isLocalDiffeomorphAt_comp_neg {σ : ℝ × S → C} {p : ℝ × S}
    (h : IsLocalDiffeomorphAt (𝓘(ℝ).prod I₁) I ∞ σ (-p.1, p.2)) :
    IsLocalDiffeomorphAt (𝓘(ℝ).prod I₁) I ∞ (fun q => σ (-q.1, q.2)) p :=
  (IsLocalDiffeomorphAt.prodMap
    (((ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph).isLocalDiffeomorph p.1)
    ((Diffeomorph.refl I₁ S ∞).isLocalDiffeomorph p.2)).comp I C h

end BordismPresentation.Signature

namespace BordismB.CSig

open ClosedOrientedManifold (empty)
open Unoriented.BordismB.TwoBordism (halfLineMk_zero_lt)
open BordismPresentation.Signature (exists_isEndChart IsEndChart IsSideChart IsEdgeBicollar
  exists_slab isLocalDiffeomorphAt_comp_neg)

variable {A B : Obj} {f g : Hom A B}

/-- The bounding surfaces of the two ends are disjoint in the closed-up surface. -/
theorem Hom.inclIn_ne_inclOut (f : Hom A B) (p : A.bounding.carrier)
    (q : B.bounding.reverse.carrier) : f.inclIn p ≠ f.inclOut q := fun he => by
  obtain ⟨G, a₁, a₂, c, hG, hC, hI, -⟩ := f.isClosedUp
  obtain ⟨ε, hε, ho⟩ := hG.exists_outCollar
  rw [congrFun hI p] at he
  obtain ⟨y, hy, -⟩ := (hC.eq_iff _ _).1 he
  rw [← ho (_, y) (halfLineMk_zero_lt hε y)] at hy
  obtain ⟨x, -, hx⟩ := (hG.eq_iff _ _).1 hy
  exact Set.disjoint_left.1 f.bordism.disjoint_range ⟨_, hx.symm⟩ ⟨_, rfl⟩

/-- The surface meets the bounding surface of the outgoing end in its own outgoing end. -/
theorem Hom.mem_range_outEnd_of_eq (f : Hom A B) {p : f.bordism.carrier}
    {q : B.bounding.reverse.carrier} (h : f.inclBordism p = f.inclOut q) :
    p ∈ range f.bordism.outEnd := by
  obtain ⟨G, a₁, a₂, c, hG, hC, -, hS⟩ := f.isClosedUp
  obtain ⟨ε, hε, ho⟩ := hG.exists_outCollar
  rw [congrFun hS p] at h
  obtain ⟨y, hy, -⟩ := (hC.eq_iff _ _).1 h
  rw [← ho (_, y) (halfLineMk_zero_lt hε y)] at hy
  exact ⟨y, (hG.2.1.2 hy).symm⟩

/-- The surface meets the bounding surface of the incoming end in its own incoming end. -/
theorem Hom.mem_range_inEnd_of_eq (f : Hom A B) {p : f.bordism.carrier}
    {q : A.bounding.carrier} (h : f.inclIn q = f.inclBordism p) :
    p ∈ range f.bordism.inEnd := by
  obtain ⟨G, a₁, a₂, c, hG, hC, hI, hS⟩ := f.isClosedUp
  rw [congrFun hI q, congrFun hS p] at h
  obtain ⟨y, -, hy⟩ := (hG.eq_iff _ _).1 (hC.2.1.1 h)
  exact ⟨y, hy.symm⟩

/-- The bounding surface of the outgoing end goes into the closed-up surface injectively, by
local diffeomorphisms off its boundary. -/
theorem Hom.inclOut_props (f : Hom A B) : Injective f.inclOut ∧ Continuous f.inclOut ∧
    ∀ q : B.bounding.carrier, q ∉ range B.bounding.outEnd →
      IsLocalDiffeomorphAt (𝓡∂ (1 + 1)) (𝓡∂ (1 + 1)) ∞ f.inclOut q := by
  obtain ⟨G, a₁, a₂, c, -, hC, -, -⟩ := f.isClosedUp
  refine ⟨hC.2.1.2, hC.1.2, fun q hq => hC.isLocalDiffeomorphAt_right q ?_⟩
  rintro ⟨z, hz, he⟩
  exact hq ⟨z.2, by rw [← he, Manifold.eq_halfLineMk_zero_prod hz]; rfl⟩

/-- The bounding surface of the incoming end goes into the closed-up surface injectively, by
local diffeomorphisms off its boundary. -/
theorem Hom.inclIn_props (f : Hom A B) : Injective f.inclIn ∧ Continuous f.inclIn ∧
    ∀ q : A.bounding.carrier, q ∉ range A.bounding.outEnd →
      IsLocalDiffeomorphAt (𝓡∂ (1 + 1)) (𝓡∂ (1 + 1)) ∞ f.inclIn q := by
  obtain ⟨G, a₁, a₂, c, hG, hC, hI, -⟩ := f.isClosedUp
  rw [hI]
  refine ⟨hC.2.1.1.comp hG.2.1.1, hC.1.1.comp hG.1.1, fun q hq => ?_⟩
  have h₁ := hG.isLocalDiffeomorphAt_left q (by
    rintro ⟨z, hz, he⟩
    exact hq ⟨z.2, by rw [← he, Manifold.eq_halfLineMk_zero_prod hz]; rfl⟩)
  refine h₁.comp _ _ (hC.isLocalDiffeomorphAt_left _ ?_)
  rintro ⟨z, hz, he⟩
  have hb : a₁ q ∈ (𝓡∂ (1 + 1)).boundary G.carrier := by
    rw [G.boundary_eq]
    exact Or.inr ⟨z, hz, he⟩
  rw [← boundary_eq_range_outEnd] at hq
  exact ((𝓡∂ (1 + 1)).isBoundaryPoint_iff_not_isInteriorPoint _).1 hb
    ((h₁.isInteriorPoint_iff (by simp)).1
      (((𝓡∂ (1 + 1)).isInteriorPoint_iff_not_isBoundaryPoint q).2 hq))

/-- **The bicollar of the outgoing end** in the closed-up surface. -/
theorem Hom.exists_isEdgeBicollar_out (f : Hom A B) :
    ∃ δ, IsEdgeBicollar (T := B.bounding.carrier) (𝓡∂ (1 + 1)) (𝓡 1) δ
      (bicollar f.bordism B.bounding.reverse f.inclBordism f.inclOut) f.inclOut
      B.bounding.outCollar f.inclBordism f.bordism.outCollar := by
  obtain ⟨G, a₁, a₂, c, hG, hC, -, hS⟩ := f.isClosedUp
  obtain ⟨ε, hε, ho⟩ := hG.exists_outCollar
  have hlow : ∀ v y, v ≤ 0 → -ε < v →
      f.inclBordism (f.bordism.outCollar (halfLineMk (-v), y)) =
        c (G.outCollar (halfLineMk (-v), y)) := fun v y hv hvε => by
    rw [congrFun hS, comp_apply, ho]
    exact (halfLineCoord_mk_of_nonneg (neg_nonneg.2 hv)).trans_lt (neg_lt.1 hvε)
  have hev : ∀ y, bicollar G B.bounding.reverse c f.inclOut =ᶠ[𝓝 ((0 : ℝ), y)]
      bicollar f.bordism B.bounding.reverse f.inclBordism f.inclOut := fun y => by
    filter_upwards [((isOpen_Ioi (a := -ε)).preimage continuous_fst).mem_nhds
      (show (0 : ℝ) ∈ Ioi (-ε) from neg_lt_zero.2 hε)] with p hp
    by_cases h : p.1 ≤ 0
    · simp only [bicollar, if_pos h]
      exact (hlow _ _ h hp).symm
    · simp only [bicollar, if_neg h]
  obtain ⟨δ, hδ, hd⟩ := exists_slab fun y =>
    isLocalDiffeomorphAt_congr_of_eventuallyEq (hC.isLocalDiffeomorphAt_bicollar y) (hev y)
  refine ⟨min δ ε, lt_min hδ hε, fun p hp => hd p (hp.trans_le (min_le_left _ _)),
    fun v y hv => ?_, fun v y hv => if_pos hv, fun p hp hm => ?_⟩
  · rcases hv.eq_or_lt with rfl | hv
    · refine (if_pos le_rfl).trans ?_
      rw [neg_zero]
      exact (f.inclOut_outEnd y).symm
    · exact if_neg hv.not_ge
  · by_contra hv
    rw [not_le] at hv
    obtain ⟨q, hq⟩ := hm
    have he : bicollar f.bordism B.bounding.reverse f.inclBordism f.inclOut p =
        f.inclBordism (f.bordism.outCollar (halfLineMk (-p.1), p.2)) := if_pos hv.le
    rw [hlow _ _ hv.le (by linarith [(abs_lt.1 (hp.trans_le (min_le_right _ _))).1])] at he
    obtain ⟨y, hy, -⟩ := (hC.eq_iff _ _).1 (he.symm.trans hq.symm)
    have h0 := congrArg (fun r => halfLineCoord r.1) (G.injective_outCollar hy)
    simp only [halfLineCoord_mk_of_nonneg (neg_nonneg.2 hv.le),
      halfLineCoord_mk_of_nonneg le_rfl] at h0
    linarith

/-- **The bicollar of the incoming end** in the closed-up surface, read towards the bounding
surface. -/
theorem Hom.exists_isEdgeBicollar_in (f : Hom A B) :
    ∃ δ, IsEdgeBicollar (T := A.bounding.carrier) (𝓡∂ (1 + 1)) (𝓡 1) δ
      (fun p => bicollar A.bounding f.bordism f.inclIn f.inclBordism (-p.1, p.2)) f.inclIn
      A.bounding.outCollar f.inclBordism f.bordism.inCollar := by
  obtain ⟨G, a₁, a₂, c, hG, hC, hI, hS⟩ := f.isClosedUp
  have hcomp : bicollar A.bounding f.bordism f.inclIn f.inclBordism =
      c ∘ bicollar A.bounding f.bordism a₁ a₂ := by
    funext p
    rw [hI, hS]
    simp only [bicollar, comp_apply]
    split_ifs <;> rfl
  have hd₀ : ∀ y, IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 1)) (𝓡∂ (1 + 1)) ∞
      (bicollar A.bounding f.bordism f.inclIn f.inclBordism) (0, y) := fun y => by
    rw [hcomp]
    refine (hG.isLocalDiffeomorphAt_bicollar y).comp _ _ (hC.isLocalDiffeomorphAt_left _ ?_)
    rintro ⟨z, hz, he⟩
    have hb : bicollar A.bounding f.bordism a₁ a₂ (0, y) ∈ (𝓡∂ (1 + 1)).boundary G.carrier := by
      rw [G.boundary_eq]
      exact Or.inr ⟨z, hz, he⟩
    exact ((𝓡∂ (1 + 1)).isBoundaryPoint_iff_not_isInteriorPoint _).1 hb
      (((hG.isLocalDiffeomorphAt_bicollar y).isInteriorPoint_iff (by simp)).1
        (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ).prod (𝓡 1))))
  obtain ⟨δ, hδ, hd⟩ := exists_slab hd₀
  refine ⟨δ, hδ, fun p hp => isLocalDiffeomorphAt_comp_neg (hd _ (by rwa [abs_neg])),
    fun v y hv => ?_, fun v y hv => ?_, fun p hp hm => ?_⟩
  · show bicollar A.bounding f.bordism f.inclIn f.inclBordism (-v, y) = _
    refine (if_pos (neg_nonpos.2 hv)).trans ?_
    rw [neg_neg]
  · show bicollar A.bounding f.bordism f.inclIn f.inclBordism (-v, y) = _
    rw [hcomp, comp_apply, hG.bicollar_of_nonneg (neg_nonneg.2 hv), hS]
    rfl
  · by_contra hv
    rw [not_le] at hv
    obtain ⟨q, hq⟩ := hm
    have hq' : f.inclIn q = bicollar A.bounding f.bordism f.inclIn f.inclBordism (-p.1, p.2) := hq
    rw [hcomp, comp_apply, hG.bicollar_of_nonneg (neg_nonneg.2 hv.le), hI, comp_apply] at hq'
    obtain ⟨y, -, hy⟩ := (hG.eq_iff _ _).1 (hC.2.1.1 hq')
    have h0 := congrArg (fun r => halfLineCoord r.1) (f.bordism.injective_inCollar hy)
    simp only [halfLineCoord_mk_of_nonneg (neg_nonneg.2 hv.le),
      halfLineCoord_mk_of_nonneg le_rfl] at h0
    linarith

variable {X : TwoBordism f.bordism g.bordism}
  {C : TwoBordism (emptyBordism (empty 1) (empty 1)) (emptyBordism (empty 1) (empty 1))}
  {iS : f.bounding.carrier → C.carrier}
  {iIn : (TwoBordism.cylinder A.bounding).carrier → C.carrier}
  {iX : X.carrier → C.carrier}
  {iOut : (TwoBordism.cylinder B.bounding.reverse).carrier → C.carrier}
  {iT : g.bounding.carrier → C.carrier}

/-- The points of a side off its two ends. -/
def innerSide (M : ClosedOrientedManifold 1) : Set (BordismB.cylinder M).carrier :=
  {c | (cylinderDiffeomorph M c).1 ≠ 0 ∧ (cylinderDiffeomorph M c).1 ≠ 1}

namespace IsClosedUpBordism

/-- The inclusions of the five pieces are continuous, those of the fillings injective. -/
theorem incl_props (hC : IsClosedUpBordism X C iS iIn iX iOut iT) :
    Continuous iIn ∧ Continuous iOut ∧ Injective iS ∧ Injective iT := by
  obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n, ⟨-, -, hPs, -⟩,
    ⟨-, -, hQs, -⟩, -, ⟨hRs, -⟩, hn, rfl, rfl, -, rfl⟩ := hC
  exact ⟨hn.1.1.comp (hRs.1.2.comp (hQs.1.1.comp hPs.1.1)), hn.1.1.comp (hRs.1.2.comp hQs.1.2),
    hn.2.1.1.comp hRs.2.1.1, hn.2.1.2⟩

/-- The source filling meets the two cylinders only in their starts. -/
theorem eq_zero_of_source (hC : IsClosedUpBordism X C iS iIn iX iOut iT) {p : f.bounding.carrier} :
    (∀ q : Icc (0 : ℝ) 1 × A.bounding.carrier, iS p = iIn q → q.1 = 0) ∧
      ∀ q : Icc (0 : ℝ) 1 × B.bounding.carrier, iS p = iOut q → q.1 = 0 := by
  have hI : ∀ (u : Icc (0 : ℝ) 1) y, (u = 0) = ∃ z, X.inCollar (halfLineMk 0,
      (cylinderDiffeomorph A.manifold).symm (u, y)) = X.sourceCollar (halfLineMk 0, z) := fun u y =>
    propext ⟨fun hu => by
      obtain rfl : u = 0 := hu
      exact ⟨_, (sourceCollar_inEnd X y).symm⟩, fun ⟨z, hz⟩ => by
      by_contra hu
      exact BordismPresentation.Signature.inCollar_ne_sourceCollar X
        (by rwa [Diffeomorph.apply_symm_apply]) z hz⟩
  have hO : ∀ (u : Icc (0 : ℝ) 1) y, (∃ z, X.outCollar (halfLineMk 0,
      (cylinderDiffeomorph B.manifold).symm (u, y)) = X.sourceCollar (halfLineMk 0, z)) =
      (u = 0) := fun u y => propext ⟨fun ⟨z, hz⟩ => by
      by_contra hu
      exact BordismPresentation.Signature.outCollar_ne_sourceCollar X
        (by rwa [Diffeomorph.apply_symm_apply]) z hz, fun hu => by
      obtain rfl : u = 0 := hu
      exact ⟨_, (sourceCollar_outEnd X y).symm⟩⟩
  obtain ⟨φ, h₁, h₂, -, h₄, -⟩ := hC.exists_map (Y := Prop) (φS := fun _ => True)
    (φI := fun q : Icc (0 : ℝ) 1 × A.bounding.carrier => q.1 = 0)
    (φX := fun b => ∃ z, b = X.sourceCollar (halfLineMk 0, z))
    (φO := fun q : Icc (0 : ℝ) 1 × B.bounding.carrier => q.1 = 0) (φT := fun _ => False)
    ⟨⟨fun _ => (eq_true rfl).symm, fun z => (eq_true ⟨z, rfl⟩).symm, fun _ => (eq_true rfl).symm⟩,
      ⟨fun _ => (eq_false (by simp)).symm, fun z => (eq_false (by
        rintro ⟨w, hw⟩
        exact Set.disjoint_left.1 X.disjoint_range_sourceCollar_targetCollar ⟨_, hw.symm⟩
          ⟨_, rfl⟩)).symm, fun _ => (eq_false (by simp)).symm⟩,
      hI, hO⟩
  exact ⟨fun q he => (eq_iff_iff.1 ((h₁ p).symm.trans ((congrArg φ he).trans (h₂ q)))).1 trivial,
      fun q he => (eq_iff_iff.1 ((h₁ p).symm.trans ((congrArg φ he).trans (h₄ q)))).1 trivial⟩

/-- The target filling meets the two cylinders only in their tops. -/
theorem eq_one_of_target (hC : IsClosedUpBordism X C iS iIn iX iOut iT) {p : g.bounding.carrier} :
    (∀ q : Icc (0 : ℝ) 1 × A.bounding.carrier, iT p = iIn q → q.1 = 1) ∧
      ∀ q : Icc (0 : ℝ) 1 × B.bounding.carrier, iT p = iOut q → q.1 = 1 := by
  have hI : ∀ (u : Icc (0 : ℝ) 1) y, (u = 1) = ∃ z, X.inCollar (halfLineMk 0,
      (cylinderDiffeomorph A.manifold).symm (u, y)) = X.targetCollar (halfLineMk 0, z) := fun u y =>
    propext ⟨fun hu => by
      obtain rfl : u = 1 := hu
      exact ⟨_, (targetCollar_inEnd X y).symm⟩, fun ⟨z, hz⟩ => by
      by_contra hu
      exact BordismPresentation.Signature.inCollar_ne_targetCollar X
        (by rwa [Diffeomorph.apply_symm_apply]) z hz⟩
  have hO : ∀ (u : Icc (0 : ℝ) 1) y, (∃ z, X.outCollar (halfLineMk 0,
      (cylinderDiffeomorph B.manifold).symm (u, y)) = X.targetCollar (halfLineMk 0, z)) =
      (u = 1) := fun u y => propext ⟨fun ⟨z, hz⟩ => by
      by_contra hu
      exact BordismPresentation.Signature.outCollar_ne_targetCollar X
        (by rwa [Diffeomorph.apply_symm_apply]) z hz, fun hu => by
      obtain rfl : u = 1 := hu
      exact ⟨_, (targetCollar_outEnd X y).symm⟩⟩
  obtain ⟨φ, -, h₂, -, h₄, h₅⟩ := hC.exists_map (Y := Prop) (φS := fun _ => False)
    (φI := fun q : Icc (0 : ℝ) 1 × A.bounding.carrier => q.1 = 1)
    (φX := fun b => ∃ z, b = X.targetCollar (halfLineMk 0, z))
    (φO := fun q : Icc (0 : ℝ) 1 × B.bounding.carrier => q.1 = 1) (φT := fun _ => True)
    ⟨⟨fun _ => (eq_false (by simp)).symm, fun z => (eq_false (by
        rintro ⟨w, hw⟩
        exact Set.disjoint_left.1 X.disjoint_range_sourceCollar_targetCollar ⟨_, rfl⟩
          ⟨_, hw.symm⟩)).symm, fun _ => (eq_false (by simp)).symm⟩,
      ⟨fun _ => (eq_true rfl).symm, fun z => (eq_true ⟨z, rfl⟩).symm, fun _ => (eq_true rfl).symm⟩,
      hI, hO⟩
  exact ⟨fun q he => (eq_iff_iff.1 ((h₅ p).symm.trans ((congrArg φ he).trans (h₂ q)))).1 trivial,
      fun q he => (eq_iff_iff.1 ((h₅ p).symm.trans ((congrArg φ he).trans (h₄ q)))).1 trivial⟩

/-- The bordism meets the outgoing cylinder in its side over the outgoing end. -/
theorem exists_of_bordism_eq_out (hC : IsClosedUpBordism X C iS iIn iX iOut iT) {b : X.carrier}
    {q : Icc (0 : ℝ) 1 × B.bounding.carrier} (h : iX b = iOut q) :
    ∃ c, b = X.outCollar (halfLineMk 0, c) := by
  have hside : ∀ u y, (∃ c, X.inCollar (halfLineMk 0,
      (cylinderDiffeomorph A.manifold).symm (u, y)) = X.outCollar (halfLineMk 0, c)) = False :=
    fun u y => eq_false fun ⟨c, hc⟩ =>
      Set.disjoint_left.1 X.disjoint_range_inCollar_outCollar ⟨_, rfl⟩ ⟨_, hc.symm⟩
  have hS : ∀ p, (∃ o, f.boundaryIncl (f.inclBordism p) = f.boundaryIncl (f.inclOut o)) =
      ∃ c, X.sourceCollar (halfLineMk 0, p) = X.outCollar (halfLineMk 0, c) := fun p =>
    propext ⟨fun ⟨o, ho⟩ => by
      obtain ⟨y, rfl⟩ :=
        f.mem_range_outEnd_of_eq (Prod.mk.inj (f.bounding.injective_targetCollar ho)).2
      exact ⟨_, sourceCollar_outEnd X y⟩, fun ⟨c, hc⟩ => by
      obtain ⟨ε, hε, k⟩ := X.forget.exists_of_outCollar_eq_sourceCollar_zero
      obtain ⟨y, -, rfl⟩ :=
        k _ c p (Unoriented.BordismB.TwoBordism.halfLineMk_zero_coord_lt hε) hc.symm
      exact ⟨_, congrArg f.boundaryIncl (f.inclOut_outEnd y).symm⟩⟩
  have hT : ∀ p, (∃ o, g.boundaryIncl (g.inclBordism p) = g.boundaryIncl (g.inclOut o)) =
      ∃ c, X.targetCollar (halfLineMk 0, p) = X.outCollar (halfLineMk 0, c) := fun p =>
    propext ⟨fun ⟨o, ho⟩ => by
      obtain ⟨y, rfl⟩ :=
        g.mem_range_outEnd_of_eq (Prod.mk.inj (g.bounding.injective_targetCollar ho)).2
      exact ⟨_, targetCollar_outEnd X y⟩, fun ⟨c, hc⟩ => by
      obtain ⟨ε, hε, k⟩ := X.forget.exists_of_outCollar_eq_targetCollar_zero
      obtain ⟨y, -, rfl⟩ :=
        k _ c p (Unoriented.BordismB.TwoBordism.halfLineMk_zero_coord_lt hε) hc.symm
      exact ⟨_, congrArg g.boundaryIncl (g.inclOut_outEnd y).symm⟩⟩
  obtain ⟨φ, -, -, h₃, h₄, -⟩ := hC.exists_map (Y := Prop)
    (φS := fun p => ∃ o, p = f.boundaryIncl (f.inclOut o)) (φI := fun _ => False)
    (φX := fun b => ∃ c, b = X.outCollar (halfLineMk 0, c)) (φO := fun _ => True)
    (φT := fun p => ∃ o, p = g.boundaryIncl (g.inclOut o))
    ⟨⟨fun p => eq_false fun ⟨o, ho⟩ => f.inclIn_ne_inclOut p o
        (Prod.mk.inj (f.bounding.injective_targetCollar ho)).2,
      hS, fun p => eq_true ⟨p, rfl⟩⟩,
    ⟨fun p => eq_false fun ⟨o, ho⟩ => g.inclIn_ne_inclOut p o
        (Prod.mk.inj (g.bounding.injective_targetCollar ho)).2,
      hT, fun p => eq_true ⟨p, rfl⟩⟩,
    fun u y => (hside u y).symm, fun u y => eq_true ⟨_, rfl⟩⟩
  exact (eq_iff_iff.1 ((h₃ b).symm.trans ((congrArg φ h).trans (h₄ q)))).2 trivial

/-- The bordism meets the incoming cylinder in its side over the incoming end. -/
theorem exists_of_bordism_eq_in (hC : IsClosedUpBordism X C iS iIn iX iOut iT) {b : X.carrier}
    {q : Icc (0 : ℝ) 1 × A.bounding.carrier} (h : iX b = iIn q) :
    ∃ c, b = X.inCollar (halfLineMk 0, c) := by
  have hside : ∀ u y, (∃ c, X.outCollar (halfLineMk 0,
      (cylinderDiffeomorph B.manifold).symm (u, y)) = X.inCollar (halfLineMk 0, c)) = False :=
    fun u y => eq_false fun ⟨c, hc⟩ =>
      Set.disjoint_left.1 X.disjoint_range_inCollar_outCollar ⟨_, hc.symm⟩ ⟨_, rfl⟩
  have hS : ∀ p, (∃ o, f.boundaryIncl (f.inclBordism p) = f.boundaryIncl (f.inclIn o)) =
      ∃ c, X.sourceCollar (halfLineMk 0, p) = X.inCollar (halfLineMk 0, c) := fun p =>
    propext ⟨fun ⟨o, ho⟩ => by
      obtain ⟨y, rfl⟩ :=
        f.mem_range_inEnd_of_eq (Prod.mk.inj (f.bounding.injective_targetCollar ho)).2.symm
      exact ⟨_, sourceCollar_inEnd X y⟩, fun ⟨c, hc⟩ => by
      obtain ⟨ε, hε, k⟩ := X.forget.exists_of_inCollar_eq_sourceCollar_zero
      obtain ⟨y, -, rfl⟩ :=
        k _ c p (Unoriented.BordismB.TwoBordism.halfLineMk_zero_coord_lt hε) hc.symm
      exact ⟨_, congrArg f.boundaryIncl (f.inclIn_outEnd y).symm⟩⟩
  have hT : ∀ p, (∃ o, g.boundaryIncl (g.inclBordism p) = g.boundaryIncl (g.inclIn o)) =
      ∃ c, X.targetCollar (halfLineMk 0, p) = X.inCollar (halfLineMk 0, c) := fun p =>
    propext ⟨fun ⟨o, ho⟩ => by
      obtain ⟨y, rfl⟩ :=
        g.mem_range_inEnd_of_eq (Prod.mk.inj (g.bounding.injective_targetCollar ho)).2.symm
      exact ⟨_, targetCollar_inEnd X y⟩, fun ⟨c, hc⟩ => by
      obtain ⟨ε, hε, k⟩ := X.forget.exists_of_inCollar_eq_targetCollar_zero
      obtain ⟨y, -, rfl⟩ :=
        k _ c p (Unoriented.BordismB.TwoBordism.halfLineMk_zero_coord_lt hε) hc.symm
      exact ⟨_, congrArg g.boundaryIncl (g.inclIn_outEnd y).symm⟩⟩
  obtain ⟨φ, -, h₂, h₃, -, -⟩ := hC.exists_map (Y := Prop)
    (φS := fun p => ∃ o, p = f.boundaryIncl (f.inclIn o)) (φI := fun _ => True)
    (φX := fun b => ∃ c, b = X.inCollar (halfLineMk 0, c)) (φO := fun _ => False)
    (φT := fun p => ∃ o, p = g.boundaryIncl (g.inclIn o))
    ⟨⟨fun p => eq_true ⟨p, rfl⟩, hS,
      fun p => eq_false fun ⟨o, ho⟩ => f.inclIn_ne_inclOut o p
        (Prod.mk.inj (f.bounding.injective_targetCollar ho)).2.symm⟩,
    ⟨fun p => eq_true ⟨p, rfl⟩, hT,
      fun p => eq_false fun ⟨o, ho⟩ => g.inclIn_ne_inclOut o p
        (Prod.mk.inj (g.bounding.injective_targetCollar ho)).2.symm⟩,
    fun u y => (eq_true ⟨_, rfl⟩).symm, fun u y => hside u y⟩
  exact (eq_iff_iff.1 ((h₃ b).symm.trans ((congrArg φ h).trans (h₂ q)))).2 trivial

/-- **The end charts at the source.** -/
theorem exists_isEndChart_source (hC : IsClosedUpBordism X C iS iIn iX iOut iT) :
    ∃ (σ : ℝ × f.closed.carrier → C.carrier) (δ : ℝ),
      IsEndChart (F := Icc (0 : ℝ) 1 × B.bounding.carrier) ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))
        (𝓡∂ (1 + 1)) δ σ iOut
        (cylinderInCollar B.bounding.carrier) f.inclOut (iS ∘ f.bounding.targetCollar)
        f.inclBordism (iX ∘ X.sourceCollar) ∧
      IsEndChart (F := Icc (0 : ℝ) 1 × A.bounding.carrier) ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))
        (𝓡∂ (1 + 1)) δ σ iIn
        (cylinderInCollar A.bounding.carrier) f.inclIn (iS ∘ f.bounding.targetCollar)
        f.inclBordism (iX ∘ X.sourceCollar) := by
  obtain ⟨σ, ε, hε, hd, hfill, hpos⟩ := hC.exists_source_chart
  obtain ⟨⟨hSI, hSX, hSO⟩, -⟩ := hC.faces
  obtain ⟨hcI, hcO, hiS, -⟩ := hC.incl_props
  have h0 : ∀ z, σ (0, z) = iS (f.boundaryIncl z) := fun z => by
    rw [hfill 0 z le_rfl, neg_zero]; rfl
  have hbord : ∀ s b, 0 ≤ s → s < ε →
      σ (s, f.inclBordism b) = iX (X.sourceCollar (halfLineMk s, b)) := fun s b hs hsε => by
    rcases hs.eq_or_lt with rfl | hs
    · exact (h0 _).trans (hSX b)
    · exact (hpos s hs hsε).2.1 b
  have hinj : Injective fun z => (iS ∘ f.bounding.targetCollar) (halfLineMk 0, z) := fun z z' h =>
    (Prod.mk.inj (f.bounding.injective_targetCollar (hiS h))).2
  obtain ⟨δ₁, h₁⟩ := exists_isEndChart (F := Icc (0 : ℝ) 1 × B.bounding.carrier) (ι := iOut)
    (ce := cylinderInCollar B.bounding.carrier) (κ := f.inclOut)
    (fill := iS ∘ f.bounding.targetCollar) (ib := f.inclBordism) (bord := iX ∘ X.sourceCollar)
    hε hd hfill (fun s q hs hsε => by
      rcases hs.eq_or_lt with rfl | hs
      · rw [cylinderInCollar_zero]; exact (h0 _).trans (hSO q)
      · exact (hpos s hs hsε).2.2 q)
    hbord (isLocalDiffeomorph_cylinderInCollar (I := 𝓡∂ (1 + 1))).isLocalHomeomorph.isOpenMap
    hcO hinj
    (fun z q hq => ⟨q.2, (Prod.ext (hC.eq_zero_of_source.2 q hq) rfl :
      q = ((0 : Icc (0 : ℝ) 1), q.2)).trans (cylinderInCollar_zero q.2).symm⟩)
  obtain ⟨δ₂, h₂⟩ := exists_isEndChart (F := Icc (0 : ℝ) 1 × A.bounding.carrier) (ι := iIn)
    (ce := cylinderInCollar A.bounding.carrier) (κ := f.inclIn)
    (fill := iS ∘ f.bounding.targetCollar) (ib := f.inclBordism) (bord := iX ∘ X.sourceCollar)
    hε hd hfill (fun s q hs hsε => by
      rcases hs.eq_or_lt with rfl | hs
      · rw [cylinderInCollar_zero]; exact (h0 _).trans (hSI q)
      · exact (hpos s hs hsε).1 q)
    hbord (isLocalDiffeomorph_cylinderInCollar (I := 𝓡∂ (1 + 1))).isLocalHomeomorph.isOpenMap
    hcI hinj
    (fun z q hq => ⟨q.2, (Prod.ext (hC.eq_zero_of_source.1 q hq) rfl :
      q = ((0 : Icc (0 : ℝ) 1), q.2)).trans (cylinderInCollar_zero q.2).symm⟩)
  exact ⟨σ, min δ₁ δ₂, h₁.mono (lt_min h₁.pos h₂.pos) (min_le_left _ _),
    h₂.mono (lt_min h₁.pos h₂.pos) (min_le_right _ _)⟩

/-- **The end charts at the target**, the height towards the pieces. -/
theorem exists_isEndChart_target (hC : IsClosedUpBordism X C iS iIn iX iOut iT) :
    ∃ (σ : ℝ × g.closed.carrier → C.carrier) (δ : ℝ),
      IsEndChart (F := Icc (0 : ℝ) 1 × B.bounding.carrier) ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))
        (𝓡∂ (1 + 1)) δ σ iOut
        (cylinderOutCollar B.bounding.carrier) g.inclOut (iT ∘ g.bounding.targetCollar)
        g.inclBordism (iX ∘ X.targetCollar) ∧
      IsEndChart (F := Icc (0 : ℝ) 1 × A.bounding.carrier) ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))
        (𝓡∂ (1 + 1)) δ σ iIn
        (cylinderOutCollar A.bounding.carrier) g.inclIn (iT ∘ g.bounding.targetCollar)
        g.inclBordism (iX ∘ X.targetCollar) := by
  obtain ⟨χ, ε, hε, hd, hfill, hneg⟩ := hC.exists_target_chart
  obtain ⟨-, ⟨hTI, hTX, hTO⟩, -⟩ := hC.faces
  obtain ⟨hcI, hcO, -, hiT⟩ := hC.incl_props
  have hlow : ∀ s, 0 ≤ s → s < ε → _ := fun s hs hsε =>
    hneg (-s) (neg_nonpos.2 hs) (neg_lt_neg hsε)
  simp only [neg_neg] at hlow
  have h0 : ∀ z, χ (0, z) = iT (g.boundaryIncl z) := fun z => by
    obtain ⟨e1, e2, e3⟩ := hneg 0 le_rfl (neg_lt_zero.2 hε)
    rw [neg_zero] at e1 e2 e3
    rcases g.incl_cases z with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩
    exacts [(e1 p).trans ((congrArg iIn (cylinderOutCollar_zero p)).trans (hTI p).symm),
      (e2 p).trans (hTX p).symm,
      (e3 p).trans ((congrArg iOut (cylinderOutCollar_zero p)).trans (hTO p).symm)]
  have hfill' : ∀ s z, s ≤ 0 →
      χ (-s, z) = (iT ∘ g.bounding.targetCollar) (halfLineMk (-s), z) := fun s z hs => by
    rcases hs.eq_or_lt with rfl | hs
    · rw [neg_zero]; exact h0 z
    · exact hfill _ z (neg_pos.2 hs)
  have hd' : ∀ z, IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞
      (fun p : ℝ × g.closed.carrier => χ (-p.1, p.2)) (0, z) := fun z =>
    isLocalDiffeomorphAt_comp_neg (by rw [neg_zero]; exact hd z)
  have hinj : Injective fun z => (iT ∘ g.bounding.targetCollar) (halfLineMk 0, z) := fun z z' h =>
    (Prod.mk.inj (g.bounding.injective_targetCollar (hiT h))).2
  obtain ⟨δ₁, h₁⟩ := exists_isEndChart (F := Icc (0 : ℝ) 1 × B.bounding.carrier) (ι := iOut)
    (ce := cylinderOutCollar B.bounding.carrier) (κ := g.inclOut)
    (fill := iT ∘ g.bounding.targetCollar) (ib := g.inclBordism) (bord := iX ∘ X.targetCollar)
    hε hd' hfill' (fun s q hs hsε => (hlow s hs hsε).2.2 q)
    (fun s b hs hsε => (hlow s hs hsε).2.1 b)
    (isLocalDiffeomorph_cylinderOutCollar (I := 𝓡∂ (1 + 1))).isLocalHomeomorph.isOpenMap
    hcO hinj
    (fun z q hq => ⟨q.2, (Prod.ext (hC.eq_one_of_target.2 q hq) rfl :
      q = ((1 : Icc (0 : ℝ) 1), q.2)).trans (cylinderOutCollar_zero q.2).symm⟩)
  obtain ⟨δ₂, h₂⟩ := exists_isEndChart (F := Icc (0 : ℝ) 1 × A.bounding.carrier) (ι := iIn)
    (ce := cylinderOutCollar A.bounding.carrier) (κ := g.inclIn)
    (fill := iT ∘ g.bounding.targetCollar) (ib := g.inclBordism) (bord := iX ∘ X.targetCollar)
    hε hd' hfill' (fun s q hs hsε => (hlow s hs hsε).1 q)
    (fun s b hs hsε => (hlow s hs hsε).2.1 b)
    (isLocalDiffeomorph_cylinderOutCollar (I := 𝓡∂ (1 + 1))).isLocalHomeomorph.isOpenMap
    hcI hinj
    (fun z q hq => ⟨q.2, (Prod.ext (hC.eq_one_of_target.1 q hq) rfl :
      q = ((1 : Icc (0 : ℝ) 1), q.2)).trans (cylinderOutCollar_zero q.2).symm⟩)
  exact ⟨_, min δ₁ δ₂, h₁.mono (lt_min h₁.pos h₂.pos) (min_le_left _ _),
    h₂.mono (lt_min h₁.pos h₂.pos) (min_le_right _ _)⟩

/-- **The chart of the side over the outgoing end.** -/
theorem exists_isSideChart_out (hC : IsClosedUpBordism X C iS iIn iX iOut iT) :
    ∃ (τ : ℝ × (BordismB.cylinder B.manifold).carrier → C.carrier) (ε : ℝ),
      IsSideChart (F := Icc (0 : ℝ) 1 × B.bounding.carrier) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) (𝓡∂ (1 + 1))
        (innerSide B.manifold) ε τ iOut
        (fun p => sideCollar B.bounding.outCollar (p.1, cylinderDiffeomorph B.manifold p.2))
        (iX ∘ X.outCollar) := by
  obtain ⟨τ, ε, hε, hd, hneg, hpos⟩ := hC.exists_out_chart
  obtain ⟨-, -, -, hXO⟩ := hC.faces
  refine ⟨τ, ε, hε, fun c hc => hd c hc.1 hc.2, fun s c hs => ?_, hneg, fun s c hs hsε => ?_⟩
  · rcases hs.eq_or_lt with rfl | hs
    · obtain ⟨⟨u, y⟩, rfl⟩ := (cylinderDiffeomorph B.manifold).symm.surjective c
      rw [hneg 0 _ le_rfl (neg_lt_zero.2 hε), neg_zero]
      refine (hXO u y).trans ?_
      show _ = iOut (sideCollar B.bounding.outCollar (_, cylinderDiffeomorph B.manifold
        ((cylinderDiffeomorph B.manifold).symm (u, y))))
      rw [Diffeomorph.apply_symm_apply]
      rfl
    · exact hpos s c hs
  · rintro ⟨q, hq⟩
    obtain ⟨c', hc'⟩ := hC.exists_of_bordism_eq_out (b := X.outCollar (halfLineMk (-s), c))
      ((hneg s c hs.le hsε).symm.trans hq.symm)
    have h0 := congrArg (fun r => halfLineCoord r.1) (X.injective_outCollar hc')
    simp only [halfLineCoord_mk_of_nonneg (neg_nonneg.2 hs.le),
      halfLineCoord_mk_of_nonneg le_rfl] at h0
    linarith

/-- **The chart of the side over the incoming end**, the height towards the cylinder. -/
theorem exists_isSideChart_in (hC : IsClosedUpBordism X C iS iIn iX iOut iT) :
    ∃ (τ : ℝ × (BordismB.cylinder A.manifold).carrier → C.carrier) (ε : ℝ),
      IsSideChart (F := Icc (0 : ℝ) 1 × A.bounding.carrier) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) (𝓡∂ (1 + 1))
        (innerSide A.manifold) ε τ iIn
        (fun p => sideCollar A.bounding.outCollar (p.1, cylinderDiffeomorph A.manifold p.2))
        (iX ∘ X.inCollar) := by
  obtain ⟨χ, hd, hneg, hpos⟩ := hC.exists_in_chart
  obtain ⟨-, -, hIX, -⟩ := hC.faces
  refine ⟨fun p => χ (-p.1, p.2), 1, one_pos,
    fun c hc => isLocalDiffeomorphAt_comp_neg (by rw [neg_zero]; exact hd c hc.1 hc.2),
    fun s c hs => ?_, fun s c hs _ => ?_, fun s c hs _ => ?_⟩
  · show χ (-s, c) = _
    rw [hneg _ c (neg_nonpos.2 hs), neg_neg]
    rfl
  · show χ (-s, c) = _
    rcases hs.eq_or_lt with rfl | hs
    · obtain ⟨⟨u, y⟩, rfl⟩ := (cylinderDiffeomorph A.manifold).symm.surjective c
      rw [neg_zero, hneg 0 _ le_rfl, neg_zero]
      refine Eq.trans ?_ (hIX u y)
      show iIn (sideCollar A.bounding.outCollar (_, cylinderDiffeomorph A.manifold
        ((cylinderDiffeomorph A.manifold).symm (u, y)))) = _
      rw [Diffeomorph.apply_symm_apply]
      rfl
    · exact hpos _ c (neg_pos.2 hs)
  · rintro ⟨q, hq⟩
    obtain ⟨c', hc'⟩ := hC.exists_of_bordism_eq_in (b := X.inCollar (halfLineMk (-s), c))
      ((hpos _ c (neg_pos.2 hs)).symm.trans hq.symm)
    have h0 := congrArg (fun r => halfLineCoord r.1) (X.injective_inCollar hc')
    simp only [halfLineCoord_mk_of_nonneg (neg_nonneg.2 hs.le),
      halfLineCoord_mk_of_nonneg le_rfl] at h0
    linarith

end IsClosedUpBordism

end BordismB.CSig

end
