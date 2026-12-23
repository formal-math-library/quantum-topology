/-
An essential circle of the dual surface of a band tree in a region at which the sides differ.
-/
import Canon.Bridge.Proofs.AnnulusLemma.BoundaryBand
import Canon.Bridge.Proofs.AnnulusLemma.DualSurface
import Canon.Bridge.Proofs.AnnulusLemma.Parts
import Canon.Bridge.Proofs.AnnulusLemma.PlaneSides
import Canon.Other.Proofs.Lemmas.Manifold.DehnLemma.BoundaryCurve
import Canon.Other.Proofs.Lemmas.Manifold.Surface.NullhomotopicCurve
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Topology.CoveringSecondCountable
import Canon.Other.Proofs.Lemmas.Topology.UniversalCover

/-!
# An essential trace circle in the region

Let two parts of the boundary at one lift of an open region `Rp` lie on different sides of the edge
of a band tree. The lift of a component of `Rp` is a plane, and on it the side of the label of the
dual surface changes only across lifts of trace circles with that edge. If all these were closed,
their side functions would correct the side to one that does not change along a path between the
two parts, and both parts reach the end of the plane off the surface, where the corrections agree.
So one of the circles is essential in the region, and the loop round it fixes the edge.

Route: the closed lifts are separated by side functions on the simply connected cover of the
component, in place of discs bounded in the region.

## Main results

* `AnnulusLemma.exists_escaping_lift`: a loop of infinite order leads to the end of the cover.
* `AnnulusLemma.exists_traceCircle`: the circle, with a band and the class.
-/

open Set Filter Function Topology
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Labelling Piece IsSmoothTwoSidedSurface manifoldBoundary HasPlaneCharts)
open scoped Manifold ContDiff

noncomputable section

namespace AnnulusLemma

variable {X : Type} [TopologicalSpace X]

/-- Over a subset `Y` that is open in `B`, a loop in `B` with class of infinite order in the space
gives in every simply connected cover of `Y` a connected set over the loop through a given lift
that lies in no compact set. -/
theorem exists_escaping_lift [T2Space X] {B Y A : Set X}
    (hYo : IsOpen (Subtype.val ⁻¹' Y : Set B)) {W : Type} [TopologicalSpace W] [T2Space W]
    [SimplyConnectedSpace W] {q : W → ↥Y} (hq : IsCoveringMap q) {w : W} {y : X}
    (hy : (q w : X) = y) (l : Path y y) (hlB : ∀ u, l u ∈ B) (hlA : ∀ u, l u ∈ Y → l u ∈ A)
    (hinf : ¬ IsOfFinOrder (FundamentalGroup.fromPath (qmk l))) :
    ∃ C : Set W, IsPreconnected C ∧ w ∈ C ∧ (∀ z ∈ C, (q z : X) ∈ A) ∧
      ∀ K : Set W, IsCompact K → ¬ C ⊆ K := by
  subst hy
  set A' : Set W := {z | (q z : X) ∈ A}
  have hwA : w ∈ A' := by simpa [A'] using hlA 0 (by simp)
  set C := connectedComponentIn A' w
  have hCA : C ⊆ A' := connectedComponentIn_subset _ _
  -- a path of `Y` over `A` moves a point of `C` within `C`
  have hstep : ∀ {a b : ↥Y} (δ : Path a b), (∀ u, (δ u : X) ∈ A) → ∀ e : q ⁻¹' {a}, (e : W) ∈ C →
      (hq.monodromy (qmk δ) e : W) ∈ C := by
    intro a b δ hδ e he
    set Γ := hq.liftPath δ e (δ.source.trans e.2.symm)
    have hΓ : ∀ u, q (Γ u) = δ u := fun u => congrFun (hq.liftPath_lifts ..) u
    have hsub : range Γ ⊆ connectedComponentIn A' (e : W) :=
      (isPreconnected_range Γ.continuous).subset_connectedComponentIn
        ⟨0, hq.liftPath_zero ..⟩
        (range_subset_iff.2 fun u => show (q (Γ u) : X) ∈ A by rw [hΓ]; exact hδ u)
    have h1 : Γ 1 ∈ C := by
      show Γ 1 ∈ connectedComponentIn A' w
      rw [connectedComponentIn_eq he]
      exact hsub (mem_range_self 1)
    exact h1
  refine ⟨C, isPreconnected_connectedComponentIn, mem_connectedComponentIn hwA,
    fun z hz => hCA hz, fun K hK hCK => ?_⟩
  by_cases hall : ∀ u, l u ∈ Y
  · -- the powers of the loop
    let δ : Path (q w) (q w) :=
      ⟨⟨fun u => ⟨l u, hall u⟩, by fun_prop⟩, Subtype.ext l.source, Subtype.ext l.target⟩
    let c : FundamentalGroup (↥Y) (q w) := FundamentalGroup.fromPath (qmk δ)
    let e : ℕ → q ⁻¹' {q w} := fun n => hq.monodromy (c ^ n).toPath ⟨w, rfl⟩
    have heC : ∀ n, (e n : W) ∈ C := by
      intro n
      induction n with
      | zero =>
        show (hq.monodromy (Quotient.refl (q w)) ⟨w, rfl⟩ : W) ∈ C
        rw [hq.monodromy_refl]
        exact mem_connectedComponentIn hwA
      | succ n ih =>
        show (hq.monodromy (c ^ (n + 1)).toPath ⟨w, rfl⟩ : W) ∈ C
        rw [pow_succ', show (c * c ^ n).toPath = (c ^ n).toPath.trans (qmk δ) from rfl,
          hq.monodromy_trans_apply]
        exact hstep δ (fun u => hlA u (hall u)) _ ih
    have hinj : Injective fun n => (e n : W) := fun n m h => by
      have h1 : c ^ n = c ^ m := eq_of_monodromy_eq hq ⟨w, rfl⟩ (Subtype.ext h)
      have h2 := congrArg
        (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Y, X)) (q w)) h1
      rw [map_pow, map_pow] at h2
      exact injective_pow_iff_not_isOfFinOrder.2 hinf h2
    have : DiscreteTopology (q ⁻¹' {q w}) := (hq (q w)).1
    have hfin : (q ⁻¹' {q w} ∩ K).Finite := by
      have hcl : IsClosed (q ⁻¹' {q w}) := isClosed_singleton.preimage hq.continuous
      exact (hK.inter_left hcl).finite
        ((isDiscrete_iff_discreteTopology.2 this).mono inter_subset_left)
    exact (infinite_range_of_injective hinj) (hfin.subset
      (range_subset_iff.2 fun n => ⟨(e n).2, hCK (heC n)⟩))
  · -- the first exit
    push Not at hall
    obtain ⟨O, hO, hOY⟩ := isOpen_induced_iff.1 hYo
    have hmem : ∀ u, l u ∈ O ↔ l u ∈ Y := fun u => Set.ext_iff.1 hOY ⟨l u, hlB u⟩
    have hclE : IsClosed {u | l u ∉ Y} := by
      have : {u | l u ∉ Y} = (l ⁻¹' O)ᶜ := Set.ext fun u => not_congr (hmem u).symm
      exact this ▸ (hO.preimage l.continuous).isClosed_compl
    obtain ⟨t₀, ht₀, hmin⟩ := hclE.isCompact.exists_isLeast hall
    set K' : Set X := (fun z => (q z : X)) '' K
    have hK' : IsClosed K' :=
      (hK.image (continuous_subtype_val.comp hq.continuous)).isClosed
    have ht₀K : l t₀ ∉ K' := fun ⟨z, _, hz⟩ => ht₀ (hz ▸ (q z).2)
    have hpos : (0 : unitInterval) < t₀ :=
      lt_of_le_of_ne bot_le fun e => ht₀ (by rw [← e, l.source]; exact (q w).2)
    obtain ⟨s, hs, hsK⟩ : ∃ s, s < t₀ ∧ l s ∉ K' := by
      have hnh : {u | l u ∉ K'} ∈ 𝓝[<] t₀ :=
        mem_nhdsWithin_of_mem_nhds ((hK'.isOpen_compl.preimage l.continuous).mem_nhds ht₀K)
      have : (𝓝[<] t₀).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
      obtain ⟨s, hs1, hs2⟩ := Filter.nonempty_of_mem (inter_mem hnh self_mem_nhdsWithin)
      exact ⟨s, hs2, hs1⟩
    have hY : ∀ u ≤ s, l u ∈ Y := fun u hu =>
      by_contra fun h => (hmin h).not_gt (hu.trans_lt hs)
    have hsub : ∀ u, l.subpath 0 s u ∈ l '' Icc 0 s := fun u => by
      have hu := mem_range_self (f := l.subpath 0 s) u
      rwa [Path.range_subpath, uIcc_of_le (unitInterval.nonneg' : (0 : unitInterval) ≤ s)] at hu
    have hsubY : ∀ u, l.subpath 0 s u ∈ Y := fun u => by
      obtain ⟨v, hv, hvu⟩ := hsub u
      exact hvu ▸ hY v hv.2
    let δ : Path (q w) (⟨l s, hY s le_rfl⟩ : ↥Y) :=
      ⟨⟨fun u => ⟨l.subpath 0 s u, hsubY u⟩, by fun_prop⟩,
        Subtype.ext (by simp), Subtype.ext (by simp)⟩
    set e := hq.monodromy (qmk δ) ⟨w, rfl⟩
    have he : (e : W) ∈ C := hstep δ (fun u => hlA _ (hsubY u)) ⟨w, rfl⟩
      (mem_connectedComponentIn hwA)
    refine hsK ⟨e, hCK he, ?_⟩
    exact congrArg Subtype.val (show q e = _ from e.2)

variable [T2Space X] [CompactSpace X] [PathConnectedSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]

/-- **An essential trace circle in the region.** -/
theorem exists_traceCircle (hirr : Manifold3.IsIrreducible X) (η : C(Circle × ℝ, X))
    (hη : IsEmbedding η) (hηB : range η ⊆ manifoldBoundary 3 X)
    (hηo : IsOpen (Subtype.val ⁻¹' range η : Set (manifoldBoundary 3 X))) {U : Set X} {σ : X → ℝ}
    {φ : ℝ → ℝ} (hlev : IsBandLevel η U σ φ) {R Rp D : Set X}
    (hD : D = manifoldBoundary 3 X \ (R ∪ η '' {z | z.2 = 0})) (hRc : IsCompact R)
    (hRRp : R ⊆ Rp) (hRpB : Rp ⊆ manifoldBoundary 3 X)
    (hRpo : IsOpen (Subtype.val ⁻¹' Rp : Set (manifoldBoundary 3 X)))
    (hdisj : Disjoint (range η) Rp)
    (hinj : ∀ y : Rp, Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Rp, X)) y))
    {V : Type*} [MulAction (FundamentalGroup X (η (1, 0))) V] {T : SimpleGraph V}
    {ν : Piece (η (1, 0)) D → V} {vl vr : V} (htree : IsBandTree η T ν vl vr) (side : V → Prop)
    (hside : ∀ u v, T.Adj u v → ¬ (u = vr ∧ v = vl) → ¬ (u = vl ∧ v = vr) → (side u ↔ side v))
    {x₁ x₂ : X} (hx₁ : x₁ ∈ D) (hx₂ : x₂ ∈ D) (γ : Path x₁ x₂) (hγ : ∀ u, γ u ∈ Rp)
    (p : Quotient (η (1, 0)) x₁)
    (hne : ¬ (side (ν (Piece.of hx₁ p)) ↔ side (ν (Piece.of hx₂ (p.trans (qmk γ))))))
    (l₁ : Path x₁ x₁) (hl₁ : ∀ u, l₁ u ∈ D)
    (hl₁inf : ¬ IsOfFinOrder (FundamentalGroup.fromPath (qmk l₁)))
    (l₂ : Path x₂ x₂) (hl₂ : ∀ u, l₂ u ∈ D)
    (hl₂inf : ¬ IsOfFinOrder (FundamentalGroup.fromPath (qmk l₂))) :
    ∃ (b : C(Circle × ℝ, X)) (β : Path x₁ (b (1, 0))), IsEmbedding b ∧ range b ⊆ Rp ∧
      IsOpen (Subtype.val ⁻¹' range b : Set (manifoldBoundary 3 X)) ∧ (∀ u, β u ∈ Rp) ∧
      let ξ := FundamentalGroup.fromPath (((p.trans (qmk β)).trans
        (coreClass b).toPath).trans (p.trans (qmk β)).symm)
      ξ ∈ Subgroup.zpowers (coreClass η) ∧ ξ ≠ 1 := by
  classical
  set B := manifoldBoundary 3 X with hB
  have hlB : ∀ {x : X}, x ∈ D → x ∈ B ∧ x ∉ R := fun {x} hx => by
    rw [hD] at hx
    exact ⟨hx.1, fun h => hx.2 (.inl h)⟩
  -- a smaller neighbourhood of the region
  set R' : Set X := Rp \ (range l₁ ∪ range l₂) with hR'
  have hRR' : R ⊆ R' := fun x hx => ⟨hRRp hx, fun h => h.elim
    (fun ⟨u, hu⟩ => (hlB (hl₁ u)).2 (hu ▸ hx)) fun ⟨u, hu⟩ => (hlB (hl₂ u)).2 (hu ▸ hx)⟩
  have hR'o : IsOpen (Subtype.val ⁻¹' R' : Set B) := by
    rw [hR', preimage_sdiff]
    exact hRpo.sdiff (((isCompact_range l₁.continuous).union
      (isCompact_range l₂.continuous)).isClosed.preimage continuous_subtype_val)
  obtain ⟨t, S, hS, -, htr, Lc, Ls, hLsadj, -, hout, hnear⟩ :=
    exists_dualSurface_band hirr η hη hηB hlev hD hRc hRR' hR'o
      (hdisj.mono_right sdiff_subset) htree
  have htrη : ∀ x ∈ S, x ∈ B → x ∉ R' → x ∈ range η := fun x hxS hxB hx => by
    obtain ⟨z, -, hz⟩ := htr.le ⟨hxS, hxB, hx⟩
    exact ⟨z, hz⟩
  have hmiss : ∀ x ∈ Rp, x ∈ range l₁ ∪ range l₂ → x ∉ S := fun x hx hxl hxS =>
    Set.disjoint_left.1 hdisj (htrη x hxS (hRpB hx) fun h => h.2 hxl) hx
  -- the component
  obtain ⟨Y, hYdef⟩ : ∃ Y, Y = connectedComponentIn Rp x₁ := ⟨_, rfl⟩
  have hx₁Rp : x₁ ∈ Rp := γ.source ▸ hγ 0
  have hYRp : Y ⊆ Rp := hYdef ▸ connectedComponentIn_subset _ _
  have hx₁Y : x₁ ∈ Y := hYdef ▸ mem_connectedComponentIn hx₁Rp
  have hγY : ∀ u, γ u ∈ Y := fun u => hYdef.symm ▸
    (isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨0, γ.source⟩
      (range_subset_iff.2 hγ) (mem_range_self u)
  have : SecondCountableTopology (EuclideanHalfSpace 3) := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) X
  have hX : Canon.IsTopologicalManifoldWithBoundary 3 X :=
    Canon.isTopologicalManifoldWithBoundary_of_chartedSpace
  have hBc : HasPlaneCharts ↥B := Canon.DehnLemma.hasPlaneCharts_manifoldBoundary hX
  have hRpc : HasPlaneCharts ↥Rp := hasPlaneCharts_of_isLocalHomeomorph hBc
    (IsOpenEmbedding.isLocalHomeomorph (f := inclusion hRpB)
      ⟨IsEmbedding.inclusion hRpB, by rwa [range_inclusion]⟩)
  have := hRpc.locallyPathConnectedSpace
  have hYeq : Y = Subtype.val '' connectedComponent (⟨x₁, hx₁Rp⟩ : ↥Rp) :=
    hYdef.trans (connectedComponentIn_eq_image hx₁Rp)
  have hYo : IsOpen (Subtype.val ⁻¹' Y : Set B) := by
    obtain ⟨O₁, hO₁, hO₁'⟩ := isOpen_induced_iff.1
      (isOpen_connectedComponent (x := (⟨x₁, hx₁Rp⟩ : ↥Rp)))
    obtain ⟨O₂, hO₂, hO₂'⟩ := isOpen_induced_iff.1 hRpo
    refine isOpen_induced_iff.2 ⟨O₁ ∩ O₂, hO₁.inter hO₂, ?_⟩
    ext ⟨x, hxB⟩
    constructor
    · rintro ⟨h1, h2⟩
      have hxR : x ∈ Rp := (Set.ext_iff.1 hO₂' ⟨x, hxB⟩).1 h2
      exact hYeq ▸ ⟨⟨x, hxR⟩, (Set.ext_iff.1 hO₁' ⟨x, hxR⟩).1 h1, rfl⟩
    · intro hx
      rw [mem_preimage, hYeq] at hx
      obtain ⟨x', hx', rfl⟩ := hx
      exact ⟨(Set.ext_iff.1 hO₁' x').2 hx', (Set.ext_iff.1 hO₂' ⟨x', hxB⟩).2 x'.2⟩
  have hYc : HasPlaneCharts ↥Y := hasPlaneCharts_of_isLocalHomeomorph hBc
    (IsOpenEmbedding.isLocalHomeomorph (f := inclusion (hYRp.trans hRpB))
      ⟨IsEmbedding.inclusion _, by rwa [range_inclusion]⟩)
  have := hYc.locallyPathConnectedSpace
  have hinjY : ∀ y : ↥Y, Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Y, X)) y) := by
    rw [hYdef]
    exact fun y => injective_map_component y (hinj _)
  have : ConnectedSpace ↥Y :=
    isConnected_iff_connectedSpace.1 (hYdef ▸ isConnected_connectedComponentIn_iff.2 hx₁Rp)
  have : PathConnectedSpace ↥Y := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨W, _, q, hq, hqs, hWsc, hWlc⟩ :=
    Canon.exists_simplyConnected_covering hYc.exists_nhds_loops_nullhomotopic
  have : T2Space W := Canon.t2Space_of_isCoveringMap hq
  have : SecondCountableTopology W := Canon.secondCountableTopology_of_isCoveringMap hq
  have hWc : HasPlaneCharts W := hasPlaneCharts_of_isLocalHomeomorph hYc hq.isLocalHomeomorph
  have : LocallyCompactSpace W := locallyCompactSpace_of_hasPlaneCharts hWc
  obtain ⟨w₁, hw₁⟩ := hqs ⟨x₁, hx₁Y⟩
  let π : C(W, X) := ⟨fun z => (q z : X), continuous_subtype_val.comp hq.continuous⟩
  have hπY : ∀ z, π z ∈ Y := fun z => (q z).2
  obtain rfl : π w₁ = x₁ := congrArg Subtype.val hw₁
  -- the lift of the path
  obtain ⟨w₂, Γ, hΓ⟩ : ∃ w₂, ∃ Γ : Path w₁ w₂, ∀ u, π (Γ u) = γ u := by
    let γY : C(unitInterval, ↥Y) := ⟨fun u => ⟨γ u, hγY u⟩, γ.continuous.subtype_mk _⟩
    have h0 : γY 0 = q w₁ := Subtype.ext γ.source
    exact ⟨_, ⟨hq.liftPath γY w₁ h0, hq.liftPath_zero .., rfl⟩, fun u =>
      congrArg Subtype.val (congrFun (hq.liftPath_lifts γY w₁ h0) u)⟩
  obtain rfl : π w₂ = x₂ := by rw [← Γ.target, hΓ, γ.target]
  have hP : ∀ (z : W) (Θ : Path w₁ z),
      qmk ((PathConnectedSpace.somePath w₁ z).map π.continuous) = qmk (Θ.map π.continuous) :=
    fun z Θ => congrArg (fun r : Quotient w₁ z => r.map π)
      (Subsingleton.elim (qmk (PathConnectedSpace.somePath w₁ z)) (qmk Θ))
  let cl : ∀ z : W, Quotient (η (1, 0)) (π z) := fun z =>
    p.trans (qmk ((PathConnectedSpace.somePath w₁ z).map π.continuous))
  have hcl : ∀ {a b : W} (Θ : Path a b), cl b = (cl a).trans (qmk (Θ.map π.continuous)) := by
    intro a b Θ
    simp only [cl]
    rw [hP b ((PathConnectedSpace.somePath w₁ a).trans Θ), Path.map_trans,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  have hcl₁ : cl w₁ = p := by
    simp only [cl]
    rw [hP w₁ (Path.refl w₁), show (Path.refl w₁).map π.continuous = Path.refl (π w₁) from rfl,
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]
  have hcl₂ : cl w₂ = p.trans (qmk γ) := by
    rw [hcl Γ, hcl₁, show Γ.map π.continuous = γ from Path.ext (funext hΓ)]
  -- the side of the label off the surface
  set L : Set W := π ⁻¹' S
  have hLcl : IsClosed L := hS.1.preimage π.continuous
  let G : W → ℤˣ := fun z =>
    if h : π z ∈ Sᶜ then (if side (Lc.toFun (π z) h (cl z)) then 1 else -1) else 1
  have hGloc : ∀ z ∉ L, ∀ᶠ z' in 𝓝 z, G z' = G z := by
    intro z hz
    obtain ⟨O, ⟨hO, hOc⟩, hOL⟩ := (path_connected_basis z).mem_iff.1
      (hLcl.isOpen_compl.mem_nhds hz)
    filter_upwards [hO] with z' hz'
    obtain ⟨Θ, hΘ⟩ := hOc.joinedIn z (mem_of_mem_nhds hO) z' hz'
    have h' : π z' ∈ Sᶜ := fun h => hOL hz' h
    have h : π z ∈ Sᶜ := hz
    simp only [G, dif_pos h, dif_pos h']
    rw [hcl Θ, Lc.map_path (π z) (π z') h h' (cl z) (Θ.map π.continuous)
      fun u => fun hu => hOL (hΘ u) hu]
  -- bands of the component through its trace
  have hband : ∀ y ∈ L, ∃ b : C(Circle × ℝ, ↥Y), IsOpenEmbedding b ∧ b (1, 0) = q y ∧
      ∀ z, (b z : X) ∈ S ↔ z.2 = 0 := by
    intro y hy
    have hyB : π y ∈ B := hRpB (hYRp (hπY y))
    obtain ⟨b, hb, hbB, hbo, hb1, hbS⟩ := exists_boundary_band hS hy hyB
    let core : C(Circle, ↥B) := ⟨fun z => ⟨b (z, 0), hbB (mem_range_self _)⟩, by fun_prop⟩
    have hcR : ∀ z, b (z, 0) ∈ R' := by
      have : ConnectedSpace Circle :=
        Circle.exp_surjective.connectedSpace Circle.exp.continuous
      have hsplit : ∀ z, b (z, 0) ∈ R' ∨ b (z, 0) ∈ range η := fun z =>
        or_iff_not_imp_left.2 (htrη _ ((hbS _).2 rfl) (hbB (mem_range_self _)))
      intro z
      refine by_contra fun hz => ?_
      obtain ⟨c, -, hc1, hc2⟩ := isPreconnected_univ (core ⁻¹' (Subtype.val ⁻¹' R'))
        (core ⁻¹' (Subtype.val ⁻¹' range η)) (hR'o.preimage core.continuous)
        (hηo.preimage core.continuous) (fun z _ => hsplit z)
        ⟨1, trivial, (hsplit 1).resolve_right fun h => Set.disjoint_left.1 hdisj h
          (hb1.symm ▸ hYRp (hπY y))⟩
        ⟨z, trivial, (hsplit z).resolve_left hz⟩
      exact Set.disjoint_left.1 hdisj hc2 hc1.1
    obtain ⟨b', hb', hb'b, hb'R, hb'o, hb'0, hb's⟩ := exists_band_subset b hb hbB hbo hR'o hcR
    have hb'Y : ∀ z, b' z ∈ Y := by
      have : PathConnectedSpace Circle :=
        Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
      have hsub := (isPreconnected_range b'.continuous).subset_connectedComponentIn
        ⟨(1, 0), (hb'0 1).trans hb1⟩ (hb'R.trans sdiff_subset)
      intro z
      rw [hYdef, connectedComponentIn_eq (hYdef.subset (hπY y))]
      exact hsub (mem_range_self z)
    refine ⟨⟨fun z => ⟨b' z, hb'Y z⟩, b'.continuous.subtype_mk _⟩,
      ⟨IsEmbedding.of_comp (b'.continuous.subtype_mk _) continuous_subtype_val hb', ?_⟩,
      Subtype.ext ((hb'0 1).trans hb1), fun z => ?_⟩
    · obtain ⟨O, hO, hO'⟩ := isOpen_induced_iff.1 hb'o
      refine isOpen_induced_iff.2 ⟨O, hO, ?_⟩
      ext ⟨x, hx⟩
      refine (Set.ext_iff.1 hO' ⟨x, hRpB (hYRp hx)⟩).trans ?_
      exact ⟨fun ⟨z, hz⟩ => ⟨z, Subtype.ext hz⟩, fun ⟨z, hz⟩ => ⟨z, congrArg Subtype.val hz⟩⟩
    · obtain ⟨z, s⟩ := z
      obtain ⟨s', hs', he⟩ := hb's z s
      show b' (z, s) ∈ S ↔ _
      rw [he, hbS]
      exact hs'
  have hLdense : ∀ O : Set W, IsOpen O → O ⊆ L → O = ∅ := by
    intro O hO hOL
    by_contra hne'
    obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.2 hne'
    obtain ⟨b, hb, hb1, hbS⟩ := hband y (hOL hy)
    have hpre : IsOpen ((fun r : ℝ => b (1, r)) ⁻¹' (q '' O)) :=
      (hq.isOpenMap O hO).preimage (by fun_prop)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hpre 0 ⟨y, hy, hb1.symm⟩
    obtain ⟨z, hz, hzb⟩ := hball (show ε / 2 ∈ Metric.ball (0 : ℝ) ε by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      exact half_lt_self hε)
    refine (half_pos hε).ne' ((hbS (1, ε / 2)).1 ?_)
    show (b (1, ε / 2) : X) ∈ S
    have hzb' : q z = b (1, ε / 2) := hzb
    rw [← hzb']
    exact hOL hz
  -- near lifts of the trace with another edge the side is that of the edge
  let Special : W → Prop := fun y => ∃ h : π y ∈ S,
    Ls.toFun (π y) h (cl y) = (vl, vr) ∨ Ls.toFun (π y) h (cl y) = (vr, vl)
  have hGreg : ∀ y, ¬ Special y →
      ∃ O : Set W, IsOpen O ∧ y ∈ O ∧ ∀ z ∈ O \ L, ∀ z' ∈ O \ L, G z = G z' := by
    intro y hy
    by_cases hyL : y ∈ L
    swap
    · obtain ⟨O, hO, hOo, hyO⟩ := eventually_nhds_iff.1 (hGloc y hyL)
      exact ⟨O, hOo, hyO, fun z hz z' hz' => (hO z hz.1).trans (hO z' hz'.1).symm⟩
    obtain ⟨N, hNo, hyN, hN⟩ := hnear (π y) hyL (hRpB (hYRp (hπY y)))
    obtain ⟨O, ⟨hO, hOc⟩, hON⟩ := (path_connected_basis y).mem_iff.1
      ((hNo.preimage π.continuous).mem_nhds hyN)
    obtain ⟨O', hO'O, hO'o, hyO'⟩ := mem_nhds_iff.1 hO
    refine ⟨O', hO'o, hyO', ?_⟩
    suffices h : ∀ z ∈ O' \ L,
        G z = if side (Ls.toFun (π y) hyL (cl y)).1 then 1 else -1 from
      fun z hz z' hz' => (h z hz).trans (h z' hz').symm
    rintro z ⟨hz, hzL⟩
    obtain ⟨Θ, hΘ⟩ := hOc.joinedIn y (mem_of_mem_nhds hO) z (hO'O hz)
    have hzS : π z ∈ Sᶜ := hzL
    have h2 := hN (π z) hzS (hRpB (hYRp (hπY z))) (cl y) (Θ.map π.continuous)
      fun u => hON (hΘ u)
    have hiff : side (Lc.toFun (π z) hzS (cl z)) ↔ side (Ls.toFun (π y) hyL (cl y)).1 := by
      rw [hcl Θ]
      rcases h2 with h2 | h2
      · rw [h2]
      · rw [h2]
        refine (hside _ _ (hLsadj _ _ _) (fun e => hy ⟨hyL, .inr (Prod.ext e.1 e.2)⟩)
          fun e => hy ⟨hyL, .inl (Prod.ext e.1 e.2)⟩).symm
    simp only [G, dif_pos hzS, hiff]
  have : Nonempty C(Circle × ℝ, W) := ⟨ContinuousMap.const _ w₁⟩
  by_contra hno
  -- lifts of the trace with the edge of the band are closed
  have hclosed : ∀ y, Special y → ∃ d : C(Circle × ℝ, W), IsOpenEmbedding d ∧ d (1, 0) = y ∧
      ∀ z, d z ∈ L ↔ z.2 = 0 := by
    rintro y ⟨hyS, he⟩
    obtain ⟨b, hb, hb1, hbS⟩ := hband y hyS
    have hnull : Canon.curveClass
        (b.comp ((ContinuousMap.id Circle).prodMk (.const Circle 0))) = 1 := by
      by_contra hc
      let ι : C(↥Y, X) := ⟨Subtype.val, continuous_subtype_val⟩
      set c := Canon.curveClass (b.comp ((ContinuousMap.id Circle).prodMk (.const Circle 0)))
      let bX : C(Circle × ℝ, X) := ι.comp b
      have hbX : bX (1, 0) = π y := congrArg Subtype.val hb1
      let β : Path (π w₁) (bX (1, 0)) :=
        ((PathConnectedSpace.somePath w₁ y).map π.continuous).cast rfl hbX
      have hbXS : bX (1, 0) ∈ S := (hbS (1, 0)).2 rfl
      have hedge : Ls.toFun _ hbXS (p.trans (qmk β)) = Ls.toFun (π y) hyS (cl y) := by
        have haux : ∀ (x : X) (hx : x = π y) (h : x ∈ S),
            Ls.toFun x h (p.trans (qmk
              (((PathConnectedSpace.somePath w₁ y).map π.continuous).cast rfl hx))) =
              Ls.toFun (π y) hyS (cl y) := by
          intro x hx h
          subst hx
          rfl
        exact haux _ hbX hbXS
      have hloop : ∀ u, (Canon.circlePath.map (bX.comp
          ((ContinuousMap.id Circle).prodMk (.const Circle (0 : ℝ)))).continuous) u ∈ S :=
        fun u => (hbS (Canon.circlePath u, 0)).2 rfl
      have h1 := Ls.map_path _ _ hbXS hbXS (p.trans (qmk β)) _ hloop
      set ξ := FundamentalGroup.fromPath (((p.trans (qmk β)).trans
        (coreClass bX).toPath).trans (p.trans (qmk β)).symm)
      have h2 : ξ⁻¹ • Ls.toFun _ hbXS (p.trans (qmk β)) = Ls.toFun _ hbXS (p.trans (qmk β)) := by
        refine (Ls.map_loop _ hbXS ξ (p.trans (qmk β))).symm.trans (Eq.trans ?_ h1)
        refine congrArg (Ls.toFun _ hbXS) ?_
        show (((p.trans (qmk β)).trans (coreClass bX).toPath).trans
          (p.trans (qmk β)).symm).trans (p.trans (qmk β)) = _
        rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.trans_refl]
        rfl
      rw [hedge] at h2
      have hfix : ξ • vl = vl ∧ ξ • vr = vr := by
        rcases he with he | he <;>
          rw [he, Prod.smul_mk, Prod.mk.injEq, inv_smul_eq_iff, inv_smul_eq_iff] at h2
        exacts [⟨h2.1.symm, h2.2.symm⟩, ⟨h2.2.symm, h2.1.symm⟩]
      have hξ1 : ξ ≠ 1 := fun e1 => hc <| by
        have e2 : coreClass bX = 1 := by
          set r := p.trans (qmk β)
          have e3 : ((r.trans (coreClass bX).toPath).trans r.symm : Quotient (η (1, 0)) _) =
              Quotient.refl (η (1, 0)) := e1
          have e4 := congrArg (fun s => (r.symm.trans s).trans r) e3
          simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
            Path.Homotopic.Quotient.trans_refl] at e4
          rwa [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
            Path.Homotopic.Quotient.refl_trans] at e4
        exact hinjY (b (1, 0)) (Eq.trans e2 (map_one _).symm)
      refine hno ⟨bX, β, IsEmbedding.subtypeVal.comp hb.isEmbedding,
        range_subset_iff.2 fun z => hYRp (b z).2, ?_, fun u => ?_,
        htree.mem_zpowers ξ hfix.1 hfix.2, hξ1⟩
      · obtain ⟨O₁, hO₁, hO₁'⟩ := isOpen_induced_iff.1 hb.isOpen_range
        obtain ⟨O₂, hO₂, hO₂'⟩ := isOpen_induced_iff.1 hYo
        refine isOpen_induced_iff.2 ⟨O₁ ∩ O₂, hO₁.inter hO₂, ?_⟩
        ext ⟨x, hx⟩
        constructor
        · rintro ⟨h1, h2⟩
          have hxY : x ∈ Y := (Set.ext_iff.1 hO₂' ⟨x, hx⟩).1 h2
          obtain ⟨z, hz⟩ := (Set.ext_iff.1 hO₁' ⟨x, hxY⟩).1 h1
          exact ⟨z, congrArg Subtype.val hz⟩
        · rintro ⟨z, hz⟩
          obtain rfl : (b z : X) = x := hz
          exact ⟨(Set.ext_iff.1 hO₁' (b z)).2 (mem_range_self z),
            (Set.ext_iff.1 hO₂' ⟨(b z : X), hx⟩).2 (b z).2⟩
      · exact hYRp (hπY _)
    obtain ⟨d, hd, hd1, hdq⟩ := exists_band_lift hq b hb hnull hb1.symm
    refine ⟨d, hd, hd1, fun z => ?_⟩
    show (q (d z) : X) ∈ S ↔ _
    rw [hdq]
    exact hbS z
  choose! d hd hd1 hdL using hclosed
  let core : W → Set W := fun y => d y '' {z | z.2 = 0}
  have hcoreEq : ∀ y, Special y → ∀ y', Special y' → (core y ∩ core y').Nonempty →
      core y ⊆ core y' := by
    intro y hy y' hy' hmeet
    have : PathConnectedSpace Circle :=
      Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
    have hcore : ∀ y, Special y → core y ⊆ L := fun y hy =>
      image_subset_iff.2 fun z hz => (hdL y hy z).2 hz
    have hint : ∀ z ∈ range (d y'), z ∈ L → z ∈ core y' := by
      rintro _ ⟨z, rfl⟩ hz
      exact mem_image_of_mem _ ((hdL y' hy' z).1 hz)
    have hconn : IsPreconnected (core y) := by
      have : core y = range fun a : Circle => d y (a, 0) := by
        ext z
        exact ⟨fun ⟨⟨a, r⟩, hr, e⟩ => ⟨a, by rw [← e, show r = 0 from hr]⟩,
          fun ⟨a, e⟩ => ⟨(a, 0), rfl, e⟩⟩
      rw [this]
      exact isPreconnected_range (by fun_prop)
    have hcl' : IsClosed (core y') := by
      refine (IsCompact.image ?_ (d y').continuous).isClosed
      have : {z : Circle × ℝ | z.2 = 0} = univ ×ˢ {(0 : ℝ)} := by ext; simp
      exact this ▸ isCompact_univ.prod isCompact_singleton
    intro z hz
    by_contra hz'
    obtain ⟨a, ha, ha'⟩ := hmeet
    obtain ⟨c, hc, hc1, hc2⟩ := hconn (range (d y')) (core y')ᶜ (hd y' hy').isOpen_range
      hcl'.isOpen_compl (fun c _ => (em (c ∈ core y')).imp
        (fun h => image_subset_range _ _ h) id)
      ⟨a, ha, image_subset_range _ _ ha'⟩ ⟨z, hz, hz'⟩
    exact hc2 (hint c hc1 (hcore y hy hc))
  -- finitely many lifts meet the path
  let O : W → Set W := fun y =>
    if Special y then range (d y) else if h : ¬ Special y then (hGreg y h).choose else univ
  have hOo : ∀ y, IsOpen (O y) ∧ y ∈ O y := fun y => by
    by_cases h : Special y
    · simp only [O, if_pos h]
      exact ⟨(hd y h).isOpen_range, (1, 0), hd1 y h⟩
    · simp only [O, if_neg h, dif_pos h]
      exact ⟨(hGreg y h).choose_spec.1, (hGreg y h).choose_spec.2.1⟩
  obtain ⟨I, hI⟩ := (isCompact_range Γ.continuous).elim_finite_subcover O (fun y => (hOo y).1)
    fun y _ => mem_iUnion.2 ⟨y, (hOo y).2⟩
  let Kfam : Finset (Set W) := (I.filter Special).image core
  have hKfam : ∀ K ∈ Kfam, ∃ y, Special y ∧ K = core y := fun K hK => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hK
    exact ⟨y, (Finset.mem_filter.1 hy).2, rfl⟩
  choose! Yk hYk hYkK using hKfam
  have hKne : ∀ K ∈ Kfam, ∀ K' ∈ Kfam, K ≠ K' → ∀ z ∈ K, z ∉ K' := fun K hK K' hK' hne z hz hz' =>
    hne <| (hYkK K hK).trans <| (Subset.antisymm
      (hcoreEq _ (hYk K hK) _ (hYk K' hK') ⟨z, (hYkK K hK).le hz, (hYkK K' hK').le hz'⟩)
      (hcoreEq _ (hYk K' hK') _ (hYk K hK) ⟨z, (hYkK K' hK').le hz', (hYkK K hK).le hz⟩)).trans
        (hYkK K' hK').symm
  -- correct the side across them
  have hhalf : ∀ y, Special y → ∀ z z' : Circle × ℝ, (0 < z.2 ↔ 0 < z'.2) → z.2 ≠ 0 →
      z'.2 ≠ 0 → G (d y z) = G (d y z') := by
    intro y hy z z' hsign hz hz'
    have : PathConnectedSpace Circle :=
      Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
    let s : Set (Circle × ℝ) := univ ×ˢ (if 0 < z.2 then Ioi 0 else Iio 0)
    have hs : IsPreconnected s := isPreconnected_univ.prod
      (by split_ifs; exacts [isPreconnected_Ioi, isPreconnected_Iio])
    have hzs : z ∈ s := ⟨trivial, by
      split_ifs with h
      exacts [h, lt_of_le_of_ne (not_lt.1 h) hz]⟩
    have hz's : z' ∈ s := ⟨trivial, by
      split_ifs with h
      exacts [hsign.1 h, lt_of_le_of_ne (not_lt.1 fun h' => h (hsign.2 h')) hz']⟩
    refine (hs.image (d y) (d y).continuous.continuousOn).induction₂ (fun u v => G u = G v)
      (fun u hu => ?_) (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) (fun _ _ _ _ h1 => h1.symm)
      (mem_image_of_mem _ hzs) (mem_image_of_mem _ hz's)
    obtain ⟨a, ha, rfl⟩ := hu
    refine ((hGloc _ fun h => ?_).filter_mono nhdsWithin_le_nhds).mono fun _ h => h.symm
    have h0 := (hdL y hy a).1 h
    have h2 := ha.2
    rw [h0] at h2
    split_ifs at h2 <;> exact lt_irrefl (0 : ℝ) h2
  choose f hf hfp hfn using fun (K : Set W) (hK : K ∈ Kfam) =>
    exists_band_side (d (Yk K)) (hd _ (hYk K hK))
  let ψ : Set W → W → ℤˣ := fun K z =>
    if hK : K ∈ Kfam then
      (if G (d (Yk K) (1, 1)) = G (d (Yk K) (1, -1)) then 1 else f K hK z) else 1
  let Φ : W → ℤˣ := fun z => G z * ∏ K ∈ Kfam, ψ K z
  have hψ : ∀ K ∈ Kfam, ∀ z ∉ K, ∀ᶠ z' in 𝓝 z, ψ K z' = ψ K z := by
    intro K hK z hz
    simp only [ψ, dif_pos hK]
    split_ifs
    · exact Eventually.of_forall fun _ => rfl
    · refine hf K hK z ?_
      show z ∉ core (Yk K)
      rwa [← hYkK K hK]
  have hΦ : ∀ y ∈ range Γ,
      ∃ O : Set W, IsOpen O ∧ y ∈ O ∧ ∀ z ∈ O \ L, ∀ z' ∈ O \ L, Φ z = Φ z' := by
    intro y hyT
    by_cases hyK : ∃ K ∈ Kfam, y ∈ K
    · obtain ⟨K, hK, hyK⟩ := hyK
      have hev : ∀ᶠ z in 𝓝 y, ∀ K' ∈ Kfam.erase K, ψ K' z = ψ K' y :=
        (eventually_all_finset _).2 fun K' hK' => hψ K' (Finset.mem_erase.1 hK').2 y
          (hKne K hK K' (Finset.mem_erase.1 hK').2 (Finset.mem_erase.1 hK').1.symm y hyK)
      obtain ⟨O₁, hO₁, hO₁o, hyO₁⟩ := eventually_nhds_iff.1 hev
      have hyr : y ∈ range (d (Yk K)) := image_subset_range _ _ ((hYkK K hK).le hyK)
      refine ⟨O₁ ∩ range (d (Yk K)), hO₁o.inter (hd _ (hYk K hK)).isOpen_range, ⟨hyO₁, hyr⟩, ?_⟩
      suffices h : ∀ z ∈ (O₁ ∩ range (d (Yk K))) \ L,
          Φ z = G (d (Yk K) (1, 1)) * ∏ K' ∈ Kfam.erase K, ψ K' y from
        fun z hz z' hz' => (h z hz).trans (h z' hz').symm
      rintro _ ⟨⟨hz₁, ⟨a, r⟩, rfl⟩, hzL⟩
      have hr : r ≠ 0 := fun h => hzL ((hdL _ (hYk K hK) (a, r)).2 h)
      show G _ * _ = _
      rw [← Finset.mul_prod_erase _ _ hK, Finset.prod_congr rfl (hO₁ _ hz₁), ← mul_assoc]
      congr 1
      simp only [ψ, dif_pos hK]
      rcases lt_or_gt_of_ne hr with hlt | hgt
      · rw [hhalf _ (hYk K hK) (a, r) (1, -1)
          (iff_of_false hlt.not_gt (by norm_num)) hr (by norm_num)]
        split_ifs with hj
        · rw [mul_one, hj]
        · rw [hfn K hK _ hlt]
          rcases Int.units_eq_one_or (G (d (Yk K) (1, 1))) with h1 | h1 <;>
            rcases Int.units_eq_one_or (G (d (Yk K) (1, -1))) with h2 | h2 <;>
            simp [h1, h2] at hj ⊢
      · rw [hhalf _ (hYk K hK) (a, r) (1, 1) (iff_of_true hgt one_pos) hr one_ne_zero]
        split_ifs with hj
        · rw [mul_one]
        · rw [hfp K hK _ hgt, mul_one]
    · push Not at hyK
      have hev : ∀ᶠ z in 𝓝 y, ∀ K ∈ Kfam, ψ K z = ψ K y :=
        (eventually_all_finset _).2 fun K hK => hψ K hK y (hyK K hK)
      obtain ⟨O₁, hO₁, hO₁o, hyO₁⟩ := eventually_nhds_iff.1 hev
      obtain ⟨O₂, hO₂o, hyO₂, hO₂⟩ : ∃ O : Set W, IsOpen O ∧ y ∈ O ∧
          ∀ z ∈ O \ L, ∀ z' ∈ O \ L, G z = G z' := by
        obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 (hI hyT)
        by_cases hjS : Special j
        · simp only [O, if_pos hjS] at hyj
          obtain ⟨z, hz⟩ := hyj
          have hyL : y ∉ L := fun h => hyK (core j)
            (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hj, hjS⟩))
            ⟨z, (hdL j hjS z).1 (hz ▸ h), hz⟩
          obtain ⟨O₂, hO₂, hO₂o, hyO₂⟩ := eventually_nhds_iff.1 (hGloc y hyL)
          exact ⟨O₂, hO₂o, hyO₂, fun z hz z' hz' => (hO₂ z hz.1).trans (hO₂ z' hz'.1).symm⟩
        · simp only [O, if_neg hjS, dif_pos hjS] at hyj
          exact ⟨_, (hGreg j hjS).choose_spec.1, hyj, (hGreg j hjS).choose_spec.2.2⟩
      refine ⟨O₁ ∩ O₂, hO₁o.inter hO₂o, ⟨hyO₁, hyO₂⟩, fun z hz z' hz' => ?_⟩
      show G z * _ = G z' * _
      rw [hO₂ z ⟨hz.1.2, hz.2⟩ z' ⟨hz'.1.2, hz'.2⟩,
        Finset.prod_congr rfl (hO₁ z hz.1.1), Finset.prod_congr rfl (hO₁ z' hz'.1.1)]
  -- the two ends
  have hend₁ : w₁ ∉ L := hmiss _ (hYRp (hπY w₁)) (.inl ⟨0, l₁.source⟩)
  have hend₂ : w₂ ∉ L := hmiss _ (hYRp (hπY w₂)) (.inr ⟨0, l₂.source⟩)
  have hΦeq := eq_on_preconnected_of_locally_constant hLdense (isPreconnected_range Γ.continuous)
    Φ hΦ ⟨0, Γ.source⟩ ⟨1, Γ.target⟩ hend₁ hend₂
  obtain ⟨C₁, hC₁, hw₁C, hC₁A, hC₁e⟩ := exists_escaping_lift (A := Sᶜ) hYo hq
    (show (q w₁ : X) = π w₁ from rfl) l₁ (fun u => (hlB (hl₁ u)).1)
    (fun u hu => hmiss _ (hYRp hu) (.inl (mem_range_self u))) hl₁inf
  obtain ⟨C₂, hC₂, hw₂C, hC₂A, hC₂e⟩ := exists_escaping_lift (A := Sᶜ) hYo hq
    (show (q w₂ : X) = π w₂ from rfl) l₂ (fun u => (hlB (hl₂ u)).1)
    (fun u hu => hmiss _ (hYRp hu) (.inr (mem_range_self u))) hl₂inf
  have hnc : ¬ CompactSpace W := fun h => hC₁e univ h.1 (subset_univ _)
  obtain ⟨e⟩ := hWc.nonempty_homeomorph_complex hnc
  have hψeq : ∀ K ∈ Kfam, ψ K w₁ = ψ K w₂ := by
    intro K hK
    have hKL : ∀ z ∈ K, z ∈ L := fun z hz => by
      obtain ⟨a, ha, rfl⟩ := (hYkK K hK).le hz
      exact (hdL _ (hYk K hK) a).2 ha
    have hKc : IsCompact K := by
      rw [hYkK K hK]
      refine IsCompact.image ?_ (d _).continuous
      have : {z : Circle × ℝ | z.2 = 0} = univ ×ˢ {(0 : ℝ)} := by ext; simp
      exact this ▸ isCompact_univ.prod isCompact_singleton
    exact eq_of_escaping e hKc (fun z hz => hψ K hK z hz) hC₁ hC₂
      (Set.disjoint_left.2 fun z hz hz' => hC₁A z hz (hKL z hz'))
      (Set.disjoint_left.2 fun z hz hz' => hC₂A z hz (hKL z hz')) hC₁e hC₂e hw₁C hw₂C
  have hGeq : G w₁ = G w₂ := by
    have hprod : ∏ K ∈ Kfam, ψ K w₁ = ∏ K ∈ Kfam, ψ K w₂ := Finset.prod_congr rfl hψeq
    simp only [Φ, hprod] at hΦeq
    exact mul_right_cancel hΦeq
  have hval : ∀ z (hz : z ∉ L) (hzD : π z ∈ D), π z ∈ range l₁ ∪ range l₂ →
      G z = if side (ν (Piece.of hzD (cl z))) then 1 else -1 := by
    intro z hz hzD hzl
    have h : π z ∈ Sᶜ := hz
    simp only [G, dif_pos h]
    rw [hout (π z) h (hlB hzD).1 (fun hR => hR.2 hzl)
      (fun hη => Set.disjoint_left.1 hdisj hη (hYRp (hπY z))) hzD (cl z)]
  rw [hval w₁ hend₁ hx₁ (.inl ⟨0, l₁.source⟩), hval w₂ hend₂ hx₂ (.inr ⟨0, l₂.source⟩),
    hcl₁, hcl₂] at hGeq
  refine hne ?_
  split_ifs at hGeq with h1 h2 h2
  all_goals first
    | exact iff_of_true h1 h2
    | exact iff_of_false h1 h2
    | exact absurd hGeq (by decide)

end AnnulusLemma
