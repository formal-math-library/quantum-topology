/-
Counting the pieces into which disjoint collared spheres cut a compact space.
-/
import Canon.Bridge.Proofs.KneserMilnor.Basic
import Canon.Lemmas.Covering.TransportPotential
import Canon.Lemmas.FundamentalGroup.Product

/-!
# The pieces of a compact space cut along simply connected collared sets

Finitely many disjoint open bicollars `B i : S × ℝ → X` of a compact simply connected `S` cut a
space into the complement of the middle parts `B i (S × (-1, 1))`.  The transports of the space
with values in the group of order two see both the double covers of the pieces and the crossings
of the collars, so up to gauge they bound the number of collars plus the number of pieces with a
double cover by the number of pieces and the number of classes.

* `KneserMilnor.cutComplement B`, `KneserMilnor.cutPieces B`: the complement and its components.
* `KneserMilnor.finite_cutPieces`: there are finitely many pieces.
* `KneserMilnor.ncard_not_isTwoTrivial_le`: the pieces with double covers are boundedly many.
* `KneserMilnor.card_add_ncard_le`: the bound.
-/

open Set Filter Topology

noncomputable section

universe u

namespace KneserMilnor

/-- The group of order two, written multiplicatively. -/
private abbrev Z₂ : Type := Multiplicative (ZMod 2)

variable {X : Type u} [TopologicalSpace X] {S : Type*} [TopologicalSpace S] {ι : Type*}
  (B : ι → S × ℝ → X)

/-- The complement of the middle parts of the collars. -/
def cutComplement : Set X :=
  {x | ∀ i, x ∉ B i '' (univ ×ˢ Ioo (-1) 1)}

/-- The components of the complement of the middle parts of the collars. -/
def cutPieces : Set (Set X) :=
  {P | ∃ y ∈ cutComplement B, P = connectedComponentIn (cutComplement B) y}

/-- The complement of thinner middle parts, open when the collars are compact. -/
private def cutMargin : Set X :=
  {x | ∀ i, x ∉ B i '' (univ ×ˢ Icc (-1 / 2) (1 / 2))}

/-- The height to which the margin is collapsed. -/
private def pushOut (t : ℝ) : ℝ :=
  if 0 ≤ t then max t 1 else min t (-1)

open Classical in
/-- The collapse of the margin onto the complement. -/
private def collapse (x : X) : X :=
  if h : ∃ p : ι × S × ℝ, B p.1 p.2 = x then B h.choose.1 (h.choose.2.1, pushOut h.choose.2.2)
  else x

/-- The collapsed height has absolute value at least one. -/
private theorem one_le_abs_pushOut (t : ℝ) : 1 ≤ |pushOut t| := by
  unfold pushOut
  split_ifs
  · exact le_trans (le_max_right _ _) (le_abs_self _)
  · exact le_trans (le_neg.2 (min_le_right _ _)) (neg_le_abs _)

/-- Heights of absolute value at least one are fixed. -/
private theorem pushOut_eq_self {t : ℝ} (ht : 1 ≤ |t|) : pushOut t = t := by
  unfold pushOut
  split_ifs with h
  · rw [abs_of_nonneg h] at ht
    exact max_eq_left ht
  · rw [abs_of_neg (not_le.1 h)] at ht
    exact min_eq_left (by linarith)

/-- The collapse of heights is continuous away from zero. -/
private theorem continuousAt_pushOut {t : ℝ} (ht : t ≠ 0) : ContinuousAt pushOut t := by
  rcases lt_or_gt_of_ne ht with h | h
  · refine ((continuous_id.min (continuous_const (y := (-1 : ℝ)))).continuousAt (x := t)).congr ?_
    filter_upwards [Iio_mem_nhds h] with s hs
    simp [pushOut, not_le.2 (mem_Iio.1 hs)]
  · refine ((continuous_id.max (continuous_const (y := (1 : ℝ)))).continuousAt (x := t)).congr ?_
    filter_upwards [Ioi_mem_nhds h] with s hs
    simp [pushOut, (mem_Ioi.1 hs).le]

variable {B} (hB : ∀ i, IsOpenEmbedding (B i))
  (hdisj : Pairwise fun i j => Disjoint (range (B i)) (range (B j)))

include hB hdisj in
/-- The collars are jointly injective. -/
private theorem collar_eq_iff {i j : ι} {p q : S × ℝ} : B i p = B j q ↔ i = j ∧ p = q := by
  refine ⟨fun h => ?_, fun ⟨hij, hpq⟩ => hij ▸ hpq ▸ rfl⟩
  have hij : i = j := by
    by_contra hne
    exact Set.disjoint_left.1 (hdisj hne) (mem_range_self p) ⟨q, h.symm⟩
  subst hij
  exact ⟨rfl, (hB i).injective h⟩

include hB hdisj in
/-- A point of a collar is in the complement exactly when its height has absolute value at least
one. -/
theorem collar_mem_cutComplement {i : ι} {p : S × ℝ} :
    B i p ∈ cutComplement B ↔ 1 ≤ |p.2| := by
  refine ⟨fun h => ?_, fun h j ⟨q, hq, e⟩ => ?_⟩
  · by_contra hlt
    exact h i ⟨p, ⟨mem_univ _, abs_lt.1 (not_le.1 hlt)⟩, rfl⟩
  · obtain ⟨rfl, rfl⟩ := (collar_eq_iff hB hdisj).1 e
    exact absurd h (not_le.2 (abs_lt.2 hq.2))

include hB hdisj in
/-- A point of a collar is in the margin when its height has absolute value over one half. -/
private theorem collar_mem_cutMargin {i : ι} {p : S × ℝ} :
    B i p ∈ cutMargin B ↔ 1 / 2 < |p.2| := by
  refine ⟨fun h => ?_, fun h j ⟨q, hq, e⟩ => ?_⟩
  · by_contra hle
    rw [not_lt, abs_le] at hle
    exact h i ⟨p, ⟨mem_univ _, by constructor <;> linarith [hle.1, hle.2]⟩, rfl⟩
  · obtain ⟨rfl, rfl⟩ := (collar_eq_iff hB hdisj).1 e
    exact absurd h (not_lt.2 (abs_le.2 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩))

include hB hdisj in
/-- The collapse moves the points of a collar along it. -/
private theorem collapse_collar (i : ι) (p : S × ℝ) :
    collapse B (B i p) = B i (p.1, pushOut p.2) := by
  have h : ∃ q : ι × S × ℝ, B q.1 q.2 = B i p := ⟨(i, p), rfl⟩
  rw [collapse, dif_pos h]
  obtain ⟨h1, h2⟩ := (collar_eq_iff hB hdisj).1 h.choose_spec
  rw [h1, h2]

omit [TopologicalSpace X] [TopologicalSpace S] in
/-- The complement lies in the margin. -/
private theorem cutComplement_subset_cutMargin : cutComplement B ⊆ cutMargin B := by
  rintro x hx i ⟨q, hq, e⟩
  exact hx i ⟨q, ⟨mem_univ _, by linarith [hq.2.1], by linarith [hq.2.2]⟩, e⟩

include hB hdisj in
/-- The collapse has its values in the complement. -/
private theorem collapse_mem (x : X) : collapse B x ∈ cutComplement B := by
  by_cases h : ∃ p : ι × S × ℝ, B p.1 p.2 = x
  · obtain ⟨⟨i, p⟩, rfl⟩ := h
    rw [collapse_collar hB hdisj, collar_mem_cutComplement hB hdisj]
    exact one_le_abs_pushOut _
  · rw [collapse, dif_neg h]
    exact fun i ⟨q, _, e⟩ => h ⟨(i, q), e⟩

include hB hdisj in
/-- The collapse fixes the complement. -/
private theorem collapse_of_mem {x : X} (hx : x ∈ cutComplement B) : collapse B x = x := by
  by_cases h : ∃ p : ι × S × ℝ, B p.1 p.2 = x
  · obtain ⟨⟨i, p⟩, rfl⟩ := h
    rw [collapse_collar hB hdisj, pushOut_eq_self ((collar_mem_cutComplement hB hdisj).1 hx)]
  · rw [collapse, dif_neg h]

section Topology

variable [T2Space X] [CompactSpace S] [Finite ι]

include hB hdisj in
/-- The collapse is continuous on the margin. -/
private theorem continuousOn_collapse : ContinuousOn (collapse B) (cutMargin B) := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  by_cases h : ∃ p : ι × S × ℝ, B p.1 p.2 = x
  · obtain ⟨⟨i, p⟩, rfl⟩ := h
    change ContinuousAt (collapse B) (B i p)
    rw [← (hB i).continuousAt_iff]
    have he : collapse B ∘ B i = fun q => B i (q.1, pushOut q.2) :=
      funext fun q => collapse_collar hB hdisj i q
    rw [he]
    have hp : p.2 ≠ 0 := fun h0 => by
      have := (collar_mem_cutMargin hB hdisj).1 hx
      rw [h0, abs_zero] at this
      linarith
    exact (hB i).continuous.continuousAt.comp
      (continuous_fst.continuousAt.prodMk
        ((continuousAt_pushOut hp).comp continuous_snd.continuousAt))
  · have hK : IsClosed (⋃ i, B i '' (univ ×ˢ Icc (-1) 1)) :=
      (isCompact_iUnion fun i => (isCompact_univ.prod isCompact_Icc).image
        (hB i).continuous).isClosed
    have hxK : x ∉ ⋃ i, B i '' (univ ×ˢ Icc (-1) 1) := by
      simp only [mem_iUnion, not_exists]
      exact fun i ⟨q, _, e⟩ => h ⟨(i, q), e⟩
    refine continuousAt_id.congr ?_
    filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy
    refine (collapse_of_mem hB hdisj fun i ⟨q, hq, e⟩ => hy ?_).symm
    exact mem_iUnion.2 ⟨i, q, ⟨mem_univ _, Ioo_subset_Icc_self hq.2⟩, e⟩

omit [T2Space X] [CompactSpace S] [Finite ι] in
include hB in
/-- The complement of the middle parts is closed. -/
theorem isClosed_cutComplement : IsClosed (cutComplement B) := by
  have : cutComplement B = ⋂ i, (B i '' (univ ×ˢ Ioo (-1) 1))ᶜ := by
    ext x
    simp [cutComplement]
  rw [this]
  exact isClosed_iInter fun i =>
    ((hB i).isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).isClosed_compl

include hB in
/-- The margin is open. -/
private theorem isOpen_cutMargin : IsOpen (cutMargin B) := by
  have : cutMargin B = ⋂ i, (B i '' (univ ×ˢ Icc (-1 / 2) (1 / 2)))ᶜ := by
    ext x
    simp [cutMargin]
  rw [this]
  exact isOpen_iInter_of_finite fun i =>
    ((isCompact_univ.prod isCompact_Icc).image (hB i).continuous).isClosed.isOpen_compl

include hB hdisj in
/-- A component of the complement is the collapse of a component of the margin. -/
private theorem piece_eq_image {y : X} (hy : y ∈ cutComplement B) :
    connectedComponentIn (cutComplement B) y =
      collapse B '' connectedComponentIn (cutMargin B) y := by
  have hyU := cutComplement_subset_cutMargin hy
  refine Subset.antisymm (fun z hz => ?_) ?_
  · refine ⟨z, ?_, collapse_of_mem hB hdisj (connectedComponentIn_subset _ _ hz)⟩
    exact connectedComponentIn_mono y cutComplement_subset_cutMargin hz
  · exact (isPreconnected_connectedComponentIn.image _
      ((continuousOn_collapse hB hdisj).mono (connectedComponentIn_subset _ _)))
      |>.subset_connectedComponentIn
        ⟨y, mem_connectedComponentIn hyU, collapse_of_mem hB hdisj hy⟩
        (image_subset_iff.2 fun z _ => collapse_mem hB hdisj z)

include hB hdisj in
/-- There are finitely many pieces. -/
theorem finite_cutPieces [CompactSpace X] [LocallyPathConnectedSpace X] :
    (cutPieces B).Finite := by
  obtain ⟨t, ht⟩ := (isClosed_cutComplement hB).isCompact.elim_finite_subcover
    (fun y : cutComplement B => connectedComponentIn (cutMargin B) y)
    (fun y => (isOpen_cutMargin hB).connectedComponentIn)
    fun y hy => mem_iUnion.2
      ⟨⟨y, hy⟩, mem_connectedComponentIn (cutComplement_subset_cutMargin hy)⟩
  refine (t.finite_toSet.image fun y : cutComplement B =>
    connectedComponentIn (cutComplement B) (y : X)).subset ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (ht hz)
  refine ⟨y, hy, ?_⟩
  change connectedComponentIn (cutComplement B) (y : X) = _
  rw [piece_eq_image hB hdisj y.2, piece_eq_image hB hdisj hz, connectedComponentIn_eq hzy]

include hB hdisj in
/-- The pieces are path connected. -/
theorem isPathConnected_of_mem_cutPieces [LocallyPathConnectedSpace X] {P : Set X}
    (hP : P ∈ cutPieces B) : IsPathConnected P := by
  obtain ⟨y, hy, rfl⟩ := hP
  rw [piece_eq_image hB hdisj hy]
  refine IsPathConnected.image' ?_
    ((continuousOn_collapse hB hdisj).mono (connectedComponentIn_subset _ _))
  exact (isOpen_cutMargin hB).connectedComponentIn.isConnected_iff_isPathConnected.1
    (isConnected_connectedComponentIn_iff.2 (cutComplement_subset_cutMargin hy))

end Topology

omit [TopologicalSpace S] in
/-- A piece contains each connected subset of the complement that it meets. -/
theorem subset_of_mem_cutPieces {P : Set X} (hP : P ∈ cutPieces B) {C : Set X}
    (hC : IsPreconnected C) (hCY : C ⊆ cutComplement B) (hne : (C ∩ P).Nonempty) : C ⊆ P := by
  obtain ⟨y, -, rfl⟩ := hP
  obtain ⟨z, hzC, hzP⟩ := hne
  rw [connectedComponentIn_eq hzP]
  exact hC.subset_connectedComponentIn hzC hCY

/-! ### Transports from the double covers of the pieces -/

section Transport

/-- A path-connected space with a nontrivial homomorphism of a fundamental group to the group of
order two has a transport which is nontrivial on some loop. -/
private theorem exists_transport_ne_one {P : Type u} [TopologicalSpace P] [PathConnectedSpace P]
    {x : P} {ψ : FundamentalGroup P x →* Z₂} (hψ : ψ ≠ 1) :
    ∃ (τ : PathTransport P Z₂) (q : Path x x), τ.toFun q ≠ 1 := by
  let c : ∀ a : P, Path.Homotopic.Quotient x a := fun a =>
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x a)
  let val : Path.Homotopic.Quotient x x → Z₂ := fun g => ψ (FundamentalGroup.fromPath g)
  have hval : ∀ g g', val (g.trans g') = val g * val g' := fun g g' => by
    show ψ (FundamentalGroup.fromPath g' * FundamentalGroup.fromPath g) = _
    rw [map_mul, mul_comm]
  let τ : PathTransport P Z₂ :=
    { toFun := fun {a b} γ => val ((c a).trans ((Path.Homotopic.Quotient.mk γ).trans (c b).symm))
      map_trans := fun {a b d} γ γ' => by
        rw [← hval, Path.Homotopic.Quotient.mk_trans]
        congr 1
        simp only [Path.Homotopic.Quotient.trans_assoc]
        rw [← Path.Homotopic.Quotient.trans_assoc (c b).symm,
          Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
      map_homotopic := fun {a b γ γ'} h => by rw [Path.Homotopic.Quotient.eq.mpr h] }
  obtain ⟨g, hg⟩ : ∃ g, ψ g ≠ 1 := by
    by_contra! h
    exact hψ (MonoidHom.ext h)
  obtain ⟨q, hq⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
  refine ⟨τ, q, ?_⟩
  show val ((c x).trans ((Path.Homotopic.Quotient.mk q).trans (c x).symm)) ≠ 1
  have hone : val (c x) * val (c x).symm = 1 := by
    rw [← hval, Path.Homotopic.Quotient.trans_symm]
    exact ψ.map_one
  rw [hval, hval, mul_left_comm, hone, mul_one, hq]
  exact hg

open Classical in
/-- The values of a transport of a set on the paths inside it, and one on the other paths. -/
private def extendPath {P : Set X} (χ : PathTransport P Z₂) {a b : X} (γ : Path a b) : Z₂ :=
  if h : ∀ t, γ t ∈ P then χ.toFun (γ.subtypeMk h) else 1

end Transport

/-- The jump of a crossing transport at a collar which is counted, or is not. -/
private def jump (b : Bool) : Z₂ :=
  if b then Multiplicative.ofAdd 1 else 1

/-- The jump tells whether a collar is counted. -/
private theorem injective_jump : Function.Injective jump := by
  decide

/-- The sides of a collar in the margin, short of the full height of the middle part. -/
private def marginSide (B : ι → S × ℝ → X) (i : ι) (s : Bool) : Set (cutMargin B) :=
  Subtype.val ⁻¹' (B i '' (univ ×ˢ if s then Ioo (1 / 2) 1 else Ioo (-1) (-1 / 2)))

section Cut

variable [T2Space X] [CompactSpace S] [Finite ι]

include hB hdisj in
/-- The transports of the margin with prescribed double covers: for each choice of a set of pieces
with double covers there is one, which on one chosen loop in each of these pieces is nontrivial
exactly when the piece is chosen. -/
private theorem exists_marginTransport [LocallyPathConnectedSpace X] {Q : Set (Set X)}
    [Fintype Q] (hQ : Q ⊆ {P ∈ cutPieces B | ¬IsTwoTrivial P}) :
    ∃ σ : (Q → Bool) → PathTransport (cutMargin B) Z₂, ∀ P : Q,
      ∃ (a : cutMargin B) (γ : Path a a) (g : Z₂), g ≠ 1 ∧
        ∀ c, (σ c).toFun γ = if c P then g else 1 := by
  classical
  have hloop : ∀ P : Q, ∃ (χ : PathTransport (P : Set X) Z₂) (x : (P : Set X)) (q : Path x x),
      χ.toFun q ≠ 1 := by
    rintro ⟨P, hP⟩
    obtain ⟨x, hx⟩ := not_forall.1 (hQ hP).2
    obtain ⟨ψ, hψ⟩ : ∃ ψ : FundamentalGroup P x →* Z₂, ψ ≠ 1 := by
      by_contra! h
      exact hx ⟨fun a b => (h a).trans (h b).symm⟩
    have := isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_of_mem_cutPieces hB hdisj (hQ hP).1)
    obtain ⟨χ, q, hq⟩ := exists_transport_ne_one hψ
    exact ⟨χ, x, q, hq⟩
  choose χ x q hq using hloop
  let r : C(cutMargin B, X) :=
    ⟨fun z => collapse B z, (continuousOn_collapse hB hdisj).domRestrict⟩
  have hrY : ∀ z, r z ∈ cutComplement B := fun z => collapse_mem hB hdisj z
  let F : ∀ (c : Q → Bool) (P : Q) {a b : cutMargin B}, Path a b → Z₂ := fun c P _ _ γ =>
    if c P then extendPath (χ P) (γ.map r.continuous) else 1
  have hall : ∀ (P : Q) {a b : cutMargin B} (γ : Path a b), (∃ t, r (γ t) ∈ (P : Set X)) →
      ∀ t, (γ.map r.continuous) t ∈ (P : Set X) := fun P _ _ γ ⟨t, ht⟩ s =>
    subset_of_mem_cutPieces (hQ P.2).1 (isPreconnected_range (r.continuous.comp γ.continuous))
      (range_subset_iff.2 fun u => hrY _) ⟨_, ⟨t, rfl⟩, ht⟩ ⟨s, rfl⟩
  have htr : ∀ (c : Q → Bool) (P : Q) {a b d : cutMargin B} (γ : Path a b) (γ' : Path b d),
      F c P (γ.trans γ') = F c P γ * F c P γ' := by
    intro c P a b d γ γ'
    by_cases hc : c P
    swap
    · simp [F, hc]
    simp only [F, if_pos hc, Path.map_trans]
    unfold extendPath
    by_cases hb : r b ∈ (P : Set X)
    · have h1 := hall P γ ⟨1, by simpa using hb⟩
      have h2 := hall P γ' ⟨0, by simpa using hb⟩
      rw [dif_pos (Path.trans_mem h1 h2), dif_pos h1, dif_pos h2,
        Path.subtypeMk_trans (γ.map r.continuous) (γ'.map r.continuous) h1 h2, (χ P).map_trans]
    · have h1 : ¬∀ t, (γ.map r.continuous) t ∈ (P : Set X) := fun h => hb (by simpa using h 1)
      have h2 : ¬∀ t, (γ'.map r.continuous) t ∈ (P : Set X) := fun h => hb (by simpa using h 0)
      rw [dif_neg h1, dif_neg h2, dif_neg fun h => h1 (hall P γ ⟨0, by simpa using h 0⟩),
        one_mul]
  have hhom : ∀ (c : Q → Bool) (P : Q) {a b : cutMargin B} {γ γ' : Path a b}, γ.Homotopic γ' →
      F c P γ = F c P γ' := by
    intro c P a b γ γ' hγ
    by_cases hc : c P
    swap
    · simp [F, hc]
    simp only [F, if_pos hc, extendPath]
    by_cases ha : r a ∈ (P : Set X)
    · have h1 := hall P γ ⟨0, by simpa using ha⟩
      have h2 := hall P γ' ⟨0, by simpa using ha⟩
      rw [dif_pos h1, dif_pos h2]
      obtain ⟨G⟩ := hγ
      have hG : ∀ z, r (G z) ∈ (P : Set X) := fun z =>
        subset_of_mem_cutPieces (hQ P.2).1 (isPreconnected_range (r.continuous.comp G.continuous))
          (range_subset_iff.2 fun u => hrY _) ⟨r a, ⟨(0, 0), by simp⟩, ha⟩ ⟨z, rfl⟩
      exact (χ P).map_homotopic ⟨{
        toFun := fun z => ⟨r (G z), hG z⟩
        continuous_toFun := (r.continuous.comp G.continuous).subtype_mk hG
        map_zero_left := fun t => Subtype.ext (congrArg r (G.map_zero_left t))
        map_one_left := fun t => Subtype.ext (congrArg r (G.map_one_left t))
        prop' := fun t s hs => Subtype.ext (congrArg r (G.eq_fst t hs)) }⟩
    · rw [dif_neg fun h => ha (by simpa using h 0), dif_neg fun h => ha (by simpa using h 0)]
  refine ⟨fun c =>
    { toFun := fun γ => ∏ P : Q, F c P γ
      map_trans := fun γ γ' => by simp only [htr, Finset.prod_mul_distrib]
      map_homotopic := fun h => Finset.prod_congr rfl fun P _ => hhom c P h }, fun P => ?_⟩
  have hPY : (P : Set X) ⊆ cutComplement B := by
    obtain ⟨y, -, hy⟩ := (hQ P.2).1
    rw [hy]
    exact connectedComponentIn_subset _ _
  let i : C((P : Set X), cutMargin B) :=
    ⟨fun z => ⟨z, cutComplement_subset_cutMargin (hPY z.2)⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hri : ∀ z, r (i z) = (z : X) := fun z => collapse_of_mem hB hdisj (hPY z.2)
  have hP : ∀ t, (((q P).map i.continuous).map r.continuous) t ∈ (P : Set X) := fun t => by
    show r (i (q P t)) ∈ _
    rw [hri]
    exact (q P t).2
  refine ⟨i (x P), (q P).map i.continuous, (χ P).toFun (q P), hq P, fun c => ?_⟩
  show ∏ P' : Q, F c P' _ = _
  rw [Finset.prod_eq_single P (fun P' _ hne => ?_) (by simp)]
  · simp only [F, extendPath, dif_pos hP]
    split_ifs
    · exact PathTransport.toFun_congr _ _ _ fun t => Subtype.ext (hri _)
    · rfl
  · simp only [F, extendPath]
    split_ifs with hd hall'
    · obtain ⟨y, -, hy⟩ := (hQ P.2).1
      obtain ⟨y', -, hy'⟩ := (hQ P'.2).1
      refine absurd (Subtype.ext ?_) hne
      rw [hy, hy']
      exact (connectedComponentIn_eq (hy'.subset (hall' 0))).trans
        (connectedComponentIn_eq (hy.subset (hP 0))).symm
    · rfl
    · rfl

omit [Finite ι] [CompactSpace S] [T2Space X] in
include hB hdisj in
/-- A transport of the margin has a potential on each side of a collar. -/
private theorem exists_sidePotential [SimplyConnectedSpace S]
    (σ : PathTransport (cutMargin B) Z₂) (i : ι) (s : Bool) :
    ∃ u : cutMargin B → Z₂, σ.IsPotentialOn (marginSide B i s) u := by
  set J : Set ℝ := if s then Ioo (1 / 2) 1 else Ioo (-1) (-1 / 2)
  have hJ : Convex ℝ J ∧ J.Nonempty ∧ ∀ t ∈ J, 1 / 2 < |t| := by
    cases s
    · refine ⟨convex_Ioo _ _, ⟨-3 / 4, by norm_num, by norm_num⟩, fun t ht => ?_⟩
      exact lt_of_lt_of_le (by linarith [ht.2]) (neg_le_abs t)
    · refine ⟨convex_Ioo _ _, ⟨3 / 4, by norm_num, by norm_num⟩, fun t ht => ?_⟩
      exact lt_of_lt_of_le ht.1 (le_abs_self t)
  have : ContractibleSpace J := hJ.1.contractibleSpace hJ.2.1
  have : SimplyConnectedSpace (S × J) := SimplyConnectedSpace.prod
  let g : S × J → cutMargin B := fun p =>
    ⟨B i (p.1, p.2), (collar_mem_cutMargin hB hdisj).2 (hJ.2.2 _ p.2.2)⟩
  have hgi : IsEmbedding g := IsEmbedding.of_comp
    (((hB i).continuous.comp (continuous_id.prodMap continuous_subtype_val)).subtype_mk _)
    continuous_subtype_val ((hB i).isEmbedding.comp (IsEmbedding.id.prodMap .subtypeVal))
  have : SimplyConnectedSpace (range g) :=
    hgi.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨u, hu⟩ := σ.exists_isPotentialOn (range g)
  refine ⟨u, hu.mono ?_⟩
  rintro z ⟨⟨a, t⟩, ⟨-, ht⟩, hz⟩
  exact ⟨(a, ⟨t, ht⟩), Subtype.ext hz⟩

omit [CompactSpace S] in
include hB hdisj in
/-- A transport of the margin extends to the space with any jumps at the collars. -/
private theorem exists_crossingTransports [CompactSpace S] [SimplyConnectedSpace S]
    (σ : PathTransport (cutMargin B) Z₂) :
    ∃ τ : (ι → Bool) → PathTransport X Z₂,
      (∀ w, (τ w).comap ⟨Subtype.val, continuous_subtype_val⟩ = σ) ∧
      ∀ i (a : S), ∃ (γ : Path (B i (a, -3 / 4)) (B i (a, 3 / 4))) (v : Z₂),
        ∀ w, (τ w).toFun γ = v * jump (w i) := by
  classical
  choose u hu using exists_sidePotential hB hdisj σ
  let pot : (ι → Bool) → X → Z₂ := fun w z =>
    if h : (∃ p : ι × S × ℝ, B p.1 p.2 = z) ∧ z ∈ cutMargin B then
      (if 0 < h.1.choose.2.2 then u h.1.choose.1 true ⟨z, h.2⟩
        else u h.1.choose.1 false ⟨z, h.2⟩ * jump (w h.1.choose.1))
    else 1
  have hpot : ∀ w i (p : S × ℝ) (hU : B i p ∈ cutMargin B), pot w (B i p) =
      if 0 < p.2 then u i true ⟨_, hU⟩ else u i false ⟨_, hU⟩ * jump (w i) := by
    intro w i p hU
    have h : ∃ q : ι × S × ℝ, B q.1 q.2 = B i p := ⟨(i, p), rfl⟩
    obtain ⟨h1, h2⟩ := (collar_eq_iff hB hdisj).1 h.choose_spec
    simp only [pot, dif_pos (And.intro h hU), h1, h2]
  set V : Set X := ⋃ i, B i '' (univ ×ˢ Ioo (-1) 1)
  have hVo : IsOpen V := isOpen_iUnion fun i => (hB i).isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
  have hUV : cutMargin B ∪ V = univ := by
    refine eq_univ_of_forall fun z => ?_
    by_cases hz : z ∈ cutComplement B
    · exact .inl (cutComplement_subset_cutMargin hz)
    · simp only [cutComplement, mem_ofPred_eq, not_forall, not_not] at hz
      exact .inr (mem_iUnion.2 hz)
  have hside_open : ∀ i s, IsOpen (marginSide B i s) := fun i s =>
    ((hB i).isOpenMap _ (isOpen_univ.prod (by cases s <;> exact isOpen_Ioo))).preimage
      continuous_subtype_val
  have hpotU : ∀ w, σ.IsPotentialOn (⋃ k : ι × Bool, marginSide B k.1 k.2)
      (fun z => pot w z) := by
    intro w
    refine PathTransport.IsPotentialOn.iUnion (fun k => hside_open k.1 k.2) fun ⟨i, s⟩ => ?_
    cases s
    · refine ((hu i false).const_mul (jump (w i))).congr ?_
      rintro ⟨z, hz⟩ ⟨p, ⟨-, hp⟩, rfl⟩
      show _ = pot w (B i p)
      rw [hpot w i p hz, if_neg (by linarith [hp.2]), mul_comm]
    · refine (hu i true).congr ?_
      rintro ⟨z, hz⟩ ⟨p, ⟨-, hp⟩, rfl⟩
      show _ = pot w (B i p)
      rw [hpot w i p hz, if_pos (by linarith [hp.1])]
  have hglue : ∀ w : ι → Bool, ∃ τ : PathTransport X Z₂,
      τ.comap ⟨Subtype.val, continuous_subtype_val⟩ = σ ∧
        τ.comap ⟨Subtype.val, continuous_subtype_val⟩ =
          (PathTransport.trivial V Z₂).gauge fun z => pot w z := by
    intro w
    refine (PathTransport.existsUnique_of_isOpen_union (isOpen_cutMargin hB) hVo hUV σ _
      fun {a b} p hp hp' => ?_).exists
    rw [PathTransport.trivial_gauge_toFun]
    refine hpotU w _ fun t => ?_
    obtain ⟨i, q, hq, e⟩ := mem_iUnion.1 (hp' t)
    have hU : B i q ∈ cutMargin B := e ▸ hp t
    rw [collar_mem_cutMargin hB hdisj] at hU
    rcases lt_abs.1 hU with h | h
    · exact mem_iUnion.2 ⟨(i, true), q, ⟨mem_univ _, h, hq.2.2⟩, e⟩
    · exact mem_iUnion.2 ⟨(i, false), q, ⟨mem_univ _, hq.2.1, by linarith⟩, e⟩
  choose τ hτU hτV using hglue
  refine ⟨τ, hτU, fun i a => ?_⟩
  let γ : Path (B i (a, -3 / 4)) (B i (a, 3 / 4)) :=
    (Path.segment (-3 / 4 : ℝ) (3 / 4)).map ((hB i).continuous.comp (Continuous.prodMk_right a))
  have hγ : ∀ t, γ t ∈ V := fun t => by
    have hseg : Path.segment (-3 / 4 : ℝ) (3 / 4) t ∈ segment ℝ (-3 / 4 : ℝ) (3 / 4) := by
      rw [← Path.range_segment]; exact mem_range_self t
    rw [segment_eq_Icc (by norm_num)] at hseg
    exact mem_iUnion.2
      ⟨i, (a, _), ⟨mem_univ _, by linarith [hseg.1], by linarith [hseg.2]⟩, rfl⟩
  have hmar : ∀ {t : ℝ}, 1 / 2 < |t| → B i (a, t) ∈ cutMargin B := fun h =>
    (collar_mem_cutMargin hB hdisj).2 h
  have h34 : (1 : ℝ) / 2 < |(3 / 4 : ℝ)| ∧ (1 : ℝ) / 2 < |(-3 / 4 : ℝ)| := by norm_num
  refine ⟨γ, (u i false ⟨_, hmar h34.2⟩)⁻¹ * u i true ⟨_, hmar h34.1⟩, fun w => ?_⟩
  have e := congrArg (fun ρ : PathTransport V Z₂ => ρ.toFun (γ.subtypeMk hγ)) (hτV w)
  rw [PathTransport.trivial_gauge_toFun] at e
  refine ((τ w).toFun_congr γ ((γ.subtypeMk hγ).map continuous_subtype_val)
    fun _ => rfl).trans (e.trans ?_)
  show (pot w (B i (a, -3 / 4)))⁻¹ * pot w (B i (a, 3 / 4)) = _
  rw [hpot w i (a, 3 / 4) (hmar h34.1), hpot w i (a, -3 / 4) (hmar h34.2),
    if_pos (show (0 : ℝ) < 3 / 4 by norm_num), if_neg (show ¬(0 : ℝ) < -3 / 4 by norm_num),
    mul_inv, mul_right_comm]
  congr 1
  rw [inv_eq_iff_mul_eq_one]
  cases w i <;> decide

include hB hdisj in
/-- A point of a collar in the margin is joined there to every point of the piece at the end of
its height. -/
private theorem joined_margin_of_mem_piece [LocallyPathConnectedSpace X] {i : ι} {a : S} {t : ℝ}
    (ht : B i (a, t) ∈ cutMargin B) {z : X}
    (hz : z ∈ connectedComponentIn (cutComplement B) (B i (a, pushOut t)))
    (hz' : z ∈ cutMargin B) : Joined (⟨_, ht⟩ : cutMargin B) ⟨z, hz'⟩ := by
  have ht' := (collar_mem_cutMargin hB hdisj).1 ht
  have hseg : B i '' ({a} ×ˢ uIcc t (pushOut t)) ⊆ cutMargin B := by
    rintro _ ⟨⟨a', v⟩, ⟨-, hv⟩, rfl⟩
    rw [collar_mem_cutMargin hB hdisj]
    rcases lt_abs.1 ht' with h | h
    · rw [show pushOut t = max t 1 by simp [pushOut, show 0 ≤ t by linarith],
        uIcc_of_le (le_max_left _ _)] at hv
      exact lt_of_lt_of_le (lt_of_lt_of_le h hv.1) (le_abs_self _)
    · rw [show pushOut t = min t (-1) by simp [pushOut, show ¬(0 ≤ t) by linarith],
        uIcc_of_ge (min_le_left _ _)] at hv
      exact lt_of_lt_of_le (by linarith [hv.2]) (neg_le_abs _)
  have hyC : B i (a, pushOut t) ∈ connectedComponentIn (cutMargin B) (B i (a, t)) :=
    ((isPreconnected_singleton.prod isPreconnected_uIcc).image _
      (hB i).continuous.continuousOn).subset_connectedComponentIn
        ⟨(a, t), ⟨rfl, left_mem_uIcc⟩, rfl⟩ hseg ⟨(a, pushOut t), ⟨rfl, right_mem_uIcc⟩, rfl⟩
  have hzC : z ∈ connectedComponentIn (cutMargin B) (B i (a, t)) := by
    rw [connectedComponentIn_eq hyC]
    exact connectedComponentIn_mono _ cutComplement_subset_cutMargin hz
  exact (((isOpen_cutMargin hB).connectedComponentIn.isConnected_iff_isPathConnected.1
    (isConnected_connectedComponentIn_iff.2 ht)).joinedIn _
      (mem_connectedComponentIn ht) _ hzC).mono (connectedComponentIn_subset _ _) |>.joined_subtype

end Cut

omit [TopologicalSpace S] in
/-- Transports of the margin with prescribed double covers which differ by a gauge transformation
have the same choice. -/
private theorem eq_of_gauge {Q : Set (Set X)} {σ : (Q → Bool) → PathTransport (cutMargin B) Z₂}
    (hloop : ∀ P : Q, ∃ (a : cutMargin B) (γ : Path a a) (g : Z₂), g ≠ 1 ∧
      ∀ c, (σ c).toFun γ = if c P then g else 1)
    {c c' : Q → Bool} {k : X → Z₂} (hσ : ∀ {a b : cutMargin B} (γ : Path a b),
      (σ c').toFun γ = (k a)⁻¹ * (σ c).toFun γ * k b) : c = c' := by
  funext P
  obtain ⟨a, γ, g, hg, hval⟩ := hloop P
  have h : (σ c').toFun γ = (σ c).toFun γ := by
    rw [hσ γ, mul_comm (k _)⁻¹, inv_mul_cancel_right]
  rw [hval, hval] at h
  cases hc : c P <;> cases hc' : c' P <;> simp [hc, hc'] at h ⊢
  · exact hg h
  · exact hg h.symm

include hB hdisj in
/-- **Pieces with double covers.**  When a finite type `κ` separates the transports with values
in the group of order two up to gauge, at most as many pieces as elements of `κ` have a double
cover. -/
theorem ncard_not_isTwoTrivial_le [T2Space X] [CompactSpace X] [LocallyPathConnectedSpace X]
    [CompactSpace S] [SimplyConnectedSpace S] [Finite ι] {κ : Type*} [Finite κ]
    (T : PathTransport X Z₂ → κ) (hT : ∀ τ τ', T τ = T τ' → ∃ h, τ' = τ.gauge h) :
    {P ∈ cutPieces B | ¬IsTwoTrivial P}.ncard ≤ Nat.card κ := by
  classical
  set Q : Set (Set X) := {P ∈ cutPieces B | ¬IsTwoTrivial P}
  have : Fintype Q := ((finite_cutPieces hB hdisj).subset fun P hP => hP.1).fintype
  obtain ⟨σ, hσloop⟩ := exists_marginTransport hB hdisj (Q := Q) Subset.rfl
  choose τ hτU hτarc using fun c => exists_crossingTransports hB hdisj (σ c)
  have hinj : Function.Injective fun c : Q → Bool => T (τ c fun _ => false) := by
    intro c c' he
    obtain ⟨k, hk⟩ := hT _ _ he
    refine eq_of_gauge hσloop (k := k) fun γ => ?_
    rw [← hτU c' fun _ => false, ← hτU c fun _ => false, hk]
    rfl
  have hcard := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    Nat.card_coe_set_eq] at hcard
  exact le_of_lt (lt_of_lt_of_le Nat.lt_two_pow_self hcard)

include hB hdisj in
/-- **Collars and double covers of pieces.**  When a finite type `κ` separates the transports with
values in the group of order two up to gauge, the collars and the pieces with a double cover are
together at most as many as the pieces and the elements of `κ`. -/
theorem card_add_ncard_le [T2Space X] [CompactSpace X] [LocallyPathConnectedSpace X]
    [CompactSpace S] [SimplyConnectedSpace S] [Fintype ι] {κ : Type*} [Finite κ]
    (T : PathTransport X Z₂ → κ) (hT : ∀ τ τ', T τ = T τ' → ∃ h, τ' = τ.gauge h) :
    Fintype.card ι + {P ∈ cutPieces B | ¬IsTwoTrivial P}.ncard ≤
      (cutPieces B).ncard + Nat.card κ := by
  classical
  have hfin := finite_cutPieces hB hdisj
  set Q : Set (Set X) := {P ∈ cutPieces B | ¬IsTwoTrivial P}
  have : Fintype Q := (hfin.subset fun P hP => hP.1).fintype
  have : Fintype (cutPieces B) := hfin.fintype
  obtain ⟨σ, hσloop⟩ := exists_marginTransport hB hdisj (Q := Q) Subset.rfl
  choose τ hτU hτarc using fun c => exists_crossingTransports hB hdisj (σ c)
  have : Nonempty (PathTransport X Z₂) := ⟨PathTransport.trivial X Z₂⟩
  have hbase : ∀ p : (ι → Bool) × (Q → Bool),
      ∃ h, τ p.2 p.1 = (Function.invFun T (T (τ p.2 p.1))).gauge h := fun p =>
    hT _ _ (Function.invFun_eq ⟨_, rfl⟩)
  choose h₀ hh₀ using hbase
  let rep : cutPieces B → X := fun P => P.2.choose
  let Φ : (ι → Bool) × (Q → Bool) → κ × (cutPieces B → Z₂) := fun p =>
    (T (τ p.2 p.1), fun P => h₀ p (rep P))
  have hinj : Function.Injective Φ := by
    rintro ⟨w, c⟩ ⟨w', c'⟩ he
    obtain ⟨hTe, hre⟩ := Prod.mk.inj he
    let k : X → Z₂ := fun z => (h₀ (w, c) z)⁻¹ * h₀ (w', c') z
    have hk : τ c' w' = (τ c w).gauge k := by
      rw [hh₀ (w', c'), hh₀ (w, c)]
      simp only
      rw [hTe, PathTransport.gauge_gauge]
      congr 1
      funext z
      simp [k]
    have hσ : ∀ {a b : cutMargin B} (γ : Path a b),
        (σ c').toFun γ = (k a)⁻¹ * (σ c).toFun γ * k b := by
      intro a b γ
      rw [← hτU c' w', ← hτU c w, hk]
      rfl
    have hcc : c = c' := eq_of_gauge hσloop hσ
    subst hcc
    refine Prod.ext (funext fun i => injective_jump ?_) rfl
    obtain ⟨a⟩ := (inferInstance : Nonempty S)
    have hk1 : ∀ t : ℝ, 1 / 2 < |t| → k (B i (a, t)) = 1 := by
      intro t ht
      have hU := (collar_mem_cutMargin hB hdisj (i := i) (p := (a, t))).2 ht
      set P : cutPieces B := ⟨_, B i (a, pushOut t),
        (collar_mem_cutComplement hB hdisj).2 (one_le_abs_pushOut t), rfl⟩
      have hrep : rep P ∈ cutComplement B ∧ connectedComponentIn (cutComplement B)
          (B i (a, pushOut t)) = connectedComponentIn (cutComplement B) (rep P) :=
        P.2.choose_spec
      obtain ⟨γ⟩ := joined_margin_of_mem_piece hB hdisj hU
        (hrep.2 ▸ mem_connectedComponentIn hrep.1) (cutComplement_subset_cutMargin hrep.1)
      have h := hσ γ
      rw [mul_comm (k _)⁻¹, mul_assoc, left_eq_mul, inv_mul_eq_one] at h
      rw [h]
      show (h₀ (w, c) (rep P))⁻¹ * h₀ (w', c) (rep P) = 1
      rw [inv_mul_eq_one]
      exact congrFun hre P
    obtain ⟨γ, v, hv⟩ := hτarc c i a
    have e : (τ c w').toFun γ = (τ c w).toFun γ := by
      rw [hk, PathTransport.gauge_toFun, hk1 _ (by norm_num), hk1 _ (by norm_num), inv_one,
        one_mul, mul_one]
    rw [hv, hv] at e
    exact (mul_left_cancel e).symm
  have hcard := Nat.card_le_card_of_injective Φ hinj
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fun,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, Nat.card_eq_fintype_card (α := ι),
    show Nat.card Z₂ = 2 from Nat.card_zmod 2, ← pow_add, Nat.card_coe_set_eq,
    Nat.card_coe_set_eq] at hcard
  have hlt : Nat.card κ * 2 ^ (cutPieces B).ncard <
      2 ^ ((cutPieces B).ncard + Nat.card κ + 1) := by
    calc Nat.card κ * 2 ^ (cutPieces B).ncard < 2 ^ Nat.card κ * 2 ^ (cutPieces B).ncard :=
          Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
      _ ≤ 2 ^ ((cutPieces B).ncard + Nat.card κ + 1) := by
          rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
  have := (Nat.pow_lt_pow_iff_right one_lt_two).1 (lt_of_le_of_lt hcard hlt)
  omega

end KneserMilnor
