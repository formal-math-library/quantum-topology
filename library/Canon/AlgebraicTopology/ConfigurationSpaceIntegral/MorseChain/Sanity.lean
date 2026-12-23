import Canon.AlgebraicTopology.ConfigurationSpaceIntegral.MorseChain
import Canon.Lemmas.ComplementaryLemmas.SeparatedPaths.Point
import Canon.Lemmas.ComplementaryLemmas.SeparatedPaths.VerticalEnds
import Mathlib.Analysis.Calculus.MeanValue

open Bundle Manifold ExtendedMorseComplex

noncomputable section

namespace MorseChainSanity

section OnePoint

variable {B F : Type*} {E : B → Type*}

/-- A point of `E` is a finite point of `E^∞`: it is not on `ℓ∞`. -/
theorem toOnePoint_not_mem_ellInfinity (x : TotalSpace F E) :
    x.toOnePoint ∉ ellInfinity F E :=
  fun hx ↦ OnePoint.coe_ne_infty _ hx

end OnePoint

section Chains

variable {EB HB B F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  [TopologicalSpace B] [ChartedSpace HB B] (J : ModelWithCorners ℝ EB HB)
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  {EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  (I : ModelWithCorners ℝ EX HX) {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]

/-- A chain extending a map out of the empty space has empty domain (its open part is dense). -/
theorem extending_isEmpty_carrier {Y S : Type*} [IsEmpty S] (pos : X → Y) (ev : S → Y) (n : ℕ)
    (c : OrientedCornerMap.Extending I pos ev n) : IsEmpty c.toMap.carrier :=
  ⟨fun x ↦ (c.dense_openPart.nonempty_iff.2 ⟨x⟩).elim fun y hy ↦ isEmptyElim (c.equiv ⟨y, hy⟩)⟩

/-- The open part of `M(ξ)` maps off the extended diagonal `Δ̂_E`. -/
theorem flowLineChain_not_mem_extendedDiagonal (ξ : TotalSpace F E → F)
    (pos : X → (TotalSpace (OnePoint F) fun b ↦ OnePoint (E b)) ×
      (TotalSpace (OnePoint F) fun b ↦ OnePoint (E b))) (n : ℕ) (c : FlowLineChain I ξ pos n)
    (u : c.openPart) : pos (c.toMap.toFun u) ∉ extendedDiagonal F E := by
  rw [c.pos_toFun]; exact (c.equiv u).2.2

/-- The open part of `M(ξ)` maps to pairs in one fibre (vertical flow-lines). -/
theorem flowLineChain_proj_eq (ξ : TotalSpace F E → F)
    (pos : X → (TotalSpace (OnePoint F) fun b ↦ OnePoint (E b)) ×
      (TotalSpace (OnePoint F) fun b ↦ OnePoint (E b))) (n : ℕ) (c : FlowLineChain I ξ pos n)
    (u : c.openPart) : (pos (c.toMap.toFun u)).1.proj = (pos (c.toMap.toFun u)).2.proj := by
  rw [c.pos_toFun]; exact (c.equiv u).2.1.1

variable (f : TotalSpace F E → ℝ) (ξ : TotalSpace F E → F) (h : B → ℝ)
  (η : (b : B) → TangentSpace J b) (p q : Set (TotalSpace F E)) (b₀ : B)

/-- A point of `H⁰_pq(ξ, η)` is a Z-path from `p` and an inverse Z-path to `q` (not swapped). -/
theorem separatedPathSpace_mem {z} (hz : z ∈ separatedPathSpace J f ξ h η p q b₀) :
    z.2.1.1 ∈ p ∧ z.1.1.1 ∈ q :=
  ⟨hz.2.1.1, hz.1.1⟩

/-- With no critical locus `p` (or `q`), `H⁰_pq(ξ, η)` is empty. -/
theorem separatedPathSpace_empty :
    separatedPathSpace J f ξ h η ∅ q b₀ = ∅ ∧ separatedPathSpace J f ξ h η p ∅ b₀ = ∅ :=
  ⟨Set.eq_empty_of_forall_notMem fun _ hz ↦ hz.2.1.1,
    Set.eq_empty_of_forall_notMem fun _ hz ↦ hz.1.1⟩

open ComplementaryLemmas in
/-- Take the function `w³/3 - w²/2` on the fibres of the trivial line bundle over the line, `p` its
section of maxima and `q` its section of minima. Two points over `b < a` are the free ends of
exactly one point of `H⁰_pq(ξ, η)`, if the first flows to `q` and the second comes from `p`. -/
theorem existsUnique_separatedPath {a b u w : ℝ} (hab : b < a) (hu : 0 < u) (hw : w < 1) :
    ∃! z, z ∈ separatedPathSpace 𝓘(ℝ) cubic cubicField id (fun _ ↦ (1 : ℝ)) {x | (x.2 : ℝ) = 0}
      {x | (x.2 : ℝ) = 1} a ∧ z.1.1.2 = ⟨b, u⟩ ∧ z.2.1.2 = ⟨b, w⟩ := by
  refine ⟨(ZPathSpace.mk _ (negCubicZPath hab (fun _ _ ↦ one_pos) hu.le),
    ZPathSpace.mk _ (cubicZPath hab (fun _ _ ↦ one_pos) hw.le)),
    ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩, ?_⟩
  rintro ⟨c, c'⟩ ⟨⟨⟨hx₂, hx₁⟩, ⟨hx₂', hx₁'⟩, -⟩, hy, hy'⟩
  obtain ⟨γ, hγ, h₀, h₁⟩ := exists_mk_eq_verticalEnds c
  obtain ⟨γ', hγ', h₀', h₁'⟩ := exists_mk_eq_verticalEnds c'
  obtain ⟨⟨⟨x₁, x₂⟩, y⟩, c⟩ := c
  obtain ⟨⟨⟨x₁', x₂'⟩, y'⟩, c'⟩ := c'
  change x₂ = 1 at hx₂
  change x₁ = a at hx₁
  change x₂' = 0 at hx₂'
  change x₁' = a at hx₁'
  change y = _ at hy
  change y' = _ at hy'
  subst hx₁ hx₂ hx₁' hx₂' hy hy'
  exact Prod.ext
    (hγ.symm.trans (mk_eq_mk_of_equivalent (equivalent_neg_cubic rfl hu hab.ne' γ _ h₀ h₁ rfl rfl)))
    (hγ'.symm.trans (mk_eq_mk_of_equivalent (equivalent_cubic rfl hw hab.ne' γ' _ h₀' h₁' rfl rfl)))

open ComplementaryLemmas in
/-- For this function no point of `H⁰_pq(ξ, η)` has its two free ends in different fibres. -/
theorem proj_eq_of_separatedPath {a b b' u w : ℝ} : ∀ z ∈ separatedPathSpace 𝓘(ℝ) cubic
    cubicField id (fun _ ↦ (1 : ℝ)) {x | (x.2 : ℝ) = 0} {x | (x.2 : ℝ) = 1} a,
      z.1.1.2 = ⟨b, u⟩ → z.2.1.2 = ⟨b', w⟩ → b = b' := fun _ hz h h' ↦
  (congrArg TotalSpace.proj h).symm.trans (hz.2.2.trans (congrArg TotalSpace.proj h'))

/-- Over a constant `σ ≡ b`, the end `ev₂ γ` of every point of `H⁰_pq(ξ, η)_σ` lies over `b`. -/
theorem separatedPathPullback_const_end {D : Type*} (b : B) {w}
    (hw : w ∈ separatedPathPullback J (fun _ : D ↦ b) f ξ h η p q b₀) :
    w.2.2.1.2.proj = b :=
  hw.2.symm

/-- Over a constant `σ ≡ b`, the start `ev₁ γ'` of every point of `H⁰_pq(ξ, η)_σ` lies over `b`. -/
theorem separatedPathPullback_const_start {D : Type*} (b : B) {w}
    (hw : w ∈ separatedPathPullback J (fun _ : D ↦ b) f ξ h η p q b₀) :
    w.2.1.1.2.proj = b :=
  hw.1.2.2.trans hw.2.symm

end Chains

section Orientation

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] (o : Orientation ℝ V ι)

/-- The segment `id : [0, 1] → ℝ`. -/
def unitSeg : PathSegment ℝ := ⟨0, 1, id⟩

/-- The segment `id : [0, 0] → ℝ` (constant). -/
def pointSeg : PathSegment ℝ := ⟨0, 0, id⟩

/-- The segment `id : [0, 2] → ℝ` (told apart from `unitSeg` by `ε`). -/
def twoSeg : PathSegment ℝ := ⟨0, 2, id⟩

/-- No i/i-segment before the terminal one: the orientation is the tail's, whatever `ε` is. -/
theorem segmentOrientation_terminal :
    ZPath.segmentOrientation (n := 1) (fun _ ↦ unitSeg) (fun _ ↦ true) (fun _ ↦ -1) {0} o =
      o := by
  simp [ZPath.segmentOrientation]

/-- One i/i-segment of sign `-1` before the tail reverses the orientation. -/
theorem segmentOrientation_neg :
    ZPath.segmentOrientation (n := 2) (fun _ ↦ unitSeg) (fun _ ↦ true) (fun _ ↦ -1) {1} o =
      -o := by
  simp [ZPath.segmentOrientation, unitSeg]

/-- A constant vertical segment is not an i/i-intersection and does not contribute a sign. -/
theorem segmentOrientation_constant :
    ZPath.segmentOrientation (n := 2) (fun _ ↦ pointSeg) (fun _ ↦ true) (fun _ ↦ -1) {1} o =
      o := by
  simp [ZPath.segmentOrientation, pointSeg]

variable {W NM NK NL ιV ιM ιK ιL : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup NM]
  [Module ℝ NM] [AddCommGroup NK] [Module ℝ NK] [AddCommGroup NL] [Module ℝ NL] [Fintype ιV]
  [DecidableEq ιV] [Fintype ιM] [DecidableEq ιM] [Fintype ιK] [DecidableEq ιK] [Fintype ιL]
  [DecidableEq ιL] (bM : Module.Basis ιM ℝ NM) (bK : Module.Basis ιK ℝ NK)
  (bL : Module.Basis ιL ℝ NL)

/-- Reversing `o*_E(K)` (one vector of its positive basis negated) reverses `o*(τ, τ')` (3.8). -/
theorem stratumCoorientation_neg (i : ιK) :
    ZPath.stratumCoorientation bM (bK.unitsSMul (Function.update 1 i (-1))) bL =
      -ZPath.stratumCoorientation bM bK bL := by
  rw [ZPath.stratumCoorientation, ZPath.stratumCoorientation,
    ← Module.Basis.orientation_neg_single _ (Sum.inr (Sum.inl i))]
  congr 1
  refine Module.Basis.eq_of_apply_eq fun j ↦ ?_
  rcases j with a | a | a
  · simp [Module.Basis.unitsSMul_apply]
  · by_cases ha : a = i
    · subst ha; simp [Module.Basis.unitsSMul_apply]
    · simp [Module.Basis.unitsSMul_apply, Function.update_of_ne ha]
  · simp [Module.Basis.unitsSMul_apply]

/-- If the ambient orientation is `o_V ∧ o*_{U×V}(M₂(η)) ∧ o*_E(K) ∧ o*_E(L)`, the Hodge-star
identification of the coorientation (3.8) gives back `o(τ, τ') = o_V`. -/
theorem hodgeOrientation_stratumCoorientation (e : W ≃ₗ[ℝ] V × NM × NK × NL)
    (bV : Module.Basis ιV ℝ V) :
    ZPath.hodgeOrientation ((bV.prod (bM.prod (bK.prod bL))).map e.symm).orientation e
      (ZPath.stratumCoorientation bM bK bL) bV (bM.prod (bK.prod bL)) = bV.orientation := by
  simp [ZPath.hodgeOrientation, ZPath.stratumCoorientation]

/-- A Z-path `τ`, horizontal, `τ'` (3.11.2, no `i/i`-segment before `τ`): its orientation is
`o(τ, τ')`, whatever the sign `ε(τ)` is (the three tail segments carry no `ε`). -/
theorem degenerateOrientation_tail (oW : Orientation ℝ W (ιV ⊕ ιM ⊕ ιK ⊕ ιL))
    (e : W ≃ₗ[ℝ] V × NM × NK × NL) (bV : Module.Basis ιV ℝ V) :
    ZPath.degenerateOrientation (n := 3) (fun _ ↦ unitSeg) ![true, false, true] (fun _ ↦ -1) oW e
      bV bM bK bL 0 =
      ZPath.hodgeOrientation oW e (ZPath.stratumCoorientation bM bK bL) bV
        (bM.prod (bK.prod bL)) := by
  simp [ZPath.degenerateOrientation, ZPath.segmentOrientation, Fin.prod_univ_three]

/-- A Z-path `τ`, horizontal, `σ`, horizontal, `τ'` (3.11.2, the i/i-intersection `σ` between `τ`
and `τ'`), `ε(τ) = 1`, `ε(σ) = -1`: `σ` is counted and `τ` is not, so its orientation is
`-o(τ, τ')`. -/
theorem degenerateOrientation_between (oW : Orientation ℝ W (ιV ⊕ ιM ⊕ ιK ⊕ ιL))
    (e : W ≃ₗ[ℝ] V × NM × NK × NL) (bV : Module.Basis ιV ℝ V) :
    ZPath.degenerateOrientation (n := 5) ![unitSeg, unitSeg, twoSeg, unitSeg, unitSeg]
      ![true, false, true, false, true] (fun s ↦ if s.hi = 2 then -1 else 1) oW e bV bM bK bL
      0 =
      -ZPath.hodgeOrientation oW e (ZPath.stratumCoorientation bM bK bL) bV
        (bM.prod (bK.prod bL)) := by
  simp [ZPath.degenerateOrientation, ZPath.segmentOrientation, Fin.prod_univ_five, unitSeg,
    twoSeg]

end Orientation

section Extended

/-- `ℓ₋∞` is the only adjoined generator in degree 0 and `ℓ₊∞` the only one in degree 4; no
other degree gets one (with no critical points, `C^*` is `ℤ` in degrees 0 and 4, `H_*(S⁴)`). -/
theorem infinityGenerator_degrees :
    Fintype.card {e : InfinityGenerator // e.degree = 0} = 1 ∧
      Fintype.card {e : InfinityGenerator // e.degree = 4} = 1 ∧
      ∀ k, k ≠ 0 → k ≠ 4 → IsEmpty {e : InfinityGenerator // e.degree = k} :=
  ⟨by decide, by decide, fun k h0 h4 ↦
    ⟨fun ⟨e, he⟩ ↦ by cases e <;> simp_all [InfinityGenerator.degree]⟩⟩

variable {P : ℕ → Type*} [∀ k, Fintype (P k)] (d : ∀ k, P (k + 1) → P k → ℤ) (a : P 1 → ℤ)
  (b : P 3 → ℤ)

/-- Off the adjoined generators `∂` is the Morse differential: `⟨∂p, q⟩ = #M'_pq`. -/
theorem boundary_inl_inl (k : ℕ) (p : P (k + 1)) (q : P k) :
    boundary d a b k (Finsupp.single (Sum.inl p) 1) (Sum.inl q) = d k p q := by
  simp [boundary, incidence]

/-- The coefficient of `ℓ₋∞` in `∂p`, `|p| = 1`, is `+#M'_{p∞}`. -/
theorem boundary_minusInfinity (p : P 1) :
    boundary d a b 0 (Finsupp.single (Sum.inl p) 1) (Sum.inr ⟨.minus, rfl⟩) = a p := by
  simp only [boundary, Finsupp.linearCombination_single, one_smul]
  rfl

/-- The coefficient of `q ∈ P₃` in `∂ℓ₊∞` is `+#M'_{∞q}`. -/
theorem boundary_plusInfinity (q : P 3) :
    boundary d a b 3 (Finsupp.single (Sum.inr ⟨.plus, rfl⟩) 1) (Sum.inl q) = b q := by
  simp only [boundary, Finsupp.linearCombination_single, one_smul]
  rfl

variable (g : ∀ k, (P k →₀ ℤ) →ₗ[ℤ] (P (k + 1) →₀ ℤ))

omit [∀ k, Fintype (P k)] in
/-- `ḡ` agrees with `g` on the Morse generators. -/
theorem propagator_inl (k : ℕ) (p : P k) (p' : P (k + 1)) :
    propagator g k (Finsupp.single (Sum.inl p) 1) (Sum.inl p') = g k (Finsupp.single p 1) p' := by
  simp [propagator, Finsupp.mapDomain_apply Sum.inl_injective]

omit [∀ k, Fintype (P k)] in
/-- `ḡ` kills the adjoined generators (`ḡ(ℓ₋∞) = 0`). -/
theorem propagator_inr (k : ℕ) (e : {e : InfinityGenerator // e.degree = k}) :
    propagator g k (Finsupp.single (Sum.inr e) 1) = 0 := by
  simp [propagator]

omit [∀ k, Fintype (P k)] in
/-- `Tr_ḡ(τ ⊗ q ⊗ p) = -⟨ḡ q, p⟩ τ`. -/
theorem trace_apply {M : Type*} [AddCommGroup M] (k : ℕ) (τ : M) (q : P k) (p : P (k + 1)) :
    trace g M k (Finsupp.single (Sum.inl q) 1) (Finsupp.single (Sum.inl p) 1) τ =
      -(g k (Finsupp.single q 1) p) • τ := by
  simp only [trace, LinearMap.compr₂_apply, LinearMap.lsmul_apply, LinearMap.neg_apply,
    LinearMap.comp_apply, LinearMap.flip_apply, Finsupp.linearCombination_single, one_smul,
    Finsupp.lapply_apply, propagator, Sum.elim_inl, Finsupp.mapDomain_apply Sum.inl_injective]

omit [∀ k, Fintype (P k)] in
/-- `Tr_ḡ` vanishes when either argument is an adjoined generator: `ḡ(ℓ±∞) = 0`, and `ḡ` lands
in the Morse part, so it pairs to `0` with `ℓ±∞`. -/
theorem trace_inr {M : Type*} [AddCommGroup M] (k : ℕ) (τ : M) (x : Chains P k)
    (y : Chains P (k + 1)) (e : {e : InfinityGenerator // e.degree = k})
    (e' : {e : InfinityGenerator // e.degree = k + 1}) :
    trace g M k (Finsupp.single (Sum.inr e) 1) y τ = 0 ∧
      trace g M k x (Finsupp.single (Sum.inr e') 1) τ = 0 := by
  have hx : propagator g k x (Sum.inr e') = 0 := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x x' hx hx' => simp [hx, hx']
    | single j a =>
      rcases j with p | e''
      · simp [propagator, Finsupp.mapDomain_of_notMem_range]
      · simp [propagator]
  constructor
  · simp [trace, propagator_inr]
  · simp [trace, hx]

/-- With `H⁰_pq(ξ,η)_σ = 0` for all `p, q`, `θ⁰(ξ, η) = M⁰(ξ)`. -/
theorem thetaZero_zero {M : Type*} [AddCommGroup M] (M0 : M) :
    thetaZero g M0 (fun _ _ _ ↦ (0 : M)) = M0 := by
  simp [thetaZero]

/-- `θ⁰(ξ, η) = M⁰(ξ) - Σ_{|p| = |q| + 1} ⟨g q, p⟩ H⁰_pq(ξ, η)_σ`. -/
theorem thetaZero_eq {M : Type*} [AddCommGroup M] (M0 : M) (H : ∀ k, P (k + 1) → P k → M) :
    thetaZero g M0 H = M0 - ∑ k ∈ Finset.range 4, ∑ q : P k, ∑ p : P (k + 1),
      g k (Finsupp.single q 1) p • H k p q := by
  simp only [thetaZero, trace_apply, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]

end Extended

namespace Prep

open Set Filter
open scoped Topology ContDiff

/-- The coordinate of the quadrant `[0, ∞) ⊆ ℝ¹`. -/
theorem continuous_coord : Continuous fun v : EuclideanQuadrant 1 ↦ v.val 0 :=
  (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val

/-- A coordinate of the quadrant `[0, ∞)² ⊆ ℝ²`. -/
theorem continuous_quadrant_coord (i : Fin 2) :
    Continuous fun v : EuclideanQuadrant 2 ↦ v.val i :=
  (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val

/-- The closed unit interval, as a type carrying its quadrant atlas (a synonym of `Icc 0 1`). -/
def UnitInterval : Type := Icc (0 : ℝ) 1

instance : TopologicalSpace UnitInterval := inferInstanceAs (TopologicalSpace (Icc (0 : ℝ) 1))

instance : CompactSpace UnitInterval := inferInstanceAs (CompactSpace (Icc (0 : ℝ) 1))

instance : T2Space UnitInterval := inferInstanceAs (T2Space (Icc (0 : ℝ) 1))

/-- The coordinate of a point of the unit interval. -/
def UnitInterval.val (z : UnitInterval) : ℝ := Subtype.val (p := fun x ↦ x ∈ Icc (0 : ℝ) 1) z

theorem UnitInterval.mem (z : UnitInterval) : z.val ∈ Icc (0 : ℝ) 1 :=
  Subtype.prop (p := fun x ↦ x ∈ Icc (0 : ℝ) 1) z

theorem UnitInterval.continuous_val : Continuous UnitInterval.val := continuous_subtype_val

/-- The point of the unit interval with coordinate `t`. -/
def UnitInterval.mk (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : UnitInterval := ⟨t, ht⟩

@[simp] theorem UnitInterval.val_mk (t : ℝ) (ht) : (UnitInterval.mk t ht).val = t := rfl

theorem UnitInterval.ext {z w : UnitInterval} (h : z.val = w.val) : z = w := Subtype.ext h

/-- The left chart `[0, 1) → [0, 1)`, `z ↦ z`. -/
def leftChart : OpenPartialHomeomorph UnitInterval (EuclideanQuadrant 1) where
  source := {z | z.val < 1}
  target := {v | v.val 0 < 1}
  toFun z := ⟨WithLp.toLp 2 fun _ ↦ z.val, fun _ ↦ z.mem.1⟩
  invFun v := .mk (min (v.val 0) 1) ⟨le_min (v.2 0) zero_le_one, min_le_right _ _⟩
  map_source' z hz := hz
  map_target' v hv := by
    show min (v.val 0) 1 < 1
    exact min_lt_iff.2 (Or.inl hv)
  left_inv' z hz := UnitInterval.ext (by simp [min_eq_left z.mem.2])
  right_inv' v hv := by
    apply Subtype.ext
    ext i
    rw [Subsingleton.elim i 0]
    simp [min_eq_left (le_of_lt (show v.val 0 < 1 from hv))]
  open_source := isOpen_lt UnitInterval.continuous_val continuous_const
  open_target := isOpen_lt continuous_coord continuous_const
  continuousOn_toFun := by
    refine Continuous.continuousOn (Continuous.subtype_mk ?_ _)
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ UnitInterval.continuous_val)
  continuousOn_invFun := by
    refine Continuous.continuousOn (Continuous.subtype_mk ?_ _)
    exact continuous_coord.min continuous_const

/-- The right chart `(0, 1] → [0, 1)`, `z ↦ 1 - z`. -/
def rightChart : OpenPartialHomeomorph UnitInterval (EuclideanQuadrant 1) where
  source := {z | 0 < z.val}
  target := {v | v.val 0 < 1}
  toFun z := ⟨WithLp.toLp 2 fun _ ↦ 1 - z.val, fun _ ↦ sub_nonneg.2 z.mem.2⟩
  invFun v := .mk (max (1 - v.val 0) 0)
    ⟨le_max_right _ _, max_le (by linarith [v.2 0]) zero_le_one⟩
  map_source' z hz := by
    show 1 - z.val < 1
    linarith [show 0 < z.val from hz]
  map_target' v hv := by
    show 0 < max (1 - v.val 0) 0
    exact lt_max_iff.2 (Or.inl (by linarith [show v.val 0 < 1 from hv]))
  left_inv' z hz := UnitInterval.ext (by simp [max_eq_left z.mem.1])
  right_inv' v hv := by
    apply Subtype.ext
    ext i
    rw [Subsingleton.elim i 0]
    simp [max_eq_left (by linarith [show v.val 0 < 1 from hv] : (0 : ℝ) ≤ 1 - v.val 0)]
  open_source := isOpen_lt continuous_const UnitInterval.continuous_val
  open_target := isOpen_lt continuous_coord continuous_const
  continuousOn_toFun := by
    refine Continuous.continuousOn (Continuous.subtype_mk ?_ _)
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun _ ↦ continuous_const.sub UnitInterval.continuous_val)
  continuousOn_invFun := by
    refine Continuous.continuousOn (Continuous.subtype_mk ?_ _)
    exact (continuous_const.sub continuous_coord).max continuous_const

/-- The quadrant atlas of the unit interval: the left chart on `[0, 1)`, the right one at `1`. -/
instance : ChartedSpace (EuclideanQuadrant 1) UnitInterval where
  atlas := {leftChart, rightChart}
  chartAt z := if z.val < 1 then leftChart else rightChart
  mem_chart_source z := by
    by_cases h : z.val < 1
    · simp only [h, if_true]; exact h
    · simp only [h, if_false]
      show 0 < z.val
      linarith [not_lt.1 h]
  chart_mem_atlas z := by by_cases h : z.val < 1 <;> simp [h]

/-- The change of charts between the left and the right chart is `v ↦ 1 - v`. -/
theorem leftChart_symm_trans_rightChart {v : EuclideanQuadrant 1} (h₁ : v.val 0 < 1) :
    (modelWithCornersEuclideanQuadrant 1) (rightChart (leftChart.symm v)) =
      WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) - v.val := by
  ext i
  rw [Subsingleton.elim i 0]
  simp [modelWithCornersEuclideanQuadrant, leftChart, rightChart, min_eq_left h₁.le]

/-- The change of charts between the right and the left chart is `v ↦ 1 - v`. -/
theorem rightChart_symm_trans_leftChart {v : EuclideanQuadrant 1} (h₁ : v.val 0 < 1) :
    (modelWithCornersEuclideanQuadrant 1) (leftChart (rightChart.symm v)) =
      WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) - v.val := by
  ext i
  rw [Subsingleton.elim i 0]
  simp [modelWithCornersEuclideanQuadrant, leftChart, rightChart,
    max_eq_left (by linarith : (0 : ℝ) ≤ 1 - v.val 0)]

/-- The quadrant atlas of the unit interval is smooth. -/
instance : IsManifold (modelWithCornersEuclideanQuadrant 1) ∞ UnitInterval := by
  have M : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) - w :=
    contDiff_const.sub contDiff_id
  apply isManifold_of_contDiffOn
  intro e e' he he'
  simp only [atlas] at he he'
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · exact (mem_groupoid_of_pregroupoid.mpr (symm_trans_mem_contDiffGroupoid _)).1
  · apply M.contDiffOn.congr
    rintro _ ⟨⟨hz₁, hz₂⟩, ⟨v, rfl⟩⟩
    simp only [mem_preimage, ModelWithCorners.left_inv] at hz₁ hz₂
    simp only [Function.comp_apply, ModelWithCorners.left_inv, OpenPartialHomeomorph.coe_trans]
    exact leftChart_symm_trans_rightChart hz₁
  · apply M.contDiffOn.congr
    rintro _ ⟨⟨hz₁, hz₂⟩, ⟨v, rfl⟩⟩
    simp only [mem_preimage, ModelWithCorners.left_inv] at hz₁ hz₂
    simp only [Function.comp_apply, ModelWithCorners.left_inv, OpenPartialHomeomorph.coe_trans]
    exact rightChart_symm_trans_leftChart hz₁
  · exact (mem_groupoid_of_pregroupoid.mpr (symm_trans_mem_contDiffGroupoid _)).1

theorem chartAt_of_lt {z : UnitInterval} (h : z.val < 1) :
    chartAt (EuclideanQuadrant 1) z = leftChart :=
  if_pos h

theorem chartAt_of_not_lt {z : UnitInterval} (h : ¬ z.val < 1) :
    chartAt (EuclideanQuadrant 1) z = rightChart :=
  if_neg h

/-- Between two points with the same preferred chart, the tangent change of coordinates is the
identity. -/
theorem tangentCoordChange_of_chartAt_eq {y p : UnitInterval}
    (h : chartAt (EuclideanQuadrant 1) y = chartAt (EuclideanQuadrant 1) p)
    (hy : y ∈ (chartAt (EuclideanQuadrant 1) p).source) (v : EuclideanSpace ℝ (Fin 1)) :
    tangentCoordChange (modelWithCornersEuclideanQuadrant 1) y p y v = v := by
  have : extChartAt (modelWithCornersEuclideanQuadrant 1) y =
      extChartAt (modelWithCornersEuclideanQuadrant 1) p := by
    simp only [extChartAt, h]
  rw [tangentCoordChange_def, this, ← tangentCoordChange_def]
  exact tangentCoordChange_self (by rwa [extChartAt_source])

/-- From the left chart at an interior point to the right chart, the tangent change of
coordinates is `-1`. -/
theorem tangentCoordChange_left_right {y p : UnitInterval} (hy : 0 < y.val) (hy1 : y.val < 1)
    (hp : ¬ p.val < 1) :
    tangentCoordChange (modelWithCornersEuclideanQuadrant 1) y p y =
      -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  set I := modelWithCornersEuclideanQuadrant 1
  set c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  set w₀ : EuclideanSpace ℝ (Fin 1) := I (leftChart y)
  have hw₀ : w₀ 0 = y.val := rfl
  set U : Set (EuclideanSpace ℝ (Fin 1)) := {w | 0 < w 0 ∧ w 0 < 1}
  have hU : U ∈ 𝓝 w₀ :=
    ((isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (0 : Fin 1)).continuous continuous_const)).mem_nhds
      ⟨by show 0 < w₀ 0; rw [hw₀]; exact hy, by show w₀ 0 < 1; rw [hw₀]; exact hy1⟩
  have hq : ∀ w ∈ U, ∃ v : EuclideanQuadrant 1, I v = w ∧ v.val 0 < 1 := fun w hw ↦
    ⟨⟨w, fun i ↦ Subsingleton.elim i 0 ▸ hw.1.le⟩, rfl, hw.2⟩
  have hrange : range I ∈ 𝓝 w₀ := Filter.mem_of_superset hU fun w hw ↦ by
    obtain ⟨v, hv, -⟩ := hq w hw
    exact ⟨v, hv⟩
  have heq : (I ∘ rightChart) ∘ (leftChart.symm ∘ I.symm) =ᶠ[𝓝 w₀] fun w ↦ c - w := by
    filter_upwards [hU] with w hw
    obtain ⟨v, rfl, hv⟩ := hq w hw
    simp only [Function.comp_apply, ModelWithCorners.left_inv]
    exact leftChart_symm_trans_rightChart hv
  rw [tangentCoordChange_def]
  simp only [extChartAt, chartAt_of_lt hy1, chartAt_of_not_lt hp,
    OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm]
  change fderivWithin ℝ ((I ∘ rightChart) ∘ (leftChart.symm ∘ I.symm)) (range I) w₀ = _
  rw [fderivWithin_of_mem_nhds hrange, heq.fderiv_eq, fderiv_const_sub, fderiv_fun_id]

/-- The standard orientation of `ℝ¹`. -/
def stdOrientation : Orientation ℝ (EuclideanSpace ℝ (Fin 1)) (Fin 1) :=
  (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation

/-- The orientation of `[0, 1]` read in the preferred chart: standard in the left chart, opposite
in the right chart `z ↦ 1 - z`. -/
def orient (z : UnitInterval) : Orientation ℝ (EuclideanSpace ℝ (Fin 1)) (Fin 1) :=
  if z.val < 1 then stdOrientation else -stdOrientation

theorem orient_coordChange (p : UnitInterval) : ∀ᶠ y in 𝓝 p,
    ∀ e : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1),
      ⇑e = tangentCoordChange (modelWithCornersEuclideanQuadrant 1) y p y →
        Orientation.map (Fin 1) e (orient y) = orient p := by
  have hrefl : ∀ y : UnitInterval,
      chartAt (EuclideanQuadrant 1) y = chartAt (EuclideanQuadrant 1) p →
      y ∈ (chartAt (EuclideanQuadrant 1) p).source → orient y = orient p →
      ∀ e : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1),
        ⇑e = tangentCoordChange (modelWithCornersEuclideanQuadrant 1) y p y →
          Orientation.map (Fin 1) e (orient y) = orient p := by
    intro y hc hs ho e he
    have : e = LinearEquiv.refl ℝ _ := LinearEquiv.ext fun v ↦ by
      rw [he]; exact tangentCoordChange_of_chartAt_eq hc hs v
    subst this
    rw [Orientation.map_refl]
    exact ho
  by_cases hp : p.val < 1
  · filter_upwards [(isOpen_lt UnitInterval.continuous_val continuous_const).mem_nhds hp]
      with y (hy : y.val < 1)
    refine hrefl y (by rw [chartAt_of_lt hy, chartAt_of_lt hp])
      (by rw [chartAt_of_lt hp]; exact hy) (by simp only [orient, hy, hp])
  · have hp' : (1 / 2 : ℝ) < p.val := by linarith [not_lt.1 hp]
    filter_upwards [(isOpen_lt continuous_const UnitInterval.continuous_val).mem_nhds hp']
      with y (hy : 1 / 2 < y.val)
    by_cases hy1 : y.val < 1
    · intro e he
      have he' : (e : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) =
          -LinearMap.id := LinearMap.ext fun v ↦ by
        show e v = -v
        rw [he, tangentCoordChange_left_right (by linarith) hy1 hp]
        rfl
      simp only [orient, hy1, hp, if_true, if_false]
      rw [Orientation.map_eq_neg_iff_det_neg _ _ (by simp), he']
      rw [show (-LinearMap.id : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) =
        (-1 : ℝ) • LinearMap.id by simp, LinearMap.det_smul, LinearMap.det_id,
        finrank_euclideanSpace_fin]
      norm_num
    · refine hrefl y (by rw [chartAt_of_not_lt hy1, chartAt_of_not_lt hp])
        (by rw [chartAt_of_not_lt hp]; show 0 < y.val; linarith) (by simp only [orient, hy1, hp])

/-- The inclusion `[0, 1] → ℝ` is smooth for the quadrant atlas. -/
theorem contMDiff_val :
    ContMDiff (modelWithCornersEuclideanQuadrant 1) 𝓘(ℝ, ℝ) ∞ UnitInterval.val := by
  rw [contMDiff_iff]
  refine ⟨UnitInterval.continuous_val, fun x _ ↦ ?_⟩
  have hp : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  by_cases hx : x.val < 1
  · refine hp.contDiffOn.congr ?_
    rintro _ ⟨hw, -⟩
    rw [extChartAt_target] at hw
    obtain ⟨hw, ⟨v, rfl⟩⟩ := hw
    simp only [extChartAt, chartAt_of_lt hx, mem_preimage, ModelWithCorners.left_inv] at hw ⊢
    simp only [OpenPartialHomeomorph.extend_coe_symm, Function.comp_apply,
      ModelWithCorners.left_inv]
    simp [leftChart, min_eq_left (le_of_lt (show v.val 0 < 1 from hw))]
    rfl
  · refine ((contDiff_const (c := (1 : ℝ))).sub hp).contDiffOn.congr ?_
    rintro _ ⟨hw, -⟩
    rw [extChartAt_target] at hw
    obtain ⟨hw, ⟨v, rfl⟩⟩ := hw
    simp only [extChartAt, chartAt_of_not_lt hx, mem_preimage, ModelWithCorners.left_inv] at hw ⊢
    simp only [OpenPartialHomeomorph.extend_coe_symm, Function.comp_apply,
      ModelWithCorners.left_inv]
    simp [rightChart,
      max_eq_left (by linarith [show v.val 0 < 1 from hw] : (0 : ℝ) ≤ 1 - v.val 0)]
    rfl

/-- The oriented `1`-chain `σ : [0, 1] → ℝ`, the inclusion, with the standard orientation. -/
def unitIntervalMap : OrientedCornerMap.{0} 𝓘(ℝ, ℝ) ℝ 1 where
  carrier := UnitInterval
  orientation := orient
  orientation_coordChange := orient_coordChange
  toFun := UnitInterval.val
  contMDiff_toFun := contMDiff_val

/-- The open part `(0, 1)` of `[0, 1]`. -/
def openInterval : Set UnitInterval := {z | 0 < z.val ∧ z.val < 1}

theorem isOpen_openInterval : IsOpen openInterval :=
  (isOpen_lt continuous_const UnitInterval.continuous_val).inter
    (isOpen_lt UnitInterval.continuous_val continuous_const)

theorem dense_openInterval : Dense openInterval := by
  refine (Subtype.dense_iff (s := Icc (0 : ℝ) 1) (t := openInterval)).2 ?_
  have : Subtype.val '' (openInterval : Set (Icc (0 : ℝ) 1)) = Ioo 0 1 := by
    ext t
    exact ⟨fun ⟨z, hz, h⟩ ↦ h ▸ hz, fun ht ↦ ⟨⟨t, Ioo_subset_Icc_self ht⟩, ht, rfl⟩⟩
  rw [this, closure_Ioo zero_ne_one]

/-- `[0, 1]`, as an oriented `1`-chain of `ℝ` (the inclusion, with its quadrant atlas and the
standard orientation) with open part `U = (0, 1)`, extends the inclusion `ev : (0, 1) → ℝ` along
`pos = id`: the compactification of the open interval to a closed chain.
Catalogue: ht-con-the-chain-m-xi. -/
def unitIntervalChain_prepWitness :
    OrientedCornerMap.Extending 𝓘(ℝ, ℝ) (id : ℝ → ℝ) (S := Ioo (0 : ℝ) 1) Subtype.val 1 where
  toMap := unitIntervalMap
  openPart := openInterval
  isOpen_openPart := isOpen_openInterval
  dense_openPart := dense_openInterval
  equiv :=
    { toFun u := ⟨u.1.val, u.2⟩
      invFun s := ⟨.mk s.1 (Ioo_subset_Icc_self s.2), s.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  pos_toFun _ := rfl

/-- The point of the unit interval nearest to `x` (the clamp `ℝ → [0, 1]`). -/
def UnitInterval.clamp (x : ℝ) : UnitInterval := projIcc (0 : ℝ) 1 zero_le_one x

theorem UnitInterval.val_clamp {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (UnitInterval.clamp x).val = x :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one hx)

theorem UnitInterval.continuous_clamp : Continuous UnitInterval.clamp :=
  continuous_projIcc (h := zero_le_one)

/-- The closed unit square `[0, 1]²`. -/
def Square : Type := Fin 2 → UnitInterval

instance : TopologicalSpace Square := inferInstanceAs (TopologicalSpace (Fin 2 → UnitInterval))

instance : CompactSpace Square := inferInstanceAs (CompactSpace (Fin 2 → UnitInterval))

instance : T2Space Square := inferInstanceAs (T2Space (Fin 2 → UnitInterval))

/-- The `i`-th coordinate of a point of the square. -/
def Square.coord (z : Square) (i : Fin 2) : ℝ := UnitInterval.val (z i)

theorem Square.coord_mem (z : Square) (i : Fin 2) : z.coord i ∈ Icc (0 : ℝ) 1 := (z i).mem

theorem Square.continuous_coord (i : Fin 2) : Continuous fun z : Square ↦ z.coord i :=
  UnitInterval.continuous_val.comp
    (continuous_apply i : Continuous fun f : Fin 2 → UnitInterval ↦ f i)

theorem Square.ext {z w : Square} (h : ∀ i, z.coord i = w.coord i) : z = w :=
  funext fun i ↦ UnitInterval.ext (h i)

/-- The reflection `x ↦ 1 - x` of `[0, 1]` (for `b = true`), or the identity (for `b = false`). -/
def refl (b : Bool) (x : ℝ) : ℝ := if b then 1 - x else x

theorem refl_refl (b : Bool) (x : ℝ) : refl b (refl b x) = x := by cases b <;> simp [refl]

theorem refl_mem (b : Bool) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : refl b x ∈ Icc (0 : ℝ) 1 := by
  cases b
  · exact hx
  · exact ⟨by simp [refl]; linarith [hx.2], by simp [refl]; linarith [hx.1]⟩

theorem continuous_refl (b : Bool) : Continuous (refl b) := by
  cases b
  · exact continuous_id
  · exact continuous_const.sub continuous_id

/-- The chart of the square at a corner: the coordinate `i` is read as `z i` (`c i = false`, near
the edge `z i = 0`) or as `1 - z i` (`c i = true`, near the edge `z i = 1`). -/
def chart (c : Fin 2 → Bool) : OpenPartialHomeomorph Square (EuclideanQuadrant 2) where
  source := {z | ∀ i, refl (c i) (z.coord i) < 1}
  target := {v | ∀ i, v.val i < 1}
  toFun z := ⟨WithLp.toLp 2 fun i ↦ refl (c i) (z.coord i),
    fun i ↦ (refl_mem _ (z.coord_mem i)).1⟩
  invFun v := fun i ↦ UnitInterval.clamp (refl (c i) (v.val i))
  map_source' z hz := hz
  map_target' v hv i := by
    show refl (c i) (UnitInterval.val (UnitInterval.clamp _)) < 1
    rw [UnitInterval.val_clamp (refl_mem _ ⟨v.2 i, (hv i).le⟩), refl_refl]
    exact hv i
  left_inv' z _ := Square.ext fun i ↦ by
    show UnitInterval.val (UnitInterval.clamp _) = _
    rw [UnitInterval.val_clamp (refl_mem _ (refl_mem _ (z.coord_mem i))), refl_refl]
  right_inv' v hv := by
    apply Subtype.ext
    ext i
    show refl (c i) (UnitInterval.val (UnitInterval.clamp _)) = v.val i
    rw [UnitInterval.val_clamp (refl_mem _ ⟨v.2 i, (hv i).le⟩), refl_refl]
  open_source := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt ((continuous_refl _).comp (Square.continuous_coord i)) continuous_const
  open_target := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt (continuous_quadrant_coord i) continuous_const
  continuousOn_toFun := by
    refine Continuous.continuousOn (Continuous.subtype_mk ?_ _)
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ (continuous_refl _).comp (Square.continuous_coord i))
  continuousOn_invFun := by
    refine Continuous.continuousOn ?_
    exact continuous_pi fun i ↦ UnitInterval.continuous_clamp.comp ((continuous_refl _).comp
      (continuous_quadrant_coord i))

/-- The corner type of a point: `c i = true` iff the point is on the edge `z i = 1`. -/
def corner (z : Square) (i : Fin 2) : Bool := if z.coord i = 1 then true else false

/-- The quadrant atlas of the square: four corner charts. -/
instance : ChartedSpace (EuclideanQuadrant 2) Square where
  atlas := range chart
  chartAt z := chart (corner z)
  mem_chart_source z i := by
    by_cases h : z.coord i = 1
    · simp [corner, h, refl]
    · simp only [corner, h, refl, Bool.false_eq_true, if_false]
      exact lt_of_le_of_ne (z.coord_mem i).2 h
  chart_mem_atlas z := mem_range_self _

/-- The sign matrix `diag(±1)` of the change of charts from `c` to `c'`. -/
def signMap (c c' : Fin 2 → Bool) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun w := WithLp.toLp 2 fun i ↦ if c i = c' i then w i else -w i
      map_add' w w' := by ext i; simp only [PiLp.add_apply]; split_ifs <;> ring
      map_smul' a w := by ext i; simp only [PiLp.smul_apply, smul_eq_mul]; split_ifs <;> simp }

@[simp] theorem signMap_apply (c c' : Fin 2 → Bool) (w : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    signMap c c' w i = if c i = c' i then w i else -w i := rfl

/-- The change of charts from `c` to `c'`, an affine map `w ↦ diag(±1) w + k`. -/
def transition (c c' : Fin 2 → Bool) (w : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  signMap c c' w + WithLp.toLp 2 fun i ↦ if c i = c' i then 0 else 1

theorem transition_apply (c c' : Fin 2 → Bool) {v : EuclideanQuadrant 2}
    (hv : ∀ i, v.val i < 1) :
    (modelWithCornersEuclideanQuadrant 2) (chart c' ((chart c).symm v)) =
      transition c c' ((modelWithCornersEuclideanQuadrant 2) v) := by
  ext i
  have h := UnitInterval.val_clamp (refl_mem (c i) ⟨v.2 i, (hv i).le⟩)
  change refl (c' i) (UnitInterval.val (UnitInterval.clamp _)) = _
  rw [h]
  simp only [transition, PiLp.add_apply, signMap_apply]
  have hI : (modelWithCornersEuclideanQuadrant 2 : EuclideanQuadrant 2 → _) v = v.val := rfl
  cases c i <;> cases c' i <;> simp [refl, hI]
  all_goals ring

theorem contDiff_transition (c c' : Fin 2 → Bool) : ContDiff ℝ ∞ (transition c c') :=
  (signMap c c').contDiff.add contDiff_const

theorem hasFDerivAt_transition (c c' : Fin 2 → Bool) (w : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (transition c c') (signMap c c') w :=
  (signMap c c').hasFDerivAt.add_const _

/-- The corner atlas of the square is smooth. -/
instance : IsManifold (modelWithCornersEuclideanQuadrant 2) ∞ Square := by
  apply isManifold_of_contDiffOn
  rintro e e' ⟨c, rfl⟩ ⟨c', rfl⟩
  apply (contDiff_transition c c').contDiffOn.congr
  rintro _ ⟨⟨hz₁, -⟩, ⟨v, rfl⟩⟩
  simp only [ModelWithCorners.left_inv] at hz₁
  simp only [Function.comp_apply, ModelWithCorners.left_inv, OpenPartialHomeomorph.coe_trans]
  exact transition_apply c c' hz₁

/-- The tangent change of coordinates of the square is the sign matrix of the two corners. -/
theorem tangentCoordChange_eq (y p : Square) :
    tangentCoordChange (modelWithCornersEuclideanQuadrant 2) y p y =
      signMap (corner y) (corner p) := by
  set I := modelWithCornersEuclideanQuadrant 2
  rw [tangentCoordChange_def]
  have heq : (extChartAt I p ∘ (extChartAt I y).symm) =ᶠ[𝓝[range I] (extChartAt I y y)]
      transition (corner y) (corner p) := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) y] with w hw
    rw [extChartAt_target] at hw
    obtain ⟨hw, ⟨v, rfl⟩⟩ := hw
    simp only [mem_preimage, ModelWithCorners.left_inv] at hw
    simp only [extChartAt, Function.comp_apply, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, ModelWithCorners.left_inv]
    exact transition_apply _ _ hw
  rw [heq.fderivWithin_eq_of_mem (mem_range_self _)]
  exact (hasFDerivAt_transition _ _ _).hasFDerivWithinAt.fderivWithin
    (I.uniqueDiffOn _ (mem_range_self _))

/-- The standard basis of `ℝ²`. -/
def stdBasis : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

/-- The sign `-1` on the coordinates read reflected. -/
def cornerSign (c : Fin 2 → Bool) (i : Fin 2) : ℝˣ := if c i then -1 else 1

/-- The orientation of the square read in the preferred chart at `z`: the standard orientation of
`[0, 1]²`, pulled through the reflections of that chart. -/
def squareOrient (z : Square) : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) :=
  (stdBasis.unitsSMul (cornerSign (corner z))).orientation

theorem squareOrient_coordChange (p : Square) : ∀ᶠ y in 𝓝 p,
    ∀ e : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      ⇑e = tangentCoordChange (modelWithCornersEuclideanQuadrant 2) y p y →
        Orientation.map (Fin 2) e (squareOrient y) = squareOrient p := by
  refine Eventually.of_forall fun y e he ↦ ?_
  rw [squareOrient, squareOrient, ← Module.Basis.orientation_map]
  congr 1
  refine Module.Basis.eq_of_apply_eq fun i ↦ ?_
  rw [Module.Basis.map_apply, Module.Basis.unitsSMul_apply, Module.Basis.unitsSMul_apply,
    Units.smul_def, Units.smul_def, LinearEquiv.map_smul, he, tangentCoordChange_eq]
  ext j
  simp only [stdBasis, EuclideanSpace.basisFun_toBasis, PiLp.smul_apply, signMap_apply,
    smul_eq_mul, cornerSign, PiLp.basisFun_apply]
  by_cases hij : i = j
  · subst hij
    cases corner y i <;> cases corner p i <;> simp
  · simp [Ne.symm hij]

/-- The oriented `2`-chain `id : [0, 1]² → [0, 1]²` (with the corner atlas and orientation). -/
def squareMap : OrientedCornerMap.{0} (modelWithCornersEuclideanQuadrant 2) Square 2 where
  carrier := Square
  orientation := squareOrient
  orientation_coordChange := squareOrient_coordChange
  toFun := id
  contMDiff_toFun := contMDiff_id

/-- The open square `(0, 1)²`. -/
def openSquare : Set Square := Set.pi univ fun _ ↦ openInterval

theorem isOpen_openSquare : IsOpen openSquare :=
  isOpen_set_pi finite_univ fun _ _ ↦ isOpen_openInterval

theorem dense_openSquare : Dense openSquare := dense_pi _ fun _ _ ↦ dense_openInterval

theorem mem_openSquare {z : Square} (hz : z ∈ openSquare) (i : Fin 2) :
    0 < z.coord i ∧ z.coord i < 1 :=
  hz i (mem_univ i)

/-- The trivial line bundle `E = pt × ℝ` over a point. -/
abbrev Line : Type := TotalSpace ℝ (Bundle.Trivial Unit ℝ)

/-- The point of `E` with fibre coordinate `x`. -/
def pt (x : ℝ) : Line := ⟨(), x⟩

theorem continuous_pt : Continuous pt :=
  (Bundle.Trivial.homeomorphProd Unit ℝ).symm.continuous.comp
    (continuous_const.prodMk continuous_id)

theorem continuous_fiber : Continuous fun z : Line ↦ (z.2 : ℝ) :=
  (Bundle.Trivial.homeomorphProd Unit ℝ).continuous.snd

theorem pt_snd (z : Line) : pt z.2 = z := by
  obtain ⟨⟨⟩, x⟩ := z
  rfl

/-- The constant vertical vector field `ξ ≡ 1` on `E`; its flow `Φ^T_{-ξ}` is `x ↦ x - T`. -/
def unitField : Line → ℝ := fun _ ↦ 1

/-- `M₂(ξ)` for `ξ ≡ 1`: the pairs `(x, y)` with `y < x`. -/
theorem mem_verticalFlowLineSpace_iff (z : Line × Line) :
    z ∈ verticalFlowLineSpace unitField ↔ (z.2.2 : ℝ) < z.1.2 := by
  obtain ⟨⟨⟨⟩, x⟩, ⟨⟨⟩, y⟩⟩ := z
  constructor
  · rintro ⟨-, γ, hγ, h0, T, hT, hz⟩
    have hd : ∀ t, HasDerivAt (fun t ↦ γ t + t) 0 t := fun t ↦ by
      have h1 : HasDerivAt γ (-1 : ℝ) t := by simpa [unitField] using hγ t
      exact (h1.add (hasDerivAt_id' t)).congr_deriv (by norm_num)
    have hc := is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt)
      (fun t ↦ (hd t).deriv) T 0
    have hy : y = γ T := congrArg (fun w : Line ↦ (w.2 : ℝ)) hz.symm
    have hx : x = γ 0 := h0.symm
    simp only [add_zero] at hc
    show y < x
    linarith
  · intro h
    refine ⟨rfl, fun t ↦ x - t, fun t ↦ ?_, sub_zero x, x - y, sub_pos.2 h, ?_⟩
    · simpa [unitField] using (hasDerivAt_id t).const_sub x
    · show (⟨(), x - (x - y)⟩ : Line) = ⟨(), y⟩
      rw [sub_sub_cancel]

theorem notMem_extendedDiagonal {z : Line × Line} (h : (z.2.2 : ℝ) < z.1.2) :
    (z.1.toOnePoint, z.2.toOnePoint) ∉ extendedDiagonal ℝ (Bundle.Trivial Unit ℝ) := by
  obtain ⟨⟨⟨⟩, x⟩, ⟨⟨⟩, y⟩⟩ := z
  rintro ⟨-, h1 | h1 | h1⟩
  · have : x = y := by simpa [TotalSpace.toOnePoint] using h1
    exact (ne_of_gt h) this
  · exact OnePoint.coe_ne_infty _ h1
  · exact OnePoint.coe_ne_infty _ h1

/-- `M₂(ξ) - Δ̂_E` for `ξ ≡ 1`, as `FlowLineChain` takes it. -/
abbrev FlowSpace : Type := {z : Line × Line // z ∈ verticalFlowLineSpace unitField ∧
  (z.1.toOnePoint, z.2.toOnePoint) ∉ extendedDiagonal ℝ (Bundle.Trivial Unit ℝ)}

theorem FlowSpace.lt (w : FlowSpace) : (w.1.2.2 : ℝ) < w.1.1.2 :=
  (mem_verticalFlowLineSpace_iff _).1 w.2.1

/-- The flow-line pair `(x, y)`, `y < x`. -/
def FlowSpace.mk (x y : ℝ) (h : y < x) : FlowSpace :=
  ⟨(pt x, pt y), (mem_verticalFlowLineSpace_iff (pt x, pt y)).2 h, notMem_extendedDiagonal h⟩

/-- The logit `(0, 1) → ℝ`, `s ↦ log (s / (1 - s))`. -/
def logit (s : ℝ) : ℝ := Real.log (s / (1 - s))

/-- The sigmoid `ℝ → (0, 1)`, inverse to `logit`. -/
def sigm (x : ℝ) : ℝ := 1 / (1 + Real.exp (-x))

/-- `(0, 1) → (0, ∞)`, `t ↦ t / (1 - t)`. -/
def gap (t : ℝ) : ℝ := t / (1 - t)

/-- `(0, ∞) → (0, 1)`, `d ↦ d / (1 + d)`, inverse to `gap`. -/
def ungap (d : ℝ) : ℝ := d / (1 + d)

theorem sigm_mem (x : ℝ) : sigm x ∈ Ioo (0 : ℝ) 1 := by
  have := Real.exp_pos (-x)
  exact ⟨by unfold sigm; positivity, by unfold sigm; rw [div_lt_one (by linarith)]; linarith⟩

theorem logit_sigm (x : ℝ) : logit (sigm x) = x := by
  have he := Real.exp_pos (-x)
  have : sigm x / (1 - sigm x) = Real.exp x := by
    unfold sigm
    rw [Real.exp_neg] at he ⊢
    have : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
    field_simp
    ring
  rw [logit, this, Real.log_exp]

theorem sigm_logit {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : sigm (logit s) = s := by
  have h1 : 0 < 1 - s := sub_pos.2 hs.2
  rw [sigm, logit, Real.exp_neg, Real.exp_log (div_pos hs.1 h1)]
  have : s ≠ 0 := hs.1.ne'
  have : 1 - s ≠ 0 := h1.ne'
  field_simp
  ring

theorem gap_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < gap t := div_pos ht.1 (sub_pos.2 ht.2)

theorem ungap_mem {d : ℝ} (hd : 0 < d) : ungap d ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos hd (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

theorem gap_ungap {d : ℝ} (hd : 0 < d) : gap (ungap d) = d := by
  have : 1 + d ≠ 0 := by linarith
  unfold gap ungap
  field_simp
  ring_nf

theorem ungap_gap {t : ℝ} (ht : t < 1) : ungap (gap t) = t := by
  have : 1 - t ≠ 0 := by linarith
  unfold gap ungap
  field_simp
  ring_nf

theorem continuous_logit {α : Type*} [TopologicalSpace α] {f : α → ℝ} (hf : Continuous f)
    (h : ∀ a, f a ∈ Ioo (0 : ℝ) 1) : Continuous fun a ↦ logit (f a) :=
  (hf.div (continuous_const.sub hf) fun a ↦ (sub_pos.2 (h a).2).ne').log fun a ↦
    (div_pos (h a).1 (sub_pos.2 (h a).2)).ne'

theorem continuous_gap {α : Type*} [TopologicalSpace α] {f : α → ℝ} (hf : Continuous f)
    (h : ∀ a, f a < 1) : Continuous fun a ↦ gap (f a) :=
  hf.div (continuous_const.sub hf) fun a ↦ (sub_pos.2 (h a)).ne'

theorem continuous_sigm {α : Type*} [TopologicalSpace α] {f : α → ℝ} (hf : Continuous f) :
    Continuous fun a ↦ sigm (f a) :=
  continuous_const.div (continuous_const.add (Real.continuous_exp.comp hf.neg)) fun _ ↦
    (add_pos one_pos (Real.exp_pos _)).ne'

theorem continuous_ungap {α : Type*} [TopologicalSpace α] {f : α → ℝ} (hf : Continuous f)
    (h : ∀ a, 0 < f a) : Continuous fun a ↦ ungap (f a) :=
  hf.div (continuous_const.add hf) fun a ↦ (add_pos one_pos (h a)).ne'

/-- The point `(s, t)` of the square (clamped to `[0, 1]`). -/
def Square.mk (s t : ℝ) : Square := ![UnitInterval.clamp s, UnitInterval.clamp t]

theorem Square.coord_mk_zero {s : ℝ} (t : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    (Square.mk s t).coord 0 = s :=
  UnitInterval.val_clamp hs

theorem Square.coord_mk_one (s : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (Square.mk s t).coord 1 = t :=
  UnitInterval.val_clamp ht

/-- `(0, 1)² → M₂(ξ) - Δ̂_E`, `(s, t) ↦ (x, x - t / (1 - t))` with `x = logit s`. -/
def toFlow (u : openSquare) : FlowSpace :=
  FlowSpace.mk (logit (u.1.coord 0)) (logit (u.1.coord 0) - gap (u.1.coord 1))
    (sub_lt_self _ (gap_pos (mem_openSquare u.2 1)))

/-- `M₂(ξ) - Δ̂_E → (0, 1)²`, `(x, y) ↦ (sigm x, ungap (x - y))`. -/
def ofFlow (w : FlowSpace) : openSquare :=
  ⟨Square.mk (sigm w.1.1.2) (ungap (w.1.1.2 - w.1.2.2)), fun i _ ↦ by
    fin_cases i
    · show 0 < (Square.mk _ _).coord 0 ∧ (Square.mk _ _).coord 0 < 1
      rw [Square.coord_mk_zero _ (Ioo_subset_Icc_self (sigm_mem _))]
      exact sigm_mem _
    · have h := ungap_mem (sub_pos.2 w.lt)
      show 0 < (Square.mk _ _).coord 1 ∧ (Square.mk _ _).coord 1 < 1
      rw [Square.coord_mk_one _ (Ioo_subset_Icc_self h)]
      exact h⟩

/-- `(0, 1)² ≃ M₂(ξ) - Δ̂_E`. -/
def flowEquiv : openSquare ≃ FlowSpace where
  toFun := toFlow
  invFun := ofFlow
  left_inv u := by
    have h0 := mem_openSquare u.2 0
    have h1 := mem_openSquare u.2 1
    apply Subtype.ext
    apply Square.ext
    intro i
    fin_cases i
    · show (Square.mk _ _).coord 0 = _
      rw [Square.coord_mk_zero _ (Ioo_subset_Icc_self (sigm_mem _))]
      exact sigm_logit h0
    · show (Square.mk _ _).coord 1 = _
      have : ungap (logit (u.1.coord 0) - (logit (u.1.coord 0) - gap (u.1.coord 1))) =
          u.1.coord 1 := by
        rw [sub_sub_cancel, ungap_gap h1.2]
      show (Square.mk _ (ungap (logit (u.1.coord 0) -
        (logit (u.1.coord 0) - gap (u.1.coord 1))))).coord 1 = _
      rw [this, Square.coord_mk_one _ (Ioo_subset_Icc_self h1)]
      rfl
  right_inv w := by
    have hs := Square.coord_mk_zero (ungap (w.1.1.2 - w.1.2.2))
      (Ioo_subset_Icc_self (sigm_mem w.1.1.2))
    have ht := Square.coord_mk_one (sigm w.1.1.2)
      (Ioo_subset_Icc_self (ungap_mem (sub_pos.2 w.lt)))
    apply Subtype.ext
    apply Prod.ext
    · show pt (logit ((Square.mk _ _).coord 0)) = _
      rw [hs, logit_sigm, pt_snd]
    · show pt (logit ((Square.mk _ _).coord 0) - gap ((Square.mk _ _).coord 1)) = _
      rw [hs, ht, logit_sigm, gap_ungap (sub_pos.2 w.lt), sub_sub_cancel, pt_snd]

theorem continuous_toFlow : Continuous toFlow := by
  have hc : ∀ i, Continuous fun u : openSquare ↦ u.1.coord i := fun i ↦
    (Square.continuous_coord i).comp continuous_subtype_val
  have hl := continuous_logit (hc 0) fun u ↦ mem_openSquare u.2 0
  refine Continuous.subtype_mk ((continuous_pt.comp hl).prodMk (continuous_pt.comp
    (hl.sub (continuous_gap (hc 1) fun u ↦ (mem_openSquare u.2 1).2)))) _

theorem continuous_ofFlow : Continuous ofFlow := by
  have hx : Continuous fun w : FlowSpace ↦ (w.1.1.2 : ℝ) :=
    continuous_fiber.comp (continuous_fst.comp continuous_subtype_val)
  have hy : Continuous fun w : FlowSpace ↦ (w.1.2.2 : ℝ) :=
    continuous_fiber.comp (continuous_snd.comp continuous_subtype_val)
  refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
  fin_cases i
  · exact UnitInterval.continuous_clamp.comp (continuous_sigm hx)
  · exact UnitInterval.continuous_clamp.comp
      (continuous_ungap (hx.sub hy) fun w ↦ sub_pos.2 w.lt)

/-- The blow-down `pos : [0, 1]² → E^∞ ×_B E^∞` (pointwise the extension of the inclusion of
`M₂(ξ) - Δ̂_E` to the closed square): `(s, t) ↦ (x, x - t / (1 - t))`, `x = logit s`, with `∞` for
the coordinates that run off to infinity (`s ∈ {0, 1}`, or `t = 1` in the second one); the edge
`t = 0` goes to the diagonal. -/
def flowPos (z : Square) :
    (TotalSpace (OnePoint ℝ) fun b ↦ OnePoint (Bundle.Trivial Unit ℝ b)) ×
      (TotalSpace (OnePoint ℝ) fun b ↦ OnePoint (Bundle.Trivial Unit ℝ b)) :=
  (⟨(), if 0 < z.coord 0 ∧ z.coord 0 < 1 then (logit (z.coord 0) : OnePoint ℝ)
      else OnePoint.infty⟩,
    ⟨(), if 0 < z.coord 0 ∧ z.coord 0 < 1 ∧ z.coord 1 < 1 then
      (logit (z.coord 0) - gap (z.coord 1) : OnePoint ℝ) else OnePoint.infty⟩)

/-- The chain `M(ξ)` for the constant field `ξ ≡ 1` on the trivial line bundle `ℝ → pt`
(fibre `F = ℝ`, `k = 0`, `n = dim E + 1 = 2`).

`M₂(ξ) - Δ̂_E = {(x, y) | y < x}` is the open half-plane. It is compactified to the closed square
`[0, 1]²` with its corners, and `M(ξ)` is the identity of the square into `X = [0, 1]²`, which
stands in for `EC₂(π)`, with the blow-down `flowPos`. The open part `(0, 1)²` is homeomorphic to
`M₂(ξ) - Δ̂_E` by `(s, t) ↦ (logit s, logit s - t/(1 - t))`.

Catalogue: ht-con-the-chain-m-xi. -/
def constFieldFlowLineChain_prepWitness :
    FlowLineChain (modelWithCornersEuclideanQuadrant 2) unitField flowPos 2 where
  toMap := squareMap
  openPart := openSquare
  isOpen_openPart := isOpen_openSquare
  dense_openPart := dense_openSquare
  equiv := flowEquiv
  pos_toFun u := by
    have h0 := mem_openSquare u.2 0
    have h1 := mem_openSquare u.2 1
    show flowPos u.1 = _
    unfold flowPos
    rw [if_pos h0, if_pos ⟨h0.1, h0.2, h1.2⟩]
    rfl
  continuous_equiv := continuous_toFlow
  continuous_equiv_symm := continuous_ofFlow

open ComplementaryLemmas in
/-- The separated paths of the function `w³/3 - w²/2` on a line, with `p` its maximum and `q` its
minimum, off the diagonal. -/
abbrev SeparatedSpace : Type := {z // z ∈ separatedPathSpace 𝓘(ℝ, Unit) cubic cubicField (fun _ ↦ 0)
  (fun _ ↦ ()) {x | (x.2 : ℝ) = 0} {x | (x.2 : ℝ) = 1} () ∧
    (z.1.1.2.toOnePoint, z.2.1.2.toOnePoint) ∉ extendedDiagonal ℝ (Bundle.Trivial Unit ℝ)}

/-- The pairs of free ends of these paths. -/
def freeEnds : Set (ℝ × ℝ) := {v | (0 ≤ v.1 ∧ v.1 ≠ 1) ∧ (v.2 ≤ 1 ∧ v.2 ≠ 0) ∧ v.1 ≠ v.2}

open ComplementaryLemmas in
/-- A separated path is determined by its free ends. -/
theorem bijective_freeEnds : ∃ e : SeparatedSpace ≃ freeEnds,
    ∀ z, (e z).1 = ((z.1.1.1.2.2 : ℝ), (z.1.2.1.2.2 : ℝ)) := by
  have hf := fun z hz ↦ (mem_fiberwiseCriticalSet_cubic (B := Unit) z).1 hz
  have hf' := fun z hz ↦ (mem_fiberwiseCriticalSet_cubic (B := Unit) z).1
    ((mem_fiberwiseCriticalSet_neg z).1 hz)
  have hmem : ∀ z : SeparatedSpace, ((z.1.1.1.2.2 : ℝ), (z.1.2.1.2.2 : ℝ)) ∈ freeEnds := by
    rintro ⟨⟨c, c'⟩, ⟨⟨hx, -⟩, ⟨hx', -⟩, -⟩, hz⟩
    obtain ⟨γ, -⟩ := exists_mk_eq_verticalEnds c
    obtain ⟨γ', -⟩ := exists_mk_eq_verticalEnds c'
    refine ⟨(nonempty_zPath_neg_cubic hx).1 ⟨γ⟩, (nonempty_zPath_cubic hx').1 ⟨γ'⟩, fun h ↦ hz ?_⟩
    exact ⟨rfl, Or.inl (congrArg TotalSpace.toOnePoint (LineBundle.ext rfl h))⟩
  refine ⟨Equiv.ofBijective (fun z ↦ ⟨_, hmem z⟩) ⟨?_, ?_⟩, fun _ ↦ rfl⟩
  · rintro ⟨⟨c, c'⟩, hz⟩ ⟨⟨c₁, c₁'⟩, hz₁⟩ h
    obtain ⟨⟨hx, _⟩, ⟨hx', _⟩, _⟩ := hz.1
    obtain ⟨⟨hx₁, _⟩, ⟨hx₁', _⟩, _⟩ := hz₁.1
    obtain ⟨γ, hγ, -⟩ := exists_mk_eq_verticalEnds c
    obtain ⟨γ', hγ', -⟩ := exists_mk_eq_verticalEnds c'
    obtain ⟨γ₁, hγ₁, -⟩ := exists_mk_eq_verticalEnds c₁
    obtain ⟨γ₁', hγ₁', -⟩ := exists_mk_eq_verticalEnds c₁'
    obtain ⟨⟨⟨⟨⟩, x⟩, ⟨⟩, y⟩, c⟩ := c
    obtain ⟨⟨⟨⟨⟩, x'⟩, ⟨⟩, y'⟩, c'⟩ := c'
    obtain ⟨⟨⟨⟨⟩, x₁⟩, ⟨⟩, y₁⟩, c₁⟩ := c₁
    obtain ⟨⟨⟨⟨⟩, x₁'⟩, ⟨⟩, y₁'⟩, c₁'⟩ := c₁'
    have h₁ : y = y₁ := congrArg (fun v : freeEnds ↦ v.1.1) h
    have h₂ : y' = y₁' := congrArg (fun v : freeEnds ↦ v.1.2) h
    change x = 1 at hx
    change x₁ = 1 at hx₁
    change x' = 0 at hx'
    change x₁' = 0 at hx₁'
    subst hx hx' hx₁ hx₁' h₁ h₂
    exact Subtype.ext (Prod.ext
      (hγ.symm.trans ((mk_eq_mk_of_equivalent (equivalent_of_point hf' γ γ₁)).trans hγ₁))
      (hγ'.symm.trans ((mk_eq_mk_of_equivalent (equivalent_of_point hf γ' γ₁')).trans hγ₁')))
  · rintro ⟨⟨u, w⟩, ⟨hu₀, hu₁⟩, ⟨hw₁, hw₀⟩, huw⟩
    obtain ⟨γ⟩ := (nonempty_zPath_neg_cubic (h := fun _ ↦ 0) (η := fun _ ↦ ()) (x := ⟨(), 1⟩)
      (y := ⟨(), u⟩) rfl).2 ⟨hu₀, hu₁⟩
    obtain ⟨γ'⟩ := (nonempty_zPath_cubic (h := fun _ ↦ 0) (η := fun _ ↦ ()) (x := ⟨(), 0⟩)
      (y := ⟨(), w⟩) rfl).2 ⟨hw₁, hw₀⟩
    refine ⟨⟨(ZPathSpace.mk _ γ, ZPathSpace.mk _ γ'), ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩, ?_⟩, rfl⟩
    rintro ⟨-, h | h | h⟩
    · exact huw (by simpa [TotalSpace.toOnePoint, ZPathSpace.mk] using h)
    · exact OnePoint.coe_ne_infty _ h
    · exact OnePoint.coe_ne_infty _ h

instance : ConnectedSpace UnitInterval := inferInstanceAs (ConnectedSpace (Icc (0 : ℝ) 1))

instance : Nontrivial UnitInterval := inferInstanceAs (Nontrivial (Icc (0 : ℝ) 1))

/-- The points of the interval with coordinates outside a finite set are dense. -/
theorem dense_compl_coord (S : Finset ℝ) : Dense {t : UnitInterval | t.val ∉ S} :=
  (dense_univ.sdiff_finite (S.finite_toSet.preimage
    (Subtype.val_injective (p := fun x ↦ x ∈ Icc (0 : ℝ) 1)).injOn)).mono fun _ ht ↦ ht.2

/-- The part of the square that corresponds to the separated paths with different free ends: the
coordinates `(s, t)` stand for the free ends `s / (1 - s)` and `1 - t / (1 - t)`. -/
def separatedPart : Set Square :=
  {z | (z.coord 0 < 1 ∧ z.coord 0 ≠ 1 / 2) ∧ (z.coord 1 < 1 ∧ z.coord 1 ≠ 1 / 2) ∧
    2 * z.coord 0 + 2 * z.coord 1 - 3 * z.coord 0 * z.coord 1 ≠ 1}

theorem isOpen_separatedPart : IsOpen separatedPart := by
  have h₀ := Square.continuous_coord 0
  have h₁ := Square.continuous_coord 1
  exact ((isOpen_lt h₀ continuous_const).inter (isOpen_ne_fun h₀ continuous_const)).inter
    (((isOpen_lt h₁ continuous_const).inter (isOpen_ne_fun h₁ continuous_const)).inter
      (isOpen_ne_fun (((continuous_const.mul h₀).add (continuous_const.mul h₁)).sub
        ((continuous_const.mul h₀).mul h₁)) continuous_const))

theorem dense_separatedPart : Dense separatedPart := by
  refine dense_iff_inter_open.2 fun U hU ⟨z, hz⟩ ↦ ?_
  have hz' : ![z 0, z 1] = z := List.ofFn_inj.1 rfl
  have h₀ : Continuous fun s : UnitInterval ↦ (![s, z 1] : Fin 2 → UnitInterval) :=
    continuous_pi fun i ↦ by fin_cases i; exacts [continuous_id, continuous_const]
  obtain ⟨s, hs, hsU⟩ := (dense_compl_coord {1, 1 / 2}).inter_open_nonempty _ (hU.preimage h₀)
    ⟨z 0, by show ![z 0, z 1] ∈ U; rwa [hz']⟩
  have h₁ : Continuous fun t : UnitInterval ↦ (![s, t] : Fin 2 → UnitInterval) :=
    continuous_pi fun i ↦ by fin_cases i; exacts [continuous_const, continuous_id]
  obtain ⟨t, ht, htU⟩ := (dense_compl_coord {1, 1 / 2,
    (1 - 2 * s.val) / (2 - 3 * s.val)}).inter_open_nonempty _ (hU.preimage h₁) ⟨z 1, hs⟩
  have hsU' : s.val ∉ ({1, 1 / 2} : Finset ℝ) := hsU
  have htU' : t.val ∉ ({1, 1 / 2, (1 - 2 * s.val) / (2 - 3 * s.val)} : Finset ℝ) := htU
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hsU' htU'
  refine ⟨![s, t], ht, ⟨lt_of_le_of_ne s.mem.2 hsU'.1, hsU'.2⟩,
    ⟨lt_of_le_of_ne t.mem.2 htU'.1, htU'.2.1⟩, fun h ↦ ?_⟩
  have h' : 2 * s.val + 2 * t.val - 3 * s.val * t.val = 1 := h
  rcases eq_or_ne (2 - 3 * s.val) 0 with h₂ | h₂
  · rw [show s.val = 2 / 3 by linarith] at h'
    linarith
  · exact htU'.2.2 ((eq_div_iff h₂).2 (by linarith))

theorem ungap_mem_Ico {d : ℝ} (hd : 0 ≤ d) : ungap d ∈ Ico (0 : ℝ) 1 :=
  ⟨div_nonneg hd (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

theorem gap_ungap' {d : ℝ} (hd : 0 ≤ d) : gap (ungap d) = d := by
  rcases hd.eq_or_lt with rfl | hd
  · simp [gap, ungap]
  · exact gap_ungap hd

/-- The free ends of the separated path at a point of `separatedPart`. -/
theorem equiv_separatedPart : ∃ e : separatedPart ≃ freeEnds,
    ∀ z, (e z).1 = (gap (z.1.coord 0), 1 - gap (z.1.coord 1)) := by
  -- the conditions on the free ends, in terms of the coordinates of the square
  have key : ∀ s t : ℝ, s < 1 → t < 1 → ((gap s = 1 ↔ s = 1 / 2) ∧
      (gap s = 1 - gap t ↔ 2 * s + 2 * t - 3 * s * t = 1)) := by
    intro s t hs ht
    have hs' : 1 - s ≠ 0 := by linarith
    have ht' : 1 - t ≠ 0 := by linarith
    constructor
    · rw [gap, div_eq_one_iff_eq hs']
      constructor <;> intro h <;> linarith
    · rw [gap, gap, one_sub_div ht', div_eq_div_iff hs' ht']
      constructor <;> intro h <;> linarith
  have hmem : ∀ z : separatedPart, (gap (z.1.coord 0), 1 - gap (z.1.coord 1)) ∈ freeEnds := by
    rintro ⟨z, ⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅⟩
    refine ⟨⟨div_nonneg (z.coord_mem 0).1 (by linarith), fun h ↦ h₂ ((key _ 0 h₁ one_pos).1.1 h)⟩,
      ⟨?_, fun h ↦ h₄ ((key _ 0 h₃ one_pos).1.1 (sub_eq_zero.1 h).symm)⟩,
      fun h ↦ h₅ ((key _ _ h₁ h₃).2.1 h)⟩
    have := div_nonneg (z.coord_mem 1).1 (by linarith : 0 ≤ 1 - z.coord 1)
    show 1 - gap (z.coord 1) ≤ 1
    rw [gap]
    linarith
  have hcoord : ∀ v : freeEnds,
      (Square.mk (ungap v.1.1) (ungap (1 - v.1.2))).coord 0 = ungap v.1.1 ∧
        (Square.mk (ungap v.1.1) (ungap (1 - v.1.2))).coord 1 = ungap (1 - v.1.2) := fun v ↦
    ⟨Square.coord_mk_zero _ (Ico_subset_Icc_self (ungap_mem_Ico v.2.1.1)),
      Square.coord_mk_one _ (Ico_subset_Icc_self (ungap_mem_Ico (sub_nonneg.2 v.2.2.1.1)))⟩
  refine ⟨⟨fun z ↦ ⟨_, hmem z⟩, fun v ↦ ⟨Square.mk (ungap v.1.1) (ungap (1 - v.1.2)), ?_⟩,
    fun z ↦ ?_, fun v ↦ ?_⟩, fun _ ↦ rfl⟩
  · have h₀ := ungap_mem_Ico v.2.1.1
    have h₁ := ungap_mem_Ico (sub_nonneg.2 v.2.2.1.1)
    have g₀ := gap_ungap' v.2.1.1
    have g₁ := gap_ungap' (sub_nonneg.2 v.2.2.1.1)
    simp only [separatedPart, mem_ofPred_eq, hcoord v]
    refine ⟨⟨h₀.2, fun h ↦ v.2.1.2 (g₀ ▸ (key _ 0 h₀.2 one_pos).1.2 h)⟩,
      ⟨h₁.2, fun h ↦ v.2.2.1.2 ?_⟩, fun h ↦ v.2.2.2 ?_⟩
    · have := g₁.symm.trans ((key _ 0 h₁.2 one_pos).1.2 h)
      linarith
    · have := (key _ _ h₀.2 h₁.2).2.2 h
      rw [g₀, g₁] at this
      linarith
  · refine Subtype.ext (Square.ext fun i ↦ ?_)
    fin_cases i
    · exact (hcoord ⟨_, hmem z⟩).1.trans (ungap_gap z.2.1.1)
    · refine (hcoord ⟨_, hmem z⟩).2.trans ?_
      show ungap (1 - (1 - gap (z.1.coord 1))) = z.1.coord 1
      rw [sub_sub_cancel, ungap_gap z.2.2.1.1]
  · refine Subtype.ext (Prod.ext ?_ ?_)
    · show gap ((Square.mk _ _).coord 0) = v.1.1
      rw [(hcoord v).1, gap_ungap' v.2.1.1]
    · show 1 - gap ((Square.mk _ _).coord 1) = v.1.2
      rw [(hcoord v).2, gap_ungap' (sub_nonneg.2 v.2.2.1.1), sub_sub_cancel]

/-- The positions of the free ends, with the point at infinity for `s = 1` and for `t = 1`. -/
def separatedPos (z : Square) :
    (TotalSpace (OnePoint ℝ) fun b ↦ OnePoint (Bundle.Trivial Unit ℝ b)) ×
      (TotalSpace (OnePoint ℝ) fun b ↦ OnePoint (Bundle.Trivial Unit ℝ b)) :=
  (⟨(), if z.coord 0 < 1 then (gap (z.coord 0) : OnePoint ℝ) else OnePoint.infty⟩,
    ⟨(), if z.coord 1 < 1 then ((1 - gap (z.coord 1) : ℝ) : OnePoint ℝ) else OnePoint.infty⟩)

end Prep

end MorseChainSanity
