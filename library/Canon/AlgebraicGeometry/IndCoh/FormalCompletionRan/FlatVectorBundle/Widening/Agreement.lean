import Canon.AlgebraicGeometry.IndCoh.FormalCompletionRan.FlatVectorBundle
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Instances.RatLemmas

noncomputable section

namespace VectorBundleCore

variable {R B F ι : Type*} [NontriviallyNormedField R] [NormedAddCommGroup F] [NormedSpace R F]
  [TopologicalSpace B]

/-- The printed form of flatness: every transition function is a constant function on each
connected piece of its overlap.  The print says "constant" of a cover that is fine enough; on a
cover with connected overlaps this is one constant for each overlap
(`hasConstantCoordChanges_iff_of_isPreconnected`). Concretely: for all indices `i j` and every
preconnected set `C` contained in the overlap `baseSet i ∩ baseSet j`, there is a single
continuous linear map `c : F →L[R] F` with `coordChange i j x = c` for all `x ∈ C`.
See more: Frenkel, Langlands correspondence for loop groups, §1.2.2, unnumbered, p. 25. -/
def HasConstantCoordChanges (Z : VectorBundleCore R B F ι) : Prop :=
  ∀ i j, ∀ C ⊆ Z.baseSet i ∩ Z.baseSet j, IsPreconnected C →
    ∃ c : F →L[R] F, ∀ x ∈ C, Z.coordChange i j x = c

/-- If every overlap is preconnected, the printed form of flatness asks for one constant on each
overlap. -/
theorem hasConstantCoordChanges_iff_of_isPreconnected {Z : VectorBundleCore R B F ι}
    (h : ∀ i j, IsPreconnected (Z.baseSet i ∩ Z.baseSet j)) :
    Z.HasConstantCoordChanges ↔
      ∀ i j, ∃ c : F →L[R] F, ∀ x ∈ Z.baseSet i ∩ Z.baseSet j, Z.coordChange i j x = c :=
  ⟨fun hZ i j => hZ i j _ subset_rfl (h i j), fun hZ i j _ hC _ =>
    (hZ i j).imp fun _ hc x hx => hc x (hC hx)⟩

/-- On a flat bundle core, a transition function takes the same value at any two points of a
preconnected subset of its overlap. -/
theorem IsFlat.coordChange_eq_of_isPreconnected {Z : VectorBundleCore R B F ι} (hZ : Z.IsFlat)
    {i j : ι} {C : Set B} (hC : C ⊆ Z.baseSet i ∩ Z.baseSet j) (h : IsPreconnected C) {x y : B}
    (hx : x ∈ C) (hy : y ∈ C) : Z.coordChange i j x = Z.coordChange i j y := by
  have : PreconnectedSpace C := Subtype.preconnectedSpace h
  exact ((hZ i j).comp_continuous (continuous_inclusion hC)).apply_eq_of_preconnectedSpace
    ⟨x, hx⟩ ⟨y, hy⟩

/-- A flat bundle core has the printed form of flatness, over any base and for any cover. -/
theorem IsFlat.hasConstantCoordChanges {Z : VectorBundleCore R B F ι} (hZ : Z.IsFlat) :
    Z.HasConstantCoordChanges := by
  intro i j C hC h
  obtain rfl | ⟨y, hy⟩ := C.eq_empty_or_nonempty
  · exact ⟨0, fun x hx => hx.elim⟩
  · exact ⟨Z.coordChange i j y, fun x hx => hZ.coordChange_eq_of_isPreconnected hC h hx hy⟩

/-- Over a locally connected base, as a manifold is, the printed form of flatness gives a flat
bundle core. -/
theorem isFlat_of_hasConstantCoordChanges [LocallyConnectedSpace B]
    {Z : VectorBundleCore R B F ι} (h : Z.HasConstantCoordChanges) : Z.IsFlat := by
  intro i j
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  obtain ⟨c, hc⟩ := h i j (connectedComponentIn (Z.baseSet i ∩ Z.baseSet j) x)
    (connectedComponentIn_subset _ _) isPreconnected_connectedComponentIn
  refine ⟨Subtype.val ⁻¹' connectedComponentIn (Z.baseSet i ∩ Z.baseSet j) x,
    ((Z.isOpen_baseSet i).inter (Z.isOpen_baseSet j)).connectedComponentIn.preimage
      continuous_subtype_val, mem_connectedComponentIn x.2, fun y hy => ?_⟩
  exact (hc y hy).trans (hc x (mem_connectedComponentIn x.2)).symm

/-- Over a locally connected base a bundle core is flat exactly when it has the printed form of
flatness. -/
theorem isFlat_iff_hasConstantCoordChanges [LocallyConnectedSpace B]
    {Z : VectorBundleCore R B F ι} : Z.IsFlat ↔ Z.HasConstantCoordChanges :=
  ⟨IsFlat.hasConstantCoordChanges, isFlat_of_hasConstantCoordChanges⟩

/-- If every overlap is preconnected, a bundle core is flat exactly when every transition
function is one constant on its overlap; the base may be any space. -/
theorem isFlat_iff_of_isPreconnected {Z : VectorBundleCore R B F ι}
    (h : ∀ i j, IsPreconnected (Z.baseSet i ∩ Z.baseSet j)) :
    Z.IsFlat ↔
      ∀ i j, ∃ c : F →L[R] F, ∀ x ∈ Z.baseSet i ∩ Z.baseSet j, Z.coordChange i j x = c :=
  ⟨fun hZ => (hasConstantCoordChanges_iff_of_isPreconnected h).1 hZ.hasConstantCoordChanges,
    fun hZ i j => (hZ i j).elim fun _ hc =>
      IsLocallyConstant.of_constant _ fun x y => (hc x x.2).trans (hc y y.2).symm⟩

/-- A point of the unit circle other than `1` and `-1` has non-zero imaginary part. -/
theorem circle_im_ne_zero {z : Circle} (h1 : (z : ℂ) ≠ 1) (h2 : (z : ℂ) ≠ -1) :
    (z : ℂ).im ≠ 0 := by
  intro h
  have hn := Circle.normSq_coe z
  rw [Complex.normSq_apply, h, mul_zero, add_zero, mul_self_eq_one_iff] at hn
  rcases hn with hn | hn
  · exact h1 (Complex.ext (by simpa using hn) (by simpa using h))
  · exact h2 (Complex.ext (by simpa using hn) (by simpa using h))

/-- A non-zero real number divided by its absolute value squares to `1`. -/
theorem div_abs_mul_self {a : ℝ} (ha : a ≠ 0) : a / |a| * (a / |a|) = 1 := by
  rw [div_mul_div_comm, abs_mul_abs_self, div_self (mul_self_ne_zero.2 ha)]

/-- The flat Möbius bundle on the unit circle. The circle is covered by two arcs, the
complement of `1` and the complement of `-1`; their overlap has two components, the upper and
the lower half circle, and the transition function between the two arcs is `1` on the upper
half and `-1` on the lower half. -/
def mobiusCircle : VectorBundleCore ℝ Circle ℝ Bool where
  baseSet i := {z : Circle | (z : ℂ) ≠ if i then -1 else 1}
  isOpen_baseSet _ := isOpen_ne_fun continuous_subtype_val continuous_const
  indexAt z := decide ((z : ℂ) = 1)
  mem_baseSet_at z := by
    by_cases h : (z : ℂ) = 1
    · simp only [Set.mem_ofPred_eq, h, decide_true, if_true]
      norm_num
    · simp [h]
  coordChange i j z :=
    (if i = j then 1 else (z : ℂ).im / |(z : ℂ).im|) • ContinuousLinearMap.id ℝ ℝ
  coordChange_self i x _ v := by simp
  continuousOn_coordChange i j := by
    by_cases hij : i = j
    · simp only [hij, if_true]
      exact continuousOn_const
    · simp only [hij, if_false]
      have hc : Continuous fun z : Circle => (z : ℂ).im :=
        Complex.continuous_im.comp continuous_subtype_val
      refine (hc.continuousOn.div hc.abs.continuousOn fun x hx => ?_).smul continuousOn_const
      refine abs_ne_zero.2 (circle_im_ne_zero ?_ ?_) <;>
          cases i <;> cases j <;> simp_all
  coordChange_comp i j k x hx v := by
    have hx' : i ≠ j → (x : ℂ).im ≠ 0 := fun hij =>
      circle_im_ne_zero (by cases i <;> cases j <;> simp_all)
        (by cases i <;> cases j <;> simp_all)
    cases i <;> cases j <;> cases k <;> simp <;>
      rw [← mul_assoc, div_abs_mul_self (hx' (by decide)), one_mul]

/-- The two charts of the flat Möbius bundle: the circle without `1` and without `-1`. -/
theorem mobiusCircle_baseSet (i : Bool) :
    mobiusCircle.baseSet i = {z : Circle | (z : ℂ) ≠ if i then -1 else 1} :=
  rfl

/-- The transition functions of the flat Möbius bundle. -/
theorem mobiusCircle_coordChange (i j : Bool) (z : Circle) :
    mobiusCircle.coordChange i j z =
      (if i = j then 1 else (z : ℂ).im / |(z : ℂ).im|) • ContinuousLinearMap.id ℝ ℝ :=
  rfl

/-- A point where two different charts of the flat Möbius bundle overlap has non-zero
imaginary part. -/
theorem mobiusCircle_im_ne_zero {i j : Bool} (hij : i ≠ j) {z : Circle}
    (hz : z ∈ mobiusCircle.baseSet i ∩ mobiusCircle.baseSet j) : (z : ℂ).im ≠ 0 := by
  rw [mobiusCircle_baseSet, mobiusCircle_baseSet] at hz
  exact circle_im_ne_zero (by cases i <;> cases j <;> simp_all)
    (by cases i <;> cases j <;> simp_all)

/-- The flat Möbius bundle is flat: its transition functions are locally constant. -/
theorem mobiusCircle_isFlat : mobiusCircle.IsFlat := by
  intro i j
  by_cases hij : i = j
  · refine IsLocallyConstant.of_constant _ fun x y => ?_
    simp [mobiusCircle_coordChange, hij]
  · rw [IsLocallyConstant.iff_exists_open]
    intro x
    have hc : Continuous fun y : ↥(mobiusCircle.baseSet i ∩ mobiusCircle.baseSet j) =>
        ((y : Circle) : ℂ).im :=
      Complex.continuous_im.comp (continuous_subtype_val.comp continuous_subtype_val)
    rcases (mobiusCircle_im_ne_zero hij x.2).lt_or_gt with h | h
    · refine ⟨{y | ((y : Circle) : ℂ).im < 0}, isOpen_lt hc continuous_const, h, fun y hy => ?_⟩
      have hy' : ((y : Circle) : ℂ).im < 0 := hy
      simp only [mobiusCircle_coordChange, hij, if_false]
      rw [abs_of_neg hy', abs_of_neg h, div_neg, div_neg, div_self hy'.ne, div_self h.ne]
    · refine ⟨{y | 0 < ((y : Circle) : ℂ).im}, isOpen_lt continuous_const hc, h, fun y hy => ?_⟩
      have hy' : 0 < ((y : Circle) : ℂ).im := hy
      simp only [mobiusCircle_coordChange, hij, if_false]
      rw [abs_of_pos hy', abs_of_pos h, div_self hy'.ne', div_self h.ne']

/-- The flat Möbius bundle has the printed form of flatness: its transition function is constant
on the upper and on the lower half of the circle. -/
theorem mobiusCircle_hasConstantCoordChanges : mobiusCircle.HasConstantCoordChanges :=
  mobiusCircle_isFlat.hasConstantCoordChanges

/-- The transition function of the flat Möbius bundle is not constant on the whole overlap of its
two charts: it is `1` at `i` and `-1` at `-i`. -/
theorem mobiusCircle_not_exists_coordChange_eq :
    ¬ ∃ c : ℝ →L[ℝ] ℝ, ∀ z ∈ mobiusCircle.baseSet false ∩ mobiusCircle.baseSet true,
      mobiusCircle.coordChange false true z = c := by
  rintro ⟨c, hc⟩
  have him : ∀ t : ℝ, ((Circle.exp t : Circle) : ℂ).im = Real.sin t := fun t => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hmem : ∀ t : ℝ, Real.sin t ≠ 0 →
      Circle.exp t ∈ mobiusCircle.baseSet false ∩ mobiusCircle.baseSet true := by
    intro t ht
    simp only [mobiusCircle_baseSet, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun h' => ht ?_, fun h' => ht ?_⟩ <;> rw [← him t, h'] <;> simp
  have e1 := hc _ (hmem (Real.pi / 2) (by rw [Real.sin_pi_div_two]; norm_num))
  have e2 := hc _ (hmem (-(Real.pi / 2)) (by rw [Real.sin_neg, Real.sin_pi_div_two]; norm_num))
  have e := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) (e1.trans e2.symm)
  simp only [mobiusCircle_coordChange, him, Real.sin_neg, Real.sin_pi_div_two] at e
  norm_num at e

/-- A real line bundle core over the rational numbers with two charts, each the whole base, and
the transition functions `x ↦ exp x` and `x ↦ exp (-x)`. -/
def expRat : VectorBundleCore ℝ ℚ ℝ Bool where
  baseSet _ := Set.univ
  isOpen_baseSet _ := isOpen_univ
  indexAt _ := true
  mem_baseSet_at _ := Set.mem_univ _
  coordChange i j x :=
    Real.exp (x * ((if j then 1 else 0) - (if i then 1 else 0))) • ContinuousLinearMap.id ℝ ℝ
  coordChange_self i x _ v := by simp
  continuousOn_coordChange i j :=
    ((Real.continuous_exp.comp (Rat.continuous_coe_real.mul continuous_const)).smul
      continuous_const).continuousOn
  coordChange_comp i j k x _ v := by
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul, ← Real.exp_add]
    ring_nf

/-- Over a base that is not locally connected the printed form of flatness says less: over the
rational numbers, whose connected subsets are points, every bundle core has it. -/
theorem not_forall_hasConstantCoordChanges_imp_isFlat :
    ¬ ∀ Z : VectorBundleCore ℝ ℚ ℝ Bool, Z.HasConstantCoordChanges → Z.IsFlat := by
  intro h
  have hf := h expRat fun i j C _ hC => by
    obtain rfl | ⟨y, hy⟩ := C.eq_empty_or_nonempty
    · exact ⟨0, fun x hx => hx.elim⟩
    · exact ⟨_, fun x hx => congrArg _ (hC.subsingleton hx hy)⟩
  obtain ⟨U, hU, h0, hc⟩ :=
    (IsLocallyConstant.iff_exists_open _).1 (hf false true) ⟨0, trivial, trivial⟩
  refine not_isOpen_singleton (0 : ℚ) ?_
  convert (isOpen_univ.inter isOpen_univ).isOpenMap_subtype_val U hU
  refine Set.eq_of_subset_of_subset (Set.singleton_subset_iff.2 ⟨_, h0, rfl⟩) ?_
  rintro _ ⟨x, hx, rfl⟩
  have e := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) (hc x hx)
  simpa [expRat] using e

end VectorBundleCore
