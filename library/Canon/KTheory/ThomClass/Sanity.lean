import Canon.KTheory.ThomClass
import Canon.Lemmas.KTheory.FHT.PairingTransport
import Canon.Lemmas.KTheory.FiniteGroup
import Canon.Lemmas.KTheory.PointRank
import Canon.Lemmas.KTheory.PushForward.OpenEmbedding
import Canon.Lemmas.KTheory.ScalarTwisting
import Canon.Lemmas.KTheory.SignedPlane
import Canon.Lemmas.KTheory.SpinorSum
import Canon.Lemmas.KTheory.UnitClass
import Canon.Lemmas.KTheory.UnitalSections
import Canon.Lemmas.KTheory.UntwistedFactor
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.FieldTheory.KrullTopology
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Canon.Lemmas.KTheory.CompactThom.TwistedThom

/-!
# Tests for spinors, Thom classes and push-forwards

The spinors of the standard representation of the circle on `ℂ` and those of the zero
representation.  A Thom class has compact support, that is rank zero at infinity, and restricts at
the origin to even minus odd spinors, `1 - z` for the circle.  Over a point the Thom image of the
unit is the Thom class, the ranks multiply, and a Thom image is a push-forward along the identity.
A form that stays bounded, a negative form and an odd dimension have no spinors, and none are
compatible with a reflection of the plane.

The Thom class of a direct sum is the exterior product of the Thom classes.  Over any space with any
twisting a class of rank zero has exactly one Thom image, which restricts to the zero section as the
multiple by even minus odd spinors, and Thom images commute with exterior products.  For a compact
group each class over the product is the Thom image of exactly one class: the Thom isomorphism.

A push-forward along an open embedding has rank zero off the image, and in the image the rank of the
class times that of the Thom class.  For a given identification of the twistings a class with
compact support has exactly one push-forward.  All identifications give the same one without
twisting, or if the automorphisms of the twisting fix the class, but not in general: on the plane
with two signs they can exchange the classes of the two lines.
-/

namespace KTheory.ThomClassTests

open scoped ComplexConjugate
open Matrix CompactOperatorBundle Filter

noncomputable section

/-! ### Spinors -/

/-- Clifford multiplication by `z` on `Λ ℂ`: from `1` to `z`, and back by the conjugate. -/
def circleClifford : ℂ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun z := !![0, conj z; z, 0]
  map_add' z w := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' c z := by ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.real_smul]

/-- The action of the circle on `Λ ℂ`. -/
def circleRep : Circle →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun g := Matrix.diagonal ![1, (g : ℂ)]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' g h := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- **Example.** The spinors `ℂ ⊕ ℂ` of the standard representation of the circle. -/
def circleSpinors : SpinorModule Circle ℂ fun z => Complex.normSq z where
  m := 1
  finiteDimensional := inferInstance
  finrank_eq := by simp
  rep := circleRep
  continuous_rep := continuous_matrix fun i j => by
    fin_cases i <;> fin_cases j <;> simp [circleRep] <;> fun_prop
  rep_mem_unitary g := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [circleRep, star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two,
        Complex.mul_conj, Circle.normSq_coe]
  even := ![true, false]
  rep_even g i j h := by fin_cases i <;> fin_cases j <;> simp [circleRep] at h ⊢
  clifford := circleClifford
  continuous_clifford := continuous_matrix fun i j => by
    fin_cases i <;> fin_cases j <;> simp [circleClifford] <;> fun_prop
  clifford_odd v i j h := by fin_cases i <;> fin_cases j <;> simp [circleClifford] at h ⊢
  clifford_conjTranspose v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [circleClifford]
  clifford_mul_self v := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [circleClifford, Matrix.mul_apply, Fin.sum_univ_two, Complex.normSq_eq_conj_mul_self,
        mul_comm]
  rep_clifford g v := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [circleRep, circleClifford, Circle.smul_def, Matrix.mul_apply, Fin.sum_univ_two]
    rw [mul_comm _ (conj v), mul_assoc, ← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe]
    simp
  continuous_form := Complex.continuous_normSq
  tendsto_form := by
    simp only [Complex.normSq_eq_norm_sq]
    exact (tendsto_pow_atTop two_ne_zero).comp (tendsto_norm_cocompact_atTop (E := ℂ))
  form_pos _ hv := Complex.normSq_pos.2 hv

/-- **Example.** The spinors of the zero representation: a line of even spinors. -/
def pointSpinors (G : Type*) [Group G] [TopologicalSpace G] :
    SpinorModule G PUnit.{1} fun _ => 0 where
  m := 0
  finiteDimensional := inferInstance
  finrank_eq := Module.finrank_zero_of_subsingleton
  rep := 1
  continuous_rep := continuous_const
  rep_mem_unitary _ := by simp
  even _ := true
  rep_even _ i j h := absurd rfl h
  clifford := 0
  continuous_clifford := continuous_const
  clifford_odd _ _ _ _ := rfl
  clifford_conjTranspose _ := by simp
  clifford_mul_self _ := by simp
  rep_clifford _ _ := by simp
  continuous_form := continuous_const
  tendsto_form := by simp
  form_pos v hv := absurd (Subsingleton.elim v 0) hv

/-- Spinors make the topology of the representation that of a subspace of matrices, closed in
them: it is the Euclidean one. -/
theorem isClosedEmbedding_clifford {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [MulAction G V] {q : V → ℝ} (S : SpinorModule G V q) :
    Topology.IsClosedEmbedding S.clifford := by
  have hinj : Function.Injective S.clifford := by
    refine (injective_iff_map_eq_zero S.clifford).2 fun v hv => ?_
    by_contra hne
    have i : Fin (2 ^ S.m) := ⟨0, Nat.two_pow_pos _⟩
    have h := congrFun (congrFun (S.clifford_mul_self v) i) i
    simp [hv] at h
    exact (S.form_pos v hne).ne' (Complex.ofReal_eq_zero.1 h.symm)
  refine .of_continuous_injective_isClosedMap S.continuous_clifford hinj
    (IsProperMap.isClosedMap ?_)
  have : WeaklyLocallyCompactSpace (Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) ℂ) :=
    inferInstanceAs (WeaklyLocallyCompactSpace (Fin (2 ^ S.m) → Fin (2 ^ S.m) → ℂ))
  refine isProperMap_iff_tendsto_cocompact.2 ⟨S.continuous_clifford, ?_⟩
  refine (hasBasis_cocompact.tendsto_right_iff).2 fun K hK => ?_
  have i : Fin (2 ^ S.m) := ⟨0, Nat.two_pow_pos _⟩
  have hc : Continuous fun M : Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) ℂ => (M * M) i i :=
    (continuous_id.matrix_mul continuous_id).matrix_elem i i
  obtain ⟨R, hR⟩ := (hK.image hc).isBounded.exists_norm_le
  filter_upwards [S.tendsto_form (eventually_gt_atTop R)] with v (hv : R < q v) hmem
  have h : ‖(S.clifford v * S.clifford v) i i‖ ≤ R := hR _ ⟨_, hmem, rfl⟩
  rw [S.clifford_mul_self v] at h
  simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Complex.norm_real,
    Real.norm_eq_abs] at h
  exact absurd ((le_abs_self _).trans h) (not_le.2 hv)

/-- Clifford multiplication by a unit vector is unitary. -/
theorem clifford_mem_unitaryGroup {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [MulAction G V] {q : V → ℝ} (S : SpinorModule G V q) {v : V}
    (hv : q v = 1) : S.clifford v ∈ Matrix.unitaryGroup (Fin (2 ^ S.m)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, S.clifford_conjTranspose,
    S.clifford_mul_self, hv, Complex.ofReal_one, one_smul]

/-- The standard representation of the circle has spinors. -/
theorem nonempty_spinorModule_circle :
    Nonempty (SpinorModule Circle ℂ fun z => Complex.normSq z) :=
  ⟨circleSpinors⟩

/-- A form that is zero has no spinors on a plane: it does not grow. -/
theorem isEmpty_spinorModule_zero_form : IsEmpty (SpinorModule Circle ℂ fun _ => (0 : ℝ)) :=
  ⟨fun S => by
    obtain ⟨z, hz⟩ := (S.tendsto_form.eventually (eventually_gt_atTop (0 : ℝ))).exists
    exact lt_irrefl _ hz⟩

/-- The plane with the topology of its first coordinate. -/
def FirstCoordPlane : Type := ℝ × ℝ

instance instFirstCoordPlaneAddCommGroup : AddCommGroup FirstCoordPlane :=
  inferInstanceAs (AddCommGroup (ℝ × ℝ))

instance instFirstCoordPlaneModule : Module ℝ FirstCoordPlane :=
  inferInstanceAs (Module ℝ (ℝ × ℝ))

instance instFirstCoordPlaneTopologicalSpace : TopologicalSpace FirstCoordPlane :=
  TopologicalSpace.induced Prod.fst inferInstance

instance instFirstCoordPlaneMulAction : MulAction Unit FirstCoordPlane where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The square of one coordinate of a plane has no spinors: it is not positive definite. -/
theorem isEmpty_spinorModule_degenerate :
    IsEmpty (SpinorModule Unit FirstCoordPlane fun x => x.1 ^ 2) :=
  ⟨fun S => by
    refine lt_irrefl (0 : ℝ) ?_
    have h := S.form_pos ((0, 1) : ℝ × ℝ) fun h => one_ne_zero (congrArg Prod.snd h)
    simp at h⟩

/-- A negative form has no spinors. -/
theorem isEmpty_spinorModule_negative :
    IsEmpty (SpinorModule Circle ℂ fun z => -Complex.normSq z) :=
  ⟨fun S => by
    have := S.form_nonneg 1
    norm_num at this⟩

/-- Spinors are unitary: the real numbers do not act on a line of spinors by the exponential. -/
theorem not_exists_spinorModule_exp :
    ¬ ∃ S : SpinorModule (Multiplicative ℝ) PUnit.{1} fun _ => 0,
      ∀ t i, S.rep t i i = (Real.exp t.toAdd : ℂ) := by
  rintro ⟨S, hS⟩
  have h := entry_norm_bound_of_unitary (S.rep_mem_unitary (Multiplicative.ofAdd 1))
    ⟨0, Nat.two_pow_pos _⟩ ⟨0, Nat.two_pow_pos _⟩
  rw [hS, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, toAdd_ofAdd] at h
  exact absurd h (not_le.2 (Real.one_lt_exp_iff.2 one_pos))

/-- A line has no spinors: its dimension is odd. -/
theorem isEmpty_spinorModule_line :
    IsEmpty (SpinorModule Unit (WithTrivialAction Unit ℝ) fun x => x.out ^ 2) :=
  ⟨fun S => by
    have := S.finrank_eq.symm.trans (Module.finrank_self ℝ : Module.finrank ℝ ℝ = 1)
    omega⟩

/-- **Non-example.** Complex conjugation reverses the orientation of the plane, so the Galois group
of `ℂ` over `ℝ` has no spinors on it. -/
theorem isEmpty_spinorModule_conj :
    IsEmpty (SpinorModule (ℂ ≃ₐ[ℝ] ℂ) ℂ fun z => Complex.normSq z) := by
  refine ⟨fun S => ?_⟩
  obtain ⟨m, -, hm, R, -, -, even, hR, c, -, hc, -, hcc, hRc, -, -, -⟩ := S
  obtain rfl : m = 1 := by
    rw [Complex.finrank_real_complex] at hm
    omega
  have h01 : even 0 ≠ even 1 := fun h => by
    have h0 : c 1 = 0 := by
      ext i j
      refine hc 1 i j ?_
      fin_cases i <;> fin_cases j <;> first | rfl | exact h | exact h.symm
    have h1 := congrFun (congrFun (hcc 1) 0) 0
    simp [h0] at h1
  have hs : ∀ (A B : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) (i j), (A * B) i j =
      A i 0 * B 0 j + A i 1 * B 1 j := fun A B i j => by
    rw [Matrix.mul_apply]
    exact Fin.sum_univ_two _
  have h0 : ∀ v, c v 0 1 * c v 1 0 = Complex.normSq v := fun v => by
    have h := congrFun (congrFun (hcc v) 0) 0
    rw [hs, hc v 0 0 rfl] at h
    simpa using h
  have h1 : ∀ v, R Complex.conjAe 0 0 * c v 0 1 =
      c (conj v) 0 1 * R Complex.conjAe 1 1 := fun v => by
    have h := congrFun (congrFun (hRc Complex.conjAe v) 0) 1
    rwa [hs, hs, hR _ 0 1 h01, hc _ 0 0 rfl, zero_mul, zero_mul, add_zero, zero_add] at h
  have hR0 : R Complex.conjAe 0 0 * R Complex.conjAe 0 0 = 1 := by
    have h := congrFun (congrFun (map_mul R Complex.conjAe Complex.conjAe) 0) 0
    rw [show Complex.conjAe * Complex.conjAe = 1 from AlgEquiv.ext fun z => by simp, map_one, hs,
      hR _ 0 1 h01, zero_mul, add_zero] at h
    simpa using h.symm
  have hx : c 1 0 1 ≠ 0 := fun h => by simpa [h] using h0 1
  have hy : c Complex.I 0 1 ≠ 0 := fun h => by simpa [h] using h0 Complex.I
  have h2 := h1 1
  have h3 := h1 Complex.I
  rw [map_one (starRingEnd ℂ), mul_comm] at h2
  rw [Complex.conj_I, map_neg, Matrix.neg_apply, neg_mul, mul_comm, ← mul_neg] at h3
  have h4 : R Complex.conjAe 0 0 = 0 := by
    linear_combination (mul_left_cancel₀ hx h2 + mul_left_cancel₀ hy h3) / 2
  rw [h4, zero_mul] at hR0
  exact zero_ne_one hR0

/-- A space with a positive definite form that is the square of a linear map to matrices is
finite-dimensional. -/
theorem finiteDimensional_of_clifford {V : Type*} [AddCommGroup V] [Module ℝ V] {q : V → ℝ} {n : ℕ}
    (c : V →ₗ[ℝ] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hc : ∀ v, c v * c v = (q v : ℂ) • 1)
    (hq : ∀ v, v ≠ 0 → 0 < q v) : FiniteDimensional ℝ V := by
  refine FiniteDimensional.of_injective c ((injective_iff_map_eq_zero c).2 fun v hv => ?_)
  by_contra hne
  have h := congrFun (congrFun (hc v) ⟨0, Nat.two_pow_pos _⟩) ⟨0, Nat.two_pow_pos _⟩
  simp [hv] at h
  exact (hq v hne).ne' (Complex.ofReal_eq_zero.1 h.symm)

/-- If the elements that fix all spinors are dense in the group, then they are the whole group. -/
theorem rep_eq_one_of_dense {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [MulAction G V] {q : V → ℝ} (S : SpinorModule G V q)
    (h : Dense {g | S.rep g = 1}) : S.rep = 1 :=
  MonoidHom.ext fun g => congrFun (Continuous.ext_on h S.continuous_rep continuous_const
    fun _ hg => hg) g

/-- The character of the spinors is bounded by their rank. -/
theorem norm_trace_rep_le {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [MulAction G V] {q : V → ℝ} (S : SpinorModule G V q) (g : G) :
    ‖(S.rep g).trace‖ ≤ 2 ^ S.m := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun i _ =>
    entry_norm_bound_of_unitary (S.rep_mem_unitary g) i i).trans ?_)
  simp

/-! ### The Thom class -/

section thom

variable {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V] {q : V → ℝ}
  (S : SpinorModule G V q)

/-- The Thom class has compact support: its rank at infinity is zero. -/
theorem augmentation_thomClass :
    (trivialTwisting G V ℂ).augmentation S.thomClass = 0 := by
  rw [SpinorModule.thomClass, map_sub, sub_eq_zero, augmentation, equivariantK0.map_of,
    equivariantK0.map_of]
  refine equivariantK0.of_eq_of_equivalent
    (EquivariantIdempotent.equivalent_of_reindex
      (P := S.graphIdempotent.map _ (trivialTwisting G V ℂ).fstHom_action)
      (Q := S.oddIdempotent.map _ (trivialTwisting G V ℂ).fstHom_action)
      (Equiv.refl _) ?_ fun _ => rfl)
  show ((S.oddProj.map (algebraMap ℂ (Unitization ℂ (trivialTwisting G V ℂ).sectionAlgebra))).map
    (Unitization.fstHom ℂ _)) = (S.graphMatrix).map (Unitization.fstHom ℂ _)
  rw [S.graphMatrix_map_fst]
  ext i j
  simp

omit [ContinuousSMul G V] in
include S in
theorem form_zero : q 0 = 0 := by
  have h := congrFun (congrFun (S.clifford_mul_self 0) ⟨0, Nat.two_pow_pos _⟩)
    ⟨0, Nat.two_pow_pos _⟩
  simpa using h.symm

omit [ContinuousSMul G V] in
theorem graphProj_zero : S.graphProj 0 = S.evenProj := by
  simp [SpinorModule.graphProj, form_zero S]

/-- The values of the matrix of the graph are the graph projections. -/
theorem map_valueAt_graphMatrix (p : (trivialProjectiveRep G ℂ).Frames V) :
    S.graphMatrix.map ((trivialTwisting G V ℂ).valueAt p) = S.graphProj p.1 := by
  ext i j
  rw [map_apply, valueAt_apply]
  simp [SpinorModule.graphMatrix, SpinorModule.scalarSection, Unitization.algebraMap_eq_inl]

/-- The values of the matrix of the odd spinors are the odd projection. -/
theorem map_valueAt_oddMatrix (p : (trivialProjectiveRep G ℂ).Frames V) :
    (S.oddProj.map (algebraMap ℂ (Unitization ℂ (trivialTwisting G V ℂ).sectionAlgebra))).map
      ((trivialTwisting G V ℂ).valueAt p) = S.oddProj := by
  ext i j
  simp

/-- At the origin the Thom class is even minus odd spinors. -/
theorem character_thomClass (p : (trivialProjectiveRep G ℂ).Frames V)
    (hp : ∀ g : G, g • p.1 = p.1) (h0 : p.1 = 0) (g : G) :
    equivariantK0.character g ((trivialTwisting G V ℂ).restrictPoint p hp S.thomClass) =
      ∑ i, if S.even i then S.rep g i i else -S.rep g i i := by
  unfold restrictPoint
  rw [SpinorModule.thomClass, map_sub, equivariantK0.map_of, equivariantK0.map_of,
    map_sub, equivariantK0.character_of, equivariantK0.character_of]
  show Matrix.trace (S.rep g * S.graphMatrix.map _) -
    Matrix.trace (S.rep g * (S.oddProj.map _).map _) = _
  rw [map_valueAt_graphMatrix S p, map_valueAt_oddMatrix S p, h0, graphProj_zero S]
  show (∑ i : Fin (2 ^ S.m), (S.rep g * S.evenProj) i i) -
    (∑ i : Fin (2 ^ S.m), (S.rep g * S.oddProj) i i) = _
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [SpinorModule.evenProj, SpinorModule.oddProj, mul_diagonal, mul_diagonal]
  cases S.even i <;> simp

end thom

/-- The origin of the plane with the standard frame. -/
def planeOrigin : (trivialProjectiveRep Circle ℂ).Frames ℂ := ((0 : ℂ), Frame.one)

/-- The origin is fixed. -/
theorem planeOrigin_fixed (g : Circle) : g • planeOrigin.1 = planeOrigin.1 := by
  simp [planeOrigin]

/-- **Example.** On the standard representation of the circle the Thom class restricts to
`1 - z`. -/
theorem character_thomClass_circle (g : Circle) :
    equivariantK0.character g ((trivialTwisting Circle ℂ ℂ).restrictPoint planeOrigin
      planeOrigin_fixed circleSpinors.thomClass) = 1 - (g : ℂ) := by
  rw [character_thomClass circleSpinors planeOrigin planeOrigin_fixed rfl]
  show ∑ i : Fin 2, _ = _
  rw [Fin.sum_univ_two]
  show (1 : ℂ) + -(g : ℂ) = _
  ring

/-! ### Thom images -/

/-- The point as a space over itself. -/
def pointId (G : Type*) [Group G] : EquivariantMap G PUnit.{1} PUnit.{1} :=
  ⟨ContinuousMap.id _, fun _ _ => rfl⟩

/-- The trivial twisting of the point, pulled back to itself. -/
abbrev pointTwisting (G : Type*) [Group G] [TopologicalSpace G] :=
  (trivialTwisting G PUnit.{1} ℂ).pullback (pointId G)

/-- A frame over the point. -/
def pointFrame (G : Type*) [Group G] [TopologicalSpace G] :
    (trivialTwisting G PUnit.{1} ℂ).PullbackFrames (pointId G) :=
  ⟨(PUnit.unit, (PUnit.unit, Frame.one)), rfl⟩

section image

variable {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V] {q : V → ℝ}

/-- The ranks of a Thom image are the products of those of the class and of the Thom class. -/
theorem rankAt_thomImage {S : SpinorModule G V q} {x : equivariantK0 (pointTwisting G).action}
    {z : equivariantK0 ((trivialTwisting G PUnit.{1} ℂ).pullback
      (compFst (V := V) (pointId G))).action}
    (h : (trivialTwisting G PUnit.{1} ℂ).IsThomImage (pointId G) S x z)
    (r : (trivialProjectiveRep G ℂ).Frames V) :
    ((trivialTwisting G PUnit.{1} ℂ).pullback (compFst (V := V) (pointId G))).rankAt
        (((trivialTwisting G PUnit.{1} ℂ).scalarPairing (pointId G)).frame (pointFrame G) r) z =
      (pointTwisting G).rankAt (pointFrame G) x *
        (trivialTwisting G V ℂ).rankAt r S.thomClass :=
  Pairing.IsProduct.rankAt_eq h _ r

/-- The image of zero is zero. -/
theorem isThomImage_zero (S : SpinorModule G V q) :
    (trivialTwisting G PUnit.{1} ℂ).IsThomImage (pointId G) S 0 0 :=
  Pairing.isProduct_zero_left _ IsHomeomorph.id S.augmentation_thomClass_eq_zero

/-- A scalar section over `V` as one over the product of the point with `V`. -/
def secondFactor : (trivialTwisting G V ℂ).sectionAlgebra →ₙₐ[ℂ]
    ((trivialTwisting G PUnit.{1} ℂ).pullback (compFst (V := V) (pointId G))).sectionAlgebra where
  toFun s := ⟨fun r => s.1 (r.1.1.2, r.1.2.2), by
    obtain ⟨hc, hk, hu, hv⟩ := s.2
    refine ⟨hc.comp (((continuous_snd.comp continuous_fst).comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_snd).comp continuous_subtype_val)),
      fun r => hk _, fun r u => hu (r.1.1.2, r.1.2.2) u, fun ε hε => ?_⟩
    obtain ⟨K, hK, h⟩ := hv ε hε
    refine ⟨(Set.univ : Set PUnit.{1}) ×ˢ K, isCompact_univ.prod hK, fun r hr => ?_⟩
    exact h (r.1.1.2, r.1.2.2) fun hm => hr ⟨Set.mem_univ _, hm⟩⟩
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The same with a unit adjoined. -/
def secondFactorUnit : Unitization ℂ (trivialTwisting G V ℂ).sectionAlgebra →ₐ[ℂ]
    Unitization ℂ ((trivialTwisting G PUnit.{1} ℂ).pullback
      (compFst (V := V) (pointId G))).sectionAlgebra :=
  Unitization.lift ((Unitization.inrNonUnitalAlgHom ℂ _).comp secondFactor)

omit [AddCommGroup V] [Module ℝ V] in
theorem secondFactorUnit_action (g : G) (x : Unitization ℂ (trivialTwisting G V ℂ).sectionAlgebra) :
    secondFactorUnit ((trivialTwisting G V ℂ).action g x) =
      ((trivialTwisting G PUnit.{1} ℂ).pullback (compFst (V := V) (pointId G))).action g
        (secondFactorUnit x) := by
  ext
  · simp [secondFactorUnit, CompactOperatorBundle.action, Unitization.algebraMap_eq_inl]
  · simp [secondFactorUnit, CompactOperatorBundle.action, Unitization.algebraMap_eq_inl]
    rfl

omit [AddCommGroup V] [Module ℝ V] in
theorem secondFactorUnit_fst (x : Unitization ℂ (trivialTwisting G V ℂ).sectionAlgebra) :
    (secondFactorUnit x).fst = x.fst := by
  simp [secondFactorUnit, Unitization.lift_apply, Unitization.algebraMap_eq_inl]

omit [AddCommGroup V] [Module ℝ V] in
theorem secondFactorUnit_snd (x : Unitization ℂ (trivialTwisting G V ℂ).sectionAlgebra) :
    (secondFactorUnit x).snd = secondFactor x.snd := by
  simp [secondFactorUnit, Unitization.lift_apply, Unitization.algebraMap_eq_inl]

/-- The Thom class over the product of the point with `V`. -/
def thomOverPoint (S : SpinorModule G V q) :
    equivariantK0 ((trivialTwisting G PUnit.{1} ℂ).pullback
      (compFst (V := V) (pointId G))).action :=
  equivariantK0.map secondFactorUnit secondFactorUnit_action S.thomClass

/-- **Example.** The Thom image of the unit of a point is the Thom class. -/
theorem isThomImage_unit (S : SpinorModule G V q) :
    (trivialTwisting G PUnit.{1} ℂ).IsThomImage (pointId G) S (pointTwisting G).unitClass
      (thomOverPoint S) := by
  refine Pairing.isProduct_unitClass
    ((trivialTwisting G PUnit.{1} ℂ).scalarPairing (V := V) (pointId G)) IsHomeomorph.id
    secondFactorUnit secondFactorUnit_action secondFactorUnit_fst (fun p r y => ?_)
    S.graphIdempotent S.oddIdempotent (Equiv.refl _) ?_ fun _ => rfl
  · rw [valueAt_apply, valueAt_apply, secondFactorUnit_fst, secondFactorUnit_snd]
    exact congrArg (fun T : ℂ →L[ℂ] ℂ => y.fst + T 1)
      ((trivialTwisting G V ℂ).apply_eq_of_proj_eq y.snd rfl)
  · show (S.oddProj.map (algebraMap ℂ (Unitization ℂ (trivialTwisting G V ℂ).sectionAlgebra))).map
      (Unitization.fstHom ℂ _) = S.graphMatrix.map (Unitization.fstHom ℂ _)
    rw [S.graphMatrix_map_fst]
    ext a b
    simp

end image

/-- The origin of the zero representation. -/
def zeroFrame (G : Type*) [Group G] [TopologicalSpace G] :
    (trivialProjectiveRep G ℂ).Frames PUnit.{1} :=
  (PUnit.unit, Frame.one)

/-- The Thom class of the zero representation has rank one. -/
theorem rankAt_pointSpinors {G : Type*} [Group G] [TopologicalSpace G] :
    (trivialTwisting G PUnit.{1} ℂ).rankAt (zeroFrame G) (pointSpinors G).thomClass = 1 := by
  rw [SpinorModule.thomClass, map_sub, rankAt_of, rankAt_of]
  have key : ∀ {m : ℕ} (M : Matrix (Fin m) (Fin m)
      (Unitization ℂ (trivialTwisting G PUnit.{1} ℂ).sectionAlgebra)),
      (trivialTwisting G PUnit.{1} ℂ).valueAt (zeroFrame G) (Matrix.trace M) =
        Matrix.trace (M.map ((trivialTwisting G PUnit.{1} ℂ).valueAt (zeroFrame G))) := fun M => by
    simp [Matrix.trace]
  rw [key, key]
  show Matrix.trace ((pointSpinors G).graphMatrix.map _) -
    Matrix.trace (((pointSpinors G).oddProj.map _).map _) = 1
  rw [map_valueAt_graphMatrix, map_valueAt_oddMatrix]
  show Matrix.trace ((pointSpinors G).graphProj 0) - _ = 1
  rw [graphProj_zero]
  show (∑ i : Fin 1, Matrix.diagonal (fun _ => (1 : ℂ)) i i) -
    ∑ i : Fin 1, Matrix.diagonal (fun _ => (0 : ℂ)) i i = 1
  simp

/-- The unit has an image that is not zero. -/
theorem not_isThomImage_unit_zero {G : Type*} [Group G] [TopologicalSpace G] :
    ¬(trivialTwisting G PUnit.{1} ℂ).IsThomImage (pointId G) (pointSpinors G)
      (pointTwisting G).unitClass 0 := fun h => by
  have := rankAt_thomImage h (zeroFrame G)
  rw [map_zero, rankAt_unitClass, rankAt_pointSpinors, mul_one] at this
  exact one_ne_zero this.symm

/-- **Example.** On a point the Thom image of the unit is the unit. -/
theorem isThomImage_unit_point :
    (trivialTwisting Circle PUnit.{1} ℂ).IsThomImage (pointId Circle) (pointSpinors Circle)
      (pointTwisting Circle).unitClass (thomOverPoint (pointSpinors Circle)) :=
  isThomImage_unit _

/-! ### Push-forwards -/

section push

variable {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [T2Space V] [MulAction G V] [ContinuousSMul G V] {q : V → ℝ}

/-- The identity of the product of the point with `V`. -/
def productId : EquivariantMap G (PUnit.{1} × V) (PUnit.{1} × V) :=
  ⟨ContinuousMap.id _, fun _ _ => rfl⟩

omit [AddCommGroup V] [Module ℝ V] in
/-- Pushing along the identity changes nothing. -/
theorem pushOpen_id
    (z : equivariantK0 ((trivialTwisting G PUnit.{1} ℂ).pullback
      (compFst (V := V) (pointId G))).action) :
    (trivialTwisting G PUnit.{1} ℂ).pushOpen _ (compFst (V := V) (pointId G)) productId
      (fun _ => rfl) Topology.IsOpenEmbedding.id z = z := by
  have h : (trivialTwisting G PUnit.{1} ℂ).extendUnit _ (compFst (V := V) (pointId G)) productId
      (fun _ => rfl) Topology.IsOpenEmbedding.id = AlgHom.id ℂ _ :=
    Unitization.algHom_ext'' fun s => by
      simp only [extendUnit, Unitization.lift_apply, NonUnitalAlgHom.toAlgHom_apply,
        Unitization.fst_inr, map_zero, Unitization.snd_inr, zero_add, NonUnitalAlgHom.comp_apply,
        Unitization.inrNonUnitalAlgHom_toFun, AlgHom.id_apply]
      refine congrArg _ (Subtype.ext (funext fun r => ?_))
      exact (((trivialTwisting G PUnit.{1} ℂ).isOpenEmbedding_frameMap
        (compFst (V := V) (pointId G)) (compFst (V := V) (pointId G)) productId (fun _ => rfl)
        Topology.IsOpenEmbedding.id).injective.extend_apply s.1 0 r)
  refine DFunLike.congr_fun (equivariantK0.hom_ext (ψ := AddMonoidHom.id _) fun P => ?_) z
  unfold pushOpen
  rw [equivariantK0.map_of, AddMonoidHom.id_apply]
  refine equivariantK0.of_eq_of_equivalent
    (EquivariantIdempotent.equivalent_of_reindex (Equiv.refl _) ?_ fun _ => rfl)
  refine Matrix.ext fun a b => ?_
  show P.matrix a b = _
  exact (DFunLike.congr_fun h (P.matrix a b)).symm

/-- A Thom image is a push-forward along the identity. -/
theorem isTubularPushforward_of_isThomImage {S : SpinorModule G V q}
    {x : equivariantK0 (pointTwisting G).action}
    {z : equivariantK0 ((trivialTwisting G PUnit.{1} ℂ).pullback
      (compFst (V := V) (pointId G))).action}
    (h : (trivialTwisting G PUnit.{1} ℂ).IsThomImage (pointId G) S x z) :
    (trivialTwisting G PUnit.{1} ℂ).IsTubularPushforward (compFst (V := V) (pointId G)) productId
      Topology.IsOpenEmbedding.id ((trivialTwisting G PUnit.{1} ℂ).scalarPairing (pointId G)) S x
      z :=
  ⟨z, h, pushOpen_id z⟩

/-- **Example.** The push-forward of the unit of the point to `V` is the Thom class. -/
theorem isTubularPushforward_unit (S : SpinorModule G V q) :
    (trivialTwisting G PUnit.{1} ℂ).IsTubularPushforward (compFst (V := V) (pointId G)) productId
      Topology.IsOpenEmbedding.id ((trivialTwisting G PUnit.{1} ℂ).scalarPairing (pointId G)) S
      (pointTwisting G).unitClass (thomOverPoint S) :=
  isTubularPushforward_of_isThomImage (isThomImage_unit S)

end push

/-- Zero does not push forward to the image of the unit, whatever the identification. -/
theorem not_isTubularPushforward_zero :
    ¬∃ κ, (trivialTwisting Circle PUnit.{1} ℂ).IsTubularPushforward (σ := pointTwisting Circle)
      (compFst (V := PUnit.{1}) (pointId Circle)) productId Topology.IsOpenEmbedding.id κ
      (pointSpinors Circle) 0 (thomOverPoint (pointSpinors Circle)) := by
  rintro ⟨μ, z, hz, hx⟩
  have hr := Pairing.IsProduct.rankAt_eq hz (pointFrame Circle) (zeroFrame Circle)
  rw [map_zero, zero_mul] at hr
  have hone := rankAt_thomImage (isThomImage_unit (pointSpinors Circle)) (zeroFrame Circle)
  rw [rankAt_unitClass, rankAt_pointSpinors, mul_one] at hone
  rw [show z = thomOverPoint (pointSpinors Circle) from (pushOpen_id z).symm.trans hx] at hr
  have hsame : ∀ P Q, ((trivialTwisting Circle PUnit.{1} ℂ).pullback
      (compFst (V := PUnit.{1}) (pointId Circle))).rankAt P (thomOverPoint (pointSpinors Circle)) =
      ((trivialTwisting Circle PUnit.{1} ℂ).pullback
        (compFst (V := PUnit.{1}) (pointId Circle))).rankAt Q
          (thomOverPoint (pointSpinors Circle)) := fun P Q => by
    refine DFunLike.congr_fun (equivariantK0.hom_ext fun e => ?_) _
    rw [rankAt_of, rankAt_of, valueAt_apply, valueAt_apply,
      apply_eq_of_proj_eq _ _ (Subsingleton.elim _ _)]
  exact one_ne_zero (hone.symm.trans ((hsame _ _).trans hr))

/-! ### Tubular neighbourhoods -/

section tubular

variable {G X Y Z V H P Q : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Z] [T2Space Z] [MulAction G Z] [ContinuousSMul G Z] [AddCommGroup V]
  [Module ℝ V] [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  [TopologicalSpace Q] [MulAction G Q] {q : V → ℝ} {S : SpinorModule G V q}
  {b : EquivariantMap G Z X} {j : EquivariantMap G (Y × V) Z} {hj : Topology.IsOpenEmbedding j.1}

section rank

variable {τ : CompactOperatorBundle G X ℂ P} {σ : CompactOperatorBundle G Y ℂ Q}
  {c : equivariantK0 σ.action} {x : equivariantK0 (τ.pullback b).action}

/-- The rank of a push-forward in the tubular neighbourhood is that of the class times that of the
Thom class. -/
theorem rankAt_tubularPushforward {κ} (h : τ.IsTubularPushforward b j hj κ S c x) (p : Q)
    (s : (trivialProjectiveRep G ℂ).Frames V) (r : τ.PullbackFrames b)
    (hr : r.1.1 = j.1 (σ.proj p, s.1)) :
    (τ.pullback b).rankAt r x = σ.rankAt p c * (trivialTwisting G V ℂ).rankAt s S.thomClass := by
  obtain ⟨z, hμ, rfl⟩ := h
  rw [← Pairing.IsProduct.rankAt_eq hμ p s, ← rankAt_pushOpen τ _ b j (fun _ => rfl) hj z]
  refine DFunLike.congr_fun (equivariantK0.hom_ext fun e => ?_) _
  rw [rankAt_of, rankAt_of, valueAt_apply, valueAt_apply]
  refine congrArg _ (DFunLike.congr_fun ((τ.pullback b).apply_eq_of_proj_eq _ ?_) _)
  exact hr.trans (congrArg j.1 (κ.proj_frame p s).symm)

/-- Off the tubular neighbourhood it is zero. -/
theorem rankAt_tubularPushforward_of_notMem {κ} (h : τ.IsTubularPushforward b j hj κ S c x)
    (r : τ.PullbackFrames b) (hr : r.1.1 ∉ Set.range j.1) : (τ.pullback b).rankAt r x = 0 := by
  obtain ⟨z, hμ, rfl⟩ := h
  rw [QuantisationTheory.SurfaceCorrespondence.rankAt_pushOpen_of_notMem_range τ _ b j _ hj z hr]
  exact QuantisationTheory.SurfaceCorrespondence.rankHom_fst_eq_zero _
    (Pairing.IsProduct.augmentation_product hμ)

end rank

omit [ContinuousSMul G V] in
include S in
/-- The group acts by linear maps. -/
theorem smul_comm_of_spinors (g : G) (t : ℝ) (v : V) : g • (t • v) = t • (g • v) := by
  refine (isClosedEmbedding_clifford S).injective ?_
  have h : ∀ w : V, S.clifford (g • w) = S.rep g * S.clifford w * star (S.rep g) := fun w => by
    rw [S.rep_clifford, mul_assoc, Matrix.mem_unitaryGroup_iff.1 (S.rep_mem_unitary g), mul_one]
  rw [h, map_smul, map_smul, h, mul_smul_comm, smul_mul_assoc]

/-- **Existence and uniqueness.** For a given identification of the twistings a class with compact
support has exactly one push-forward. -/
theorem existsUnique_isTubularPushforward {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] [Nontrivial H'] {τ : CompactOperatorBundle G X H P}
    {σ : CompactOperatorBundle G Y H' Q} {c : equivariantK0 σ.action} (hc : σ.augmentation c = 0)
    (κ) : ∃! x, τ.IsTubularPushforward b j hj κ S c x := by
  obtain ⟨z, hz, hu⟩ := Pairing.existsUnique_isProduct κ IsHomeomorph.id hc
    S.augmentation_thomClass_eq_zero
  exact ⟨_, ⟨z, hz, rfl⟩, fun x ⟨w, hw, hx⟩ => by rw [← hx, hu w hw]⟩

/-- A class that the automorphisms of its twisting fix has one push-forward for all
identifications. -/
theorem isTubularPushforward_unique [IsTopologicalGroup G] [CompactSpace G] [T2Space Y] [T2Space V]
    [ContinuousSMul ℝ V] {τ : CompactOperatorBundle G X H P} {σ : CompactOperatorBundle G Y H Q}
    {c : equivariantK0 σ.action} (hc : σ.augmentation c = 0)
    (hfix : ∀ (F : Q → Q) (hF : IsBundleMap σ σ id F), hF.push Topology.IsOpenEmbedding.id c = c)
    {κ κ'} {x x' : equivariantK0 (τ.pullback b).action} (h : τ.IsTubularPushforward b j hj κ S c x)
    (h' : τ.IsTubularPushforward b j hj κ' S c x') : x = x' := by
  obtain ⟨w, hw, -⟩ := (σ.prodPairing V).existsUnique_isProduct IsHomeomorph.id hc
    S.augmentation_thomClass_eq_zero
  obtain ⟨E, hE, rfl⟩ := exists_isBundleMap_of_isTubularPushforward τ σ S ⟨κ, h⟩ hw
  obtain ⟨E', hE', rfl⟩ := exists_isBundleMap_of_isTubularPushforward τ σ S ⟨κ', h'⟩ hw
  exact push_eq_push_of_tubes S (smul_comm_of_spinors (S := S)) hw hE hE'
    (fun F hF _ => hfix F hF) (fun _ => ⟨ContinuousMap.id _, fun _ _ => rfl⟩)
    (fun _ => ⟨ContinuousMap.id _, fun _ _ => rfl⟩) Topology.IsOpenEmbedding.id
    Topology.IsOpenEmbedding.id (fun _ => Topology.IsOpenEmbedding.id)
    (fun _ => Topology.IsOpenEmbedding.id) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl

variable (b j) in
/-- The pairing of two untwisted spaces into the pull-back of no twisting. -/
def untwistedPairing : Pairing (trivialTwisting G Y ℂ) (trivialTwisting G V ℂ)
    ((trivialTwisting G X ℂ).pullback
      (⟨b.1.comp j.1, fun g y => (congrArg b.1 (j.2 g y)).trans (b.2 g (j.1 y))⟩ :
        EquivariantMap G (Y × V) X))
    (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G (Y × V) (Y × V)) where
  __ := trivialPairing G Y V
  frame p r := ⟨((p.1, r.1), (b.1 (j.1 (p.1, r.1)), p.2)), rfl⟩
  continuous_frame := by
    have h : Continuous fun s : (trivialProjectiveRep G ℂ).Frames Y ×
        (trivialProjectiveRep G ℂ).Frames V => (s.1.1, s.2.1) :=
      (continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)
    exact (h.prodMk (((b.1.continuous.comp j.1.continuous).comp h).prodMk
      (continuous_snd.comp continuous_fst))).subtype_mk _
  proj_frame _ _ := rfl
  frame_smul g p r := Subtype.ext (Prod.ext rfl (Prod.ext
    ((congrArg b.1 (j.2 g (p.1, r.1))).trans (b.2 g _)) rfl))
  frame_act_left p r u := ⟨u, rfl, rfl⟩
  frame_act_right p r v := by
    obtain ⟨w, hw, -⟩ := (trivialPairing G Y V).frame_act_right p r v
    have := subsingleton_frame_complex
    exact ⟨w, hw, Subtype.ext (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _)))⟩

/-- Without twisting a class with compact support has exactly one push-forward, whatever the
identification. -/
theorem existsUnique_isTubularPushforward_trivialTwisting [IsTopologicalGroup G] [CompactSpace G]
    [T2Space Y] [T2Space V] [ContinuousSMul ℝ V]
    {c : equivariantK0 (trivialTwisting G Y ℂ).action}
    (hc : (trivialTwisting G Y ℂ).augmentation c = 0) :
    ∃! x, ∃ κ, (trivialTwisting G X ℂ).IsTubularPushforward b j hj κ S c x := by
  obtain ⟨x, hx, -⟩ := existsUnique_isTubularPushforward (S := S) (hj := hj) hc
    (untwistedPairing b j)
  refine ⟨x, ⟨_, hx⟩, fun y ⟨κ, hy⟩ => isTubularPushforward_unique hc (fun F hF => ?_) hy hx⟩
  have := subsingleton_frame_complex
  exact hF.push_eq_self _ (fun p => Prod.ext (hF.proj_map p) (Subsingleton.elim _ _)) c

end tubular

section twoPoints

/-- The inclusion of one of two points. -/
def pointOf (i : Bool) :
    EquivariantMap Circle (PUnit.{1} × PUnit.{1}) (WithTrivialAction Circle Bool) :=
  ⟨ContinuousMap.const _ (.mk i), fun _ _ => rfl⟩

/-- A point is open in two points. -/
theorem isOpenEmbedding_pointOf (i : Bool) : Topology.IsOpenEmbedding (pointOf i).1 :=
  have : DiscreteTopology (WithTrivialAction Circle Bool) := inferInstanceAs (DiscreteTopology Bool)
  .of_continuous_injective_isOpenMap (pointOf i).1.continuous (fun _ _ _ => Subsingleton.elim _ _)
    fun _ _ => isOpen_discrete _

/-- The map of two points to a point. -/
def twoPoints : EquivariantMap Circle (WithTrivialAction Circle Bool) PUnit.{1} :=
  ⟨ContinuousMap.const _ PUnit.unit, fun _ _ => rfl⟩

/-- **Example.** The push-forward of the unit along the inclusion of one of two points is not one
along the inclusion of the other. -/
theorem eq_of_isTubularPushforward_pointOf {i k : Bool} {κ κ'}
    {x : equivariantK0 ((trivialTwisting Circle PUnit.{1} ℂ).pullback twoPoints).action}
    (h : (trivialTwisting Circle PUnit.{1} ℂ).IsTubularPushforward twoPoints (pointOf i)
      (isOpenEmbedding_pointOf i) κ (pointSpinors Circle) (trivialTwisting Circle _ ℂ).unitClass x)
    (h' : (trivialTwisting Circle PUnit.{1} ℂ).IsTubularPushforward twoPoints (pointOf k)
      (isOpenEmbedding_pointOf k) κ' (pointSpinors Circle) (trivialTwisting Circle _ ℂ).unitClass
      x) : i = k := by
  by_contra hik
  have h1 := rankAt_tubularPushforward h (zeroFrame Circle) (zeroFrame Circle)
    ⟨(.mk i, zeroFrame Circle), rfl⟩ rfl
  rw [rankAt_unitClass, rankAt_pointSpinors, mul_one, rankAt_tubularPushforward_of_notMem h'] at h1
  · exact zero_ne_one h1
  · rintro ⟨y, hy⟩
    exact hik (show k = i from hy).symm

end twoPoints

section identifications

open SignedPlane

/-- A product of the class of a line with the Thom class of the zero representation. -/
theorem isProduct_lineClass (κ : Pairing (twisting.pullback (pointId ℤˣ))
      (trivialTwisting ℤˣ PUnit.{1} ℂ) (twisting.pullback (compFst (pointId ℤˣ)))
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap ℤˣ (PUnit.{1} × PUnit.{1}) _))
    {i k : Fin 2} (h : ∀ p r, (κ.frame p r).1.2.2.1 (line k) = κ.left (p.1.2.2.1 (line i))) :
    κ.IsProduct (lineClass (pointId ℤˣ) i) (pointSpinors ℤˣ).thomClass
      (lineClass (compFst (pointId ℤˣ)) k) := by
  rw [(pointSpinors ℤˣ).thomClass_eq_oneClass rfl (fun _ => rfl) rfl (isSection_one _)]
  refine κ.isProduct_of_sections IsHomeomorph.id _ _ _ _ _ _ fun p r => ?_
  exact (h p r).trans ((mul_one _).symm.trans (congrArg (_ * ·) (map_one κ.right).symm))

/-- **The identification matters.** The group of two elements acts on the plane by signs.  For two
identifications of this twisting of a point the class of a line has different push-forwards: the
one takes it to the class of this line, the other to that of the other line. -/
theorem exists_isTubularPushforward_ne :
    ∃ κ κ', ∃ c x x',
      twisting.IsTubularPushforward (σ := twisting.pullback (pointId ℤˣ)) (compFst (pointId ℤˣ))
        productId Topology.IsOpenEmbedding.id κ (pointSpinors ℤˣ) c x ∧
      twisting.IsTubularPushforward (compFst (pointId ℤˣ)) productId Topology.IsOpenEmbedding.id κ'
        (pointSpinors ℤˣ) c x' ∧ x ≠ x' := by
  have hF := isBundleMap_pullbackFrames isBundleMap_exchange (compFst (V := PUnit.{1}) (pointId ℤˣ))
    (compFst (pointId ℤˣ)) productId fun _ => rfl
  refine ⟨twisting.scalarPairing (pointId ℤˣ), (twisting.scalarPairing (pointId ℤˣ)).mapTarget hF
    fun _ => rfl, lineClass _ 1, lineClass _ 1, lineClass _ 0,
    ⟨_, isProduct_lineClass _ fun _ _ => rfl, pushOpen_eq_self _ _ _ _ (fun _ => rfl) _⟩,
    ⟨_, isProduct_lineClass _ fun p _ => congrArg p.1.2.2.1 exchange_line,
      pushOpen_eq_self _ _ _ _ (fun _ => rfl) _⟩, (lineClass_ne _ (y := 0) rfl).symm⟩

end identifications

/-! ### Direct sums -/

section spinors

variable {G V W : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V] [AddCommGroup W] [Module ℝ W]
  [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W] {q : V → ℝ} {r : W → ℝ}
  (S : SpinorModule G V q) (T : SpinorModule G W r)

omit [ContinuousSMul G V] in
include S in
/-- The group fixes the origin. -/
theorem smul_zero_of_spinors (g : G) : g • (0 : V) = 0 := by
  by_contra h
  exact (S.form_pos _ h).ne' ((S.form_smul g 0).trans (form_zero S))

/-- The part of the spinors on which an invariant projection is the identity. -/
def spinorPart (M : Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) ℂ) (hM : M * M = M)
    (hg : ∀ g, S.rep g * M = M * S.rep g) : EquivariantIdempotent (1 : G →* (ℂ →ₐ[ℂ] ℂ)) where
  rank := 2 ^ S.m
  rep := S.rep
  continuous_rep := S.continuous_rep
  matrix := M
  isIdempotentElem := hM
  equivariant g := hg g

/-- The virtual representation of even minus odd spinors. -/
def evenMinusOdd : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)) :=
  equivariantK0.of (spinorPart S S.evenProj S.oddProj_mul_self.2.1 fun g => (S.rep_oddProj g).2) -
    equivariantK0.of (spinorPart S S.oddProj S.oddProj_mul_self.1 fun g => (S.rep_oddProj g).1)

variable (G V) in
/-- The origin with the standard frame. -/
def originFrame : (trivialProjectiveRep G ℂ).Frames V :=
  ((0 : V), Frame.one)

/-- At the origin the Thom class is even minus odd spinors. -/
theorem restrictPoint_thomClass :
    (trivialTwisting G V ℂ).restrictPoint (originFrame G V) (smul_zero_of_spinors S) S.thomClass =
      evenMinusOdd S := by
  unfold restrictPoint
  rw [SpinorModule.thomClass, map_sub, equivariantK0.map_of, equivariantK0.map_of, evenMinusOdd]
  refine congrArg₂ (fun P Q => equivariantK0.of P - equivariantK0.of Q) ?_ ?_ <;>
    simp only [EquivariantIdempotent.map, spinorPart, SpinorModule.graphIdempotent,
      SpinorModule.oddIdempotent] <;> congr 1
  · exact (map_valueAt_graphMatrix S _).trans (graphProj_zero S)
  · exact map_valueAt_oddMatrix S _

omit [ContinuousSMul G V] in
/-- The character of even minus odd spinors. -/
theorem character_evenMinusOdd (g : G) :
    equivariantK0.character g (evenMinusOdd S) =
      ∑ i, if S.even i then S.rep g i i else -S.rep g i i := by
  rw [evenMinusOdd, map_sub, equivariantK0.character_of, equivariantK0.character_of]
  change ∑ i, (S.rep g * S.evenProj) i i - ∑ i, (S.rep g * S.oddProj) i i = _
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [SpinorModule.evenProj, SpinorModule.oddProj, mul_diagonal, mul_diagonal]
  cases S.even i <;> simp

omit [ContinuousSMul G V] [ContinuousSMul G W] in
/-- For a direct sum the character of even minus odd spinors is the product of those of the
summands. -/
theorem character_evenMinusOdd_prod (g : G) :
    equivariantK0.character g (evenMinusOdd (S.prod T)) =
      equivariantK0.character g (evenMinusOdd S) * equivariantK0.character g (evenMinusOdd T) := by
  rw [character_evenMinusOdd, character_evenMinusOdd, character_evenMinusOdd, Finset.sum_mul_sum,
    ← Fintype.sum_prod_type']
  refine ((SpinorModule.pairIndex S.m T.m).sum_comp _).symm.trans
    (Finset.sum_congr rfl fun a _ => ?_)
  rw [S.prod_even T, S.prod_rep_apply T]
  cases S.even a.1 <;> cases T.even a.2 <;> simp

/-- **The Thom class of a direct sum** is the exterior product of the Thom classes. -/
theorem isProduct_thomClass [T2Space V] [LocallyCompactSpace V] [T2Space W]
    [LocallyCompactSpace W] :
    (trivialPairing G V W).IsProduct S.thomClass T.thomClass (S.prod T).thomClass :=
  S.isProduct_thomClass T

end spinors

/-- **Example.** On `ℂ²` the Thom class of the circle restricts to `(1 - z)²`. -/
theorem character_thomClass_circle_sq (g : Circle) :
    equivariantK0.character g ((trivialTwisting Circle (ℂ × ℂ) ℂ).restrictPoint
      (originFrame Circle (ℂ × ℂ)) (smul_zero_of_spinors (circleSpinors.prod circleSpinors))
      (circleSpinors.prod circleSpinors).thomClass) = (1 - (g : ℂ)) ^ 2 := by
  have h : equivariantK0.character g (evenMinusOdd circleSpinors) = 1 - (g : ℂ) :=
    (congrArg _ (restrictPoint_thomClass circleSpinors)).symm.trans (character_thomClass_circle g)
  refine (congrArg _ (restrictPoint_thomClass _)).trans
    ((character_evenMinusOdd_prod circleSpinors circleSpinors g).trans ?_)
  rw [h, sq]

/-! ### Other spaces and twistings -/

section twisted

variable {G V W X Y H P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [MulAction G V]
  [ContinuousSMul G V] [TopologicalSpace W] [T2Space W] [MulAction G W] [ContinuousSMul G W]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Y] [T2Space Y]
  [MulAction G Y] [ContinuousSMul G Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P] {q : V → ℝ}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G Y X} {S : SpinorModule G V q}
  {x : equivariantK0 (τ.pullback f).action}

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space V] [T2Space Y] in
/-- **The Thom homomorphism is a map**, for any space and twisting: a class of rank zero has exactly
one Thom image. -/
theorem existsUnique_isThomImage (hx : (τ.pullback f).augmentation x = 0) :
    ∃! z, τ.IsThomImage f S x z := by
  have h := (τ.scalarPairing (V := V) f).existsUnique_isProduct (x := x) (y := S.thomClass)
    IsHomeomorph.id hx S.augmentation_thomClass_eq_zero
  exact h

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space Y] in
/-- **Restriction to the zero section**, for any space and twisting: the Thom image of `x`
restricts to `x` times even minus odd spinors. -/
theorem slicePull_thomImage {z : equivariantK0 (τ.pullback (compFst (V := V) f)).action}
    (h : τ.IsThomImage f S x z) :
    τ.slicePull f (smul_zero_of_spinors S) z = repAct (evenMinusOdd S) x :=
  (τ.slicePull_of_isProduct f _ h).trans (congrArg (repAct · x) (restrictPoint_thomClass S))

/-- **The product law** `Thom(x · y) = x · Thom(y)`, for any space and twisting and an untwisted
class `y` over another space. -/
theorem isProduct_thomImage {y : equivariantK0 (trivialTwisting G W ℂ).action}
    {a : equivariantK0 (τ.pullback (compFst (V := W) f)).action}
    (ha : (τ.scalarPairing f).IsProduct x y a)
    {b : equivariantK0 (trivialTwisting G (W × V) ℂ).action}
    (hb : (trivialPairing G W V).IsProduct y S.thomClass b)
    {z : equivariantK0 (τ.pullback (compFst (V := V) (compFst (V := W) f))).action}
    (hz : τ.IsThomImage (compFst (V := W) f) S a z) :
    (τ.scalarPairing f).IsProduct x b (τ.pushOpen (compFst (V := V) (compFst (V := W) f))
      (compFst (V := W × V) f)
      (EquivariantMap.prodAssoc G Y W V) (fun _ => rfl)
      EquivariantMap.isHomeomorph_prodAssoc.isOpenEmbedding z) :=
  τ.isProduct_scalarPairing_assoc f hb ha hz

end twisted

end

end KTheory.ThomClassTests

namespace Supplements.ThomClassTests

open KTheory KTheory.CompactOperatorBundle

/-- **The Thom isomorphism**, for a compact group and any space and twisting: each class of rank
zero over `Y × V` is the Thom image of exactly one class over `Y`. -/
theorem existsUnique_thomImage_eq {G V X Y H P : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [MulAction G V] [ContinuousSMul G V] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
    {q : V → ℝ} {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G Y X}
    {S : SpinorModule G V q} {z : equivariantK0 (τ.pullback (compFst (V := V) f)).action}
    (hz : (τ.pullback (compFst (V := V) f)).augmentation z = 0) :
    ∃! x, τ.IsThomImage f S x z := by
  obtain ⟨x, hx⟩ := (τ.thomHom_bijective f S).2 ⟨z, hz⟩
  have h := τ.isThomImage_thomHom f S x
  rw [hx] at h
  refine ⟨x, h, fun y hy => ?_⟩
  have hy' := (τ.isThomImage_thomHom f S ⟨y, hy.augmentation_left⟩).unique hy
  exact congrArg Subtype.val ((τ.thomHom_bijective f S).1 (Subtype.ext (hy'.trans
    (congrArg Subtype.val hx).symm)))

end Supplements.ThomClassTests
