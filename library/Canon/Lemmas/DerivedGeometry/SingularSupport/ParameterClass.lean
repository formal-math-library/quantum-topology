import Canon.Lemmas.DerivedGeometry.DGHom.AtiyahDerivation
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Differentials.Free
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Tangent.DegreeTwoClass
import Mathlib.RingTheory.Derivation.Basic

/-!
# The class of a derivation of the ground ring

A derivation of the ground ring acts on the coefficients of a semifree algebra in its basis of
monomials.  The commutator of this action with the differential is an odd derivation over the
ground ring, and so a class of degree two: the obstruction to moving the algebra along the
derivation.  Along every map of semifree algebras these classes are related.

## Main results

* `DerivedGeometry.FreeGenerators.parameterClass G D`: the class.
* `DerivedGeometry.FreeGenerators.isRelatedClass_parameterClass`: they are related along all maps.
-/

universe u

open CategoryTheory DirectSum CommDGAlgCat DerivedGeometry.DG DerivedGeometry.DGModule

namespace DerivedGeometry.FreeGenerators

attribute [local instance] FreeGenerators.order

variable {k : Type u} [CommRing k] {A B : CommDGAlgCat.{u} k} (G : FreeGenerators A)
  (H : FreeGenerators B) (D : Derivation ℤ k k)

/-- The derivation applied to the coefficients. -/
noncomputable def coefficientMap : A.obj.carrier →+ A.obj.carrier :=
  G.basis.repr.symm.toAddEquiv.toAddMonoidHom.comp
    ((Finsupp.mapRange.addMonoidHom D.toLinearMap.toAddMonoidHom).comp
      G.basis.repr.toAddEquiv.toAddMonoidHom)

theorem coefficientMap_basis (e : {e : G.Index →₀ ℕ // ∀ i, Odd (G.degree i) → e i ≤ 1}) :
    G.coefficientMap D (G.basis e) = 0 := by
  simp [coefficientMap]

theorem coefficientMap_smul (c : k) (r : A.obj.carrier) :
    G.coefficientMap D (c • r) = D c • r + c • G.coefficientMap D r := by
  refine G.basis.repr.injective (Finsupp.ext fun e => ?_)
  simp [coefficientMap, mul_comm]
  ring

theorem coefficientMap_one : G.coefficientMap D 1 = 0 := by
  have h := G.coefficientMap_basis D ⟨0, fun i _ => by simp⟩
  rw [G.basis_eq] at h
  simpa [orderedMonomial] using h

theorem coefficientMap_algebraMap (c : k) :
    G.coefficientMap D (algebraMap k A.obj.carrier c) = algebraMap k A.obj.carrier (D c) := by
  rw [Algebra.algebraMap_eq_smul_one, coefficientMap_smul, coefficientMap_one, smul_zero,
    add_zero, Algebra.algebraMap_eq_smul_one]

variable [Algebra ℚ k]

theorem coefficientMap_gen_mul (i : G.Index) (r : A.obj.carrier) :
    G.coefficientMap D (G.gen i * r) = G.gen i * G.coefficientMap D r := by
  have h := G.basis.mem_span r
  induction h using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => simp [mul_add, hx, hy]
  | smul c x _ hx =>
    rw [mul_smul_comm, coefficientMap_smul, coefficientMap_smul, hx, mul_add, mul_smul_comm,
      mul_smul_comm]
  | mem x hx =>
    obtain ⟨e, rfl⟩ := hx
    have hs : ∀ a : ℕ, D (degSign a : k) = 0 := fun a => by simp [degSign]
    rw [coefficientMap_basis, mul_zero, G.basis_eq, mul_orderedMonomial G.gen_mem,
      coefficientMap_smul, hs, zero_smul, zero_add]
    by_cases he : ∀ j, Odd (G.degree j) → (e.1 + Finsupp.single i 1 : G.Index →₀ ℕ) j ≤ 1
    · rw [← G.basis_eq ⟨_, he⟩, coefficientMap_basis, smul_zero]
    · obtain ⟨j, hj, hj'⟩ : ∃ j, Odd (G.degree j) ∧
          2 ≤ (e.1 + Finsupp.single i 1 : G.Index →₀ ℕ) j := by
        push Not at he
        obtain ⟨j, hj, hj'⟩ := he
        exact ⟨j, hj, hj'⟩
      rw [orderedMonomial_eq_zero G.gen_mem hj hj', map_zero, smul_zero]

theorem coefficientMap_gen (i : G.Index) : G.coefficientMap D (G.gen i) = 0 := by
  simpa [coefficientMap_one] using G.coefficientMap_gen_mul D i 1

theorem coefficientMap_mul (a b : A.obj.carrier) :
    G.coefficientMap D (a * b) = G.coefficientMap D a * b + a * G.coefficientMap D b := by
  induction a using G.induction_on generalizing b with
  | hone => simp [coefficientMap_one]
  | hzero => simp
  | hadd x y hx hy => simp only [add_mul, map_add, hx, hy]; abel
  | hsmul c x hx =>
    simp only [smul_mul_assoc, coefficientMap_smul, hx, smul_add, add_mul]
    abel
  | hgen i x hx =>
    simp only [mul_assoc, coefficientMap_gen_mul, hx, mul_add]

theorem coefficientMap_mem {n : ℤ} {r : A.obj.carrier} (hr : r ∈ A.obj.deg n) :
    G.coefficientMap D r ∈ A.obj.deg n := by
  have h := G.deg_le_span n hr
  clear hr
  induction h using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x hx hx' =>
    rw [coefficientMap_smul]
    refine add_mem (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ hx')
    refine Submodule.span_le.2 ?_ hx
    rintro _ ⟨e, he, rfl⟩
    exact (he : (G.weight e : ℤ) = n) ▸ orderedMonomial_mem_deg G.gen_mem e
  | mem x hx =>
    obtain ⟨e, -, rfl⟩ := hx
    by_cases he : ∀ j, Odd (G.degree j) → e j ≤ 1
    · rw [← G.basis_eq ⟨e, he⟩, coefficientMap_basis]
      exact zero_mem _
    · push Not at he
      obtain ⟨j, hj, hj'⟩ := he
      rw [orderedMonomial_eq_zero G.gen_mem hj hj', map_zero]
      exact zero_mem _

/-- The commutator of the coefficientwise derivation with the differential. -/
noncomputable def parameterDerivation : oddDerivations A.obj :=
  ⟨{ toFun := fun a => A.obj.d (G.coefficientMap D a) - G.coefficientMap D (A.obj.d a)
     map_add' := fun a b => by simp only [map_add]; abel
     map_smul' := fun c a => by
       simp only [coefficientMap_smul, map_add, map_smul, RingHom.id_apply, smul_sub]
       abel },
    fun {n a} ha => sub_mem (A.obj.d_mem (G.coefficientMap_mem D ha))
      (G.coefficientMap_mem D (A.obj.d_mem ha)),
    fun a b => by
      induction a using DirectSum.Decomposition.inductionOn A.obj.deg with
      | zero => simp
      | add x y hx hy =>
        simp only [LinearMap.coe_mk, AddHom.coe_mk, add_mul, map_add] at hx hy ⊢
        linear_combination (norm := noncomm_ring) hx + hy
      | @homogeneous n a =>
        simp only [LinearMap.coe_mk, AddHom.coe_mk, coefficientMap_mul, map_add,
          A.obj.d_mul _ a.2, A.obj.d_mul _ (G.coefficientMap_mem D a.2), map_zsmul,
          Twist.twist_apply a.2, sub_mul, mul_sub, smul_mul_assoc, smul_add]
        abel,
    fun a => by simp [A.obj.d_d]⟩

theorem parameterDerivation_apply (a : A.obj.carrier) :
    (G.parameterDerivation D).1 a =
      A.obj.d (G.coefficientMap D a) - G.coefficientMap D (A.obj.d a) :=
  rfl

/-- The linear map out of the differentials with given twisted values at the generators. -/
noncomputable def ofValues (s : A.obj.carrier →+ A.obj.carrier) (φ : A.obj.carrier →+* B.obj.carrier)
    (v : G.Index → B.obj.carrier) : (differentials A).carrier →+ B.obj.carrier :=
  (Finsupp.liftAddHom fun i => (AddMonoidHom.mulRight (v i)).comp (φ.toAddMonoidHom.comp s)).comp
    G.coordinates

omit [Algebra ℚ k] in
theorem liftAddHom_smul {s : A.obj.carrier →+ A.obj.carrier} {φ : A.obj.carrier →+* B.obj.carrier}
    (v : G.Index → B.obj.carrier) (hs : ∀ a b, s (a * b) = s a * s b) (a : A.obj.carrier)
    (x : G.Index →₀ A.obj.carrier) :
    Finsupp.liftAddHom (fun i => (AddMonoidHom.mulRight (v i)).comp (φ.toAddMonoidHom.comp s))
        (a • x) =
      φ (s a) * Finsupp.liftAddHom
        (fun i => (AddMonoidHom.mulRight (v i)).comp (φ.toAddMonoidHom.comp s)) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, mul_add]
  | single i c => simp [hs, mul_assoc]

theorem ofValues_smul {s : A.obj.carrier →+ A.obj.carrier} {φ : A.obj.carrier →+* B.obj.carrier}
    (v : G.Index → B.obj.carrier) (hs : ∀ a b, s (a * b) = s a * s b) (a : A.obj.carrier)
    (w : (differentials A).carrier) :
    G.ofValues s φ v (a • w) = φ (s a) * G.ofValues s φ v w := by
  rw [ofValues, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    show G.coordinates (a • w) = a • G.coordinates w from
      map_smul G.ofDifferentials.toLinearMap a w]
  exact G.liftAddHom_smul v hs a _

/-- At the differential of an element it is the derivation with these values. -/
theorem ofValues_universalDerivation {s : A.obj.carrier →+ A.obj.carrier}
    {φ : A.obj.carrier →+* B.obj.carrier} (hs : ∀ a b, s (a * b) = s a * s b)
    (hsc : ∀ c : k, φ (s (algebraMap k A.obj.carrier c)) = algebraMap k B.obj.carrier c)
    (E : A.obj.carrier →ₗ[k] B.obj.carrier) (h₁ : E 1 = 0)
    (hmul : ∀ (i : G.Index) (r : A.obj.carrier), E (G.gen i * r) =
      φ (s (Twist.twistPow A.obj (G.degree i) r)) * E (G.gen i) + φ (s (G.gen i)) * E r)
    (a : A.obj.carrier) :
    G.ofValues s φ (fun i => E (G.gen i)) (universalDerivation A a) = E a := by
  have hu : ∀ c : k, universalDerivation A (algebraMap k A.obj.carrier c) = 0 := fun c =>
    Subtype.ext (sub_eq_zero.2 (((derivationSection A).hom.toAlgHom.commutes c).trans
      ((zeroSection A).hom.toAlgHom.commutes c).symm))
  induction a using G.induction_on with
  | hone => rw [← map_one (algebraMap k A.obj.carrier), hu, map_zero, map_one, h₁]
  | hzero => simp
  | hadd x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | hsmul c x hx =>
    rw [Algebra.smul_def, universalDerivation_mul (SetLike.algebraMap_mem_graded A.obj.deg c), hu,
      smul_zero, zero_add, G.ofValues_smul _ hs, hx, hsc, ← Algebra.smul_def, ← map_smul,
      Algebra.smul_def]
  | hgen i x hx =>
    have hg : G.ofValues s φ (fun i => E (G.gen i)) (universalDerivation A (G.gen i)) =
        φ (s 1) * E (G.gen i) := by
      rw [ofValues, AddMonoidHom.comp_apply, G.universalDerivation_eq_combineD, G.partialD_gen,
        G.coordinates_combineD, Finsupp.liftAddHom_apply_single]
      rfl
    rw [universalDerivation_mul (G.gen_mem i), map_add, G.ofValues_smul _ hs, G.ofValues_smul _ hs,
      hx, hmul, hg, ← mul_assoc, ← map_mul, ← hs, mul_one]

/-- The cycle of the class. -/
noncomputable def parameterMap : (differentials A).carrier →+ A.obj.carrier :=
  G.ofValues (Twist.twist A.obj) (RingHom.id _) fun i => (G.parameterDerivation D).1 (G.gen i)

theorem parameterMap_universalDerivation (a : A.obj.carrier) :
    G.parameterMap D (universalDerivation A a) = (G.parameterDerivation D).1 a := by
  refine G.ofValues_universalDerivation (fun a b => Twist.twist_mul a b) (fun c => ?_) _
    (oddDerivations_one _) (fun i r => ?_) a
  · rw [Twist.twist_apply (SetLike.algebraMap_mem_graded A.obj.deg c), Int.negOnePow_zero,
      Units.val_one, one_smul]
    rfl
  · have hg := (G.parameterDerivation D).2.1 (G.gen_mem i)
    rw [(G.parameterDerivation D).2.2.1, RingHom.id_apply, RingHom.id_apply,
      Twist.mul_eq_twistPow_mul hg]
    refine congrArg (· * _ + _) ?_
    rw [Twist.twist_eq_twistPow, Twist.twistPow_twistPow]
    induction r using DirectSum.Decomposition.inductionOn A.obj.deg with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | @homogeneous e r =>
      rw [Twist.twistPow_apply _ r.2, Twist.twistPow_apply _ r.2]
      congr 2
      rw [Int.negOnePow_eq_iff]
      exact ⟨-e, by ring⟩

theorem parameterMap_smul (r : A.obj.carrier) (w : (differentials A).carrier) :
    G.parameterMap D (r • w) = Twist.twist A.obj r * G.parameterMap D w :=
  (G.ofValues_smul _ (fun a b => Twist.twist_mul a b) r w).trans rfl

theorem parameterMap_mem_homCycles :
    G.parameterMap D ∈ homCycles (differentials A) (DGModule.self A.obj) (-1) := by
  refine ⟨⟨fun {n w} hw => ?_, fun {e a} ha w => ?_⟩, AddMonoidHom.ext fun w => ?_⟩
  · change Finsupp.liftAddHom _ (G.coordinates w) ∈ A.obj.deg (n + -1)
    rw [Finsupp.liftAddHom_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hc := G.coordinates_mem hw i
    have := SetLike.mul_mem_graded (zsmul_mem hc ((n - G.degree i).negOnePow : ℤ))
      ((G.parameterDerivation D).2.1 (G.gen_mem i))
    rw [show n - G.degree i + ((G.degree i : ℤ) - 1) = n + -1 by ring] at this
    show Twist.twist A.obj (G.coordinates w i) * _ ∈ _
    rwa [Twist.twist_apply hc]
  · refine (G.parameterMap_smul D a w).trans ?_
    rw [Twist.twist_apply ha, show (-1 * e).negOnePow = e.negOnePow by
      rw [neg_one_mul, Int.negOnePow_neg], smul_mul_assoc]
    rfl
  · rw [← G.combineD_coordinates w]
    generalize G.coordinates w = x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single i c =>
      rw [Finsupp.linearCombination_single]
      change A.obj.d (G.parameterMap D (c • universalDerivation A (G.gen i))) -
        ((-1 : ℤ).negOnePow : ℤ) •
          G.parameterMap D ((differentials A).d (c • universalDerivation A (G.gen i))) = 0
      rw [DGModule.d_smul_twist, ← universalDerivation_d, map_add, parameterMap_smul,
        parameterMap_smul, parameterMap_smul, parameterMap_universalDerivation,
        parameterMap_universalDerivation, Twist.d_mul, Twist.d_twist, twist_twist,
        (G.parameterDerivation D).2.2.2, Int.negOnePow_neg, Int.negOnePow_one]
      simp

/-- The class of degree two of a derivation of the ground ring. -/
noncomputable def parameterClass [Fact (IsSemifree A)] : DegreeTwoClass A :=
  homClass ⟨_, G.parameterMap_mem_homCycles D⟩

/-- **The classes are related along every map.** -/
theorem isRelatedClass_parameterClass [Fact (IsSemifree A)] [Fact (IsSemifree B)] (f : A ⟶ B) :
    IsRelatedClass f (G.parameterClass D) (H.parameterClass D) := by
  let φ : A.obj.carrier →+* B.obj.carrier := f.hom.toAlgHom.toRingHom
  let E : A.obj.carrier →ₗ[k] B.obj.carrier :=
    { toFun := fun a => φ (G.coefficientMap D a) - H.coefficientMap D (φ a)
      map_add' := fun a b => by simp only [map_add]; abel
      map_smul' := fun c a => by
        simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coefficientMap_smul, map_add,
          map_smul, RingHom.id_apply, smul_sub]
        abel }
  let h := G.ofValues (AddMonoidHom.id _) φ fun i => E (G.gen i)
  have hs : ∀ (a : A.obj.carrier) w, h (a • w) = φ a * h w := fun a w =>
    G.ofValues_smul _ (fun _ _ => rfl) a w
  have hu : ∀ a, h (universalDerivation A a) = E a := fun a => by
    refine G.ofValues_universalDerivation (fun _ _ => rfl) (fun c => f.hom.toAlgHom.commutes c) E
      (by simp [E, coefficientMap_one]) (fun i r => ?_) a
    have hg : E (G.gen i) ∈ B.obj.deg (G.degree i : ℤ) :=
      sub_mem (f.hom.map_mem (G.coefficientMap_mem D (G.gen_mem i)))
        (H.coefficientMap_mem D (f.hom.map_mem (G.gen_mem i)))
    have ht : φ (Twist.twistPow A.obj (G.degree i) r) =
        Twist.twistPow B.obj (G.degree i) (φ r) := by
      unfold Twist.twistPow
      split_ifs
      · rfl
      · exact Twist.map_twist f.hom r
    rw [AddMonoidHom.id_apply, AddMonoidHom.id_apply, ht, ← Twist.mul_eq_twistPow_mul hg]
    simp only [E, LinearMap.coe_mk, AddHom.coe_mk, map_mul, coefficientMap_gen,
      map_zero, zero_mul, zero_add, zero_sub, coefficientMap_mul, neg_mul, mul_sub]
    abel
  refine isRelatedClass_of_cycles f (g := ⟨_, G.parameterMap_mem_homCycles D⟩)
    (g' := ⟨_, H.parameterMap_mem_homCycles D⟩)
    ⟨h, ⟨fun {n w} hw => ?_, fun {e a} ha w => ?_⟩, rfl⟩ fun a => ?_
  · change Finsupp.liftAddHom _ (G.coordinates w) ∈ B.obj.deg (n + (-1 + 1))
    rw [Finsupp.liftAddHom_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    have := SetLike.mul_mem_graded (f.hom.map_mem (G.coordinates_mem hw i))
      (sub_mem (f.hom.map_mem (G.coefficientMap_mem D (G.gen_mem i)))
        (H.coefficientMap_mem D (f.hom.map_mem (G.gen_mem i))) :
          E (G.gen i) ∈ B.obj.deg (G.degree i : ℤ))
    rw [show n - G.degree i + (G.degree i : ℤ) = n + (-1 + 1) by ring] at this
    exact this
  · refine (hs a w).trans ?_
    rw [show ((-1 + 1 : ℤ) * e) = 0 by ring, Int.negOnePow_zero, Units.val_one, one_smul]
    rfl
  · change φ (G.parameterMap D (universalDerivation A a)) =
      H.parameterMap D (universalDerivation B (φ a)) +
        (B.obj.d (h (universalDerivation A a)) - ((0 : ℤ).negOnePow : ℤ) •
          h ((differentials A).d (universalDerivation A a)))
    rw [parameterMap_universalDerivation, parameterMap_universalDerivation, ← universalDerivation_d,
      hu, hu, Int.negOnePow_zero, Units.val_one, one_smul]
    simp only [E, φ, LinearMap.coe_mk, AddHom.coe_mk, parameterDerivation_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, f.hom.map_d]
    abel

end DerivedGeometry.FreeGenerators
