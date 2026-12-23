import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Differentials.LinearBaseChange
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Invariance.Integral
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.LinearFibre
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.PathForms

/-!
# Homotopic maps of semifree algebras and their linear complexes

A path `H : B → A ⊗ Ω(Δ¹)` of maps into a semifree algebra is constant on `H₀`. Integrating the
linear parts of its values on the generators gives a homotopy between the maps of linear
complexes at its two ends.

* `DerivedGeometry.mapZeroHomology_eval`: both ends agree on `H₀`;
* `DerivedGeometry.pathHomotopy`: the homotopy;
* `DerivedGeometry.linearComplexMap_sub`: the homotopy identity;
* `DerivedGeometry.pathHomotopy_apply_eq_zero`: it raises the degree by one.
-/

universe u

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry

open PathForms

variable {k : Type u} [CommRing k] {A B : CommDGAlgCat.{u} k} (GA : FreeGenerators A)
  (GB : FreeGenerators B) (H : B ⟶ PathForms.obj A)

/-- Paths in an algebra in degree zero live in degrees at most zero. -/
theorem pathDeg_ofAlgebra_eq_zero {R : Type u} [CommRing R] [Algebra k R] {n : ℤ} (hn : 0 < n)
    {x : (PathForms.obj (ofAlgebra k R)).obj.carrier}
    (hx : x ∈ (PathForms.obj (ofAlgebra k R)).obj.deg n) : x = 0 := by
  induction hx using Submodule.span_induction with
  | zero => rfl
  | add y z _ _ hy hz => exact (congrArg₂ (· + ·) hy hz).trans (add_zero 0)
  | smul c y _ hy => exact (congrArg (c • ·) hy).trans (smul_zero c)
  | mem y hy =>
    obtain ⟨i, j, a, w, rfl, ha, hw, rfl⟩ := hy
    rcases eq_or_ne i 0 with rfl | hi
    · have : w = 0 := by
        change w ∈ PolynomialForm.deg k 1 j at hw
        rw [PolynomialForm.deg_of_pos (by omega)] at hw
        exact hw
      rw [this]
      exact tm_zero _
    · rw [eq_zero_of_mem_degreeZeroDeg hi ha]
      exact zero_tm _

namespace PathForms

/-- Induction on the homogeneous pure paths. -/
theorem path_induction {C : (PathForms.obj A).obj.carrier → Prop} (h0 : C 0)
    (hadd : ∀ x y, C x → C y → C (x + y))
    (hpure : ∀ (i j : ℤ) (a : A.obj.carrier) (w : PolynomialForm k 1), a ∈ A.obj.deg i →
      w ∈ PolynomialForm.deg k 1 j → C (PathForms.pure A a w))
    (x : (PathForms.obj A).obj.carrier) : C x :=
  tensor_induction h0 hadd hpure x

/-- The product of pure paths. -/
theorem pure_mul_pure {i j : ℤ} (a : A.obj.carrier) {w : PolynomialForm k 1}
    {a' : A.obj.carrier} (w' : PolynomialForm k 1) (hw : w ∈ PolynomialForm.deg k 1 j)
    (ha' : a' ∈ A.obj.deg i) :
    PathForms.pure A a w * PathForms.pure A a' w' =
      ((j * i).negOnePow : ℤ) • PathForms.pure A (a * a') (w * w') :=
  tm_mul (B := PolynomialForm.dgAlgebra k 1) a w' hw ha'

/-- The differential of a pure path. -/
theorem d_pure {i : ℤ} {a : A.obj.carrier} (w : PolynomialForm k 1) (ha : a ∈ A.obj.deg i) :
    (PathForms.obj A).obj.d (PathForms.pure A a w) =
      PathForms.pure A (A.obj.d a) w +
        (i.negOnePow : ℤ) • PathForms.pure A a (PolynomialForm.d w) :=
  tensorD_tm (B := PolynomialForm.dgAlgebra k 1) w ha

theorem pure_add (a : A.obj.carrier) (w w' : PolynomialForm k 1) :
    PathForms.pure A a (w + w') = PathForms.pure A a w + PathForms.pure A a w' :=
  tm_add (B := PolynomialForm.dgAlgebra k 1) a w w'

theorem pure_smul (c : k) (a : A.obj.carrier) (w : PolynomialForm k 1) :
    PathForms.pure A a (c • w) = c • PathForms.pure A a w :=
  tm_smul (B := PolynomialForm.dgAlgebra k 1) c a w

theorem one_eq_pure : (1 : (PathForms.obj A).obj.carrier) = PathForms.pure A 1 1 := rfl

end PathForms

variable [Algebra ℚ k]

/-- The classes of the values of a path of maps are constant. -/
theorem classes_path_eq_const (b : B.obj.carrier) :
    (PathForms.map (GA.pointHom (AlgHom.id k A.zeroHomology))).hom.toAlgHom (H.hom.toAlgHom b) =
      (PathForms.const (ofAlgebra k A.zeroHomology)).hom.toAlgHom
        (mapZeroHomology (H ≫ eval A 0) (GB.classZero b)) := by
  suffices H ≫ PathForms.map (GA.pointHom (AlgHom.id k A.zeroHomology)) =
      GB.pointHom (mapZeroHomology (H ≫ eval A 0)) ≫
        PathForms.const (ofAlgebra k A.zeroHomology) from
    congrArg (fun F : B ⟶ PathForms.obj (ofAlgebra k A.zeroHomology) => F.hom.toAlgHom b) this
  refine GB.hom_ext fun i => ?_
  have h₁ := (H ≫ PathForms.map (GA.pointHom (AlgHom.id k A.zeroHomology))).hom.map_mem
    (GB.gen_mem i)
  have h₂ := (GB.pointHom (mapZeroHomology (H ≫ eval A 0)) ≫
    PathForms.const (ofAlgebra k A.zeroHomology)).hom.map_mem (GB.gen_mem i)
  rcases Nat.eq_zero_or_pos (GB.degree i) with hi | hi
  · rw [← sub_eq_zero]
    obtain ⟨y, hy, -, hdy⟩ := exists_primitive_of_eval_zero (sub_mem h₁ h₂)
      (by
        rw [map_sub, sub_eq_zero]
        refine (eval_map _ _ _).trans (Eq.trans ?_ (eval_const _ _).symm)
        exact classZero_map GA GB (H ≫ eval A 0) (GB.gen i))
      (by
        rw [map_sub, ← DGAlgCat.Hom.map_d, ← DGAlgCat.Hom.map_d,
          GB.eq_zero_of_neg (by omega) (B.obj.d_mem (GB.gen_mem i)), map_zero, map_zero, sub_zero])
    rw [← hdy, pathDeg_ofAlgebra_eq_zero (by omega) hy]
    exact map_zero _
  · rw [pathDeg_ofAlgebra_eq_zero (by omega) h₁, pathDeg_ofAlgebra_eq_zero (by omega) h₂]

include GA GB in
/-- Both ends of a path of maps agree on `H₀`. -/
theorem mapZeroHomology_eval :
    mapZeroHomology (H ≫ eval A 1) = mapZeroHomology (H ≫ eval A 0) := by
  refine AlgHom.ext fun h => ?_
  obtain ⟨b, -, rfl⟩ := GB.exists_classZero_eq h
  have e := congrArg (eval (ofAlgebra k A.zeroHomology) 1).hom.toAlgHom
    (classes_path_eq_const GA GB H b)
  rw [eval_map, eval_const] at e
  exact (classZero_map GA GB (H ≫ eval A 1) b).symm.trans e

/-- The integral of the linear part of a path. -/
noncomputable def pathPrimitive : (PathForms.obj A).obj.carrier →ₗ[k] GA.LinearModule :=
  ((TensorProduct.rid k GA.LinearModule).toLinearMap ∘ₗ
    TensorProduct.map (GA.linearPart ∘ₗ degreeSign A) PolynomialForm.integral) ∘ₗ
      (ofTensor A).symm.toLinearMap

theorem pathPrimitive_pure (a : A.obj.carrier) (w : PolynomialForm k 1) :
    pathPrimitive GA (PathForms.pure A a w) =
      PolynomialForm.integral w • GA.linearPart (degreeSign A a) := by
  simp [pathPrimitive, PathForms.pure]

/-- The differentials against the values at the ends. -/
theorem pathPrimitive_d (x : (PathForms.obj A).obj.carrier) :
    pathPrimitive GA ((PathForms.obj A).obj.d x) + GA.linearD (pathPrimitive GA x) =
      GA.linearPart ((eval A 1).hom.toAlgHom x) - GA.linearPart ((eval A 0).hom.toAlgHom x) := by
  induction x using path_induction with
  | h0 => simp
  | hadd y z hy hz => simp only [map_add]; rw [add_add_add_comm, hy, hz]; abel
  | hpure i j a w ha hw =>
    have he : ∀ v, GA.linearPart ((eval A v).hom.toAlgHom (PathForms.pure A a w)) =
        PolynomialForm.vertexValue v w • GA.linearPart a := fun v => by
      rw [eval_pure, ← Algebra.commutes,
        ← Algebra.smul_def, map_smul]
    rw [he, he, d_pure w ha, map_add, map_zsmul, pathPrimitive_pure, pathPrimitive_pure,
      pathPrimitive_pure, degreeSign_d, map_neg, GA.linearPart_d, degreeSign_apply ha,
      PolynomialForm.integral_d, map_zsmul]
    simp only [LinearMap.map_smul_of_tower, smul_neg]
    rw [smul_comm (i.negOnePow : ℤ), smul_smul (i.negOnePow : ℤ) (i.negOnePow : ℤ),
      ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul, sub_smul]
    abel

omit [Algebra ℚ k] in
theorem degreeSign_mul_of_mem {i i' : ℤ} {a a' : A.obj.carrier} (ha : a ∈ A.obj.deg i)
    (ha' : a' ∈ A.obj.deg i') :
    degreeSign A (a * a') = degreeSign A a * degreeSign A a' := by
  rw [degreeSign_apply (SetLike.mul_mem_graded ha ha'), degreeSign_apply ha, degreeSign_apply ha',
    smul_mul_smul_comm, Int.negOnePow_add, Units.val_mul]

/-- The integral of the linear part is a derivation along constant classes. -/
theorem pathPrimitive_mul {u v : (PathForms.obj A).obj.carrier} {h h' : A.zeroHomology}
    (hu : (PathForms.map (GA.pointHom (AlgHom.id k A.zeroHomology))).hom.toAlgHom u =
      (PathForms.const (ofAlgebra k A.zeroHomology)).hom.toAlgHom h)
    (hv : (PathForms.map (GA.pointHom (AlgHom.id k A.zeroHomology))).hom.toAlgHom v =
      (PathForms.const (ofAlgebra k A.zeroHomology)).hom.toAlgHom h') :
    pathPrimitive GA (u * v) = h • pathPrimitive GA v + h' • pathPrimitive GA u := by
  let left (y : (PathForms.obj A).obj.carrier) :
      (PathForms.obj (ofAlgebra k A.zeroHomology)).obj.carrier →ₗ[k] GA.LinearModule :=
    TensorProduct.lift (LinearMap.mk₂ k (fun (c : A.zeroHomology) (w : PolynomialForm k 1) =>
      c • pathPrimitive GA (PathForms.pure A 1 w * y)) (fun c c' w => add_smul _ _ _)
      (fun r c w => smul_assoc _ _ _) (fun c w w' => by rw [pure_add, add_mul, map_add, smul_add])
      (fun r c w => by rw [pure_smul, Algebra.smul_mul_assoc, map_smul, smul_comm])) ∘ₗ
      (ofTensor (ofAlgebra k A.zeroHomology)).symm.toLinearMap
  let right (x : (PathForms.obj A).obj.carrier) :
      (PathForms.obj (ofAlgebra k A.zeroHomology)).obj.carrier →ₗ[k] GA.LinearModule :=
    TensorProduct.lift (LinearMap.mk₂ k (fun (c : A.zeroHomology) (w : PolynomialForm k 1) =>
      c • pathPrimitive GA (x * PathForms.pure A 1 w)) (fun c c' w => add_smul _ _ _)
      (fun r c w => smul_assoc _ _ _) (fun c w w' => by rw [pure_add, mul_add, map_add, smul_add])
      (fun r c w => by rw [pure_smul, Algebra.mul_smul_comm, map_smul, smul_comm])) ∘ₗ
      (ofTensor (ofAlgebra k A.zeroHomology)).symm.toLinearMap
  let C := (PathForms.map (GA.pointHom (AlgHom.id k A.zeroHomology))).hom.toAlgHom
  have hl : ∀ (c : A.zeroHomology) (w : PolynomialForm k 1) y,
      left y (PathForms.pure (ofAlgebra k A.zeroHomology) c w) =
        c • pathPrimitive GA (PathForms.pure A 1 w * y) :=
    fun c w y => by simp [left, PathForms.pure]
  have hr : ∀ (c : A.zeroHomology) (w : PolynomialForm k 1) x,
      right x (PathForms.pure (ofAlgebra k A.zeroHomology) c w) =
        c • pathPrimitive GA (x * PathForms.pure A 1 w) :=
    fun c w x => by simp [right, PathForms.pure]
  suffices key : ∀ x y, pathPrimitive GA (x * y) = left y (C x) + right x (C y) by
    rw [key, hu, hv, PathForms.const_apply, PathForms.const_apply, hl, hr,
      ← one_eq_pure, one_mul, mul_one]
  have hext : ∀ F F' : (PathForms.obj (ofAlgebra k A.zeroHomology)).obj.carrier →ₗ[k]
      GA.LinearModule, (∀ (c : A.zeroHomology) (w : PolynomialForm k 1),
        F (PathForms.pure (ofAlgebra k A.zeroHomology) c w) =
          F' (PathForms.pure (ofAlgebra k A.zeroHomology) c w)) → ∀ z, F z = F' z :=
    fun F F' h z => by
    obtain ⟨t, rfl⟩ := (ofTensor (ofAlgebra k A.zeroHomology)).surjective z
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul c w => exact h c w
  intro x y
  induction x using path_induction with
  | h0 => simp [hext (right 0) 0 (fun c w => by rw [hr]; simp)]
  | hadd p q hp hq =>
    rw [add_mul, map_add, hp, hq, map_add, map_add,
      hext (right (p + q)) (right p + right q) fun c w => by
        rw [LinearMap.add_apply, hr, hr, hr, add_mul, map_add, smul_add],
      LinearMap.add_apply]
    abel
  | hpure i j a w ha hw =>
    induction y using path_induction with
    | h0 => simp [hext (left 0) 0 (fun c w => by rw [hl]; simp)]
    | hadd p q hp hq =>
      rw [mul_add, map_add, hp, hq, map_add, map_add,
        hext (left (p + q)) (left p + left q) fun c w => by
          rw [LinearMap.add_apply, hl, hl, hl, mul_add, map_add, smul_add],
        LinearMap.add_apply]
      abel
    | hpure i' j' a' w' ha' hw' =>
      have hC : ∀ (b : A.obj.carrier) (z : PolynomialForm k 1),
          C (PathForms.pure A b z) =
            PathForms.pure (ofAlgebra k A.zeroHomology) (GA.classZero b) z := fun b z =>
        map_pure _ b z
      rw [hC, hC, hl, hr, pure_mul_pure a w' hw ha', pure_mul_pure 1 w' hw ha',
        pure_mul_pure a w' hw (SetLike.one_mem_graded A.obj.deg), one_mul, mul_one, mul_zero,
        Int.negOnePow_zero, Units.val_one, one_smul, map_zsmul, map_zsmul, pathPrimitive_pure,
        pathPrimitive_pure, pathPrimitive_pure, degreeSign_mul_of_mem ha ha', GA.linearPart_mul,
        smul_add, smul_add]
      have hcs : ∀ {l : ℤ} {b : A.obj.carrier}, b ∈ A.obj.deg l →
          GA.classZero (degreeSign A b) = GA.classZero b := fun {l b} hb => by
        rw [degreeSign_apply hb, map_zsmul]
        rcases eq_or_ne l 0 with rfl | hl
        · simp
        · rw [GA.classZero_of_ne hl hb, smul_zero]
      rw [hcs ha, hcs ha']
      congr 1
      · rw [smul_comm (GA.classZero a), smul_comm (GA.classZero a)]
      · rw [smul_comm (GA.classZero a')]
        rcases eq_or_ne i' 0 with rfl | hi'
        · rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul]
        · rw [GA.classZero_of_ne hi' ha', zero_smul, smul_zero, smul_zero]

/-- The homotopy of linear complexes given by a path of maps. -/
noncomputable def pathHomotopy :
    GB.LinearModule →ₛₗ[(mapZeroHomology (H ≫ eval A 0)).toRingHom] GA.LinearModule where
  toFun m := m.sum fun i c =>
    mapZeroHomology (H ≫ eval A 0) c • pathPrimitive GA (H.hom.toAlgHom (GB.gen i))
  map_add' m m' := Finsupp.sum_add_index' (by simp) (by simp [add_smul])
  map_smul' c m := by
    rw [Finsupp.sum_smul_index' (by simp), Finsupp.smul_sum]
    simp [mul_smul]

theorem pathHomotopy_single (i : GB.Index) (c : B.zeroHomology) :
    pathHomotopy GA GB H (Finsupp.single i c) =
      mapZeroHomology (H ≫ eval A 0) c • pathPrimitive GA (H.hom.toAlgHom (GB.gen i)) := by
  show (Finsupp.single i c).sum (fun i c =>
    mapZeroHomology (H ≫ eval A 0) c • pathPrimitive GA (H.hom.toAlgHom (GB.gen i))) = _
  exact Finsupp.sum_single_index (by simp)

theorem pathPrimitive_map (b : B.obj.carrier) :
    pathPrimitive GA (H.hom.toAlgHom b) = pathHomotopy GA GB H (GB.linearPart b) := by
  induction b using GB.induction_on with
  | hone =>
    rw [map_one, GB.linearPart_one, LinearMap.map_zero,
      one_eq_pure, pathPrimitive_pure,
      degreeSign_apply (SetLike.one_mem_graded A.obj.deg), map_zsmul, GA.linearPart_one,
      smul_zero, smul_zero]
  | hzero => rw [map_zero, map_zero, map_zero, LinearMap.map_zero]
  | hadd a b ha hb => rw [map_add, map_add, map_add, ha, hb, LinearMap.map_add]
  | hsmul c a ha =>
    rw [map_smul, map_smul, ha, map_smul, ← algebraMap_smul B.zeroHomology c (GB.linearPart a),
      LinearMap.map_smulₛₗ]
    show _ = mapZeroHomology (H ≫ eval A 0) (algebraMap k _ c) • _
    rw [AlgHom.commutes, algebraMap_smul]
  | hgen i a ha =>
    rw [map_mul, pathPrimitive_mul GA (classes_path_eq_const GA GB H (GB.gen i))
      (classes_path_eq_const GA GB H a), ha, GB.linearPart_mul, map_add, LinearMap.map_smulₛₗ,
      LinearMap.map_smulₛₗ, GB.linearPart_gen, pathHomotopy_single, map_one, one_smul]
    rfl

/-- **Homotopic maps give homotopic maps of linear complexes.** -/
theorem linearComplexMap_sub (z : GB.LinearModule) :
    linearComplexMap GA GB (H ≫ eval A 1) z - linearComplexMap GA GB (H ≫ eval A 0) z =
      GA.linearD (pathHomotopy GA GB H z) + pathHomotopy GA GB H (GB.linearD z) := by
  induction z using Finsupp.induction_linear with
  | zero =>
    simp only [LinearMap.map_zero]
    rw [sub_zero, add_zero]
  | add p q hp hq =>
    simp only [LinearMap.map_add]
    rw [add_sub_add_comm, hp, hq]
    abel
  | single i c =>
    rw [linearComplexMap_single, linearComplexMap_single, mapZeroHomology_eval GA GB,
      GB.linearD_single, pathHomotopy_single, map_smul, LinearMap.map_smulₛₗ,
      ← pathPrimitive_map, ← smul_sub, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← smul_add,
      H.hom.map_d]
    refine congrArg (mapZeroHomology (H ≫ eval A 0) c • ·) ?_
    rw [add_comm, pathPrimitive_d]
    rfl

/-- The homotopy raises the degree by one. -/
theorem pathHomotopy_apply_eq_zero {n : ℕ} {z : GB.LinearModule}
    (hz : ∀ i, GB.degree i ≠ n → z i = 0) (j : GA.Index) (hj : GA.degree j ≠ n + 1) :
    pathHomotopy GA GB H z j = 0 := by
  have key : ∀ {m : ℤ} {x : (PathForms.obj A).obj.carrier}, x ∈ (PathForms.obj A).obj.deg m →
      (GA.degree j : ℤ) ≠ m + 1 → pathPrimitive GA x j = 0 := by
    intro m x hx hm
    suffices (PathForms.obj A).obj.deg m ≤ LinearMap.ker
        ((Finsupp.lapply (R := k) j).comp (pathPrimitive GA)) from this hx
    refine Submodule.span_le.2 ?_
    rintro _ ⟨p, q, a, (w : PolynomialForm k 1), rfl, ha, hw, rfl⟩
    show pathPrimitive GA (PathForms.pure A a w) j = 0
    rw [pathPrimitive_pure, Finsupp.smul_apply]
    rcases eq_or_ne q (-1) with rfl | hq
    · rw [degreeSign_apply ha, map_zsmul, Finsupp.smul_apply,
        GA.linearPart_apply_eq_zero ha (by omega), smul_zero, smul_zero]
    · rw [PolynomialForm.integral_of_mem hq hw, zero_smul]
  rw [← z.sum_single, map_finsuppSum, Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [pathHomotopy_single, Finsupp.smul_apply,
    key (H.hom.map_mem (GB.gen_mem i)) ?_, smul_zero]
  have : GB.degree i = n := by_contra fun h => Finsupp.mem_support_iff.1 hi (hz i h)
  omega

end DerivedGeometry
