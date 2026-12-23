import Canon.Lemmas.DerivedGeometry.AnimatedDG.FormsContraction
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# The Poincaré lemma with coefficients in a complex

Let `S` be a module with a differential `dS` and an involution `p` that anticommutes with it
(the sign of the degree). On `S ⊗ Ω(Δᵐ)` the differential is `dS ⊗ 1 + p ⊗ d`, and the
contraction to a vertex is `p ⊗ ι`. A cycle in a submodule stable under both is a constant cycle
plus a boundary of an element of that submodule. For the submodule of everything this computes
the homology of `S ⊗ Ω(Δᵐ)`; for forms that vanish on the faces through the vertex it shows that
the kernel of the restriction to a horn is acyclic.

* `DerivedGeometry.PolynomialForm.tensor_exists_constant_add_boundary`: the decomposition.
-/

universe u v

open DerivedGeometry.EulerContraction TensorProduct

namespace DerivedGeometry.PolynomialForm

variable {k : Type u} [CommRing k] {m : ℕ} {S : Type v} [AddCommGroup S] [Module k S]

/-- The total differential on forms with coefficients in a complex. -/
noncomputable def tensorD (p dS : S →ₗ[k] S) :
    S ⊗[k] PolynomialForm k m →ₗ[k] S ⊗[k] PolynomialForm k m :=
  TensorProduct.map dS LinearMap.id + TensorProduct.map p d

/-- The contraction to a vertex on forms with coefficients in a complex. -/
noncomputable def tensorContraction (p : S →ₗ[k] S) (v : Fin (m + 1)) :
    S ⊗[k] PolynomialForm k m →ₗ[k] S ⊗[k] PolynomialForm k m :=
  TensorProduct.map p (contraction v)

theorem tensorD_tmul (p dS : S →ₗ[k] S) (a : S) (w : PolynomialForm k m) :
    tensorD p dS (a ⊗ₜ[k] w) = dS a ⊗ₜ[k] w + p a ⊗ₜ[k] d w := by
  simp [tensorD]

theorem tensorContraction_tmul (p : S →ₗ[k] S) (v : Fin (m + 1)) (a : S)
    (w : PolynomialForm k m) :
    tensorContraction p v (a ⊗ₜ[k] w) = p a ⊗ₜ[k] contraction v w := by
  simp [tensorContraction]

variable {p dS : S →ₗ[k] S}

theorem tensorD_tensorD (hp : ∀ a, p (p a) = a) (hpd : ∀ a, p (dS a) = -dS (p a))
    (hd : ∀ a, dS (dS a) = 0) (x : S ⊗[k] PolynomialForm k m) :
    tensorD p dS (tensorD p dS x) = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a w =>
    simp only [tensorD_tmul, map_add, hd, hpd, d_d, hp]
    simp [TensorProduct.neg_tmul]
  | add x y hx hy => simp [hx, hy]

theorem euler_tensor (hp : ∀ a, p (p a) = a) (hpd : ∀ a, p (dS a) = -dS (p a)) (v : Fin (m + 1))
    (a : S) (w : PolynomialForm k m) :
    euler (tensorD p dS) (tensorContraction p v) (a ⊗ₜ[k] w) = a ⊗ₜ[k] lie v w := by
  simp only [euler_apply, tensorD_tmul, tensorContraction_tmul, map_add, hp, hpd,
    TensorProduct.neg_tmul, TensorProduct.tmul_add]
  abel

theorem tmul_mem_weightSpace (hp : ∀ a, p (p a) = a) (hpd : ∀ a, p (dS a) = -dS (p a))
    (v : Fin (m + 1)) (a : S) {n : ℕ} {w : PolynomialForm k m}
    (hw : w ∈ weightSpace d (contraction v) n) :
    a ⊗ₜ[k] w ∈ weightSpace (tensorD p dS) (tensorContraction p v) n := by
  rw [mem_weightSpace, euler_tensor hp hpd]
  show a ⊗ₜ[k] euler d (contraction v) w = _
  rw [(mem_weightSpace _ _).1 hw, TensorProduct.tmul_smul]

/-- Forms with coefficients are spanned by weight vectors. -/
theorem tensor_iSup_weightSpace (hp : ∀ a, p (p a) = a) (hpd : ∀ a, p (dS a) = -dS (p a))
    (v : Fin (m + 1)) :
    ⨆ n, weightSpace (tensorD (k := k) p dS) (tensorContraction p v) n = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | tmul a w =>
    obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ w).1
      (iSup_weightSpace (k := k) v ▸ Submodule.mem_top)
    rw [Finsupp.sum, TensorProduct.tmul_sum]
    exact Submodule.sum_mem _ fun n _ =>
      Submodule.mem_iSup_of_mem n (tmul_mem_weightSpace hp hpd v a (hf n))

/-- With coefficients too, the weight zero part consists of the constants. -/
theorem tensor_exists_of_weightZero [Algebra ℚ k] (hp : ∀ a, p (p a) = a)
    (hpd : ∀ a, p (dS a) = -dS (p a)) (v : Fin (m + 1)) {x : S ⊗[k] PolynomialForm k m}
    (hx : x ∈ weightSpace (tensorD p dS) (tensorContraction p v) 0) :
    ∃ a : S, x = a ⊗ₜ[k] 1 := by
  classical
  -- split off the positive weights
  have hsplit : ∀ y : S ⊗[k] PolynomialForm k m, ∃ a : S, y - a ⊗ₜ[k] 1 ∈
      ⨆ n : ℕ, weightSpace (tensorD p dS) (tensorContraction p v) (n + 1) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add y z hy hz =>
      obtain ⟨a, ha⟩ := hy
      obtain ⟨b, hb⟩ := hz
      exact ⟨a + b, by rw [TensorProduct.add_tmul, add_sub_add_comm]; exact add_mem ha hb⟩
    | tmul a w =>
      obtain ⟨c₀, hc₀, b, hb, rfl⟩ := Submodule.mem_sup.1
        (constants_sup_positiveWeight (k := k) v ▸ Submodule.mem_top (x := w))
      obtain ⟨c, rfl⟩ := Submodule.mem_one.1 hc₀
      refine ⟨c • a, ?_⟩
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_add, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', add_sub_cancel_left]
      obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ b).1 hb
      rw [Finsupp.sum, TensorProduct.tmul_sum]
      exact Submodule.sum_mem _ fun n _ =>
        Submodule.mem_iSup_of_mem (p := fun n : ℕ =>
          weightSpace (tensorD p dS) (tensorContraction p v) (n + 1)) n
          (tmul_mem_weightSpace hp hpd v a (hf n))
  obtain ⟨a, ha⟩ := hsplit x
  refine ⟨a, ?_⟩
  have h1 : a ⊗ₜ[k] (1 : PolynomialForm k m) ∈
      weightSpace (tensorD p dS) (tensorContraction p v) 0 := by
    refine tmul_mem_weightSpace hp hpd v a ((mem_weightSpace _ _).2 ?_)
    rw [euler_apply, contraction_one, map_zero, zero_add,
      ← map_one (algebraMap (MvPolynomial (Fin m) k) (PolynomialForm k m)), d_algebraMap,
      gradient_one, map_zero, map_zero, Nat.cast_zero, zero_smul]
  obtain ⟨f, hf, hfx⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 ha
  let g : ℕ → S ⊗[k] PolynomialForm k m
    | 0 => -(x - a ⊗ₜ[k] 1)
    | l + 1 => f l
  have hg : ∀ l, euler (tensorD p dS) (tensorContraction p v) (g l) = (l : k) • g l
    | 0 => (mem_weightSpace _ _).1 (Submodule.neg_mem _ (Submodule.sub_mem _ hx h1))
    | l + 1 => (mem_weightSpace _ _).1 (hf l)
  have hsum : ∑ l ∈ insert 0 (f.support.map ⟨Nat.succ, Nat.succ_injective⟩), g l = 0 := by
    rw [Finset.sum_insert (by simp), Finset.sum_map]
    exact (congrArg (-(x - a ⊗ₜ[k] 1) + ·) hfx).trans (neg_add_cancel _)
  have h := component_mem (euler (tensorD p dS) (tensorContraction p v)) ⊥
    (fun z hz => by simp [(Submodule.mem_bot k).1 hz]) _ g (fun l _ => hg l)
    (by rw [hsum]; exact zero_mem _) 0 (Finset.mem_insert_self _ _)
  exact sub_eq_zero.1 (neg_eq_zero.1 ((Submodule.mem_bot k).1 h))

/-- **Poincaré lemma with coefficients**, relative to a submodule stable under the differential
and the contraction to a vertex. -/
theorem tensor_exists_constant_add_boundary [Algebra ℚ k] (hp : ∀ a, p (p a) = a)
    (hpd : ∀ a, p (dS a) = -dS (p a)) (hd : ∀ a, dS (dS a) = 0) (v : Fin (m + 1))
    (K : Submodule k (S ⊗[k] PolynomialForm k m)) (hKd : ∀ x ∈ K, tensorD p dS x ∈ K)
    (hKc : ∀ x ∈ K, tensorContraction p v x ∈ K) {x : S ⊗[k] PolynomialForm k m} (hx : x ∈ K)
    (hdx : tensorD p dS x = 0) :
    ∃ (a : S) (y : S ⊗[k] PolynomialForm k m), a ⊗ₜ[k] 1 ∈ K ∧
      tensorD p dS (a ⊗ₜ[k] (1 : PolynomialForm k m)) = 0 ∧ y ∈ K ∧
        x = a ⊗ₜ[k] 1 + tensorD p dS y := by
  obtain ⟨x₀, y, hx₀, hw, hd₀, hy, e⟩ := exists_weightZero_add_boundary
    (tensorD_tensorD hp hpd hd) (tensor_iSup_weightSpace hp hpd v) K hKd hKc hx hdx
  obtain ⟨a, rfl⟩ := tensor_exists_of_weightZero hp hpd v hw
  exact ⟨a, y, hx₀, hd₀, hy, e⟩

/-- Restriction to faces through the vertex commutes with the contraction, with coefficients. -/
theorem lTensor_pullback_tensorContraction {n : ℕ} (θ : Fin (n + 1) → Fin (m + 1))
    (w : Fin (n + 1)) (x : S ⊗[k] PolynomialForm k m) :
    LinearMap.lTensor S (pullback (k := k) θ).toLinearMap (tensorContraction p (θ w) x) =
      tensorContraction p w (LinearMap.lTensor S (pullback (k := k) θ).toLinearMap x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a y => simp [tensorContraction_tmul, pullback_contraction]
  | add x y hx hy => simp [hx, hy]

/-- Restriction along a map of vertices commutes with the total differential. -/
theorem lTensor_pullback_tensorD {n : ℕ} (θ : Fin (n + 1) → Fin (m + 1))
    (x : S ⊗[k] PolynomialForm k m) :
    LinearMap.lTensor S (pullback (k := k) θ).toLinearMap (tensorD p dS x) =
      tensorD p dS (LinearMap.lTensor S (pullback (k := k) θ).toLinearMap x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a y => simp [tensorD_tmul, pullback_d]
  | add x y hx hy => simp [hx, hy]

/-- Forms with coefficients that vanish on all faces but the one opposite `v` form an acyclic
complex: the kernel of restriction to a horn. -/
theorem exists_horn_kernel_primitive [Algebra ℚ k] (hp : ∀ a, p (p a) = a)
    (hpd : ∀ a, p (dS a) = -dS (p a)) (hd : ∀ a, dS (dS a) = 0) {n : ℕ} (v : Fin (n + 2))
    {x : S ⊗[k] PolynomialForm k (n + 1)}
    (hx : ∀ j, j ≠ v → LinearMap.lTensor S (pullback (k := k) j.succAbove).toLinearMap x = 0)
    (hdx : tensorD p dS x = 0) :
    ∃ y : S ⊗[k] PolynomialForm k (n + 1),
      (∀ j, j ≠ v → LinearMap.lTensor S (pullback (k := k) j.succAbove).toLinearMap y = 0) ∧
        x = tensorD p dS y := by
  let K : Submodule k (S ⊗[k] PolynomialForm k (n + 1)) :=
    ⨅ (j : Fin (n + 2)) (_ : j ≠ v),
      LinearMap.ker (LinearMap.lTensor S (pullback (k := k) j.succAbove).toLinearMap)
  have hK : ∀ z, z ∈ K ↔ ∀ j, j ≠ v →
      LinearMap.lTensor S (pullback (k := k) j.succAbove).toLinearMap z = 0 := by
    simp [K]
  obtain ⟨a, y, ha, -, hy, e⟩ := tensor_exists_constant_add_boundary hp hpd hd v K
    (fun z hz => (hK _).2 fun j hj => by
      rw [lTensor_pullback_tensorD, (hK z).1 hz j hj, map_zero])
    (fun z hz => (hK _).2 fun j hj => by
      obtain ⟨w, hw⟩ := Fin.exists_succAbove_eq (Ne.symm hj)
      have h := lTensor_pullback_tensorContraction (p := p) j.succAbove w z
      rw [hw, (hK z).1 hz j hj, map_zero] at h
      exact h)
    ((hK x).2 hx) hdx
  refine ⟨y, (hK y).1 hy, ?_⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin (n + 2), j ≠ v := exists_ne v
  have h1 := (hK _).1 ha j hj
  rw [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, map_one] at h1
  have h2 := congrArg (LinearMap.lTensor S
    (pullback (k := k) (fun _ : Fin (n + 1 + 1) => (0 : Fin (n + 1)))).toLinearMap) h1
  rw [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, map_one, map_zero] at h2
  rw [e, h2, zero_add]

/-- The value of a form at a vertex, zero on forms of positive degree. -/
noncomputable def vertexValue (v : Fin (m + 1)) : PolynomialForm k m →ₐ[k] k :=
  (MvPolynomial.aeval fun i => if i.succ = v then (1 : k) else 0).comp
    ((ExteriorAlgebra.algebraMapInv (R := MvPolynomial (Fin m) k)
      (M := Fin m → MvPolynomial (Fin m) k)).restrictScalars k)

/-- Differentials have no value at a vertex. -/
theorem vertexValue_d (v : Fin (m + 1)) (x : PolynomialForm k m) : vertexValue v (d x) = 0 := by
  have key : ExteriorAlgebra.algebraMapInv (d x) = 0 := by
    induction x using induction' with
    | hmap q => rw [d_algebraMap, ExteriorAlgebra.algebraMapInv, ExteriorAlgebra.lift_ι_apply,
        LinearMap.zero_apply]
    | hdt i => rw [d_dt, map_zero]
    | hmul a b ha hb => rw [d_mul, map_add, map_mul, map_mul, ha, hb, zero_mul, mul_zero, add_zero]
    | hadd a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  simp [vertexValue, key]

/-- Every cycle with coefficients in a complex is homologous to a constant cycle. -/
theorem exists_cycle_add_boundary [Algebra ℚ k] (hp : ∀ a, p (p a) = a)
    (hpd : ∀ a, p (dS a) = -dS (p a)) (hd : ∀ a, dS (dS a) = 0)
    {x : S ⊗[k] PolynomialForm k m} (hdx : tensorD p dS x = 0) :
    ∃ (a : S) (y : S ⊗[k] PolynomialForm k m), dS a = 0 ∧
      x = a ⊗ₜ[k] 1 + tensorD p dS y := by
  obtain ⟨a, y, -, hda, -, e⟩ := tensor_exists_constant_add_boundary hp hpd hd 0 ⊤
    (fun _ _ => trivial) (fun _ _ => trivial) (x := x) trivial hdx
  refine ⟨a, y, ?_, e⟩
  have h := congrArg
    ((TensorProduct.rid k S).toLinearMap ∘ₗ LinearMap.lTensor S (vertexValue 0).toLinearMap) hda
  simpa [tensorD_tmul, vertexValue_d] using h

/-- A constant cycle that bounds with polynomial forms as coefficients bounds. -/
theorem exists_primitive_of_tmul_one {a : S} {y : S ⊗[k] PolynomialForm k m}
    (h : a ⊗ₜ[k] (1 : PolynomialForm k m) = tensorD p dS y) : ∃ b : S, a = dS b := by
  let e : S ⊗[k] PolynomialForm k m →ₗ[k] S :=
    (TensorProduct.rid k S).toLinearMap ∘ₗ LinearMap.lTensor S (vertexValue 0).toLinearMap
  have he : ∀ z, e (tensorD p dS z) = dS (e z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b w => simp [e, tensorD_tmul, vertexValue_d]
    | add z z' hz hz' => simp [hz, hz']
  refine ⟨e y, ?_⟩
  rw [← he, ← h]
  simp [e]

end DerivedGeometry.PolynomialForm
