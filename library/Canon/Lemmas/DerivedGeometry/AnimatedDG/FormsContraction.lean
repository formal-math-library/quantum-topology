import Canon.DerivedGeometry.DG.PolynomialForms
import Canon.Lemmas.DerivedGeometry.AnimatedDG.EulerContraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

/-!
# The contraction of polynomial forms to a vertex

For a vertex `v` of the simplex the Euler vector field centred at `v` gives an odd derivation of
the polynomial forms which sends `dtᵢ` to `tᵢ - δ(v, i)`. Together with the de Rham differential
it makes the forms a sum of weight spaces, the weight zero part being the constants. It commutes
with the pullback along every map of vertices that hits `v`, so it is compatible with the
restrictions to the faces through `v`.

* `DerivedGeometry.PolynomialForm.contraction`: the odd derivation.
* `DerivedGeometry.PolynomialForm.pullback_contraction`: compatibility with maps of vertices.
* `DerivedGeometry.PolynomialForm.exists_constant_add_boundary`: every closed form in a stable
  submodule is a constant plus the differential of a form in that submodule (Poincaré lemma).
-/

universe u

open DerivedGeometry.EulerContraction

namespace DerivedGeometry.PolynomialForm

variable {k : Type u} [CommRing k] {m n : ℕ}

/-- The coordinate `tᵢ` centred at the vertex `v`. -/
noncomputable def centred (v : Fin (m + 1)) (i : Fin m) : MvPolynomial (Fin m) k :=
  MvPolynomial.X i - if i.succ = v then 1 else 0

/-- The functional on one-forms given by the Euler vector field centred at `v`. -/
noncomputable def eulerField (v : Fin (m + 1)) :
    Module.Dual (MvPolynomial (Fin m) k) (Fin m → MvPolynomial (Fin m) k) :=
  Fintype.linearCombination (MvPolynomial (Fin m) k) (centred v)

theorem eulerField_apply (v : Fin (m + 1)) (a : Fin m → MvPolynomial (Fin m) k) :
    eulerField v a = ∑ i, a i * centred v i := by
  simp [eulerField, Fintype.linearCombination_apply]

/-- The contraction of forms with the Euler vector field centred at `v`. -/
noncomputable def contraction (v : Fin (m + 1)) : PolynomialForm k m →ₗ[k] PolynomialForm k m :=
  (CliffordAlgebra.contractLeft (eulerField v)).restrictScalars k

theorem contraction_algebraMap (v : Fin (m + 1)) (p : MvPolynomial (Fin m) k) :
    contraction v (algebraMap _ (PolynomialForm k m) p) = 0 :=
  CliffordAlgebra.contractLeft_algebraMap _ (eulerField v) p

theorem contraction_one (v : Fin (m + 1)) : contraction v (1 : PolynomialForm k m) = 0 := by
  rw [← map_one (algebraMap (MvPolynomial (Fin m) k) (PolynomialForm k m)),
    contraction_algebraMap]

theorem contraction_ι (v : Fin (m + 1)) (a : Fin m → MvPolynomial (Fin m) k) :
    contraction v (ExteriorAlgebra.ι _ a) =
      algebraMap _ (PolynomialForm k m) (eulerField v a) :=
  CliffordAlgebra.contractLeft_ι _ _ a

theorem contraction_dt (v : Fin (m + 1)) (i : Fin m) :
    contraction v (dt i : PolynomialForm k m) = algebraMap (MvPolynomial (Fin m) k) (PolynomialForm k m) (centred v i) := by
  classical
  rw [dt, contraction_ι, eulerField_apply,
    Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul])
      (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, one_mul]

theorem contraction_mul (v : Fin (m + 1)) (x y : PolynomialForm k m) :
    contraction v (x * y) = contraction v x * y + parity x * contraction v y := by
  induction x using CliffordAlgebra.left_induction generalizing y with
  | algebraMap p =>
    rw [contraction_algebraMap, zero_mul, zero_add, AlgHom.commutes]
    exact CliffordAlgebra.contractLeft_algebraMap_mul (eulerField v) p y
  | add a b ha hb => rw [add_mul, map_add, ha, hb, map_add, map_add, add_mul, add_mul]; abel
  | ι_mul x a hx =>
    have h : ∀ z, contraction v (CliffordAlgebra.ι _ a * z) =
        eulerField v a • z - CliffordAlgebra.ι _ a * contraction v z :=
      fun z => CliffordAlgebra.contractLeft_ι_mul (eulerField v) a z
    rw [mul_assoc, h, h, hx, map_mul, parity, CliffordAlgebra.involute_ι, sub_mul,
      Algebra.smul_mul_assoc, mul_add, ← mul_assoc, ← mul_assoc, neg_mul, neg_mul]
    abel

theorem contraction_parity (v : Fin (m + 1)) (x : PolynomialForm k m) :
    contraction v (parity x) = -parity (contraction v x) := by
  induction x using induction' with
  | hmap p => rw [AlgHom.commutes, contraction_algebraMap, map_zero, neg_zero]
  | hdt i =>
    rw [parity, dt, CliffordAlgebra.involute_ι, map_neg, ← dt, contraction_dt,
      AlgHom.commutes]
  | hmul a b ha hb =>
    rw [map_mul, contraction_mul, ha, hb, contraction_mul, map_add, map_mul, map_mul, neg_add,
      neg_mul, mul_neg]
  | hadd a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add, neg_add]

/-- The Lie derivative `d ι + ι d` along the Euler vector field centred at `v`. -/
noncomputable abbrev lie (v : Fin (m + 1)) : PolynomialForm k m →ₗ[k] PolynomialForm k m :=
  euler d (contraction v)

theorem lie_mul (v : Fin (m + 1)) (x y : PolynomialForm k m) :
    lie v (x * y) = lie v x * y + x * lie v y := by
  have hp : parity (parity x) = x := CliffordAlgebra.involute_involute x
  simp only [euler_apply, contraction_mul, d_mul, map_add, d_parity, contraction_parity, hp]
  simp only [add_mul, mul_add, neg_mul]
  abel

theorem lie_algebraMap_X (v : Fin (m + 1)) (i : Fin m) :
    lie v (algebraMap (MvPolynomial (Fin m) k) (PolynomialForm k m) (MvPolynomial.X i)) =
      algebraMap (MvPolynomial (Fin m) k) (PolynomialForm k m) (centred v i) := by
  rw [euler_apply, contraction_algebraMap, map_zero, zero_add, ← dt_eq_d, contraction_dt]

theorem lie_algebraMap_C (v : Fin (m + 1)) (c : k) :
    lie v (algebraMap k (PolynomialForm k m) c) = 0 := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin m) k), euler_apply,
    contraction_algebraMap, map_zero, zero_add, d_algebraMap, MvPolynomial.algebraMap_eq,
    gradient_C, map_zero, map_zero]

theorem d_centred (v : Fin (m + 1)) (i : Fin m) :
    d (algebraMap (MvPolynomial (Fin m) k) (PolynomialForm k m) (centred v i)) = dt i := by
  rw [centred, d_algebraMap, map_sub, gradient_X, dt]
  split_ifs <;> simp [gradient_one]

/-- The vertex coordinates change under the Lie derivative by their value at the vertex. -/
theorem lie_vertexCoordinate (v j : Fin (m + 1)) :
    lie v (algebraMap (MvPolynomial (Fin m) k) (PolynomialForm k m) (vertexCoordinate j)) =
      algebraMap (MvPolynomial (Fin m) k) (PolynomialForm k m) (vertexCoordinate j - if j = v then 1 else 0) := by
  have h1 : lie v (algebraMap _ (PolynomialForm k m) (1 : MvPolynomial (Fin m) k)) = 0 := by
    have h := lie_algebraMap_C (k := k) v (1 : k)
    rwa [map_one, ← map_one (algebraMap (MvPolynomial (Fin m) k) (PolynomialForm k m))] at h
  cases j using Fin.cases with
  | succ i =>
    rw [vertexCoordinate_succ, lie_algebraMap_X, centred]
  | zero =>
    have e : ∀ w : Fin (m + 1), (∑ i : Fin m, if i.succ = w then (1 : MvPolynomial (Fin m) k)
        else 0) = 1 - if (0 : Fin (m + 1)) = w then 1 else 0 := by
      intro w
      cases w using Fin.cases with
      | zero => simp [Fin.succ_ne_zero]
      | succ l => simp [Fin.succ_inj, (Fin.succ_ne_zero l).symm]
    rw [show vertexCoordinate (k := k) (0 : Fin (m + 1)) = 1 - ∑ i, MvPolynomial.X i from rfl,
      map_sub, map_sub, h1, map_sum, map_sum, zero_sub]
    simp only [lie_algebraMap_X]
    rw [← map_sum, ← map_neg]
    congr 1
    simp only [centred, Finset.sum_sub_distrib, e]
    ring

theorem pullback_centred (θ : Fin (n + 1) → Fin (m + 1)) (w : Fin (n + 1)) (i : Fin m) :
    algebraMap (MvPolynomial (Fin n) k) (PolynomialForm k n) (coordinateMap θ (centred (θ w) i)) =
      lie w (algebraMap (MvPolynomial (Fin n) k) (PolynomialForm k n) (coordinateMap θ (MvPolynomial.X i))) := by
  rw [centred, map_sub, ← vertexCoordinate_succ, coordinateMap_vertexCoordinate, map_sum,
    map_sum]
  simp only [lie_vertexCoordinate]
  rw [← map_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  congr 2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h h' h' <;> simp_all

/-- The contraction commutes with the pullback along a map of vertices through the vertex. -/
theorem pullback_contraction (θ : Fin (n + 1) → Fin (m + 1)) (w : Fin (n + 1))
    (x : PolynomialForm k m) :
    pullback θ (contraction (θ w) x) = contraction w (pullback θ x) := by
  induction x using induction' with
  | hmap p => rw [contraction_algebraMap, map_zero, pullback_algebraMap, contraction_algebraMap]
  | hdt i =>
    rw [contraction_dt, pullback_algebraMap, pullback_dt, pullback_centred, euler_apply,
      contraction_algebraMap, map_zero, zero_add]
  | hmul a b ha hb =>
    rw [contraction_mul, map_add, map_mul, map_mul, map_mul, contraction_mul, ha, hb,
      pullback_parity]
  | hadd a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

/-- The span of the forms of positive weight. -/
noncomputable def positiveWeight (v : Fin (m + 1)) : Submodule k (PolynomialForm k m) :=
  ⨆ n : ℕ, weightSpace d (contraction v) (n + 1)

theorem mul_mem_weightSpace (v : Fin (m + 1)) {a b : ℕ} {x y : PolynomialForm k m}
    (hx : x ∈ weightSpace d (contraction v) a) (hy : y ∈ weightSpace d (contraction v) b) :
    x * y ∈ weightSpace d (contraction v) (a + b) := by
  rw [mem_weightSpace] at hx hy ⊢
  show lie v (x * y) = _
  rw [lie_mul]
  show euler d (contraction v) x * y + x * euler d (contraction v) y = _
  rw [hx, hy, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Nat.cast_add, add_smul]

theorem mul_mem_positiveWeight (v : Fin (m + 1)) {x y : PolynomialForm k m}
    (hx : x ∈ positiveWeight v) (hy : y ∈ positiveWeight v) : x * y ∈ positiveWeight v := by
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ x).1 hx
  obtain ⟨g, hg, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ y).1 hy
  rw [Finsupp.sum, Finsupp.sum, Finset.sum_mul_sum]
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
  have h := mul_mem_weightSpace v (hf a) (hg b)
  rw [show a + 1 + (b + 1) = a + 1 + b + 1 from (add_assoc (a + 1) b 1).symm] at h
  exact Submodule.mem_iSup_of_mem (p := fun n : ℕ => weightSpace d (contraction v) (n + 1))
    (a + 1 + b) h

/-- The constants and the forms of positive weight span all forms. -/
theorem constants_sup_positiveWeight (v : Fin (m + 1)) :
    (1 : Submodule k (PolynomialForm k m)) ⊔ positiveWeight v = ⊤ := by
  have hpos : positiveWeight v ≤ (1 : Submodule k (PolynomialForm k m)) ⊔ positiveWeight v :=
    le_sup_right
  have hclosed : ∀ a b : PolynomialForm k m, a ∈ (1 : Submodule k _) ⊔ positiveWeight v →
      b ∈ (1 : Submodule k _) ⊔ positiveWeight v →
      a * b ∈ (1 : Submodule k _) ⊔ positiveWeight v := by
    intro a b ha hb
    obtain ⟨a₀, ha₀, a₁, ha₁, rfl⟩ := Submodule.mem_sup.1 ha
    obtain ⟨b₀, hb₀, b₁, hb₁, rfl⟩ := Submodule.mem_sup.1 hb
    obtain ⟨c, rfl⟩ := Submodule.mem_one.1 ha₀
    obtain ⟨c', rfl⟩ := Submodule.mem_one.1 hb₀
    rw [add_mul, ← Algebra.smul_def, mul_add a₁, ← Algebra.commutes c' a₁, ← Algebra.smul_def]
    exact add_mem (Submodule.smul_mem _ c hb)
      (add_mem (hpos (Submodule.smul_mem _ c' ha₁)) (hpos (mul_mem_positiveWeight v ha₁ hb₁)))
  have hu : ∀ i, algebraMap (MvPolynomial (Fin m) k) (PolynomialForm k m) (centred v i) ∈ positiveWeight v := by
    refine fun i => Submodule.mem_iSup_of_mem 0 ((mem_weightSpace _ _).2 ?_)
    show lie v _ = _
    rw [euler_apply, contraction_algebraMap, map_zero, zero_add, d_centred, contraction_dt]
    simp
  refine Submodule.eq_top_iff'.2 fun x => ?_
  induction x using induction' with
  | hmap p =>
    induction p using MvPolynomial.induction_on with
    | C c =>
      refine Submodule.mem_sup_left ?_
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      exact Submodule.algebraMap_mem c
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      refine hclosed _ _ hp ?_
      rw [show (MvPolynomial.X i : MvPolynomial (Fin m) k) =
        centred v i + if i.succ = v then 1 else 0 by rw [centred, sub_add_cancel], map_add]
      refine add_mem (hpos (hu i)) (Submodule.mem_sup_left ?_)
      split_ifs
      · rw [map_one]; exact Submodule.one_le.1 le_rfl
      · rw [map_zero]; exact zero_mem _
  | hdt i =>
    refine hpos (Submodule.mem_iSup_of_mem 0 ((mem_weightSpace _ _).2 ?_))
    show lie v _ = _
    rw [euler_apply, d_dt, map_zero, add_zero, contraction_dt, d_centred]
    simp
  | hmul a b ha hb => exact hclosed a b ha hb
  | hadd a b ha hb => exact add_mem ha hb

/-- Forms are spanned by weight vectors. -/
theorem iSup_weightSpace (v : Fin (m + 1)) :
    ⨆ n, weightSpace d (contraction v) n = (⊤ : Submodule k (PolynomialForm k m)) := by
  rw [eq_top_iff, ← constants_sup_positiveWeight v]
  refine sup_le ?_ (iSup_le fun n => le_iSup (weightSpace d (contraction v)) (n + 1))
  refine le_iSup_of_le 0 ?_
  rw [Submodule.one_le]
  refine (mem_weightSpace _ _).2 ?_
  show lie v 1 = _
  rw [euler_apply, contraction_one, map_zero, zero_add,
    ← map_one (algebraMap (MvPolynomial (Fin m) k) (PolynomialForm k m)), d_algebraMap,
    gradient_one, map_zero, map_zero, Nat.cast_zero, zero_smul]

/-- The forms of weight zero are the constants. -/
theorem exists_algebraMap_of_weightZero [Algebra ℚ k] (v : Fin (m + 1)) {x : PolynomialForm k m}
    (hx : x ∈ weightSpace d (contraction v) 0) :
    ∃ c : k, x = algebraMap k (PolynomialForm k m) c := by
  classical
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1
    (constants_sup_positiveWeight (k := k) v ▸ Submodule.mem_top (x := x))
  obtain ⟨c, rfl⟩ := Submodule.mem_one.1 ha
  refine ⟨c, ?_⟩
  obtain ⟨f, hf, hfb⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ b).1 hb
  have hb0 : lie v b = 0 := by
    have h := (mem_weightSpace _ _).1 hx
    rw [Nat.cast_zero, zero_smul, map_add, lie_algebraMap_C, zero_add] at h
    exact h
  have hfn : ∀ n, lie v (f n) = ((n + 1 : ℕ) : k) • f n := fun n =>
    (mem_weightSpace _ _).1 (hf n)
  let g : ℕ → PolynomialForm k m
    | 0 => -b
    | l + 1 => f l
  have hg : ∀ l, lie v (g l) = (l : k) • g l
    | 0 => by simp [g, hb0]
    | l + 1 => hfn l
  have hsum : ∑ l ∈ insert 0 (f.support.map ⟨Nat.succ, Nat.succ_injective⟩), g l = 0 := by
    rw [Finset.sum_insert (by simp), Finset.sum_map]
    exact (congrArg (-b + ·) hfb).trans (neg_add_cancel b)
  have h := component_mem (lie v) ⊥ (fun z hz => by simp [(Submodule.mem_bot k).1 hz]) _ g
    (fun l _ => hg l) (by rw [hsum]; exact zero_mem _) 0 (Finset.mem_insert_self _ _)
  have hb' : b = 0 := by simpa [g] using (Submodule.mem_bot k).1 h
  rw [hb', add_zero]

/-- **Poincaré lemma**, relative to a submodule stable under the differential and the
contraction to a vertex. -/
theorem exists_constant_add_boundary [Algebra ℚ k] (v : Fin (m + 1))
    (K : Submodule k (PolynomialForm k m)) (hKd : ∀ x ∈ K, d x ∈ K)
    (hKc : ∀ x ∈ K, contraction v x ∈ K) {x : PolynomialForm k m} (hx : x ∈ K) (hdx : d x = 0) :
    ∃ (c : k) (y : PolynomialForm k m), algebraMap k (PolynomialForm k m) c ∈ K ∧ y ∈ K ∧
      x = algebraMap k _ c + d y := by
  obtain ⟨x₀, y, hx₀, hw, -, hy, e⟩ :=
    exists_weightZero_add_boundary d_d (iSup_weightSpace v) K hKd hKc hx hdx
  obtain ⟨c, rfl⟩ := exists_algebraMap_of_weightZero v hw
  exact ⟨c, y, hx₀, hy, e⟩

end DerivedGeometry.PolynomialForm
