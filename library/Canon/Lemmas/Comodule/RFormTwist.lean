/-
The twist of an r-form and a character implementing the square of the antipode.
-/
import Canon.Lemmas.Comodule.RForm

/-!
# The twist of a cobraided Hopf algebra with a pivot

Let `r` be an r-form on a Hopf algebra `A` and `π` a character with
`∑ S²(a₁) π(a₂) = ∑ π(a₁) a₂`. The kink form `ϑ(a) = ∑ r(a₃, a₁) π(a₂)`
(`FDComod.RForm.kinkForm`) acts on every comodule as a natural map of comodules
(`FDComod.RForm.kinkHom`) with `θ_{X ⊗ Y} = c_{Y,X} ∘ c_{X,Y} ∘ (θ_X ⊗ θ_Y)`
(`FDComod.RForm.act_kinkForm_tensor`). It is the partial trace, weighted by `π`, of the braiding
of a comodule with itself.
-/

open scoped TensorProduct

open CategoryTheory MonoidalCategory

universe u v

namespace FDComod

namespace RForm

variable {k : Type u} {A : Type v} [Field k] [Semiring A] [HopfAlgebra k A] {d e : ℕ}
  (r : RForm k A) (π : A →ₐ[k] k)

/-- The kink form `ϑ(a) = ∑ r(a₃, a₁) π(a₂)`. -/
noncomputable def kinkForm : A →ₗ[k] k :=
  TensorProduct.lift (r.form.compl₂ ((TensorProduct.lid k A).toLinearMap ∘ₗ
    π.toLinearMap.rTensor A ∘ₗ Coalgebra.comul)) ∘ₗ Coalgebra.comul

/-- The kink form on a matrix of coefficients. -/
theorem kinkForm_comatrix {c : Fin d → Fin d → A} (hc : IsComatrix (k := k) c) (i j : Fin d) :
    r.kinkForm π (c i j) = ∑ s, ∑ u, π (c s u) * r.form (c i s) (c u j) := by
  simp only [kinkForm, LinearMap.comp_apply, hc.1, map_sum, TensorProduct.lift.tmul,
    LinearMap.compl₂_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
    map_smul, smul_eq_mul, AlgHom.toLinearMap_apply]

/-- An r-form is invariant under the antipode in both arguments at once: `r(S a, S b) = r(a, b)`,
read on two matrices of coefficients. -/
theorem form_antipode_antipode {c : Fin d → Fin d → A} {c' : Fin e → Fin e → A}
    (hc : IsComatrix (k := k) c) (hc' : IsComatrix (k := k) c') (i j : Fin d) (m l : Fin e) :
    r.form (HopfAlgebra.antipode k (c' m l)) (HopfAlgebra.antipode k (c i j)) =
      r.form (c' m l) (c i j) := by
  let R : Matrix (Fin d × Fin e) (Fin d × Fin e) k := fun a b => r.form (c' a.2 b.2) (c a.1 b.1)
  let N : Matrix (Fin d × Fin e) (Fin d × Fin e) k := fun a b =>
    r.form (c' a.2 b.2) (HopfAlgebra.antipode k (c a.1 b.1))
  let W : Matrix (Fin d × Fin e) (Fin d × Fin e) k := fun a b =>
    r.form (HopfAlgebra.antipode k (c' a.2 b.2)) (HopfAlgebra.antipode k (c a.1 b.1))
  have hRN : R * N = 1 := by
    ext ⟨i, m⟩ ⟨j, l⟩
    have h := congrArg (r.form (c' m l)) (hc.sum_mul_antipode i j)
    simp only [map_sum, r.form_apply_mul hc'] at h
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine h.trans ?_
    by_cases hij : i = j
    · rw [if_pos hij, r.form_apply_one, hc'.2, Matrix.one_apply]
      simp [hij]
    · simp [hij]
  have hNW : N * W = 1 := by
    ext ⟨i, m⟩ ⟨j, l⟩
    have h := congrArg (fun a => r.form a (HopfAlgebra.antipode k (c i j)))
      (hc'.sum_mul_antipode m l)
    simp only [map_sum, LinearMap.sum_apply] at h
    have h2 : ∀ p, r.form (c' m p * HopfAlgebra.antipode k (c' p l))
        (HopfAlgebra.antipode k (c i j)) = ∑ u, r.form (HopfAlgebra.antipode k (c' p l))
          (HopfAlgebra.antipode k (c u j)) * r.form (c' m p) (HopfAlgebra.antipode k (c i u)) :=
      fun p => r.form_mul hc.transpose_antipode _ _ j i
    simp only [h2] at h
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    refine ((Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun u _ =>
      mul_comm _ _).trans h).trans ?_
    by_cases hml : m = l
    · rw [if_pos hml, r.form_one, HopfAlgebra.counit_antipode, hc.2, Matrix.one_apply]
      simp [hml]
    · simp [hml]
  have hW : W = R := by
    calc W = (R * N) * W := by rw [hRN, one_mul]
      _ = R := by rw [mul_assoc, hNW, mul_one]
  exact congrFun (congrFun hW (i, m)) (j, l)

variable (hπ : ∀ a, HopfAlgebra.antipode k (HopfAlgebra.antipode k (hitL a π.toLinearMap)) =
  hitR a π.toLinearMap)

include hπ

/-- Conjugation by the character is the square of the antipode, on a matrix of coefficients. -/
theorem sum_smul_comatrix {c : Fin d → Fin d → A} (hc : IsComatrix (k := k) c) (i j : Fin d) :
    ∑ u, π (c i u) • c u j =
      ∑ u, π (c u j) • HopfAlgebra.antipode k (HopfAlgebra.antipode k (c i u)) := by
  have h := hπ (c i j)
  simp only [hitL_apply, hitR_apply, hc.1, map_sum, LinearMap.lTensor_tmul,
    LinearMap.rTensor_tmul, TensorProduct.rid_tmul, TensorProduct.lid_tmul, map_smul,
    AlgHom.toLinearMap_apply] at h
  exact h.symm

/-- The kink form is central: `∑ ϑ(a₁) a₂ = ∑ a₁ ϑ(a₂)` on a matrix of coefficients. -/
theorem kinkForm_central {c : Fin d → Fin d → A} (hc : IsComatrix (k := k) c) (i l : Fin d) :
    ∑ j, r.kinkForm π (c i j) • c j l = ∑ j, r.kinkForm π (c j l) • c i j := by
  have h3 : ∀ a b : Fin d, ∑ j, r.form (c i b) (c a j) • c j l =
      ∑ t, ∑ p, ∑ s, r.form (c p t) (c s l) •
        (c i p * c a s * HopfAlgebra.antipode k (c t b)) := by
    intro a b
    have h : ∀ t, ∑ p, ∑ s, r.form (c p t) (c s l) • (c i p * c a s) *
        HopfAlgebra.antipode k (c t b) = ∑ p, ∑ s, r.form (c i p) (c a s) • (c s l *
          (c p t * HopfAlgebra.antipode k (c t b))) := by
      intro t
      have h0 := congrArg (· * HopfAlgebra.antipode k (c t b))
        (r.exchange_comatrix hc hc a l i t)
      simp only [Finset.sum_mul, smul_mul_assoc, mul_assoc] at h0
      simpa only [smul_mul_assoc, mul_assoc] using h0
    calc
      _ = ∑ p, ∑ s, r.form (c i p) (c a s) • (c s l *
          ∑ t, c p t * HopfAlgebra.antipode k (c t b)) := by
        simp only [hc.sum_mul_antipode, mul_ite, mul_one, mul_zero, smul_ite, smul_zero]
        symm
        rw [Finset.sum_eq_single b]
        · simp
        · intro p _ hp
          simp [hp]
        · exact fun hb => absurd (Finset.mem_univ b) hb
      _ = ∑ t, ∑ p, ∑ s, r.form (c i p) (c a s) • (c s l *
          (c p t * HopfAlgebra.antipode k (c t b))) := by
        simp only [Finset.mul_sum, Finset.smul_sum]
        rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]
      _ = _ := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← h t]
        simp only [smul_mul_assoc]
  have hS : ∀ a t, ∑ s, HopfAlgebra.antipode k (HopfAlgebra.antipode k (c s a)) *
      HopfAlgebra.antipode k (c t s) = if t = a then 1 else 0 := by
    intro a t
    have h := congrArg (HopfAlgebra.antipode k) (hc.sum_mul_antipode t a)
    simp only [map_sum, HopfAlgebra.antipode_mul_antidistrib] at h
    rw [h]
    split_ifs
    · exact HopfAlgebra.antipode_one
    · exact map_zero _
  calc
    _ = ∑ b, ∑ a, π (c b a) • ∑ j, r.form (c i b) (c a j) • c j l := by
      simp only [r.kinkForm_comatrix π hc, Finset.sum_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ t, ∑ p, ∑ s, r.form (c p t) (c s l) • ∑ b,
        c i p * (∑ a, π (c b a) • c a s) * HopfAlgebra.antipode k (c t b) := by
      simp only [h3, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, smul_mul_assoc,
        mul_smul_comm, smul_smul]
      conv_lhs => rw [Finset.sum_congr rfl fun b _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      conv_lhs => rw [Finset.sum_congr rfl fun b _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      conv_lhs => rw [Finset.sum_congr rfl fun b _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun a _ => ?_
      rw [mul_comm]
    _ = ∑ t, ∑ p, ∑ s, r.form (c p t) (c s l) • (π (c t s) • c i p) := by
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun p _ =>
        Finset.sum_congr rfl fun s _ => congrArg (r.form (c p t) (c s l) • ·) ?_
      simp only [sum_smul_comatrix π hπ hc, Finset.mul_sum, Finset.sum_mul, smul_mul_assoc,
        mul_smul_comm]
      rw [Finset.sum_comm]
      simp only [← Finset.smul_sum, mul_assoc, ← Finset.mul_sum, hS, mul_ite, mul_one, mul_zero,
        smul_ite, smul_zero]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ t)]
    _ = _ := by
      simp only [r.kinkForm_comatrix π hc, Finset.sum_smul, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ =>
        Finset.sum_congr rfl fun s _ => ?_
      rw [mul_comm]

/-- The kink form acts on every comodule by a map of comodules. -/
theorem act_kinkForm_comm (X : FDComod k A) :
    X.coact ∘ₗ act (r.kinkForm π) X = (act (r.kinkForm π) X).rTensor A ∘ₗ X.coact := by
  let b := Module.finBasis k X
  refine b.ext fun j => ?_
  simp only [LinearMap.comp_apply, act_basis _ X b, map_sum, map_smul, coact_basis X b,
    LinearMap.rTensor_tmul, TensorProduct.sum_tmul, Finset.smul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrArg (fun a => b i ⊗ₜ[k] a)
    (kinkForm_central r π hπ (isComatrix_coeff X b) i j)
  simp only [TensorProduct.tmul_sum] at h
  simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul'] at h ⊢
  exact h.symm

/-- The kink at a comodule, as a map of comodules. -/
noncomputable def kinkHom (X : FDComod k A) : X ⟶ X :=
  ofHom (act (r.kinkForm π) X) (r.act_kinkForm_comm π hπ X)

/-- The kink is natural. -/
theorem kinkHom_naturality {X Y : FDComod k A} (f : X ⟶ Y) :
    f ≫ r.kinkHom π hπ Y = r.kinkHom π hπ X ≫ f :=
  hom_ext (act_comm (r.kinkForm π) f).symm

/-- The kink form commutes with the r-form in either argument. -/
theorem sum_kinkForm_mul_apply {c : Fin d → Fin d → A} (hc : IsComatrix (k := k) c) (i l : Fin d)
    (f : A →ₗ[k] k) :
    ∑ j, r.kinkForm π (c i j) * f (c j l) = ∑ j, r.kinkForm π (c j l) * f (c i j) := by
  simpa using congrArg f (kinkForm_central r π hπ hc i l)

/-- The value of the kink form on a product of two matrices of coefficients: two crossings and
two kinks. -/
theorem kinkForm_mul {c : Fin d → Fin d → A} {c' : Fin e → Fin e → A}
    (hc : IsComatrix (k := k) c) (hc' : IsComatrix (k := k) c') (i j : Fin d) (m l : Fin e) :
    r.kinkForm π (c i j * c' m l) = ∑ x, ∑ y, r.kinkForm π (c x j) * r.kinkForm π (c' y l) *
      ∑ z, ∑ v, r.form (c' z y) (c v x) * r.form (c i v) (c' m z) := by
  have hΔ : ∀ a b a' b', Coalgebra.comul (R := k) (c a b * c' a' b') =
      ∑ s, ∑ p, (c a s * c' a' p) ⊗ₜ[k] (c s b * c' p b') := by
    intro a b a' b'
    rw [Bialgebra.comul_mul, hc.1, hc'.1, Finset.sum_mul_sum]
    simp only [Algebra.TensorProduct.tmul_mul_tmul]
  have hform : ∀ a b a' b' s t s' t', r.form (c a b * c' a' b') (c s t * c' s' t') =
      ∑ v, ∑ z, (∑ x, r.form (c' a' z) (c s x) * r.form (c a v) (c x t)) *
        ∑ y, r.form (c' z b') (c' s' y) * r.form (c v b) (c' y t') := by
    intro a b a' b' s t s' t'
    rw [form_eq, r.apply_mul, hΔ]
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun z _ => ?_
    rw [← r.form_mul hc, ← r.form_mul hc']
    rfl
  have h0 : r.kinkForm π (c i j * c' m l) = ∑ v, ∑ z, ∑ y, ∑ s, ∑ u, ∑ x,
      (π (c s u) * r.form (c' m z) (c u x) * r.form (c i v) (c x j) * r.form (c v s) (c' y l)) *
        r.kinkForm π (c' z y) := by
    simp only [kinkForm, LinearMap.comp_apply, hΔ, map_sum, TensorProduct.lift.tmul,
      LinearMap.compl₂_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
      TensorProduct.lid_tmul, map_smul, smul_eq_mul, AlgHom.toLinearMap_apply, map_mul, hform,
      hc'.1, Finset.mul_sum, Finset.sum_mul]
    calc
      _ = ∑ s, ∑ p, ∑ u, ∑ w, ∑ v, ∑ z, ∑ y, ∑ x,
          π (c s u) * π (c' p w) * (r.form (c' m z) (c u x) * r.form (c i v) (c x j) *
            (r.form (c' z p) (c' w y) * r.form (c v s) (c' y l))) := rfl
      _ = ∑ t : Fin d × Fin e × Fin d × Fin e × Fin d × Fin e × Fin e × Fin d,
          π (c t.1 t.2.2.1) * π (c' t.2.1 t.2.2.2.1) *
            (r.form (c' m t.2.2.2.2.2.1) (c t.2.2.1 t.2.2.2.2.2.2.2) *
              r.form (c i t.2.2.2.2.1) (c t.2.2.2.2.2.2.2 j) *
            (r.form (c' t.2.2.2.2.2.1 t.2.1) (c' t.2.2.2.1 t.2.2.2.2.2.2.1) *
              r.form (c t.2.2.2.2.1 t.1) (c' t.2.2.2.2.2.2.1 l))) := by
        simp only [Fintype.sum_prod_type]
      _ = ∑ t : Fin d × Fin e × Fin e × Fin d × Fin d × Fin d × Fin e × Fin e,
          π (c t.2.2.2.1 t.2.2.2.2.1) * r.form (c' m t.2.1) (c t.2.2.2.2.1 t.2.2.2.2.2.1) *
            r.form (c i t.1) (c t.2.2.2.2.2.1 j) * r.form (c t.1 t.2.2.2.1) (c' t.2.2.1 l) *
            (π (c' t.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2) *
              r.form (c' t.2.1 t.2.2.2.2.2.2.1) (c' t.2.2.2.2.2.2.2 t.2.2.1)) := by
        refine Fintype.sum_equiv
          ⟨fun ⟨s, p, u, w, v, z, y, x⟩ => (v, z, y, s, u, x, p, w),
            fun ⟨v, z, y, s, u, x, p, w⟩ => (s, p, u, w, v, z, y, x),
            fun _ => rfl, fun _ => rfl⟩ _ _ fun t => ?_
        obtain ⟨s, p, u, w, v, z, y, x⟩ := t
        simp only [Equiv.coe_fn_mk]
        ring
      _ = _ := by simp only [Fintype.sum_prod_type]
  calc
    _ = ∑ s, ∑ u, ∑ x, ∑ v, ∑ z, π (c s u) * r.form (c' m z) (c u x) * r.form (c i v) (c x j) *
        ∑ y, r.kinkForm π (c' z y) * r.form (c v s) (c' y l) := by
      rw [h0]
      simp only [Finset.mul_sum]
      calc
        _ = ∑ t : Fin d × Fin e × Fin e × Fin d × Fin d × Fin d,
            (π (c t.2.2.2.1 t.2.2.2.2.1) * r.form (c' m t.2.1) (c t.2.2.2.2.1 t.2.2.2.2.2) *
              r.form (c i t.1) (c t.2.2.2.2.2 j) * r.form (c t.1 t.2.2.2.1) (c' t.2.2.1 l)) *
              r.kinkForm π (c' t.2.1 t.2.2.1) := by simp only [Fintype.sum_prod_type]
        _ = ∑ t : Fin d × Fin d × Fin d × Fin d × Fin e × Fin e,
            π (c t.1 t.2.1) * r.form (c' m t.2.2.2.2.1) (c t.2.1 t.2.2.1) *
              r.form (c i t.2.2.2.1) (c t.2.2.1 j) *
              (r.kinkForm π (c' t.2.2.2.2.1 t.2.2.2.2.2) *
                r.form (c t.2.2.2.1 t.1) (c' t.2.2.2.2.2 l)) := by
          refine Fintype.sum_equiv
            ⟨fun ⟨v, z, y, s, u, x⟩ => (s, u, x, v, z, y),
              fun ⟨s, u, x, v, z, y⟩ => (v, z, y, s, u, x), fun _ => rfl, fun _ => rfl⟩ _ _
            fun t => ?_
          obtain ⟨v, z, y, s, u, x⟩ := t
          simp only [Equiv.coe_fn_mk]
          ring
        _ = _ := by simp only [Fintype.sum_prod_type]
    _ = ∑ y, r.kinkForm π (c' y l) * ∑ s, ∑ u, π (c s u) * ∑ x, ∑ z, ∑ v,
        r.form (c' m z) (c u x) * (r.form (c i v) (c x j) * r.form (c v s) (c' z y)) := by
      simp only [sum_kinkForm_mul_apply r π hπ hc', Finset.mul_sum]
      calc
        _ = ∑ t : Fin d × Fin d × Fin d × Fin d × Fin e × Fin e,
            π (c t.1 t.2.1) * r.form (c' m t.2.2.2.2.1) (c t.2.1 t.2.2.1) *
              r.form (c i t.2.2.2.1) (c t.2.2.1 j) *
              (r.kinkForm π (c' t.2.2.2.2.2 l) *
                r.form (c t.2.2.2.1 t.1) (c' t.2.2.2.2.1 t.2.2.2.2.2)) := by
          simp only [Fintype.sum_prod_type]
        _ = ∑ t : Fin e × Fin d × Fin d × Fin d × Fin e × Fin d,
            r.kinkForm π (c' t.1 l) * (π (c t.2.1 t.2.2.1) *
              (r.form (c' m t.2.2.2.2.1) (c t.2.2.1 t.2.2.2.1) *
                (r.form (c i t.2.2.2.2.2) (c t.2.2.2.1 j) *
                  r.form (c t.2.2.2.2.2 t.2.1) (c' t.2.2.2.2.1 t.1)))) := by
          refine Fintype.sum_equiv
            ⟨fun ⟨s, u, x, v, z, y⟩ => (y, s, u, x, z, v),
              fun ⟨y, s, u, x, z, v⟩ => (s, u, x, v, z, y), fun _ => rfl, fun _ => rfl⟩ _ _
            fun t => ?_
          obtain ⟨s, u, x, v, z, y⟩ := t
          simp only [Equiv.coe_fn_mk]
          ring
        _ = _ := by simp only [Fintype.sum_prod_type]
    _ = ∑ y, r.kinkForm π (c' y l) * ∑ v, ∑ z,
        r.form (c i v) (c' m z) * ∑ x, r.kinkForm π (c v x) * r.form (c' z y) (c x j) := by
      refine Finset.sum_congr rfl fun y _ => congrArg (r.kinkForm π (c' y l) * ·) ?_
      simp only [r.yangBaxter hc hc' hc, r.kinkForm_comatrix π hc, Finset.mul_sum,
        Finset.sum_mul]
      calc
        _ = ∑ t : Fin d × Fin d × Fin d × Fin e × Fin d,
            π (c t.1 t.2.1) * (r.form (c i t.2.2.2.2) (c' m t.2.2.2.1) *
              (r.form (c t.2.2.2.2 t.1) (c t.2.1 t.2.2.1) *
                r.form (c' t.2.2.2.1 y) (c t.2.2.1 j))) := by
          simp only [Fintype.sum_prod_type]
        _ = ∑ t : Fin d × Fin e × Fin d × Fin d × Fin d,
            r.form (c i t.1) (c' m t.2.1) * (π (c t.2.2.2.1 t.2.2.2.2) *
              r.form (c t.1 t.2.2.2.1) (c t.2.2.2.2 t.2.2.1) *
                r.form (c' t.2.1 y) (c t.2.2.1 j)) := by
          refine Fintype.sum_equiv
            ⟨fun ⟨s, u, x, z, v⟩ => (v, z, x, s, u), fun ⟨v, z, x, s, u⟩ => (s, u, x, z, v),
              fun _ => rfl, fun _ => rfl⟩ _ _ fun t => ?_
          obtain ⟨s, u, x, z, v⟩ := t
          simp only [Equiv.coe_fn_mk]
          ring
        _ = _ := by simp only [Fintype.sum_prod_type]
    _ = _ := by
      simp only [sum_kinkForm_mul_apply r π hπ hc, Finset.mul_sum]
      calc
        _ = ∑ t : Fin e × Fin d × Fin e × Fin d, r.kinkForm π (c' t.1 l) *
            (r.form (c i t.2.1) (c' m t.2.2.1) * (r.kinkForm π (c t.2.2.2 j) *
              r.form (c' t.2.2.1 t.1) (c t.2.1 t.2.2.2))) := by simp only [Fintype.sum_prod_type]
        _ = ∑ t : Fin d × Fin e × Fin e × Fin d, r.kinkForm π (c t.1 j) *
            r.kinkForm π (c' t.2.1 l) * (r.form (c' t.2.2.1 t.2.1) (c t.2.2.2 t.1) *
              r.form (c i t.2.2.2) (c' m t.2.2.1)) := by
          refine Fintype.sum_equiv
            ⟨fun ⟨y, v, z, x⟩ => (x, y, z, v), fun ⟨x, y, z, v⟩ => (y, v, z, x),
              fun _ => rfl, fun _ => rfl⟩ _ _ fun t => ?_
          obtain ⟨y, v, z, x⟩ := t
          simp only [Equiv.coe_fn_mk]
          ring
        _ = _ := by simp only [Fintype.sum_prod_type]

/-- **Balancing.** The kink of a tensor product is the double braiding after the kinks. -/
theorem act_kinkForm_tensor (X Y : FDComod k A) :
    act (r.kinkForm π) (X ⊗ Y) = r.braidMap Y X ∘ₗ r.braidMap X Y ∘ₗ
      TensorProduct.map (act (r.kinkForm π) X) (act (r.kinkForm π) Y) := by
  let b := Module.finBasis k X
  let b' := Module.finBasis k Y
  refine ext_basis_tmul b b' fun j l => ?_
  erw [act_tensor_basis _ X Y b b' j l]
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, act_basis _ X b, act_basis _ Y b',
    TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.tmul_smul,
    ← TensorProduct.smul_tmul', smul_smul, map_sum, map_smul, r.braidMap_basis X Y b b',
    r.braidMap_basis Y X b' b, Finset.smul_sum,
    r.kinkForm_mul π hπ (isComatrix_coeff X b) (isComatrix_coeff Y b'), Finset.mul_sum,
    Finset.sum_smul]
  calc
    _ = ∑ t : Fin _ × Fin _ × Fin _ × Fin _ × Fin _ × Fin _,
        (r.kinkForm π (coeff X b t.2.2.1 j) * r.kinkForm π (coeff Y b' t.2.2.2.1 l) *
          (r.form (coeff Y b' t.2.2.2.2.1 t.2.2.2.1) (coeff X b t.2.2.2.2.2 t.2.2.1) *
            r.form (coeff X b t.1 t.2.2.2.2.2) (coeff Y b' t.2.1 t.2.2.2.2.1))) •
          (b t.1 ⊗ₜ[k] b' t.2.1) := by simp only [Fintype.sum_prod_type]
    _ = ∑ t : Fin _ × Fin _ × Fin _ × Fin _ × Fin _ × Fin _,
        (r.kinkForm π (coeff Y b' t.1 l) * r.kinkForm π (coeff X b t.2.1 j) *
          (r.form (coeff Y b' t.2.2.1 t.1) (coeff X b t.2.2.2.1 t.2.1) *
            r.form (coeff X b t.2.2.2.2.1 t.2.2.2.1) (coeff Y b' t.2.2.2.2.2 t.2.2.1))) •
          (b t.2.2.2.2.1 ⊗ₜ[k] b' t.2.2.2.2.2) := by
      refine Fintype.sum_equiv
        ⟨fun ⟨i, m, x, y, z, v⟩ => (y, x, z, v, i, m),
          fun ⟨y, x, z, v, i, m⟩ => (i, m, x, y, z, v), fun _ => rfl, fun _ => rfl⟩ _ _
        fun t => ?_
      obtain ⟨i, m, x, y, z, v⟩ := t
      simp only [Equiv.coe_fn_mk]
      congr 1
      ring
    _ = _ := by simp only [Fintype.sum_prod_type, mul_assoc]

end RForm

end FDComod
