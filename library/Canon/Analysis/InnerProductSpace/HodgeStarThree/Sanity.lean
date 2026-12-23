import Canon.Analysis.InnerProductSpace.HodgeStarThree
import Mathlib.Analysis.InnerProductSpace.ExteriorPower
import Mathlib.LinearAlgebra.ExteriorPower.Pairing
import Mathlib.LinearAlgebra.BilinearForm.Properties

open Module Set.powersetCard

namespace HodgeStarThreeTest

section General

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 3)]

instance finiteDimensional : FiniteDimensional ℝ V := FiniteDimensional.of_fact_finrank_eq_succ 2

/-- The `o`-positive orthonormal basis chosen by the body of the definition. -/
noncomputable def posBasis (o : Orientation ℝ V (Fin 3)) : OrthonormalBasis (Fin 3) ℝ V :=
  ((stdOrthonormalBasis ℝ V).reindex (finCongr (Fact.out : finrank ℝ V = 3))).adjustToOrientation o

theorem posBasis_orientation (o : Orientation ℝ V (Fin 3)) :
    (posBasis o).toBasis.orientation = o :=
  OrthonormalBasis.orientation_adjustToOrientation _ _

omit [Fact (finrank ℝ V = 3)] in
theorem innerₗ_nondegenerate : LinearMap.BilinForm.Nondegenerate (innerₗ V) :=
  ⟨fun x hx => inner_self_eq_zero.1 (hx x), fun y hy => inner_self_eq_zero.1 (hy y)⟩

/-- The metric dual map `V^* ≃ V`, `α ↦ v_α` with `g(v_α, ·) = α`. -/
noncomputable def metricDual : Module.Dual ℝ V ≃ₗ[ℝ] V :=
  (LinearMap.BilinForm.toDual (innerₗ V) innerₗ_nondegenerate).symm

/-- The scalar product on `Λ^kV^*` induced by `g` (pdf p. 14). -/
noncomputable def formInner (k : ℕ) (α β : ⋀[ℝ]^k (Module.Dual ℝ V)) : ℝ :=
  inner ℝ (exteriorPower.map k metricDual.toLinearMap α)
    (exteriorPower.map k metricDual.toLinearMap β)

/-- `dv_g = e¹ ∧ e² ∧ e³` for the dual basis of the chosen `o`-positive orthonormal basis. -/
noncomputable def volCovector (o : Orientation ℝ V (Fin 3)) : ⋀[ℝ]^3 (Module.Dual ℝ V) :=
  exteriorPower.ιMulti ℝ 3 (fun i => (posBasis o).toBasis.dualBasis i)

/-- The wedge `Λ^kV^* × Λ^{3−k}V^* → Λ^•V^*`. -/
def wedge (k : Fin 4) (α : ⋀[ℝ]^(k : ℕ) (Module.Dual ℝ V))
    (β : ⋀[ℝ]^(3 - (k : ℕ)) (Module.Dual ℝ V)) : ExteriorAlgebra ℝ (Module.Dual ℝ V) :=
  (α : ExteriorAlgebra ℝ _) * (β : ExteriorAlgebra ℝ _)

theorem hk (k : Fin 4) : 3 - (k : ℕ) + k = Fintype.card (Fin 3) := by
  have := k.isLt
  rw [Fintype.card_fin]
  omega

/-- The body of the definition on an arbitrary orthonormal basis `b` (used for U2). -/
noncomputable def starOf (b : OrthonormalBasis (Fin 3) ℝ V) (k : Fin 4) :
    ⋀[ℝ]^(k : ℕ) (Module.Dual ℝ V) →ₗ[ℝ] ⋀[ℝ]^(3 - (k : ℕ)) (Module.Dual ℝ V) :=
  (b.toBasis.dualBasis.exteriorPower (k : ℕ)).constr ℝ fun I =>
    (((permOfDisjoint (s := I) (t := compl (hk k) I) disjoint_compl_right).sign : ℤ) : ℝ) •
      b.toBasis.dualBasis.exteriorPower (3 - (k : ℕ)) (compl (hk k) I)

theorem hodgeStarThree_eq_starOf (o : Orientation ℝ V (Fin 3)) (k : Fin 4) :
    o.hodgeStarThree k = starOf (posBasis o) k :=
  rfl

theorem volCovector_eq (o : Orientation ℝ V (Fin 3)) :
    (volCovector o : ExteriorAlgebra ℝ (Module.Dual ℝ V)) =
      ExteriorAlgebra.ιMulti ℝ 3 (posBasis o).toBasis.dualBasis :=
  rfl

section Basis

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

theorem family_top (v : Fin 3 → M) {m : ℕ} (h : m = 3) (S : Set.powersetCard (Fin 3) m) :
    ExteriorAlgebra.ιMulti_family ℝ m v S = ExteriorAlgebra.ιMulti ℝ 3 v := by
  subst h
  have hS : ∀ x, id x ∈ S.val := by
    intro x
    rw [Finset.eq_univ_of_card S.val (by rw [card_eq S, Fintype.card_fin])]
    exact Finset.mem_univ x
  rw [ExteriorAlgebra.ιMulti_family, ofFinEmbEquiv_symm_apply,
    ← Finset.orderEmbOfFin_unique (card_eq S) hS strictMono_id]
  rfl

theorem basis_coe_top (e : Module.Basis (Fin 3) ℝ M) {m : ℕ} (h : m = 3)
    (S : Set.powersetCard (Fin 3) m) :
    ((e.exteriorPower m S : ⋀[ℝ]^m M) : ExteriorAlgebra ℝ M) = ExteriorAlgebra.ιMulti ℝ 3 e := by
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family_apply_coe, family_top _ h]

theorem basis_coe_congr (e : Module.Basis (Fin 3) ℝ M) {m m' : ℕ} (h : m = m')
    (S : Set.powersetCard (Fin 3) m) (S' : Set.powersetCard (Fin 3) m') (hS : S.val = S'.val) :
    ((e.exteriorPower m S : ⋀[ℝ]^m M) : ExteriorAlgebra ℝ M) =
      ((e.exteriorPower m' S' : ⋀[ℝ]^m' M) : ExteriorAlgebra ℝ M) := by
  subst h
  rw [Subtype.ext hS]

theorem basis_eq_ιMulti (e : Module.Basis (Fin 3) ℝ M) {n : ℕ} (S : Set.powersetCard (Fin 3) n)
    (f : Fin n → Fin 3) (hf : StrictMono f) (hS : ∀ x, f x ∈ S.val) (w : Fin n → M)
    (hw : ∀ x, w x = e (f x)) : e.exteriorPower n S = exteriorPower.ιMulti ℝ n w := by
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, ofFinEmbEquiv_symm_apply,
    ← Finset.orderEmbOfFin_unique (card_eq S) hS hf]
  congr 1
  funext x
  exact (hw x).symm

theorem ι_mul_ι_mul_ι (a c d : M) :
    ExteriorAlgebra.ι ℝ a * (ExteriorAlgebra.ι ℝ c * ExteriorAlgebra.ι ℝ d) =
      ExteriorAlgebra.ι ℝ c * ExteriorAlgebra.ι ℝ d * ExteriorAlgebra.ι ℝ a := by
  have hc : ExteriorAlgebra.ι ℝ a * ExteriorAlgebra.ι ℝ c =
      -(ExteriorAlgebra.ι ℝ c * ExteriorAlgebra.ι ℝ a) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap a c)
  have hd : ExteriorAlgebra.ι ℝ a * ExteriorAlgebra.ι ℝ d =
      -(ExteriorAlgebra.ι ℝ d * ExteriorAlgebra.ι ℝ a) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap a d)
  rw [← mul_assoc, hc, neg_mul, mul_assoc (ExteriorAlgebra.ι ℝ c), hd, mul_neg, neg_neg,
    mul_assoc]

theorem ιMulti_comm {m n : ℕ} (h : m + n = 3) (x : Fin m → M) (y : Fin n → M) :
    ExteriorAlgebra.ιMulti ℝ m x * ExteriorAlgebra.ιMulti ℝ n y =
      ExteriorAlgebra.ιMulti ℝ n y * ExteriorAlgebra.ιMulti ℝ m x := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      (m = 0 ∧ n = 3) ∨ (m = 1 ∧ n = 2) ∨ (m = 2 ∧ n = 1) ∨ (m = 3 ∧ n = 0) := by omega
  · rw [ExteriorAlgebra.ιMulti_zero_apply, one_mul, mul_one]
  · simp only [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]
    exact ι_mul_ι_mul_ι _ _ _
  · simp only [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]
    exact (ι_mul_ι_mul_ι _ _ _).symm
  · rw [ExteriorAlgebra.ιMulti_zero_apply, one_mul, mul_one]

theorem basis_comm (e : Module.Basis (Fin 3) ℝ M) {m n : ℕ} (h : m + n = 3)
    (S : Set.powersetCard (Fin 3) m) (T : Set.powersetCard (Fin 3) n) :
    ((e.exteriorPower m S : ⋀[ℝ]^m M) : ExteriorAlgebra ℝ M) *
        ((e.exteriorPower n T : ⋀[ℝ]^n M) : ExteriorAlgebra ℝ M) =
      ((e.exteriorPower n T : ⋀[ℝ]^n M) : ExteriorAlgebra ℝ M) *
        ((e.exteriorPower m S : ⋀[ℝ]^m M) : ExteriorAlgebra ℝ M) := by
  rw [exteriorPower.basis_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family_apply_coe,
    exteriorPower.ιMulti_family_apply_coe]
  exact ιMulti_comm h _ _

end Basis

theorem sign_mul_self (u : ℤˣ) : ((u : ℤ) : ℝ) * ((u : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

variable (b : OrthonormalBasis (Fin 3) ℝ V)

omit [Fact (finrank ℝ V = 3)] in
theorem starOf_basis (k : Fin 4) (I : Set.powersetCard (Fin 3) k) :
    starOf b k (b.toBasis.dualBasis.exteriorPower (k : ℕ) I) =
      (((permOfDisjoint (s := I) (t := compl (hk k) I) disjoint_compl_right).sign : ℤ) : ℝ) •
        b.toBasis.dualBasis.exteriorPower (3 - (k : ℕ)) (compl (hk k) I) := by
  rw [starOf, Module.Basis.constr_basis]

omit [Fact (finrank ℝ V = 3)] in
theorem sign_smul_vol (k : Fin 4) (I : Set.powersetCard (Fin 3) k) :
    (((permOfDisjoint (s := I) (t := compl (hk k) I) disjoint_compl_right).sign : ℤ) : ℝ) •
        ExteriorAlgebra.ιMulti ℝ 3 b.toBasis.dualBasis =
      ((b.toBasis.dualBasis.exteriorPower (k : ℕ) I : ⋀[ℝ]^(k : ℕ) (Module.Dual ℝ V)) :
          ExteriorAlgebra ℝ (Module.Dual ℝ V)) *
        ((b.toBasis.dualBasis.exteriorPower (3 - (k : ℕ)) (compl (hk k) I) :
          ⋀[ℝ]^(3 - (k : ℕ)) (Module.Dual ℝ V)) : ExteriorAlgebra ℝ (Module.Dual ℝ V)) := by
  have hm : (k : ℕ) + (3 - (k : ℕ)) = 3 := by have := k.isLt; omega
  rw [exteriorPower.basis_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family_apply_coe,
    exteriorPower.ιMulti_family_apply_coe,
    ExteriorAlgebra.ιMulti_family_mul_of_disjoint ℝ _ I (compl (hk k) I) disjoint_compl_right,
    family_top _ hm, Units.smul_def, Int.cast_smul_eq_zsmul]

omit [Fact (finrank ℝ V = 3)] in
theorem vol_ne_zero : ExteriorAlgebra.ιMulti ℝ 3 (⇑b.toBasis.dualBasis) ≠ 0 := by
  have h := (b.toBasis.dualBasis.exteriorPower 3).ne_zero
    ⟨Finset.univ, Set.powersetCard.mem_iff.2 (by simp)⟩
  rwa [Ne, ← Submodule.coe_eq_zero, basis_coe_top _ rfl] at h

omit [Fact (finrank ℝ V = 3)] in
theorem basis_mul_starOf_basis (k : Fin 4) (I J : Set.powersetCard (Fin 3) k) :
    ((b.toBasis.dualBasis.exteriorPower (k : ℕ) I : ⋀[ℝ]^(k : ℕ) (Module.Dual ℝ V)) :
        ExteriorAlgebra ℝ (Module.Dual ℝ V)) *
        (starOf b k (b.toBasis.dualBasis.exteriorPower (k : ℕ) J) :
          ExteriorAlgebra ℝ (Module.Dual ℝ V)) =
      (if I = J then (1 : ℝ) else 0) • ExteriorAlgebra.ιMulti ℝ 3 b.toBasis.dualBasis := by
  rw [starOf_basis, Submodule.coe_smul, mul_smul_comm]
  by_cases h : I = J
  · subst h
    rw [← sign_smul_vol, smul_smul, sign_mul_self, if_pos rfl]
  · rw [if_neg h, zero_smul, exteriorPower.basis_apply, exteriorPower.basis_apply,
      exteriorPower.ιMulti_family_apply_coe, exteriorPower.ιMulti_family_apply_coe,
      ExteriorAlgebra.ιMulti_family_mul_of_not_disjoint, smul_zero]
    obtain ⟨a, haI, haJ⟩ := (exists_mem_notMem_iff_ne I J).1 h
    exact Finset.not_disjoint_iff.2 ⟨a, haI, Finset.mem_compl.2 haJ⟩

theorem metricDual_dualBasis (i : Fin 3) : metricDual (b.toBasis.dualBasis i) = b i := by
  rw [metricDual, LinearEquiv.symm_apply_eq]
  ext v
  rw [LinearMap.BilinForm.toDual_def, innerₗ_apply_apply, Module.Basis.dualBasis_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]

theorem map_basis (n : ℕ) (I : Set.powersetCard (Fin 3) n) :
    exteriorPower.map n metricDual.toLinearMap (b.toBasis.dualBasis.exteriorPower n I) =
      b.toBasis.exteriorPower n I := by
  rw [exteriorPower.basis_apply, exteriorPower.basis_apply,
    exteriorPower.map_apply_ιMulti_family]
  congr 1
  funext i
  exact metricDual_dualBasis b i

/-- C4 for an arbitrary orthonormal basis. -/
theorem formInner_basis (n : ℕ) (I J : Set.powersetCard (Fin 3) n) :
    formInner n (b.toBasis.dualBasis.exteriorPower n I) (b.toBasis.dualBasis.exteriorPower n J) =
      if I = J then 1 else 0 := by
  have ho := (b.exteriorPower n).orthonormal
  rw [← OrthonormalBasis.coe_toBasis, OrthonormalBasis.toBasis_exteriorPower,
    orthonormal_iff_ite] at ho
  rw [formInner, map_basis, map_basis]
  exact ho I J

theorem formInner_smul (n : ℕ) (c d : ℝ) (x y : ⋀[ℝ]^n (Module.Dual ℝ V)) :
    formInner n (c • x) (d • y) = c * d * formInner n x y := by
  simp only [formInner, map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

/-- R4 for an arbitrary orthonormal basis. -/
theorem starOf_wedge (k : Fin 4) (α β : ⋀[ℝ]^(k : ℕ) (Module.Dual ℝ V)) :
    wedge k α (starOf b k β) =
      formInner k α β • ExteriorAlgebra.ιMulti ℝ 3 b.toBasis.dualBasis := by
  have key := LinearMap.ext_basis (b.toBasis.dualBasis.exteriorPower (k : ℕ))
    (b.toBasis.dualBasis.exteriorPower (k : ℕ))
    (B := (LinearMap.mul ℝ (ExteriorAlgebra ℝ (Module.Dual ℝ V))).compl₁₂
      (⋀[ℝ]^(k : ℕ) (Module.Dual ℝ V)).subtype
      ((⋀[ℝ]^(3 - (k : ℕ)) (Module.Dual ℝ V)).subtype ∘ₗ starOf b k))
    (B' := ((innerₗ (⋀[ℝ]^(k : ℕ) V)).compl₁₂ (exteriorPower.map (k : ℕ) metricDual.toLinearMap)
      (exteriorPower.map (k : ℕ) metricDual.toLinearMap)).compr₂
        (LinearMap.toSpanSingleton ℝ _ (ExteriorAlgebra.ιMulti ℝ 3 b.toBasis.dualBasis)))
    (fun I J => by
      simp only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, LinearMap.mul_apply',
        LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.toSpanSingleton_apply,
        innerₗ_apply_apply]
      rw [basis_mul_starOf_basis]
      congr 1
      exact (formInner_basis b k I J).symm)
  exact LinearMap.congr_fun₂ key α β

/-- R3 for an arbitrary orthonormal basis. -/
theorem starOf_isometry (k : Fin 4) (α β : ⋀[ℝ]^(k : ℕ) (Module.Dual ℝ V)) :
    formInner (3 - (k : ℕ)) (starOf b k α) (starOf b k β) = formInner k α β := by
  have key := LinearMap.ext_basis (b.toBasis.dualBasis.exteriorPower (k : ℕ))
    (b.toBasis.dualBasis.exteriorPower (k : ℕ))
    (B := (innerₗ (⋀[ℝ]^(3 - (k : ℕ)) V)).compl₁₂
      (exteriorPower.map (3 - (k : ℕ)) metricDual.toLinearMap ∘ₗ starOf b k)
      (exteriorPower.map (3 - (k : ℕ)) metricDual.toLinearMap ∘ₗ starOf b k))
    (B' := (innerₗ (⋀[ℝ]^(k : ℕ) V)).compl₁₂ (exteriorPower.map (k : ℕ) metricDual.toLinearMap)
      (exteriorPower.map (k : ℕ) metricDual.toLinearMap))
    (fun I J => by
      change formInner (3 - (k : ℕ)) (starOf b k (b.toBasis.dualBasis.exteriorPower (k : ℕ) I))
          (starOf b k (b.toBasis.dualBasis.exteriorPower (k : ℕ) J)) =
        formInner k (b.toBasis.dualBasis.exteriorPower (k : ℕ) I)
          (b.toBasis.dualBasis.exteriorPower (k : ℕ) J)
      rw [starOf_basis, starOf_basis, formInner_smul, formInner_basis, formInner_basis]
      by_cases h : I = J
      · subst h
        rw [if_pos rfl, if_pos rfl, mul_one, sign_mul_self]
      · rw [if_neg ((compl (hk k)).injective.ne h), if_neg h, mul_zero])
  exact LinearMap.congr_fun₂ key α β

theorem eq_zero_of_wedge_starOf_self (k : Fin 4) (β : ⋀[ℝ]^(k : ℕ) (Module.Dual ℝ V))
    (h : wedge k β (starOf b k β) = 0) : β = 0 := by
  rw [starOf_wedge, smul_eq_zero] at h
  rcases h with h | h
  · exact exteriorPower.map_injective_field (n := (k : ℕ)) (f := metricDual.toLinearMap)
      metricDual.injective (by rw [map_zero]; exact inner_self_eq_zero.1 h)
  · exact absurd h (vol_ne_zero b)

theorem finrank_eq (k : Fin 4) :
    finrank ℝ (⋀[ℝ]^(k : ℕ) (Module.Dual ℝ V)) =
      finrank ℝ (⋀[ℝ]^(3 - (k : ℕ)) (Module.Dual ℝ V)) := by
  rw [exteriorPower.finrank_eq, exteriorPower.finrank_eq, Subspace.dual_finrank_eq,
    (Fact.out : finrank ℝ V = 3)]
  exact (Nat.choose_symm (by have := k.isLt; omega)).symm

theorem starOf_surjective (k : Fin 4) : Function.Surjective (starOf b k) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (finrank_eq k)).1
    ((injective_iff_map_eq_zero _).2 fun β hβ =>
      eq_zero_of_wedge_starOf_self b k β (by simp [wedge, hβ]))

/-- U2 for an arbitrary orthonormal basis. -/
theorem eq_starOf_of_wedge (k : Fin 4)
    (T : ⋀[ℝ]^(k : ℕ) (Module.Dual ℝ V) →ₗ[ℝ] ⋀[ℝ]^(3 - (k : ℕ)) (Module.Dual ℝ V))
    (hT : ∀ α β, wedge k α (T β) =
      formInner k α β • ExteriorAlgebra.ιMulti ℝ 3 b.toBasis.dualBasis) :
    T = starOf b k := by
  apply LinearMap.ext
  intro β
  obtain ⟨γ, hγ⟩ := starOf_surjective b k (T β - starOf b k β)
  have h0 : γ = 0 := by
    apply eq_zero_of_wedge_starOf_self b k γ
    have h1 := hT γ β
    have h2 := starOf_wedge b k γ β
    simp only [wedge] at h1 h2 ⊢
    rw [hγ, Submodule.coe_sub, mul_sub, h1, h2, sub_self]
  rw [← sub_eq_zero, ← hγ, h0, map_zero]

omit [Fact (finrank ℝ V = 3)] in
theorem vol_eq_det_smul (b' : OrthonormalBasis (Fin 3) ℝ V) :
    ExteriorAlgebra.ιMulti ℝ 3 (⇑b'.toBasis.dualBasis) =
      b.toBasis.det b' • ExteriorAlgebra.ιMulti ℝ 3 (⇑b.toBasis.dualBasis) := by
  have hdet : b.toBasis.det b' = b.toBasis.dualBasis.det b'.toBasis.dualBasis := by
    rw [Module.Basis.det_apply, Module.Basis.det_apply]
    congr 1
    ext i j
    simp only [Module.Basis.toMatrix_apply, Module.Basis.dualBasis_repr,
      Module.Basis.dualBasis_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis]
    exact real_inner_comm _ _
  have key : (exteriorPower.ιMulti ℝ 3 :
      Module.Dual ℝ V [⋀^Fin 3]→ₗ[ℝ] ⋀[ℝ]^3 (Module.Dual ℝ V)) =
      b.toBasis.dualBasis.det.smulRight (exteriorPower.ιMulti ℝ 3 ⇑b.toBasis.dualBasis) := by
    refine Module.Basis.ext_alternating b.toBasis.dualBasis fun v hv => ?_
    let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective v (Finite.injective_iff_bijective.1 hv)
    rw [show (fun i => b.toBasis.dualBasis (v i)) = ⇑b.toBasis.dualBasis ∘ σ from rfl,
      AlternatingMap.map_perm, AlternatingMap.map_perm, AlternatingMap.smulRight_apply,
      Module.Basis.det_self, one_smul]
  have := congrArg
    (fun x : ⋀[ℝ]^3 (Module.Dual ℝ V) => (x : ExteriorAlgebra ℝ (Module.Dual ℝ V)))
    (DFunLike.congr_fun key ⇑b'.toBasis.dualBasis)
  simpa [hdet] using this

theorem det_eq_one_of_orientation (b' : OrthonormalBasis (Fin 3) ℝ V)
    (h : b.toBasis.orientation = b'.toBasis.orientation) : b.toBasis.det b' = 1 := by
  have h1 := (b.toBasis.orientation).volumeForm_robust b rfl
  have h2 := (b.toBasis.orientation).volumeForm_robust b' h.symm
  rw [← h1, h2]
  exact b'.toBasis.det_self

theorem det_eq_neg_one_of_orientation (b' : OrthonormalBasis (Fin 3) ℝ V)
    (h : b'.toBasis.orientation = -b.toBasis.orientation) : b.toBasis.det b' = -1 := by
  have h1 := (b.toBasis.orientation).volumeForm_robust b rfl
  have h2 := (-b.toBasis.orientation).volumeForm_robust b' h
  rw [Orientation.volumeForm_neg_orientation, neg_eq_iff_eq_neg] at h2
  rw [← h1, h2, AlternatingMap.neg_apply]
  exact congrArg Neg.neg b'.toBasis.det_self

theorem volCovector_eq_of_orientation (o : Orientation ℝ V (Fin 3))
    (hb : b.toBasis.orientation = o) :
    (volCovector o : ExteriorAlgebra ℝ (Module.Dual ℝ V)) =
      ExteriorAlgebra.ιMulti ℝ 3 b.toBasis.dualBasis := by
  rw [volCovector_eq, vol_eq_det_smul b (posBasis o), det_eq_one_of_orientation b (posBasis o)
    (by rw [hb, posBasis_orientation]), one_smul]

/-- The value of `hodgeStarThree` does not depend on the `o`-positive orthonormal basis. -/
theorem starOf_eq_hodgeStarThree (o : Orientation ℝ V (Fin 3)) (hb : b.toBasis.orientation = o)
    (k : Fin 4) : starOf b k = o.hodgeStarThree k := by
  rw [hodgeStarThree_eq_starOf]
  apply eq_starOf_of_wedge
  intro α β
  rw [starOf_wedge, ← volCovector_eq, volCovector_eq_of_orientation b o hb]

end General

section Rows

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 3)]

/-- R4 = U1 (pdf p. 15): `α ∧ ∗β = ⟨α, β⟩ dv_g`. -/
theorem wedge_hodgeStarThree (o : Orientation ℝ V (Fin 3)) (k : Fin 4)
    (α β : ⋀[ℝ]^(k : ℕ) (Module.Dual ℝ V)) :
    wedge k α (o.hodgeStarThree k β) =
      formInner k α β • (volCovector o : ExteriorAlgebra ℝ (Module.Dual ℝ V)) :=
  starOf_wedge (posBasis o) k α β

/-- U2: the characterisation determines the star. -/
theorem eq_hodgeStarThree_of_wedge (o : Orientation ℝ V (Fin 3)) (k : Fin 4)
    (T : ⋀[ℝ]^(k : ℕ) (Module.Dual ℝ V) →ₗ[ℝ] ⋀[ℝ]^(3 - (k : ℕ)) (Module.Dual ℝ V))
    (hT : ∀ α β, wedge k α (T β) =
      formInner k α β • (volCovector o : ExteriorAlgebra ℝ (Module.Dual ℝ V))) :
    T = o.hodgeStarThree k :=
  eq_starOf_of_wedge (posBasis o) k T hT

/-- R3 (pdf p. 15): the star is an isometry. -/
theorem formInner_hodgeStarThree (o : Orientation ℝ V (Fin 3)) (k : Fin 4)
    (α β : ⋀[ℝ]^(k : ℕ) (Module.Dual ℝ V)) :
    formInner (3 - (k : ℕ)) (o.hodgeStarThree k α) (o.hodgeStarThree k β) = formInner k α β :=
  starOf_isometry (posBasis o) k α β

/-- C4: the `e^I` of the dual of the chosen basis are orthonormal. -/
theorem formInner_posBasis (o : Orientation ℝ V (Fin 3)) (k : ℕ)
    (I J : Set.powersetCard (Fin 3) k) :
    formInner k ((posBasis o).toBasis.dualBasis.exteriorPower k I)
      ((posBasis o).toBasis.dualBasis.exteriorPower k J) = if I = J then 1 else 0 :=
  formInner_basis (posBasis o) k I J

/-- H1 (pdf p. 14): in degree one the scalar product is that of metric duals. -/
theorem formInner_one (α β : Module.Dual ℝ V) :
    formInner 1 (exteriorPower.ιMulti ℝ 1 ![α]) (exteriorPower.ιMulti ℝ 1 ![β]) =
      inner ℝ (metricDual α) (metricDual β) := by
  simp [formInner, exteriorPower.inner_ιMulti_ιMulti, Matrix.det_unique]

/-- H2: `dv_g` is Mathlib's oriented volume form. -/
theorem pairingDual_volCovector (o : Orientation ℝ V (Fin 3)) (v : Fin 3 → V) :
    exteriorPower.pairingDual ℝ V 3 (volCovector o) (exteriorPower.ιMulti ℝ 3 v) =
      o.volumeForm v := by
  rw [o.volumeForm_robust (posBasis o) (posBasis_orientation o), volCovector,
    exteriorPower.pairingDual_ιMulti_ιMulti, Module.Basis.det_apply,
    ← Matrix.det_transpose ((posBasis o).toBasis.toMatrix v)]
  congr 1
  ext i j
  simp [Module.Basis.toMatrix_apply]

/-- C2: reversing the orientation reverses the sign of the star. -/
theorem hodgeStarThree_neg (o : Orientation ℝ V (Fin 3)) (k : Fin 4) :
    (-o).hodgeStarThree k = -o.hodgeStarThree k := by
  symm
  apply eq_hodgeStarThree_of_wedge
  intro α β
  have h := wedge_hodgeStarThree o k α β
  simp only [wedge, LinearMap.neg_apply, Submodule.coe_neg, mul_neg] at h ⊢
  rw [h, volCovector_eq, volCovector_eq, vol_eq_det_smul (posBasis o) (posBasis (-o)),
    det_eq_neg_one_of_orientation (posBasis o) (posBasis (-o))
      (by rw [posBasis_orientation, posBasis_orientation]), neg_one_smul, smul_neg]

/-- R2 (pdf p. 17): `e^i ∧ ∗e^j = δ^{ij} dv_g` for any `o`-positive orthonormal basis. -/
theorem wedge_dualBasis_hodgeStarThree (o : Orientation ℝ V (Fin 3))
    (b : OrthonormalBasis (Fin 3) ℝ V) (hb : b.toBasis.orientation = o) (i j : Fin 3) :
    wedge 1 (exteriorPower.ιMulti ℝ 1 ![b.toBasis.dualBasis i])
        (o.hodgeStarThree 1 (exteriorPower.ιMulti ℝ 1 ![b.toBasis.dualBasis j])) =
      (if i = j then (1 : ℝ) else 0) • (volCovector o : ExteriorAlgebra ℝ (Module.Dual ℝ V)) := by
  have hsm : ∀ l : Fin 3, StrictMono (![l] : Fin 1 → Fin 3) :=
    fun l => Fin.strictMono_iff_lt_succ.2 fun x => x.elim0
  have hI : ∀ l : Fin 3, exteriorPower.ιMulti ℝ 1 ![b.toBasis.dualBasis l] =
      b.toBasis.dualBasis.exteriorPower 1 ⟨{l}, Set.powersetCard.mem_iff.2 (Finset.card_singleton l)⟩ :=
    fun l => (basis_eq_ιMulti _ _ ![l] (hsm l) (fun x => by simp) _
      (fun x => by fin_cases x; rfl)).symm
  rw [hI i, hI j, ← starOf_eq_hodgeStarThree b o hb, volCovector_eq_of_orientation b o hb]
  simp only [wedge]
  refine (basis_mul_starOf_basis b 1 _ _).trans ?_
  congr 1
  by_cases h : i = j
  · subst h
    simp
  · rw [if_neg h, if_neg]
    intro hS
    exact h (Finset.singleton_inj.1 (congrArg Subtype.val hS))

/-- R1 (pdf p. 15): `∗∗ = id`, the degree `3 − (3 − k)` read as `k` through `Fin.rev`. -/
theorem hodgeStarThree_rev_hodgeStarThree (o : Orientation ℝ V (Fin 3)) (k : Fin 4)
    (α : ⋀[ℝ]^(k : ℕ) (Module.Dual ℝ V)) :
    ((o.hodgeStarThree k.rev ⟨(o.hodgeStarThree k α : ExteriorAlgebra ℝ (Module.Dual ℝ V)), by
        rw [show ((k.rev : Fin 4) : ℕ) = 3 - (k : ℕ) by rw [Fin.val_rev]; omega]
        exact (o.hodgeStarThree k α).2⟩ : ⋀[ℝ]^(3 - ((k.rev : Fin 4) : ℕ)) (Module.Dual ℝ V)) :
        ExteriorAlgebra ℝ (Module.Dual ℝ V)) =
      (α : ExteriorAlgebra ℝ (Module.Dual ℝ V)) := by
  set b := posBasis o
  have hrev : ((k.rev : Fin 4) : ℕ) = 3 - (k : ℕ) := by rw [Fin.val_rev]; omega
  have hle : ⋀[ℝ]^(3 - (k : ℕ)) (Module.Dual ℝ V) ≤
      ⋀[ℝ]^((k.rev : Fin 4) : ℕ) (Module.Dual ℝ V) := le_of_eq (by rw [hrev])
  have key : (⋀[ℝ]^(3 - ((k.rev : Fin 4) : ℕ)) (Module.Dual ℝ V)).subtype ∘ₗ starOf b k.rev ∘ₗ
      Submodule.inclusion hle ∘ₗ starOf b k = (⋀[ℝ]^(k : ℕ) (Module.Dual ℝ V)).subtype := by
    refine (b.toBasis.dualBasis.exteriorPower (k : ℕ)).ext fun I => ?_
    let I' : Set.powersetCard (Fin 3) ((k.rev : Fin 4) : ℕ) :=
      ⟨(compl (hk k) I).val, Set.powersetCard.mem_iff.2 ((card_eq _).trans hrev.symm)⟩
    have hincl : Submodule.inclusion hle
        (b.toBasis.dualBasis.exteriorPower (3 - (k : ℕ)) (compl (hk k) I)) =
        b.toBasis.dualBasis.exteriorPower ((k.rev : Fin 4) : ℕ) I' :=
      Subtype.ext (basis_coe_congr _ hrev.symm _ _ rfl)
    have hI'c : (compl (hk k.rev) I').val = I.val := by
      show (I.valᶜ)ᶜ = I.val
      exact compl_compl _
    have hs := sign_smul_vol b k.rev I'
    rw [basis_coe_congr _ hrev _ (compl (hk k) I) rfl,
      basis_coe_congr _ (by omega : 3 - ((k.rev : Fin 4) : ℕ) = k) _ I hI'c,
      ← basis_comm _ (by omega : (k : ℕ) + (3 - (k : ℕ)) = 3), ← sign_smul_vol] at hs
    have hsgn := smul_left_injective ℝ (vol_ne_zero b) hs
    simp only [LinearMap.comp_apply, Submodule.subtype_apply]
    rw [starOf_basis, map_smul, hincl, map_smul, starOf_basis, Submodule.coe_smul,
      Submodule.coe_smul, smul_smul,
      basis_coe_congr _ (by omega : 3 - ((k.rev : Fin 4) : ℕ) = k) _ I hI'c]
    rw [hsgn, sign_mul_self, one_smul]
  exact LinearMap.congr_fun key α

end Rows

section Data

/-- `E3 = ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

instance : Fact (finrank ℝ E3 = 3) := ⟨by simp⟩

/-- The standard orthonormal basis of `ℝ³`. -/
noncomputable abbrev bF : OrthonormalBasis (Fin 3) ℝ E3 := EuclideanSpace.basisFun (Fin 3) ℝ

/-- The standard orientation of `ℝ³`. -/
noncomputable def o3 : Orientation ℝ E3 (Fin 3) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation

/-- The standard basis vectors `e₁, e₂, e₃` (indices `0, 1, 2`). -/
noncomputable def e (i : Fin 3) : E3 := EuclideanSpace.basisFun (Fin 3) ℝ i

/-- The dual basis `e¹, e², e³` (indices `0, 1, 2`). -/
noncomputable def d (i : Fin 3) : Module.Dual ℝ E3 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.dualBasis i

theorem d_e (i j : Fin 3) : d i (e j) = if j = i then 1 else 0 :=
  Module.Basis.dualBasis_apply_self _ _ _

theorem star_o3 (k : Fin 4) : o3.hodgeStarThree k = starOf bF k :=
  (starOf_eq_hodgeStarThree bF o3 rfl k).symm

theorem starOf_ιMulti {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fact (finrank ℝ V = 3)] (b : OrthonormalBasis (Fin 3) ℝ V) (k : Fin 4)
    (I : Set.powersetCard (Fin 3) k) (f : Fin k → Fin 3) (hf : StrictMono f)
    (hfI : ∀ x, f x ∈ I.val) (g : Fin (3 - (k : ℕ)) → Fin 3) (hg : StrictMono g)
    (hgI : ∀ x, g x ∉ I.val) (w : Fin k → Module.Dual ℝ V)
    (hw : ∀ x, w x = b.toBasis.dualBasis (f x)) (w' : Fin (3 - (k : ℕ)) → Module.Dual ℝ V)
    (hw' : ∀ x, w' x = b.toBasis.dualBasis (g x)) (c : ℝ)
    (hc : ExteriorAlgebra.ιMulti ℝ k w * ExteriorAlgebra.ιMulti ℝ (3 - (k : ℕ)) w' =
      c • ExteriorAlgebra.ιMulti ℝ 3 b.toBasis.dualBasis) :
    starOf b k (exteriorPower.ιMulti ℝ k w) = c • exteriorPower.ιMulti ℝ (3 - (k : ℕ)) w' := by
  have h1 := basis_eq_ιMulti b.toBasis.dualBasis I f hf hfI w hw
  have h2 := basis_eq_ιMulti b.toBasis.dualBasis (compl (hk k) I) g hg
    (fun x => Finset.mem_compl.2 (hgI x)) w' hw'
  have hs : (((permOfDisjoint (s := I) (t := compl (hk k) I) disjoint_compl_right).sign : ℤ) : ℝ) •
      ExteriorAlgebra.ιMulti ℝ 3 b.toBasis.dualBasis =
      c • ExteriorAlgebra.ιMulti ℝ 3 b.toBasis.dualBasis := by
    rw [sign_smul_vol, h1, h2]
    exact hc
  rw [← h1, starOf_basis, h2, smul_left_injective ℝ (vol_ne_zero b) hs]

theorem sm2 (x y : Fin 3) (h : x < y) : StrictMono (![x, y] : Fin 2 → Fin 3) :=
  Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; exact h

theorem sm3 : StrictMono (![0, 1, 2] : Fin 3 → Fin 3) :=
  Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> decide

theorem sm1 (x : Fin 3) : StrictMono (![x] : Fin 1 → Fin 3) :=
  Fin.strictMono_iff_lt_succ.2 fun i => i.elim0

theorem sm0 : StrictMono (![] : Fin 0 → Fin 3) := fun a => a.elim0

theorem hw1 (i : Fin 3) : ∀ x : Fin 1, ![d i] x = bF.toBasis.dualBasis (![i] x) :=
  fun x => by fin_cases x; rfl

theorem hw2 (i j : Fin 3) : ∀ x : Fin 2, ![d i, d j] x = bF.toBasis.dualBasis (![i, j] x) :=
  fun x => by fin_cases x <;> rfl

theorem hw3 : ∀ x : Fin 3, ![d 0, d 1, d 2] x = bF.toBasis.dualBasis (![0, 1, 2] x) :=
  fun x => by fin_cases x <;> rfl

theorem vol_bF : ExteriorAlgebra.ιMulti ℝ 3 ![d 0, d 1, d 2] =
    ExteriorAlgebra.ιMulti ℝ 3 (⇑bF.toBasis.dualBasis) := by
  congr 1
  funext i
  fin_cases i <;> rfl

theorem prod_zero : ExteriorAlgebra.ιMulti ℝ 0 (![] : Fin 0 → Module.Dual ℝ E3) *
    ExteriorAlgebra.ιMulti ℝ 3 ![d 0, d 1, d 2] =
      (1 : ℝ) • ExteriorAlgebra.ιMulti ℝ 3 (⇑bF.toBasis.dualBasis) := by
  rw [ExteriorAlgebra.ιMulti_zero_apply, one_mul, one_smul, vol_bF]

theorem prod_three : ExteriorAlgebra.ιMulti ℝ 3 ![d 0, d 1, d 2] *
    ExteriorAlgebra.ιMulti ℝ 0 (![] : Fin 0 → Module.Dual ℝ E3) =
      (1 : ℝ) • ExteriorAlgebra.ιMulti ℝ 3 (⇑bF.toBasis.dualBasis) := by
  rw [ExteriorAlgebra.ιMulti_zero_apply, mul_one, one_smul, vol_bF]

theorem prod_d0 : ExteriorAlgebra.ιMulti ℝ 1 ![d 0] * ExteriorAlgebra.ιMulti ℝ 2 ![d 1, d 2] =
    (1 : ℝ) • ExteriorAlgebra.ιMulti ℝ 3 (⇑bF.toBasis.dualBasis) := by
  rw [ExteriorAlgebra.ιMulti_mul_ιMulti, one_smul, ← vol_bF]
  show ExteriorAlgebra.ιMulti ℝ 3 (Fin.append ![d 0] ![d 1, d 2]) = _
  congr 1
  funext i
  fin_cases i <;> rfl

theorem prod_d01 : ExteriorAlgebra.ιMulti ℝ 2 ![d 0, d 1] * ExteriorAlgebra.ιMulti ℝ 1 ![d 2] =
    (1 : ℝ) • ExteriorAlgebra.ιMulti ℝ 3 (⇑bF.toBasis.dualBasis) := by
  rw [ExteriorAlgebra.ιMulti_mul_ιMulti, one_smul, ← vol_bF]
  show ExteriorAlgebra.ιMulti ℝ 3 (Fin.append ![d 0, d 1] ![d 2]) = _
  congr 1
  funext i
  fin_cases i <;> rfl

theorem prod_d1 : ExteriorAlgebra.ιMulti ℝ 1 ![d 1] * ExteriorAlgebra.ιMulti ℝ 2 ![d 0, d 2] =
    (-1 : ℝ) • ExteriorAlgebra.ιMulti ℝ 3 (⇑bF.toBasis.dualBasis) := by
  rw [ExteriorAlgebra.ιMulti_mul_ιMulti, neg_one_smul, ← vol_bF,
    ← (ExteriorAlgebra.ιMulti ℝ 3).map_swap ![d 0, d 1, d 2] (show (0 : Fin 3) ≠ 1 by decide)]
  show ExteriorAlgebra.ιMulti ℝ 3 (Fin.append ![d 1] ![d 0, d 2]) = _
  congr 1
  funext i
  fin_cases i <;> rfl

theorem prod_d2 : ExteriorAlgebra.ιMulti ℝ 1 ![d 2] * ExteriorAlgebra.ιMulti ℝ 2 ![d 0, d 1] =
    (1 : ℝ) • ExteriorAlgebra.ιMulti ℝ 3 (⇑bF.toBasis.dualBasis) := by
  rw [ExteriorAlgebra.ιMulti_mul_ιMulti, one_smul, ← vol_bF,
    ← neg_neg (ExteriorAlgebra.ιMulti ℝ 3 ![d 0, d 1, d 2]),
    ← (ExteriorAlgebra.ιMulti ℝ 3).map_swap ![d 0, d 1, d 2] (show (1 : Fin 3) ≠ 2 by decide),
    ← (ExteriorAlgebra.ιMulti ℝ 3).map_swap _ (show (0 : Fin 3) ≠ 1 by decide)]
  show ExteriorAlgebra.ιMulti ℝ 3 (Fin.append ![d 2] ![d 0, d 1]) = _
  congr 1
  funext i
  fin_cases i <;> rfl

theorem swap_d20 :
    exteriorPower.ιMulti ℝ 2 ![d 2, d 0] = -exteriorPower.ιMulti ℝ 2 ![d 0, d 2] := by
  rw [← (exteriorPower.ιMulti ℝ 2).map_swap ![d 0, d 2] (show (0 : Fin 2) ≠ 1 by decide)]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- C1 (7a, pdf p. 15 and the `o`-positive co-frame): `∗e¹ = e² ∧ e³` on `ℝ³`. -/
theorem hodgeStarThree_o3_d0 :
    o3.hodgeStarThree 1 (exteriorPower.ιMulti ℝ 1 ![d 0]) =
      exteriorPower.ιMulti ℝ 2 ![d 1, d 2] := by
  rw [star_o3]
  have := starOf_ιMulti bF 1 ⟨{0}, Set.powersetCard.mem_iff.2 (by decide)⟩ ![0] (sm1 0)
    (by decide) ![1, 2] (sm2 1 2 (by decide)) (by decide) ![d 0] (hw1 0) ![d 1, d 2] (hw2 1 2)
    1 prod_d0
  rw [one_smul] at this
  exact this

/-- C2 at the data: `∗_{−o} e¹ = −e² ∧ e³`. -/
theorem hodgeStarThree_neg_o3_d0 :
    (-o3).hodgeStarThree 1 (exteriorPower.ιMulti ℝ 1 ![d 0]) =
      -exteriorPower.ιMulti ℝ 2 ![d 1, d 2] := by
  rw [hodgeStarThree_neg, LinearMap.neg_apply, hodgeStarThree_o3_d0]

/-- C3, degree 0: `∗1 = e¹ ∧ e² ∧ e³`. -/
theorem hodgeStarThree_o3_zero :
    o3.hodgeStarThree 0 (exteriorPower.ιMulti ℝ 0 ![]) =
      exteriorPower.ιMulti ℝ 3 ![d 0, d 1, d 2] := by
  rw [star_o3]
  have := starOf_ιMulti bF 0 ⟨∅, Set.powersetCard.mem_iff.2 (by decide)⟩ ![] sm0
    (fun x => x.elim0) ![0, 1, 2] sm3 (by decide) ![] (fun x => x.elim0)
    ![d 0, d 1, d 2] hw3 1 prod_zero
  rw [one_smul] at this
  exact this

/-- C3, degree 1: `∗e² = e³ ∧ e¹`. -/
theorem hodgeStarThree_o3_d1 :
    o3.hodgeStarThree 1 (exteriorPower.ιMulti ℝ 1 ![d 1]) =
      exteriorPower.ιMulti ℝ 2 ![d 2, d 0] := by
  rw [star_o3, swap_d20]
  have := starOf_ιMulti bF 1 ⟨{1}, Set.powersetCard.mem_iff.2 (by decide)⟩ ![1] (sm1 1)
    (by decide) ![0, 2] (sm2 0 2 (by decide)) (by decide) ![d 1] (hw1 1) ![d 0, d 2] (hw2 0 2)
    (-1) prod_d1
  rw [← neg_one_smul ℝ (exteriorPower.ιMulti ℝ 2 ![d 0, d 2])]
  exact this

/-- C3, degree 1: `∗e³ = e¹ ∧ e²`. -/
theorem hodgeStarThree_o3_d2 :
    o3.hodgeStarThree 1 (exteriorPower.ιMulti ℝ 1 ![d 2]) =
      exteriorPower.ιMulti ℝ 2 ![d 0, d 1] := by
  rw [star_o3]
  have := starOf_ιMulti bF 1 ⟨{2}, Set.powersetCard.mem_iff.2 (by decide)⟩ ![2] (sm1 2)
    (by decide) ![0, 1] (sm2 0 1 (by decide)) (by decide) ![d 2] (hw1 2) ![d 0, d 1] (hw2 0 1)
    1 prod_d2
  rw [one_smul] at this
  exact this

/-- C3, degree 2: `∗(e¹ ∧ e²) = e³`. -/
theorem hodgeStarThree_o3_d01 :
    o3.hodgeStarThree 2 (exteriorPower.ιMulti ℝ 2 ![d 0, d 1]) =
      exteriorPower.ιMulti ℝ 1 ![d 2] := by
  rw [star_o3]
  have := starOf_ιMulti bF 2 ⟨{0, 1}, Set.powersetCard.mem_iff.2 (by decide)⟩ ![0, 1]
    (sm2 0 1 (by decide)) (by decide) ![2] (sm1 2) (by decide) ![d 0, d 1] (hw2 0 1) ![d 2]
    (hw1 2) 1 prod_d01
  rw [one_smul] at this
  exact this

/-- C3, degree 3: `∗(e¹ ∧ e² ∧ e³) = 1`. -/
theorem hodgeStarThree_o3_three :
    o3.hodgeStarThree 3 (exteriorPower.ιMulti ℝ 3 ![d 0, d 1, d 2]) =
      exteriorPower.ιMulti ℝ 0 ![] := by
  rw [star_o3]
  have := starOf_ιMulti bF 3 ⟨Finset.univ, Set.powersetCard.mem_iff.2 (by decide)⟩ ![0, 1, 2]
    sm3 (fun x => Finset.mem_univ _) ![] sm0 (fun x => x.elim0) ![d 0, d 1, d 2] hw3 ![]
    (fun x => x.elim0) 1 prod_three
  rw [one_smul] at this
  exact this

/-- C5 (2c): the comparison with alternating maps, `(∗e¹)(e₂, e₃) = 1`. -/
theorem pairingDual_hodgeStarThree_o3 :
    exteriorPower.pairingDual ℝ E3 2 (o3.hodgeStarThree 1 (exteriorPower.ιMulti ℝ 1 ![d 0]))
      (exteriorPower.ιMulti ℝ 2 ![e 1, e 2]) = 1 := by
  rw [hodgeStarThree_o3_d0, exteriorPower.pairingDual_ιMulti_ιMulti]
  simp [Matrix.det_fin_two, d_e]

/-- C5, swapped arguments: `(∗e¹)(e₃, e₂) = −1`. -/
theorem pairingDual_hodgeStarThree_o3_swap :
    exteriorPower.pairingDual ℝ E3 2 (o3.hodgeStarThree 1 (exteriorPower.ιMulti ℝ 1 ![d 0]))
      (exteriorPower.ιMulti ℝ 2 ![e 2, e 1]) = -1 := by
  rw [hodgeStarThree_o3_d0, exteriorPower.pairingDual_ιMulti_ιMulti]
  simp [Matrix.det_fin_two, d_e]

/-- M7 killed by H2: `dv_g` evaluates to `1` on the positive orthonormal basis. -/
theorem pairingDual_volCovector_o3 :
    exteriorPower.pairingDual ℝ E3 3 (volCovector o3) (exteriorPower.ιMulti ℝ 3 ⇑bF) = 1 := by
  rw [pairingDual_volCovector, o3.volumeForm_robust bF rfl]
  exact bF.toBasis.det_self

end Data

end HodgeStarThreeTest
