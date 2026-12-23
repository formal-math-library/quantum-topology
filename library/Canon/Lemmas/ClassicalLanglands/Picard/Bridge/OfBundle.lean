import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.DualSheaf
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.DualIso

/-!
# Every bundle on two charts comes from a line bundle

The sheaf of functionals on a bundle is invertible and its bundle is the dual bundle. As a bundle
is its own double dual, every bundle is that of an invertible module.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.Model.isInvertible_dualSheaf`, `dualSheafIso`.
* `ClassicalLanglands.Picard.TwoChartCurve.Model.exists_toBundle_iso`.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open scoped TensorProduct

noncomputable section

namespace ClassicalLanglands.Picard.TwoChartCurve.Model

variable {k : Type u} [Field k] {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R]
  {Y : Scheme.{u}} (M : C.Model R Y) {D : C.Bundle R}

/-- A linear form on the first chart as a functional there. -/
def formFunctional₀ (ψ : Module.Dual (R ⊗[k] C.A₀) D.M₀) : M.functionals D M.U₀ :=
  ⟨(AddMonoidHom.mk' (fun p ↦ fnRes inf_le_right (M.e₀ (ψ p))) fun p q ↦ by simp,
    AddMonoidHom.mk' (fun q ↦ M.e (D.isLocalChart₀.dualMap ψ (D.ι₁ q))) fun p q ↦ by simp,
    AddMonoidHom.mk' (fun m ↦ fnRes inf_le_right (M.e (D.isLocalChart₀.dualMap ψ m)))
      fun p q ↦ by simp),
    fun a p ↦ by simp,
    fun a q ↦ by
      simp only [AddMonoidHom.mk'_apply, D.map_smul₁, map_smul, smul_eq_mul, map_mul]
      exact congrArg (· * _) (M.map_e₁ a).symm,
    fun a m ↦ by simp,
    fun p ↦ by
      simp only [AddMonoidHom.mk'_apply, D.isLocalChart₀.dualMap_apply, fnRes_fnRes, ← M.map_e₀],
    fun q ↦ by simp only [AddMonoidHom.mk'_apply]⟩

/-- A linear form on the second chart as a functional there. -/
def formFunctional₁ (ψ : Module.Dual (R ⊗[k] C.A₁) D.M₁) : M.functionals D M.U₁ :=
  ⟨(AddMonoidHom.mk' (fun p ↦ fnRes (le_inf inf_le_right inf_le_left)
      (M.e (D.isLocalChart₁.dualMap ψ (D.ι₀ p)))) fun p q ↦ by simp,
    AddMonoidHom.mk' (fun q ↦ fnRes inf_le_right (M.e₁ (ψ q))) fun p q ↦ by simp,
    AddMonoidHom.mk' (fun m ↦ fnRes inf_le_right (M.e (D.isLocalChart₁.dualMap ψ m)))
      fun p q ↦ by simp),
    fun a p ↦ by
      simp only [AddMonoidHom.mk'_apply, D.map_smul₀, map_smul, smul_eq_mul, map_mul]
      refine congrArg (· * _) ?_
      rw [← M.map_e₀]
      exact fnRes_fnRes _ _ _,
    fun a q ↦ by simp,
    fun a m ↦ by simp,
    fun p ↦ by simp only [AddMonoidHom.mk'_apply, fnRes_fnRes],
    fun q ↦ by
      simp only [AddMonoidHom.mk'_apply, D.isLocalChart₁.dualMap_apply, fnRes_fnRes, ← M.map_e₁]⟩

/-- A linear form on the intersection as a functional there. -/
def formFunctional (ψ : Module.Dual (R ⊗[k] C.A) D.M) : M.functionals D (M.U₀ ⊓ M.U₁) :=
  ⟨(AddMonoidHom.mk' (fun p ↦ fnRes inf_le_left (M.e (ψ (D.ι₀ p)))) fun p q ↦ by simp,
    AddMonoidHom.mk' (fun q ↦ fnRes inf_le_left (M.e (ψ (D.ι₁ q)))) fun p q ↦ by simp,
    AddMonoidHom.mk' (fun m ↦ fnRes inf_le_left (M.e (ψ m))) fun p q ↦ by simp),
    fun a p ↦ by
      simp only [AddMonoidHom.mk'_apply, D.map_smul₀, map_smul, smul_eq_mul, map_mul]
      refine congrArg (· * _) ?_
      rw [← M.map_e₀]
      exact fnRes_fnRes _ _ _,
    fun a q ↦ by
      simp only [AddMonoidHom.mk'_apply, D.map_smul₁, map_smul, smul_eq_mul, map_mul]
      refine congrArg (· * _) ?_
      rw [← M.map_e₁]
      exact fnRes_fnRes _ _ _,
    fun a m ↦ by simp,
    fun p ↦ by simp only [AddMonoidHom.mk'_apply, fnRes_fnRes],
    fun q ↦ by simp only [AddMonoidHom.mk'_apply, fnRes_fnRes]⟩

theorem formFunctional₀_add (ψ ψ' : Module.Dual (R ⊗[k] C.A₀) D.M₀) :
    M.formFunctional₀ (ψ + ψ') = M.formFunctional₀ ψ + M.formFunctional₀ ψ' :=
  functional_ext₀ le_rfl fun p ↦ by simp [formFunctional₀]

theorem formFunctional₁_add (ψ ψ' : Module.Dual (R ⊗[k] C.A₁) D.M₁) :
    M.formFunctional₁ (ψ + ψ') = M.formFunctional₁ ψ + M.formFunctional₁ ψ' :=
  functional_ext₁ le_rfl fun p ↦ by simp [formFunctional₁]

theorem formFunctional_add (ψ ψ' : Module.Dual (R ⊗[k] C.A) D.M) :
    M.formFunctional (ψ + ψ') = M.formFunctional ψ + M.formFunctional ψ' :=
  functional_ext₀ inf_le_left fun p ↦ by simp [formFunctional]

theorem formFunctional₀_smul (a : R ⊗[k] C.A₀) (ψ : Module.Dual (R ⊗[k] C.A₀) D.M₀) :
    M.formFunctional₀ (a • ψ) = M.e₀ a • M.formFunctional₀ ψ :=
  functional_ext₀ le_rfl fun p ↦ by simp [formFunctional₀, smul_fst]

theorem formFunctional₁_smul (a : R ⊗[k] C.A₁) (ψ : Module.Dual (R ⊗[k] C.A₁) D.M₁) :
    M.formFunctional₁ (a • ψ) = M.e₁ a • M.formFunctional₁ ψ :=
  functional_ext₁ le_rfl fun p ↦ by simp [formFunctional₁, smul_snd]

theorem formFunctional_smul (a : R ⊗[k] C.A) (ψ : Module.Dual (R ⊗[k] C.A) D.M) :
    M.formFunctional (a • ψ) = M.e a • M.formFunctional ψ :=
  functional_ext₀ inf_le_left fun p ↦ by simp [formFunctional, smul_fst]

theorem bijective_formFunctional₀ :
    Function.Bijective (M.formFunctional₀ : Module.Dual (R ⊗[k] C.A₀) D.M₀ → _) := by
  refine ⟨fun ψ ψ' h ↦ LinearMap.ext fun p ↦ M.e₀.injective ?_, fun φ ↦ ?_⟩
  · exact fnRes_injective_of_le inf_le_right (le_inf le_rfl le_rfl)
      (DFunLike.congr_fun (congrArg (fun φ : M.functionals D M.U₀ ↦ φ.1.1) h) p)
  · refine ⟨{ toFun := fun p ↦ M.e₀.symm (fnRes (le_inf le_rfl le_rfl) (φ.1.1 p))
              map_add' := fun p q ↦ by simp
              map_smul' := fun a p ↦ M.e₀.injective
                (by simp [φ.2.1 a p, fnRes_fnRes, fnRes_self]) },
      functional_ext₀ le_rfl fun p ↦ ?_⟩
    simp [formFunctional₀, fnRes_fnRes, fnRes_self]

theorem bijective_formFunctional₁ :
    Function.Bijective (M.formFunctional₁ : Module.Dual (R ⊗[k] C.A₁) D.M₁ → _) := by
  refine ⟨fun ψ ψ' h ↦ LinearMap.ext fun p ↦ M.e₁.injective ?_, fun φ ↦ ?_⟩
  · exact fnRes_injective_of_le inf_le_right (le_inf le_rfl le_rfl)
      (DFunLike.congr_fun (congrArg (fun φ : M.functionals D M.U₁ ↦ φ.1.2.1) h) p)
  · refine ⟨{ toFun := fun p ↦ M.e₁.symm (fnRes (le_inf le_rfl le_rfl) (φ.1.2.1 p))
              map_add' := fun p q ↦ by simp
              map_smul' := fun a p ↦ M.e₁.injective
                (by simp [φ.2.2.1 a p, fnRes_fnRes, fnRes_self]) },
      functional_ext₁ le_rfl fun p ↦ ?_⟩
    simp [formFunctional₁, fnRes_fnRes, fnRes_self]

theorem bijective_formFunctional :
    Function.Bijective (M.formFunctional : Module.Dual (R ⊗[k] C.A) D.M → _) := by
  refine ⟨fun ψ ψ' h ↦ LinearMap.ext fun m ↦ M.e.injective ?_, fun φ ↦ ?_⟩
  · exact fnRes_injective_of_le inf_le_left (le_inf le_rfl le_rfl)
      (DFunLike.congr_fun (congrArg (fun φ : M.functionals D _ ↦ φ.1.2.2) h) m)
  · refine ⟨{ toFun := fun m ↦ M.e.symm (fnRes (le_inf le_rfl le_rfl) (φ.1.2.2 m))
              map_add' := fun p q ↦ by simp
              map_smul' := fun a p ↦ M.e.injective
                (by simp [φ.2.2.2.1 a p, fnRes_fnRes, fnRes_self]) },
      functional_ext₀ inf_le_left fun p ↦ ?_⟩
    simp [formFunctional, fnRes_fnRes, ← φ.2.2.2.2.1 p, fnRes_self]

theorem res_formFunctional₀ (ψ : Module.Dual (R ⊗[k] C.A₀) D.M₀) :
    M.restrictFunctional D inf_le_left (M.formFunctional₀ ψ) =
      M.formFunctional (D.isLocalChart₀.dualMap ψ) :=
  functional_ext₀ inf_le_left fun p ↦ by
    simp [restrictFunctional, formFunctional₀, formFunctional, D.isLocalChart₀.dualMap_apply,
      ← M.map_e₀, fnRes_fnRes]

theorem res_formFunctional₁ (ψ : Module.Dual (R ⊗[k] C.A₁) D.M₁) :
    M.restrictFunctional D inf_le_right (M.formFunctional₁ ψ) =
      M.formFunctional (D.isLocalChart₁.dualMap ψ) :=
  functional_ext₁ inf_le_right fun q ↦ by
    simp [restrictFunctional, formFunctional₁, formFunctional, D.isLocalChart₁.dualMap_apply,
      ← M.map_e₁, fnRes_fnRes]

/-- In an invertible module over functions on an affine open a linear form is invertible at some
element near each point. -/
theorem exists_mem_basicOpen {B P : Type u} [CommRing B] [AddCommGroup P] [Module B P]
    [Module.Invertible B P] {U : Y.Opens} (hU : IsAffineOpen U) (e : B ≃+* Γ(Y, U)) {x : Y}
    (hx : x ∈ U) : ∃ (ψ : Module.Dual B P) (p : P), x ∈ Y.basicOpen (e (ψ p)) := by
  obtain ⟨z, hz⟩ := (Module.Invertible.bijective (R := B) (M := P)).2 1
  obtain ⟨S, hS⟩ := z.exists_finset
  let s : Set Γ(Y, U) := Set.range fun i : S ↦ e (i.1.1 i.1.2)
  have hspan : Ideal.span s = ⊤ := by
    refine (Ideal.eq_top_iff_one _).2 ?_
    rw [← map_one e, ← hz, hS, map_sum, map_sum]
    exact Ideal.sum_mem _ fun i hi ↦ Ideal.subset_span ⟨⟨i, hi⟩, by simp⟩
  have hx' := (hU.iSup_basicOpen_eq_self_iff.2 hspan).ge hx
  obtain ⟨⟨_, i, rfl⟩, hi⟩ := Opens.mem_iSup.1 hx'
  exact ⟨i.1.1, i.1.2, hi⟩

/-- A form on the first chart generates the functionals where its value at some element is
invertible. -/
theorem isGenerator_dualSheaf₀ (ψ : Module.Dual (R ⊗[k] C.A₀) D.M₀) (p : D.M₀) :
    Scheme.Modules.IsGenerator (M.dualSheaf D) (U := Y.basicOpen (M.e₀ (ψ p)))
      (M.restrictFunctional D (Y.basicOpen_le _) (M.formFunctional₀ ψ)) := by
  intro W hW
  have hW₀ : W ≤ M.U₀ := hW.trans (Y.basicOpen_le _)
  change Function.Bijective fun r : Γ(Y, W) ↦ (r • M.restrictFunctional D hW
    (M.restrictFunctional D (Y.basicOpen_le _) (M.formFunctional₀ ψ)) : M.functionals D W)
  let g : Γ(Y, W ⊓ M.U₀) := fnRes inf_le_right (M.e₀ (ψ p))
  have hg : IsUnit g := by
    have h1 : IsUnit (fnRes (Y.basicOpen_le _) (M.e₀ (ψ p))) :=
      RingedSpace.isUnit_res_basicOpen Y.toRingedSpace _
    have h2 := h1.map (fnRes ((inf_le_left : W ⊓ M.U₀ ≤ W).trans hW))
    rwa [fnRes_fnRes] at h2
  have hval : ∀ (r : Γ(Y, W)) (d : D.M₀), (r • M.restrictFunctional D hW
      (M.restrictFunctional D (Y.basicOpen_le _) (M.formFunctional₀ ψ))).1.1 d =
      fnRes inf_le_left r * fnRes inf_le_right (M.e₀ (ψ d)) := fun r d ↦ by
    simp [smul_fst, restrictFunctional, formFunctional₀, fnRes_fnRes]
  refine ⟨fun r r' h ↦ ?_, fun φ ↦ ?_⟩
  · have h' := congrArg (fun φ : M.functionals D W ↦ φ.1.1 p) h
    simp only [hval] at h'
    exact fnRes_injective_of_le (inf_le_left : W ⊓ M.U₀ ≤ W) (le_inf le_rfl hW₀)
      (hg.mul_right_cancel h')
  · refine ⟨fnRes (le_inf le_rfl hW₀) (φ.1.1 p * ↑hg.unit⁻¹),
      functional_ext₀ hW₀ fun d ↦ ?_⟩
    refine (hval _ d).trans ?_
    rw [fnRes_fnRes, fnRes_self]
    refine hg.mul_left_cancel ?_
    have key : φ.1.1 ((ψ p) • d) = φ.1.1 ((ψ d) • p) := by
      rw [Module.Invertible.apply_smul_comm ψ p d]
    rw [φ.2.1, φ.2.1] at key
    change g * φ.1.1 d = fnRes inf_le_right (M.e₀ (ψ d)) * φ.1.1 p at key
    rw [key]
    calc g * (φ.1.1 p * ↑hg.unit⁻¹ * fnRes inf_le_right (M.e₀ (ψ d))) =
        (g * ↑hg.unit⁻¹) * (fnRes inf_le_right (M.e₀ (ψ d)) * φ.1.1 p) := by ring
      _ = _ := by rw [hg.mul_val_inv, one_mul]

/-- A form on the second chart generates the functionals where its value at some element is
invertible. -/
theorem isGenerator_dualSheaf₁ (ψ : Module.Dual (R ⊗[k] C.A₁) D.M₁) (p : D.M₁) :
    Scheme.Modules.IsGenerator (M.dualSheaf D) (U := Y.basicOpen (M.e₁ (ψ p)))
      (M.restrictFunctional D (Y.basicOpen_le _) (M.formFunctional₁ ψ)) := by
  intro W hW
  have hW₁ : W ≤ M.U₁ := hW.trans (Y.basicOpen_le _)
  change Function.Bijective fun r : Γ(Y, W) ↦ (r • M.restrictFunctional D hW
    (M.restrictFunctional D (Y.basicOpen_le _) (M.formFunctional₁ ψ)) : M.functionals D W)
  let g : Γ(Y, W ⊓ M.U₁) := fnRes inf_le_right (M.e₁ (ψ p))
  have hg : IsUnit g := by
    have h1 : IsUnit (fnRes (Y.basicOpen_le _) (M.e₁ (ψ p))) :=
      RingedSpace.isUnit_res_basicOpen Y.toRingedSpace _
    have h2 := h1.map (fnRes ((inf_le_left : W ⊓ M.U₁ ≤ W).trans hW))
    rwa [fnRes_fnRes] at h2
  have hval : ∀ (r : Γ(Y, W)) (d : D.M₁), (r • M.restrictFunctional D hW
      (M.restrictFunctional D (Y.basicOpen_le _) (M.formFunctional₁ ψ))).1.2.1 d =
      fnRes inf_le_left r * fnRes inf_le_right (M.e₁ (ψ d)) := fun r d ↦ by
    simp [smul_snd, restrictFunctional, formFunctional₁, fnRes_fnRes]
  refine ⟨fun r r' h ↦ ?_, fun φ ↦ ?_⟩
  · have h' := congrArg (fun φ : M.functionals D W ↦ φ.1.2.1 p) h
    simp only [hval] at h'
    exact fnRes_injective_of_le (inf_le_left : W ⊓ M.U₁ ≤ W) (le_inf le_rfl hW₁)
      (hg.mul_right_cancel h')
  · refine ⟨fnRes (le_inf le_rfl hW₁) (φ.1.2.1 p * ↑hg.unit⁻¹),
      functional_ext₁ hW₁ fun d ↦ ?_⟩
    refine (hval _ d).trans ?_
    rw [fnRes_fnRes, fnRes_self]
    refine hg.mul_left_cancel ?_
    have key : φ.1.2.1 ((ψ p) • d) = φ.1.2.1 ((ψ d) • p) := by
      rw [Module.Invertible.apply_smul_comm ψ p d]
    rw [φ.2.2.1, φ.2.2.1] at key
    change g * φ.1.2.1 d = fnRes inf_le_right (M.e₁ (ψ d)) * φ.1.2.1 p at key
    rw [key]
    calc g * (φ.1.2.1 p * ↑hg.unit⁻¹ * fnRes inf_le_right (M.e₁ (ψ d))) =
        (g * ↑hg.unit⁻¹) * (fnRes inf_le_right (M.e₁ (ψ d)) * φ.1.2.1 p) := by ring
      _ = _ := by rw [hg.mul_val_inv, one_mul]

/-- The sheaf of functionals on a bundle is invertible. -/
theorem isInvertible_dualSheaf (D : C.Bundle R) : (M.dualSheaf D).IsInvertible := by
  refine Scheme.Modules.isInvertible_of_isGenerator fun x ↦ ?_
  have hx : x ∈ M.U₀ ⊔ M.U₁ := M.sup_eq_top.ge (Opens.mem_top x)
  rcases Opens.mem_sup.1 hx with h | h
  · obtain ⟨ψ, p, hψ⟩ := exists_mem_basicOpen (P := D.M₀) M.isAffineOpen₀ M.e₀ h
    exact ⟨_, hψ, _, M.isGenerator_dualSheaf₀ ψ p⟩
  · obtain ⟨ψ, p, hψ⟩ := exists_mem_basicOpen (P := D.M₁) M.isAffineOpen₁ M.e₁ h
    exact ⟨_, hψ, _, M.isGenerator_dualSheaf₁ ψ p⟩

/-- The bundle of the sheaf of functionals is the dual bundle. -/
def dualSheafIso (D : C.Bundle R) :
    Bundle.Iso D.dual (M.toBundle (M.dualSheaf D) (M.isInvertible_dualSheaf D)) where
  equiv₀ := LinearEquiv.ofBijective
    ({ toFun := fun ψ : Module.Dual (R ⊗[k] C.A₀) D.M₀ ↦
        (show Γ(M.dualSheaf D, M.U₀) from M.formFunctional₀ ψ)
       map_add' := M.formFunctional₀_add
       map_smul' := M.formFunctional₀_smul } :
      Module.Dual (R ⊗[k] C.A₀) D.M₀ →ₗ[R ⊗[k] C.A₀]
        (M.toBundle (M.dualSheaf D) (M.isInvertible_dualSheaf D)).M₀)
    M.bijective_formFunctional₀
  equiv₁ := LinearEquiv.ofBijective
    ({ toFun := fun ψ : Module.Dual (R ⊗[k] C.A₁) D.M₁ ↦
        (show Γ(M.dualSheaf D, M.U₁) from M.formFunctional₁ ψ)
       map_add' := M.formFunctional₁_add
       map_smul' := M.formFunctional₁_smul } :
      Module.Dual (R ⊗[k] C.A₁) D.M₁ →ₗ[R ⊗[k] C.A₁]
        (M.toBundle (M.dualSheaf D) (M.isInvertible_dualSheaf D)).M₁)
    M.bijective_formFunctional₁
  equiv := LinearEquiv.ofBijective
    ({ toFun := fun ψ : Module.Dual (R ⊗[k] C.A) D.M ↦
        (show Γ(M.dualSheaf D, M.U₀ ⊓ M.U₁) from M.formFunctional ψ)
       map_add' := M.formFunctional_add
       map_smul' := M.formFunctional_smul } :
      Module.Dual (R ⊗[k] C.A) D.M →ₗ[R ⊗[k] C.A]
        (M.toBundle (M.dualSheaf D) (M.isInvertible_dualSheaf D)).M)
    M.bijective_formFunctional
  equiv_ι₀ ψ := (M.res_formFunctional₀ ψ).symm
  equiv_ι₁ ψ := (M.res_formFunctional₁ ψ).symm

/-- Every bundle on the two charts is the bundle of an invertible module. -/
theorem exists_toBundle_iso (B : C.Bundle R) :
    ∃ (L : Y.Modules) (hL : L.IsInvertible), Nonempty (Bundle.Iso B (M.toBundle L hL)) :=
  ⟨M.dualSheaf B.dual, M.isInvertible_dualSheaf B.dual,
    ⟨(Bundle.dualDualIso B).trans (M.dualSheafIso B.dual)⟩⟩

end ClassicalLanglands.Picard.TwoChartCurve.Model
