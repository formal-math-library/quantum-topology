/-
The map from the extended pre-Bloch group to the pre-Bloch group.
-/
import Canon.Lemmas.ExtendedBloch.Decorated.PreBlochValue
import Canon.RingTheory.KTheory.ExtendedBloch

/-!
# Forgetting the logarithms

A flattening `(e, f)` lies over the shape `exp e`. This gives a homomorphism from the extended
pre-Bloch group to the pre-Bloch group, and `ν` of the image is twice `exp ∧ exp` of `ν`, the
factor `2` being that of `PreBloch.nu`. So the extended Bloch group maps into the Bloch group.

## Main results

* `ExtendedBloch.exists_forgetHom`: the homomorphism and the square with `ν`.
-/

noncomputable section

open Complex DecoratedSimplex CrossRatioCocycle

namespace ExtendedBloch

/-- **Forgetting the logarithms.** The homomorphism `[w] ↦ [exp w₀]` to the pre-Bloch group
commutes with `ν` through `exp ∧ exp`, up to the factor `2` of `PreBloch.nu`, and takes the
extended Bloch group into the Bloch group. -/
theorem exists_forgetHom :
    ∃ Φ : PreBlochGroup →+ PreBloch.Group,
      (∀ (w : Cover) (h : w.proj ≠ 0 ∧ w.proj ≠ 1),
        Φ (PreBlochGroup.mk (Finsupp.single w 1)) = PreBloch.Group.symbol ⟨w.proj, h⟩) ∧
      (∀ ξ, PreBloch.nu (Φ ξ) =
        (2 : ℤ) • exteriorPower.map 2 expUnit.toIntLinearMap (nu ξ)) ∧
      blochGroup.map Φ ≤ PreBloch.blochGroup := by
  have h01 : ∀ w : Cover, w.proj ≠ 0 ∧ w.proj ≠ 1 := fun w =>
    ⟨exp_ne_zero _, fun h => exp_ne_zero w.1.2 (by
      have := w.2
      rw [show exp w.1.1 = 1 from h] at this
      linear_combination this)⟩
  let φ : (Cover →₀ ℤ) →+ PreBloch.Group :=
    Finsupp.liftAddHom fun w => zmultiplesHom PreBloch.Group (symbolOrZero w.proj)
  have hφ : fiveTermRelations ≤ φ.ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨w, ⟨⟨x, y, hx0, hx1, hy0, hy1, hxy, hw⟩, -⟩, rfl⟩
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sum, map_zsmul, φ,
      Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_smul]
    have h5 := suslin_of_fiveTermZero symbolOrZero fiveTermZero_symbolOrZero hx0 hx1 hy0 hy1 hxy
    simp [Fin.sum_univ_five, hw]
    rw [← h5]
    abel
  let Φ : PreBlochGroup →+ PreBloch.Group := QuotientAddGroup.lift _ φ hφ
  have hΦ : ∀ w : Cover,
      Φ (PreBlochGroup.mk (Finsupp.single w 1)) = PreBloch.Group.symbol ⟨w.proj, h01 w⟩ := by
    intro w
    show φ (Finsupp.single w 1) = _
    simp [φ, symbolOrZero, h01 w]
  have hsq : ∀ ξ, PreBloch.nu (Φ ξ) =
      (2 : ℤ) • exteriorPower.map 2 expUnit.toIntLinearMap (nu ξ) := by
    intro ξ
    induction ξ using QuotientAddGroup.induction_on with
    | _ l => ?_
    induction l using Finsupp.induction_linear with
    | zero =>
      show PreBloch.nu (Φ 0) = (2 : ℤ) • exteriorPower.map 2 expUnit.toIntLinearMap (nu 0)
      simp
    | add a b ha hb =>
      show PreBloch.nu (Φ (PreBlochGroup.mk (a + b))) =
        (2 : ℤ) • exteriorPower.map 2 expUnit.toIntLinearMap (nu (PreBlochGroup.mk (a + b)))
      simp only [map_add, smul_add]
      exact congrArg₂ (· + ·) ha hb
    | single w k =>
      show PreBloch.nu (Φ (PreBlochGroup.mk (Finsupp.single w k))) =
        (2 : ℤ) • exteriorPower.map 2 expUnit.toIntLinearMap
          (nu (PreBlochGroup.mk (Finsupp.single w k)))
      rw [← Finsupp.smul_single_one w k]
      simp only [map_zsmul, hΦ, smul_comm (2 : ℤ) k]
      congr 1
      have hn : nu (PreBlochGroup.mk (Finsupp.single w 1)) =
          exteriorPower.ιMulti ℤ 2 ![w.1.1, w.1.2] := by
        show (Finsupp.liftAddHom fun v : Cover => zmultiplesHom (⋀[ℤ]^2 ℂ)
          (exteriorPower.ιMulti ℤ 2 ![v.1.1, v.1.2])) (Finsupp.single w 1) = _
        simp
      have hu : (PreBloch.Shape.units ⟨w.proj, h01 w⟩) = (expUnit w.1.1, expUnit w.1.2) := by
        refine Prod.ext rfl (congrArg Additive.ofMul (Units.ext ?_))
        show 1 - exp w.1.1 = exp w.1.2
        linear_combination -w.2
      rw [hn, exteriorPower.map_apply_ιMulti]
      have hp : PreBloch.nu (PreBloch.Group.symbol ⟨w.proj, h01 w⟩) =
          (2 : ℤ) • exteriorPower.ιMulti ℤ 2 ![expUnit w.1.1, expUnit w.1.2] := by
        show (Finsupp.liftAddHom fun z : PreBloch.Shape =>
          zmultiplesHom (⋀[ℤ]^2 (Additive ℂˣ))
            ((2 : ℤ) • exteriorPower.ιMulti ℤ 2 ![z.units.1, z.units.2]))
          (Finsupp.single ⟨w.proj, h01 w⟩ 1) = _
        simp [hu]
      rw [hp]
      congr 2
      exact funext fun i => by fin_cases i <;> rfl
  refine ⟨Φ, fun w h => hΦ w, hsq, ?_⟩
  rintro _ ⟨ξ, hξ, rfl⟩
  show PreBloch.nu (Φ ξ) = 0
  rw [hsq, show nu ξ = 0 from hξ, map_zero, smul_zero]

end ExtendedBloch

end
