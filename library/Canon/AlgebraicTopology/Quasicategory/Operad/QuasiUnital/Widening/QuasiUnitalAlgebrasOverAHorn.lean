import Canon.AlgebraicTopology.Quasicategory.Operad.QuasiUnital
import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.CategoryTheory.Monoidal.Discrete


open CategoryTheory Simplicial Opposite

noncomputable section

namespace QuasiUnitalAlgebrasOverAHorn

def one : NonUnitalMon (Discrete (Multiplicative ℕ)) where
  X := ⟨1⟩
  mul := Discrete.eqToHom (by exact one_mul (1 : Multiplicative ℕ))
  mul_assoc := Subsingleton.elim _ _

def constShadow : (Λ[2, 1] : SSet.{0}) ⟶ nerve (NonUnitalMon (Discrete (Multiplicative ℕ))) :=
  SSet.const (ComposableArrows.mk₀ one)

theorem isQuasiUnital_of_as_eq_one {A B : NonUnitalMon (Discrete (Multiplicative ℕ))}
    (hA : A.X.as = 1) (f : A ⟶ B) : NonUnitalMon.Hom.IsQuasiUnital f :=
  ⟨Discrete.eqToHom (by exact hA.symm), ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
    ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

theorem quasiUnitalAlgebras_constShadow : SSet.quasiUnitalAlgebras constShadow = ⊤ :=
  top_le_iff.1 (le_sSup fun _ _ => isQuasiUnital_of_as_eq_one (by rfl) _)

theorem not_quasicategory_horn : ¬ SSet.Quasicategory (Λ[2, 1] : SSet.{0}) := by
  intro h
  obtain ⟨σ, hσ⟩ := h.hornFilling' (n := 0) (i := 1) (𝟙 _) (by decide) (by decide)
  obtain ⟨f, hf⟩ := SSet.stdSimplex.map_surjective (σ ≫ Λ[2, 1].ι)
  have hι : Λ[2, 1].ι ≫ SSet.stdSimplex.map f = Λ[2, 1].ι := by
    rw [hf, ← Category.assoc, ← hσ, Category.id_comp]
  have hface : ∀ (j : Fin 3) (hj : j ≠ 1),
      SSet.stdSimplex.map (SimplexCategory.δ j ≫ f) = SSet.stdSimplex.map (SimplexCategory.δ j) :=
    fun j hj => by
      erw [Functor.map_comp]
      have := congrArg (fun g => SSet.horn.ι 1 j hj ≫ g) hι
      simp only [← Category.assoc, SSet.horn.ι_ι] at this
      exact this
  have e₀ : f.toOrderHom 2 = 2 := by
    have := congrArg (fun g => g.toOrderHom 1)
      (SSet.stdSimplex.map_injective (hface 0 (by decide)))
    exact this
  have e₂ : f.toOrderHom 0 = 0 := by
    have := congrArg (fun g => g.toOrderHom 0)
      (SSet.stdSimplex.map_injective (hface 2 (by decide)))
    exact this
  have hmem := (SSet.yonedaEquiv σ).2
  rw [SSet.mem_horn_iff_notMem_range] at hmem
  obtain ⟨j, hj, hjr⟩ := hmem
  have hs : (SSet.yonedaEquiv σ).1 = SSet.stdSimplex.objEquiv.symm f := by
    rw [← SSet.yonedaEquiv_map]
    erw [hf]
    rw [SSet.yonedaEquiv_comp]
    rfl
  apply hjr
  rw [hs]
  fin_cases j
  · exact ⟨0, e₂⟩
  · exact absurd rfl hj
  · exact ⟨2, e₀⟩

end QuasiUnitalAlgebrasOverAHorn
