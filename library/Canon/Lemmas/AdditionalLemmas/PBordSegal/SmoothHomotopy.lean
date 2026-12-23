import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.Lemmas.AdditionalLemmas.PBordSegal.Change

/-!
# Homotopies given by smooth functions on extended simplices

An operation on simplices that depends on a smooth function on the extended simplex, naturally,
gives a homotopy: the function is then the affine one with the values `0` and `1` at the vertices.

## Main definitions

* `AdditionalLemmas.PBordSegal.retract`: the retraction of the ambient space onto the extended simplex.

## Main results

* `AdditionalLemmas.PBordSegal.isSmoothTrack_of_contDiff`: smooth functions of heights and points of the
  extended simplex.
* `AdditionalLemmas.PBordSegal.exists_homotopy_of_smooth`: the homotopy of a natural operation.
* `AdditionalLemmas.PBordSegal.mk_eq_mk_of_smooth`: its ends are homotopic.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherBord
open scoped ContDiff

namespace AdditionalLemmas.PBordSegal

variable {l : ℕ}

/-- The retraction of the ambient space onto the extended simplex. -/
def retract (y : Fin (l + 1) → ℝ) : ExtSimplex l :=
  ⟨y + (1 - ∑ j, y j) • Pi.single 0 1, by simp [Finset.sum_add_distrib, ← Finset.mul_sum]⟩

/-- The retraction is the identity on the extended simplex. -/
theorem retract_val (s : ExtSimplex l) : retract s.1 = s :=
  Subtype.ext (by simp [retract, s.2])

/-- The retraction is smooth. -/
theorem contDiff_retract : ContDiff ℝ ∞ fun y : Fin (l + 1) → ℝ => (retract y).1 := by
  have h : ContDiff ℝ ∞ fun y : Fin (l + 1) → ℝ => ∑ j, y j := by fun_prop
  exact contDiff_id.add ((contDiff_const.sub h).smul contDiff_const)

/-- A function of heights and points of the extended simplex is smooth if its composite with the
retraction is. -/
theorem isSmoothTrack_of_contDiff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → ExtSimplex l → F}
    (h : ContDiff ℝ ∞ fun q : ℝ × (Fin (l + 1) → ℝ) => f q.1 (retract q.2)) : IsSmoothTrack f :=
  ⟨_, h, fun x s => by rw [retract_val]⟩

section

variable {A B : SSet.{0}} {f g : A ⟶ B}
  (D : ∀ {L : SimplexCategoryᵒᵖ}, A.obj L → ∀ τ : ExtSimplex L.unop.len → ℝ,
    ExtSimplex.IsSmooth τ → B.obj L)
  (hD : ∀ {L L' : SimplexCategoryᵒᵖ} (θ : L ⟶ L') (σ : A.obj L) (τ : ExtSimplex L.unop.len → ℝ)
    (hτ : ExtSimplex.IsSmooth τ),
    B.map θ (D σ τ hτ) = D (A.map θ σ) _ (hτ.comp_map θ.unop.toOrderHom))
  (h₀ : ∀ {L : SimplexCategoryᵒᵖ} (σ : A.obj L),
    D σ (fun _ => 0) (ExtSimplex.isSmooth_const 0) = f.app L σ)
  (h₁ : ∀ {L : SimplexCategoryᵒᵖ} (σ : A.obj L),
    D σ (fun _ => 1) (ExtSimplex.isSmooth_const 1) = g.app L σ)

include hD h₀ h₁

/-- **Natural operations on simplices that depend on smooth functions are homotopies.** -/
theorem exists_homotopy_of_smooth : ∃ H : A ⊗ Δ[1] ⟶ B, SSet.ι₀ ≫ H = f ∧ SSet.ι₁ ≫ H = g ∧
    ∀ {L : SimplexCategoryᵒᵖ} (p : (A ⊗ Δ[1] : SSet.{0}).obj L),
      ∃ τ hτ, H.app L p = D p.1 τ hτ := by
  have key : ∀ {L : SimplexCategoryᵒᵖ} (σ : A.obj L) {τ τ' : ExtSimplex L.unop.len → ℝ}
      (hτ : ExtSimplex.IsSmooth τ) (hτ' : ExtSimplex.IsSmooth τ'), τ = τ' →
      D σ τ hτ = D σ τ' hτ' := by
    rintro L σ τ _ hτ hτ' rfl
    rfl
  have const : ∀ {L : SimplexCategoryᵒᵖ} (c : Fin (L.unop.len + 1) → ℝ) (a : ℝ), (∀ j, c j = a) →
      ExtSimplex.affine c = fun _ => a := fun c a hc => funext fun s => by
    simp [ExtSimplex.affine, hc, ← Finset.sum_mul, s.2]
  refine ⟨{ app := fun L => TypeCat.ofHom fun p => D p.1 _ (ExtSimplex.isSmooth_affine
              fun j => (((SSet.stdSimplex.objEquiv p.2).toOrderHom j : ℕ) : ℝ))
            naturality := fun L L' θ => by
              ext p : 3
              refine Eq.trans ?_ (hD θ p.1 _ _).symm
              exact key _ _ _ (funext fun s => (ExtSimplex.affine_map θ.unop.toOrderHom
                (fun j => (((SSet.stdSimplex.objEquiv p.2).toOrderHom j : ℕ) : ℝ)) s).symm) },
    ?_, ?_, fun p => ⟨_, _, rfl⟩⟩
  · ext L σ
    exact (key σ (ExtSimplex.isSmooth_affine _) (ExtSimplex.isSmooth_const 0)
      (const (fun j => (((SSet.stdSimplex.objEquiv (SSet.ι₀.app L σ).2).toOrderHom j : ℕ) : ℝ))
        0 fun j => Nat.cast_zero)).trans (h₀ σ)
  · ext L σ
    exact (key σ (ExtSimplex.isSmooth_affine _) (ExtSimplex.isSmooth_const 1)
      (const (fun j => (((SSet.stdSimplex.objEquiv (SSet.ι₁.app L σ).2).toOrderHom j : ℕ) : ℝ))
        1 fun j => Nat.cast_one)).trans (h₁ σ)

/-- The ends of a natural operation that depends on smooth functions are homotopic. -/
theorem mk_eq_mk_of_smooth : HomotopyClass.mk f = HomotopyClass.mk g := by
  obtain ⟨H, hf, hg, -⟩ := exists_homotopy_of_smooth D hD h₀ h₁
  refine HomotopyClass.mk_eq_of_homotopy { h := H, h₀ := hf, h₁ := hg, rel := ?_ }
  ext _ ⟨⟨_, hx⟩, _⟩
  simp at hx

end

end AdditionalLemmas.PBordSegal
