import Canon.AlgebraicGeometry.Spectral.AbelianVariety.Biextension
import Canon.Lemmas.ComplementaryLemmas.Spectral.ZeroPairing

/-!
# Existence of a section from an edge

The category of finite pointed sets contracts to its zero object, where a commutative group has the
trivial value.
-/

universe w u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Simplicial SSet InfinityCat

open AlgebraicGeometry.Spectral InfinityFoundations

noncomputable section

namespace ComplementaryLemmas.Spectral.ZeroBiextension

/-- A transformation from the constant functor at the point to a functor `F` of two variables with
values in spaces is a section of the fibration that `F` classifies. -/
theorem exists_section_of_edge {A K : SSet.{w + 1}} {F : A ⟶ (ihom K).obj kanComplexNerve.{w}}
    (e : Edge (diagramVertex (curry (SSet.const kanComplexNerve.point))) (diagramVertex F)) :
    ∃ s, s ≫ classifiedFibration.proj ((β_ A K).hom ≫ uncurry F) = 𝟙 _ := by
  let ε : Δ[1] ⟶ (ihom A).obj ((ihom K).obj kanComplexNerve.{w}) := SSet.yonedaEquiv.symm e.edge
  let G : (A ⊗ K) ⊗ Δ[1] ⟶ kanComplexNerve.{w} :=
    lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _)) ≫ uncurry (uncurry ε)
  have key (i : Fin 2) {H : A ⟶ (ihom K).obj kanComplexNerve.{w}}
      (h : ((ihom A).obj ((ihom K).obj kanComplexNerve.{w})).δ i.rev e.edge = diagramVertex H) :
      lift (𝟙 (A ⊗ K)) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ G =
        (β_ A K).hom ≫ uncurry H := by
    have hi : ε.app _ (stdSimplex.obj₀Equiv.symm i) = diagramVertex H := by
      rw [← Fin.rev_rev i, ← δ_yonedaEquiv_eq_app, Equiv.apply_symm_apply, h]
    rw [← homOfVertex_diagramVertex_eq H, ← hi, homOfVertex_app_eq, uncurry_natural_left]
    rfl
  have h₀ : ι₀ ≫ G = SSet.const kanComplexNerve.point :=
    (key 0 e.src_eq).trans (by rw [uncurry_curry, comp_const])
  have h₁ : ι₁ ≫ G = (β_ A K).hom ≫ uncurry F := key 1 e.tgt_eq
  exact ⟨pullback.lift (𝟙 _) (altSliceUnder.mk G h₀)
    ((Category.id_comp _).trans (h₁.symm.trans (altSliceUnder.mk_forget G h₀).symm)),
    pullback.lift_fst _ _ _⟩

end ComplementaryLemmas.Spectral.ZeroBiextension
