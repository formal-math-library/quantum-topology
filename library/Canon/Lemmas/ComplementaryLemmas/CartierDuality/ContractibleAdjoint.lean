import Canon.InfinityCat.UnitTransformation
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.Monadicity.FinalObjects
import Canon.Lemmas.InfinityCat.SpacesPoint
import Canon.Lemmas.InfinityCat.ZeroStableCategory

/-!
# Adjoints of a final object

A functor from the one-point category to `C` that names a final object is right adjoint to the
functor from `C` to the one-point category.

## Main results

* `ComplementaryLemmas.isLeftAdjoint_of_isTerminal`
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial SSet InfinityCat

namespace ComplementaryLemmas

/-- Maps between contractible Kan complexes are homotopy equivalences. -/
theorem isHomotopyEquivalence_of_contractible {A B : SSet.{u}} (hA : trivialFibrations (toUnit A))
    (hB : trivialFibrations (toUnit B)) (f : A ⟶ B) :
    InfinityFoundations.IsHomotopyEquivalence f := by
  have key {M N : SSet.{u}} (hN : trivialFibrations (toUnit N)) (f g : M ⟶ N) :
      Nonempty (SSet.Homotopy f g) := by
    obtain ⟨H, h₀, h₁, -, -⟩ := TangleGeneral.exists_homotopy_of_rlp_monomorphisms
      (w := toUnit N) hN (⊥ : M.Subcomplex).ι f g
      (SSet.Subcomplex.isInitialBot.hom_ext _ _) (toUnit_unique _ _)
    exact ⟨{ h := H, h₀ := h₀, h₁ := h₁
             rel := by ext n ⟨⟨x, hx⟩, t⟩; exact hx.elim }⟩
  have := hA (⊥ : B.Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (SSet.Subcomplex.isInitialBot.to A) (⊥ : B.Subcomplex).ι (toUnit A) (toUnit B) :=
    ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  exact ⟨sq.lift, key hA _ _, key hB _ _⟩

/-- **A functor from the one-point category that names a final object is a right adjoint.** -/
theorem isLeftAdjoint_of_isTerminal {C D : SSet.{u}} [Quasicategory C] (hD : IsTerminal D)
    (F : C ⟶ D) (G : D ⟶ C) {d : D _⦋0⦌} (hG : IsHomTerminal C (G.app _ d)) :
    IsLeftAdjoint F G := by
  have hd (y : D _⦋0⦌) : y = d := SSet.yonedaEquiv.symm.injective (hD.hom_ext _ _)
  obtain ⟨H, h₀, h₁, -⟩ := ((isStronglyFinal_iff_isHomTerminal _).2 hG).exists_contraction
  have h₁' : ι₁ ≫ H = F ≫ G := by rw [hD.hom_ext F (SSet.const d), SSet.const_comp, h₁]
  refine ⟨H, h₀, h₁', fun x => ?_⟩
  let e : Edge x (G.app _ (F.app _ x)) := MapEdge.component H h₀ h₁' x
  refine ⟨e, rfl, fun y => ?_⟩
  obtain ⟨φ, hφ⟩ := exists_isComparisonMap e y
  exact ⟨φ, hφ, isHomotopyEquivalence_of_contractible ((isZeroVertex_of_isTerminal hD _).1 y)
    (by rw [hd y]; exact hG x) φ⟩

end ComplementaryLemmas
