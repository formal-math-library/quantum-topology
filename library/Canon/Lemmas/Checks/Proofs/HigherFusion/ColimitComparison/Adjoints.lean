import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.ColimitClause
import Canon.Lemmas.Checks.Proofs.HigherFusion.ColimitComparison.Restriction

/-!
# Universality relative to right adjoints

Every diagram on the chains of a category is universal relative to its restriction along a right
adjoint functor. Hence a transformation that is constant on a diagram and at a terminal object has
ends that are universal relative to the diagram together.

## Main results

* `Checks.ColimitComparison.isColimitCocone_of_adjoint`
* `Checks.ColimitComparison.isColimitCocone_end_iff`
-/

noncomputable section

open CategoryTheory Limits HigherCat HigherFusion HigherFusion.SplitColimits

namespace Checks.ColimitComparison

section Adjunctions

variable (A B : Type) [SmallCategory A] [SmallCategory B]

/-- The final end of the product with the interval is right adjoint to the projection. -/
def fstAdjunction : CategoryTheory.Prod.fst B (Fin 2) ⊣ CategoryTheory.Prod.sectL B (1 : Fin 2) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun x _ =>
        { toFun := fun f => (f, homOfLE (Fin.le_last x.2))
          invFun := fun f => f.1
          left_inv := fun _ => rfl
          right_inv := fun _ => Prod.ext rfl (Subsingleton.elim _ _) }
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => Prod.ext rfl (Subsingleton.elim _ _) }

/-- The projection from the product with the interval is right adjoint to the initial end. -/
def sectLAdjunction : CategoryTheory.Prod.sectL A (0 : Fin 2) ⊣ CategoryTheory.Prod.fst A (Fin 2) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ x =>
        { toFun := fun f => f.1
          invFun := fun f => (f, homOfLE (Fin.zero_le x.2))
          left_inv := fun _ => Prod.ext rfl (Subsingleton.elim _ _)
          right_inv := fun _ => rfl }
      homEquiv_naturality_left_symm := fun _ _ => Prod.ext rfl (Subsingleton.elim _ _)
      homEquiv_naturality_right := fun _ _ => rfl }

variable {A B}

/-- A terminal object is right adjoint to the functor to the point. -/
def terminalAdjunction {t : B} (ht : IsTerminal t) :
    Functor.star B ⊣ Functor.fromPUnit.{0} t :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun b _ =>
        { toFun := fun _ => ht.from b
          invFun := fun _ => eqToHom (Subsingleton.elim _ _)
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => ht.hom_ext _ _ }
      homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ => ht.hom_ext _ _ }

/-- The product of an adjunction with the interval. -/
def prodAdjunction {L : B ⥤ A} {u : A ⥤ B} (adj : L ⊣ u) :
    L.prod (𝟭 (Fin 2)) ⊣ u.prod (𝟭 (Fin 2)) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun x y => Equiv.prodCongr (adj.homEquiv x.1 y.1) (Equiv.refl _)
      homEquiv_naturality_left_symm := fun _ _ =>
        Prod.ext (adj.homEquiv_naturality_left_symm _ _) rfl
      homEquiv_naturality_right := fun _ _ =>
        Prod.ext (adj.homEquiv_naturality_right _ _) rfl }

end Adjunctions

open Canon HigherFusion.Condensation

variable {Y : NUpleSimplicialSpace.{0} 2} (hY : IsCompleteNFoldSegal Y) {A B : Type}
  [SmallCategory A] [SmallCategory B]

include hY

/-- **Every diagram is universal relative to its restriction along a right adjoint.** -/
theorem isColimitCocone_of_adjoint {L : B ⥤ A} {u : A ⥤ B} (adj : L ⊣ u)
    (c : CoherentMap (chainShape B) Y) : IsColimitCocone (chainShapeMap u) c := by
  obtain ⟨-, hG⟩ := canon_isCompleteNFoldSegalSpace_replacement hY
  obtain ⟨ĉ, hĉ⟩ := mapSpace.ofHom_surjective (vertexImage c)
  exact isDwyerKanEquivalence_restriction hY (chainShapeMap u) c ĉ (congrArg _ hĉ)
    fun q k => isWeakEquivalence_restrictOver_adjoint
      (isRightFibration_arrowSource q hG (isNUpleSegalSpace_replacement hY)) hG adj _

/-- A diagram on a product with the interval that does not depend on the interval is universal
relative to both ends. -/
theorem isColimitCocone_const (D : CoherentMap (chainShape A) Y) (v : Fin 2) :
    IsColimitCocone (chainShapeMap (CategoryTheory.Prod.sectL A v))
      (pull (chainShapeMap (CategoryTheory.Prod.fst A (Fin 2))) D) := by
  refine (isColimitCocone_comp_iff_of_left hY
    (isColimitCocone_of_adjoint hY (sectLAdjunction A) D) _).1 ?_
  rw [← chainShapeMap_comp]
  exact isColimitCocone_of_adjoint hY Adjunction.id D

/-- **The ends of a transformation that is constant on a diagram and at a terminal object are
universal relative to the diagram together.** -/
theorem isColimitCocone_end_iff {t : B} (ht : IsTerminal t) (F : A ⥤ B)
    (M : CoherentMap (chainShape (B × Fin 2)) Y) (D : CoherentMap (chainShape A) Y)
    (hD : SSet.π₀.mk (pull (chainShapeMap (F.prod (𝟭 (Fin 2)))) M) =
      SSet.π₀.mk (pull (chainShapeMap (CategoryTheory.Prod.fst A (Fin 2))) D))
    (x : CoherentMap (chainShape (Discrete PUnit.{1})) Y)
    (hx : SSet.π₀.mk (pull (chainShapeMap ((Functor.fromPUnit.{0} t).prod (𝟭 (Fin 2)))) M) =
      SSet.π₀.mk (pull (chainShapeMap (CategoryTheory.Prod.fst _ (Fin 2))) x)) :
    IsColimitCocone (chainShapeMap F) (pull (chainShapeMap (CategoryTheory.Prod.sectL B 0)) M) ↔
      IsColimitCocone (chainShapeMap F)
        (pull (chainShapeMap (CategoryTheory.Prod.sectL B 1)) M) := by
  have key : ∀ v : Fin 2, IsColimitCocone (chainShapeMap (CategoryTheory.Prod.sectL B v)) M →
      (IsColimitCocone (chainShapeMap F)
        (pull (chainShapeMap (CategoryTheory.Prod.sectL B v)) M) ↔
          IsColimitCocone (chainShapeMap (F.prod (𝟭 (Fin 2)))) M) := fun v hv => by
    rw [← isColimitCocone_comp_iff_of_left hY hv, ← chainShapeMap_comp]
    have h : IsColimitCocone (chainShapeMap (CategoryTheory.Prod.sectL A v))
        (pull (chainShapeMap (F.prod (𝟭 (Fin 2)))) M) :=
      (isColimitCocone_iff_of_π₀ hY _ hD).2 (isColimitCocone_const hY D v)
    rw [← isColimitCocone_comp_iff_of_right hY h, ← chainShapeMap_comp]
    rfl
  have h₁ : IsColimitCocone (chainShapeMap (CategoryTheory.Prod.sectL B 1)) M :=
    isColimitCocone_of_adjoint hY (fstAdjunction B) M
  have h₀ : IsColimitCocone (chainShapeMap (CategoryTheory.Prod.sectL B 0)) M := by
    have h := isColimitCocone_of_adjoint hY (terminalAdjunction ht)
      (pull (chainShapeMap (CategoryTheory.Prod.sectL B 0)) M)
    rw [← isColimitCocone_comp_iff_of_right hY h, ← chainShapeMap_comp]
    have h' := isColimitCocone_of_adjoint hY (prodAdjunction (terminalAdjunction ht)) M
    have := (isColimitCocone_comp_iff_of_left hY h' (chainShapeMap
      (CategoryTheory.Prod.sectL (Discrete PUnit.{1}) (0 : Fin 2)))).2
        ((isColimitCocone_iff_of_π₀ hY _ hx).2 (isColimitCocone_const hY x 0))
    rw [← chainShapeMap_comp] at this
    exact this
  rw [key 0 h₀, key 1 h₁]

end Checks.ColimitComparison
