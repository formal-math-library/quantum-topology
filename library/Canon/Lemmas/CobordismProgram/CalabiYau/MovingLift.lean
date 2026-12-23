import Canon.Lemmas.CobordismProgram.CalabiYau.MovingFamily
import Canon.Lemmas.CobordismProgram.CalabiYau.TrivialLift
import Canon.Lemmas.HigherCat.TensorComplete

/-!
# Theories with a fixed point moving along the discs

Let a natural transformation be a theory in a target `A`.  In the product of `A` with the spheres
over the round discs it keeps its one-dimensional theory, and the pairing of its values on the
discs with the family of spheres over them is another homotopy fixed point of the rotations over
it, one which moves with the disc.

## Main definitions and results

* `CobordismProgram.movingTarget A R`: the product.
* `CobordismProgram.movingLift α hC`: the lift.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HigherCat HigherBord Bundle

noncomputable section

namespace CobordismProgram

section Congr

variable {D : Type} [SmallCategory D] {F G G₁ G₂ : D ⥤ SSet.{0}} (β : G ⟶ G₁) (γ : G ⟶ G₂)

/-- Two families with one image in a first component have one value at a vertex where the second
component has one value only. -/
theorem evalAt_congr {φ φ' : (coherentNat F G) _⦋0⦌}
    (hφ : (coherentNat.postcomp F β).app _ φ = (coherentNat.postcomp F β).app _ φ') (d : D)
    (hinj : ∀ a b : G.obj d _⦋0⦌, (β.app d).app _ a = (β.app d).app _ b →
      (γ.app d).app _ a = (γ.app d).app _ b → a = b)
    (h₂ : Subsingleton (G₂.obj d _⦋0⦌)) (x : F.obj d _⦋0⦌) :
    (coherentNat.evalAt (G := G) d x).app _ φ = (coherentNat.evalAt (G := G) d x).app _ φ' := by
  have e := fun ψ => congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) ψ)
    (coherentNat.postcomp_evalAt β d x)
  refine hinj _ _ ?_ (h₂.elim _ _)
  exact (e φ).symm.trans ((congrArg ((coherentNat.evalAt (G := G₁) d x).app _) hφ).trans (e φ'))

/-- The same for the paths along an arrow, when the second component has one edge only. -/
theorem pathMap_evalEdge_congr {φ φ' : (coherentNat F G) _⦋0⦌}
    (hφ : (coherentNat.postcomp F β).app _ φ = (coherentNat.postcomp F β).app _ φ') {d d' : D}
    (f : d ⟶ d')
    (hinj : ∀ a b : G.obj d' _⦋1⦌, (β.app d').app _ a = (β.app d').app _ b →
      (γ.app d').app _ a = (γ.app d').app _ b → a = b)
    (h₂ : Subsingleton (G₂.obj d' _⦋1⦌)) (x : F.obj d _⦋0⦌) :
    pathMap ((evalEdge (G := G) f x).app _ φ) = pathMap ((evalEdge (G := G) f x).app _ φ') := by
  apply SSet.yonedaEquiv.injective
  refine hinj _ _ ?_ (h₂.elim _ _)
  exact congrArg (fun ψ : (coherentNat F G₁) _⦋0⦌ =>
    SSet.yonedaEquiv (pathMap ((evalEdge (G := G₁) f x).app _ ψ))) hφ

end Congr

variable (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)) (R : SSet.{0})

/-- The product of `A` with the spheres over `R`. -/
abbrev movingTarget : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1) :=
  A ⊗ sphereGammaTarget R

/-- The zero map into the spheres. -/
def zeroIntoSpheres : A ⟶ sphereGammaTarget R where
  app m :=
    { app := fun _ => SSet.const fun _ => 0
      naturality := fun _ _ _ => rfl }
  naturality m m' f := NatTrans.ext (funext fun _ => NatTrans.ext (funext fun L =>
    ConcreteCategory.hom_ext _ _ fun _ => by
      funext j
      show (0 : (sphereChains R).obj L) = gammaPush f.hom.toFun (fun _ => 0) j
      simp [gammaPush]))

/-- `A` inside the product. -/
def movingSection : A ⟶ movingTarget A R :=
  lift (𝟙 _) (zeroIntoSpheres A R)

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

variable {A} {E} {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}

/-- A family in a product with its second component replaced. -/
def replaceSecond (Φ : (cellFamilies E (A ⊗ B)) _⦋0⦌) (ψ : (cellFamilies E B) _⦋0⦌) :
    (cellFamilies E (A ⊗ B)) _⦋0⦌ :=
  let p₁ : unitalCellIndex ⋙ Functor.uncurry.obj (A ⊗ B) ⟶
      unitalCellIndex ⋙ Functor.uncurry.obj A :=
    Functor.whiskerLeft unitalCellIndex (Functor.uncurry.map (fst _ _))
  let base := (coherentNat.postcomp _ p₁).app _ Φ
  ⟨fun n σ => lift (base.1 n σ) (ψ.1 n σ), fun k n θ σ => by
    refine NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun a => ?_)
    exact Prod.ext (congrArg (fun t => (ConcreteCategory.hom (t.app L)) a) (base.2 k n θ σ))
      (congrArg (fun t => (ConcreteCategory.hom (t.app L)) a) (ψ.2 k n θ σ))⟩

/-- A simplex of a product is given by its two components. -/
theorem tensor_component_ext {d : SegalGamma × (Fin (1 + 1) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (a b : ((Functor.uncurry.obj (A ⊗ B)).obj d).obj L)
    (h₁ : ((Functor.uncurry.map (fst A B)).app d).app L a =
      ((Functor.uncurry.map (fst A B)).app d).app L b)
    (h₂ : ((Functor.uncurry.map (snd A B)).app d).app L a =
      ((Functor.uncurry.map (snd A B)).app d).app L b) : a = b :=
  Prod.ext h₁ h₂

/-- Replacing the second component keeps the first. -/
theorem postcomp_fst_replaceSecond (Φ : (cellFamilies E (A ⊗ B)) _⦋0⦌)
    (ψ : (cellFamilies E B) _⦋0⦌) :
    (coherentNat.postcomp _ (Functor.whiskerLeft unitalCellIndex
        (Functor.uncurry.map (fst A B)))).app _ (replaceSecond Φ ψ) =
      (coherentNat.postcomp _ (Functor.whiskerLeft unitalCellIndex
        (Functor.uncurry.map (fst A B)))).app _ Φ :=
  Subtype.ext (funext fun _ => funext fun _ => NatTrans.ext (funext fun _ =>
    ConcreteCategory.hom_ext _ _ fun _ => rfl))

variable (α : ncPart E ⟶ A)

/-- The theory in the product. -/
def movingTheory :
    (symmMonoidalFun (ncPart E) (movingTarget A (roundDiscs E : SSet.{0}))).core _⦋0⦌ :=
  symmMonoidalFun.ofNatTrans
    (α ≫ movingSection A (roundDiscs E : SSet.{0}))

/-- The values of the theory on the discs, each paired with its sphere. -/
def movingFamily : (cellFamilies E (movingTarget A (roundDiscs E : SSet.{0}))) _⦋0⦌ :=
  replaceSecond ((discValues E (movingTarget A (roundDiscs E : SSet.{0}))).app _ (movingTheory α))
    (movingSpheres (roundDiscs E : SSet.{0}))

/-- Over the top and over the bottom it has the values of the theory. -/
theorem cellFace_movingFamily (j : Fin 2) :
    (cellFace E (movingTarget A (roundDiscs E : SSet.{0})) j).app _ (movingFamily α) =
      (theoryFace E (movingTarget A (roundDiscs E : SSet.{0})) j).app _
        ((theoryRestrict E (movingTarget A (roundDiscs E : SSet.{0}))).app _ (movingTheory α)) := by
  refine Eq.trans ?_ (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌)))
    (movingTheory α)) (discValues_cellFace E (movingTarget A (roundDiscs E : SSet.{0})) j))
  show (coherentNat.postcomp _ _).app _ ((coherentNat.reindex _ _ _).app _ _) =
    (coherentNat.postcomp _ _).app _ ((coherentNat.reindex _ _ _).app _
      ((discValues E _).app _ (movingTheory α)))
  refine congrArg _ (Subtype.ext (funext fun n => funext fun τ => ?_))
  refine NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun a => ?_)
  refine Prod.ext ?_ ?_
  · rfl
  · exact movingSpheres_boundary (roundDiscs E : SSet.{0}) j τ a

/-- The lift: the theory, and its values on the discs moving with their spheres. -/
def movingLift (hC : IsSymmetricMonoidalComplete (movingTarget A (roundDiscs E : SSet.{0}))) :
    (circleLifts E (movingTarget A (roundDiscs E : SSet.{0})) hC) _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift
    (SSet.yonedaEquiv.symm (movingFamily α))
    (SSet.yonedaEquiv.symm
      ((theoryRestrict E (movingTarget A (roundDiscs E : SSet.{0}))).app _ (movingTheory α)))
    (by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact Prod.ext (cellFace_movingFamily α 0) (cellFace_movingFamily α 1)))

variable (hC : IsSymmetricMonoidalComplete (movingTarget A (roundDiscs E : SSet.{0})))

/-- The family of the lift. -/
theorem movingLift_family :
    (circleLifts.family E (movingTarget A (roundDiscs E : SSet.{0})) hC).app _ (movingLift α hC) =
      movingFamily α := by
  exact (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ _)).trans (Equiv.apply_symm_apply _ _))

/-- The theory of the lift. -/
theorem movingLift_theory :
    (circleLifts.theory E (movingTarget A (roundDiscs E : SSet.{0})) hC).app _ (movingLift α hC) =
      (theoryRestrict E (movingTarget A (roundDiscs E : SSet.{0}))).app _ (movingTheory α) := by
  exact (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (pullback.lift_snd _ _ _)).trans (Equiv.apply_symm_apply _ _))

end CobordismProgram
