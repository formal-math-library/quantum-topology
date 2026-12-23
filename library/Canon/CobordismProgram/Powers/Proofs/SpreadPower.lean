import Canon.CobordismProgram.Powers.Proofs.PointwiseInvertible
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.FunctorSpaces
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.MultiPower

/-!
# Exponentials by simplicial sets spread along a direction

Spreading a simplicial set along a direction at vanishing indices gives a shape the exponential by
which is, in that direction, the power.  So an edge of such an exponential is invertible when its
values at the vertices of the simplicial set are.

## Main definitions and results

* `CobordismProgram.Powers.linePower`: the comparison with the power.
* `CobordismProgram.Powers.isInvertibleEdge_of_exponentialEval`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift toUnit)

namespace CobordismProgram.Powers

open Canon Canon.MultiSimplicialSpace Canon.SimplicialSpace

attribute [local instance] Functor.functorCategoryMonoidalClosed

universe u

variable {n : ℕ} (i : Fin n) (k : MultiSimplex n) (P : SSet.{u}) (U : MultiSimplicialSpace.{u} n)

/-- A simplicial set spread along a direction at vanishing indices. -/
abbrev spreadShape : MultiSimplicialSpace.{u} n :=
  (alongDirection i (fun _ => ⦋0⦌)).obj (discreteSpace P)

variable {P} in
/-- A vertex of a simplicial set, as a point of its spreading. -/
def spreadPoint (p : P _⦋0⦌) : 𝟙_ (MultiSimplicialSpace.{u} n) ⟶ spreadShape i P where
  app b :=
    { app := fun l => ↾fun _ =>
        ((⟨fun j => SimplexCategory.const (b.unop j.1) ⦋0⦌ 0⟩,
            P.map (SimplexCategory.const (b.unop i) ⦋0⦌ 0).op p) :
          ULift.{u} (OtherCoordinates i (fun _ => ⦋0⦌) b.unop) × P.obj (op (b.unop i)))
      naturality := fun _ _ _ => rfl }
  naturality b b' g := by
    refine SSet.hom_ext fun l => ?_
    ext z
    refine Prod.ext (ULift.ext _ _ (funext fun _ => Subsingleton.elim _ _)) ?_
    refine Eq.trans ?_ (P.map_comp_apply _ _ p)
    rfl

variable {U} in
/-- Evaluation of an exponential at a point of the shape. -/
noncomputable def exponentialEval {W : MultiSimplicialSpace.{u} n}
    (a : 𝟙_ (MultiSimplicialSpace.{u} n) ⟶ W) : diagramExp W U ⟶ U :=
  lift (toUnit _ ≫ a) (𝟙 _) ≫ (ihom.ev W).app U

/-- A simplicial set in its spreading, along the direction. -/
def toLine : discreteSpace P ⟶ (spreadShape i P).direction i k where
  app a :=
    { app := fun l => ↾fun x =>
        ((⟨fun j => SimplexCategory.const _ ⦋0⦌ 0⟩,
            P.map (eqToHom (directionFunctor_obj_self a.unop)).op x) :
          ULift.{u} (OtherCoordinates i (fun _ => ⦋0⦌) ((directionFunctor i k).obj a.unop)) ×
            P.obj (op ((directionFunctor i k).obj a.unop i)))
      naturality := fun _ _ _ => rfl }
  naturality a a' g := by
    refine SSet.hom_ext fun l => ?_
    ext x
    refine Prod.ext (ULift.ext _ _ (funext fun _ => Subsingleton.elim _ _)) ?_
    refine ((P.map_comp_apply g _ x).symm.trans (congrArg (fun t => P.map t x) ?_)).trans
      (P.map_comp_apply _ _ x)
    refine Quiver.Hom.unop_inj ?_
    change eqToHom (directionFunctor_obj_self a'.unop) ≫ g.unop =
      (directionFunctor i k).map g.unop i ≫ eqToHom (directionFunctor_obj_self a.unop)
    rw [directionFunctor_map_self]
    simp

/-- An exponential by a spread simplicial set, in the direction, to the power. -/
noncomputable def linePower :
    (MultiSimplicialSpace.direction (diagramExp (spreadShape i P) U) i k) ⟶
      (U.direction i k).power P :=
  curry ((toLine i k P ▷ _) ≫
    Functor.whiskerLeft (directionFunctor i k).op ((ihom.ev (spreadShape i P)).app U))

/-- The product of the spreading at vanishing indices with a spreading. -/
def spreadTensor (S : SimplicialSpace.{u}) :
    (alongDirection i k).obj (discreteSpace P ⊗ S) ⟶
      spreadShape i P ⊗ (alongDirection i k).obj S where
  app b :=
    { app := fun l => ↾fun x =>
        (((⟨fun j => SimplexCategory.const _ ⦋0⦌ 0⟩, x.2.1) :
            ULift.{u} (OtherCoordinates i (fun _ => ⦋0⦌) b.unop) × _), (x.1, x.2.2))
      naturality := fun _ _ _ => rfl }
  naturality b b' g := by
    refine SSet.hom_ext fun l => ?_
    ext x
    exact Prod.ext (Prod.ext (ULift.ext _ _ (funext fun _ => Subsingleton.elim _ _)) rfl) rfl

/-- This product is the spreading of the product. -/
theorem isIso_spreadTensor (S : SimplicialSpace.{u}) : IsIso (spreadTensor i k P S) := by
  refine isIso_of_bijective _ fun b m => ⟨?_, ?_⟩
  · rintro ⟨g, p, s⟩ ⟨g', p', s'⟩ e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    obtain ⟨e₃, e₄⟩ := Prod.ext_iff.1 e₂
    exact Prod.ext e₃ (Prod.ext (Prod.ext_iff.1 e₁).2 e₄)
  · rintro ⟨⟨g₀, p⟩, g, s⟩
    exact ⟨(g, p, s), Prod.ext
      (Prod.ext (ULift.ext _ _ (funext fun _ => Subsingleton.elim _ _)) rfl) rfl⟩

/-- In the direction the exponential by a spread simplicial set is the power. -/
theorem isIso_linePower : IsIso (linePower i k P U) := by
  refine isIso_of_yoneda_map_bijective _ fun S => ?_
  have := isIso_spreadTensor i k P S
  let A := spreadShape i P
  let e : (S ⟶ MultiSimplicialSpace.direction (diagramExp A U) i k) ≃
      (S ⟶ (U.direction i k).power P) :=
    ((alongDirectionHomEquiv i k) S (diagramExp A U)).symm.trans <|
      ((ihom.adjunction A).homEquiv _ _).symm.trans <|
        ((asIso (spreadTensor i k P S)).symm.homCongr (Iso.refl U)).trans <|
          ((alongDirectionHomEquiv i k) (discreteSpace P ⊗ S) U).trans
            ((ihom.adjunction (discreteSpace P)).homEquiv _ _)
  convert e.bijective using 1
  funext u
  refine uncurry_injective ((uncurry_natural_left _ _).trans
    ((congrArg (_ ≫ ·) (uncurry_curry _)).trans (Eq.trans ?_ (uncurry_curry _).symm)))
  refine NatTrans.ext (funext fun a => SSet.hom_ext fun l => ?_)
  ext z
  refine congrArg ((((ihom.ev A).app U).app (op ((directionFunctor i k).obj a.unop))).app l)
    (Prod.ext rfl ?_)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    ((alongDirectionHomEquiv i k S (diagramExp A U)).apply_symm_apply u) a) l) z.2).symm

variable {i k P U}

/-- An edge of an exponential by a spread simplicial set is invertible when its values at the
vertices are. -/
theorem isInvertibleEdge_of_exponentialEval (hF : (U.direction i k).IsDiscretelyFibrant)
    (hS : (U.direction i k).IsSegalSpace)
    (f : ((MultiSimplicialSpace.direction (diagramExp (spreadShape i P) U) i k) _⦋1⦌) _⦋0⦌)
    (h : ∀ p : P _⦋0⦌, (U.direction i k).IsInvertibleEdge
      (((exponentialEval (spreadPoint i p)).app
        (op ((directionFunctor i k).obj ⦋1⦌))).app (op ⦋0⦌) f)) :
    (MultiSimplicialSpace.direction (diagramExp (spreadShape i P) U) i k).IsInvertibleEdge f := by
  have := isIso_linePower i k P U
  let Φ := linePower i k P U
  have hΦ : ((U.direction i k).power P).IsInvertibleEdge ((Φ.app _).app _ f) := by
    refine isInvertibleEdge_power hF hS P _ fun p => ?_
    refine (congrArg (U.direction i k).IsInvertibleEdge ?_).mpr (h p)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (uncurry_curry ((toLine i k P ▷ _) ≫ Functor.whiskerLeft (directionFunctor i k).op
        ((ihom.ev (spreadShape i P)).app U))) (op ⦋1⦌)) (op ⦋0⦌))
      ((P.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op p, f) : P.obj (op ⦋1⦌) × _)).trans ?_
    refine congrArg ((((ihom.ev (spreadShape i P)).app U).app
      (op ((directionFunctor i k).obj ⦋1⦌))).app (op ⦋0⦌)) (Prod.ext (Prod.ext rfl ?_) rfl)
    exact (P.map_comp_apply _ _ p).symm.trans
      (congrArg (fun t => P.map (Quiver.Hom.op t) p) (Subsingleton.elim _ _))
  have := hΦ.map (inv Φ)
  rwa [← NatTrans.comp_app_apply, ← NatTrans.comp_app, IsIso.hom_inv_id] at this

end CobordismProgram.Powers
