import Canon.CobordismLow.Structured.Proofs.Semiadditive.Wedge
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Adjoint
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Product
import Mathlib.CategoryTheory.Adjunction.Whiskering

/-!
# Maps out of a diagonal into a special diagram

Let `G` be an injectively fibrant diagram on `Γ × K` whose value at a finite wedge is weakly
equivalent to the product of its values at the members. Then the maps into `G` out of the
diagonal of a diagram `Z` on `Γ^ι × K` are the families of maps out of the restrictions of `Z`
to the axes: the diagonal is right adjoint to the wedge and each axis to a projection.

## Main results

* `CobordismLow.Semiadditive.isWeakEquivalence_lift_precomp_axisToDiag`: the equivalence.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat

namespace CobordismLow.Semiadditive

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [SmallCategory K]
  {G : SegalGamma × K ⥤ SSet.{0}}

variable (ι) in
/-- A diagram is special for wedges over `ι` when its value at a wedge is weakly equivalent to
the product of its values at the members. -/
def IsSpecial (G : SegalGamma × K ⥤ SSet.{0}) : Prop :=
  ∀ X : (ι → SegalGamma) × K,
    Canon.IsWeakEquivalence (Pi.lift fun i ↦ G.map ((wedgeProjAt i K).app X))

variable (ι K) in
/-- Restriction to the diagonal is left adjoint to restriction to wedges. -/
noncomputable abbrev diagAdjunction :
    (Functor.whiskeringLeft (SegalGamma × K) ((ι → SegalGamma) × K) SSet.{0}).obj (diag ι K) ⊣
      (Functor.whiskeringLeft ((ι → SegalGamma) × K) (SegalGamma × K) SSet.{0}).obj
        (wedgeAt ι K) :=
  Adjunction.whiskerLeft SSet.{0} (prodId (wedgeAdjunction ι) K)

/-- Restriction to an axis is left adjoint to restriction along its projection. -/
noncomputable abbrev memberAdjunction (i : ι) (K : Type) [SmallCategory K] :
    (Functor.whiskeringLeft (SegalGamma × K) ((ι → SegalGamma) × K) SSet.{0}).obj (axis i K) ⊣
      (Functor.whiskeringLeft ((ι → SegalGamma) × K) (SegalGamma × K) SSet.{0}).obj (member i K) :=
  Adjunction.whiskerLeft SSet.{0} (prodId (axisAdjunction i) K)

/-- The transpose of a map of diagrams along a restriction, index by index. -/
theorem homEquiv_symm_app {A B : Type} [SmallCategory A] [SmallCategory B] {L : A ⥤ B}
    {R : B ⥤ A} (adj : L ⊣ R) (Z : A ⥤ SSet.{0}) (W : B ⥤ SSet.{0}) (g : Z ⟶ L ⋙ W) (X : B) :
    (((Adjunction.whiskerLeft SSet.{0} adj).homEquiv Z W).symm g).app X =
      g.app (R.obj X) ≫ W.map (adj.counit.app X) := by
  show g.app (R.obj X) ≫ ((Adjunction.whiskerLeft SSet.{0} adj).counit.app W).app X = _
  simp

/-- The map of an axis to the diagonal is the transpose of the projection of its wedge. -/
theorem map_axisToDiag_counit (i : ι) (X : SegalGamma × K) :
    (wedgeAt ι K).map ((axisToDiag i K).app X) ≫
        (prodId (wedgeAdjunction ι) K).counit.app X =
      (wedgeProjAt i K).app ((axis i K).obj X) ≫ (prodId (axisAdjunction i) K).counit.app X := by
  refine Prod.ext ?_ (by simp [axisToDiag, wedgeProjAt])
  show (wedge ι).map ((gammaAxisToDiag i).app X.1) ≫ (wedgeAdjunction ι).counit.app X.1 =
    (wedgeProj i).app _ ≫ (axisAdjunction i).counit.app X.1
  refine ((wedgeAdjunction ι).homEquiv_counit (g := (gammaAxisToDiag i).app X.1)).symm.trans ?_
  exact Equiv.symm_apply_apply _ _

/-- Under the two adjunctions, composition with the projection of wedges is restriction along
the map of an axis to the diagonal. -/
theorem postcomp_wedgeProj_adjointIso (i : ι) (Z : (ι → SegalGamma) × K ⥤ SSet.{0}) :
    Canon.mapSpace.postcomp Z (Functor.whiskerRight (wedgeProjAt i K) G) ≫
        (Canon.mapSpace.adjointIso (memberAdjunction i K) Z G).hom =
      (Canon.mapSpace.adjointIso (diagAdjunction ι K) Z G).hom ≫
        Canon.mapSpace.precomp (Functor.whiskerRight (axisToDiag i K) Z) G := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ NatTrans.ext (funext fun X ↦ ?_)
  obtain ⟨φ, rfl⟩ : ∃ ψ : Z ⋙ tensorRight (SSet.stdSimplex.obj l.unop) ⟶ wedgeAt ι K ⋙ G, ψ = φ :=
    ⟨φ, rfl⟩
  change (((Adjunction.whiskerLeft SSet.{0} (prodId (axisAdjunction i) K)).homEquiv
      (Z ⋙ tensorRight (SSet.stdSimplex.obj l.unop)) G).symm
        (φ ≫ Functor.whiskerRight (wedgeProjAt i K) G)).app X =
    Z.map ((axisToDiag i K).app X) ▷ SSet.stdSimplex.obj l.unop ≫
      (((Adjunction.whiskerLeft SSet.{0} (prodId (wedgeAdjunction ι) K)).homEquiv
        (Z ⋙ tensorRight (SSet.stdSimplex.obj l.unop)) G).symm φ).app X
  rw [homEquiv_symm_app, homEquiv_symm_app]
  refine Eq.trans ?_ (Category.assoc _ _ _)
  rw [show Z.map ((axisToDiag i K).app X) ▷ SSet.stdSimplex.obj l.unop ≫ φ.app _ = φ.app _ ≫
    (wedgeAt ι K ⋙ G).map ((axisToDiag i K).app X) from φ.naturality ((axisToDiag i K).app X),
    NatTrans.comp_app, Functor.whiskerRight_app, Category.assoc, Category.assoc,
    Functor.comp_map, ← G.map_comp, ← G.map_comp, map_axisToDiag_counit]

/-- **Semiadditivity.** Maps out of the diagonal of a diagram into a special injectively fibrant
diagram are the families of maps out of its restrictions to the axes. -/
theorem isWeakEquivalence_lift_precomp_axisToDiag (hG : Canon.IsInjectivelyFibrant G)
    (hs : IsSpecial ι G) (Z : (ι → SegalGamma) × K ⥤ SSet.{0}) :
    Canon.IsWeakEquivalence (Pi.lift fun i ↦
      Canon.mapSpace.precomp (Functor.whiskerRight (axisToDiag i K) Z) G) := by
  let F : ι → ((ι → SegalGamma) × K) ⥤ SSet.{0} := fun i ↦ member i K ⋙ G
  let θ : wedgeAt ι K ⋙ G ⟶ ∏ᶜ F :=
    Pi.lift fun i ↦ Functor.whiskerRight (wedgeProjAt i K) G
  have hF : ∀ i, Canon.IsInjectivelyFibrant (F i) := fun i ↦
    hG.of_adjunction (memberAdjunction i K)
  have hθ : Canon.IsLevelwiseWeakEquivalence θ := fun X ↦ by
    refine (Canon.IsWeakEquivalence.comp_iff_left
      (Canon.IsWeakEquivalence.of_isIso (piObjIso F X).hom)).1 ?_
    refine (congrArg Canon.IsWeakEquivalence ?_).mpr (hs X)
    refine Pi.hom_ext _ _ fun i ↦ ?_
    erw [Category.assoc, piObjIso_hom_comp_π, Pi.lift_π, ← NatTrans.comp_app, Pi.lift_π]
    rfl
  have := Canon.mapSpace.isIso_toPi Z F
  let e := Limits.Pi.map fun i ↦ (Canon.mapSpace.adjointIso (memberAdjunction i K) Z G).hom
  have h : (Canon.mapSpace.adjointIso (diagAdjunction ι K) Z G).hom ≫ (Pi.lift fun i ↦
      Canon.mapSpace.precomp (Functor.whiskerRight (axisToDiag i K) Z) G) =
      Canon.mapSpace.postcomp Z θ ≫ Canon.mapSpace.toPi Z F ≫ e := by
    refine Pi.hom_ext _ _ fun i ↦ ?_
    have h₁ : e ≫ Pi.π _ i =
        Pi.π _ i ≫ (Canon.mapSpace.adjointIso (memberAdjunction i K) Z G).hom := Limits.Pi.map_π _ i
    have h₂ : Canon.mapSpace.postcomp Z θ ≫ Canon.mapSpace.toPi Z F ≫ Pi.π _ i =
        Canon.mapSpace.postcomp Z (Functor.whiskerRight (wedgeProjAt i K) G) :=
      (congrArg (Canon.mapSpace.postcomp Z θ ≫ ·) (Pi.lift_π _ i)).trans
        ((Canon.mapSpace.postcomp_comp Z θ (Pi.π F i)).symm.trans
          (congrArg (Canon.mapSpace.postcomp Z) (Pi.lift_π _ i)))
    rw [Category.assoc, Pi.lift_π, Category.assoc, Category.assoc, h₁]
    erw [← Category.assoc (Canon.mapSpace.toPi Z F), ← Category.assoc, h₂]
    exact (postcomp_wedgeProj_adjointIso i Z).symm
  refine (Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso
    (Canon.mapSpace.adjointIso (diagAdjunction ι K) Z G).hom)).1 ?_
  rw [h]
  exact (Canon.mapSpace.isWeakEquivalence_postcomp_of_levelwise hθ
    (hG.of_adjunction (diagAdjunction ι K)) (Canon.isInjectivelyFibrant_pi hF) Z).comp
    ((Canon.IsWeakEquivalence.of_isIso _).comp
      (Canon.isWeakEquivalence_piMap _ fun i ↦ Canon.IsWeakEquivalence.of_isIso _))

end CobordismLow.Semiadditive
