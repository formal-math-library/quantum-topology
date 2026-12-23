import Canon.CobordismLow.DimensionOne
import Canon.CobordismLow.DimensionOne.Proofs.Local.Evaluation
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.Base
import Canon.Other.Proofs.HigherCategory.Quasicategory.OverVertex

/-!
# Good pairings

A coherent transformation out of the diagram of a pairing is a strict one into the cobar
construction: an object `T` over `⟨2⟩`, a point over `⟨0⟩` and an arrow from the fold of `T` to
the unit, with exact ends.  It is good when its first object `x` is dualizable and its arrow is
universal: every arrow to the unit from the fold of an object over `⟨2⟩` with first part
isomorphic to `x` factors uniquely through it over that isomorphism.  No choice of a monoidal
structure enters the definition.

## Main definitions

* `CobordismLow.DimensionOne.IsUniversalArrow`: universality of an arrow out of a fold.
* `CobordismLow.DimensionOne.pairingHom`: the arrow of a pairing in the homotopy category.
* `CobordismLow.DimensionOne.IsGoodPairing`, `goodPairings`: the good pairings.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open Canon (mapSpace)

namespace CobordismLow.DimensionOne

open Local

/-- An arrow from the fold of an object over `⟨2⟩` is universal when every arrow to its target
from the fold of an object whose first part is identified with that of the given one factors
through it, over the identification, exactly once. -/
def IsUniversalArrow (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1)
    {T : hoCat (A.obj (2 : ℕ))} {U : hoCat (A.obj (1 : ℕ))}
    (f : (hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![1, 1]))).obj T ⟶ U) : Prop :=
  ∀ (S : hoCat (A.obj (2 : ℕ)))
    (j : (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).obj S ≅
      (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).obj T)
    (g : (hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![1, 1]))).obj S ⟶ U),
    ∃! Φ : S ⟶ T, (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).map Φ = j.hom ∧
      (hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![1, 1]))).map Φ ≫ f = g

/-- The functor on Segal's category of a diagram. -/
abbrev levelsOf (G : Diagram) : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1 :=
  Functor.curry.obj G

/-- The arrow of indices identifying the two ways to write the arrows at a label. -/
def arrowLevel : Index.mk 1 1 ⟶
    (((1 : ℕ) : SegalGamma), op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))) :=
  (𝟙 _, Quiver.Hom.op fun i => Fin.cases
    (motive := fun i => (consFunctor 0).obj (⦋1⦌, zeroIndex 0) i ⟶ ⦋1⦌) (𝟙 _)
    (fun i => i.elim0) i)

/-- The index of the objects at a label, as it occurs in the slice at zero. -/
abbrev objectsIndex (m : ℕ) : Index :=
  ((m : SegalGamma), op ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)))

/-- The arrow of indices identifying the two ways to write the objects at a label. -/
def objectsLevel (m : ℕ) : Index.mk m 0 ⟶ objectsIndex m :=
  (𝟙 _, (toZero _).op)

/-- A vertex of the interval, as an arrow of indices. -/
def vertexLevel (j : Fin 2) :
    ((((1 : ℕ) : SegalGamma), op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))) : Index) ⟶
      ((((1 : ℕ) : SegalGamma), op ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))) : Index) :=
  (𝟙 _, ((consFunctor 0).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ j, 𝟙 (zeroIndex 0)) :
    ((⦋0⦌, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶
      (⦋1⦌, zeroIndex 0))).op)

/-- Taking an end commutes with the two ways to write arrows at a label. -/
theorem arrowLevel_comp_vertexLevel (i : Fin 2) (j : Fin 2) (hij : j = i.succAbove 0) :
    arrowLevel ≫ vertexLevel j = endArrow i ≫ objectsLevel 1 := by
  subst hij
  refine Prod.ext rfl (Quiver.Hom.unop_inj (funext fun k => ?_))
  refine Fin.cases ?_ (fun k => k.elim0) k
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun c => ?_))
  obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) c 0
  rfl

variable {G : Diagram} (p : (mapSpace dualBase G) _⦋0⦌)

/-- The two points of a pairing. -/
noncomputable def pairingPoints : (G.obj (Index.mk 2 0)) _⦋0⦌ :=
  (Canon.mapSpace.precomp dualBase.points G ≫ (Canon.mapSpace.evalCorep _ G).hom).app _ p

/-- The point over `⟨0⟩` of a pairing. -/
noncomputable def pairingUnit : (G.obj (Index.mk 0 0)) _⦋0⦌ :=
  (Canon.mapSpace.precomp dualBase.unit G ≫ (Canon.mapSpace.evalCorep _ G).hom).app _ p

/-- The arrow of a pairing. -/
noncomputable def pairingArrow : (G.obj (Index.mk 1 1)) _⦋0⦌ :=
  (Canon.mapSpace.precomp dualBase.arrow G ≫ (Canon.mapSpace.evalCorep _ G).hom).app _ p

/-- Taking the values of two compatible restrictions at their common index gives equal maps. -/
theorem precomp_evalCorep_map_eq {X : Diagram} {d₁ d₂ d : Index} {f₁ : corep d₁ ⟶ X}
    {f₂ : corep d₂ ⟶ X} (u₁ : d₁ ⟶ d) (u₂ : d₂ ⟶ d) (h : corepMap u₁ ≫ f₁ = corepMap u₂ ≫ f₂) :
    (Canon.mapSpace.precomp f₁ G ≫ (Canon.mapSpace.evalCorep d₁ G).hom) ≫ G.map u₁ =
      (Canon.mapSpace.precomp f₂ G ≫ (Canon.mapSpace.evalCorep d₂ G).hom) ≫ G.map u₂ := by
  have key : ∀ {d' : Index} (u : d' ⟶ d) (f : corep d' ⟶ X),
      (Canon.mapSpace.precomp f G ≫ (Canon.mapSpace.evalCorep d' G).hom) ≫ G.map u =
        Canon.mapSpace.precomp (corepMap u ≫ f) G ≫ (Canon.mapSpace.evalCorep d G).hom :=
    fun u f => by
      refine (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (Canon.mapSpace.precomp_corepMap u G).symm).trans ?_)
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (Canon.mapSpace.precomp_comp _ _ G).symm)
  rw [key, key, h]

/-- The values of two compatible restrictions have equal images. -/
theorem map_evalCorep_eq {X : Diagram} {d₁ d₂ d : Index} {f₁ : corep d₁ ⟶ X} {f₂ : corep d₂ ⟶ X}
    (u₁ : d₁ ⟶ d) (u₂ : d₂ ⟶ d) (h : corepMap u₁ ≫ f₁ = corepMap u₂ ≫ f₂)
    (z : (mapSpace X G) _⦋0⦌) :
    (G.map u₁).app _ ((Canon.mapSpace.precomp f₁ G ≫
        (Canon.mapSpace.evalCorep d₁ G).hom).app _ z) =
      (G.map u₂).app _ ((Canon.mapSpace.precomp f₂ G ≫
        (Canon.mapSpace.evalCorep d₂ G).hom).app _ z) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (precomp_evalCorep_map_eq u₁ u₂ h) (op ⦋0⦌)) z

/-- The arrow starts at the fold of the points. -/
theorem map_endArrow_one_pairingArrow :
    (G.map (endArrow 1)).app _ (pairingArrow p) = (G.map foldTwo).app _ (pairingPoints p) :=
  map_evalCorep_eq _ _ dualBase.source_arrow p

/-- The arrow ends at the unit. -/
theorem map_endArrow_zero_pairingArrow :
    (G.map (endArrow 0)).app _ (pairingArrow p) = (G.map unitArrow).app _ (pairingUnit p) :=
  map_evalCorep_eq _ _ dualBase.target_arrow p

/-- An arrow at a label, as an edge of the levels. -/
noncomputable def levelEdge (e : (G.obj (Index.mk 1 1)) _⦋0⦌) :
    (((levelsOf G).obj (1 : ℕ)).zeroSlice _⦋1⦌) _⦋0⦌ :=
  (G.map arrowLevel).app _ e

/-- The ends of the edge of an arrow are the objects at its ends. -/
theorem vertex_levelEdge (e : (G.obj (Index.mk 1 1)) _⦋0⦌) (i j : Fin 2)
    (hij : j = i.succAbove 0) :
    (((levelsOf G).obj (1 : ℕ)).zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌)
        (levelEdge e) =
      ((levelsOf G).obj (1 : ℕ)).objZero ((G.map (endArrow i)).app _ e) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (G.map_comp _ _) _) e).symm.trans
    ((congrArg (fun u => (G.map u).app (op ⦋0⦌) e) (arrowLevel_comp_vertexLevel i j hij)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (G.map_comp _ _) _) e))

/-- The arrow of a pairing in the homotopy category, from the fold of its points to the unit. -/
noncomputable def pairingHom :
    (hoCat.map ((levelsOf G).map (SegalGamma.ofFun (m' := 1) ![1, 1]))).obj
        (hoCat.mk (X := (levelsOf G).obj (2 : ℕ)) (pairingPoints p)) ⟶
      (hoCat.map ((levelsOf G).map (SegalGamma.ofFun (m' := 1) ![]))).obj
        (hoCat.mk (X := (levelsOf G).obj (0 : ℕ)) (pairingUnit p)) :=
  hoCat.homOfEdge (X := (levelsOf G).obj (1 : ℕ)) (levelEdge (pairingArrow p))
    ((vertex_levelEdge _ 1 0 rfl).trans
      (congrArg _ (map_endArrow_one_pairingArrow p)))
    ((vertex_levelEdge _ 0 1 rfl).trans
      (congrArg _ (map_endArrow_zero_pairingArrow p)))

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}

/-- A pairing in `C` is good when its positive object is dualizable and its arrow is universal. -/
def IsGoodPairing (hC : IsSymmetricMonoidalComplete C)
    (Z : (coherentNat dualBase (Functor.uncurry.obj C)) _⦋0⦌) : Prop :=
  IsDualizable hC.1 ((coherentNat.evalAt (G := Functor.uncurry.obj C) (Index.mk 1 0)
      dualBase.positive).app (op ⦋0⦌) Z) ∧
    IsUniversalArrow (levelsOf (model C))
      (pairingHom ((Bridge.coherentNatIso dualBase (Functor.uncurry.obj C)).hom.app _ Z))

/-- The simplices of pairings all of whose vertices are good. -/
noncomputable def goodPairings (hC : IsSymmetricMonoidalComplete C) :
    (coherentNat dualBase (Functor.uncurry.obj C)).Subcomplex :=
  SSet.fullSubcomplex_o _ (IsGoodPairing hC)

end CobordismLow.DimensionOne
