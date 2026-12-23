import Canon.AlgebraicTopology.Quasicategory.Limit
import Canon.AlgebraicTopology.Quasicategory.LimitOfDiagram
import Canon.AlgebraicTopology.Quasicategory.FunctorCategory
import Canon.AlgebraicTopology.Quasicategory.MapSpace
import Canon.AlgebraicTopology.Quasicategory.Operad.Basic
import Canon.AlgebraicTopology.Spectrum.Equivariant.Genuine
import Canon.HigherCat.DualizableCore
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.InftyNCat
import Canon.InfinityCat.Equivalence
import Canon.InfinityCat.FullSubcomplex
import Canon.Lemmas.HigherCat.InftyNCat
import Canon.Lemmas.Quasicategory.MapSpace
import Mathlib.CategoryTheory.Category.ULift

/-!
# Symmetric monoidal objects of a model of (∞,n)-categories

A model of (∞,n)-categories is here a quasicategory `C` with a map `L` to it from the nerve of the
category of complete n-fold Segal spaces that is a localisation at the levelwise weak equivalences
followed by an equivalence.  Objects of `C` play the part of (∞,n)-categories: the objects of an
(∞,n)-category `X` in `C` are the maps to `X` from the image of the point, and a symmetric
monoidal (∞,n)-category in `C` is a special `Γ`-object.

## Main definitions

* `HigherCat.InftyNCat.IsModel L`: `L` presents `C` as a model of (∞,n)-categories.
* `HigherCat.SymmMonoidalObject C`: a special `Γ`-object in `C`.
* `HigherCat.SymmMonoidalObject.objectSpace L D`: the ∞-groupoid of objects of `D`.
* `HigherCat.SymmMonoidalObject.funSpace L hL B D`: the ∞-groupoid of symmetric monoidal functors
  to `D` from the image of a `Γ`-object `B` of complete n-fold Segal spaces.
* `HigherCat.SymmMonoidalObject.fullyDualizableSpace L hL D`: the ∞-groupoid of fully dualizable
  objects of `D`.
* `HigherCat.SymmMonoidalObject.IsEvaluation L hL B D b φ`: `φ` is evaluation at the object `b`.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

namespace HigherCat

/-- The nerve of Segal's category `Γ`, in any universe. -/
abbrev SegalGamma.liftedNerve : SSet.{v} := nerve (AsSmall.{v} SegalGamma)

/-- The vertex `⟨m⟩` of the nerve of `Γ`. -/
def SegalGamma.vertex (m : SegalGamma) : SegalGamma.liftedNerve.{v} _⦋0⦌ :=
  nerveEquiv.symm (AsSmall.up.obj m)

/-- The edge of the nerve of `Γ` of the Segal morphism `γ_β`. -/
def SegalGamma.segalEdge (m : ℕ) (β : Fin m) :
    SSet.Edge (SegalGamma.vertex.{v} m) (SegalGamma.vertex.{v} (1 : ℕ)) :=
  nerve.edgeMk (AsSmall.up.map (SegalGamma.segalMorphism m β))

/-- A symmetric monoidal object of an ∞-category `C`: a special `Γ`-object in `C`. It consists
of a diagram `D` in `C` indexed by the nerve of Segal's category `Γ` such that, for every `m`,
the object `D⟨m⟩` is a product in `C` of `m` copies of `D⟨1⟩`, the projections being the images
of the `m` Segal morphisms: there is a limit cone over the discrete diagram of `m` copies of
`D⟨1⟩` whose apex is `D⟨m⟩` and whose leg at `β` is `D(γ_β)`. When `C` is an ∞-category of
(∞,n)-categories this is a symmetric monoidal (∞,n)-category formed in `C`, and `D⟨1⟩` is the
(∞,n)-category that underlies it.

See more: calaque-scheimbauer-infinity-n-cobordisms p.22
Convention: C is any simplicial set, the source's being the ∞-category of complete n-fold Segal spaces; the Segal maps are asked to exhibit products in C, the model-independent form of being equivalences to the powers. -/
structure SymmMonoidalObject (C : SSet.{v}) where
  /-- The diagram indexed by the nerve of `Γ`. -/
  diagram : SegalGamma.liftedNerve.{v} ⟶ C
  /-- The Segal condition. -/
  segal : ∀ m : ℕ, ∃ c : SSet.ConeOver (SSet.discreteDiagram fun _ : ULift.{v} (Fin m) =>
      diagram.app _ (SegalGamma.vertex (1 : ℕ))),
    SSet.IsLimitOfDiagram _ c ∧ SSet.coneApex c = diagram.app _ (SegalGamma.vertex m) ∧
      ∀ β : Fin m, SSet.edgeOfArrowVertex ((lift (SSet.const
          ((Sigma.ι (fun _ : ULift.{v} (Fin m) => (Δ[0] : SSet.{v})) (ULift.up β)).app _
            (SSet.stdSimplex.obj₀Equiv.symm 0))) (𝟙 _) ≫ (ihom.ev _).app _).app _
              (SSet.coneLegs c)) =
        diagram.app _ (SegalGamma.segalEdge m β).edge

/-- The underlying (∞,n)-category of a symmetric monoidal object: its value at `⟨1⟩`. -/
abbrev SymmMonoidalObject.underlying {C : SSet.{v}} (D : SymmMonoidalObject C) : C _⦋0⦌ :=
  D.diagram.app _ (SegalGamma.vertex (1 : ℕ))

variable {n : ℕ} {C : SSet.{u + 1}} (L : nerve (InftyNCat.{u} n) ⟶ C)

namespace InftyNCat

/-- The map from the point that picks an object. -/
def pick {A : InftyNCat.{u} n} (x : A.obj.Obj) : point n ⟶ A :=
  ObjectProperty.homMk
    { app := fun k => SSet.yonedaEquiv.symm ((A.obj.map (toZero k.unop).op).app _ x)
      naturality := fun k l f => by
        apply SSet.yonedaEquiv.injective
        change _ = SSet.yonedaEquiv (SSet.yonedaEquiv.symm _ ≫ A.obj.map f)
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, ← CategoryTheory.NatTrans.comp_app_apply,
          ← A.obj.map_comp]
        erw [SSet.yonedaEquiv.apply_symm_apply]
        congr 3 }

/-- The map of nerves of a `Γ`-object of complete n-fold Segal spaces: composition of chains of
pointed maps with the functor. -/
def gammaNerveMap (B : SegalGamma ⥤ InftyNCat.{u} n) :
    SegalGamma.liftedNerve.{u + 1} ⟶ nerve (InftyNCat.{u} n) where
  app _ := ↾fun s => s ⋙ AsSmall.down ⋙ B
  naturality _ _ _ := rfl

/-- The image in `C` of a `Γ`-object of complete n-fold Segal spaces. -/
abbrev imageDiagram (B : SegalGamma ⥤ InftyNCat.{u} n) :
    SegalGamma.liftedNerve.{u + 1} ⟶ C :=
  gammaNerveMap B ≫ L

/-- `L` presents `C` as a model of (∞,n)-categories: it is a localisation of the nerve of the
category of complete n-fold Segal spaces at the levelwise weak equivalences, the ∞-category of
complete n-fold Segal spaces, followed by an equivalence of ∞-categories onto `C`. -/
def IsModel : Prop :=
  ∃ (CSS : SSet.NerveLocalization (InftyNCat.{u} n) (levelwiseWeakEquivalences n))
    (e : CSS.obj ⟶ C), InfinityCat.IsEquivalence e ∧ CSS.loc ≫ e = L

/-- The image in `C` of the point. -/
abbrev imagePoint : C _⦋0⦌ :=
  L.app _ (nerveEquiv.symm (point n))

end InftyNCat

namespace SymmMonoidalObject

open InftyNCat

/-- The ∞-groupoid of objects of a symmetric monoidal object `D` of a model `C` of
(∞,n)-categories: the space of maps in `C` from the image of the point to `D⟨1⟩`. It is the
underlying ∞-groupoid, the core, of the (∞,n)-category `D⟨1⟩`: for every complete n-fold Segal space
`X` that presents `D⟨1⟩` it is weakly homotopy equivalent to the level `X_{0,…,0}`, by
`HigherCat.SymmMonoidalObject.exists_isWeakEquivalence_core_objectSpace`.

See more: standard textbooks
Convention: the model is a map L to C from the nerve of the category of complete n-fold Segal spaces, giving C its point; the source's models are quasicategories in which L sends the point to the 0-cell, and there this is the core; for other C or L, outside that domain, it is this mapping space. -/
noncomputable def objectSpace (D : SymmMonoidalObject C) : SSet.{u + 1} :=
  SSet.mapSpace C (imagePoint L) D.underlying

/-- The ∞-groupoid of symmetric monoidal functors to a symmetric monoidal object `D` of a model
`C` of (∞,n)-categories from the image of a symmetric monoidal complete n-fold Segal space `B`:
the mapping space from that image to `D` in the ∞-category of diagrams in `C` indexed by the
nerve of `Γ`, of which the symmetric monoidal objects span a full sub-∞-category. Here `L`
exhibits `C` as the ∞-category of complete n-fold Segal spaces, up to equivalence.

See more: calaque-scheimbauer-infinity-n-cobordisms p.22
Convention: a symmetric monoidal functor is a map in the functor ∞-category, special objects being full; the ∞-category CSSp_n is any localisation at levelwise weak equivalences followed by an equivalence; for a Γ-object B that is not special, outside the source's domain, the value is the same mapping space. -/
noncomputable def funSpace (_hL : IsModel L) (B : SegalGamma ⥤ InftyNCat.{u} n)
    (D : SymmMonoidalObject C) : SSet.{u + 1} :=
  SSet.mapSpace (SSet.Fun SegalGamma.liftedNerve.{u + 1} C)
    (SSet.diagramVertex (imageDiagram L B)) (SSet.diagramVertex D.diagram)

/-- The ∞-groupoid of fully dualizable objects of a symmetric monoidal object `D` of a model `C`
of (∞,n)-categories: the full simplicial subset of the space of objects of `D` on the objects
that are images of fully dualizable objects under symmetric monoidal functors formed in `C`.
Precisely, an object `v`, an arrow from the image of the point to `D⟨1⟩`, is fully dualizable when
there are a symmetric monoidal complete n-fold Segal space `D'`, a fully dualizable object `x` of
`D'` and a symmetric monoidal functor, a natural transformation from the image of `D'` to the
diagram of `D`, such that a 2-simplex exhibits `v` as the composite of the image of the arrow that
picks `x` with the component at `⟨1⟩` of the functor. No presentation of `D` enters. The universal
part of `D` with duals exists, and these are the objects of its essential image:
`FurtherNotions.nonempty_fullyDualizablePart_and_mem_iff`.

See more: lurie-classification-tft-cobordism-hypothesis p.44
See more: lurie-classification-tft-cobordism-hypothesis p.42
See more: schommer-pries-dualizability-low-dimensional p.63
Convention: as in `IsFullyDualizable`, D's part with duals is not constructed; its essential image is taken to be the objects that are, in the model, composites of a fully dualizable object of some symmetric monoidal complete n-fold Segal space with a symmetric monoidal functor from its image into D. -/
noncomputable def fullyDualizableSpace (_hL : IsModel L) (D : SymmMonoidalObject C) :
    (objectSpace L D).Subcomplex :=
  InfinityCat.fullSubcomplex _ {v | ∃ (D' : SegalGamma ⥤ InftyNCat.{u} n)
    (H : SegalGamma.liftedNerve.{u + 1} ⊗ Δ[1] ⟶ C) (x : (D'.obj (1 : ℕ)).obj.Obj)
    (σ : C _⦋2⦌),
      IsSymmetricMonoidalComplete (D' ⋙ ObjectProperty.ι _) ∧
      SSet.ι₀ ≫ H = imageDiagram L D' ∧ SSet.ι₁ ≫ H = D.diagram ∧
      IsFullyDualizable (D' ⋙ ObjectProperty.ι _) x ∧
      C.δ 2 σ = ((nerve.edgeMk (pick x)).map L).edge ∧
      C.δ 0 σ = SSet.yonedaEquiv
        (lift (SSet.const (SegalGamma.vertex (1 : ℕ))) (𝟙 Δ[1]) ≫ H) ∧
      C.δ 1 σ = (SSet.mapSpace.edge (SSet.yonedaEquiv.symm v)).edge}

/-- In a model `C` of (∞,n)-categories a map `φ` from the space of symmetric monoidal functors to
the space of objects is an evaluation at the object `b` of `B⟨1⟩` when it sends a functor `F` to a
composite of the arrow that picks `b` followed by the component of `F` at `⟨1⟩`, coherently in
`F`: there is a family of 2-simplices of `C`, parametrised by the space of functors, whose edges
from `0` to `1` are the image of the arrow that picks `b`, whose edges from `1` to `2` are the
components at `⟨1⟩`, and whose edges from `0` to `2` are `φ`. In an ∞-category composites are
unique up to a contractible choice, so this fixes `φ` up to homotopy.

See more: schommer-pries-dualizability-low-dimensional p.63
See more: ayala-francis-cobordism-hypothesis p.28
Convention: evaluation is taken on underlying ∞-groupoids, in a model that is a localisation of complete n-fold Segal spaces at levelwise weak equivalences followed by an equivalence. -/
def IsEvaluation (hL : IsModel L) (B : SegalGamma ⥤ InftyNCat.{u} n) (D : SymmMonoidalObject C)
    (b : (B.obj (1 : ℕ)).obj.Obj) (φ : funSpace L hL B D ⟶ objectSpace L D) : Prop :=
  ∃ s : Δ[2] ⊗ funSpace L hL B D ⟶ C,
    (SSet.stdSimplex.δ 2 ▷ funSpace L hL B D) ≫ s =
        fst _ _ ≫ SSet.yonedaEquiv.symm ((nerve.edgeMk (pick b)).map L).edge ∧
      (SSet.stdSimplex.δ 0 ▷ funSpace L hL B D) ≫ s =
        SSet.mapSpace.arrows (𝟙 _) ≫
          (lift (SSet.const (SegalGamma.vertex (1 : ℕ))) (𝟙 _) ≫ (ihom.ev _).app C) ∧
      (SSet.stdSimplex.δ 1 ▷ funSpace L hL B D) ≫ s = SSet.mapSpace.arrows φ

end SymmMonoidalObject

end HigherCat
