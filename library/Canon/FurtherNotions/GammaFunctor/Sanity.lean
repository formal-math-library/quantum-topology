import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.FurtherNotions.GammaFunctor
import Canon.FurtherNotions.GammaFunctor
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the symmetric monoidal functors formed in an ∞-category

In the nerve of a category the morphisms of `Γ`-diagrams are the natural transformations.  In a
model of (∞,n)-categories a strict map of symmetric monoidal complete n-fold Segal spaces gives
a symmetric monoidal functor.  Between two commutative monoids the symmetric monoidal functors are
the homomorphisms, up to isomorphism, so that there are two from the natural numbers to `ℤ/2` and
only one back.

## Main results

* `FurtherNotions.GammaFunctorSanity.nonempty_equiv_natTrans`: the case of an ordinary category.
* `FurtherNotions.GammaFunctorSanity.exists_addMonoidHom`: the functors between commutative monoids.
* `FurtherNotions.GammaFunctorSanity.exists_comp`: composites, which are unique up to isomorphism.
* `FurtherNotions.GammaFunctorSanity.bijective_edge`: the ∞-groupoid of symmetric monoidal functors.
-/

namespace FurtherNotions.GammaFunctorSanity

universe v u

open CategoryTheory Simplicial SSet InfinityCat
open HigherCat HigherCat.InftyNCat HigherCat.SymmMonoidalObject

variable {n : ℕ} {C : SSet.{u + 1}} {L : nerve (InftyNCat.{u} n) ⟶ C}

/-- In the nerve of a category the morphisms of `Γ`-diagrams are the natural transformations. -/
theorem nonempty_equiv_natTrans {E : Type v} [SmallCategory E] (F G : AsSmall.{v} SegalGamma ⥤ E) :
    Nonempty (GammaFunctor (nerveMap F) (nerveMap G) ≃ (F ⟶ G)) :=
  (nonempty_natTrans_equiv_edge F G).map Equiv.symm

/-- The symmetric monoidal functors from the image of a symmetric monoidal complete n-fold Segal
space `B` to `D` are the objects of the ∞-groupoid of these functors. -/
theorem bijective_edge (hL : IsModel L) (B : SegalGamma ⥤ InftyNCat.{u} n)
    (D : SymmMonoidalObject C) :
    Function.Bijective fun F : Δ[0] ⟶ funSpace L hL B D =>
      (SSet.mapSpace.edge F : GammaFunctor (imageDiagram L B) D.diagram) :=
  SSet.mapSpace.edge_bijective

/-- A strict map gives a symmetric monoidal functor, whose component at `⟨1⟩` is its image. -/
theorem exists_component_eq {A B : SegalGamma ⥤ InftyNCat.{u} n} (φ : A ⟶ B) :
    ∃ F : GammaFunctor (imageDiagram L A) (imageDiagram L B),
      (component F).edge = ((nerve.edgeMk (φ.app (1 : ℕ))).map L).edge :=
  ⟨imageFunctor L φ, component_imageFunctor_edge L φ⟩

/-- Two symmetric monoidal functors have a composite, which is unique up to isomorphism. -/
theorem exists_comp {C : SSet.{v}} [Quasicategory C] {X Y Z : SegalGamma.liftedNerve.{v} ⟶ C}
    (F : GammaFunctor X Y) (G : GammaFunctor Y Z) :
    ∃ H : GammaFunctor X Z, Nonempty (Edge.CompStruct F G H) ∧
      ∀ H' : GammaFunctor X Z, Nonempty (Edge.CompStruct F G H') →
        Nonempty (Edge.CompStruct H (Edge.id _) H') := by
  obtain ⟨H, h⟩ := exists_compStruct F G
  refine ⟨H, h, fun H' h' => (nonempty_compStruct_id_iff _ _).2 ?_⟩
  rw [TwoCells.nonempty_compStruct_iff] at h h'
  exact h.symm.trans h'

/-- Up to isomorphism the symmetric monoidal functors between two commutative monoids are the
homomorphisms, which give their values on objects. -/
theorem exists_addMonoidHom (hL : IsModel L) (M N : Type u) [AddCommMonoid M] [AddCommMonoid N] :
    ∃ h : GammaFunctor (imageDiagram L (gammaSet.obj (AddCommMonCat.of M) ⋙ discreteObject n))
        (imageDiagram L (gammaSet.obj (AddCommMonCat.of N) ⋙ discreteObject n)) → (M →+ N),
      Function.Surjective h ∧
        (∀ F G, h F = h G ↔ Nonempty (Edge.CompStruct F (Edge.id _) G)) ∧
          ∀ F x, Nonempty (Edge.CompStruct
            (objectEdge L (B := gammaSet.obj (AddCommMonCat.of M) ⋙ discreteObject n)
              fun _ : Fin 1 => x) (component F)
            (objectEdge L (B := gammaSet.obj (AddCommMonCat.of N) ⋙ discreteObject n)
              fun _ : Fin 1 => h F x)) :=
  exists_addMonoidHom_functor hL M N

/-- There are different symmetric monoidal functors from the natural numbers to `ℤ/2`, but all those
from `ℤ/2` to the natural numbers are isomorphic. -/
theorem exists_not_iso_and_forall_iso {C : SSet.{1}} {L : nerve (InftyNCat.{0} n) ⟶ C}
    (hL : IsModel L) :
    (∃ F G : GammaFunctor
        (imageDiagram L (gammaSet.obj (AddCommMonCat.of ℕ) ⋙ discreteObject n))
        (imageDiagram L (gammaSet.obj (AddCommMonCat.of (ZMod 2)) ⋙ discreteObject n)),
      ¬ Nonempty (Edge.CompStruct F (Edge.id _) G)) ∧
    ∀ F G : GammaFunctor
        (imageDiagram L (gammaSet.obj (AddCommMonCat.of (ZMod 2)) ⋙ discreteObject n))
        (imageDiagram L (gammaSet.obj (AddCommMonCat.of ℕ) ⋙ discreteObject n)),
      Nonempty (Edge.CompStruct F (Edge.id _) G) := by
  obtain ⟨h, hs, hi, -⟩ := exists_addMonoidHom hL ℕ (ZMod 2)
  obtain ⟨k, -, ki, -⟩ := exists_addMonoidHom hL (ZMod 2) ℕ
  obtain ⟨F, hF⟩ := hs 0
  obtain ⟨G, hG⟩ := hs (Nat.castAddMonoidHom (ZMod 2))
  refine ⟨⟨F, G, fun e => ?_⟩, fun F G => (ki F G).1 (AddMonoidHom.ext fun x => ?_)⟩
  · have := DFunLike.congr_fun (hF.symm.trans (((hi F G).2 e).trans hG)) 1
    simp at this
  · have (f : ZMod 2 →+ ℕ) : f x = 0 := by
      have := (f.map_add x x).symm.trans
        ((congrArg f (CharTwo.add_self_eq_zero x)).trans f.map_zero)
      omega
    rw [this, this]

end FurtherNotions.GammaFunctorSanity
