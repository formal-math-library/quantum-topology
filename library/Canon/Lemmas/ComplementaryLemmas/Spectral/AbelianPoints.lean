import Canon.Lemmas.ComplementaryLemmas.Quasicategory.ZeroMaps
import Canon.Lemmas.ComplementaryLemmas.Spectral.FunctorOfPoints
import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.SSet.NerveRightKanExtension

/-!
# The points of a strict abelian variety over an algebra

The points of a strict abelian variety over one algebra are an abelian group in spaces: a lattice
goes to the points of the value there, and the functor of points preserves products.

See more: Lurie, *Elliptic cohomology I*, Remark 1.5.4.

## Main definitions

* `ComplementaryLemmas.exchange`: the two variables of a functor exchanged.

## Main results

* `ComplementaryLemmas.homOfVertex_toAbelianGroups_exchange`: the group of points over one algebra.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed InfinityCat

noncomputable section

namespace ComplementaryLemmas

section exchange

variable {K L E T : SSet.{u}}

/-- A family of functors of two variables, with the first variable taken out: `(k, t)` goes to
`l ↦ f(t)(l)(k)`. -/
def exchange (f : T ⟶ (ihom L).obj ((ihom K).obj E)) : K ⊗ T ⟶ (ihom L).obj E :=
  curry (lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)) ≫ uncurry (uncurry f))

/-- The functor at a pair of objects is the functor of the second, evaluated at the first. -/
theorem homOfVertex_exchange (f : T ⟶ (ihom L).obj ((ihom K).obj E)) (t : (K ⊗ T) _⦋0⦌) :
    homOfVertex ((exchange f).app _ t) =
      homOfVertex (f.app _ ((snd K T).app _ t)) ≫ SSet.evalAt E ((fst K T).app _ t) := by
  have e : homOfVertex (f.app _ ((snd K T).app _ t)) =
      lift (𝟙 L) (SSet.const ((snd K T).app _ t)) ≫ uncurry f := by
    rw [← SSet.homOfVertex_curry_app, curry_uncurry]
  rw [exchange, homOfVertex_curry_app, comp_evalAt, e, uncurry_natural_left, ← Category.assoc,
    ← Category.assoc]
  congr 1

end exchange

/-- **The group of points over one algebra**: the lattice `Λ` goes to the points of the value at
`Λ`. -/
theorem homOfVertex_toAbelianGroups_exchange {K T : SSet.{u + 1}}
    (f : T ⟶ (ihom (nerve AbLattice.{u}ᵒᵖ)).obj ((ihom K).obj infinityCategoryOfSpaces.{u}))
    (hf : ∀ t : (K ⊗ T) _⦋0⦌, SSet.PreservesFiniteProducts (homOfVertex ((exchange f).app _ t)))
    (t : T _⦋0⦌) (k : K _⦋0⦌) :
    homOfVertex ((abelianGroupObjects infinityCategoryOfSpaces.{u}).ι.app _
        ((homOfVertex ((curry (toAbelianGroups (exchange f) hf)).app _ t)).app _ k)) =
      homOfVertex (f.app _ t) ≫ SSet.evalAt infinityCategoryOfSpaces.{u} k := by
  let p : (K ⊗ T) _⦋0⦌ := (lift (𝟙 K) (SSet.const t)).app _ k
  have h : (snd K T).app _ p = t := SSet.const_app_vertex t k
  have e := homOfVertex_exchange f p
  rw [h] at e
  rw [homOfVertex_curry_app]
  refine Eq.trans (congrArg homOfVertex ?_) e
  exact congrArg (fun φ => φ.app (op ⦋0⦌) p) (toAbelianGroups_ι (exchange f) hf)

end ComplementaryLemmas

end
