import Canon.Lemmas.InfinityCat.GammaFinPointed

/-!
# The smash product on Segal's category `Γ`

The smash product of the finite pointed sets `⟨m⟩ = {0, …, m}` is a functor of two variables on
Segal's category `Γ`: the points of `⟨m⟩ ∧ ⟨j⟩` other than the base point are the pairs of a
point of `⟨m⟩` and a point of `⟨j⟩`, neither of them the base point, so that `⟨m⟩ ∧ ⟨j⟩` is
`⟨m j⟩`.  It is the smash product of the skeletal category of pointed finite sets, carried over
along the isomorphism of that category with `Γ`.  Smashing with a fixed `⟨m⟩` turns a functor
`A` out of `Γ` into the functor `⟨j⟩ ↦ A(⟨j⟩ ∧ ⟨m⟩)`, the `m`-th power of `A` when `A` is a
symmetric monoidal object; this is what makes the bar construction of `A` a functor out of `Γ`
again.

## Main definitions

* `HigherCat.SegalGamma.smash`: the smash product, a functor of two variables.
* `HigherCat.SegalGamma.smashRight`: the functor sending `⟨m⟩` to the functor `- ∧ ⟨m⟩`.
* `HigherCat.SegalGamma.smashRightOneIso`: smashing with `⟨1⟩` is the identity functor.
-/

open CategoryTheory

namespace HigherCat

namespace SegalGamma

open InfinityCat

/-- The smash product on Segal's category `Γ`, as a functor of two variables: it sends the pair
`(⟨m⟩, ⟨j⟩)` to `⟨m j⟩`, whose elements other than the base point stand for the pairs `(x, y)`
of an element `x` of `⟨m⟩` and an element `y` of `⟨j⟩`, neither of them the base point, in
lexicographic order; and a pair of pointed maps `(f, g)` to the pointed map that sends `(x, y)`
to `(f x, g y)` when neither `f x` nor `g y` is the base point, and to the base point
otherwise. -/
def smash : SegalGamma × SegalGamma ⥤ SegalGamma :=
  (FinPtd.ofGamma.{0}.prod FinPtd.ofGamma.{0}) ⋙ FinPtd.smash.{0} ⋙ FinPtd.toGamma.{0}

/-- The smash product of `⟨m⟩` and `⟨j⟩` is `⟨m j⟩`. -/
theorem smash_obj (m j : ℕ) : smash.obj ((m : SegalGamma), (j : SegalGamma)) = (m * j : ℕ) :=
  rfl

/-- The functor sending `⟨m⟩` to the functor `- ∧ ⟨m⟩` from Segal's category `Γ` to itself,
which smashes with `⟨m⟩` on the right; a pointed map `g` from `⟨m⟩` to `⟨m'⟩` goes to the
natural transformation with components `⟨j⟩ ∧ g`. -/
def smashRight : SegalGamma ⥤ SegalGamma ⥤ SegalGamma :=
  Functor.curry.obj (CategoryTheory.Prod.swap SegalGamma SegalGamma ⋙ smash)

/-- Smashing `⟨j⟩` with `⟨m⟩` on the right gives `⟨j m⟩`. -/
theorem smashRight_obj_obj (m j : ℕ) :
    (smashRight.obj (m : SegalGamma)).obj (j : SegalGamma) = (j * m : ℕ) :=
  rfl

/-- Smashing with `⟨1⟩` on the right is isomorphic to the identity functor of Segal's category
`Γ`: the pair `(x, 1)` corresponds to `x`. -/
def smashRightOneIso : smashRight.obj (1 : ℕ) ≅ 𝟭 SegalGamma :=
  (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) :
    smashRight.obj (1 : ℕ) ≅
      FinPtd.ofGamma.{0} ⋙ (Prod.sectL FinPtd.{0} (FinPtd.of 1) ⋙ FinPtd.smash.{0}) ⋙
        FinPtd.toGamma.{0}) ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight FinPtd.smashOneIso.{0} _) ≪≫
    eqToIso FinPtd.ofGamma_comp_toGamma

end SegalGamma

end HigherCat
