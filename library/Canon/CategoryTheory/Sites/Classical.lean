import Canon.CategoryTheory.Sites.Grothendieck
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.Spaces

universe w v₁ v₂ u₁ u₂

namespace Function

variable {α β γ : Type*}

/-- A fork of sets `A --f--> B ==g,h==> C` is exact if `f` is injective and its image is the
equalizer `{b ∈ B | g b = h b}` of `g` and `h`. For abelian groups and homomorphisms this is
exactness of `0 → A --f--> B --(g - h)--> C`. No hypothesis `g ∘ f = h ∘ f` is imposed
separately: it is part of the condition on the image.
Original citation: Poonen, Rational Points on Varieties, §6.3.
See more: Vistoli, Notes on Grothendieck topologies, fibered categories and descent theory,
arXiv:math/0412512, §2.3.3, before (2.3.1).
Catalogue: nt-def-exactness-of-a-fork-of-sets. -/
def IsExactFork (f : α → β) (g h : β → γ) : Prop :=
  Injective f ∧ Set.range f = {b | g b = h b}

end Function

namespace CategoryTheory

open Limits

namespace Functor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- A morphism of sites from `(D, K)` to `(C, J)`, given by a functor `u : C ⥤ D` in the inverse
image direction, is a continuous `u` (composition with `u` sends `K`-sheaves to `J`-sheaves) whose
inverse image functor `u_s = u.sheafPullback : Sheaf J (Type w) ⥤ Sheaf K (Type w)` on sheaves of
sets, the left adjoint of the pushforward `u^s`, exists and is exact. Since `u_s` is a left adjoint
it preserves colimits, so exactness amounts to preserving finite limits. The sheaves take values in
`Type w`, with `w` a universe parameter.
Original citation: Poonen, Rational Points on Varieties, §6.2.
See more: Stacks Project, Tag 00X0, Definition 7.14.1.
Catalogue: nt-def-morphism-of-sites-2. -/
def IsMorphismOfSites (u : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D) :
    Prop :=
  ∃ (_ : u.IsContinuous J K) (_ : (u.sheafPushforwardContinuous (Type w) J K).IsRightAdjoint),
    PreservesFiniteLimits (u.sheafPullback (Type w) J K)

end Functor

end CategoryTheory
