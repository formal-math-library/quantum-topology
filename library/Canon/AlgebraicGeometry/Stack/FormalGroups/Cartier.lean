import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Sites.Over

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry

variable {R S : CommRingCat.{u}}

/-- The base change `X ⊗_R S := X ×_{Spec R} Spec S` of a sheaf of sets `X` on the big fpqc site
of `Spec R` along a ring homomorphism `f : R → S`. It is a sheaf on the big fpqc site of `Spec S`
whose sections over `T → Spec S` are the sections of `X` over `T → Spec S → Spec R`, so it is the
pullback along `Over.map (Spec.map f)`. For `X` represented by `Y → Spec R` it is represented by
`Y ×_{Spec R} Spec S → Spec S`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 49, prose.
Catalogue: ht-not-base-change-notation-x-r-s-for-an-fpqc-sheaf. -/
noncomputable def fpqcBaseChange (f : R ⟶ S) :
    Sheaf (Scheme.fpqcTopology.over (Spec R)) (Type u) ⥤
      Sheaf (Scheme.fpqcTopology.over (Spec S)) (Type u) :=
  Scheme.fpqcTopology.overMapPullback (Type u) (Spec.map f)

/-- Goerss's notation `X ⊗_R S` for the base change `X ×_{Spec R} Spec S` of a sheaf `X` on the
big fpqc site of `Spec R` along `algebraMap R S`. Here `R` and `S` are commutative rings with
`[Algebra R S]`, and `X` lives on `Over (Spec (CommRingCat.of R))`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 49, prose.
Catalogue: ht-not-base-change-notation-x-r-s-for-an-fpqc-sheaf. -/
scoped[AlgebraicGeometry] notation:70 X:70 " ⊗ᶠ[" R "] " S:71 =>
  CategoryTheory.Functor.obj
    (AlgebraicGeometry.fpqcBaseChange (CommRingCat.ofHom (algebraMap R S))) X

end AlgebraicGeometry
