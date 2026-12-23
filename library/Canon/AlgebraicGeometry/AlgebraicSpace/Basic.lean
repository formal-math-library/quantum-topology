import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.CategoryTheory.EquivalenceRelation
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Over

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry

variable {S : Scheme.{u}}

/-- An *étale equivalence relation* on an `S`-scheme `U`: a pair of `S`-morphisms
`s t : R ⟶ U` (the composites of `R → U ×_S U` with the two projections) such that
`(s, t) : R → U ×_S U` is a monomorphism (`JointlyMono₂ s t`: `R(T) → U(T) × U(T)` is injective
for every `S`-scheme `T`); its image `R(T)` is an equivalence relation on `U(T)` (equivalently,
`IsEquivalenceRelation s t` in `Over S`); and `s` and `t` are étale and surjective. Milne takes
`S = Spec k` with `k` algebraically closed, `U` an affine `k`-variety, `R` a subvariety of
`U × U`, and asks (a) on affine test objects only.
Original citation: Milne, Lectures on Étale Cohomology, p. 56.
See more: Stacks Project, Tag 02WS; Gómez, Algebraic stacks, arXiv:math/9911199.
Catalogue: nt-def-tale-equivalence-relation. -/
structure IsEtaleEquivalenceRelation {U R : Over S} (s t : R ⟶ U) : Prop
    extends JointlyMono₂ s t where
  /-- For every `S`-scheme `T`, `R(T)` is an equivalence relation on `U(T)`. -/
  equivalence (T : Over S) :
    Equivalence fun a b : T ⟶ U => ∃ r : T ⟶ R, r ≫ s = a ∧ r ≫ t = b
  /-- The first projection `R → U` is étale. -/
  etale_fst : Etale s.left
  /-- The second projection `R → U` is étale. -/
  etale_snd : Etale t.left
  /-- The first projection `R → U` is surjective. -/
  surjective_fst : Surjective s.left
  /-- The second projection `R → U` is surjective. -/
  surjective_snd : Surjective t.left

namespace AlgebraicSpace

/-- A *presentation* of a sheaf `F` on the big étale site of `S` as an algebraic space: an
`S`-scheme `U`, an étale equivalence relation `s t : R ⟶ U`, and a map of sheaves
`π : U → F` realising `F` as the sheaf-theoretic quotient of `U` by `R`: (a) for every
`S`-scheme `T` and `a b ∈ U(T)`, `a` and `b` have the same image in `F(T)` iff
`(a, b) ∈ R(T)`; (b) `π` is locally surjective. Milne asks (a) for affine `k`-varieties `T`
and takes `U` affine.
Original citation: Milne, Lectures on Étale Cohomology, p. 57.
See more: Stacks Project, Tag 0263.
Catalogue: nt-def-algebraic-space-2. -/
structure Presentation (F : Sheaf (Scheme.etaleTopology.over S) (Type u)) where
  /-- The chart `U`, an `S`-scheme. -/
  U : Over S
  /-- The scheme `R` of the relation. -/
  R : Over S
  /-- The first projection `R → U`. -/
  s : R ⟶ U
  /-- The second projection `R → U`. -/
  t : R ⟶ U
  /-- `R ⇉ U` is an étale equivalence relation. -/
  isEtaleEquivalenceRelation : IsEtaleEquivalenceRelation s t
  /-- The quotient map `U → F`, a map of presheaves on the big étale site. -/
  π : yoneda.obj U ⟶ F.obj
  /-- Two `T`-points of `U` have the same image in `F(T)` iff they are related by `R(T)`. -/
  app_eq_app_iff ⦃T : Over S⦄ (a b : T ⟶ U) :
    π.app (op T) a = π.app (op T) b ↔ ∃ r : T ⟶ R, r ≫ s = a ∧ r ≫ t = b
  /-- `π : U → F` is locally surjective for the étale topology. -/
  isLocallySurjective : Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) π

end AlgebraicSpace

/-- A sheaf `F` of sets on the big étale site of `S` is an *algebraic space* if there are an
`S`-scheme `U`, an étale equivalence relation `R` on `U` and a map of sheaves from `U` to `F`
realising `F` as the sheaf-theoretic quotient of `U` by `R` (a `Presentation`).
Original citation: Milne, Lectures on Étale Cohomology, p. 57.
See more: Stacks Project, Tag 0263, Tag 02WW and Tag 076M; Gómez, Algebraic stacks,
arXiv:math/9911199; Colliot-Thélène and Skorobogatov, The Brauer–Grothendieck group.
Catalogue: nt-def-algebraic-space-2. -/
def IsAlgebraicSpaceSheaf (S : Scheme.{u}) :
    ObjectProperty (Sheaf (Scheme.etaleTopology.over S) (Type u)) :=
  fun F => Nonempty (AlgebraicSpace.Presentation F)

/-- The category of algebraic spaces over `S`: the full subcategory of sheaves of sets on the big
étale site of `S` that are algebraic spaces; morphisms are morphisms of sheaves.
Original citation: Milne, Lectures on Étale Cohomology, p. 57.
See more: Stacks Project, Tag 0263, Tag 02WW and Tag 076M; Gómez, Algebraic stacks,
arXiv:math/9911199; Colliot-Thélène and Skorobogatov, The Brauer–Grothendieck group.
Catalogue: nt-def-algebraic-space-2. -/
abbrev AlgebraicSpace (S : Scheme.{u}) :=
  (IsAlgebraicSpaceSheaf S).FullSubcategory

end AlgebraicGeometry
