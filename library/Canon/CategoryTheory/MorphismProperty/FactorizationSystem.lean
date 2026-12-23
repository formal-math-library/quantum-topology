import Canon.CategoryTheory.Enriched.LiftingProperties
import Mathlib.CategoryTheory.MorphismProperty.Comma
import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem
import Mathlib.CategoryTheory.ObjectProperty.Small

universe w w' u v u₁ v₁ u₂ v₂ u₃

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C]

/-- A proper orthogonal factorization system `(E, M)` on `C`: a weak factorization system (every
map factors as a map of `E` followed by a map of `M`, `E` is the class with the left lifting
property against `M`, and `M` is the class with the right lifting property against `E`) whose
left class consists of epimorphisms and whose right class consists of monomorphisms. The converse
inclusions are not required. Because `E` consists of epimorphisms, diagonal fillers of `E`-`M`
squares are unique, so `(E, M)` is an orthogonal factorization system. Conversely, every
orthogonal factorization system with these two inclusions is of this form.
Original citation: Riehl, Categorical Homotopy Theory, §12.5.
See more: Garner, Understanding the small object argument, arXiv:0712.0724, §4.3; Barthel, May and
Riehl, Six model structures for DG-modules over DGAs, arXiv:1310.1159.
Catalogue: ht-def-proper-factorization-system. -/
class IsProperFactorizationSystem (E M : MorphismProperty C) : Prop
    extends IsWeakFactorizationSystem E M where
  /-- Every map of the left class is an epimorphism. -/
  le_epimorphisms : E ≤ epimorphisms C
  /-- Every map of the right class is a monomorphism. -/
  le_monomorphisms : M ≤ monomorphisms C

/-- The class `E` is well-copowered, relative to the universe `w` of sets: every object `X` has
only a `w`-small set of `E`-quotients up to isomorphism. An `E`-quotient of `X` is an object
`e : X ⟶ Q` of `Under X` with `e` in `E`. Two `E`-quotients are identified when they are
isomorphic under `X`. Formally, the property `E.underObj` of `Under X` is `w`-essentially small.
In Riehl's setting of an orthogonal factorization system `(E, M)`, every `E`-map `e` out of `X`
is the `E`-part of its own factorization `e = e ≫ 𝟙`, so these are exactly Riehl's
`E`-quotients. The notion depends only on `E`. For `C : Type u` with `[Category.{v} C]`,
Riehl's ⸢set⸣ is `w = v`.
Original citation: Riehl, Categorical Homotopy Theory, §12.5.
See more: Garner, Understanding the small object argument, arXiv:0712.0724, §4.3.
Catalogue: ht-def-well-copowered. -/
@[pp_with_univ]
class IsWellCopowered (E : MorphismProperty C) : Prop where
  /-- For each object `X`, the `E`-maps out of `X` form an essentially small collection. -/
  essentiallySmall_underObj (X : C) : ObjectProperty.EssentiallySmall.{w} (E.underObj (X := X))

end CategoryTheory.MorphismProperty

namespace CategoryTheory.Enriched

variable (V : Type u) [Category.{w'} V] [MonoidalCategory V] [HasPullbacks V]
  {M : Type u₁} [Category.{v₁} M] {N : Type u₂} [Category.{v₂} N] [EnrichedOrdinaryCategory V N]

/-- The acyclicity condition (†) of the transfer theorem. Its data are functors `F : M ⥤ N` and
`U : N ⥤ M` (in the standard setting, a `V`-adjunction `F ⊣ U`), a set `J` of maps of `M` (the generating
trivial cofibrations) and the weak equivalences `W` of `M`. The condition says that `U` carries
every map of `⧄_V((FJ)^{⧄_V})` to a weak equivalence. That class consists of the maps of `N`
with the `V`-enriched left lifting property against every map that has the `V`-enriched right
lifting property against `F j` for all `j ∈ J`.
Original citation: Riehl, Categorical Homotopy Theory, p. 185.
See more: Lenz, G-global homotopy theory and algebraic K-theory, arXiv:2012.12676.
Catalogue: ht-not-acyclicity-condition. -/
def AcyclicityCondition (F : M ⥤ N) (U : N ⥤ M) {ι : Type u₃} (J : ι → Arrow M)
    (W : MorphismProperty M) : Prop :=
  ((MorphismProperty.ofHoms fun i ↦ F.map (J i).hom).enrichedRlp V).enrichedLlp V ≤
    W.inverseImage U

end CategoryTheory.Enriched
