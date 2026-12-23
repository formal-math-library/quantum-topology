import Mathlib.CategoryTheory.Sites.Pretopology
import Mathlib.CategoryTheory.Sites.IsSheafFor
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Types.Limits

namespace CategoryTheory

open Opposite Limits

universe w v u v₁ v₂ u₁ u₂

namespace Functor

/-- A functor `j : U ⥤ V` is a sieve if it is a discrete fibration and injective on objects. It is a
discrete fibration when every arrow `f : c ⟶ j x'` lifts uniquely to an arrow with codomain `x'`,
that is, `Over.post j : Over x' ⥤ Over (j x')` is bijective on objects. Equivalently, `j` is fully
faithful and injective on objects, and its image is closed under precomposition.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §7.3.7.
See more: Lurie, Kerodon, Definition 10.2.1.1 (tag 04U0); Example 10.2.1.7 (tag 04U6); Lurie, Higher
Topos Theory, arXiv:math/0608040, Definition 6.2.2.1.
See more: Blumberg–Hill, Operadic multiplications in equivariant spectra, norms, and transfers,
Definition 3.4.
Catalogue: ht-def-sieve. -/
def IsSieve {U : Type u₁} [Category.{v₁} U] {V : Type u₂} [Category.{v₂} V] (j : U ⥤ V) : Prop :=
  (∀ (x' : U) (f : Over (j.obj x')), ∃! g : Over x', (Over.post j).obj g = f) ∧
    Function.Injective j.obj

end Functor

namespace Presieve

variable {C : Type u} [Category.{v} C]

/-- A family `R` of morphisms `f_i : X_i ⟶ X` is a base of the sieve `S` on `X` if `S` is the
sieve that `R` generates: `S` consists of the morphisms `Y ⟶ X` that factor through some `f_i`.
Every sieve is a base of itself.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 1.9, p. 15.
Catalogue: ht-def-base-of-a-sieve. -/
def IsBase {X : C} (R : Presieve X) (S : Sieve X) : Prop :=
  Sieve.generate R = S

end Presieve

variable {A : Type u} [Category.{v} A]

namespace GrothendieckTopology

/-- A Grothendieck topology `J` on the functor category `A ⥤ Type v` (Goerss: on `R`-functors) is
local on affines (Goerss's axiom (2)) if the following holds for every sieve `S` on any `X`: when
the pullback of `S` along every map `Spec a = coyoneda.obj (op a) ⟶ X` covers `Spec a`, `S` covers
`X`. Goerss's topology on `R`-functors is a `J : GrothendieckTopology (CommAlgCat R ⥤ Type u)` with
this property.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 1.9, p. 15
(following SGA 4, IV.4.2).
Catalogue: ht-def-grothendieck-topology. -/
def IsCorepresentableLocal (J : GrothendieckTopology (A ⥤ Type v)) : Prop :=
  ∀ ⦃X : A ⥤ Type v⦄ (S : Sieve X),
    (∀ (a : A) (f : coyoneda.obj (op a) ⟶ X), S.pullback f ∈ J (coyoneda.obj (op a))) → S ∈ J X

end GrothendieckTopology

namespace Pretopology

/-- A topology on `A ⥤ Type v` given by covering families (Goerss: on `R`-functors) is a pretopology
`K`, which gives isomorphisms (1), base change (3) and composition (4), that also satisfies
saturation (5) and locality on affines (2). Saturation: if `R` covers `X` and every member of `R`
factors through some member of `T`, then `T` covers `X`. Locality: if the pullback of `T` along
every `Spec a ⟶ X` covers `Spec a`, then `T` covers `X`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 1.9, p. 15-16
(following SGA 4, IV.4.2.3).
Catalogue: ht-def-grothendieck-topology-given-by-covering-families. -/
structure IsCoveringFamilyTopology (K : Pretopology (A ⥤ Type v)) : Prop where
  /-- Goerss's axiom (5): a family through which a covering family factors is covering. -/
  saturated : ∀ ⦃X : A ⥤ Type v⦄ (R T : Presieve X),
    R ∈ K X → R ≤ (Sieve.generate T).arrows → T ∈ K X
  /-- Goerss's axiom (2): a family covering after pullback to every affine is covering. -/
  local_corepresentable : ∀ ⦃X : A ⥤ Type v⦄ (T : Presieve X),
    (∀ (a : A) (f : coyoneda.obj (op a) ⟶ X),
      Presieve.pullbackArrows f T ∈ K (coyoneda.obj (op a))) → T ∈ K X

end Pretopology

namespace Presieve

/-- A sheaf on `X` for a topology `J` on `A ⥤ Type v` (Goerss: on `R`-functors) is a contravariant
functor `F` on the category `Aff/X = CostructuredArrow coyoneda X` of affines `Spec a ⟶ X` over `X`
with the following property. For every affine `U = (Spec a ⟶ X)` and every sieve `G ∈ J(Spec a)`,
restriction `F(U) → Hom(G, F)` is bijective. Here `G` is restricted to the affines over `U` that
lie in `G`, and `Hom(G, F)` is the set of compatible families for that sieve of `Aff/X`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 1.12, p. 17.
Catalogue: ht-def-sheaf-for-a-grothendieck-topology. -/
def IsSheafOver (J : GrothendieckTopology (A ⥤ Type v)) (X : A ⥤ Type v)
    (F : (CostructuredArrow coyoneda X)ᵒᵖ ⥤ Type w) : Prop :=
  ∀ (U : CostructuredArrow coyoneda X) (G : Sieve (coyoneda.obj U.left)), G ∈ J _ →
    IsSheafFor F (Sieve.functorPullback (CostructuredArrow.proj coyoneda X ⋙ coyoneda) G).arrows

end Presieve

end CategoryTheory
