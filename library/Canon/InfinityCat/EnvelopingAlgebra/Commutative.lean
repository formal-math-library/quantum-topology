import Canon.InfinityCat.CommutativeModules
import Canon.InfinityCat.EnvelopingAlgebra.ModuleCategory
import Canon.InfinityCat.EnvelopingAlgebra.Trace
import Canon.InfinityCat.Equivalence
import Canon.InfinityCat.LinearFunctors
import Canon.InfinityCat.PrLAlgebra
import Canon.InfinityCat.RegularBimodule
import Canon.Lemmas.InfinityCat.CatColimits.ElementsRestriction
import Canon.Lemmas.InfinityCat.CommutativeModules.ForgetOperadMap
import Canon.Lemmas.InfinityCat.InertAssociative
import Canon.Lemmas.InfinityCat.PrLTensor.MappingObjects

/-!
# The centre of a monoidal presentable infinity-category

Let `S` be the symmetric monoidal infinity-category `Pr^L` of presentable infinity-categories, or
that of those which are linear over a commutative algebra `B` in `Pr^L`, with the tensor product
over `B`.  An associative algebra `A` in `S` is a monoidal presentable infinity-category.  It is a
left module over `A ⊗ A^op`, by multiplication from the left and from the right.  The centre of `A`
consists of the endofunctors of this module, which preserve colimits.

A commutative algebra among the infinity-categories that are linear over `B` is a symmetric monoidal
presentable infinity-category with a symmetric monoidal functor from `B`.  So every such
infinity-category defines an associative algebra.

## Main definitions

* `FurtherTheory.IsSelfBimodule q U A p r`: the left-tensored infinity-category `r` is `A` as a
  bimodule.
* `FurtherTheory.IsHochschildCentre q U A p r F`: the functor `F` exhibits its source as the centre
  of `A`.
* `FurtherTheory.IsAlgebraOver B H qC f`: the commutative algebra `H` is the infinity-category `C`
  with the symmetric monoidal functor `f` from `B`.
* `FurtherTheory.DefinesAlgebra B qC f A`: the infinity-category `C` with `f` defines the
  associative algebra `A`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
  InfinityCat

namespace FurtherTheory

/-- An associative algebra, read on the intervals: its composite with the cut functor. -/
noncomputable def onIntervals {V : SSet.{u}} {q : V ⟶ NFin.{u}} {A : assNerve.{u} ⟶ V}
    (hA : IsOperadMap (assProj ≫ nfinInv) q A) :
    {a : NDelta.{u} 1 ⟶ associativeMonoidalTotal q // IsDeltaAlg (𝟙 _) (associativeMonoidal q) a} :=
  ⟨pullback.lift (AssociativeCut.simplexMap ≫ cutNerve ≫ A) (𝟙 _) (IsOperadMap.intervals_comp hA),
    IsOperadMap.isDeltaAlg_intervals hA⟩

/-- Let `A` be an associative algebra in the symmetric monoidal infinity-category `q`, which has a
lax symmetric monoidal functor `U` to `Pr^L`.  The infinity-category `r : M ⟶ T`, left tensored over
`p`, *is `A` as a bimodule*: it is `A` as a left module over `A ⊗ A^op`, whose two factors act by
multiplication from the left and from the right.  Every algebra is such a bimodule
(`FurtherTheory.exists_isHochschildCentre`), in one way up to equivalence
(`FurtherTheory.IsSelfBimodule.exists_isEquivalenceOver`).  The infinity-category on which
`A ⊗ A^op` acts is that of `A`, and the pair `x ⊗ z` sends `y` to `x y z`
(`FurtherTheory.IsSelfBimodule.exists_action_eq_mul`).

See more: ben-zvi-francis-nadler-integral-transforms p.36
Convention: the algebra A ⊗ A^op and its module A, which are objects of the ∞-category S of the source (here q), are read as a monoidal ∞-category and an ∞-category left tensored over it, through the functor U; up to equivalence. -/
structure IsSelfBimodule {V : SSet.{u + 1}} (q : V ⟶ NFin.{u + 1}) (U : V ⟶ PrLTensor.{w, u})
    (A : assNerve.{u + 1} ⟶ V) {T M : SSet.{u}} (p : T ⟶ NDelta.{u} 1) (r : M ⟶ T) : Prop where
  /-- The infinity-category in which `A` lives is symmetric monoidal. -/
  isSymmetricMonoidal : IsSymmetricMonoidal q
  /-- The functor to `Pr^L` is lax symmetric monoidal. -/
  isOperadMap : IsOperadMap q PrLTensor.proj U
  /-- The map from the associative ∞-operad is an algebra. -/
  isAlgebra : IsOperadMap (assProj ≫ nfinInv) q A
  /-- The left-tensored infinity-category is the left module `A` over `A ⊗ A^op`. -/
  exists_bimodule : ∃ N, IsRegularBimodule q (onIntervals isAlgebra) N ∧
    IsModuleCategory (moduleDiagram q U N.1) p r

/-- The functor `F` is an equivalence from `Z` to the infinity-category of the endofunctors of `M`
that preserve colimits and are linear for the action of `T`, where `M` is the algebra `A`, read
through `U`, as a bimodule. -/
def IsHochschildCentre.Through {V : SSet.{u + 1}} (q : V ⟶ NFin.{u + 1}) (U : V ⟶ PrLTensor.{w, u})
    (A : assNerve.{u + 1} ⟶ V) {T M Z : SSet.{u}} (p : T ⟶ NDelta.{u} 1) (r : M ⟶ T)
    (F : Z ⟶ (ihom M).obj M) : Prop :=
  IsSelfBimodule q U A p r ∧ ∃ e : Z ⟶ cocontinuousLinearFunctors.{w} p r r,
    IsEquivalence e ∧ e ≫ Subcomplex.ι _ = F

section Ends

variable {K E F Y : SSet.{u}}

/-- Let `a : F ⟶ E` be the part of a coCartesian fibration `P` over the first end of `K × Δ¹`.  The
map `f` *leads between the ends* if `q : Y ⟶ K` is the part over the last end, up to equivalence,
and `f` sends the source of a coCartesian edge over `{k} × Δ¹` to its target, up to equivalence over
`K`. -/
def IsMapOfEnds (P : E ⟶ K ⊗ Δ[1]) (a : F ⟶ E) (q : Y ⟶ K) (f : F ⟶ Y) : Prop :=
  ∃ (s : transportArrows P ⟶ F) (t : (lastPart P : SSet.{u}) ⟶ Y),
    s ≫ a = coCartesianArrowsOver.start _ _ ∧ IsEquivalenceOver (lastPart.proj P) q t ∧
      AreNaturallyEquivalentOver q (s ≫ f) (transportArrows.target P ≫ t)

/-- The part over the first end of the fibration that `χ` classifies is the fibration of the
restriction `p` of `χ`. -/
noncomputable def firstPart {χ : SSet.uliftFunctor.{u + 1, u}.obj (K ⊗ Δ[1]) ⟶ CatInfty.{u}}
    {p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}}
    (h : p = SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ χ) : catElements p ⟶ catElements χ :=
  eqToHom (congrArg catElements h) ≫ elementsPull CatObj.forget ι₀ χ

end Ends

section Through

variable {V : SSet.{u + 1}} (q : V ⟶ NFin.{u + 1}) (U : V ⟶ PrLTensor.{w, u})

/-- The diagram of infinity-categories of a map `G` of algebras, read through `U`. -/
noncomputable abbrev mapDiagram (G : NFin.{u + 1} ⊗ Δ[1] ⟶ V) :
    SSet.uliftFunctor.{u + 1, u}.obj (NFin.{u} ⊗ Δ[1]) ⟶ CatInfty.{u} :=
  (LeftStraighten.Family.uliftTensorIso NFin.{u} ⦋1⦌).inv ≫ NFin.ofULift ▷ Δ[1] ≫ G ≫ U ≫
    PrLTensor.inclusion ≫ CatInftyTimes.product

/-- There is a map of algebras in `q` from `O` to `H` that is the symmetric monoidal functor `f`
when it is read through `U`, where `O` is the algebra that `p` classifies. -/
def IsAlgebraOver.Through (O H : NFin.{u + 1} ⟶ V) {C : SSet.{u}} (qC : C ⟶ NFin.{u})
    {p : SSet.uliftFunctor.{u + 1, u}.obj NFin.{u} ⟶ CatInfty.{u}} (f : catElements p ⟶ C) : Prop :=
  ∃ G : NFin.{u + 1} ⊗ Δ[1] ⟶ V, G ≫ q = fst _ _ ∧ ι₀ ≫ G = O ∧ ι₁ ≫ G = H ∧
    ∃ h : p = SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ mapDiagram U G,
      IsMapOfEnds (catElements.proj (mapDiagram U G)) (firstPart h) qC f

/-- The associative algebra `A` in `q` is a commutative algebra with the property `P` whose
commutativity is forgotten, up to equivalence. -/
def DefinesAlgebra.Through (P : (commutativeAlgebras q) _⦋0⦌ → Prop) (A : assNerve.{u + 1} ⟶ V) :
    Prop :=
  ∃ H, P H ∧ AreNaturallyEquivalentOver q A (underlyingAssociative q H)

end Through

variable (B : (commutativeAlgebras PrLTensor.proj.{w, u}) _⦋0⦌)

/-- The presentable infinity-category underlying one that is linear over `B`. -/
noncomputable abbrev forgetLinear :
    (commutativeModulesOver PrLTensor.proj.{w, u} B : SSet.{u + 1}) ⟶ PrLTensor.{w, u} :=
  (commutativeModulesOver PrLTensor.proj B).ι ≫ commutativeModules.forget PrLTensor.proj

/-- The forgetful functor is lax symmetric monoidal. -/
theorem isOperadMap_forgetLinear : IsOperadMap (commutativeModulesOver.proj PrLTensor.proj B)
    PrLTensor.proj (forgetLinear B) :=
  have := PrLTensor.innerFibration_proj.{w, u}
  commutativeModulesOver.isOperadMap_forget PrLTensor.proj B

/-- The symmetric monoidal infinity-category `q` with the functor `U` to `Pr^L` is `Pr^L` itself, or
it consists of the presentable infinity-categories that are linear over some `B`, and `U` forgets
that they are. -/
def IsLinearPresentable {V : SSet.{u + 1}} (q : V ⟶ NFin.{u + 1}) (U : V ⟶ PrLTensor.{w, u}) :
    Prop :=
  (⟨V, q, U⟩ : Σ V, (V ⟶ NFin.{u + 1}) × (V ⟶ PrLTensor.{w, u})) = ⟨_, PrLTensor.proj, 𝟙 _⟩ ∨
    ∃ B, (⟨V, q, U⟩ : Σ V, (V ⟶ NFin.{u + 1}) × (V ⟶ PrLTensor.{w, u})) =
      ⟨_, commutativeModulesOver.proj PrLTensor.proj B, forgetLinear B⟩

/-- Let `S` be the symmetric monoidal infinity-category `Pr^L` of presentable infinity-categories,
or that of those which are linear over a commutative algebra `B` in `Pr^L`, with the tensor product
over `B`.  It is given as `q`, with its functor `U` to `Pr^L`.  An associative algebra `A` in `S` is
a monoidal presentable infinity-category `C`, on which `C ⊗ C^op` acts from the left and from the
right.  The functor `F` *exhibits `Z` as the centre*, or Hochschild cohomology category, of `C`: it
makes `Z` the infinity-category `Fun_{C ⊗ C^op}(C, C)` of the endofunctors of `C` that preserve
colimits and are linear for this action.  These are formed for `C` as the infinity-category
`r : M ⟶ T`, left tensored over `p`, that `A` is as a left module over `A ⊗ A^op`.  The centre is
unique up to equivalence: `FurtherTheory.IsHochschildCentre.Through.exists_isEquivalence`.

See more: standard; ben-zvi-francis-nadler-integral-transforms p.37 ; ben-zvi-francis-nadler-integral-transforms p.5 ; ben-zvi-francis-nadler-integral-transforms p.36
Convention: C is U(A), and C ⊗ C^op is U(A ⊗ A^op), for A in Pr^L itself, as in the source, or among those linear over B, as the source works relative to a ring k, and in no other S; given as an ∞-category up to equivalence, without its own tensor product; small means w-small. -/
structure IsHochschildCentre {V : SSet.{u + 1}} (q : V ⟶ NFin.{u + 1}) (U : V ⟶ PrLTensor.{w, u})
    (A : assNerve.{u + 1} ⟶ V) {T M Z : SSet.{u}} (p : T ⟶ NDelta.{u} 1) (r : M ⟶ T)
    (F : Z ⟶ (ihom M).obj M) : Prop where
  /-- The infinity-category `Z` is that of the linear endofunctors of `C` that preserve colimits. -/
  through : IsHochschildCentre.Through q U A p r F
  /-- The infinity-category `S` is `Pr^L`, or it consists of those that are linear over some `B`. -/
  isLinearPresentable : IsLinearPresentable q U

/-- The commutative algebra `H` among the presentable infinity-categories that are linear over `B`
*is* the symmetric monoidal infinity-category `C` with the symmetric monoidal functor `f`, which
starts at the symmetric monoidal infinity-category that `B` is: the unit map `B ⟶ H` of this algebra
is `f`.  So `f` makes `C` linear over `B`.  Such an `H` exists exactly if `C` is presentable, its
tensor product preserves small colimits in each variable, and `f` preserves them:
`FurtherTheory.exists_isAlgebraOver_iff_isSymmetricMonoidalFunctor`.  There is at most one such `H`,
up to equivalence: `FurtherTheory.IsAlgebraOver.areNaturallyEquivalentOver`.

See more: lurie-ec1 p.63 ; ben-zvi-francis-nadler-integral-transforms p.6
Convention: the source's Pr^L is taken linearly over B; a map of commutative algebras is read as a symmetric monoidal functor through the fibrations over N(Fin_*) that it classifies; H and (C, f) are the source's two descriptions of one algebra over B, and no pair (C, f) is assumed to come from an H. -/
def IsAlgebraOver
    (H : (commutativeAlgebras (commutativeModulesOver.proj PrLTensor.proj.{w, u} B)) _⦋0⦌)
    {C : SSet.{u}} (qC : C ⟶ NFin.{u}) (f : catElements (PrLTensor.algebraDiagram B) ⟶ C) : Prop :=
  IsAlgebraOver.Through (commutativeModulesOver.proj PrLTensor.proj B) (forgetLinear B)
    (regularAlgebra PrLTensor.proj B) (algebraSection _ H) qC f

/-- The symmetric monoidal infinity-category `C`, with the symmetric monoidal functor `f` from `B`,
*defines the associative algebra* `A` among the presentable infinity-categories that are linear over
`B`: it is a commutative algebra among them, and `A` is equivalent to what remains when one forgets
that this algebra is commutative. Such an `A` exists exactly if `C` is presentable, its tensor
product preserves small colimits in each variable, and `f` is symmetric monoidal and preserves them
(`FurtherTheory.exists_definesAlgebra_iff_isSymmetricMonoidalFunctor`); as a monoidal
infinity-category it is `C` (`FurtherTheory.DefinesAlgebra.exists_isClassifyingEquivalence`).

See more: ben-zvi-francis-nadler-integral-transforms p.6
Convention: the source's Pr^L is taken linearly over B, with f for the linear structure of C. -/
def DefinesAlgebra {C : SSet.{u}} (qC : C ⟶ NFin.{u})
    (f : catElements (PrLTensor.algebraDiagram B) ⟶ C)
    (A : assNerve.{u + 1} ⟶ commutativeModulesOver PrLTensor.proj.{w, u} B) : Prop :=
  DefinesAlgebra.Through (commutativeModulesOver.proj PrLTensor.proj B)
    (fun H => IsAlgebraOver B H qC f) A

end FurtherTheory
