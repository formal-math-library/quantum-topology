import Canon.AlgebraicGeometry.Perverse.IntermediateExtension
import Canon.AlgebraicGeometry.Perverse.Perversity

universe w v₁ v₂ u u₁ u₂

open CategoryTheory Limits

/-- A perverse sheaf `T` for the perversity `p` is tilting if its restriction `i_S^*T` and its
corestriction `i_S^!T` to every stratum `S` are perverse, that is in degree `p(S)` alone. Perversity
of `T` itself gives one half of both conditions.
See more: Nadler–Zaslow, *Constructible sheaves and the Fukaya category*, §7.4, unnumbered.
Catalogue: rt-def-tilting-perverse-sheaf. -/
def TopCat.Stratification.StrataFunctors.IsTilting {X : TopCat.{u}} {𝒮 : X.Stratification}
    {R : Type u} [Ring R] [HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} R))]
    [∀ i, HasDerivedCategory.{w} ((TopCat.of (𝒮.stratum i)).Sheaf (ModuleCat.{u} R))]
    (F : 𝒮.StrataFunctors R) (p : 𝒮.ι → ℤ) :
    ObjectProperty (DerivedCategory (X.Sheaf (ModuleCat.{u} R))) :=
  fun T => F.perverseLE p T ∧ F.perverseGE p T ∧
    ∀ S, DerivedCategory.TStructure.t.ge (p S) ((F.iUpperStar S).obj T) ∧
      DerivedCategory.TStructure.t.le (p S) ((F.iUpperShriek S).obj T)

namespace CategoryTheory

namespace Triangulated

namespace Recollement

variable {DF D DU : Type*} [Category* DF] [Category* D] [Category* DU] [Preadditive DF]
  [Preadditive D] [Preadditive DU] [HasZeroObject DF] [HasZeroObject D] [HasZeroObject DU]
  [HasShift DF ℤ] [HasShift D ℤ] [HasShift DU ℤ] [∀ n : ℤ, (shiftFunctor DF n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor DU n).Additive]
  [Pretriangulated DF] [Pretriangulated D] [Pretriangulated DU]
  (R : Recollement DF D DU) {tU : TStructure DU} {tF : TStructure DF}

/-- A complex `K` on the open part `U` is clean with respect to `j : U ↪ X` if the canonical
morphism (1.4.6.2) `j_!K ⟶ j_*K` is an isomorphism (equivalently `j_*K` vanishes on `X ∖ U`); for
perverse `K` then `j_!K ≅ j_{!*}K ≅ j_*K`.
See more: Frenkel–Gaitsgory–Vilonen, *Whittaker patterns in the geometry of moduli spaces of
bundles on curves*, §3.6, unnumbered (recalled definition).
Catalogue: rt-def-cleanness-perverse-sheaf. -/
def IsClean (K : DU) : Prop :=
  IsIso (R.canonicalMap.app K)

variable [IsTriangulated D]

/-- The standard perverse sheaf `I_!(λ, M) = ᵖj_!(M[d])`: `ᵖH⁰` of the extension by zero of
`M[d]`, for `j : U ↪ X` the inclusion of a stratum of dimension `d` (the recollement `R`), `M` on
`U` with `M[d]` perverse (`hM`), and `g` the glued perverse t-structure on `X`.
See more: Mirković–Vilonen, *Geometric Langlands duality and representations of algebraic groups
over commutative rings*, §2, p. 7, prose.
Catalogue: rt-not-standard-costandard-intersection-cohomology-sheaves. -/
noncomputable def perverseStandard (g : R.GluedTStructure tU tF) (M : DU) (d : ℤ)
    (hM : tU.heart (M⟦d⟧)) : g.t.heart.FullSubcategory :=
  (R.jLowerShriek.pHeart tU g.t).obj ⟨M⟦d⟧, hM⟩

/-- The costandard perverse sheaf `I_*(λ, M) = ᵖj_*(M[d])`: `ᵖH⁰` of the direct image of `M[d]`,
for `j : U ↪ X` the inclusion of a stratum of dimension `d` (the recollement `R`), `M` on `U` with
`M[d]` perverse (`hM`), and `g` the glued perverse t-structure on `X`.
See more: Mirković–Vilonen, *Geometric Langlands duality and representations of algebraic groups
over commutative rings*, §2, p. 7, prose.
Catalogue: rt-not-standard-costandard-intersection-cohomology-sheaves. -/
noncomputable def perverseCostandard (g : R.GluedTStructure tU tF) (M : DU) (d : ℤ)
    (hM : tU.heart (M⟦d⟧)) : g.t.heart.FullSubcategory :=
  (R.jLowerStar.pHeart tU g.t).obj ⟨M⟦d⟧, hM⟩

end Recollement

namespace PerverseFourFunctorFormalism

variable {C : Type u₁} [Category.{v₁} C] {D : C → Type u₂} [∀ X, Category.{v₂} (D X)]
  [∀ X, Preadditive (D X)] [∀ X, HasZeroObject (D X)] [∀ X, HasShift (D X) ℤ]
  [∀ X (n : ℤ), (shiftFunctor (D X) n).Additive] [∀ X, Pretriangulated (D X)]
  [∀ X, IsTriangulated (D X)] (P : PerverseFourFunctorFormalism C D)

/-- The perverse intermediate direct image `ᵖf_{!*}F = Im(f_!F ⟶ ᵖf_*F)` of a perverse sheaf `F`
on `X` along `f : X ⟶ Y`: the image, formed in the perverse sheaves on `Y`, of `ᵖH⁰` of the
forget-supports morphism `f_!F ⟶ f_*F`. For `f` quasi-finite, `ᵖH⁰(f_*F) = ᵖτ_{≤0}f_*F = ᵖf_*F`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §2.2.7, unnumbered, prose.
Catalogue: rt-con-perverse-intermediate-direct-image-along-quasi-finite-morphi. -/
noncomputable def pIntermediateImage {X Y : C} (f : X ⟶ Y)
    [HasImages (P.perverse Y).heart.FullSubcategory]
    [HasImageMaps (P.perverse Y).heart.FullSubcategory] :
    (P.perverse X).heart.FullSubcategory ⥤ (P.perverse Y).heart.FullSubcategory :=
  NatTrans.pointwiseImage (Functor.whiskerLeft (P.perverse X).heart.ι
    (Functor.whiskerRight (P.forgetSupports f) ((P.perverse Y).homology 0)))

/-- The largest perverse subsheaf of a perverse sheaf `F` on `X` coming from `Y` by inverse image
along `f : X ⟶ Y`: the image of `ᵖH⁰` of the counit `f^*f_*F ⟶ F` of `f^* ⊣ f_*`; for `f` smooth
of relative dimension `d` with connected fibres it is `f^*[d] ᵖH^{-d}f_*F`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §4.2.6.2, unnumbered consequence.
Catalogue: rt-con-largest-subsheaf-quotient-perverse-sheaf-coming-base-pullbac. -/
noncomputable def largestSubFromBase {X Y : C} (f : X ⟶ Y)
    [HasImages (P.perverse X).heart.FullSubcategory]
    [HasImageMaps (P.perverse X).heart.FullSubcategory] :
    (P.perverse X).heart.FullSubcategory ⥤ (P.perverse X).heart.FullSubcategory :=
  NatTrans.pointwiseImage (Functor.whiskerLeft (P.perverse X).heart.ι
    (Functor.whiskerRight (P.adjPullback f).counit ((P.perverse X).homology 0)))

/-- The largest perverse quotient of a perverse sheaf `F` on `X` coming from `Y` by inverse image
along `f : X ⟶ Y`: the image of `ᵖH⁰` of the unit `F ⟶ f^!f_!F` of `f_! ⊣ f^!`; for `f` smooth
of relative dimension `d` with connected fibres it is `f^*[d] ᵖH^d f_!F (d)`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §4.2.6.2, unnumbered consequence.
Catalogue: rt-con-largest-subsheaf-quotient-perverse-sheaf-coming-base-pullbac. -/
noncomputable def largestQuotientFromBase {X Y : C} (f : X ⟶ Y)
    [HasImages (P.perverse X).heart.FullSubcategory]
    [HasImageMaps (P.perverse X).heart.FullSubcategory] :
    (P.perverse X).heart.FullSubcategory ⥤ (P.perverse X).heart.FullSubcategory :=
  NatTrans.pointwiseImage (Functor.whiskerLeft (P.perverse X).heart.ι
    (Functor.whiskerRight (P.adjShriek f).unit ((P.perverse X).homology 0)))

end PerverseFourFunctorFormalism

end Triangulated

end CategoryTheory
