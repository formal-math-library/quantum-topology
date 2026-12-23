import Canon.AlgebraicGeometry.Perverse.SixFunctor.SchemeCategory
import Canon.CategoryTheory.Triangulated.Recollement
import Mathlib.Topology.KrullDimension

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits Pretriangulated Opposite

namespace CategoryTheory

namespace Triangulated

variable (C : Type u₁) [Category.{v₁} C] (D : C → Type u₂) [∀ X, Category.{v₂} (D X)]
  [∀ X, Preadditive (D X)] [∀ X, HasZeroObject (D X)] [∀ X, HasShift (D X) ℤ]
  [∀ X (n : ℤ), (shiftFunctor (D X) n).Additive] [∀ X, Pretriangulated (D X)]

/-- The four Grothendieck functors: for every map `f : X ⟶ Y` of spaces, exact functors
`Rf_*, Rf_! : D_X ⥤ D_Y` and `f^*, f^! : D_Y ⥤ D_X` between the derived categories, with
`f^*` left adjoint to `Rf_*` and `f^!` right adjoint to `Rf_!`; transitivity
`(g ∘ f)^* ≅ f^* g^*`, `(g ∘ f)^! ≅ f^! g^!`, `𝟙^* ≅ 𝟭 ≅ 𝟙^!` with the pseudofunctor coherences
(the isomorphisms for `Rf_*` and `Rf_!` are their conjugates); and the forget-supports morphism
`Rf_! ⟶ Rf_*`, compatible with identities and composition.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §5.3, unnumbered (prose).
See more: Bernstein, *Algebraic theory of D-modules*, §5.1, unnumbered.
Catalogue: rt-con-six-functor-formalism. -/
structure FourFunctorFormalism where
  /-- The direct image `Rf_* : D_X ⥤ D_Y`. -/
  pushforward {X Y : C} (f : X ⟶ Y) : D X ⥤ D Y
  /-- The direct image with proper supports `Rf_! : D_X ⥤ D_Y`. -/
  pushforwardProper {X Y : C} (f : X ⟶ Y) : D X ⥤ D Y
  /-- The inverse image `f^* : D_Y ⥤ D_X`. -/
  pullback {X Y : C} (f : X ⟶ Y) : D Y ⥤ D X
  /-- The exceptional inverse image `f^! : D_Y ⥤ D_X`. -/
  pullbackShriek {X Y : C} (f : X ⟶ Y) : D Y ⥤ D X
  /-- The commutation of `Rf_*` with the shift. -/
  [commShift_pushforward : ∀ {X Y : C} (f : X ⟶ Y), (pushforward f).CommShift ℤ]
  /-- The commutation of `Rf_!` with the shift. -/
  [commShift_pushforwardProper : ∀ {X Y : C} (f : X ⟶ Y), (pushforwardProper f).CommShift ℤ]
  /-- The commutation of `f^*` with the shift. -/
  [commShift_pullback : ∀ {X Y : C} (f : X ⟶ Y), (pullback f).CommShift ℤ]
  /-- The commutation of `f^!` with the shift. -/
  [commShift_pullbackShriek : ∀ {X Y : C} (f : X ⟶ Y), (pullbackShriek f).CommShift ℤ]
  /-- `Rf_*` is triangulated: it sends distinguished triangles to distinguished triangles. -/
  [isTriangulated_pushforward : ∀ {X Y : C} (f : X ⟶ Y), (pushforward f).IsTriangulated]
  /-- `Rf_!` is triangulated: it sends distinguished triangles to distinguished triangles. -/
  [isTriangulated_pushforwardProper :
    ∀ {X Y : C} (f : X ⟶ Y), (pushforwardProper f).IsTriangulated]
  /-- `f^*` is triangulated: it sends distinguished triangles to distinguished triangles. -/
  [isTriangulated_pullback : ∀ {X Y : C} (f : X ⟶ Y), (pullback f).IsTriangulated]
  /-- `f^!` is triangulated: it sends distinguished triangles to distinguished triangles. -/
  [isTriangulated_pullbackShriek : ∀ {X Y : C} (f : X ⟶ Y), (pullbackShriek f).IsTriangulated]
  /-- `f^* ⊣ Rf_*`. -/
  adjPullback {X Y : C} (f : X ⟶ Y) : pullback f ⊣ pushforward f
  /-- `Rf_! ⊣ f^!`: the exceptional inverse image is the right adjoint of `Rf_!`. -/
  adjShriek {X Y : C} (f : X ⟶ Y) : pushforwardProper f ⊣ pullbackShriek f
  /-- `(𝟙 X)^* ≅ 𝟭`. -/
  pullbackId (X : C) : pullback (𝟙 X) ≅ 𝟭 (D X)
  /-- Transitivity `(g ∘ f)^* ≅ f^* g^*`. -/
  pullbackComp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : pullback (f ≫ g) ≅ pullback g ⋙ pullback f
  /-- Associativity of `pullbackComp`: `f ↦ f^*` is a pseudofunctor on `Cᵒᵖ`. -/
  pullback_assoc {X Y Z W : C} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) :
    (pullbackComp (f ≫ g) h).hom ≫ Functor.whiskerLeft (pullback h) (pullbackComp f g).hom ≫
      (Functor.associator _ _ _).inv ≫ Functor.whiskerRight (pullbackComp g h).inv (pullback f) ≫
        (pullbackComp f (g ≫ h)).inv = eqToHom (by rw [Category.assoc]) := by cat_disch
  /-- Unit law of `pullbackComp` and `pullbackId` on the left. -/
  pullback_id_comp {X Y : C} (f : X ⟶ Y) :
    (pullbackComp (𝟙 X) f).hom ≫ Functor.whiskerLeft (pullback f) (pullbackId X).hom ≫
      (Functor.rightUnitor _).hom = eqToHom (by rw [Category.id_comp]) := by cat_disch
  /-- Unit law of `pullbackComp` and `pullbackId` on the right. -/
  pullback_comp_id {X Y : C} (f : X ⟶ Y) :
    (pullbackComp f (𝟙 Y)).hom ≫ Functor.whiskerRight (pullbackId Y).hom (pullback f) ≫
      (Functor.leftUnitor _).hom = eqToHom (by rw [Category.comp_id]) := by cat_disch
  /-- `(𝟙 X)^! ≅ 𝟭`. -/
  pullbackShriekId (X : C) : pullbackShriek (𝟙 X) ≅ 𝟭 (D X)
  /-- Transitivity `(g ∘ f)^! ≅ f^! g^!`. -/
  pullbackShriekComp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullbackShriek (f ≫ g) ≅ pullbackShriek g ⋙ pullbackShriek f
  /-- Associativity of `pullbackShriekComp`: `f ↦ f^!` is a pseudofunctor on `Cᵒᵖ`. -/
  pullbackShriek_assoc {X Y Z W : C} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) :
    (pullbackShriekComp (f ≫ g) h).hom ≫
      Functor.whiskerLeft (pullbackShriek h) (pullbackShriekComp f g).hom ≫
        (Functor.associator _ _ _).inv ≫
          Functor.whiskerRight (pullbackShriekComp g h).inv (pullbackShriek f) ≫
            (pullbackShriekComp f (g ≫ h)).inv = eqToHom (by rw [Category.assoc]) := by cat_disch
  /-- Unit law of `pullbackShriekComp` and `pullbackShriekId` on the left. -/
  pullbackShriek_id_comp {X Y : C} (f : X ⟶ Y) :
    (pullbackShriekComp (𝟙 X) f).hom ≫
      Functor.whiskerLeft (pullbackShriek f) (pullbackShriekId X).hom ≫
        (Functor.rightUnitor _).hom = eqToHom (by rw [Category.id_comp]) := by cat_disch
  /-- Unit law of `pullbackShriekComp` and `pullbackShriekId` on the right. -/
  pullbackShriek_comp_id {X Y : C} (f : X ⟶ Y) :
    (pullbackShriekComp f (𝟙 Y)).hom ≫
      Functor.whiskerRight (pullbackShriekId Y).hom (pullbackShriek f) ≫
        (Functor.leftUnitor _).hom = eqToHom (by rw [Category.comp_id]) := by cat_disch
  /-- The forget-supports morphism `Rf_! ⟶ Rf_*`. -/
  forgetSupports {X Y : C} (f : X ⟶ Y) : pushforwardProper f ⟶ pushforward f
  /-- `Rf_! ⟶ Rf_*` for `f = 𝟙 X` is `R𝟙_! ≅ 𝟭 ≅ R𝟙_*`, the isomorphisms conjugate to
  `pullbackShriekId` and `pullbackId`. -/
  forgetSupports_id (X : C) : forgetSupports (𝟙 X) =
    ((conjugateIsoEquiv Adjunction.id (adjShriek (𝟙 X))).symm (pullbackShriekId X).symm).hom ≫
      (conjugateIsoEquiv (adjPullback (𝟙 X)) Adjunction.id (pullbackId X).symm).inv := by
    cat_disch
  /-- `Rf_! ⟶ Rf_*` is compatible with composition, through the isomorphisms
  `R(g ∘ f)_! ≅ Rg_! Rf_!` and `R(g ∘ f)_* ≅ Rg_* Rf_*` conjugate to `pullbackShriekComp` and
  `pullbackComp`. -/
  forgetSupports_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : forgetSupports (f ≫ g) =
    ((conjugateIsoEquiv ((adjShriek f).comp (adjShriek g)) (adjShriek (f ≫ g))).symm
        (pullbackShriekComp f g).symm).hom ≫ (forgetSupports f ◫ forgetSupports g) ≫
      (conjugateIsoEquiv (adjPullback (f ≫ g)) ((adjPullback g).comp (adjPullback f))
        (pullbackComp f g).symm).inv := by
    cat_disch

attribute [instance] FourFunctorFormalism.commShift_pushforward
  FourFunctorFormalism.commShift_pushforwardProper FourFunctorFormalism.commShift_pullback
  FourFunctorFormalism.commShift_pullbackShriek FourFunctorFormalism.isTriangulated_pushforward
  FourFunctorFormalism.isTriangulated_pushforwardProper
  FourFunctorFormalism.isTriangulated_pullback FourFunctorFormalism.isTriangulated_pullbackShriek

variable {C D}

namespace FourFunctorFormalism

variable (F : FourFunctorFormalism C D)

/-- `R𝟙_* ≅ 𝟭`, the conjugate of `(𝟙 X)^* ≅ 𝟭` under `f^* ⊣ Rf_*`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §5.3, unnumbered (prose).
Catalogue: rt-con-six-functor-formalism. -/
noncomputable def pushforwardId (X : C) : F.pushforward (𝟙 X) ≅ 𝟭 (D X) :=
  conjugateIsoEquiv (F.adjPullback (𝟙 X)) Adjunction.id (F.pullbackId X).symm

/-- `R(g ∘ f)_* ≅ Rg_* Rf_*`, the conjugate of `(g ∘ f)^* ≅ f^* g^*` under `f^* ⊣ Rf_*`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §5.3, unnumbered (prose).
Catalogue: rt-con-six-functor-formalism. -/
noncomputable def pushforwardComp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    F.pushforward (f ≫ g) ≅ F.pushforward f ⋙ F.pushforward g :=
  conjugateIsoEquiv (F.adjPullback (f ≫ g)) ((F.adjPullback g).comp (F.adjPullback f))
    (F.pullbackComp f g).symm

/-- `R𝟙_! ≅ 𝟭`, the conjugate of `(𝟙 X)^! ≅ 𝟭` under `Rf_! ⊣ f^!`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §5.3, unnumbered (prose).
Catalogue: rt-con-six-functor-formalism. -/
noncomputable def pushforwardProperId (X : C) : F.pushforwardProper (𝟙 X) ≅ 𝟭 (D X) :=
  (conjugateIsoEquiv Adjunction.id (F.adjShriek (𝟙 X))).symm (F.pullbackShriekId X).symm

/-- `R(g ∘ f)_! ≅ Rg_! Rf_!`, the conjugate of `(g ∘ f)^! ≅ f^! g^!` under `Rf_! ⊣ f^!`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §5.3, unnumbered (prose).
Catalogue: rt-con-six-functor-formalism. -/
noncomputable def pushforwardProperComp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    F.pushforwardProper (f ≫ g) ≅ F.pushforwardProper f ⋙ F.pushforwardProper g :=
  (conjugateIsoEquiv ((F.adjShriek f).comp (F.adjShriek g)) (F.adjShriek (f ≫ g))).symm
    (F.pullbackShriekComp f g).symm

end FourFunctorFormalism

/-- Property 0: the four direct and inverse image functors, the duality `𝔻` on each `D_S` and
the tensor action `D'(S) × D_S → D_S` preserve the family `N` of subcategories, so that they
descend to the quotients `D_S / N_S`. In the source `D_S = D(S × Bun_n)` with functors along
`f × id`, `N_S` its degenerate subcategory, `𝔻` Verdier duality and `D'(S) = D(S)`.
See more: Gaitsgory, *On a vanishing conjecture appearing in the geometric Langlands
correspondence*, Property 0, §2.12.
Catalogue: rt-def-property-0-quotient-categories-inherit-six-functor-formalism. -/
structure FourFunctorFormalism.DescendsToQuotient (F : FourFunctorFormalism C D)
    (N : ∀ X, ObjectProperty (D X)) (𝔻 : ∀ X, (D X)ᵒᵖ ⥤ D X) {E : C → Type u₃}
    [∀ X, Category.{v₃} (E X)] (act : ∀ X, E X ⥤ D X ⥤ D X) : Prop where
  /-- `f^*` preserves `N`. -/
  pullback {X Y : C} (f : X ⟶ Y) (K : D Y) : N Y K → N X ((F.pullback f).obj K)
  /-- `f^!` preserves `N`. -/
  pullbackShriek {X Y : C} (f : X ⟶ Y) (K : D Y) : N Y K → N X ((F.pullbackShriek f).obj K)
  /-- `Rf_*` preserves `N`. -/
  pushforward {X Y : C} (f : X ⟶ Y) (K : D X) : N X K → N Y ((F.pushforward f).obj K)
  /-- `Rf_!` preserves `N`. -/
  pushforwardProper {X Y : C} (f : X ⟶ Y) (K : D X) :
    N X K → N Y ((F.pushforwardProper f).obj K)
  /-- The duality preserves `N`. -/
  duality (X : C) (K : D X) : N X K → N X ((𝔻 X).obj (op K))
  /-- Tensoring with any `M` preserves `N`. -/
  tensor (X : C) (M : E X) (K : D X) : N X K → N X (((act X).obj M).obj K)

open ComplementaryLemmas.Perverse in
/-- The closed points `x` of `Y` at which the stalk of `K` has cohomology in degree `i`:
`H^i(x^*K) = Hom(E, x^*K[i])` is not zero, where `E` is the constant sheaf on the point.
See more: bbd-faisceaux-pervers p.103 -/
def FourFunctorFormalism.stalkSupport (F : FourFunctorFormalism C D)
    (S : SchemeCategory.{v₁, u₁, u₃} C) (E : D S.point) {Y : C} (K : D Y) (i : ℤ) :
    Set (S.scheme.obj Y).left :=
  {y | ∃ x : S.point ⟶ Y, y ∈ Set.range (S.scheme.map x).left ∧
    ∃ f : E ⟶ ((F.pullback x).obj K)⟦i⟧, f ≠ 0}

variable (C D)

open ComplementaryLemmas.Perverse in
/-- The notation `D(Y)`, for `Y` a scheme of finite type over an algebraically closed field: the
derived category of `ℚ_ℓ`-adic sheaves on `Y` with its perverse t-structure (whose heart is the
perverse sheaves, and in whose sense cohomological degrees are read), and `f_!, f_*, f^*, f^!` the
derived functors between these triangulated categories.

The categories and the functors are given abstractly, as a `FourFunctorFormalism` in which `f_!K`
vanishes outside the image of `f`; the t-structure is the perverse one for them: `K` lies in
`ᵖD^{≤0}(Y)` exactly when, for every `i`, the support of `H^i(K)` has dimension at most `-i`. The
cohomology of stalks is read off the constant sheaf on the point, which is part of the data: its
shifts would shift all degrees, and its endomorphisms, the coefficients, may form any ring instead
of `ℚ_ℓ`. The source uses the notation for algebraic stacks too; they are not covered here.
See more: bbd-faisceaux-pervers p.103
See more: Frenkel–Gaitsgory–Vilonen, *Whittaker patterns*, §0.3, unnumbered.
Catalogue: rt-not-derived-category-perverse-sheaves. -/
structure PerverseFourFunctorFormalism extends FourFunctorFormalism C D where
  /-- The objects of `C` are schemes of finite type over an algebraically closed field. -/
  schemes : SchemeCategory.{v₁, u₁, u₃} C
  /-- `f_!K` vanishes outside the image of `f`: if the image of `g` does not meet it, then
  `g^*f_!K = 0`. -/
  isZero_of_disjoint {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) (K : D X) :
    Disjoint (Set.range (schemes.scheme.map f).left) (Set.range (schemes.scheme.map g).left) →
      IsZero ((pullback g).obj ((pushforwardProper f).obj K))
  /-- The constant sheaf `ℚ_ℓ` on the point. -/
  constant : D schemes.point
  isLine_constant : IsLine constant
  /-- The perverse t-structure on `D(Y)`. -/
  perverse (X : C) : TStructure (D X)
  /-- The support condition: `K ∈ ᵖD^{≤0}` if and only if `dim Supp H^i(K) ≤ -i` for all `i`. -/
  le_zero_iff {X : C} (K : D X) : (perverse X).le 0 K ↔ ∀ (i : ℤ) (n : ℕ),
    n ≤ topologicalKrullDim (closure (toFourFunctorFormalism.stalkSupport schemes constant K i)) →
      (n : ℤ) ≤ -i

variable {C D} [∀ X, IsTriangulated (D X)]

/-- Perverse cohomology `ᵖH^n : D(Y) ⥤ Perv(Y)`, the degree-`n` cohomology for the perverse
t-structure: the grading in which degrees on `D(Y)` are read.
See more: Frenkel–Gaitsgory–Vilonen, *Whittaker patterns*, §0.3, unnumbered.
Catalogue: rt-not-derived-category-perverse-sheaves. -/
noncomputable def PerverseFourFunctorFormalism.perverseCohomology
    (P : PerverseFourFunctorFormalism C D) (X : C) (n : ℤ) :
    D X ⥤ (P.perverse X).heart.FullSubcategory :=
  (P.perverse X).homology n

namespace Recollement

variable {DF D' DU : Type*} [Category* DF] [Category* D'] [Category* DU] [Preadditive DF]
  [Preadditive D'] [Preadditive DU] [HasZeroObject DF] [HasZeroObject D'] [HasZeroObject DU]
  [HasShift DF ℤ] [HasShift D' ℤ] [HasShift DU ℤ] [∀ n : ℤ, (shiftFunctor DF n).Additive]
  [∀ n : ℤ, (shiftFunctor D' n).Additive] [∀ n : ℤ, (shiftFunctor DU n).Additive]
  [Pretriangulated DF] [Pretriangulated D'] [Pretriangulated DU] (R : Recollement DF D' DU)

/-- The canonical morphism (1.4.6.1) `i^! ⟶ i^*`, the composite `i^! ≅ i^*i_*i^! ⟶ i^*` of
the inverse of the (invertible) counit of `i^* ⊣ i_*` and `i^*` of the counit of `i_* ⊣ i^!`;
`i_*` of it is `i_*i^! ⟶ 𝟭 ⟶ i_*i^*`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §1.4.6 a)-b), eq. (1.4.6.1)-(1.4.6.2).
Catalogue: rt-con-canonical-morphisms-i-i-j-j. -/
noncomputable def iUpperShriekToIUpperStar : R.iUpperShriek ⟶ R.iUpperStar :=
  Functor.whiskerLeft R.iUpperShriek (inv R.adjI.counit) ≫
    Functor.whiskerRight R.adjIShriek.counit R.iUpperStar

variable {tU : TStructure DU} {tF : TStructure DF}

/-- The perverse comparison morphism (1.4.21.1) `ᵖi^! ⟶ ᵖi^*` on the heart of the glued
t-structure: on `A`, `ᵖH^0` of `i^!A ⟶ i^*A`, i.e. `ᵖi^!A ⟶ i^!A ⟶ i^*A ⟶ ᵖi^*A`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §1.4.21, unnumbered, prose.
Catalogue: rt-con-canonical-comparison-morphisms-p-i-p-i-p-j-p-j-their-section. -/
noncomputable def pHeartIUpperShriekToIUpperStar [IsTriangulated DF]
    (g : R.GluedTStructure tU tF) :
    R.iUpperShriek.pHeart g.t tF ⟶ R.iUpperStar.pHeart g.t tF :=
  Functor.whiskerLeft g.t.heart.ι (Functor.whiskerRight R.iUpperShriekToIUpperStar (tF.homology 0))

/-- The perverse comparison morphism (1.4.21.3) `ᵖj_! ⟶ ᵖj_*` into the heart of the glued
t-structure: on `B`, `ᵖH^0` of `j_!B ⟶ j_*B`, i.e. `ᵖj_!B ⟶ ᵖj_*B` with
`j_!B ⟶ ᵖj_!B ⟶ ᵖj_*B ⟶ j_*B` the canonical morphism (1.4.6.2).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §1.4.21, unnumbered, prose.
Catalogue: rt-con-canonical-comparison-morphisms-p-i-p-i-p-j-p-j-their-section. -/
noncomputable def pHeartCanonicalMap [IsTriangulated D'] (g : R.GluedTStructure tU tF) :
    R.jLowerShriek.pHeart tU g.t ⟶ R.jLowerStar.pHeart tU g.t :=
  Functor.whiskerLeft tU.heart.ι (Functor.whiskerRight R.canonicalMap (g.t.homology 0))

end Recollement

end Triangulated

end CategoryTheory
