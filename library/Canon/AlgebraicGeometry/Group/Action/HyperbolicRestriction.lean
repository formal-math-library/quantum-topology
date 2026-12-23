import Canon.AlgebraicGeometry.Group.Action.Interpolation
import Canon.AlgebraicGeometry.Perverse.SingularSupport
import Canon.CategoryTheory.Triangulated.Subcategory
import Mathlib.CategoryTheory.Functor.KanExtension.Basic
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes

universe w u v₁ v₂ u₁ u₂

open CategoryTheory Limits Opposite

noncomputable section

namespace AlgebraicGeometry

variable {k : Type u} [CommRing k]

namespace GmAction

variable {Z : CommAlgCat.{u} k ⥤ Type (max u w)} (a : GmAction Z)

/-- `Z⁻ ×_Z Z̃`, the fibre product of `p⁻ : Z⁻ → Z` and `π₁ : Z̃ → Z`.
See more: drinfeld-gaitsgory-braden, Section 2.6.1, equation (2.15).
Catalogue: rt-con-fiber-products-z-z-interpolation-space-z. -/
abbrev repellerInterpolationPullback : CommAlgCat.{u} k ⥤ Type (max u w) :=
  pullback (a.attractorToSpace (-1)) a.interpolationProj₁

/-- `Z̃ ×_Z Z⁺`, the fibre product of `π₂ : Z̃ → Z` and `p⁺ : Z⁺ → Z`.
See more: drinfeld-gaitsgory-braden, Section 2.6.1, equation (2.16).
Catalogue: rt-con-fiber-products-z-z-interpolation-space-z. -/
abbrev interpolationAttractorPullback : CommAlgCat.{u} k ⥤ Type (max u w) :=
  pullback a.interpolationProj₂ (a.attractorToSpace 1)

/-- The coordinate `τᵢ : X_t → 𝔸¹`, on coordinate rings `R[X] → R[τ₁, τ₂]/(τ₁τ₂ − t)`,
`X ↦ τᵢ` (`τ₁` for `i = 0`, `τ₂` for `i = 1`).
See more: drinfeld-gaitsgory-braden, Section 2.6.2, equations (2.17)-(2.18).
Catalogue: rt-con-composed-maps-1-x-z-fiber-products-interpolation-space. -/
abbrev hyperbolaCoord (R : CommAlgCat.{u} k) (t : R) (i : Fin 2) :
    polyFunctor.obj R ⟶ hyperbolaRing R t :=
  CommAlgCat.ofHom ((Polynomial.aeval (hyperbolaRing.τ R t i)).restrictScalars k)

/-- `τᵢ` on constants, `C r ↦ r`.
Definition obligation of `weightedAttractorToInterpolation`, `lineAttractorToPullback` and
`lineRepellerToPullback`.
See more: drinfeld-gaitsgory-braden, Section 2.6.2, equations (2.17)-(2.18).
Catalogue: rt-con-composed-maps-1-x-z-fiber-products-interpolation-space. -/
lemma hyperbolaCoord_C {R : CommAlgCat.{u} k} (t : R) (i : Fin 2) (r : R) :
    (hyperbolaCoord R t i).hom (Polynomial.C r : Polynomial R) = (hyperbolaRing.ι R t).hom r := by
  change Polynomial.aeval (hyperbolaRing.τ R t i) (Polynomial.C r) = _
  exact Polynomial.aeval_C _ _

/-- `τᵢ` on the variable, `X ↦ τᵢ`.
Definition obligation of `weightedAttractorToInterpolation`, `lineAttractorToPullback` and
`lineRepellerToPullback`.
See more: drinfeld-gaitsgory-braden, Section 2.6.2, equations (2.17)-(2.18).
Catalogue: rt-con-composed-maps-1-x-z-fiber-products-interpolation-space. -/
lemma hyperbolaCoord_X {R : CommAlgCat.{u} k} (t : R) (i : Fin 2) :
    (hyperbolaCoord R t i).hom (Polynomial.X : Polynomial R) = hyperbolaRing.τ R t i := by
  change Polynomial.aeval (hyperbolaRing.τ R t i) (Polynomial.X : Polynomial R) = _
  exact Polynomial.aeval_X _

/-- `τᵢ` on `C c * X`, `C c * X ↦ c τᵢ`.
Definition obligation of `lineAttractorToPullback` and `lineRepellerToPullback`.
See more: drinfeld-gaitsgory-braden, Section 2.6.2, equations (2.17)-(2.18).
Catalogue: rt-con-composed-maps-1-x-z-fiber-products-interpolation-space. -/
private lemma hyperbolaCoord_C_mul_X {R : CommAlgCat.{u} k} (t : R) (i : Fin 2) (c : R) :
    (hyperbolaCoord R t i).hom (Polynomial.C c * Polynomial.X : Polynomial R) =
      (hyperbolaRing.ι R t).hom c * hyperbolaRing.τ R t i := by
  change Polynomial.aeval (hyperbolaRing.τ R t i) (Polynomial.C c * Polynomial.X) = _
  rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
  rfl

/-- `X ↦ c X` fixes constants.
Definition obligation of `lineAttractorToPullback` and `lineRepellerToPullback`.
See more: drinfeld-gaitsgory-braden, Section 2.6.2, equations (2.17)-(2.18).
Catalogue: rt-con-composed-maps-1-x-z-fiber-products-interpolation-space. -/
private lemma polyScale_C {R : CommAlgCat.{u} k} (c r : R) :
    (polyScale c).hom (Polynomial.C r : Polynomial R) = (Polynomial.C r : Polynomial R) := by
  change (Polynomial.aeval (Polynomial.C c * Polynomial.X : Polynomial R) (Polynomial.C r) :
    Polynomial R) = _
  exact Polynomial.aeval_C _ _

/-- `X ↦ c X` on the variable.
Definition obligation of `lineAttractorToPullback` and `lineRepellerToPullback`.
See more: drinfeld-gaitsgory-braden, Section 2.6.2, equations (2.17)-(2.18).
Catalogue: rt-con-composed-maps-1-x-z-fiber-products-interpolation-space. -/
private lemma polyScale_X {R : CommAlgCat.{u} k} (c : R) :
    (polyScale c).hom (Polynomial.X : Polynomial R) =
      (Polynomial.C c * Polynomial.X : Polynomial R) := by
  change (Polynomial.aeval (Polynomial.C c * Polynomial.X : Polynomial R) Polynomial.X :
    Polynomial R) = _
  exact Polynomial.aeval_X _

/-- Evaluation at `c` on constants.
Definition obligation of `lineAttractorToPullback` and `lineRepellerToPullback`.
See more: drinfeld-gaitsgory-braden, Section 2.6.2, equations (2.17)-(2.18).
Catalogue: rt-con-composed-maps-1-x-z-fiber-products-interpolation-space. -/
lemma polyEval_C {R : CommAlgCat.{u} k} (c r : R) :
    (polyEval c).hom (Polynomial.C r : Polynomial R) = r := by
  change Polynomial.aeval c (Polynomial.C r) = r
  exact Polynomial.aeval_C _ _

/-- Evaluation at `c` on `C r * X`.
Definition obligation of `lineAttractorToPullback` and `lineRepellerToPullback`.
See more: drinfeld-gaitsgory-braden, Section 2.6.2, equations (2.17)-(2.18).
Catalogue: rt-con-composed-maps-1-x-z-fiber-products-interpolation-space. -/
private lemma polyEval_C_mul_X {R : CommAlgCat.{u} k} (c r : R) :
    (polyEval c).hom (Polynomial.C r * Polynomial.X : Polynomial R) = r * c := by
  change Polynomial.aeval c (Polynomial.C r * Polynomial.X) = r * c
  rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
  rfl

/-- `R[X] → R'[X]` on constants.
Definition obligation of `weightedAttractorToInterpolation`.
See more: drinfeld-gaitsgory-braden, Section 2.6.2, equations (2.17)-(2.18).
Catalogue: rt-con-composed-maps-1-x-z-fiber-products-interpolation-space. -/
private lemma polyFunctor_map_C {R R' : CommAlgCat.{u} k} (φ : R ⟶ R') (r : R) :
    (polyFunctor.map φ).hom (Polynomial.C r : Polynomial R) =
      (Polynomial.C (φ.hom r) : Polynomial R') := by
  change Polynomial.map (φ.hom : R →+* R') (Polynomial.C r) = _
  exact Polynomial.map_C _

/-- `R[X] → R'[X]` on the variable.
Definition obligation of `weightedAttractorToInterpolation`.
See more: drinfeld-gaitsgory-braden, Section 2.6.2, equations (2.17)-(2.18).
Catalogue: rt-con-composed-maps-1-x-z-fiber-products-interpolation-space. -/
private lemma polyFunctor_map_X {R R' : CommAlgCat.{u} k} (φ : R ⟶ R') :
    (polyFunctor.map φ).hom (Polynomial.X : Polynomial R) = (Polynomial.X : Polynomial R') := by
  change Polynomial.map (φ.hom : R →+* R') Polynomial.X = _
  exact Polynomial.map_X _

/-- Maps out of `R[X]` agree if they agree on `Polynomial.C r` and `Polynomial.X`.
Definition obligation of `weightedAttractorToInterpolation`, `lineAttractorToPullback` and
`lineRepellerToPullback`.
See more: drinfeld-gaitsgory-braden, Section 2.6.2, equations (2.17)-(2.18).
Catalogue: rt-con-composed-maps-1-x-z-fiber-products-interpolation-space. -/
lemma polyHom_ext {R S : CommAlgCat.{u} k} {f g : polyFunctor.obj R ⟶ S}
    (hC : ∀ r : R, f.hom (Polynomial.C r : Polynomial R) = g.hom (Polynomial.C r))
    (hX : f.hom (Polynomial.X : Polynomial R) = g.hom Polynomial.X) : f = g :=
  CommAlgCat.hom_ext (Polynomial.algHom_ext' (AlgHom.ext hC) hX)

/-- The map out of `R[τ₁, τ₂]/(τ₁τ₂ − t)` given by `(x, y)` sends `τ₁ ↦ x`, `τ₂ ↦ y`.
Definition obligation of `weightedAttractorToInterpolation`, `lineAttractorToPullback` and
`lineRepellerToPullback`.
See more: drinfeld-gaitsgory-braden, §2.2.1, unnumbered.
Catalogue: rt-con-composed-maps-1-x-z-fiber-products-interpolation-space. -/
lemma hyperbolaRing_lift_τ {R S : CommAlgCat.{u} k} {t : R} (f : R ⟶ S) (x y : S)
    (h : x * y = f.hom t) (i : Fin 2) :
    (hyperbolaRing.lift f x y h).hom (hyperbolaRing.τ R t i) = ![x, y] i := by
  refine (hyperbolaRing.lift_mk f x y h _).trans ?_
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, MvPolynomial.map_X, MvPolynomial.aeval_X]

/-- The map out of `R[τ₁, τ₂]/(τ₁τ₂ − t)` extending `f` restricts to `f` on `R`.
Definition obligation of `weightedAttractorToInterpolation`, `lineAttractorToPullback` and
`lineRepellerToPullback`.
See more: drinfeld-gaitsgory-braden, §2.2.1, unnumbered.
Catalogue: rt-con-composed-maps-1-x-z-fiber-products-interpolation-space. -/
lemma hyperbolaRing_lift_ι {R S : CommAlgCat.{u} k} {t : R} (f : R ⟶ S) (x y : S)
    (h : x * y = f.hom t) (r : R) :
    (hyperbolaRing.lift f x y h).hom ((hyperbolaRing.ι R t).hom r) = f.hom r := by
  refine (hyperbolaRing.lift_mk f x y h (MvPolynomial.C r)).trans ?_
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, MvPolynomial.map_C, RingHom.coe_coe,
    MvPolynomial.algHom_C, Algebra.algebraMap_self, RingHom.id_apply]

/-- `τᵢ` commutes with base change along `φ : R → R'`.
Definition obligation of `weightedAttractorToInterpolation`.
See more: drinfeld-gaitsgory-braden, Section 2.6.2, equations (2.17)-(2.18).
Catalogue: rt-con-composed-maps-1-x-z-fiber-products-interpolation-space. -/
@[reassoc]
private lemma hyperbolaCoord_comp_map' {R R' : CommAlgCat.{u} k} (φ : R ⟶ R') (t : R) (t' : R')
    (h : φ.hom t = t') (i : Fin 2) :
    hyperbolaCoord R t i ≫ hyperbolaRing.map' φ t t' h =
      polyFunctor.map φ ≫ hyperbolaCoord R' t' i := by
  refine polyHom_ext (fun r => ?_) ?_
  · change (hyperbolaRing.map' φ t t' h).hom ((hyperbolaCoord R t i).hom (Polynomial.C r)) =
      (hyperbolaCoord R' t' i).hom ((polyFunctor.map φ).hom (Polynomial.C r))
    rw [hyperbolaCoord_C, polyFunctor_map_C, hyperbolaCoord_C]
    exact hyperbolaRing_lift_ι _ _ _ _ r
  · change (hyperbolaRing.map' φ t t' h).hom ((hyperbolaCoord R t i).hom Polynomial.X) =
      (hyperbolaCoord R' t' i).hom ((polyFunctor.map φ).hom Polynomial.X)
    rw [hyperbolaCoord_X, polyFunctor_map_X, hyperbolaCoord_X]
    refine (hyperbolaRing_lift_τ _ _ _ _ i).trans ?_
    fin_cases i <;> rfl

/-- `τ₁(s · x) = s τ₁(x)` for the anti-diagonal action on `X_t` (weight `1`).
Definition obligation of `lineAttractorToPullback` (the weight-`1` scaling of `τ₁`).
See more: drinfeld-gaitsgory-braden, Section 2.6.2, equation (2.17).
Catalogue: rt-con-composed-maps-1-x-z-fiber-products-interpolation-space. -/
lemma hyperbolaCoord_zero_comp_scale {R : CommAlgCat.{u} k} (s : Rˣ) (t : R) :
    hyperbolaCoord R t 0 ≫ hyperbolaRing.scale s t =
      polyScale ((s ^ (1 : ℤ) : Rˣ) : R) ≫ hyperbolaCoord R t 0 := by
  rw [zpow_one]
  refine polyHom_ext (fun r => ?_) ?_
  · change (hyperbolaRing.scale s t).hom ((hyperbolaCoord R t 0).hom (Polynomial.C r)) =
      (hyperbolaCoord R t 0).hom ((polyScale (s : R)).hom (Polynomial.C r))
    rw [hyperbolaCoord_C, polyScale_C, hyperbolaCoord_C]
    exact hyperbolaRing_lift_ι _ _ _ _ r
  · change (hyperbolaRing.scale s t).hom ((hyperbolaCoord R t 0).hom Polynomial.X) =
      (hyperbolaCoord R t 0).hom ((polyScale (s : R)).hom Polynomial.X)
    rw [hyperbolaCoord_X, polyScale_X, hyperbolaCoord_C_mul_X]
    exact hyperbolaRing_lift_τ _ _ _ _ 0

/-- `τ₂(s · x) = s⁻¹ τ₂(x)` for the anti-diagonal action on `X_t` (weight `-1`).
Definition obligation of `lineRepellerToPullback` (the weight-`-1` scaling of `τ₂`).
See more: drinfeld-gaitsgory-braden, Section 2.6.2, equation (2.18).
Catalogue: rt-con-composed-maps-1-x-z-fiber-products-interpolation-space. -/
lemma hyperbolaCoord_one_comp_scale {R : CommAlgCat.{u} k} (s : Rˣ) (t : R) :
    hyperbolaCoord R t 1 ≫ hyperbolaRing.scale s t =
      polyScale ((s ^ (-1 : ℤ) : Rˣ) : R) ≫ hyperbolaCoord R t 1 := by
  rw [zpow_neg_one]
  refine polyHom_ext (fun r => ?_) ?_
  · change (hyperbolaRing.scale s t).hom ((hyperbolaCoord R t 1).hom (Polynomial.C r)) =
      (hyperbolaCoord R t 1).hom ((polyScale ((s⁻¹ : Rˣ) : R)).hom (Polynomial.C r))
    rw [hyperbolaCoord_C, polyScale_C, hyperbolaCoord_C]
    exact hyperbolaRing_lift_ι _ _ _ _ r
  · change (hyperbolaRing.scale s t).hom ((hyperbolaCoord R t 1).hom Polynomial.X) =
      (hyperbolaCoord R t 1).hom ((polyScale ((s⁻¹ : Rˣ) : R)).hom Polynomial.X)
    rw [hyperbolaCoord_X, polyScale_X, hyperbolaCoord_C_mul_X]
    exact hyperbolaRing_lift_τ _ _ _ _ 1

/-- `τ₁` at `σ₂(t) = (t, 1)` is `t`: `π₂(z ∘ τ₁) = z(t) = p⁺(t · z)`.
Definition obligation of `lineAttractorToPullback` (its pullback square).
See more: drinfeld-gaitsgory-braden, Section 2.6.2, equation (2.17).
Catalogue: rt-con-composed-maps-1-x-z-fiber-products-interpolation-space. -/
private lemma hyperbolaCoord_zero_comp_evalSection₂ {R : CommAlgCat.{u} k} (t : R) :
    hyperbolaCoord R t 0 ≫ hyperbolaRing.evalSection₂ t = polyScale t ≫ polyEval 1 := by
  refine polyHom_ext (fun r => ?_) ?_
  · change (hyperbolaRing.evalSection₂ t).hom ((hyperbolaCoord R t 0).hom (Polynomial.C r)) =
      (polyEval (1 : R)).hom ((polyScale t).hom (Polynomial.C r))
    rw [hyperbolaCoord_C, polyScale_C, polyEval_C]
    exact hyperbolaRing_lift_ι _ _ _ _ r
  · change (hyperbolaRing.evalSection₂ t).hom ((hyperbolaCoord R t 0).hom Polynomial.X) =
      (polyEval (1 : R)).hom ((polyScale t).hom Polynomial.X)
    rw [hyperbolaCoord_X, polyScale_X, polyEval_C_mul_X, mul_one]
    exact hyperbolaRing_lift_τ _ _ _ _ 0

/-- `τ₂` at `σ₁(t) = (1, t)` is `t`: `π₁(z ∘ τ₂) = z(t) = p⁻(t * z)`.
Definition obligation of `lineRepellerToPullback` (its pullback square).
See more: drinfeld-gaitsgory-braden, Section 2.6.2, equation (2.18).
Catalogue: rt-con-composed-maps-1-x-z-fiber-products-interpolation-space. -/
private lemma hyperbolaCoord_one_comp_evalSection₁ {R : CommAlgCat.{u} k} (t : R) :
    hyperbolaCoord R t 1 ≫ hyperbolaRing.evalSection₁ t = polyScale t ≫ polyEval 1 := by
  refine polyHom_ext (fun r => ?_) ?_
  · change (hyperbolaRing.evalSection₁ t).hom ((hyperbolaCoord R t 1).hom (Polynomial.C r)) =
      (polyEval (1 : R)).hom ((polyScale t).hom (Polynomial.C r))
    rw [hyperbolaCoord_C, polyScale_C, polyEval_C]
    exact hyperbolaRing_lift_ι _ _ _ _ r
  · change (hyperbolaRing.evalSection₁ t).hom ((hyperbolaCoord R t 1).hom Polynomial.X) =
      (polyEval (1 : R)).hom ((polyScale t).hom Polynomial.X)
    rw [hyperbolaCoord_X, polyScale_X, polyEval_C_mul_X, mul_one]
    exact hyperbolaRing_lift_τ _ _ _ _ 1

/-- `𝔸¹ × W`, `R ↦ R × W(R)`.
See more: drinfeld-gaitsgory-braden, Section 2.6.2, equations (2.17)-(2.18).
Catalogue: rt-con-composed-maps-1-x-z-fiber-products-interpolation-space. -/
abbrev lineProd (W : CommAlgCat.{u} k ⥤ Type (max u w)) : CommAlgCat.{u} k ⥤ Type (max u w) :=
  FunctorToTypes.prod (forget (CommAlgCat.{u} k) ⋙ uliftFunctor.{w}) W

/-- An `𝔸¹`-action as a map `𝔸¹ × W → W`, `(r, x) ↦ r · x`.
See more: drinfeld-gaitsgory-braden, Section 2.6.2, equations (2.17)-(2.18).
Catalogue: rt-con-composed-maps-1-x-z-fiber-products-interpolation-space. -/
def A1Extension.smulMap {W : CommAlgCat.{u} k ⥤ Type (max u w)} {b : GmAction W}
    (e : b.A1Extension) : lineProd.{w} W ⟶ W where
  app _ := ↾fun x => e.smul x.1.down x.2
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun x => (e.map_smul g x.1.down x.2).symm

/-- `𝔸¹ × Maps_{𝔾ₘ}(𝔸¹_{(n)}, Z) → Z̃`, `(t, z) ↦ (t, z ∘ τᵢ)`, for a coordinate `τᵢ` of
weight `n` on `X_t` (`hscale`): (2.12) for `n = 1`, `i = 0`, and (2.14) for `n = -1`, `i = 1`.
See more: drinfeld-gaitsgory-braden, Section 2.6.2, equations (2.17)-(2.18).
Catalogue: rt-con-composed-maps-1-x-z-fiber-products-interpolation-space. -/
def weightedAttractorToInterpolation (n : ℤ) (i : Fin 2)
    (hscale : ∀ {R : CommAlgCat.{u} k} (s : Rˣ) (t : R), hyperbolaCoord R t i ≫
      hyperbolaRing.scale s t = polyScale ((s ^ n : Rˣ) : R) ≫ hyperbolaCoord R t i) :
    lineProd.{w} (a.weightedAttractor n).toFunctor ⟶ a.interpolationSpace where
  app R := ↾fun x => ⟨⟨x.1.down, Z.map (hyperbolaCoord R x.1.down i) x.2.1⟩,
    fun R' φ t' h s => by
      change Z.map _ (Z.map _ (Z.map _ x.2.1)) = a.smul _ (Z.map _ (Z.map _ x.2.1))
      simp only [← Functor.map_comp_apply, Category.assoc]
      rw [hyperbolaCoord_comp_map'_assoc, hscale]
      simp only [Functor.map_comp_apply]
      rw [x.2.2 R' φ s]
      refine (a.map_smul _ _ _).trans (congrArg₂ (fun v y => a.smul v y) (Units.ext ?_) ?_)
      · exact hyperbolaCoord_C t' i (s : R')
      · rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, hyperbolaCoord_comp_map']⟩
  naturality R R' g := ConcreteCategory.hom_ext _ _
    fun (x : (lineProd.{w} (a.weightedAttractor n).toFunctor).obj R) => by
      refine Subtype.ext (Sigma.ext rfl (heq_of_eq ?_))
      change Z.map (hyperbolaCoord R' (g.hom x.1.down) i) (Z.map (polyFunctor.map g) x.2.1) =
        Z.map (hyperbolaRing.map g x.1.down) (Z.map (hyperbolaCoord R x.1.down i) x.2.1)
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, hyperbolaCoord_comp_map']

/-- The map (2.17) `𝔸¹ × Z⁺ → Z̃⁺ ×_{Z⁺} Z⁺ → Z̃ ×_Z Z⁺`, `(t, z) ↦ ((t, z ∘ τ₁), t · z)`: the
first leg is (2.12) followed by `p⁺`, the second the `𝔸¹`-action on `Z⁺`.
See more: drinfeld-gaitsgory-braden, Section 2.6.2, equation (2.17).
Catalogue: rt-con-composed-maps-1-x-z-fiber-products-interpolation-space. -/
def lineAttractorToPullback :
    lineProd.{w} a.attractor.toFunctor ⟶ a.interpolationAttractorPullback :=
  pullback.lift (a.weightedAttractorToInterpolation 1 0 hyperbolaCoord_zero_comp_scale)
    a.attractorA1Extension.smulMap (NatTrans.ext (funext fun R =>
      ConcreteCategory.hom_ext _ _ fun (x : (lineProd.{w} a.attractor.toFunctor).obj R) => by
        change Z.map (hyperbolaRing.evalSection₂ (R := R) x.1.down)
            (Z.map (hyperbolaCoord R x.1.down 0) x.2.1) =
          Z.map (polyEval (1 : R)) (Z.map (polyScale (R := R) x.1.down) x.2.1)
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply,
          hyperbolaCoord_zero_comp_evalSection₂]))

/-- The map (2.18) `𝔸¹ × Z⁻ → Z⁻ ×_{Z⁻} Z̃⁻ → Z⁻ ×_Z Z̃`, `(t, z) ↦ (t * z, (t, z ∘ τ₂))`: the
first leg is the `𝔸¹₋`-action on `Z⁻`, the second (2.14) followed by `p⁻`.
See more: drinfeld-gaitsgory-braden, Section 2.6.2, equation (2.18).
Catalogue: rt-con-composed-maps-1-x-z-fiber-products-interpolation-space. -/
def lineRepellerToPullback :
    lineProd.{w} a.repeller.toFunctor ⟶ a.repellerInterpolationPullback :=
  pullback.lift a.repellerA1Extension.smulMap
    (a.weightedAttractorToInterpolation (-1) 1 hyperbolaCoord_one_comp_scale)
    (NatTrans.ext (funext fun R => ConcreteCategory.hom_ext _ _
      fun (x : (lineProd.{w} a.repeller.toFunctor).obj R) => by
        change Z.map (polyEval (1 : R)) (Z.map (polyScale (R := R) x.1.down) x.2.1) =
          Z.map (hyperbolaRing.evalSection₁ (R := R) x.1.down)
            (Z.map (hyperbolaCoord R x.1.down 1) x.2.1)
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply,
          hyperbolaCoord_one_comp_evalSection₁]))

end GmAction

/-- The vector space `k^ι`, `R ↦ R^ι`.
See more: arinkin-gaitsgory-singular-support, §H.1.3.
Catalogue: rt-con-conical-hypersurface-h-quotient-stack-h-gm. -/
abbrev vectorSpace (ι : Type) : CommAlgCat.{u} k ⥤ Type u where
  obj R := ι → R
  map f := ↾fun v i => f (v i)

variable {ι : Type} [Fintype ι] {U : CommAlgCat.{u} k ⥤ Type u}

/-- The conical hypersurface `H = (V* × U) ×_{𝔸¹} pt ⊆ V* × U`, the zero locus of
`(φ, u) ↦ ⟨φ, s(u)⟩` for `s : U → V = k^ι`; `V* = k^ι` by the standard pairing.
See more: arinkin-gaitsgory-singular-support, §H.1.3.
Catalogue: rt-con-conical-hypersurface-h-quotient-stack-h-gm. -/
def conicalHypersurface (s : U ⟶ vectorSpace ι) :
    Subfunctor (FunctorToTypes.prod (vectorSpace.{u} (k := k) ι) U) where
  obj R := {x | ∑ i, x.1 i * s.app R x.2 i = 0}
  map {R R'} f x (h : ∑ i, x.1 i * s.app R x.2 i = 0) := by
    change ∑ i, f (x.1 i) * s.app R' (U.map f x.2) i = 0
    rw [NatTrans.naturality_apply s f x.2]
    change ∑ i, f (x.1 i) * f (s.app R x.2 i) = 0
    simp only [← map_mul, ← map_sum, h, map_zero]

/-- The conical `𝔾ₘ`-action on `H`, `t · (φ, u) = (tφ, u)`, lifting dilation on `V* × U`; the
quotient stack `𝓗 = H/𝔾ₘ` is carried by this presentation.
See more: arinkin-gaitsgory-singular-support, §H.1.3.
Catalogue: rt-con-conical-hypersurface-h-quotient-stack-h-gm. -/
def conicalHypersurfaceAction (s : U ⟶ vectorSpace ι) :
    GmAction (conicalHypersurface s).toFunctor where
  smul t x := ⟨(fun i => (t : _) * x.1.1 i, x.1.2), by
    have h : ∑ i, x.1.1 i * s.app _ x.1.2 i = 0 := x.2
    change ∑ i, (t : _) * x.1.1 i * s.app _ x.1.2 i = 0
    simp only [mul_assoc, ← Finset.mul_sum, h, mul_zero]⟩
  one_smul x := Subtype.ext (Prod.ext (funext fun _ => one_mul _) rfl)
  mul_smul s t x :=
    Subtype.ext (Prod.ext (funext fun _ => by simp only [Units.val_mul, mul_assoc]) rfl)
  map_smul f t x := Subtype.ext (Prod.ext (funext fun _ => map_mul f.hom _ _) rfl)

end AlgebraicGeometry

namespace ComplementaryLemmas

open AlgebraicGeometry CategoryTheory.Triangulated

variable {k : Type u} [CommRing k] (P : ObjectProperty (CommAlgCat.{u} k ⥤ Type w))

/-- A space `Z` of the class `P` with an action of `𝔾ₘ`, whose fixed points, attractor and
repeller belong to `P` too (a theorem for algebraic spaces of finite type over a field).
See more: drinfeld-gaitsgory-braden, Section 3.1.2.
Catalogue: rt-con-functors-their-pro-category-left-adjoints-bullet-bullet. -/
structure GmSpace where
  /-- The space `Z`. -/
  Z : P.FullSubcategory
  /-- The action of `𝔾ₘ` on `Z`. -/
  action : GmAction Z.obj
  prop_fixedPoints : P action.fixedPoints.toFunctor
  prop_attractor : P action.attractor.toFunctor
  prop_repeller : P action.repeller.toFunctor

namespace GmSpace

variable {P} (X : GmSpace P)

/-- The fixed points `Z⁰`. -/
abbrev Z₀ : P.FullSubcategory := ⟨_, X.prop_fixedPoints⟩

/-- The attractor `Z⁺`. -/
abbrev Zp : P.FullSubcategory := ⟨_, X.prop_attractor⟩

/-- The repeller `Z⁻`. -/
abbrev Zm : P.FullSubcategory := ⟨_, X.prop_repeller⟩

/-- `p⁺ : Z⁺ → Z`, `z ↦ z(1)`. -/
def pPlus : X.Zp ⟶ X.Z := ObjectProperty.homMk (X.action.attractorToSpace 1)

/-- `p⁻ : Z⁻ → Z`, `z ↦ z(1)`. -/
def pMinus : X.Zm ⟶ X.Z := ObjectProperty.homMk (X.action.attractorToSpace (-1))

/-- `i⁺ : Z⁰ → Z⁺`, the constant maps `𝔸¹ → Z⁰`. -/
def iPlus : X.Z₀ ⟶ X.Zp := ObjectProperty.homMk (X.action.fixedPointsToAttractor 1)

/-- `i⁻ : Z⁰ → Z⁻`, the constant maps `𝔸¹ → Z⁰`. -/
def iMinus : X.Z₀ ⟶ X.Zm := ObjectProperty.homMk (X.action.fixedPointsToAttractor (-1))

end GmSpace

/-- `h = t · g` for a map `t : S → 𝔾ₘ`. -/
def IsTranslate {S Z : CommAlgCat.{u} k ⥤ Type w} (a : GmAction Z) (g h : S ⟶ Z) : Prop :=
  ∃ t : ∀ R, S.obj R → Rˣ,
    (∀ {R R' : CommAlgCat.{u} k} (f : R ⟶ R') (s : S.obj R),
      t R' (S.map f s) = Units.map (f.hom : R →* R') (t R s)) ∧
    ∀ R (s : S.obj R), h.app R s = a.smul (t R s) (g.app R s)

variable {P} {D : P.FullSubcategory → Type u₂} [∀ X, Category.{v₂} (D X)]
  [∀ X, Preadditive (D X)] [∀ X, HasZeroObject (D X)] [∀ X, HasShift (D X) ℤ]
  [∀ X (n : ℤ), (shiftFunctor (D X) n).Additive] [∀ X, Pretriangulated (D X)]
  (F : FourFunctorFormalism P.FullSubcategory D) {Z : P.FullSubcategory} (a : GmAction Z.obj)

/-- The objects `M ∈ D(Z)` with `act^! M ≅ pr^! M` on `𝔾ₘ × Z`: `h^! M ≅ g^! M` for all maps
`g, h : S → Z` from a space `S` of the class with `h = t · g`, `t : S → 𝔾ₘ`. -/
def gmInvariant : ObjectProperty (D Z) := fun M => ∀ ⦃S : P.FullSubcategory⦄ (g h : S ⟶ Z),
  IsTranslate a g.hom h.hom → Nonempty ((F.pullbackShriek h).obj M ≅ (F.pullbackShriek g).obj M)

/-- The monodromic subcategory `D(Z)^{mon} ⊆ D(Z)`, generated under triangles and coproducts by the
objects `M` with `act^! M ≅ pr^! M`. The source generates it by the pull-backs from the quotient
stack `Z/𝔾ₘ`, on which `F` need not be defined; for D-modules this is the same subcategory.
See more: drinfeld-gaitsgory-braden, Section 3.1.1.
Catalogue: rt-con-functors-their-pro-category-left-adjoints-bullet-bullet. -/
def gmMonodromic : ObjectProperty (D Z) := (gmInvariant F a).localizingClosure.{v₂}

end ComplementaryLemmas

namespace CategoryTheory

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₁} B]

/-- `Pro(G) : Pro(A) ⥤ Pro(B)`, `⸣lim aᵢ⸣ ↦ ⸢lim G aᵢ⸣`: on the functors `Hom(P, -)` it is the left
Kan extension along `G`, by a unit natural in `P`.
See more: drinfeld-gaitsgory-braden, Section 3.1.3.
Catalogue: rt-def-hyperbolic-restriction-functor. -/
structure Functor.ProExtension (G : A ⥤ B) where
  /-- `Pro(G)`. -/
  functor : Pro A ⥤ Pro B
  /-- The unit `Hom(P, -) ⟶ Hom(Pro(G) P, G -)`. -/
  unit (P : Pro A) : P.unop.obj ⟶ G ⋙ (functor.obj P).unop.obj
  isLeftKanExtension (P : Pro A) : (functor.obj P).unop.obj.IsLeftKanExtension (unit P)
  unit_naturality {P Q : Pro A} (f : P ⟶ Q) :
    f.unop.hom ≫ unit P = unit Q ≫ Functor.whiskerLeft G (functor.map f).unop.hom

namespace Triangulated.FourFunctorFormalism

section Hyperbolic

variable {k : Type u} [CommRing k] {P : ObjectProperty (CommAlgCat.{u} k ⥤ Type w)}
  {D : P.FullSubcategory → Type u₂} [∀ X, Category.{v₂} (D X)] [∀ X, Preadditive (D X)]
  [∀ X, HasZeroObject (D X)] [∀ X, HasShift (D X) ℤ]
  [∀ X (n : ℤ), (shiftFunctor (D X) n).Additive] [∀ X, Pretriangulated (D X)]
  (F : FourFunctorFormalism P.FullSubcategory D)

/-- The commutative diagram (3.1) `Z ← Z^± ← Z⁰` of a space `Z` with an action of `𝔾ₘ`, in a
formalism `F` on a class `P` of spaces (`ComplementaryLemmas.GmSpace`: its fixed points `Z⁰`, attractor
`Z⁺`, repeller `Z⁻` and the maps `p^±`, `i^±` are those of the action). The monodromic subcategories
`D(Z)^{mon}`, `D(Z^±)^{mon}` are `ComplementaryLemmas.gmMonodromic`. What the source proves for D-modules
on algebraic spaces of finite type is asked here of `F`: `(p⁺)^!, (p⁻)_•, (i⁺)_•` preserve
monodromic objects, and `(p⁻)_•`, `(i⁺)_•` have pro-left adjoints (Appendix A).

This is narrower than the source.  A formalism of four functors has a left adjoint `f^*` of every
direct image `f_•`, as for constructible sheaves and holonomic D-modules, so the pro-left adjoint
`(i⁺)^•` takes values in constant pro-objects.  For the source's case of all D-modules the left
adjoint need not exist, so they form no such formalism and are not covered.
See more: drinfeld-gaitsgory-braden, Section 3.1.2.
Catalogue: rt-con-functors-their-pro-category-left-adjoints-bullet-bullet. -/
structure HyperbolicDiagram extends ComplementaryLemmas.GmSpace P where
  pullbackShriek_pPlus (M : D Z) : ComplementaryLemmas.gmMonodromic F action M →
    ComplementaryLemmas.gmMonodromic F (Z := toGmSpace.Zp) (action.weightedAttractorAction 1)
      ((F.pullbackShriek toGmSpace.pPlus).obj M)
  pushforward_pMinus (M : D toGmSpace.Zm) :
    ComplementaryLemmas.gmMonodromic F (Z := toGmSpace.Zm) (action.weightedAttractorAction (-1)) M →
      ComplementaryLemmas.gmMonodromic F action ((F.pushforward toGmSpace.pMinus).obj M)
  pushforward_iPlus (M : D toGmSpace.Z₀) :
    ComplementaryLemmas.gmMonodromic F (Z := toGmSpace.Zp) (action.weightedAttractorAction 1)
      ((F.pushforward toGmSpace.iPlus).obj M)
  hasProLeftAdjoint_pMinus : (ObjectProperty.lift (ComplementaryLemmas.gmMonodromic F action)
    ((ComplementaryLemmas.gmMonodromic F (Z := toGmSpace.Zm) (action.weightedAttractorAction (-1))).ι ⋙
      F.pushforward toGmSpace.pMinus) fun M => pushforward_pMinus _ M.2).HasProLeftAdjoint
  hasProLeftAdjoint_iPlus : (ObjectProperty.lift (ComplementaryLemmas.gmMonodromic F (Z := toGmSpace.Zp)
    (action.weightedAttractorAction 1)) (F.pushforward toGmSpace.iPlus)
      pushforward_iPlus).HasProLeftAdjoint

namespace HyperbolicDiagram

variable {F} (H : F.HyperbolicDiagram)

/-- `D(Z)^{mon}`. -/
abbrev monZ : ObjectProperty (D H.Z) := ComplementaryLemmas.gmMonodromic F H.action

/-- `D(Z⁺)^{mon}`. -/
abbrev monZp : ObjectProperty (D H.Zp) :=
  ComplementaryLemmas.gmMonodromic F (Z := H.Zp) (H.action.weightedAttractorAction 1)

/-- `D(Z⁻)^{mon}`. -/
abbrev monZm : ObjectProperty (D H.Zm) :=
  ComplementaryLemmas.gmMonodromic F (Z := H.Zm) (H.action.weightedAttractorAction (-1))

/-- `(p⁺)^! : D(Z)^{mon} ⥤ D(Z⁺)^{mon}`.
See more: drinfeld-gaitsgory-braden, Section 3.1.2.
Catalogue: rt-con-functors-their-pro-category-left-adjoints-bullet-bullet. -/
def pullbackShriekPlus : H.monZ.FullSubcategory ⥤ H.monZp.FullSubcategory :=
  ObjectProperty.lift _ (H.monZ.ι ⋙ F.pullbackShriek H.pPlus) fun M => H.pullbackShriek_pPlus _ M.2

/-- `(i⁻)^! : D(Z⁻)^{mon} ⥤ D(Z⁰)`.
See more: drinfeld-gaitsgory-braden, Section 3.1.2.
Catalogue: rt-con-functors-their-pro-category-left-adjoints-bullet-bullet. -/
def pullbackShriekMinus : H.monZm.FullSubcategory ⥤ D H.Z₀ := H.monZm.ι ⋙ F.pullbackShriek H.iMinus

/-- `(p⁻)^• : D(Z)^{mon} ⥤ Pro(D(Z⁻)^{mon})`, the pro-left adjoint of `(p⁻)_•`.
See more: drinfeld-gaitsgory-braden, Section 3.1.2.
Catalogue: rt-con-functors-their-pro-category-left-adjoints-bullet-bullet. -/
def pullbackMinusPro : H.monZ.FullSubcategory ⥤ Pro H.monZm.FullSubcategory :=
  Functor.proLeftAdjoint _ H.hasProLeftAdjoint_pMinus

/-- `(i⁺)^• : D(Z⁺)^{mon} ⥤ Pro(D(Z⁰))`, the pro-left adjoint of `(i⁺)_•`.
See more: drinfeld-gaitsgory-braden, Section 3.1.2.
Catalogue: rt-con-functors-their-pro-category-left-adjoints-bullet-bullet. -/
def pullbackPlusPro : H.monZp.FullSubcategory ⥤ Pro (D H.Z₀) :=
  Functor.proLeftAdjoint _ H.hasProLeftAdjoint_iPlus

/-- The hyperbolic restriction `(i⁺)^• ∘ (p⁺)^! : D(Z)^{mon} ⥤ Pro(D(Z⁰))`.
See more: drinfeld-gaitsgory-braden, Section 3.1.3.
Catalogue: rt-def-hyperbolic-restriction-functor. -/
def hyperbolicRestrictionPlus : H.monZ.FullSubcategory ⥤ Pro (D H.Z₀) :=
  H.pullbackShriekPlus ⋙ H.pullbackPlusPro

/-- The hyperbolic restriction `(i⁻)^! ∘ (p⁻)^• : D(Z)^{mon} ⥤ Pro(D(Z⁰))`, `(i⁻)^!` extended to
pro-objects by `E`.
See more: drinfeld-gaitsgory-braden, Section 3.1.3.
Catalogue: rt-def-hyperbolic-restriction-functor. -/
def hyperbolicRestrictionMinus (E : H.pullbackShriekMinus.ProExtension) :
    H.monZ.FullSubcategory ⥤ Pro (D H.Z₀) :=
  H.pullbackMinusPro ⋙ E.functor

end HyperbolicDiagram

end Hyperbolic

variable {C : Type u₁} [Category.{v₁} C] {D : C → Type u₂} [∀ X, Category.{v₂} (D X)]
  [∀ X, Preadditive (D X)] [∀ X, HasZeroObject (D X)] [∀ X, HasShift (D X) ℤ]
  [∀ X (n : ℤ), (shiftFunctor (D X) n).Additive] [∀ X, Pretriangulated (D X)]
  (F : FourFunctorFormalism C D)

variable {Z Z₀ Zp Zm P : C} {pPlus : Zp ⟶ Z} {pMinus : Zm ⟶ Z} {iPlus : Z₀ ⟶ Zp}
  {iMinus : Z₀ ⟶ Zm} {qPlus : Zp ⟶ Z₀} {qMinus : Zm ⟶ Z₀} {pp : P ⟶ Zp} {pm : P ⟶ Zm} {j : Z₀ ⟶ P}

/-- (3.4) `(q⁺)_•(p⁺)^!(p⁻)_•(q⁻)^! ≅ (q⁺)_•('p⁻)_•('p⁺)^!(q⁻)^!
⟶ (q⁺)_•('p⁻)_• j_• j^!('p⁺)^!(q⁻)^! ≅ (q⁺i⁺)_•(q⁻i⁻)^! = Id`, for `P = Z⁺ ×_Z Z⁻` (`hP`),
`'p⁻ = pp`, `'p⁺ = pm`, by base change `bc` and `j^* ⊣ j_•` with `e : j^! ≅ j^*`; `bc` and `e`
are arbitrary isomorphisms (`F` has neither base change nor open-embedding data), so this is
(3.4) exactly when `bc` is the base-change isomorphism.
See more: drinfeld-gaitsgory-braden, Section 3.3.2, equation (3.4).
Catalogue: rt-con-natural-transformation-bullet-bullet-id. -/
def hyperbolicCounit (_hP : IsPullback pp pm pPlus pMinus) (hp : j ≫ pp = iPlus)
    (hm : j ≫ pm = iMinus) (hqp : iPlus ≫ qPlus = 𝟙 Z₀)
    (hqm : iMinus ≫ qMinus = 𝟙 Z₀)
    (bc : F.pushforward pMinus ⋙ F.pullbackShriek pPlus ≅ F.pullbackShriek pm ⋙ F.pushforward pp)
    (e : F.pullbackShriek j ≅ F.pullback j) :
    F.pullbackShriek qMinus ⋙ F.pushforward pMinus ⋙ F.pullbackShriek pPlus ⋙ F.pushforward qPlus ⟶
      𝟭 (D Z₀) :=
  Functor.whiskerLeft (F.pullbackShriek qMinus)
    (Functor.whiskerRight bc.hom (F.pushforward qPlus)) ≫
  Functor.whiskerLeft (F.pullbackShriek qMinus ⋙ F.pullbackShriek pm) (Functor.whiskerRight
    ((F.adjPullback j).unit ≫ Functor.whiskerRight e.inv (F.pushforward j))
      (F.pushforward pp ⋙ F.pushforward qPlus)) ≫
  Functor.whiskerLeft (F.pullbackShriek qMinus) (Functor.whiskerRight
    ((F.pullbackShriekComp j pm).inv ≫ eqToHom (by rw [hm]))
      (F.pushforward j ⋙ F.pushforward pp ⋙ F.pushforward qPlus)) ≫
  Functor.whiskerLeft (F.pullbackShriek qMinus ⋙ F.pullbackShriek iMinus) (Functor.whiskerRight
    ((F.pushforwardComp j pp).inv ≫ eqToHom (by rw [hp])) (F.pushforward qPlus)) ≫
  Functor.whiskerRight ((F.pullbackShriekComp iMinus qMinus).inv ≫ eqToHom (by rw [hqm]) ≫
    (F.pullbackShriekId Z₀).hom) (F.pushforward iPlus ⋙ F.pushforward qPlus) ≫
  (F.pushforwardComp iPlus qPlus).inv ≫ eqToHom (by rw [hqp]) ≫ (F.pushforwardId Z₀).hom

end Triangulated.FourFunctorFormalism

end CategoryTheory
