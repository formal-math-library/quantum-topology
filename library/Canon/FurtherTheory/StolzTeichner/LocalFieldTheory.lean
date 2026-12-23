import Canon.FurtherTheory.StolzTeichner.LocalTheory
import Canon.FurtherTheory.StolzTeichner.FermionicTwist
import Canon.Lemmas.FurtherTheory.StolzTeichner.TensorTheory

/-!
# Local field theories that extend the known ones

In the bordism category of Stolz and Teichner there are thin bordisms: two incoming closed curves
can be the same curve of the surface, seen from its two sides. A bordism cut along curves has no
such part. So a local field theory has an underlying field theory on the known bordisms, and agrees
with it on those that are not thin.

## Main definitions

* `FurtherTheory.ThickTheory`: the known field theories, compared on bordisms that are not thin.
* `FurtherTheory.LocalPowers`: a target and twists of all degrees that extend the known ones.
* `FurtherTheory.LocalFieldTheory`: the local field theories of degree `n` over a manifold.
-/

open CategoryTheory Opposite Set TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

open Bordism.Over

/-- A bordism is thick if its incoming curves are embedded in it.

See more: stolz-teichner-supersymmetric-field-theories p.21 -/
def Bordism.IsThick {S : CSManifold.{0}} {Y₀ Y₁ : Collar S} (B : Bordism Y₀ Y₁) : Prop :=
  Function.Injective B.incoming.toFun

/-- The `2|1`-dimensional Euclidean field theories over a manifold that are twisted by `T`, as
objects of the groupoid in which only their values at thick bordisms are compared. -/
structure ThickTheory (T : Twist.{0} 𝓘(ℝ, Unit) Unit) (X : TargetManifold) where
  /-- The field theory. -/
  theory : FieldTheory T X.I X.X

namespace ThickTheory

variable {T : Twist.{0} 𝓘(ℝ, Unit) Unit} {X Y : TargetManifold}

/-- An isomorphism between the values at thick bordisms of two field theories. -/
@[ext]
structure Hom (Φ Ψ : ThickTheory T X) where
  /-- The isomorphism at each collar. -/
  hom : ∀ {S : CSManifold.{0}} (A : Collar.Over X.I X.X S),
    ModuleSheaf.Hom (.id S) (Φ.theory.obj A) (Ψ.theory.obj A)
  /-- Its inverse. -/
  inv : ∀ {S : CSManifold.{0}} (A : Collar.Over X.I X.X S),
    ModuleSheaf.Hom (.id S) (Ψ.theory.obj A) (Φ.theory.obj A)
  inv_hom : ∀ {S : CSManifold.{0}} (A : Collar.Over X.I X.X S) U x,
    (inv A).app U ((hom A).app U x) = x
  hom_inv : ∀ {S : CSManifold.{0}} (A : Collar.Over X.I X.X S) U x,
    (hom A).app U ((inv A).app U x) = x
  hom_map : ∀ {S' S : CSManifold.{0}} {f : CSManifold.Hom S' S} {A' : Collar.Over X.I X.X S'}
    {A : Collar.Over X.I X.X S} (φ : Map f (refl A') (refl A)) U x,
      (hom A').app _ ((Φ.theory.map φ).app U x) = (Ψ.theory.map φ).app U ((hom A).app U x)
  hom_act : ∀ {S : CSManifold.{0}} {A₀ A₁ : Collar.Over X.I X.X S} (B : Bordism.Over A₀ A₁),
    B.toBordism.IsThick → ∀ U x e, (hom A₁).app U ((Φ.theory.act B).app U x e) =
      (Ψ.theory.act B).app U x ((hom A₀).app U e)
  hom_union : ∀ {S : CSManifold.{0}} {A C D : Collar.Over X.I X.X S}
    (w : Union (refl A) (refl C) (refl D)) U x y, (hom D).app U ((Φ.theory.union w).app U x y) =
      (Ψ.theory.union w).app U ((hom A).app U x) ((hom C).app U y)
  hom_unit : ∀ {S : CSManifold.{0}} (A : Collar.Over X.I X.X S) (h : IsEmpty A.1.core.space),
    (hom A).app ⊤ (Φ.theory.unit A h) = Ψ.theory.unit A h

instance : Category (ThickTheory T X) where
  Hom := Hom
  id _ :=
    { hom := fun _ => .id _
      inv := fun _ => .id _
      inv_hom := fun _ _ _ => rfl
      hom_inv := fun _ _ _ => rfl
      hom_map := fun _ _ _ => rfl
      hom_act := fun _ _ _ _ _ => rfl
      hom_union := fun _ _ _ _ => rfl
      hom_unit := fun _ _ => rfl }
  comp e e' :=
    { hom := fun A => (e'.hom A).comp (e.hom A)
      inv := fun A => (e.inv A).comp (e'.inv A)
      inv_hom := fun A U x => (congrArg _ (e'.inv_hom A U _)).trans (e.inv_hom A U x)
      hom_inv := fun A U x => (congrArg _ (e.hom_inv A U _)).trans (e'.hom_inv A U x)
      hom_map := fun φ U x => (congrArg _ (e.hom_map φ U x)).trans (e'.hom_map φ U _)
      hom_act := fun B h U x y => (congrArg _ (e.hom_act B h U x y)).trans (e'.hom_act B h U x _)
      hom_union := fun w U x y => (congrArg _ (e.hom_union w U x y)).trans (e'.hom_union w U _ _)
      hom_unit := fun A h => (congrArg _ (e.hom_unit A h)).trans (e'.hom_unit A h) }

/-- The comparison of two isomorphic field theories at thick bordisms. -/
def ofIso {Φ Ψ : FieldTheory T X.I X.X} (e : Φ ⟶ Ψ) : (⟨Φ⟩ : ThickTheory T X) ⟶ ⟨Ψ⟩ :=
  ⟨e.hom, e.inv, e.inv_hom, e.hom_inv, e.hom_map, fun B _ => e.hom_act B, e.hom_union, e.hom_unit⟩

/-- The pullback along a smooth map. -/
def pullback (T : Twist.{0} 𝓘(ℝ, Unit) Unit) (g : Y.Map X) :
    ThickTheory T X ⥤ ThickTheory T Y where
  obj Φ := ⟨Φ.theory.pullback g⟩
  map e :=
    { hom := fun A => e.hom (A.push g)
      inv := fun A => e.inv (A.push g)
      inv_hom := fun A => e.inv_hom (A.push g)
      hom_inv := fun A => e.hom_inv (A.push g)
      hom_map := fun φ => e.hom_map (φ.push g)
      hom_act := fun B h => e.hom_act (B.push g) h
      hom_union := fun w => e.hom_union (w.push g)
      hom_unit := fun A => e.hom_unit (A.push g) }

end ThickTheory

/-- A target of local field theories with extended twists of all degrees, which extend the known
ones: the powers `P` of the fermionic twist.

Each known field theory of degree `n` has values at the closed bordisms that are cut along curves,
by the functor `known`. These determine and are determined by its values at thick bordisms, they are
natural in the manifold, and they are compatible with products. The source leaves open how such data
are constructed.

See more: stolz-teichner-supersymmetric-field-theories p.12, stolz-teichner-supersymmetric-field-theories p.56
Convention: the target contains the values of all known field theories, local or not; products are treated for degrees of the same sign, for which `Tᵐ⁺ⁿ` is the tensor product of `Tᵐ` and `Tⁿ`; for others there is only an equivalence up to completion, see `FurtherTheory.FermionicPowers`. -/
structure LocalPowers (P : FermionicPowers.{0}) extends TwistFamily where
  /-- The values of the known field theories at closed bordisms. -/
  known : ∀ (n : ℤ) (X : TargetManifold),
    ThickTheory (P.twist n) X ⥤ ClosedTheory toTwistFamily (twist n) X
  full_known : ∀ n X, (known n X).Full
  faithful_known : ∀ n X, (known n X).Faithful
  /-- They are natural in the manifold. -/
  knownPullback : ∀ (n : ℤ) {X Y : TargetManifold} (g : Y.Map X),
    ThickTheory.pullback (P.twist n) g ⋙ known n Y ≅
      known n X ⋙ ClosedTheory.pullback toTwistFamily (twist n) g
  /-- The isomorphism of `Tᵐ ⊗ Tⁿ` and `Tᵐ⁺ⁿ`, for degrees of the same sign. -/
  productIso : ∀ m n : ℤ, 0 ≤ m * n → (product m n).Iso (twist (m + n))
  exists_product : ∀ (m n : ℤ) (h : 0 ≤ m * n),
    ∃ p : (P.twist m).Product (P.twist n) (P.twist (m + n)), ∀ {X : TargetManifold}
      (Φ : FieldTheory (P.twist m) X.I X.X) (Ψ : FieldTheory (P.twist n) X.I X.X)
      (Θ : FieldTheory (P.twist (m + n)) X.I X.X), Nonempty (FieldTheory.TensorProduct p Φ Ψ Θ) →
        ∃ Ξ : ClosedTheory toTwistFamily (product m n) X,
          TwistedTheory.IsProduct ((known m X).obj ⟨Φ⟩) ((known n X).obj ⟨Ψ⟩) Ξ ∧
            Nonempty (TwistedTheory.transport Ξ (productIso m n h) ⟶ (known (m + n) X).obj ⟨Θ⟩)

variable {P : FermionicPowers.{0}}

/-- A local `2|1`-dimensional Euclidean field theory of degree `n` over a manifold: a field theory
on the bordisms of the source with an extension to bordisms with corners.

See more: stolz-teichner-supersymmetric-field-theories p.12 -/
structure LocalFieldTheory (D : LocalPowers P) (n : ℤ) (X : TargetManifold) where
  /-- The underlying field theory. -/
  underlying : FieldTheory (P.twist n) X.I X.X
  /-- The field theory on bordisms with corners. -/
  extension : LocalTheory D.toTwistFamily (D.twist n) X
  /-- They agree on closed bordisms. -/
  iso : (D.known n X).obj ⟨underlying⟩ ⟶
    (LocalTheory.restrict D.toTwistFamily (D.twist n) X).obj extension

namespace LocalFieldTheory

variable {D : LocalPowers P} {n : ℤ} {X Y : TargetManifold}

/-- An equivalence of local field theories: an isomorphism of the underlying field theories and an
equivalence of their extensions that agrees with it on closed bordisms. As 2-functors, extensions
are compared by invertible transformations, whose values at points are equivalences and need not be
isomorphisms. -/
structure Equivalence (Φ Ψ : LocalFieldTheory D n X) where
  /-- The isomorphism of the underlying field theories. -/
  underlying : Φ.underlying ⟶ Ψ.underlying
  /-- The equivalence of the extensions. -/
  extension : LocalEquivalence D.toTwistFamily (D.twist n) X
  /-- Its first end. -/
  source : (LocalEquivalence.atEnd _ _ X false).obj extension ⟶ Φ.extension
  /-- Its second end. -/
  target : (LocalEquivalence.atEnd _ _ X true).obj extension ⟶ Ψ.extension
  /-- On closed bordisms the equivalence is an isomorphism. -/
  onClosed : (ClosedEquivalence.refl _ _ X).obj ((D.known n X).obj ⟨Φ.underlying⟩) ⟶
    (LocalEquivalence.restrict _ _ X).obj extension
  comm_source : (ClosedEquivalence.atEnd _ _ X false).map onClosed ≫
    (LocalTheory.restrict _ _ X).map source = Φ.iso
  comm_target : (ClosedEquivalence.atEnd _ _ X true).map onClosed ≫
    (LocalTheory.restrict _ _ X).map target =
      (D.known n X).map (ThickTheory.ofIso underlying) ≫ Ψ.iso

/-- The pullback of a local field theory along a smooth map. -/
def pullback (Φ : LocalFieldTheory D n X) (g : Y.Map X) : LocalFieldTheory D n Y where
  underlying := Φ.underlying.pullback g
  extension := (LocalTheory.pullback D.toTwistFamily (D.twist n) g).obj Φ.extension
  iso := (D.knownPullback n g).hom.app ⟨Φ.underlying⟩ ≫
    (ClosedTheory.pullback D.toTwistFamily (D.twist n) g).map Φ.iso

/-- Two local field theories over `X` are concordant if one over `X × ℝ` restricts to theories
equivalent to their pullbacks over `X × (1, ∞)` and `X × (-∞, -1)`.

See more: stolz-teichner-supersymmetric-field-theories p.10 -/
def IsConcordant (Φ Ψ : LocalFieldTheory D n X) : Prop :=
  ∃ Θ : LocalFieldTheory D n X.cylinder,
    Nonempty ((Θ.pullback (X.bandInclusion ⟨Ioi 1, isOpen_Ioi⟩)).Equivalence
      (Φ.pullback (X.bandProjection ⟨Ioi 1, isOpen_Ioi⟩))) ∧
    Nonempty ((Θ.pullback (X.bandInclusion ⟨Iio (-1), isOpen_Iio⟩)).Equivalence
      (Ψ.pullback (X.bandProjection ⟨Iio (-1), isOpen_Iio⟩)))

/-- For degrees `m` and `n` of the same sign, the local field theory `Θ` is the product of `Φ` and
`Ψ`: so are their extensions, up to the isomorphism of the twists. -/
def IsProduct {m : ℤ} (h : 0 ≤ m * n) (Φ : LocalFieldTheory D m X) (Ψ : LocalFieldTheory D n X)
    (Θ : LocalFieldTheory D (m + n) X) : Prop :=
  ∃ Ξ : LocalTheory D.toTwistFamily (D.product m n) X,
    TwistedTheory.IsProduct Φ.extension Ψ.extension Ξ ∧
      Nonempty (TwistedTheory.transport Ξ (D.productIso m n h) ⟶ Θ.extension)

end LocalFieldTheory

end FurtherTheory
