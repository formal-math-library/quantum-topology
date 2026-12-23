import Canon.AlgebraicGeometry.Prestack.Stack
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Subfunctor.Basic

universe w u

open CategoryTheory Limits Opposite
open Polynomial (C X aeval mapAlgHom algHom_ext' CAlgHom)

noncomputable section

namespace AlgebraicGeometry

/-- The restriction of a `k`-space (`KSpace`, an fpqc sheaf on `k`-schemes) to affine test
schemes, `Y ↦ (R ↦ Y(Spec R))` along Mathlib's `algSpec`: the functor on `k`-algebras that this
module takes as a space. A `𝔾ₘ`-action on a `k`-space `Y` is a `GmAction` on its restriction.
See more: drinfeld-gaitsgory-braden, §1.1.1, unnumbered.
Catalogue: rt-def-space-gm-equivariant-maps. -/
def KSpace.restrictToAlg (k : Type u) [Field k] : KSpace.{w} k ⥤ (CommAlgCat.{u} k ⥤ Type w) :=
  sheafToPresheaf _ _ ⋙ (Functor.whiskeringLeft _ _ _).obj (algSpec (.of k)).rightOp

variable {k : Type u} [CommRing k]

/-- An action of `𝔾ₘ` on a space `Z`: a natural action of `𝔾ₘ(R) = Rˣ` on `Z(R)`.
See more: drinfeld-gaitsgory-braden, §1.2.2, unnumbered, formula (1.1).
Catalogue: rt-def-space-gm-equivariant-maps. -/
structure GmAction (Z : CommAlgCat.{u} k ⥤ Type w) where
  /-- `t · z`. -/
  smul {R : CommAlgCat.{u} k} : Rˣ → Z.obj R → Z.obj R
  one_smul {R : CommAlgCat.{u} k} (z : Z.obj R) : smul 1 z = z
  mul_smul {R : CommAlgCat.{u} k} (s t : Rˣ) (z : Z.obj R) : smul (s * t) z = smul s (smul t z)
  map_smul {R R' : CommAlgCat.{u} k} (f : R ⟶ R') (t : Rˣ) (z : Z.obj R) :
    Z.map f (smul t z) = smul (Units.map (f.hom : R →* R') t) (Z.map f z)

namespace GmAction

variable {Z Z₁ Z₂ : CommAlgCat.{u} k ⥤ Type w}

/-- The space `Maps_{𝔾ₘ}(Z₁, Z₂)`: `R ↦` the equivariant maps `Spec R × Z₁ → Z₂`, i.e. families
`f(φ, z) ∈ Z₂(R')` for `φ : R → R'`, `z ∈ Z₁(R')`, natural in `R'`, with `f(φ, t z) = t f(φ, z)`.
See more: drinfeld-gaitsgory-braden, §1.2.2, unnumbered, formula (1.1).
Catalogue: rt-def-space-gm-equivariant-maps. -/
def maps (a₁ : GmAction Z₁) (a₂ : GmAction Z₂) : CommAlgCat.{u} k ⥤ Type (max (u + 1) w) where
  obj R := { f : ∀ R' : CommAlgCat.{u} k, (R ⟶ R') → Z₁.obj R' → Z₂.obj R' //
    (∀ R' R'' (φ : R ⟶ R') (ψ : R' ⟶ R'') z, Z₂.map ψ (f R' φ z) = f R'' (φ ≫ ψ) (Z₁.map ψ z)) ∧
      ∀ R' (φ : R ⟶ R') (t : R'ˣ) z, f R' φ (a₁.smul t z) = a₂.smul t (f R' φ z) }
  map g := ↾fun f => ⟨fun R' φ z => f.1 R' (g ≫ φ) z,
    fun R' R'' φ ψ z => by rw [f.2.1, Category.assoc], fun R' φ t z => f.2.2 R' (g ≫ φ) t z⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun f =>
    Subtype.ext (funext fun R' => funext fun φ => by simp)
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun f =>
    Subtype.ext (funext fun R' => funext fun φ => by simp)

/-- The `𝔾ₘ`-action on `Maps_{𝔾ₘ}(Z₁, Z₂)` induced by the action on `Z₂`:
`(t f)(φ, z) = φ(t) f(φ, z)`.
See more: drinfeld-gaitsgory-braden, §1.2.2, unnumbered, formula (1.1).
Catalogue: rt-def-space-gm-equivariant-maps. -/
def mapsAction (a₁ : GmAction Z₁) (a₂ : GmAction Z₂) : GmAction (a₁.maps a₂) where
  smul := fun {R} t f => ⟨fun R' φ z => a₂.smul (Units.map (φ.hom : R →* R') t) (f.1 R' φ z),
    fun R' R'' φ ψ z => by rw [a₂.map_smul, f.2.1]; rfl,
    fun R' φ s z => by beta_reduce; rw [f.2.2, ← a₂.mul_smul, ← a₂.mul_smul, mul_comm]⟩
  one_smul f := Subtype.ext (funext fun R' => funext fun φ => funext fun z => by simp [a₂.one_smul])
  mul_smul s t f := Subtype.ext (funext fun R' => funext fun φ => funext fun z => by
    simp [a₂.mul_smul])
  map_smul g t f := Subtype.ext (funext fun R' => funext fun φ => funext fun z => rfl)

/-- The `𝔾ₘ`-action composed with inversion, `t ⋆ z = t⁻¹ · z`; on `Z⁻` it is the action
of `𝔾ₘ ⊂ 𝔸¹₋`.
See more: drinfeld-gaitsgory-braden, §1.8.4.
Catalogue: rt-con-structure-morphisms-p-q-i-repeller. -/
def inv (a : GmAction Z) : GmAction Z where
  smul t z := a.smul t⁻¹ z
  one_smul z := by rw [inv_one, a.one_smul]
  mul_smul s t z := by rw [mul_inv_rev, mul_comm, a.mul_smul]
  map_smul f t z := by rw [a.map_smul, map_inv]

/-- `R ↦ R[X]`, the coordinate ring of `Spec R × 𝔸¹`, functorial in `R`.
See more: drinfeld-gaitsgory-braden, Definition 1.4.2, formula (1.3).
Catalogue: rt-def-attractor. -/
def polyFunctor : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k where
  obj R := .of k (Polynomial R)
  map φ := CommAlgCat.ofHom (mapAlgHom φ.hom)
  map_id _ := by ext : 1; simp
  map_comp _ _ := by ext : 1; simp

/-- `X ↦ r X` on `R[X]`, the action of `r ∈ 𝔸¹(R)` on `Spec R × 𝔸¹`.
See more: drinfeld-gaitsgory-braden, §1.4.3(i), unnumbered.
Catalogue: rt-con-1-monoid-action-attractor. -/
abbrev polyScale {R : CommAlgCat.{u} k} (r : R) : polyFunctor.obj R ⟶ polyFunctor.obj R :=
  CommAlgCat.ofHom ((aeval (C r * X)).restrictScalars k)

/-- `X ↦ r`, the section `Spec R → Spec R × 𝔸¹` at `r ∈ 𝔸¹(R)`.
See more: drinfeld-gaitsgory-braden, §1.4.3(iii), unnumbered.
Catalogue: rt-def-contraction-map. -/
abbrev polyEval {R : CommAlgCat.{u} k} (r : R) : polyFunctor.obj R ⟶ R :=
  CommAlgCat.ofHom ((aeval r).restrictScalars k)

/-- `R → R[X]`, the projection `Spec R × 𝔸¹ → Spec R`.
See more: drinfeld-gaitsgory-braden, §1.4.3(iii), unnumbered.
Catalogue: rt-def-contraction-map. -/
abbrev polyC (R : CommAlgCat.{u} k) : R ⟶ polyFunctor.obj R := CommAlgCat.ofHom CAlgHom

/-- The fixed-point locus `Z⁰ = Maps_{𝔾ₘ}(pt, Z) ⊆ Z`: the `z ∈ Z(R)` with `t · z = z` after every
base change `R → R'`, for every `t ∈ R'ˣ`.
See more: drinfeld-gaitsgory-braden, Definition 1.3.2.
Catalogue: rt-def-fixed-point-locus. -/
def fixedPoints (a : GmAction Z) : Subfunctor Z where
  obj R := {z | ∀ (R' : CommAlgCat.{u} k) (φ : R ⟶ R') (t : R'ˣ), a.smul t (Z.map φ z) = Z.map φ z}
  map g z hz R' φ t := by simpa only [← Functor.map_comp_apply] using hz R' (g ≫ φ) t

/-- `Maps_{𝔾ₘ}(𝔸¹_{(n)}, Z) ⊆ Z(R[X])`, `𝔾ₘ` acting on `𝔸¹` with weight `n`: the points
`z` with `z(t^n X) = t · z(X)` after every base change `R → R'`, for every `t ∈ R'ˣ`.
See more: drinfeld-gaitsgory-braden, Definition 1.4.2, formula (1.3).
Catalogue: rt-def-attractor. -/
def weightedAttractor (a : GmAction Z) (n : ℤ) : Subfunctor (polyFunctor ⋙ Z) where
  obj R := {z | ∀ (R' : CommAlgCat.{u} k) (φ : R ⟶ R') (t : R'ˣ),
    Z.map (polyScale ((t ^ n : R'ˣ) : R')) (Z.map (polyFunctor.map φ) z) =
      a.smul (Units.map (C : R' →+* Polynomial R').toMonoidHom t) (Z.map (polyFunctor.map φ) z)}
  map g z hz R' φ t := by
    simpa only [Functor.comp_map, ← Functor.map_comp_apply, ← Functor.map_comp]
      using hz R' (g ≫ φ) t

/-- The attractor `Z⁺ = Maps_{𝔾ₘ}(𝔸¹, Z)`, `𝔾ₘ` acting on `𝔸¹` by dilation.
See more: drinfeld-gaitsgory-braden, Definition 1.4.2, formula (1.3).
Catalogue: rt-def-attractor. -/
abbrev attractor (a : GmAction Z) : Subfunctor (polyFunctor ⋙ Z) := a.weightedAttractor 1

/-- The repeller `Z⁻ = Maps_{𝔾ₘ}(𝔸¹₋, Z)`, `𝔾ₘ` acting on `𝔸¹₋` by `t · x = t⁻¹ x`.
See more: drinfeld-gaitsgory-braden, Definition 1.8.3.
Catalogue: rt-def-repeller. -/
abbrev repeller (a : GmAction Z) : Subfunctor (polyFunctor ⋙ Z) := a.weightedAttractor (-1)

/-- `p : Maps_{𝔾ₘ}(𝔸¹_{(n)}, Z) → Z`, `z ↦ z(1)`: `p⁺` for `n = 1`, `p⁻` for `n = -1`.
See more: drinfeld-gaitsgory-braden, §1.8.4.
Catalogue: rt-con-structure-morphisms-p-q-i-repeller. -/
def attractorToSpace (a : GmAction Z) (n : ℤ) : (a.weightedAttractor n).toFunctor ⟶ Z where
  app R := ↾fun z => Z.map (polyEval (1 : R)) z.1
  naturality R R' g := ConcreteCategory.hom_ext _ _ fun z => by
    have e : polyFunctor.map g ≫ polyEval 1 = polyEval 1 ≫ g := CommAlgCat.hom_ext
      (algHom_ext' (AlgHom.ext fun _ => by simp [polyFunctor]) (by simp [polyFunctor]))
    change Z.map (polyEval 1) (Z.map (polyFunctor.map g) z.1) = Z.map g (Z.map (polyEval 1) z.1)
    simp only [← Functor.map_comp_apply, e]

/-- The contraction `q : Maps_{𝔾ₘ}(𝔸¹_{(n)}, Z) → Z⁰`, `z ↦ z(0)`, induced by `0 : pt → 𝔸¹`:
`q⁺` for `n = 1` (the limit `t → 0` of `t · z`), `q⁻` for `n = -1`.
See more: drinfeld-gaitsgory-braden, §1.4.3(iii), unnumbered.
Catalogue: rt-def-contraction-map. -/
def contraction (a : GmAction Z) (n : ℤ) :
    (a.weightedAttractor n).toFunctor ⟶ a.fixedPoints.toFunctor where
  app R := ↾fun z => ⟨Z.map (polyEval (0 : R)) z.1, fun R' φ t => by
    have e₁ : polyEval (0 : R) ≫ φ = polyFunctor.map φ ≫ polyEval (0 : R') := CommAlgCat.hom_ext
      (algHom_ext' (AlgHom.ext fun _ => by simp [polyFunctor]) (by simp [polyFunctor]))
    have e₂ : polyScale ((t ^ n : R'ˣ) : R') ≫ polyEval (0 : R') = polyEval 0 :=
      CommAlgCat.hom_ext (algHom_ext' (AlgHom.ext fun x => by
        change aeval (0 : R') (aeval (C ((t ^ n : R'ˣ) : R') * X) (C x)) = aeval (0 : R') (C x)
        simp) (by
        change aeval (0 : R') (aeval (C ((t ^ n : R'ˣ) : R') * X) (X : Polynomial R')) =
          aeval (0 : R') (X : Polynomial R')
        simp))
    have hz := congrArg (fun x => Z.map (polyEval (0 : R')) x) (z.2 R' φ t)
    simp only [← Functor.map_comp_apply, Category.assoc, e₂] at hz
    rw [← Functor.map_comp_apply, e₁]
    refine (hz.trans ((a.map_smul _ _ _).trans ?_)).symm
    rw [Functor.map_comp_apply]
    exact congrArg (fun u => a.smul u _)
      (Units.ext (by change aeval (0 : R') (C (t : R')) = t; simp))⟩
  naturality R R' g := ConcreteCategory.hom_ext _ _ fun z => Subtype.ext <| by
    have e : polyFunctor.map g ≫ polyEval 0 = polyEval 0 ≫ g := CommAlgCat.hom_ext
      (algHom_ext' (AlgHom.ext fun _ => by simp [polyFunctor]) (by simp [polyFunctor]))
    change Z.map (polyEval 0) (Z.map (polyFunctor.map g) z.1) = Z.map g (Z.map (polyEval 0) z.1)
    simp only [← Functor.map_comp_apply, e]

/-- The section `i : Z⁰ → Maps_{𝔾ₘ}(𝔸¹_{(n)}, Z)`, `z ↦` the constant map, induced by `𝔸¹ → pt`:
`i⁺` for `n = 1`, `i⁻` for `n = -1`.
See more: drinfeld-gaitsgory-braden, §1.4.3(iii), unnumbered.
Catalogue: rt-def-contraction-map. -/
def fixedPointsToAttractor (a : GmAction Z) (n : ℤ) :
    a.fixedPoints.toFunctor ⟶ (a.weightedAttractor n).toFunctor where
  app R := ↾fun z => ⟨Z.map (polyC R) z.1, fun R' φ t => by
    have e₁ : polyC R ≫ polyFunctor.map φ = φ ≫ polyC R' :=
      CommAlgCat.hom_ext (AlgHom.ext fun x => by
        change mapAlgHom φ.hom (C x) = C (φ.hom x); simp)
    have e₂ : polyC R' ≫ polyScale ((t ^ n : R'ˣ) : R') = polyC R' :=
      CommAlgCat.hom_ext (AlgHom.ext fun x => by
        change aeval (C ((t ^ n : R'ˣ) : R') * X) (C x) = C x; simp)
    simp only [← Functor.map_comp_apply]
    rw [e₁, Category.assoc, e₂, Functor.map_comp_apply]
    conv_lhs => rw [← z.2 R' φ t]
    rw [a.map_smul]
    exact congrArg (fun u => a.smul u _) (Units.ext rfl)⟩
  naturality R R' g := ConcreteCategory.hom_ext _ _ fun z => Subtype.ext <| by
    have e : polyC R ≫ polyFunctor.map g = g ≫ polyC R' :=
      CommAlgCat.hom_ext (AlgHom.ext fun x => by
        change mapAlgHom g.hom (C x) = C (g.hom x); simp)
    change Z.map (polyC R') (Z.map g z.1) = Z.map (polyFunctor.map g) (Z.map (polyC R) z.1)
    simp only [← Functor.map_comp_apply, e]

/-- The action of the monoid `𝔸¹` on `Maps_{𝔾ₘ}(𝔸¹_{(n)}, Z)`, `(r · z)(X) = z(r X)`, induced by
multiplication of `𝔸¹` on itself; on `Z⁺` it extends the `𝔾ₘ`-action (`attractorA1Extension`).
See more: drinfeld-gaitsgory-braden, §1.4.3(i), unnumbered.
Catalogue: rt-con-1-monoid-action-attractor. -/
def attractorSmul (a : GmAction Z) (n : ℤ) {R : CommAlgCat.{u} k} (r : R)
    (z : (a.weightedAttractor n).toFunctor.obj R) : (a.weightedAttractor n).toFunctor.obj R :=
  ⟨Z.map (polyScale r) z.1, fun R' φ t => by
    have e₁ : polyScale r ≫ polyFunctor.map φ = polyFunctor.map φ ≫ polyScale (φ r) :=
      CommAlgCat.hom_ext (algHom_ext' (AlgHom.ext fun x => by
        change mapAlgHom φ.hom (aeval (C r * X) (C x)) =
          aeval (C (φ r) * X) (mapAlgHom φ.hom (C x))
        simp) (by
        change mapAlgHom φ.hom (aeval (C r * X) (X : Polynomial R)) =
          aeval (C (φ r) * X) (mapAlgHom φ.hom (X : Polynomial R))
        simp))
    have e₂ : polyScale (φ r) ≫ polyScale ((t ^ n : R'ˣ) : R') =
        polyScale ((t ^ n : R'ˣ) : R') ≫ polyScale (φ r) :=
      have h : ∀ p : Polynomial R', aeval (C ((t ^ n : R'ˣ) : R') * X : Polynomial R')
          (aeval (C (φ r) * X : Polynomial R') p) =
          aeval (C (φ r) * X : Polynomial R') (aeval (C ((t ^ n : R'ˣ) : R') * X) p) := fun p => by
        induction p using Polynomial.induction_on' <;> simp_all [mul_left_comm]
      CommAlgCat.hom_ext (AlgHom.ext h)
    simp only [← Functor.map_comp_apply]
    rw [e₁, Category.assoc, e₂, ← Category.assoc]
    simp only [Functor.map_comp_apply]
    rw [z.2 R' φ t]
    exact (a.map_smul _ _ _).trans (congrArg (fun u => a.smul u _)
      (Units.ext (by change aeval (C (φ r) * X) (C (t : R')) = C (t : R'); simp)))⟩

/-- The `𝔾ₘ`-action on `Maps_{𝔾ₘ}(𝔸¹_{(n)}, Z)` induced by the action on `Z`,
`(t · z)(X) = t · z(X)`; on `Z⁺` it is `z ↦ z(t X)`, on `Z⁻` `z ↦ z(t⁻¹ X)`.
See more: drinfeld-gaitsgory-braden, §1.4.3(i), unnumbered.
See more: drinfeld-gaitsgory-braden, §1.8.4.
Catalogue: rt-con-1-monoid-action-attractor. -/
def weightedAttractorAction (a : GmAction Z) (n : ℤ) :
    GmAction (a.weightedAttractor n).toFunctor where
  smul {R} t z := ⟨a.smul (Units.map (C : R →+* Polynomial R).toMonoidHom t) z.1, fun R' φ s => by
    have h₁ : Z.map (polyFunctor.map φ) (a.smul (Units.map (C : R →+* Polynomial R).toMonoidHom t)
        z.1) = a.smul (Units.map (C : R' →+* Polynomial R').toMonoidHom
          (Units.map (φ.hom : R →* R') t)) (Z.map (polyFunctor.map φ) z.1) :=
      (a.map_smul _ _ _).trans (congrArg (fun u => a.smul u _)
        (Units.ext (by change mapAlgHom φ.hom (C (t : R)) = C (φ t); simp)))
    rw [h₁]
    refine (a.map_smul _ _ _).trans ((congrArg (a.smul _) (z.2 R' φ s)).trans ?_)
    refine (a.mul_smul _ _ _).symm.trans ((congrArg (fun u => a.smul u _) ?_).trans
      (a.mul_smul _ _ _))
    refine Units.ext ?_
    change aeval (C ((s ^ n : R'ˣ) : R') * X) (C (φ t)) * C (s : R') = C (s : R') * C (φ t)
    simp only [Polynomial.aeval_C, Polynomial.algebraMap_eq]
    exact mul_comm _ _⟩
  one_smul z := Subtype.ext ((congrArg (fun u => a.smul u z.1) (map_one _)).trans (a.one_smul _))
  mul_smul s t z :=
    Subtype.ext ((congrArg (fun u => a.smul u z.1) (map_mul _ s t)).trans (a.mul_smul _ _ _))
  map_smul f t z := Subtype.ext ((a.map_smul _ _ _).trans (congrArg (fun u => a.smul u _)
    (Units.ext (by change mapAlgHom f.hom (C (t : _)) = C (f t); simp))))

/-- An extension of a `𝔾ₘ`-action to an action of the monoid `𝔸¹`: a natural action of `(R, ·)`
on `Z(R)` restricting to the given action on `Rˣ`.
See more: agkrrv-restricted-variation, §5.1.11, unnumbered.
See more: drinfeld-gaitsgory-braden, §1.4.4, unnumbered.
Catalogue: rt-def-contracting-action. -/
structure A1Extension (a : GmAction Z) where
  /-- `r · z`. -/
  smul {R : CommAlgCat.{u} k} : R → Z.obj R → Z.obj R
  mul_smul {R : CommAlgCat.{u} k} (r s : R) (z : Z.obj R) : smul (r * s) z = smul r (smul s z)
  map_smul {R R' : CommAlgCat.{u} k} (f : R ⟶ R') (r : R) (z : Z.obj R) :
    Z.map f (smul r z) = smul (f r) (Z.map f z)
  smul_units {R : CommAlgCat.{u} k} (t : Rˣ) (z : Z.obj R) : smul (t : R) z = a.smul t z

/-- The `𝔸¹`-action `attractorSmul n` on `Maps_{𝔾ₘ}(𝔸¹_{(n)}, Z)` as an extension of a
`𝔾ₘ`-action `b` that it restricts to on units.
See more: drinfeld-gaitsgory-braden, §1.4.3(i), unnumbered.
Catalogue: rt-con-1-monoid-action-attractor. -/
def attractorSmulExtension (a : GmAction Z) (n : ℤ) (b : GmAction (a.weightedAttractor n).toFunctor)
    (h : ∀ {R : CommAlgCat.{u} k} (t : Rˣ) z, a.attractorSmul n (t : R) z = b.smul t z) :
    b.A1Extension where
  smul r z := a.attractorSmul n r z
  mul_smul {R} r s z := Subtype.ext <| by
    have e : polyScale (r * s) = polyScale s ≫ polyScale r :=
      CommAlgCat.hom_ext (algHom_ext' (AlgHom.ext fun x => by
        change aeval (C (r * s) * X : Polynomial R) (C x) =
          aeval (C r * X : Polynomial R) (aeval (C s * X : Polynomial R) (C x))
        simp) (by
        change aeval (C (r * s) * X : Polynomial R) (X : Polynomial R) =
          aeval (C r * X : Polynomial R) (aeval (C s * X : Polynomial R) (X : Polynomial R))
        simp only [Polynomial.aeval_X, map_mul, Polynomial.aeval_C, Polynomial.algebraMap_eq]
        ring))
    change Z.map (polyScale (r * s)) z.1 = Z.map (polyScale r) (Z.map (polyScale s) z.1)
    rw [e, Functor.map_comp_apply]
  map_smul {R R'} f r z := Subtype.ext <| by
    have e : polyScale r ≫ polyFunctor.map f = polyFunctor.map f ≫ polyScale (f r) :=
      CommAlgCat.hom_ext (algHom_ext' (AlgHom.ext fun x => by
        change mapAlgHom f.hom (aeval (C r * X) (C x)) =
          aeval (C (f r) * X) (mapAlgHom f.hom (C x))
        simp) (by
        change mapAlgHom f.hom (aeval (C r * X) (X : Polynomial R)) =
          aeval (C (f r) * X) (mapAlgHom f.hom (X : Polynomial R))
        simp))
    change Z.map (polyFunctor.map f) (Z.map (polyScale r) z.1) =
      Z.map (polyScale (f r)) (Z.map (polyFunctor.map f) z.1)
    rw [← Functor.map_comp_apply, e, Functor.map_comp_apply]
  smul_units t z := h t z

/-- The action of the monoid `𝔸¹` on `Z⁺`, `(r · z)(X) = z(r X)`, as an extension of the
`𝔾ₘ`-action on `Z⁺`.
See more: drinfeld-gaitsgory-braden, §1.4.3(i), unnumbered.
Catalogue: rt-con-1-monoid-action-attractor. -/
def attractorA1Extension (a : GmAction Z) : (a.weightedAttractorAction 1).A1Extension :=
  a.attractorSmulExtension 1 _ fun {R} t z => Subtype.ext <| by
    have h := z.2 R (𝟙 R) t
    simp only [zpow_one] at h
    have e : Z.map (polyFunctor.map (𝟙 R)) z.1 = z.1 :=
      (congrArg (fun f => Z.map f z.1) (polyFunctor.map_id R)).trans (Z.map_id_apply _ z.1)
    exact (congrArg (fun x => Z.map (polyScale (t : R)) x) e.symm).trans
      (h.trans (congrArg (fun x => a.smul _ x) e))

/-- The action of the monoid `𝔸¹₋` on `Z⁻`, `(r · z)(X) = z(r X)`, as an extension of the
`𝔾ₘ`-action on `Z⁻` composed with `t ↦ t⁻¹` (`𝔾ₘ ⊂ 𝔸¹₋`).
See more: drinfeld-gaitsgory-braden, §1.8.4.
Catalogue: rt-con-structure-morphisms-p-q-i-repeller. -/
def repellerA1Extension (a : GmAction Z) : (a.weightedAttractorAction (-1)).inv.A1Extension :=
  a.attractorSmulExtension (-1) _ fun {R} t z => Subtype.ext <| by
    have h := z.2 R (𝟙 R) t⁻¹
    simp only [zpow_neg, zpow_one, inv_inv] at h
    have e : Z.map (polyFunctor.map (𝟙 R)) z.1 = z.1 :=
      (congrArg (fun f => Z.map f z.1) (polyFunctor.map_id R)).trans (Z.map_id_apply _ z.1)
    exact (congrArg (fun x => Z.map (polyScale (t : R)) x) e.symm).trans
      (h.trans (congrArg (fun x => a.smul _ x) e))

/-- A `𝔾ₘ`-action is contracting if it extends to an action of the multiplicative monoid `𝔸¹`
whose action of `0` factors as `Z → pt → Z`, through a `k`-point `c` of `Z` (the sources: `Z`
affine).
See more: agkrrv-restricted-variation, §5.1.11, unnumbered.
See more: drinfeld-gaitsgory-braden, §1.4.4, unnumbered.
Catalogue: rt-def-contracting-action. -/
def IsContracting (a : GmAction Z) : Prop :=
  ∃ (e : a.A1Extension) (c : Z.obj (.of k k)), ∀ (R : CommAlgCat.{u} k) (z : Z.obj R),
    e.smul 0 z = Z.map (CommAlgCat.ofHom (Algebra.ofId k R)) c

end GmAction

/-- The abstract contractive situation: an affine map `π : W → U` (its base change to every affine
scheme is affine) with a section `s`, and an action of the monoid `𝔸¹` on `W` over `U` whose
action of `0` is `s ∘ π`.
See more: agkrrv-restricted-variation, §19.4.1, unnumbered.
Catalogue: rt-con-abstract-contractive-situation-schematic-affine-map-1-action. -/
structure ContractiveSituation (W U : CommAlgCat.{u} k ⥤ Type u) where
  /-- `π : W → U`. -/
  π : W ⟶ U
  /-- The section `s : U → W`. -/
  s : U ⟶ W
  s_π : s ≫ π = 𝟙 U
  affine (A : CommAlgCat.{u} k) (x : coyoneda.obj (op A) ⟶ U) : (pullback π x).IsCorepresentable
  /-- `r · w`. -/
  smul {R : CommAlgCat.{u} k} : R → W.obj R → W.obj R
  one_smul {R : CommAlgCat.{u} k} (w : W.obj R) : smul 1 w = w
  mul_smul {R : CommAlgCat.{u} k} (r r' : R) (w : W.obj R) : smul (r * r') w = smul r (smul r' w)
  map_smul {R R' : CommAlgCat.{u} k} (f : R ⟶ R') (r : R) (w : W.obj R) :
    W.map f (smul r w) = smul (f r) (W.map f w)
  π_smul {R : CommAlgCat.{u} k} (r : R) (w : W.obj R) : π.app R (smul r w) = π.app R w
  zero_smul {R : CommAlgCat.{u} k} (w : W.obj R) : smul 0 w = s.app R (π.app R w)

end AlgebraicGeometry

end
