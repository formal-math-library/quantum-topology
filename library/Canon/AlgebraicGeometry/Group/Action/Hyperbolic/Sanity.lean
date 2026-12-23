import Canon.AlgebraicGeometry.Group.Action.Hyperbolic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.CategoryTheory.Monoidal.Types.Basic

universe w u

open CategoryTheory Limits Opposite MonoidalCategory
open Polynomial (C X aeval algHom_ext')

namespace AlgebraicGeometry.GmAction.Sanity

variable {k : Type u} [CommRing k] {Z Z₁ Z₂ : CommAlgCat.{u} k ⥤ Type w}

/-- The trivial `𝔾ₘ`-action. -/
def trivialAction (Z : CommAlgCat.{u} k ⥤ Type w) : GmAction Z where
  smul _ z := z
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  map_smul _ _ _ := rfl

/-- The point `pt`. -/
abbrev pt : CommAlgCat.{u} k ⥤ Type w := (Functor.const _).obj PUnit

/-- The affine line over `ℚ`, `R ↦ R`. -/
abbrev line : CommAlgCat.{0} ℚ ⥤ Type where
  obj R := R
  map f := ↾fun x => f x
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `𝔾ₘ` acting on `𝔸¹` with weight `1`, `t · z = t z` (`Spec ℚ[x]`, `deg x = 1`). -/
def linePos : GmAction line where
  smul t z := (t : _) * z
  one_smul z := by simp
  mul_smul s t z := by simp [mul_assoc]
  map_smul f t z := by simp

/-- `𝔾ₘ` acting on `𝔸¹` with weight `-1`, `t · z = t⁻¹ z`. -/
def lineNeg : GmAction line where
  smul t z := ((t⁻¹ : _ˣ) : _) * z
  one_smul z := by simp
  mul_smul s t z := by simp [mul_inv_rev]; ring
  map_smul f t z := by simp

/-- The `ℚ`-algebra `ℚ`. -/
abbrev Q : CommAlgCat.{0} ℚ := .of ℚ ℚ

/-- A `ℚ`-point of `𝔸¹ ∘ (R ↦ R[X])` is a polynomial. -/
abbrev toPoly (p : (polyFunctor ⋙ line).obj Q) : Polynomial ℚ := p

/-- A polynomial over `ℚ` with `p(x) = x⁻¹ p(1)` for all `x ≠ 0` is zero. -/
theorem poly_eq_zero (p : Polynomial ℚ) (h : ∀ x : ℚ, x ≠ 0 → p.eval x = x⁻¹ * p.eval 1) :
    p = 0 := by
  have hq : X * p - C (p.eval 1) = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _
      ((Set.finite_singleton (0 : ℚ)).infinite_compl.mono fun x hx => ?_)
    have hx' : x ≠ 0 := hx
    simp [h x hx', hx']
  have h1 : p.eval 1 = 0 := by simpa using congrArg (Polynomial.eval 0) hq
  rw [h1, map_zero, sub_zero] at hq
  exact (mul_eq_zero.mp hq).resolve_left Polynomial.X_ne_zero

/-- The identity family `(φ, z) ↦ z` is a `𝔾ₘ`-equivariant map `Z → Z`; fails if equivariance is
taken with the wrong sign (`f(t z) = t⁻¹ f(z)`) or against the wrong action.
Catalogue: rt-def-space-gm-equivariant-maps. -/
theorem id_mem_maps (a : GmAction Z) (R : CommAlgCat.{u} k) :
    ∃ f : (a.maps a).obj R, ∀ R' (φ : R ⟶ R') z, f.1 R' φ z = z :=
  ⟨⟨fun _ _ z => z, fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩, fun _ _ _ => rfl⟩

/-- A fixed point `z` gives the equivariant map `pt → Z`, `φ ↦ z|_{R'}`, with value `z`; fails if
the equivariance condition of `Maps_{𝔾ₘ}` is mis-stated.
Catalogue: rt-def-space-gm-equivariant-maps. -/
theorem exists_maps_pt_of_mem_fixedPoints (a : GmAction Z) {R : CommAlgCat.{u} k} (z : Z.obj R)
    (hz : z ∈ a.fixedPoints.obj R) :
    ∃ f : ((trivialAction pt).maps a).obj R, f.1 R (𝟙 R) PUnit.unit = z :=
  ⟨⟨fun _ φ _ => Z.map φ z, fun _ _ φ ψ _ => (Functor.map_comp_apply Z φ ψ z).symm,
    fun R' φ t _ => (hz R' φ t).symm⟩, by simp⟩

/-- The induced action on `Maps_{𝔾ₘ}(Z₁, Z₂)` is `(t f)(z) = t · f(z)`; fails if the action on
the mapping space is trivial or ignores the action on `Z₂`.
Catalogue: rt-def-space-gm-equivariant-maps. -/
theorem mapsAction_smul_apply (a₁ : GmAction Z₁) (a₂ : GmAction Z₂) {R : CommAlgCat.{u} k}
    (t : Rˣ) (f : (a₁.maps a₂).obj R) (z : Z₁.obj R) :
    ((a₁.mapsAction a₂).smul t f).1 R (𝟙 R) z = a₂.smul t (f.1 R (𝟙 R) z) :=
  congrArg (fun u => a₂.smul u _) (Units.ext rfl)

/-- Every equivariant map `pt → Z` has its value in `Z⁰` (`Z⁰ = Maps_{𝔾ₘ}(pt, Z)`); fails if
`Z⁰` is cut out by a stronger condition than fixedness.
Catalogue: rt-def-fixed-point-locus. -/
theorem maps_pt_mem_fixedPoints (a : GmAction Z) {R : CommAlgCat.{u} k}
    (f : ((trivialAction pt).maps a).obj R) : f.1 R (𝟙 R) PUnit.unit ∈ a.fixedPoints.obj R :=
  fun R' φ t => by
    rw [f.2.1 R R' (𝟙 R) φ PUnit.unit]
    exact (f.2.2 R' (𝟙 R ≫ φ) t _).symm

/-- For the trivial action every point is fixed: `Z⁰ = Z` (degenerate case).
Catalogue: rt-def-fixed-point-locus. -/
theorem mem_fixedPoints_trivial {R : CommAlgCat.{u} k} (z : Z.obj R) :
    z ∈ (trivialAction Z).fixedPoints.obj R := fun _ _ _ => rfl

/-- For `𝔸¹` with weight `1` the only fixed `ℚ`-point is `0`; fails if `Z⁰` is all of `Z`.
Catalogue: rt-def-fixed-point-locus. -/
theorem eq_zero_of_mem_fixedPoints_linePos (z : ℚ) (hz : z ∈ linePos.fixedPoints.obj Q) :
    z = 0 := by
  have h : (2 : ℚ) * z = z := hz Q (𝟙 Q) (Units.mk0 2 two_ne_zero)
  linarith

/-- For `𝔸¹` with weight `-1` (all weights negative) the attractor is `{0}` on `ℚ`-points;
fails if `𝔾ₘ` acts on the source `𝔸¹` of `Z⁺` by `t⁻¹` (i.e. `Z⁺` is the repeller).
Catalogue: rt-def-attractor. -/
theorem attractor_lineNeg_eq_zero (z : lineNeg.attractor.toFunctor.obj Q) : toPoly z.1 = 0 := by
  refine poly_eq_zero _ fun x hx => ?_
  have h := z.2 Q (𝟙 Q) (Units.mk0 x hx)
  change aeval (C ((Units.mk0 x hx ^ (1 : ℤ) : ℚˣ) : ℚ) * X)
      (Polynomial.mapAlgHom (CommAlgCat.Hom.hom (𝟙 Q)) (toPoly z.1)) =
    (((Units.map (C : ℚ →+* Polynomial ℚ).toMonoidHom (Units.mk0 x hx))⁻¹ : (Polynomial ℚ)ˣ) :
      Polynomial ℚ) * Polynomial.mapAlgHom (CommAlgCat.Hom.hom (𝟙 Q)) (toPoly z.1) at h
  simpa [← Polynomial.comp_eq_aeval, Units.coe_map_inv, Polynomial.mapAlgHom_id] using
    congrArg (Polynomial.eval 1) h

/-- For `𝔸¹` with weight `1`, `p⁺ : Z⁺ → Z` is onto on `ℚ`-points (`Z⁺ = Z`), via `c X`; fails
if `Z⁺` uses the wrong weight or `p⁺` evaluates anywhere but at `1`.
Catalogue: rt-def-attractor. -/
theorem attractorToSpace_linePos_surj (c : ℚ) :
    ∃ z : linePos.attractor.toFunctor.obj Q, (linePos.attractorToSpace 1).app Q z = c :=
  ⟨⟨C c * X, fun R' φ t => by
    change aeval (C ((t ^ (1 : ℤ) : R'ˣ) : R') * X) (Polynomial.mapAlgHom φ.hom (C c * X)) =
      ((Units.map (C : R' →+* Polynomial R').toMonoidHom t : (Polynomial R')ˣ) : Polynomial R') *
        Polynomial.mapAlgHom φ.hom (C c * X)
    simp [mul_left_comm]⟩, by
    change aeval (1 : ℚ) (C c * X) = c
    simp⟩

/-- For `𝔸¹` with weight `1` (all weights positive) the repeller is `{0}` on `ℚ`-points; fails if
`Z⁻` is defined with `𝔸¹` (weight `1`) instead of `𝔸¹₋`.
Catalogue: rt-def-repeller. -/
theorem repeller_linePos_eq_zero (z : linePos.repeller.toFunctor.obj Q) : toPoly z.1 = 0 := by
  refine poly_eq_zero _ fun x hx => ?_
  have hx' : x⁻¹ ≠ 0 := inv_ne_zero hx
  have h := z.2 Q (𝟙 Q) (Units.mk0 x⁻¹ hx')
  change aeval (C ((Units.mk0 x⁻¹ hx' ^ (-1 : ℤ) : ℚˣ) : ℚ) * X)
      (Polynomial.mapAlgHom (CommAlgCat.Hom.hom (𝟙 Q)) (toPoly z.1)) =
    ((Units.map (C : ℚ →+* Polynomial ℚ).toMonoidHom (Units.mk0 x⁻¹ hx') : (Polynomial ℚ)ˣ) :
      Polynomial ℚ) * Polynomial.mapAlgHom (CommAlgCat.Hom.hom (𝟙 Q)) (toPoly z.1) at h
  simpa [← Polynomial.comp_eq_aeval, Polynomial.mapAlgHom_id] using
    congrArg (Polynomial.eval 1) h

/-- For `𝔸¹` with weight `-1`, `p⁻ : Z⁻ → Z` is onto on `ℚ`-points (`Z⁻ = Z`), via `c X`; fails
if `Z⁻` uses weight `1` or `p⁻` evaluates anywhere but at `1`.
Catalogue: rt-def-repeller. -/
theorem attractorToSpace_lineNeg_surj (c : ℚ) :
    ∃ z : lineNeg.repeller.toFunctor.obj Q, (lineNeg.attractorToSpace (-1)).app Q z = c :=
  ⟨⟨C c * X, fun R' φ t => by
    change aeval (C ((t ^ (-1 : ℤ) : R'ˣ) : R') * X) (Polynomial.mapAlgHom φ.hom (C c * X)) =
      (((Units.map (C : R' →+* Polynomial R').toMonoidHom t)⁻¹ : (Polynomial R')ˣ) :
        Polynomial R') * Polynomial.mapAlgHom φ.hom (C c * X)
    simp [Units.coe_map_inv, mul_left_comm]⟩, by
    change aeval (1 : ℚ) (C c * X) = c
    simp⟩

/-- `p ∘ i` is the inclusion `Z⁰ ⊆ Z` (for `p⁺, i⁺` and `p⁻, i⁻`).
Catalogue: rt-con-structure-morphisms-p-q-i-repeller. -/
theorem attractorToSpace_fixedPointsToAttractor (a : GmAction Z) (n : ℤ) {R : CommAlgCat.{u} k}
    (z : a.fixedPoints.toFunctor.obj R) :
    (a.attractorToSpace n).app R ((a.fixedPointsToAttractor n).app R z) = z.1 := by
  have e : polyC R ≫ polyEval (1 : R) = 𝟙 R := CommAlgCat.hom_ext (AlgHom.ext fun x => by
    change aeval (1 : R) (C x) = x; simp)
  change Z.map (polyEval (1 : R)) (Z.map (polyC R) z.1) = z.1
  rw [← Functor.map_comp_apply, e, Functor.map_id_apply]

/-- `q⁻` sends the repeller point `c X` of `𝔸¹` (weight `-1`) to `0`; fails if `q⁻` evaluates
at `1`.
Catalogue: rt-con-structure-morphisms-p-q-i-repeller. -/
theorem contraction_lineNeg (c : ℚ) (h : C c * X ∈ lineNeg.repeller.obj Q) :
    ((lineNeg.contraction (-1)).app Q ⟨C c * X, h⟩).1 = (0 : ℚ) := by
  change aeval (0 : ℚ) (C c * X) = 0
  simp

/-- `q ∘ i = id` on `Z⁰`.
Catalogue: rt-def-contraction-map. -/
theorem contraction_fixedPointsToAttractor (a : GmAction Z) (n : ℤ) {R : CommAlgCat.{u} k}
    (z : a.fixedPoints.toFunctor.obj R) :
    ((a.contraction n).app R ((a.fixedPointsToAttractor n).app R z)).1 = z.1 := by
  have e : polyC R ≫ polyEval (0 : R) = 𝟙 R := CommAlgCat.hom_ext (AlgHom.ext fun x => by
    change aeval (0 : R) (C x) = x; simp)
  change Z.map (polyEval (0 : R)) (Z.map (polyC R) z.1) = z.1
  rw [← Functor.map_comp_apply, e, Functor.map_id_apply]

/-- For `𝔸¹` with weight `1`, `q⁺(c X) = lim_{t → 0} t c = 0`; fails if `q⁺` evaluates at `1`.
Catalogue: rt-def-contraction-map. -/
theorem contraction_linePos (c : ℚ) (h : C c * X ∈ linePos.attractor.obj Q) :
    ((linePos.contraction 1).app Q ⟨C c * X, h⟩).1 = (0 : ℚ) := by
  change aeval (0 : ℚ) (C c * X) = 0
  simp

/-- On units the `𝔸¹`-action recovers the `𝔾ₘ`-action: `t · z = t z` for `t ∈ Rˣ`; fails if the
`𝔸¹`-action is trivial or does not extend the `𝔾ₘ`-action.
Catalogue: rt-con-1-monoid-action-attractor. -/
theorem attractorSmul_units (a : GmAction Z) {R : CommAlgCat.{u} k} (t : Rˣ)
    (z : a.attractor.toFunctor.obj R) :
    (a.attractorSmul 1 (t : R) z).1 =
      a.smul (Units.map (C : R →+* Polynomial R).toMonoidHom t) z.1 := by
  have h := z.2 R (𝟙 R) t
  simp only [zpow_one] at h
  have e : Z.map (polyFunctor.map (𝟙 R)) z.1 = z.1 :=
    (congrArg (fun f => Z.map f z.1) (polyFunctor.map_id R)).trans (Z.map_id_apply _ z.1)
  exact (congrArg (fun x => Z.map (polyScale (t : R)) x) e.symm).trans
    (h.trans (congrArg (fun x => a.smul _ x) e))

/-- `0 ∈ 𝔸¹` acts as `i ∘ q`: `0 · z` is the constant map at `z(0)`; fails if the action is
trivial or `q` does not evaluate at `0`.
Catalogue: rt-con-1-monoid-action-attractor. -/
theorem attractorSmul_zero (a : GmAction Z) (n : ℤ) {R : CommAlgCat.{u} k}
    (z : (a.weightedAttractor n).toFunctor.obj R) :
    a.attractorSmul n (0 : R) z =
      (a.fixedPointsToAttractor n).app R ((a.contraction n).app R z) := by
  have e : polyEval (0 : R) ≫ polyC R = polyScale (0 : R) :=
    CommAlgCat.hom_ext (algHom_ext' (AlgHom.ext fun x => by
      change C (aeval (0 : R) (C x)) = aeval (C (0 : R) * X) (C x); simp) (by
      change C (aeval (0 : R) (X : Polynomial R)) = aeval (C (0 : R) * X) (X : Polynomial R)
      simp))
  refine Subtype.ext ?_
  change Z.map (polyScale (0 : R)) z.1 = Z.map (polyC R) (Z.map (polyEval (0 : R)) z.1)
  rw [← Functor.map_comp_apply, e]

/-- `1 ∈ 𝔸¹` acts trivially.
Catalogue: rt-con-1-monoid-action-attractor. -/
theorem attractorSmul_one (a : GmAction Z) (n : ℤ) {R : CommAlgCat.{u} k}
    (z : (a.weightedAttractor n).toFunctor.obj R) : a.attractorSmul n (1 : R) z = z := by
  have e : polyScale (1 : R) = 𝟙 _ :=
    CommAlgCat.hom_ext (algHom_ext' (AlgHom.ext fun x => by
      change aeval (C (1 : R) * X) (C x) = C x; simp) (by
      change aeval (C (1 : R) * X) (X : Polynomial R) = X; simp))
  exact Subtype.ext (by change Z.map (polyScale (1 : R)) z.1 = z.1; rw [e, Functor.map_id_apply])

/-- The `𝔸¹`-action `r · z = r z` on `𝔸¹` extending the weight-`1` action. -/
def linePosA1 : linePos.A1Extension where
  smul r z := r * z
  mul_smul r s z := mul_assoc r s z
  map_smul f r z := map_mul f.hom r z
  smul_units _ _ := rfl

/-- The group functor `𝔾ₘ = (R ↦ Rˣ)`. -/
abbrev gmFunctor : CommAlgCat.{u} k ⥤ Type u where
  obj R := Rˣ
  map f := ↾Units.map (f.hom : _ →* _)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- The monoid functor `𝔸¹ = (R ↦ (R, ·))`. -/
abbrev a1Functor : CommAlgCat.{u} k ⥤ Type u where
  obj R := R
  map f := ↾fun x => f x
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `𝔾ₘ` is a monoid object of `CommAlgCat.{u} k ⥤ Type u`. -/
instance : MonObj (gmFunctor (k := k)) where
  one := { app R := ↾fun _ => (1 : Rˣ), naturality _ _ f := by ext; exact (map_one _).symm }
  mul := { app R := ↾fun p => (p.1 * p.2 : Rˣ),
           naturality _ _ f := by ext; exact (map_mul _ _ _).symm }
  one_mul := by ext R ⟨_, t⟩; exact congrArg Units.val (_root_.one_mul t)
  mul_one := by ext R ⟨t, _⟩; exact congrArg Units.val (_root_.mul_one t)
  mul_assoc := by ext R ⟨⟨s, t⟩, r⟩; exact congrArg Units.val (_root_.mul_assoc s t r)

/-- `𝔸¹` is a monoid object of `CommAlgCat.{u} k ⥤ Type u`. -/
instance : MonObj (a1Functor (k := k)) where
  one := { app R := ↾fun _ => (1 : R), naturality _ _ f := by ext; exact (map_one f.hom).symm }
  mul := { app R := ↾fun p => (p.1 * p.2 : R),
           naturality _ _ f := by ext; exact (map_mul f.hom _ _).symm }
  one_mul := by ext R ⟨_, t⟩; exact _root_.one_mul (t : R)
  mul_one := by ext R ⟨t, _⟩; exact _root_.mul_one (t : R)
  mul_assoc := by ext R ⟨⟨s, t⟩, r⟩; exact _root_.mul_assoc (s : R) t r

/-- The inclusion `𝔾ₘ → 𝔸¹`. -/
def gmToA1 : gmFunctor (k := k) ⟶ a1Functor where
  app R := ↾fun (t : Rˣ) => (t : R)

/-- `𝔾ₘ → 𝔸¹` is a morphism of monoid objects. -/
instance : IsMonHom (gmToA1 (k := k)) where
  one_hom := rfl
  mul_hom := rfl

section ModObj

variable {Z : CommAlgCat.{u} k ⥤ Type u}

/-- A `GmAction` at `w = u` gives Mathlib's `ModObj 𝔾ₘ Z`, with action map `(t, z) ↦ t · z`.
Catalogue: rt-def-space-gm-equivariant-maps. -/
@[instance_reducible]
def toModObj (a : GmAction Z) : ModObj (gmFunctor (k := k)) Z where
  smul := { app _ := ↾fun p => a.smul p.1 p.2,
            naturality _ _ f := by ext ⟨t, z⟩; exact (a.map_smul f t z).symm }
  one_smul := by ext R ⟨_, z⟩; exact a.one_smul z
  mul_smul := by ext R ⟨⟨s, t⟩, z⟩; exact a.mul_smul s t z

/-- Mathlib's `ModObj 𝔾ₘ Z` gives a `GmAction` on `Z`, `t · z = γ(t, z)`.
Catalogue: rt-def-space-gm-equivariant-maps. -/
def ofModObj [ModObj (gmFunctor (k := k)) Z] : GmAction Z where
  smul t z := (ModObj.smul (M := gmFunctor (k := k)) (X := Z)).app _ (t, z)
  one_smul {R} z := ConcreteCategory.congr_hom
    (NatTrans.congr_app (ModObj.one_smul (M := gmFunctor (k := k)) Z) R)
    ((PUnit.unit, z) : PUnit × Z.obj R)
  mul_smul {R} s t z := ConcreteCategory.congr_hom
    (NatTrans.congr_app (ModObj.mul_smul (M := gmFunctor (k := k)) Z) R)
    (((s, t), z) : (Rˣ × Rˣ) × Z.obj R)
  map_smul {R _} f t z := (ConcreteCategory.congr_hom
    ((ModObj.smul (M := gmFunctor (k := k)) (X := Z)).naturality f) ((t, z) : Rˣ × Z.obj R)).symm

/-- `GmAction → ModObj 𝔾ₘ → GmAction` is the identity; fails if `toModObj` or `ofModObj`
changes the action (e.g. by `t ↦ t⁻¹`).
Catalogue: rt-def-space-gm-equivariant-maps. -/
theorem ofModObj_toModObj_smul (a : GmAction Z) {R : CommAlgCat.{u} k} (t : Rˣ) (z : Z.obj R) :
    (letI := toModObj a; ofModObj (Z := Z)).smul t z = a.smul t z := rfl

/-- `ModObj 𝔾ₘ → GmAction → ModObj 𝔾ₘ` is the identity on action maps.
Catalogue: rt-def-space-gm-equivariant-maps. -/
theorem toModObj_ofModObj_smul [ModObj (gmFunctor (k := k)) Z] :
    (toModObj (ofModObj (Z := Z))).smul = ModObj.smul (M := gmFunctor (k := k)) (X := Z) := by
  ext R ⟨t, z⟩; rfl

/-- An `A1Extension` of `a` at `w = u` gives Mathlib's `ModObj 𝔸¹ Z`, `(r, z) ↦ r · z`.
Catalogue: rt-def-contracting-action. -/
@[instance_reducible]
def a1ToModObj {a : GmAction Z} (e : a.A1Extension) : ModObj (a1Functor (k := k)) Z where
  smul := { app _ := ↾fun p => e.smul p.1 p.2,
            naturality _ _ f := by ext ⟨r, z⟩; exact (e.map_smul f r z).symm }
  one_smul := by ext R ⟨_, z⟩; exact (e.smul_units 1 z).trans (a.one_smul z)
  mul_smul := by ext R ⟨⟨r, s⟩, z⟩; exact e.mul_smul r s z

/-- The `ModObj 𝔸¹ Z` of an `A1Extension` of `a`, restricted along `𝔾ₘ → 𝔸¹`
(`Mod.scalarRestriction`, the object part of `Mod.comap`), is the `ModObj 𝔾ₘ Z` of `a`; fails
if the extension need not restrict to `a` on units.
Catalogue: rt-def-contracting-action. -/
theorem scalarRestriction_a1ToModObj_smul {a : GmAction Z} (e : a.A1Extension) :
    (letI := a1ToModObj e; Mod.scalarRestriction (gmToA1 (k := k)) Z).smul = (toModObj a).smul := by
  ext R ⟨t, z⟩; exact e.smul_units t z

/-- A `ModObj 𝔸¹ Z` whose restriction along `𝔾ₘ → 𝔸¹` is the `ModObj 𝔾ₘ Z` of `a` gives an
`A1Extension` of `a`.
Catalogue: rt-def-contracting-action. -/
def a1OfModObj (a : GmAction Z) [ModObj (a1Functor (k := k)) Z]
    (h : (Mod.scalarRestriction (gmToA1 (k := k)) Z).smul = (toModObj a).smul) :
    a.A1Extension where
  smul r z := (ModObj.smul (M := a1Functor (k := k)) (X := Z)).app _ (r, z)
  mul_smul {R} r s z := ConcreteCategory.congr_hom
    (NatTrans.congr_app (ModObj.mul_smul (M := a1Functor (k := k)) Z) R)
    (((r, s), z) : (R × R) × Z.obj R)
  map_smul {R _} f r z := (ConcreteCategory.congr_hom
    ((ModObj.smul (M := a1Functor (k := k)) (X := Z)).naturality f) ((r, z) : R × Z.obj R)).symm
  smul_units {R} t z := ConcreteCategory.congr_hom (NatTrans.congr_app h R) ((t, z) : Rˣ × Z.obj R)

/-- `A1Extension → ModObj 𝔸¹ → A1Extension` is the identity.
Catalogue: rt-def-contracting-action. -/
theorem a1OfModObj_a1ToModObj_smul {a : GmAction Z} (e : a.A1Extension)
    {R : CommAlgCat.{u} k} (r : R) (z : Z.obj R) :
    (letI := a1ToModObj e; a1OfModObj a (scalarRestriction_a1ToModObj_smul e)).smul r z =
      e.smul r z := rfl

end ModObj

/-- `𝔸¹` with weight `1` (`Spec ℚ[x]`, `deg x = 1`, `A₀ = ℚ`) is contracting, `0` acting through
the point `0`; fails if contracting asks for more than an `𝔸¹`-extension through a `k`-point.
Catalogue: rt-def-contracting-action. -/
theorem isContracting_linePos : linePos.IsContracting :=
  ⟨linePosA1, (0 : ℚ), fun R z => by simp [linePosA1]⟩

/-- `𝔸¹` with weight `-1` is not contracting (no `𝔸¹`-extension); fails if the extension is not
required to restrict to the given `𝔾ₘ`-action.
Catalogue: rt-def-contracting-action. -/
theorem not_isContracting_lineNeg : ¬ lineNeg.IsContracting := by
  rintro ⟨e, -, -⟩
  have hy : ∀ x : ℚ, x ≠ 0 →
      (e.smul (R := .of ℚ (Polynomial ℚ)) X 1 : Polynomial ℚ).eval x = x⁻¹ := fun x hx => by
    have h1 := e.map_smul (CommAlgCat.ofHom (aeval x) : CommAlgCat.of ℚ (Polynomial ℚ) ⟶ Q) X 1
    rw [show (CommAlgCat.ofHom (aeval x) : CommAlgCat.of ℚ (Polynomial ℚ) ⟶ Q) X =
      ((Units.mk0 x hx : ℚˣ) : ℚ) by simp, e.smul_units] at h1
    simpa [lineNeg] using h1
  have h0 := poly_eq_zero _ fun x hx => by rw [hy x hx, hy 1 one_ne_zero]; simp
  simpa [h0] using hy 1 one_ne_zero

/-- The empty space is not contracting (the action of `0` cannot factor through `pt`); fails if
the factorisation through a `k`-point is dropped.
Catalogue: rt-def-contracting-action. -/
theorem not_isContracting_empty :
    ¬ (trivialAction ((Functor.const (CommAlgCat.{u} k)).obj PEmpty.{w + 1})).IsContracting := by
  rintro ⟨-, c, -⟩
  exact c.elim

/-- The degenerate contractive situation `π = s = id : pt → pt`, `𝔸¹` acting trivially. -/
def trivialSituation : ContractiveSituation (pt (k := ℚ)) (pt (k := ℚ)) where
  π := 𝟙 _
  s := 𝟙 _
  s_π := Category.id_comp _
  affine _ x := Functor.IsCorepresentable.mk' (asIso (pullback.snd (𝟙 _) x)).symm
  smul _ w := w
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  map_smul _ _ _ := rfl
  π_smul _ _ := rfl
  zero_smul _ := rfl

/-- The affine plane over `ℚ`, `R ↦ R × R`, the trivial line bundle over `𝔸¹`. -/
abbrev plane : CommAlgCat.{0} ℚ ⥤ Type where
  obj R := R × R
  map f := ↾fun p => (f p.1, f p.2)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The bundle projection `π : 𝔸² → 𝔸¹`, `(u, w) ↦ u`. -/
def planeFst : plane ⟶ line where
  app _ := ↾fun p => p.1

/-- The zero section `s : 𝔸¹ → 𝔸²`, `u ↦ (u, 0)`. -/
def zeroSection : line ⟶ plane where
  app _ := ↾fun u => (u, 0)
  naturality _ _ f := by
    ext u
    · rfl
    · exact (map_zero f.hom).symm

/-- The `ℚ`-algebra map `A[X] → R`, `a ↦ f a`, `X ↦ r`. -/
noncomputable def polyLift {A R : CommAlgCat.{0} ℚ} (f : A ⟶ R) (r : R) : polyFunctor.obj A ⟶ R :=
  CommAlgCat.ofHom
    { Polynomial.eval₂RingHom (f.hom : A →+* R) r with
      commutes' := fun c => by
        exact (Polynomial.eval₂_C _ _).trans (f.hom.commutes c) }

/-- `polyLift` is natural in the target. -/
theorem polyLift_comp {A R R' : CommAlgCat.{0} ℚ} (f : A ⟶ R) (r : R) (g : R ⟶ R') :
    polyLift (f ≫ g) (g r) = polyLift f r ≫ g :=
  CommAlgCat.hom_ext (algHom_ext' (AlgHom.ext fun a => by
    change Polynomial.eval₂ _ _ (C a) = g.hom (Polynomial.eval₂ _ _ (C a))
    simp) (by
    change Polynomial.eval₂ _ _ X = g.hom (Polynomial.eval₂ _ _ X)
    simp))

/-- Yoneda for `𝔸¹`, a map `x : Spec A → 𝔸¹` is the point `x(id) ∈ A`. -/
theorem line_yoneda {A R : CommAlgCat.{0} ℚ} (x : coyoneda.obj (op A) ⟶ line) (g : A ⟶ R) :
    x.app R g = g (x.app A (𝟙 A)) := by
  have h := NatTrans.naturality_apply x g (𝟙 A)
  exact (congrArg (x.app R) (Category.id_comp g).symm).trans h

/-- `Spec A[X]` as a cone over `𝔸² → 𝔸¹ ← Spec A`, with legs `f ↦ (f(x), f(X))` and
`f ↦ f|_A`, where `x ∈ A` is the point `x`. -/
noncomputable def planeCone (A : CommAlgCat.{0} ℚ) (x : coyoneda.obj (op A) ⟶ line) :
    PullbackCone planeFst x :=
  PullbackCone.mk (W := coyoneda.obj (op (polyFunctor.obj A)))
    { app _ := ↾fun f => (f.hom (C (x.app A (𝟙 A))), f.hom X) }
    { app _ := ↾fun f => polyC A ≫ f }
    (NatTrans.ext (funext fun R => ConcreteCategory.hom_ext _ _ fun f =>
      (line_yoneda x (polyC A ≫ f)).symm))

/-- The cone `Spec A[X]` is a pullback, so `Spec A ×_{𝔸¹} 𝔸² ≅ Spec A[X]`. -/
noncomputable def planeConeIsLimit (A : CommAlgCat.{0} ℚ) (x : coyoneda.obj (op A) ⟶ line) :
    IsLimit (planeCone A x) :=
  PullbackCone.IsLimit.mk _
    (fun s => { app R := ↾fun y => polyLift (s.snd.app R y) (s.fst.app R y).2
                naturality R R' g := by
                  ext y
                  change polyLift (s.snd.app R' (s.pt.map g y))
                      (s.fst.app R' (s.pt.map g y)).2 =
                    polyLift (s.snd.app R y) (s.fst.app R y).2 ≫ g
                  rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
                  exact polyLift_comp _ _ _ })
    (fun s => by
      refine NatTrans.ext (funext fun R => ConcreteCategory.hom_ext _ _ fun y => ?_)
      refine Prod.ext ?_ ?_
      · change Polynomial.eval₂ _ _ (C (x.app A (𝟙 A))) = (s.fst.app R y).1
        rw [Polynomial.eval₂_C]
        have h := congrArg (fun φ : s.pt ⟶ line => φ.app R y) s.condition
        exact (line_yoneda x (s.snd.app R y)).symm.trans h.symm
      · change Polynomial.eval₂ _ _ X = _
        simp)
    (fun s => by
      refine NatTrans.ext (funext fun R => ConcreteCategory.hom_ext _ _ fun y => ?_)
      refine CommAlgCat.hom_ext (AlgHom.ext fun a => ?_)
      change Polynomial.eval₂ _ _ (C a) = _
      simp)
    (fun s m h₁ h₂ => by
      refine NatTrans.ext (funext fun R => ConcreteCategory.hom_ext _ _ fun y => ?_)
      refine CommAlgCat.hom_ext (algHom_ext' (AlgHom.ext fun a => ?_) ?_)
      · change (m.app R y).hom (C a) = Polynomial.eval₂ _ _ (C a)
        rw [Polynomial.eval₂_C]
        exact congrArg (fun φ => ((φ : _ ⟶ _).app R y).hom a) h₂
      · change (m.app R y).hom X = Polynomial.eval₂ _ _ X
        rw [Polynomial.eval₂_X]
        exact congrArg (fun φ : s.pt ⟶ plane => (φ.app R y).2) h₁)

/-- The contractive situation of the trivial line bundle `π : 𝔸² → 𝔸¹` over `ℚ`, `(u, w) ↦ u`,
with the zero section `s(u) = (u, 0)` and `𝔸¹` scaling the fibres, `r · (u, w) = (u, r w)`
(`0 · (u, w) = (u, 0) = s(π(u, w))`); `π` is affine since `Spec A ×_{𝔸¹} 𝔸² ≅ Spec A[X]`. -/
noncomputable def lineBundle : ContractiveSituation plane line where
  π := planeFst
  s := zeroSection
  s_π := rfl
  affine A x := Functor.IsCorepresentable.mk'
    ((planeConeIsLimit A x).conePointUniqueUpToIso (limit.isLimit _))
  smul r w := (w.1, r * w.2)
  one_smul w := Prod.ext rfl (one_mul w.2)
  mul_smul r r' w := Prod.ext rfl (mul_assoc r r' w.2)
  map_smul f r w := Prod.ext rfl (map_mul f.hom r w.2)
  π_smul _ _ := rfl
  zero_smul w := show (w.1, 0 * w.2) = (w.1, 0) by rw [zero_mul]

/-- In a contractive situation `π ∘ s = id`, so `s` is injective on points.
Catalogue: rt-con-abstract-contractive-situation-schematic-affine-map-1-action. -/
theorem ContractiveSituation.s_injective {W U : CommAlgCat.{u} k ⥤ Type u}
    (S : ContractiveSituation W U) (R : CommAlgCat.{u} k) : Function.Injective (S.s.app R) :=
  fun x y h => by
    have hx : ∀ u, S.π.app R (S.s.app R u) = u := fun u => by
      simpa using congrArg (fun f : U ⟶ U => f.app R u) S.s_π
    rw [← hx x, h, hx y]

/-- In a contractive situation `s(π(r · w)) = 0 · w`; fails if `0` is not required to act as
`s ∘ π` (e.g. acts as the identity).
Catalogue: rt-con-abstract-contractive-situation-schematic-affine-map-1-action. -/
theorem ContractiveSituation.s_π_smul {W U : CommAlgCat.{u} k ⥤ Type u}
    (S : ContractiveSituation W U) {R : CommAlgCat.{u} k} (r : R) (w : W.obj R) :
    S.s.app R (S.π.app R (S.smul r w)) = S.smul 0 w := by
  rw [S.π_smul, S.zero_smul]

/-- No contractive situation on `π : 𝔸² → 𝔸¹` with the zero section has the trivial
`𝔸¹`-action `r · w = w`: `0 · (u, 1)` would be `(u, 1) ≠ (u, 0) = s(π(u, 1))`; fails if `0` is
not required to act as `s ∘ π`.
Catalogue: rt-con-abstract-contractive-situation-schematic-affine-map-1-action. -/
theorem not_exists_contractiveSituation_trivial :
    ¬ ∃ S : ContractiveSituation plane line, S.π = planeFst ∧ S.s = zeroSection ∧
      ∀ (R : CommAlgCat.{0} ℚ) (r : R) (w : plane.obj R), S.smul r w = w := by
  rintro ⟨S, hπ, hs, h⟩
  have h0 := S.zero_smul (R := Q) ((0 : ℚ), (1 : ℚ))
  rw [h, hπ, hs] at h0
  exact one_ne_zero (congrArg Prod.snd h0)

/-- In `lineBundle` the `𝔸¹`-action preserves the fibre over `u` and scales it, `r · (u, w) =
(u, r w)`, with `0` acting as `s ∘ π`; fails if the action is trivial or moves the base.
Catalogue: rt-con-abstract-contractive-situation-schematic-affine-map-1-action. -/
theorem lineBundle_smul (R : CommAlgCat.{0} ℚ) (r u w : R) :
    lineBundle.smul r ((u, w) : plane.obj R) = (u, r * w) ∧
      lineBundle.smul 0 ((u, w) : plane.obj R) = lineBundle.s.app R u :=
  ⟨rfl, Prod.ext rfl (zero_mul w)⟩

end AlgebraicGeometry.GmAction.Sanity
