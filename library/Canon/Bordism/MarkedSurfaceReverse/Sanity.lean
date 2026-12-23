/-
Tests for the orientation reversal of marked surfaces and of their morphisms.
-/
import Canon.Bordism.MarkedSurfaceReverse
import Canon.Bordism.MarkedSurfaceUnion
import Canon.Bordism.MarkedSurface.Sanity
import Canon.Manifold.Orientation.Sanity
import Canon.Lemmas.Bordism.MarkedReverseWallIndex
import Canon.Lemmas.Bordism.MarkedTorusComp

/-!
# Tests for the orientation reversal of marked surfaces and of their morphisms

* The surface of `-Σ` is the surface of `Σ` with the opposite orientation: the identity map
  from `Σ` to `-Σ` reverses orientation, a marked surface with a point differs from its
  reversal, and reversing twice gives the marked surface back.
* The marked points, the tangent rays and the subgroup are those of `Σ`; the subgroup is
  Lagrangian for both orientations, the intersection pairing of `-Σ` being the negative of the
  intersection pairing of `Σ`.
* The example: on the reversed marked torus the two circles have the intersection number `-1`.
* The reversal of a disjoint union is the disjoint union of the reversals.
* The reversal of a morphism `(f, s)` is the class of the same diffeomorphisms with the integer
  `-s`; reversing twice gives the same diffeomorphisms and the integer `s` back, and the
  reversal is a bijection from the morphisms `Σ₁ → Σ₂` onto the morphisms `-Σ₁ → -Σ₂`.
* The reversal is compatible with the structure of the morphisms: the identity goes to the
  identity, inverses to inverses, and the reversal of a composite is the composite of the
  reversals, Wall's triple index changing its sign with the orientation.
* On the torus: where `(id, s₂) ∘ (id, s₁) = (id, s₂ + s₁ - 1)`, the reversals compose to a
  morphism with the integer `-s₂ - s₁ + 1`; and between the reversed tori
  `(id, s₂) ∘ (id, s₁) = (id, s₂ + s₁ + 1)`, so keeping the integer would not respect the
  composition.
* The reversal of the Dehn twist `(τ, s)` of the marked torus is `(τ, -s)`, a morphism of the
  reversed marked torus: there the two circles have the intersection number `-1`, and the
  marked point and its ray are those of the marked torus.
-/

namespace BordismB.MarkedSurfaceReverseSanity

open AlgebraicTopology Manifold.FlatTorus MarkedSurfaceSanity BordismB.MarkedSurface
open scoped Manifold ContDiff

section Orientation

/-- The surface of the reversal is the surface with the opposite orientation. -/
theorem surface_reverse (S : MarkedSurface) :
    S.opposite.surface = S.surface.reverse ∧
      S.opposite.surface.orientation = -S.surface.orientation :=
  ⟨rfl, rfl⟩

/-- **The orientation is reversed**: the identity map from the surface of `Σ` to the surface of
`−Σ` reverses orientation. -/
theorem reverses_refl (S : MarkedSurface) :
    S.surface.orientation.Reverses S.opposite.surface.orientation
      (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) :=
  Manifold.Orientation.reverses_neg_iff.2
    (Manifold.Orientation.preserves_diffeomorph_refl S.surface.orientation)

/-- Two marked surfaces on the same manifold with the same marked points, the same rays and the
same subgroup, and with equal orientations, are equal. -/
theorem mk_congr_orientation {C : Type} [TopologicalSpace C] [T2Space C] [CompactSpace C]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) C] [IsManifold (𝓡 2) ∞ C]
    {o o' : Manifold.Orientation (𝓡 2) C} (h : o = o') (P : Finset C)
    {V V' : ∀ p : P, Module.RaySpace (TangentSpace (𝓡 2) (p : C))} (hV : ∀ p, V p = V' p)
    (L : Submodule ℤ (singularCohomologyB ℤ C ℤ 1))
    (hL : ClosedOrientedManifold.IsCupLagrangian ⟨C, o⟩ L)
    (hL' : ClosedOrientedManifold.IsCupLagrangian ⟨C, o'⟩ L) :
    (⟨⟨C, o⟩, P, V, L, hL⟩ : MarkedSurface) = ⟨⟨C, o'⟩, P, V', L, hL'⟩ := by
  subst h
  obtain rfl : V = V' := funext hV
  rfl

/-- **Reversing twice** gives the marked surface back. -/
theorem reverse_reverse (S : MarkedSurface) : S.opposite.opposite = S :=
  mk_congr_orientation (Manifold.Orientation.neg_neg S.surface.orientation) S.points
    (fun _ => rfl) S.lagrangian _ _

/-- **The reversal is another marked surface**: a marked surface whose surface has a point
differs from its orientation reversal. -/
theorem reverse_ne_self (S : MarkedSurface) [Nonempty S.surface.carrier] : S.opposite ≠ S := by
  intro h
  have h1 : S.surface.reverse = S.surface := congrArg MarkedSurface.surface h
  exact Manifold.Orientation.neg_ne_self S.surface.orientation
    (eq_of_heq (ClosedOrientedManifold.mk.inj h1).2.2.2)

end Orientation

section Marking

/-- **The marking is kept**: the reversal has the same marked points, the same tangent ray at
each of them, and the same subgroup. -/
theorem marking_reverse (S : MarkedSurface) :
    S.opposite.points = S.points ∧ (∀ p : S.points, S.opposite.ray p = S.ray p) ∧
      S.opposite.lagrangian = S.lagrangian :=
  ⟨rfl, fun _ => rfl, rfl⟩

/-- **The intersection pairing changes its sign**: if `β` is the cup product pairing of the
surface of `Σ`, then `−β` is the cup product pairing of the surface of `−Σ`. -/
theorem isCupPairing_surface_reverse (S : MarkedSurface)
    {β : LinearMap.BilinForm ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}
    (hβ : S.surface.IsCupPairing (p := 1) (q := 1) ℤ β) :
    S.opposite.surface.IsCupPairing (p := 1) (q := 1) ℤ (-β) :=
  hβ.reverse_neg

/-- The Lagrangian subgroups of the surface of `−Σ` are the Lagrangian subgroups of the surface
of `Σ`, so the subgroup of `Σ` may be kept. -/
theorem isIntegralLagrangian_surface_reverse_iff (S : MarkedSurface)
    (L : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)) :
    S.opposite.surface.IsCupLagrangian L ↔ S.surface.IsCupLagrangian L :=
  IntegralLagrangianSanity.isIntegralLagrangian_reverse_iff L

end Marking

section Example

/-- **The reversed marked torus**: the torus `ℝ² / ℤ²` with the opposite orientation, the same
marked point, ray and subgroup.  On it the two circles have the intersection number `−1`: the
cup product pairing of its surface takes the value `−1` on the first and the second winding
class, on which the pairing of the torus takes the value `1`. -/
theorem reverse_torusOnePoint
    {β : LinearMap.BilinForm ℤ (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1)}
    (hβ : torusOnePoint.opposite.surface.IsCupPairing (p := 1) (q := 1) ℤ β) :
    β (windingClassOne ℤ) (windingClassTwo ℤ) = -1 ∧
      torusOnePoint.opposite.points =
        ({(proj 0 : Manifold.FlatTorus 2)} : Finset (Manifold.FlatTorus 2)) ∧
      torusOnePoint.opposite.lagrangian = Submodule.span ℤ {windingClassTwo ℤ} := by
  have h1 : flatTorus.reverse.IsCupPairing (p := 1) (q := 1) ℤ (-periodForm ℤ) :=
    (ClosedOrientedManifold.isCupPairing_flatTorus_periodForm ℤ).reverse_neg
  obtain rfl : β = -periodForm ℤ :=
    (ClosedOrientedManifold.existsUnique_isCupPairing (p := 1) (q := 1) flatTorus.reverse ℤ).unique
      hβ h1
  refine ⟨?_, rfl, rfl⟩
  rw [LinearMap.neg_apply, LinearMap.neg_apply, periodForm_windingClassOne_windingClassTwo]

end Example


section Union

/-- **Reversal and disjoint union**: the reversal of a disjoint union of two marked surfaces is
the disjoint union of their reversals. -/
theorem reverse_sum (S T : MarkedSurface) :
    (S.union T).opposite = S.opposite.union T.opposite := by
  obtain ⟨⟨C, o⟩, P, V, L, hL⟩ := S
  obtain ⟨⟨D, o'⟩, Q, W, K, hK⟩ := T
  refine mk_congr_orientation (Manifold.Orientation.neg_sum o o') _ (fun p => ?_) _ _ _
  obtain ⟨a | b, h⟩ := p
  · rfl
  · rfl

end Union

section MorphismValues

variable {S₁ S₂ : MarkedSurface}

/-- **The reversal of `(f, s)` is `(f, -s)`**: for a diffeomorphism `φ` of marked surfaces and an
integer `s`, the reversal of the morphism `(φ, s)` is the class of `φ`, seen between the
orientation reversals, with the integer `-s`; and `φ` seen between the reversals is the same
map. -/
theorem reverse_mk (φ : Morphism.MarkedDiffeo S₁ S₂) (s : ℤ) :
    (⟨Quot.mk _ φ, s⟩ : Morphism S₁ S₂).reverse = ⟨Quot.mk _ φ.reverse, -s⟩ ∧
      ∀ x : S₁.surface.carrier, φ.reverse.1 x = φ.1 x :=
  ⟨rfl, fun _ => rfl⟩

/-- The integer of the reversal of a morphism is the opposite integer. -/
theorem weight_reverse (f : Morphism S₁ S₂) : f.reverse.weight = -f.weight :=
  rfl

/-- **Reversing a morphism twice** gives the class of the same diffeomorphisms and the same
integer. -/
theorem reverse_reverse_mk (φ : Morphism.MarkedDiffeo S₁ S₂) (s : ℤ) :
    (⟨Quot.mk _ φ, s⟩ : Morphism S₁ S₂).reverse.reverse = ⟨Quot.mk _ φ.reverse.reverse, s⟩ ∧
      ∀ x : S₁.surface.carrier, φ.reverse.reverse.1 x = φ.1 x :=
  ⟨Morphism.ext rfl (neg_neg s), fun _ => rfl⟩

/-- **The reversal is a bijection** from the morphisms `Σ₁ → Σ₂` onto the morphisms
`-Σ₁ → -Σ₂`: the diffeomorphisms of marked surfaces, and the isotopies, are the same for the
reversed marked surfaces. -/
theorem bijective_reverse : Function.Bijective (Morphism.reverse (S₁ := S₁) (S₂ := S₂)) := by
  let back : Morphism.MarkedDiffeo S₁.opposite S₂.opposite → Morphism.MarkedDiffeo S₁ S₂ :=
    fun f => ⟨f.1, Manifold.Orientation.preserves_neg_neg_iff.1 f.2.1, f.2.2⟩
  have hback : ∀ f g : Morphism.MarkedDiffeo S₁.opposite S₂.opposite,
      Morphism.Isotopic f g → Morphism.Isotopic (back f) (back g) := by
    rintro f g ⟨F, hF, rfl, rfl⟩
    exact ⟨fun t => back (F t), hF, rfl, rfl⟩
  let inv : Morphism S₁.opposite S₂.opposite → Morphism S₁ S₂ :=
    fun g => ⟨Quot.map back hback g.isotopyClass, -g.weight⟩
  have h₁ : ∀ f : Morphism S₁ S₂, inv f.reverse = f := by
    rintro ⟨c, s⟩
    induction c using Quot.ind with | mk φ => ?_
    exact Morphism.ext rfl (neg_neg s)
  have h₂ : ∀ g : Morphism S₁.opposite S₂.opposite, (inv g).reverse = g := by
    rintro ⟨c, s⟩
    induction c using Quot.ind with | mk φ => ?_
    exact Morphism.ext rfl (neg_neg s)
  exact ⟨Function.LeftInverse.injective h₁, Function.RightInverse.surjective h₂⟩

/-- **Failing example**: a morphism whose integer is not zero and its reversal have different
integers, so the pair of the same class and the same integer is not the reversal. -/
theorem reverse_ne_of_weight_ne_zero (φ : Morphism.MarkedDiffeo S₁ S₂) {s : ℤ} (hs : s ≠ 0) :
    (⟨Quot.mk _ φ, s⟩ : Morphism S₁ S₂).reverse ≠ ⟨Quot.mk _ φ.reverse, s⟩ := by
  intro h
  have h' : -s = s := congrArg Morphism.weight h
  omega

end MorphismValues

section Functor

variable {S₁ S₂ S₃ : MarkedSurface}

/-- The reversal of the identity morphism `(id, 0)` of `Σ` is the identity morphism of `-Σ`. -/
theorem reverse_id (S : MarkedSurface) : (Morphism.id S).reverse = Morphism.id S.opposite :=
  Morphism.ext rfl neg_zero

/-- The reversal of the inverse `(f⁻¹, -s)` of a morphism is the inverse of its reversal. -/
theorem reverse_inv (f : Morphism S₁ S₂) : f.inv.reverse = f.reverse.inv := by
  obtain ⟨c, s⟩ := f
  induction c using Quot.ind with | mk φ => ?_
  rfl

/-- **The reversal of a composite is the composite of the reversals**:
`-(g ∘ f) = (-g) ∘ (-f)`.  The classes compose as before, and the integer of the composite is
`s₂ + s₁ - σ`, where Wall's triple index `σ` of the three subgroups changes its sign when the
orientation, and with it the intersection form, is reversed: so the integers must change their
signs. -/
theorem reverse_comp (g : Morphism S₂ S₃) (f : Morphism S₁ S₂) :
    (g.comp f).reverse = g.reverse.comp f.reverse := by
  obtain ⟨c, s⟩ := f
  obtain ⟨d, t⟩ := g
  induction c using Quot.ind with | mk φ => ?_
  induction d using Quot.ind with | mk ψ => ?_
  refine Morphism.ext rfl (Eq.trans ?_
    (Morphism.weight_comp_onReverse ψ φ ψ.reverse φ.reverse rfl rfl t s (-t) (-s)).symm)
  change -(((⟨Quot.mk _ ψ, t⟩ : Morphism S₂ S₃).comp (⟨Quot.mk _ φ, s⟩ : Morphism S₁ S₂)).weight) =
    -t + -s + (t + s -
      ((⟨Quot.mk _ ψ, t⟩ : Morphism S₂ S₃).comp (⟨Quot.mk _ φ, s⟩ : Morphism S₁ S₂)).weight)
  ring

end Functor

section Torus

/-- **Example, the torus.**  On the torus marked at the origin, with the winding classes `a` and
`b`, the morphisms `(id, s₁)` from the torus with the subgroup `ℤ a` to the torus with `ℤ b`
and `(id, s₂)` from there to the torus with `ℤ (a + b)` compose to `(id, s₂ + s₁ - 1)`.  Their
reversals compose to the reversal of this composite, whose integer is `-s₂ - s₁ + 1`. -/
theorem comp_reverse_originTorusRefl (s₁ s₂ : ℤ) :
    (⟨Quot.mk _ (originTorusRefl _ _), s₂⟩ : Morphism originTorusTwo originTorusSum).reverse.comp
        (⟨Quot.mk _ (originTorusRefl _ _), s₁⟩ : Morphism originTorusOne originTorusTwo).reverse =
      (⟨Quot.mk _ (originTorusRefl _ _), s₂ + s₁ - 1⟩ :
        Morphism originTorusOne originTorusSum).reverse ∧
    ((⟨Quot.mk _ (originTorusRefl _ _), s₂⟩ :
        Morphism originTorusTwo originTorusSum).reverse.comp
      (⟨Quot.mk _ (originTorusRefl _ _), s₁⟩ :
        Morphism originTorusOne originTorusTwo).reverse).weight = -s₂ - s₁ + 1 := by
  have h := (reverse_comp _ _).symm.trans
    (congrArg Morphism.reverse (Morphism.comp_originTorusRefl s₁ s₂))
  refine ⟨h, (congrArg Morphism.weight h).trans ?_⟩
  change -(s₂ + s₁ - 1) = _
  ring

/-- **Why the integer changes its sign.**  Between the reversed tori the morphisms `(id, s₁)`
and `(id, s₂)` compose to `(id, s₂ + s₁ + 1)`, where between the tori themselves they compose
to `(id, s₂ + s₁ - 1)`: Wall's triple index is `-1` instead of `1`.  So the assignment
`(f, s) ↦ (f, s)` would not carry composites to composites. -/
theorem comp_originTorusRefl_reverse (s₁ s₂ : ℤ) :
    (⟨Quot.mk _ (originTorusRefl _ _).reverse, s₂⟩ :
        Morphism originTorusTwo.opposite originTorusSum.opposite).comp
      (⟨Quot.mk _ (originTorusRefl _ _).reverse, s₁⟩ :
        Morphism originTorusOne.opposite originTorusTwo.opposite) =
    ⟨Quot.mk _ (originTorusRefl _ _).reverse, s₂ + s₁ + 1⟩ := by
  have h := (comp_reverse_originTorusRefl (-s₁) (-s₂)).1
  have e₁ : (⟨Quot.mk _ (originTorusRefl _ _), -s₁⟩ :
      Morphism originTorusOne originTorusTwo).reverse =
      ⟨Quot.mk _ (originTorusRefl _ _).reverse, s₁⟩ := Morphism.ext rfl (neg_neg s₁)
  have e₂ : (⟨Quot.mk _ (originTorusRefl _ _), -s₂⟩ :
      Morphism originTorusTwo originTorusSum).reverse =
      ⟨Quot.mk _ (originTorusRefl _ _).reverse, s₂⟩ := Morphism.ext rfl (neg_neg s₂)
  rw [e₁, e₂] at h
  refine h.trans (Morphism.ext rfl ?_)
  change -(-s₂ + -s₁ - 1) = _
  ring

/-- **Example, the Dehn twist of the marked torus.**  The reversal of the morphism `(τ, s)` of
the torus marked at the origin, for the Dehn twist `τ : (x, y) ↦ (x + y, y)`, is the morphism
`(τ, -s)` of the reversed marked torus: the class of the same map with the integer `-s`.  The
reversed marked torus has the opposite orientation, for which the two circles have the
intersection number `-1` instead of `1`, the same marked point, the origin, and at this point
the same ray, the ray of `∂/∂x`. -/
theorem reverse_originTorusDehnTwist (s : ℤ)
    {β : LinearMap.BilinForm ℤ (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1)}
    (hβ : originTorusOne.opposite.surface.IsCupPairing (p := 1) (q := 1) ℤ β) :
    (⟨Quot.mk _ (originTorusDehnTwist _ _), s⟩ : Morphism originTorusOne originTorusOne).reverse =
        ⟨Quot.mk _ (originTorusDehnTwist _ _).reverse, -s⟩ ∧
      (∀ a b : ℝ, (originTorusDehnTwist isIntegralLagrangian_flatTorus_span_windingClassOne
          isIntegralLagrangian_flatTorus_span_windingClassOne).reverse.1 (proj (pt a b)) =
        proj (pt (a + b) b)) ∧
      β (windingClassOne ℤ) (windingClassTwo ℤ) = -1 ∧
      originTorusOne.opposite.points =
        ({(proj 0 : Manifold.FlatTorus 2)} : Finset (Manifold.FlatTorus 2)) ∧
      ∀ p : originTorusOne.opposite.points, originTorusOne.opposite.ray p =
        rayOfNeZero ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) single_zero_one_ne_zero := by
  have h1 : flatTorus.reverse.IsCupPairing (p := 1) (q := 1) ℤ (-periodForm ℤ) :=
    (ClosedOrientedManifold.isCupPairing_flatTorus_periodForm ℤ).reverse_neg
  obtain rfl : β = -periodForm ℤ :=
    (ClosedOrientedManifold.existsUnique_isCupPairing (p := 1) (q := 1) flatTorus.reverse ℤ).unique
      hβ h1
  refine ⟨rfl, fun a b => dehnTwist_proj a b, ?_, rfl, fun _ => rfl⟩
  rw [LinearMap.neg_apply, LinearMap.neg_apply, periodForm_windingClassOne_windingClassTwo]

end Torus

end BordismB.MarkedSurfaceReverseSanity
