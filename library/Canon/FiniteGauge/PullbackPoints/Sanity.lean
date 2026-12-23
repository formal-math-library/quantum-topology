/-
Tests for the choice of points induced on a pull-back of a principal bundle.
-/
import Canon.FiniteGauge.CharClass
import Canon.FiniteGauge.PrincipalBundle.Sanity
import Canon.FiniteGauge.PullbackFunctor
import Canon.FiniteGauge.PullbackPoints
import Canon.Lemmas.FiniteGauge.CharClassNaturality

/-!
# Tests for `FiniteGauge.PrincipalBundleB.pullbackPoints`

* Over `y` the induced choice is the point `(y, S (f y))`, which lies over `f y` in the bundle,
  and it is the only choice of points of the pull-back with these second coordinates.
* Two choices of points induce the same choice exactly when they agree over the image of the
  map, so along a surjective map the induced choice determines the choice; along a map that is
  not surjective it need not.
* The transports of the pull-back relative to the induced choice are the transports of the
  bundle along the images of the paths; if two choices differ over `f y` by a group element,
  the induced choices differ over `y` by the same element; the pull-back of a morphism of
  bundles carries the induced points to the points induced by the images.
* A choice of points of the pull-back is induced exactly when its second coordinate is constant
  along the fibres of the map.
* Examples on trivial bundles `X × Γ`, whose choices of points are the functions from `X` to
  `Γ`: the induced choice is the composite function; the two choices of the bundle of the group
  of order two over a point induce two of the four choices over two points.
* The connected double cover of the circle, pulled back along the doubling map: the induced
  choice determines the choice, and the diagonal choice of the pull-back is not induced.
-/

namespace FiniteGauge

universe u v

open CategoryTheory

namespace PrincipalBundleB

variable {Γ : Type v} [Group Γ] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

section General

variable (P : PrincipalBundleB Γ X) (f : C(Y, X))

/-- **The induced choice.** Over `y` the induced choice of points of the pull-back is the point
`(y, S (f y))`. -/
theorem pullbackPoints_apply (S : ∀ x, P.proj ⁻¹' {x}) (y : Y) :
    (P.pullbackPoints f S y).1.1 = (y, (S (f y)).1) :=
  rfl

/-- The point that the induced choice takes over `y` lies, in the bundle `P`, over `f y`. -/
theorem proj_pullbackPoints (S : ∀ x, P.proj ⁻¹' {x}) (y : Y) :
    P.proj (P.pullbackPoints f S y).1.1.2 = f y :=
  (S (f y)).2

/-- The induced choice is the only choice of points of the pull-back which takes, over every
`y`, a point with the second coordinate `S (f y)`. -/
theorem eq_pullbackPoints (S : ∀ x, P.proj ⁻¹' {x}) (S' : ∀ y, (P.pullback f).proj ⁻¹' {y})
    (h : ∀ y, (S' y).1.1.2 = (S (f y)).1) : S' = P.pullbackPoints f S := by
  funext y
  refine Subtype.ext (Subtype.ext (Prod.ext ?_ (h y)))
  exact (S' y).2

/-- The induced choice depends on the choice: two choices of points induce the same choice on
the pull-back exactly when they agree over the image of the map. -/
theorem pullbackPoints_eq_iff (S S' : ∀ x, P.proj ⁻¹' {x}) :
    P.pullbackPoints f S = P.pullbackPoints f S' ↔ ∀ y, S (f y) = S' (f y) := by
  constructor
  · intro h y
    have h1 := congrArg (fun R : ∀ y, (P.pullback f).proj ⁻¹' {y} => (R y).1.1.2) h
    exact Subtype.ext h1
  · intro h
    funext y
    refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
    exact congrArg Subtype.val (h y)

/-- Along a surjective map different choices of points induce different choices: the induced
choice determines the choice. -/
theorem pullbackPoints_injective (hf : Function.Surjective f) :
    Function.Injective (P.pullbackPoints f) := by
  intro S S' h
  funext x
  obtain ⟨y, rfl⟩ := hf x
  exact (pullbackPoints_eq_iff P f S S').1 h y

/-- **The induced choices.** A choice of points of the pull-back is induced by a choice of
points of the bundle exactly when its second coordinate is the same over any two points with
the same image: the induced choices are those that are constant along the fibres of the map. -/
theorem exists_pullbackPoints_eq_iff (S' : ∀ y, (P.pullback f).proj ⁻¹' {y}) :
    (∃ S, P.pullbackPoints f S = S') ↔
      ∀ y y', f y = f y' → (S' y).1.1.2 = (S' y').1.1.2 := by
  constructor
  · rintro ⟨S, rfl⟩ y y' h
    exact congrArg (fun x => (S x).1) h
  · intro h
    have hproj : ∀ y, P.proj (S' y).1.1.2 = f y := fun y =>
      ((S' y).1.2.symm).trans (congrArg f (S' y).2)
    classical
    let S : ∀ x, P.proj ⁻¹' {x} := fun x =>
      if hx : ∃ y, f y = x then ⟨(S' hx.choose).1.1.2, (hproj _).trans hx.choose_spec⟩
      else ⟨(P.isQuotientCoveringMap.surjective x).choose,
        (P.isQuotientCoveringMap.surjective x).choose_spec⟩
    refine ⟨S, (eq_pullbackPoints P f S S' fun y => ?_).symm⟩
    have hy : ∃ y', f y' = f y := ⟨y, rfl⟩
    have hS : S (f y) = ⟨(S' hy.choose).1.1.2, (hproj _).trans hy.choose_spec⟩ := dif_pos hy
    rw [hS]
    exact (h _ _ hy.choose_spec).symm

/-- **Transports.** The transport of the pull-back along a path, relative to the induced
choice of points, is the transport of the bundle along the image of the path. -/
theorem transport_pullbackPoints (S : ∀ x, P.proj ⁻¹' {x}) {y y' : Y} (γ : Path y y') :
    (P.pullback f).transport (P.pullbackPoints f S) γ = P.transport S (γ.map f.continuous) :=
  transport_map P (P.pullback f) f
    (F := fun q : {q : Y × P.TotalSpace // f q.1 = P.proj q.2} => q.1.2)
    (continuous_snd.comp continuous_subtype_val) (fun _ _ => rfl) (fun e => e.2.symm) S
    (P.pullbackPoints f S) (fun _ => rfl) γ

/-- **The group.** If a second choice of points is the first one moved, over `f y`, by a group
element, then the induced choices differ over `y` by the same element. -/
theorem pullbackPoints_smul (S S' : ∀ x, P.proj ⁻¹' {x}) (y : Y) (g : Γᵐᵒᵖ)
    (h : (S' (f y) : P.TotalSpace) = g • (S (f y) : P.TotalSpace)) :
    (P.pullbackPoints f S' y : (P.pullback f).TotalSpace) =
      g • (P.pullbackPoints f S y : (P.pullback f).TotalSpace) :=
  Subtype.ext (Prod.ext rfl h)

/-- **Morphisms.** The pull-back of a morphism `φ` of bundles carries the point that the
induced choice takes over `y` to the point `(y, φ (S (f y)))`, the point induced by the image
of the choice under `φ`. -/
theorem pullback_toFun_pullbackPoints {P P' : PrincipalBundleB Γ X} (φ : P ⟶ P')
    (S : ∀ x, P.proj ⁻¹' {x}) (y : Y) :
    (((φ.pullback f).toFun (P.pullbackPoints f S y)).1 : Y × P'.TotalSpace) =
      (y, φ.toFun (S (f y))) :=
  rfl

end General

section Examples

/-- A choice of points of the trivial bundle `X × Γ`: the point `(x, g x)` over `x`, for a
function `g` from `X` to the group. -/
def trivialPoints (g : X → Γ) : ∀ x, (trivial Γ X).proj ⁻¹' {x} :=
  fun x => ⟨((x, g x) : X × Γ), rfl⟩

/-- Every choice of points of the trivial bundle is given by a function to the group. -/
theorem exists_eq_trivialPoints (S : ∀ x, (trivial Γ X).proj ⁻¹' {x}) :
    ∃ g : X → Γ, S = trivialPoints g := by
  refine ⟨fun x => ((S x).1 : X × Γ).2, funext fun x => Subtype.ext ?_⟩
  exact Prod.ext (S x).2 rfl

/-- **An example.** On the pull-back of the trivial bundle `X × Γ` along `f`, the choice of
points induced by the choice `x ↦ (x, g x)` takes the group element `g (f y)` over `y`. -/
theorem pullbackPoints_trivialPoints (f : C(Y, X)) (g : X → Γ) (y : Y) :
    (((trivial Γ X).pullbackPoints f (trivialPoints g) y).1.1.2 : X × Γ) = (f y, g (f y)) :=
  rfl

/-- **The bundle of the group of order two over a point, pulled back to two points.** The
bundle has two choices of points, the unit and the generator, and the choices that they induce
on the pull-back to the space of two points are different. -/
theorem pullbackPoints_trivialPoints_zmodTwo_ne (f : C(Bool, PUnit.{1})) :
    (trivial (Multiplicative (ZMod 2)) PUnit.{1}).pullbackPoints f (trivialPoints fun _ => 1) ≠
      (trivial (Multiplicative (ZMod 2)) PUnit.{1}).pullbackPoints f
        (trivialPoints fun _ => Multiplicative.ofAdd 1) := by
  intro h
  have h1 := (pullbackPoints_eq_iff _ f _ _).1 h true
  have h2 : ((PUnit.unit, (1 : Multiplicative (ZMod 2))) : PUnit.{1} × Multiplicative (ZMod 2)) =
      (PUnit.unit, Multiplicative.ofAdd 1) := congrArg Subtype.val h1
  exact absurd (congrArg Prod.snd h2) (by decide)

/-- **A pull-back to two points.** The trivial bundle with the group of order two over a point
has two choices of points.  Pulled back to the space of two points it has four, and exactly two
of them are induced. -/
theorem card_range_pullbackPoints_const_bool :
    Nat.card (Set.range ((trivial (Multiplicative (ZMod 2)) PUnit.{1}).pullbackPoints
        (ContinuousMap.const Bool PUnit.unit))) = 2 ∧
      Nat.card (∀ y, ((trivial (Multiplicative (ZMod 2)) PUnit.{1}).pullback
        (ContinuousMap.const Bool PUnit.unit)).proj ⁻¹' {y}) = 4 := by
  have hΓ : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_eq_fintype_card]
    rfl
  constructor
  · rw [Nat.card_range_of_injective (pullbackPoints_injective _ _
      fun x => ⟨true, Subsingleton.elim _ _⟩), Nat.card_pi,
      Fintype.prod_subsingleton _ PUnit.unit, card_fiber_eq_card, hΓ]
  · rw [Nat.card_pi, Fintype.prod_bool, card_fiber_eq_card, card_fiber_eq_card, hΓ]
    rfl

/-- Something that fails: along a map that is not surjective the induced choice does not
determine the choice.  Over the space of two points, the two choices of points of the trivial
bundle of the group of order two that agree over one point and differ over the other induce
the same choice on the pull-back to the first point. -/
theorem pullbackPoints_not_injective :
    ¬ Function.Injective ((trivial (Multiplicative (ZMod 2)) Bool).pullbackPoints
      (ContinuousMap.const PUnit.{1} true)) := by
  intro h
  have h1 := @h (trivialPoints fun _ => 1)
    (trivialPoints fun b => if b then 1 else Multiplicative.ofAdd 1)
    ((pullbackPoints_eq_iff _ _ _ _).2 fun _ => rfl)
  have h2 : ((false, (1 : Multiplicative (ZMod 2))) : Bool × Multiplicative (ZMod 2)) =
      (false, Multiplicative.ofAdd 1) :=
    congrArg (fun R : ∀ x, (trivial (Multiplicative (ZMod 2)) Bool).proj ⁻¹' {x} =>
      (R false).1) h1
  exact absurd (congrArg Prod.snd h2) (by decide)

/-- **The double cover of the circle along the doubling map.** The choice of points induced on
the pull-back of the connected double cover of the circle along the doubling map, its own
projection, determines the choice of points of the double cover. -/
theorem pullbackPoints_double_circleDoubleCover_injective :
    Function.Injective (circleDoubleCover.pullbackPoints
      ⟨fun x : AddCircle (1 : ℝ) => 2 • x, continuous_nsmul 2⟩) := by
  refine pullbackPoints_injective _ _ fun x => ?_
  induction x using QuotientAddGroup.induction_on with
  | H r =>
    refine ⟨((r / 2 : ℝ) : AddCircle (1 : ℝ)), ?_⟩
    change 2 • ((r / 2 : ℝ) : AddCircle (1 : ℝ)) = (r : AddCircle (1 : ℝ))
    rw [← AddCircle.coe_nsmul]
    congr 1
    rw [nsmul_eq_mul]
    push_cast
    ring

/-- Something that fails: a choice of points that is not induced.  The pull-back of the
connected double cover of the circle along the doubling map has the diagonal choice of points,
with the second coordinate `y` over `y`, which is a continuous section.  No choice of points of
the double cover induces it: an induced choice has the same second coordinate over `0` and over
`1/2`, two points with the same double. -/
theorem exists_pullbackPoints_double_circleDoubleCover_ne
    (S : ∀ x, circleDoubleCover.proj ⁻¹' {x}) :
    ∃ y : AddCircle (1 : ℝ), (circleDoubleCover.pullbackPoints
      ⟨fun x : AddCircle (1 : ℝ) => 2 • x, continuous_nsmul 2⟩ S y).1.1.2 ≠ y := by
  have h2 : (2 : ℕ) • ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 2 • (0 : AddCircle (1 : ℝ)) := by
    rw [smul_zero, ← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
    exact ⟨1, by norm_num⟩
  by_cases h0 : (S (2 • (0 : AddCircle (1 : ℝ)))).1 = (0 : AddCircle (1 : ℝ))
  · refine ⟨((1 / 2 : ℝ) : AddCircle (1 : ℝ)), fun h1 => circleHalf_ne_one ?_⟩
    have h3 : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 :=
      h1.symm.trans ((congrArg (fun x => (S x).1) h2).trans h0)
    exact congrArg Multiplicative.ofAdd (Subtype.ext h3)
  · exact ⟨0, h0⟩

end Examples

end PrincipalBundleB

end FiniteGauge
