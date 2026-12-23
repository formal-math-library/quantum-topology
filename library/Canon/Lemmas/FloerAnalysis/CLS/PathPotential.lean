/-
Additive homotopy invariants of paths: primitives along closed curves and potentials on discs.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Additive invariants of paths

Let `Θ` assign to every path of a space an element of an abelian group, additively for the
composition of paths and invariantly under homotopy with fixed ends.  Along a closed curve it has
a primitive, which grows by the value of the curve in every turn, and on the domain of a chart
over a disc it is the difference of the values of a potential at the ends.

## Main results

* `FloerAnalysis.curvePath_eq_primitive`: the primitive along a closed curve.
* `FloerAnalysis.exists_potential`: the potential over a disc of a chart.
-/

open Set Filter Topology
open scoped Real

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] {G : Type*} [AddCommGroup G]

/-- `Θ` is an additive invariant of paths under homotopy with fixed ends. -/
structure IsPathInvariant (Θ : ∀ ⦃x y : S⦄, Path x y → G) : Prop where
  /-- The values of consecutive paths add up. -/
  trans : ∀ {x y z : S} (p : Path x y) (q : Path y z), Θ (p.trans q) = Θ p + Θ q
  /-- Homotopic paths have equal values. -/
  homotopic : ∀ {x y : S} {p q : Path x y}, p.Homotopic q → Θ p = Θ q

variable {Θ : ∀ ⦃x y : S⦄, Path x y → G}

omit [AddCommGroup G] in
/-- Two paths with the same points have the same value. -/
theorem IsPathInvariant.congr (Θ : ∀ ⦃x y : S⦄, Path x y → G) {x y x' y' : S} (p : Path x y)
    (q : Path x' y') (h : ∀ t, p t = q t) : Θ p = Θ q := by
  obtain rfl : x = x' := by rw [← p.source, h, q.source]
  obtain rfl : y = y' := by rw [← p.target, h, q.target]
  rw [show p = q from Path.ext (funext h)]

/-- The constant path has value zero. -/
theorem IsPathInvariant.refl (hΘ : IsPathInvariant Θ) (x : S) : Θ (Path.refl x) = 0 := by
  have h : Θ ((Path.refl x).trans (Path.refl x)) = Θ (Path.refl x) :=
    hΘ.homotopic ⟨(Path.Homotopy.reflTrans (Path.refl x))⟩
  rw [hΘ.trans] at h
  simpa using h

/-- The reversed path has the opposite value. -/
theorem IsPathInvariant.symm (hΘ : IsPathInvariant Θ) {x y : S} (p : Path x y) :
    Θ p.symm = -Θ p := by
  have h : Θ (p.trans p.symm) = Θ (Path.refl x) :=
    hΘ.homotopic ⟨(Path.Homotopy.reflTransSymm p).symm⟩
  rw [hΘ.trans, hΘ.refl] at h
  exact eq_neg_of_add_eq_zero_right h

variable {c : Circle → S} (hc : Continuous c)

/-- The primitive of `Θ` along the closed curve `c`: its value on the path from the angle `0`. -/
def primitive (Θ : ∀ ⦃x y : S⦄, Path x y → G) (θ : ℝ) : G := Θ (curvePath c hc 0 θ)

/-- Consecutive pieces of a closed curve add up. -/
theorem IsPathInvariant.curvePath_trans (hΘ : IsPathInvariant Θ) (s t r : ℝ) :
    Θ (curvePath c hc s t) + Θ (curvePath c hc t r) = Θ (curvePath c hc s r) := by
  have hmap : Continuous fun a : ℝ => c (Circle.exp a) := hc.comp Circle.exp.continuous
  have he : ∀ a b, curvePath c hc a b = (Path.segment a b).map hmap := fun a b => by
    refine Path.ext (funext fun u => ?_)
    simp [curvePath, Path.segment_apply, AffineMap.lineMap_apply_module]
  rw [← hΘ.trans, he, he, he, ← Path.map_trans]
  exact hΘ.homotopic ((SimplyConnectedSpace.paths_homotopic _ _).map ⟨_, hmap⟩)

/-- On a piece of a closed curve the invariant is the increase of the primitive. -/
theorem curvePath_eq_primitive (hΘ : IsPathInvariant Θ) (s t : ℝ) :
    Θ (curvePath c hc s t) = primitive hc Θ t - primitive hc Θ s := by
  rw [eq_sub_iff_add_eq', primitive, primitive, hΘ.curvePath_trans]

/-- The primitive grows by the value of the curve in every turn. -/
theorem primitive_add_two_pi (hΘ : IsPathInvariant Θ) (θ : ℝ) :
    primitive hc Θ (θ + 2 * π) = primitive hc Θ θ + Θ (curvePath c hc 0 (2 * π)) := by
  have h : Θ (curvePath c hc (0 + 2 * π) (θ + 2 * π)) = Θ (curvePath c hc 0 θ) :=
    IsPathInvariant.congr Θ _ _ fun u => by
      show c (Circle.exp ((1 - (u : ℝ)) * (0 + 2 * π) + u * (θ + 2 * π))) =
        c (Circle.exp ((1 - (u : ℝ)) * 0 + u * θ))
      rw [show (1 - (u : ℝ)) * (0 + 2 * π) + u * (θ + 2 * π) =
        ((1 - (u : ℝ)) * 0 + u * θ) + 2 * π by ring, Circle.exp_add, Circle.exp_two_pi, mul_one]
  rw [zero_add] at h
  simp only [primitive]
  rw [← hΘ.curvePath_trans hc 0 (2 * π) (θ + 2 * π), h, add_comm]

/-- Over a convex open set in the target of a chart the invariant is the difference of the values
of a potential at the ends of a path. -/
theorem exists_potential (hΘ : IsPathInvariant Θ) (φ : OpenPartialHomeomorph S ℂ) {B : Set ℂ}
    (hB : Convex ℝ B) (hBt : B ⊆ φ.target) :
    ∃ h : S → G, ∀ (x y : S) (p : Path x y), (∀ t, p t ∈ φ.source ∧ φ (p t) ∈ B) →
      Θ p = h y - h x := by
  classical
  rcases B.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun x y p hp => absurd (hp 0).2 (notMem_empty _)⟩
  have : ContractibleSpace B := hB.contractibleSpace hne
  obtain ⟨b, hb⟩ := hne
  have hψ : Continuous fun z : B => φ.symm z :=
    φ.continuousOn_symm.comp_continuous continuous_subtype_val fun z => hBt z.2
  refine ⟨fun x => if hx : φ x ∈ B then
    Θ ((PathConnectedSpace.somePath (⟨b, hb⟩ : B) ⟨φ x, hx⟩).map hψ) else 0, fun x y p hp => ?_⟩
  have hx : φ x ∈ B := p.source ▸ (hp 0).2
  have hy : φ y ∈ B := p.target ▸ (hp 1).2
  simp only [dif_pos hx, dif_pos hy]
  let p' : Path (⟨φ x, hx⟩ : B) ⟨φ y, hy⟩ :=
    { toFun := fun t => ⟨φ (p t), (hp t).2⟩
      continuous_toFun :=
        Continuous.subtype_mk (φ.continuousOn.comp_continuous p.continuous fun t => (hp t).1) _
      source' := Subtype.ext (congrArg φ p.source)
      target' := Subtype.ext (congrArg φ p.target) }
  set qx := PathConnectedSpace.somePath (⟨b, hb⟩ : B) ⟨φ x, hx⟩
  set qy := PathConnectedSpace.somePath (⟨b, hb⟩ : B) ⟨φ y, hy⟩
  have hp' : Θ (p'.map hψ) = Θ p :=
    IsPathInvariant.congr Θ _ _ fun t => φ.left_inv (hp t).1
  have h := hΘ.homotopic ((SimplyConnectedSpace.paths_homotopic (qx.trans p') qy).map ⟨_, hψ⟩)
  simp only [Path.map_trans, hΘ.trans, hp'] at h
  rw [eq_sub_iff_add_eq', ← hp']
  simpa [hp'] using h

end FloerAnalysis
