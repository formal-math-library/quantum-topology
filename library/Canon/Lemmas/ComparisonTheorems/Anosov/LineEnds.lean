/-
The ends of the geodesic lines of a hyperbolic group.
-/
import Canon.Lemmas.ComparisonTheorems.Anosov.BoundaryTopology

/-!
# The ends of the geodesic lines of a hyperbolic group

A hyperbolic group acts by homeomorphisms on its boundary and on the space of the pairs of distinct
points of the boundary.  These are the pairs of ends of the geodesic lines of the group.

## Main definitions

* `ComparisonTheorems.Anosov.lineEnds hgen γ`: the two ends of the line `γ`.

## Main results

* `ComparisonTheorems.Anosov.isEndMap_lineEnds`: lines with the same ends are close, and near a given pair
  of points the lines pass near the unit.
-/

open ComparisonTheorems.FlowSpace Filter FockGoncharov SimpleGraph Topology

namespace ComparisonTheorems.Anosov

variable {G : Type*} [Group G] {S : Set G}

/-- The word length of a finite generating set is a length function with finite balls. -/
theorem isProperLength_wordLength (hS : S.Finite) (hgen : Subgroup.closure S = ⊤) :
    IsProperLength (wordLength S) := by
  have hd (g : G) : wordLength S g = (mulCayley S).dist 1 g := by
    simpa using wordLength_inv_mul hgen 1 g
  refine ⟨by rw [hd, SimpleGraph.dist_self], fun g => ?_, fun g h => ?_, fun n => ?_⟩
  · rw [hd g, SimpleGraph.dist_comm, ← wordLength_inv_mul hgen, mul_one]
  · have h1 := (connected_mulCayley hgen).dist_triangle (u := 1) (v := g) (w := g * h)
    rwa [← hd, ← hd, ← wordLength_inv_mul hgen, inv_mul_cancel_left] at h1
  · simpa only [hd] using finite_setOf_dist_mulCayley_le hgen hS 1 n

/-! ### The action on the boundary -/

/-- A family of rays is continuous when each of their points is. -/
theorem GeodesicRay.continuous_iff {X : Type*} [TopologicalSpace X] [TopologicalSpace G]
    [DiscreteTopology G] {f : X → GeodesicRay S} :
    Continuous f ↔ ∀ i, Continuous fun x => (f x).1 i := by
  obtain rfl := DiscreteTopology.eq_bot (α := G)
  exact continuous_induced_rng.trans (@continuous_pi_iff _ _ _ _ (fun _ => ⊥) _)

instance : ContinuousConstSMul G (GeodesicRay S) where
  continuous_const_smul g := by
    let _ : TopologicalSpace G := ⊥
    have : DiscreteTopology G := ⟨rfl⟩
    exact GeodesicRay.continuous_iff.2 fun i => (continuous_of_discreteTopology (f := (g * ·))).comp
      (GeodesicRay.continuous_iff.1 continuous_id i)

instance : ContinuousConstSMul G (GroupBoundary S) where
  continuous_const_smul g :=
    continuous_quot_lift _ (continuous_quot_mk.comp (continuous_const_smul g))

/-- The group acts on the pairs of distinct points. -/
instance : MulAction G {p : GroupBoundary S × GroupBoundary S // p.1 ≠ p.2} where
  smul g p := ⟨g • p.1, fun h => p.2 (smul_left_cancel g h)⟩
  one_smul p := Subtype.ext (one_smul G p.1)
  mul_smul g h p := Subtype.ext (mul_smul g h p.1)

instance : ContinuousConstSMul G {p : GroupBoundary S × GroupBoundary S // p.1 ≠ p.2} where
  continuous_const_smul g := ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _

/-! ### Lines -/

/-- The half of a line from the parameter `0` on. -/
def lineRay (γ : Line (wordLength S)) : GeodesicRay S :=
  ⟨fun i => γ i, fun i j h => by rw [γ.dist_eq]; omega⟩

/-- The other half of a line, which runs backwards. -/
def lineBackRay (γ : Line (wordLength S)) : GeodesicRay S :=
  ⟨fun i => γ (-i), fun i j h => by rw [γ.dist_eq]; omega⟩

/-- The **ends of a line**: where it comes from and where it runs to. -/
def lineEnds (hgen : Subgroup.closure S = ⊤) (γ : Line (wordLength S)) :
    {p : GroupBoundary S × GroupBoundary S // p.1 ≠ p.2} :=
  ⟨((lineBackRay γ).endpoint, (lineRay γ).endpoint), fun h => by
    obtain ⟨D, hD⟩ := (endpoint_eq_endpoint hgen _ _).1 h
    have h1 : (mulCayley S).dist (γ (-(D + 1 : ℕ))) (γ (D + 1 : ℕ)) ≤ D := hD (D + 1)
    rw [← wordLength_inv_mul hgen, γ.dist_eq] at h1
    omega⟩

/-- The map that sends each line of a hyperbolic group to its ends is continuous and equivariant,
its values are all pairs of distinct points, two lines with the same ends are uniformly close, and
near a given pair of points the lines pass near the unit. -/
theorem isEndMap_lineEnds [TopologicalSpace G] [DiscreteTopology G] (hG : Group.IsWordHyperbolic G)
    (hS : S.Finite) (hgen : Subgroup.closure S = ⊤) : IsEndMap (lineEnds hgen) := by
  have hd (a b : G) : wordLength S (a⁻¹ * b) = (mulCayley S).dist a b := wordLength_inv_mul hgen a b
  have hnear (p : {p : GroupBoundary S × GroupBoundary S // p.1 ≠ p.2}) :
      ∃ n, ∀ᶠ q in 𝓝 p, ∃ γ : Line (wordLength S), lineEnds hgen γ = q ∧
        wordLength S (γ 0) ≤ n := by
    obtain ⟨n, hn⟩ := exists_line_near_of_ne hG hS hgen p.2 1
    refine ⟨n, (continuous_subtype_val.tendsto p).eventually hn |>.mono fun q => ?_⟩
    rintro ⟨γ, h, r, s, hr, hs, hrq, hsq⟩
    obtain rfl : r = lineBackRay γ := Subtype.ext (funext hr)
    obtain rfl : s = lineRay γ := Subtype.ext (funext hs)
    exact ⟨γ, Subtype.ext (Prod.ext hrq hsq), by simpa using h⟩
  refine ⟨fun p => ?_, ?_, fun g γ => rfl, fun γ n => ?_, ?_, hnear⟩
  · obtain ⟨n, hn⟩ := hnear p
    exact hn.self_of_nhds.imp fun γ h => h.1
  · exact ((continuous_quot_mk.comp (GeodesicRay.continuous_iff.2 fun i =>
      Line.continuous_eval _)).prodMk (continuous_quot_mk.comp
        (GeodesicRay.continuous_iff.2 fun i => Line.continuous_eval _))).subtype_mk _
  · refine Subtype.ext (Prod.ext ((endpoint_eq_endpoint hgen _ _).2 ⟨n.natAbs, fun i => ?_⟩)
      ((endpoint_eq_endpoint hgen _ _).2 ⟨n.natAbs, fun i => ?_⟩)) <;> rw [← hd]
    · exact (γ.dist_eq (-i + n) (-i)).trans_le (by omega)
    · exact (γ.dist_eq (i + n) i).trans_le (by omega)
  · obtain ⟨C, hC⟩ := exists_wordLength_shift_le hG hS hgen
    refine ⟨C, fun γ δ h => hC γ δ ?_ ?_⟩
    · exact (endpoint_eq_endpoint hgen (lineRay γ) (lineRay δ)).1 congr(($h).1.2)
    · exact (endpoint_eq_endpoint hgen (lineBackRay γ) (lineBackRay δ)).1 congr(($h).1.1)

end ComparisonTheorems.Anosov
