/-
The pieces of the surface of a pointed Heegaard diagram, and the arcs of a knot in its handlebodies.
-/
import Canon.Manifold3.KnotDiagram

/-!
# Pieces and arcs of pointed Heegaard diagrams

The surface of a pointed Heegaard diagram with `k` basepoints falls into exactly `k` pieces along
the lower circles, and into exactly `k` pieces along the upper circles.  In a diagram of a knot each
of the arcs of the knot in a handlebody joins one basepoint of each kind, and the two lie in one
piece of the surface cut along the circles of that handlebody.  This is how Sarkar and Wang, *An
algorithm for computing some Heegaard Floer homologies*, Section 2.1, describe the diagrams that
come from a Morse function, with the minima and maxima for the pieces and the flow lines for the
arcs.

## Main results

* `Checks.Heegaard.bijective_lower_component`, `Checks.Heegaard.bijective_upper_component`: the
  basepoints number the pieces.
* `Checks.Heegaard.exists_basepoints_of_lower_disc`,
  `Checks.Heegaard.exists_basepoints_of_upper_disc`: the ends of the arcs.
-/

open Set Topology Manifold3
open scoped Manifold

namespace Checks.Heegaard

/-- Points which meet every component of a set once number its components. -/
theorem bijective_mk_of_existsUnique {M ι : Type*} [TopologicalSpace M] {F : Set M} {w : ι → M}
    (hw : ∀ i, w i ∈ F) (h : ∀ x ∈ F, ∃! i, w i ∈ connectedComponentIn F x) :
    Function.Bijective fun i => ConnectedComponents.mk (⟨w i, hw i⟩ : F) := by
  have hmem : ∀ (x : F) i, w i ∈ connectedComponentIn F x ↔
      ConnectedComponents.mk (⟨w i, hw i⟩ : F) = ConnectedComponents.mk x := fun x i => by
    rw [connectedComponentIn_eq_image x.2, ConnectedComponents.coe_eq_coe']
    exact ⟨fun ⟨y, hy, e⟩ => (show y = ⟨w i, hw i⟩ from Subtype.ext e) ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  refine ⟨fun i j hij => (h _ (hw j)).unique ((hmem ⟨_, hw j⟩ i).2 hij)
    (mem_connectedComponentIn (hw j)), fun q => ?_⟩
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
  obtain ⟨i, hi, -⟩ := h x x.2
  exact ⟨i, (hmem x i).1 hi⟩

section Pointed

variable {M : Type*} [TopologicalSpace M] [T2Space M] {g k : ℕ} {H₁ H₂ : Set M}
  {α β : Fin (g + k - 1) → Circle → M} {w : Fin k → M}

/-- **The surface without the lower circles has `k` components**, numbered by the basepoints. -/
theorem bijective_lower_component (h : IsPointedHeegaardDiagram g k H₁ H₂ α β w) :
    Function.Bijective fun i => ConnectedComponents.mk
      (⟨w i, (h.basepoint_mem i).1, fun hi => (h.basepoint_mem i).2 (Or.inl hi)⟩ :
        ↥((H₁ ∩ H₂) \ circleSet α)) :=
  bijective_mk_of_existsUnique _ h.lower_component

/-- **The surface without the upper circles has `k` components**, numbered by the basepoints. -/
theorem bijective_upper_component (h : IsPointedHeegaardDiagram g k H₁ H₂ α β w) :
    Function.Bijective fun i => ConnectedComponents.mk
      (⟨w i, (h.basepoint_mem i).1, fun hi => (h.basepoint_mem i).2 (Or.inr hi)⟩ :
        ↥((H₁ ∩ H₂) \ circleSet β)) :=
  bijective_mk_of_existsUnique _ h.upper_component

end Pointed

/-- An arc of the surface `S` off the circles `C`, which meets the points `w`, `z` in its ends only,
joins a point of `w` to a point of `z`, when every component of `S \ C` holds one of each. -/
theorem exists_ends {M : Type*} [TopologicalSpace M] {k : ℕ} {w z : Fin k → M} {S C : Set M}
    (hw : ∀ x ∈ S \ C, ∃! i, w i ∈ connectedComponentIn (S \ C) x)
    (hz : ∀ x ∈ S \ C, ∃! i, z i ∈ connectedComponentIn (S \ C) x)
    {D : Metric.closedBall (0 : ℂ) 1 → M} (hD : IsEmbedding D)
    (hS : ∀ x : Metric.closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ = 1 → 0 ≤ (x : ℂ).im → D x ∈ S \ C)
    (hends : ∀ x : Metric.closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ = 1 → (x : ℂ).im = 0 →
      D x ∈ range w ∪ range z) :
    ∃ i j, w i ∈ range D ∧ z j ∈ range D ∧ z j ∈ connectedComponentIn (S \ C) (w i) := by
  let p : Metric.closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
  let q : Metric.closedBall (0 : ℂ) 1 := ⟨-1, by simp⟩
  have hpq : D p ≠ D q := fun h => by
    have := congrArg (fun x : Metric.closedBall (0 : ℂ) 1 => (x : ℂ)) (hD.injective h)
    norm_num [p, q] at this
  -- the arc of the surface
  have harc : IsPreconnected (D '' {x | ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im}) := by
    let f : ℝ → Metric.closedBall (0 : ℂ) 1 := fun θ => ⟨Circle.exp θ, by simp⟩
    have hf : Continuous f := by fun_prop
    have himg : {x : Metric.closedBall (0 : ℂ) 1 | ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im} =
        f '' Icc 0 Real.pi := by
      refine Subset.antisymm (fun x hx => ?_) ?_
      · refine ⟨(x : ℂ).arg, ⟨Complex.arg_nonneg_iff.2 hx.2, Complex.arg_le_pi _⟩, Subtype.ext ?_⟩
        have h := Complex.norm_mul_exp_arg_mul_I (x : ℂ)
        rwa [hx.1, Complex.ofReal_one, one_mul] at h
      · rintro _ ⟨θ, hθ, rfl⟩
        refine ⟨by simp [f], ?_⟩
        simpa [f, Circle.coe_exp, Complex.exp_ofReal_mul_I_im] using
          Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    rw [himg]
    exact (isPreconnected_Icc.image f hf.continuousOn).image D hD.continuous.continuousOn
  have hsub : D '' {x | ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im} ⊆ S \ C := by
    rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩
    exact hS x h1 h2
  have hp : D p ∈ D '' {x | ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im} := ⟨p, by simp [p], rfl⟩
  have hq : D q ∈ D '' {x | ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im} := ⟨q, by simp [q], rfl⟩
  have hcomp : ∀ {a b}, a ∈ D '' {x | ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im} →
      b ∈ D '' {x | ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im} → b ∈ connectedComponentIn (S \ C) a :=
    fun ha hb => harc.subset_connectedComponentIn ha hsub hb
  rcases hends p (by simp [p]) (by simp [p]) with ⟨i, hi⟩ | ⟨i, hi⟩ <;>
    rcases hends q (by simp [q]) (by simp [q]) with ⟨j, hj⟩ | ⟨j, hj⟩
  · refine absurd ?_ hpq
    rw [← hi, ← hj, (hw _ (hsub hp)).unique (y₁ := i) (y₂ := j)
      (by rw [hi]; exact hcomp hp hp) (by rw [hj]; exact hcomp hp hq)]
  · exact ⟨i, j, ⟨p, hi.symm⟩, ⟨q, hj.symm⟩, hi ▸ hj ▸ hcomp hp hq⟩
  · exact ⟨j, i, ⟨q, hj.symm⟩, ⟨p, hi.symm⟩, hi ▸ hj ▸ hcomp hq hp⟩
  · refine absurd ?_ hpq
    rw [← hi, ← hj, (hz _ (hsub hp)).unique (y₁ := i) (y₂ := j)
      (by rw [hi]; exact hcomp hp hp) (by rw [hj]; exact hcomp hp hq)]

section Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {g k : ℕ} {H₁ H₂ : Set M} {α β : Fin (g + k - 1) → Circle → M} {w z : Fin k → M}
  {K : Knot.Link I M 1}

/-- **The arcs of the knot in the lower handlebody** join a basepoint of each kind, and these two
lie in one piece of the surface cut along the lower circles. -/
theorem exists_basepoints_of_lower_disc (h : IsKnotDiagram g k H₁ H₂ α β w z K)
    {D : Metric.closedBall (0 : ℂ) 1 → M} (hD : IsEmbedding D) (hDs : range D ⊆ H₁ \ circleSet α)
    (hS : ∀ x : Metric.closedBall (0 : ℂ) 1, D x ∈ H₂ ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im)
    (hK : ∀ x : Metric.closedBall (0 : ℂ) 1, D x ∈ K.carrier ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) :
    ∃ i j, w i ∈ range D ∧ z j ∈ range D ∧
      z j ∈ connectedComponentIn ((H₁ ∩ H₂) \ circleSet α) (w i) :=
  exists_ends h.isPointed.1.lower_component h.isPointed.2.lower_component hD
    (fun x h1 h2 => ⟨⟨(hDs (mem_range_self x)).1, (hS x).2 ⟨h1, h2⟩⟩, (hDs (mem_range_self x)).2⟩)
    fun x h1 h2 => h.carrier_inter ▸
      ⟨(hK x).2 ⟨h1, h2.le⟩, (hDs (mem_range_self x)).1, (hS x).2 ⟨h1, h2.ge⟩⟩

/-- **The arcs of the knot in the upper handlebody** join a basepoint of each kind, and these two
lie in one piece of the surface cut along the upper circles. -/
theorem exists_basepoints_of_upper_disc (h : IsKnotDiagram g k H₁ H₂ α β w z K)
    {D : Metric.closedBall (0 : ℂ) 1 → M} (hD : IsEmbedding D) (hDs : range D ⊆ H₂ \ circleSet β)
    (hS : ∀ x : Metric.closedBall (0 : ℂ) 1, D x ∈ H₁ ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im)
    (hK : ∀ x : Metric.closedBall (0 : ℂ) 1, D x ∈ K.carrier ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) :
    ∃ i j, w i ∈ range D ∧ z j ∈ range D ∧
      z j ∈ connectedComponentIn ((H₁ ∩ H₂) \ circleSet β) (w i) :=
  exists_ends h.isPointed.1.upper_component h.isPointed.2.upper_component hD
    (fun x h1 h2 => ⟨⟨(hS x).2 ⟨h1, h2⟩, (hDs (mem_range_self x)).1⟩, (hDs (mem_range_self x)).2⟩)
    fun x h1 h2 => h.carrier_inter ▸
      ⟨(hK x).2 ⟨h1, h2.le⟩, (hS x).2 ⟨h1, h2.ge⟩, (hDs (mem_range_self x)).1⟩

end Knot

end Checks.Heegaard
