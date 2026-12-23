/-
Small tools for building diagrams of links.
-/
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.KnotRigid
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold3.PointedDiagramCongr

/-!
# Tools for diagrams of links

The pieces of a finite cover by disjoint preconnected relatively closed sets are the components;
discs of a handlebody take any parametrisation of their boundary; the restriction of an immersion
of the plane to the unit circle is an immersion; and a diagram is admissible, when all maps to
the circle have logarithms, as soon as every piece off the lower circles and every piece off the
upper circles are linked to those of one basepoint.

## Main results

* `FloerAnalysis.Link.existsUnique_mem_component`;
* `FloerAnalysis.Link.exists_disc_reparam`;
* `FloerAnalysis.Link.isSmoothEmbedding_comp_coe`;
* `FloerAnalysis.Link.isAdmissibleDiagram_of_linked`.
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace FloerAnalysis.Link

variable {X : Type*} [TopologicalSpace X]

/-- If a set is covered by finitely many disjoint preconnected relatively closed pieces, each with
one of the points, then every component holds exactly one of them. -/
theorem existsUnique_mem_component {ι : Type*} [Finite ι] {F : Set X} {U K : ι → Set X}
    {w : ι → X} (hF : F = ⋃ i, U i) (hK : ∀ i, IsClosed (K i)) (hUK : ∀ i, U i = F ∩ K i)
    (hd : Pairwise fun i j => Disjoint (U i) (U j)) (hc : ∀ i, IsPreconnected (U i))
    (hw : ∀ i, w i ∈ U i) :
    (∀ x ∈ F, ∃! i, w i ∈ connectedComponentIn F x) ∧
      ∀ i, ∀ x ∈ U i, connectedComponentIn F x = U i := by
  have hsub : ∀ i, U i ⊆ F := fun i => (hUK i).trans_subset inter_subset_left
  have hcomp : ∀ i, ∀ x ∈ U i, connectedComponentIn F x = U i := by
    intro i x hx
    refine subset_antisymm ?_ ((hc i).subset_connectedComponentIn hx (hsub i))
    intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hF ▸ connectedComponentIn_subset F x hy)
    rcases eq_or_ne j i with rfl | hne
    · exact hj
    obtain ⟨z, hz, hzi, hzr⟩ := isPreconnected_closed_iff.1
      isPreconnected_connectedComponentIn (K i) (⋃ l : {l // l ≠ i}, K l) (hK i)
      (isClosed_iUnion_of_finite fun l => hK l)
      (fun z hz => by
        obtain ⟨l, hl⟩ := mem_iUnion.1 (hF ▸ connectedComponentIn_subset F x hz)
        rw [hUK] at hl
        by_cases e : l = i
        exacts [Or.inl (e ▸ hl.2), Or.inr (mem_iUnion.2 ⟨⟨l, e⟩, hl.2⟩)])
      ⟨x, mem_connectedComponentIn (hsub i hx), (hUK i ▸ hx).2⟩
      ⟨y, hy, mem_iUnion.2 ⟨⟨j, hne⟩, (hUK j ▸ hj).2⟩⟩
    obtain ⟨l, hl⟩ := mem_iUnion.1 hzr
    have hzF := connectedComponentIn_subset F x hz
    exact absurd (hUK i ▸ ⟨hzF, hzi⟩ : z ∈ U i) fun h =>
      disjoint_left.1 (hd l.2) (hUK l ▸ ⟨hzF, hl⟩ : z ∈ U l) h
  refine ⟨fun x hx => ?_, hcomp⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hF ▸ hx)
  refine ⟨i, by simpa [hcomp i x hi] using hw i, fun j hj => ?_⟩
  rw [hcomp i x hi] at hj
  by_contra hne
  exact disjoint_left.1 (hd hne) (hw j) hj

/-- A disc whose boundary has the points of a circle gives one bounded by that circle. -/
theorem exists_disc_reparam [T2Space X] {H H' : Set X} {D : closedBall (0 : ℂ) 1 → X}
    (hDc : Continuous D) (hDi : Injective D) (hDH : range D ⊆ H)
    (hDH' : ∀ z : closedBall (0 : ℂ) 1, D z ∈ H' ↔ ‖(z : ℂ)‖ = 1) {γ : Circle → X}
    (hγ : IsEmbedding γ) (hr : range γ = D '' {z | ‖(z : ℂ)‖ = 1}) :
    ∃ F : closedBall (0 : ℂ) 1 → X, IsEmbedding F ∧ range F ⊆ H ∧
      (∀ z : closedBall (0 : ℂ) 1, F z ∈ H' ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = γ u := by
  let c : Circle → closedBall (0 : ℂ) 1 := fun u =>
    ⟨(u : ℂ), mem_closedBall_zero_iff.2 u.norm_coe.le⟩
  have hc : IsEmbedding c := (Continuous.isClosedEmbedding (by fun_prop)
    fun u v (e : c u = c v) => Circle.ext
      (congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ)) e)).isEmbedding
  have hD : IsEmbedding D := (hDc.isClosedEmbedding hDi).isEmbedding
  have hr' : range γ = range (D ∘ c) := by
    rw [hr, range_comp D c]
    congr 1
    ext z
    exact ⟨fun h => ⟨⟨z, mem_sphere_zero_iff_norm.2 h⟩, Subtype.ext rfl⟩,
      fun ⟨u, hu⟩ => hu ▸ u.norm_coe⟩
  obtain ⟨F, hF, hFr, hFn, hFb⟩ := Manifold3.exists_disc_of_range_eq (hD.comp hc) hγ hr' hD
    fun z u hz => congrArg D (Subtype.ext hz)
  refine ⟨F, hF, hFr.trans_subset hDH, fun z => ?_, hFb⟩
  obtain ⟨z', hz, hn⟩ := hFn z
  rw [hz, hDH', hn]

/-- An injective immersion of the plane is, on the unit circle, an embedded circle. -/
theorem isSmoothEmbedding_comp_coe {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {f : ℂ → M}
    (hf : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ f) (hd : ∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) f z))
    (hi : ∀ u v : Circle, f u = f v → u = v) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ fun u : Circle => f u := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun u : Circle => (u : ℂ) := contMDiff_coe_sphere
  refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
    ⟨hf.comp hc, fun u v h => hi u v h, fun u => ?_⟩
  rw [show (fun u : Circle => f u) = f ∘ fun u : Circle => (u : ℂ) from rfl,
    mfderiv_comp u (hf.mdifferentiable (by simp) _) (hc.mdifferentiable (by simp) u)]
  refine (hd _).comp ?_
  convert! injective_mvfderiv_subtypeVal_sphere u

open Bruschlinsky in
/-- If all maps to the circle have logarithms, a diagram is admissible once for every basepoint
there is a point in its piece off the lower circles and the piece of a fixed basepoint off the
upper circles, and one in the piece of the fixed basepoint off the lower circles and its piece off
the upper circles. -/
theorem isAdmissibleDiagram_of_linked [T2Space X] (hX : ∀ u : C(X, Circle), IsNull u) {g k : ℕ}
    {H₁ H₂ : Set X} {α β : Fin (g + k - 1) → Circle → X} {w : Fin k → X}
    (h : Manifold3.IsPointedHeegaardDiagram g k H₁ H₂ α β w) (i₀ : Fin k)
    (hlink : ∀ i, ∃ p q, p ∈ (H₁ ∩ H₂) \ (Manifold3.circleSet α ∪ Manifold3.circleSet β) ∧
      q ∈ (H₁ ∩ H₂) \ (Manifold3.circleSet α ∪ Manifold3.circleSet β) ∧
      p ∈ connectedComponentIn ((H₁ ∩ H₂) \ Manifold3.circleSet α) (w i) ∧
      p ∈ connectedComponentIn ((H₁ ∩ H₂) \ Manifold3.circleSet β) (w i₀) ∧
      q ∈ connectedComponentIn ((H₁ ∩ H₂) \ Manifold3.circleSet α) (w i₀) ∧
      q ∈ connectedComponentIn ((H₁ ∩ H₂) \ Manifold3.circleSet β) (w i)) :
    Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) α β (range w) := by
  intro φ hφ hpos y hy
  obtain ⟨r, a, c, hr, ha, hc, hac⟩ := Diag.exists_potentials hX h hφ
  have hwA : ∀ i, w i ∈ (H₁ ∩ H₂) \ Manifold3.circleSet α := fun i =>
    ⟨(h.basepoint_mem i).1, fun h' => (h.basepoint_mem i).2 (Or.inl h')⟩
  have hwB : ∀ i, w i ∈ (H₁ ∩ H₂) \ Manifold3.circleSet β := fun i =>
    ⟨(h.basepoint_mem i).1, fun h' => (h.basepoint_mem i).2 (Or.inr h')⟩
  have hA : ∀ {i p}, p ∈ connectedComponentIn ((H₁ ∩ H₂) \ Manifold3.circleSet α) (w i) →
      a p = a (w i) := fun {i p} hp => ha _ isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) _ hp _ (mem_connectedComponentIn (hwA i))
  have hB : ∀ {i p}, p ∈ connectedComponentIn ((H₁ ∩ H₂) \ Manifold3.circleSet β) (w i) →
      c p = c (w i) := fun {i p} hp => hc _ isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) _ hp _ (mem_connectedComponentIn (hwB i))
  have hw : ∀ i, c (w i) = a (w i) := fun i => by
    have h0 := hac _ (h.basepoint_mem i)
    rw [hφ.2.1 _ (mem_range_self i), Int.cast_zero, mul_zero] at h0
    linarith
  have hall : ∀ i, a (w i) = a (w i₀) := fun i => by
    obtain ⟨p, q, hp, hq, hpA, hpB, hqA, hqB⟩ := hlink i
    have ep := hac p hp
    have eq' := hac q hq
    rw [hA hpA, hB hpB, hw] at ep
    rw [hA hqA, hB hqB, hw] at eq'
    have hsum : r * ((φ p + φ q : ℤ) : ℝ) = r * ((0 : ℤ) : ℝ) := by
      push_cast
      linarith
    have h0 : φ p + φ q = 0 := Int.cast_inj.1 (mul_left_cancel₀ hr hsum)
    have hp0 : φ p = 0 := by
      have := hpos p hp
      have := hpos q hq
      omega
    rw [hp0, Int.cast_zero, mul_zero] at ep
    linarith
  have hyA : y ∈ (H₁ ∩ H₂) \ Manifold3.circleSet α := ⟨hy.1, fun h' => hy.2 (Or.inl h')⟩
  have hyB : y ∈ (H₁ ∩ H₂) \ Manifold3.circleSet β := ⟨hy.1, fun h' => hy.2 (Or.inr h')⟩
  obtain ⟨i, hi, -⟩ := h.lower_component y hyA
  obtain ⟨j, hj, -⟩ := h.upper_component y hyB
  have e1 : a y = a (w i) := hA (connectedComponentIn_eq hi ▸ mem_connectedComponentIn hyA)
  have e2 : c y = c (w j) := hB (connectedComponentIn_eq hj ▸ mem_connectedComponentIn hyB)
  have h0 := hac y hy
  rw [e1, e2, hw, hall i, hall j, sub_self] at h0
  exact_mod_cast (mul_eq_zero.1 h0).resolve_left hr

end FloerAnalysis.Link

end
