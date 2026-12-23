/-
The lifts of the solid cylinder of a handle to a simply connected covering.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.BeltTube
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Walls in the covering of a handle

In a simply connected covering of a bordism of a handle of index one every lift of the solid
cylinder has a height: a real function on the covering which is the coordinate along the cylinder
on this lift and an integer off it.  So the middle disc of the lift is a wall, the set where the
height is one half, and it separates: the height is strictly between zero and one on the lift
alone.

## Main results

* `BordismPresentation.Handle.IsHandlePieces.exists_wall`: the height of a lift.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Topology Metric CategoryTheory BordismB

noncomputable section

namespace BordismPresentation.Handle.IsHandlePieces

variable {L M : ClosedOrientedManifold 2} {W : BordismB L M}
  {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier} {e : L.carrier × I → W.carrier}
  {h : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W.carrier}
  (H : IsHandlePieces W d e h) {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] {p : E → W.carrier} (hp : IsCoveringMap p)
include H hp

/-- **The height of a lift of the cylinder.** -/
theorem exists_wall {y₀ : E} {q₀ : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hy₀ : p y₀ = h q₀) :
    ∃ (κ : C(I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, E)) (φ : C(E, ℝ)), κ q₀ = y₀ ∧
      (∀ q, p (κ q) = h q) ∧ (∀ q, φ (κ q) = q.1) ∧ ∀ y, φ y ∈ Ioo 0 1 → y ∈ range κ := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have : LocallyPathConnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (convex_closedBall _ _).locallyPathConnectedSpace
  obtain ⟨κ, ⟨hκ₀, hκp⟩, -⟩ := hp.existsUnique_continuousMap_lifts ⟨h, H.continuous⟩ q₀ y₀ hy₀
  have hκ : ∀ q, p (κ q) = h q := congrFun hκp
  have hκi : Injective κ := fun q q' e' => H.injective <| by rw [← hκ, ← hκ, e']
  have : T2Space E := ⟨fun a b hab => by
    by_cases hp' : p a = p b
    · exact hp.isSeparatedMap a b hp' hab
    · exact separated_by_continuous hp.continuous hp'⟩
  have hemb : IsClosedEmbedding κ := κ.continuous.isClosedEmbedding hκi
  -- off the inside of the cylinder the lift lies over the cylinder on the incoming surface
  have hopen : ∀ q, q.1 ≠ 0 → q.1 ≠ 1 → κ q ∉ closure (range κ)ᶜ := fun q h0 h1 hcl => by
    have hU : IsOpen (range e)ᶜ := (isCompact_range H.cylinder.continuous).isClosed.isOpen_compl
    have hq : h q ∈ (range e)ᶜ := fun hm => (H.meet q hm).elim h0 h1
    obtain ⟨g, hgy, hg⟩ := hp.isLocalHomeomorph (κ q)
    -- near the point the covering is injective
    have hN : g.source ∩ p ⁻¹' (range e)ᶜ ∈ 𝓝 (κ q) :=
      Filter.inter_mem (g.open_source.mem_nhds hgy)
        (hp.continuous.continuousAt (hU.mem_nhds (by rw [hκ]; exact hq)))
    let C : Set (I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := (κ ⁻¹' g.source)ᶜ
    have hC : IsClosed (h '' C) := ((g.open_source.preimage κ.continuous).isClosed_compl.isCompact
      |>.image H.continuous).isClosed
    have hqC : p (κ q) ∉ h '' C := fun ⟨q', hq', e'⟩ => by
      rw [hκ] at e'
      exact hq' (H.injective e' ▸ hgy)
    have hN' : g.source ∩ p ⁻¹' (range e)ᶜ ∩ p ⁻¹' (h '' C)ᶜ ∈ 𝓝 (κ q) :=
      Filter.inter_mem hN (hp.continuous.continuousAt (hC.isOpen_compl.mem_nhds hqC))
    obtain ⟨y, ⟨⟨hys, hye⟩, hyC⟩, hy⟩ := mem_closure_iff_nhds.1 hcl _ hN'
    obtain ⟨q', hq'⟩ : p y ∈ range h :=
      ((H.cover.symm ▸ mem_univ (p y) : p y ∈ range e ∪ range h)).resolve_left hye
    have hs : κ q' ∈ g.source := not_not.1 fun hs => hyC ⟨q', hs, hq'⟩
    refine hy ⟨q', g.injOn hs hys ?_⟩
    rw [← hg]
    exact (hκ q').trans hq'
  -- the function to the circle
  classical
  let f : E → Circle := fun y =>
    if hy : y ∈ range κ then Circle.exp (2 * Real.pi * (hy.choose.1 : ℝ)) else 1
  have hfκ : ∀ q, f (κ q) = Circle.exp (2 * Real.pi * (q.1 : ℝ)) := fun q => by
    have hy : κ q ∈ range κ := mem_range_self q
    show dite _ _ _ = _
    rw [dif_pos hy, hκi hy.choose_spec]
  have hclosure : ∀ y ∈ closure (range κ)ᶜ, f y = 1 := fun y hy => by
    by_cases hm : y ∈ range κ
    · obtain ⟨q, rfl⟩ := hm
      rw [hfκ]
      rcases eq_or_ne q.1 0 with h0 | h0
      · simp [h0]
      rcases eq_or_ne q.1 1 with h1 | h1
      · simp [h1]
      exact absurd hy (hopen q h0 h1)
    · exact dif_neg hm
  have hf : Continuous f := by
    rw [← continuousOn_univ,
      show (univ : Set E) = range κ ∪ closure (range κ)ᶜ from
        (eq_univ_of_forall fun y => (em (y ∈ range κ)).imp_right fun hy => subset_closure hy).symm]
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_const.congr hclosure)
      hemb.isClosed_range isClosed_closure
    rw [← image_univ, hemb.isInducing.continuousOn_image_iff, continuousOn_univ,
      show f ∘ κ = fun q => Circle.exp (2 * Real.pi * (q.1 : ℝ)) from funext hfκ]
    fun_prop
  -- its lift to the line
  obtain ⟨ψ, ⟨hψ₀, hψp⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ⟨f, hf⟩
    (κ q₀) (2 * Real.pi * (q₀.1 : ℝ)) (hfκ q₀).symm
  have hψ : ∀ y, Circle.exp (ψ y) = f y := congrFun hψp
  have hψκ : (fun q => ψ (κ q)) = fun q => 2 * Real.pi * (q.1 : ℝ) :=
    Circle.isCoveringMap_exp.eq_of_comp_eq (ψ.continuous.comp κ.continuous) (by fun_prop)
      (funext fun q => (hψ _).trans (hfκ q)) q₀ hψ₀
  refine ⟨κ, ⟨fun y => ψ y / (2 * Real.pi), ψ.continuous.div_const _⟩, hκ₀, hκ, fun q => ?_,
    fun y hy => ?_⟩
  · show ψ (κ q) / _ = _
    rw [congrFun hψκ q]
    field_simp
  · by_contra hm
    have h1 : Circle.exp (ψ y) = 1 := (hψ y).trans (hclosure y (subset_closure hm))
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h1
    have hy' : ψ y / (2 * Real.pi) ∈ Ioo 0 1 := hy
    rw [hn, mul_div_assoc, div_self (by positivity), mul_one] at hy'
    have h2 : (0 : ℤ) < n ∧ n < 1 := ⟨Int.cast_lt (R := ℝ).1 (by simpa using hy'.1),
      Int.cast_lt (R := ℝ).1 (by simpa using hy'.2)⟩
    omega

end BordismPresentation.Handle.IsHandlePieces
