/-
The lift of a knot to its smooth cyclic branched cover.
-/
import Canon.Lemmas.CassonGordon.ZeroSurgery.BranchSet
import Canon.Lemmas.CassonGordon.BranchedCover.CutOut
import Canon.Lemmas.Knot.TubeProduct
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The lift of a knot to a smooth cyclic branched cover

Over each point of the branch knot lies exactly one point of the cover, so the knot lifts to a
knot, which is smooth as it is the axis of the branching charts.  A tube of a knot, read on the
product of the circle and the plane, is an open embedding whose core is the knot.

## Main results

* `Knot.IsSmoothCyclicBranchedCover.exists_liftedKnot`: the lift.
* `Knot.Tube.circleTubeMap`: a tube on `S¹ × ℂ`.
-/

open scoped Manifold ContDiff Topology
open Metric Set Filter Topology

noncomputable section

namespace Knot

namespace Tube

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {L : Link (𝓡 3) M 1}

/-- The parametrisation of a tube of a knot on the product of the circle and the plane. -/
def circleTubeMap (T : Tube L) : C(Circle × ℂ, M) :=
  ⟨fun q => T.circleMap 0 ((AddCircle.homeomorphCircle').symm q.1, q.2),
    (T.continuous_circleMap 0).comp
      (((AddCircle.homeomorphCircle').symm.continuous.comp continuous_fst).prodMk continuous_snd)⟩

/-- The tube at an angle and a disc coordinate. -/
theorem circleTubeMap_exp (T : Tube L) (t : ℝ) (w : ℂ) :
    T.circleTubeMap (Circle.exp t, w) = T 0 (t, w) := by
  have h : (AddCircle.homeomorphCircle').symm (Circle.exp t) = (t : AddCircle (2 * Real.pi)) :=
    (AddCircle.homeomorphCircle').symm_apply_eq.2 (Real.Angle.toCircle_coe t).symm
  change T.circleMap 0 ((AddCircle.homeomorphCircle').symm (Circle.exp t), w) = _
  rw [h, circleMap_coe]

/-- The tube is an open embedding. -/
theorem isOpenEmbedding_circleTubeMap (T : Tube L) : IsOpenEmbedding T.circleTubeMap :=
  (T.isOpenEmbedding_circleMap 0).comp
    ((AddCircle.homeomorphCircle').symm.prodCongr (Homeomorph.refl ℂ)).isOpenEmbedding

/-- The tube meets the knot in its core. -/
theorem circleTubeMap_notMem_carrier_iff (T : Tube L) (q : Circle × ℂ) :
    T.circleTubeMap q ∈ L.carrierᶜ ↔ q.2 ≠ 0 := by
  obtain ⟨u, w⟩ := q
  rw [← Circle.exp_arg u, circleTubeMap_exp]
  constructor
  · rintro h rfl
    exact h (mem_iUnion.2 ⟨0, _, (T.core 0 _).symm⟩)
  · intro hw h
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 h
    exact hw (T.injective (((T.core i s).trans hs).symm)).2.1

/-- The knot lies in the tube. -/
theorem carrier_subset_range_circleTubeMap (T : Tube L) : L.carrier ⊆ range T.circleTubeMap := by
  intro x hx
  obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
  exact ⟨(Circle.exp s, 0), by rw [circleTubeMap_exp, T.core, Subsingleton.elim i 0]⟩

end Tube

namespace IsSmoothCyclicBranchedCover

variable {n : ℕ} {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- Every point of the sphere has a point of the cover over it. -/
theorem surjective (h : IsSmoothCyclicBranchedCover n K o p) : Function.Surjective p := by
  have := h.1.compactSpace
  have hcl : IsClosed (range p) := (isCompact_range h.1.continuous).isClosed
  have hsub : K.carrierᶜ ⊆ range p := fun z hz => by
    obtain ⟨q, hq⟩ := h.1.isConnected_preimage_compl.nonempty
    obtain ⟨γ⟩ : Joined (⟨p q, hq⟩ : ↥K.carrierᶜ) ⟨z, hz⟩ :=
      K.pathConnectedSpace_complement_sphere.joined _ _
    obtain ⟨Γ, hΓ, -⟩ := h.1.isCoveringMapOn.isCoveringMap_restrictPreimage.exists_path_lifts
      γ.toContinuousMap ⟨q, hq⟩ (by simp)
    exact ⟨(Γ 1).1, congrArg Subtype.val ((congrFun hΓ 1).trans γ.target)⟩
  intro y
  by_cases hy : y ∈ K.carrier
  · obtain ⟨C⟩ := CutOut.nonempty K
    obtain ⟨t, rfl⟩ := C.exists_eq_core hy
    refine hcl.closure_subset_iff.2 hsub (map_mem_closure (f := fun w : ℂ => C.T 0 (t, w))
      ((C.T.continuous 0).comp (by fun_prop)) (dense_compl_singleton (0 : ℂ) (0 : ℂ))
      fun w hw hmem => hw ((C.apply_mem_carrier_iff t w).1 hmem))
  · exact hsub hy

/-- **The lift of the branch knot**: a knot in the cover over the knot, which is all of the
preimage of the knot. -/
theorem exists_liftedKnot (h : IsSmoothCyclicBranchedCover n K o p) :
    ∃ L : Link (𝓡 3) M 1, (∀ s, p (L 0 s) = K 0 s) ∧ L.carrier = p ⁻¹' K.carrier := by
  have := h.1.t2Space
  choose ℓ hℓ using fun s => h.surjective (K 0 s)
  have hK : ∀ s, K 0 s ∈ K.carrier := fun s => K.carrier_fin_one ▸ mem_range_self s
  have hmem : ∀ s, ℓ s ∈ p ⁻¹' K.carrier := fun s => by rw [mem_preimage, hℓ s]; exact hK s
  have hinj := h.injOn_preimage_carrier
  have hsmooth : ∀ s₀, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ ℓ s₀ := by
    intro s₀
    obtain ⟨hn, e, e', hxe, he, he', hmaps, -, hform, hB⟩ := h.2.2.1 (ℓ s₀) (hmem s₀)
    have hs₀ : K 0 s₀ ∈ e'.source := hℓ s₀ ▸ hmaps hxe
    have hopen : IsOpen (K 0 ⁻¹' e'.source) := e'.open_source.preimage (K.contMDiff 0).continuous
    have hax : ∀ s, K 0 s ∈ e'.source →
        ((0 : ℂ), (e' (K 0 s)).2) ∈ e.target ∧ ℓ s = e.symm ((0 : ℂ), (e' (K 0 s)).2) := by
      intro s hs
      have ht : ((0 : ℂ), (e' (K 0 s)).2) ∈ e.target := by
        rw [he]
        have h2 : e' (K 0 s) ∈ branchingCylinder := he' ▸ e'.map_source' hs
        exact ⟨mem_ball_self one_pos, h2.2⟩
      refine ⟨ht, ?_⟩
      have hz : e.symm ((0 : ℂ), (e' (K 0 s)).2) ∈ e.source := e.map_target' ht
      have hp : p (e.symm ((0 : ℂ), (e' (K 0 s)).2)) = K 0 s := by
        refine e'.injOn (hmaps hz) hs ?_
        rw [hform _ hz, show e (e.symm ((0 : ℂ), (e' (K 0 s)).2)) = _ from e.right_inv' ht]
        exact Prod.ext ((zero_pow hn.ne').trans ((hB _ hs).1 (hK s)).symm) rfl
      exact (hinj (show p _ ∈ K.carrier by rw [hp]; exact hK s) (hmem s)
        (hp.trans (hℓ s).symm)).symm
    have hc : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ × ℝ) ∞
        (fun s => ((0 : ℂ), (e' (K 0 s)).2)) s₀ := by
      have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ (fun s => e' (K 0 s)) s₀ :=
        (e'.contMDiffOn_toFun.contMDiffAt (e'.open_source.mem_nhds hs₀)).comp s₀
          ((K.contMDiff 0) s₀)
      exact (((contDiff_const (c := (0 : ℂ))).prodMk contDiff_snd).contMDiff.contMDiffAt).comp
        s₀ h1
    refine ((e.contMDiffOn_invFun.contMDiffAt
      (e.open_target.mem_nhds (hax s₀ hs₀).1)).comp s₀ hc).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hs₀] with s hs
    exact (hax s hs).2
  have hne : ∀ s, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ℓ s ≠ 0 := fun s h0 => by
    apply K.mfderiv_ne_zero 0 s
    have h1 := mfderiv_comp s ((h.2.1 (ℓ s)).mdifferentiableAt (by simp))
      ((hsmooth s).mdifferentiableAt (by simp))
    rw [h0, ContinuousLinearMap.comp_zero, show p ∘ ℓ = K 0 from funext hℓ] at h1
    exact h1
  refine ⟨⟨fun _ => ℓ, fun _ => hsmooth, fun _ s => ?_, fun _ => hne, fun i j s t hst => ?_⟩,
    hℓ, ?_⟩
  · exact hinj (hmem _) (hmem _) ((hℓ _).trans ((K.periodic 0 s).trans (hℓ s).symm))
  · refine ⟨Subsingleton.elim i j, (K.injective (i := 0) (j := 0) ?_).2⟩
    rw [← hℓ s, ← hℓ t]
    exact congrArg p hst
  · ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
      exact hmem s
    · obtain ⟨s, hs⟩ : p x ∈ range (K 0) := K.carrier_fin_one ▸ hx
      exact mem_iUnion.2 ⟨0, s, hinj (hmem s) hx ((hℓ s).trans hs)⟩

end IsSmoothCyclicBranchedCover

end Knot
