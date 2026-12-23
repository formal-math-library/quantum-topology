/-
Sphere components of the surface cut along both systems of a pair.
-/
import Canon.Bridge.Proofs.CassonGordon.Balls
import Canon.Bridge.Proofs.Waldhausen.PairCut
import Canon.Bridge.Proofs.Waldhausen.ScarWalls
import Canon.Bridge.Proofs.Waldhausen.SphereComponents

/-!
# Sphere components of a doubly cut surface

A regular level sphere next to an open set in which spheres bound balls bounds one itself, for a
flow pushes it into that set.  A sphere component of the surface cut along both systems of a pair
that misses one of the systems is a sphere of the surface cut along the other, next to the side
that is cut; otherwise it carries caps of both systems.

## Main results

* `CassonGordon.boundsSmoothBallIn_of_push`
* `CassonGordon.boundsSmoothBallIn_or_exists_caps`
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise WaldhausenSphere
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N] {h f₀ : N → ℝ}

omit [CompactSpace N] in
/-- A regular level sphere next to a set in which spheres bound balls bounds a ball. -/
theorem boundsSmoothBallIn_of_push {f : N → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x, f x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) {K : Set N} (hK : IsLevelSphere K)
    (hK0 : K ⊆ {x | f x = 0}) {V O : Set N} (hV : IsOpen V) (hKV : K ⊆ V)
    (hVO : V ∩ {x | 0 < f x} ⊆ O) (hO : BallsIn O) : BoundsSmoothBallIn univ K := by
  obtain ⟨Φ, X, δ, Ω, hc, hKΩ, -, hδ⟩ := exists_isFlowCollar (E := EuclideanSpace ℝ (Fin 3))
    (W := univ) isOpen_univ hf.contMDiffOn hK.isCompact (subset_univ _)
    (fun x hx => hreg x (hK0 hx)) hK0
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ K, Φ t x ∈ V :=
    hK.isCompact.eventually_forall_of_forall_eventually fun x hx =>
      hc.continuous_flow.continuousAt.eventually_mem
        (hV.mem_nhds (by simpa [hc.zero] using hKV hx))
  obtain ⟨t, ⟨hVt, htδ⟩, ht⟩ :=
    (((hev.and (gt_mem_nhds hδ)).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
      self_mem_nhdsWithin).exists
  let Ψ : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N :=
    { toFun := Φ t
      invFun := Φ (-t)
      left_inv := fun x => by rw [← hc.add, neg_add_cancel, hc.zero]
      right_inv := fun x => by rw [← hc.add, add_neg_cancel, hc.zero]
      contMDiff_toFun := hc.contMDiff_time t
      contMDiff_invFun := hc.contMDiff_time (-t) }
  refine BoundsSmoothBallIn.of_image Ψ (fun y hy => absurd (mem_univ y) hy)
    (hO _ (hK.image Ψ) ?_)
  rintro _ ⟨x, hx, rfl⟩
  refine hVO ⟨hVt x hx, ?_⟩
  show 0 < f (Φ t x)
  rw [(hc.flow_mem (hKΩ hx) (hK0 hx) (by rwa [abs_of_pos ht])).2.1]
  exact ht

/-- A sphere component of both cuts bounds a ball or carries caps of both systems. -/
theorem boundsSmoothBallIn_or_exists_caps (hl : IsLayer f₀ h fun _ => 1) {P : SystemPair f₀ h}
    (C : PairCut P) (hA : BallsIn {x | f₀ x < 0 ∧ 0 < h x}) (hB : BallsIn {x | h x < 0}) {x₀ : N}
    (hx₀ : C.g x₀ = 0)
    (hsph : Nonempty (connectedComponentIn {x | C.g x = 0} x₀ ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    BoundsSmoothBallIn univ (connectedComponentIn {x | C.g x = 0} x₀) ∨
      (∃ i b, P.left.cap i b ⊆ connectedComponentIn {x | C.g x = 0} x₀) ∧
      ∃ i b, P.right.cap i b ⊆ connectedComponentIn {x | C.g x = 0} x₀ := by
  set T := {x | C.g x = 0}
  set K := connectedComponentIn T x₀
  have hKT : K ⊆ T := connectedComponentIn_subset T x₀
  obtain ⟨O, hO, hOK⟩ := exists_isOpen_component C.isCut_left'.contMDiff C.isCut_left'.regular hx₀
  have hlevel : IsLevelSphere K :=
    ⟨hsph, O, C.g, hO, C.isCut_left'.contMDiff.contMDiffOn,
      fun x _ hx => C.isCut_left'.regular x hx, hOK.symm⟩
  by_cases hR : Disjoint K P.right.slabs
  · refine Or.inl (boundsSmoothBallIn_of_push (O := {x | f₀ x < 0 ∧ 0 < h x})
      C.isCut_left.contMDiff C.isCut_left.regular hlevel
      (fun x hx => (C.eq_zero_iff x (disjoint_left.1 hR hx)).1 (hKT hx))
      (isOpen_lt hl.contMDiff₀.continuous continuous_const) (fun x hx => ?_)
      (fun x hx => ⟨hx.1, C.isCut_left.pos_of_pos hx.2⟩) hA)
    exact not_le.1 fun hle => (C.pos_of_nonneg hl hle).2.ne' (hKT hx)
  by_cases hL : Disjoint K P.left.slabs
  · refine Or.inl (boundsSmoothBallIn_of_push (O := {x | h x < 0}) C.isCut_right.contMDiff
      C.isCut_right.regular hlevel (fun x hx => ?_) isOpen_univ (subset_univ _)
      (fun x hx => neg_pos.1 (C.isCut_right.pos_of_pos hx.2)) hB)
    exact neg_eq_zero.1 ((C.isCut_left'.eq_zero_iff x
      (C.left'_slabs.symm ▸ disjoint_left.1 hL hx)).1 (hKT hx))
  refine Or.inr ⟨?_, ?_⟩
  · obtain ⟨x, hx, hxs⟩ := not_disjoint_iff.1 hL
    have hz : x ∈ P.left.zeros ∩ P.left.slabs := by
      rcases C.zeros_eq.subset (hKT hx) with (h' | h') | h'
      exacts [absurd (Or.inl hxs) h'.2, h', absurd h'.2 (disjoint_left.1 C.disjoint_slabs hxs)]
    obtain ⟨i, b, hib⟩ := mem_iUnion₂.1 (P.left.iUnion_cap.ge hz)
    refine ⟨i, b, ?_⟩
    rw [show K = connectedComponentIn T x from connectedComponentIn_eq hx]
    exact (P.left.isPreconnected_cap i b).subset_connectedComponentIn hib fun y hy =>
      C.zeros_eq.superset (Or.inl (Or.inr (P.left.iUnion_cap.le (mem_iUnion₂.2 ⟨i, b, hy⟩))))
  · obtain ⟨x, hx, hxs⟩ := not_disjoint_iff.1 hR
    have hz : x ∈ P.right.zeros ∩ P.right.slabs := by
      rcases C.zeros_eq.subset (hKT hx) with (h' | h') | h'
      exacts [absurd (Or.inr hxs) h'.2, absurd hxs (disjoint_left.1 C.disjoint_slabs h'.2), h']
    obtain ⟨i, b, hib⟩ := mem_iUnion₂.1 (P.right.iUnion_cap.ge hz)
    refine ⟨i, b, ?_⟩
    rw [show K = connectedComponentIn T x from connectedComponentIn_eq hx]
    exact (P.right.isPreconnected_cap i b).subset_connectedComponentIn hib fun y hy =>
      C.zeros_eq.superset (Or.inr (P.right.iUnion_cap.le (mem_iUnion₂.2 ⟨i, b, hy⟩)))

end CassonGordon
