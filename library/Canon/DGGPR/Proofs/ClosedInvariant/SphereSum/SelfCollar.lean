/-
The collar of a graph cut along a non-separating sphere.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SelfJoined
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SlabAvoidance
import Mathlib.Topology.Separation.Connected

/-!
# The glued collar of a graph cut

In the glued collar of a graph cut along a non-separating sphere the points of the graph are the
radial lines of the places.  So no coupon meets the collar: an open piece of a square does not
embed into finitely many lines.

## Main results

* `DGGPR.SphereSum.IsSelfGraphCut.apply_collar_mem_image_iff`
* `DGGPR.SphereSum.IsSelfGraphCut.disjoint_coupon_collar`
-/

noncomputable section

open Set Function Metric Filter Canon
open scoped Manifold ContDiff Topology

namespace DGGPR.SphereSum

universe u v

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A continuous real function on the plane is not injective. -/
private lemma not_injective_plane {f : ℝ × ℝ → ℝ} (hf : Continuous f) : ¬ Injective f := by
  intro hi
  have hc : IsPreconnected (f '' {0}ᶜ) :=
    ((isConnected_compl_singleton_of_one_lt_rank (by simp; norm_num) (0 : ℝ × ℝ)).image f
      hf.continuousOn).isPreconnected
  have hmem : ∀ t : ℝ, t ≠ 0 → f (t, 0) ∈ f '' {0}ᶜ := fun t ht =>
    mem_image_of_mem f fun h => ht (congrArg Prod.fst h)
  have hl : Injective fun t : ℝ => f (t, 0) := fun a b h => congrArg Prod.fst (hi h)
  have hcont : Continuous fun t : ℝ => f (t, 0) := hf.comp (by fun_prop)
  have h0 : f (0, 0) ∈ f '' {0}ᶜ := by
    rcases hcont.strictMono_of_inj hl with h | h
    · exact hc.Icc_subset (hmem (-1) (by norm_num)) (hmem 1 one_ne_zero)
        ⟨(h (show (-1 : ℝ) < 0 by norm_num)).le, (h (zero_lt_one (α := ℝ))).le⟩
    · exact hc.Icc_subset (hmem 1 one_ne_zero) (hmem (-1) (by norm_num))
        ⟨(h (zero_lt_one (α := ℝ))).le, (h (show (-1 : ℝ) < 0 by norm_num)).le⟩
  obtain ⟨p, hp, he⟩ := h0
  exact hp (hi he)

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {X Y : Canon.ClosedOrientedManifold 3} {φ₁ φ₂ : E3 → Y.carrier} {e : Y.carrier → X.carrier}
  {TX : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) X.carrier}
  {T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Y.carrier} {n : ℕ} {x : Fin n → ℝ}

/-- The first collar lies in the exterior. -/
theorem IsSelfJoined.notMem_of_mem_collarShell (h : IsSelfJoined X Y φ₁ φ₂ e) {v : E3}
    (hv : v ∈ collarShell) : φ₁ v ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1 := by
  rintro (⟨u, hu, he⟩ | ⟨u, hu, he⟩)
  · rw [h.injective.1 he] at hu
    linarith [mem_closedBall_zero_iff.1 hu, hv.1]
  · exact disjoint_left.1 h.disjoint ⟨v, mem_closedBall_zero_iff.2 hv.2.le, he.symm⟩
      (mem_image_of_mem _ (closedBall_subset_closedBall (by norm_num) hu))

/-- The first collar is embedded by the exterior. -/
theorem IsSelfJoined.injOn_comp_collarShell (h : IsSelfJoined X Y φ₁ φ₂ e) :
    InjOn (e ∘ φ₁) collarShell := fun a ha b hb he => by
  rcases h.eq_iff _ (h.notMem_of_mem_collarShell ha) _ (h.notMem_of_mem_collarShell hb) he with
    e' | ⟨u, hu, ⟨-, e'⟩ | ⟨-, e'⟩⟩
  · exact h.injective.1 e'
  all_goals
    refine (disjoint_left.1 h.disjoint ?_ ⟨_, mem_closedBall_zero_iff.2
      (sphereTurn_mem_collarShell hu).2.le, e'.symm⟩).elim
  · exact ⟨b, mem_closedBall_zero_iff.2 hb.2.le, rfl⟩
  · exact ⟨a, mem_closedBall_zero_iff.2 ha.2.le, rfl⟩

/-- The points of the graph in the glued collar are the radial lines of the places. -/
theorem IsSelfGraphCut.apply_collar_mem_image_iff (h : IsSelfGraphCut X Y φ₁ φ₂ e TX T x)
    {v : E3} (hv : v ∈ collarShell) :
    e (φ₁ v) ∈ TX.1.image ↔ ∃ (j : Fin n) (s : ℝ), 0 < s ∧ v = s • !₂[x j, -1, 0] :=
  (h.apply_mem_image_iff (h.cut.notMem_of_mem_collarShell hv)).trans (h.collar v hv)

/-- No coupon meets the glued collar. -/
theorem IsSelfGraphCut.disjoint_coupon_collar (h : IsSelfGraphCut X Y φ₁ φ₂ e TX T x)
    (q : Fin TX.1.numCoupons) :
    Disjoint (TX.1.coupon q '' Icc 0 1) (e '' (φ₁ '' collarShell)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨p, hp, rfl⟩ hpO
  rw [← image_comp] at hpO
  set Φ := e ∘ φ₁
  have hS : IsOpen (collarShell : Set E3) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  obtain ⟨hO, hη⟩ := isOpen_image_and_contMDiffAt_invFunOn (f := Φ) hS
    (fun v hv => (h.cut.isLocalDiffeomorph.1 v).comp
      (hg := h.cut.exterior.isLocalDiffeomorphAt _ (h.cut.notMem_of_mem_collarShell hv)))
    h.cut.injOn_comp_collarShell
  have hU : IsOpen (TX.1.coupon q ⁻¹' (Φ '' collarShell)) :=
    hO.preimage (TX.1.smooth_coupon q).continuous
  -- an open disc of the square goes into the collar
  have hcl : p ∈ closure (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
    rw [closure_prod_eq, closure_Ioo zero_ne_one, Icc_prod_Icc]
    exact hp
  obtain ⟨c, hcU, hcI⟩ := mem_closure_iff.1 hcl _ hU hpO
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hU.inter (isOpen_Ioo.prod isOpen_Ioo)) c
    ⟨hcU, hcI⟩
  set g := OpenPartialHomeomorph.univBall c r
  have hg : ∀ y, g y ∈ TX.1.coupon q ⁻¹' (Φ '' collarShell) ∧ g y ∈ Icc (0 : ℝ × ℝ) 1 := fun y => by
    have hyt : g y ∈ ball c r := by
      rw [← OpenPartialHomeomorph.univBall_target c hr]
      exact g.map_source (by simp [g])
    obtain ⟨h₀, ⟨h₁, h₁'⟩, h₂, h₂'⟩ := hball hyt
    exact ⟨h₀, ⟨h₁.le, h₂.le⟩, h₁'.le, h₂'.le⟩
  -- there it runs in the lines
  set w : ℝ × ℝ → E3 := fun y => invFunOn Φ collarShell (TX.1.coupon q (g y)) with hwdef
  have hwc : Continuous w := continuous_iff_continuousAt.2 fun y =>
    (hη _ (hg y).1).continuousAt.comp (f := fun y => TX.1.coupon q (g y))
      ((TX.1.smooth_coupon q).continuous.comp
        (OpenPartialHomeomorph.continuous_univBall c r)).continuousAt
  have hwΦ : ∀ y, Φ (w y) = TX.1.coupon q (g y) := fun y => invFunOn_eq (hg y).1
  have hwj : ∀ y, ∃ j, ∃ s : ℝ, 0 < s ∧ w y = s • !₂[x j, -1, 0] := fun y => by
    refine (h.apply_collar_mem_image_iff (invFunOn_mem (hg y).1)).1 ?_
    show Φ (w y) ∈ _
    rw [hwΦ]
    exact TX.1.coupon_mem_image q (hg y).2
  choose j s hs hw using hwj
  have h1 : ∀ y, w y 1 = -s y := fun y => by simp [hw]
  have hjc : Continuous fun y => x (j y) := by
    have : (fun y => x (j y)) = fun y => w y 0 / -(w y 1) := funext fun y => by
      simp [hw, (hs y).ne']
    rw [this]
    exact ((PiLp.continuous_apply 2 _ 0).comp hwc).div
      ((PiLp.continuous_apply 2 _ 1).comp hwc).neg fun y => by
        simp [h1, (hs y).ne']
  have hconst : ∀ y y', x (j y) = x (j y') := fun y y' => by
    by_contra hne
    exact (IsPreconnected.infinite_of_nontrivial (isPreconnected_range hjc)
      ⟨_, mem_range_self y, _, mem_range_self y', hne⟩)
      ((finite_range x).subset (range_subset_iff.2 fun y => mem_range_self (j y)))
  refine not_injective_plane (((PiLp.continuous_apply 2 _ 1).comp hwc)) fun y y' he => ?_
  have hse : s y = s y' := neg_injective ((h1 y).symm.trans (he.trans (h1 y')))
  have hwe : w y = w y' := by rw [hw, hw, hse, hconst y y']
  have hq : g y = g y' := congrArg Prod.snd (TX.1.injOn_coupon
    (x₁ := (q, g y)) (hg y).2 (x₂ := (q, g y')) (hg y').2
    ((hwΦ y).symm.trans ((congrArg Φ hwe).trans (hwΦ y'))))
  exact g.injOn (by simp [g]) (by simp [g]) hq

end DGGPR.SphereSum

end
