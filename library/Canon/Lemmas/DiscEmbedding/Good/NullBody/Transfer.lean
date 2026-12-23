/-
From a section of the universal covering to null caps off a negligible body.
-/
import Canon.Lemmas.DiscEmbedding.Grope.Negligible
import Canon.Lemmas.DiscEmbedding.Grope.StoreyLoops.Induction
import Mathlib.Topology.Homotopy.Lifting

/-!
# Transfer of null loops along a simply connected covering

A loop in a set over which a covering with simply connected total space has a section is
null-homotopic downstairs.  When moreover the preimage of a set `Y` is simply connected, a loop
of `Y` which dies downstairs dies in `Y`, hence, off a negligible subset `C`, in `Y \ C`.  So the
double point loops of caps over a section die off the negligible body of their storey.

## Main results

* `DiscEmbedding.homotopic_refl_of_section`: loops over a section die.
* `DiscEmbedding.homotopic_refl_diff_of_preimage`: loops which die, die off a negligible set.
* `DiscEmbedding.PlumbedDiscs.hasNullDoubleLoops_univ_of_section`,
  `DiscEmbedding.PlumbedDiscs.HasNullDoubleLoops.diff_of_isNegligible`: the same for double
  point loops of caps.
-/

open Set Function Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace DiscEmbedding

variable {E M : Type*} [TopologicalSpace E] [TopologicalSpace M] {p : E → M}

/-- **Loops over a section die** when the total space is simply connected. -/
theorem homotopic_refl_of_section [SimplyConnectedSpace E] (hp : Continuous p) {U : Set M}
    {s : M → E} (hs : ContinuousOn s U) (hps : ∀ a ∈ U, p (s a) = a) {x : M} (γ : Path x x)
    (hγ : ∀ t, γ t ∈ U) : γ.Homotopic (Path.refl x) := by
  have hx : p (s x) = x := hps x (γ.source ▸ hγ 0)
  let L : Path (s x) (s x) := γ.map' (hs.mono (range_subset_iff.2 hγ))
  have h := ((SimplyConnectedSpace.paths_homotopic L (Path.refl (s x))).map ⟨p, hp⟩).pathCast
    hx.symm hx.symm
  convert h using 1
  · ext t
    exact (hps _ (hγ t)).symm
  · ext t
    exact hx.symm

/-- **Loops of a set with simply connected preimage** which die downstairs die in the set. -/
theorem homotopic_refl_of_preimage (hp : IsCoveringMap p) (hsurj : Surjective p) {Y : Set M}
    (hY : IsSimplyConnected (p ⁻¹' Y)) {x : ↥Y} (γ : Path x x)
    (h : (γ.map continuous_subtype_val).Homotopic (Path.refl (x : M))) :
    γ.Homotopic (Path.refl x) := by
  have := hY.simplyConnectedSpace
  obtain ⟨e, he⟩ := hsurj x
  set g : C(I, M) := (γ.map continuous_subtype_val).toContinuousMap
  have h₀ : g 0 = p e := by simp [g, he]
  have h₁ : hp.liftPath g e h₀ 1 = e := by
    rw [hp.liftPath_apply_one_eq_of_homotopicRel h e h₀ he.symm]
    exact DFunLike.congr_fun (hp.liftPath_const he.symm) 1
  have hlift : ∀ t, p (hp.liftPath g e h₀ t) = (γ t : M) := fun t =>
    congr_fun (hp.liftPath_lifts g e h₀) t
  let e' : ↥(p ⁻¹' Y) := ⟨e, show p e ∈ Y from he ▸ x.2⟩
  let L : Path e' e' :=
    { toFun := fun t => ⟨hp.liftPath g e h₀ t, show p _ ∈ Y from hlift t ▸ (γ t).2⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (hp.liftPath_zero g e h₀)
      target' := Subtype.ext h₁ }
  have hx : x = (⟨p, hp.continuous⟩ : C(E, M)).restrictPreimage Y e' := Subtype.ext he.symm
  have h' := ((SimplyConnectedSpace.paths_homotopic L (Path.refl e')).map
    ((⟨p, hp.continuous⟩ : C(E, M)).restrictPreimage Y)).pathCast hx hx
  convert h' using 1
  · ext t
    exact (hlift t).symm
  · ext t
    exact he.symm

/-- **Off a negligible set too**: a loop of `Y \ C` which dies downstairs dies in `Y \ C`. -/
theorem homotopic_refl_diff_of_preimage (hp : IsCoveringMap p) (hsurj : Surjective p)
    {Y C : Set M} (hY : IsSimplyConnected (p ⁻¹' Y)) (hC : IsNegligible Y C) {x : ↥(Y \ C)}
    (γ : Path x x) (h : (γ.map continuous_subtype_val).Homotopic (Path.refl (x : M))) :
    γ.Homotopic (Path.refl x) := by
  set ι : C(↥(Y \ C), ↥Y) := ContinuousMap.inclusion sdiff_subset
  have h1 : (γ.map ι.continuous).Homotopic ((Path.refl x).map ι.continuous) :=
    homotopic_refl_of_preimage hp hsurj hY (γ.map ι.continuous) h
  have h2 : FundamentalGroup.map ι x
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      FundamentalGroup.map ι x
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl x))) :=
    Quotient.sound (s := Path.Homotopic.setoid _ _) h1
  exact Quotient.exact (s := Path.Homotopic.setoid _ _) (hC.injective_map x h2)

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM} [ChartedSpace HM M]

namespace PlumbedDiscs

variable {ι : Type*} {D : PlumbedDiscs J M ι}

/-- **Discs over a section** have double point loops which die. -/
theorem hasNullDoubleLoops_univ_of_section [SimplyConnectedSpace E] (hp : Continuous p)
    {U : Set M} {s : M → E} (hs : ContinuousOn s U) (hps : ∀ a ∈ U, p (s a) = a)
    (hD : ∀ i, (fun y : ℂ => D.toFun i (y, 0)) '' ball 0 1 ⊆ U) :
    D.HasNullDoubleLoops univ := fun pq hpq _ x γ hγ => by
  have hseg : ∀ t : I, (γ t : M) ∈ U := fun t => by
    rw [hγ]
    obtain ⟨h1, h2⟩ := D.norm_pairs pq hpq
    have hr := D.radius_pos
    exact hD _ (mem_image_of_mem _ (convex_ball (0 : ℂ) 1 (mem_ball_zero_iff.2 (by linarith))
      (mem_ball_zero_iff.2 (by linarith)) (sub_nonneg.2 t.2.2) t.2.1 (by ring)))
  exact (homotopic_refl_of_section hp hs hps (γ.map continuous_subtype_val) hseg).map
    ⟨fun y => (⟨y, mem_univ y⟩ : ↥(univ : Set M)), by fun_prop⟩

/-- Double point loops which die, die off a negligible set in a set with simply connected
preimage. -/
theorem HasNullDoubleLoops.diff_of_isNegligible (h : D.HasNullDoubleLoops univ)
    (hp : IsCoveringMap p) (hsurj : Surjective p) {Y C : Set M}
    (hY : IsSimplyConnected (p ⁻¹' Y)) (hC : IsNegligible Y C) :
    D.HasNullDoubleLoops (Y \ C) := fun pq hpq hii _ γ hγ =>
  homotopic_refl_diff_of_preimage hp hsurj hY hC γ
    ((h pq hpq hii _ (γ.map (ContinuousMap.inclusion (subset_univ (Y \ C))).continuous) hγ).map
      ⟨Subtype.val, continuous_subtype_val⟩)

end PlumbedDiscs

end DiscEmbedding

end
