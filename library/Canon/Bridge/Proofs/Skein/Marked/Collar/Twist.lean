/-
The twist of a collar about its middle circle.
-/
import Canon.Bridge.Proofs.Skein.Marked.Collar.Strip
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Turning the circle at depth one

A smooth family of diffeomorphisms of the punctured surface turns the circle at depth one of a
collar and fixes a neighbourhood of the boundary.

## Main results

* `Skein.MarkedBridge.exists_collarTwist`
-/

noncomputable section

open Set Filter Canon
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {S : Canon.MarkedSurface} {π : ℝ × ℝ → S.carrier}

/-- A bump at depth one supported between the depths `1/2` and `3/2`. -/
def depthBump : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The shear of the strip that turns the line at depth one by `s`. -/
def stripShear (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + s * depthBump p.2, p.2)

/-- The turn of a collar by `s`: the shear of the strip on the collar, the identity elsewhere. -/
def collarTurn (π : ℝ × ℝ → S.carrier) (s : ℝ) (x : S.carrier) : S.carrier :=
  open Classical in if h : x ∈ π '' stripDomain then π (stripShear s h.choose) else x

namespace IsBoundaryStrip

/-- The turn of a collar in coordinates. -/
lemma collarTurn_apply (h : IsBoundaryStrip S π) (s : ℝ) {p : ℝ × ℝ} (hp : p ∈ stripDomain) :
    collarTurn π s (π p) = π (stripShear s p) := by
  have hm : π p ∈ π '' stripDomain := mem_image_of_mem π hp
  rw [collarTurn, dif_pos hm]
  obtain ⟨hq, he⟩ := hm.choose_spec
  generalize hm.choose = q at hq he ⊢
  obtain ⟨e, n, hn⟩ := (h.eq_iff q hq p hp).1 he
  refine (h.eq_iff (stripShear s q) ⟨trivial, hq.2⟩ (stripShear s p) ⟨trivial, hp.2⟩).2 ⟨e, n, ?_⟩
  simp only [stripShear, e, hn]
  ring

/-- Off the depths `1/2` to `3/2` the turn is the identity. -/
lemma collarTurn_of_notMem (h : IsBoundaryStrip S π) (s : ℝ) {x : S.carrier}
    (hx : x ∉ π '' (univ ×ˢ Icc (1 / 2 : ℝ) (3 / 2))) : collarTurn π s x = x := by
  by_cases hc : x ∈ π '' stripDomain
  · obtain ⟨p, hp, rfl⟩ := hc
    rw [h.collarTurn_apply s hp]
    have h0 : depthBump p.2 = 0 := depthBump.zero_of_le_dist <| by
      by_contra hlt
      have hd : |p.2 - 1| < 1 / 2 := by simpa [depthBump, Real.dist_eq] using hlt
      obtain ⟨h1, h2⟩ := abs_lt.1 hd
      exact hx ⟨p, ⟨trivial, by linarith, by linarith⟩, rfl⟩
    exact congrArg π (Prod.ext (by simp [stripShear, h0]) rfl)
  · rw [collarTurn, dif_neg hc]

/-- The depths `1/2` to `3/2` of a collar form a compact set off the boundary. -/
lemma isCompact_middle (h : IsBoundaryStrip S π) :
    IsCompact (π '' (univ ×ˢ Icc (1 / 2 : ℝ) (3 / 2))) :=
  h.isCompact_image_prod isCompact_Icc fun _ hr =>
    ⟨le_trans (by norm_num) hr.1, hr.2.trans_lt (by norm_num)⟩

/-- The turn fixes the boundary. -/
lemma collarTurn_boundary (h : IsBoundaryStrip S π) (s : ℝ) {x : S.carrier}
    (hx : x ∈ S.boundary) : collarTurn π s x = x :=
  h.collarTurn_of_notMem s fun ⟨p, hp, e⟩ => by
    have := (h.mem_boundary_iff p ⟨trivial, le_trans (by norm_num) hp.2.1,
      hp.2.2.trans_lt (by norm_num)⟩).1 (e ▸ hx)
    linarith [hp.2.1]

/-- Opposite turns are inverse to each other. -/
lemma collarTurn_neg (h : IsBoundaryStrip S π) (s : ℝ) (x : S.carrier) :
    collarTurn π (-s) (collarTurn π s x) = x := by
  by_cases hc : x ∈ π '' stripDomain
  · obtain ⟨p, hp, rfl⟩ := hc
    rw [h.collarTurn_apply s hp,
      h.collarTurn_apply (-s) (p := stripShear s p) ⟨trivial, hp.2⟩]
    exact congrArg π (Prod.ext (by simp [stripShear]) rfl)
  · have e : ∀ t : ℝ, collarTurn π t x = x := fun t => by rw [collarTurn, dif_neg hc]
    rw [e, e]

/-- The turn is smooth in the point and the amount. -/
lemma contMDiff_collarTurn (h : IsBoundaryStrip S π) :
    ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
      fun q : ℝ × S.carrier => collarTurn π q.1 q.2 := by
  rintro ⟨s, x⟩
  by_cases hx : x ∈ π '' (univ ×ˢ Icc (1 / 2 : ℝ) (3 / 2))
  · obtain ⟨p, hp, rfl⟩ := hx
    have hp' : p.2 ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
    have hl := h.isLocalDiffeomorphAt p hp'
    set ι := hl.localInverse
    have hι : ι (π p) = p := hl.localInverse_left_inv hl.localInverse_mem_target
    have hev : ∀ᶠ q : ℝ × S.carrier in 𝓝 (s, π p),
        collarTurn π q.1 q.2 = π (stripShear q.1 (ι q.2)) := by
      have h1 : ∀ᶠ y in 𝓝 (π p), π (ι y) = y :=
        hl.localInverse_eventuallyEq_right
      have h2 : ∀ᶠ y in 𝓝 (π p), ι y ∈ (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 2 :=
        hl.localInverse_contMDiffAt.continuousAt.eventually_mem
          ((isOpen_univ.prod isOpen_Ioo).mem_nhds (hι.symm ▸ ⟨trivial, hp'⟩))
      filter_upwards [continuous_snd.continuousAt.eventually (h1.and h2)] with q hq
      conv_lhs => rw [← hq.1]
      exact h.collarTurn_apply q.1 ⟨trivial, hq.2.2.1.le, hq.2.2.2⟩
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
    have hsh : ContDiff ℝ ∞ fun r : ℝ × (ℝ × ℝ) => stripShear r.1 r.2 :=
      ((contDiff_fst.comp contDiff_snd).add (contDiff_fst.mul
        (depthBump.contDiff.comp (contDiff_snd.comp contDiff_snd)))).prodMk
          (contDiff_snd.comp contDiff_snd)
    refine (h.isLocalDiffeomorphAt _ ?_).contMDiffAt.comp (s, π p)
      (hsh.contMDiff.contMDiffAt.comp (s, π p) (contMDiffAt_fst.prodMk_space
        (hl.localInverse_contMDiffAt.comp (s, π p) contMDiffAt_snd)))
    show (stripShear s (ι (π p))).2 ∈ Ioo (0 : ℝ) 2
    rw [hι]
    exact hp'
  · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually_mem
      (h.isCompact_middle.isClosed.isOpen_compl.mem_nhds hx)] with q hq
    exact h.collarTurn_of_notMem q.1 hq

end IsBoundaryStrip

/-- **The twist of a collar.** When all marked points are on the boundary, a smooth family of
diffeomorphisms of the punctured surface turns the circle at depth one, fixes a neighbourhood of
the boundary and starts at the identity. -/
theorem exists_collarTwist (hπ : IsBoundaryStrip S π) (hb : S.BoundaryMarked) :
    ∃ Φ : ℝ → S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured,
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun q : ℝ × S.punctured => Φ q.1 q.2) ∧
      (∀ x, Φ 0 x = x) ∧
      (∀ x : S.punctured, (x : S.carrier) ∈ S.boundary → ∀ᶠ z in 𝓝 x, ∀ s, Φ s z = z) ∧
      (∀ s (x : S.punctured),
        (Φ s x : S.carrier) ∈ innerCircle π ↔ (x : S.carrier) ∈ innerCircle π) ∧
      ∀ s θ (x : S.punctured), (x : S.carrier) = π (θ, 1) →
        (Φ s x : S.carrier) = π (θ + s, 1) := by
  have hmem : ∀ s (x : S.punctured), collarTurn π s (x : S.carrier) ∈ S.punctured := fun s x hm =>
    x.2 (by
      have e := hπ.collarTurn_neg s (x : S.carrier)
      rw [hπ.collarTurn_boundary (-s) (hb hm)] at e
      exact e ▸ hm)
  have hsm : ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
      fun q : ℝ × S.punctured => (⟨collarTurn π q.1 q.2, hmem q.1 q.2⟩ : S.punctured) := fun q =>
    (ContMDiffWithinAt.subtypeVal_comp_iff _ _ _ _).1
      ((hπ.contMDiff_collarTurn.comp
        (contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd))) q)
  have hline : ∀ s x, x ∈ innerCircle π → collarTurn π s x ∈ innerCircle π := by
    rintro s _ ⟨p, hp, rfl⟩
    rw [hπ.collarTurn_apply s
      (closedStrip_subset ⟨trivial, by rw [hp.2]; exact ⟨zero_le_one, le_rfl⟩⟩)]
    exact ⟨stripShear s p, ⟨trivial, hp.2⟩, rfl⟩
  let Φ : ℝ → S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured := fun s =>
    { toFun := fun x => ⟨collarTurn π s x, hmem s x⟩
      invFun := fun x => ⟨collarTurn π (-s) x, hmem (-s) x⟩
      left_inv := fun x => Subtype.ext (hπ.collarTurn_neg s x)
      right_inv := fun x => Subtype.ext (by simpa using hπ.collarTurn_neg (-s) (x : S.carrier))
      contMDiff_toFun := hsm.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hsm.comp (contMDiff_const.prodMk contMDiff_id) }
  refine ⟨Φ, hsm, fun x => Subtype.ext ?_, fun x hx => ?_, fun s x => ⟨fun h => ?_, hline s _⟩,
    fun s θ x e => ?_⟩
  · show collarTurn π 0 (x : S.carrier) = x
    have := hπ.collarTurn_neg 0 (x : S.carrier)
    by_cases hc : (x : S.carrier) ∈ π '' stripDomain
    · obtain ⟨p, hp, e⟩ := hc
      rw [← e, hπ.collarTurn_apply 0 hp]
      exact congrArg π (Prod.ext (by simp [stripShear]) rfl)
    · rw [collarTurn, dif_neg hc]
  · filter_upwards [continuous_subtype_val.continuousAt.eventually_mem
      (hπ.isCompact_middle.isClosed.isOpen_compl.mem_nhds fun ⟨p, hp, e⟩ => by
        have := (hπ.mem_boundary_iff p ⟨trivial, le_trans (by norm_num) hp.2.1,
          hp.2.2.trans_lt (by norm_num)⟩).1 (e ▸ hx)
        linarith [hp.2.1])] with z hz s
    exact Subtype.ext (hπ.collarTurn_of_notMem s hz)
  · have := hline (-s) _ h
    rwa [show collarTurn π (-s) (Φ s x : S.carrier) = x from hπ.collarTurn_neg s x] at this
  · show collarTurn π s (x : S.carrier) = _
    rw [e, hπ.collarTurn_apply s ⟨trivial, zero_le_one, one_lt_two⟩]
    refine congrArg π (Prod.ext ?_ rfl)
    have h1 : depthBump (1 : ℝ) = 1 :=
      depthBump.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num [depthBump]))
    simp [stripShear, h1]

end Skein.MarkedBridge
