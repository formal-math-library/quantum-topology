/-
Potentials of local cocycles on star-shaped regions with filled punctures.
-/
import Canon.Lemmas.Covering.LocalCocycleTransport
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Group
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Potentials on star-shaped regions

A local cocycle has a potential on a star-shaped subset of the plane, since it is carried along
the segments from the centre. If the region has finitely many punctures and the cocycle has a
potential on a punctured disc about each, it extends over the punctures, so it still has a
potential off them: this is how a cocycle trivial about the curves of a cut system is trivial on
the cut surface without an arc between the two basepoints.

## Main results

* `FloerAnalysis.exists_follows_starConvex`: potentials on star-shaped sets.
* `FloerAnalysis.exists_potential_punctured`: potentials off filled punctures.
-/

open Set Filter Topology Metric
open scoped unitInterval

noncomputable section

namespace FloerAnalysis

open IsLocalCocycle

variable {X G : Type*} [TopologicalSpace X] [Group G] {φ : X → X → G}

/-- A local cocycle is carried along a map of a star-shaped set. -/
theorem exists_follows_starConvex (hφ : IsLocalCocycle φ) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {S : Set V} {c : V} (hS : StarConvex ℝ c S) {f : S → X}
    (hf : Continuous f) : ∃ ν : S → G, Follows φ f ν := by
  rcases isEmpty_or_nonempty S with h | ⟨⟨a⟩⟩
  · exact ⟨fun _ => 1, fun s => h.elim s⟩
  have hc : c ∈ S := hS.mem ⟨a, a.2⟩
  let seg : S × I → S := fun q => ⟨c + (q.2 : ℝ) • ((q.1 : V) - c),
    hS.add_smul_sub_mem q.1.2 q.2.2.1 q.2.2.2⟩
  have hseg : Continuous seg := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hl : ∀ p : S, ∃ ν : I → G, Follows φ (fun t => f (seg (p, t))) ν ∧ ν 0 = 1 := fun p =>
    hφ.exists_follows (by fun_prop) 1
  choose ν hν hν0 using hl
  have h0 : ∀ p : S, seg (p, 0) = ⟨c, hc⟩ := fun p => Subtype.ext (by simp [seg])
  have : LocallyConnectedSpace I := locallyConnectedSpace_iff_connected_subsets.2 fun t U hU => by
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨ball t ε, ball_mem_nhds t hε, ?_, hεU⟩
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image,
      show ball t ε = Subtype.val ⁻¹' ball (t : ℝ) ε from rfl, Subtype.image_preimage_coe]
    exact ((convex_Icc 0 1).inter (convex_ball _ _)).isPreconnected
  have hrow : Follows φ (fun p : S => f (seg (p, 0))) fun p => ν p 0 := fun p =>
    Eventually.of_forall fun p' => by simp [hν0, h0, hφ.self]
  have hall := hφ.follows_prod_of_row (F := fun q : S × I => f (seg q))
    (ν := fun q => ν q.1 q.2) (hf.comp hseg) hν (s₀ := 0) hrow
  refine ⟨fun p => ν p 1, ?_⟩
  have h1 : ∀ p : S, seg (p, 1) = p := fun p => Subtype.ext (by simp [seg])
  have := hall.comp (f := fun p : S => (p, (1 : I))) (by fun_prop)
  simpa [Function.comp_def, h1] using this

/-- **Filled punctures.** On an open star-shaped set of the plane with finitely many punctures,
each in a disc on whose punctured part the cocycle has a potential, the cocycle
has a potential off the punctures. -/
theorem exists_potential_punctured (hφ : IsLocalCocycle φ) {Ω : Set ℂ} {c : ℂ} (hΩo : IsOpen Ω)
    (hΩ : StarConvex ℝ c Ω) {P : Set ℂ} (hP : P.Finite) {g : ℂ → X}
    (hg : ContinuousOn g (Ω \ P)) {r : ℂ → ℝ} (hr : ∀ p ∈ P, 0 < r p)
    (hdisj : P.PairwiseDisjoint fun p => ball p (r p)) {κ : ℂ → ℂ → G}
    (hκ : ∀ p ∈ P, ∀ a ∈ ball p (r p), a ≠ p →
      ∀ᶠ b in 𝓝 a, κ p a = φ (g a) (g b) * κ p b) :
    ∃ u : ℂ → G, ∀ a ∈ Ω \ P, ∀ᶠ b in 𝓝 a, u a = φ (g a) (g b) * u b := by
  classical
  set O := Ω \ P
  have hOo : IsOpen O := hΩo.sdiff hP.isClosed
  let ψ : Ω → Ω → G := fun a b =>
    if h : ∃ p ∈ P, (a : ℂ) ∈ ball p (r p) ∧ (b : ℂ) ∈ ball p (r p) then
      κ h.choose a * (κ h.choose b)⁻¹
    else φ (g a) (g b)
  have hidx : ∀ {p q a}, p ∈ P → q ∈ P → a ∈ ball p (r p) → a ∈ ball q (r q) → p = q :=
    fun hp hq ha ha' => hdisj.elim hp hq (not_disjoint_iff.2 ⟨_, ha, ha'⟩)
  have hin : ∀ {p} (a b : Ω), p ∈ P → (a : ℂ) ∈ ball p (r p) → (b : ℂ) ∈ ball p (r p) →
      ψ a b = κ p a * (κ p b)⁻¹ := fun {p} a b hp ha hb => by
    have h : ∃ q ∈ P, (a : ℂ) ∈ ball q (r q) ∧ (b : ℂ) ∈ ball q (r q) := ⟨p, hp, ha, hb⟩
    simp only [ψ, dif_pos h, hidx h.choose_spec.1 hp h.choose_spec.2.1 ha]
  have hout : ∀ a b : Ω, (∀ p ∈ P, (a : ℂ) ∉ ball p (r p)) → ψ a b = φ (g a) (g b) :=
    fun a b ha => dif_neg fun h => ha _ h.choose_spec.1 h.choose_spec.2.1
  -- off the punctures the extended cocycle is the given one
  have hnear : ∀ a ∈ O, ∀ᶠ b in 𝓝 a, ∀ (ha : a ∈ Ω) (hb : b ∈ Ω),
      ψ ⟨a, ha⟩ ⟨b, hb⟩ = φ (g a) (g b) := by
    intro a ha
    by_cases h : ∃ p ∈ P, a ∈ ball p (r p)
    · obtain ⟨p, hp, hap⟩ := h
      filter_upwards [hκ p hp a hap fun e => ha.2 (e ▸ hp), isOpen_ball.mem_nhds hap]
        with b hb hbp ha' hb'
      rw [hin ⟨a, ha'⟩ ⟨b, hb'⟩ hp hap hbp, hb]
      group
    · push Not at h
      exact Eventually.of_forall fun b ha' hb' => hout ⟨a, ha'⟩ ⟨b, hb'⟩ h
  have hψ : IsLocalCocycle ψ := by
    refine ⟨fun a => ?_, fun a => ?_⟩
    · by_cases h : ∃ p ∈ P, (a : ℂ) ∈ ball p (r p)
      · obtain ⟨p, hp, hap⟩ := h
        rw [hin a a hp hap hap, mul_inv_cancel]
      · push Not at h
        rw [hout a a h, hφ.self]
    by_cases h : ∃ p ∈ P, (a : ℂ) ∈ ball p (r p)
    · obtain ⟨p, hp, hap⟩ := h
      have hb : ∀ᶠ b : Ω in 𝓝 a, (b : ℂ) ∈ ball p (r p) :=
        (continuous_subtype_val.tendsto a).eventually (isOpen_ball.mem_nhds hap)
      filter_upwards [hb] with y hy
      filter_upwards [(continuous_subtype_val.tendsto y).eventually (isOpen_ball.mem_nhds hy)]
        with z hz
      rw [hin a z hp hap hz, hin a y hp hap hy, hin y z hp hy hz]
      group
    · push Not at h
      have haO : (a : ℂ) ∈ O := ⟨a.2, fun hp => h _ hp (mem_ball_self (hr _ hp))⟩
      have hgc := (hg.continuousAt (hOo.mem_nhds haO)).tendsto
      filter_upwards [(continuous_subtype_val.tendsto a).eventually
        ((hgc.eventually (hφ.trans (g a))).and (hOo.mem_nhds haO))] with y hy
      obtain ⟨hy, hyO⟩ := hy
      filter_upwards [(continuous_subtype_val.tendsto y).eventually
        (((hg.continuousAt (hOo.mem_nhds hyO)).tendsto.eventually hy).and (hnear y hyO))]
        with z hz
      rw [hout a z h, hout a y h, hz.2 y.2 z.2, hz.1]
  obtain ⟨ν, hν⟩ := exists_follows_starConvex hψ hΩ (f := id) continuous_id
  refine ⟨fun a => if h : a ∈ Ω then ν ⟨a, h⟩ else 1, fun a ha => ?_⟩
  have hν' : ∀ᶠ b in 𝓝 a, ∀ hb : b ∈ Ω, ν ⟨a, ha.1⟩ = ψ ⟨a, ha.1⟩ ⟨b, hb⟩ * ν ⟨b, hb⟩ := by
    have h := hν ⟨a, ha.1⟩
    rw [nhds_subtype_eq_comap, Filter.eventually_comap] at h
    exact h.mono fun b hb hbΩ => hb ⟨b, hbΩ⟩ rfl
  filter_upwards [hν', hnear a ha, hΩo.mem_nhds ha.1] with b hb hb' hbΩ
  rw [dif_pos ha.1, dif_pos hbΩ, hb hbΩ, hb' ha.1 hbΩ]

end FloerAnalysis

end
