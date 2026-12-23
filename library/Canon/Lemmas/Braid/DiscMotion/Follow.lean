import Canon.Lemmas.Braid.DiscMotion.Conf
import Canon.Lemmas.Braid.DiscMotion.Push
import Canon.Lemmas.Topology.DiscPush
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Order.Compact

/-!
# Isotopies of the disc that follow a motion of points

An *isotopy of the disc* is a family `φ t`, `0 ≤ t ≤ 1`, of homeomorphisms of the closed unit
disc, jointly continuous in the time and the point, that starts at the identity and fixes the
unit circle pointwise.  It *follows* a path `γ` of configurations of `n` points when it carries
the points of the initial configuration along the path: `φ t (γ 0 k) = γ t k`.

## Main results

* `Braid.exists_follows`: every path of configurations of points of the open unit disc is
  followed by an isotopy of the disc (isotopy extension for finitely many points).
* `Braid.Follows.mem_discHomeoGroup`: if the path starts and ends at labellings of the
  punctures `P`, the end of the isotopy is a member of `Braid.discHomeoGroup P`.
* `Braid.Follows.isotopicThrough`: the ends of two isotopies that follow paths with the same
  sets of points at every time are isotopic through `Braid.discHomeoGroup P`.
* `Braid.Follows.exists_of_close`: an isotopy that follows a path can be changed, without
  changing its end, into one that follows a nearby path with the same ends.
-/

open Metric

namespace Braid

variable {n : ℕ}

/-- An isotopy of the closed unit disc: a family of homeomorphisms of the disc, jointly
continuous in the time and the point, that starts at the identity and fixes the unit circle
pointwise. -/
structure IsDiscIsotopy (φ : unitInterval → closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1) :
    Prop where
  /-- The family is jointly continuous. -/
  continuous : Continuous fun q : unitInterval × closedBall (0 : ℂ) 1 => φ q.1 q.2
  /-- The family starts at the identity. -/
  zero : ∀ z, φ 0 z = z
  /-- Every stage fixes the unit circle pointwise. -/
  boundary : ∀ t (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → φ t z = z

/-- The isotopy `φ` follows the motion `c` of `n` points up to the time `s` and rests
afterwards: the point that starts at `c 0 k` is at `c (min t s) k` at the time `t`. -/
def FollowsTo (φ : unitInterval → closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1)
    (c : unitInterval → Fin n → ℂ) (s : unitInterval) : Prop :=
  IsDiscIsotopy φ ∧ ∀ (t : unitInterval) (k : Fin n) (z : closedBall (0 : ℂ) 1),
    (z : ℂ) = c 0 k → (φ t z : ℂ) = c (min t s) k

/-- The isotopy `φ` of the disc follows the path `γ` of configurations: it is an isotopy of the
disc, and the point that starts at the point `k` of the initial configuration is at the point
`k` of the configuration `γ t` at the time `t`. -/
def Follows (φ : unitInterval → closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1) {a b : DiscConf n}
    (γ : Path a b) : Prop :=
  IsDiscIsotopy φ ∧ ∀ (t : unitInterval) (k : Fin n) (z : closedBall (0 : ℂ) 1),
    (z : ℂ) = a.1 k → (φ t z : ℂ) = (γ t).1 k

/-- A motion of finitely many distinct points of the open unit disc, parametrised by a compact
space, has a safe radius: the closed discs of that radius about the points are disjoint at
every time and lie in the closed unit disc. -/
theorem exists_safe_radius {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {c : T → Fin n → ℂ} (hc : Continuous c) (hinj : ∀ t, Function.Injective (c t))
    (hc1 : ∀ t k, ‖c t k‖ < 1) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ t j k, j ≠ k → 2 * ε ≤ ‖c t j - c t k‖) ∧ ∀ t k, ‖c t k‖ + ε ≤ 1 := by
  have hck : ∀ k, Continuous fun t => c t k := fun k => (continuous_apply k).comp hc
  have h1 : ∀ j k : Fin n, ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      j ≠ k → ∀ t, 2 * ε ≤ ‖c t j - c t k‖ := by
    intro j k
    by_cases hjk : j = k
    · exact Filter.Eventually.of_forall fun ε h => absurd hjk h
    · obtain ⟨δ, hδ, hδ'⟩ := isCompact_univ.exists_forall_le'
        (f := fun t => ‖c t j - c t k‖) ((hck j).sub (hck k)).norm.continuousOn (a := 0)
        (fun t _ => norm_pos_iff.2 (sub_ne_zero.2 fun h => hjk (hinj t h)))
      filter_upwards [Ioc_mem_nhdsGT (half_pos hδ)] with ε hε _ t
      have := hδ' t (Set.mem_univ t)
      linarith [hε.2]
  have h2 : ∀ k : Fin n, ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ t, ‖c t k‖ + ε ≤ 1 := by
    intro k
    obtain ⟨δ, hδ, hδ'⟩ := isCompact_univ.exists_forall_le'
      (f := fun t => 1 - ‖c t k‖) (continuous_const.sub (hck k).norm).continuousOn (a := 0)
      (fun t _ => sub_pos.2 (hc1 t k))
    filter_upwards [Ioc_mem_nhdsGT hδ] with ε hε t
    have := hδ' t (Set.mem_univ t)
    linarith [hε.2]
  have h3 := (Filter.eventually_all.2 fun j => Filter.eventually_all.2 (h1 j)).and
    ((Filter.eventually_all.2 h2).and self_mem_nhdsWithin)
  obtain ⟨ε, hε1, hε2, hε0⟩ := h3.exists
  exact ⟨ε, hε0, fun t j k hjk => hε1 j k hjk t, fun t k => hε2 k t⟩

/-- An isotopy that follows a motion up to the time `s` can be continued up to a later time
`s'` as long as no point moves as far as a safe radius between the two times. -/
theorem FollowsTo.extend {c : unitInterval → Fin n → ℂ} (hc : Continuous c) {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ t j k, j ≠ k → 2 * ε ≤ ‖c t j - c t k‖) (hc1 : ∀ t k, ‖c t k‖ + ε ≤ 1)
    {φ : unitInterval → closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1} {s s' : unitInterval}
    (hφ : FollowsTo φ c s) (hss : s ≤ s')
    (hmove : ∀ τ, s ≤ τ → τ ≤ s' → ∀ k, ‖c τ k - c s k‖ < ε) :
    ∃ ψ, FollowsTo ψ c s' := by
  obtain ⟨Ψ, hΨc, hΨb, hΨm, hΨid⟩ := exists_multiPush (T := unitInterval)
    (c := fun _ => c s) (d := fun t => c (max s (min t s'))) continuous_const
    (hc.comp (continuous_const.max (continuous_id.min continuous_const))) hε
    (fun _ => hsep s) (fun _ => hc1 s)
    (fun t k => hmove _ (le_max_left _ _) (max_le hss (min_le_right _ _)) k)
  refine ⟨fun t => (φ t).trans (Ψ t), ⟨?_, fun z => ?_, fun t z hz => ?_⟩, fun t k z hz => ?_⟩
  · exact hΨc.comp (continuous_fst.prodMk hφ.1.continuous)
  · show Ψ 0 (φ 0 z) = z
    rw [hφ.1.zero z]
    have h0 : max s (min (0 : unitInterval) s') = s := by
      rw [min_eq_left unitInterval.nonneg', max_eq_left unitInterval.nonneg']
    exact hΨid 0 (show c (max s (min 0 s')) = c s by rw [h0]) z
  · show Ψ t (φ t z) = z
    rw [hφ.1.boundary t z hz]
    exact hΨb t z hz
  · show (Ψ t (φ t z) : ℂ) = c (min t s') k
    have h1 := hφ.2 t k z hz
    rcases le_total t s with hts | hst
    · rw [min_eq_left hts] at h1
      have h0 : max s (min t s') = s := by
        rw [min_eq_left (hts.trans hss), max_eq_left hts]
      rw [hΨid t (show c (max s (min t s')) = c s by rw [h0]), h1, min_eq_left (hts.trans hss)]
    · rw [min_eq_right hst] at h1
      rw [hΨm t k _ h1, max_eq_right (le_min hst hss)]

/-- **Isotopy extension for finitely many points of the disc.**  A continuous motion of `n`
distinct points of the open unit disc is followed by an isotopy of the closed disc. -/
theorem exists_followsTo_one {c : unitInterval → Fin n → ℂ} (hc : Continuous c)
    (hinj : ∀ t, Function.Injective (c t)) (hc1 : ∀ t k, ‖c t k‖ < 1) :
    ∃ φ, FollowsTo φ c 1 := by
  obtain ⟨ε, hε, hsep, hin⟩ := exists_safe_radius hc hinj hc1
  obtain ⟨η, hη, hη'⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hc) ε hε
  have key : ∀ m : ℕ, ∀ s : unitInterval, (s : ℝ) ≤ m * (η / 2) → ∃ φ, FollowsTo φ c s := by
    intro m
    induction m with
    | zero =>
      intro s hs
      have hs0 : s = 0 := le_antisymm (by
        rw [← Subtype.coe_le_coe]
        simpa using hs) bot_le
      subst hs0
      refine ⟨fun _ => Homeomorph.refl _, ⟨continuous_snd, fun z => rfl, fun t z _ => rfl⟩,
        fun t k z hz => ?_⟩
      rw [min_eq_right unitInterval.nonneg']
      exact hz
    | succ m ih =>
      intro s hs
      have hmem : max 0 ((s : ℝ) - η / 2) ∈ unitInterval :=
        ⟨le_max_left _ _, max_le zero_le_one (by linarith [s.2.2])⟩
      obtain ⟨φ, hφ⟩ := ih ⟨max 0 ((s : ℝ) - η / 2), hmem⟩ (by
        push_cast at hs
        have : (0 : ℝ) ≤ m * (η / 2) := by positivity
        exact max_le this (by linarith))
      have hle : (⟨max 0 ((s : ℝ) - η / 2), hmem⟩ : unitInterval) ≤ s := by
        rw [← Subtype.coe_le_coe]
        exact max_le s.2.1 (by linarith)
      refine hφ.extend hc hε hsep hin hle fun τ hτ hτ' k => ?_
      have h1 : dist τ (⟨max 0 ((s : ℝ) - η / 2), hmem⟩ : unitInterval) < η := by
        rw [Subtype.dist_eq, Real.dist_eq]
        have h2 : max 0 ((s : ℝ) - η / 2) ≤ τ := hτ
        have h3 : (τ : ℝ) ≤ s := hτ'
        have h4 : (s : ℝ) - η / 2 ≤ max 0 ((s : ℝ) - η / 2) := le_max_right _ _
        rw [abs_of_nonneg (by linarith)]
        linarith
      have h5 := (dist_pi_lt_iff hε).1 (hη' h1) k
      rwa [dist_eq_norm] at h5
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / η)
  refine key m 1 ?_
  have h1 : 2 / η * (η / 2) = 1 := by field_simp
  have h2 : 2 / η * (η / 2) ≤ m * (η / 2) :=
    mul_le_mul_of_nonneg_right hm.le (by positivity)
  simpa using h1 ▸ h2

/-- Every path of configurations of points of the open unit disc is followed by an isotopy of
the closed disc. -/
theorem exists_follows {a b : DiscConf n} (γ : Path a b) : ∃ φ, Follows φ γ := by
  obtain ⟨φ, hφ, hφ'⟩ := exists_followsTo_one (c := fun t => (γ t).1)
    (continuous_subtype_val.comp γ.continuous) (fun t => (γ t).2.1) (fun t => (γ t).2.2)
  refine ⟨φ, hφ, fun t k z hz => ?_⟩
  have h := hφ' t k z (by simpa using hz)
  rwa [min_eq_left unitInterval.le_one'] at h

namespace Follows

variable {a b : DiscConf n} {γ : Path a b}
  {φ : unitInterval → closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1}

/-- An isotopy that follows a path of configurations carries the points of the initial
configuration, and no others, to the points of the configuration at each time. -/
theorem mem_range_iff (hφ : Follows φ γ) (t : unitInterval) (z : closedBall (0 : ℂ) 1) :
    (φ t z : ℂ) ∈ Set.range (γ t).1 ↔ (z : ℂ) ∈ Set.range a.1 := by
  constructor
  · rintro ⟨k, hk⟩
    have hmem : a.1 k ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (a.2.2 k).le
    have h1 := hφ.2 t k ⟨a.1 k, hmem⟩ rfl
    have h2 : φ t ⟨a.1 k, hmem⟩ = φ t z := Subtype.ext (h1.trans hk)
    exact ⟨k, congrArg Subtype.val ((φ t).injective h2)⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, (hφ.2 t k z hk.symm).symm⟩

/-- The end of an isotopy that follows a path from a labelling of the punctures `P` to a
labelling of `P` is a member of the group of the disc with the punctures `P`. -/
theorem mem_discHomeoGroup (hφ : Follows φ γ) {P : Finset (ball (0 : ℂ) 1)}
    (ha : Set.range a.1 = punctures P) (hb : Set.range b.1 = punctures P) :
    φ 1 ∈ discHomeoGroup P := by
  refine ⟨fun z hz => hφ.1.boundary 1 z hz, fun z => ?_⟩
  have h := hφ.mem_range_iff 1 z
  rwa [γ.target, hb, ha] at h

/-- The ends of two isotopies of the disc are isotopic through the group of the punctured disc
when the isotopies follow two paths of configurations, from labellings of the punctures `P` to
labellings of `P`, that have the same set of points at every time. -/
theorem isotopicThrough {a' b' : DiscConf n} {γ' : Path a' b'}
    {φ' : unitInterval → closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1} (hφ : Follows φ γ)
    (hφ' : Follows φ' γ') {P : Finset (ball (0 : ℂ) 1)} (ha : Set.range a.1 = punctures P)
    (hb : Set.range b.1 = punctures P) (hγ : ∀ t, Set.range (γ t).1 = Set.range (γ' t).1) :
    Homeomorph.IsotopicThrough (discHomeoGroup P) (φ 1) (φ' 1) := by
  have ha' : Set.range a'.1 = punctures P := by rw [← ha, ← γ.source, hγ 0, γ'.source]
  have hb' : Set.range b'.1 = punctures P := by rw [← hb, ← γ.target, hγ 1, γ'.target]
  obtain ⟨G, hG, hG1, -⟩ := DiscPush.exists_continuous_inverse hφ'.1.continuous
    fun t => (φ' t).bijective
  have hGsymm : ∀ t y, G (t, y) = (φ' t).symm y := by
    intro t y
    have h := hG1 t ((φ' t).symm y)
    rwa [Homeomorph.apply_symm_apply] at h
  refine (Homeomorph.isotopicThrough_iff.2 ⟨⟨fun q => φ' 1 (G (q.1, φ q.1 q.2)), ?_⟩, ?_, ?_,
    fun t => ?_⟩).symm
  · exact (φ' 1).continuous.comp (hG.comp (continuous_fst.prodMk hφ.1.continuous))
  · intro x
    show φ' 1 (G (0, φ 0 x)) = φ' 1 x
    rw [hGsymm, hφ.1.zero, ← hφ'.1.zero ((φ' 0).symm x), Homeomorph.apply_symm_apply]
  · intro x
    show φ' 1 (G (1, φ 1 x)) = φ 1 x
    rw [hGsymm, Homeomorph.apply_symm_apply]
  · refine ⟨(φ t).trans ((φ' t).symm.trans (φ' 1)), ⟨fun z hz => ?_, fun z => ?_⟩, fun x => ?_⟩
    · show φ' 1 ((φ' t).symm (φ t z)) = z
      rw [hφ.1.boundary t z hz, (Homeomorph.symm_apply_eq _).2 (hφ'.1.boundary t z hz).symm]
      exact hφ'.1.boundary 1 z hz
    · show (φ' 1 ((φ' t).symm (φ t z)) : ℂ) ∈ punctures P ↔ _
      rw [(hφ'.mem_discHomeoGroup ha' hb').2, ← ha', ← hφ'.mem_range_iff t,
        Homeomorph.apply_symm_apply, ← hγ t, hφ.mem_range_iff t, ha, ha']
    · show φ' 1 ((φ' t).symm (φ t x)) = φ' 1 (G (t, φ t x))
      rw [hGsymm]

/-- An isotopy that follows a path of configurations can be changed, without changing its end,
into an isotopy that follows any path with the same ends that stays closer to the first path
than a safe radius of it. -/
theorem exists_of_close (hφ : Follows φ γ) {γ' : Path a b} {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ t j k, j ≠ k → 2 * ε ≤ ‖(γ t).1 j - (γ t).1 k‖)
    (hin : ∀ t k, ‖(γ t).1 k‖ + ε ≤ 1) (hclose : ∀ t k, ‖(γ' t).1 k - (γ t).1 k‖ < ε) :
    ∃ φ', Follows φ' γ' ∧ φ' 1 = φ 1 := by
  obtain ⟨Ψ, hΨc, hΨb, hΨm, hΨid⟩ := exists_multiPush (T := unitInterval)
    (c := fun t => (γ t).1) (d := fun t => (γ' t).1) (continuous_subtype_val.comp γ.continuous)
    (continuous_subtype_val.comp γ'.continuous) hε hsep hin hclose
  refine ⟨fun t => (φ t).trans (Ψ t), ⟨⟨?_, fun z => ?_, fun t z hz => ?_⟩, fun t k z hz => ?_⟩,
    Homeomorph.ext fun z => ?_⟩
  · exact hΨc.comp (continuous_fst.prodMk hφ.1.continuous)
  · show Ψ 0 (φ 0 z) = z
    rw [hφ.1.zero]
    exact hΨid 0 (by rw [γ.source, γ'.source]) z
  · show Ψ t (φ t z) = z
    rw [hφ.1.boundary t z hz]
    exact hΨb t z hz
  · show (Ψ t (φ t z) : ℂ) = (γ' t).1 k
    exact hΨm t k _ (hφ.2 t k z hz)
  · show Ψ 1 (φ 1 z) = φ 1 z
    exact hΨid 1 (by rw [γ.target, γ'.target]) _

end Follows

end Braid
