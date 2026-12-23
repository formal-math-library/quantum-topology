/-
Exact normal forms at the critical points of flat cobordisms.
-/
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Staged.CriticalTimes
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Staged.MorseCoordinates
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Staged.Slide
import Canon.Lemmas.FloerLinks.MorseFlat.Proofs.PlacedSurgery
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.MorseWindow
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Normal forms at the critical points

A motion of the plane supported near the shadow of a critical point, switched on during a short
window of time about it, undoes Morse coordinates: afterwards the surface is near the point the
graph over the disc of the critical time plus two signed squares, at the height of the set.  With
the critical times moved to a dyadic grid first, this gives all critical points a normal form.

## Main definitions

* `FloerLinks.EventValues.IsNormalAt`: a normal form at a point.

## Main results

* `FloerLinks.EventValues.IsFlatMorse.exists_normalForm`: **normal forms at all critical
  points**.
-/

noncomputable section

open FoamCat Set Filter Canon
open scoped Manifold ContDiff Topology

namespace FloerLinks.EventValues

open FlatMap MorseFlat

variable {X Y : DrawnLink} {S : Knot.LinkCobordism X.link Y.link} {V : Set (ℝ × ℝ)} {z₀ : ℝ}

/-- Over some disc in the interior of the set, within some window of time, the surface is the
graph of the time of the point plus signed squares, at the height `z₀`. -/
def IsNormalAt (V : Set (ℝ × ℝ)) (z₀ : ℝ) (S : Knot.LinkCobordism X.link Y.link)
    (p : SpaceTime) : Prop :=
  ∃ σ σ' r δ : ℝ, (σ = 1 ∧ σ' = 1 ∨ σ = -1 ∧ σ' = -1 ∨ σ = 1 ∧ σ' = -1) ∧ 0 < r ∧ 0 < δ ∧
    Canon.roundDisc (planeProj p.1) r ⊆ interior V ∧
    (translated S (centring (planeProj p.1) z₀)).toSlab.HasMorseForm p.2 σ σ' r δ fun _ => 0

/-- A translated slab at a point. -/
theorem mem_toSlab_translated_centring {c : ℝ × ℝ} {x : EuclideanSpace ℝ (Fin 3)} {τ : ℝ} :
    (x, τ) ∈ (translated S (centring c z₀)).toSlab.carrier ↔
      (x - centring c z₀, τ) ∈ S.carrier ∧ τ ∈ Icc (0 : ℝ) 1 := by
  simp only [Knot.LinkCobordism.carrier_toSlab, Knot.LinkCobordism.surface, mem_inter_iff,
    mem_carrier_translated]
  rfl

namespace IsFlatMorse

/-- **A normal form at one critical point**, by a slide that keeps the critical points and the
normal forms at the others. -/
theorem exists_normalAt (hS : IsFlatMorse S V z₀) {p : SpaceTime}
    (hp : S.toSlab.IsCriticalPoint p) :
    ∃ R, S.IsotopicB R ∧ IsFlatMorse R V z₀ ∧
      (∃ Ψ : Trace.Space ≃ₜ Trace.Space, (∀ x ∉ interior V ×ˢ Ioo (0 : ℝ) 1, Ψ x = x) ∧
        Ψ '' flatShadow S V = flatShadow R V) ∧
      ∀ q, R.toSlab.IsCriticalPoint q → S.toSlab.IsCriticalPoint q ∧
        (q = p → IsNormalAt V z₀ R q) ∧ (IsNormalAt V z₀ S q → IsNormalAt V z₀ R q) := by
  have ht := snd_mem_Ioo_of_isCriticalPoint hp
  set c := planeProj p.1
  have hcV : c ∈ interior V := (hS.critical p hp).1
  obtain ⟨σ, σ', γ, O, hsig, hγ, hdet, htr⟩ := hS.exists_morseCoordinates hp
  obtain ⟨Φ, hΦ, hev⟩ := exists_supportedFamily_undoing (isOpen_interior (s := V)) hcV
    hγ.isOpen hγ.zero_mem hγ.smooth hγ.apply_zero hdet htr
  obtain ⟨Φ', hΦ', hinv⟩ := hΦ.exists_inverse
  have hΦc : Φ 1 c = c := by
    have h := hev.self_of_nhds
    rwa [hγ.apply_zero, add_zero] at h
  -- a window of time about the point
  obtain ⟨η, ⟨⟨hη, hη0⟩, hη1⟩, hgap⟩ : ∃ η, ((0 < η ∧ η < p.2) ∧ η < 1 - p.2) ∧
      ∀ q ∈ {q | S.toSlab.IsCriticalPoint q}, q ≠ p → 2 * η < |q.2 - p.2| := by
    refine (((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      (nhdsWithin_le_nhds (eventually_lt_nhds ht.1))).and
      (nhdsWithin_le_nhds (eventually_lt_nhds (sub_pos.2 ht.2))) |>.and
      (hS.finite_critical.eventually_all.2 fun q hq => ?_)).exists
    by_cases hqp : q = p
    · exact Eventually.of_forall fun _ h => absurd hqp h
    · refine (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (half_pos (abs_pos.2
        (sub_ne_zero.2 fun e => hqp (hS.eq_of_time q p hq hp e)))))).mono fun x h _ => ?_
      linarith
  let β : ContDiffBump p.2 := ⟨η / 2, η, half_pos hη, half_lt_self hη⟩
  have hβ0 : ∀ τ ∉ Icc (p.2 - η) (p.2 + η), β τ = 0 := fun τ hτ => β.zero_of_le_dist (by
    rw [Real.dist_eq]
    by_contra h
    rw [not_le, abs_lt] at h
    exact hτ ⟨by linarith [h.1], by linarith [h.2]⟩)
  obtain ⟨R, e, hiso, hR, hΨ, hspec, hRe, hback⟩ := hS.exists_slid subset_rfl hΦ β.contDiff
    (sub_pos.2 hη0) (by linarith) hβ0
  have hstay : ∀ q : SpaceTime, β q.2 = 0 → e q = q := fun q hq =>
    Prod.ext (EventValues.eq_of_planeProj_eq ((hspec q).2.2.trans (by rw [hq, hΦ.2.1]))
      (hspec q).2.1) (hspec q).1
  have hfar : ∀ τ, η < |τ - p.2| → β τ = 0 := fun τ h =>
    hβ0 τ fun hI => h.not_ge (abs_le.2 ⟨by linarith [hI.1], by linarith [hI.2]⟩)
  have hone : ∀ τ, |τ - p.2| ≤ η / 2 → β τ = 1 := fun τ h =>
    β.one_of_mem_closedBall (by simpa [Real.dist_eq] using h)
  have hep : e p = p := Prod.ext (EventValues.eq_of_planeProj_eq ((hspec p).2.2.trans (by
    rw [hone p.2 (by rw [sub_self, abs_zero]; positivity), hΦc])) (hspec p).2.1) (hspec p).1
  have hcrit : ∀ q, R.toSlab.IsCriticalPoint q → S.toSlab.IsCriticalPoint q ∧ e q = q := by
    intro q hq
    obtain ⟨q₀, hq₀, rfl⟩ := hback q hq
    have hfix : e q₀ = q₀ := by
      by_cases hqp : q₀ = p
      · rw [hqp, hep]
      · exact hstay q₀ (hfar _ (by linarith [hgap q₀ hq₀ hqp]))
    rw [hfix]
    exact ⟨hq₀, hfix⟩
  suffices hmade : IsNormalAt V z₀ R p by
    refine ⟨R, hiso, hR, hΨ, fun q hq => ⟨(hcrit q hq).1, fun hqp => hqp ▸ hmade, ?_⟩⟩
    rintro ⟨σ₁, σ₁', r₁, δ₁, hsig₁, hr₁, hδ₁, hsub₁, hform⟩
    obtain rfl | hqp := eq_or_ne q p
    · exact hmade
    refine ⟨σ₁, σ₁', r₁, min δ₁ η, hsig₁, hr₁, lt_min hδ₁ hη, hsub₁, fun y τ hτ hy => ?_⟩
    rw [← hform y τ (hτ.trans (min_le_left _ _)) hy, mem_toSlab_translated_centring,
      mem_toSlab_translated_centring, hRe]
    refine and_congr_left fun _ => ?_
    have h0 : β τ = 0 := hfar τ (by
      have h1 := hgap q (hcrit q hq).1 hqp
      have h2 := abs_sub_le q.2 τ p.2
      rw [abs_sub_comm q.2 τ] at h2
      linarith [hτ.trans (min_le_right δ₁ η)])
    have hfx := hstay (y - centring (planeProj q.1) z₀, τ) h0
    exact ⟨fun ⟨q₁, hq₁, he⟩ => e.injective (he.trans hfx.symm) ▸ hq₁, fun h => ⟨_, h, hfx⟩⟩
  -- all points near the point come from the coordinates
  set N : Set (ℝ × ℝ) := {w | Φ 1 (γ w) = c + w}
  obtain ⟨U₁, hU₁, hpU₁, hU₁S⟩ := mem_nhdsWithin.1 (hγ.eventually N hev)
  set B := planeTime '' (S.toSlab.carrier \ U₁)
  have hB : IsClosed B := ((S.toSlab.isCompact.diff hU₁).image planeTime.continuous).isClosed
  have hqB : ((Φ' 1 (c + 0), p.2) : Trace.Space) ∉ B := by
    rintro ⟨q', ⟨hq', hq'U⟩, he⟩
    rw [add_zero, show Φ' 1 c = c by rw [← hΦc, (hinv 1 c).1, hΦc]] at he
    obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
    exact hq'U (hS.toIsFlatOver.eq_of_planeProj_eq hp.1 hq' (interior_subset hcV) he₂ he₁ ▸ hpU₁)
  have hcont : Continuous fun z : Trace.Space => ((Φ' 1 (c + z.1), z.2) : Trace.Space) :=
    ((hΦ'.contDiff 1).continuous.comp (continuous_const.add continuous_fst)).prodMk continuous_snd
  obtain ⟨ε, hε, hgood⟩ := Metric.eventually_nhds_iff.1
    (((hcont.tendsto ((0 : ℝ × ℝ), p.2)).eventually (hB.isOpen_compl.mem_nhds hqB)).and
      (((continuous_fst.tendsto ((0 : ℝ × ℝ), p.2)).eventually (show ∀ᶠ w in 𝓝 (0 : ℝ × ℝ),
        w ∈ O ∧ w ∈ N ∧ c + w ∈ interior V from (hγ.isOpen.eventually_mem hγ.zero_mem).and
          (hev.and (((continuous_const.add continuous_id).tendsto' 0 c (add_zero c)).eventually
            (isOpen_interior.eventually_mem hcV))))).and
      ((continuous_snd.tendsto ((0 : ℝ × ℝ), p.2)).eventually
        (show ∀ᶠ τ in 𝓝 p.2, dist τ p.2 ≤ η / 2 from
          Metric.closedBall_mem_nhds _ (half_pos hη)))))
  refine ⟨σ, σ', ε / 2, ε / 2, hsig, half_pos hε, half_pos hε, fun z hz => ?_,
    fun y τ hτ hy => ?_⟩
  · replace hz : (z.1 - c.1) ^ 2 + (z.2 - c.2) ^ 2 ≤ (ε / 2) ^ 2 := hz
    have h := (hgood (y := (z - c, p.2)) (by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_zero_right, Prod.norm_def]
      refine lt_of_le_of_lt (max_le ?_ ?_) (half_lt_self hε) <;>
        refine abs_le_of_sq_le_sq ?_ (half_pos hε).le <;>
        simp only [Prod.fst_sub, Prod.snd_sub] <;>
        linarith [sq_nonneg (z.1 - c.1), sq_nonneg (z.2 - c.2)])).2.1.2.2
    rwa [add_sub_cancel] at h
  · set w : ℝ × ℝ := (y 0, y 1)
    obtain ⟨hout, ⟨hwO, hwN, hwV⟩, hτη⟩ := hgood (y := (w, τ)) (by
      rw [Prod.dist_eq, dist_zero_right, Prod.norm_def, Real.dist_eq]
      refine lt_of_le_of_lt (max_le (max_le ?_ ?_) hτ) (half_lt_self hε) <;>
        refine abs_le_of_sq_le_sq ?_ (half_pos hε).le <;>
        simp only [w] <;> linarith [sq_nonneg (y 0), sq_nonneg (y 1)])
    rw [Real.dist_eq] at hτη
    have hτI : τ ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨h₁, h₂⟩ := abs_le.1 hτη
      constructor <;> linarith
    have hx : planeProj (y - centring c z₀) = c + w ∧ (y - centring c z₀) 2 = y 2 + z₀ := by
      refine ⟨Prod.ext ?_ ?_, ?_⟩ <;> simp [centring, planeProj, w, add_comm]
    rw [mem_toSlab_translated_centring, hRe, and_iff_left hτI]
    constructor
    · rintro ⟨q₁, hq₁, he⟩
      obtain ⟨hq₁τ, -, hproj⟩ := hspec q₁
      rw [he] at hq₁τ hproj
      obtain rfl : τ = q₁.2 := hq₁τ
      have hy2 : y 2 + z₀ = z₀ := hx.2 ▸ hR.height q₁.2 hτI _
        (by rw [hx.1]; exact interior_subset hwV) (by rw [hRe]; exact ⟨q₁, hq₁, he⟩)
      rw [hone q₁.2 hτη, hx.1] at hproj
      have hq₁U : q₁ ∈ U₁ := by_contra fun h => hout ⟨q₁, ⟨⟨hq₁, hτI⟩, h⟩,
        Prod.ext ((hinv 1 _).1.symm.trans (congrArg (Φ' 1) hproj.symm)) rfl⟩
      obtain ⟨w', hw', rfl⟩ := hU₁S ⟨hq₁U, hq₁, hτI⟩
      rw [show planeProj (flatPoint z₀ (γ w')) = γ w' from rfl, hw'] at hproj
      obtain rfl := add_left_cancel hproj
      exact ⟨by linarith, by simp [w]⟩
    · rintro ⟨hy2, hτQ⟩
      refine ⟨(flatPoint z₀ (γ w), τ), by rw [hτQ]; exact (hγ.mem w hwO).1, ?_⟩
      obtain ⟨h₁, h₂, h₃⟩ := hspec (flatPoint z₀ (γ w), τ)
      refine Prod.ext (EventValues.eq_of_planeProj_eq (h₃.trans ?_) (h₂.trans ?_)) h₁
      · rw [hone τ hτη, hx.1]
        exact hwN
      · rw [hx.2, flatPoint_apply_two, hy2, zero_add]

/-- **Normal forms at all critical points**, at times on a dyadic grid. -/
theorem exists_normalForm {E : Knot.LinkCobordism X.link Y.link} (hE : IsFlatMorse E V z₀) :
    ∃ (S : Knot.LinkCobordism X.link Y.link) (r δ : ℝ) (k₀ : ℕ), E.IsotopicB S ∧
      IsFlatMorse S V z₀ ∧ 0 < r ∧ 0 < δ ∧
      (∃ Ψ : Trace.Space ≃ₜ Trace.Space, (∀ x ∉ interior V ×ˢ Ioo (0 : ℝ) 1, Ψ x = x) ∧
        Ψ '' flatShadow E V = flatShadow S V) ∧
      (∀ p q, S.toSlab.IsCriticalPoint p → S.toSlab.IsCriticalPoint q → p ≠ q →
        2 * δ < |p.2 - q.2|) ∧
      ∀ p, S.toSlab.IsCriticalPoint p →
        Icc (p.2 - δ) (p.2 + δ) ⊆ Ioo (0 : ℝ) 1 ∧
        (∃ i : ℕ, p.2 = (i + 2 / 3) / 2 ^ k₀) ∧
        Canon.roundDisc (planeProj p.1) r ⊆ interior V ∧
        ∃ σ σ' : ℝ, (σ = 1 ∧ σ' = 1 ∨ σ = -1 ∧ σ' = -1 ∨ σ = 1 ∧ σ' = -1) ∧
          (translated S (centring (planeProj p.1) z₀)).toSlab.HasMorseForm p.2 σ σ' r δ
            fun _ => 0 := by
  obtain ⟨S₁, hES₁, hS₁, ⟨Φ, hΦ, hΦE⟩, hgrid⟩ := hE.exists_gridTimes
  obtain ⟨S, hS₁S, hS, hgridS, ⟨Ψ, hΨ, hΨS⟩, hnormal⟩ := hS₁.exists_improved
    (I := fun S => ∀ q, S.toSlab.IsCriticalPoint q → IsGridTime q.2)
    (P := fun S q => IsNormalAt V z₀ S q) (fun T hT hI p hp _ => by
      obtain ⟨R, h₁, h₂, h₃, h₄⟩ := hT.exists_normalAt hp
      refine ⟨R, h₁, h₂, fun q hq => hI q (h₄ q hq).1, h₃, fun q hq => ?_⟩
      obtain ⟨hc, hone, hkeep⟩ := h₄ q hq
      by_cases hn : IsNormalAt V z₀ T q
      · exact .inl (hkeep hn)
      by_cases hqp : q = p
      exacts [.inl (hone hqp), .inr ⟨hc, hn, hqp⟩]) hgrid
  have hfin := hS.finite_critical
  choose! σ σ' r δ hsig hr hδ hsub hform using hnormal
  choose! i k hik using hgridS
  obtain ⟨K, hK⟩ := (hfin.image k).bddAbove
  obtain ⟨ε, hε, hall, hsep⟩ : ∃ ε, 0 < ε ∧
      (∀ p ∈ {p | S.toSlab.IsCriticalPoint p},
        ε < p.2 ∧ ε < 1 - p.2 ∧ ε < r p ∧ ε < δ p) ∧
      ∀ p ∈ {p | S.toSlab.IsCriticalPoint p}, ∀ q ∈ {p | S.toSlab.IsCriticalPoint p},
        p ≠ q → 2 * ε < |p.2 - q.2| := by
    have hlt : ∀ {a : ℝ}, 0 < a → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < a := fun ha =>
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds ha)
    refine ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      ((hfin.eventually_all.2 fun p hp => ?_).and
        (hfin.eventually_all.2 fun p hp => hfin.eventually_all.2 fun q hq => ?_))).exists
    · have h := snd_mem_Ioo_of_isCriticalPoint hp
      exact (hlt h.1).and ((hlt (sub_pos.2 h.2)).and ((hlt (hr p hp)).and (hlt (hδ p hp))))
    · by_cases hpq : p = q
      · exact Eventually.of_forall fun _ h => absurd hpq h
      · refine (hlt (half_pos (abs_pos.2 (sub_ne_zero.2 fun e =>
          hpq (hS.eq_of_time p q hp hq e))))).mono fun x h _ => ?_
        linarith
  refine ⟨S, ε, ε, 2 * K, hES₁.comp hS₁S, hS, hε, hε, ⟨Φ.trans Ψ, fun x hx => ?_, ?_⟩,
    fun p q hp hq => hsep p hp q hq, fun p hp => ?_⟩
  · show Ψ (Φ x) = x
    rw [hΦ x hx, hΨ x hx]
  · rw [← hΨS, ← hΦE, image_image]
    rfl
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hall p hp
  refine ⟨fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, ?_,
    fun z hz => hsub p hp (le_trans (α := ℝ) hz (pow_le_pow_left₀ hε.le h₃.le 2)),
    σ p, σ' p, hsig p hp, fun y τ hτ hy =>
      hform p hp y τ (hτ.trans h₄.le) (hy.trans (pow_le_pow_left₀ hε.le h₃.le 2))⟩
  obtain ⟨j, hj⟩ := exists_grid_eq_of_le (i := i p) (hK (mem_image_of_mem k hp))
  exact ⟨j, by rw [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, hik p hp, hj]⟩

end IsFlatMorse

end FloerLinks.EventValues

end
