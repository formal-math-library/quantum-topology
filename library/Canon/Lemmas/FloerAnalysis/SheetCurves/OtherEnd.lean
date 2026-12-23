/-
Curves over the strip with one end at a tuple of crossings have another end.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.FiniteSets
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.FloerAnalysis.SheetCurves.ExistsEnd
import Canon.Lemmas.FloerAnalysis.SheetCurves.StripMap
import Canon.Lemmas.SymmetricProduct.Tori

/-!
# The other end of a curve over the strip

If a holomorphic curve over the strip tends to a tuple of crossings at one end of the strip and to
some crossings at the other, it tends to a tuple of them there, too.

## Main result

* `FloerAnalysis.TendsToCrossings.exists_isEndOf_atBot`
-/

open Complex Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3 Metric Set
open SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] [ConnectedSpace S] {g : ℕ} {a b : Fin g → Circle → S} {N : ℂ → S → ℕ∞}

omit [Nonempty S] [ConnectedSpace S] in
open Classical in
/-- At an end at which a curve tends to crossings, the middle of the strip tends to the torus of the
left edge. -/
theorem TendsToCrossings.tendsto_nhdsSet_torus {l : Filter ℝ} (hN : TendsToCrossings a b N l)
    (hb : IsCurveFamily b) {f : ℝ × ℝ → SymmetricProductSpace S g}
    (hf : ContinuousOn f (Icc 0 1 ×ˢ univ)) (hfN : ∀ ζ ∈ verticalStrip 0 1, (∃ p, N ζ p ≠ ⊤) →
      ∀ p, ((points (f (ζ.re, ζ.im))).count p : ℕ∞) = N ζ p)
    (hf0 : ∀ t, f (0, t) ∈ torus fun j => range (b j)) :
    Tendsto (fun t => f (1 / 2, t)) l (𝓝ˢ (torus fun j => range (b j))) := by
  refine (hasBasis_nhdsSet _).tendsto_right_iff.2 fun U hU => ?_
  obtain ⟨B, hB, hBd, hBU⟩ := exists_torus_subset (fun j => isCompact_range (hb.continuous j))
    hb.disjoint hU.1 hU.2
  have hbB : circleSet b ⊆ ⋃ j, B j := iUnion_mono fun j => (hB j).2
  have hmono : (torus fun j => range (b j)) ⊆ torus B := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, fun j => (hB j).2 (hp j), rfl⟩
  have h1 := hN (Icc 0 (1 / 2) ×ˢ (⋃ j, B j)ᶜ) (isCompact_Icc.prod
    (isOpen_iUnion fun j => (hB j).1).isClosed_compl.isCompact) fun q hq => ?_
  · filter_upwards [h1] with t ht
    have hQ : IsPreconnected (f '' (Icc 0 (1 / 2) ×ˢ {t})) :=
      (isPreconnected_Icc.prod isPreconnected_singleton).image _
        (hf.mono (prod_mono (Icc_subset_Icc_right (by norm_num)) (subset_univ _)))
    refine hBU (subset_torus_of_isPreconnected (fun j => (hB j).1) hBd hQ ?_
      ⟨f (0, t), mem_image_of_mem f ⟨by simp, rfl⟩, hmono (hf0 t)⟩
      (mem_image_of_mem f ⟨by simp, rfl⟩))
    rintro _ ⟨⟨s, t'⟩, ⟨hs, ht'⟩, rfl⟩ p hp
    obtain rfl : t' = t := ht'
    rcases hs.1.eq_or_lt with rfl | hs0
    · obtain ⟨q, hq, hqf⟩ := hf0 t'
      rw [← hqf, mem_points_mk] at hp
      obtain ⟨j, rfl⟩ := hp
      exact hbB (mem_iUnion.2 ⟨j, hq j⟩)
    · by_contra hpB
      have h2 := ht (s, p) ⟨hs, hpB⟩
      have h3 := hfN (s + t' * I) (by simpa [verticalStrip] using ⟨hs0, by linarith [hs.2]⟩)
        ⟨p, by simp [h2]⟩ p
      rw [h2, Nat.cast_eq_zero, Multiset.count_eq_zero] at h3
      exact h3 (by simpa using hp)
  · have h2 : q.2 ∉ circleSet b := fun h => hq.2 (hbB h)
    exact ⟨⟨hq.1.1, hq.1.2.trans (by norm_num)⟩, fun h => h2 h.2, fun _ => h2,
      fun h => absurd (h ▸ hq.1.2) (by norm_num)⟩

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [CompactSpace S] [ConnectedSpace S] in
/-- The half turn of the strip exchanges its edges and its ends. -/
theorem TendsToCrossings.halfTurn {l : Filter ℝ} (hN : TendsToCrossings a b N l) :
    TendsToCrossings b a (fun ζ => N (1 - ζ)) (l.map Neg.neg) := fun C hC h => by
  have h1 := hN ((fun q : ℝ × S => (1 - q.1, q.2)) '' C) (hC.image (by fun_prop)) ?_
  · refine eventually_map.2 (h1.mono fun t ht q hq => ?_)
    have h2 := ht _ (mem_image_of_mem _ hq)
    have h3 : 1 - ((q.1 : ℂ) + ((-t : ℝ) : ℂ) * I) = ((1 - q.1 : ℝ) : ℂ) + t * I := by
      push_cast
      ring
    change N (1 - ((q.1 : ℂ) + ((-t : ℝ) : ℂ) * I)) q.2 = 0
    rwa [h3]
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨h2, h3, h4, h5⟩ := h q hq
    exact ⟨⟨by linarith [h2.2], by linarith [h2.1]⟩, fun h => h3 h.symm,
      fun h => h5 (by linarith), fun h => h4 (by linarith)⟩

/-- **The other end**: if a curve has an upper end at a tuple of crossings and tends to crossings
below, it has a lower end, too. -/
theorem TendsToCrossings.exists_isEndOf_atBot (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hx : Crosses a b)
    (hab : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun θ : ℝ => a i (Circle.exp θ)) ∧
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b i (Circle.exp θ))
    (hN : TendsToCrossings a b N atBot)
    (h : ∀ ζ ∈ verticalStrip 0 1, ∀ p, IsSheetCurveAt N (ζ, p))
    (h0 : ∀ (t : ℝ), ∀ p ∉ circleSet b, IsSheetCurveAt N (t * I, p) ∧
      ∀ᶠ q in 𝓝 ((t * I : ℂ), p), q.1.re < 0 → N q.1 q.2 = 0 ∨ N q.1 q.2 = ⊤)
    (h1 : ∀ (t : ℝ), ∀ p ∉ circleSet a, IsSheetCurveAt N (1 + t * I, p) ∧
      ∀ᶠ q in 𝓝 ((1 + t * I : ℂ), p), 1 < q.1.re → N q.1 q.2 = 0 ∨ N q.1 q.2 = ⊤)
    {x : SymmetricProductSpace S g}
    (hxt : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hNx : IsEndOf a b N atTop x) :
    ∃ y ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j), IsEndOf a b N atBot y := by
  classical
  obtain ⟨f, hf, -, hfN, hf0, hf1⟩ := hNx.exists_continuousOn hxt ha hb hab h h0 h1
  have hb' := hN.tendsto_nhdsSet_torus hb hf hfN hf0
  have ha' : Tendsto (fun t => f (1 / 2, t)) atBot (𝓝ˢ (torus fun j => range (a j))) := by
    have h2 := hN.halfTurn.tendsto_nhdsSet_torus ha (f := fun q => f (1 - q.1, -q.2))
      (hf.comp (by fun_prop) fun q hq => ⟨⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩, trivial⟩)
      (fun ζ hζ hp p => ?_) fun t => by simpa using hf1 (-t)
    · simpa [Function.comp_def, show (1 - 2⁻¹ : ℝ) = 2⁻¹ by norm_num] using
        h2.comp (tendsto_map (f := Neg.neg) (x := (atBot : Filter ℝ)))
    · simpa using hfN (1 - ζ) (by simpa [verticalStrip, and_comm] using hζ) hp p
  have hcomp {c : Fin g → Circle → S} (hc : IsCurveFamily c) :
      IsCompact (torus fun j => range (c j)) :=
    (isCompact_pi_infinite fun j => isCompact_range (hc.continuous j)).image
      (mk (S := S) (d := g)).continuous
  have hmid : Continuous fun t => f (1 / 2, t) :=
    hf.comp_continuous (by fun_prop) fun t => ⟨by norm_num, trivial⟩
  obtain ⟨y, hy, hlim⟩ := EmbeddedContact.exists_tendsto_of_finite (finite_generators ha hb hx)
    (fun s hs => let ⟨t, ht⟩ := mem_atBot_sets.1 hs
      ⟨Iic t, Iic_mem_atBot t, ht, isPreconnected_Iic, hmid.continuousOn⟩)
    ((hcomp ha).nhdsSet_inter_eq (hcomp hb) ▸ tendsto_inf.2 ⟨ha', hb'⟩)
  have hfin := finite_curves_inter ha hb hx
  have : CompactSpace (SymmetricProductSpace S g) := mk_surjective.compactSpace mk.continuous
  obtain ⟨V, hV, hVc, hVy⟩ := exists_mem_nhds_isClosed_subset
    (((finite_setOf_forall_mem_points (g := g) hfin).subset
      (sdiff_subset (t := {y}))).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
  obtain ⟨p₀, hp₀⟩ := exists_notMem_of_finite hfin
  refine ⟨y, hy, hN.isEndOf hfin h (V := V) (fun w hw hwp => not_not.1 fun hne =>
    hVy (hVc.closure_eq ▸ hw) ⟨hwp, hne⟩) ?_⟩
  have h2 := hN {(1 / 2, p₀)} isCompact_singleton (by norm_num; exact fun h h1 => hp₀ ⟨h, h1⟩)
  filter_upwards [hlim hV, h2] with t ht ht0
  refine ⟨_, ht, fun p => ?_⟩
  have h3 := hfN (1 / 2 + t * I) (by simp [verticalStrip]; norm_num)
    ⟨p₀, by simpa using ne_of_eq_of_ne (ht0 _ rfl) ENat.zero_ne_top⟩ p
  simpa using h3.symm

end FloerAnalysis
