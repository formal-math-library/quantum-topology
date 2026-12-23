/-
Surgery maps with disjoint supports combine to one surgery map.
-/
import Canon.Clasper.Graph
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Gluing surgery maps with disjoint supports

The framed link of a graph clasper has two components for each edge.  If for every edge `e` a map
`F e` realises surgery on the two solid tori of `e` and is the identity outside a closed set
`S e` containing them, and the sets `S e` are pairwise disjoint, then the map which is `F e` on
`S e` and the identity elsewhere realises surgery on all solid tori together
(`Clasper.exists_surgery_of_disjoint`).
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace Clasper

open GraphClasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- **Gluing surgery maps with disjoint supports.**  Let `κ (e, b)` and `ν (e, b)` be families of
solid tori, and for every `e` let `F e` be a map which satisfies, with the solid tori
`κ (e, ·)` and `ν (e, ·)`, the conditions on a surgery map of
`Clasper.GraphClasper.IsSurgeryMap`, and which is the identity outside a closed set `S e` that
contains the open solid tori `κ (e, b)`, whose punctured parts miss the cores.  If there are
finitely many `e` and the sets `S e` are pairwise disjoint, then there is one map `f`, equal to
`F e` on `S e` and to the identity outside all these sets, which satisfies the same conditions
with all the solid tori `κ x` and `ν x` together. -/
theorem exists_surgery_of_disjoint {ε β : Type*} [Finite ε] (o : Manifold.Orientation I M)
    (κ ν : ε × β → ℝ × ℂ → M) (F : ε → M → M) (S : ε → Set M)
    (hS : ∀ e, IsClosed (S e)) (hdisj : ∀ e e', e ≠ e' → Disjoint (S e) (S e'))
    (hid : ∀ e p, p ∉ S e → F e p = p)
    (hκ : ∀ e b (t : ℝ) (w : ℂ), ‖w‖ < 1 → κ (e, b) (t, w) ∈ S e)
    (hκ' : ∀ e b (t : ℝ) (w : ℂ), ‖w‖ < 1 → w ≠ 0 →
      κ (e, b) (t, w) ∉ tubeCores fun b => κ (e, b))
    (hsm : ∀ e, ContMDiffOn I I ∞ (F e) (tubeCores fun b => κ (e, b))ᶜ)
    (hinj : ∀ e, InjOn (F e) (tubeCores fun b => κ (e, b))ᶜ)
    (hor : ∀ e, ∀ p ∈ (tubeCores fun b => κ (e, b))ᶜ, o.PreservesAt o (F e) p)
    (hνsm : ∀ x, ContMDiffOn 𝓘(ℝ, ℝ × ℂ) I ∞ (ν x) (univ ×ˢ Metric.ball (0 : ℂ) 1))
    (hνinj : ∀ e b b', ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1,
      ∀ q' ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1, ν (e, b) q = ν (e, b') q' →
        b = b' ∧ q.2 = q'.2 ∧
          Complex.exp ((q.1 : ℂ) * Complex.I) = Complex.exp ((q'.1 : ℂ) * Complex.I))
    (hcore : ∀ e b (s : ℝ), ν (e, b) (s, 0) ∉ F e '' (tubeCores fun b => κ (e, b))ᶜ)
    (hcover : ∀ e, (F e '' (tubeCores fun b => κ (e, b))ᶜ ∪
      ⋃ b, ν (e, b) '' (univ ×ˢ Metric.ball (0 : ℂ) 1)) = univ)
    (hex : ∀ e b (t φ r : ℝ), r ∈ Ioo (0 : ℝ) 1 →
      F e (κ (e, b) (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) =
        ν (e, b) (-φ, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) :
    ∃ f : M → M, (∀ e, ∀ p ∈ S e, f p = F e p) ∧ (∀ p, (∀ e, p ∉ S e) → f p = p) ∧
      ContMDiffOn I I ∞ f (tubeCores κ)ᶜ ∧ InjOn f (tubeCores κ)ᶜ ∧
      (∀ p ∈ (tubeCores κ)ᶜ, o.PreservesAt o f p) ∧
      (∀ x x', ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1,
        ∀ q' ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1, ν x q = ν x' q' → x = x' ∧ q.2 = q'.2 ∧
          Complex.exp ((q.1 : ℂ) * Complex.I) = Complex.exp ((q'.1 : ℂ) * Complex.I)) ∧
      (∀ x (s : ℝ), ν x (s, 0) ∉ f '' (tubeCores κ)ᶜ) ∧
      (f '' (tubeCores κ)ᶜ ∪ ⋃ x, ν x '' (univ ×ˢ Metric.ball (0 : ℂ) 1)) = univ ∧
      ∀ (x : ε × β) (t φ r : ℝ), r ∈ Ioo (0 : ℝ) 1 →
        f (κ x (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) =
          ν x (-φ, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
  classical
  -- the cores
  have hcoreS : ∀ e, (tubeCores fun b => κ (e, b)) ⊆ S e := by
    intro e p hp
    obtain ⟨b, t, rfl⟩ := mem_iUnion.1 hp
    exact hκ e b t 0 (by simp)
  have hcores : ∀ p, p ∈ tubeCores κ ↔ ∃ e, p ∈ tubeCores fun b => κ (e, b) := by
    intro p
    constructor
    · intro hp
      obtain ⟨⟨e, b⟩, t, rfl⟩ := mem_iUnion.1 hp
      exact ⟨e, mem_iUnion.2 ⟨b, t, rfl⟩⟩
    · rintro ⟨e, hp⟩
      obtain ⟨b, t, rfl⟩ := mem_iUnion.1 hp
      exact mem_iUnion.2 ⟨(e, b), t, rfl⟩
  have huniq : ∀ {e e' : ε} {p : M}, p ∈ S e → p ∈ S e' → e = e' := by
    intro e e' p hp hp'
    by_contra hne
    exact (disjoint_left.1 (hdisj e e' hne)) hp hp'
  have hcompl : ∀ {e : ε} {p : M}, p ∈ S e → p ∉ tubeCores κ →
      p ∈ (tubeCores fun b => κ (e, b))ᶜ := fun {e p} _ hp h => hp ((hcores p).2 ⟨e, h⟩)
  have hcompl' : ∀ {e : ε} {p : M}, p ∈ S e → p ∉ (tubeCores fun b => κ (e, b)) →
      p ∉ tubeCores κ := by
    intro e p hp hpe h
    obtain ⟨e', he'⟩ := (hcores p).1 h
    have : e = e' := huniq hp (hcoreS e' he')
    subst this
    exact hpe he'
  -- each map preserves its set
  have hmaps : ∀ e p, p ∈ S e → p ∉ (tubeCores fun b => κ (e, b)) → F e p ∈ S e := by
    intro e p hp hpc
    by_contra hq
    have h1 : F e (F e p) = F e p := hid e _ hq
    have h2 : F e p ∉ tubeCores fun b => κ (e, b) := fun h => hq (hcoreS e h)
    have h3 : F e p = p := hinj e h2 hpc h1
    rw [h3] at hq
    exact hq hp
  -- the glued map
  let f : M → M := fun p => if h : ∃ e, p ∈ S e then F h.choose p else p
  have hfS : ∀ e, ∀ p ∈ S e, f p = F e p := by
    intro e p hp
    have h : ∃ e, p ∈ S e := ⟨e, hp⟩
    have he : h.choose = e := huniq h.choose_spec hp
    simp only [f, dif_pos h, he]
  have hfout : ∀ p, (∀ e, p ∉ S e) → f p = p := by
    intro p hp
    have h : ¬ ∃ e, p ∈ S e := fun ⟨e, he⟩ => hp e he
    simp only [f, dif_neg h]
  -- locally the glued map is one of the maps
  have hlocal : ∀ e, ∀ p ∈ S e, f =ᶠ[𝓝 p] F e := by
    intro e p hp
    have hopen : IsOpen (⋃ e' ∈ {e' : ε | e' ≠ e}, S e')ᶜ :=
      (Set.toFinite {e' : ε | e' ≠ e}).isClosed_biUnion (fun e' _ => hS e') |>.isOpen_compl
    have hmem : p ∈ (⋃ e' ∈ {e' : ε | e' ≠ e}, S e')ᶜ := by
      intro h
      obtain ⟨e', he', hpe'⟩ := mem_iUnion₂.1 h
      exact he' (huniq hpe' hp)
    filter_upwards [hopen.mem_nhds hmem] with q hq
    by_cases hqe : q ∈ S e
    · exact hfS e q hqe
    · have hq' : ∀ e', q ∉ S e' := by
        intro e' hqe'
        by_cases hee : e' = e
        · exact hqe (hee ▸ hqe')
        · exact hq (mem_iUnion₂.2 ⟨e', hee, hqe'⟩)
      rw [hfout q hq', hid e q hqe]
  have hlocal' : ∀ p, (∀ e, p ∉ S e) → f =ᶠ[𝓝 p] id := by
    intro p hp
    have hopen : IsOpen (⋃ e, S e)ᶜ := (isClosed_iUnion_of_finite hS).isOpen_compl
    have hmem : p ∈ (⋃ e, S e)ᶜ := fun h => by
      obtain ⟨e, he⟩ := mem_iUnion.1 h
      exact hp e he
    filter_upwards [hopen.mem_nhds hmem] with q hq
    exact hfout q fun e he => hq (mem_iUnion.2 ⟨e, he⟩)
  -- the image of a point outside the cores
  have hfmem : ∀ e p, p ∈ S e → p ∉ tubeCores κ → f p ∈ S e := fun e p hp hpc => by
    rw [hfS e p hp]
    exact hmaps e p hp (hcompl hp hpc)
  -- the new solid tori lie in the sets
  have hνS : ∀ e b, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1, ν (e, b) q ∈ S e := by
    have key : ∀ e b (s : ℝ) (v : ℂ), ‖v‖ < 1 → v ≠ 0 → ν (e, b) (s, v) ∈ S e := by
      intro e b s v hv hv0
      have hr : ‖v‖ ∈ Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.2 hv0, hv⟩
      have h1 := hex e b v.arg (-s) ‖v‖ hr
      rw [neg_neg, Complex.norm_mul_exp_arg_mul_I] at h1
      rw [← h1]
      have hn : ‖(‖v‖ : ℂ) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I)‖ = ‖v‖ := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm]
      refine hmaps e _ (hκ e b _ _ (by rw [hn]; exact hv)) (hκ' e b _ _ (by rw [hn]; exact hv) ?_)
      intro h0
      rw [h0, norm_zero] at hn
      exact hv0 (norm_eq_zero.1 hn.symm)
    rintro e b ⟨s, v⟩ hq
    have hv : ‖v‖ < 1 := mem_ball_zero_iff.1 hq.2
    by_cases hv0 : v = 0
    · subst hv0
      -- the core is a limit of points of the punctured solid torus
      have hc : ContinuousWithinAt (ν (e, b)) (univ ×ˢ Metric.ball (0 : ℂ) 1) (s, 0) :=
        (hνsm (e, b)).continuousOn _ ⟨mem_univ _, by simp⟩
      have hu : Tendsto (fun n : ℕ => ((s, ((1 / ((n : ℝ) + 2) : ℝ) : ℂ)) : ℝ × ℂ)) atTop
          (𝓝[univ ×ˢ Metric.ball (0 : ℂ) 1] (s, 0)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ⟨mem_univ _, ?_⟩⟩
        · refine Tendsto.prodMk_nhds tendsto_const_nhds ?_
          have h1 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 2) : ℝ)) atTop (𝓝 0) := by
            have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
            have h2 := (tendsto_add_atTop_iff_nat 1).2 this
            refine h2.congr fun n => ?_
            push_cast
            ring_nf
          exact_mod_cast (Complex.continuous_ofReal.tendsto 0).comp h1
        · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by positivity)]
          rw [div_lt_one (by positivity)]
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith
      refine (hS e).mem_of_tendsto (hc.tendsto.comp hu) (Eventually.of_forall fun n => ?_)
      refine key e b s _ ?_ ?_
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
          div_lt_one (by positivity)]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      · have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        exact_mod_cast this.ne'
    · exact key e b s v hv hv0
  refine ⟨f, hfS, hfout, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- smoothness
    intro p hp
    by_cases h : ∃ e, p ∈ S e
    · obtain ⟨e, he⟩ := h
      have h1 : ContMDiffWithinAt I I ∞ (F e) (tubeCores κ)ᶜ p :=
        (hsm e p (hcompl he hp)).mono fun q hq h => hq ((hcores q).2 ⟨e, h⟩)
      exact h1.congr_of_eventuallyEq (nhdsWithin_le_nhds (hlocal e p he))
        (hlocal e p he).self_of_nhds
    · have h' : ∀ e, p ∉ S e := fun e he => h ⟨e, he⟩
      exact (contMDiffWithinAt_id (s := (tubeCores κ)ᶜ) (x := p)).congr_of_eventuallyEq
        (nhdsWithin_le_nhds (hlocal' p h')) (hlocal' p h').self_of_nhds
  · -- injectivity
    intro p hp p' hp' hpp
    by_cases h : ∃ e, p ∈ S e
    · obtain ⟨e, he⟩ := h
      have h1 : f p ∈ S e := hfmem e p he hp
      have he' : p' ∈ S e := by
        by_contra hne
        by_cases h' : ∃ e', p' ∈ S e'
        · obtain ⟨e', he'⟩ := h'
          have h2 : f p' ∈ S e' := hfmem e' p' he' hp'
          rw [← hpp] at h2
          exact hne (huniq h1 h2 ▸ he')
        · have h2 : f p' = p' := hfout p' fun e' he' => h' ⟨e', he'⟩
          rw [← hpp] at h2
          exact hne (h2 ▸ h1)
      rw [hfS e p he, hfS e p' he'] at hpp
      exact hinj e (hcompl he hp) (hcompl he' hp') hpp
    · have h1 : f p = p := hfout p fun e he => h ⟨e, he⟩
      by_cases h' : ∃ e', p' ∈ S e'
      · obtain ⟨e', he'⟩ := h'
        have h2 : f p' ∈ S e' := hfmem e' p' he' hp'
        rw [← hpp, h1] at h2
        exact absurd ⟨e', h2⟩ h
      · have h2 : f p' = p' := hfout p' fun e' he' => h' ⟨e', he'⟩
        rw [← h1, ← h2]
        exact hpp
  · -- orientation
    intro p hp
    by_cases h : ∃ e, p ∈ S e
    · obtain ⟨e, he⟩ := h
      exact (hor e p (hcompl he hp)).congr_of_eventuallyEq (hlocal e p he).symm
    · have h' : ∀ e, p ∉ S e := fun e he => h ⟨e, he⟩
      exact (Manifold.Orientation.preservesAt_id o p).congr_of_eventuallyEq (hlocal' p h').symm
  · -- the new solid tori are disjoint
    rintro ⟨e, b⟩ ⟨e', b'⟩ q hq q' hq' hqq
    have h1 := hνS e b q hq
    have h2 := hνS e' b' q' hq'
    rw [hqq] at h1
    have hee : e' = e := huniq h2 h1
    subst hee
    obtain ⟨hb, h3⟩ := hνinj e' b b' q hq q' hq' hqq
    exact ⟨by rw [hb], h3⟩
  · -- the cores of the new solid tori are not in the image
    rintro ⟨e, b⟩ s ⟨p, hp, hps⟩
    have h1 := hνS e b (s, 0) ⟨mem_univ _, by simp⟩
    have he : p ∈ S e := by
      by_contra hne
      by_cases h' : ∃ e', p ∈ S e'
      · obtain ⟨e', he'⟩ := h'
        have h2 : f p ∈ S e' := hfmem e' p he' hp
        rw [hps] at h2
        exact hne (huniq h2 h1 ▸ he')
      · have h2 : f p = p := hfout p fun e' he' => h' ⟨e', he'⟩
        rw [hps] at h2
        exact hne (h2 ▸ h1)
    rw [hfS e p he] at hps
    exact hcore e b s ⟨p, hcompl he hp, hps⟩
  · -- the image and the new solid tori cover the manifold
    refine eq_univ_of_forall fun q => ?_
    by_cases h : ∃ e, q ∈ S e
    · obtain ⟨e, he⟩ := h
      have h1 : q ∈ F e '' (tubeCores fun b => κ (e, b))ᶜ ∪
          ⋃ b, ν (e, b) '' (univ ×ˢ Metric.ball (0 : ℂ) 1) := by
        rw [hcover e]
        exact mem_univ q
      rcases h1 with ⟨p, hp, hpq⟩ | h1
      · have hpe : p ∈ S e := by
          by_contra hne
          rw [hid e p hne] at hpq
          exact hne (hpq ▸ he)
        exact Or.inl ⟨p, hcompl' hpe hp, by rw [hfS e p hpe, hpq]⟩
      · obtain ⟨b, hb⟩ := mem_iUnion.1 h1
        exact Or.inr (mem_iUnion.2 ⟨(e, b), hb⟩)
    · have h' : ∀ e, q ∉ S e := fun e he => h ⟨e, he⟩
      refine Or.inl ⟨q, fun hq => ?_, hfout q h'⟩
      obtain ⟨e, he⟩ := (hcores q).1 hq
      exact h' e (hcoreS e he)
  · -- the exchange of the angular coordinates
    rintro ⟨e, b⟩ t φ r hr
    have hn : ‖(r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ < 1 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr.1]
      exact hr.2
    rw [hfS e _ (hκ e b t _ hn)]
    exact hex e b t φ r hr

end Clasper
