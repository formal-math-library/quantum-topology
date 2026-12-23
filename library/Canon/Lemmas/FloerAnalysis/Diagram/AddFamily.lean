/-
A multi-diagram with one more family, and the case of a small wave about one of its families.
-/
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.ISO.BandModelExists

/-!
# One more family

Circles that could replace the second family of a pair of a multi-diagram, cross all families
transversally and pass through no common point of two of them, make a further family.  The graphs
of a small wave in bands about one family are such circles when the zeros of the wave on the cores
are off the other families.

## Main definitions

* `FloerAnalysis.MultiDiagram.IsFurtherFamily`: the conditions.
* `FloerAnalysis.MultiDiagram.addFamily`: the larger multi-diagram.

## Main results

* `FloerAnalysis.MultiDiagram.eventually_isFurtherFamily`: small waves.
-/

open Set Function Filter Topology HeegaardFloer Manifold3
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.MultiDiagram

open Isotopy (IsBandFamily wave waveGraph bandCurve IsCircleSystem IsTransverse)

variable {n : ℕ} (T : MultiDiagram n)

/-- Circles in general position with all families of a multi-diagram, off its basepoints and with
one basepoint in each component of their complement. -/
structure IsFurtherFamily (c : Fin T.d → Circle → T.Surface) : Prop where
  /-- The circles are smoothly embedded. -/
  isSmoothEmbedding : ∀ m, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c m)
  /-- They are disjoint. -/
  disjoint : Pairwise fun m m' => Disjoint (range (c m)) (range (c m'))
  /-- The basepoints lie off them. -/
  w_notMem : ∀ m, T.w m ∉ circleSet c
  /-- Every component of their complement holds exactly one basepoint. -/
  component : ∀ p ∉ circleSet c, ∃! m, T.w m ∈ connectedComponentIn (circleSet c)ᶜ p
  /-- They cross every family. -/
  crosses : ∀ i, CurveFamily.Crosses (T.curve i) c
  /-- They pass through no common point of two families. -/
  no_triple : ∀ i j, i ≠ j → circleSet (T.curve i) ∩ circleSet (T.curve j) ∩ circleSet c = ∅

/-- **The multi-diagram with the further family last.** -/
abbrev addFamily {c : Fin T.d → Circle → T.Surface} (h : T.IsFurtherFamily c) :
    MultiDiagram (n + 1) where
  two_le := T.two_le.trans n.le_succ
  genus := T.genus
  k := T.k
  d := T.d
  d_add_one := T.d_add_one
  d_pos := T.d_pos
  Surface := T.Surface
  isOfType := T.isOfType
  curve := Fin.snoc T.curve c
  w := T.w
  curve_isSmoothEmbedding i m := by
    cases i using Fin.lastCases with
    | last => simpa using h.isSmoothEmbedding m
    | cast i => simpa using T.curve_isSmoothEmbedding i m
  curve_disjoint i := by
    cases i using Fin.lastCases with
    | last => simpa using h.disjoint
    | cast i => simpa using T.curve_disjoint i
  transverse i j hij := by
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast j =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact Isotopy.crosses_swap (h.crosses j)
    | cast i =>
      cases j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact h.crosses i
      | cast j =>
        simp only [Fin.snoc_castSucc]
        exact T.transverse i j fun e => hij (congrArg Fin.castSucc e)
  no_triple_point i j l hij hjl hil m m' m'' := by
    refine eq_empty_of_forall_notMem fun x ⟨⟨hx, hx'⟩, hx''⟩ => ?_
    have key : ∀ {a b : Fin n} {r r' r'' : Fin T.d}, a ≠ b → x ∈ range (T.curve a r) →
        x ∈ range (T.curve b r') → x ∈ range (c r'') → False := fun hab h1 h2 h3 =>
      (h.no_triple _ _ hab).le ⟨⟨mem_iUnion.2 ⟨_, h1⟩, mem_iUnion.2 ⟨_, h2⟩⟩, mem_iUnion.2 ⟨_, h3⟩⟩
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
      cases l using Fin.lastCases <;>
      simp only [Fin.snoc_last, Fin.snoc_castSucc, ne_eq, Fin.castSucc_inj, not_true,
        (Fin.castSucc_ne_last _), (Fin.castSucc_ne_last _).symm] at hx hx' hx'' hij hjl hil
    exacts [key hjl hx' hx'' hx, key hil hx hx'' hx', key hij hx hx' hx'',
      (T.no_triple_point _ _ _ hij hjl hil _ _ _).le ⟨⟨hx, hx'⟩, hx''⟩]
  w_injective := T.w_injective
  w_notMem m i := by
    cases i using Fin.lastCases with
    | last => simpa [circleSet] using h.w_notMem m
    | cast i => simpa using T.w_notMem m i
  component i := by
    cases i using Fin.lastCases with
    | last => simpa [circleSet] using h.component
    | cast i => simpa using T.component i

/-- **Small waves are further families**: for bands about the `i₀`-th family, off the basepoints,
and a phase whose zeros on the cores are off the other families. -/
theorem eventually_isFurtherFamily (i₀ : Fin n) {G : Fin T.d → ℝ × ℝ → T.Surface}
    (hG : IsBandFamily (range T.w) G)
    (hcore : ∀ m s, T.curve i₀ m (Circle.exp s) = G m (s, 0)) {φ : ℝ}
    (hzeros : ∀ j ≠ i₀, ∀ m s, Real.sin (s - φ) = 0 → G m (s, 0) ∉ circleSet (T.curve j)) :
    ∀ᶠ A in 𝓝[>] (0 : ℝ),
      T.IsFurtherFamily (bandCurve G (A * Real.cos φ, -(A * Real.sin φ))) := by
  classical
  have hsys : ∀ j, IsCircleSystem (∅ : Set T.Surface) fun m => T.curve j m ∘ Circle.exp := fun j =>
    Isotopy.isCircleSystem_comp_exp (T.curve_isSmoothEmbedding j) (T.curve_disjoint j)
      fun m => disjoint_empty _
  have hw0 : waveGraph G 0 = fun m t => G m (t, 0) := by funext m t; simp [waveGraph, wave]
  have hcore' : (fun m => T.curve i₀ m ∘ Circle.exp) = waveGraph G 0 :=
    funext₂ fun m t => by rw [hw0]; exact hcore m t
  have h0 : ∀ j ≠ i₀, IsTransverse (fun m => T.curve j m ∘ Circle.exp) (waveGraph G 0) :=
    fun j hj => hcore' ▸ Isotopy.isTransverse_comp_exp (T.curve_isSmoothEmbedding j)
      (T.curve_isSmoothEmbedding i₀) (T.transverse j i₀ hj)
  -- the other crossings stay off thin waves
  set F : Set T.Surface := ⋃ i, ⋃ j, ⋃ (_ : i ≠ i₀ ∧ j ≠ i₀ ∧ i ≠ j),
    circleSet (T.curve i) ∩ circleSet (T.curve j)
  have hFc : IsClosed F := (finite_iUnion fun i => finite_iUnion fun j => finite_iUnion fun h =>
    finite_curves_inter (T.isCurveFamily_curve i) (T.isCurveFamily_curve j)
      (T.transverse i j h.2.2)).isClosed
  have hFoff : ∀ m t, G m (t, 0) ∉ F := fun m t hm => by
    obtain ⟨i, hm⟩ := mem_iUnion.1 hm
    obtain ⟨j, hm⟩ := mem_iUnion.1 hm
    obtain ⟨⟨hi, hj, hij⟩, hxi, hxj⟩ := mem_iUnion.1 hm
    obtain ⟨r, hr⟩ := mem_iUnion.1 hxi
    obtain ⟨r', hr'⟩ := mem_iUnion.1 hxj
    exact (T.no_triple_point i j i₀ hij hj hi r r' m).le ⟨⟨hr, hr'⟩, _, hcore m t⟩
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ × ℝ), |u.1| + |u.2| < 1 ∧
      (∀ j ≠ i₀, IsTransverse (fun m => T.curve j m ∘ Circle.exp) (waveGraph G u)) ∧
      ∀ m, ∀ t ∈ Icc (0 : ℝ) (2 * π), G m (t, wave u t) ∉ F := by
    refine ((continuous_fst.abs.add continuous_snd.abs).continuousAt.eventually_lt
      continuousAt_const (by simp)).and (Eventually.and ?_ (eventually_all.2 fun m =>
        isCompact_Icc.eventually_forall_of_forall_eventually
          (P := fun u t => G m (t, wave u t) ∉ F) fun t _ => ?_))
    · refine eventually_all.2 fun j => ?_
      by_cases hj : j = i₀
      · exact Eventually.of_forall fun u h => absurd hj h
      refine Eventually.mono (eventually_all.2 fun r => eventually_all.2 fun m =>
        (hG.isBand m).eventually_transverse_wave ((hsys j).contMDiff r) ((hsys j).periodic r)
          fun σ θ e => ?_) fun u hu _ => fun r m σ θ e => hu r m σ θ e
      have := h0 j hj r m σ θ (by rw [hw0]; exact e)
      rwa [hw0] at this
    · exact (hFc.isOpen_compl.preimage ((hG.isBand m).contMDiff.continuous.comp
        (continuous_snd.prodMk Isotopy.continuous_wave))).mem_nhds
          (show G m (t, wave 0 t) ∈ Fᶜ by simpa [wave] using hFoff m t)
  have htend : Tendsto (fun A : ℝ => (A * Real.cos φ, -(A * Real.sin φ))) (𝓝[>] 0) (𝓝 0) :=
    ((by fun_prop : Continuous fun A : ℝ => (A * Real.cos φ, -(A * Real.sin φ))).tendsto' 0 0
      (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [htend.eventually hev, eventually_mem_nhdsWithin] with A ⟨hu, hT, hF⟩ hA
  set u : ℝ × ℝ := (A * Real.cos φ, -(A * Real.sin φ))
  have hA0 : A ≠ 0 := (show (0 : ℝ) < A from hA).ne'
  have hne : (0 : ℝ × ℝ) ≠ u := fun e => by
    have h1 : A * Real.cos φ = 0 := (congrArg Prod.fst e).symm
    have h2 : A * Real.sin φ = 0 := neg_eq_zero.1 (congrArg Prod.snd e).symm
    nlinarith [Real.sin_sq_add_cos_sq φ, (mul_eq_zero.1 h1).resolve_left hA0,
      (mul_eq_zero.1 h2).resolve_left hA0]
  have hs := hG.isCircleSystem_waveGraph (v := u) hu
  have hemb : ∀ m, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (bandCurve G u m) :=
    hs.isSmoothEmbedding_circleDescent
  have hdisj : Pairwise fun m m' => Disjoint (range (bandCurve G u m)) (range (bandCurve G u m')) :=
    fun i j hij => by
      simp only [bandCurve, Manifold.range_circleDescent (hs.periodic _)]
      exact hs.disjoint hij
  have hall : ∀ j, IsTransverse (fun m => T.curve j m ∘ Circle.exp) (waveGraph G u) := fun j => by
    by_cases hj : j = i₀
    · subst hj
      rw [hcore']
      exact hG.isTransverse_waveGraph (by simp) hu hne
    · exact hT j hj
  have hcircle : circleSet (T.curve i₀) = circleSet (bandCurve G 0) := iUnion_congr fun m => by
    rw [hG.range_bandCurve_zero, ← Circle.exp_surjective.range_comp (T.curve i₀ m)]
    exact congrArg range (funext (hcore m))
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, j₀ ≠ i₀ := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 T.two_le
    exact exists_ne i₀
  have h0' := hG.isCircleSystem_waveGraph (v := 0) (by simp)
  have hd0 : Isotopy.IsDiagramFamily (T.pair j₀ i₀ hj₀) (bandCurve G 0) :=
    ⟨h0'.isSmoothEmbedding_circleDescent, fun i j hij => by
        simp only [bandCurve, Manifold.range_circleDescent (h0'.periodic _)]
        exact h0'.disjoint hij,
      fun k => hcircle ▸ T.w_notMem k i₀, fun p hp => by
        rw [← hcircle] at hp ⊢
        exact T.component i₀ p hp⟩
  have hd := hd0.move (finite_range T.w).isClosed subset_rfl
    (hG.isSmoothCircleIsotopy_bandCurve (v := 0) (v' := u) (by simp) hu) hemb hdisj
  refine ⟨hemb, hdisj, hd.w_notMem, hd.component, fun j r m σ θ hst => ?_, fun i j hij => ?_⟩
  · have := (hall j).velocity_circleDescent (hsys j) hs r m σ θ
    rw [Manifold.circleDescent_comp_exp] at this
    exact this hst
  refine eq_empty_of_forall_notMem fun x ⟨⟨hxi, hxj⟩, hxc⟩ => ?_
  obtain ⟨m, hxm⟩ := mem_iUnion.1 hxc
  rw [hG.range_bandCurve] at hxm
  obtain ⟨t, rfl⟩ := hxm
  -- on the core and on the wave at a zero
  have hzero : ∀ j' ≠ i₀, G m (t, wave u t) ∈ circleSet (T.curve i₀) →
      G m (t, wave u t) ∈ circleSet (T.curve j') → False := fun j' hj' h1 h2 => by
    rw [hcircle] at h1
    obtain ⟨m', h1⟩ := mem_iUnion.1 h1
    rw [hG.range_bandCurve_zero] at h1
    obtain ⟨s, hs'⟩ := h1
    have hwt := (Isotopy.abs_wave_le u t).trans_lt hu
    obtain rfl := hG.eq_of_apply_eq m' m (s, 0) (t, wave u t) (by simp) hwt hs'
    have hz : wave u t = 0 := ((hG.isBand m').injective (s, 0) (t, wave u t) (by simp) hwt hs').1.symm
    refine hzeros j' hj' m' t ?_ (by rwa [hz] at h2)
    rw [Isotopy.wave_phase] at hz
    exact (mul_eq_zero.1 hz).resolve_left hA0
  by_cases hi : i = i₀
  · exact hzero j (fun e => hij (hi.trans e.symm)) (hi ▸ hxi) hxj
  by_cases hj : j = i₀
  · exact hzero i hi (hj ▸ hxj) hxi
  obtain ⟨t', ht', e⟩ := (show Periodic (fun s => G m (s, wave u s)) (2 * π) from fun s => by
    simp only [Isotopy.periodic_wave u s, (hG.isBand m).periodic]).exists_mem_Ico₀ Real.two_pi_pos t
  exact hF m t' (Ico_subset_Icc_self ht') (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, mem_iUnion.2
    ⟨⟨hi, hj, hij⟩, e ▸ hxi, e ▸ hxj⟩⟩⟩)

end FloerAnalysis.MultiDiagram

end
