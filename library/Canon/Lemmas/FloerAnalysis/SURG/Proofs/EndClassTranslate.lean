/-
A small wave about one family: the translates, their domains and their regions.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.BandTranslateRegions
import Canon.Lemmas.FloerAnalysis.HS.TranslateDomains
import Canon.Lemmas.FloerAnalysis.SURG.EndClassBottom

/-!
# A small wave about the second family

Let `(a, b, w)` be admissible and `b` the cores of disjoint positive bands, and let no zero of
`sin (s - φ)` on a core lie on `a`.  For all small `A > 0` the graphs of `A sin (s - φ)` rise
through zero at `φ`, the tops.  The generators have translates in given neighbourhoods, to which
the triangle regions at the tops lead; the non-negative triangle domains through all middle points
form no cycle between different generators, and none leads from a generator to its translate
through a middle point other than the tops.

## Main results

* `FloerAnalysis.Surgery.exists_pos_translate`: all this for all small amplitudes.
-/

noncomputable section

open Set Filter Topology Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open scoped Manifold Real

namespace FloerAnalysis.Surgery

open Isotopy (IsBand IsPositiveAt)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [PreconnectedSpace S] {d : ℕ} [Nonempty (Fin d)] {a b : Fin d → Circle → S}

/-- **Translates by a small wave.** -/
theorem exists_pos_translate (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    {w : Set S} (hw : w.Finite) (hoff : w ⊆ univ \ (circleSet a ∪ circleSet b))
    (hadm : IsAdmissibleDiagram univ a b w) {G : Fin d → ℝ × ℝ → S} (hG : ∀ i, IsBand (G i))
    (hpos : ∀ i, IsPositiveAt (G i) 0) (hGb : ∀ i s, b i (Circle.exp s) = G i (s, 0))
    (hGd : ∀ i j (p r : ℝ × ℝ), |p.2| < 1 → |r.2| < 1 → G i p = G j r → i = j) {φ : ℝ}
    (hzeros : ∀ i s, Real.sin (s - φ) = 0 → G i (s, 0) ∉ circleSet a)
    {U : S → Set S} (hU : ∀ p ∈ circleSet a ∩ circleSet b, U p ∈ 𝓝 p) :
    ∃ A₀ ∈ Ioc (0 : ℝ) 1, ∀ A ∈ Ioo 0 A₀, ∀ c : Fin d → Circle → S, IsCurveFamily c →
      (∀ i s, c i (Circle.exp s) = G i (s, A * Real.sin (s - φ))) → Crosses a c → Crosses b c →
      Disjoint (circleSet c) w ∧ ∃ (T : S → S)
        (e : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) ≃
          ↥(torus (range ∘ a) ∩ torus (range ∘ c))),
        (∀ p ∈ circleSet a ∩ circleSet b, T p ∈ U p ∧ ∀ k,
          (p ∈ range (a k) → T p ∈ range (a k)) ∧ (p ∈ range (b k) → T p ∈ range (c k))) ∧
        (∀ x, ∀ p : Fin d → S, (∀ k, p k ∈ range (a k)) → SymmetricProductSpace.mk p = x.1 →
          (e x).1 = SymmetricProductSpace.mk (T ∘ p)) ∧
        (∀ x, ¬ Relation.TransGen (fun x x' => x ≠ x' ∧ ∃ z f,
          HS.IsTriangleDomain a b c x.1 z (e x').1 f ∧ (∀ u ∈ w, f u = 0) ∧
            ∀ u ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c, 0 ≤ f u) x x) ∧
        (∀ (x : ↥(torus (range ∘ a) ∩ torus (range ∘ b))) (v : SymmetricProductSpace S d),
          v ∈ torus (range ∘ b) ∩ torus (range ∘ c) →
          v ≠ SymmetricProductSpace.mk (fun k => G k (φ, 0)) → ∀ f : S → ℤ,
          HS.IsTriangleDomain a b c x.1 v (e x).1 f → (∀ u ∈ w, f u = 0) →
          ¬ ∀ u ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c, 0 ≤ f u) ∧
        HS.HasTranslateTriangles a b c w ∅ (SymmetricProductSpace.mk fun k => G k (φ, 0)) e ∧
        ∀ x : ↥(torus (range ∘ a) ∩ torus (range ∘ b)),
          ∃ (τ : Equiv.Perm (Fin d)) (K E : Fin d → Set S) (Φ : Fin d → S → ℂ)
            (Ψ : Fin d → ℂ → S) (χ : Fin d → OpenPartialHomeomorph S ℂ),
            (∀ k, HS.IsTranslateRegion (circleSet a) (a k) (b (τ k)) (c (τ k))
              (K k) (E k) (Φ k) (Ψ k) (χ k)) ∧
            (∀ k, K k ⊆ G (τ k) '' {q | |q.2| ≤ A ∧ |q.2| < 1}) ∧
            Pairwise (onFun Disjoint K) ∧
            (∀ k, ∀ p ∈ K k, p ∈ circleSet b ∪ circleSet c →
              p ∈ range (b (τ k)) ∪ range (c (τ k))) ∧
            x.1 = SymmetricProductSpace.mk (fun k => Ψ k (-Complex.I)) ∧
            SymmetricProductSpace.mk (fun k => G k (φ, 0)) =
              SymmetricProductSpace.mk (fun k => Ψ k (-1)) ∧
            (e x).1 = SymmetricProductSpace.mk (fun k => Ψ k Complex.I) := by
  classical
  have hclosed : IsClosed (circleSet a) :=
    isClosed_iUnion_of_finite fun k => (isCompact_range (ha.continuous k)).isClosed
  have hπ := Real.pi_gt_three
  have hbottom : ∀ i, G i (φ + π, 0) ∉ circleSet a := fun i =>
    hzeros i _ (by rw [add_sub_cancel_left, Real.sin_pi])
  -- boxes at the bottom crossings
  choose r hr hbox using fun i => HS.exists_oriented_box (hG i) hclosed (hbottom i)
  obtain ⟨ε, ⟨hε, hε1⟩, hεr⟩ : ∃ ε ∈ Ioo (0 : ℝ) (1 / 2), ∀ i, ε ≤ r i := by
    obtain ⟨ε, hε, hpos'⟩ := (((eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).and
      (eventually_all.2 fun i => eventually_le_nhds (hr i).1)).filter_mono
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))) |>.and eventually_mem_nhdsWithin).exists
    exact ⟨ε, ⟨hpos', hε.1⟩, hε.2⟩
  have hbox' : ∀ i (t r' : ℝ), |t - (φ + π)| ≤ ε → |r'| ≤ ε → G i (t, r') ∉ circleSet a :=
    fun i t r' h1 h2 => (hbox i (t, r') (h1.trans (hεr i)) (h2.trans (hεr i))).1
  set E : Set S :=
    ⋃ i, G i '' (({φ + π - ε, φ + π + ε} : Set ℝ) ×ˢ ({-ε, ε} : Set ℝ)) with hEdef
  have hEfin : E.Finite :=
    finite_iUnion fun i => (((finite_singleton _).insert _).prod
      ((finite_singleton _).insert _)).image _
  have hEoff : E ⊆ univ \ (circleSet a ∪ circleSet b) := by
    intro u hu
    obtain ⟨i, ⟨s, t⟩, ⟨hs, ht⟩, rfl⟩ := mem_iUnion.1 hu
    have ht' : |t| = ε := by
      rcases ht with rfl | rfl
      · rw [abs_neg, abs_of_pos hε]
      · rw [abs_of_pos hε]
    have hs' : |s - (φ + π)| ≤ ε := by
      rcases hs with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith
    refine ⟨trivial, fun h => h.elim (hbox' i s t hs' ht'.le) fun hB => ?_⟩
    obtain ⟨j, w', hw'⟩ := mem_iUnion.1 hB
    obtain ⟨s', rfl⟩ := Circle.exp_surjective w'
    rw [hGb] at hw'
    have ht1 : |t| < 1 := by linarith
    obtain rfl := hGd j i _ (s, t) (by simp) ht1 hw'
    have h0 : (0 : ℝ) = t := ((hG j).injective _ (s, t) (by simp) ht1 hw').1
    rw [← h0, abs_zero] at ht'
    exact hε.ne ht'
  obtain ⟨V, hV, hreg⟩ := HS.exists_bandTranslateRegions hG ha hb hab hGb hzeros
  obtain ⟨η, hη, τ, hτ, htr⟩ := HS.exists_translateTriangles ha hb hab hw hEfin
    (union_subset hoff hEoff) hadm hG hGb hGd (φ₀ := fun _ => φ + π) hbottom
    (δ := 1) one_pos (U := fun p => U p ∩ V p) fun p hp => inter_mem (hU p hp) (hV p hp)
  obtain ⟨A₁, hA₁, hregA⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hreg
  refine ⟨min (min A₁ τ) ε, ⟨lt_min (lt_min hA₁ hτ) hε, (min_le_right _ _).trans (by linarith)⟩,
    fun A hA c hc hGc hac hbc => ?_⟩
  obtain ⟨⟨hAA₁, hAτ⟩, hAε⟩ := (lt_min_iff.trans (and_congr_left' lt_min_iff)).1 hA.2
  have hR := hregA ⟨hA.1, hAA₁⟩ c hGc
  set h : Fin d → ℝ → ℝ := fun _ s => A * Real.sin (s - φ) with hh
  have hder : ∀ i s, deriv (h i) s = A * Real.cos (s - φ) := fun i s =>
    (((hasDerivAt_id s).sub_const φ).sin.const_mul A).deriv.trans (by simp)
  have hb0 : ∀ i s, |h i s| ≤ A := fun i s => by
    rw [hh, abs_mul, abs_of_pos hA.1]
    exact mul_le_of_le_one_right hA.1.le (Real.abs_sin_le_one _)
  have hd0 : ∀ i s, |deriv (h i) s| ≤ A := fun i s => by
    rw [hder i s, abs_mul, abs_of_pos hA.1]
    exact mul_le_of_le_one_right hA.1.le (Real.abs_cos_le_one _)
  have hsin : ∀ t, 0 < t → t < π → 0 < Real.sin t := fun t => Real.sin_pos_of_pos_of_lt_pi
  have hplus : ∀ (t : ℝ), 0 < t → t < π → 0 < A * Real.sin (φ + π - t - φ) := fun t h1 h2 =>
    mul_pos hA.1 (by rw [show φ + π - t - φ = π - t by ring, Real.sin_pi_sub]; exact hsin t h1 h2)
  have hminus : ∀ (t : ℝ), 0 < t → t < π → A * Real.sin (φ + π + t - φ) < 0 := fun t h1 h2 =>
    mul_neg_of_pos_of_neg hA.1 (by
      rw [show φ + π + t - φ = t + π by ring, Real.sin_add_pi]
      exact neg_lt_zero.2 (hsin t h1 h2))
  obtain ⟨hdisj, T, e, -, hTU, he, hacyc, hvan, hH⟩ := htr h
    (fun i => ((Real.differentiable_sin.comp (differentiable_id.sub_const φ)).const_mul A))
    (fun i s => by simp [hh, show s + 2 * π - φ = s - φ + 2 * π by ring])
    (fun i s => (hb0 i s).trans_lt hAτ) (fun i s => (hd0 i s).trans_lt hAτ)
    (fun i => mul_neg_of_pos_of_neg (hplus η hη.1 (by linarith [hη.2]))
      (hminus η hη.1 (by linarith [hη.2]))) c hc hGc hac hbc
  have hA1 : A < 1 := by linarith
  refine ⟨hdisj.mono_right subset_union_left, T, e,
    fun p hp => ⟨(hTU p hp).1.1, (hTU p hp).2⟩, he, hacyc, ?_, ?_, fun x => ?_⟩
  · -- no domain through a bottom
    intro x v hv hne f hf hfw hnn
    obtain ⟨P, hP, hPv⟩ := hv.1
    have hPc : ∀ k, P k ∈ circleSet c := HS.mem_iUnion_of_mk_mem (hPv.symm ▸ hv.2)
    have hPs : ∀ k, ∃ s, P k = G k (s, 0) ∧ Real.sin (s - φ) = 0 := fun k => by
      obtain ⟨u, hu⟩ := hP k
      obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      obtain ⟨j, u', hu'⟩ := mem_iUnion.1 (hPc k)
      obtain ⟨s', rfl⟩ := Circle.exp_surjective u'
      rw [hGb] at hu
      rw [hGc, ← hu] at hu'
      have hs1 : |A * Real.sin (s' - φ)| < 1 := (hb0 j s').trans_lt hA1
      obtain rfl := hGd j k _ (s, 0) hs1 (by simp) hu'
      obtain ⟨h2, m, hm⟩ := (hG j).injective _ (s, 0) hs1 (by simp) hu'
      simp only at h2 hm
      refine ⟨s, hu.symm, ?_⟩
      rw [show s - φ = s' - φ - m * (2 * π) by linarith, Real.sin_sub_int_mul_two_pi]
      exact (mul_eq_zero.1 h2).resolve_left hA.1.ne'
    choose s hs hs0 using hPs
    obtain ⟨i, hi⟩ : ∃ i, Circle.exp (s i) = Circle.exp (φ + π) := by
      by_contra hcon
      refine hne (hPv.symm.trans (congrArg SymmetricProductSpace.mk (funext fun k => ?_)))
      obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 (hs0 k)
      rcases Int.even_or_odd' m with ⟨l, rfl | rfl⟩
      · rw [hs, ← hGb, ← hGb, show Circle.exp (s k) = Circle.exp φ from
          Circle.exp_eq_exp.2 ⟨l, by push_cast at hm ⊢; linarith⟩]
      · exact absurd ⟨k, Circle.exp_eq_exp.2 ⟨l, by push_cast at hm ⊢; linarith⟩⟩ hcon
    refine not_nonneg_of_bottom ha hb hc hGd hG hGb
      (h := h) (fun j t => by simp [hh, show t + 2 * π - φ = t - φ + 2 * π by ring]) hGc
      (fun j t => (hb0 j t).trans_lt hA1) (i := i) (hpos i) (t₁ := φ + π - ε) (t₂ := φ + π + ε)
      (φ := φ + π) (τ := ε) ⟨by linarith, by linarith⟩ (by linarith) (by linarith)
      ⟨hplus ε hε (by linarith), (le_abs_self _).trans_lt ((hb0 i _).trans_lt hAε)⟩
      ⟨by linarith [(abs_le.1 (hb0 i (φ + π + ε))).1], hminus ε hε (by linarith)⟩
      (fun t ht r' hr' => hbox' i t r' (by
        rcases ht with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith) (abs_le.2 hr'))
      (fun t ht => hbox' i t 0 (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (by simpa using hε.le))
      x.2.1 hPv ⟨i, by rw [hs, ← hGb, hi]⟩ hf (fun t ht => ?_) hnn
    exact ⟨hvan x v f hf hfw hnn _ (mem_iUnion.2 ⟨i, (t, -ε), ⟨ht, Or.inl rfl⟩, rfl⟩),
      hvan x v f hf hfw hnn _ (mem_iUnion.2 ⟨i, (t, ε), ⟨ht, Or.inr rfl⟩, rfl⟩)⟩
  · -- the three properties at the tops
    have hoff' : ∀ i, ∀ s ∈ Icc (φ + π - η) (φ + π + η), ∀ k,
        G i (s, 0) ≠ G k (φ, 0) ∧ G i (s, h i s) ≠ G k (φ, 0) := by
      intro i s hs k
      have key : ∀ r : ℝ, |r| < 1 → G i (s, r) ≠ G k (φ, 0) := fun r hr he => by
        obtain rfl := hGd i k _ _ hr (by simp) he
        obtain ⟨-, m, hm⟩ := (hG i).injective _ _ hr (by simp) he
        simp only at hm
        have h1 : (0 : ℝ) < m * (2 * π) := by linarith [hs.1, hη.2]
        have h2 : (m : ℝ) * (2 * π) < 1 * (2 * π) := by linarith [hs.2, hη.2]
        have := lt_of_mul_lt_mul_right h2 Real.two_pi_pos.le
        have := pos_of_mul_pos_left h1 Real.two_pi_pos.le
        norm_cast at *
        omega
      exact ⟨key 0 (by simp), key _ ((hb0 i s).trans_lt hA1)⟩
    exact { acyclic := (hH _ _ rfl hoff').acyclic
            unique := (hH _ _ rfl hoff').unique
            vanish := fun x f _ _ _ u hu => hu.elim }
  · -- the regions
    obtain ⟨⟨p, hp, hpx⟩, q, hq, hqx⟩ := x.2
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff q p).1 (hqx.trans hpx.symm)
    have hmem : ∀ k, p k ∈ range (a k) ∩ range (b (σ k)) := fun k =>
      ⟨hp k, by rw [hσ]; exact hq (σ k)⟩
    have hcirc : ∀ k, p k ∈ circleSet a ∩ circleSet b := fun k =>
      ⟨mem_iUnion.2 ⟨k, (hmem k).1⟩, mem_iUnion.2 ⟨σ k, (hmem k).2⟩⟩
    choose K L Φ Ψ χ hKR hK hΨx hΨv hΨy using fun k => hR (σ k) k (p k) (hmem k) (T (p k))
      (hTU _ (hcirc k)).1.2 ⟨((hTU _ (hcirc k)).2 k).1 (hmem k).1,
        ((hTU _ (hcirc k)).2 (σ k)).2 (hmem k).2⟩
    have hband : ∀ k, ∀ u ∈ K k, ∃ s : ℝ × ℝ, |s.2| < 1 ∧ G (σ k) s = u := fun k u hu => by
      obtain ⟨s, hs, rfl⟩ := hK k hu
      exact ⟨s, hs.2, rfl⟩
    refine ⟨σ, K, L, Φ, Ψ, χ, hKR, hK, fun k k' hk => disjoint_left.2 fun u hu hu' => hk ?_,
      fun k u hu hm => ?_, ?_, ?_, ?_⟩
    · obtain ⟨s, hs, rfl⟩ := hband k u hu
      obtain ⟨t, ht, e'⟩ := hband k' _ hu'
      exact σ.injective (hGd (σ k') (σ k) t s ht hs e').symm
    · obtain ⟨s, hs, rfl⟩ := hband k u hu
      rcases hm with hm | hm <;> obtain ⟨j, u', hu'⟩ := mem_iUnion.1 hm <;>
        obtain ⟨s', rfl⟩ := Circle.exp_surjective u'
      · rw [hGb] at hu'
        obtain rfl := hGd j (σ k) _ s (by simp) hs hu'
        exact Or.inl ⟨Circle.exp s', by rw [hGb, hu']⟩
      · rw [hGc] at hu'
        obtain rfl := hGd j (σ k) _ s ((hb0 j s').trans_lt hA1) hs hu'
        exact Or.inr ⟨Circle.exp s', by rw [hGc, hu']⟩
    · exact hpx.symm.trans (congrArg SymmetricProductSpace.mk (funext fun k => (hΨx k).symm))
    · refine ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨σ, funext fun k => ?_⟩)
      rw [Function.comp_apply, hΨy k, HS.orientedBand, if_pos (hpos (σ k))]
    · exact (he x p hp hpx).trans (congrArg SymmetricProductSpace.mk (funext fun k => (hΨv k).symm))

end FloerAnalysis.Surgery

end
