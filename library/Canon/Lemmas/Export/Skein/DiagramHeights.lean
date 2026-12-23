/-
The heights of vertical bands over the double points of closed curves.
-/
import Canon.Lemmas.Skein.BandTransition
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Skein.VerticalTangle

/-!
# Heights of vertical bands over closed curves with double points

Vertical bands of one width stand over closed curves of a surface.  If the set they sweep out is
also swept out by disjoint embedded bands, then over a transverse double point of the curves the
two strands are further apart than the width of the bands: otherwise the set would have three
independent tangent directions at a common point of the strands.  So one strand is the upper one,
and two such systems over the same curves with the same upper strands are isotopic.

## Main results

* `Skein.IsBandFamily.exists_mfderiv_eq`: a map into a system of bands is tangent to the bands.
* `Skein.StatedTangle.two_mul_lt_abs_sub`: the strands over a double point.
* `Skein.StatedTangle.isotopicB_of_heights`: the upper strands determine the link up to isotopy.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace Skein

/-- A linear map of the plane does not reach two independent horizontal directions and the
vertical one. -/
theorem not_exists_plane_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℝ × ℝ →L[ℝ] E × ℝ) {u v : E} {a b r : ℝ} {w₁ w₂ w₃ : ℝ × ℝ} (hr : r ≠ 0)
    (huv : LinearIndependent ℝ ![u, v]) (h₁ : L w₁ = (u, a)) (h₂ : L w₂ = (v, b))
    (h₃ : L w₃ = (0, r)) : False := by
  have hw : LinearIndependent ℝ ![w₁, w₂, w₃] := by
    refine LinearIndependent.of_comp (L : ℝ × ℝ →ₗ[ℝ] E × ℝ) ?_
    rw [Fintype.linearIndependent_iff] at huv ⊢
    intro g hg
    have hg' : g 0 • L w₁ + g 1 • L w₂ + g 2 • L w₃ = 0 := by
      simpa [Fin.sum_univ_three] using hg
    rw [h₁, h₂, h₃] at hg'
    have hfst : g 0 • u + g 1 • v = 0 := by simpa using congrArg Prod.fst hg'
    have hsnd : g 0 * a + g 1 * b + g 2 * r = 0 := by simpa using congrArg Prod.snd hg'
    have hz := huv ![g 0, g 1] (by simpa [Fin.sum_univ_two] using hfst)
    have h0 : g 0 = 0 := hz 0
    have h1 : g 1 = 0 := hz 1
    have h2 : g 2 = 0 := by
      rw [h0, h1, zero_mul, zero_mul, zero_add, zero_add] at hsnd
      exact (mul_eq_zero.1 hsnd).resolve_right hr
    intro l
    fin_cases l
    exacts [h0, h1, h2]
  have := hw.fintype_card_le_finrank
  simp at this

section Tangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A smooth map of the strip `ℝ × [-1, 1]` into a system of bands is tangent to the bands. -/
theorem IsBandFamily.exists_mfderiv_eq [T2Space M] {m : ℕ} {b : Fin m → ℝ × ℝ → M}
    (hb : IsBandFamily I b) {f : ℝ × ℝ → M} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f)
    (hfb : ∀ p : ℝ × ℝ, |p.2| ≤ 1 → f p ∈ bandSet b) {k : Fin m} {p₀ q₀ : ℝ × ℝ}
    (hp₀ : |p₀.2| ≤ 1) (hq₀ : |q₀.2| ≤ 1) (h0 : f p₀ = b k q₀) (v : ℝ × ℝ) :
    ∃ w : ℝ × ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ) I f p₀ v : E) = (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b k) q₀ w : E) := by
  obtain ⟨θ, hθ, hθ0, N', hN', hθN⟩ :=
    exists_contDiffAt_transition hf (hb.1 k) h0 (hb.2.2.1 k q₀.1 q₀.2 hq₀)
  obtain ⟨V, hV, hVN⟩ := hb.exists_nhds_forall_exists k hq₀ hN'
  have hoff : ∀ᶠ x in 𝓝 (b k q₀), ∀ j, x ∈ band b j → j = k := by
    refine eventually_all.2 fun j => ?_
    by_cases hj : j = k
    · exact Eventually.of_forall fun _ _ => hj
    · have hn : b k q₀ ∉ band b j := fun h =>
        (hb.pairwise_disjoint_band hj).le_bot ⟨h, ⟨q₀, ⟨mem_univ _, abs_le.1 hq₀⟩, rfl⟩⟩
      filter_upwards [(hb.isCompact_band j).isClosed.isOpen_compl.mem_nhds hn] with x hx h
      exact absurd h hx
  have hs : UniqueDiffOn ℝ (univ ×ˢ Icc (-1) 1 : Set (ℝ × ℝ)) :=
    uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (by norm_num))
  have hmem : p₀ ∈ (univ ×ˢ Icc (-1) 1 : Set (ℝ × ℝ)) := ⟨mem_univ _, abs_le.1 hp₀⟩
  have hev : f =ᶠ[𝓝[univ ×ˢ Icc (-1) 1] p₀] b k ∘ θ := by
    have hfV : ∀ᶠ p in 𝓝 p₀, f p ∈ V ∧ ∀ j, f p ∈ band b j → j = k :=
      hf.continuous.continuousAt.eventually (h0 ▸ (Filter.inter_mem hV hoff))
    filter_upwards [mem_nhdsWithin_of_mem_nhds hfV, self_mem_nhdsWithin] with p hp hps
    obtain ⟨j, s, t, ht, hj⟩ := hfb p (abs_le.2 hps.2)
    have hband : f p ∈ band b j := ⟨(s, t), ⟨mem_univ _, abs_le.1 ht⟩, hj⟩
    obtain rfl := hp.2 j hband
    obtain ⟨q, hq, -, hqf⟩ := hVN (f p) hp.1 hband
    rw [Function.comp_apply, hθN p q hq hqf, hqf]
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (b k) (θ p₀) := (hb.1 k).mdifferentiableAt (by simp)
  have hθd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) θ p₀ :=
    (hθ.differentiableAt (by simp)).mdifferentiableAt
  have h1 := hev.mfderivWithin_eq (I := 𝓘(ℝ, ℝ × ℝ)) (I' := I) (hev.self_of_nhdsWithin hmem)
  rw [mfderivWithin_eq_mfderiv (hs.uniqueMDiffOn _ hmem) (hf.mdifferentiableAt (by simp)),
    mfderivWithin_eq_mfderiv (hs.uniqueMDiffOn _ hmem) (hd.comp p₀ hθd),
    mfderiv_comp p₀ hd hθd, hθ0] at h1
  exact ⟨mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) θ p₀ v, congrArg (fun L : ℝ × ℝ →L[ℝ] E => L v) h1⟩

end Tangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] [T2Space S] {n : ℕ} {y : Fin n → ℝ → S} {η : Fin n → ℝ → ℝ} {r : ℝ}

/-- **The strands over a transverse double point are further apart than the width of the bands**,
if vertical bands over closed curves sweep out a subset of disjoint embedded bands. -/
theorem IsBandFamily.two_mul_lt_abs_sub_of_verticalBand {m : ℕ} {b : Fin m → ℝ × ℝ → S × ℝ}
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) (hr : 0 < r)
    (hy : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (y i)) (hη : ∀ i, ContDiff ℝ ∞ (η i))
    (h : bandSet (fun i => verticalBand (y i) (η i) r) ⊆ bandSet b) {i j : Fin n} {s t : ℝ}
    (e : y i s = y j t)
    (hlin : LinearIndependent ℝ (![mfderiv 𝓘(ℝ, ℝ) I (y i) s (1 : ℝ),
      mfderiv 𝓘(ℝ, ℝ) I (y j) t (1 : ℝ)] : Fin 2 → E)) :
    2 * r < |η i s - η j t| := by
  by_contra hle
  rw [not_lt] at hle
  set σ : ℝ := (η j t - η i s) / (2 * r) with hσ
  have hσ1 : |σ| ≤ 1 := by
    rw [hσ, abs_div, abs_of_pos (by positivity : 0 < 2 * r), abs_sub_comm]
    exact div_le_one_of_le₀ hle (by positivity)
  have hmem : ∀ k (p : ℝ × ℝ), |p.2| ≤ 1 → verticalBand (y k) (η k) r p ∈ bandSet b :=
    fun k p hp => h ⟨k, p.1, p.2, hp, rfl⟩
  have hx : verticalBand (y i) (η i) r (s, σ) = verticalBand (y j) (η j) r (t, -σ) := by
    refine Prod.ext e ?_
    simp only [verticalBand_apply, hσ]
    field_simp
    ring
  obtain ⟨k, s', t', ht', hq⟩ := hmem i (s, σ) hσ1
  have hi := hb.exists_mfderiv_eq (contMDiff_verticalBand (hy i) (hη i) r) (hmem i)
    (p₀ := (s, σ)) (q₀ := (s', t')) hσ1 ht' hq.symm
  have hj := hb.exists_mfderiv_eq (contMDiff_verticalBand (hy j) (hη j) r) (hmem j)
    (p₀ := (t, -σ)) (q₀ := (s', t')) (by rwa [abs_neg]) ht' (hx.symm.trans hq.symm)
  obtain ⟨w₁, h₁⟩ := hi (1, 0)
  obtain ⟨w₂, h₂⟩ := hj (1, 0)
  obtain ⟨w₃, h₃⟩ := hi (0, 1)
  rw [mfderiv_verticalBand r ((hy _).mdifferentiableAt (by simp))
    ((hη _).differentiable (by simp) _)] at h₁ h₂ h₃
  have hev : ∀ (A : ℝ →L[ℝ] E) (d : ℝ) (v : ℝ × ℝ),
      (A.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (d • ContinuousLinearMap.fst ℝ ℝ ℝ +
        r • ContinuousLinearMap.snd ℝ ℝ ℝ) v = (A v.1, d * v.1 + r * v.2) := fun _ _ _ => rfl
  exact not_exists_plane_mem (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (b k) (s', t')) hr.ne' hlin
    (a := deriv (η i) s) (b := deriv (η j) t)
    (h₁.symm.trans ((hev _ _ _).trans (Prod.ext rfl (by simp))))
    (h₂.symm.trans ((hev _ _ _).trans (Prod.ext rfl (by simp))))
    (h₃.symm.trans ((hev _ _ _).trans (Prod.ext (map_zero _) (by simp))))

omit [IsManifold I ∞ S] [T2Space S] in
/-- A tangle of vertical bands over interior points lies in the interior. -/
theorem StatedTangle.isInteriorPoint_of_verticalBand {X : Set S} {L : Type*}
    {T : StatedTangle I X L} (hint : ∀ i t, I.IsInteriorPoint (y i t))
    (hT : T.1.1 = bandSet fun i => verticalBand (y i) (η i) r) :
    ∀ p ∈ T.1.1, (I.prod 𝓘(ℝ, ℝ)).IsInteriorPoint p := by
  intro p hp
  rw [hT] at hp
  obtain ⟨i, s, t, -, rfl⟩ := hp
  exact isInteriorPoint_prod_real_iff.2 (hint i s)

/-- **In a link of vertical bands over closed curves the strands over a transverse double point are
further apart than the width of the bands.** -/
theorem StatedTangle.two_mul_lt_abs_sub {X : Set S} {L : Type*} {T : StatedTangle I X L}
    (hr : 0 < r) (hy : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (y i)) (hint : ∀ i t, I.IsInteriorPoint (y i t))
    (hη : ∀ i, ContDiff ℝ ∞ (η i)) (hT : T.1.1 = bandSet fun i => verticalBand (y i) (η i) r)
    {i j : Fin n} {s t : ℝ} (e : y i s = y j t)
    (hlin : LinearIndependent ℝ (![mfderiv 𝓘(ℝ, ℝ) I (y i) s (1 : ℝ),
      mfderiv 𝓘(ℝ, ℝ) I (y j) t (1 : ℝ)] : Fin 2 → E)) :
    2 * r < |η i s - η j t| := by
  obtain ⟨m, k, c, a, σ, hca, hB, -⟩ := T.2
  have hk : k = 0 := by
    by_contra hk
    let j₀ : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨by simp, by simp⟩
    have hmem : a j₀ (0, 0) ∈ T.1.1 := hB ▸ Or.inr (mem_iUnion.2 ⟨j₀, _, h0, rfl⟩)
    exact ((I.prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (T.isInteriorPoint_of_verticalBand hint hT _ hmem)
      ((hca.1.2.2.2.2.1 j₀ _ h0).2 (Or.inl rfl))
  subst hk
  rw [bandSystemSet_fin_zero_right] at hB
  exact hca.1.1.two_mul_lt_abs_sub_of_verticalBand hr hy hη (hT ▸ hB.le) e hlin

/-- **The upper strands determine a link up to isotopy.**  Two links of vertical bands over the same
closed curves, with transverse double points only, are isotopic if at every double point the same
strand is the upper one. -/
theorem StatedTangle.isotopicB_of_heights {X : Set S} {L : Type*} {T T' : StatedTangle I X L}
    {η' : Fin n → ℝ → ℝ} {r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hy : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (y i)) (hyp : ∀ i, Function.Periodic (y i) 1)
    (himm : ∀ i t, mfderiv 𝓘(ℝ, ℝ) I (y i) t ≠ 0) (hint : ∀ i t, I.IsInteriorPoint (y i t))
    (hdouble : ∀ i s j t, y i s = y j t → (i = j ∧ ∃ k : ℤ, t = s + k) ∨
      LinearIndependent ℝ (![mfderiv 𝓘(ℝ, ℝ) I (y i) s (1 : ℝ),
        mfderiv 𝓘(ℝ, ℝ) I (y j) t (1 : ℝ)] : Fin 2 → E))
    (hη : ∀ i, ContDiff ℝ ∞ (η i)) (hηp : ∀ i, Function.Periodic (η i) 1)
    (hη' : ∀ i, ContDiff ℝ ∞ (η' i)) (hηp' : ∀ i, Function.Periodic (η' i) 1)
    (hT : T.1.1 = bandSet fun i => verticalBand (y i) (η i) r)
    (hT' : T'.1.1 = bandSet fun i => verticalBand (y i) (η' i) r')
    (hord : ∀ i s j t, y i s = y j t → η i s < η j t → η' i s < η' j t) : T.IsotopicB T' := by
  have h0 := T.ends_eq_empty_of_isInteriorPoint (T.isInteriorPoint_of_verticalBand hint hT)
  have h0' := T'.ends_eq_empty_of_isInteriorPoint (T'.isInteriorPoint_of_verticalBand hint hT')
  let c : ℝ → Fin n → ℝ × ℝ → S × ℝ := fun u i =>
    verticalBand (y i) (fun t => (1 - u) * η i t + u * η' i t) ((1 - u) * r + u * r')
  have hsm : IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) c (fun _ (j : Fin 0) => j.elim0) := by
    refine ⟨fun i => ?_, fun j => j.elim0⟩
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => y i p.2.1 :=
      (hy i).comp (contMDiff_iff_contDiff.2 (by fun_prop))
    have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × ℝ × ℝ =>
        (1 - p.1) * η i p.2.1 + p.1 * η' i p.2.1 + ((1 - p.1) * r + p.1 * r') * p.2.2 := by
      have := hη i
      have := hη' i
      exact contMDiff_iff_contDiff.2 (by fun_prop)
    exact h1.prodMk h2
  have hfam : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (c u) := by
    rintro u ⟨hu0, hu1⟩
    have hpos : 0 < (1 - u) * r + u * r' := by
      rcases hu0.eq_or_lt with rfl | hu
      · simpa using hr
      · have := mul_pos hu hr'
        have := mul_nonneg (sub_nonneg.2 hu1) hr.le
        linarith
    refine isBandFamily_verticalBand (γ := y)
      (h := fun i t => (1 - u) * η i t + u * η' i t) (r := fun _ => (1 - u) * r + u * r')
      (fun _ => hpos) hy (fun i => ?_) hyp (fun i t => ?_) himm (fun i j s t e => ?_) hint
    · have := hη i
      have := hη' i
      fun_prop
    · simp only [hηp i t, hηp' i t]
    · by_cases hsame : i = j ∧ ∃ k : ℤ, t = s + k
      · exact Or.inl hsame
      · refine Or.inr ?_
        have hlin := (hdouble i s j t e).resolve_left hsame
        have h1 := T.two_mul_lt_abs_sub hr hy hint hη hT e hlin
        have h2 := T'.two_mul_lt_abs_sub hr' hy hint hη' hT' e hlin
        rcases lt_trichotomy (η i s) (η j t) with h | h | h
        · have h' := hord i s j t e h
          rw [abs_of_neg (sub_neg.2 h)] at h1
          rw [abs_of_neg (sub_neg.2 h')] at h2
          rw [abs_sub_comm]
          refine lt_of_lt_of_le ?_ (le_abs_self _)
          rcases hu0.eq_or_lt with rfl | hu
          · linarith
          · nlinarith [mul_lt_mul_of_pos_left h2 hu,
              mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 hu1)]
        · rw [h, sub_self, abs_zero] at h1
          linarith
        · have h' := hord j t i s e.symm h
          rw [abs_of_pos (sub_pos.2 h)] at h1
          rw [abs_of_pos (sub_pos.2 h')] at h2
          refine lt_of_lt_of_le ?_ (le_abs_self _)
          rcases hu0.eq_or_lt with rfl | hu
          · linarith
          · nlinarith [mul_lt_mul_of_pos_left h2 hu,
              mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 hu1)]
  refine ⟨n, 0, c, fun _ j => j.elim0, fun j => j.elim0, hsm,
    fun u hu => isTangleParam_of_isBandFamily (hfam u hu) _, ?_, ?_⟩
  · refine Prod.ext ?_ (funext fun l => (h0 l).trans (bandEnds_fin_zero _ _ l).symm)
    rw [hT]
    simp [c, bandSystemSet_fin_zero_right]
  · refine Prod.ext ?_ (funext fun l => (h0' l).trans (bandEnds_fin_zero _ _ l).symm)
    rw [hT']
    simp [c, bandSystemSet_fin_zero_right]

end Skein
