/-
Surfaces of a local theory that are cones outside a ball, closed off at a sphere.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.ConicalShell
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.SliceSpan
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Levels
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Stretching

/-!
# Surfaces that are cones outside a ball

Let a surface of a local theory be a cone outside a ball, in some coordinates of `Ω`.  It meets a
large sphere in disjoint circles, and these may be closed off by lids.  So the class of each surface
that agrees with the given one outside the ball is a combination of those of surfaces that consist
of the outer part of the cone, of these lids, and of spheres.

## Main definitions

* `ComparisonTheorems.WehrliEmbedded.IsConeOff w R C`: outside a ball the set `C` is a cone.

## Main results

* `IsConeOff.exists_circles`: the circles in a sphere.
* `LocalTheory.exists_lidded`: the surfaces closed off by lids.
-/

open Set Function Jordan
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

open FurtherNotions.AnnularCobordism hiding IsProductNear AgreeBelow

/-- Outside the ball of radius `R` the set `C` is a cone without the points in the direction `w`. -/
structure IsConeOff (w : ℂ) (R : ℝ) (C : Set (ℂ × ℝ)) : Prop where
  smul_mem_iff : ∀ (q : ℂ × ℝ) (a : ℝ), R ^ 2 ≤ normSq q → 1 ≤ a → (a • q ∈ C ↔ q ∈ C)
  notMem : ∀ a, R ≤ a → a • (w, (0 : ℝ)) ∉ C

variable {w : ℂ} {R R' : ℝ} {C : Set (ℂ × ℝ)}

/-- The Euclidean balls of space are compact. -/
theorem isCompact_normSq_le (r : ℝ) : IsCompact {q | normSq q ≤ r} := by
  refine (isCompact_closedBall (0 : ℂ × ℝ) √r).of_isClosed_subset
    (isClosed_le contDiff_normSq.continuous continuous_const) fun q hq => ?_
  have h1 : ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ r := hq
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
  exact ⟨Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg q.2]),
    Real.le_sqrt_of_sq_le (by rw [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg ‖q.1‖])⟩

/-- The points of different spheres with the same coordinates lie on the same ray. -/
theorem shell_eq_smul (z : ℂ) (s t : ℝ) :
    shell w R (z, s) = Real.exp (t - s) • shell w R (z, t) := by
  rw [shell, shell, smul_smul]
  congr 1
  rw [sub_eq_neg_add, Real.exp_add, Real.exp_neg t]
  field_simp

namespace IsConeOff

/-- The part of a cone in the spheres does not depend on the radius. -/
theorem shell_mem_iff (h : IsConeOff w R C) (hw : ‖w‖ = 1) (hR : 0 < R) {s t : ℝ}
    (hs : R ≤ R' * Real.exp (-s)) (ht : R ≤ R' * Real.exp (-t)) (z : ℂ) :
    shell w R' (z, s) ∈ C ↔ shell w R' (z, t) ∈ C := by
  wlog hst : s ≤ t generalizing s t
  · exact (this ht hs (le_of_not_ge hst)).symm
  rw [shell_eq_smul z s t]
  refine h.smul_mem_iff _ _ ?_ (Real.one_le_exp (sub_nonneg.2 hst))
  rw [normSq_shell hw]
  exact pow_le_pow_left₀ hR.le ht 2

/-- Outside the ball the points of the cone are points of the spheres. -/
theorem shell_shellInv (h : IsConeOff w R C) (hw : ‖w‖ = 1) (hR : 0 < R) (hR' : 0 < R')
    {q : ℂ × ℝ} (hq : q ∈ C) (hqR : R ^ 2 ≤ normSq q) : shell w R' (shellInv w R' q) = q := by
  refine WehrliEmbedded.shell_shellInv hw hR' (lt_of_not_ge fun hle => ?_)
  set N := √(normSq q)
  have hN : N ^ 2 = normSq q := Real.sq_sqrt (normSq_nonneg q)
  have hRN : R ≤ N := Real.le_sqrt_of_sq_le hqR
  have h1 : normSq (q - N • (w, (0 : ℝ))) =
      normSq q - 2 * N * (q.1 * starRingEnd ℂ w).re + N ^ 2 := by
    have h2 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h3 : w.re ^ 2 + w.im ^ 2 = 1 := by rw [← h2, hw, one_pow]
    simp only [normSq, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_zero,
      sub_zero, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    linear_combination N ^ 2 * h3
  have h2 : normSq (q - N • (w, (0 : ℝ))) = 0 := by
    refine le_antisymm ?_ (normSq_nonneg _)
    rw [h1, ← hN]
    nlinarith
  rw [sub_eq_zero.1 (normSq_eq_zero.1 h2)] at hq
  exact h.notMem N hRN hq

/-- **The circles of a cone.**  A smooth surface that is a cone outside a ball meets a larger sphere
in finitely many disjoint smooth circles. -/
theorem exists_circles (h : IsConeOff w R C) (hw : ‖w‖ = 1) (hR : 0 < R) (hC : IsClosed C)
    (hs : ∀ p ∈ C, IsSurfaceAt C p) :
    ∃ 𝒞 : Set (Set ℂ), 𝒞.Finite ∧ 𝒞.PairwiseDisjoint id ∧ (∀ K ∈ 𝒞, IsSmoothCircle K) ∧
      ∀ z s, s ≤ 1 → (shell w (R * Real.exp 1) (z, s) ∈ C ↔ z ∈ ⋃₀ 𝒞) := by
  set R' := R * Real.exp 1
  have hR' : 0 < R' := by positivity
  have hle : ∀ s ≤ (1 : ℝ), R ≤ R' * Real.exp (-s) := fun s hs => by
    rw [mul_assoc, ← Real.exp_add]
    exact le_mul_of_one_le_right hR.le (Real.one_le_exp (by linarith))
  have hRR : R ≤ R' := by simpa using hle 0 zero_le_one
  set X : Set ℂ := {z | shell w R' (z, 0) ∈ C}
  have hmem : ∀ z s, s ≤ 1 → (shell w R' (z, s) ∈ C ↔ z ∈ X) := fun z s hs =>
    h.shell_mem_iff hw hR (hle s hs) (hle 0 zero_le_one) z
  have hX : IsCompact X := by
    have h1 : IsCompact ({q | normSq q ≤ R' ^ 2} ∩ (C ∩ {q | normSq q = R' ^ 2})) :=
      (isCompact_normSq_le _).inter_right (hC.inter (isClosed_eq contDiff_normSq.continuous
        continuous_const))
    have h2 := (isWindow_shell hw hR').isOpenEmbedding.isInducing.isCompact_preimage_iff
      (K := {q | normSq q ≤ R' ^ 2} ∩ (C ∩ {q | normSq q = R' ^ 2})) fun q hq =>
        ⟨_, h.shell_shellInv hw hR hR' hq.2.1 (hq.2.2.symm ▸ pow_le_pow_left₀ hR.le hRR 2)⟩
    convert (h2.2 h1).image continuous_fst
    ext z
    constructor
    · intro hz
      have h3 : normSq (shell w R' (z, 0)) = R' ^ 2 := by simp [normSq_shell hw]
      exact ⟨(z, 0), ⟨h3.le, hz, h3⟩, rfl⟩
    · rintro ⟨⟨z, s⟩, ⟨-, hq, h3⟩, rfl⟩
      rw [mem_ofPred_eq, normSq_shell hw, sq_eq_sq₀ (by positivity) hR'.le] at h3
      have h4 : Real.exp (-s) = 1 := by
        refine mul_left_cancel₀ hR'.ne' ?_
        rw [mul_one]
        exact h3
      have h5 : s = 0 := by simpa using h4
      rwa [h5] at hq
  have hXs : ∀ z ∈ X, PlaneCurve.IsCurveAt X z := fun z hz => by
    refine isCurveAt_of_isSurfaceAt (p := (z, 0)) hz ?_
    have h1 := isWindow_shell hw hR'
    refine ((hs _ hz).preimage isOpen_univ (mem_univ _) h1.contDiff.contDiffOn
      (h1.bijective_fderiv _).2).congr (V := {q | q.2 < 1})
      (isOpen_lt continuous_snd continuous_const) (by norm_num) fun q hq => ?_
    rw [mem_preimage, hmem q.1 q.2 (le_of_lt hq)]
    simp
  obtain ⟨𝒞, hf, hU, hd, hc⟩ := PlaneCurve.exists_circles hX hXs
  exact ⟨𝒞, hf, hd, hc, hU ▸ hmem⟩

end IsConeOff

namespace LocalTheory

variable {Ω : Set (ℂ × ℝ)} {S V : Type*} [AddCommGroup V] (L : LocalTheory Ω S V)

/-- **Closing a cone off.**  Let the surface `W₀` be a cone outside a ball, in the coordinates `f`
of `Ω`.  There are disjoint lids in a larger sphere, and surfaces that consist of the outer part of
the cone and of the lids, with dots on any of these, such that the class of every surface that
agrees with `W₀` outside the ball is a combination of those of such surfaces with spheres added. -/
theorem exists_lidded {f : ℂ × ℝ → ℂ × ℝ} (hf : IsWindow Ω f)
    {τ : S → ℕ → S} (hτ : ∀ (E W : S) (b : ℂ × ℝ → ℂ × ℝ), IsWindow Ω b →
      IsCompact (b ⁻¹' L.carrier W) → L.LooksLike b ∅ ∅ E → L.AgreeOff b W E →
        L.cls W ∈ AddSubgroup.closure (range fun n => L.cls (τ E n)))
    (hw : ‖w‖ = 1) (hR : 0 < R) {W₀ : S} (h : IsConeOff w R (f ⁻¹' L.carrier W₀))
    (hdots : L.dots W₀ ⊆ f '' {q | normSq q ≤ R ^ 2}) :
    ∃ (𝒞 : Set (Set ℂ)) (D : Set ℂ → Set (ℂ × ℝ)) (x : Set ℂ → ℂ × ℝ) (E : Set (Set ℂ) → S),
      𝒞.Finite ∧ (∀ K ∈ 𝒞, IsLid K 1 (D K) ∧ x K ∈ D K) ∧ 𝒞.PairwiseDisjoint D ∧
      (∀ z s, s ≤ 1 → (f (shell w (R * Real.exp 1) (z, s)) ∈ L.carrier W₀ ↔ z ∈ ⋃₀ 𝒞)) ∧
      (∀ 𝒟 ⊆ 𝒞, L.carrier (E 𝒟) = L.carrier W₀ \ f '' {q | normSq q < (R * Real.exp 2) ^ 2} ∪
          (f ∘ shell w (R * Real.exp 1)) '' ⋃ K ∈ 𝒞, D K ∧
        L.dots (E 𝒟) = (f ∘ shell w (R * Real.exp 1)) '' (x '' 𝒟)) ∧
      ∀ W, (∀ p ∉ f '' {q | normSq q ≤ R ^ 2},
          (p ∈ L.carrier W ↔ p ∈ L.carrier W₀) ∧ (p ∈ L.dots W ↔ p ∈ L.dots W₀)) →
        L.cls W ∈ AddSubgroup.closure {v | ∃ 𝒟 ⊆ 𝒞, ∃ n, L.cls (τ (E 𝒟) n) = v} := by
  have hfc := hf.contDiff.continuous
  obtain ⟨𝒞, h𝒞, hd, hs, hmem⟩ := h.exists_circles hw hR ((L.isClosed W₀).preimage hfc) fun p hp =>
    (L.isSurfaceAt W₀ _ hp (hf.range_subset (mem_range_self p))).preimage isOpen_univ (mem_univ _)
      hf.contDiff.contDiffOn (hf.bijective_fderiv p).2
  set R' := R * Real.exp 1 with hR'R
  have hR' : 0 < R' := by positivity
  have hRR : R < R' := lt_mul_of_one_lt_right hR (by simp)
  have hRR' : R' < R * Real.exp 2 := mul_lt_mul_of_pos_left (by simp) hR
  have hshell := isWindow_shell hw hR'
  -- the spheres with the heights `0`, `1` and `-1`
  have hle : ∀ {r s : ℝ} (q : ℂ × ℝ), R' * Real.exp (-s) = r →
      (normSq (shell w R' q) ≤ r ^ 2 ↔ s ≤ q.2) := fun q h => h ▸ normSq_shell_le_iff hw hR'
  have hlt : ∀ {r s : ℝ} (q : ℂ × ℝ), R' * Real.exp (-s) = r →
      (normSq (shell w R' q) < r ^ 2 ↔ s < q.2) := fun q h => h ▸ normSq_shell_lt_iff hw hR'
  have h0 : R' * Real.exp (-0) = R' := by simp
  have h1 : R' * Real.exp (-1) = R := by rw [hR'R, mul_assoc, ← Real.exp_add]; simp
  have h2 : R' * Real.exp (- -1) = R * Real.exp 2 := by
    rw [hR'R, mul_assoc, ← Real.exp_add]
    norm_num
  have hb : IsWindow Ω (f ∘ ballMap R') := hf.precomp (isWindow_ballMap hR')
  have hbr : range (f ∘ ballMap R') = f '' {q | normSq q < R' ^ 2} := by
    rw [range_comp, range_ballMap hR']
  have hC : ∀ {q}, f q ∈ L.carrier W₀ → R' ^ 2 ≤ normSq q → shell w R' (shellInv w R' q) = q :=
    fun hq hqR => h.shell_shellInv hw hR hR' hq ((pow_le_pow_left₀ hR.le hRR.le 2).trans hqR)
  have heb : ∀ q, (f ∘ shell w R') q ∈ range (f ∘ ballMap R') ↔ 0 < q.2 := fun q => by
    rw [hbr, comp_apply, hf.injective.mem_set_image, mem_ofPred_eq, hlt q h0]
  have hbB : range (f ∘ ballMap R') ⊆ f '' {q | normSq q ≤ R' ^ 2} := by
    rw [hbr]
    exact image_mono (ofPred_subset_ofPred.2 fun _ => le_of_lt)
  have heB : ∀ q, (f ∘ shell w R') q ∈ f '' {q | normSq q ≤ R' ^ 2} → 0 ≤ q.2 := fun q hq => by
    rwa [comp_apply, hf.injective.mem_set_image, mem_ofPred_eq, hle q h0] at hq
  have hprod : L.IsProductNear (f ∘ shell w R') (⋃₀ 𝒞) 1 W₀ := fun z s hs => by
    refine ⟨hmem z s (abs_lt.1 hs).2.le, fun h3 => ?_⟩
    have h4 := hdots h3
    rw [comp_apply, hf.injective.mem_set_image, mem_ofPred_eq, hle _ h1] at h4
    exact h4.not_gt (abs_lt.1 hs).2
  have hBW : ∀ p ∈ f '' {q | normSq q ≤ R' ^ 2}, p ∈ L.carrier W₀ →
      p ∈ range (f ∘ ballMap R') ∨ p ∈ (f ∘ shell w R') '' {q | q.2 = 0} := by
    rintro _ ⟨q, hq, rfl⟩ hqW
    rw [hbr, hf.injective.mem_set_image, mem_ofPred_eq]
    refine (lt_or_eq_of_le (mem_ofPred_eq.mp hq)).imp_right fun h3 => ⟨shellInv w R' q, ?_, ?_⟩
    · have h4 := hC hqW h3.ge
      have h5 := hle (shellInv w R' q) h0
      have h6 := hlt (shellInv w R' q) h0
      rw [h4] at h5 h6
      exact le_antisymm (not_lt.1 fun h7 => (h6.2 h7).ne h3) (h5.1 h3.le)
    · rw [comp_apply, hC hqW h3.ge]
  obtain ⟨D, x, E, hDx, hDd, hE, hW⟩ := L.exists_closedOff (hf.precomp hshell) hb heb
    ((isCompact_normSq_le (R' ^ 2)).image hfc) hbB heB hτ h𝒞 hd hs one_pos hprod hBW
  refine ⟨𝒞, D, x, E, h𝒞, hDx, hDd, hmem, fun 𝒟 h𝒟 => ?_, fun W hWW => hW W fun p hp => ?_⟩
  · obtain ⟨h3, h4⟩ := hE 𝒟 h𝒟
    rw [h3, h4]
    constructor
    · congr 1
      ext p
      refine and_congr_right fun hp => not_congr ⟨?_, ?_⟩
      · rintro (hp | ⟨q, hq, rfl⟩)
        · rw [hbr] at hp
          obtain ⟨q, hq, rfl⟩ := hp
          exact mem_image_of_mem f (lt_trans hq (pow_lt_pow_left₀ hRR' hR'.le two_ne_zero))
        · exact mem_image_of_mem f ((hlt q h2).2 hq)
      · rintro ⟨q, hq, rfl⟩
        rw [hbr]
        by_cases h5 : normSq q < R' ^ 2
        · exact Or.inl (mem_image_of_mem f h5)
        · have h6 := hC hp (not_lt.1 h5)
          refine Or.inr ⟨shellInv w R' q, (hlt _ h2).1 ?_, by rw [comp_apply, h6]⟩
          rwa [h6]
    · have h5 : L.dots W₀ ⊆ range (f ∘ ballMap R') := by
        rw [hbr]
        exact hdots.trans (image_mono (ofPred_subset_ofPred.2 fun q hq =>
          hq.trans_lt (pow_lt_pow_left₀ hRR hR.le two_ne_zero)))
      rw [sdiff_eq_empty.2 (h5.trans subset_union_left), empty_union]
  · refine hWW p ?_
    rintro ⟨q, hq, rfl⟩
    rcases hp with hp | ⟨q', hq', hqq⟩
    · rw [hbr, hf.injective.mem_set_image] at hp
      exact hp (lt_of_le_of_lt hq (pow_lt_pow_left₀ hRR hR.le two_ne_zero))
    · rw [← hf.injective hqq, mem_ofPred_eq, hle _ h1] at hq
      exact hq.not_gt hq'

end LocalTheory

end ComparisonTheorems.WehrliEmbedded
