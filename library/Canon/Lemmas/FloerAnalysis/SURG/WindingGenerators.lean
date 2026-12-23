/-
The generators of the winding diagram and their label classes.
-/
import Canon.Lemmas.FloerAnalysis.SURG.SurgeryLabel
import Canon.Lemmas.FloerAnalysis.SURG.WindingCrossings

/-!
# The label classes of the winding diagram

The family `β` has the meridian `β μ` as the core of a band, and `γ` has a longitude in its place
and curves with the same crossings with `α` elsewhere.  Winding the longitude `a + b + 1` times
gives the surgered diagram.  A generator with its crossing on the winding curve in the band is a
generator of `(α, β)` with a number of full turns `k ≤ a + b`; the others are generators of
`(α, γ)` and have labels that do not depend on `a` and `b`.  So for `t` small against `a` and `b`
the class of the residue `C - a - t` has exactly one generator over each generator of `(α, β)`,
the one with `k - a` the turns of the latter plus `t`.

## Main definitions

* `FloerAnalysis.Surgery.IsWindingData`: the diagrams and the lifts.
* `FloerAnalysis.Surgery.windingFamily`: the family with the winding curve.
* `FloerAnalysis.Surgery.windingTuple`: the generator over a generator with `k` turns.

## Main results

* `FloerAnalysis.Surgery.IsWindingData.isCrossingTuple_iff`: the generators.
* `FloerAnalysis.Surgery.IsWindingData.exists_label`: their labels.
* `FloerAnalysis.Surgery.IsWindingData.bijOn_class`: the classes far from the ends.
* `FloerAnalysis.Surgery.IsWindingData.exists_classEquiv`: the same for points of the tori.
-/

open scoped Manifold ContDiff Real
open FloerAnalysis.Isotopy (IsBand)
open Set Function Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.Surgery

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- The family with the longitude `γ μ` replaced by the winding curve. -/
def windingFamily (G : ℝ × ℝ → S) (γ : Fin d → Circle → S) (μ : Fin d) (δ ε : ℝ) (a b : ℕ) :
    Fin d → Circle → S :=
  update γ μ (windingCurve G (γ μ) δ ε a b)

/-- The turns of the lifts at a tuple of the meridian family, read on the core in the period left
of `s₀`. -/
def baseTurns (s₀ : ℝ) (μ : Fin d) (Hb : Fin d → ℝ → ℝ) (σ : Fin d → Circle) : ℤ :=
  turns (Hb μ) (coreLevel s₀ (σ μ)) +
    ∑ j ∈ Finset.univ.erase μ, turns (Hb j) (Complex.arg (σ j))

/-- The turns of the lifts at a tuple of the longitude family. -/
def longTurns (H : Fin d → ℝ → ℝ) (τ : Fin d → Circle) : ℤ :=
  ∑ j, turns (H j) (Complex.arg (τ j))

/-- The label of a tuple of the winding family modulo `a + b + 1`. -/
def windingLabel (a b : ℕ) (μ : Fin d) (H : Fin d → ℝ → ℝ) (Hw : ℝ → ℝ) (τ : Fin d → Circle) :
    ZMod (a + b + 1) :=
  ∑ j, turnLabel (a + b + 1) (update H μ Hw j) (τ j)

/-- The tuple of the winding family over `σ` with `k` full turns in the band. -/
def windingTuple (e : Fin d → Circle → Circle) (μ : Fin d) (δ ε : ℝ) (a b : ℕ) (s₀ : ℝ)
    (σ : Fin d → Circle) (k : ℕ) : Fin d → Circle :=
  update (fun j => e j (σ j)) μ
    (Circle.exp (bandAngle δ ε a b s₀ (coreLevel s₀ (σ μ) - 2 * π * k)))

/-- The data of a winding diagram before the winding: the family `α` meets the band in radii, the
core is the meridian `β μ`, the longitude `γ μ` crosses the band in another radius, the other
curves of `β` and `γ` meet `α` in corresponding points with equal turns of the lifts of `f`, and
all lifts along `γ` have degree `0`. -/
structure IsWindingData (G : ℝ × ℝ → S) (α β γ : Fin d → Circle → S) (L : Fin d → Set ℝ)
    (μ : Fin d) (s₀ : ℝ) (e : Fin d → Circle → Circle) (f : C(S, Circle))
    (Hb H : Fin d → ℝ → ℝ) : Prop where
  isBand : IsBand G
  isRadial : IsRadialFamily G α L
  disjoint : Pairwise (Disjoint on (range ∘ α))
  isRadius : IsBandRadius G (γ μ) s₀
  notMem_level : ∀ i, s₀ ∉ L i
  meridian : ∀ s, β μ (Circle.exp s) = G (s, 0)
  apply_one : ∀ i u, f (α i u) = 1
  isLift_meridian : IsCircleLift f (β μ) (Hb μ)
  degree_meridian : ∀ s, Hb μ (s + 2 * π) = Hb μ s + 2 * π
  isLift : ∀ j, IsCircleLift f (γ j) (H j)
  degree_zero : ∀ j θ, H j (θ + 2 * π) = H j θ
  bijOn : ∀ j, j ≠ μ → ∀ i,
    BijOn (e j) {u | β j u ∈ range (α i)} {u | γ j u ∈ range (α i)}
  turns_eq : ∀ j, j ≠ μ → ∀ i u, β j u ∈ range (α i) →
    turns (H j) (Complex.arg (e j u)) = turns (Hb j) (Complex.arg u)

namespace IsWindingData

variable {G : ℝ × ℝ → S} {α β γ : Fin d → Circle → S} {L : Fin d → Set ℝ} {μ : Fin d} {s₀ : ℝ}
  {e : Fin d → Circle → Circle} {f : C(S, Circle)} {Hb H : Fin d → ℝ → ℝ}
  (hW : IsWindingData G α β γ L μ s₀ e f Hb H) {δ ε : ℝ} {a b : ℕ}

include hW

/-- The crossings of the meridian are the levels. -/
theorem meridian_mem_iff (i : Fin d) (u : Circle) :
    β μ u ∈ range (α i) ↔ coreLevel s₀ u ∈ L i := by
  conv_lhs => rw [← exp_coreLevel s₀ u, hW.meridian]
  exact hW.isRadial.mem_iff i (_, 0) (by simp)

/-- Their levels lie inside the period. -/
theorem coreLevel_mem_Ioo {i : Fin d} {u : Circle} (h : β μ u ∈ range (α i)) :
    coreLevel s₀ u ∈ Ioo (s₀ - 2 * π) s₀ :=
  hW.isRadial.mem_Ioo hW.isBand (hW.notMem_level i) ((hW.meridian_mem_iff i u).1 h)
    (coreLevel_mem s₀ u)

/-- **The generators of the winding diagram**: a generator of `(α, β)` with a number of full
turns, or a generator of `(α, γ)` off the band. -/
theorem isCrossingTuple_iff (h : IsMiddle δ ε) (hδ : δ < 1) (τ : Fin d → Circle) :
    IsCrossingTuple (range ∘ α) (windingFamily G γ μ δ ε a b) τ ↔
      (∃ σ k, IsCrossingTuple (range ∘ α) β σ ∧ k ≤ a + b ∧
        τ = windingTuple e μ δ ε a b s₀ σ k) ∨
      IsCrossingTuple (range ∘ α) γ τ ∧ ∀ θ : ℝ, |θ| < δ → τ μ ≠ Circle.exp θ := by
  have hmem := fun i u => hW.isRadius.windingCurve_mem_iff_levels hW.isBand (δ := δ) (ε := ε)
    (a := a) (b := b) h hδ hW.isRadial (hW.notMem_level i) u
  constructor
  · rintro ⟨p, hp⟩
    have hμ := hp μ
    rw [windingFamily, update_self, comp_apply, hmem] at hμ
    rcases hμ with ⟨q, k, hqL, hq, hk, hu⟩ | ⟨hne, hμ⟩
    · have hj : ∀ j, j ≠ μ → ∃ u, β j u ∈ range (α (p j)) ∧ e j u = τ j := fun j hj =>
        (hW.bijOn j hj (p j)).surjOn (by simpa [windingFamily, hj] using hp j)
      choose! g hg using hj
      have hlev : coreLevel s₀ (Circle.exp q) = q := coreLevel_exp ⟨hq.1.le, hq.2⟩
      refine Or.inl ⟨update g μ (Circle.exp q), k, ⟨p, fun j => ?_⟩, hk, funext fun j => ?_⟩
      · rcases eq_or_ne j μ with rfl | hne
        · rw [update_self, comp_apply, hW.meridian_mem_iff, hlev]
          exact hqL
        · rw [update_of_ne hne]
          exact (hg j hne).1
      · rcases eq_or_ne j μ with rfl | hne
        · rw [windingTuple, update_self, update_self, hlev]
          exact hu
        · rw [windingTuple, update_of_ne hne, update_of_ne hne]
          exact (hg j hne).2.symm
    · refine Or.inr ⟨⟨p, fun j => ?_⟩, hne⟩
      rcases eq_or_ne j μ with rfl | hj
      · exact hμ
      · simpa [windingFamily, hj] using hp j
  · rintro (⟨σ, k, ⟨p, hp⟩, hk, rfl⟩ | ⟨⟨p, hp⟩, hne⟩)
    · refine ⟨p, fun j => ?_⟩
      rcases eq_or_ne j μ with rfl | hj
      · rw [windingFamily, update_self, windingTuple, update_self, comp_apply, hmem]
        exact Or.inl ⟨_, k, (hW.meridian_mem_iff _ _).1 (hp _), hW.coreLevel_mem_Ioo (hp _), hk,
          rfl⟩
      · rw [windingFamily, update_of_ne hj, windingTuple, update_of_ne hj]
        exact (hW.bijOn j hj (p j)).mapsTo (hp j)
    · refine ⟨p, fun j => ?_⟩
      rcases eq_or_ne j μ with rfl | hj
      · rw [windingFamily, update_self, comp_apply, hmem]
        exact Or.inr ⟨hne, hp _⟩
      · rw [windingFamily, update_of_ne hj]
        exact hp j

/-- The tuples over different generators, or with different turns, differ. -/
theorem windingTuple_inj (h : IsMiddle δ ε) (hδ : δ < 1) {σ σ' : Fin d → Circle}
    (hσ : IsCrossingTuple (range ∘ α) β σ) (hσ' : IsCrossingTuple (range ∘ α) β σ') {k k' : ℕ}
    (hk : k ≤ a + b) (hk' : k' ≤ a + b)
    (he : windingTuple e μ δ ε a b s₀ σ k = windingTuple e μ δ ε a b s₀ σ' k') :
    σ = σ' ∧ k = k' := by
  obtain ⟨p, hp⟩ := hσ
  obtain ⟨p', hp'⟩ := hσ'
  have h1 := congrFun he μ
  simp only [windingTuple, update_self] at h1
  obtain ⟨hb, hs⟩ := h.bandAngle_spec (level_mem_Ioo (a := a) (b := b)
    (hW.coreLevel_mem_Ioo (hp μ)) hk)
  obtain ⟨hb', hs'⟩ := h.bandAngle_spec (level_mem_Ioo (a := a) (b := b)
    (hW.coreLevel_mem_Ioo (hp' μ)) hk')
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
  have hm0 : m = 0 := by
    have hπ := Real.pi_gt_three
    have h2 : (m : ℝ) < 1 := by nlinarith [hb.2, hb'.1]
    have h3 : (-1 : ℝ) < m := by nlinarith [hb.1, hb'.2]
    have : m < 1 := by exact_mod_cast h2
    have : (-1 : ℤ) < m := by exact_mod_cast h3
    omega
  have hlevel : coreLevel s₀ (σ μ) - 2 * π * k = coreLevel s₀ (σ' μ) - 2 * π * k' := by
    rw [← hs, ← hs', hm, hm0, Int.cast_zero, zero_mul, add_zero]
  obtain ⟨hq, rfl⟩ := eq_of_level_eq (coreLevel_mem s₀ _) (coreLevel_mem s₀ _) hlevel
  refine ⟨funext fun j => ?_, rfl⟩
  rcases eq_or_ne j μ with rfl | hj
  · rw [← exp_coreLevel s₀ (σ j), hq, exp_coreLevel]
  · have h2 : e j (σ j) = e j (σ' j) := by simpa [windingTuple, hj] using congrFun he j
    have hpp : p j = p' j := by
      by_contra hne
      have hx := (hW.bijOn j hj _).mapsTo (hp j)
      rw [h2] at hx
      exact disjoint_left.1 (hW.disjoint hne) hx ((hW.bijOn j hj _).mapsTo (hp' j))
    exact (hW.bijOn j hj _).injOn (hp j) (hpp ▸ hp' j) h2

/-- **The labels.**  In the band the label is a constant plus the turns of the generator less
the full turns, off it the turns on the longitude family; neither depends on `a` and `b`. -/
theorem exists_label (h : IsMiddle δ ε) (hδ : δ < 1) :
    ∃ C : ℤ, ∀ (a b : ℕ) {Hw : ℝ → ℝ},
      IsCircleLift f (windingCurve G (γ μ) δ ε a b) Hw → Hw (-δ) = H μ (-δ) →
      (∀ σ k, IsCrossingTuple (range ∘ α) β σ → k ≤ a + b →
        windingLabel a b μ H Hw (windingTuple e μ δ ε a b s₀ σ k) =
          ((C + baseTurns s₀ μ Hb σ - k : ℤ) : ZMod (a + b + 1))) ∧
      ∀ τ, IsCrossingTuple (range ∘ α) γ τ → (∀ θ : ℝ, |θ| < δ → τ μ ≠ Circle.exp θ) →
        windingLabel a b μ H Hw τ = (longTurns H τ : ZMod (a + b + 1)) := by
  have hHmG : ∀ s, Circle.exp (Hb μ s) = f (G (s, 0)) := fun s => by
    rw [hW.isLift_meridian.2, hW.meridian]
  obtain ⟨C, hC⟩ := hW.isRadius.exists_turns_bandAngle hW.isBand h hδ hW.isRadial hW.apply_one
    hW.isLift_meridian.1 hHmG hW.degree_meridian (hW.isLift μ)
  refine ⟨C, fun a b Hw hHw h0 => ?_⟩
  obtain ⟨hout, hdeg⟩ := hW.isRadius.windingLift_outside hW.isBand h hδ hW.isLift_meridian.1
    hHmG hW.degree_meridian (hW.isLift μ) hHw h0 (n := 0)
    (fun θ => by simp [hW.degree_zero μ θ])
  have hN : ((0 - (a + b + 1 : ℤ) : ℤ) : ZMod (a + b + 1)) = 0 := by
    rw [zero_sub, Int.cast_neg, neg_eq_zero]
    exact_mod_cast ZMod.natCast_self (a + b + 1)
  have hsplit : ∀ τ : Fin d → Circle, windingLabel a b μ H Hw τ =
      turnLabel (a + b + 1) Hw (τ μ) +
        ∑ j ∈ Finset.univ.erase μ, (turns (H j) (Complex.arg (τ j)) : ZMod (a + b + 1)) := by
    intro τ
    rw [windingLabel, ← Finset.add_sum_erase _ _ (Finset.mem_univ μ), update_self]
    refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
    rw [update_of_ne (Finset.ne_of_mem_erase hj)]
    rfl
  refine ⟨fun σ k ⟨p, hp⟩ hk => ?_, fun τ ⟨p, hp⟩ hne => ?_⟩
  · have hk' := hC a b hHw h0 ((hW.meridian_mem_iff _ _).1 (hp μ))
      (hW.coreLevel_mem_Ioo (hp μ)) hk
    rw [hsplit, windingTuple, update_self, turnLabel_exp hdeg hN hk', baseTurns]
    push_cast
    rw [Finset.sum_congr rfl fun j hj => by
      rw [update_of_ne (Finset.ne_of_mem_erase hj),
        hW.turns_eq j (Finset.ne_of_mem_erase hj) _ _ (hp j)]]
    ring
  · set θ := toIcoMod Real.two_pi_pos δ (Complex.arg (τ μ : ℂ)) with hθ
    have hmod := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos δ (Complex.arg (τ μ : ℂ))
    rw [zsmul_eq_mul, ← hθ] at hmod
    have hu : Circle.exp θ = τ μ := by
      conv_rhs => rw [← Circle.exp_arg (τ μ), ← hmod, Circle.exp_add, Circle.exp_int_mul_two_pi,
        mul_one]
    have hmem := toIcoMod_mem_Ico Real.two_pi_pos δ (Complex.arg (τ μ : ℂ))
    rw [← hθ] at hmem
    have hθ2 : θ ≤ 2 * π - δ := by
      by_contra! hlt
      refine hne (θ - 2 * π) (abs_lt.2 ⟨by linarith, by linarith [hmem.2]⟩) ?_
      rw [← hu, Circle.exp_sub_two_pi]
    obtain ⟨s, hs⟩ := hp μ
    obtain ⟨m, hm⟩ := (hW.isLift μ).exists_eq_int_mul (θ := θ)
      (by rw [hu, ← hs]; exact hW.apply_one _ s)
    have hHarg : H μ (Complex.arg (τ μ : ℂ)) = m * (2 * π) := by
      rw [← hmod, (Periodic.int_mul (f := H μ) (hW.degree_zero μ) _) θ, hm]
    have hk' : Hw θ = ((m - (a + b + 1 : ℤ) : ℤ) : ℝ) * (2 * π) := by
      rw [hout θ ⟨hmem.1, hθ2⟩, hm]
      push_cast
      ring
    have hp0 : ((a : ZMod (a + b + 1)) + b + 1) = 0 := by
      exact_mod_cast ZMod.natCast_self (a + b + 1)
    rw [hsplit, ← hu, turnLabel_exp hdeg hN hk', longTurns,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ μ), Surgery.turns_eq hHarg]
    push_cast
    rw [hp0, sub_zero]

/-- **The classes far from the ends.**  If the turns of all generators are at most `B`,
`|C| + B - t` is below `a` and `|C| + B + t` at most `b`, the class of `C - a - t` consists of one band
generator over each generator of `(α, β)`, with `a + t` plus its turns full turns. -/
theorem bijOn_class (h : IsMiddle δ ε) (hδ : δ < 1) {C : ℤ} {Hw : ℝ → ℝ}
    (hband : ∀ σ k, IsCrossingTuple (range ∘ α) β σ → k ≤ a + b →
      windingLabel a b μ H Hw (windingTuple e μ δ ε a b s₀ σ k) =
        ((C + baseTurns s₀ μ Hb σ - k : ℤ) : ZMod (a + b + 1)))
    (hout : ∀ τ, IsCrossingTuple (range ∘ α) γ τ → (∀ θ : ℝ, |θ| < δ → τ μ ≠ Circle.exp θ) →
      windingLabel a b μ H Hw τ = (longTurns H τ : ZMod (a + b + 1)))
    {B t : ℤ} (hB : ∀ σ, IsCrossingTuple (range ∘ α) β σ → |baseTurns s₀ μ Hb σ| ≤ B)
    (hB' : ∀ τ, IsCrossingTuple (range ∘ α) γ τ → |longTurns H τ| ≤ B)
    (ha : |C| + B - t < a) (hb : |C| + B + t ≤ b) :
    BijOn
      (fun σ => windingTuple e μ δ ε a b s₀ σ (a + baseTurns s₀ μ Hb σ + t).toNat)
      {σ | IsCrossingTuple (range ∘ α) β σ}
      {τ | IsCrossingTuple (range ∘ α) (windingFamily G γ μ δ ε a b) τ ∧
        windingLabel a b μ H Hw τ = ((C - a - t : ℤ) : ZMod (a + b + 1))} := by
  have hC := abs_nonneg C
  have hrange : ∀ σ, IsCrossingTuple (range ∘ α) β σ →
      0 ≤ (a : ℤ) + baseTurns s₀ μ Hb σ + t ∧ (a : ℤ) + baseTurns s₀ μ Hb σ + t ≤ a + b :=
    fun σ hσ => by
      have := abs_le.1 (hB σ hσ)
      omega
  have hle : ∀ σ, IsCrossingTuple (range ∘ α) β σ →
      ((a : ℤ) + baseTurns s₀ μ Hb σ + t).toNat ≤ a + b := fun σ hσ => by
    have := hrange σ hσ
    omega
  refine ⟨fun σ hσ => ⟨?_, ?_⟩, fun σ hσ σ' hσ' he => ?_, fun τ hτ => ?_⟩
  · exact (hW.isCrossingTuple_iff h hδ _).2 (Or.inl ⟨σ, _, hσ, hle σ hσ, rfl⟩)
  · rw [hband σ _ hσ (hle σ hσ), Int.toNat_of_nonneg (hrange σ hσ).1]
    congr 1
    ring
  · exact (hW.windingTuple_inj h hδ hσ hσ' (hle σ hσ) (hle σ' hσ') he).1
  · rcases (hW.isCrossingTuple_iff h hδ τ).1 hτ.1 with ⟨σ, k, hσ, hk, rfl⟩ | ⟨hτγ, hne⟩
    · refine ⟨σ, hσ, ?_⟩
      have hlab := (hband σ k hσ hk).symm.trans hτ.2
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hlab
      obtain ⟨h0, h1⟩ := hrange σ hσ
      have hz : (C - a - t) - (C + baseTurns s₀ μ Hb σ - k) = 0 :=
        Int.eq_zero_of_abs_lt_dvd hlab (abs_lt.2 ⟨by push_cast; omega, by push_cast; omega⟩)
      simp only
      congr
      omega
    · exfalso
      have hlab := (hout τ hτγ hne).symm.trans hτ.2
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hlab
      have := abs_le.1 (hB' τ hτγ)
      have := abs_le.1 (le_refl |C|)
      have hz : (C - a - t) - longTurns H τ = 0 :=
        Int.eq_zero_of_abs_lt_dvd hlab (abs_lt.2 ⟨by push_cast; omega, by push_cast; omega⟩)
      omega

/-- **A class as a set of generators.**  Under the hypotheses of `bijOn_class` the generators of
the winding diagram with that label correspond to those of `(α, β)`. -/
theorem exists_classEquiv [T2Space S] (h : IsMiddle δ ε) (hδ : δ < 1)
    (hβ : CurveFamily.IsCurveFamily β)
    (hγ : CurveFamily.IsCurveFamily (windingFamily G γ μ δ ε a b)) {C : ℤ} {Hw : ℝ → ℝ}
    (hband : ∀ σ k, IsCrossingTuple (range ∘ α) β σ → k ≤ a + b →
      windingLabel a b μ H Hw (windingTuple e μ δ ε a b s₀ σ k) =
        ((C + baseTurns s₀ μ Hb σ - k : ℤ) : ZMod (a + b + 1)))
    (hout : ∀ τ, IsCrossingTuple (range ∘ α) γ τ → (∀ θ : ℝ, |θ| < δ → τ μ ≠ Circle.exp θ) →
      windingLabel a b μ H Hw τ = (longTurns H τ : ZMod (a + b + 1)))
    {B t : ℤ} (hB : ∀ σ, IsCrossingTuple (range ∘ α) β σ → |baseTurns s₀ μ Hb σ| ≤ B)
    (hB' : ∀ τ, IsCrossingTuple (range ∘ α) γ τ → |longTurns H τ| ≤ B)
    (ha : |C| + B - t < a) (hb : |C| + B + t ≤ b) :
    ∃ E : ↥(torus (range ∘ α) ∩ torus (range ∘ β)) ≃
        {y : ↥(torus (range ∘ α) ∩ torus (range ∘ windingFamily G γ μ δ ε a b)) //
          surgeryLabel (a + b + 1) (windingFamily G γ μ δ ε a b) (update H μ Hw) y =
            ((C - a - t : ℤ) : ZMod (a + b + 1))},
      ∀ x, torusParam (windingFamily G γ μ δ ε a b) (E x).1.1 =
        windingTuple e μ δ ε a b s₀ (torusParam β x.1)
          (a + baseTurns s₀ μ Hb (torusParam β x.1) + t).toNat := by
  refine ⟨((generatorEquiv hβ _).trans ((hW.bijOn_class h hδ hband hout hB hB' ha hb).equiv _)).trans
    (((generatorEquiv hγ _).subtypeEquiv fun y => ?_).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter _ _)).symm, fun x => ?_⟩
  · rfl
  · simp [Equiv.trans, generatorEquiv, BijOn.equiv, torusParam_mk hγ]

end IsWindingData

end FloerAnalysis.Surgery
