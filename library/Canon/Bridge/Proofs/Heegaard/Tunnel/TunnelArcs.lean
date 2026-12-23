/-
Shifts of a tube along its core by linear functions of the disc coordinate, and arcs in three
pieces.
-/
import Canon.Knot.Tube
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Knot.TubeTopology
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Algebra.Polynomial.Roots

/-!
# Separating the feet of tunnels

A tube shifted along its core by a linear function of the disc coordinate has the same closed
tube, and finitely many points of the boundary torus get different angles for a suitable shift.
Three arcs meeting end to end make up one arc.

## Main results

* `Bridge.exists_tube_angles_ne`: the shifted tube;
* `Bridge.exists_arc_concat`: the arc.
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff

namespace Bridge

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {L : Knot.Link (𝓡 3) M 1}

/-- The tube shifted along its core by a linear function of the disc coordinate. -/
def shiftTube (T : Knot.Tube L) (ℓ : ℂ →L[ℝ] ℝ) : Knot.Tube L where
  toFun i p := T i (p.1 + ℓ p.2, p.2)
  contMDiff' i := by
    have h : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ fun p : ℝ × ℂ => T i (p.1 + ℓ p.2, p.2) :=
      (T.contMDiff_self i).comp
        ((contDiff_fst.add (ℓ.contDiff.comp contDiff_snd)).prodMk contDiff_snd).contMDiff
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  periodic' i t w := by
    show T i (t + 2 * π + ℓ w, w) = T i (t + ℓ w, w)
    rw [show t + 2 * π + ℓ w = t + ℓ w + 2 * π by ring]
    exact T.periodic i _ _
  mfderiv_injective' i p := by
    set S : ℝ × ℂ →L[ℝ] ℝ × ℂ := ((ContinuousLinearMap.fst ℝ ℝ ℂ) +
      ℓ.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)
    have hS : Injective S := fun a b h => by
      have h2 : a.2 = b.2 := (congrArg Prod.snd h : (S a).2 = (S b).2)
      have h1 : a.1 + ℓ a.2 = b.1 + ℓ b.2 := (congrArg Prod.fst h : (S a).1 = (S b).1)
      exact Prod.ext (by rw [h2] at h1; linarith) h2
    have h : Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i ∘ S) p) := by
      rw [mfderiv_comp p ((T.contMDiff_self i).mdifferentiableAt (by simp))
        S.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, S.fderiv]
      exact (T.mfderiv_self_injective i _).comp hS
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h
  injective' i j s t w w' h := by
    obtain ⟨hij, rfl, k, hk⟩ := T.injective h
    exact ⟨hij, rfl, k, by linarith⟩
  core' i t := by
    show T i (t + ℓ 0, 0) = L i t
    rw [map_zero, add_zero]
    exact T.core i t

/-- The shift keeps the closed tube. -/
theorem closedTube_shiftTube (T : Knot.Tube L) (ℓ : ℂ →L[ℝ] ℝ) :
    (shiftTube T ℓ).closedTube = T.closedTube := by
  refine subset_antisymm (fun x hx => ?_) (fun x hx => ?_) <;>
    obtain ⟨i, ⟨s, w⟩, hw, rfl⟩ := mem_iUnion.1 hx
  · exact mem_iUnion.2 ⟨i, (s + ℓ w, w), ⟨mem_univ _, hw.2⟩, rfl⟩
  · refine mem_iUnion.2 ⟨i, (s - ℓ w, w), ⟨mem_univ _, hw.2⟩, ?_⟩
    show T i (s - ℓ w + ℓ w, w) = T i (s, w)
    rw [sub_add_cancel]

/-- Distinct points of the boundary torus have different angles for some tube with the same
closed tube. -/
theorem exists_tube_angles_ne {ι : Type*} [Finite ι] (T : Knot.Tube L) {x : ι → M}
    (hx : Injective x) (hb : ∀ i, ∃ (a : ℝ) (v : ℂ), ‖v‖ = 1 ∧ T 0 (a, v) = x i) :
    ∃ T' : Knot.Tube L, T'.closedTube = T.closedTube ∧ ∃ (a : ι → ℝ) (v : ι → ℂ),
      (∀ i, ‖v i‖ = 1 ∧ T' 0 (a i, v i) = x i) ∧
        ∀ i j (k : ℤ), a i - a j = k * (2 * π) → i = j := by
  choose a v hv hav using hb
  -- the shifts by `c re + c² im` which fail form a countable set
  set P : ι × ι × ℤ → Polynomial ℝ := fun q =>
    Polynomial.C (a q.1 - a q.2.1 - q.2.2 * (2 * π)) -
      Polynomial.C ((v q.1).re - (v q.2.1).re) * Polynomial.X -
      Polynomial.C ((v q.1).im - (v q.2.1).im) * Polynomial.X ^ 2
  have hP : ∀ q, q.1 ≠ q.2.1 → P q ≠ 0 := fun q hq h => hq <| hx <| by
    have h0 := congrArg (fun p => Polynomial.coeff p 0) h
    have h1 := congrArg (fun p => Polynomial.coeff p 1) h
    have h2 := congrArg (fun p => Polynomial.coeff p 2) h
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_X_pow, Polynomial.coeff_C, Polynomial.coeff_zero] at h0 h1 h2
    norm_num at h0 h1 h2
    rw [← hav, ← hav, T.apply_eq_iff]
    exact ⟨rfl, Complex.ext (by linarith) (by linarith), q.2.2, by linarith⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c ∉ ⋃ q ∈ {q : ι × ι × ℤ | q.1 ≠ q.2.1}, {r | (P q).IsRoot r} := by
    by_contra! hall
    refine Cardinal.not_countable_real ?_
    rw [← eq_univ_iff_forall.2 hall]
    exact (to_countable _).biUnion fun q hq =>
      (Polynomial.finite_setOfPred_isRoot (hP q hq)).countable
  set ℓ : ℂ →L[ℝ] ℝ := c • Complex.reCLM + c ^ 2 • Complex.imCLM
  refine ⟨shiftTube T ℓ, closedTube_shiftTube T ℓ, fun i => a i - ℓ (v i), v,
    fun i => ⟨hv i, ?_⟩, fun i j k hk => ?_⟩
  · show T 0 (a i - ℓ (v i) + ℓ (v i), v i) = x i
    rw [sub_add_cancel, hav]
  · by_contra hne
    refine hc (mem_biUnion (show ((i, j, k) : ι × ι × ℤ) ∈ {q | q.1 ≠ q.2.1} from hne) ?_)
    show (P (i, j, k)).IsRoot c
    simp [ℓ] at hk
    simp [P, Polynomial.IsRoot]
    linarith

/-- Three arcs which meet end to end, and otherwise not at all, make up one arc. -/
theorem exists_arc_concat {X : Type*} [TopologicalSpace X] {K : Set X} {A B C : ℝ → X}
    (hA : Continuous A) (hB : Continuous B) (hC : Continuous C) (e₁ : A 1 = B 0) (e₂ : B 1 = C 0)
    (iA : InjOn A (Icc 0 1)) (iB : InjOn B (Icc 0 1)) (iC : InjOn C (Icc 0 1))
    (hAB : ∀ r ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, A r = B u → r = 1 ∧ u = 0)
    (hBC : ∀ u ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1, B u = C r → u = 1 ∧ r = 0)
    (hAC : ∀ r ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, A r ≠ C u)
    (kA : ∀ r ∈ Icc (0 : ℝ) 1, A r ∈ K ↔ r = 0) (kB : ∀ u ∈ Icc (0 : ℝ) 1, B u ∉ K)
    (kC : ∀ r ∈ Icc (0 : ℝ) 1, C r ∈ K ↔ r = 1) :
    ∃ τ : ℝ → X, Continuous τ ∧ InjOn τ (Icc 0 1) ∧ Icc (0 : ℝ) 1 ∩ τ ⁻¹' K = {0, 1} ∧
      τ '' Icc 0 1 = B '' Icc 0 1 ∪ (A '' Icc 0 1 ∪ C '' Icc 0 1) := by
  set τ : ℝ → X := fun s =>
    if s ≤ 1 / 3 then A (3 * s) else if s ≤ 2 / 3 then B (3 * s - 1) else C (3 * s - 2)
  have m₁ : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → s ≤ 1 / 3 → 3 * s ∈ Icc (0 : ℝ) 1 := fun hs h =>
    ⟨by linarith [hs.1], by linarith⟩
  have m₂ : ∀ {s : ℝ}, ¬s ≤ 1 / 3 → s ≤ 2 / 3 → 3 * s - 1 ∈ Icc (0 : ℝ) 1 := fun h h' =>
    ⟨by linarith, by linarith⟩
  have m₃ : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → ¬s ≤ 2 / 3 → 3 * s - 2 ∈ Icc (0 : ℝ) 1 := fun hs h =>
    ⟨by linarith, by linarith [hs.2]⟩
  refine ⟨τ, ?_, fun s hs s' hs' h => ?_, subset_antisymm ?_ ?_,
    subset_antisymm ?_ ?_⟩
  · refine Continuous.if_le (hA.comp (by fun_prop))
      (Continuous.if_le (hB.comp (by fun_prop)) (hC.comp (by fun_prop)) continuous_id
        continuous_const fun s hs => ?_) continuous_id continuous_const fun s hs => ?_
    · norm_num [show s = 2 / 3 from hs, e₂]
    · norm_num [show s = 1 / 3 from hs, e₁]
  · simp only [τ] at h
    split_ifs at h with h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    · linarith [iA (m₁ hs h₁) (m₁ hs' h₂) h]
    · obtain ⟨-, h0⟩ := hAB _ (m₁ hs h₁) _ (m₂ h₂ h₃) h; linarith
    · exact absurd h (hAC _ (m₁ hs h₁) _ (m₃ hs' h₃))
    · obtain ⟨-, h0⟩ := hAB _ (m₁ hs' h₅) _ (m₂ h₁ h₄) h.symm; linarith
    · linarith [iB (m₂ h₁ h₄) (m₂ h₅ h₆) h]
    · obtain ⟨-, h0⟩ := hBC _ (m₂ h₁ h₄) _ (m₃ hs' h₆) h; linarith
    · exact absurd h.symm (hAC _ (m₁ hs' h₇) _ (m₃ hs h₄))
    · obtain ⟨-, h0⟩ := hBC _ (m₂ h₇ h₈) _ (m₃ hs h₄) h.symm; linarith
    · linarith [iC (m₃ hs h₄) (m₃ hs' h₈) h]
  · rintro s ⟨hs, hk⟩
    simp only [mem_preimage, τ] at hk
    split_ifs at hk with h₁ h₂
    · exact .inl (by linarith [(kA _ (m₁ hs h₁)).1 hk])
    · exact absurd hk (kB _ (m₂ h₁ h₂))
    · exact .inr (show s = 1 by linarith [(kC _ (m₃ hs h₂)).1 hk])
  · rintro s (rfl | rfl)
    · refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
      simpa [τ] using (kA 0 ⟨le_rfl, zero_le_one⟩).2 rfl
    · refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
      norm_num [τ]
      exact (kC 1 ⟨zero_le_one, le_rfl⟩).2 rfl
  · rintro _ ⟨s, hs, rfl⟩
    simp only [τ]
    split_ifs with h₁ h₂
    · exact .inr (.inl ⟨_, m₁ hs h₁, rfl⟩)
    · exact .inl ⟨_, m₂ h₁ h₂, rfl⟩
    · exact .inr (.inr ⟨_, m₃ hs h₂, rfl⟩)
  · rintro _ (⟨u, hu, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · rcases hu.1.eq_or_lt with rfl | hu0
      · exact ⟨1 / 3, ⟨by norm_num, by norm_num⟩, by simp [τ, ← e₁]⟩
      · refine ⟨(u + 1) / 3, ⟨by linarith, by linarith [hu.2]⟩, ?_⟩
        simp only [τ]
        rw [if_neg (by linarith), if_pos (by linarith [hu.2])]
        ring_nf
    · refine ⟨r / 3, ⟨by linarith [hr.1], by linarith [hr.2]⟩, ?_⟩
      simp only [τ]
      rw [if_pos (by linarith [hr.2])]
      ring_nf
    · rcases hr.1.eq_or_lt with rfl | hr0
      · exact ⟨2 / 3, ⟨by norm_num, by norm_num⟩, by norm_num [τ, ← e₂]⟩
      · refine ⟨(r + 2) / 3, ⟨by linarith, by linarith [hr.2]⟩, ?_⟩
        simp only [τ]
        rw [if_neg (by linarith), if_neg (by linarith)]
        ring_nf

end Bridge

end
