/-
The words of the lower sides of bands without a direct crossing back.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalBandSides
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalWords
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Words of bands

When no side of a family of bands crosses a disc back directly, the word of a lower side of a band
has a letter for each meeting with the middle discs.

## Main results

* `SkeinStructure.Guts.IsBandFamily.length_word_annulus`,
  `SkeinStructure.Guts.IsBandFamily.length_word_square`.
-/

open Set Topology Metric Filter
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts.IsBandFamily

variable {X : Type*} [TopologicalSpace X] [T2Space X] {P : Set X} {m : ℕ} {D : DiscSystem P m}
  {k l : ℕ} {a : Fin k → C(Circle × I, X)} {q : Fin l → C(I × I, X)}

variable (hk : ∀ i, D.sides i ≠ 0)
  (hwid : ∀ (i : Fin m) (z : closedBall (0 : ℂ) 1) (t : ℝ), ‖(z : ℂ)‖ = 1 → |t| ≤ 1 →
    (D.slab i (z, t) ∈ bandUnion a q ↔ D.slab i (z, 0) ∈ bandUnion a q))
  (hback : D.HasNoBacktrack (bandUnion a q))

include hk hwid hback

/-- The word of a turn of the lower circle of an annulus has a letter for each meeting. -/
theorem length_word_annulus (H : IsBandFamily P a q) (i : Fin k) (u : Circle)
    (hu : a i (u, 0) ∉ D.middle) (x : X) (δ : Path x x)
    (hδ : ∀ t : I, δ t = a i (u * Circle.exp (2 * π * (t : ℝ)), 0)) :
    (D.word δ).toWord.length = {w | a i (w, 0) ∈ D.middle}.ncard := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  have hγ := H.isSideCurve_annulus i (Or.inl rfl)
  have hend : a i (Circle.exp (θ + 2 * π), 0) ∉ D.middle := by rwa [Circle.periodic_exp θ]
  rw [hγ.length_word_eq hk hwid (hback _ _ hγ) (mem_univ θ) (mem_univ (θ + 2 * π))
    (by linarith [Real.two_pi_pos]) hu hend δ fun t => by
      rw [hδ, ← Circle.exp_add, add_sub_cancel_left, mul_comm (2 * π) (t : ℝ)]]
  have himg : {w | a i (w, 0) ∈ D.middle} = Circle.exp ''
      {r ∈ Icc θ (θ + 2 * π) | a i (Circle.exp r, 0) ∈ D.middle} := by
    ext w
    refine ⟨fun hw => ?_, fun ⟨r, hr, e⟩ => e ▸ hr.2⟩
    obtain ⟨r, hr, rfl⟩ : w ∈ Circle.exp '' Icc θ (θ + 2 * π) := by
      rw [Circle.periodic_exp.image_Icc Real.two_pi_pos]
      exact Circle.exp_surjective w
    exact ⟨r, ⟨hr, hw⟩, rfl⟩
  rw [himg, InjOn.ncard_image]
  refine (Circle.exp_injOn_Ico (a := θ) (b := θ + 2 * π) (by linarith)).mono ?_
  exact fun r hr => ⟨hr.1.1, hr.1.2.lt_of_ne fun e => hend (e ▸ hr.2)⟩

/-- The word of the lower side of a square with vertical sides off the middle discs has a letter
for each meeting. -/
theorem length_word_square (H : IsBandFamily P a q) (j : Fin l)
    (hvert : ∀ p : I × I, (p.1 = 0 ∨ p.1 = 1) → q j p ∉ D.middle) (x y : X) (δ : Path x y)
    (hδ : ∀ t, δ t = q j (t, 0)) :
    (D.word δ).toWord.length = {w | q j (w, 0) ∈ D.middle}.ncard := by
  let g : C(ℝ, X) := ⟨fun r => q j (projIcc 0 1 zero_le_one r, 0),
    (q j).continuous.comp (continuous_projIcc.prodMk continuous_const)⟩
  have hg : ∀ r : I, g r = q j (r, 0) := fun r => by simp [g, projIcc_val]
  have hg0 : g 0 ∉ D.middle := hvert _ (Or.inl (projIcc_left zero_le_one))
  have hg1 : g 1 ∉ D.middle := hvert _ (Or.inr (projIcc_right zero_le_one))
  obtain ⟨ε, hε, hlo, hhi⟩ : ∃ ε ∈ Ioo (0 : ℝ) (1 / 2), (∀ r ∈ Icc 0 ε, g r ∉ D.middle) ∧
      ∀ r ∈ Icc (1 - ε) 1, g r ∉ D.middle := by
    obtain ⟨e₀, he₀, h₀⟩ := Metric.eventually_nhds_iff.1
      (g.continuous.continuousAt.eventually (D.isClosed_middle.isOpen_compl.eventually_mem hg0))
    obtain ⟨e₁, he₁, h₁⟩ := Metric.eventually_nhds_iff.1
      (g.continuous.continuousAt.eventually (D.isClosed_middle.isOpen_compl.eventually_mem hg1))
    obtain ⟨ε, hε, hlt⟩ := exists_between (lt_min (lt_min he₀ he₁) (by norm_num : (0 : ℝ) < 1 / 2))
    simp only [lt_min_iff] at hlt
    refine ⟨ε, ⟨hε, hlt.2⟩, fun r hr => h₀ ?_, fun r hr => h₁ ?_⟩
    · rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
      linarith [hr.2]
    · rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hr.2)]
      linarith [hr.1]
  obtain ⟨hε0, hε2⟩ := hε
  obtain rfl : x = g 0 := δ.source.symm.trans ((hδ 0).trans (hg 0).symm)
  obtain rfl : y = g 1 := δ.target.symm.trans ((hδ 1).trans (hg 1).symm)
  let line : ∀ r s : ℝ, Path r s := fun r s =>
    ⟨⟨fun t => r + (t : ℝ) * (s - r), by fun_prop⟩, by simp, by simp⟩
  have hline : δ = (line 0 1).map g.continuous := Path.ext <| funext fun t => by
    show δ t = g (0 + (t : ℝ) * (1 - 0))
    rw [hδ, zero_add, sub_zero, mul_one, hg]
  rw [hline, D.word_eq_of_homotopic ((SimplyConnectedSpace.paths_homotopic (line 0 1)
    ((line 0 ε).trans ((line ε (1 - ε)).trans (line (1 - ε) 1)))).map g), Path.map_trans,
    Path.map_trans, D.word_trans, D.word_trans,
    D.word_eq_one_of_forall_notMem ((line 0 ε).map g.continuous) fun t => hlo _
      ⟨show (0 : ℝ) ≤ 0 + (t : ℝ) * (ε - 0) by nlinarith [t.2.1],
        show 0 + (t : ℝ) * (ε - 0) ≤ ε by nlinarith [t.2.2]⟩,
    D.word_eq_one_of_forall_notMem ((line (1 - ε) 1).map g.continuous) fun t => hhi _
      ⟨show 1 - ε ≤ 1 - ε + (t : ℝ) * (1 - (1 - ε)) by nlinarith [t.2.1],
        show 1 - ε + (t : ℝ) * (1 - (1 - ε)) ≤ 1 by nlinarith [t.2.2]⟩, one_mul, mul_one]
  have hγ := H.isSideCurve_square j (Or.inl rfl)
  rw [hγ.length_word_eq hk hwid (hback _ _ hγ) (s := ε) (t := 1 - ε) ⟨hε0, by linarith⟩
    ⟨by linarith, by linarith⟩ (by linarith) (hlo _ ⟨hε0.le, le_rfl⟩)
    (hhi _ ⟨le_rfl, by linarith⟩) _ fun _ => rfl]
  refine Eq.trans (congrArg ncard ?_) (ncard_image_of_injective _ Subtype.val_injective)
  ext r
  refine ⟨fun hr => ⟨⟨r, by linarith [hr.1.1], by linarith [hr.1.2]⟩, ?_, rfl⟩, ?_⟩
  · have := hr.2
    rwa [projIcc_of_mem _ ⟨by linarith [hr.1.1], by linarith [hr.1.2]⟩] at this
  · rintro ⟨w, hw, rfl⟩
    rw [mem_ofPred_eq, ← hg] at hw
    exact ⟨⟨not_lt.1 fun h => hlo _ ⟨w.2.1, h.le⟩ hw,
      not_lt.1 fun h => hhi _ ⟨h.le, w.2.2⟩ hw⟩, hw⟩

end SkeinStructure.Guts.IsBandFamily

end
