/-
The braid group of the disc with Bigelow's puncture points.
-/
import Canon.BraidRep.Homological.PlatDisc
import Canon.Lemmas.ConfigurationSpace.DiscBraidIso

/-!
# The braid group of the disc with Bigelow's puncture points

Bigelow fixes real numbers `-1 < p₀ < ⋯ < p_{2n-1} < 1` and says that the braid group on `2n`
strands is the mapping class group of the unit disc without them.  For every choice of the numbers
this is proved here of `Braid.PlatDisc`, with Artin's generators as the half twists of neighbouring
punctures.

## Main results

* `Checks.BigelowBraids.exists_mulEquiv_generator`: the isomorphism of Artin's braid group with the
  mapping class group.
* `Checks.BigelowBraids.exists_mulEquiv_wordBraid`: it carries the braid of a word to the mapping
  class of the word.
-/

open Metric Set Braid

noncomputable section

namespace Checks.BigelowBraids

variable {n : ℕ} (D : PlatDisc n)

/-- The homeomorphism to the standard punctures keeps the boundary circle. -/
theorem norm_toStandard_eq_one_iff (z : closedBall (0 : ℂ) 1) :
    ‖(D.toStandard z : ℂ)‖ = 1 ↔ ‖(z : ℂ)‖ = 1 := by
  refine ⟨fun h => ?_, fun h =>
    Complex.norm_chordMap_eq_one D.knots_spec.1 D.knots_spec.2.1 D.knots_spec.2.2.1 h⟩
  obtain ⟨f, hf⟩ : ∃ f, f = Knots.interpolate (Knots.withEnds D.point)
    (Knots.withEnds fun j : Fin (2 * n) => standardCoord (2 * n) j) := ⟨_, rfl⟩
  have hs := D.knots_spec
  rw [← hf] at hs
  have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
  have hx := Complex.re_mem_Icc hz
  have hi := Complex.im_sq_le hz
  have h' : ‖Complex.chordMap f z‖ = 1 := hf ▸ h
  rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply] at h' ⊢
  rcases eq_or_lt_of_le (show 0 ≤ 1 - (z : ℂ).re ^ 2 by nlinarith [hx.1, hx.2]) with h0 | h0
  · nlinarith [sq_nonneg (z : ℂ).im]
  have hl := hs.2.2.1 (left_mem_Icc.2 (by norm_num)) hx (by nlinarith [hx.1, hx.2])
  have hr := hs.2.2.1 hx (right_mem_Icc.2 (by norm_num)) (by nlinarith [hx.1, hx.2])
  rw [hs.1] at hl
  rw [hs.2.1] at hr
  have hb : 0 < 1 - f (z : ℂ).re ^ 2 := by nlinarith
  have e : (√(1 - f (z : ℂ).re ^ 2) / √(1 - (z : ℂ).re ^ 2)) ^ 2 * (1 - (z : ℂ).re ^ 2) =
      1 - f (z : ℂ).re ^ 2 := by
    rw [div_pow, Real.sq_sqrt hb.le, Real.sq_sqrt h0.le, div_mul_cancel₀ _ h0.ne']
  simp only [Complex.chordMap] at h'
  have e' : (z : ℂ).im ^ 2 * (1 - f (z : ℂ).re ^ 2) =
      (1 - (z : ℂ).re ^ 2) * (1 - f (z : ℂ).re ^ 2) := by
    rw [← e]
    linear_combination (1 - (z : ℂ).re ^ 2) * (h' - e)
  have := mul_right_cancel₀ hb.ne' e'
  linarith [sq (z : ℂ).re, sq (z : ℂ).im]

/-- Conjugation by the homeomorphism to the standard punctures, from the homeomorphisms of the disc
with the standard punctures to those of the disc with the punctures `p_j`. -/
def transportEquiv : discHomeoGroup (standardPunctures (2 * n)) ≃* discHomeoGroup D.marked where
  __ := D.transport
  invFun g := ⟨D.toStandard.symm.trans (g.1.trans D.toStandard), fun z hz => by
      show D.toStandard (g.1 (D.toStandard.symm z)) = z
      rw [g.2.1 _ ((norm_toStandard_eq_one_iff D _).1 (by rwa [Homeomorph.apply_symm_apply])),
        Homeomorph.apply_symm_apply], fun z => by
      show (D.toStandard (g.1 (D.toStandard.symm z)) : ℂ) ∈ _ ↔ _
      rw [D.toStandard_mem_iff, g.2.2, ← D.toStandard_mem_iff, Homeomorph.apply_symm_apply]⟩
  left_inv h := Subtype.ext (Homeomorph.ext fun z => by
    show D.toStandard (D.toStandard.symm (h.1 (D.toStandard (D.toStandard.symm z)))) = h.1 z
    simp only [Homeomorph.apply_symm_apply])
  right_inv g := Subtype.ext (Homeomorph.ext fun z => by
    show D.toStandard.symm (D.toStandard (g.1 (D.toStandard.symm (D.toStandard z)))) = g.1 z
    simp only [Homeomorph.symm_apply_apply])

/-- Conjugation carries isotopies to isotopies. -/
theorem transport_mem_isotopicToOne_iff (h : discHomeoGroup (standardPunctures (2 * n))) :
    transportEquiv D h ∈ Homeomorph.isotopicToOne (discHomeoGroup D.marked) ↔
      h ∈ Homeomorph.isotopicToOne (discHomeoGroup (standardPunctures (2 * n))) := by
  constructor
  · intro hh
    obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 (Homeomorph.mem_isotopicToOne.1 hh)
    refine Homeomorph.mem_isotopicToOne.2 (Homeomorph.isotopicThrough_iff.2
      ⟨⟨fun p => D.toStandard (F (p.1, D.toStandard.symm p.2)), by fun_prop⟩, fun z => ?_,
        fun z => ?_, fun t => ?_⟩)
    · show D.toStandard (F (0, D.toStandard.symm z)) = h.1 z
      rw [h0]
      exact congrArg (fun k : discHomeoGroup (standardPunctures (2 * n)) => k.1 z)
        ((transportEquiv D).symm_apply_apply h)
    · show D.toStandard (F (1, D.toStandard.symm z)) = z
      rw [h1]
      exact D.toStandard.apply_symm_apply z
    · obtain ⟨k, hk, hkF⟩ := hF t
      exact ⟨_, ((transportEquiv D).symm ⟨k, hk⟩).2, fun z => congrArg D.toStandard (hkF _)⟩
  · intro hh
    obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 (Homeomorph.mem_isotopicToOne.1 hh)
    refine Homeomorph.mem_isotopicToOne.2 (Homeomorph.isotopicThrough_iff.2
      ⟨⟨fun p => D.toStandard.symm (F (p.1, D.toStandard p.2)), by fun_prop⟩, fun z => ?_,
        fun z => ?_, fun t => ?_⟩)
    · show D.toStandard.symm (F (0, D.toStandard z)) = D.toStandard.symm (h.1 (D.toStandard z))
      rw [h0]
    · show D.toStandard.symm (F (1, D.toStandard z)) = z
      rw [h1]
      exact D.toStandard.symm_apply_apply z
    · obtain ⟨k, hk, hkF⟩ := hF t
      exact ⟨_, (transportEquiv D ⟨k, hk⟩).2, fun z => congrArg D.toStandard.symm (hkF _)⟩

/-- **The braid group on `2n` strands is the mapping class group of the disc without Bigelow's
puncture points**, for every choice of them: some isomorphism sends the generator `σ i` of Artin's
braid group to the half twist of the punctures `i` and `i + 1`. -/
theorem exists_mulEquiv_generator :
    ∃ e : BraidGroup (2 * n) ≃* DiscBraidGroup D.marked,
      ∀ i, e (BraidGroup.σ i) = D.generator i := by
  obtain ⟨f, hf, hσ⟩ := exists_braidGroup_hom_bijective (2 * n)
  refine ⟨(MulEquiv.ofBijective f hf).trans (QuotientGroup.congr _ _ (transportEquiv D) ?_),
    fun i => ?_⟩
  · ext g
    obtain ⟨h, rfl⟩ := (transportEquiv D).surjective g
    rw [transport_mem_isotopicToOne_iff, Subgroup.mem_map]
    exact ⟨fun ⟨k, hk, hkh⟩ => (transportEquiv D).injective hkh ▸ hk, fun hh => ⟨h, hh, rfl⟩⟩
  · rw [MulEquiv.trans_apply, MulEquiv.ofBijective_apply, hσ]
    rfl

/-- The isomorphism carries the braid of a word in Artin's generators to the mapping class of the
word. -/
theorem exists_mulEquiv_wordBraid :
    ∃ e : BraidGroup (2 * n) ≃* DiscBraidGroup D.marked, ∀ w : List (Fin (2 * n - 1) × Bool),
      e (w.map fun x => if x.2 then BraidGroup.σ x.1 else (BraidGroup.σ x.1)⁻¹).prod =
        D.wordBraid w := by
  obtain ⟨e, he⟩ := exists_mulEquiv_generator D
  refine ⟨e, fun w => ?_⟩
  rw [map_list_prod, List.map_map, PlatDisc.wordBraid]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  rw [Function.comp_apply]
  split_ifs <;> simp [he]

end Checks.BigelowBraids
