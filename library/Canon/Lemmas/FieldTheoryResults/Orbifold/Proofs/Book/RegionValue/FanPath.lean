/-
The path from the straight page to the fan places of the row.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.FanRow

/-!
# The fan path

Going to the fan coordinate and recentring is one path over the upright copy of the page: the
strands of the row pass each other only from different sides of the depth, the front one being
the lower, and end centred, segment by segment, with the regions in strips apart.

## Main results

* `FieldTheoryResults.Orbifold.exists_fanPath`: the path.
* `FieldTheoryResults.Orbifold.fanAcross_restPath_lt`: the order of the strands at its end.
-/

open Set Filter Real RibbonGraphB
open scoped ContDiff Topology
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates
  (straightScale straightScale_pos openHexagon restPath_mem_openHexagon)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (PageStrand restPath)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n : ℕ}

/-- **The order of the strands in the fan coordinate** is that of their places. -/
theorem fanAcross_restPath_lt {x x' : PageStrand n} (h : segPlace n x < segPlace n x') :
    fanAcross n (restPath n x) < fanAcross n (restPath n x') := by
  have := segPlace_apart (n := n) (fun e : x = x' => h.ne (by rw [e]))
  rw [abs_sub_comm, abs_of_pos (sub_pos.2 h)] at this
  obtain ⟨a₁, a₂⟩ := abs_le.1 (abs_fanAcross_restPath_le x)
  obtain ⟨b₁, b₂⟩ := abs_le.1 (abs_fanAcross_restPath_le x')
  linarith

/-- On the way to the fan coordinate two strands at one place across are on different sides. -/
theorem segDepth_ne_of_fanMove {x x' : PageStrand n} (hne : x ≠ x') {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1)
    (h : (1 - t) * (restPath n x).re + t * fanAcross n (restPath n x) =
      (1 - t) * (restPath n x').re + t * fanAcross n (restPath n x')) :
    segDepth n x ≠ segDepth n x' := by
  intro hd
  wlog hlt : segPlace n x < segPlace n x' generalizing x x'
  · refine this hne.symm h.symm hd.symm (lt_of_le_of_ne (not_lt.1 hlt) fun e => ?_)
    have := segPlace_apart (n := n) hne
    rw [e, sub_self, abs_zero] at this
    linarith
  have h₁ := restPath_re_lt hd hlt
  have h₂ := fanAcross_restPath_lt hlt
  rcases ht.1.eq_or_lt with e | e
  · subst e; linarith
  · nlinarith [mul_le_mul_of_nonneg_left h₁.le (sub_nonneg.2 ht.2), mul_lt_mul_of_pos_left h₂ e]

/-- **The fan path.** For every choice `b` of the framings across at the strands there is a path
over the diamond along which the framings `(1, b x)` keep the first coordinate one, at the end
the strands are centred at their fan coordinates with the framing `(1, 0)`, two of them meet
across only from different sides with the lower in front, and every point of the page ends within
`1 / 1000` of its fan coordinate.  Half way it is at the fan coordinate, before recentring. -/
theorem exists_fanPath (n : ℕ) (b : PageStrand n → ℝ) :
    ∃ P, IsPlanePath fanDomain P ∧ P (1 / 2) = fanMove n 1 ∧
      (∀ x, pagePlace n (restPath n x) ∈ fanDomain ∧
        (∀ t, (fderiv ℝ (P t) (pagePlace n (restPath n x)) (1, b x)).1 = 1) ∧
        P 1 (pagePlace n (restPath n x)) = (1 / 2, fanHeight n (fanAcross n (restPath n x))) ∧
        fderiv ℝ (P 1) (pagePlace n (restPath n x)) (1, b x) = (1, 0)) ∧
      (∀ t x x', x ≠ x' →
        (P t (pagePlace n (restPath n x))).2 = (P t (pagePlace n (restPath n x'))).2 →
        segDepth n x ≠ segDepth n x' ∧ (segDepth n x < segDepth n x' →
          (P t (pagePlace n (restPath n x))).1 < (P t (pagePlace n (restPath n x'))).1)) ∧
      ∀ z ∈ openHexagon n, ∃ u, (P 1 (pagePlace n z)).2 = fanHeight n u ∧
        |u - fanAcross n z| ≤ 1 / 1000 := by
  set q : PageStrand n → ℝ × ℝ := fun x => pagePlace n (restPath n x)
  have hq : ∀ x, q x ∈ fanDomain := fun x =>
    pagePlace_mem_fanDomain (restPath_mem_openHexagon x)
  have hF := isPlanePath_fanMove n
  have hmaps := mapsTo_fanMove (n := n) (t := 1) ⟨zero_le_one, le_rfl⟩
  have hend : ∀ x, fanMove n 1 (q x) =
      ((q x).1, fanHeight n (fanAcross n (restPath n x))) := fun x => by
    simp [q, fanMove_pagePlace]
  have hinj : Function.Injective fun x => (fanMove n 1 (q x)).2 := fun x x' e => by
    by_contra hne
    simp only [hend] at e
    have e' := strictMono_fanHeight.injective e
    have := segPlace_apart (n := n) hne
    obtain ⟨a₁, a₂⟩ := abs_le.1 (abs_fanAcross_restPath_le x)
    obtain ⟨b₁, b₂⟩ := abs_le.1 (abs_fanAcross_restPath_le x')
    rcases le_abs.1 this with h | h <;> linarith
  set v : PageStrand n → ℝ := fun x => (fderiv ℝ (fanMove n 1) (q x) (1, b x)).2
  have hfst : ∀ t x, (fderiv ℝ (fanMove n t) (q x) (1, b x)).1 = 1 := fun t x => by
    have hd := (hF.differentiableAt t (hq x)).hasFDerivAt.fst
    rw [show (fun p : ℝ × ℝ => (fanMove n t p).1) = Prod.fst from rfl] at hd
    simpa using DFunLike.congr_fun (hd.unique hasFDerivAt_fst) (1, b x)
  have hvec : ∀ x, fderiv ℝ (fanMove n 1) (q x) (1, b x) = (1, v x) := fun x =>
    Prod.ext (hfst 1 x) rfl
  obtain ⟨R, hR, hnear, hpts⟩ := exists_recentring (fun x => fanMove n 1 (q x)) v hinj
    (fun x => hmaps (hq x)) (d := 4 / 3 * straightScale n / 1000)
    (div_pos (mul_pos (by norm_num) (straightScale_pos n)) (by norm_num))
  refine ⟨_, hF.then hR hmaps,
    by rw [thenPath_of_le le_rfl, Real.smoothTransition.one_of_one_le (by norm_num)],
    fun x => ⟨hq x, fun t => ?_, ?_, ?_⟩,
    fun t x x' hne e => ?_, fun z hz => ?_⟩
  · rcases hF.then_cases hR hmaps t (hq x) with ⟨s, hs, -, e'⟩ | ⟨s, hs, -, e'⟩
    · rw [e', hfst]
    · rw [e', hvec]
      exact ((hpts x).1 s).2.2
  · rw [thenPath_one, Function.comp_apply, (hpts x).2.1, hend]
  · rw [hF.fderiv_then_one hR hmaps (hq x), hvec]
    exact (hpts x).2.2
  · rcases le_or_gt t (1 / 2) with ht | ht
    · have h : ∀ y, thenPath (fanMove n) R t (q y) =
          fanMove n (smoothTransition (3 * t)) (q y) := fun y => by rw [thenPath_of_le ht]
      simp only [q] at h
      rw [h, h, fanMove_pagePlace, fanMove_pagePlace] at e
      refine ⟨segDepth_ne_of_fanMove hne (smoothTransition_mem _)
        (strictMono_fanHeight.injective e), fun hlt => ?_⟩
      rw [h, h, fanMove_pagePlace, fanMove_pagePlace]
      have := mul_lt_mul_of_pos_left (restPath_im_lt hlt) (straightScale_pos n)
      simp only [pagePlace]
      linarith
    · have h : ∀ y, (thenPath (fanMove n) R t (q y)).2 = (fanMove n 1 (q y)).2 := fun y => by
        rw [thenPath_of_gt ht, Function.comp_apply, ((hpts y).1 _).1]
      simp only [q] at h hinj
      exact absurd (hinj (by rw [h, h] at e; exact e)) hne
  · rw [thenPath_one, Function.comp_apply]
    have hm := hnear _ (hmaps (pagePlace_mem_fanDomain hz))
    set y := (R 1 (fanMove n 1 (pagePlace n z))).2
    refine ⟨mid n + 3 / 4 * (y - 1 / 2) / straightScale n, ?_, ?_⟩
    · have := (straightScale_pos n).ne'
      simp only [fanHeight]
      field_simp
      ring
    · have hs := straightScale_pos n
      rw [fanMove_pagePlace] at hm
      simp only [sub_self, zero_mul, zero_add, one_mul, fanHeight] at hm
      rw [show mid n + 3 / 4 * (y - 1 / 2) / straightScale n - fanAcross n z =
        3 / 4 * (y - (4 / 3 * (straightScale n * (fanAcross n z - mid n)) + 1 / 2)) /
          straightScale n by field_simp; ring, abs_div, abs_of_pos hs, div_le_iff₀ hs, abs_mul]
      norm_num
      linarith

end FieldTheoryResults.Orbifold

end
