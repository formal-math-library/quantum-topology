import Canon.Lemmas.AdditionalLemmas.PBordSegal.SmoothHomotopy
import Canon.Lemmas.AdditionalLemmas.PBordSegal.Stairs

/-!
# Moves of one box coordinate

Changes of coordinates that keep the parameters, one box coordinate at a time. The main example
moves a coordinate towards smooth stairs whose steps contain the new intervals.

## Main definitions

* `AdditionalLemmas.PBordSegal.IsMove I K φ`: the change `φ` of a coordinate, from the intervals `I` to
  the intervals `K`.
* `AdditionalLemmas.PBordSegal.IsSeparated`: intervals one after the other, with gaps between them.

## Main results

* `AdditionalLemmas.PBordSegal.isChange_of_isMove`: moves of all coordinates form a change of
  coordinates.
* `AdditionalLemmas.PBordSegal.isMove_stairs`: the moves towards stairs.
-/

open HigherBord Set
open scoped ContDiff

namespace AdditionalLemmas.PBordSegal

variable {d l : ℕ}

/-- The function `φ` changes one box coordinate, from the intervals `I` to the intervals `K`: it is
smooth, keeps the boxes and the cuts, and moves where it is not cut. -/
structure IsMove {k k' : ℕ} (I : IntSimplex k l) (K : IntSimplex k' l)
    (φ : ℝ → ExtSimplex l → ℝ) : Prop where
  smooth : IsSmoothTrack φ
  box : ∀ s, ∀ x ∈ Ioo (K.a 0 s) (K.b (Fin.last k') s), φ x s ∈ Ioo (I.a 0 s) (I.b (Fin.last k) s)
  cut : ∀ s, ∀ x ∈ Ioo (K.a 0 s) (K.b (Fin.last k') s), x ∈ cuts K s → φ x s ∈ cuts I s
  rise : ∀ s, ∀ x ∈ Ioo (K.a 0 s) (K.b (Fin.last k') s), deriv (φ · s) x = 0 → φ x s ∈ cuts I s

/-- Moves of all box coordinates form a change of coordinates that keeps the parameters. -/
theorem isChange_of_isMove {k k' : Fin d → ℕ} {I : ∀ j, IntSimplex (k j) l}
    {K : ∀ j, IntSimplex (k' j) l} {φ : Fin d → ℝ → ExtSimplex l → ℝ}
    (h : ∀ j, IsMove (I j) (K j) (φ j)) (i : Fin d) : IsChange i I K φ fun _ s => s where
  smooth_φ j := (h j).smooth
  smooth_γ := ⟨Prod.snd, contDiff_snd, fun _ _ => rfl⟩
  box q hq j := (h j).box q.2 _ (hq j)
  cut q hq j := (h j).cut q.2 _ (hq j)
  rise q hq j := (h j).rise q.2 _ (hq j)
  rest _ _ _ := deriv_const _ _

/-- A coordinate stays. -/
theorem isMove_id {k : ℕ} (I : IntSimplex k l) : IsMove I I fun x _ => x where
  smooth := ⟨Prod.fst, contDiff_fst, fun _ _ => rfl⟩
  box _ _ hx := hx
  cut _ _ _ hx := hx
  rise _ _ _ hx := by simp at hx

/-- Intervals one after the other, with gaps between them. -/
def IsSeparated {k : ℕ} (J : IntSimplex k l) : Prop :=
  ∀ c c', c < c' → ∀ s, J.b c s < J.a c' s

/-- Separated intervals stay separated under changes of the parameters. -/
theorem IsSeparated.spatial {k m : ℕ} {J : IntSimplex k l} (hJ : IsSeparated J)
    (f : Fin (m + 1) → Fin (l + 1)) : IsSeparated (J.spatial f) :=
  fun c c' h _ => hJ c c' h _

/-- **A coordinate moves towards stairs** with the steps `K'` at heights `p` in the intervals `I`.
As long as it has not arrived, the new intervals `K` lie in `I`; as soon as it has left, they lie in
`K'`. -/
theorem isMove_stairs {k : ℕ} {I K K' : IntSimplex k l} {p : Fin (k + 1) → ExtSimplex l → ℝ}
    {t : ExtSimplex l → ℝ} (ht : ExtSimplex.IsSmooth t) (hp : ∀ c, ExtSimplex.IsSmooth (p c))
    (ht₀ : ∀ s, t s ∈ Icc 0 1) (hK' : IsSeparated K')
    (hpI : ∀ c s, p c s ∈ Ioo (I.a c s) (I.b c s)) (hpm : ∀ s, StrictMono (p · s))
    (hI : ∀ s, t s ≠ 1 → ∀ c, I.a c s ≤ K.a c s ∧ K.b c s ≤ I.b c s)
    (hK : ∀ s, t s ≠ 0 → ∀ c, K'.a c s ≤ K.a c s ∧ K.b c s ≤ K'.b c s) :
    IsMove I K fun x s => (1 - t s) * x + t s * stairs (K'.a · s) (K'.b · s) (p · s) x := by
  have hgap : ∀ (c : Fin k) s, K'.b c.castSucc s < K'.a c.succ s := fun c s =>
    hK' _ _ c.castSucc_lt_succ s
  have hstep : ∀ s c, ∀ x ∈ Icc (K'.a c s) (K'.b c s),
      stairs (K'.a · s) (K'.b · s) (p · s) x = p c s := fun s c x hx =>
    stairs_eq (fun c => (K'.lt c s).le) (hgap · s) hx
  refine ⟨isSmoothTrack_of_contDiff ?_, fun s x hx => ?_, fun s x hx hxK => ?_, fun s x hx h => ?_⟩
  · have hr : ContDiff ℝ ∞ fun q : ℝ × (Fin (l + 1) → ℝ) => (retract q.2).1 :=
      contDiff_retract.comp contDiff_snd
    exact ((contDiff_const.sub (ht.comp_curve hr)).mul contDiff_fst).add ((ht.comp_curve hr).mul
      (contDiff_stairs (fun c => (K'.smooth_a c).comp_curve hr)
        (fun c => (K'.smooth_b c).comp_curve hr) (fun c => (hp c).comp_curve hr) contDiff_fst
        fun c q => (sub_pos.2 (hgap c _)).ne'))
  · have hs := stairs_mem_Icc (u := (K'.a · s)) (w := (K'.b · s)) (hpm s).monotone x
    have hs' : stairs (K'.a · s) (K'.b · s) (p · s) x ∈ Ioo (I.a 0 s) (I.b (Fin.last k) s) :=
      ⟨(hpI 0 s).1.trans_le hs.1, hs.2.trans_lt (hpI _ s).2⟩
    by_cases h : t s = 1
    · simpa [h] using hs'
    · exact convex_Ioo _ _ ⟨(hI s h 0).1.trans_lt hx.1, hx.2.trans_le (hI s h _).2⟩ hs'
        (sub_nonneg.2 (ht₀ s).2) (ht₀ s).1 (sub_add_cancel _ _)
  · obtain ⟨c, hc⟩ := mem_iUnion.1 hxK
    refine mem_iUnion.2 ⟨c, ?_⟩
    by_cases h0 : t s = 0
    · have h := hI s (by simp [h0]) c
      simpa [h0] using And.intro (h.1.trans hc.1) (hc.2.trans h.2)
    rw [hstep s c x ⟨(hK s h0 c).1.trans hc.1, hc.2.trans (hK s h0 c).2⟩]
    have hpc := Ioo_subset_Icc_self (hpI c s)
    by_cases h : t s = 1
    · simpa [h] using hpc
    · exact convex_Icc _ _ ⟨(hI s h c).1.trans hc.1, hc.2.trans (hI s h c).2⟩ hpc
        (sub_nonneg.2 (ht₀ s).2) (ht₀ s).1 (sub_add_cancel _ _)
  · have hd := hasDerivAt_stairs (K'.a · s) (K'.b · s) (p · s) x
    have hn := deriv_stairs_nonneg (u := (K'.a · s)) (w := (K'.b · s)) (hgap · s) (hpm s).monotone x
    rw [(((hasDerivAt_id' x).const_mul (1 - t s)).fun_add
      (hd.differentiableAt.hasDerivAt.const_mul (t s))).deriv, mul_one] at h
    have h1 : t s = 1 := by nlinarith [(ht₀ s).1, (ht₀ s).2, mul_nonneg (ht₀ s).1 hn]
    have h2 : deriv (stairs (K'.a · s) (K'.b · s) (p · s)) x = 0 := by simpa [h1] using h
    have h3 := hK s (by simp [h1])
    obtain ⟨c, hc⟩ : ∃ c, x ∈ Icc (K'.a c s) (K'.b c s) := by
      by_contra hc
      obtain ⟨c, hc⟩ := exists_gap (u := (K'.a · s)) (w := (K'.b · s))
        ((h3 0).1.trans hx.1.le) (hx.2.le.trans (h3 _).2) fun c hxc => hc ⟨c, hxc⟩
      exact (deriv_stairs_pos (hgap · s) (hpm s) hc).ne' h2
    refine mem_iUnion.2 ⟨c, ?_⟩
    simpa [h1, hstep s c x hc] using Ioo_subset_Icc_self (hpI c s)

end AdditionalLemmas.PBordSegal
