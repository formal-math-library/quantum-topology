/-
An open book pushed off a lens at the seam.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Layering.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# An open book pushed off a lens

A height over the page that is small gives a lens at the seam: the points whose time differs from
that of the seam by no more than the height.  Moving the time along the intervals over the page
carries the book onto the complement of the lens, the points of the seam under the lens going to
both of its faces and all others to one point.

## Main definitions

* `FieldTheoryResults.Orbifold.IsLensProfile`: the conditions on the height and the cut off in time.
* `FieldTheoryResults.Orbifold.lensMap`: the pushed book.
* `FieldTheoryResults.Orbifold.lensSet`: the lens.

## Main results

* `FieldTheoryResults.Orbifold.lensMap_eq_iff`: the fibres of the pushed book off the binding.
* `FieldTheoryResults.Orbifold.exists_lensCollapse`: the collapse, with fibres of two points at most.
* `FieldTheoryResults.Orbifold.lensMap_inter_lensSet`: the pushed book meets the lens in its two faces.
-/

open Set Function Filter Topology
open scoped ContDiff
open DefectTQFT.SurgeryHQFT.OpenBook

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {Y : Type} [TopologicalSpace Y]

/-- The height `ρ` over the page and the cut off `χ` in time give an increasing motion of the
time along every interval. -/
structure IsLensProfile (ρ : Y → ℝ) (χ : ℝ → ℝ) (h : ℝ) : Prop where
  /-- The height is continuous. -/
  continuous_height : Continuous ρ
  /-- The cut off is continuous. -/
  continuous_cutoff : Continuous χ
  /-- The height is at most `h`. -/
  height_mem : ∀ p, ρ p ∈ Icc 0 h
  /-- At the seam the cut off is one. -/
  cutoff_zero : χ 0 = 1
  /-- Half a turn away the cut off is zero. -/
  cutoff_of_le : ∀ t, 1 / 2 ≤ t → χ t = 0
  /-- The largest motion keeps the order. -/
  strictMono : StrictMono fun t => t + h * χ t

/-- **Cut offs exist**: one up to half of `a`, zero from `a` on, smooth. -/
theorem exists_lensCutoff {a : ℝ} (ha : 0 < a) :
    ∃ (χ : ℝ → ℝ) (h : ℝ), 0 < h ∧ h ≤ a ∧ ContDiff ℝ ∞ χ ∧ (∀ t, t ≤ a / 2 → χ t = 1) ∧
      (∀ t, a ≤ t → χ t = 0) ∧ ∀ h' ∈ Icc 0 h, StrictMono fun t => t + h' * χ t := by
  set χ : ℝ → ℝ := fun t => Real.smoothTransition (2 - 2 * t / a) with hχdef
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul contDiff_id).div_const a))
  have hone : ∀ t, t ≤ a / 2 → χ t = 1 := fun t ht => Real.smoothTransition.one_of_one_le (by
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ ha]
    linarith)
  have hzero : ∀ t, a ≤ t → χ t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos (by
    rw [sub_nonpos, le_div_iff₀ ha]
    linarith)
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := a)).exists_bound_of_continuousOn
    (hχ.continuous_deriv (by simp)).continuousOn
  set h : ℝ := min a (1 / (|K| + 1))
  have hd : ∀ t, ‖deriv χ t‖ ≤ |K| := fun t => by
    rcases lt_or_ge t 0 with ht | ht
    · have e : χ =ᶠ[𝓝 t] fun _ => 1 := eventually_of_mem (Iio_mem_nhds ht) fun u hu =>
        hone u (by linarith [mem_Iio.1 hu])
      simp [e.deriv_eq]
    rcases lt_or_ge a t with ht' | ht'
    · have e : χ =ᶠ[𝓝 t] fun _ => 0 := eventually_of_mem (Ioi_mem_nhds ht') fun u hu =>
        hzero u (mem_Ioi.1 hu).le
      simp [e.deriv_eq]
    · exact (hK t ⟨ht, ht'⟩).trans (le_abs_self K)
  refine ⟨χ, h, lt_min ha (by positivity), min_le_left _ _, hχ, hone, hzero, fun h' hh => ?_⟩
  refine strictMono_of_deriv_pos fun t => ?_
  have hd' : HasDerivAt (fun t => t + h' * χ t) (1 + h' * deriv χ t) t :=
    (hasDerivAt_id t).add ((hχ.differentiable (by simp) t).hasDerivAt.const_mul h')
  rw [hd'.deriv]
  have h1 : h' * (|K| + 1) ≤ 1 := by
    have := hh.2.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  have h2 := (Real.norm_eq_abs _ ▸ hd t)
  have h3 := mul_le_mul_of_nonneg_left (abs_le.1 h2).1 hh.1
  rcases hh.1.eq_or_lt with e | e
  · rw [← e]; norm_num
  · linarith

namespace IsLensProfile

variable {ρ : Y → ℝ} {χ : ℝ → ℝ} {h : ℝ} (H : IsLensProfile ρ χ h)
include H

/-- The height is below half a turn. -/
theorem le_half (p : Y) : ρ p ≤ 1 / 2 := by
  have := H.strictMono.monotone (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  simp only [H.cutoff_zero, H.cutoff_of_le (1 / 2) le_rfl, zero_add, mul_one, mul_zero,
    add_zero] at this
  linarith [(H.height_mem p).2]

/-- Every smaller motion keeps the order. -/
theorem strictMono_of_mem (p : Y) : StrictMono fun t => t + ρ p * χ t := fun a b hab => by
  have hm := H.strictMono hab
  obtain ⟨h₀, h₁⟩ := H.height_mem p
  simp only at hm ⊢
  rcases le_total (χ a) (χ b) with hc | hc
  · nlinarith [mul_le_mul_of_nonneg_left hc h₀]
  · nlinarith [mul_le_mul_of_nonneg_right h₁ (sub_nonneg.2 hc)]

end IsLensProfile

/-- The moved time over a point of the page, with the monodromy `μ`. -/
def lensTime (ρ : Y → ℝ) (χ : ℝ → ℝ) (μ : Y → Y) (p : Y) (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then t + ρ p * χ t else t - ρ (μ p) * χ (1 - t)

variable {ρ : Y → ℝ} {χ : ℝ → ℝ} {h : ℝ} (H : IsLensProfile ρ χ h) {μ : Y → Y}
include H

theorem lensTime_zero (p : Y) : lensTime ρ χ μ p 0 = ρ p := by
  rw [lensTime, if_pos (by norm_num), H.cutoff_zero, mul_one, zero_add]

theorem lensTime_one (p : Y) : lensTime ρ χ μ p 1 = 1 - ρ (μ p) := by
  rw [lensTime, if_neg (by norm_num), sub_self, H.cutoff_zero, mul_one]

/-- The moved time is strictly increasing along an interval. -/
theorem strictMono_lensTime (p : Y) : StrictMono (lensTime ρ χ μ p) := by
  intro a b hab
  simp only [lensTime]
  split_ifs with ha hb hb
  · exact H.strictMono_of_mem p hab
  · have h₁ := (H.strictMono_of_mem p).monotone ha
    have h₂ := H.strictMono_of_mem (μ p) (show 1 - b < 1 / 2 by linarith)
    simp only [H.cutoff_of_le (1 / 2) le_rfl, mul_zero, add_zero] at h₁ h₂
    linarith
  · exact absurd (hab.le.trans hb) ha
  · have := H.strictMono_of_mem (μ p) (show 1 - b < 1 - a by linarith)
    simp only at this
    linarith

/-- The moved time stays in the turn. -/
theorem lensTime_mem (p : Y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    lensTime ρ χ μ p t ∈ Icc (0 : ℝ) 1 := by
  have hm := (strictMono_lensTime H (μ := μ) p).monotone
  have h₀ := hm ht.1
  have h₁ := hm ht.2
  rw [lensTime_zero H] at h₀
  rw [lensTime_one H] at h₁
  exact ⟨(H.height_mem p).1.trans h₀, h₁.trans (sub_le_self _ (H.height_mem _).1)⟩

omit [TopologicalSpace Y] H in
/-- Away from the seam the time stands still. -/
theorem lensTime_eq_self (p : Y) {t : ℝ} (h₀ : χ t = 0) (h₁ : χ (1 - t) = 0) :
    lensTime ρ χ μ p t = t := by
  simp [lensTime, h₀, h₁]

omit [TopologicalSpace Y] H in
/-- Where both heights vanish the time stands still. -/
theorem lensTime_of_height_zero {p : Y} (h₀ : ρ p = 0) (h₁ : ρ (μ p) = 0) (t : ℝ) :
    lensTime ρ χ μ p t = t := by
  simp [lensTime, h₀, h₁]

/-- The moved time is continuous. -/
theorem continuous_lensTime (hμ : Continuous μ) :
    Continuous fun x : Y × ℝ => lensTime ρ χ μ x.1 x.2 := by
  have := H.continuous_height
  have := H.continuous_cutoff
  unfold lensTime
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_snd continuous_const
    fun x hx => ?_
  rw [hx, H.cutoff_of_le (1 / 2) le_rfl, H.cutoff_of_le (1 - 1 / 2) (by norm_num)]
  ring

variable {M : Type} [TopologicalSpace M] (f : C(Y × Icc (0 : ℝ) 1, M)) (hμ : Continuous μ)

/-- **The book pushed off the lens.** -/
def lensMap : C(Y × Icc (0 : ℝ) 1, M) :=
  f.comp ⟨fun x => (x.1, ⟨lensTime ρ χ μ x.1 x.2, lensTime_mem H x.1 x.2.2⟩),
    continuous_fst.prodMk ((continuous_lensTime H hμ).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)) |>.subtype_mk _)⟩

theorem lensMap_apply (p : Y) (t : Icc (0 : ℝ) 1) :
    lensMap H f hμ (p, t) = f (p, ⟨lensTime ρ χ μ p t, lensTime_mem H p t.2⟩) :=
  rfl

/-- A point is not moved where the time stands still. -/
theorem lensMap_eq_of_time_eq {p : Y} {t : Icc (0 : ℝ) 1} (ht : lensTime ρ χ μ p t = t) :
    lensMap H f hμ (p, t) = f (p, t) :=
  congrArg (fun u => f (p, u)) (Subtype.ext ht)

variable {f} {U : Set Y} (hf : IsBookMap U μ f)
include hf

/-- The binding is not moved. -/
theorem lensMap_of_notMem {p : Y} (hp : p ∉ U) (t : Icc (0 : ℝ) 1) :
    lensMap H f hμ (p, t) = f (p, t) :=
  hf.collapse p hp _ _

/-- **The fibres of the pushed book off the binding**: the ends of the intervals meet where the
height is zero. -/
theorem lensMap_eq_iff {p : Y} (hp : p ∈ U) (p' : Y) (t t' : Icc (0 : ℝ) 1) :
    lensMap H f hμ (p, t) = lensMap H f hμ (p', t') ↔
      (p = p' ∧ t = t') ∨ ((t : ℝ) = 1 ∧ (t' : ℝ) = 0 ∧ μ p = p' ∧ ρ p' = 0) ∨
        ((t : ℝ) = 0 ∧ (t' : ℝ) = 1 ∧ μ p' = p ∧ ρ p = 0) := by
  rw [lensMap_apply, lensMap_apply, hf.eq_iff p hp]
  have hm := fun q => strictMono_lensTime H (μ := μ) q
  have one : ∀ (q : Y) (u : Icc (0 : ℝ) 1),
      lensTime ρ χ μ q u = 1 ↔ (u : ℝ) = 1 ∧ ρ (μ q) = 0 := fun q u => by
    refine ⟨fun e => ?_, fun ⟨e, e'⟩ => by rw [e, lensTime_one H, e', sub_zero]⟩
    have h₁ := (hm q).monotone u.2.2
    rw [e, lensTime_one H] at h₁
    have hz : ρ (μ q) = 0 := le_antisymm (by linarith) (H.height_mem _).1
    refine ⟨(hm q).injective ?_, hz⟩
    rw [e, lensTime_one H, hz, sub_zero]
  have zero : ∀ (q : Y) (u : Icc (0 : ℝ) 1),
      lensTime ρ χ μ q u = 0 ↔ (u : ℝ) = 0 ∧ ρ q = 0 := fun q u => by
    refine ⟨fun e => ?_, fun ⟨e, e'⟩ => by rw [e, lensTime_zero H, e']⟩
    have h₁ := (hm q).monotone u.2.1
    rw [e, lensTime_zero H] at h₁
    have hz : ρ q = 0 := le_antisymm h₁ (H.height_mem _).1
    refine ⟨(hm q).injective ?_, hz⟩
    rw [e, lensTime_zero H, hz]
  constructor
  · rintro (⟨rfl, e⟩ | ⟨e₁, e₂, e⟩ | ⟨e₁, e₂, e⟩)
    · exact Or.inl ⟨rfl, Subtype.ext ((hm p).injective (congrArg Subtype.val e))⟩
    · obtain ⟨h₁, -⟩ := (one p t).1 e₁
      obtain ⟨h₂, h₃⟩ := (zero p' t').1 e₂
      exact Or.inr (Or.inl ⟨h₁, h₂, e, h₃⟩)
    · obtain ⟨h₁, h₃⟩ := (zero p t).1 e₁
      obtain ⟨h₂, -⟩ := (one p' t').1 e₂
      exact Or.inr (Or.inr ⟨h₁, h₂, e, h₃⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨e₁, e₂, e, h₃⟩ | ⟨e₁, e₂, e, h₃⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨(one p t).2 ⟨e₁, e ▸ h₃⟩, (zero p' t').2 ⟨e₂, h₃⟩, e⟩)
    · exact Or.inr (Or.inr ⟨(zero p t).2 ⟨e₁, h₃⟩, (one p' t').2 ⟨e₂, e ▸ h₃⟩, e⟩)

omit H hμ in
/-- A point off the binding is no point of the binding. -/
theorem mem_of_book_eq {p p' : Y} (hp : p ∈ U) {t t' : Icc (0 : ℝ) 1}
    (e : f (p, t) = f (p', t')) : p' ∈ U := by
  rcases (hf.eq_iff p hp p' t t').1 e with ⟨rfl, -⟩ | ⟨-, -, rfl⟩ | ⟨-, -, h⟩
  · exact hp
  · exact hf.mapsTo hp
  · by_contra hp'
    have e₁ : f (p', 1) = f (p', 0) := hf.collapse p' hp' 1 0
    have e₂ : f (p, 0) = f (p', 1) := (hf.eq_iff p hp p' 0 1).2 (Or.inr (Or.inr ⟨rfl, rfl, h⟩))
    rcases (hf.eq_iff p hp p' 0 0).1 (e₂.trans e₁) with ⟨rfl, -⟩ | ⟨h₀, -, -⟩ | ⟨-, h₀, -⟩
    · exact hp' hp
    · exact zero_ne_one h₀
    · exact zero_ne_one h₀

/-- A point of the binding and one off it are not identified. -/
theorem mem_iff_of_lensMap_eq {x y : Y × Icc (0 : ℝ) 1}
    (e : lensMap H f hμ x = lensMap H f hμ y) : x.1 ∈ U ↔ y.1 ∈ U :=
  ⟨fun hx => mem_of_book_eq hf hx e, fun hy => mem_of_book_eq hf hy e.symm⟩

/-- **What the pushed book identifies, the book identifies.** -/
theorem book_eq_of_lensMap_eq {x y : Y × Icc (0 : ℝ) 1}
    (e : lensMap H f hμ x = lensMap H f hμ y) : f x = f y := by
  obtain ⟨p, t⟩ := x
  obtain ⟨p', t'⟩ := y
  by_cases hp : p ∈ U
  · rcases (lensMap_eq_iff H hμ hf hp p' t t').1 e with
      ⟨rfl, rfl⟩ | ⟨e₁, e₂, h, -⟩ | ⟨e₁, e₂, h, -⟩
    · rfl
    · exact (hf.eq_iff p hp p' t t').2 (Or.inr (Or.inl ⟨e₁, e₂, h⟩))
    · exact (hf.eq_iff p hp p' t t').2 (Or.inr (Or.inr ⟨e₁, e₂, h⟩))
  · have hp' : p' ∉ U := fun h => hp ((mem_iff_of_lensMap_eq H hμ hf e).2 h)
    rwa [lensMap_of_notMem H hμ hf hp, lensMap_of_notMem H hμ hf hp'] at e

/-- **The collapse of the lens**: the pushed book maps onto the book, and its fibres have two
points at most, one off the binding only over the ends of the intervals. -/
theorem exists_lensCollapse [CompactSpace Y] [T2Space M] :
    ∃ c : C(range (lensMap H f hμ), M), (∀ x, c ⟨_, mem_range_self x⟩ = f x) ∧ Surjective c ∧
      (∀ m, (c ⁻¹' {m}).Finite) ∧
      ∀ (p : Y) (t : Icc (0 : ℝ) 1), (p ∈ U → (t : ℝ) ∈ Ioo (0 : ℝ) 1) →
        ∀ y, c y = f (p, t) → y = ⟨_, mem_range_self (p, t)⟩ := by
  let g : C(Y × Icc (0 : ℝ) 1, range (lensMap H f hμ)) :=
    ⟨rangeFactorization (lensMap H f hμ), (lensMap H f hμ).continuous.subtype_mk _⟩
  have hg : IsQuotientMap g :=
    IsQuotientMap.of_surjective_continuous rangeFactorization_surjective g.continuous
  have hfac : FactorsThrough f g := fun x y e =>
    book_eq_of_lensMap_eq H hμ hf (congrArg Subtype.val e)
  have hc : ∀ x, hg.lift f hfac ⟨_, mem_range_self x⟩ = f x := fun x =>
    DFunLike.congr_fun (hg.lift_comp f hfac) x
  have key : ∀ (p : Y) (t : Icc (0 : ℝ) 1) (y), hg.lift f hfac y = f (p, t) →
      y = ⟨_, mem_range_self (p, t)⟩ ∨ (p ∈ U ∧
        (((t : ℝ) = 1 ∧ y = ⟨_, mem_range_self (μ p, 0)⟩) ∨
          ((t : ℝ) = 0 ∧ ∃ p', μ p' = p ∧ y = ⟨_, mem_range_self (p', 1)⟩))) := by
    rintro p t ⟨_, ⟨p', t'⟩, rfl⟩ e
    rw [hc] at e
    by_cases hp : p ∈ U
    · rcases (hf.eq_iff p hp p' t t').1 e.symm with ⟨rfl, rfl⟩ | ⟨e₁, e₂, rfl⟩ | ⟨e₁, e₂, h⟩
      · exact Or.inl rfl
      · obtain rfl : t' = 0 := Subtype.ext e₂
        exact Or.inr ⟨hp, Or.inl ⟨e₁, rfl⟩⟩
      · obtain rfl : t' = 1 := Subtype.ext e₂
        exact Or.inr ⟨hp, Or.inr ⟨e₁, p', h, rfl⟩⟩
    · have hp' : p' ∉ U := fun h => hp (mem_of_book_eq hf h e)
      exact Or.inl (Subtype.ext ((lensMap_of_notMem H hμ hf hp' t').trans
        (e.trans (lensMap_of_notMem H hμ hf hp t).symm)))
  refine ⟨hg.lift f hfac, hc, fun m => ?_, fun m => ?_, fun p t ht y hy => ?_⟩
  · obtain ⟨x, rfl⟩ := hf.surjective m
    exact ⟨_, hc x⟩
  · obtain ⟨⟨p, t⟩, rfl⟩ := hf.surjective m
    by_cases hp : p ∈ U
    · by_cases h : ∃ p', μ p' = p
      · obtain ⟨p₀, hp₀⟩ := h
        refine ((finite_singleton (⟨_, mem_range_self (p, t)⟩ : range (lensMap H f hμ))).insert
          ⟨_, mem_range_self (μ p, 0)⟩ |>.insert ⟨_, mem_range_self (p₀, 1)⟩).subset fun y hy => ?_
        rcases key p t y hy with e | ⟨-, ⟨-, e⟩ | ⟨-, p', hp', e⟩⟩
        · exact Or.inr (Or.inr e)
        · exact Or.inr (Or.inl e)
        · obtain rfl : p₀ = p' := by
            have hU₀ : p₀ ∈ U := by
              refine mem_of_book_eq hf (p' := p₀) hp (t := 0) (t' := 1) ?_
              exact (hf.eq_iff p hp p₀ 0 1).2 (Or.inr (Or.inr ⟨rfl, rfl, hp₀⟩))
            exact hf.eq_of_map_eq hU₀ (hp'.trans hp₀.symm)
          exact Or.inl e
      · refine ((finite_singleton (⟨_, mem_range_self (p, t)⟩ : range (lensMap H f hμ))).insert
          ⟨_, mem_range_self (μ p, 0)⟩).subset fun y hy => ?_
        rcases key p t y hy with e | ⟨-, ⟨-, e⟩ | ⟨-, p', hp', -⟩⟩
        · exact Or.inr e
        · exact Or.inl e
        · exact absurd ⟨p', hp'⟩ h
    · exact (finite_singleton _).subset fun y hy =>
        (key p t y hy).resolve_right fun h => hp h.1
  · rcases key p t y hy with e | ⟨hp, ⟨e₁, -⟩ | ⟨e₁, -⟩⟩
    · exact e
    · exact absurd e₁ (ht hp).2.ne
    · exact absurd e₁ (ht hp).1.ne'

omit H hf hμ in
variable (ρ f) in
/-- **The lens** over the closed set `A` of the page. -/
def lensSet (A : Set Y) (μ : Y → Y) : Set M :=
  f '' {x | (x.1 ∈ A ∧ (x.2 : ℝ) ≤ ρ x.1) ∨ (μ x.1 ∈ A ∧ 1 - (x.2 : ℝ) ≤ ρ (μ x.1))}

omit hf in
/-- The lens is compact. -/
theorem isCompact_lensSet [CompactSpace Y] {A : Set Y} (hA : IsClosed A) (hμ' : Continuous μ) :
    IsCompact (lensSet ρ f A μ) := by
  refine IsCompact.image (IsClosed.isCompact ?_) f.continuous
  have h₁ : Continuous fun x : Y × Icc (0 : ℝ) 1 => (x.2 : ℝ) := by fun_prop
  exact ((hA.preimage continuous_fst).inter
      (isClosed_le h₁ (H.continuous_height.comp continuous_fst))).union
    ((hA.preimage (hμ'.comp continuous_fst)).inter
      (isClosed_le (continuous_const.sub h₁) (H.continuous_height.comp (hμ'.comp continuous_fst))))

/-- **The pushed book and the lens cover the book.** -/
theorem range_lensMap_union_lensSet {A : Set Y} (hA : ∀ p ∉ A, ρ p = 0) :
    range (lensMap H f hμ) ∪ lensSet ρ f A μ = univ := by
  refine eq_univ_of_forall fun m => ?_
  obtain ⟨⟨p, t⟩, rfl⟩ := hf.surjective m
  by_cases h₀ : p ∈ A ∧ (t : ℝ) ≤ ρ p
  · exact Or.inr ⟨_, Or.inl h₀, rfl⟩
  by_cases h₁ : μ p ∈ A ∧ 1 - (t : ℝ) ≤ ρ (μ p)
  · exact Or.inr ⟨_, Or.inr h₁, rfl⟩
  have lo : ρ p ≤ (t : ℝ) := by
    by_cases hp : p ∈ A
    · exact (not_le.1 fun h => h₀ ⟨hp, h⟩).le
    · exact (hA p hp).le.trans t.2.1
  have hi : (t : ℝ) ≤ 1 - ρ (μ p) := by
    by_cases hp : μ p ∈ A
    · linarith [not_le.1 fun h => h₁ ⟨hp, h⟩]
    · rw [hA _ hp, sub_zero]
      exact t.2.2
  obtain ⟨u, hu, e⟩ := intermediate_value_Icc zero_le_one
    ((continuous_lensTime H hμ).comp (continuous_const.prodMk continuous_id)).continuousOn
    (show (t : ℝ) ∈ Icc (lensTime ρ χ μ p 0) (lensTime ρ χ μ p 1) by
      rw [lensTime_zero H, lensTime_one H]
      exact ⟨lo, hi⟩)
  exact Or.inl ⟨(p, ⟨u, hu⟩), congrArg (fun v => f (p, v)) (Subtype.ext e)⟩

/-- **The pushed book meets the lens in its two faces.** -/
theorem lensMap_inter_lensSet {A : Set Y} {x : Y × Icc (0 : ℝ) 1}
    (hx : lensMap H f hμ x ∈ lensSet ρ f A μ) :
    ∃ y, ((y.2 : ℝ) = 0 ∧ y.1 ∈ A ∨ (y.2 : ℝ) = 1 ∧ μ y.1 ∈ A) ∧
      lensMap H f hμ y = lensMap H f hμ x := by
  obtain ⟨p, t⟩ := x
  obtain ⟨⟨p', t'⟩, ht', e⟩ := hx
  have hm := strictMono_lensTime H (μ := μ) p
  by_cases hp : p ∈ U
  · rw [lensMap_apply] at e
    rcases (hf.eq_iff p hp p' _ t').1 e.symm with ⟨rfl, e'⟩ | ⟨e₁, e₂, rfl⟩ | ⟨e₁, e₂, h⟩
    · have hv : lensTime ρ χ μ p t = (t' : ℝ) := congrArg Subtype.val e'
      rcases ht' with ⟨ha, hle⟩ | ⟨ha, hle⟩
      · refine ⟨(p, t), Or.inl ⟨le_antisymm (hm.le_iff_le.1 ?_) t.2.1, ha⟩, rfl⟩
        rw [lensTime_zero H, hv]
        exact hle
      · refine ⟨(p, t), Or.inr ⟨le_antisymm t.2.2 (hm.le_iff_le.1 ?_), ha⟩, rfl⟩
        rw [lensTime_one H, hv]
        linarith
    · dsimp only at e₁
      have h₁ := hm.monotone t.2.2
      rw [e₁, lensTime_one H] at h₁
      have hz : ρ (μ p) = 0 := le_antisymm (by linarith) (H.height_mem _).1
      have ht1 : (t : ℝ) = 1 := hm.injective (by rw [e₁, lensTime_one H, hz, sub_zero])
      refine ⟨(p, t), Or.inr ⟨ht1, ?_⟩, rfl⟩
      by_contra hne
      rcases ht' with ⟨ha, -⟩ | ⟨-, hle⟩
      · exact hne ha
      · change 1 - (t' : ℝ) ≤ ρ (μ (μ p)) at hle
        have := H.le_half (μ (μ p))
        rw [e₂] at hle
        linarith
    · dsimp only at e₁
      have h₁ := hm.monotone t.2.1
      rw [e₁, lensTime_zero H] at h₁
      have hz : ρ p = 0 := le_antisymm h₁ (H.height_mem _).1
      have ht0 : (t : ℝ) = 0 := hm.injective (by rw [e₁, lensTime_zero H, hz])
      refine ⟨(p, t), Or.inl ⟨ht0, ?_⟩, rfl⟩
      rcases ht' with ⟨-, hle⟩ | ⟨ha, -⟩
      · change (t' : ℝ) ≤ ρ p' at hle
        have := H.le_half p'
        rw [e₂] at hle
        linarith
      · exact h ▸ ha
  · have hp' : p' ∉ U := fun h => hp (mem_of_book_eq hf h e)
    rcases ht' with ⟨ha, -⟩ | ⟨ha, -⟩
    · refine ⟨(p', 0), Or.inl ⟨rfl, ha⟩, ?_⟩
      rw [lensMap_of_notMem H hμ hf hp', hf.collapse p' hp' 0 t', e]
    · refine ⟨(p', 1), Or.inr ⟨rfl, ha⟩, ?_⟩
      rw [lensMap_of_notMem H hμ hf hp', hf.collapse p' hp' 1 t', e]

end FieldTheoryResults.Orbifold

end
