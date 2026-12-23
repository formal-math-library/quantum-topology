/-
Two strips glued one after the other at one outer end of the triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.GlueExist
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Cocycle

/-!
# The cocycle at one outer end

A pair glued along the strip and then to the triangle is, for long necks, the second strip glued
to the triangle with the first glued before it.  Both are framed with one bound as soon as both
gaps are long, so the signs of gluing at one end multiply along the strip.

## Main results

* `FarFloer.Signs.exists_isSideSmall_moved`: a border read at an end is small beyond it.
* `FarFloer.Signs.exists_hasInverse_nested`: framings of the nested gluings.
* `FarFloer.Signs.IsSideSign.cocycle`: the cocycle.
-/

open MeasureTheory Set Filter Topology SingularInstanton
open HeegaardFloer (strip stripTargets stripShift stripForms StripBorder)
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Punctured FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip triangleForms triangleTargets)
open scoped ENNReal

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- **A border read at an end is small beyond it.** -/
theorem exists_isSideSmall_moved {f : StripBorder d} (hψ : ∀ j, f.ψ j ∈ stripTargets d)
    (hQ : ∀ i, (fun u => f.Q u i) ∈ stripForms d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r L, ∀ (σ : ℤˣ), ∀ T ≥ L, ∀ R ≥ 2 * T + r, IsSideSmall σ R δ (sideBorder σ f T) := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  choose x l hx hQl using hQ
  set e : Fin m → StripE d := fun j => (stripSpaces d).tgt ⟨ψ j, hψ j⟩
  choose L₁ hL₁ using fun j => exists_norm_movedTarget_sub_le (p := 4) two_lt_four four_ne_top
    (⟨ψ j, hψ j⟩ : targetSubmodule d) (half_pos hδ)
  choose r₁ hr₁0 hr₁ using fun j =>
    exists_norm_stripTail_le four_ne_top (e j) (show 0 < δ / 100 by positivity)
  set r := (∑ j, |r₁ j|) + ∑ i, |(x i).2|
  have hsum : ∀ j, |L₁ j| ≤ ∑ j, |L₁ j| := fun j =>
    Finset.single_le_sum (f := fun j => |L₁ j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have hr0 : ∀ j, |r₁ j| ≤ r := fun j => le_add_of_le_of_nonneg
    (Finset.single_le_sum (f := fun j => |r₁ j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
    (Finset.sum_nonneg fun i _ => abs_nonneg _)
  have hr2 : ∀ i, |(x i).2| ≤ r := fun i => le_add_of_nonneg_of_le
    (Finset.sum_nonneg fun j _ => abs_nonneg _)
    (Finset.single_le_sum (f := fun i => |(x i).2|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  refine ⟨r + 2, max 4 ((∑ j, |L₁ j|) + (r + 2)), fun σ T hT R hR =>
    ⟨fun j => ?_, fun i => ?_⟩⟩
  · simp only [ge_iff_le, max_le_iff] at hT
    have hj := hsum j
    have hj' := hr0 j
    have hr_nonneg : 0 ≤ r := (abs_nonneg _).trans hj'
    obtain ⟨u, hu, hue⟩ := hr₁ j (r + 1) (by linarith [le_abs_self (r₁ j)])
    have hcut := isShiftCut_sideCut_strip (σ := σ) le_rfl hT.1
    refine ⟨movedTarget_mem (hψ j) σ T,
      ((triangleSpaces d).tgt ⟨movedTarget σ T (ψ j), movedTarget_mem (hψ j) σ T⟩ -
        shiftValue hcut (e j)) + shiftValue hcut u, ?_, ?_⟩
    · refine (norm_add_le _ _).trans ?_
      have h₁ := hL₁ j σ T T (by linarith [le_abs_self (L₁ j)]) le_rfl hT.1
      have h₂ : ‖shiftValue hcut u‖ ≤ 10 * ‖u‖ :=
        (ContinuousLinearMap.le_of_opNorm_le _ (norm_shiftTargets_le hcut) u).trans_eq
          (by norm_num)
      linarith
    · filter_upwards [Lp.coeFn_add
          ((triangleSpaces d).tgt ⟨movedTarget σ T (ψ j), movedTarget_mem (hψ j) σ T⟩ -
            shiftValue hcut (e j)) (shiftValue hcut u),
        Lp.coeFn_sub ((triangleSpaces d).tgt ⟨movedTarget σ T (ψ j), movedTarget_mem (hψ j) σ T⟩)
          (shiftValue hcut (e j)),
        coeFn_shiftValue_smul hcut (e j), coeFn_shiftValue_smul hcut u,
        ae_moveTime hue {0} (sideShift σ T)] with y e₁ e₂ e₃ e₄ e₅ hy
      rw [e₁, Pi.add_apply, e₂, Pi.sub_apply, e₃, e₄, e₅ (by
        show r + 1 < |y.2 - sideShift σ T|
        have h := le_abs_self (((σ : ℤ) : ℝ) * (y.2 - sideShift σ T))
        rw [abs_mul, abs_coe_units, one_mul, mul_sub, mul_sideShift] at h
        linarith)]
      exact sub_add_cancel _ _
  · change Fin n at i
    have hi := hr2 i
    simp only [ge_iff_le, max_le_iff] at hT
    have hL0 : 0 ≤ ∑ j, |L₁ j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    refine ⟨((x i).1, (x i).2 + sideShift σ T), ⟨⟨(hx i).1, mem_univ _⟩, fun h => ?_⟩, l i, ?_,
      fun u => ?_⟩
    · have h2 : (x i).2 + sideShift σ T = 0 := (Prod.ext_iff.1 (mem_singleton_iff.1 h)).2
      have h3 : |sideShift σ T| = |2 * T| := by rw [sideShift, abs_mul, abs_coe_units, one_mul]
      rw [add_eq_zero_iff_eq_neg] at h2
      rw [h2, abs_neg, h3] at hi
      linarith [le_abs_self (2 * T), abs_nonneg (2 * T)]
    · show ((σ : ℤ) : ℝ) * ((x i).2 + sideShift σ T) ≤ R
      rw [mul_add, mul_sideShift]
      have h := le_abs_self (((σ : ℤ) : ℝ) * (x i).2)
      rw [abs_mul, abs_coe_units, one_mul] at h
      linarith
    · exact (congrFun (hQl i) (stripShift (-sideShift σ T) u)).trans (by simp [stripShift])

variable {σ : ℤˣ} {R : ℝ} {W W₁ W₂ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {S S' S'' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {a b c e₁ e₁' e₂ e₂' : Fin d → ℝ}

/-- A piece glued before a junction is joined to what follows the junction. -/
theorem IsJunction.glued (h : IsJunction σ R W S S') {V : ℝ} (hV : 0 < V) :
    IsJunction σ R W S (sideField σ S' S'' V) :=
  ⟨h.1, h.2.1, fun s t ht => by
    rw [sideField, if_neg, h.2.2 s t ht]
    linarith [h.1]⟩

/-- **Nested gluings.**  Gluing the pair is gluing one after the other. -/
theorem sideField_nested (h₂ : IsJunction σ R W₂ S' S'') {T V : ℝ} (hT : 0 < T)
    (hV : R + T ≤ V) :
    sideField σ (sideField σ S S' T) S'' (T + V) = sideField σ S (sideField σ S' S'' V) T := by
  funext p
  have h0 := h₂.1
  have e : sideShift σ (T + V) = sideShift σ T + sideShift σ V := by simp only [sideShift]; ring
  simp only [sideField, moveTime, e, mul_sub, mul_sideShift, sub_sub]
  split_ifs with h h' h'' h' <;> first | rfl | (exfalso; linarith) | skip
  rw [h₂.2.1 p.1 (p.2 - sideShift σ T) (by rw [mul_sub, mul_sideShift]; linarith)]
  exact h₂.2.2 _ _ (by rw [mul_sub, mul_add, mul_sideShift, mul_sideShift]; linarith)

-- the classes of sections of class `W^{1,p}` are slow to unfold
/-- **Framings of nested gluings.**  Once both gaps are long the nested borders frame, with one
bound. -/
theorem exists_hasInverse_nested (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
    (he₁ : IsGeneric e₁) (he₁' : IsGeneric e₁') (he₂ : IsGeneric e₂) (he₂' : IsGeneric e₂')
    (hS : IsTrianglePotential a b c S) (hS' : IsPotential e₁ e₁' S')
    (hS'' : IsPotential e₂ e₂' S'') (h₁ : IsJunction σ R W₁ S S')
    (h₂ : IsJunction σ R W₂ S' S'') {g f' f'' : StripBorder d} (hg : IsTriangleFraming g S)
    (hf' : IsModelFraming f' S') (hf'' : IsModelFraming f'' S'') :
    ∃ C L, ∀ T ≥ L, ∀ V ≥ L, ∀ a' b' c' a'' b'' c'',
      IsTrianglePotential a' b' c' (sideField σ S S' T) →
      IsTrianglePotential a'' b'' c'' (sideField σ S (sideField σ S' S'' V) T) →
        HasInverse (W := TriangleW d) rep (triangleSpaces d)
          (triangleModelMap d (sideField σ S (sideField σ S' S'' V) T))
          (sideAppend σ (sideBorder σ f'' (T + V)) (sideAppend σ (sideBorder σ f' T) g)) C := by
  obtain ⟨C₁, L₁, hin⟩ := exists_hasInverse_sideField (K := ({()} : Set Unit)) isCompact_singleton
    ha hb hc he₁ he₁' (S := fun _ => S) (S' := fun _ => S') (fun _ _ => hS)
    (fun _ _ ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε.le) (fun _ _ => hS')
    (fun _ _ ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε.le) (fun _ _ => h₁)
    (fun _ _ => hg) (fun _ _ => hf')
  obtain ⟨M₂, hM₂⟩ := exists_hasInverse_strip (K := ({()} : Set Unit)) isCompact_singleton he₂
    he₂' (S := fun _ => S'') (fun _ _ => hS'')
    (fun _ _ ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε.le) (fun _ _ => hf'')
  obtain ⟨C, δ, L, hδ, h⟩ :=
    exists_hasInverse_side_lead hf''.1 hf''.2.1 (f'.m + g.m) (max C₁ M₂) zero_le_one
  obtain ⟨R₀, hR₀⟩ := exists_isSideSmall σ hg.1 hg.2.1 hδ
  obtain ⟨r, L₂, hmoved⟩ := exists_isSideSmall_moved hf'.1 hf'.2.1 hδ
  refine ⟨C, max (max L₁ L₂) (max L (max (max (4 * |R₀|) (4 * |r|)) (max (2 * R) 1))),
    fun T hT V hV a' b' c' a'' b'' c'' hA hB => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hT hV
  obtain ⟨⟨tT₁, tT₂⟩, -, -, -, hT1⟩ := hT
  obtain ⟨-, tV, ⟨hVR₀, hVr⟩, hVR, hV1⟩ := hV
  have hR := h₁.1
  have hsmall : IsSideSmall σ (2 * (T + V) - 7 * V / 4) δ (sideAppend σ (sideBorder σ f' T) g) := by
    have hs₁ := hmoved σ T tT₂ (2 * (T + V) - 7 * V / 4) (by linarith [le_abs_self r])
    have hs₂ := hR₀ (2 * (T + V) - 7 * V / 4) (by linarith [le_abs_self R₀])
    rcases Int.units_eq_one_or σ with rfl | rfl <;>
      simp only [sideAppend, neg_neg, firstOf_one, firstOf_neg_one]
    exacts [isSideSmall_append hs₂ hs₁, isSideSmall_append hs₁ hs₂]
  obtain ⟨M, hM⟩ := hS''.exists_bound
  refine HasInverse.sideAppend (h σ (T + V) V tV (by linarith) _ _ _
    (sideField σ S (sideField σ S' S'' V) T) (sideField σ S S' T) S'' _ _ _
    (coeFn_triangleModelMap hB) (coeFn_triangleModelMap hA)
    (isModelMap_spacedStripMap hS''.contDiffOn.continuousOn hM)
    (fun _ _ v => ⟨(norm_mulI v).trans_le (one_mul _).ge, (norm_mulI v).trans_le (one_mul _).ge,
      (norm_mulI v).trans_le (one_mul _).ge⟩) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun x _ hx => ?_) (fun x _ hx => ?_) _
    (by rw [(sideAppend_level σ _ _).1, (sideBorder_level σ _ _).1])
    ((HasInverse.sideAppend (hin T tT₁ () rfl a' b' c' hA) σ).mono (le_max_left _ _)) hsmall
    ((hM₂ () rfl).mono (le_max_right _ _))) σ
  · show sideField σ S (sideField σ S' S'' V) T x = sideField σ S S' T x
    by_cases hh : T ≤ ((σ : ℤ) : ℝ) * x.2
    · rw [sideField, if_pos hh, h₂.eq_triangle hVR (by
        show ((σ : ℤ) : ℝ) * (x.2 - sideShift σ T) ≤ 3 * V / 2
        rw [mul_sub, mul_sideShift]
        linarith), sideField, if_pos hh]
    · rw [sideField, if_neg hh, sideField, if_neg hh]
  · show sideField σ S (sideField σ S' S'' V) T x = S'' (moveTime (sideShift σ (T + V)) x)
    rw [sideField, if_pos (by linarith), h₂.eq_strip hVR (by
      show V / 2 ≤ ((σ : ℤ) : ℝ) * (x.2 - sideShift σ T)
      rw [mul_sub, mul_sideShift]
      linarith)]
    simp only [moveTime, sideShift, sub_sub]
    congr 2
    ring

variable {z y x o : Fin d → ℝ} {s₁ s₂ s₃ sgn₀ sgn₁ sgn₂ : SignFunction d} {k₁ k₂ k₃ kg : ℤ}

/-- A sign of gluing along the strip, read at an end. -/
theorem exists_glueValue_side (hz : IsGeneric z) (hx : IsGeneric x)
    (hg : IsGlueSign (firstOf σ z x) y (firstOf (-σ) z x) (firstOf σ s₂ s₁) (firstOf (-σ) s₂ s₁)
      s₃ kg) (hs₃ : IsModelSign (firstOf σ z x) (firstOf (-σ) z x) s₃) (hR : 0 ≤ R)
    (hS' : IsPotential (firstOf σ y x) (firstOf (-σ) y x) S')
    (hR' : IsStatic (firstOf σ y x) (firstOf (-σ) y x) R S')
    (hS'' : IsPotential (firstOf σ z y) (firstOf (-σ) z y) S'')
    (hR'' : IsStatic (firstOf σ z y) (firstOf (-σ) z y) R S'') {f' f'' : StripBorder d}
    (hf' : IsModelFraming f' S') (hf'' : IsModelFraming f'' S'') :
    ∃ V₀, ∀ V ≥ V₀, ∃ B : StripBorder d, IsModelFraming B (sideField σ S' S'' V) ∧
      (∀ T, sideBorder σ B T = sideAppend σ (sideBorder σ f'' (T + V)) (sideBorder σ f' T)) ∧
      s₃ (sideField σ S' S'' V) B = kg * (sideReorder σ f'' f' * (s₂ S'' f'' * s₁ S' f')) := by
  obtain ⟨V₀, hV₀⟩ : ∃ V₀ : ℝ, ∀ V ≥ V₀,
      IsModelFraming (gluedBorder (firstOf σ f'' f') (firstOf (-σ) f'' f') V)
        (glueField (firstOf σ S'' S') (firstOf (-σ) S'' S') V) ∧
      s₃ (glueField (firstOf σ S'' S') (firstOf (-σ) S'' S') V)
          (gluedBorder (firstOf σ f'' f') (firstOf (-σ) f'' f') V) =
        kg * (sideReorder σ f'' f' * (s₂ S'' f'' * s₁ S' f')) := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;>
      simp only [neg_neg, firstOf_one, firstOf_neg_one, sideReorder] at *
    · obtain ⟨V₀, h⟩ := hg R S' S'' f' f'' hS' hR' hS'' hR'' hf' hf''
      exact ⟨V₀, fun V hV => ⟨(h V hV).1, by rw [(h V hV).2, mul_comm (s₁ _ _)]⟩⟩
    · exact hg R S'' S' f'' f' hS'' hR'' hS' hR' hf'' hf'
  refine ⟨max V₀ (R + 1), fun V hV => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hV
  obtain ⟨hfr, hv⟩ := hV₀ V hV.1
  have hVR : |R| < V := by rw [abs_of_nonneg hR]; linarith
  have hP : IsPotential (firstOf σ z x) (firstOf (-σ) z x)
      (glueField (firstOf σ S'' S') (firstOf (-σ) S'' S') V) := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;>
      simp only [neg_neg, firstOf_one, firstOf_neg_one] at *
    exacts [hS'.glue hR' hS'' hR'' hVR, hS''.glue hR'' hS' hR' hVR]
  rw [sideField_eq_glueField (isJunction_strip hR hR' hR'') (by linarith)]
  exact ⟨_, hfr.translate (isGeneric_firstOf hz hx σ) (isGeneric_firstOf hz hx (-σ)) hP _,
    fun T => sideBorder_gluedBorder σ f'' f' V T,
    (hs₃.translate (Orientation.stripModel d) (isGeneric_firstOf hz hx σ)
      (isGeneric_firstOf hz hx (-σ)) _ _ hP hfr).trans hv⟩

-- the classes of sections of class `W^{1,p}` are slow to unfold
/-- **The cocycle at one outer end.** -/
theorem IsSideSign.cocycle (hz : IsGeneric z) (hy : IsGeneric y) (hx : IsGeneric x)
    (ho : IsGeneric o) (hb : IsGeneric b)
    (hs₁ : IsModelSign (firstOf σ y x) (firstOf (-σ) y x) s₁)
    (hs₂ : IsModelSign (firstOf σ z y) (firstOf (-σ) z y) s₂)
    (hs₃ : IsModelSign (firstOf σ z x) (firstOf (-σ) z x) s₃)
    (hsgn₀ : IsTriangleModelSign (firstOf σ x o) b (firstOf (-σ) x o) sgn₀)
    (hsgn₂ : IsTriangleModelSign (firstOf σ z o) b (firstOf (-σ) z o) sgn₂)
    (hg : IsGlueSign (firstOf σ z x) y (firstOf (-σ) z x) (firstOf σ s₂ s₁) (firstOf (-σ) s₂ s₁)
      s₃ kg)
    (h₁ : IsSideSign σ y x o b s₁ sgn₀ sgn₁ k₁) (h₂ : IsSideSign σ z y o b s₂ sgn₁ sgn₂ k₂)
    (h₃ : IsSideSign σ z x o b s₃ sgn₀ sgn₂ k₃) : k₂ * k₁ = k₃ * kg := by
  obtain ⟨R, S, S', g, f', hS, hR, hS', hR', hgf, hf'⟩ := exists_side_pieces hy hx ho hb σ
  obtain ⟨S'', hS'', hR₀⟩ := exists_static_potential (firstOf σ z y) (firstOf (-σ) z y)
  have hR'' := hR₀.mono hR.1
  have hz₁ := isGeneric_firstOf hz ho σ
  have hz₂ := isGeneric_firstOf hz ho (-σ)
  obtain ⟨f'', hf''⟩ := (realisation d).exists_framing
    ((Orientation.stripModel d).realises _ _ _ (isGeneric_firstOf hz hy σ)
      (isGeneric_firstOf hz hy (-σ)) hS'')
    ((Orientation.stripModel d).isFredholm _ _ _ (isGeneric_firstOf hz hy σ)
      (isGeneric_firstOf hz hy (-σ)) hS'')
  have hR1 := hR.1
  have hJ₁ := isJunction_side hR hR'
  have hJ₂ := isJunction_strip (show 0 ≤ R by linarith) hR' hR''
  obtain ⟨C, L₁, hnest⟩ := exists_hasInverse_nested (isGeneric_firstOf hx ho σ) hb
    (isGeneric_firstOf hx ho (-σ)) (isGeneric_firstOf hy hx σ) (isGeneric_firstOf hy hx (-σ))
    (isGeneric_firstOf hz hy σ) (isGeneric_firstOf hz hy (-σ)) hS hS' hS'' hJ₁ hJ₂ hgf hf' hf''
  obtain ⟨L₂, hP₁⟩ := exists_isTrianglePotential_side σ y x o b R
  obtain ⟨L₃, hP₂⟩ := exists_isTrianglePotential_side σ z x o b R
  obtain ⟨L₄, hSt⟩ := exists_isTriangleStaticPotential_side σ y x o b R
  obtain ⟨L₅, hc'⟩ := exists_isContinuousBorder_sideBorder hf'.1 hf'.2.1
  obtain ⟨L₆, hc''⟩ := exists_isContinuousBorder_sideBorder hf''.1 hf''.2.1
  obtain ⟨A₁, hA₁⟩ := h₁ R S S' g f' hS hR hS' hR' hgf hf'
  obtain ⟨V₀, hV₀⟩ :=
    exists_glueValue_side hz hx hg hs₃ (by linarith) hS' hR' hS'' hR'' hf' hf''
  obtain ⟨L, lL₁, lL₂, lL₃, lL₄, lL₅, lL₆, lR⟩ : ∃ L, L₁ ≤ L ∧ L₂ ≤ L ∧ L₃ ≤ L ∧ L₄ ≤ L ∧
      L₅ ≤ L ∧ L₆ ≤ L ∧ R + 1 ≤ L := by
    refine ⟨|L₁| + |L₂| + |L₃| + |L₄| + |L₅| + |L₆| + (|R| + 1), ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith [le_abs_self L₁, le_abs_self L₂, le_abs_self L₃, le_abs_self L₄, le_abs_self L₅,
        le_abs_self L₆, le_abs_self R, abs_nonneg L₁, abs_nonneg L₂, abs_nonneg L₃, abs_nonneg L₄,
        abs_nonneg L₅, abs_nonneg L₆, abs_nonneg R]
  have hX : ∀ V ≥ L, IsPotential (firstOf σ z x) (firstOf (-σ) z x) (sideField σ S' S'' V) ∧
      IsStatic (firstOf σ z x) (firstOf (-σ) z x) (2 * V + R) (sideField σ S' S'' V) :=
    fun V hV => isPotential_sideField_strip (by linarith) hS' hR' hS'' hR'' (by linarith)
  have hF : ∀ T ≥ L, ∀ V ≥ L,
      IsTrianglePotential (firstOf σ z o) b (firstOf (-σ) z o)
        (sideField σ S (sideField σ S' S'' V) T) ∧
      IsTriangleFraming
        (sideAppend σ (sideBorder σ f'' (T + V)) (sideAppend σ (sideBorder σ f' T) g))
        (sideField σ S (sideField σ S' S'' V) T) := fun T hT V hV => by
    have hA := hP₁ T (lL₂.trans hT) S S' _ hS hS' hJ₁
    have hB := hP₂ T (lL₃.trans hT) S _ _ hS (hX V hV).1 (hJ₁.glued (by linarith))
    exact ⟨hB, (hnest T (lL₁.trans hT) V (lL₁.trans hV) _ _ _ _ _ _ hA hB).isTriangleFraming
      hz₁ hb hz₂ hB⟩
  -- one gluing after the other
  set T₁ := max A₁ L
  obtain ⟨hF₁, v₁⟩ := hA₁ T₁ (le_max_left _ _)
  have hT₁ : L ≤ T₁ := le_max_right _ _
  obtain ⟨A₂, hA₂⟩ := h₂ (2 * T₁ + R) _ S'' _ f'' (hP₁ T₁ (lL₂.trans hT₁) S S' _ hS hS' hJ₁)
    (hSt T₁ (lL₄.trans hT₁) S S' hS hR hS' hR') hS''
    (hR''.mono (by linarith)) hF₁ hf''
  set V₁ := max (A₂ - T₁) (R + T₁ + L)
  obtain ⟨-, v₂⟩ := hA₂ (T₁ + V₁) (by linarith [le_max_left (A₂ - T₁) (R + T₁ + L)])
  have hV₁ : L ≤ V₁ := by linarith [le_max_right (A₂ - T₁) (R + T₁ + L)]
  rw [sideField_nested hJ₂ (by linarith)
    (by linarith [le_max_right (A₂ - T₁) (R + T₁ + L)]), v₁] at v₂
  -- the pair glued at once
  set V₂ := max V₀ L
  have hV₂ : L ≤ V₂ := le_max_right _ _
  obtain ⟨B, hB, hBT, v₃⟩ := hV₀ V₂ (le_max_left _ _)
  obtain ⟨A₃, hA₃⟩ := h₃ (2 * V₂ + R) S _ g B hS (hR.mono (by linarith)) (hX V₂ hV₂).1
    (hX V₂ hV₂).2 hgf hB
  set T₂ := max A₃ L
  obtain ⟨hF₃, v₄⟩ := hA₃ T₂ (le_max_left _ _)
  have hT₂ : L ≤ T₂ := le_max_right _ _
  rw [v₃] at v₄
  have hBm : B.m = f''.m + f'.m ∧ B.n = f''.n + f'.n := by
    constructor
    · rw [← (sideBorder_level σ B T₂).1, hBT, (sideAppend_level σ _ _).1,
        (sideBorder_level σ _ _).1, (sideBorder_level σ _ _).1]
    · rw [← (sideBorder_level σ B T₂).2, hBT, (sideAppend_level σ _ _).2,
        (sideBorder_level σ _ _).2, (sideBorder_level σ _ _).2]
  rw [hBT] at hF₃ v₄
  obtain ⟨hP₄, hF₄⟩ := hF T₂ hT₂ V₂ hV₂
  rw [← hsgn₂.sideAppend_assoc hz₁ hb hz₂ hP₄ σ hF₄ hF₃] at v₄
  -- the two gaps moved
  let T : ℝ → ℝ := fun τ => T₁ + τ * (T₂ - T₁)
  let V : ℝ → ℝ := fun τ => V₁ + τ * (V₂ - V₁)
  have hTc : ContinuousOn T (Icc 0 1) := by fun_prop
  have hVc : ContinuousOn V (Icc 0 1) := by fun_prop
  have hTV : ∀ τ ∈ Icc (0 : ℝ) 1, L ≤ T τ ∧ L ≤ V τ := fun τ hτ => by
    constructor <;> simp only [T, V] <;>
      nlinarith [mul_le_mul_of_nonneg_left hT₁ (sub_nonneg.2 hτ.2),
        mul_le_mul_of_nonneg_left hT₂ hτ.1, mul_le_mul_of_nonneg_left hV₁ (sub_nonneg.2 hτ.2),
        mul_le_mul_of_nonneg_left hV₂ hτ.1]
  have hXc : IsSupContinuous (fun τ => sideField σ S' S'' (V τ)) (Icc 0 1) :=
    isSupContinuous_sideField (A := fun _ => S') (A' := fun _ => S'') (W := fun _ => diagI y)
      (R := R) hVc (fun _ _ => hJ₂) (fun τ hτ => by linarith [(hTV τ hτ).2])
      (fun _ _ ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε.le)
      (fun _ _ ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε.le)
      fun _ _ => ⟨_, _, _, hS'', hR''⟩
  have hmove := hsgn₂.eq_of_continuous hz₁ hb hz₂ isPreconnected_Icc
    (A := fun τ => sideField σ S (sideField σ S' S'' (V τ)) (T τ))
    (β := fun τ => sideAppend σ (sideBorder σ f'' (T τ + V τ))
      (sideAppend σ (sideBorder σ f' (T τ)) g))
    (fun τ hτ => (hF _ (hTV τ hτ).1 _ (hTV τ hτ).2).1)
    (isTriangleSupContinuous_sideField (A := fun _ => S) (W := fun _ => diagI x) (R := R) hTc
      (fun τ hτ => hJ₁.glued (by linarith [(hTV τ hτ).2]))
      (fun τ hτ => by linarith [(hTV τ hτ).1])
      (fun _ _ ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε.le) hXc
      fun τ hτ => ⟨_, _, _, hX _ (hTV τ hτ).2⟩)
    ((hc'' σ _ (fun τ => T τ + V τ) (hTc.add hVc)
      fun τ hτ => by linarith [(hTV τ hτ).1, (hTV τ hτ).2]).sideAppend
      ((hc' σ _ T hTc fun τ hτ => lL₅.trans (hTV τ hτ).1).sideAppend
        (isContinuousBorder_const _ g) σ) σ)
    (fun τ hτ => (hF _ (hTV τ hτ).1 _ (hTV τ hτ).2).2)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  simp only [T, V, zero_mul, add_zero, one_mul, add_sub_cancel] at hmove
  rw [v₂, v₄] at hmove
  -- signs of reordering
  have hr := sideReorder_assoc σ f'' f' g
  have e₁ : sideReorder σ f'' (sideAppend σ (sideBorder σ f' T₁) g) =
      sideReorder σ f'' (sideAppend σ f' g) := sideReorder_congr σ rfl rfl
    (by simp [(sideAppend_level σ _ _).1, (sideBorder_level σ _ _).1])
    (by simp [(sideAppend_level σ _ _).2, (sideBorder_level σ _ _).2])
  have e₂ : sideReorder σ B g = sideReorder σ (sideAppend σ f'' f') g := sideReorder_congr σ
    (by rw [hBm.1, (sideAppend_level σ _ _).1]) (by rw [hBm.2, (sideAppend_level σ _ _).2]) rfl rfl
  rw [e₁, e₂] at hmove
  have hρ : sideReorder σ f'' (sideAppend σ f' g) * sideReorder σ f' g *
      (s₂ S'' f'' * s₁ S' f' * sgn₀ S g) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)))
      (mul_ne_zero (mul_ne_zero (Int.isUnit_iff.2 (hs₂.eq_one_or _ _ hS'' hf'')).ne_zero
        (Int.isUnit_iff.2 (hs₁.eq_one_or _ _ hS' hf')).ne_zero)
        (Int.isUnit_iff.2 (hsgn₀.eq_one_or _ _ hS hgf)).ne_zero)
  refine mul_right_cancel₀ hρ ?_
  linear_combination -hmove - k₃ * kg * (s₂ S'' f'' * s₁ S' f' * sgn₀ S g) * hr

end FarFloer.Signs
