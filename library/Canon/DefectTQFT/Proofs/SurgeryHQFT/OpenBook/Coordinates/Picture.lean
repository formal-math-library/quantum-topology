/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Closure.Straighten
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Closure.StraightTube
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Coordinates.Path
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Coordinates.Retime
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Value

/-!
# The open book seen in straight coordinates

For depths of the word with excursions that start at its top and end at its bottom, one isotopy of
space with compact support carries the points of the open book near a compact set of straight
points to an upright copy of their straight coordinates, the strands of the closed braid to the
centres in that copy, and short vertical segments at the strands to vertical segments.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Coordinates.pictureSet`: the straight points of a set in
  every period, and the centres.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Coordinates.exists_straightPicture`: the isotopy.
-/

open Set Filter Function Topology Manifold
open Complex (I)
open scoped ContDiff Real

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Coordinates

open Model (IsCentres centres mid)

variable {n : ℕ} {W : List (Fin (n - 1) × Bool)} {σ : ℝ → ℝ} {η m : ℝ} {K : Set (ℝ × ℂ)}

/-! ### Room around the straight points -/

/-- A point off the slits with room `η` from the centres, whose gauges stay within reach of the
shrinking by `m`. -/
def HasRoom (η m : ℝ) (c : Fin n → ℂ) (z : ℂ) : Prop :=
  OffSlits c z ∧ z ∈ openHexagon n ∧ (∀ k, η < ‖z - c k‖) ∧
    ∀ r ∈ Icc (0 : ℝ) 1, m * ‖gauged c r z - mid n‖ < ((n : ℝ) + 1) / 2

theorem hasRoom_comp_perm {c : Fin n → ℂ} (e : Equiv.Perm (Fin n)) {z : ℂ} :
    HasRoom η m (c ∘ e) z ↔ HasRoom η m c z := by
  simp only [HasRoom, offSlits_comp_perm, gauged_comp_perm]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr
    (e.surjective.forall (p := fun k => η < ‖z - c k‖)).symm Iff.rfl))

/-- A compact set of straight points has room. -/
theorem exists_hasRoom (hσ : Continuous σ) (hK : IsCompact K)
    (hKd : ∀ y ∈ K, y.2 ∈ Cell.straightDomain (centres W (σ y.1))) :
    ∃ η m, 0 < η ∧ η ≤ 1 / 10 ∧ 0 < m ∧ m ≤ straightScale n ∧
      ∀ y ∈ K, HasRoom η m (centres W (σ y.1)) y.2 := by
  have hcont : Continuous fun t => centres W (σ t) := (Model.continuous_centres W).comp hσ
  have h : ∀ k, ∃ a, (0 : ℝ) < a ∧ ∀ y ∈ K, a ≤ ‖y.2 - centres W (σ y.1) k‖ := fun k =>
    hK.exists_forall_le' (continuous_snd.sub
      (((continuous_apply k).comp hcont).comp continuous_fst)).norm.continuousOn fun y hy => by
      refine norm_pos_iff.2 (sub_ne_zero.2 fun e => ?_)
      have := (offSlits_of_mem_straightDomain (hKd y hy)).1 k (by simp [Model.frame, e])
      rw [e] at this
      norm_num [Model.frame] at this
  choose a ha ha' using h
  obtain ⟨η, hη, hle⟩ : ∃ η > 0, ∀ k, η ≤ a k := by
    rcases isEmpty_or_nonempty (Fin n) with h | h
    · exact ⟨1, one_pos, fun k => h.elim k⟩
    · obtain ⟨k₀, hk₀⟩ := Finite.exists_min a
      exact ⟨a k₀, ha k₀, hk₀⟩
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (f := fun x : ℝ × ℝ × ℂ => gauged (centres W (σ x.2.1)) x.1 x.2.2 - mid n) fun x hx => by
      obtain ⟨hoff, hhex⟩ := offSlits_of_mem_straightDomain (hKd x.2 hx.2)
      exact ((((contDiffAt_gauged (Model.isCentres_strand W _) hoff hhex).continuousAt).comp
        (f := fun x : ℝ × ℝ × ℂ => (x.1, centres W (σ x.2.1), x.2.2))
        (continuousAt_fst.prodMk ((hcont.comp (continuous_fst.comp continuous_snd)
          ).continuousAt.prodMk continuousAt_snd.snd))).sub
          continuousAt_const).continuousWithinAt
  refine ⟨min (η / 2) (1 / 10), min (straightScale n) (((n : ℝ) + 1) / 2 / (max B 0 + 1)),
    by positivity, min_le_right _ _, lt_min (straightScale_pos n) (by positivity),
    min_le_left _ _, fun y hy => ?_⟩
  obtain ⟨hoff, hhex⟩ := offSlits_of_mem_straightDomain (hKd y hy)
  refine ⟨hoff, hhex, fun k => ?_, fun r hr => ?_⟩
  · linarith [min_le_left (η / 2) (1 / 10 : ℝ), ha' k y hy, hle k]
  · calc _ ≤ ((n : ℝ) + 1) / 2 / (max B 0 + 1) * max B 0 :=
          mul_le_mul (min_le_right _ _) ((hB (r, y) ⟨hr, hy⟩).trans (le_max_left _ _))
            (norm_nonneg _) (by positivity)
      _ < _ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [le_max_right B 0, (n.cast_nonneg : (0 : ℝ) ≤ n)]

/-! ### The periodic set of straight points -/

/-- The points of `K` in every period, and the centres. -/
def pictureSet (W : List (Fin (n - 1) × Bool)) (σ : ℝ → ℝ) (K : Set (ℝ × ℂ)) : Set (ℝ × ℂ) :=
  {y | (∃ j : ℤ, (y.1 + (j : ℝ), y.2) ∈ K) ∨ ∃ k, y.2 = turning W σ y.1 k}

theorem add_int_mem_pictureSet (t : ℝ) (z : ℂ) (j : ℤ) (h : (t, z) ∈ pictureSet W σ K) :
    (t + j, z) ∈ pictureSet W σ K := by
  rcases h with ⟨j', h⟩ | ⟨k, hk⟩
  · exact Or.inl ⟨j' - j, by simpa [add_assoc] using h⟩
  · exact Or.inr ⟨k, by rw [turning_add_int]; exact hk⟩

theorem centre_mem_pictureSet (h₀ : σ 0 = 0) (h₁ : σ 1 = W.length) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (k : Fin n) : (t, centres W (σ t) k) ∈ pictureSet W σ K := by
  obtain ⟨e, he⟩ := turning_perm h₀ h₁ ht
  exact Or.inr ⟨e k, congrFun he k⟩

theorem cases_of_mem_pictureSet (h₀ : σ 0 = 0) (h₁ : σ 1 = W.length)
    (hKI : ∀ y ∈ K, y.1 ∈ Icc (0 : ℝ) 1)
    (hroom : ∀ y ∈ K, HasRoom η m (centres W (σ y.1)) y.2) {t : ℝ} {z : ℂ}
    (h : (t, z) ∈ pictureSet W σ K) :
    (∃ k, z = turning W σ t k) ∨ HasRoom η m (turning W σ t) z := by
  rcases h with ⟨j, hj⟩ | hk
  · obtain ⟨e, he⟩ := turning_perm h₀ h₁ (hKI _ hj)
    dsimp only at he
    rw [turning_add_int] at he
    have h := hroom _ hj
    rw [he, hasRoom_comp_perm] at h
    exact Or.inr h
  · exact Or.inl hk

theorem admissible_of_mem_pictureSet (h₀ : σ 0 = 0) (h₁ : σ 1 = W.length) (hη : 0 < η)
    (hKI : ∀ y ∈ K, y.1 ∈ Icc (0 : ℝ) 1)
    (hroom : ∀ y ∈ K, HasRoom η m (centres W (σ y.1)) y.2) {t : ℝ} {z : ℂ}
    (h : (t, z) ∈ pictureSet W σ K) : Admissible η (turning W σ t) z := by
  rcases cases_of_mem_pictureSet h₀ h₁ hKI hroom h with ⟨k, rfl⟩ | h
  · exact ⟨mem_openHexagon_of_near (isCentres_turning (W := W) (σ := σ) t) (k := k) (by simp),
      Or.inr ⟨k, by simpa using hη⟩⟩
  · exact ⟨h.2.1, Or.inl ⟨h.1, h.2.2.1⟩⟩

theorem isCompact_pictureSet_inter (hσ : Continuous σ) (h₀ : σ 0 = 0) (h₁ : σ 1 = W.length)
    (hK : IsCompact K) (hKI : ∀ y ∈ K, y.1 ∈ Icc (0 : ℝ) 1) :
    IsCompact (pictureSet W σ K ∩ Icc (0 : ℝ) 1 ×ˢ univ) := by
  have hset : pictureSet W σ K ∩ Icc (0 : ℝ) 1 ×ˢ univ =
      ((⋃ j : ({-1, 0, 1} : Finset ℤ),
        (fun y : ℝ × ℂ => (y.1 - ((j : ℤ) : ℝ), y.2)) '' K) ∩ Icc (0 : ℝ) 1 ×ˢ univ) ∪
      ⋃ k, (fun t => (t, centres W (σ t) k)) '' Icc (0 : ℝ) 1 := by
    ext ⟨t, z⟩
    constructor
    · rintro ⟨⟨j, hj⟩ | ⟨k, hk⟩, ht, -⟩
      · refine Or.inl ⟨mem_iUnion.2 ⟨⟨j, ?_⟩, _, hj, by simp⟩, ht, mem_univ _⟩
        have hj' := hKI _ hj
        have h1 : (-1 : ℤ) ≤ j := by
          have : (-1 : ℝ) ≤ j := by linarith [hj'.1, ht.2]
          exact_mod_cast this
        have h2 : j ≤ 1 := by
          have : (j : ℝ) ≤ 1 := by linarith [hj'.2, ht.1]
          exact_mod_cast this
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      · obtain ⟨e, he⟩ := turning_perm h₀ h₁ ht
        refine Or.inr (mem_iUnion.2 ⟨e.symm k, t, ht, Prod.ext rfl ?_⟩)
        show centres W (σ t) (e.symm k) = z
        rw [he, comp_apply, Equiv.apply_symm_apply, ← hk]
    · rintro (⟨hu, ht, -⟩ | hu)
      · obtain ⟨j, ⟨s, z'⟩, hs, e⟩ := mem_iUnion.1 hu
        obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ e
        exact ⟨Or.inl ⟨j, by simpa using hs⟩, ht, mem_univ _⟩
      · obtain ⟨k, s, hs, e⟩ := mem_iUnion.1 hu
        obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ e
        exact ⟨centre_mem_pictureSet h₀ h₁ hs k, hs, mem_univ _⟩
  rw [hset]
  exact ((isCompact_iUnion fun j => hK.image (by fun_prop)).inter_right
    (isClosed_Icc.prod isClosed_univ)).union
    (isCompact_iUnion fun k => isCompact_Icc.image
      (continuous_id.prodMk ((continuous_apply k).comp ((Model.continuous_centres W).comp hσ))))

/-! ### The family of pages -/

/-- The centres near a time, renumbered. -/
theorem isCentres_of_turning_eq {C : Fin n → ℂ} {t : ℝ}
    (h : ∃ e : Equiv.Perm (Fin n), turning W σ t = C ∘ e) : IsCentres C := by
  obtain ⟨e, he⟩ := h
  have hct : IsCentres (turning W σ t) := isCentres_turning t
  have e' : C = turning W σ t ∘ e.symm := by
    rw [he]; ext k; simp
  rw [e']
  exact ⟨fun k => hct.re_mem _, fun k => hct.abs_im_le _, fun j k hjk =>
    hct.apart _ _ (e.symm.injective.ne hjk)⟩

/-- **An isotopy of space that reads the path from the straight page at its end.** -/
theorem exists_pathFamily (hσ : ContDiff ℝ ∞ σ) {ε : ℝ} (hε : 0 < ε)
    (h₀ : ∀ t ≤ ε, σ t = 0) (h₁ : ∀ t, 1 - ε ≤ t → σ t = W.length)
    (hη₀ : 0 < η) (hη : η ≤ 1 / 10) (hm : 0 < m) (hm' : m ≤ straightScale n)
    (hK : IsCompact K) (hKI : ∀ y ∈ K, y.1 ∈ Icc (0 : ℝ) 1)
    (hroom : ∀ y ∈ K, HasRoom η m (centres W (σ y.1)) y.2) :
    ∃ Θ, IsSupportedFamily univ Θ ∧ ∀ t z, (t, z) ∈ pictureSet W σ K →
      ∀ᶠ x in 𝓝 (t, straightPos n z), Θ 1 (spot n x.2 x.1) =
        spot n (pathAt η m 0 (turning W σ x.1) (straightInv n x.2)) x.1 := by
  have hend : σ 0 = 0 ∧ σ 1 = W.length := ⟨h₀ 0 hε.le, h₁ 1 (by linarith)⟩
  set S := pictureSet W σ K
  have hadm : ∀ t z, (t, z) ∈ S → Admissible η (turning W σ t) z := fun t z h =>
    admissible_of_mem_pictureSet hend.1 hend.2 hη₀ hKI hroom h
  have hcases : ∀ t z, (t, z) ∈ S →
      (∃ k, z = turning W σ t k) ∨ HasRoom η m (turning W σ t) z := fun t z h =>
    cases_of_mem_pictureSet hend.1 hend.2 hKI hroom h
  set Ω : Set (ℝ × ℂ) := {y | Admissible η (turning W σ y.1) (straightInv n y.2)}
  set P : ℝ → ℝ → ℂ → ℂ :=
    fun r t y => pathAt η m (1 - r) (turning W σ t) (straightInv n y) with hP
  have hΩ : IsOpen Ω := isOpen_iff_mem_nhds.2 fun y hy => by
    obtain ⟨C, hC, hev⟩ := exists_turning_lift (W := W) hσ hε h₀ h₁ y.1
    obtain ⟨e, he⟩ := hev.self_of_nhds
    have hcontC : Continuous fun x : ℝ × ℂ => (C x.1, straightInv n x.2) :=
      (hC.continuous.comp continuous_fst).prodMk
        ((contDiff_straightInv n).continuous.comp continuous_snd)
    have hy' : (C y.1, straightInv n y.2) ∈ {x : (Fin n → ℂ) × ℂ | Admissible η x.1 x.2} :=
      (admissible_comp_perm e).1 (he ▸ hy)
    filter_upwards [(continuous_fst (X := ℝ) (Y := ℂ)).continuousAt.eventually hev,
      hcontC.continuousAt.preimage_mem_nhds ((isOpen_admissible η).mem_nhds hy')]
      with x ⟨e', he'⟩ hx
    show Admissible η (turning W σ x.1) (straightInv n x.2)
    rw [he', admissible_comp_perm]
    exact hx
  have hPsm : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ × ℂ => P x.1 x.2.1 x.2.2) (univ ×ˢ Ω) := by
    rintro ⟨r, t, y⟩ ⟨-, hy⟩
    obtain ⟨C, hC, hev⟩ := exists_turning_lift (W := W) hσ hε h₀ h₁ t
    obtain ⟨e, he⟩ := hev.self_of_nhds
    have hadm' : Admissible η (C t) (straightInv n y) := (admissible_comp_perm e).1 (he ▸ hy)
    refine ((ContDiffAt.comp (g := fun x : ℝ × ℝ × ℂ => pathAt η m x.1 (C x.2.1) x.2.2)
      (f := fun x : ℝ × ℝ × ℂ => (1 - x.1, x.2.1, straightInv n x.2.2)) (r, t, y)
      (contDiffAt_pathAt (isCentres_of_turning_eq ⟨e, he⟩) hη (1 - r) hadm' hC rfl
        (hev.mono fun _ => isCentres_of_turning_eq))
      ((contDiffAt_const.sub contDiffAt_fst).prodMk (contDiffAt_snd.fst.prodMk
        ((contDiff_straightInv n).comp (contDiff_snd.comp contDiff_snd)).contDiffAt))
      ).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(continuous_fst.comp continuous_snd).continuousAt.eventually hev]
      with x ⟨e', he'⟩
    simp only [comp_apply] at he'
    show pathAt η m (1 - x.1) (turning W σ x.2.1) (straightInv n x.2.2) = _
    rw [he', pathAt_comp_perm (isCentres_of_turning_eq ⟨e', he'⟩) hη]
    rfl
  have hdiff : ∀ r t z, (t, z) ∈ S → DifferentiableAt ℝ (pathAt η m r (turning W σ t)) z :=
    fun r t z hz => ((contDiffAt_pathAt (isCentres_turning t) hη r (hadm _ _ hz)
      (C := fun _ => turning W σ t) (t := t) contDiff_const rfl
      (Eventually.of_forall fun _ => isCentres_turning t)).comp (f := fun v : ℂ => (r, t, v)) z
        (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))).differentiableAt
          (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  have hcpt : IsCompact
      ({y : ℝ × ℂ | (y.1, straightInv n y.2) ∈ S} ∩ Icc (0 : ℝ) 1 ×ˢ univ) := by
    have e : {y : ℝ × ℂ | (y.1, straightInv n y.2) ∈ S} ∩ Icc (0 : ℝ) 1 ×ˢ univ =
        (fun y : ℝ × ℂ => (y.1, straightPos n y.2)) '' (S ∩ Icc (0 : ℝ) 1 ×ˢ univ) := by
      ext ⟨t, y⟩
      constructor
      · rintro ⟨h, ht, -⟩
        exact ⟨(t, straightInv n y), ⟨h, ht, mem_univ _⟩, by simp [straightPos_straightInv]⟩
      · rintro ⟨⟨t', z⟩, ⟨h, ht, -⟩, e⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ e
        exact ⟨by simpa [straightInv_straightPos] using h, ht, mem_univ _⟩
    rw [e]
    exact (isCompact_pictureSet_inter hσ.continuous hend.1 hend.2 hK hKI).image
      (continuous_fst.prodMk ((contDiff_straightPos n).continuous.comp continuous_snd))
  obtain ⟨Θ, hΘ, hgerm⟩ := exists_pageFamily (f := P) (Ω := Ω)
    (K := {y : ℝ × ℂ | (y.1, straightInv n y.2) ∈ S}) hΩ
    (fun y hy => by
      rw [← straightPos_straightInv (n := n) y.2]
      exact re_straightPos_lt hy.1)
    (fun t z j h => by
      show Admissible η (turning W σ (t + j)) _
      rw [turning_add_int]
      exact h)
    (fun y hy => hadm _ _ hy) (fun t z j h => add_int_mem_pictureSet _ _ j h) hcpt hPsm
    (fun r t y j => by simp only [hP, turning_add_int])
    (fun y hy => by simp only [hP, sub_zero, pathAt_one hy.1, straightPos_straightInv])
    (fun r hr y hy => by
      have hr' : 1 - r ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
      show (pathAt η m (1 - r) (turning W σ y.1) (straightInv n y.2)).re < n
      have hc := isCentres_turning (W := W) (σ := σ) y.1
      rcases hcases _ _ hy with ⟨k, hk⟩ | h
      · rw [hk, pathAt_centre hc hη₀ hη]
        exact re_placed_centre_lt hc hm hm' _ k
      · rw [pathAt_of_far _ h.2.2.1]
        exact re_placed_lt hc hm hm' _ h.1 h.2.1 (h.2.2.2 _ hr'))
    (fun r _ t y y' hy hy' e => by
      have hc := isCentres_turning (W := W) (σ := σ) t
      have hinj := placed_injective (n := n) hm hm' (1 - r)
      refine (show LeftInverse (straightPos n) (straightInv n) from
        straightPos_straightInv).injective ?_
      simp only [hP] at e
      rcases hcases _ _ hy with ⟨k, hk⟩ | h <;> rcases hcases _ _ hy' with ⟨k', hk'⟩ | h'
      · rw [hk, hk', pathAt_centre hc hη₀ hη, pathAt_centre hc hη₀ hη] at e
        rw [hk, hk']
        exact hinj e
      · rw [hk, pathAt_centre hc hη₀ hη, pathAt_of_far _ h'.2.2.1] at e
        exact absurd (hinj e.symm) (gauged_ne hc _ h'.1 h'.2.1 k)
      · rw [hk', pathAt_centre hc hη₀ hη, pathAt_of_far _ h.2.2.1] at e
        exact absurd (hinj e) (gauged_ne hc _ h.1 h.2.1 k')
      · rw [pathAt_of_far _ h.2.2.1, pathAt_of_far _ h'.2.2.1] at e
        exact gauged_injOn hc _ ⟨h.1, h.2.1⟩ ⟨h'.1, h'.2.1⟩ (hinj e))
    (fun r _ y hy => by
      have hinv : HasFDerivAt (straightInv n) (fderiv ℝ (straightInv n) y.2) y.2 :=
        ((contDiff_straightInv n).differentiable (by simp) y.2).hasFDerivAt
      have hb : Bijective (fderiv ℝ (straightInv n) y.2) := by
        have h := (((hasFDerivAt_id (𝕜 := ℝ) y.2).sub_const (mid n : ℂ)).const_smul
          (straightScale n)⁻¹).const_add (mid n : ℂ)
        rw [show fderiv ℝ (straightInv n) y.2 = _ from h.fderiv]
        refine bijective_of_kernel fun v hv => ?_
        simpa [(straightScale_pos n).ne'] using hv
      rw [show P r y.1 = pathAt η m (1 - r) (turning W σ y.1) ∘ straightInv n from rfl,
        fderiv_comp y.2 (hdiff _ _ _ hy) hinv.differentiableAt]
      exact (bijective_fderiv_pathAt (isCentres_turning y.1) hη hm hm' _
        (hadm _ _ hy)).comp hb)
  refine ⟨Θ, hΘ, fun t z h => ?_⟩
  have hmem : (t, straightPos n z) ∈ {y : ℝ × ℂ | (y.1, straightInv n y.2) ∈ S} := by
    simpa [straightInv_straightPos] using h
  simpa only [hP, sub_self] using hgerm _ hmem

/-! ### The strands and the book -/

/-- Short vertical segments at the centres of the upright copy come from such segments at the
centres. -/
theorem eventually_segment (hσ : Continuous σ) (hη₀ : 0 < η) (hη : η ≤ 1 / 10)
    (h₀ : σ 0 = 0) (h₁ : σ 1 = W.length) {Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΘ : ∀ t z, (t, z) ∈ pictureSet W σ K → ∀ᶠ x in 𝓝 (t, straightPos n z),
      Θ 1 (spot n x.2 x.1) = spot n (pathAt η m 0 (turning W σ x.1) (straightInv n x.2)) x.1)
    (k : Fin n) : ∀ᶠ u : ℝ in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      Θ 1 (spot n (straightPos n (centres W (σ t) k) - u * I) t) =
        spot n (centres W (σ t) k - u * I) t := by
  suffices h : ∀ᶠ u : ℝ in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Icc (0 : ℝ) 1 →
      Θ 1 (spot n (straightPos n (centres W (σ t) k) - u * I) t) =
        spot n (centres W (σ t) k - u * I) t from h.mono fun u h t ht => h t ht ht
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
  have hcy : Continuous fun x : ℝ × ℝ =>
      (x.2, straightPos n (centres W (σ x.2) k) - x.1 * I) :=
    continuous_snd.prodMk ((((contDiff_straightPos n).continuous.comp
      (((continuous_apply k).comp ((Model.continuous_centres W).comp hσ)).comp
        continuous_snd))).sub
        ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const))
  have h1 := (hcy.continuousAt (x := (0, t))).tendsto.eventually
    (show ∀ᶠ x in 𝓝 ((t, straightPos n (centres W (σ t) k) - ((0 : ℝ) : ℂ) * I)),
      Θ 1 (spot n x.2 x.1) = spot n (pathAt η m 0 (turning W σ x.1) (straightInv n x.2)) x.1 by
      simpa using hΘ _ _ (centre_mem_pictureSet h₀ h₁ ht k))
  have h2 : ∀ᶠ x : ℝ × ℝ in 𝓝 (0, t), |x.1| < η * straightScale n :=
    (continuous_fst.abs.continuousAt).eventually_lt continuousAt_const
      (by simpa using mul_pos hη₀ (straightScale_pos n))
  filter_upwards [h1, h2] with ⟨u, t'⟩ hx hu ht'
  dsimp only at hx hu ht' ⊢
  have hz : straightInv n (straightPos n (centres W (σ t') k) - u * I) =
      centres W (σ t') k + ((-u / straightScale n : ℝ) : ℂ) * I := by
    conv_rhs => rw [← straightInv_straightPos (n := n) (centres W (σ t') k)]
    simp only [straightInv, Complex.real_smul]
    push_cast
    ring
  obtain ⟨e', he'⟩ := turning_perm h₀ h₁ ht'
  have hct : IsCentres (turning W σ t') := isCentres_turning t'
  rw [hx, hz, ← pathAt_comp_perm hct hη 0 e', ← he',
    pathAt_strand (Model.isCentres_strand W _) hη 0 (k := k) (by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (straightScale_pos n),
        div_lt_iff₀ (straightScale_pos n)]
      exact hu),
    placed_zero, add_sub_cancel_left, Complex.real_smul]
  congr 1
  have : (straightScale n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (straightScale_pos n).ne'
  push_cast
  field_simp
  ring

/-- Near a straight point with room the path starts at the book. -/
theorem eventually_bookPoint (hσ : ContDiff ℝ ∞ σ) {ε : ℝ} (hε : 0 < ε)
    (h₀ : ∀ t ≤ ε, σ t = 0) (h₁ : ∀ t, 1 - ε ≤ t → σ t = W.length) {y : ℝ × ℂ}
    (hy : y.1 ∈ Icc (0 : ℝ) 1) (hroom : HasRoom η m (centres W (σ y.1)) y.2) :
    ∀ᶠ x in 𝓝 y,
      (bookPos n (turnInv W (σ (Int.fract x.1))
        (Cell.bookPoint (centres W (σ (Int.fract x.1))) x.2))).re < n ∧
      pathAt η m 0 (turning W σ x.1) x.2 = turn W (σ (Int.fract x.1)) (bookPos n
        (turnInv W (σ (Int.fract x.1))
          (Cell.bookPoint (centres W (σ (Int.fract x.1))) x.2))) := by
  obtain ⟨e, he⟩ := turning_perm (h₀ 0 hε.le) (h₁ 1 (by linarith)) hy
  rw [he, hasRoom_comp_perm] at hroom
  obtain ⟨C, hC, hev⟩ := exists_turning_lift (W := W) hσ hε h₀ h₁ y.1
  obtain ⟨e₀, he₀⟩ := hev.self_of_nhds
  rw [he₀, hasRoom_comp_perm] at hroom
  have hopen : IsOpen ({x : (Fin n → ℂ) × ℂ | OffSlits x.1 x.2} ∩
      {x | ∀ k, η < ‖x.2 - x.1 k‖}) := isOpen_offSlits.inter (by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (by fun_prop))
  have hcz : Continuous fun x : ℝ × ℂ => (C x.1, x.2) :=
    (hC.continuous.comp continuous_fst).prodMk continuous_snd
  filter_upwards [(continuous_fst (X := ℝ) (Y := ℂ)).continuousAt.eventually hev,
    hcz.continuousAt.preimage_mem_nhds (hopen.mem_nhds ⟨hroom.1, hroom.2.2.1⟩),
    (isOpen_openHexagon n).preimage continuous_snd |>.mem_nhds hroom.2.1]
    with x ⟨e', he'⟩ ⟨hoffC, hfarC⟩ hhex
  have hoff : OffSlits (turning W σ x.1) x.2 := by
    rw [he', offSlits_comp_perm]
    exact hoffC
  have hfar : ∀ k, η < ‖x.2 - turning W σ x.1 k‖ := fun k => by
    rw [he']
    exact hfarC (e' k)
  obtain ⟨hre, hturn⟩ := turn_bookPos_bookPoint W (σ (Int.fract x.1)) hoff hhex
  exact ⟨hre, by rw [hturn, pathAt_of_far _ hfar, placed_zero]; rfl⟩

/-- Every point of a closed braid is the point of a strand at a time of the interval. -/
theorem exists_linkStrand_eq {w : List (Fin (n - 1) × Bool)} {M : ℕ} {f : Fin M → Fin n}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) M} (hL : Braid.IsClosedBraidFrom w f L)
    (i : Fin M) (s : ℝ) :
    ∃ k : Fin n, ∃ t ∈ Icc (0 : ℝ) 1,
      linkStrand L i s = spot n (Braid.strand w k (w.length * t)) t := by
  set p : ℝ := (Function.minimalPeriod (Braid.strandPerm w) (f i) : ℝ)
  refine ⟨(Braid.strandPerm w ^ ⌊p * s⌋) (f i), Int.fract (p * s),
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
  rw [linkStrand, hL.2, spot,
    show p * (2 * π * s) = 2 * π * (Int.fract (p * s) + ⌊p * s⌋) by
      rw [Int.fract_add_floor]; ring,
    strandPos_turn w _ _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, mul_add,
    show 2 * π * (⌊p * s⌋ : ℝ) = (⌊p * s⌋ : ℝ) * (2 * π) by ring,
    Braid.ClosedBraid.cyl_add_int_mul_two_pi]

variable {l w : List (Fin (n - 1) × Bool)}

/-- **The open book in straight coordinates.**  For depths `σ` of the word with excursions, at
rest near both ends, and a compact set of straight points there is an isotopy of space with
compact support that carries the book points near the set to the upright copy of their straight
coordinates, the strands to the centres of the upright copy, and short vertical segments at the
strands to vertical segments. -/
theorem exists_straightPicture (hσ : ContDiff ℝ ∞ σ) {ε : ℝ} (hε : 0 < ε)
    (h₀ : ∀ t ≤ ε, σ t = 0)
    (h₁ : ∀ t, 1 - ε ≤ t → σ t = (Stages.excursion l ++ w).length)
    (hK : IsCompact K) (hKI : ∀ y ∈ K, y.1 ∈ Icc (0 : ℝ) 1)
    (hKd : ∀ y ∈ K, y.2 ∈ Cell.straightDomain (centres (Stages.excursion l ++ w) (σ y.1)))
    {M : ℕ} {f : Fin M → Fin n} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) M}
    (hL : Braid.IsClosedBraidFrom w f L) :
    ∃ Φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, IsSupportedFamily univ Φ ∧
      (∃ δ > 0, ∀ i s, ∀ u ∈ Icc (0 : ℝ) δ,
        Φ 1 (linkStrand L i s + (0, 0, u)) = Φ 1 (linkStrand L i s) + (0, 0, u)) ∧
      (∀ k : Fin n, ∀ t ∈ Icc (0 : ℝ) 1,
        Φ 1 (spot n (Braid.strand w k (w.length * t)) t) =
          spot n (straightPos n (centres (Stages.excursion l ++ w) (σ t) k)) t) ∧
      ∀ y ∈ K, ∀ᶠ x in 𝓝 y,
        Φ 1 (spot n (turn w (w.length * Int.fract x.1) (bookPos n
          (turnInv (Stages.excursion l ++ w) (σ (Int.fract x.1))
            (Cell.bookPoint (centres (Stages.excursion l ++ w) (σ (Int.fract x.1))) x.2))))
              (Int.fract x.1)) =
          spot n (straightPos n x.2) (Int.fract x.1) := by
  set W := Stages.excursion l ++ w
  have hend : σ 0 = 0 ∧ σ 1 = W.length := ⟨h₀ 0 hε.le, h₁ 1 (by linarith)⟩
  obtain ⟨η, m, hη₀, hη, hm, hm', hroom⟩ := exists_hasRoom hσ.continuous hK hKd
  obtain ⟨Θ, hΘ, hgerm⟩ := exists_pathFamily hσ hε h₀ h₁ hη₀ hη hm hm' hK hKI hroom
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  obtain ⟨Θr, hΘr, hret⟩ := exists_retime l w hσ (fun t ht => (h₀ t (by linarith)).le)
    fun t ht => (h₁ t (by linarith)).ge
  obtain ⟨δ₁, hδ₁, hδ⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 fun k =>
    eventually_segment hσ.continuous hη₀ hη hend.1 hend.2 hgerm k)
  set δ := min (δ₁ / 2) (1 / 10) with hδdef
  have hδ0 : 0 < δ := by positivity
  have hstrand : ∀ k : Fin n, ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) δ,
      Θ' 1 (Θr 1 (spot n (Braid.strand w k (w.length * t)) t + (0, 0, u))) =
        spot n (straightPos n (centres W (σ t) k)) t + (0, 0, u) := by
    intro k t ht u hu
    have hu' : ‖(-(u * I) : ℂ)‖ ≤ 1 / 10 := by
      rw [norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hu.1]
      exact hu.2.trans (min_le_right _ _)
    have hre : ((k.val : ℂ) + -(u * I)).re < n := by simp
    rw [← spot_sub_mul_I, sub_eq_add_neg, ← turn_near w k _ hu', hret t ht _ hre,
      turn_near W k _ hu', ← sub_eq_add_neg, ← spot_sub_mul_I]
    have h := hδ (show dist u 0 < δ₁ from by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
      linarith [hu.2, min_le_left (δ₁ / 2) (1 / 10 : ℝ)]) k t ht
    rw [← h, (hinv 1 _).1]
  have hzero : ∀ k : Fin n, ∀ t ∈ Icc (0 : ℝ) 1,
      Θ' 1 (Θr 1 (spot n (Braid.strand w k (w.length * t)) t)) =
        spot n (straightPos n (centres W (σ t) k)) t := fun k t ht => by
    have h := hstrand k t ht 0 ⟨le_rfl, hδ0.le⟩
    rwa [show ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = 0 from rfl, add_zero, add_zero] at h
  refine ⟨fun r x => Θ' r (Θr r x), hΘ'.comp hΘr, ⟨δ, hδ0, fun i s u hu => ?_⟩, hzero,
    fun y hy => ?_⟩
  · obtain ⟨k, t, ht, e⟩ := exists_linkStrand_eq hL i s
    simp only [e, hstrand k t ht u hu, hzero k t ht]
  · have hmem : (y.1, y.2) ∈ pictureSet W σ K := Or.inl ⟨0, by simpa using hy⟩
    have hpos : Continuous fun x : ℝ × ℂ => (x.1, straightPos n x.2) :=
      continuous_fst.prodMk ((contDiff_straightPos n).continuous.comp continuous_snd)
    filter_upwards [hpos.continuousAt.eventually (hgerm _ _ hmem),
      eventually_bookPoint hσ hε h₀ h₁ (hKI y hy) (hroom y hy)] with x hx ⟨hre, hbook⟩
    rw [straightInv_straightPos, hbook] at hx
    have hsh : ∀ v, spot n v (Int.fract x.1) = spot n v x.1 := fun v => by
      conv_rhs => rw [← Int.fract_add_floor x.1, spot_add_int]
    rw [hret _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ _ hre, hsh, hsh, ← hx,
      (hinv 1 _).1]

end DefectTQFT.SurgeryHQFT.OpenBook.Coordinates

end
