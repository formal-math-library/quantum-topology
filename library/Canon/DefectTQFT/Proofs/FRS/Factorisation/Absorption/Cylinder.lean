/-
The cylinder of a gluing cobordism continued into the glued filling.
-/
import Canon.DGGPR.CobordismOperations
import Canon.Lemmas.Bordism.GluingMaps
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.GluingUnique.Quotient
import Canon.Lemmas.Manifold.CollarSqueeze
import Canon.Other.Proofs.Lemmas.Manifold.InverseOn
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph

/-!
# The cylinder continued into the glued filling

In a gluing of `M` with a gluing cobordism of the caps of `S` the parametrised cylinder continues
below its bottom as the outgoing collar of `M`.  Up to the top nothing but the caps is identified,
and away from the bottom it is a local diffeomorphism; at the bottom it is one over the points
near which the cylinder follows the incoming collar.

## Main definitions

* `DefectTQFT.FRS.extendedCylinder M q j₁ j₂`: the cylinder with the collar below it.

## Main results

* `DefectTQFT.FRS.IsGluingParam.extendedCylinder_eq_iff`.
* `DefectTQFT.FRS.IsGluingParam.isLocalDiffeomorphAt_extendedCylinder`.
-/

open CategoryTheory BordismB DGGPR Set Topology
open Manifold
open scoped ContDiff

noncomputable section

universe v u

namespace DefectTQFT.FRS

/-- At the inner heights of the cylinder its height is a smooth coordinate. -/
theorem isLocalDiffeomorphAt_projIcc_prod {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {z : ℝ × F} (hz : z.1 ∈ Ioo (0 : ℝ) 1) :
    IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞
      (fun z : ℝ × F => (projIcc (0 : ℝ) 1 zero_le_one z.1, z.2)) z :=
  InvOn.isLocalDiffeomorphAt (g := fun a : Icc (0 : ℝ) 1 × F => ((a.1 : ℝ), a.2))
    (U := Ioo (0 : ℝ) 1 ×ˢ univ) (V := {a : Icc (0 : ℝ) 1 × F | (a.1 : ℝ) ∈ Ioo (0 : ℝ) 1})
    ⟨fun w hw => Prod.ext (congrArg Subtype.val
      (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hw.1))) rfl,
      fun w _ => Prod.ext (projIcc_val zero_le_one w.1) rfl⟩
    (isOpen_Ioo.prod isOpen_univ)
    (isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_fst))
    (fun w hw => show ((projIcc (0 : ℝ) 1 zero_le_one w.1 : Icc (0 : ℝ) 1) : ℝ) ∈ Ioo (0 : ℝ) 1 by
      rw [projIcc_of_mem _ (Ioo_subset_Icc_self hw.1)]; exact hw.1)
    (fun w hw => ⟨hw, mem_univ _⟩)
    (((contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1)).comp contMDiffOn_fst
      fun w hw => Ioo_subset_Icc_self hw.1).prodMk contMDiffOn_snd)
    ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
    ⟨hz, mem_univ _⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R S T : DecoratedSurface C} {P : ArcPairs S} {glue : S.surface.carrier → T.surface.carrier}
  {N : DecoratedCobordism S T} {q : Icc (0 : ℝ) 1 × S.surface.carrier → N.toBordismB.carrier}
  {δ : ℝ} {M : DecoratedCobordism R S} {X : BordismB R.surface T.surface}
  {j₁ : M.toBordismB.carrier → X.carrier} {j₂ : N.toBordismB.carrier → X.carrier}

/-- The cylinder `q`, read in the gluing, with the outgoing collar of `M` below it. -/
def extendedCylinder (M : DecoratedCobordism R S) {Y Z : Type}
    (q : Icc (0 : ℝ) 1 × S.surface.carrier → Y) (j₁ : M.toBordismB.carrier → Z) (j₂ : Y → Z)
    (z : ℝ × S.surface.carrier) : Z :=
  if z.1 ≤ 0 then j₁ (M.toBordismB.outCollar (halfLineMk (-z.1), z.2))
  else j₂ (cylinderLift q z)

/-- Below the bottom it is the collar. -/
theorem extendedCylinder_of_nonpos {v : ℝ} (hv : v ≤ 0) (y : S.surface.carrier) :
    extendedCylinder M q j₁ j₂ (v, y) = j₁ (M.toBordismB.outCollar (halfLineMk (-v), y)) :=
  if_pos hv

namespace IsGluingParam

variable (h : IsGluingParam P glue N q δ)
  (hg : BordismB.IsGluing M.toBordismB N.toBordismB X j₁ j₂)
include h hg

/-- From the bottom on it is the cylinder. -/
theorem extendedCylinder_of_nonneg {v : ℝ} (hv : 0 ≤ v) (y : S.surface.carrier) :
    extendedCylinder M q j₁ j₂ (v, y) = j₂ (q (projIcc (0 : ℝ) 1 zero_le_one v, y)) := by
  rcases hv.eq_or_lt with rfl | hv
  · rw [extendedCylinder_of_nonpos le_rfl, neg_zero,
      show projIcc (0 : ℝ) 1 zero_le_one 0 = ⟨0, left_mem_Icc.2 zero_le_one⟩ from projIcc_left _,
      h.inEnd]
    exact (hg.eq_iff _ _).2 ⟨y, rfl, rfl⟩
  · exact if_neg (not_le.2 hv)

/-- It is continuous. -/
theorem continuous_extendedCylinder : Continuous (extendedCylinder M q j₁ j₂) := by
  have h1 : Continuous fun z : ℝ × S.surface.carrier =>
      j₁ (M.toBordismB.outCollar (halfLineMk (-z.1), z.2)) :=
    hg.continuous_left.comp (M.toBordismB.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
      ((continuous_halfLineMk.comp continuous_fst.neg).prodMk continuous_snd))
  have h2 : Continuous fun z : ℝ × S.surface.carrier => j₂ (cylinderLift q z) :=
    hg.continuous_right.comp (h.continuous.comp
      ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd))
  refine Continuous.if_le h1 h2 continuous_fst continuous_const fun z hz => ?_
  have e := h.extendedCylinder_of_nonneg hg hz.ge z.2
  rw [extendedCylinder_of_nonpos hz.le] at e
  exact e

/-- **Up to the top only the caps are identified.** -/
theorem extendedCylinder_eq_iff {a b : ℝ × S.surface.carrier} (ha : a.1 ≤ 1) (hb : b.1 ≤ 1) :
    extendedCylinder M q j₁ j₂ a = extendedCylinder M q j₁ j₂ b ↔
      a = b ∨ (a.1 = 1 ∧ b.1 = 1 ∧ P.Identified a.2 b.2) := by
  obtain ⟨v, y⟩ := a
  obtain ⟨w, z⟩ := b
  have cross : ∀ {v w : ℝ} {y z : S.surface.carrier}, v ≤ 0 → 0 < w → w ≤ 1 →
      extendedCylinder M q j₁ j₂ (v, y) ≠ extendedCylinder M q j₁ j₂ (w, z) := by
    intro v w y z hv hw hw1 e
    rw [extendedCylinder_of_nonpos hv, h.extendedCylinder_of_nonneg hg hw.le] at e
    obtain ⟨y', -, hy'⟩ := (hg.eq_iff _ _).1 e
    have e' := h.eq_of_lt_one (a := (⟨0, left_mem_Icc.2 zero_le_one⟩, y'))
      (by norm_num) ((h.inEnd y').trans hy'.symm)
    have := congrArg (fun a : Icc (0 : ℝ) 1 × S.surface.carrier => (a.1 : ℝ)) e'
    simp [projIcc_of_mem _ ⟨hw.le, hw1⟩] at this
    exact hw.ne this
  rcases le_or_gt v 0 with hv | hv <;> rcases le_or_gt w 0 with hw | hw
  · rw [extendedCylinder_of_nonpos hv, extendedCylinder_of_nonpos hw, hg.injective_left.eq_iff,
      M.toBordismB.injective_outCollar.eq_iff, Prod.ext_iff, Prod.ext_iff]
    refine ⟨fun e => .inl ⟨?_, e.2⟩, fun e => ?_⟩
    · have := congrArg halfLineCoord e.1
      rw [halfLineCoord_mk_of_nonneg (by linarith), halfLineCoord_mk_of_nonneg (by linarith)]
        at this
      linarith
    · rcases e with e | e
      exacts [⟨by rw [show v = w from e.1], e.2⟩, absurd e.1 (by linarith)]
  · refine iff_of_false (cross hv hw hb) ?_
    rintro (e | e)
    exacts [(hv.trans_lt hw).ne (congrArg Prod.fst e), (by linarith [e.1] : False)]
  · refine iff_of_false (fun e => cross hw hv ha e.symm) ?_
    rintro (e | e)
    exacts [(hw.trans_lt hv).ne' (congrArg Prod.fst e), (by linarith [e.2.1] : False)]
  · rw [h.extendedCylinder_of_nonneg hg hv.le, h.extendedCylinder_of_nonneg hg hw.le,
      hg.injective_right.eq_iff, h.eq_iff]
    simp [projIcc_of_mem _ ⟨hv.le, ha⟩, projIcc_of_mem _ ⟨hw.le, hb⟩, Prod.ext_iff,
      Subtype.ext_iff]

/-- It reaches all of the gluing cobordism. -/
theorem exists_extendedCylinder_eq (x : N.toBordismB.carrier) :
    ∃ z : ℝ × S.surface.carrier, z.1 ∈ Icc (0 : ℝ) 1 ∧
      extendedCylinder M q j₁ j₂ z = j₂ x := by
  obtain ⟨a, rfl⟩ := h.surjective x
  refine ⟨((a.1 : ℝ), a.2), a.1.2, ?_⟩
  rw [h.extendedCylinder_of_nonneg hg a.1.2.1, projIcc_val]

/-- Over a point near which the cylinder follows the incoming collar it is, near the bottom, the
bicollar. -/
theorem extendedCylinder_eventuallyEq_bicollar {y : S.surface.carrier}
    (hy : ∃ r > (0 : ℝ), ∀ᶠ y' in 𝓝 y, ∀ t : Icc (0 : ℝ) 1, (t : ℝ) < r →
      q (t, y') = N.toBordismB.inCollar (halfLineMk (t : ℝ), y')) :
    extendedCylinder M q j₁ j₂ =ᶠ[𝓝 (0, y)]
      bicollar M.toBordismB N.toBordismB j₁ j₂ := by
  obtain ⟨r, hr, hev⟩ := hy
  filter_upwards [continuous_fst.continuousAt.eventually
      (Ioo_mem_nhds (show -1 < (0 : ℝ) by norm_num) (lt_min hr one_pos)),
    continuous_snd.continuousAt.eventually hev] with z hz hz'
  rcases le_or_gt z.1 0 with h0 | h0
  · rw [IsGluing.bicollar_of_nonpos h0]
    exact extendedCylinder_of_nonpos h0 z.2
  · rw [IsGluing.bicollar_of_nonneg hg h0.le]
    refine (h.extendedCylinder_of_nonneg hg h0.le z.2).trans ?_
    have ez : z.1 ∈ Icc (0 : ℝ) 1 := ⟨h0.le, (hz.2.trans_le (min_le_right _ _)).le⟩
    rw [projIcc_of_mem _ ez]
    exact congrArg j₂ (hz' ⟨z.1, ez⟩ (hz.2.trans_le (min_le_left _ _)))

/-- **A local diffeomorphism below the top**, at the bottom over the points near which the cylinder
follows the incoming collar. -/
theorem isLocalDiffeomorphAt_extendedCylinder {v : ℝ} (hv : v < 1) {y : S.surface.carrier}
    (hy : v = 0 → ∃ r > (0 : ℝ), ∀ᶠ y' in 𝓝 y, ∀ t : Icc (0 : ℝ) 1, (t : ℝ) < r →
      q (t, y') = N.toBordismB.inCollar (halfLineMk (t : ℝ), y')) :
    IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ (extendedCylinder M q j₁ j₂)
      (v, y) := by
  rcases lt_trichotomy v 0 with hv0 | rfl | hv0
  · refine (((isLocalDiffeomorphAt_prod_halfLineMk_sub (a := 0) (p := (v, y))
      (J := 𝓡 2) hv0).comp _ _ (M.toBordismB.isLocalDiffeomorph_outCollar _)).comp _ _
      (hg.isLocalDiffeomorphAt_left _ ?_)).congr_of_eventuallyEq ?_
    · rintro ⟨p, hp, e⟩
      obtain rfl := M.toBordismB.injective_outCollar e
      have : halfLineCoord (halfLineMk (0 - v)) = 0 := hp
      rw [halfLineCoord_mk_of_nonneg (by linarith)] at this
      linarith
    · filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
        (show ((v, y) : ℝ × S.surface.carrier).1 < 0 from hv0)] with z hz
      simp only [Function.comp_apply, zero_sub]
      exact extendedCylinder_of_nonpos (le_of_lt hz) z.2
  · exact (hg.isLocalDiffeomorphAt_bicollar y).congr_of_eventuallyEq
      (h.extendedCylinder_eventuallyEq_bicollar hg (hy rfl))
  · have hproj : ((projIcc (0 : ℝ) 1 zero_le_one v : Icc (0 : ℝ) 1) : ℝ) = v := by
      rw [projIcc_of_mem _ ⟨hv0.le, hv.le⟩]
    refine (((isLocalDiffeomorphAt_projIcc_prod (z := (v, y)) ⟨hv0, hv⟩).comp _ _
      (h.isLocalDiffeomorphAt (by rw [hproj]; exact ⟨hv0, hv⟩))).comp _ _
        (hg.isLocalDiffeomorphAt_right _ ?_)).congr_of_eventuallyEq ?_
    · rintro ⟨⟨t, y'⟩, hp, e⟩
      have ht : t = halfLineMk 0 :=
        halfLine_ext (hp.trans (halfLineCoord_mk_of_nonneg le_rfl).symm)
      subst ht
      have e' := h.eq_of_lt_one (a := (⟨0, left_mem_Icc.2 zero_le_one⟩, y')) (by norm_num)
        ((h.inEnd y').trans e)
      exact hv0.ne ((congrArg (fun a : Icc (0 : ℝ) 1 × S.surface.carrier => (a.1 : ℝ)) e').trans
        hproj)
    · filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
        (show 0 < ((v, y) : ℝ × S.surface.carrier).1 from hv0)] with z hz
      exact h.extendedCylinder_of_nonneg hg (le_of_lt hz) z.2

end IsGluingParam

end DefectTQFT.FRS

end
