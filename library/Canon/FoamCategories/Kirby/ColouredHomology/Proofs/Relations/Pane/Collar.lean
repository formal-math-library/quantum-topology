/-
Connected sets from the tips of the discs of a neck to the collars of a pane.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Pane.Curves
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Pane.Equations
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Pane.Layer
import Canon.Lemmas.Lasagna.Twist.Neck.Models

/-!
# Tips and collars

In each of the two dipped sheets of a pane a connected set of inner points joins the tip of either
disc to points at the heights `± 47/8`, where the sheets are the parallels of the pair.

## Main results

* `FoamCat.KirbyColour.exists_isPreconnected_capDip`: the discs about the axis of the heights.
* `FoamCat.KirbyColour.exists_isPreconnected_straightDip`: those about the axis of the places.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace FoamCat.KirbyColour

open Lasagna.LevelSheet (Slice lift)
open Lasagna.TubeNeck (sideSign sideSign_cases bulge_mul_half)

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Knot.Tube L) (i : Fin n)
  (j : ℕ)

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

theorem paneFn_panePoint (f : ℝ → ℝ → ℂ → ℝ) {v : ℝ} (hv : |v| ≤ 6) (u t : ℝ) :
    paneFn j f (panePoint j v u t) = parallelSign j * f v u (paneBase (1 + v / 6) t) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hv
  simp only [paneFn, panePoint, paneHeight, pairPlace_middle_add,
    paneLevel_paneBase (l := 1 + v / 6) ⟨by linarith, by linarith⟩ t]
  ring_nf

/-- A zero with height between `-6` and `6` is an inner point of the sheet. -/
theorem paneMap_panePoint_mem {f : ℝ → ℝ → ℂ → ℝ} {v : ℝ} (hv : |v| < 6) {u t : ℝ}
    (h0 : f v u (paneBase (1 + v / 6) t) = 0) :
    paneMap T i (lift (panePoint j v u t)) ∈
      paneCarrier T i (paneFn j f) ∩ {x | ‖x‖ ∈ Ioo (levelRadius 2 0) 1} := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hv
  obtain ⟨h3, h4⟩ := levelRadius_mem (l := 1 + v / 6) ⟨by linarith, by linarith⟩
  have hn : ‖(panePoint j v u t).1‖ = 2 - levelRadius 2 (1 + v / 6) :=
    norm_paneBase (by linarith) t
  refine ⟨mem_image_of_mem _ (mem_image_of_mem _ ⟨?_, paneWindow_nonneg_iff.2 ?_⟩), ?_⟩
  · rw [paneFn_panePoint j f hv.le, h0, mul_zero]
  · rw [hn]; constructor <;> linarith
  · show ‖paneMap T i (lift (panePoint j v u t))‖ ∈ Ioo (levelRadius 2 0) (1 : ℝ)
    rw [norm_paneMap (show ‖(panePoint j v u t).1‖ ≤ 2 by linarith),
      show ‖(lift (panePoint j v u t)).1‖ = _ from hn, sub_sub_cancel]
    exact ⟨levelRadius_strictMono 2 (by linarith),
      (levelRadius_strictMono 2 (show 1 + v / 6 < 2 by linarith)).trans_eq (levelRadius_self 2)⟩

/-- Such points depend continuously on height and place. -/
theorem continuousOn_paneMap_panePoint (t : ℝ) {S : Set (ℝ × ℝ)} (hS : ∀ p ∈ S, |p.1| < 6) :
    ContinuousOn (fun p : ℝ × ℝ => paneMap T i (lift (panePoint j p.1 p.2 t))) S := by
  have hc : Continuous fun p : ℝ × ℝ => lift (panePoint j p.1 p.2 t) := by
    have hl : Continuous (levelRadius 2) :=
      continuous_iff_continuousAt.2 fun x => (hasDerivAt_levelRadius 2 x).continuousAt
    refine lift.continuous.comp (Continuous.prodMk ?_ ?_)
    · show Continuous fun p : ℝ × ℝ =>
        ((2 - levelRadius 2 (1 + p.1 / 6) : ℝ) : ℂ) * Complex.exp (t * Complex.I)
      exact (Complex.continuous_ofReal.comp (continuous_const.sub
        (hl.comp (continuous_const.add (continuous_fst.div_const _))))).mul continuous_const
    · fun_prop
  intro p hp
  obtain ⟨h1, h2⟩ := abs_lt.1 (hS p hp)
  have hlt : levelRadius 2 (1 + p.1 / 6) < 1 :=
    (levelRadius_strictMono 2 (show 1 + p.1 / 6 < 2 by linarith)).trans_eq (levelRadius_self 2)
  have hmem : lift (panePoint j p.1 p.2 t) ∈ Lasagna.radialDomain :=
    lift_levelPoint_mem_radialDomain (p := (1 + p.1 / 6, t, (panePoint j p.1 p.2 t).2))
      (show levelRadius 2 (1 + p.1 / 6) < 2 by linarith)
  exact ((contDiffAt_paneMap hmem).continuousAt.comp (x := p) (hc.continuousAt)).continuousWithinAt

theorem isPreconnected_image_panePoint {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : IsPreconnected A) (t : ℝ) {a b : X → ℝ} (ha : Continuous a) (hb : Continuous b)
    (h : ∀ x ∈ A, |a x| < 6) :
    IsPreconnected ((fun x => paneMap T i (lift (panePoint j (a x) (b x) t))) '' A) := by
  have hS : ∀ p ∈ (fun x => (a x, b x)) '' A, |p.1| < 6 := by
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx
  rw [← image_image (fun p : ℝ × ℝ => paneMap T i (lift (panePoint j p.1 p.2 t)))
    (fun x => (a x, b x)) A]
  exact (hA.image _ (ha.prodMk hb).continuousOn).image _
    (continuousOn_paneMap_panePoint T i j t hS)

theorem bentSquare_collar : bentSquare (47 / 8) = 36 := bentSquare_eq (by norm_num)

theorem heightCutoff_collar : heightCutoff (47 / 8) = 0 := heightCutoff_eq_zero (by norm_num)

theorem discDrop_tip : discDrop (3 / 10) = 1 := by
  rw [discDrop, smoothAbs_eq (by norm_num), abs_of_nonneg (by norm_num),
    show (4 / 5 : ℝ) - 3 / 10 = 1 / 2 by norm_num, mul_assoc, bulge_mul_half]
  norm_num

theorem neckDip_le {v : ℝ} (hv : 3 / 10 ≤ v) : neckDip v ≤ 1 + v ^ 2 :=
  mul_le_of_le_one_right (by positivity) (discDrop_le_one (hv.trans (le_abs_self v)))

/-- The square of the place less its dip grows from the tip on. -/
theorem strictMonoOn_sq_sub_neckDip :
    StrictMonoOn (fun u : ℝ => u ^ 2 - neckDip u) (Icc (3 / 10) 8) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    ((continuous_pow 2).sub contDiff_neckDip.continuous).continuousOn fun u hu => ?_
  rw [interior_Icc] at hu
  obtain ⟨d, hd, hlt⟩ := exists_hasDerivAt_neckDip hu.1.le
  rw [((hasDerivAt_pow 2 u).fun_sub hd).deriv]
  simpa using hlt

/-- **From a tip about the axis of the heights to the collar.** -/
theorem exists_isPreconnected_capDip (b : Bool) :
    ∃ Z : Set E4, IsPreconnected Z ∧
      Z ⊆ paneCarrier T i (paneFn j capDipFn) ∩ {x | ‖x‖ ∈ Ioo (levelRadius 2 0) 1} ∧
      paneMap T i (lift (panePoint j (sideSign b * (3 / 10)) 0 0)) ∈ Z ∧
      ∀ η : Bool,
        paneMap T i (lift (panePoint j (sideSign b * (47 / 8)) (sideSign η * 6) 0)) ∈ Z := by
  set R : ℝ → ℝ := fun v => bentSquare v + heightCutoff v - neckDip v
  have hR : Continuous R := (contDiff_bentSquare.continuous.add
    contDiff_heightCutoff.continuous).sub contDiff_neckDip.continuous
  have hR0 : ∀ v ∈ Icc (3 / 10 : ℝ) (47 / 8), 0 ≤ R v := by
    rintro v ⟨h1, h2⟩
    simp only [R]
    rcases le_or_gt (4 / 5) v with h | h
    · rw [neckDip_eq_zero (h.trans (le_abs_self v))]
      linarith [bentSquare_nonneg v, (heightCutoff_mem v).1]
    · rw [bentSquare_eq_sq (by nlinarith), heightCutoff_eq_one (by nlinarith)]
      linarith [neckDip_le h1]
  let P : Bool → ℝ → E4 := fun (η : Bool) (v : ℝ) =>
    paneMap T i (lift (panePoint j (sideSign b * v) (sideSign η * Real.sqrt (R v)) 0))
  have hP : ∀ v ∈ Icc (3 / 10 : ℝ) (47 / 8), |sideSign b * v| < 6 := by
    intro v hv
    rcases sideSign_cases b with h | h <;> rw [h, abs_lt] <;> constructor <;> linarith [hv.1, hv.2]
  have hsym : ∀ v, bentSquare (sideSign b * v) = bentSquare v ∧
      heightCutoff (sideSign b * v) = heightCutoff v ∧
        neckDip (sideSign b * v) = neckDip v := fun v => by
    rcases sideSign_cases b with h | h <;> simp [h, bentSquare, heightCutoff, neckDip_neg]
  refine ⟨⋃ η, P η '' Icc (3 / 10) (47 / 8), ?_, ?_, ?_, fun η => ?_⟩
  · refine isPreconnected_iUnion ?_ fun η => ?_
    · refine ⟨P true (3 / 10), mem_iInter.2 fun η => ⟨3 / 10, ⟨le_rfl, by norm_num⟩, ?_⟩⟩
      have : R (3 / 10) = 0 := by
        simp only [R, neckDip, discDrop_tip]
        rw [bentSquare_eq_sq (by norm_num), heightCutoff_eq_one (by norm_num)]
        ring
      simp [P, this]
    · exact isPreconnected_image_panePoint T i j isPreconnected_Icc 0
        (a := fun v => sideSign b * v) (b := fun v => sideSign η * Real.sqrt (R v))
        (continuous_const.mul continuous_id) (continuous_const.mul hR.sqrt) hP
  · rintro _ ⟨_, ⟨η, rfl⟩, v, hv, rfl⟩
    refine paneMap_panePoint_mem T i j (hP v hv) ?_
    obtain ⟨e1, e2, e3⟩ := hsym v
    have hη : sideSign η ^ 2 = 1 := by rcases sideSign_cases η with h | h <;> simp [h]
    obtain ⟨h1, h2⟩ := abs_lt.1 (hP v hv)
    rw [capDipFn, neckFn, paneCos_paneBase ⟨by linarith, by linarith⟩, Real.cos_zero, mul_pow, hη,
      Real.sq_sqrt (hR0 v hv), e1, e2, e3]
    simp only [R]
    ring
  · refine mem_iUnion.2 ⟨true, 3 / 10, ⟨le_rfl, by norm_num⟩, ?_⟩
    have : R (3 / 10) = 0 := by
      simp only [R, neckDip, discDrop_tip]
      rw [bentSquare_eq_sq (by norm_num), heightCutoff_eq_one (by norm_num)]
      ring
    simp [P, this]
  · refine mem_iUnion.2 ⟨η, 47 / 8, ⟨by norm_num, le_rfl⟩, ?_⟩
    have : R (47 / 8) = 6 ^ 2 := by
      simp only [R, bentSquare_collar, heightCutoff_collar, neckDip_eq_zero (v := 47 / 8)
        (by norm_num)]
      norm_num
    simp [P, this]

/-- **From a tip about the axis of the places to both collars.** -/
theorem exists_isPreconnected_straightDip (b : Bool) :
    ∃ Z : Set E4, IsPreconnected Z ∧
      Z ⊆ paneCarrier T i (paneFn j straightDipFn) ∩ {x | ‖x‖ ∈ Ioo (levelRadius 2 0) 1} ∧
      paneMap T i (lift (panePoint j 0 (sideSign b * (3 / 10)) Real.pi)) ∈ Z ∧
      ∀ η : Bool, paneMap T i
        (lift (panePoint j (sideSign η * (47 / 8)) (sideSign b * 6) Real.pi)) ∈ Z := by
  set g : ℝ → ℝ := fun u => u ^ 2 - neckDip u
  set h : ℝ → ℝ := fun v => bentSquare v - heightCutoff v
  have hg : Continuous g := (continuous_pow 2).sub contDiff_neckDip.continuous
  have hh : Continuous h := contDiff_bentSquare.continuous.sub contDiff_heightCutoff.continuous
  set K : Set (ℝ × ℝ) := {p | p ∈ Icc (0 : ℝ) (47 / 8) ×ˢ Icc (3 / 10 : ℝ) 8 ∧ g p.2 = h p.1}
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    ((isClosed_Icc.prod isClosed_Icc).inter
      (isClosed_eq (hg.comp continuous_snd) (hh.comp continuous_fst))) fun p hp => hp.1
  have hex : ∀ v ∈ Icc (0 : ℝ) (47 / 8), ∃ u, (v, u) ∈ K := by
    intro v hv
    have h1 := bentSquare_nonneg v
    have h2 := bentSquare_le v
    obtain ⟨h3, h4⟩ := heightCutoff_mem v
    obtain ⟨u, hu, e⟩ := intermediate_value_Icc (show (3 / 10 : ℝ) ≤ 8 by norm_num) hg.continuousOn
      (show h v ∈ Icc (g (3 / 10)) (g 8) by
        simp only [g, h]
        rw [neckDip_eq_zero (show (4 / 5 : ℝ) ≤ |8| by norm_num), neckDip, discDrop_tip]
        constructor <;> linarith)
    exact ⟨u, ⟨⟨hv, hu⟩, e⟩⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hKc : IsPreconnected K := by
    let f : K → ℝ := fun p => p.1.1
    have hf : Injective f := by
      rintro ⟨⟨v, u⟩, ⟨-, hu⟩, e⟩ ⟨⟨v', u'⟩, ⟨-, hu'⟩, e'⟩ (rfl : v = v')
      exact Subtype.ext (Prod.ext rfl (strictMonoOn_sq_sub_neckDip.injOn hu hu' (e.trans e'.symm)))
    have h' := isPreconnected_Icc.preimage_of_isClosedMap hf
      (Continuous.isClosedMap (f := f) (continuous_fst.comp continuous_subtype_val))
      (fun v (hv : v ∈ Icc (0 : ℝ) (47 / 8)) => ⟨⟨_, (hex v hv).choose_spec⟩, rfl⟩)
    rw [show f ⁻¹' Icc 0 (47 / 8) = univ from eq_univ_of_forall fun p => p.2.1.1] at h'
    simpa using h'.image Subtype.val continuous_subtype_val.continuousOn
  let P : Bool → ℝ × ℝ → E4 := fun η p =>
    paneMap T i (lift (panePoint j (sideSign η * p.1) (sideSign b * p.2) Real.pi))
  have hP : ∀ η, ∀ p ∈ K, |sideSign η * p.1| < 6 := by
    intro η p hp
    rcases sideSign_cases η with h | h <;> rw [h, abs_lt] <;> constructor <;>
      linarith [hp.1.1.1, hp.1.1.2]
  have h0 : ((0 : ℝ), (3 / 10 : ℝ)) ∈ K := by
    refine ⟨⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩, ?_⟩
    simp only [g, h, neckDip, discDrop_tip]
    rw [bentSquare_eq_sq (by norm_num), heightCutoff_eq_one (by norm_num)]
    ring
  refine ⟨⋃ η, P η '' K, ?_, ?_, ?_, fun η => ?_⟩
  · refine isPreconnected_iUnion ⟨P true (0, 3 / 10), mem_iInter.2 fun η => ⟨_, h0, ?_⟩⟩
      fun η => ?_
    · simp [P]
    · exact isPreconnected_image_panePoint T i j hKc Real.pi
        (a := fun p : ℝ × ℝ => sideSign η * p.1) (b := fun p : ℝ × ℝ => sideSign b * p.2)
        (continuous_const.mul continuous_fst) (continuous_const.mul continuous_snd) (hP η)
  · rintro _ ⟨_, ⟨η, rfl⟩, p, hp, rfl⟩
    refine paneMap_panePoint_mem T i j (hP η p hp) ?_
    obtain ⟨h1, h2⟩ := abs_lt.1 (hP η p hp)
    have hs : bentSquare (sideSign η * p.1) = bentSquare p.1 ∧
        heightCutoff (sideSign η * p.1) = heightCutoff p.1 := by
      rcases sideSign_cases η with h | h <;> simp [h, bentSquare, heightCutoff]
    have hu : (sideSign b * p.2) ^ 2 = p.2 ^ 2 ∧ neckDip (sideSign b * p.2) = neckDip p.2 := by
      rcases sideSign_cases b with h | h <;> simp [h, neckDip_neg]
    rw [straightDipFn, neckFn, paneCos_paneBase ⟨by linarith, by linarith⟩, Real.cos_pi, hu.1,
      hu.2, hs.1, hs.2]
    have := hp.2
    simp only [g, h] at this
    linarith
  · exact mem_iUnion.2 ⟨true, _, h0, by simp [P]⟩
  · refine mem_iUnion.2 ⟨η, (47 / 8, 6), ⟨⟨⟨by norm_num, le_rfl⟩, ⟨by norm_num, by norm_num⟩⟩, ?_⟩,
      rfl⟩
    simp only [g, h, bentSquare_collar, heightCutoff_collar,
      neckDip_eq_zero (show (4 / 5 : ℝ) ≤ |6| by norm_num)]
    norm_num

end FoamCat.KirbyColour

end
