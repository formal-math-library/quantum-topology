/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.RestValue

/-!
# The stretch below the windows at rest

Below the last window at rest the screen of a book shows the page before the first letter, or, if
the word has no letter, the rows of the seam down to the bottom of the cube.  In both cases
nothing crosses, so the value of the windows at rest reaches down to there.

## Main results

* `FieldTheoryResults.SurgeryHQFT.hasBraidValue_restBottom`: the stretch.
* `FieldTheoryResults.SurgeryHQFT.exists_pos_restPartValue`: the value of the part at rest above the letters.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat Autonomous RibbonGraphB
  RibbonGraphB.Diagram
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.BookPage
open DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices BookScene stagePlace
  axisPoint screenTime_of_height)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
  (bookFlips bookWord bookSchedule bookLayering staticFlips PageStrand windowStep
    pictureRow pageRow pagePath letterStrand slots restPath)
open Coordinates (screenTime slant)
open ReshetikhinTuraev (Component)
open scoped Manifold ContDiff

universe w'' w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

section Stretch

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- **Before the first letter the page is in order**, at the times of the stretch above it. -/
theorem pairwise_restPage {a : Fin (n - 1) × Bool} {v : List (Fin (n - 1) × Bool)}
    (hW : bookWord w = a :: v) {t : ℝ}
    (ht : |((bookFlips w).length : ℝ) * t - (staticFlips n).length| ≤ 9 / 20) :
    (pageRow a 0 (pictureRow (windowStep a.2 0))).Pairwise fun x x' =>
      (slant (stagePlace (bookSchedule w) (staticFlips n).length x t)).re <
        (slant (stagePlace (bookSchedule w) (staticFlips n).length x' t)).re := by
  have hW' : bookWord w = [] ++ a :: v := hW
  have hle : (staticFlips n).length ≤ (bookFlips w).length :=
    Presentation.length_staticFlips_le
  obtain ⟨h₁, h₂⟩ := abs_le.1 ht
  have hspan : Stages.InSpan (bookFlips w).length (staticFlips n).length t :=
    ⟨Or.inr (by linarith), Or.inr (by linarith)⟩
  obtain ⟨hlo, hhi⟩ : (bookSchedule w).time t ∈ Icc ((bookSchedule w).depth (staticFlips n).length)
      ((bookSchedule w).depth ((staticFlips n).length + 1)) :=
    Stages.staircase_mem hle ((bookSchedule w).depth_le hle) hspan
  have h₀ : (bookSchedule w).depth (staticFlips n).length = 0 := by
    show Stages.wordDepth (bookWord w) ((staticFlips n).length - (staticFlips n).length) = 0
    rw [Nat.sub_self, Stages.wordDepth_zero]
  rw [h₀] at hlo
  have hnext : (bookSchedule w).depth ((staticFlips n).length + 1) = Stages.turnTime a.2 1 := by
    simpa using Stages.depth_letter hW' (j := 1) one_pos (by norm_num)
  rw [hnext] at hhi
  have hone : Stages.turnTime a.2 1 ≤ 1 := Stages.turnTime_le_one _ _
  have hstep : ∀ b, windowStep b 0 ≠ 4 := by decide
  have h := Stages.pairwise_pageRow a 0 (t := (bookSchedule w).time t)
    ⟨by simpa [Stages.turnTime] using hlo, hhi⟩ fun h4 => absurd h4 (hstep _)
  have e : ∀ y, stagePlace (bookSchedule w) (staticFlips n).length y t =
      pagePath a 0 ((bookSchedule w).time t) y := fun y => by
    have := Stages.stagePlace_letter hW' (0 : Fin 10) (t := t)
      ⟨by simpa using hlo, by simpa using hhi.trans hone⟩ y
    rcases y with x | i <;> simpa [letterStrand, Stages.wordIndex] using this
  exact h.imp fun {x x'} hxx => by rwa [e, e]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : TensorCat.IsRibbon θ} {sh : BookShears w} {slack : ℝ} {M : BookChoices sh slack}
  {E : BookScene M} {A : Boundary C}
  {obj : Fin (bookFlips w).length → Fin 4 → C} {coupon : Fin (bookFlips w).length → Arrow C}
  {slotCol : Fin n → C}

/-- **Below the last window at rest nothing happens**, down to the first letter or the bottom. -/
theorem hasBraidValue_restBottom (B : BookDrawing E obj coupon slotCol A)
    (col : ℕ → Fin (4 * (n + 1)) → C)
    (hlo : ∀ (k : ℕ) (m : Fin (bookFlips w).length) b, k ≤ m.1 →
      (∀ p (hp : p < (bookFlips w).length) b', k ≤ p → p < m.1 →
        (bookFlips w)[p].pair b' ≠ (bookFlips w)[m.1].pair b) →
      obj m (lowerFace (bookFlips w)[m.1].order b) = col k ((bookFlips w)[m.1].pair b))
    (hhi : ∀ (k : ℕ) (m : Fin (bookFlips w).length) b, m.1 < k → k ≤ (bookFlips w).length →
      (∀ p (hp : p < (bookFlips w).length) b', m.1 < p → p < k →
        (bookFlips w)[p].pair b' ≠ (bookFlips w)[m.1].pair b) →
      obj m (upperFace (bookFlips w)[m.1].order b) = col k ((bookFlips w)[m.1].pair b))
    {m : ℕ} (hm : m < (staticFlips n).length) (hlast : m + 1 = (staticFlips n).length)
    {P R : B.diagram.Row}
    (hR : R.height = B.levels.level (restIndex w m hm) 0)
    (hP : bookWord w = [] → P.height = 0)
    (hP' : ∀ h : (staticFlips n).length < (bookFlips w).length,
      P.height = B.levels.level ⟨(staticFlips n).length, h⟩ 11) :
    P.height < R.height ∧ ∀ W L, HasBraidValue hθ B.diagram W L [] P R := by
  have hFlen : (bookFlips w).length = (staticFlips n).length + 9 * (bookWord w).length := by
    simp only [bookFlips, List.length_append, Stages.length_wordFlips]
  have hF : (0 : ℝ) < (bookFlips w).length := Nat.cast_pos.2 (Cell.bookFlips_pos w)
  have hF1 : (1 : ℝ) ≤ (bookFlips w).length := by exact_mod_cast Cell.bookFlips_pos w
  have hε := E.margin_lt_half
  have hεF : E.margin * (4 * (bookFlips w).length) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 E.margin_le
  have hN : (m : ℝ) + 1 = (staticFlips n).length := by exact_mod_cast hlast
  have hNF : ((staticFlips n).length : ℝ) ≤ (bookFlips w).length := by
    exact_mod_cast (show (staticFlips n).length ≤ (bookFlips w).length by omega)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set th : ℝ := ((m : ℝ) + 1 / 2) / (bookFlips w).length + 1 / (20 * (bookFlips w).length) with hth
  have hFth : ((bookFlips w).length : ℝ) * th = (staticFlips n).length - 9 / 20 := by
    simp only [th]
    field_simp
    linarith
  have eR : R.height = timeHeight E.margin th := by
    rw [hR, (levels_eq B _).1]
  have hth01 : th ∈ Ioo E.margin (1 - E.margin) := by
    refine ⟨lt_of_mul_lt_mul_left ?_ hF.le, lt_of_mul_lt_mul_left ?_ hF.le⟩ <;> linarith
  have hRmem : R.height ∈ Ioo (0 : ℝ) 1 := eR ▸ timeHeight_mem hε hth01
  -- no strands cross in a band where the time is next to the first letter
  have key : ∀ {lo : ℝ}, P.height = lo → 0 ≤ lo → lo < R.height →
      (∀ z ∈ Icc lo R.height,
        |((bookFlips w).length : ℝ) * screenTime E.margin (axisPoint z) - (staticFlips n).length| ≤
          9 / 20) →
      (∀ (x : PageStrand n), ∀ z ∈ Icc lo R.height,
        screenTime E.margin (axisPoint z) ∈ Icc (2 * E.seamTime) (1 - 2 * E.seamTime) ∨
          ∃ y, stagePlace (bookSchedule w) (staticFlips n).length x
              (screenTime E.margin (axisPoint z)) =
            restPath n y) →
      ∀ {l : List (PageStrand n)}, (∀ x, x ∈ l) →
      (∀ z ∈ Icc lo R.height, l.Pairwise fun x y =>
        (slant (stagePlace (bookSchedule w) (staticFlips n).length x
            (screenTime E.margin (axisPoint z)))).re <
          (slant (stagePlace (bookSchedule w) (staticFlips n).length y
            (screenTime E.margin (axisPoint z)))).re) →
      P.height < R.height ∧ ∀ W L, HasBraidValue hθ B.diagram W L [] P R := by
    intro lo eP h0 hlt htime hsee l hall hord
    obtain ⟨P', R', eP', eR', -, -, hv, -⟩ := E.exists_seamBand (hθ := hθ) B.shows B.front.annular
      col obj hlo hhi slotCol (fun _ => false) B.label (K := (staticFlips n).length)
      (by omega) h0 hlt hRmem.2.le
      htime hsee hall hord
    refine ⟨eP ▸ hlt, fun W L => ?_⟩
    rw [Row.eq_of_height (eP.trans eP'.symm), Row.eq_of_height eR'.symm]
    exact hv (plaque_notMem_lane E B.couponEquiv.surjective B.plaque htime) W L
  rcases hword : bookWord w with _ | ⟨a, v⟩
  · have hNF' : ((staticFlips n).length : ℝ) = (bookFlips w).length := by
      rw [hFlen, hword]
      simp
    have htime : ∀ z ∈ Icc (0 : ℝ) R.height,
        |((bookFlips w).length : ℝ) * screenTime E.margin (axisPoint z) - (staticFlips n).length| ≤
          9 / 20 := by
      intro z hz
      have hT : screenTime E.margin (axisPoint R.height) = th :=
        screenTime_of_height E.one_sub_pos.ne' (p := axisPoint R.height) eR
      simp only [screenTime, axisPoint] at hT ⊢
      have := mul_le_mul_of_nonneg_left hz.1 E.one_sub_pos.le
      have := mul_le_mul_of_nonneg_left hz.2 E.one_sub_pos.le
      rw [abs_le]
      constructor <;> nlinarith [E.margin_pos]
    have hrest : ∀ z ∈ Icc (0 : ℝ) R.height, ∀ x : PageStrand n,
        stagePlace (bookSchedule w) (staticFlips n).length x (screenTime E.margin (axisPoint z)) =
          restPath n x := by
      intro z hz x
      set t := screenTime E.margin (axisPoint z)
      obtain ⟨h₁, h₂⟩ := abs_le.1 (htime z hz)
      have hspan : Stages.InSpan (bookFlips w).length (staticFlips n).length t :=
        ⟨Or.inr (by linarith), Or.inr (by linarith)⟩
      have hτ : (bookSchedule w).time t = 0 := by
        have h := Stages.staircase_mem (s := (bookSchedule w).depth)
          (show (staticFlips n).length ≤ (bookFlips w).length by omega)
          ((bookSchedule w).depth_le (show (staticFlips n).length ≤ (bookFlips w).length by omega))
          hspan
        have hd : ∀ j, (bookSchedule w).depth j = 0 := fun j => by
          show Stages.wordDepth (bookWord w) (j - (staticFlips n).length) = 0
          rw [hword]
          rfl
        rw [hd, hd] at h
        exact le_antisymm h.2 h.1
      have hc : (Model.centres (bookWord w) ∘ (bookSchedule w).time) t =
          slots n ∘ Braid.strandPerm (bookWord w) := by
        rw [Function.comp_apply, hτ, hword]
        funext k
        exact (Braid.strand_zero _ k).trans (by simp [Stages.slots])
      have := Stages.stagePlace_end hc x
      rw [show (bookFlips w).length = (staticFlips n).length by exact_mod_cast hNF'.symm] at this
      have hσ : letterStrand (bookWord w) x = x := by
        rw [hword]
        rcases x with i | k <;> simp [letterStrand, Stages.wordIndex]
      rwa [hσ] at this
    exact key (hP hword) le_rfl hRmem.1 htime (fun x z hz => Or.inr ⟨x, hrest z hz x⟩)
      Stages.mem_seamRow fun z hz => (Stages.pairwise_seamRow n).imp fun {x y} h => by
        rwa [hrest z hz, hrest z hz]
  · have hlt' : (staticFlips n).length < (bookFlips w).length := by
      rw [hFlen, hword]
      simp
    set tl : ℝ := (((staticFlips n).length : ℝ) + 1 / 2) / (bookFlips w).length +
      -(1 / (20 * (bookFlips w).length)) with htl
    have hFtl : ((bookFlips w).length : ℝ) * tl = (staticFlips n).length + 9 / 20 := by
      simp only [tl]
      field_simp
      ring
    have eP : P.height = timeHeight E.margin tl := by
      rw [hP' hlt', (levels_eq B _).2.2.2]
    have hlt : P.height < R.height := by
      rw [eP, eR]
      exact timeHeight_lt hε (lt_of_mul_lt_mul_left (by linarith) hF.le)
    have hPmem : 0 < P.height := by
      rw [hP' hlt']
      exact (B.levels.level_mem _ _).1
    have htime := lane_time E (K' := (staticFlips n).length) eP eR hFtl.le (le_of_eq hFth.symm)
    refine key rfl hPmem.le hlt htime
      (fun x z hz => Or.inl (E.seam_le (K := (staticFlips n).length) (by omega) hlt' (htime z hz)))
      (fun x => Stages.mem_pageRow a 0 (List.Perm.refl _) x)
      fun z hz => pairwise_restPage hword (htime z hz)

end Stretch

/-! ### The value of the part at rest -/

section Value

attribute [local instance] GModular.neutralBraided TensorCat.Grading.componentRigid

variable {n : ℕ} {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {M : Type} [TopologicalSpace M] [T2Space M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]
  {o : Manifold.Orientation J M} {g : C(M, X)}
variable {k : Type w''} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]

variable (S : BraidedGCrossed k G C)

local instance stretchPivotal : PivotalCategoryB (S.grading.component 1).FullSubcategory :=
  (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h

/-- **The value of the part of a labelled book above its letters**, for one bound on the slack:
between the highest level of the first letter, or the bottom of the cube if there is none, and the
top it is the static picture of the first row. -/
theorem exists_pos_restPartValue
    (hθ : TensorCat.IsRibbon (pivotalTwist (S.grading.component 1).FullSubcategory pivotalIso
      pivotalIso_naturality))
    (w : List (Fin (n - 1) × Bool)) :
    ∃ δ > 0, ∀ {sh : BookShears w} {slack : ℝ} {Mc : BookChoices sh slack}, slack ≤ δ →
      ∀ {t : Fin n → G} {d : Component w → G} (P : Presentation φ w t d o g)
        {Cs : Fin (bookLayering w).flips → Set (page n)} {h : ℕ → page n → ℝ}
        (hh : IsHeights (fun j => (bookLayering w).quad j '' innerSquare) Cs h)
        {B B' : Set M} (hB : B = ∅) {e : M ≃ₜ M} (he : e '' B = B')
        (c : ∀ g, (S.grading.component g).FullSubcategory) (ρ : PathDegree M G)
        (hρ : P.IsRowLabelled ρ t d)
        (_ : ∀ l y, (∃ i, (y : stdSimplex ℝ (Fin 4)) i = 0) →
          e (((bookLayering w).withHeights hh).cellMap P.isBookMap_bookMap l y) =
            ((bookLayering w).withHeights hh).cellMap P.isBookMap_bookMap l y)
        (Y : Component w → (S.grading.component 1).FullSubcategory),
      let Dd := (ρ.labelling ((P.system hh hB).map e he)).data c (NeutralBraiding.ofCrossed S)
        fun h => h
      ∀ {Es : BookScene Mc} {A : Boundary (S.grading.component 1).FullSubcategory}
        (Bd : BookDrawing Es (fun m j => Dd.obj (m, j)) (fun m => Arrow.mk (Dd.coupon m))
          (fun i => Y (Component.mk w i)) A) (W : Finset (ℝ × ℝ)),
      (∀ j, Cell.IsWindowCut (Bd.germ j) (Bd.plan j) W Bd.levels.levels) →
      (∀ m i, ∃ R : Bd.diagram.Row, R.height = Bd.levels.level m i) →
      ∀ {P₀ T : Bd.diagram.Row}, (bookWord w = [] → P₀.height = 0) →
      (∀ h : (staticFlips n).length < (bookFlips w).length,
        P₀.height = Bd.levels.level ⟨(staticFlips n).length, h⟩ 11) →
      T.height = 1 →
      HasSignedValue hθ Bd.diagram W Bd.levels.levels (BookPage.labelObj S) P₀ T
        (staticPicture S c d (fun a => ((Y a).objᘁ : C))
          (fun a => S.grading.rightDual_mem (Y a).property) (rimOf (P.rowEdge hh ρ))
          (P.stageRow hh ρ 0) (P.isRow_stageRow hh hρ 0)) := by
  obtain ⟨δ, hδ, hval⟩ := exists_pos_restValue (M := M) (φ := φ) (o := o) (g := g) S hθ w
  refine ⟨δ, hδ, fun {sh slack Mc} hslack {t d} P {Cs h} hh {B B'} hB {e} he c ρ hρ hfix Y => ?_⟩
  intro Dd Es A Bd W hcut hrows P₀ T hbot hfirst hT
  have hpos : 0 < (staticFlips n).length := by
    rcases n with _ | _ | n <;> simp [staticFlips, Stages.staticWalks]
  have hlast : (staticFlips n).length - 1 < (staticFlips n).length := by omega
  obtain ⟨Q, hQ⟩ := hrows (restIndex w _ hlast) 0
  have hv := hval hslack P hh hB he c ρ hρ hfix Y Bd W hcut hlast hQ hT
  obtain ⟨hlt, hbraid⟩ := hasBraidValue_restBottom (hθ := hθ) Bd
    (fun q i => ((bookLayering w).withHeights hh).colour (fun a => Dd.obj a) q i)
    (fun q m b hqm hfree => ((bookLayering w).withHeights hh).colour_lowerFace
      (fun a => Dd.obj a) q m b hqm hfree)
    (fun q m b hmq _ hfree => ((bookLayering w).withHeights hh).colour_upperFace
      (fun a => Dd.obj a) (fun a => (Dd.obj_mate a _ rfl).symm) q m b hmq hfree)
    hlast (by omega) hQ hbot hfirst
  refine (hbraid W Bd.levels.levels).nil_trans hv (hQ ▸ Bd.levels.level_mem_levels _ _) ?_
    (hT ▸ mem_insert _ _) Bd.levels.levels_subset hlt ?_
  · by_cases h : (staticFlips n).length < (bookFlips w).length
    · exact Or.inr (hfirst h ▸ Bd.levels.level_mem_levels _ _)
    · refine Or.inl (hbot ?_)
      simp only [bookFlips, List.length_append, Stages.length_wordFlips] at h
      exact List.eq_nil_of_length_eq_zero (by omega)
  · rw [hQ, hT]
    exact (Bd.levels.level_mem _ _).2

end Value

end FieldTheoryResults.SurgeryHQFT

end
