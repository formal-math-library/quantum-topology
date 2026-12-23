/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.BookDrawing
import Canon.DefectTQFT.HQFT.Surgery.Proofs.RestChain
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.RestFlipWords
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.SeamColours

/-!
# The signed value of the windows at rest of a labelled book

On the screen of a labelled book the part of the diagram above the lower outer level of the last
window at rest shows the static picture of the first row.

## Main results

* `FieldTheoryResults.SurgeryHQFT.exists_restRows`: the rows of the chain with the data of the germs.
* `FieldTheoryResults.SurgeryHQFT.exists_pos_restValue`: the value.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat Autonomous RibbonGraphB
  RibbonGraphB.Diagram
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open TangleB.RibbonCat (signedObj)
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.BookPage
open DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (RestKind restFlip BookShears BookChoices BookScene
  RestSpectator levelBand spectatorRun stageLabel restPlan)
open DefectTQFT.SurgeryHQFT.BendTransfer (blockPoints bendList)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
  (bookFlips bookWord bookSchedule bookLayering staticFlips number PageStrand rowTable)
open Coordinates (screenTime)
open ReshetikhinTuraev (Component)
open scoped Manifold ContDiff

universe w'' w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

/-! ### The rows of the chain -/

section Chain

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {n : ℕ} {w : List (Fin (n - 1) × Bool)} {sh : BookShears w} {slack : ℝ}
  {M : BookChoices sh slack} {E : BookScene M} {A : Boundary C}
  {obj : Fin (bookFlips w).length → Fin 4 → C} {coupon : Fin (bookFlips w).length → Arrow C}
  {slotCol : Fin n → C}

/-- The window of a flip at rest among all windows. -/
abbrev restIndex (w : List (Fin (n - 1) × Bool)) (m : ℕ) (hm : m < (staticFlips n).length) :
    Fin (bookFlips w).length :=
  ⟨m, hm.trans_le Presentation.length_staticFlips_le⟩

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The lower or, for `side` false, the upper end of a germ of a window. -/
theorem germ_edge (B : BookDrawing E obj coupon slotCol A) (k : Fin (bookFlips w).length)
    (side : Bool) :
    (B.germ k).rowHeight (!side) 0 = timeHeight E.margin
      ((k.1 + 1 / 2) / (bookFlips w).length + outward side * (M.edge k * M.range)) := by
  rw [timeHeight_add]
  cases side <;>
    simp [StagedPlaces.rowHeight, StagedPlaces.levelHeight, StagedPlaces.level, outward,
      (B.isGerm k).centre_snd, (B.isGerm k).scale_snd, (B.isGerm k).edge, neg_div] <;> ring

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The levels at the two ends and next to them of a window. -/
theorem levels_eq (B : BookDrawing E obj coupon slotCol A) (k : Fin (bookFlips w).length) :
    B.levels.level k 0 = timeHeight E.margin
        ((k.1 + 1 / 2) / (bookFlips w).length + 1 / (20 * (bookFlips w).length)) ∧
      B.levels.level k 1 = (B.germ k).rowHeight false 0 ∧
      B.levels.level k 10 = (B.germ k).rowHeight true 0 ∧
      B.levels.level k 11 = timeHeight E.margin
        ((k.1 + 1 / 2) / (bookFlips w).length + -(1 / (20 * (bookFlips w).length))) :=
  ⟨rfl, rfl, rfl, rfl⟩

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The plan of a window at rest is that of its kind. -/
theorem plan_eq_rest (B : BookDrawing E obj coupon slotCol A) {m : ℕ} {s : RestKind n}
    {back : Bool} (hm : (staticFlips n)[m]? = some (restFlip s back))
    (hlt : m < (staticFlips n).length) : B.plan (restIndex w m hlt) = restPlan s back := by
  have h := (B.isGerm (restIndex w m hlt)).plan
  generalize B.plan (restIndex w m hlt) = P at h
  cases h with
  | @rest s' back' hk hf =>
    obtain ⟨rfl, rfl⟩ := DefectTQFT.BookPage.restFlip_injective
      (hf.symm.trans (Presentation.getElem_staticFlip (w := w) hm))
    rfl
  | @letter u v a j hW hk =>
    simp only at hk
    omega

/-- **The rows of the chain of the windows at rest, with the words beside their germs**, for one
bound on the slack: at a lower or upper level of a window the band of its kind, at the lower
level the strands of the stage on both sides of the legs. -/
theorem exists_restRows (hθ : TensorCat.IsRibbon θ) (w : List (Fin (n - 1) × Bool)) :
    ∃ δ > 0, ∀ {sh : BookShears w} {slack : ℝ} {M : BookChoices sh slack}, slack ≤ δ →
      ∀ {E : BookScene M} {A : Boundary C} {obj : Fin (bookFlips w).length → Fin 4 → C}
        {coupon : Fin (bookFlips w).length → Arrow C} {slotCol : Fin n → C}
        (B : BookDrawing E obj coupon slotCol A) (col : ℕ → Fin (4 * (n + 1)) → C),
      (∀ (k : ℕ) (m : Fin (bookFlips w).length) b, k ≤ m.1 →
        (∀ p (hp : p < (bookFlips w).length) b', k ≤ p → p < m.1 →
          (bookFlips w)[p].pair b' ≠ (bookFlips w)[m.1].pair b) →
        obj m (lowerFace (bookFlips w)[m.1].order b) =
          col k ((bookFlips w)[m.1].pair b)) →
      (∀ (k : ℕ) (m : Fin (bookFlips w).length) b, m.1 < k → k ≤ (bookFlips w).length →
        (∀ p (hp : p < (bookFlips w).length) b', m.1 < p → p < k →
          (bookFlips w)[p].pair b' ≠ (bookFlips w)[m.1].pair b) →
        obj m (upperFace (bookFlips w)[m.1].order b) =
          col k ((bookFlips w)[m.1].pair b)) →
      ∃ (P : ℕ → Fin 3 → B.diagram.Row) (R : ℕ → B.diagram.Row),
        (R 0).height = 1 ∧
        (∀ m (hm : m < (staticFlips n).length),
          (R (m + 1)).height = B.levels.level (restIndex w m hm) 0 ∧
            (P m 0).height = B.levels.level (restIndex w m hm) 1 ∧
            (P m 1).height = B.levels.level (restIndex w m hm) 10 ∧
            (P m 2).height = B.levels.level (restIndex w m hm) 11) ∧
        (∀ m (s : RestKind n) back, (staticFlips n)[m]? = some (restFlip s back) → ∀ W L,
          HasRestBand hθ B.diagram W L s back true (R (m + 1)) (P m 0) ∧
            HasRestBand hθ B.diagram W L s back false (P m 1) (P m 2)) ∧
        (∀ m, m < (staticFlips n).length → ∀ W L,
          HasBraidValue hθ B.diagram W L [] (P m 2) (R m)) ∧
        (∀ m, m < (staticFlips n).length → (P m 2).height < (R m).height) ∧
        ∀ m (s : RestKind n) back, (staticFlips n)[m]? = some (restFlip s back) →
          ∀ hlt : m < (staticFlips n).length,
          let Φ := fun y => signedObj (stageLabel w col slotCol (fun _ => false)
            (m + back.toNat) y)
          (B.germ (restIndex w m hlt)).toGerm.leftWord.map signedObj =
              (Cell.sideStrands s false).map Φ ∧
            (B.germ (restIndex w m hlt)).toGerm.rightWord.map signedObj =
              (Cell.sideStrands s true).map Φ := by
  classical
  obtain ⟨δ, hδ, hbands⟩ := exists_restSlack (hθ := hθ) w
  refine ⟨δ, hδ, fun {sh slack M} hslack {E A obj coupon slotCol} B col hlo hhi => ?_⟩
  have hbands' : ∀ m (s : RestKind n) back, (staticFlips n)[m]? = some (restFlip s back) →
      ∀ (hlt : m < (staticFlips n).length) (side : Bool),
      let k := restIndex w m hlt
      let lo := bif side then B.levels.level k 0 else B.levels.level k 10
      let hi := bif side then B.levels.level k 1 else B.levels.level k 11
      lo < hi ∧ ∃ β : Bool ⊕ RestSpectator s → Branch B.diagram,
        (∀ c, let p := Sum.inl (k, Cell.flipFace (bookFlips w)[k.1].order (side, c))
          (β (.inl c)).ribbon = B.shows.ribbon p ∧
            ∀ u ∈ Icc (0 : ℝ) 1, (E.curve p u).2.2 ∈ Icc lo hi →
              B.shows.time p u ∈ Icc (β (.inl c)).start (β (.inl c)).stop) ∧
        (∀ c : RestSpectator s, ∃ a b, (β (.inr c)).Follows (Cell.stagePath (bookSchedule w)
          E.margin (M.correct E.margin E.seamTime E.seamRoom E.saturation) k.1
            (Cell.restStrandIndex c.1)) a b) ∧
        (side = true → B.diagram.IsRowOf hi (β ∘ (flatMap' (blockPoints (spectatorRun s))
          (bendList (fun _ => levelBand s.home) (s.first (xor back true)))).get)) ∧
        ∃ P R : B.diagram.Row, P.height = lo ∧ R.height = hi ∧
          ∀ W L, HasRestBand hθ B.diagram W L s back side P R := by
    intro m s back hm hlt side k lo hi
    obtain ⟨e₀, e₁, e₁₀, e₁₁⟩ := levels_eq B k
    obtain ⟨h, β, h₁, h₂, h₃, P, R, h₄, h₅, h₆, -⟩ := hbands E hslack (k := k) hm side
      (B.plannedLines k) B.shows (lo := lo) (hi := hi) B.front.annular B.couponEquiv.surjective
      B.plaque
      (by
        cases side
        · simp only [lo, cond_false, e₁₀]
          simpa using germ_edge B k false
        · simp only [hi, cond_true, e₁]
          simpa using germ_edge B k true)
      (by
        cases side
        · simp only [hi, cond_false, e₁₁, outward]
          simp
        · simp only [lo, cond_true, e₀, outward]
          simp)
    exact ⟨h, β, h₁, h₂, h₃, P, R, h₄, h₅, h₆⟩
  -- the top
  have hpos : 0 < (staticFlips n).length := by
    rcases n with _ | _ | n <;> simp [staticFlips, Stages.staticWalks]
  obtain ⟨s₀, back₀, hs₀⟩ := exists_kind (n := n) hpos
  obtain ⟨-, -, -, -, -, -, T₀, -, eT₀, -⟩ := hbands' 0 s₀ back₀ hs₀ hpos false
  obtain ⟨hTlt, top, etop, hvtop⟩ := hasBraidValue_restTop (hθ := hθ) E B.shows B.front.annular
    B.couponEquiv.surjective B.plaque col obj hlo hhi slotCol (fun _ => false) B.label (P := T₀)
    (by rw [eT₀]; simpa using (levels_eq B (restIndex w 0 hpos)).2.2.2)
  -- the rows at the levels of the windows
  have hrows : ∀ (k : ℕ) (i : Fin 12), (i = 0 ∨ i = 1 ∨ i = 10 ∨ i = 11) →
      ∃ R : B.diagram.Row, ∀ hk : k < (staticFlips n).length,
        R.height = B.levels.level (restIndex w k hk) i := by
    intro k i hi
    by_cases hk : k < (staticFlips n).length
    · obtain ⟨s, back, hs⟩ := exists_kind (n := n) hk
      obtain ⟨-, -, -, -, -, P₁, R₁, e₁, e₂, -⟩ := hbands' k s back hs hk true
      obtain ⟨-, -, -, -, -, P₂, R₂, e₃, e₄, -⟩ := hbands' k s back hs hk false
      rcases hi with rfl | rfl | rfl | rfl
      exacts [⟨P₁, fun _ => e₁⟩, ⟨R₁, fun _ => e₂⟩, ⟨P₂, fun _ => e₃⟩, ⟨R₂, fun _ => e₄⟩]
    · exact ⟨top, fun h => absurd h hk⟩
  choose row hrow using hrows
  let P : ℕ → Fin 3 → B.diagram.Row := fun m =>
    ![row m 1 (by simp), row m 10 (by simp), row m 11 (by simp)]
  let R : ℕ → B.diagram.Row := fun m => Nat.casesOn m top fun j => row j 0 (by simp)
  have heights : ∀ m (hm : m < (staticFlips n).length),
      (R (m + 1)).height = B.levels.level (restIndex w m hm) 0 ∧
        (P m 0).height = B.levels.level (restIndex w m hm) 1 ∧
        (P m 1).height = B.levels.level (restIndex w m hm) 10 ∧
        (P m 2).height = B.levels.level (restIndex w m hm) 11 := fun m hm =>
    ⟨hrow m 0 _ hm, hrow m 1 _ hm, hrow m 10 _ hm, hrow m 11 _ hm⟩
  have hgap : ∀ m, m < (staticFlips n).length →
      (P m 2).height < (R m).height ∧
        ∀ W L, HasBraidValue hθ B.diagram W L [] (P m 2) (R m) := by
    intro m hm
    rcases m with _ | m
    · have e : P 0 2 = T₀ := Row.eq_of_height ((heights 0 hm).2.2.2.trans eT₀.symm)
      show (P 0 2).height < top.height ∧ ∀ W L, HasBraidValue hθ B.diagram W L [] (P 0 2) top
      rw [e, etop]
      exact ⟨hTlt, hvtop⟩
    · obtain ⟨-, -, -, h₁₁⟩ := heights (m + 1) hm
      obtain ⟨h₀, -⟩ := heights m (by omega)
      refine hasBraidValue_restGap E B.shows B.front.annular B.couponEquiv.surjective B.plaque
        hm ?_ ?_ ?_ ?_
      · rw [h₁₁, (levels_eq B _).2.2.2]
      · rw [h₀, (levels_eq B _).1]
      · rw [h₁₁]
        exact (B.levels.level_mem _ _).1
      · rw [h₀]
        exact (B.levels.level_mem _ _).2
  refine ⟨P, R, etop, heights, fun m s back hm W L => ?_, fun m hm => (hgap m hm).2,
    fun m hm => (hgap m hm).1, fun m s back hm hlt => ?_⟩
  · obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 hm
    obtain ⟨h₀, h₁, h₁₀, h₁₁⟩ := heights m hlt
    obtain ⟨-, -, -, -, -, P₁, R₁, e₁, e₂, hv₁⟩ := hbands' m s back hm hlt true
    obtain ⟨-, -, -, -, -, P₂, R₂, e₃, e₄, hv₂⟩ := hbands' m s back hm hlt false
    simp only [cond_true] at e₁ e₂
    simp only [cond_false] at e₃ e₄
    rw [Row.eq_of_height (h₀.trans e₁.symm), Row.eq_of_height (h₁.trans e₂.symm),
      Row.eq_of_height (h₁₀.trans e₃.symm), Row.eq_of_height (h₁₁.trans e₄.symm)]
    exact ⟨hv₁ W L, hv₂ W L⟩
  · set k := restIndex w m hlt
    obtain ⟨hlohi, β, hleg, hside, hrowQ, -⟩ := hbands' m s back hm hlt true
    simp only [cond_true] at hlohi hleg hrowQ
    obtain ⟨e₀, e₁, -, -⟩ := levels_eq B k
    have hz : B.levels.level k 1 ∈ Icc (B.levels.level k 0) (B.levels.level k 1) :=
      right_mem_Icc.2 hlohi.le
    have hband := E.band_time (k := k) (side := true) (lo := B.levels.level k 0)
      (hi := B.levels.level k 1) (by simpa [e₁] using germ_edge B k true)
      (by simp [e₀, outward])
    have hG := B.isGerm k
    have hplanned := hG.planned
    rw [plan_eq_rest B hm hlt] at hplanned
    refine E.rest_flip_words B.shows col obj hlo hhi slotCol (fun _ => false) B.label (k := k) hm
      hplanned hG.ribbon hG.time_mem (β := β)
      (fun c => ⟨(hleg c).1, fun r hr he => (hleg c).2 r hr ?_⟩) hside
      (e₁ ▸ Ioo_subset_Icc_self (B.levels.level_mem k 1)) ?_ (e₁ ▸ hrowQ trivial)
    · exact (he.trans e₁.symm) ▸ hz
    · rw [← e₁]
      linarith [(hband.2 _ hz).2.2.2]

end Chain

/-! ### The value -/

section Value

attribute [local instance] GModular.neutralBraided TensorCat.Grading.componentRigid

variable {n : ℕ} {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {M : Type} [TopologicalSpace M] [T2Space M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : Component w → G}
  {o : Manifold.Orientation J M} {g : C(M, X)}
variable {k : Type w''} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]

variable (S : BraidedGCrossed k G C)

local instance restPivotal : PivotalCategoryB (S.grading.component 1).FullSubcategory :=
  (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h

/-- **The value of the windows at rest of a labelled book**, for one bound on the slack: between
the lower outer level of the last of them and the top it is the static picture of the first row. -/
theorem exists_pos_restValue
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
      ∀ {P₀ T : Bd.diagram.Row} (hlast : (staticFlips n).length - 1 < (staticFlips n).length),
      P₀.height = Bd.levels.level (restIndex w _ hlast) 0 → T.height = 1 →
      HasSignedValue hθ Bd.diagram W Bd.levels.levels (BookPage.labelObj S) P₀ T
        (staticPicture S c d (fun a => ((Y a).objᘁ : C))
          (fun a => S.grading.rightDual_mem (Y a).property) (rimOf (P.rowEdge hh ρ))
          (P.stageRow hh ρ 0) (P.isRow_stageRow hh hρ 0)) := by
  obtain ⟨δ, hδ, hrows⟩ :=
    exists_restRows (C := (S.grading.component 1).FullSubcategory) hθ w
  refine ⟨δ, hδ, fun {sh slack Mc} hslack {t d} P {Cs h} hh {B B'} hB {e} he c ρ hρ hfix Y => ?_⟩
  intro Dd Es A Bd W hcut P₀ T hlast hP₀ hT
  set N := (staticFlips n).length with hN
  let colour : ℕ → Fin (4 * (n + 1)) → (S.grading.component 1).FullSubcategory := fun q i =>
    ((bookLayering w).withHeights hh).colour (fun a => Dd.obj a) q i
  obtain ⟨Pr, R, htop, hlev, hband, hgap, hgaplt, hwords⟩ := hrows hslack Bd colour
    (fun q m b hqm hfree => ((bookLayering w).withHeights hh).colour_lowerFace
      (fun a => Dd.obj a) q m b hqm hfree)
    (fun q m b hmq _ hfree => ((bookLayering w).withHeights hh).colour_upperFace
      (fun a => Dd.obj a) (fun a => (Dd.obj_mate a _ rfl).symm) q m b hmq hfree)
  let germ : ℕ → Bd.diagram.StagedGerm := fun m =>
    if hm : m < N then Bd.germ (restIndex w m hm) else Bd.germ (restIndex w _ hlast)
  have hgerm : ∀ m (hm : m < N), germ m = Bd.germ (restIndex w m hm) := fun m hm => dif_pos hm
  let L := Bd.levels.levels
  have hmem : ∀ m (hm : m < N) (i : Fin 12), Bd.levels.level (restIndex w m hm) i ∈ L :=
    fun m hm i => Bd.levels.level_mem_levels _ i
  have hmono : ∀ m (hm : m < N) (i j : Fin 12), i < j →
      Bd.levels.level (restIndex w m hm) i < Bd.levels.level (restIndex w m hm) j :=
    fun m hm _ _ hij => Bd.levels.level_strictMono _ hij
  have hC : IsRestChain hθ W L n germ Pr R :=
    { subset := Bd.levels.levels_subset
      germ_bottom := fun m hm => by
        rw [(hlev m hm).2.1, hgerm m hm, (levels_eq Bd _).2.1]
      germ_top := fun m hm => by
        rw [(hlev m hm).2.2.1, hgerm m hm, (levels_eq Bd _).2.2.1]
      lower := fun m s back hm => (hband m s back hm W L).1
      upper := fun m s back hm => (hband m s back hm W L).2
      gap := fun m hm => hgap m hm W L
      mem := fun m hm i => by
        fin_cases i
        · exact (hlev m hm).2.1 ▸ hmem m hm 1
        · exact (hlev m hm).2.2.1 ▸ hmem m hm 10
        · exact (hlev m hm).2.2.2 ▸ hmem m hm 11
      mem_between := fun m h₀ hm => by
        obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
        exact (hlev m (by omega)).1 ▸ hmem m (by omega) 0
      top_mem := Or.inl htop
      bottom_mem := Or.inr (by
        rw [show (staticFlips n).length = N - 1 + 1 by omega]
        exact (hlev _ hlast).1 ▸ hmem _ hlast 0)
      lt_lower := fun m hm => by
        rw [(hlev m hm).1, (hlev m hm).2.1]
        exact hmono m hm 0 1 (by decide)
      lt_upper := fun m hm => by
        rw [(hlev m hm).2.2.1, (hlev m hm).2.2.2]
        exact hmono m hm 10 11 (by decide)
      lt_gap := hgaplt }
  set sl : Fin n → (S.grading.component 1).FullSubcategory × Bool :=
    fun i => (Y (Component.mk w i), false)
  let Φ : ℕ → Bool → PageStrand n → (S.grading.component 1).FullSubcategory :=
    fun m back y => signedObj (P.restFactor hh ρ hB he S c sl (m + back.toNat) y)
  set obj' : Component w → C := fun a => ((Y a).objᘁ : C)
  have hobj : ∀ a, S.grading.component 1 (obj' a) := fun a =>
    S.grading.rightDual_mem (Y a).property
  have hsl : ∀ i, signedObj (sl i) = ⟨obj' (Component.mk w i), hobj _⟩ := fun _ => rfl
  have hd := P.isEdgeDegree_rowEdge hh hρ
  have hlab : ∀ m (s : RestKind n) back, (staticFlips n)[m]? = some (restFlip s back) →
      (fun y => signedObj (stageLabel w colour (fun i => Y (Component.mk w i)) (fun _ => false)
        (m + back.toNat) y)) = Φ m back := fun m s back hm =>
    funext fun y => congrArg signedObj
      (congrFun (P.stageLabel_restFactor hh hB he S c hm Y) y)
  have hG : IsRestGerms c hd obj' hobj W L germ Φ :=
    { cut := fun m s back hm => by
        obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 hm
        rw [hgerm m hlt, ← plan_eq_rest Bd hm hlt]
        exact hcut _
      coupon := fun m s back hm f f' => by
        obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 hm
        rw [hgerm m hlt]
        refine P.isTetraCoupon_static hh hB he S c hm hfix hρ
          (c₀ := Bd.couponEquiv (restIndex w m hlt)) ?_ (Bd.coupon_eq _) f f'
        cases hp : (bookFlips w)[(restIndex w m hlt).1].positive
        · rw [if_neg Bool.false_ne_true]
          exact Bd.isCouponOf _ (by rw [hp]; rfl) (by rw [hp]; rfl)
        · rw [if_pos rfl]
          exact Bd.isCouponOf _ (by rw [hp]; rfl) (by rw [hp]; rfl)
      left := fun m s back hm => by
        obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 hm
        rw [hgerm m hlt, ← hlab m s back hm]
        exact (hwords m s back hm hlt).1
      right := fun m s back hm => by
        obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 hm
        rw [hgerm m hlt, ← hlab m s back hm]
        exact (hwords m s back hm hlt).2
      row := fun m s back hm hp y =>
        P.signedObj_restFactor_row hh hB he S c sl hfix hρ hsl hm hp y }
  have hT' : T = R 0 := Row.eq_of_height (hT.trans htop.symm)
  have hP' : P₀ = R N := Row.eq_of_height (hP₀.trans (by
    rw [show N = N - 1 + 1 by omega]
    exact (hlev _ hlast).1.symm))
  rw [hT', hP']
  have cast : ∀ (Z : Row G (Component w))
      (hZ : IsRow d (rimOf (P.rowEdge hh ρ)) Z),
      Z = rowOf (Component.mk w) (P.rowEdge hh ρ) →
      (∀ hr, HasSignedValue hθ Bd.diagram W L (BookPage.labelObj S) (R N) (R 0)
        (staticPicture S c d obj' hobj (rimOf (P.rowEdge hh ρ))
          (rowOf (Component.mk w) (P.rowEdge hh ρ)) hr)) →
      HasSignedValue hθ Bd.diagram W L (BookPage.labelObj S) (R N) (R 0)
        (staticPicture S c d obj' hobj (rimOf (P.rowEdge hh ρ)) Z hZ) := by
    rintro Z hZ rfl h
    exact h hZ
  refine cast _ _ (P.stageRow_ends hh).1 fun hr => ?_
  obtain rfl | rfl | ⟨j, rfl⟩ : n = 0 ∨ n = 1 ∨ ∃ j, n = j + 2 := by
    rcases n with _ | _ | n <;> simp
  · exact hasSignedValue_rest_nil hC hG hr
  · exact hasSignedValue_rest_single hC hG hr
      (fun m s back hm hp i h₀ h₁ =>
        P.signedObj_restFactor_left hh hB he S c sl hfix hρ hsl hm hr hp h₀ h₁)
      (fun m s back hm hp i h₇ h₈ =>
        P.signedObj_restFactor_right hh hB he S c sl hfix hρ hsl hm hr hp h₇ h₈)
  · exact hasSignedValue_rest_cons hC hG hr

end Value

end FieldTheoryResults.SurgeryHQFT

end
