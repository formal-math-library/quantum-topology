/-
The category of configurations of gaps and its functor to the opposite simplex category.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Gaps.Configurations
import Canon.Lemmas.FactorizationHomology.GapConfiguration
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Opposite
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.Order.Category.Preord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Configurations of gaps

A configuration of gaps is a finite, nonempty, increasing family of separated closed intervals of
`(-1, 1)`, some of which may be points: the complement in `[-1, 1]` is a disc-like open subset
that contains both end points. Configurations are ordered so that a smaller one has larger gaps,
and then every gap of the larger lies in a unique gap of the smaller, which gives a functor to
the opposite simplex category. It is thick when none of its gaps is a point.

The thick configurations with a prescribed number of gaps have a weakly contractible nerve and
are homotopy final among the thick configurations with a map of their gaps from that number; the
thick configurations below a configuration with the same gaps are weakly contractible and final
among the thick ones below it.

## Main results

* `FactorizationHomology.Bridge.GapData.isWeakEquivalence_structuredArrow_fibre`
* `FactorizationHomology.Bridge.GapData.isWeakEquivalence_structuredArrow_below`
-/

open CategoryTheory Limits Canon Set Opposite
open scoped Simplicial

namespace FactorizationHomology.Bridge.GapData

variable {X Y Z : GapData}

/-- The gaps of a configuration, as an object of the opposite simplex category. -/
noncomputable def gaps : GapData ⥤ SimplexCategoryᵒᵖ where
  obj X := op ⦋X.deg⦌
  map {X Y} f := (show ⦋Y.deg⦌ ⟶ ⦋X.deg⦌ from SimplexCategory.Hom.mk (index (leOfHom f))).op
  map_id X := Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (index_refl X))
  map_comp f g := Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _
    (index_trans (leOfHom f) (leOfHom g)))

/-- A configuration none of whose gaps is a point. -/
def IsThick (X : GapData) : Prop :=
  ∀ i, X.start i < X.stop i

/-- The thick configurations. -/
abbrev Thick : Type :=
  {X : GapData // X.IsThick}

/-- The inclusion of the thick configurations. -/
abbrev thickIncl : Thick ⥤ GapData :=
  (Subtype.mono_coe IsThick).functor

instance : thickIncl.Full :=
  ⟨fun f ↦ ⟨homOfLE (leOfHom f), Subsingleton.elim _ _⟩⟩

instance : thickIncl.Faithful :=
  ⟨fun _ ↦ Subsingleton.elim _ _⟩

/-- The gaps of a thick configuration. -/
noncomputable abbrev thickGaps : Thick ⥤ SimplexCategoryᵒᵖ :=
  thickIncl ⋙ gaps

section Intervals

variable {k : ℕ} {C G : Fin (k + 1) → Set ℝ}

/-- Separated intervals of `(-1, 1)` as a thick configuration. -/
def ofIntervals (hC : ∀ i, C i ⊆ Ioo (-1) 1) (I : GapIntervals C G) : Thick :=
  ⟨{ deg := k
     start := I.left
     stop := I.right
     start_le_stop := fun i ↦ (I.left_lt_right i).le
     neg_one_lt := fun i ↦ (hC i (I.subset i (left_mem_Icc.2 (I.left_lt_right i).le))).1
     stop_lt_one := fun i ↦ (hC i (I.subset i (right_mem_Icc.2 (I.left_lt_right i).le))).2
     separated := I.separated }, I.left_lt_right⟩

theorem ofIntervals_antitone (hC : ∀ i, C i ⊆ Ioo (-1) 1) {I J : GapIntervals C G} (h : I ≤ J) :
    ofIntervals hC J ≤ ofIntervals hC I :=
  fun i ↦ ⟨i, h i⟩

theorem index_ofIntervals (hC : ∀ i, C i ⊆ Ioo (-1) 1) {I J : GapIntervals C G}
    (h : (ofIntervals hC J).1 ≤ (ofIntervals hC I).1) (hIJ : I ≤ J) (i : Fin (k + 1)) :
    index h i = i :=
  index_eq h (hIJ i).1 (hIJ i).2

/-- Separated intervals of `(-1, 1)` as thick configurations, reversing the order. -/
def ofIntervalsFunctor (hC : ∀ i, C i ⊆ Ioo (-1) 1) : (GapIntervals C G)ᵒᵖ ⥤ Thick where
  obj I := ofIntervals hC I.unop
  map f := homOfLE (ofIntervals_antitone hC (leOfHom f.unop))

end Intervals

/-- A category with at most one map between two objects has a weakly contractible nerve when it
has functors to and from one with such a nerve, inverse to each other up to maps. -/
theorem isWeakEquivalence_terminalFrom_nerve_of_thin {D E : Type} [SmallCategory D]
    [SmallCategory E] [Quiver.IsThin D] [Quiver.IsThin E] (F : D ⥤ E) (H : E ⥤ D)
    (hFH : (∀ x, Nonempty (H.obj (F.obj x) ⟶ x)) ∨ ∀ x, Nonempty (x ⟶ H.obj (F.obj x)))
    (hHF : ∀ y, Nonempty (F.obj (H.obj y) ⟶ y))
    (hE : IsWeakEquivalence (terminal.from (nerve E))) :
    IsWeakEquivalence (terminal.from (nerve D)) := by
  have h₁ : Relation.EqvGen HasNatTrans (F ⋙ H) (𝟭 D) := by
    rcases hFH with h | h
    · exact .rel _ _ ⟨{ app := fun x ↦ (h x).some }⟩
    · exact .symm _ _ (.rel _ _ ⟨{ app := fun x ↦ (h x).some }⟩)
  have := (isWeakEquivalence_nerveMap_of_eqvGen F H h₁
    (.rel _ _ ⟨{ app := fun y ↦ (hHF y).some }⟩)).comp hE
  rwa [terminal.comp_from] at this

instance {C D : Type} [SmallCategory C] [SmallCategory D] [Quiver.IsThin C] (d : D) (F : C ⥤ D) :
    Quiver.IsThin (StructuredArrow d F) :=
  fun _ _ ↦ ⟨fun _ _ ↦ StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)⟩

/-- The containers of the gaps of the configurations with `b + 1` gaps. -/
abbrev openContainers (b : ℕ) : Fin (b + 1) → Set ℝ :=
  fun _ ↦ Ioo (-1) 1

/-- The thick configurations with `b + 1` gaps. -/
abbrev Fibre (b : ℕ) : Type :=
  (GapIntervals (openContainers b) fun _ ↦ ∅)ᵒᵖ

/-- The thick configurations with `b + 1` gaps, with the identity of their gaps. -/
noncomputable def fibreArrow (b : ℕ) : Fibre b ⥤ CostructuredArrow thickGaps (op ⦋b⦌) where
  obj I := CostructuredArrow.mk (Y := (ofIntervalsFunctor fun _ ↦ subset_rfl).obj I) (𝟙 _)
  map {I J} f := CostructuredArrow.homMk ((ofIntervalsFunctor fun _ ↦ subset_rfl).map f) (by
    refine (Category.comp_id _).trans (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i ↦ ?_))))
    exact index_ofIntervals (fun _ ↦ subset_rfl) _ (leOfHom f.unop) i)

/-- Separated intervals inside given order connected subsets of `(-1, 1)`, as families in
`(-1, 1)`. -/
def weaken {k : ℕ} {C G : Fin (k + 1) → Set ℝ} (hC : ∀ i, C i ⊆ Ioo (-1) 1)
    (G' : Fin (k + 1) → Set ℝ) (hG : ∀ i, G' i ⊆ G i) (I : GapIntervals C G) :
    GapIntervals (openContainers k) G' where
  left := I.left
  right := I.right
  left_lt_right := I.left_lt_right
  subset i := (I.subset i).trans (hC i)
  superset i := (hG i).trans (I.superset i)
  separated := I.separated

theorem Icc_gap_subset (X : GapData) (i : Fin (X.deg + 1)) :
    Icc (X.start i) (X.stop i) ⊆ Ioo (-1) 1 :=
  fun _ hx ↦ ⟨(X.neg_one_lt i).trans_le hx.1, hx.2.trans_lt (X.stop_lt_one i)⟩

/-- Any number of separated intervals fit in the gaps of a thick configuration, in given ones. -/
theorem nonempty_refinement (X : Thick) {b : ℕ} (φ : Fin (b + 1) →o Fin (X.1.deg + 1)) :
    Nonempty (GapIntervals (fun j ↦ Icc (X.1.start (φ j)) (X.1.stop (φ j))) fun _ ↦ ∅) := by
  have hpos : (0 : ℝ) < 2 * b + 3 := by positivity
  let a : Fin (b + 1) → ℝ → ℝ := fun j c ↦
    X.1.start (φ j) + (X.1.stop (φ j) - X.1.start (φ j)) * ((2 * (j : ℕ) + c) / (2 * b + 3))
  have hlen : ∀ j, 0 < X.1.stop (φ j) - X.1.start (φ j) := fun j ↦ sub_pos.2 (X.2 _)
  have ha : ∀ j (c : ℝ), 0 ≤ c → c ≤ 2 → X.1.start (φ j) ≤ a j c ∧ a j c ≤ X.1.stop (φ j) := by
    intro j c h₀ h₂
    have hj : ((j : ℕ) : ℝ) ≤ b := by exact_mod_cast Nat.lt_succ_iff.1 j.2
    have h : 0 ≤ (2 * ((j : ℕ) : ℝ) + c) / (2 * b + 3) ∧
        (2 * ((j : ℕ) : ℝ) + c) / (2 * b + 3) ≤ 1 :=
      ⟨by positivity, (div_le_one hpos).2 (by linarith)⟩
    constructor <;> simp only [a] <;> nlinarith [hlen j, h.1, h.2]
  refine ⟨{ left := fun j ↦ a j 1
            right := fun j ↦ a j 2
            left_lt_right := fun j ↦ ?_
            subset := fun j x hx ↦ ⟨(ha j 1 zero_le_one (by norm_num)).1.trans hx.1,
              hx.2.trans (ha j 2 zero_le_two le_rfl).2⟩
            superset := fun j ↦ empty_subset _
            separated := fun i j hij ↦ ?_ }⟩
  · simp only [a]
    have : (2 * ((j : ℕ) : ℝ) + 1) / (2 * b + 3) < (2 * ((j : ℕ) : ℝ) + 2) / (2 * b + 3) :=
      (div_lt_div_iff_of_pos_right hpos).2 (by linarith)
    nlinarith [hlen j]
  · rcases (φ.monotone hij.le).eq_or_lt with h | h
    · simp only [a]
      rw [h]
      have hij' : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij
      have : (2 * ((i : ℕ) : ℝ) + 2) / (2 * b + 3) < (2 * ((j : ℕ) : ℝ) + 1) / (2 * b + 3) :=
        (div_lt_div_iff_of_pos_right hpos).2 (by linarith)
      nlinarith [hlen j]
    · exact ((ha i 2 zero_le_two le_rfl).2.trans_lt (X.1.separated h)).trans_le
        (ha j 1 zero_le_one (by norm_num)).1

/-- The thick configurations with `b + 1` gaps are homotopy final among the thick configurations
with a map to their gaps from `b + 1` ones. -/
theorem isWeakEquivalence_structuredArrow_fibre (b : ℕ)
    (l : CostructuredArrow thickGaps (op ⦋b⦌)) :
    IsWeakEquivalence (terminal.from (nerve (StructuredArrow l (fibreArrow b)))) := by
  let φ : Fin (b + 1) →o Fin (l.left.1.deg + 1) := l.hom.unop.toOrderHom
  let C : Fin (b + 1) → Set ℝ := fun j ↦ Icc (l.left.1.start (φ j)) (l.left.1.stop (φ j))
  have hC : ∀ j, C j ⊆ Ioo (-1) 1 := fun j ↦ Icc_gap_subset _ _
  let R : StructuredArrow l (fibreArrow b) ⥤ (GapIntervals C fun _ ↦ ∅)ᵒᵖ :=
    { obj := fun x ↦ op
        { left := x.right.unop.left
          right := x.right.unop.right
          left_lt_right := x.right.unop.left_lt_right
          subset := fun j ↦ by
            have h := index_spec (leOfHom (thickIncl.map x.hom.left)) j
            have e : index (leOfHom (thickIncl.map x.hom.left)) j = φ j :=
              congrArg (fun q ↦ q.toOrderHom j) (congrArg Quiver.Hom.unop
                ((Category.comp_id _).symm.trans (CostructuredArrow.w x.hom)))
            rw [e] at h
            exact Icc_subset_Icc h.1 h.2
          superset := fun _ ↦ empty_subset _
          separated := x.right.unop.separated }
      map := fun f ↦ (homOfLE (fun i ↦ leOfHom f.right.unop i)).op }
  let L : (GapIntervals C fun _ ↦ ∅)ᵒᵖ ⥤ StructuredArrow l (fibreArrow b) :=
    { obj := fun I ↦
        have hle : l.left.1 ≤ (ofIntervals (fun _ ↦ subset_rfl)
            (weaken hC (fun _ ↦ ∅) (fun _ ↦ subset_rfl) I.unop)).1 := fun j ↦
          have hI := (I.unop.subset j)
          ⟨φ j, (hI (left_mem_Icc.2 (I.unop.left_lt_right j).le)).1,
            (hI (right_mem_Icc.2 (I.unop.left_lt_right j).le)).2⟩
        StructuredArrow.mk (Y := op (weaken hC (fun _ ↦ ∅) (fun _ ↦ subset_rfl) I.unop))
          (CostructuredArrow.homMk (homOfLE hle) (by
            refine (Category.comp_id _).trans (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _
              (OrderHom.ext _ _ (funext fun j ↦ ?_))))
            have hI := (I.unop.subset j)
            exact index_eq hle (hI (left_mem_Icc.2 (I.unop.left_lt_right j).le)).1
              (hI (right_mem_Icc.2 (I.unop.left_lt_right j).le)).2))
      map := fun f ↦ StructuredArrow.homMk (homOfLE fun i ↦ leOfHom f.unop i).op
        (CostructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)) }
  exact isWeakEquivalence_terminalFrom_nerve_of_thin R L
    (.inl fun x ↦ ⟨StructuredArrow.homMk (𝟙 x.right) (CostructuredArrow.hom_ext _ _
      (Subsingleton.elim _ _))⟩)
    (fun I ↦ ⟨𝟙 I⟩)
    (isWeakEquivalence_terminalFrom_nerve_op (GapIntervals.isWeakEquivalence_terminalFrom_nerve _ _
      (fun _ ↦ ordConnected_Icc) (nonempty_refinement l.left φ)))

/-- The thick configurations with `b + 1` gaps have a weakly contractible nerve. -/
theorem isWeakEquivalence_terminalFrom_nerve_fibre (b : ℕ) :
    IsWeakEquivalence (terminal.from (nerve (Fibre b))) := by
  refine isWeakEquivalence_terminalFrom_nerve_op (GapIntervals.isWeakEquivalence_terminalFrom_nerve
    _ _ (fun _ ↦ ordConnected_Ioo) ?_)
  let X : Thick := ⟨{
    deg := 0
    start := fun _ ↦ 0
    stop := fun _ ↦ 1 / 2
    start_le_stop := fun _ ↦ by norm_num
    neg_one_lt := fun _ ↦ by norm_num
    stop_lt_one := fun _ ↦ by norm_num
    separated := fun i j h ↦ absurd h (by omega) }, fun _ ↦ by norm_num⟩
  obtain ⟨I⟩ := nonempty_refinement X (b := b) ⟨fun _ ↦ 0, monotone_const⟩
  exact ⟨weaken (fun _ ↦ Icc_gap_subset X.1 _) _ (fun _ ↦ subset_rfl) I⟩

/-- The gaps of a configuration, as sets. -/
abbrev gapSet (Y : GapData) : Fin (Y.deg + 1) → Set ℝ :=
  fun j ↦ Icc (Y.start j) (Y.stop j)

/-- The thick configurations below a configuration, with the same gaps. -/
abbrev Below (Y : GapData) : Type :=
  (GapIntervals (openContainers Y.deg) (gapSet Y))ᵒᵖ

theorem ofIntervals_le (Y : GapData) (I : GapIntervals (openContainers Y.deg) (gapSet Y)) :
    (ofIntervals (fun _ ↦ subset_rfl) I).1 ≤ Y :=
  fun j ↦ ⟨j, (I.superset j (left_mem_Icc.2 (Y.start_le_stop j))).1,
    (I.superset j (right_mem_Icc.2 (Y.start_le_stop j))).2⟩

/-- The thick configurations below a configuration with the same gaps, among the thick ones
below it. -/
def belowArrow (Y : GapData) : Below Y ⥤ CostructuredArrow thickIncl Y where
  obj I := CostructuredArrow.mk (Y := (ofIntervalsFunctor fun _ ↦ subset_rfl).obj I)
    (homOfLE (ofIntervals_le Y I.unop))
  map f := CostructuredArrow.homMk ((ofIntervalsFunctor fun _ ↦ subset_rfl).map f)
    (Subsingleton.elim _ _)

/-- The gaps of a configuration thicken to separated intervals, inside given intervals around
them that are not points. -/
theorem nonempty_thickening (Y : GapData) {c d : Fin (Y.deg + 1) → ℝ} (hcd : ∀ j, c j < d j)
    (hc : ∀ j, c j ≤ Y.start j) (hd : ∀ j, Y.stop j ≤ d j) :
    Nonempty (GapIntervals (fun j ↦ Icc (c j) (d j)) (gapSet Y)) := by
  classical
  let D : Finset ℝ := insert 1 (Finset.univ.image
    fun p : Fin (Y.deg + 1) × Fin (Y.deg + 1) ↦ if p.1 < p.2 then Y.start p.2 - Y.stop p.1 else 1)
  have hDne : D.Nonempty := Finset.insert_nonempty _ _
  let δ := D.min' hDne / 3
  have hδ : 0 < δ := by
    have : 0 < D.min' hDne := (Finset.lt_min'_iff _ _).2 fun x hx ↦ by
      simp only [D, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with rfl | ⟨⟨i, j⟩, rfl⟩
      · exact zero_lt_one
      · split_ifs with h
        · exact sub_pos.2 (Y.separated h)
        · exact zero_lt_one
    positivity
  refine ⟨{ left := fun j ↦ max (c j) (Y.start j - δ)
            right := fun j ↦ min (d j) (Y.stop j + δ)
            left_lt_right := fun j ↦ ?_
            subset := fun j ↦ Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
            superset := fun j ↦ Icc_subset_Icc (max_le (hc j) (by linarith))
              (le_min (hd j) (by linarith))
            separated := fun i j h ↦ ?_ }⟩
  · have := Y.start_le_stop j
    exact max_lt (lt_min (hcd j) (by linarith [hc j]))
      (lt_min (by linarith [hd j]) (by linarith))
  · have hmem : Y.start j - Y.stop i ∈ D := Finset.mem_insert_of_mem
      (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, if_pos h⟩)
    have := D.min'_le _ hmem
    have hδD : 3 * δ = D.min' hDne := by simp only [δ]; ring
    calc min (d i) (Y.stop i + δ) ≤ Y.stop i + δ := min_le_right _ _
      _ < Y.start j - δ := by linarith
      _ ≤ max (c j) (Y.start j - δ) := le_max_right _ _

/-- Every configuration has a thick one below it with the same gaps. -/
theorem nonempty_below (Y : GapData) :
    Nonempty (GapIntervals (openContainers Y.deg) (gapSet Y)) := by
  obtain ⟨I⟩ := nonempty_thickening Y (c := fun j ↦ (Y.start j - 1) / 2)
    (d := fun j ↦ (Y.stop j + 1) / 2) (fun j ↦ by linarith [Y.start_le_stop j])
    (fun j ↦ by linarith [Y.neg_one_lt j]) (fun j ↦ by linarith [Y.stop_lt_one j])
  exact ⟨weaken (fun j x hx ↦ ⟨by linarith [hx.1, Y.neg_one_lt j],
    by linarith [hx.2, Y.stop_lt_one j]⟩) _ (fun _ ↦ subset_rfl) I⟩

/-- The thick configurations below a configuration with the same gaps have a weakly contractible
nerve. -/
theorem isWeakEquivalence_terminalFrom_nerve_below (Y : GapData) :
    IsWeakEquivalence (terminal.from (nerve (Below Y))) :=
  isWeakEquivalence_terminalFrom_nerve_op (GapIntervals.isWeakEquivalence_terminalFrom_nerve
    _ _ (fun _ ↦ ordConnected_Ioo) (nonempty_below Y))

/-- The thick configurations below a configuration with the same gaps are homotopy final among
the thick ones below it. -/
theorem isWeakEquivalence_structuredArrow_below (Y : GapData) (l : CostructuredArrow thickIncl Y) :
    IsWeakEquivalence (terminal.from (nerve (StructuredArrow l (belowArrow Y)))) := by
  let φ : Fin (Y.deg + 1) →o Fin (l.left.1.deg + 1) := index (leOfHom l.hom)
  let C : Fin (Y.deg + 1) → Set ℝ := fun j ↦ Icc (l.left.1.start (φ j)) (l.left.1.stop (φ j))
  have hC : ∀ j, C j ⊆ Ioo (-1) 1 := fun j ↦ Icc_gap_subset _ _
  let R : StructuredArrow l (belowArrow Y) ⥤ (GapIntervals C (gapSet Y))ᵒᵖ :=
    { obj := fun x ↦ op
        { left := x.right.unop.left
          right := x.right.unop.right
          left_lt_right := x.right.unop.left_lt_right
          subset := fun j ↦ by
            obtain ⟨i, hi⟩ := leOfHom x.hom.left j
            have hI := ofIntervals_le Y x.right.unop j
            have e : φ j = i := index_eq _
              (hi.1.trans (x.right.unop.superset j (left_mem_Icc.2 (Y.start_le_stop j))).1)
              ((x.right.unop.superset j (right_mem_Icc.2 (Y.start_le_stop j))).2.trans hi.2)
            simp only [C, e]
            exact Icc_subset_Icc hi.1 hi.2
          superset := x.right.unop.superset
          separated := x.right.unop.separated }
      map := fun f ↦ (homOfLE (fun i ↦ leOfHom f.right.unop i)).op }
  let L : (GapIntervals C (gapSet Y))ᵒᵖ ⥤ StructuredArrow l (belowArrow Y) :=
    { obj := fun I ↦
        have hle : l.left ≤ ofIntervals (fun _ ↦ subset_rfl)
            (weaken hC (gapSet Y) (fun _ ↦ subset_rfl) I.unop) := fun j ↦
          have hI := (I.unop.subset j)
          ⟨φ j, (hI (left_mem_Icc.2 (I.unop.left_lt_right j).le)).1,
            (hI (right_mem_Icc.2 (I.unop.left_lt_right j).le)).2⟩
        StructuredArrow.mk (Y := op (weaken hC (gapSet Y) (fun _ ↦ subset_rfl) I.unop))
          (CostructuredArrow.homMk (homOfLE hle) (Subsingleton.elim _ _))
      map := fun f ↦ StructuredArrow.homMk (homOfLE fun i ↦ leOfHom f.unop i).op
        (CostructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)) }
  exact isWeakEquivalence_terminalFrom_nerve_of_thin R L
    (.inl fun x ↦ ⟨StructuredArrow.homMk (𝟙 x.right) (CostructuredArrow.hom_ext _ _
      (Subsingleton.elim _ _))⟩)
    (fun I ↦ ⟨𝟙 I⟩)
    (isWeakEquivalence_terminalFrom_nerve_op (GapIntervals.isWeakEquivalence_terminalFrom_nerve _ _
      (fun _ ↦ ordConnected_Icc) (nonempty_thickening Y (fun _ ↦ l.left.2 _)
        (fun j ↦ (index_spec (leOfHom l.hom) j).1) fun j ↦ (index_spec (leOfHom l.hom) j).2)))

end FactorizationHomology.Bridge.GapData
