/-
A handle inserted at a place of the first component and what it tracks.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Insertion
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.CellCarried
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.SquareCells

/-!
# A handle inserted at a place

The paragraph which inserts a handle after the first `i` of a component has the value of that
insertion for every data.  In the model of an input it tracks the handles and the necks before
that place by those at the same places, and the later handles by those one place further.

## Main definitions

* `BordismPresentation.StandardPiece.insertRowPara`, `insertPara`: the paragraphs.

## Main results

* `dataValue_insertPara_heq`: the value.
* `carried_insert_handleLoop`, `carried_insert_neckLoop_le`: the loops.
-/

open scoped unitInterval
open Set Function Topology BordismB BordismB.TwoBordism
open CategoryTheory Bicategory
open Manifold (halfLineMk)

noncomputable section

universe w v u₁

namespace BordismPresentation

open Generation

/-- Every class tracks the incoming end of the source by that of the target. -/
theorem tracks_inEnd {m : ℕ} {M N : ClosedOrientedManifold m} {S T : BordismB M N}
    (a : Class S T) : Tracks a (fun x : M.carrier => S.inCollar (halfLineMk 0, x))
      fun x => T.inCollar (halfLineMk 0, x) := by
  obtain ⟨W, rfl⟩ := Quotient.exists_rep a
  have h0 : (halfLineMk 0).1 0 = (0 : ℝ) := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  refine ⟨W, fun q => W.inCollar (halfLineMk 0, (q.2, q.1)), rfl,
    W.isLocalDiffeomorph_inCollar.contMDiff.continuous.comp
      (continuous_const.prodMk (continuous_snd.prodMk continuous_fst)), fun x => ?_, fun x => ?_⟩
  · obtain ⟨r, hr, h⟩ := W.exists_sourceCollar_inCollar
    rw [h _ _ x (h0.trans_lt hr) (h0.trans_lt hr)]
    refine congrArg (fun p => W.inCollar (halfLineMk 0, p)) (Prod.ext (Subtype.ext ?_) rfl)
    show (0 : ℝ) = ((cylinderInCollar M.carrier (halfLineMk 0, x)).1 : ℝ)
    rw [cylinderInCollar_fst, Manifold.halfLineCoord_mk_of_nonneg le_rfl]
    simp [collarProfile]
  · obtain ⟨r, hr, h⟩ := W.exists_targetCollar_inCollar
    rw [h _ _ x (h0.trans_lt hr) (h0.trans_lt hr)]
    refine congrArg (fun p => W.inCollar (halfLineMk 0, p)) (Prod.ext (Subtype.ext ?_) rfl)
    show (1 : ℝ) = ((cylinderOutCollar M.carrier (halfLineMk 0, x)).1 : ℝ)
    rw [cylinderOutCollar_fst]
    simp [collarProfile]

namespace StandardPiece

open Surgery Model MappingClass ParagraphCalculus
open RibbonGen₁ (A)

/-- A handle inserted in a row after its first `i`, as a paragraph. -/
def insertRowPara : ∀ g, ℕ → Paragraph RibbonGen₂.{0} (handles.{0} g) (handles.{0} (g + 1))
  | g, 0 => seq (pairLeftUnit (handles g)).2
      (Paragraph.whiskerLeft (handles g) (.ofGen RibbonGen₂.epsilonDagger))
  | 0, _ + 1 => seq (pairLeftUnit (handles 0)).2
      (Paragraph.whiskerLeft (handles 0) (.ofGen RibbonGen₂.epsilonDagger))
  | g + 1, i + 1 => Paragraph.whiskerRight (insertRowPara g i) (RibbonGen₁.m.comp RibbonGen₁.Δ)
termination_by structural _ i => i

/-- A handle inserted in the first component after its first `i`, as a paragraph. -/
def insertPara (g i : ℕ) (hs : List ℕ) :
    Paragraph RibbonGen₂.{0} (closedStandard (g :: hs)) (closedStandard ((g + 1) :: hs)) :=
  Paragraph.whiskerLeft (closedStandard hs)
    (Paragraph.whiskerRight (Paragraph.whiskerLeft RibbonGen₁.e (insertRowPara g i)) RibbonGen₁.u)

section Value

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The value of a row with one handle at its start. -/
theorem dataValue_insertRowPara_zero (g : ℕ) :
    dataValue D (insertRowPara g 0) = (λ_ (row D g)).inv ≫ D.epsilonDagger ▷ row D g :=
  (dataValue_seq D _ _).trans (congrArg₂ (· ≫ ·) (hasValue_leftUnit D (handles g)).2
    (dataValue_whiskerLeft D _ _))

/-- The value of a handle inserted in a row is the insertion. -/
theorem dataValue_insertRowPara_heq : ∀ {g i : ℕ}, i ≤ g →
    HEq (dataValue D (insertRowPara g i)) (insertAt D g i)
  | g, 0, _ => by
    have key : ∀ {R R' : D.obj ⟶ D.obj}, R = R' →
        HEq ((λ_ R).inv ≫ D.epsilonDagger ▷ R) ((λ_ R').inv ≫ D.epsilonDagger ▷ R') := by
      rintro R _ rfl
      rfl
    exact (heq_of_eq (dataValue_insertRowPara_zero D g)).trans
      (key (sentence_handles.{w, v, u₁, 0} D g))
  | g + 1, i + 1, hi => by
    have key : ∀ {R R' S S' : D.obj ⟶ D.obj} {x : R ⟶ S} {x' : R' ⟶ S'}, R = R' → S = S' →
        HEq x x' → HEq (torus D ◁ x) (torus D ◁ x') := by
      rintro _ _ _ _ _ _ rfl rfl h
      rw [eq_of_heq h]
    exact (heq_of_eq (dataValue_whiskerRight D (RibbonGen₁.m.comp RibbonGen₁.Δ) _)).trans
      (key (sentence_handles.{w, v, u₁, 0} D g) (sentence_handles.{w, v, u₁, 0} D (g + 1))
        (dataValue_insertRowPara_heq (Nat.le_of_succ_le_succ hi)))

/-- **The value of a handle inserted at a place** is the handle inserted there. -/
theorem dataValue_insertPara_heq {g i : ℕ} (hi : i ≤ g) (hs : List ℕ) :
    HEq (dataValue D (insertPara g i hs))
      (StandardSquare.insertHandle D g i ▷ StandardHandle.closed D hs) := by
  have key : ∀ {R R' S S' : D.obj ⟶ D.obj} {C C' : N.monoidal.tensorUnit.unit ⟶
      N.monoidal.tensorUnit.unit} {x : R ⟶ S} {x' : R' ⟶ S'}, R = R' → S = S' → C = C' →
      HEq x x' → HEq ((D.unit ◁ x ▷ D.counit) ▷ C) ((D.unit ◁ x' ▷ D.counit) ▷ C') := by
    rintro _ _ _ _ _ _ _ _ rfl rfl rfl h
    rw [eq_of_heq h]
  refine (heq_of_eq ((dataValue_whiskerLeft D _ _).trans (congrArg (· ▷ _)
    ((dataValue_whiskerRight D RibbonGen₁.u _).trans
      (congrArg (fun z => D.unit ◁ z) (dataValue_whiskerLeft D _ RibbonGen₁.e)))))).trans ?_
  exact key (sentence_handles.{w, v, u₁, 0} D g) (sentence_handles.{w, v, u₁, 0} D (g + 1))
    (value_closedStandard D hs) (dataValue_insertRowPara_heq D hi)

end Value

variable (J : BuildInput)

/-- A handle inserted at the start of a row moves the row one place on. -/
theorem tracks_insertRow_zero (g : ℕ) :
    Tracks (dataValue J.data (insertRowPara g 0) :
        Class (handlesValue J g) (handlesValue J (g + 1)))
      (fun z : (handlesValue J g).carrier => z) (glueR (handleBordism J) (handlesValue J g)) := by
  let R := handlesValue J g
  let l := leftUnitDiffeo R 1 one_pos
  let y : Class (glue (BordismB.cylinder circle) R) (handlesValue J (g + 1)) :=
    Class.hglue (classTimeReverse J.epsilon) (Class.id R)
  have e : (dataValue J.data (insertRowPara g 0) :
      Class (handlesValue J g) (handlesValue J (g + 1))) =
        Class.vcomp (Class.ofDiffeo l.symm) y :=
    (dataValue_insertRowPara_zero J.data g).trans rfl
  obtain ⟨G, hG, h₀, h₁⟩ := exists_homotopy_leftUnit R one_pos
  have t : Tracks y (fun z => glueR (BordismB.cylinder circle) R z)
      (fun z => glueR (handleBordism J) R z) :=
    (tracks_id (S := R) (f := fun z => z) continuous_id).hglue_right _
  have t₁ : Tracks (dataValue J.data (insertRowPara g 0) :
      Class (handlesValue J g) (handlesValue J (g + 1))) (fun z => G (z, 1))
      (fun z => glueR (handleBordism J) R z) :=
    (congrArg (Tracks · _ _) e).mpr (Tracks.ofDiffeo_vcomp (p := l.symm)
      (t.congr (fun z => (congrArg (fun w => l.symm w) (h₁ z)).trans
        (CollarDiffeo.symm_apply_apply l _)) fun _ => rfl))
  exact (t₁.homotopy_source (G := fun p => G (p.1, σ p.2))
    (hG.comp (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd)))
    fun z => congrArg (fun s => G (z, s)) unitInterval.symm_zero).congr
      (fun z => ((congrArg (fun s => G (z, s)) unitInterval.symm_one).trans (h₀ z)).symm)
      fun _ => rfl

/-- **A handle inserted in a row** keeps the handles and necks before its place and moves the
later ones one place on. -/
theorem tracks_insertRow : ∀ (g : ℕ) (i : Fin (g + 1)),
    let y : Class (handlesValue J g) (handlesValue J (g + 1)) :=
      dataValue J.data (insertRowPara g i)
    (∀ k, Tracks y (handlesPiece J g k) (handlesPiece J (g + 1) (i.succAbove k))) ∧
      ∀ j, (j ≤ i → Tracks y (rowNeck J g j) (rowNeck J (g + 1) j.castSucc)) ∧
        (i ≤ j → Tracks y (rowNeck J g j) (rowNeck J (g + 1) j.succ)) := by
  intro g
  induction g with
  | zero =>
    intro i
    obtain rfl : i = 0 := Fin.eq_zero i
    refine ⟨fun k => k.elim0, fun j => ?_⟩
    obtain rfl : j = 0 := Fin.eq_zero j
    exact ⟨fun _ => tracks_inEnd _, fun _ =>
      (tracks_insertRow_zero J 0).comp (continuous_rowNeck 0 0)⟩
  | succ g ih =>
    intro i
    induction i using Fin.cases with
    | zero =>
      refine ⟨fun k => ?_, fun j => ⟨fun hj => ?_, fun _ =>
        ((tracks_insertRow_zero J (g + 1)).comp (g := rowNeck J (g + 1) j)
          (continuous_rowNeck (g + 1) j)).congr (fun _ => rfl) fun _ => rfl⟩⟩
      · rw [Fin.succAbove_zero]
        exact ((tracks_insertRow_zero J (g + 1)).comp (g := handlesPiece J (g + 1) k)
          (isInteriorPiece_handlesPiece (g + 1) k).continuous).congr (fun _ => rfl) fun _ => rfl
      · obtain rfl : j = 0 := le_antisymm hj (Fin.zero_le j)
        exact tracks_inEnd _
    | succ i =>
      obtain ⟨hh, hn⟩ := ih i
      have e : (dataValue J.data (insertRowPara (g + 1) i.succ) :
          Class (handlesValue J (g + 1)) (handlesValue J (g + 1 + 1))) =
            Class.hglue (Class.id (handleBordism J))
              (dataValue J.data (insertRowPara g i) :
                Class (handlesValue J g) (handlesValue J (g + 1))) :=
        dataValue_whiskerRight J.data (RibbonGen₁.m.comp RibbonGen₁.Δ) (insertRowPara g i)
      refine ⟨fun k => (congrArg (Tracks · _ _) e).mpr ?_, fun j => ?_⟩
      · induction k using Fin.cases with
        | zero =>
          rw [Fin.succ_succAbove_zero]
          exact (tracks_id (S := handleBordism J) (f := fun w => w) continuous_id).hglue_left _
        | succ k =>
          rw [Fin.succ_succAbove_succ]
          exact (hh k).hglue_right (Class.id (handleBordism J))
      · induction j using Fin.cases with
        | zero => exact ⟨fun _ => tracks_inEnd _, fun h => absurd h (not_le.2 (Fin.succ_pos i))⟩
        | succ j =>
          exact ⟨fun h => (congrArg (Tracks · _ _) e).mpr
              (((hn j).1 (Fin.succ_le_succ_iff.1 h)).hglue_right (Class.id (handleBordism J))),
            fun h => (congrArg (Tracks · _ _) e).mpr
              (((hn j).2 (Fin.succ_le_succ_iff.1 h)).hglue_right (Class.id (handleBordism J)))⟩

section Surface

open Oriented.CobBicat

variable {J} (hA : J.data.IsAnomalyFree) (g : ℕ) (i : Fin (g + 1)) (hs : List ℕ)

/-- The value of a handle inserted in a component is that in its row, whiskered. -/
theorem paragraph_insertPara :
    (builtModel hA).paragraph (insertPara g i hs) =
      (Class.hglue (Class.hglue (Class.id J.unit) (Class.hglue
        (dataValue J.data (insertRowPara g i) : Class (handlesValue J g) (handlesValue J (g + 1)))
        (Class.id (BordismB.reverse J.unit)))) (Class.id (closedValue (builtModel hA) hs)) :
          Class (closedValue (builtModel hA) (g :: hs))
            (closedValue (builtModel hA) ((g + 1) :: hs))) :=
  (dataValue_whiskerLeft J.data _ _).trans (congrArg (· ▷ _)
    ((dataValue_whiskerRight J.data RibbonGen₁.u _).trans
      (congrArg (fun z => J.data.unit ◁ z) (dataValue_whiskerLeft J.data _ RibbonGen₁.e))))

/-- What a row tracks is tracked by the component with a handle inserted. -/
theorem tracks_insertPara {X : Type*} [TopologicalSpace X] {u : X → (handlesValue J g).carrier}
    {u' : X → (handlesValue J (g + 1)).carrier}
    (h : Tracks (dataValue J.data (insertRowPara g i) :
      Class (handlesValue J g) (handlesValue J (g + 1))) u u') :
    Tracks ((builtModel hA).paragraph (insertPara g i hs) :
        Class (closedValue (builtModel hA) (g :: hs))
          (closedValue (builtModel hA) ((g + 1) :: hs)))
      (fun z => glueL (componentValue (builtModel hA) g) (closedValue (builtModel hA) hs)
        (glueR J.unit _ (glueL (handlesValue J g) (BordismB.reverse J.unit) (u z))))
      fun z => glueL (componentValue (builtModel hA) (g + 1)) (closedValue (builtModel hA) hs)
        (glueR J.unit _ (glueL (handlesValue J (g + 1)) (BordismB.reverse J.unit) (u' z))) :=
  (congrArg (fun a : Class (closedValue (builtModel hA) (g :: hs))
      (closedValue (builtModel hA) ((g + 1) :: hs)) => Tracks a _ _)
    (paragraph_insertPara hA g i hs)).mpr (((h.hglue_left _).hglue_right _).hglue_left _)

variable {hA g i hs} {ι : J.mul.carrier → ℂ}
  (hι : IsStandardPants (J.mul : BordismB (circle.sum circle) circle) ι)
  {x : standardSurface (builtModel hA) (g :: hs) ⟶ standardSurface (builtModel hA) ((g + 1) :: hs)}
  (hx : toClass x = (builtModel hA).paragraph (insertPara g i hs))

include hx in
/-- **A handle inserted at a place carries a longitude past it.** -/
theorem carried_insert_handleLoop (k : Fin g) :
    Carried x (some (inHead hA hs (handleLoop hA hι g k)))
      (some (inHead hA hs (handleLoop hA hι (g + 1) (i.succAbove k)))) :=
  Tracks.carried ((congrArg (Tracks · _ _) hx).mpr
    ((tracks_insertPara hA g i hs ((tracks_insertRow J g i).1 k)).comp
      (isSimpleClosedCurve_handleLongitude hι).choose_spec.1.continuous))
    (fun _ => rfl) fun _ => rfl

include hx in
/-- **A handle inserted at a place keeps the necks up to it.** -/
theorem carried_insert_neckLoop_le {j : Fin (g + 1)} (hj : j ≤ i) :
    Carried x (some (inHead hA hs (neckLoop hA g j)))
      (some (inHead hA hs (neckLoop hA (g + 1) j.castSucc))) :=
  Tracks.carried ((congrArg (Tracks · _ _) hx).mpr
    (tracks_insertPara hA g i hs (((tracks_insertRow J g i).2 j).1 hj)))
    (fun _ => rfl) fun _ => rfl

end Surface

end StandardPiece

end BordismPresentation
