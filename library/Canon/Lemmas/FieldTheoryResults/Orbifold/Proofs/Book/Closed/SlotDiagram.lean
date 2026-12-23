/-
The diagram of the slots on the screen of a book and its value.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookScene
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.Cancel
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.WordLanes

/-!
# The slots on the screen of a book

The strands of the slots on the screen are lanes: the strands of the word with its excursions,
bent by the slant of the page and by the corrections in the columns.  Both bendings are shears,
so they can be undone; the diagram of the slots alone has the braid of the word as value.

## Main definitions

* `FieldTheoryResults.Orbifold.slotBoundary`: the slots at the seam alone.
* `FieldTheoryResults.Orbifold.slotBoundaryIso`: its evaluation as the product at the slots.

## Main results

* `FieldTheoryResults.Orbifold.exists_slotDiagram`: the diagram and its value.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set
open LatticeConjectures.Skein.LabelledLanes
open Braid (strand strandPerm)
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices BookScene windowTime)
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightPos seamPlace columnDepth)
open DefectTQFT.SurgeryHQFT.OpenBook.Model (mid)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookFlips bookWord bookSchedule allLetters PageStrand)
open scoped ContDiff

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n : ℕ} {Cat : Type u}

/-! ### The boundary -/

/-- The place at the seam of a slot is that of its point of the page. -/
theorem seamPlace_slot (k : Fin n) : seamPlace n (.inr k) = pagePlace n (k.val : ℂ) := by
  simp [seamPlace, Coordinates.seamPoint, Stages.restPath, Stages.slots, pagePlace_eq,
    Coordinates.slant, Coordinates.straightPos_eq, Complex.real_smul]

/-- **The slots at the seam alone**, directed downwards. -/
def slotBoundary (a : Fin n → Cat) : Boundary Cat where
  pts := range fun k : Fin n => (seamPlace n (.inr k), ((1 : ℝ), (0 : ℝ)), a k, false)
  finite := finite_range _
  mem_openSquare := by rintro _ ⟨k, rfl⟩; exact Coordinates.seamPlace_mem _
  framing_ne_zero := by rintro _ ⟨k, rfl⟩; simp
  position_injective := by
    rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ h
    simp only [seamPlace_slot] at h
    rw [strictMono_snd_pagePlace.injective (congrArg Prod.snd h)]

/-- The slots at the seam are centred. -/
theorem slotBoundary_isCentred (a : Fin n → Cat) : (slotBoundary a).IsCentred := by
  rintro _ ⟨k, rfl⟩
  exact ⟨rfl, rfl⟩

variable [Category.{v} Cat] [MonoidalCategory Cat] [RightRigidCategory Cat]

/-- The objects of the slots at the seam, in their order. -/
theorem map_ptObj_slotBoundary (a : Fin n → Cat) :
    (slotBoundary a).pointList.map Boundary.ptObj =
      RibbonDiagramB.endObjs (labelRow (fun s : Fin n => (a s, false)) (slotRow fun s => s)) := by
  rw [endObjs_labelRow, labels_slotRow, ← Boundary.eq_pointList _
    (l := List.ofFn fun k : Fin n => (seamPlace n (.inr k), ((1 : ℝ), (0 : ℝ)), a k, false))
    (List.pairwise_ofFn.2 fun i j hij => Or.inl (by
      simpa only [seamPlace_slot] using strictMono_snd_pagePlace hij))
    fun p => by simp [slotBoundary, List.mem_ofFn], List.map_ofFn, List.map_ofFn]
  rfl

/-- **The evaluation of the slots at the seam** is the product of the objects at the slots, each
the dual of its colour. -/
def slotBoundaryIso (a : Fin n → Cat) :
    (slotBoundary a).evalObj ≅ slotsObj fun s => (a s)ᘁ :=
  rowComparison _ _ (map_ptObj_slotBoundary a) ≪≫
    eqToIso (labelObj_slotRow (fun s : Fin n => (a s, false)) fun s => s)

/-! ### The bent strands -/

variable {w : List (Fin (n - 1) × Bool)} {s : BookShears w} {slack : ℝ}
  {C : BookChoices s slack} (E : BookScene C)

omit [Category.{v} Cat] [MonoidalCategory Cat] [RightRigidCategory Cat]

/-- The time of a height of the screen. -/
def heightTime (t : ℝ) : ℝ :=
  1 - E.margin - (1 - 2 * E.margin) * t

/-- The room in the heights beyond the box in which the slots stand still. -/
def endRoom : ℝ :=
  min (1 / (40 * (bookFlips w).length)) E.seamTime

/-- The room is positive. -/
theorem endRoom_pos : 0 < endRoom E := by
  have := Cell.bookFlips_pos w
  exact lt_min (by positivity) E.seamTime_pos

/-- The correction in the columns at a height, cut off beyond the box. -/
def columnBend (t y : ℝ) : ℝ :=
  smoothStep (-endRoom E) 0 t * (1 - smoothStep 1 (1 + endRoom E) t) *
    columnDepth C.point (fun k => windowTime (bookFlips w).length k.1 0) s.slopes C.width
      C.duration (heightTime E t) (mid n + 3 / 4 * (y - 1 / 2))

/-- The place of a point of the page slanted and corrected in the proportion `1 - u`. -/
def bentPlace (u t : ℝ) (z : ℂ) : ℝ × ℝ :=
  let y := 4 / 3 * ((straightPos n z).re + (1 - u) / 20 * (straightPos n z).im - mid n) + 1 / 2
  (1 / 2 - (straightPos n z).im + (1 - u) * columnBend E t y, y)

/-- Within the box the correction is that of the columns. -/
theorem columnBend_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    columnBend E t y = columnDepth C.point (fun k => windowTime (bookFlips w).length k.1 0)
      s.slopes C.width C.duration (heightTime E t) (mid n + 3 / 4 * (y - 1 / 2)) := by
  have h := endRoom_pos E
  rw [columnBend, smoothStep_of_ge (by linarith) ht.1, smoothStep_of_le (by linarith) ht.2]
  ring

/-- The correction is at most a quarter and vanishes beyond the ends and next to them. -/
theorem columnBend_le (t y : ℝ) : |columnBend E t y| ≤ 1 / 4 ∧
    (t ≤ endRoom E ∨ 1 - endRoom E ≤ t → columnBend E t y = 0) := by
  have h := endRoom_pos E
  have hd := E.depth_le (heightTime E t) (mid n + 3 / 4 * (y - 1 / 2))
  refine ⟨?_, fun ht => ?_⟩
  · rw [columnBend, abs_mul, abs_mul]
    have h₁ : |smoothStep (-endRoom E) 0 t| ≤ 1 :=
      abs_le.2 ⟨by linarith [smoothStep_nonneg (-endRoom E) 0 t], smoothStep_le_one _ _ _⟩
    have h₂ : |1 - smoothStep 1 (1 + endRoom E) t| ≤ 1 := abs_le.2
      ⟨by linarith [smoothStep_le_one 1 (1 + endRoom E) t],
        by linarith [smoothStep_nonneg 1 (1 + endRoom E) t]⟩
    exact (mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ h₁ (abs_nonneg _) h₂)).trans hd.1
  · have hm := E.margin_pos
    have hm' := E.one_sub_pos
    have hs := E.margin_lt
    have hr : endRoom E ≤ E.seamTime := min_le_right _ _
    rcases ht with ht | ht
    · rcases le_or_gt t (-endRoom E) with h' | h'
      · rw [columnBend, smoothStep_of_le (by linarith) h']
        ring
      · rw [columnBend, hd.2 ⟨1, abs_lt.2 ?_⟩, mul_zero]
        simp only [heightTime, Int.cast_one]
        constructor <;> nlinarith
    · rcases le_or_gt (1 + endRoom E) t with h' | h'
      · rw [columnBend, smoothStep_of_ge (a := 1) (by linarith) h']
        ring
      · rw [columnBend, hd.2 ⟨0, abs_lt.2 ?_⟩, mul_zero]
        simp only [heightTime, Int.cast_zero]
        constructor <;> nlinarith

/-- The correction is smooth. -/
theorem contDiff_columnBend : ContDiff ℝ ∞ fun p : ℝ × ℝ => columnBend E p.1 p.2 := by
  have h₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      ((heightTime E p.1, mid n + 3 / 4 * (p.2 - 1 / 2)) : ℝ × ℝ) := by
    unfold heightTime
    exact (contDiff_const.sub (contDiff_const.mul contDiff_fst)).prodMk
      (contDiff_const.add (contDiff_const.mul (contDiff_snd.sub contDiff_const)))
  have h₂ : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      smoothStep (-endRoom E) 0 p.1 * (1 - smoothStep 1 (1 + endRoom E) p.1) :=
    ((contDiff_smoothStep _ _).comp contDiff_fst).mul
      (contDiff_const.sub ((contDiff_smoothStep _ _).comp contDiff_fst))
  have h₃ := (Coordinates.contDiff_columnDepth C.point
    (fun k => windowTime (bookFlips w).length k.1 0) s.slopes C.width C.duration_pos
    C.duration_lt).comp h₁
  unfold columnBend
  exact h₂.mul h₃

/-- **Bending is a shear**: it keeps different points apart. -/
theorem bentPlace_injective (u t : ℝ) : Function.Injective (bentPlace E u t) := fun z z' h => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  rw [h₂] at h₁
  have him : (straightPos n z).im = (straightPos n z').im := by linarith
  rw [him] at h₂
  refine pagePlace_injective (n := n) ?_
  rw [pagePlace_eq, pagePlace_eq, him,
    show (straightPos n z).re = (straightPos n z').re by linarith]

/-- The bent strands of a word stay in the square. -/
theorem bentPlace_strand_mem (W : List (Fin (n - 1) × Bool)) (k : Fin n) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (t r : ℝ) : bentPlace E u t (strand W k r) ∈ openSquare := by
  set z := strand W k r
  have hcen := Model.isCentres_strand W r
  have hz : z ∈ Coordinates.openHexagon n :=
    Coordinates.mem_openHexagon_of_near hcen (k := k) (by simp [z])
  obtain ⟨h₁, -⟩ := Coordinates.abs_slanted_le hz (r := 1 - u)
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have him : |(straightPos n z).im| ≤ 1 / 16 := by
    have e : (straightPos n z).im = Coordinates.straightScale n * z.im := by
      simp [Coordinates.straightPos_eq]
    have hp := Model.one_lt_peak n
    have hz' : |z.im| ≤ 1 / 2 := hcen.abs_im_le k
    rw [e, abs_mul, abs_of_pos (Coordinates.straightScale_pos n)]
    calc Coordinates.straightScale n * |z.im| ≤ 1 / 8 * (1 / 2) := by
          refine mul_le_mul ?_ hz' (abs_nonneg _) (by norm_num)
          rw [Coordinates.straightScale, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
      _ = 1 / 16 := by norm_num
  rw [abs_le] at h₁ him
  have hb : ∀ y, |(1 - u) * columnBend E t y| ≤ 1 / 4 := fun y => by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (abs_le.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩)).trans (columnBend_le E t y).1
  have hb' := abs_le.1 (hb
    (4 / 3 * ((straightPos n z).re + (1 - u) / 20 * (straightPos n z).im - mid n) + 1 / 2))
  exact ⟨⟨by dsimp only [bentPlace]; linarith, by dsimp only [bentPlace]; linarith⟩,
    ⟨by dsimp only [bentPlace]; linarith, by dsimp only [bentPlace]; linarith⟩⟩

/-- A slot stands at the same place however bent, at a height at which the columns do nothing. -/
theorem bentPlace_slot (u : ℝ) {t : ℝ} (ht : t ≤ endRoom E ∨ 1 - endRoom E ≤ t) (k : Fin n) :
    bentPlace E u t (k.val : ℂ) = pagePlace n (k.val : ℂ) := by
  have h0 : (straightPos n (k.val : ℂ)).im = 0 := by simp [Coordinates.straightPos_eq]
  simp only [bentPlace, h0, (columnBend_le E t _).2 ht, pagePlace_eq]
  ring_nf

/-- The depth of the word at a height. -/
def heightDepth (t : ℝ) : ℝ :=
  (bookSchedule w).time (heightTime E t)

/-- Near the ends of the box the depth stands still. -/
theorem heightDepth_ends {t : ℝ} : (t ≤ endRoom E → heightDepth E t = (bookWord w).length) ∧
    (1 - endRoom E ≤ t → heightDepth E t = 0) := by
  have hF : (1 : ℝ) ≤ (bookFlips w).length := by exact_mod_cast Cell.bookFlips_pos w
  have hscale : Stages.timeScale (bookFlips w).length = (bookFlips w).length := max_eq_left hF
  have hr : endRoom E ≤ 1 / (40 * (bookFlips w).length) := min_le_left _ _
  have hr₀ := endRoom_pos E
  have hm := E.margin_pos
  have hm' : E.margin ≤ 1 / (16 * (bookFlips w).length) := by
    have e : 1 / (16 * ((bookFlips w).length : ℝ)) =
        1 / (8 * (bookFlips w).length) / 2 := by ring
    linarith [E.margin_lt, E.seamTime_le]
  rw [le_div_iff₀ (by positivity)] at hr hm'
  have h12 := E.one_sub_pos
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · refine (Stages.staircase_of_ge ?_).trans (bookSchedule w).depth_last
    rw [hscale, heightTime]
    rcases le_or_gt t 0 with h' | h'
    · nlinarith
    · have : (1 - 2 * E.margin) * t ≤ endRoom E := by nlinarith
      nlinarith
  · refine (Stages.staircase_of_le ?_).trans (bookSchedule w).depth_zero
    rw [hscale, heightTime]
    have : 1 - 2 * E.margin - endRoom E ≤ (1 - 2 * E.margin) * t := by nlinarith
    nlinarith

/-- The depth at a height is a profile of the word with its excursions. -/
theorem isDepthProfile_heightDepth : IsDepthProfile (bookWord w).length (heightDepth E) :=
  ⟨(Stages.contDiff_staircase _ _).comp (contDiff_const.sub (contDiff_const.mul contDiff_id)),
    endRoom E, endRoom_pos E, fun _ => heightDepth_ends E⟩

/-- The bent strand of a slot, as a family over the proportion and the height. -/
def bentStrand (k : Fin n) (z : ℝ × ℝ) : ℝ × ℝ :=
  bentPlace E z.1 z.2 (strand (bookWord w) k (heightDepth E z.2))

/-- The bent strands are smooth. -/
theorem contDiff_bentStrand (k : Fin n) : ContDiff ℝ ∞ (bentStrand E k) := by
  have hz : ContDiff ℝ ∞ fun z : ℝ × ℝ =>
      straightPos n (strand (bookWord w) k (heightDepth E z.2)) :=
    contDiff_const.add (contDiff_const.mul
      (((Braid.contDiff_strand _ k).comp (isDepthProfile_heightDepth E).1).comp contDiff_snd))
  have hre := Complex.reCLM.contDiff.comp hz
  have him := Complex.imCLM.contDiff.comp hz
  have hy : ContDiff ℝ ∞ fun z : ℝ × ℝ => 4 / 3 *
      ((straightPos n (strand (bookWord w) k (heightDepth E z.2))).re + (1 - z.1) / 20 *
        (straightPos n (strand (bookWord w) k (heightDepth E z.2))).im - mid n) + 1 / 2 :=
    (contDiff_const.mul ((hre.add
      (((contDiff_const.sub contDiff_fst).div_const _).mul him)).sub contDiff_const)).add
        contDiff_const
  exact ((contDiff_const.sub him).add ((contDiff_const.sub contDiff_fst).mul
    ((contDiff_columnBend E).comp (contDiff_snd.prodMk hy)))).prodMk hy

/-- Next to the ends a bent strand stands at its slot. -/
theorem bentStrand_ends (k : Fin n) (u t : ℝ) :
    (t ≤ endRoom E → bentStrand E k (u, t) =
      pagePlace n ((strandPerm (bookWord w) k).val : ℂ)) ∧
    (1 - endRoom E ≤ t → bentStrand E k (u, t) = pagePlace n (k.val : ℂ)) := by
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · rw [bentStrand, (heightDepth_ends E).1 ht, Braid.strand_length, bentPlace_slot E u (.inl ht)]
  · rw [bentStrand, (heightDepth_ends E).2 ht, Braid.strand_zero, bentPlace_slot E u (.inr ht)]

/-- The lanes of the slots on the screen. -/
def screenLanes : Lanes n where
  pos k t := bentStrand E k (0, t)
  contDiff_pos k := (contDiff_bentStrand E k).comp (contDiff_const.prodMk contDiff_id)
  pos_mem k t := bentPlace_strand_mem E _ k ⟨le_rfl, zero_le_one⟩ t _
  pos_injective _ _ t h := Braid.strand_injective _ _ (bentPlace_injective E 0 t h)
  const_near := ⟨endRoom E, endRoom_pos E, fun k t =>
    ⟨fun ht => ((bentStrand_ends E k 0 t).1 ht).trans
        ((bentStrand_ends E k 0 0).1 (endRoom_pos E).le).symm,
      fun ht => ((bentStrand_ends E k 0 t).2 ht).trans
        ((bentStrand_ends E k 0 1).2 (by linarith [endRoom_pos E])).symm⟩⟩
  fst_zero k := by simp [(bentStrand_ends E k 0 0).1 (endRoom_pos E).le, pagePlace]
  fst_one k := by
    simp [(bentStrand_ends E k 0 1).2 (by linarith [endRoom_pos E]), pagePlace]

/-- Within the box the lanes are the slots of the screen. -/
theorem slot_eq_screenLanes (k : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    E.slot k t = (((screenLanes E).pos k t).1, ((screenLanes E).pos k t).2, t) := by
  have hne := E.one_sub_pos.ne'
  have hh : (1 - E.margin - (1 - E.margin - (1 - 2 * E.margin) * t)) / (1 - 2 * E.margin) = t := by
    rw [div_eq_iff hne]
    ring
  simp only [BookScene.slot, Cell.seamSlot, Coordinates.columnScreen, Coordinates.screen,
    Cell.straightPoint, Cell.toSpace, hh, screenLanes, bentStrand, bentPlace,
    columnBend_of_mem E ht, heightDepth, heightTime, Coordinates.slant, Function.comp_apply,
    Model.centres]
  simp
  constructor <;> ring_nf

variable [Category.{v} Cat] [MonoidalCategory Cat] [RightRigidCategory Cat]

omit [Category.{v} Cat] [MonoidalCategory Cat] [RightRigidCategory Cat] in
/-- The row of signed colours of a family only depends on the signed colours of its members. -/
theorem labelRow_slotRow_congr {ι : Type} (pt : ι → Cat × Bool) : ∀ {m : ℕ} {f g : Fin m → ι},
    (∀ k, pt (f k) = pt (g k)) → labelRow pt (slotRow f) = labelRow pt (slotRow g)
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
    change (FreeMonoidalCategory.of (pt (f 0))).tensor (labelRow pt (slotRow fun k => f k.succ)) =
      (FreeMonoidalCategory.of (pt (g 0))).tensor (labelRow pt (slotRow fun k => g k.succ))
    rw [h 0, labelRow_slotRow_congr pt fun k => h k.succ]

variable [Preadditive Cat] [MonoidalPreadditive Cat] [BraidedCategory Cat] {θ : 𝟭 Cat ≅ 𝟭 Cat}

/-- **The diagram of the slots on the screen** has the braid of the word on the slots as value. -/
theorem exists_slotDiagram (hθ : TensorCat.IsRibbon θ) (E : BookScene C) (a : Fin n → Cat)
    (h : (fun k => (a ((strandPerm w).symm k))ᘁ) = fun k => (a k)ᘁ)
    (ha : ∀ k, a (strandPerm w k) = a k) :
    ∃ D : Diagram (slotBoundary a) (slotBoundary a),
      D.figure = ⨆ k, curveFigureOn (Icc (0 : ℝ) 1) (E.slot k) (fun _ => (1, 0, 0))
        (outward false) (a k) ∧
      D.presentedVal hθ (slotBoundary_isCentred a) (slotBoundary_isCentred a) =
        (slotBoundaryIso a).hom ≫ eqToHom (congrArg slotsObj h).symm ≫
          slotBraid w (fun k => (a k)ᘁ) ≫ (slotBoundaryIso a).inv := by
  let π := strandPerm (bookWord w)
  have hπ : π = strandPerm w := Stages.strandPerm_bookWord w
  let pt : Fin n → Cat × Bool := fun k => (a k, false)
  let L := screenLanes E
  let hψ := isDepthProfile_heightDepth E
  let M := wordLanes (bookWord w) (heightDepth E) hψ
  have ha' : ∀ k, a (π k) = a k := fun k => by rw [hπ]; exact ha k
  have hends : ∀ N : Lanes n, (∀ k, N.pos k 0 = pagePlace n ((π k).val : ℂ)) →
      (∀ k, N.pos k 1 = pagePlace n (k.val : ℂ)) →
      (slotBoundary a).pts = ((labelTracks pt N id).boundary 0).pts ∧
        (slotBoundary a).pts = ((labelTracks pt N id).boundary 1).pts := by
    intro N h₀ h₁
    refine ⟨?_, ?_⟩
    · refine (π.surjective.range_comp fun k : Fin n =>
        (seamPlace n (.inr k), ((1 : ℝ), (0 : ℝ)), a k, false)).symm.trans ?_
      simp only [MovingPoints.boundary, Lanes.tracks, id_eq, pt, Function.comp_def, h₀,
        seamPlace_slot, ha']
    · simp only [slotBoundary, MovingPoints.boundary, Lanes.tracks, id_eq, pt, h₁, seamPlace_slot]
  have hr := endRoom_pos E
  obtain ⟨hL₀, hL₁⟩ := hends L (fun k => (bentStrand_ends E k 0 0).1 hr.le)
    fun k => (bentStrand_ends E k 0 1).2 (by linarith)
  obtain ⟨hM₀, hM₁⟩ := hends M
    (fun k => by simp only [M, wordLanes_pos, hψ.apply_zero, Braid.strand_length]; rfl)
    fun k => by simp only [M, wordLanes_pos, hψ.apply_one, Braid.strand_zero]
  obtain ⟨D, hD⟩ := (labelTracks pt L id).exists_diagram _ _ hL₀ hL₁
  obtain ⟨D', hD'⟩ := (labelTracks pt M id).exists_diagram _ _ hM₀ hM₁
  refine ⟨D, ?_, ?_⟩
  · rw [hD, MovingPoints.figure_eq_iSup_curveFigure]
    refine iSup_congr fun k => ?_
    refine curveFigureOn_congr zero_lt_one
      (((labelTracks pt L id).contDiff_curve k).differentiable (by simp))
      ((Cell.contDiff_seamSlot (bookSchedule w) C.duration_pos C.duration_lt k).differentiable
        (by simp)) (fun t ht => (slot_eq_screenLanes E k ht).symm) (fun _ _ => ?_) _ _
    simp [MovingPoints.normal, Lanes.tracks]
  rw [Lanes.presentedVal_eq_of_homotopy hθ (fun k => a k) (fun _ => false) L M
    (fun k z => bentStrand E k z) (contDiff_bentStrand E)
    (fun k u hu t => bentPlace_strand_mem E _ k hu t _)
    (fun i j u _ t e => Braid.strand_injective _ _ (bentPlace_injective E u t e))
    ⟨endRoom E, hr, fun k u _ t =>
      ⟨fun ht => ((bentStrand_ends E k u t).1 ht).trans ((bentStrand_ends E k 0 0).1 hr.le).symm,
        fun ht => ((bentStrand_ends E k u t).2 ht).trans
          ((bentStrand_ends E k 0 1).2 (by linarith)).symm⟩⟩
    (fun _ _ => rfl)
    (fun k t => by simp [M, wordLanes_pos, bentStrand, bentPlace, pagePlace_eq])
    (slotBoundary_isCentred a) (slotBoundary_isCentred a) hL₀ hL₁ hD hD']
  have hrow : labelRow pt (slotRow fun k => π.symm k) = labelRow pt (slotRow fun k => k) :=
    labelRow_slotRow_congr pt fun k => congrArg (·, false) (by
      have := ha' (π.symm k)
      rwa [Equiv.apply_symm_apply, eq_comm] at this)
  have eX : (slotBoundary a).pointList.map Boundary.ptObj =
      RibbonDiagramB.endObjs (labelRow pt (slotRow fun k => π.symm k)) := by
    rw [hrow]
    exact map_ptObj_slotBoundary a
  rw [presentedVal_eq_labelVal pt hθ M id (hasLabels_wordLanes_zero hψ id)
    (hasLabels_wordLanes_one hψ id) (slotBoundary_isCentred a) (slotBoundary_isCentred a)
    hM₀ hM₁ eX (map_ptObj_slotBoundary a) hD',
    labelVal_wordLanes hθ pt (bookWord w) hψ id Function.injective_id]
  have hcast : slotsObj (fun k : Fin n => (a (π.symm k))ᘁ) =
      slotsObj fun k => (a ((strandPerm w).symm k))ᘁ := by rw [hπ]
  have hbraid : slotBraid (bookWord w) (fun k => (a k)ᘁ) =
      eqToHom hcast ≫ slotBraid w fun k => (a k)ᘁ :=
    slotBraid_excursion_append hθ (allLetters n) w _ hcast
  have key : ∀ {X T U S : Cat} {R R' : FreeMonoidalCategory (Cat × Bool)}
      (ρ : X ≅ RibbonDiagramB.obj R) (ρ' : X ≅ RibbonDiagramB.obj R') (er : R' = R)
      (_ : ρ'.hom = ρ.hom ≫ eqToHom (congrArg RibbonDiagramB.obj er.symm))
      (p : RibbonDiagramB.obj R' = T) (p₁ : T = U) (q : RibbonDiagramB.obj R = S) (p₂ : S = U)
      (g : U ⟶ S) (B : T ⟶ S) (_ : B = eqToHom p₁ ≫ g),
      ρ'.hom ≫ (eqToHom p ≫ B ≫ eqToHom q.symm) ≫ ρ.inv =
        (ρ ≪≫ eqToIso q).hom ≫ eqToHom p₂ ≫ g ≫ (ρ ≪≫ eqToIso q).inv := by
    intro X T U S R R' ρ ρ' er hρ p p₁ q p₂ g B hB
    subst er p q p₁
    subst hB
    simp [hρ]
  have hρ : ∀ {X : Boundary Cat} {R R' : FreeMonoidalCategory (Cat × Bool)} (er : R' = R)
      (h₁ : X.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs R')
      (h₂ : X.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs R),
      (rowComparison X R' h₁).hom =
        (rowComparison X R h₂).hom ≫ eqToHom (congrArg RibbonDiagramB.obj er.symm) := by
    intro X R R' er h₁ h₂
    subst er
    simp
  exact key _ _ hrow (hρ hrow eX (map_ptObj_slotBoundary a))
    (labelObj_slotRow pt _) hcast (labelObj_slotRow pt fun k => k) (congrArg slotsObj h).symm _ _
    hbraid

end FieldTheoryResults.Orbifold

end
