import Canon.CobordismLow.DimensionOne.Proofs.Circles.Local
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.SnakeLists
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapHalves

/-!
# The lists of the upper elbow

With a colour that does not turn, the upper elbow is a framed curve without compact pieces, whose
lists of crossings are the cap, and those of its two ends the two points.

## Main definitions

* `CobordismLow.Slices.forgetOpen`: open coloured curves as open framed ones.
* `CobordismLow.Slices.openArrowVertex`, `openEndsVertex`: the elbow and its ends among them.

## Main results

* `CobordismLow.Slices.crossingFamily_lineElbow`, `crossingFamily_lineEnds`: the lists.
-/

open CategoryTheory Limits Simplicial Opposite Set Canon.Bordism HigherCat
open CobordismLow.DimensionOne (openBord openBordι openBordSub openFieldBord openFieldι
  framesFieldIso fst_framesFieldIso_inv HasNoCompactPiece memberAt IsCrossing
  crossingPos crossingPts mem_crossingPts toListBord crossingFamily)

noncomputable section

namespace CobordismLow.Slices

variable {X : Type} [TopologicalSpace X]

/-- Open coloured curves as open framed curves. -/
def forgetOpen (X : Type) [TopologicalSpace X] :
    openFieldBord (colouredFrameType X) ⟶ openBord :=
  Local.Sub.lift
    (openFieldι (colouredFrameType X) ≫
      Opens.fieldBordMap (E := frameType 1 1) ⟨Prod.fst, continuous_fst⟩ (fun _ _ h ↦ h.1) ≫
        framesFieldIso.inv)
    openBordSub fun {_ _} y ↦ (congrArg HasNoCompactPiece (fst_framesFieldIso_inv _)).mpr y.2

/-- The framing of an open coloured curve. -/
theorem exists_forgetOpen {d : DimensionOne.Index} {L : SimplexCategoryᵒᵖ}
    (y : ((openFieldBord (colouredFrameType X)).obj d).obj L) :
    ∃ φ : Framing y.1.family.total,
      (((forgetOpen X).app d).app L y).1 = ⟨y.1.family, φ⟩ ∧
        ∀ p, φ.vec p = (Opens.value (D := colouredFrameType X) y.1 p).1 := by
  let y' := ((Opens.fieldBordMap (D := colouredFrameType X) (E := frameType 1 1)
    ⟨Prod.fst, continuous_fst⟩ fun _ _ h ↦ h.1).app d).app L y.1
  obtain ⟨σ, hσ⟩ : ∃ σ, (framesFieldIso.hom.app d).app L σ = y' :=
    ⟨_, congrArg (fun t : DimensionOne.fieldBord (frameType 1 1) ⟶
      DimensionOne.fieldBord (frameType 1 1) ↦ (t.app d).app L y') framesFieldIso.inv_hom_id⟩
  have hinv : (framesFieldIso.inv.app d).app L y' = σ :=
    hσ ▸ congrArg (fun t : DimensionOne.contBord ⟶ DimensionOne.contBord ↦ (t.app d).app L σ)
      framesFieldIso.hom_inv_id
  obtain ⟨F, φ⟩ := σ
  obtain rfl : F = y.1.family := congrArg Sigma.fst hσ
  exact ⟨φ, hinv, fun p ↦ StructuredFamily.value_congr hσ p.2 p.2⟩

/-- Open curves of one colour. -/
def plainColour {Y : Type} [TopologicalSpace Y] (y : Y) :
    openBord ⟶ Opens.fieldBord (colouredFrameType Y) :=
  openBordι ≫ framesFieldIso.hom ≫
    Opens.fieldBordMap ⟨fun v ↦ (v, y), continuous_id.prodMk continuous_const⟩
      fun _ _ h ↦ ⟨h, trivial⟩

/-- Reading the colours as one colour forgets them. -/
theorem forgetOpen_plainColour {Y : Type} [TopologicalSpace Y] (y : Y) :
    forgetOpen X ≫ plainColour y =
      openFieldι (colouredFrameType X) ≫ recolour (ContinuousMap.const X y) := by
  have h : forgetOpen X ≫ openBordι = openFieldι (colouredFrameType X) ≫
      Opens.fieldBordMap (E := frameType 1 1) ⟨Prod.fst, continuous_fst⟩ (fun _ _ h ↦ h.1) ≫
        framesFieldIso.inv := by
    unfold forgetOpen
    refine Local.Sub.lift_ι _ openBordSub ?_
    exact fun {_ _} y ↦ (congrArg HasNoCompactPiece (fst_framesFieldIso_inv _)).mpr y.2
  rw [plainColour, reassoc_of% h]
  simp only [Iso.inv_hom_id_assoc]
  rfl

/-! ### The elbow without compact pieces -/

/-- The points of a short edge of the circle. -/
theorem mem_total_shortEdge {j : Fin 2} {p : Point 1 (⦋0⦌ : SimplexCategory).len} :
    p ∈ ((circleCurve (⦋0⦌ : SimplexCategory).len).reindex some (fun _ ↦ shortEdge j)
      (𝟙 ⦋0⦌)).total ↔ timeParam p ∈ ((circleCurve (⦋0⦌ : SimplexCategory).len).reindex some
        (fun _ ↦ shortEdge j) (𝟙 ⦋0⦌)).intervals.box ∧ p ∈ circlePart 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ mem_iUnion.2 ⟨0, h.1, 0, rfl, ?_⟩⟩
  · obtain ⟨β, hb, γ, -, hp⟩ := mem_iUnion.1 h
    simp only [Canon.TopologicalSimplex.map_id, ContinuousMap.id_apply] at hp
    exact ⟨hb, hp⟩
  · simp only [Canon.TopologicalSimplex.map_id, ContinuousMap.id_apply]
    exact h.2

/-- The points of the upper elbow. -/
theorem mem_total_lineElbow {p : Point 1 (⦋0⦌ : SimplexCategory).len} :
    p ∈ lineElbow.family.total ↔
      timeParam p ∈ lineElbow.family.intervals.box ∧ p ∈ circlePart 0 :=
  mem_total_shortEdge

/-- A short edge of the circle has no compact piece. -/
theorem hasNoCompactPiece_shortEdge (j : Fin 2) : HasNoCompactPiece
    ((circleCurve (⦋0⦌ : SimplexCategory).len).reindex some (fun _ ↦ shortEdge j) (𝟙 ⦋0⦌)) := by
  set σ := (circleCurve (⦋0⦌ : SimplexCategory).len).reindex some (fun _ ↦ shortEdge j) (𝟙 ⦋0⦌)
  intro s U hU hc
  set M := memberAt σ s
  have hM : ∀ e, e ∈ M ↔ (5 / 2 * (j : ℝ) - 3 < e.2 0 ∧ e.2 0 < 5 / 2 * (j : ℝ) + 1 / 2) ∧
      ((∀ i, 1 ≤ i → e.1 i = 0) ∧ e.1 0 ^ 2 + e.2 0 ^ 2 = 1) := fun e ↦ by
    refine mem_total_shortEdge.trans (and_congr ?_ Iff.rfl)
    change (∀ i : Fin 1, _ < e.2 i ∧ e.2 i < _) ↔ _
    simp only [Fin.forall_fin_one]
    change (5 / 2 * (((j : ℕ) + 0 : ℕ) : ℝ) - 3 < e.2 0 ∧
      e.2 0 < 5 / 2 * (((j : ℕ) + 1 : ℕ) : ℝ) - 2) ↔ _
    push_cast
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  let P : ℝ → Ambient 1 := fun r ↦
    (Pi.single 0 (circlePoint j r).1.1, fun _ ↦ (circlePoint j r).1.2)
  let R : Ambient 1 → ℝ := fun e ↦ e.1 0 / (1 - poleSign j * e.2 0)
  have hP : Continuous P := ((continuous_single (A := fun _ : ℕ ↦ ℝ) 0).comp
    (continuous_fst.comp (continuous_subtype_val.comp (circlePoint j).continuous))).prodMk
      (continuous_pi fun _ ↦
        continuous_snd.comp (continuous_subtype_val.comp (circlePoint j).continuous))
  have hpole : ∀ e ∈ M, 1 - poleSign j * e.2 0 ≠ 0 := fun e he ↦ by
    obtain ⟨⟨h₁, h₂⟩, -⟩ := (hM e).1 he
    fin_cases j <;> norm_num [poleSign] at h₁ h₂ ⊢ <;> linarith
  have hPR : ∀ e ∈ M, P (R e) = e := fun e he ↦ by
    obtain ⟨-, hz, h1⟩ := (hM e).1 he
    simp only [P, R, circlePoint_div h1 (hpole e he)]
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ by rw [Subsingleton.elim i 0])
    rcases i with _ | i
    · simp
    · simp [hz (i + 1) (by omega)]
  have hR : ContinuousOn R M :=
    ((by fun_prop : Continuous fun e : Ambient 1 ↦ e.1 0).continuousOn).div (by fun_prop) hpole
  have hRP : ∀ r, R (P r) = r := fun r ↦ by
    have : r ^ 2 + 1 ≠ 0 := by positivity
    fin_cases j <;> simp [R, P, circlePoint, poleSign] <;> field_simp <;> ring
  have hS : IsCompact (R '' (U ∩ M)) := hc.image_of_continuousOn (hR.mono inter_subset_right)
  have e : R '' (U ∩ M) = P ⁻¹' (U ∩
      {e | 5 / 2 * (j : ℝ) - 3 < e.2 0 ∧ e.2 0 < 5 / 2 * (j : ℝ) + 1 / 2}) := by
    ext r
    refine ⟨?_, fun ⟨hu, ht⟩ ↦ ⟨P r, ⟨hu, (hM _).2 ⟨ht, ?_, ?_⟩⟩, hRP r⟩⟩
    · rintro ⟨e, ⟨hu, he⟩, rfl⟩
      rw [mem_preimage, hPR e he]
      exact ⟨hu, ((hM e).1 he).1⟩
    · exact fun i hi ↦ Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) (by omega) _
    · simpa [P] using (circlePoint j r).2
  have ho : IsOpen (R '' (U ∩ M)) := by
    rw [e]
    have ht : Continuous fun e : Ambient 1 ↦ e.2 0 := by fun_prop
    exact (hU.inter ((isOpen_lt continuous_const ht).inter
      (isOpen_lt ht continuous_const))).preimage hP
  rcases isClopen_iff.1 ⟨hS.isClosed, ho⟩ with h | h
  · exact image_eq_empty.1 h
  · exact absurd (h ▸ hS) (noncompact_univ ℝ)

/-- The upper elbow has no compact piece. -/
theorem hasNoCompactPiece_lineElbow : HasNoCompactPiece lineElbow.family :=
  hasNoCompactPiece_shortEdge 1

/-- The two ends of the upper elbow are the points of its source. -/
theorem mem_total_lineEnds {p : Point 1 (⦋0⦌ : SimplexCategory).len} :
    p ∈ lineEnds.family.total ↔ p ∈ lineMiddle.family.total := by
  refine ⟨Opens.mem_total_of_mem_relabelFamily isLocallyConstant_lineSide, fun h ↦ ?_⟩
  obtain ⟨β, hβ⟩ := mem_iUnion.1 h
  exact mem_iUnion.2 ⟨_, β, hβ, rfl⟩

/-- The two ends have no compact piece. -/
theorem hasNoCompactPiece_lineEnds : HasNoCompactPiece lineEnds.family := fun s U hU hc ↦ by
  have e : memberAt lineEnds.family s = memberAt lineMiddle.family s :=
    Set.ext fun _ ↦ mem_total_lineEnds
  rw [e] at hc ⊢
  exact hasNoCompactPiece_lineElbow.reindex _ _ _ s U hU hc

/-- The upper elbow among the open curves. -/
abbrev openArrowVertex :
    ((openFieldBord (colouredFrameType ℝ)).obj (DimensionOne.Index.mk 1 1)) _⦋0⦌ :=
  ⟨lineArrowVertex, hasNoCompactPiece_lineElbow⟩

/-- The two ends among the open curves. -/
abbrev openEndsVertex :
    ((openFieldBord (colouredFrameType ℝ)).obj (DimensionOne.Index.mk 2 0)) _⦋0⦌ :=
  ⟨lineEndsVertex, hasNoCompactPiece_lineEnds⟩

/-! ### The lists of the elbow -/

/-- The name of a crossing of the circle with the axis, on the positive or negative side. -/
def sideName (b : Bool) : DimensionOne.Lists.Name := Pi.single 0 (cond b 1 (-1))

/-- The two sides have different names. -/
theorem sideName_injective : Function.Injective sideName := fun b b' h ↦ by
  have h₀ := congrFun h 0
  cases b <;> cases b' <;> first | rfl | (simp [sideName] at h₀; norm_num at h₀)

section Crossings

variable {m : ℕ} {k : Fin 1 → ℕ} {σ : BordismFamily 1 m k (⦋0⦌ : SimplexCategory).len}
  {φ : Framing σ.total} {s : Canon.TopologicalSimplex (⦋0⦌ : SimplexCategory).len}

/-- Where a piece of the circle is cut at time zero, its crossings are the two points of the
axis, upwards on the positive side. -/
theorem isCrossing_circle_iff (hφ : ∀ p : σ.total, φ.vec p 0 = circleTangent p.1)
    {p : DimensionOne.Lists.Pt (k 0)} (hmid : (σ.intervals 0).midTime p.1.1 s = 0)
    (htot : crossingPos σ s p ∈ σ.total ↔ crossingPos σ s p ∈ circlePart 0) :
    IsCrossing σ φ s p ↔ p.2 = sideName p.1.2 := by
  have hpos : ∀ h, DimensionOne.isPositive φ ⟨crossingPos σ s p, h⟩ = decide (0 < p.2 0) :=
    fun h ↦ by simp only [DimensionOne.isPositive, hφ]; rfl
  have hcirc : crossingPos σ s p ∈ circlePart 0 ↔
      (∀ j, 1 ≤ j → p.2 j = 0) ∧ p.2 0 ^ 2 = 1 := by
    change (∀ j, 1 ≤ j → p.2 j = 0) ∧ p.2 0 ^ 2 + (σ.intervals 0).midTime p.1.1 s ^ 2 = 1 ↔ _
    rw [hmid]
    simp
  constructor
  · rintro ⟨h, hs⟩
    obtain ⟨hz, h1⟩ := hcirc.1 (htot.1 h)
    rw [hpos h] at hs
    rw [hs]
    refine funext fun j ↦ ?_
    rcases j with _ | j
    · rcases sq_eq_one_iff.1 h1 with e | e <;> norm_num [sideName, e]
    · rw [hz (j + 1) (by omega), sideName, Pi.single_eq_of_ne (by omega)]
  · intro h
    refine ⟨htot.2 (hcirc.2 ⟨fun j hj ↦ ?_, ?_⟩), ?_⟩
    · rw [h, sideName, Pi.single_eq_of_ne (by omega)]
    · cases hb : p.1.2 <;> simp [h, sideName, hb]
    · rw [hpos]
      cases hb : p.1.2 <;> simp [h, sideName, hb]

/-- A family has the lists of a family with one list for each label, when these are classes of
their labels and hold all crossings. -/
theorem crossingFamily_eq_ofVec (hσ : HasNoCompactPiece σ) {v : Fin m → List _} {hv hs}
    (hclass : ∀ β, DimensionOne.Lists.IsClass (crossingPts σ φ s)
      (DimensionOne.Before σ φ s) (v β) ∧ ∀ p ∈ v β, DimensionOne.crossingLab σ s p = some β)
    (hall : ∀ p, IsCrossing σ φ s p → ∃ β, p ∈ v β) :
    crossingFamily hσ φ s = DimensionOne.Lists.Family.ofVec v hv hs := by
  refine DimensionOne.Lists.Family.ext (funext fun β ↦ Finset.ext fun l ↦ ?_)
  rw [DimensionOne.mem_lists_crossingFamily]
  simp only [DimensionOne.Lists.Family.ofVec_lists, Finset.mem_singleton]
  refine ⟨fun ⟨hl, hβ⟩ ↦ ?_, fun h ↦ h ▸ hclass β⟩
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil l hl.1
  obtain ⟨β', hp'⟩ := hall p ((mem_crossingPts σ φ s).1 (hl.2.1 p hp))
  obtain rfl : β' = β := Option.some_injective _ (((hclass β').2 p hp').symm.trans (hβ p hp))
  exact (hσ.isPrecedence (φ := φ) (s := s)).isClass_unique hl (hclass β').1 hp hp'

open DimensionOne.Lists in
/-- A family with one label whose only crossings are an upward and a downward one on a line, with
a slab after the upward one, has one list, from the upward crossing to the downward one. -/
theorem crossingFamily_eq_pair {k : Fin 1 → ℕ}
    {σ : BordismFamily 1 1 k (⦋0⦌ : SimplexCategory).len} (hσ : HasNoCompactPiece σ)
    {φ : Framing σ.total} {i : Fin (k 0 + 1)} {a b : Name}
    (key : ∀ p, IsCrossing σ φ s p ↔ p = upAt i a ∨ p = downAt i b)
    (hi : ¬ IsEnd (k 0) ((i : ℕ) + 1)) {hv hs} :
    crossingFamily hσ φ s = Family.ofVec ![[upAt i a, downAt i b]] hv hs := by
  have h := hσ.isPrecedence (φ := φ) (s := s)
  have hu := (key _).2 (Or.inl rfl)
  have hb : DimensionOne.Before σ φ s (upAt i a) (downAt i b) := by
    obtain ⟨q, hq⟩ := (h.exists_after_iff _ ((mem_crossingPts ..).2 hu)).2
      (by simpa [Mark.out] using hi)
    rcases (key q).1 ((mem_crossingPts ..).1 (h.mem hq).2) with rfl | rfl
    · exact absurd hq (h.irrefl _)
    · exact hq
  refine crossingFamily_eq_ofVec _ (fun β ↦ ?_) fun p hp ↦ ⟨0, by simpa using (key p).1 hp⟩
  obtain rfl : β = 0 := Subsingleton.elim _ _
  refine ⟨⟨by simp, fun p hp ↦ ?_, by simpa using hb, fun p _ q hq ↦ ?_⟩, fun p hp ↦ ?_⟩
  · exact (mem_crossingPts ..).2 ((key p).2 (by simpa using hp))
  · have hq' := (mem_crossingPts ..).1 (hq.elim (fun e ↦ (h.mem e).2) fun e ↦ (h.mem e).1)
    simpa using (key q).1 hq'
  · obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.1
      (h.isSome_label p ((mem_crossingPts ..).2 ((key p).2 (by simpa using hp))))
    rw [hβ]
    exact congrArg some (Subsingleton.elim _ _)

open DimensionOne.Lists in
/-- A family with one crossing for each label has those as its lists. -/
theorem crossingFamily_eq_points (hσ : HasNoCompactPiece σ) (pt : Fin m → Pt (k 0))
    (key : ∀ p, IsCrossing σ φ s p ↔ ∃ β, p = pt β)
    (hlab : ∀ β, DimensionOne.crossingLab σ s (pt β) = some β) {v : Fin m → List (Pt (k 0))}
    (hpt : ∀ β, v β = [pt β]) {hv hs} : crossingFamily hσ φ s = Family.ofVec v hv hs := by
  have h := hσ.isPrecedence (φ := φ) (s := s)
  refine crossingFamily_eq_ofVec _ (fun β ↦ ?_) fun p hp ↦ ?_
  · rw [hpt]
    refine ⟨⟨by simp, fun p hp ↦ ?_, List.pairwise_singleton _ _, fun p hp q hq ↦ ?_⟩,
      fun p hp ↦ List.mem_singleton.1 hp ▸ hlab β⟩
    · exact (mem_crossingPts ..).2 ((key p).2 ⟨β, List.mem_singleton.1 hp⟩)
    · obtain rfl := List.mem_singleton.1 hp
      obtain ⟨β', rfl⟩ := (key q).1 ((mem_crossingPts ..).1
        (hq.elim (fun e ↦ (h.mem e).2) fun e ↦ (h.mem e).1))
      have hl := hq.elim h.label_eq fun e ↦ (h.label_eq e).symm
      rw [hlab, hlab] at hl
      rw [Option.some_injective _ hl]
      exact List.mem_singleton_self _
  · obtain ⟨β, rfl⟩ := (key p).1 hp
    exact ⟨β, by simp [hpt]⟩

end Crossings

/-- The middle of a level of the upper elbow. -/
theorem mid_lineElbow (j : Fin 2) (s : Canon.TopologicalSimplex (⦋0⦌ : SimplexCategory).len) :
    (lineElbow.family.intervals 0).midTime j s = 5 / 2 * (j : ℝ) := by
  show (5 / 2 * ((1 + (j : ℕ) : ℕ) : ℝ) - 3 + (5 / 2 * ((1 + (j : ℕ) : ℕ) : ℝ) - 2)) / 2 = _
  push_cast
  ring

/-- The middle of the level of the two ends. -/
theorem mid_lineEnds (j : Fin 1) (s : Canon.TopologicalSimplex (⦋0⦌ : SimplexCategory).len) :
    (lineEnds.family.intervals 0).midTime j s = 0 := by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  show (5 / 2 * ((1 + 0 : ℕ) : ℝ) - 3 + (5 / 2 * ((1 + 0 : ℕ) : ℝ) - 2)) / 2 = 0
  norm_num

open DimensionOne.Lists in
/-- **The lists of the upper elbow are the cap.** -/
theorem crossingFamily_lineElbow (φ : Framing lineElbow.family.total)
    (hφ : ∀ p, φ.vec p 0 = circleTangent p.1) (s) :
    crossingFamily hasNoCompactPiece_lineElbow φ s =
      capFamily (sideName_injective.ne (by decide : true ≠ false)) := by
  have key : ∀ p : Pt 1, IsCrossing lineElbow.family φ s p ↔
      p = upAt 0 (sideName true) ∨ p = downAt 0 (sideName false) := by
    rintro ⟨⟨j, b⟩, x⟩
    fin_cases j
    · refine (isCrossing_circle_iff (σ := lineElbow.family) hφ (p := ((0, b), x))
        ((mid_lineElbow 0 s).trans (by simp))
        (mem_total_lineElbow.trans
          (and_iff_right (DimensionOne.mid_mem_box lineElbow.family 0 s)))).trans ?_
      cases b <;> simp
    · refine iff_of_false (fun h ↦ ?_) (by simp)
      obtain ⟨-, -, h1⟩ := mem_total_lineElbow.1 h.1
      change x 0 ^ 2 + (lineElbow.family.intervals 0).midTime 1 s ^ 2 = 1 at h1
      rw [mid_lineElbow] at h1
      norm_num at h1
      nlinarith
  exact crossingFamily_eq_pair _ key (by simp [IsEnd])

open DimensionOne.Lists in
/-- **The lists of the two ends are the two points.** -/
theorem crossingFamily_lineEnds (φ : Framing lineEnds.family.total)
    (hφ : ∀ p, φ.vec p 0 = circleTangent p.1) (s) :
    crossingFamily hasNoCompactPiece_lineEnds φ s =
      capPoints (sideName_injective.ne (by decide : true ≠ false)) := by
  have htot : ∀ p : Pt 0, crossingPos lineEnds.family s p ∈ lineEnds.family.total ↔
      crossingPos lineEnds.family s p ∈ circlePart 0 := fun p ↦ by
    rw [mem_total_lineEnds]
    refine ⟨fun hp ↦ ?_, fun hp ↦ mem_iUnion.2
      ⟨0, DimensionOne.mid_mem_box lineEnds.family p.1.1 s, 0, rfl, ?_⟩⟩
    · obtain ⟨β, -, γ, -, hp⟩ := mem_iUnion.1 hp
      obtain ⟨-, δ, -, hp⟩ := hp
      simp only [Canon.TopologicalSimplex.map_id, ContinuousMap.id_apply] at hp
      exact hp
    · simp only [Canon.TopologicalSimplex.map_id, ContinuousMap.id_apply]
      refine ⟨fun i ↦ ?_, 0, rfl, by
        simp only [Canon.TopologicalSimplex.map_id, ContinuousMap.id_apply]
        exact hp⟩
      obtain rfl : i = 0 := Subsingleton.elim _ _
      show 5 / 2 * ((1 + 0 : ℕ) : ℝ) - 3 < (lineEnds.family.intervals 0).midTime p.1.1 s ∧
        (lineEnds.family.intervals 0).midTime p.1.1 s < 5 / 2 * ((1 + 1 : ℕ) : ℝ) - 2
      rw [mid_lineEnds]
      norm_num
  have key : ∀ p : Pt 0, IsCrossing lineEnds.family φ s p ↔
      p = upAt 0 (sideName true) ∨ p = downAt 0 (sideName false) := by
    rintro ⟨⟨j, b⟩, x⟩
    obtain rfl : j = 0 := Fin.eq_zero j
    refine (isCrossing_circle_iff hφ (mid_lineEnds _ _) (htot _)).trans ?_
    cases b <;> simp
  have hlab : ∀ b, DimensionOne.crossingLab lineEnds.family s
      ((((0 : Fin 1), b), sideName b) : Pt 0) = some (cond b (0 : Fin 2) 1) := fun b ↦ by
    have hc : IsCrossing lineEnds.family φ s ((((0 : Fin 1), b), sideName b) : Pt 0) :=
      (key _).2 (by cases b <;> simp)
    refine hc.crossingLab_eq.trans (congrArg some (DimensionOne.crossingLabel_eq _ ?_))
    obtain ⟨β, hβ⟩ := mem_iUnion.1 (mem_total_lineEnds.1 hc.1)
    refine ⟨β, hβ, congrArg some (congrArg (cond · (0 : Fin 2) 1) ?_)⟩
    cases b <;> simp [lineSide, crossingPos, sideName]
  refine crossingFamily_eq_points _ (fun β ↦ ![upAt 0 (sideName true), downAt 0 (sideName false)] β)
    (fun p ↦ (key p).trans ⟨fun h ↦ h.elim (fun h ↦ ⟨0, h⟩) fun h ↦ ⟨1, h⟩, ?_⟩)
    (Fin.forall_fin_two.2 ⟨hlab true, hlab false⟩) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  rintro ⟨β, rfl⟩
  fin_cases β <;> simp

/-- The value at an open curve of the map to lists. -/
theorem toListBord_forgetOpen {d : DimensionOne.Index}
    (y : ((openFieldBord (colouredFrameType X)).obj d) _⦋0⦌)
    {G : DimensionOne.Lists.Family (Bridge.toCanonGamma.obj d.1).card (d.2.unop 0).len}
    (h : ∀ φ : Framing y.1.family.total,
      (∀ p, φ.vec p = (Opens.value (D := colouredFrameType X) y.1 p).1) →
        ∀ s, crossingFamily y.2 φ s = G) :
    ((forgetOpen X ≫ toListBord).app d).app (op ⦋0⦌) y = ComposableArrows.mk₀ G := by
  obtain ⟨φ, e, hφ⟩ := exists_forgetOpen y
  have e' : ((forgetOpen X).app _).app (op ⦋0⦌) y =
      (⟨⟨y.1.family, φ⟩, y.2⟩ : (openBord.obj d) _⦋0⦌) := Subtype.ext e
  show (toListBord.app _).app _ (((forgetOpen X).app _).app (op ⦋0⦌) y) = _
  rw [e']
  exact ComposableArrows.ext₀ (h φ hφ _)

end CobordismLow.Slices
