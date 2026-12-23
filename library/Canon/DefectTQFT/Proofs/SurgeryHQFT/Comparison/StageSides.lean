/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.BookDegrees
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.BookTransfer

/-!
# The sides of the triangles of the stages of an open book

A side of a triangle of a stage is on the binding exactly when its ends are those of a side of the
rim or of a slit, and then it is that side of the rim or that half of the slit.  Two triangles
with a common side that is no slit have its middle in common.  So the colours allowed at a
triangle are read off the table of the stage, and in a closed product of steps that does not
vanish a common side has one label.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.SidesShared`: colours with one label at every common side.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.label_eq_of_sideMiddle_eq`: the consistency.
* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.sideColours_rim`, `sideColours_slit`,
  `sideColours_inner`: the labels allowed at the three kinds of sides.
* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.sidesShared_of_flips`: colourings in a nonzero
  product have one label at every common side.
-/

open Set Function
open scoped Manifold ContDiff

universe w' v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

open TetraSystem Stages
open Model (Vertex)

variable {n N : ℕ}

/-- The ends of the side opposite the corner `m` of an ordered triangle. -/
def sidePair {V : Type*} (t : Ordered V) (m : Fin 3) : Sym2 V :=
  s(t.1 (m.succAbove 0), t.1 (m.succAbove 1))

/-- Colours of the triangles give a common side that is no slit one label. -/
def SidesShared {ι I I₀ : Type*} (T : ι → Ordered (Vertex n)) (σ : ι → (Fin 3 → I) × I₀) : Prop :=
  ∀ i i' m m', sidePair (T i) m = sidePair (T i') m' →
    (∀ l, sidePair (T i) m ≠ s(Vertex.leftEnd l, Vertex.rightEnd l)) → (σ i).1 m = (σ i').1 m'

/-- Renaming the slits keeps common sides. -/
theorem SidesShared.rename {ι I I₀ : Type*} {T : ι → Ordered (Vertex n)}
    {σ : ι → (Fin 3 → I) × I₀} (h : SidesShared T σ) (π : Equiv.Perm (Fin n)) {κ : Type*}
    (e : κ → ι) {T' : κ → Ordered (Vertex n)}
    (hT : ∀ x, T' x = renameTri (Model.rename π) (T (e x))) : SidesShared T' (σ ∘ e) := by
  have hp : ∀ x m, sidePair (T' x) m = (sidePair (T (e x)) m).map (Model.rename π) := fun x m => by
    simp [hT, sidePair, renameTri]
  intro i i' m m' he hne
  rw [hp, hp] at he
  refine h _ _ _ _ (Sym2.map.injective (Model.rename_injective π) he) fun l hl => hne (π l) ?_
  rw [hp, hl]
  simp [Model.rename]

namespace Layering

variable {Y M : Type} [TopologicalSpace Y] [TopologicalSpace M] {U : Set Y} {μ : Y → Y}
  {L : Layering Y U μ} {f : C(Y × Icc (0 : ℝ) 1, M)} (hf : IsBookMap U μ f) [T2Space M]
  {I I₀ : Type*}

/-- **In a colouring of the stages that agrees at every flip sides with one middle have one
label.** -/
theorem label_eq_of_sideMiddle_eq (hgl : (L.system hf).IsGlued)
    {S : Fin (L.flips + 1) → Fin L.size → (Fin 3 → I) × I₀} (hS : L.IsStageColouring S)
    (hag : ∀ l, SidesAgree (L.flipColours l (S l.castSucc) (S l.succ))) {k : Fin (L.flips + 1)}
    {i i' : Fin L.size} {m m' : Fin 3}
    (h : L.sideMiddle hf k i m = L.sideMiddle hf k i' m') : (S k i).1 m = (S k i').1 m' := by
  have hk : (k : ℕ) ≤ L.flips := Nat.le_of_lt_succ k.isLt
  have hφ : ∀ a b, (L.system hf).mate a = some b → L.ofStages S a = L.ofStages S b :=
    fun a b e => Option.some.inj e ▸ (hS.ofStages_partner a).symm
  have hag' : ∀ t, SidesAgree fun j => L.ofStages S (t, j) := fun t => by
    rw [funext (L.ofStages_flip S t)]
    exact hag t
  obtain ⟨a, ha, -⟩ := L.exists_lower k i
  obtain ⟨a', ha', -⟩ := L.exists_lower k i'
  rw [← hS.ofStages_atFace ha, ← hS.ofStages_atFace ha']
  rw [← L.sideCentre_atFace hf hk ha, ← L.sideCentre_atFace hf hk ha'] at h
  refine (hag' a.1 a.2 m).trans (Eq.trans ?_ (hag' a'.1 a'.2 m').symm)
  exact (L.system hf).pairLabel_eq_of_edgeCentre_eq hφ hag' hgl
    (Fin.strictMono_succAbove a.2 (Fin.strictMono_succAbove m Fin.zero_lt_one))
    (Fin.strictMono_succAbove a'.2 (Fin.strictMono_succAbove m' Fin.zero_lt_one)) h

end Layering

/-- The weights of the middle of a side of a triangle of a table. -/
theorem weight_sideMiddle {tri : Fin N → Fin 3 → Vertex n} {i : Fin N} (hi : Injective (tri i))
    {a b : Fin 3} (hab : a ≠ b) (u : Vertex n) :
    Model.weight tri i (edgeMiddle a b) u = if u = tri i a ∨ u = tri i b then 1 / 2 else 0 := by
  obtain ⟨wa, wb⟩ := Model.weight_edgeMiddle hi hab
  by_cases h : u = tri i a ∨ u = tri i b
  · rw [if_pos h]
    rcases h with rfl | rfl
    exacts [wa, wb]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun l _ => ?_
    split_ifs with hl
    · rw [edgeMiddle_apply hab, if_neg]
      rintro (rfl | rfl)
      exacts [h (Or.inl hl.symm), h (Or.inr hl.symm)]
    · rfl

section Table

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) {k : ℕ} (hk : k ≤ (bookFlips w).length)
  (i : Fin (4 * (n + 1))) (m : Fin 3)

/-- The table of the stage `k` of the book. -/
def bookTable (k : ℕ) : Fin (4 * (n + 1)) → Ordered (Vertex n) :=
  after (rowTable n) ((bookFlips w).take k)

include hk in
/-- The middle of a side of a stage, where the stage puts it. -/
theorem exists_stage_middle : ∃ (h : Model.Triangulates
      (Model.centres (bookWord w) ((bookSchedule w).depth k))
      fun l => anticlockwise (bookTable w k l)) (a b : Fin 3), a ≠ b ∧
    anticlockwise (bookTable w k i) a = (bookTable w k i).1 (m.succAbove 0) ∧
    anticlockwise (bookTable w k i) b = (bookTable w k i).1 (m.succAbove 1) ∧
    (bookSchedule w).motion k (1, (bookSchedule w).tri k i
      (edgeMiddle (m.succAbove 0) (m.succAbove 1))) = Model.stage h i (edgeMiddle a b) := by
  refine ⟨(bookSchedule w).isStage_start hk, turnover (bookTable w k i).2 (m.succAbove 0),
    turnover (bookTable w k i).2 (m.succAbove 1),
    (turnover _).injective.ne (Fin.succAbove_right_injective.ne (by decide)),
    anticlockwise_turnover _ _, anticlockwise_turnover _ _, ?_⟩
  exact ((bookSchedule w).motion_tri hk i _).trans (congrArg _ (map_edgeMiddle _ _ _))

include hk in
/-- A side of the rim. -/
theorem tri_middle_rim {j : Fin 6}
    (h : sidePair (bookTable w k i) m = s((Model.rimPair n j).1, (Model.rimPair n j).2)) :
    (bookSchedule w).tri k i (edgeMiddle (m.succAbove 0) (m.succAbove 1)) =
      boundMiddle w (.inl j) := by
  obtain ⟨hst, a, b, hab, ea, eb, e⟩ := exists_stage_middle w hk i m
  have hw : ∀ u, u = (Model.rimPair n j).1 ∨ u = (Model.rimPair n j).2 →
      Model.weight (fun l => anticlockwise (bookTable w k l)) i (edgeMiddle a b) u = 1 / 2 :=
    fun u hu => by
      rw [weight_sideMiddle (hst.tri_injective i) hab, if_pos]
      rw [ea, eb, ← Sym2.mem_iff, show s((bookTable w k i).1 (m.succAbove 0),
        (bookTable w k i).1 (m.succAbove 1)) = _ from h, Sym2.mem_iff]
      exact hu
  have hs := (Model.stage_of_rim hst (hw _ (Or.inl rfl)) (hw _ (Or.inr rfl))).1
  have hb : Model.stage hst i (edgeMiddle a b) = boundMiddle w (.inl j) :=
    Subtype.ext (hs.trans (coe_boundMiddle w (.inl j)).symm)
  refine (((bookSchedule w).isFixedIsotopy_motion k).fixed 1 _ ?_).symm.trans (e.trans hb)
  rw [← ((bookSchedule w).isFixedIsotopy_motion k).mem_innerPage_iff 1, e, hb]
  exact boundMiddle_notMem w _

include hk in
/-- A half of a slit. -/
theorem tri_middle_slit {l : Fin n}
    (h : sidePair (bookTable w k i) m = s(Vertex.leftEnd l, Vertex.rightEnd l)) :
    (bookSchedule w).tri k i (edgeMiddle (m.succAbove 0) (m.succAbove 1)) =
      boundMiddle w (.inr (l, Model.side (fun i => anticlockwise (bookTable w k i)) i l)) := by
  obtain ⟨hst, a, b, hab, ea, eb, e⟩ := exists_stage_middle w hk i m
  have hw : ∀ u, u = Vertex.leftEnd l ∨ u = Vertex.rightEnd l →
      Model.weight (fun l => anticlockwise (bookTable w k l)) i (edgeMiddle a b) u = 1 / 2 :=
    fun u hu => by
      rw [weight_sideMiddle (hst.tri_injective i) hab, if_pos]
      rw [ea, eb, ← Sym2.mem_iff, show s((bookTable w k i).1 (m.succAbove 0),
        (bookTable w k i).1 (m.succAbove 1)) = _ from h, Sym2.mem_iff]
      exact hu
  have hs := Model.stage_of_slit hst (hw _ (Or.inl rfl)) (hw _ (Or.inr rfl))
  have hb : Model.stage hst i (edgeMiddle a b) =
      boundMiddle w (.inr (l, Model.side (fun i => anticlockwise (bookTable w k i)) i l)) :=
    Subtype.ext (hs.trans (coe_boundMiddle w (.inr (l, _))).symm)
  refine (((bookSchedule w).isFixedIsotopy_motion k).fixed 1 _ ?_).symm.trans (e.trans hb)
  rw [← ((bookSchedule w).isFixedIsotopy_motion k).mem_innerPage_iff 1, e, hb]
  exact boundMiddle_notMem w _

include hk in
/-- Every other side is inside the page. -/
theorem tri_middle_mem
    (hrim : ∀ j, sidePair (bookTable w k i) m ≠ s((Model.rimPair n j).1, (Model.rimPair n j).2))
    (hslit : ∀ l, sidePair (bookTable w k i) m ≠ s(Vertex.leftEnd l, Vertex.rightEnd l)) :
    (bookSchedule w).tri k i (edgeMiddle (m.succAbove 0) (m.succAbove 1)) ∈ innerPage n := by
  obtain ⟨hst, a, b, hab, ea, eb, e⟩ := exists_stage_middle w hk i m
  rw [← ((bookSchedule w).isFixedIsotopy_motion k).mem_innerPage_iff 1, e]
  by_contra hn
  have key : ∀ u v, u ≠ v → Model.OnEdge (fun l => anticlockwise (bookTable w k l)) i
      (edgeMiddle a b) u v → sidePair (bookTable w k i) m = s(u, v) := by
    intro u v huv he
    have hne : ∀ c, c = a ∨ c = b → edgeMiddle a b c ≠ 0 := fun c hc => by
      rw [edgeMiddle_apply hab, if_pos hc]
      norm_num
    have ha := he.corner_eq huv (hne a (Or.inl rfl))
    have hb := he.corner_eq huv (hne b (Or.inr rfl))
    have hab' := (hst.tri_injective i).ne hab
    show s((bookTable w k i).1 (m.succAbove 0), (bookTable w k i).1 (m.succAbove 1)) = _
    rw [← ea, ← eb]
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact absurd (ha.trans hb.symm) hab'
    · rw [ha, hb]
    · rw [ha, hb, Sym2.eq_swap]
    · exact absurd (ha.trans hb.symm) hab'
  rcases (Model.isBound_iff_notMem hst i _).2 hn with ⟨p, hp, hq⟩ | ⟨l, hq⟩
  · obtain ⟨j, rfl⟩ := Model.exists_rimPair hp
    exact hrim j (key _ _ (Model.ne_of_mem_rimEdges hp) hq)
  · exact hslit l (key _ _ (by simp) hq)

include hk in
/-- A common side that is no slit has one middle. -/
theorem tri_middle_congr {i' : Fin (4 * (n + 1))} {m' : Fin 3}
    (h : sidePair (bookTable w k i) m = sidePair (bookTable w k i') m')
    (hslit : ∀ l, sidePair (bookTable w k i) m ≠ s(Vertex.leftEnd l, Vertex.rightEnd l)) :
    (bookSchedule w).tri k i (edgeMiddle (m.succAbove 0) (m.succAbove 1)) =
      (bookSchedule w).tri k i' (edgeMiddle (m'.succAbove 0) (m'.succAbove 1)) := by
  obtain ⟨hst, a, b, hab, ea, eb, e⟩ := exists_stage_middle w hk i m
  obtain ⟨hst', a', b', hab', ea', eb', e'⟩ := exists_stage_middle w hk i' m'
  refine (((bookSchedule w).isFixedIsotopy_motion k).bijective 1).1 ?_
  show (bookSchedule w).motion k (1, _) = (bookSchedule w).motion k (1, _)
  rw [e, e', Model.stage_eq_iff]
  refine ⟨funext fun u => ?_, fun l hl => ?_⟩
  · rw [weight_sideMiddle (hst.tri_injective i) hab, weight_sideMiddle (hst.tri_injective i') hab']
    simp only [ea, eb, ea', eb', ← Sym2.mem_iff]
    exact if_congr (iff_of_eq (congrArg (fun p => u ∈ p) h)) rfl rfl
  · obtain ⟨-, hl₀, hr₀⟩ := hl
    rw [weight_sideMiddle (hst.tri_injective i) hab, ea, eb] at hl₀ hr₀
    have hl₁ := Sym2.mem_iff.2 (not_not.1 fun hh => hl₀ (if_neg hh))
    have hr₁ := Sym2.mem_iff.2 (not_not.1 fun hh => hr₀ (if_neg hh))
    exact absurd ((Sym2.mem_and_mem_iff (by simp)).1 ⟨hl₁, hr₁⟩) (hslit l)

end Table

namespace Presentation

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {M : Type} [TopologicalSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]
  {n : ℕ} {w : List (Fin (n - 1) × Bool)} {t₀ : Fin n → G}
  {d₀ : ReshetikhinTuraev.Component w → G} {o : Manifold.Orientation J M} {g : C(M, X)}
  (P : Presentation φ w t₀ d₀ o g) [T2Space M] {C : Fin (bookLayering w).flips → Set (page n)}
  {h : ℕ → page n → ℝ}
  (hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) C h) {B : Set M} (hB : B = ∅)
  (ρ : PathDegree M G) {I I₀ : Type*} (col : G → Finset I) (st : I → I → I → Finset I₀)
  (β : Fin 6 ⊕ (ReshetikhinTuraev.Component w × Bool) → I)

/-- The labels allowed at a side of a triangle of a stage. -/
def sideColours (k : ℕ) (i : Fin (4 * (n + 1))) (m : Fin 3) : Finset I :=
  fixColours (P.bindingCentre ∘ classEdge w)
    (fun p => col (colourDeg ρ (((bookLayering w).withHeights hh).system P.isBookMap_bookMap) p)) β
    (((bookLayering w).withHeights hh).sideMiddle P.isBookMap_bookMap k i m)

/-- **The colours allowed at a triangle** are labels allowed at its sides and one of their
states. -/
theorem mem_stageColours {k : ℕ} {i : Fin (4 * (n + 1))} {z : (Fin 3 → I) × I₀} :
    z ∈ P.stageColours hh ρ col st β k i ↔
      (∀ m, z.1 m ∈ P.sideColours hh ρ col β k i m) ∧ z.2 ∈ st (z.1 0) (z.1 1) (z.1 2) :=
  mem_faceColours

omit [T2Space M] in
theorem injective_bindingCentre_classEdge : Injective (P.bindingCentre ∘ classEdge w) :=
  fun z z' e => by
    rw [← boundClass_classEdge w z, ← boundClass_classEdge w z']
    exact (P.bindingCentre_eq_iff _ _).1 e

omit [T2Space M] in
theorem sideMiddle_eq_bindingCentre {k : ℕ} {i : Fin (4 * (n + 1))} {m : Fin 3}
    {y : Fin 6 ⊕ (Fin n × Bool)}
    (e : (bookSchedule w).tri k i (edgeMiddle (m.succAbove 0) (m.succAbove 1)) = boundMiddle w y) :
    ((bookLayering w).withHeights hh).sideMiddle P.isBookMap_bookMap k i m =
      P.bindingCentre y := by
  show P.bookMap ((bookSchedule w).tri k i _, _) = _
  exact (P.isBookMap_bookMap.collapse _ (e ▸ boundMiddle_notMem w y) _ _).trans
    ((P.bookMap_zero _).trans (congrArg (fun p => P.quot (p, _)) e))

theorem sideColours_of_eq {k : ℕ} {i : Fin (4 * (n + 1))} {m : Fin 3}
    {y : Fin 6 ⊕ (Fin n × Bool)}
    (e : (bookSchedule w).tri k i (edgeMiddle (m.succAbove 0) (m.succAbove 1)) = boundMiddle w y) :
    P.sideColours hh ρ col β k i m = {β (boundClass w y)} := by
  rw [sideColours, P.sideMiddle_eq_bindingCentre hh e,
    show P.bindingCentre y = (P.bindingCentre ∘ classEdge w) (boundClass w y) from
      (P.bindingCentre_eq_iff _ _).2 (boundClass_classEdge w _).symm,
    fixColours_apply P.injective_bindingCentre_classEdge]

/-- A side of the rim has the label of that side. -/
theorem sideColours_rim {k : ℕ} (hk : k ≤ (bookFlips w).length) {i : Fin (4 * (n + 1))}
    {m : Fin 3} {j : Fin 6}
    (e : sidePair (bookTable w k i) m = s((Model.rimPair n j).1, (Model.rimPair n j).2)) :
    P.sideColours hh ρ col β k i m = {β (.inl j)} :=
  P.sideColours_of_eq hh ρ col β (tri_middle_rim w hk i m e)

/-- A slit has the label of that half at its component. -/
theorem sideColours_slit {k : ℕ} (hk : k ≤ (bookFlips w).length) {i : Fin (4 * (n + 1))}
    {m : Fin 3} {l : Fin n}
    (e : sidePair (bookTable w k i) m = s(Vertex.leftEnd l, Vertex.rightEnd l)) :
    P.sideColours hh ρ col β k i m = {β (.inr (ReshetikhinTuraev.Component.mk w l,
      Model.side (fun i => anticlockwise (bookTable w k i)) i l))} :=
  P.sideColours_of_eq hh ρ col β (tri_middle_slit w hk i m e)

include hB in
/-- **Every other side has the labels of its degree**, that of the side run backwards. -/
theorem sideColours_inner {k : ℕ} (hk : k ≤ (bookFlips w).length) {i : Fin (4 * (n + 1))}
    {m : Fin 3}
    (hrim : ∀ j, sidePair (bookTable w k i) m ≠ s((Model.rimPair n j).1, (Model.rimPair n j).2))
    (hslit : ∀ l, sidePair (bookTable w k i) m ≠ s(Vertex.leftEnd l, Vertex.rightEnd l)) :
    P.sideColours hh ρ col β k i m =
      col (P.bookDegree hh ρ k i (m.succAbove 1) (m.succAbove 0)) := by
  have hgl : (((bookLayering w).withHeights hh).system P.isBookMap_bookMap).IsGlued :=
    fun y y' e => P.isGlued_system hh hB y y' e
  have hne : ∀ z, (P.bindingCentre ∘ classEdge w) z ≠
      ((bookLayering w).withHeights hh).sideMiddle P.isBookMap_bookMap k i m := by
    intro z e
    have hf := P.isBookMap_bookMap
    have hp := tri_middle_mem w hk i m hrim hslit
    set s := ((bookLayering w).withHeights hh).stageHeight k
      ((bookSchedule w).tri k i (edgeMiddle (m.succAbove 0) (m.succAbove 1)))
    replace e : P.bookMap ((bookSchedule w).tri k i
        (edgeMiddle (m.succAbove 0) (m.succAbove 1)), s) =
        P.bookMap (boundMiddle w (classEdge w z), 0) := e.symm.trans (P.bookMap_zero _).symm
    rcases (hf.eq_iff _ hp _ s 0).1 e with ⟨e', -⟩ | ⟨-, -, e'⟩ | ⟨-, e', -⟩
    · exact boundMiddle_notMem w _ (e' ▸ hp)
    · exact boundMiddle_notMem w _ (e' ▸ hf.mapsTo hp)
    · exact zero_ne_one e'
  rw [sideColours, fixColours_of_notMem _ _ hne]
  exact congrArg col
    (Layering.colourDeg_sideMiddle _ P.isBookMap_bookMap ρ hgl hk i m)

include P hB in
/-- **In a colouring of the stages that agrees at every flip a common side has one label.** -/
theorem sidesShared_of_flips
    {S : Fin (((bookLayering w).withHeights hh).flips + 1) →
      Fin ((bookLayering w).withHeights hh).size → (Fin 3 → I) × I₀}
    (hS : ((bookLayering w).withHeights hh).IsStageColouring S)
    (hag : ∀ l, SidesAgree
      (((bookLayering w).withHeights hh).flipColours l (S l.castSucc) (S l.succ)))
    (k : Fin (((bookLayering w).withHeights hh).flips + 1)) :
    SidesShared (bookTable w k) (S k) := by
  intro i i' m m' e hne
  refine Layering.label_eq_of_sideMiddle_eq P.isBookMap_bookMap
    (fun y y' e => P.isGlued_system hh hB y y' e) hS hag ?_
  have e' := tri_middle_congr w (Nat.le_of_lt_succ k.isLt) i m e hne
  exact congrArg (fun p => P.bookMap (p, ((bookLayering w).withHeights hh).stageHeight k p)) e'

end Presentation

end DefectTQFT.SurgeryHQFT.OpenBook

end
