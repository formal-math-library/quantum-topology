/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.BookRegular
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Colours
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookScreen
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.MovedLink
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.SeamCylinder
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.SeamEnds
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.ShownPieces
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.SpotChart
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.StraightApart
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.StraightSupport
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Oriented
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.PassagePieces

/-!
# The diagram of an open book and its closure

The picture on the screen has a diagram all whose ribbons run in their directions, with the same
pieces.  Closed by the round closure it is the isotopy of the book applied to the closed braid,
coloured by the colours of the slots, with the straight picture at its book points: near the seam
the flattened screen does not depend on the time, so there the strands and slots are rings.

## Main results

* `Cell.IsShownBy.exists_relabelled`: the diagram with all ribbons in their directions.
* `Cell.IsShownBy.map_boxMap_book`: its closure.
* `Presentation.map_boxMap_bookDiagram`: for the data on the book of a presentation.
* `Cell.exists_componentEquiv`: the components of the closed braid.
-/

open Set Filter Function Topology CategoryTheory MonoidalCategory RibbonGraphB Manifold
open scoped ContDiff Topology
open DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Ordered Flip Schedule after)

universe w' v' v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **A front picture stays one** when its ribbons are numbered and run in other ways. -/
theorem Diagram.IsFrontPicture.relabel {A B : Boundary C} {D : Diagram A B}
    (hD : D.IsFrontPicture) {Γ : RibbonGraphB} {col : Γ.Colouring C} (R : D.Relabelling Γ col) :
    (D.relabel R).IsFrontPicture where
  annular r := by
    obtain ⟨r, rfl⟩ := R.ribbon.surjective r
    exact (R.annular r).trans (hD.annular r)
  upright c := hD.upright _
  immersed r s hs := by
    obtain ⟨r, rfl⟩ := R.ribbon.surjective r
    rw [Diagram.deriv_relabel_strand_ribbon, Prod.smul_snd]
    exact smul_ne_zero (by cases R.flip r <;> simp [outward])
      (hD.immersed r _ (flipParam_mem_Icc hs))
  avoids r c s hs q hq e := by
    obtain ⟨r, rfl⟩ := R.ribbon.surjective r
    obtain ⟨c, rfl⟩ := R.coupon.surjective c
    rw [Diagram.relabel_strand_ribbon, Diagram.relabel_plaque_coupon] at e
    obtain ⟨e', top, hm, hlev, hq₂⟩ := hD.avoids r c _ (flipParam_mem_Icc hs) q hq e
    exact ⟨xor e' (R.flip r), top, R.mem_legs_baseMap.2 hm, flipParam_eq_level_iff.1 hlev, hq₂⟩

namespace Assembly

variable {A D : Boundary C} {P K : Type} [Finite P] [Finite K] (T : Assembly A D P K)

/-- A free first point of a piece is the end of its ribbon at which the piece starts. -/
theorem endMap_eq_of_showsPieces (h : ∀ r, T.graph.annular r = false)
    (Q : T.diagram.ShowsPieces T.curve) {p : P} (hz : T.M.mate (p, false) = (p, false)) :
    T.endMap (p, false) = (Q.ribbon p, !Q.forward p) := by
  have h₁ := T.strand_endMap hz
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h₂ : T.strand (Q.ribbon p) (Q.first p + Q.rate p * 0) = T.curve p 0 :=
    Q.strand_eq p 0 h0
  obtain ⟨hr, hs⟩ := T.strand_inj _ _
    (by cases (T.endMap (p, false)).2 <;> simp [level]) (Q.time_mem p 0 h0)
    (h₁.trans h₂.symm)
  rcases hs with hs | ⟨ha, -⟩
  · refine Prod.ext hr ?_
    obtain ⟨t₀, t₁⟩ := Q.time_mem p 1 ⟨zero_le_one, le_rfl⟩
    have hrate := Q.rate_pos p
    rw [mul_zero, add_zero] at hs
    rw [← hs] at t₀ t₁
    cases he : (T.endMap (p, false)).2 <;> cases hf : Q.forward p <;>
      simp [he, hf, outward, level] at hrate t₀ t₁ ⊢ <;> linarith
  · rw [h] at ha
    exact absurd ha Bool.false_ne_true

end Assembly

end RibbonGraphB

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

variable {n N : ℕ}

section Relabel

variable {κ : Type} {c : ℝ → Fin n → ℂ} {l : List (Flip (Vertex n) N)}
  {S : Fin l.length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {δ : Fin l.length → ℝ} {ε : ℝ}
  {e : Fin l.length × Fin 4 → ℝ} {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {slot : κ → ℝ → ℝ × ℝ × ℝ}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Finite κ]
  {obj : Fin l.length → Fin 4 → C} {coupon : Fin l.length → Arrow C} {up : Bool}
  {slotCol : κ → C} {A B : Boundary C}

/-- **The diagram on the screen with all ribbons in their directions**: the same figure, a front
picture, showing the pieces forwards exactly when they leave, with the coupon of each flip and its
legs, which leave at the bottom and arrive at the top; it keeps the rule of one passage on each
ribbon. -/
theorem IsShownBy.exists_relabelled (h : IsShownBy c l S δ ε e G slot obj coupon up slotCol A B) :
    ∃ (D : Diagram A B) (Q : D.ShowsPieces (shownCurve c l S δ ε G slot))
      (K : Fin l.length ≃ Fin D.graph.coupons),
      D.figure = h.diagram.figure ∧ D.IsFrontPicture ∧
      ((∀ q, IsInFront (h.diagram.strand q) (h.diagram.framing q) ∨
          HasPassage (h.diagram.strand q) (h.diagram.framing q)) →
        ∀ q, IsInFront (D.strand q) (D.framing q) ∨ HasPassage (D.strand q) (D.framing q)) ∧
      (∀ r, D.graph.dir r = true) ∧
      (∀ p, Q.forward p = Sum.elim (fun a => leaves l[a.1.1] a.2) (fun _ => up) p ∧
        D.colouring.ribbon (Q.ribbon p) = Sum.elim (fun a => obj a.1 a.2) slotCol p ∧
        ∀ u ∈ Icc (0 : ℝ) 1,
          D.framing (Q.ribbon p) (Q.time p u) = shownFrame (κ := κ) c l S δ ε e G p u) ∧
      ∀ m, D.plaque (K m) = shownPlaque c l S G m ∧
        Arrow.mk (D.colouring.coupon (K m)) = coupon m ∧
        ∀ top, D.graph.legs (K m) top = (facePorts l[m.1].positive top).map
          fun j => (Q.ribbon (Sum.inl (m, j)), !top) := by
  set T := h.assembly
  have hann : ∀ r, T.graph.annular r = false := h.isFrontPicture.annular
  obtain ⟨Q, hQ⟩ := T.exists_showsPieces hann
  set R := T.diagram.directedRelabelling
  have hforward : ∀ p, (Q.relabel R).forward p = T.dir p := fun p => by
    show (Q.forward p == !!T.diagram.graph.dir (Q.ribbon p)) = T.dir p
    rw [(hQ p).1]
    cases T.dir p <;> cases Q.forward p <;> rfl
  refine ⟨T.diagram.relabel R, Q.relabel R, Finite.equivFin (Fin l.length),
    T.diagram.figure_relabel R, h.isFrontPicture.relabel R,
    fun hq => Diagram.front_or_passage_relabel R hq, fun _ => rfl,
    fun p => ⟨hforward p, (hQ p).2, fun u hu => ?_⟩, fun m => ⟨?_, ?_, fun top => ?_⟩⟩
  · obtain ⟨r, s₀, k, fwd, -, -, -, hu'⟩ := T.exists_time p
    obtain ⟨hm, hst, hfr, -⟩ := hu' u hu
    obtain ⟨hr, hs⟩ := T.strand_inj _ _ hm (Q.time_mem p u hu)
      (hst.trans (Q.strand_eq p u hu).symm)
    rcases hs with hs | ⟨ha, -⟩
    · refine Eq.trans ?_ hfr
      show (T.diagram.relabel R).framing (R.ribbon (Q.ribbon p)) _ = _
      rw [Diagram.relabel_framing_ribbon, hr, hs]
      show T.framing (Q.ribbon p) _ = T.framing (Q.ribbon p) _
      congr 1
      show flipParam _ (flipParam _ (Q.first p) + outward _ * Q.rate p * u) = _
      cases R.flip (Q.ribbon p) <;> simp [flipParam, outward]
      ring
    · rw [hann] at ha
      exact absurd ha Bool.false_ne_true
  · show shownPlaque c l S G ((Finite.equivFin _).symm (Finite.equivFin _ m)) = _
    rw [Equiv.symm_apply_apply]
  · refine (R.colour_coupon (Finite.equivFin _ m)).trans
      ((Assembly.arrow_mk_eqToHom _ _ _).trans ?_)
    rw [Arrow.mk_eq, Equiv.symm_apply_apply]
    rfl
  · show (T.diagram.graph.legs (Finite.equivFin _ m) top).map
      (fun b => (b.1, xor b.2 !(T.diagram.graph.dir b.1))) = _
    show ((T.legs ((Finite.equivFin _).symm (Finite.equivFin _ m)) top).map T.endMap).map _ = _
    rw [Equiv.symm_apply_apply]
    show (((facePorts l[m.1].positive top).map fun j => (Sum.inl (m, j), false)).map
      T.endMap).map _ = _
    refine List.map_map.trans (List.map_map.trans (List.map_congr_left fun j hj => ?_))
    show ((T.endMap (Sum.inl (m, j), false)).1, xor (T.endMap (Sum.inl (m, j), false)).2
      (!T.diagram.graph.dir (T.endMap (Sum.inl (m, j), false)).1)) = _
    rw [T.endMap_eq_of_showsPieces hann Q (p := Sum.inl (m, j)) rfl]
    refine Prod.ext (by rfl) ?_
    show xor (!Q.forward _) (!T.diagram.graph.dir (Q.ribbon (Sum.inl (m, j)))) = !top
    rw [(hQ _).1, show T.dir (Sum.inl (m, j)) = top from mem_facePorts.1 hj]
    cases top <;> cases Q.forward _ <;> rfl

end Relabel

/-! ### The ends near the seam -/

section Ends

variable {W : List (Fin (n - 1) × Bool)} {T : Fin N → Ordered (Vertex n)}
  {l : List (Flip (Vertex n) N)} (hr : Schedule W T l)

include hr

/-- The level of a face is between the margins. -/
theorem faceLevel_mem {ε : ℝ} (hε : ε ≤ 1 / (10 * l.length))
    (a : Fin l.length × Fin 4) : faceLevel l ε a ∈ Icc ε (1 - ε) := by
  have hF : (0 : ℝ) < l.length := Nat.cast_pos.2 a.1.pos
  have h1 : (1 : ℝ) ≤ l.length := by exact_mod_cast Nat.succ_le_of_lt a.1.pos
  rw [le_div_iff₀ (by positivity)] at hε
  cases hp : partner l a with
  | none =>
    simp only [faceLevel, hp, Option.elim]
    split_ifs <;> constructor <;> nlinarith
  | some a' =>
    obtain ⟨m, m', b, b', hn, hcase⟩ := (partner_eq_some (valid_flip hr)).1 hp
    have hlt : (min a.1.1 a'.1.1 : ℕ) + 1 < l.length := by
      have := hn.1
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only <;> omega
    have hlt' : ((min a.1.1 a'.1.1 : ℕ) : ℝ) + 1 + 1 ≤ l.length := by exact_mod_cast hlt
    simp only [faceLevel, hp, Option.elim, mem_Icc, le_div_iff₀ hF, div_le_iff₀ hF]
    have := (Nat.cast_nonneg (min a.1.1 a'.1.1) : (0 : ℝ) ≤ _)
    constructor <;> nlinarith

omit hr in
/-- At the ends of the turn a face is away from the windows. -/
theorem endSpan_away {ε : ℝ} (hε : ε ≤ 1 / (10 * l.length))
    (a : Fin l.length × Fin 4) {s : ℝ} (hs : s ∈ endSpan l ε a) :
    (l.length : ℝ) * s < 9 / 20 ∨ (l.length : ℝ) - 9 / 20 < l.length * s := by
  have hF : (0 : ℝ) < l.length := Nat.cast_pos.2 a.1.pos
  have h1 : (1 : ℝ) ≤ l.length := by exact_mod_cast Nat.succ_le_of_lt a.1.pos
  rw [le_div_iff₀ (by positivity)] at hε
  have hε1 : ε ≤ 1 / 10 := by nlinarith
  simp only [endSpan] at hs
  split_ifs at hs <;> obtain ⟨s₀, s₁⟩ := hs
  · exact Or.inl (by nlinarith)
  · exact Or.inr (by nlinarith)

/-- Near the seam the centres stand still. -/
theorem time_eq_of_seamSpan {ε : ℝ} (hF : 0 < l.length) (hε : ε ≤ 1 / (10 * l.length))
    {top : Bool} {s s' : ℝ} (hs : s ∈ seamSpan ε top) (hs' : s' ∈ seamSpan ε top) :
    hr.time s = hr.time s' := by
  have h1 : (1 : ℝ) ≤ l.length := by exact_mod_cast Nat.succ_le_of_lt hF
  rw [le_div_iff₀ (by positivity)] at hε
  have hscale : Stages.timeScale l.length = l.length := max_eq_left h1
  cases top <;> simp only [seamSpan, Bool.false_eq_true, if_false, if_true, mem_Icc] at hs hs'
  · rw [Schedule.time, Schedule.time,
      Stages.staircase_of_ge (by rw [hscale]; nlinarith),
      Stages.staircase_of_ge (by rw [hscale]; nlinarith)]
  · rw [Schedule.time, Schedule.time,
      Stages.staircase_of_le (by rw [hscale]; nlinarith),
      Stages.staircase_of_le (by rw [hscale]; nlinarith)]

end Ends

/-- The span of an end of a face is that of its side. -/
theorem endSpan_eq_seamSpan (l : List (Flip (Vertex n) N)) (ε : ℝ) (a : Fin l.length × Fin 4) :
    endSpan l ε a = seamSpan ε (decide (sense l[a.1.1] a.2 = 1)) := by
  simp [endSpan, seamSpan]

section Still

open Coordinates (seamBump columnDepth screenTime flatScreen)

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (q : ι → ℂ) (m : ι → ℝ) {ε ε' : ℝ} (ρ' η : ℝ)
  (qc : κ → ℂ) (t₀ : κ → ℝ) (a : κ → ℝ × ℝ) (ρ v : ℝ)

/-- Near the seam the bumps are one. -/
theorem seamBump_of_seamSpan {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 4) (hεw : ε ≤ w) {top : Bool}
    {s : ℝ} (hs : s ∈ seamSpan ε top) : seamBump w s = 1 := by
  cases top <;> simp only [seamSpan, Bool.false_eq_true, if_false, if_true, mem_Icc] at hs
  · rw [show s = (s - 1) + ((1 : ℤ) : ℝ) by simp, Coordinates.seamBump_add_int]
    exact Coordinates.seamBump_eq_one hw hw' (abs_le.2 ⟨by linarith, by linarith⟩)
  · exact Coordinates.seamBump_eq_one hw hw' (abs_le.2 ⟨by linarith, by linarith⟩)

variable {m ρ' η qc t₀ a ρ v}

/-- Near the seam the columns do nothing. -/
theorem columnDepth_of_seamSpan (hε : ε < 2 * ε') (hε1 : ε ≤ 1)
    (hcol : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Icc (2 * ε') (1 - 2 * ε') → ∀ x,
      columnDepth qc t₀ a ρ v t x = 0) {top : Bool} {s : ℝ} (hs : s ∈ seamSpan ε top) (x : ℝ) :
    columnDepth qc t₀ a ρ v s x = 0 := by
  cases top <;> simp only [seamSpan, Bool.false_eq_true, if_false, if_true, mem_Icc] at hs <;>
    exact hcol s ⟨by linarith, by linarith⟩ (fun h => by linarith [h.1, h.2]) x

/-- **Near the seam the flattened screen does not depend on the height.** -/
theorem flatScreen_eq_of_seamSpan (n : ℕ) (hε'₀ : 0 < ε') (hε' : ε' ≤ 1 / 4)
    (hε : ε ≤ ε' / 2)
    (hcol : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Icc (2 * ε') (1 - 2 * ε') → ∀ x,
      columnDepth qc t₀ a ρ v t x = 0) {top : Bool} {x x' : ℝ × ℝ × ℝ}
    (hx : screenTime ε x ∈ seamSpan ε top) (hx' : screenTime ε x' ∈ seamSpan ε top)
    (h₁ : x.1 = x'.1) (h₂ : x.2.1 = x'.2.1) :
    flatScreen n ε q m ε' ρ' η qc t₀ a ρ v x =
      ((flatScreen n ε q m ε' ρ' η qc t₀ a ρ v x').1,
        (flatScreen n ε q m ε' ρ' η qc t₀ a ρ v x').2.1, x.2.2) := by
  have hb := (seamBump_of_seamSpan hε'₀ hε' (by linarith) hx).trans
    (seamBump_of_seamSpan hε'₀ hε' (by linarith) hx').symm
  have hb₂ := (seamBump_of_seamSpan (half_pos hε'₀) (by linarith) hε hx).trans
    (seamBump_of_seamSpan (half_pos hε'₀) (by linarith) hε hx').symm
  have hc : ∀ (t : ℝ), t ∈ seamSpan ε top → ∀ y, columnDepth qc t₀ a ρ v t y = 0 :=
    fun t ht => columnDepth_of_seamSpan (by linarith) (by linarith) hcol ht
  have e : ∀ y : ℝ × ℝ × ℝ, Coordinates.screenPage n y =
      ⟨mid n + 3 / 4 * (y.2.1 - 1 / 2), 1 / 2 - y.1⟩ := fun y => rfl
  simp only [flatScreen, Coordinates.columnScreen, Coordinates.seamScreen, Coordinates.seamShift,
    e, h₁, h₂, hb, hb₂]
  simp only [screenTime] at hx hx'
  rw [hc _ hx, hc _ hx']

end Still

/-! ### The closure -/

open Coordinates (bookSpot screen screenTime screenPage flatScreen flatPage columnScreen
  columnShift slant straightPos spot)

section Book

variable {X : Type v'} [TopologicalSpace X] {x₀ : X} {Gr : Type w'} [Group Gr]
  {φ : FundamentalGroup.Concat X x₀ ≃* Gr} {M : Type} [TopologicalSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M] {o : Manifold.Orientation J M}
  {gX : C(M, X)} {L w : List (Fin (n - 1) × Bool)} {f : Fin n → Gr}
  {d : ReshetikhinTuraev.Component w → Gr} (P : Presentation φ w f d o gX)

/-- **The components of the closed braid**: the component of the base of each. -/
theorem exists_componentEquiv : ∃ ec : Fin P.m ≃ ReshetikhinTuraev.Component w, ∀ k : Fin n,
    (Braid.strandPerm w).SameCycle (P.base (ec.symm (ReshetikhinTuraev.Component.mk w k))) k := by
  have hu := P.isClosedBraidFrom.1
  refine ⟨Equiv.ofBijective (fun i => ReshetikhinTuraev.Component.mk w (P.base i))
    ⟨fun i j e => ?_, fun c => ?_⟩, fun k => Quotient.exact (Equiv.ofBijective_apply_symm_apply
      (fun i => ReshetikhinTuraev.Component.mk w (P.base i)) _ _)⟩
  · obtain ⟨c, -, h⟩ := hu (P.base j)
    exact (h i (Quotient.exact e)).trans (h j (Equiv.Perm.SameCycle.refl _ _)).symm
  · induction c using Quotient.inductionOn with
    | h k =>
      obtain ⟨i, hi, -⟩ := hu k
      exact ⟨i, Quotient.sound hi⟩

end Book

/-! ### The pieces of the closure -/

section Parts

variable {W : List (Fin (n - 1) × Bool)} {T : Fin N → Ordered (Vertex n)}
  {l : List (Flip (Vertex n) N)} {hr : Schedule W T l}
  {S : Fin l.length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {δ : Fin l.length → ℝ}
  {C : Type u} [Category.{v} C] [MonoidalCategory C]

omit [MonoidalCategory C] in
/-- **The continued legs, the ends and the coupons are in the support of the picture.** -/
theorem pieces_mem_straightSupport
    (hS : ∀ k, IsStraightening (slope (hr.ratios k)) (δ k) (S k))
    (hcover : ∀ i, ∃ (k : Fin l.length) (b : Bool), l[k.1].pair b = i)
    {obj : Fin l.length → Fin 4 → C} {coupon : Fin l.length → Arrow C} {col : ℕ → Fin N → C}
    (hlo : ∀ (j : ℕ) (k : Fin l.length) b, j ≤ k.1 →
      (∀ p (hp : p < l.length) b', j ≤ p → p < k.1 → l[p].pair b' ≠ l[k.1].pair b) →
      obj k (lowerFace l[k.1].order b) = col j (l[k.1].pair b))
    (hhi : ∀ (j : ℕ) (k : Fin l.length) b, k.1 < j → j ≤ l.length →
      (∀ p (hp : p < l.length) b', k.1 < p → p < j → l[p].pair b' ≠ l[k.1].pair b) →
      obj k (upperFace l[k.1].order b) = col j (l[k.1].pair b))
    (hwindow : ∀ (k : Fin l.length) (t : ℝ), |(l.length : ℝ) * t - ((k : ℕ) + 1 / 2)| ≤ 1 / 10 →
      (centres W ∘ hr.time) t = (centres W ∘ hr.time) (((k : ℕ) + 1 / 2) / l.length))
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / (4 * l.length)) {e : Fin l.length × Fin 4 → ℝ}
    (he : ∀ a, 0 < e a) :
    straightFigure (centres W ∘ hr.time) T l S obj coupon col =
        ((⨆ a : Fin l.length × Fin 4, curveFigureOn (Icc 0 1)
            (legCurve (centres W ∘ hr.time) l S δ ε a)
            (legNormal (centres W ∘ hr.time) l S δ ε e a) (outward (leaves l[a.1.1] a.2))
            (obj a.1 a.2)) ⊔
          ⨆ (a : Fin l.length × Fin 4) (_ : partner l a = none),
            faceStrand (centres W ∘ hr.time) l obj a (endSpan l ε a)) ⊔
          spiderSquares (centres W ∘ hr.time) l S coupon ∧
      (∀ a, ∀ t ∈ Icc (0 : ℝ) 1,
        legCurve (centres W ∘ hr.time) l S δ ε a t ∈ straightSupport hr S) ∧
      (∀ a, partner l a = none → ∀ s ∈ endSpan l ε a,
        laneMap (centres W ∘ hr.time) (faceCorners l[a.1.1] a.2) (axisPoint s) ∈
          straightSupport hr S) ∧
      ∀ k : Fin l.length, ∀ u ∈ unitSquare,
        spider ((centres W ∘ hr.time) ((k + 1 / 2) / l.length)) l[k.1] (S k) l.length k
            (DualModel.square (u.1, if l[k.1].positive then u.2 else 1 - u.2)) ∈
          straightSupport hr S := by
  have hlegs := straightFigure_eq_legs (S := S) (valid_flip hr) (contDiff_centres_time hr)
    hcover col obj hlo hhi coupon hS
    (fun k => by rw [centres_time_middle]; exact hr.coeff_smul_position k)
    hwindow hε₀ hε he
  have h₁ := fst_straightFigure_mem hr (S := S) obj coupon col
  rw [hlegs] at h₁
  simp only [Prod.fst_sup, Prod.fst_iSup, sup_eq_union, iSup_eq_iUnion] at h₁
  refine ⟨hlegs, fun a t ht => ?_, fun a ha s hs => ?_, fun k u hu => ?_⟩
  · exact h₁ _ (Or.inl (Or.inl (mem_iUnion.2 ⟨a, t, ht, 1, one_pos, 1, one_pos, 0, rfl⟩)))
  · exact h₁ _ (Or.inl (Or.inr (mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨ha, _,
      ⟨s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩⟩)))
  · have hz : (spider ((centres W ∘ hr.time) ((k + 1 / 2) / l.length)) l[k.1] (S k) l.length k ∘
        unitSquare.domRestrict fun q =>
          DualModel.square (q.1, if l[k.1].positive then q.2 else 1 - q.2), coupon k) ∈
        (straightFigure (centres W ∘ hr.time) T l S obj coupon col).2 := by
      rw [hlegs]
      exact Or.inr ⟨k, rfl⟩
    exact snd_straightFigure_mem hr obj coupon col _ hz ⟨u, hu⟩

variable {ι : Type*} {κ : Type} [Fintype ι] [Fintype κ] {q : ι → ℂ} {m : ι → ℝ} {ε ε' ρ' η : ℝ}
  {qc : κ → ℂ} {t₀ : κ → ℝ} {ac : κ → ℝ × ℝ} {ρ v : ℝ}

/-- The round closure of a slot on the screen is its moved strand. -/
theorem boxMap_seamSlot (hne : 1 - 2 * ε ≠ 0) (hr : Schedule W T l) (k : Fin n) (t : ℝ) :
    boxMap ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 (fun h => 1 - ε - (1 - 2 * ε) * h)
        (seamSlot (centres W ∘ hr.time) ε qc t₀ ac ρ v k ((1 - ε - t) / (1 - 2 * ε))) =
      spot n (columnShift qc t₀ ac ρ v 1 t
        (slant (straightPos n (centres W (hr.time t) k)))) t := by
  have e : 1 - ε - (1 - 2 * ε) * ((1 - ε - t) / (1 - 2 * ε)) = t := by
    rw [mul_div_cancel₀ _ hne]
    ring
  rw [seamSlot, comp_apply, e, Coordinates.boxMap_eq_spot, Coordinates.screenPage_columnScreen,
    Coordinates.screenTime_screen n hne, Coordinates.screenPage_screen]
  exact congrArg _ e

/-- **Near the seam a slot is a ring.** -/
theorem eqOn_slot_boxRing (hne : 1 - 2 * ε ≠ 0) (hr : Schedule W T l) (hl : 0 < l.length)
    (hεl : ε ≤ 1 / (10 * l.length)) (hε₀ : 0 ≤ ε) (hε : ε < 2 * ε') (hε1 : ε ≤ 1 / 2)
    (hcol : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Icc (2 * ε') (1 - 2 * ε') → ∀ x,
      Coordinates.columnDepth qc t₀ ac ρ v t x = 0) (k : Fin n) (top : Bool) :
    let z := seamSlot (centres W ∘ hr.time) ε qc t₀ ac ρ v k (RibbonGraphB.level top)
    EqOn (fun t => spot n (columnShift qc t₀ ac ρ v 1 t
        (slant (straightPos n (centres W (hr.time t) k)))) t)
      (boxRing ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 (z.1, z.2.1)) (seamSpan ε top) := by
  intro z t ht
  set t₁ : ℝ := 1 - ε - (1 - 2 * ε) * RibbonGraphB.level top with ht₁
  have ht₁' : t₁ ∈ seamSpan ε top := by
    rw [ht₁]
    cases top <;> simp only [seamSpan, RibbonGraphB.level, Bool.false_eq_true, if_false, if_true,
      mem_Icc] <;> constructor <;> linarith
  have hc := fun {t : ℝ} (ht : t ∈ seamSpan ε top) (y : ℝ) =>
    columnDepth_of_seamSpan hε (by linarith) hcol ht y
  show _ = boxMap _ (3 / 4) 1 id (z.1, z.2.1, t)
  rw [Coordinates.boxMap_eq_spot]
  show _ = spot n (screenPage n z) t
  simp only [z, seamSlot, comp_apply]
  rw [Coordinates.screenPage_columnScreen, Coordinates.screenTime_screen n hne,
    Coordinates.screenPage_screen]
  show spot n (columnShift qc t₀ ac ρ v 1 t _) t =
    spot n (columnShift qc t₀ ac ρ v 1 t₁ (slant (straightPos n (centres W (hr.time t₁) k)))) t
  rw [time_eq_of_seamSpan hr hl hεl ht ht₁']
  simp only [columnShift, hc ht, hc ht₁']

variable {A : Boundary C} {e : Fin l.length × Fin 4 → ℝ} {G Mv : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {κ' : Type} {slot : κ' → ℝ → ℝ × ℝ × ℝ} {obj : Fin l.length → Fin 4 → C}
  {coupon : Fin l.length → Arrow C} {slotCol : κ' → C}

/-- **Near the seam the flattened screen carries the coordinates about a strand to one place at
every height.** -/
theorem eventually_screen_over (hε'₀ : 0 < ε') (hε' : ε' ≤ 1 / 4) (hεs : ε ≤ ε' / 2)
    (hne : 1 - 2 * ε ≠ 0) (hl : 0 < l.length) (hεl : ε ≤ 1 / (10 * l.length))
    (hcol : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Icc (2 * ε') (1 - 2 * ε') → ∀ x,
      Coordinates.columnDepth qc t₀ ac ρ v t x = 0)
    (hG : G = flatScreen n ε q m ε' ρ' η qc t₀ ac ρ v ∘ screen n ε ∘ Mv)
    (tri : Fin 3 → Vertex n) {top : Bool} {s s₀ : ℝ} (hs : s ∈ seamSpan ε top)
    (hs₀ : s₀ ∈ seamSpan ε top)
    (hM : Mv =ᶠ[𝓝 (laneMap (centres W ∘ hr.time) tri (axisPoint s))] id)
    (hM₀ : Mv =ᶠ[𝓝 (laneMap (centres W ∘ hr.time) tri (axisPoint s₀))] id) :
    ∀ᶠ u in 𝓝 (0 : ℝ), G (laneMap (centres W ∘ hr.time) tri (u, 0, s)) =
      ((G (laneMap (centres W ∘ hr.time) tri (u, 0, s₀))).1,
        (G (laneMap (centres W ∘ hr.time) tri (u, 0, s₀))).2.1, (1 - ε - s) / (1 - 2 * ε)) := by
  have hu : ∀ s' : ℝ, Tendsto (fun u : ℝ => laneMap (centres W ∘ hr.time) tri (u, 0, s')) (𝓝 0)
      (𝓝 (laneMap (centres W ∘ hr.time) tri (axisPoint s'))) := fun s' =>
    ((contDiff_laneMap (contDiff_centres_time hr) tri).continuous.comp (by fun_prop)).tendsto' _ _
      rfl
  filter_upwards [(hu s).eventually hM, (hu s₀).eventually hM₀] with u hu₁ hu₂
  simp only [id] at hu₁ hu₂
  simp only [hG, Function.comp_apply, hu₁, hu₂]
  have hcs : (centres W ∘ hr.time) s = (centres W ∘ hr.time) s₀ :=
    congrArg (centres W) (time_eq_of_seamSpan hr hl hεl hs hs₀)
  have hpoint : straightPoint (laneMap (centres W ∘ hr.time) tri (u, 0, s)) =
      straightPoint (laneMap (centres W ∘ hr.time) tri (u, 0, s₀)) := by
    simp only [laneMap, hcs]
    rfl
  have htime : ∀ s' : ℝ, screenTime ε (screen n ε
      (laneMap (centres W ∘ hr.time) tri (u, 0, s'))) = s' :=
    fun s' => Coordinates.screenTime_screen n hne _
  exact flatScreen_eq_of_seamSpan q n hε'₀ hε' hεs hcol (top := top)
    (x := screen n ε (laneMap (centres W ∘ hr.time) tri (u, 0, s)))
    (x' := screen n ε (laneMap (centres W ∘ hr.time) tri (u, 0, s₀)))
    (by rw [htime]; exact hs) (by rw [htime]; exact hs₀) (by simp only [screen, hpoint])
    (by simp only [screen, hpoint])

/-- **An end of a face goes to a ring**, framed upwards. -/
theorem IsShownBy.exists_end_ring
    (h : IsShownBy (centres W ∘ hr.time) l S δ ε e G slot obj coupon false slotCol A A)
    {B : Fin l.length → Coordinates.SpiderMove} (hM : IsMoved hr S B Mv)
    (hε'₀ : 0 < ε') (hε' : ε' ≤ 1 / 4) (hε₀ : 0 < ε) (hεl : ε ≤ 1 / (10 * l.length))
    (hεs : ε ≤ ε' / 2) (hne : 1 - 2 * ε ≠ 0)
    (hcol : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Icc (2 * ε') (1 - 2 * ε') → ∀ x,
      Coordinates.columnDepth qc t₀ ac ρ v t x = 0)
    (hG : G = flatScreen n ε q m ε' ρ' η qc t₀ ac ρ v ∘ screen n ε ∘ Mv)
    {R b : ℝ} {K : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (a : Fin l.length × Fin 4) (ha : partner l a = none)
    (hmem : ∀ s ∈ endSpan l ε a,
      laneMap (centres W ∘ hr.time) (faceCorners l[a.1.1] a.2) (axisPoint s) ∈
        straightSupport hr S)
    (hK : ∀ p ∈ straightSupport hr S,
      K =ᶠ[𝓝 p] boxMap R b 1 (fun h => 1 - ε - (1 - 2 * ε) * h) ∘ G) :
    let Λ := laneMap (centres W ∘ hr.time) (faceCorners l[a.1.1] a.2)
    ∃ p ∈ A.pts,
      G (Λ (axisPoint (faceLevel l ε a))) =
        (p.1.1, p.1.2, RibbonGraphB.level (decide (sense l[a.1.1] a.2 = 1))) ∧
      ∀ s ∈ endSpan l ε a,
        DifferentiableAt ℝ K (Λ (axisPoint s)) ∧ K (Λ (axisPoint s)) = boxRing R b 1 p.1 s ∧
        ∃ k > (0 : ℝ), ∃ w : ℝ, fderiv ℝ K (Λ (axisPoint s))
            (fderiv ℝ Λ (axisPoint s) (1, 0, 0)) =
          k • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) + w • deriv (boxRing R b 1 p.1) s := by
  intro Λ
  obtain ⟨top, p, hp, -, -, -, hpt, hev⟩ := h.free_end a ha
  rw [ite_self] at hp
  obtain ⟨hd₁, hd₂, hd₃⟩ := hev.self_of_nhds
  set top₀ := decide (sense l[a.1.1] a.2 = 1)
  have hspan : endSpan l ε a = seamSpan ε top₀ := endSpan_eq_seamSpan l ε a
  set s₀ := faceLevel l ε a with hs₀def
  have hs₀ : s₀ ∈ endSpan l ε a := by
    simp only [hs₀def, faceLevel, ha, Option.elim, endSpan]
    split_ifs <;> constructor <;> linarith
  have hnear : ∀ s ∈ endSpan l ε a, Mv =ᶠ[𝓝 (Λ (axisPoint s))] id := fun s hs =>
    hM.eventually_end (hmem s hs) (endSpan_away hεl a hs)
  have hheight : (G (Λ (axisPoint s₀))).2.2 = RibbonGraphB.level top₀ := by
    have e₁ : (G (Λ (axisPoint s₀))).2.2 = (1 - ε - s₀) / (1 - 2 * ε) := by
      rw [hG, Function.comp_apply, Function.comp_apply, (hnear s₀ hs₀).self_of_nhds]
      rfl
    rw [e₁]
    simp only [hs₀def, top₀, faceLevel, ha, Option.elim]
    split_ifs with hσ <;> simp [hσ, RibbonGraphB.level, div_eq_one_iff_eq hne]
    ring
  have htop : top = top₀ :=
    Diagram.level_inj ((congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) hpt).symm.trans hheight)
  refine ⟨p, hp, htop ▸ hpt, fun s hs => ?_⟩
  set H := (1 - ε - s) / (1 - 2 * ε)
  have haff : 1 - ε - (1 - 2 * ε) * H = s := by
    simp only [H, mul_div_cancel₀ _ hne]
    ring
  have hover := eventually_screen_over hε'₀ hε' hεs hne a.1.pos hεl hcol hG
    (faceCorners l[a.1.1] a.2) (hspan ▸ hs) (hspan ▸ hs₀) (hnear s hs) (hnear s₀ hs₀)
  have hboxd : Differentiable ℝ (boxMap R b 1 fun h => 1 - ε - (1 - 2 * ε) * h) := by
    unfold boxMap
    fun_prop
  have hKev := hK _ (hmem s hs)
  have hKd : DifferentiableAt ℝ K (Λ (axisPoint s)) :=
    ((hboxd.comp (h.smooth.differentiable (by simp))) _).congr_of_eventuallyEq hKev
  refine ⟨hKd, ?_, (e a)⁻¹, inv_pos.2 (h.scale_pos a), 0, ?_⟩
  · refine hKev.self_of_nhds.trans ?_
    show boxMap R b 1 _ (G (Λ (0, 0, s))) = _
    rw [hover.self_of_nhds]
    show boxMap R b 1 _ ((G (Λ (axisPoint s₀))).1, (G (Λ (axisPoint s₀))).2.1, H) = _
    rw [hd₁, hd₂, boxMap_eq_boxRing, haff]
  · have hΛd : Differentiable ℝ Λ :=
      (contDiff_laneMap h.contDiff_path _).differentiable (by simp)
    set g : ℝ → ℝ × ℝ × ℝ := fun u => G (Λ (u, 0, s₀))
    have hcurve : ∀ s' : ℝ, HasDerivAt (fun u : ℝ => Λ (u, 0, s'))
        (fderiv ℝ Λ (axisPoint s') (1, 0, 0)) 0 := fun s' =>
      (hΛd (axisPoint s')).hasFDerivAt.comp_hasDerivAt_of_eq 0
        ((hasDerivAt_id (0 : ℝ)).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _)))
        rfl
    have hg : HasDerivAt g (((e a)⁻¹, 0, 0) : ℝ × ℝ × ℝ) 0 := by
      refine ((h.smooth.differentiable (by simp) (Λ (axisPoint s₀))).hasFDerivAt
        |>.comp_hasDerivAt_of_eq 0 (hcurve s₀) rfl).congr_deriv ?_
      rw [show ((e a, 0, 0) : ℝ × ℝ × ℝ) = e a • (1, 0, 0) by simp, map_smul, map_smul] at hd₃
      rw [← inv_smul_smul₀ (h.scale_pos a).ne' (fderiv ℝ G _ _), hd₃]
      simp
    have hleft : HasDerivAt (fun u : ℝ => K (Λ (u, 0, s)))
        (fderiv ℝ K (Λ (axisPoint s)) (fderiv ℝ Λ (axisPoint s) (1, 0, 0))) 0 :=
      hKd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hcurve s) rfl
    have hright : HasDerivAt (fun u : ℝ => boxMap R b 1 (fun h => 1 - ε - (1 - 2 * ε) * h)
        ((g u).1, (g u).2.1, H)) ((e a)⁻¹ • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) 0 := by
      have hX : HasDerivAt (fun u => (g u).1) (e a)⁻¹ 0 :=
        (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt).comp_hasDerivAt 0 hg :)
      have hY : HasDerivAt (fun u => (g u).2.1) 0 0 :=
        ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt).comp_hasDerivAt 0 hg :)
      have hA₁ := ((hY.const_mul b).const_sub R).mul_const
        (Real.cos (2 * Real.pi * (1 - ε - (1 - 2 * ε) * H)))
      have hA₂ := ((hY.const_mul b).const_sub R).mul_const
        (Real.sin (2 * Real.pi * (1 - ε - (1 - 2 * ε) * H)))
      exact (hA₁.prodMk (hA₂.prodMk ((hX.sub_const (1 / 2)).const_mul 1))).congr_deriv (by simp)
    have heq : (fun u : ℝ => K (Λ (u, 0, s))) =ᶠ[𝓝 0]
        fun u => boxMap R b 1 (fun h => 1 - ε - (1 - 2 * ε) * h) ((g u).1, (g u).2.1, H) := by
      filter_upwards [hover, ((hΛd.continuous.comp (by fun_prop :
        Continuous fun u : ℝ => (u, (0 : ℝ), s))).tendsto' 0 _ rfl).eventually hKev] with u h₁ h₂
      exact h₂.trans (congrArg (boxMap R b 1 fun h => 1 - ε - (1 - 2 * ε) * h) h₁)
    rw [zero_smul, add_zero]
    exact hleft.unique (hright.congr_of_eventuallyEq heq)

end Parts

section Book

variable {X : Type v'} [TopologicalSpace X] {x₀ : X} {Gr : Type w'} [Group Gr]
  {φ : FundamentalGroup.Concat X x₀ ≃* Gr} {M : Type} [TopologicalSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M] {o : Manifold.Orientation J M}
  {gX : C(M, X)} {L w : List (Fin (n - 1) × Bool)} {f : Fin n → Gr}
  {d : ReshetikhinTuraev.Component w → Gr} (P : Presentation φ w f d o gX)
  {l : List (Flip (Vertex n) (4 * (n + 1)))}
  (hr : Schedule (Stages.excursion L ++ w) (Stages.rowTable n) l)
  {S : Fin l.length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {δ : Fin l.length → ℝ}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {obj : Fin l.length → Fin 4 → C} {coupon : Fin l.length → Arrow C}
  {col : ℕ → Fin (4 * (n + 1)) → C}
  {ι : Type*} {κ : Type} [Fintype ι] [Fintype κ] {q : ι → ℂ} {m : ι → ℝ} {ε ε' ρ' η : ℝ}
  {qc : κ → ℂ} {t₀ : κ → ℝ} {ac : κ → ℝ × ℝ} {ρ v : ℝ}

/-- The round closure of the flattened screen reads the germ of the isotopy. -/
theorem eventuallyEq_boxMap_screen {B : Fin l.length → Coordinates.SpiderMove}
    {Mv : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hM : IsMoved hr S B Mv) (hε : ε ≤ 1 / (4 * l.length))
    (hε2 : 0 < 1 - 2 * ε) {K : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hgerm : ∀ p ∈ straightSupport hr S, ∀ᶠ x in 𝓝 p, K x =
      spot n (flatPage q m ε' ρ' η qc t₀ ac ρ v (Mv x).2.2
        (slant (straightPos n (straightPoint (Mv x))))) (Mv x).2.2)
    {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hG : G = flatScreen n ε q m ε' ρ' η qc t₀ ac ρ v ∘ screen n ε ∘ Mv)
    (hGc : Continuous G) {box : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hbox : ∀ h ∈ Ioo (-b) (1 + b), box h = 1 - ε - (1 - 2 * ε) * h) :
    (∀ p ∈ straightSupport hr S,
      K =ᶠ[𝓝 p] boxMap ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 (fun h => 1 - ε - (1 - 2 * ε) * h) ∘ G) ∧
    ∀ p ∈ straightSupport hr S, p.2.2 ∈ Icc ε (1 - ε) →
      boxMap ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 box ∘ G =ᶠ[𝓝 p] K := by
  have hread : ∀ p ∈ straightSupport hr S,
      K =ᶠ[𝓝 p] boxMap ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 (fun h => 1 - ε - (1 - 2 * ε) * h) ∘ G :=
    fun p hp => by
      refine Filter.Eventually.mono (hgerm p hp) fun x hx => ?_
      rw [hG]
      exact hx.trans (Coordinates.boxMap_flatScreen_screen n q m ε' ρ' η qc t₀ ac ρ v hε2.ne'
        (τ := fun h => 1 - ε - (1 - 2 * ε) * h) (p := Mv x)
        (Coordinates.screenTime_screen n hε2.ne' (Mv x))).symm
  refine ⟨hread, fun p hp hpt => ?_⟩
  have hH : (G p).2.2 ∈ Ioo (-b) (1 + b) := by
    obtain ⟨a₀, a₁⟩ := (hM.time_mem hε hp).1 hpt
    have h0 : 0 ≤ (1 - ε - (Mv p).2.2) / (1 - 2 * ε) := div_nonneg (by linarith) hε2.le
    have h1 : (1 - ε - (Mv p).2.2) / (1 - 2 * ε) ≤ 1 := (div_le_one hε2).2 (by linarith)
    rw [hG]
    show (1 - ε - (Mv p).2.2) / (1 - 2 * ε) ∈ _
    constructor <;> linarith
  filter_upwards [hread p hp, hGc.snd.snd.continuousAt.eventually (isOpen_Ioo.mem_nhds hH)]
    with x hx hxH
  rw [hx]
  simp only [Function.comp_apply, boxMap, hbox _ hxH]

include P in
/-- **The closed diagram of a book is the moved link and straight picture.** -/
theorem IsShownBy.map_boxMap_book
    (hS : ∀ k, IsStraightening (slope (hr.ratios k)) (δ k) (S k))
    (hcover : ∀ i, ∃ (k : Fin l.length) (b : Bool), (l[k.1]'k.isLt).pair b = i)
    (hlo : ∀ (j : ℕ) (k : Fin l.length) b, j ≤ k.1 →
      (∀ p (hp : p < l.length) b', j ≤ p → p < k.1 → (l[p]'hp).pair b' ≠ (l[k.1]'k.isLt).pair b) →
      obj k (lowerFace (l[k.1]'k.isLt).order b) = col j ((l[k.1]'k.isLt).pair b))
    (hhi : ∀ (j : ℕ) (k : Fin l.length) b, k.1 < j → j ≤ l.length →
      (∀ p (hp : p < l.length) b', k.1 < p → p < j → (l[p]'hp).pair b' ≠ (l[k.1]'k.isLt).pair b) →
      obj k (upperFace (l[k.1]'k.isLt).order b) = col j ((l[k.1]'k.isLt).pair b))
    {B : Fin l.length → Coordinates.SpiderMove} {Mv : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hM : IsMoved hr S B Mv)
    (hε'₀ : 0 < ε') (hε' : ε' ≤ 1 / 4) (hε₀ : 0 < ε) (hεl : ε ≤ 1 / (10 * l.length))
    (hεs : ε ≤ ε' / 2) (hl : 0 < l.length) (hv₀ : 0 < v) (hv : v < 1 / 4)
    (hcol : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Icc (2 * ε') (1 - 2 * ε') → ∀ x,
      Coordinates.columnDepth qc t₀ ac ρ v t x = 0)
    {Φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : IsSupportedFamily univ Φ)
    (hvert : ∃ δ > 0, ∀ i s, ∀ u ∈ Icc (0 : ℝ) δ,
      Φ 1 (linkStrand P.link i s + (0, 0, u)) = Φ 1 (linkStrand P.link i s) + (0, 0, u))
    (hstrand : ∀ k : Fin n, ∀ t ∈ Icc (0 : ℝ) 1,
      Φ 1 (spot n (Braid.strand w k (w.length * t)) t) = spot n (columnShift qc t₀ ac ρ v 1 t
        (slant (straightPos n (centres (Stages.excursion L ++ w) (hr.time t) k)))) t)
    (hgerm : ∀ p ∈ straightSupport hr S, ∀ᶠ x in 𝓝 p, Φ 1 (bookSpot L w hr.time x) =
      spot n (flatPage q m ε' ρ' η qc t₀ ac ρ v (Mv x).2.2
        (slant (straightPos n (straightPoint (Mv x))))) (Mv x).2.2)
    {box : ℝ → ℝ} (hbox : IsBox ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 box)
    (hτ : ∃ b > 0, ∀ h ∈ Ioo (-b) (1 + b), box h = 1 - ε - (1 - 2 * ε) * h)
    {comp : Fin n → Fin P.m} (hcomp : ∀ k, (Braid.strandPerm w).SameCycle (P.base (comp k)) k)
    {Y : Fin P.m → C} {e : Fin l.length × Fin 4 → ℝ} {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hG : G = flatScreen n ε q m ε' ρ' η qc t₀ ac ρ v ∘ screen n ε ∘ Mv)
    {A : Boundary C} (hA : A.IsCentred)
    (h : IsShownBy (centres (Stages.excursion L ++ w) ∘ hr.time) l S δ ε e G
      (seamSlot (centres (Stages.excursion L ++ w) ∘ hr.time) ε qc t₀ ac ρ v) obj coupon false
      (fun k => Y (comp k)) A A)
    {D : Diagram A A} (hD : D.figure = h.diagram.figure) :
    (D.figure ⊔ A.cylinder.map (stretchHeight 1 3)).map
        (boxMap ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 box) =
      (linkFigure P.link Y ⊔
        (straightFigure (centres (Stages.excursion L ++ w) ∘ hr.time) (Stages.rowTable n) l S obj
            coupon col).map
          (bookSpot L w hr.time)).map (Φ 1) := by
  have hP := straightSupport_mem hr hS (quot_one P (Stages.monodromy_excursion_append L w)) hl
  obtain ⟨b, hb, hτ⟩ := hτ
  obtain ⟨-, -, δ₀, hδ₀, he₀, he₁⟩ := time_ends hr
  have hF : (1 : ℝ) ≤ l.length := by exact_mod_cast Nat.succ_le_of_lt hl
  have hεl' := hεl
  rw [le_div_iff₀ (by positivity)] at hεl'
  have hε1 : ε ≤ 1 / 10 := by nlinarith
  have hε4 : ε ≤ 1 / (4 * l.length) := hεl.trans (by gcongr; norm_num)
  have hne : 1 - 2 * ε ≠ 0 := by linarith
  obtain ⟨hlegs, hleg, hend, hsquare⟩ := pieces_mem_straightSupport (hr := hr) hS hcover
    (coupon := coupon) hlo hhi h.window hε₀.le hε4 (e := e) h.scale_pos
  obtain ⟨hread, hboxG⟩ := eventuallyEq_boxMap_screen hr hM hε4 (by linarith)
    (K := Φ 1 ∘ bookSpot L w hr.time) hgerm hG h.smooth.continuous hb hτ
  set S' : Fin n → ℝ → ℝ × ℝ × ℝ := fun k t => boxMap ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1
    (fun h => 1 - ε - (1 - 2 * ε) * h)
    (seamSlot (centres (Stages.excursion L ++ w) ∘ hr.time) ε qc t₀ ac ρ v k
      ((1 - ε - t) / (1 - 2 * ε))) with hS'
  have hS'd : ∀ k, Differentiable ℝ (S' k) := fun k => by
    have h₁ : Differentiable ℝ (boxMap ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1
        fun h => 1 - ε - (1 - 2 * ε) * h) := by
      unfold boxMap
      fun_prop
    exact h₁.comp (((contDiff_seamSlot hr hv₀ hv k).differentiable (by simp)).comp
      (by fun_prop))
  have hlink : (linkFigure P.link Y).map (Φ 1) =
      ⨆ k, curveFigureOn (Icc 0 1) (S' k) (fun _ => (0, 0, 1)) 1 (Y (comp k)) :=
    Coordinates.map_linkFigure P.isClosedBraidFrom hΦ hvert hS'd
      (fun k t ht => (hstrand k t ht).trans (boxMap_seamSlot hne hr k t).symm) hcomp Y
  set F := straightFigure (centres (Stages.excursion L ++ w) ∘ hr.time) (Stages.rowTable n) l S obj
    coupon col
  have hpic : (F.map (bookSpot L w hr.time)).map (Φ 1) = F.map (Φ 1 ∘ bookSpot L w hr.time) :=
    Coordinates.map_bookSpot P (Stages.contDiff_staircase _ _) hδ₀ he₀ he₁ F
      (fun z hz => hP _ (fst_straightFigure_mem hr obj coupon col z hz)) hΦ
      (fun z _ => Eventually.of_forall fun _ => rfl) fun _ _ _ => rfl
  have hsq : ∀ k : Fin l.length, ∀ u ∈ unitSquare,
      (spider ((centres (Stages.excursion L ++ w) ∘ hr.time) ((k + 1 / 2) / l.length)) l[k.1] (S k)
        l.length k (DualModel.square (u.1, if l[k.1].positive then u.2 else 1 - u.2))).2.2 ∈
        Icc ε (1 - ε) := fun k u hu => by
    have hu' : (u.1, if l[k.1].positive then u.2 else 1 - u.2) ∈ unitSquare := by
      refine ⟨hu.1, ?_⟩
      show (if l[k.1].positive then u.2 else 1 - u.2) ∈ Icc (0 : ℝ) 1
      split_ifs
      · exact hu.2
      · exact ⟨by linarith [hu.2.2], by linarith [hu.2.1]⟩
    obtain ⟨w₀, w₁⟩ := abs_le.1 (spider_mem_window hr hS k fun i =>
      (DualModel.square_mem_openTetrahedron hu' i).le).2
    have hk : (k.1 : ℝ) + 1 ≤ l.length := by exact_mod_cast k.isLt
    have hk₀ : (0 : ℝ) ≤ k.1 := Nat.cast_nonneg _
    exact ⟨le_of_mul_le_mul_left (a := (l.length : ℝ)) (by linarith) (by linarith),
      le_of_mul_le_mul_left (a := (l.length : ℝ)) (by linarith) (by linarith)⟩
  have hfig := h.map_boxMap_figure (K := Φ 1 ∘ bookSpot L w hr.time) (S' := S') hA hbox
    ((hτ 0 ⟨by linarith, by linarith⟩).trans (by ring))
    ((hτ 1 ⟨by linarith, by linarith⟩).trans (by ring)) hε₀ (by linarith)
    (fun a t ht => hboxG _ (hleg a t ht) (legCurve_time_mem hr hS hε4 a ht).1)
    (fun k u hu => (hboxG _ (hsquare k u hu) (hsq k u hu)).self_of_nhds)
    (fun a ha => h.exists_end_ring hM hε'₀ hε' hε₀ hεl hεs hne hcol hG a ha (hend a ha) hread)
    hS'd (fun k s hs => ?_) (fun k top => ?_)
  · rw [hD, hfig, ← hlegs, sup_comm, ← hlink, ← hpic, ← Figure.map_sup]
  · have e₁ : (1 - ε - (1 - ε - (1 - ε - ε) * s)) / (1 - 2 * ε) = s := by
      rw [div_eq_iff hne]
      ring
    have hs' :
        (seamSlot (centres (Stages.excursion L ++ w) ∘ hr.time) ε qc t₀ ac ρ v k s).2.2 = s := by
      show (1 - ε - (1 - ε - (1 - 2 * ε) * s)) / (1 - 2 * ε) = s
      rw [div_eq_iff hne]
      ring
    simp only [hS', e₁, boxMap, hs', hτ s ⟨by linarith [hs.1], by linarith [hs.2]⟩]
  · intro t ht
    simp only [hS', boxMap_seamSlot hne hr k t]
    exact eqOn_slot_boxRing hne hr hl hεl hε₀.le (by linarith) (by linarith) hcol k top ht

end Book

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

namespace DefectTQFT.SurgeryHQFT.OpenBook.Presentation

open Stages (bookLayering bookFlips bookWord rowTable bookSchedule allLetters)
open Cell (IsMoved IsShownBy IsStraightening slope straightFigure straightPoint straightSupport)
open Coordinates (bookSpot screen flatScreen flatPage columnShift slant straightPos spot)

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G}
  {B₀ B₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁} {g : C(V.carrier, X)}
  {n : ℕ} {w : List (Fin (n - 1) × Bool)} {t : Fin n → G}
  {d : ReshetikhinTuraev.Component w → G}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {ι : Type*} {κ : Type} [Fintype ι] [Fintype κ] {q : ι → ℂ} {m : ι → ℝ} {ε ε' ρ' η : ℝ}
  {qc : κ → ℂ} {t₀ : κ → ℝ} {ac : κ → ℝ × ℝ} {ρ v : ℝ}

/-- **The closed diagram of a presentation's book** is the isotopy of the closed braid, coloured by
the slots, and of the dual graph in straight coordinates at the book points. -/
theorem map_boxMap_bookDiagram (P : Presentation φ w t d V.orientation g)
    (hB : (𝓡∂ (2 + 1)).boundary V.carrier = ∅)
    {S : Fin (bookFlips w).length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {δ : Fin (bookFlips w).length → ℝ}
    (hS : ∀ j, IsStraightening (slope ((bookSchedule w).ratios j)) (δ j) (S j))
    {Cs : Fin (bookLayering w).flips → Set (page n)} {h : ℕ → page n → ℝ}
    (hh : IsHeights (fun j => (bookLayering w).quad j '' innerSquare) Cs h)
    {e : V.carrier ≃ₜ V.carrier}
    {he : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier}
    (D : ((P.system hh hB).map e he).DualData C)
    {B : Fin (bookFlips w).length → Coordinates.SpiderMove} {Mv : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hM : IsMoved (bookSchedule w) S B Mv)
    (hε'₀ : 0 < ε') (hε' : ε' ≤ 1 / 4) (hε₀ : 0 < ε)
    (hεl : ε ≤ 1 / (10 * (bookFlips w).length)) (hεs : ε ≤ ε' / 2)
    (hl : 0 < (bookFlips w).length) (hv₀ : 0 < v) (hv : v < 1 / 4)
    (hcol : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Icc (2 * ε') (1 - 2 * ε') → ∀ x,
      Coordinates.columnDepth qc t₀ ac ρ v t x = 0)
    {Φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : IsSupportedFamily univ Φ)
    (hvert : ∃ δ > 0, ∀ i s, ∀ u ∈ Icc (0 : ℝ) δ,
      Φ 1 (linkStrand P.link i s + (0, 0, u)) = Φ 1 (linkStrand P.link i s) + (0, 0, u))
    (hstrand : ∀ k : Fin n, ∀ t ∈ Icc (0 : ℝ) 1,
      Φ 1 (spot n (Braid.strand w k (w.length * t)) t) = spot n (columnShift qc t₀ ac ρ v 1 t
        (slant (straightPos n (centres (bookWord w) ((bookSchedule w).time t) k)))) t)
    (hgerm : ∀ p ∈ straightSupport (bookSchedule w) S, ∀ᶠ x in 𝓝 p,
      Φ 1 (bookSpot (allLetters n) w (bookSchedule w).time x) =
        spot n (flatPage q m ε' ρ' η qc t₀ ac ρ v (Mv x).2.2
          (slant (straightPos n (straightPoint (Mv x))))) (Mv x).2.2)
    {box : ℝ → ℝ} (hbox : IsBox ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 box)
    (hτ : ∃ b > 0, ∀ h ∈ Ioo (-b) (1 + b), box h = 1 - ε - (1 - 2 * ε) * h)
    {ec : Fin P.m ≃ ReshetikhinTuraev.Component w}
    (hec : ∀ k, (Braid.strandPerm w).SameCycle
      (P.base (ec.symm (ReshetikhinTuraev.Component.mk w k))) k)
    {Y : Fin P.m → C} {sc : Fin (bookFlips w).length × Fin 4 → ℝ}
    {Gs : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hGs : Gs = flatScreen n ε q m ε' ρ' η qc t₀ ac ρ v ∘ screen n ε ∘ Mv)
    {A : Boundary C} (hA : A.IsCentred)
    (hshown : IsShownBy (centres (bookWord w) ∘ (bookSchedule w).time) (bookFlips w) S δ ε sc Gs
      (Cell.seamSlot (centres (bookWord w) ∘ (bookSchedule w).time) ε qc t₀ ac ρ v)
      (fun m j => D.obj (m, j)) (fun m => Arrow.mk (D.coupon m)) false
      (fun k => Y (ec.symm (ReshetikhinTuraev.Component.mk w k))) A A)
    {Dg : Diagram A A} (hDg : Dg.figure = hshown.diagram.figure) :
    (Dg.figure ⊔ A.cylinder.map (stretchHeight 1 3)).map
        (boxMap ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 box) =
      (linkFigure P.link Y ⊔
        (straightFigure (centres (bookWord w) ∘ (bookSchedule w).time) (rowTable n) (bookFlips w) S
          (fun m j => D.obj (m, j)) (fun m => Arrow.mk (D.coupon m))
          (((bookLayering w).withHeights hh).colour fun a => D.obj a)).map
            (bookSpot (allLetters n) w (bookSchedule w).time)).map (Φ 1) :=
  IsShownBy.map_boxMap_book (L := allLetters n) P (bookSchedule w) hS
    (fun i => by
      obtain ⟨f, hf, b, hb⟩ := Stages.exists_pair w i
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hf
      exact ⟨⟨k, hk⟩, b, hb⟩)
    (fun j k b hjk h' => ((bookLayering w).withHeights hh).colour_lowerFace _ j k b hjk h')
    (fun j k b hkj _ h' => ((bookLayering w).withHeights hh).colour_upperFace _
      (fun a => (D.obj_mate a _ rfl).symm) j k b hkj h')
    hM hε'₀ hε' hε₀ hεl hεs hl hv₀ hv hcol hΦ hvert hstrand hgerm hbox hτ hec hGs hA hshown
    hDg

end DefectTQFT.SurgeryHQFT.OpenBook.Presentation

end
