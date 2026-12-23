/-
The closed diagrams of a book changed at the seam.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookClosure
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Cut.SeamSlab

/-!
# The closed diagrams of a book changed at the seam

The straight picture of a book is cut out of a slab of times at the seam and a figure of straight
points is put there.  When this figure and the slots are shown in the box by a second diagram, the
diagram of the screen, the second diagram above it and vertical ribbons close up to the moved
braid and the changed picture.

## Main definitions

* `FieldTheoryResults.Orbifold.cutSlab`: a figure of straight points cut off a slab of times.

## Main results

* `FieldTheoryResults.Orbifold.seamFigure_mem`: the changed picture is in the domain of the book points.
* `FieldTheoryResults.Orbifold.exists_seamClosure`: the screen, the isotopy and the closed diagrams.
-/

open Set Filter Function Topology CategoryTheory MonoidalCategory Manifold
open RibbonGraphB hiding boxMap
open scoped ContDiff Topology
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices BookScene IsShownBy
  IsStraightening slope straightFigure straightSupport straightPoint straightDomain toSpace)
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (spot bookSpot seamBoundary seamPoint seamSlope
  slant straightPos flatPage columnShift screenPage)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookLayering bookFlips bookWord rowTable bookSchedule
  allLetters slots PageStrand)

universe w' v' v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {s : BookShears w} {slack : ℝ}
  {C : BookChoices s slack} {Cat : Type u} [Category.{v} Cat]

/-- A figure of straight points without its ribbons at the times strictly between `a` and `b`. -/
def cutSlab (a b : ℝ) (F : Figure Cat) : Figure Cat :=
  ({z ∈ F.1 | z.1.2.2 ∉ Ioo a b}, F.2)

/-- The straight picture cut at the seam with a figure added there is in the domain of the book
points. -/
theorem seamFigure_mem (E : BookScene C) {Q : Type*} [TopologicalSpace Q]
    {q : C(page n × Icc (0 : ℝ) 1, Q)}
    (hq : ∀ x : page n, q (x, 1) = q (pageMonodromy (bookWord w) x, 0))
    {obj : Fin (bookFlips w).length → Fin 4 → Cat} {coupon : Fin (bookFlips w).length → Arrow Cat}
    {col : ℕ → Fin (4 * (n + 1)) → Cat} {t₂ : ℝ} (ht₂ : 0 ≤ t₂) {Z : Set ℂ}
    (hZ : Z ⊆ straightDomain (slots n)) {G : Figure Cat}
    (hG : ∀ p : ℝ × ℝ × ℝ, (∃ z ∈ G.1, z.1 = p) ∨ (∃ r ∈ G.2, ∃ e, r.1 e = p) →
      p.2.2 ∈ Icc t₂ E.margin ∧ straightPoint p ∈ Z) :
    let F' := cutSlab t₂ E.margin (straightFigure (centres (bookWord w) ∘ (bookSchedule w).time)
      (rowTable n) (bookFlips w) C.straighten obj coupon col) ⊔ G
    (∀ z ∈ F'.1, z.1.2.2 ∈ Icc (0 : ℝ) 1 ∧ straightPoint z.1 ∈
      straightDomain (centres (bookWord w) ((bookSchedule w).time z.1.2.2))) ∧
    ∀ r ∈ F'.2, ∀ e, (r.1 e).2.2 ∈ Icc (0 : ℝ) 1 ∧ straightPoint (r.1 e) ∈
      straightDomain (centres (bookWord w) ((bookSchedule w).time (r.1 e).2.2)) := by
  intro F'
  have hP := Cell.straightSupport_mem (bookSchedule w) C.straightening hq (Cell.bookFlips_pos w)
  have hseam : ∀ p : ℝ × ℝ × ℝ, p.2.2 ∈ Icc t₂ E.margin ∧ straightPoint p ∈ Z →
      p.2.2 ∈ Icc (0 : ℝ) 1 ∧ straightPoint p ∈
        straightDomain (centres (bookWord w) ((bookSchedule w).time p.2.2)) := fun p hp => by
    have e := (E.seam_still p.2.2).1 (by linarith [hp.1.2, E.margin_lt, E.seamTime_pos])
    rw [Function.comp_apply] at e
    rw [e]
    exact ⟨⟨ht₂.trans hp.1.1, by linarith [hp.1.2, E.margin_lt_half]⟩, hZ hp.2⟩
  refine ⟨fun z hz => ?_, fun r hr e => ?_⟩
  · rcases hz with hz | hz
    · exact hP _ (Cell.fst_straightFigure_mem (bookSchedule w) obj coupon col z hz.1)
    · exact hseam _ (hG _ (Or.inl ⟨z, hz, rfl⟩))
  · rcases hr with hr | hr
    · exact hP _ (Cell.snd_straightFigure_mem (bookSchedule w) obj coupon col r hr e)
    · exact hseam _ (hG _ (Or.inr ⟨r, hr, e, rfl⟩))

variable [MonoidalCategory Cat] [RightRigidCategory Cat]
  {X : Type v'} [TopologicalSpace X] {x : X} {Gr : Type w'} [Group Gr]
  {φ : FundamentalGroup.Concat X x ≃* Gr}
  {B₀ B₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁} {g : C(V.carrier, X)}
  {t : Fin n → Gr} {d : ReshetikhinTuraev.Component w → Gr}

/-- **The closed diagrams of a book changed at the seam**, one screen and one isotopy for all
colourings of the braid and all figures put in the slab. -/
theorem exists_seamClosure (P : Presentation φ w t d V.orientation g)
    (hB : (𝓡∂ (2 + 1)).boundary V.carrier = ∅) (C : BookChoices s slack)
    {Cs : Fin (bookLayering w).flips → Set (page n)} {hf : ℕ → page n → ℝ}
    (hh : IsHeights (fun j => (bookLayering w).quad j '' innerSquare) Cs hf)
    {e : V.carrier ≃ₜ V.carrier}
    {he : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier}
    (D : ((P.system hh hB).map e he).DualData Cat)
    {Z : Set ℂ} (hZ : IsCompact Z) (hZd : Z ⊆ straightDomain (slots n)) :
    ∃ (ec : Fin P.m ≃ ReshetikhinTuraev.Component w) (E : BookScene C)
      (Φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (m : ℕ) (t₂ : ℝ),
      (∀ k, (Braid.strandPerm w).SameCycle
        (P.base (ec.symm (ReshetikhinTuraev.Component.mk w k))) k) ∧
      IsSupportedFamily univ Φ ∧
      (∃ ε > 0, ∀ i s, ∀ u ∈ Icc (0 : ℝ) ε,
        Φ 1 (linkStrand P.link i s + (0, 0, u)) = Φ 1 (linkStrand P.link i s) + (0, 0, u)) ∧
      t₂ ∈ Ioo (0 : ℝ) E.margin ∧
      ∀ (Y : Fin P.m → Cat) (colS : PageStrand n → Cat),
        (∀ k, colS (.inr k) = Y (ec.symm (ReshetikhinTuraev.Component.mk w k))) →
        ∀ hshown : IsShownBy (centres (bookWord w) ∘ (bookSchedule w).time) (bookFlips w)
          C.straighten C.depth E.margin E.scale E.map E.slot (fun j k => D.obj (j, k))
          (fun j => Arrow.mk (D.coupon j)) false (fun k => colS (.inr k)) (seamBoundary colS)
          (seamBoundary colS),
        ∀ Dg : Diagram (seamBoundary colS) (seamBoundary colS),
        Dg.figure = hshown.diagram.figure →
        ∀ G : Figure Cat, (∀ p : ℝ × ℝ × ℝ,
          (∃ z ∈ G.1, z.1 = p) ∨ (∃ r ∈ G.2, ∃ q, r.1 q = p) →
            p.2.2 ∈ Icc t₂ E.margin ∧ straightPoint p ∈ Z) →
        ∀ Ed : Diagram (seamBoundary colS) (seamBoundary colS),
        Ed.figure = G.map (seamBox E t₂) ⊔ slotLines colS →
        (Dg.figure ⊔ Ed.figure.map (stretchHeight 1 ((1 / 2) ^ m)) ⊔
            (seamBoundary colS).cylinder.map
              (stretchHeight (1 + (1 / 2) ^ m) (3 - (1 / 2) ^ m))).map
              (boxMap ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 E.boxTime) =
          (linkFigure P.link Y ⊔
            (cutSlab t₂ E.margin (straightFigure (centres (bookWord w) ∘ (bookSchedule w).time)
              (rowTable n) (bookFlips w) C.straighten (fun j k => D.obj (j, k))
              (fun j => Arrow.mk (D.coupon j))
              (((bookLayering w).withHeights hh).colour fun a => D.obj a)) ⊔ G).map
                (bookSpot (allLetters n) w (bookSchedule w).time)).map (Φ 1) := by
  obtain ⟨ec, hec⟩ := Cell.exists_componentEquiv P
  obtain ⟨E, Φ, hΦ, hvert, hstrand, hgerm, hroom⟩ :=
    exists_seamScene C (lk := P.link) P.isClosedBraidFrom hZ hZd
  obtain ⟨m, t₂, hS⟩ := exists_isSlab E
  refine ⟨ec, E, Φ, m, t₂, hec, hΦ, hvert, ⟨hS.start_pos, hS.start_lt⟩, fun Y colS hY => ?_⟩
  set hr := bookSchedule w
  set ε := E.margin with hε
  set τ := E.boxTime
  set a : ℝ := (1 / 2) ^ m
  set A : Boundary Cat := seamBoundary colS
  intro hshown Dg hDg G hG Ed hEd
  set F : Figure Cat := straightFigure (centres (bookWord w) ∘ hr.time) (rowTable n) (bookFlips w)
    C.straighten (fun j k => D.obj (j, k)) (fun j => Arrow.mk (D.coupon j))
    (((bookLayering w).withHeights hh).colour fun a => D.obj a)
  have hl := Cell.bookFlips_pos w
  have hF : (0 : ℝ) < (bookFlips w).length := Nat.cast_pos.2 hl
  have hεl : ε ≤ 1 / (10 * (bookFlips w).length) := by
    have e : 1 / (10 * ((bookFlips w).length : ℝ)) =
        8 / 10 * (1 / (8 * (bookFlips w).length)) := by ring
    linarith [E.margin_lt, E.seamTime_le, E.seamTime_pos]
  have hε₀ := E.margin_pos
  have hε2 := E.margin_lt_half
  have ht₂ := hS.start_pos
  have hA : A.IsCentred := Coordinates.seamBoundary_isCentred colS
  have hcol : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Icc (2 * E.seamTime) (1 - 2 * E.seamTime) → ∀ y,
      Coordinates.columnDepth C.point (fun k => Cell.windowTime (bookFlips w).length k.1 0)
        s.slopes C.width C.duration t y = 0 := fun t ht htn y =>
    (Cell.abs_columnDepth_le _ _ C.width_pos C.duration_pos C.duration_le E.seamTime_le
      C.column_le ht y).2 htn
  -- the closed diagram of the book
  have hall : (Dg.figure ⊔ A.cylinder.map (stretchHeight 1 3)).map
      (boxMap ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 τ) =
      (linkFigure P.link Y ⊔ F.map (bookSpot (allLetters n) w hr.time)).map (Φ 1) := by
    have key : ∀ sc : Fin n → Cat,
        sc = (fun k => Y (ec.symm (ReshetikhinTuraev.Component.mk w k))) →
        ∀ h : IsShownBy (centres (bookWord w) ∘ hr.time) (bookFlips w) C.straighten C.depth ε
          E.scale E.map E.slot (fun j k => D.obj (j, k)) (fun j => Arrow.mk (D.coupon j)) false sc
          A A,
        Dg.figure = h.diagram.figure →
        (Dg.figure ⊔ A.cylinder.map (stretchHeight 1 3)).map
            (boxMap ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 τ) =
          (linkFigure P.link Y ⊔ F.map (bookSpot (allLetters n) w hr.time)).map (Φ 1) := by
      rintro _ rfl h hh'
      exact P.map_boxMap_bookDiagram hB C.straightening hh D E.isMoved E.seamTime_pos
        E.seamTime_le_quarter hε₀ hεl E.margin_lt.le hl C.duration_pos C.duration_lt hcol
        hΦ hvert hstrand hgerm E.isBox E.boxTime_eq hec rfl hA h hh'
    exact key _ (funext hY) hshown hDg
  -- the pieces as images of one map
  have hq := Cell.quot_one P (Stages.monodromy_bookWord w)
  have hP := Cell.straightSupport_mem hr C.straightening hq hl
  obtain ⟨hF'₁, hF'₂⟩ := seamFigure_mem E hq (obj := fun j k => D.obj (j, k))
    (coupon := fun j => Arrow.mk (D.coupon j))
    (col := ((bookLayering w).withHeights hh).colour fun a => D.obj a) ht₂.le hZd hG
  obtain ⟨-, -, δ₀, hδ₀, he₀, he₁⟩ := Cell.time_ends hr
  set K : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := Φ 1 ∘ bookSpot (allLetters n) w hr.time with hKdef
  have hpic : (F.map (bookSpot (allLetters n) w hr.time)).map (Φ 1) = F.map K :=
    Coordinates.map_bookSpot P (Stages.contDiff_staircase _ _) hδ₀ he₀ he₁ F
      (fun z hz => hP _ (Cell.fst_straightFigure_mem hr _ _ _ z hz)) hΦ
      (fun z _ => Eventually.of_forall fun _ => rfl) fun _ _ _ => rfl
  have hpic' : ((cutSlab t₂ ε F ⊔ G).map (bookSpot (allLetters n) w hr.time)).map (Φ 1) =
      (cutSlab t₂ ε F).map K ⊔ G.map K :=
    (Coordinates.map_bookSpot P (Stages.contDiff_staircase _ _) hδ₀ he₀ he₁ _ hF'₁ hΦ
      (fun z _ => Eventually.of_forall fun _ => rfl) fun _ _ _ => rfl).trans (Figure.map_sup _ _ _)
  -- the moved strands
  set S' : Fin n → ℝ → ℝ × ℝ × ℝ := fun k t => boxMap ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1
    (fun h => 1 - ε - (1 - 2 * ε) * h) (E.slot k ((1 - ε - t) / (1 - 2 * ε))) with hS'
  have hS'd : ∀ k, Differentiable ℝ (S' k) := fun k => by
    have h₁ : Differentiable ℝ (boxMap ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1
        fun h => 1 - ε - (1 - 2 * ε) * h) := by
      unfold boxMap
      fun_prop
    exact h₁.comp (((Cell.contDiff_seamSlot hr C.duration_pos C.duration_lt k).differentiable
      (by simp)).comp (by fun_prop))
  have hS'eq : ∀ k t, S' k t = spot n (columnShift C.point
      (fun k => Cell.windowTime (bookFlips w).length k.1 0) s.slopes C.width C.duration 1 t
      (slant (straightPos n (centres (bookWord w) (hr.time t) k)))) t := fun k t =>
    Cell.boxMap_seamSlot E.one_sub_pos.ne' hr k t
  have hlink : (linkFigure P.link Y).map (Φ 1) =
      ⨆ k, curveFigureOn (Icc 0 1) (S' k) (fun _ => (0, 0, 1)) 1 (colS (.inr k)) := by
    rw [Coordinates.map_linkFigure P.isClosedBraidFrom hΦ hvert hS'd
      (fun k t ht => (hstrand k t ht).trans (hS'eq k t).symm) hec Y]
    exact iSup_congr fun k => by rw [hY k]
  have hseam' : ∀ k, ∀ t ∈ Icc t₂ ε, S' k t = spot n (seamPoint n (.inr k)) t := fun k t ht => by
    have hts : |t| ≤ E.seamTime / 2 := by
      rw [abs_of_pos (ht₂.trans_le ht.1)]
      linarith [ht.2, E.margin_lt]
    have hc := (E.seam_still t).1 (by linarith [ht.2, E.margin_lt, E.seamTime_pos])
    rw [Function.comp_apply] at hc
    rw [hS'eq, hc]
    refine congrArg (fun u => spot n u t) (Complex.ext rfl ?_)
    have h0 : |t - ((0 : ℤ) : ℝ)| < 2 * E.seamTime := by
      rw [Int.cast_zero, sub_zero]
      linarith [E.seamTime_pos]
    simp [columnShift, (E.depth_le t _).2 ⟨0, h0⟩, seamPoint, Stages.restPath]
  -- the second diagram
  have hEd' : (Ed.figure.map (stretchHeight 1 a)).map (boxMap ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 τ) =
      G.map K ⊔ ⨆ k, curveFigureOn (Icc t₂ ε) (S' k) (fun _ => (0, 0, 1)) 1 (colS (.inr k)) := by
    rw [hEd, Figure.map_sup, Figure.map_sup, map_seamBox E.isBox hS G (K := K) fun p hp =>
        ⟨(hG p hp).1, hroom p (hG p hp).2 ⟨ht₂.le.trans (hG p hp).1.1, (hG p hp).1.2⟩⟩,
      map_slotLines E.isBox hS hS'd hseam' colS]
  -- the vertical ribbons on both sides of the slab
  have hsplit : A.cylinder.map (stretchHeight 1 a) ⊔
      A.cylinder.map (stretchHeight (1 + a) (3 - a)) = A.cylinder.map (stretchHeight 1 3) := by
    rw [map_stretchHeight_cylinder A 1 hS.pos,
      map_stretchHeight_cylinder A (1 + a) (b := 3 - a) (by linarith [hS.le_one]),
      map_stretchHeight_cylinder A 1 three_pos]
    refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (union_empty _)
    · rintro (⟨p, hp, u, hu, rest⟩ | ⟨p, hp, u, hu, rest⟩)
      · exact ⟨p, hp, u, ⟨hu.1, by linarith [hu.2, hS.le_one]⟩, rest⟩
      · exact ⟨p, hp, u, ⟨by linarith [hu.1, hS.pos], by linarith [hu.2]⟩, rest⟩
    · rintro ⟨p, hp, u, hu, rest⟩
      rcases le_total u (1 + a) with h | h
      · exact Or.inl ⟨p, hp, u, ⟨hu.1, h⟩, rest⟩
      · exact Or.inr ⟨p, hp, u, ⟨h, by linarith [hu.2]⟩, rest⟩
  have hall' : Dg.figure.map (boxMap ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 τ) ⊔
      ((A.cylinder.map (stretchHeight 1 a)).map (boxMap ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 τ) ⊔
        (A.cylinder.map (stretchHeight (1 + a) (3 - a))).map
          (boxMap ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 τ)) =
      (linkFigure P.link Y).map (Φ 1) ⊔ F.map K := by
    rw [← Figure.map_sup (boxMap _ _ _ τ), hsplit, ← Figure.map_sup, hall, Figure.map_sup, hpic]
  rw [Figure.map_sup, Figure.map_sup, hEd', Figure.map_sup, hpic']
  -- the times
  obtain ⟨b, hb, hτ⟩ : ∃ b > 0, ∀ h ∈ Ioo (-b) (1 + b), τ h = 1 - ε - (1 - 2 * ε) * h :=
    E.boxTime_eq
  have hτanti : StrictAnti τ := strictAnti_of_deriv_neg E.isBox.deriv_neg
  have hτ0 : τ 0 = 1 - ε := by rw [hτ 0 ⟨by linarith, by linarith⟩]; ring
  have hτ1 : τ 1 = ε := by rw [hτ 1 ⟨by linarith, by linarith⟩]; ring
  have hτa : τ (1 + a) = t₂ := by
    have h := (hS.eq 1 ⟨zero_le_one, le_rfl⟩).self_of_nhds
    rw [mul_one, mul_one, sub_sub_cancel] at h
    exact h
  have hτ4 : τ 4 = -ε := by
    have h := E.isBox.add_four 0
    rw [zero_add] at h
    linarith
  have hre : ∀ q : ℝ × ℝ × ℝ, q.2.1 ∈ Ioo (0 : ℝ) 1 → (screenPage n q).re < n := fun q hq => by
    simp only [screenPage, mid]
    linarith [hq.2, (n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hboxP : ∀ (q : ℝ × ℝ × ℝ), q.2.1 ∈ Ioo (0 : ℝ) 1 → ε - 1 ≤ τ q.2.2 → τ q.2.2 ≤ 1 →
      τ q.2.2 ∉ Ioo t₂ ε →
      IsOffSlab t₂ ε (boxMap ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 τ q) := fun q hq h₀ h₁ h₂ => by
    rw [Coordinates.boxMap_eq_spot]
    exact isOffSlab_of_notMem ht₂.le (hre q hq) h₀ h₁ h₂
  refine figure_exchange (P := IsOffSlab t₂ ε) hall' ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hsq, h0, h1⟩ := Dg.mem_openSquare_and_mem_Icc_of_mem_support
      (Dg.fst_mem_support_of_mem_figure hz)
    have h₁ : ε ≤ τ z.1.2.2 := hτ1 ▸ hτanti.antitone h1
    have h₂ : τ z.1.2.2 ≤ 1 - ε := hτ0 ▸ hτanti.antitone h0
    exact hboxP _ hsq.2 (by linarith) (by linarith) fun h => by linarith [h.2]
  · rw [map_stretchHeight_cylinder A (1 + a) (b := 3 - a) (by linarith [hS.le_one])]
    rintro _ ⟨_, ⟨p, hp, u, hu, x, -, y, -, w, rfl⟩, rfl⟩
    have h₁ : τ u ≤ t₂ := hτa ▸ hτanti.antitone hu.1
    have h₂ : -ε ≤ τ u := hτ4 ▸ hτanti.antitone (by linarith [hu.2])
    exact hboxP _ (A.mem_openSquare p hp).2 (by show ε - 1 ≤ τ u; linarith)
      (by show τ u ≤ 1; linarith [hS.start_lt]) fun h => by
        have : t₂ < τ u := h.1
        linarith
  · rw [map_stretchHeight_cylinder A 1 hS.pos]
    rintro _ ⟨_, ⟨p, hp, u, hu, x, hx, y, hy, w, rfl⟩, rfl⟩ hoff
    rcases hu.1.eq_or_lt with rfl | hu₁
    · refine Or.inl ⟨_, ?_, rfl⟩
      obtain ⟨δ, hδ, -, -, -, -, hcollar, -⟩ := Dg.exists_collar
      exact hcollar _ ⟨p, hp, 1, ⟨zero_le_one, le_rfl⟩, x, hx, y, hy, w, rfl⟩
        (by show 1 - δ ≤ (1 : ℝ); linarith)
    rcases hu.2.eq_or_lt with rfl | hu₂
    · refine Or.inr ⟨_, ?_, rfl⟩
      rw [map_stretchHeight_cylinder A (1 + a) (b := 3 - a) (by linarith [hS.le_one])]
      exact ⟨p, hp, 1 + a, ⟨le_rfl, by linarith [hS.le_one]⟩, x, hx, y, hy, w, rfl⟩
    · exfalso
      simp only [Coordinates.boxMap_eq_spot] at hoff
      have h := (isOffSlab_spot_iff (hre _ (A.mem_openSquare p hp).2) _).1 hoff 0
      rw [Int.cast_zero, add_zero] at h
      exact h ⟨hτa ▸ hτanti hu₂, hτ1 ▸ hτanti hu₁⟩
  · have hcut : ∀ z ∈ F.1, (IsOffSlab t₂ ε (K z.1) ↔ z.1.2.2 ∉ Ioo t₂ ε) := fun z hz => by
      have hzP := Cell.fst_straightFigure_mem hr _ _ _ z hz
      have htz := (hP _ hzP).1
      have hu : (flatPage (fun i => seamPoint n (.inl i)) (seamSlope n) E.seamTime E.seamRoom
          E.saturation C.point (fun k => Cell.windowTime (bookFlips w).length k.1 0) s.slopes
          C.width C.duration (E.moves z.1).2.2
          (slant (straightPos n (straightPoint (E.moves z.1))))).re < n := by
        have e := Coordinates.screenPage_flatScreen n ε (fun i => seamPoint n (.inl i))
          (seamSlope n) E.seamTime E.seamRoom E.saturation C.point
          (fun k => Cell.windowTime (bookFlips w).length k.1 0) s.slopes C.width C.duration
          (Coordinates.screen n ε (E.moves z.1))
        rw [Coordinates.screenTime_screen n E.one_sub_pos.ne', Coordinates.screenPage_screen] at e
        exact e ▸ hre _ (E.map_mem hzP htz).2.1
      rw [show K z.1 = _ from (hgerm _ hzP).self_of_nhds, isOffSlab_spot_iff hu]
      by_cases hin : z.1.2.2 ∈ Icc ε (1 - ε)
      · obtain ⟨m₀, m₁⟩ := (E.isMoved.time_mem E.margin_le hzP).1 hin
        refine iff_of_true (fun j hj => ?_) fun h => by linarith [hin.1, h.2]
        rcases lt_trichotomy j 0 with h | rfl | h
        · have : (j : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
          linarith [hj.1]
        · linarith [hj.2, (Int.cast_zero : ((0 : ℤ) : ℝ) = 0)]
        · have : (1 : ℝ) ≤ j := by exact_mod_cast h
          linarith [hj.2]
      · have hend : ((bookFlips w).length : ℝ) * z.1.2.2 < 9 / 20 ∨
            ((bookFlips w).length : ℝ) - 9 / 20 < (bookFlips w).length * z.1.2.2 := by
          have hb' : ((bookFlips w).length : ℝ) * ε ≤ 1 / 10 := by
            have h := hεl
            rw [le_div_iff₀ (by positivity)] at h
            linarith
          rcases not_and_or.1 hin with h | h <;> push Not at h
          · exact Or.inl (by nlinarith [htz.1])
          · exact Or.inr (by nlinarith [htz.2])
        rw [(E.isMoved.eventually_end hzP hend).self_of_nhds]
        refine ⟨fun h => ?_, fun h j hj => ?_⟩
        · simpa using h 0
        · rcases lt_trichotomy j 0 with hj' | rfl | hj'
          · have : (j : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hj'
            have h1 : z.1.2.2 ≤ 1 := htz.2
            exact absurd hj.1 (by show ¬t₂ < z.1.2.2 + j; linarith)
          · exact h (by simpa using hj)
          · have : (1 : ℝ) ≤ j := by exact_mod_cast hj'
            have h0 : 0 ≤ z.1.2.2 := htz.1
            exact absurd hj.2 (by show ¬z.1.2.2 + j < ε; linarith)
    refine Set.ext fun z => ⟨?_, ?_⟩
    · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, (hcut y hy).2 hy'⟩
    · rintro ⟨⟨y, hy, rfl⟩, hy'⟩
      exact ⟨y, ⟨hy, (hcut y hy).1 hy'⟩, rfl⟩
  · rw [hlink]
    simp only [Prod.fst_iSup, iSup_eq_iUnion]
    exact iUnion_mono fun k => fun z ⟨t, ht, hz⟩ =>
      ⟨t, ⟨ht₂.le.trans ht.1, by linarith [ht.2]⟩, hz⟩
  · rw [hlink]
    simp only [Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion]
    rintro _ ⟨k, t, ht, a, ha, b, hb, c, rfl⟩ hoff
    refine ⟨k, t, ?_, a, ha, b, hb, c, rfl⟩
    by_contra hcon
    apply hoff
    show IsOffSlab t₂ ε (S' k t)
    rw [hS'eq]
    refine isOffSlab_of_notMem ht₂.le ?_ (by linarith [ht.1]) ht.2 fun h => hcon ⟨h.1.le, h.2.le⟩
    have hz : centres (bookWord w) (hr.time t) k ∈ Coordinates.openHexagon n :=
      Coordinates.mem_openHexagon_of_near (Model.isCentres_strand (bookWord w) (hr.time t)) (k := k)
        (by
          show ‖centres (bookWord w) (hr.time t) k - centres (bookWord w) (hr.time t) k‖ ≤ 1 / 10
          simp)
    have h := (abs_le.1 (Coordinates.abs_slanted_le hz (r := 1) ⟨zero_le_one, le_rfl⟩).1).2
    rw [mid] at h
    simp only [columnShift, slant, Complex.add_re, Complex.ofReal_re]
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  · exact image_eq_empty.2 (by rw [map_stretchHeight_cylinder A 1 hS.pos])
  · exact image_eq_empty.2
      (by rw [map_stretchHeight_cylinder A (1 + a) (b := 3 - a) (by linarith [hS.le_one])])
  · rw [hlink]
    simp [Prod.snd_iSup]
  · simp [Prod.snd_iSup]

end FieldTheoryResults.Orbifold

end
