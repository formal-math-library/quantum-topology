/-
The surgery invariant of a figure at the seam of a marked presentation.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.SlotScreen
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Cut.SeamSlab
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Cut.StackedClosure

/-!
# The invariant of a figure at the seam

A figure of straight points is put in a slab of times at the seam of the book of a presentation,
and nothing else.  When for every colouring of the braid a diagram over the slots shows this
figure with the slots, the surgery invariant of the figure is the surgery sum of the traces of
the braid on the slots followed by the values of these diagrams.

## Main definitions

* `FieldTheoryResults.Orbifold.slotColours`: the duals of the colours of the components, at the slots.

## Main results

* `FieldTheoryResults.Orbifold.isGraphInvariant_slotClosure`: the invariant, on a given screen.
* `FieldTheoryResults.Orbifold.exists_isGraphInvariant_slotClosure`: the invariant.
-/

open Set Filter Topology CategoryTheory MonoidalCategory TensorCat DGGPR Manifold
open RibbonGraphB hiding boxMap
open DefectTQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Model (centres)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookFlips bookWord bookSchedule allLetters slots)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices BookScene straightPoint
  straightDomain bookChart)
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (spot bookSpot straightPos columnShift slant
  flatPage seamPoint seamSlope)
open ReshetikhinTuraev (Component)
open scoped ContDiff Topology

universe w' v' v u

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- A slot and the slot whose strand ends at it lie on the same component. -/
theorem mk_strandPerm_symm {n : ℕ} (w : List (Fin (n - 1) × Bool)) (k : Fin n) :
    Component.mk w ((Braid.strandPerm w).symm k) = Component.mk w k := by
  rw [← Component.mk_strandPerm w ((Braid.strandPerm w).symm k), Equiv.apply_symm_apply]

section Colours

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {n m : ℕ}
  {w : List (Fin (n - 1) × Bool)}

/-- The duals of the colours of the components, at the slots. -/
def slotColours (ec : Fin m ≃ Component w) (Y : Fin m → C) (k : Fin n) : C :=
  (Y (ec.symm (Component.mk w k)))ᘁ

/-- The colours at the slots do not change along the braid. -/
theorem slotColours_symm (ec : Fin m ≃ Component w) (Y : Fin m → C) :
    (fun k => slotColours ec Y ((Braid.strandPerm w).symm k)) = slotColours ec Y :=
  funext fun k => congrArg (fun c => (Y (ec.symm c))ᘁ) (mk_strandPerm_symm w k)

end Colours

variable {Y : Type v'} [TopologicalSpace Y] {y : Y} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat Y y ≃* G}
  {B₀ B₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁} {g : C(V.carrier, Y)}
  {n : ℕ} {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : Component w → G}
  {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D₀ : k}
  {s : BookShears w} {slack : ℝ} {Ch : BookChoices s slack}

/-- **The invariant of a figure at the seam, on a given screen**: the surgery factor times the
sum over simple objects at the components of their dimensions and the trace of the braid on the
slots followed by the inserted diagram. -/
theorem isGraphInvariant_slotClosure (hθ : IsModular k θ) (hD₀ : D₀ ^ 2 = premodularDim k θ)
    [Fintype (TensorCat.SimpleClass C)] (P : Presentation φ w t d V.orientation g)
    (ec : Fin P.m ≃ Component w)
    (hec : ∀ i, (Braid.strandPerm w).SameCycle (P.base (ec.symm (Component.mk w i))) i)
    (E : BookScene Ch) {Φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : IsSupportedFamily univ Φ)
    (hvert : ∃ δ > 0, ∀ i s, ∀ u ∈ Icc (0 : ℝ) δ,
      Φ 1 (linkStrand P.link i s + (0, 0, u)) = Φ 1 (linkStrand P.link i s) + (0, 0, u))
    (hstrand : ∀ i : Fin n, ∀ r ∈ Icc (0 : ℝ) 1,
      Φ 1 (spot n (Braid.strand w i (w.length * r)) r) = spot n (columnShift Ch.point
        (fun j => Cell.windowTime (bookFlips w).length j.1 0) s.slopes Ch.width Ch.duration 1 r
        (slant (straightPos n (centres (bookWord w) ((bookSchedule w).time r) i)))) r)
    {Z : Set ℂ} (hZd : Z ⊆ straightDomain (slots n))
    (hroom : ∀ p : ℝ × ℝ × ℝ, straightPoint p ∈ Z → p.2.2 ∈ Icc (0 : ℝ) E.margin →
      ∀ᶠ x in 𝓝 p, Φ 1 (bookSpot (allLetters n) w (bookSchedule w).time x) =
        spot n (flatPage (fun i => seamPoint n (.inl i)) (seamSlope n) E.seamTime E.seamRoom
          E.saturation Ch.point (fun j => Cell.windowTime (bookFlips w).length j.1 0) s.slopes
          Ch.width Ch.duration x.2.2 (slant (straightPos n (straightPoint x)))) x.2.2)
    {m : ℕ} {t₂ : ℝ} (hS : IsSlab E E.boxTime ((1 / 2) ^ m) t₂)
    (F₀ : Figure C) (hF₀ : ∀ p : ℝ × ℝ × ℝ,
      (∃ z ∈ F₀.1, z.1 = p) ∨ (∃ r ∈ F₀.2, ∃ q, r.1 q = p) →
        p.2.2 ∈ Icc t₂ E.margin ∧ straightPoint p ∈ Z)
    (T : InManifold C V.orientation)
    (hT : T.figure = Figure.image (𝓡∂ (2 + 1))
      (bookChart P.quot (bookWord w) (bookSchedule w).time) F₀)
    (Ed : ∀ col : Fin P.m → TensorCat.SimpleClass C,
      Diagram (slotBoundary fun i => (col (ec.symm (Component.mk w i))).out)
        (slotBoundary fun i => (col (ec.symm (Component.mk w i))).out))
    (hEd : ∀ col, (Ed col).figure = F₀.map (seamBox E t₂) ⊔
      (slotBoundary fun i => (col (ec.symm (Component.mk w i))).out).cylinder) :
    ReshetikhinTuraev.IsGraphInvariant k θ D₀ T 0
      (ReshetikhinTuraev.surgeryFactor k θ D₀
          (ReshetikhinTuraev.braidClosureValue.signature w) P.m *
        ∑ col : Fin P.m → TensorCat.SimpleClass C, (∏ j, ribbonScalarDim k θ (col j).out) *
          endScalar k (ribbonTrace θ
            (eqToHom (congrArg slotsObj (slotColours_symm ec fun j => (col j).out)).symm ≫
              slotBraid w (slotColours ec fun j => (col j).out) ≫
              (slotBoundaryIso fun i => (col (ec.symm (Component.mk w i))).out).inv ≫
              (Ed col).presentedVal hθ.1.2 (slotBoundary_isCentred _) (slotBoundary_isCentred _) ≫
              (slotBoundaryIso fun i => (col (ec.symm (Component.mk w i))).out).hom))) := by
  classical
  let a := fun (col : Fin P.m → TensorCat.SimpleClass C) (i : Fin n) =>
    (col (ec.symm (Component.mk w i))).out
  have ha : ∀ col i, a col (Braid.strandPerm w i) = a col i := fun col i =>
    congrArg (fun c => (col (ec.symm c)).out) (Component.mk_strandPerm w i)
  choose D hfig hval using fun col => exists_slotDiagram hθ.1.2 E (a col)
    (slotColours_symm ec fun j => (col j).out) (ha col)
  -- the figure in the book
  have hq := Cell.quot_one P (Stages.monodromy_bookWord w)
  have hseam : ∀ p : ℝ × ℝ × ℝ, p.2.2 ∈ Icc t₂ E.margin ∧ straightPoint p ∈ Z →
      p.2.2 ∈ Icc (0 : ℝ) 1 ∧ straightPoint p ∈
        straightDomain (centres (bookWord w) ((bookSchedule w).time p.2.2)) := fun p hp => by
    have e := (E.seam_still p.2.2).1 (by linarith [hp.1.2, E.margin_lt, E.seamTime_pos])
    rw [Function.comp_apply] at e
    rw [e]
    exact ⟨⟨hS.start_pos.le.trans hp.1.1, by linarith [hp.1.2, E.margin_lt_half]⟩, hZd hp.2⟩
  have hF₁ : ∀ z ∈ F₀.1, z.1.2.2 ∈ Icc (0 : ℝ) 1 ∧ straightPoint z.1 ∈
      straightDomain (centres (bookWord w) ((bookSchedule w).time z.1.2.2)) := fun z hz =>
    hseam _ (hF₀ _ (.inl ⟨z, hz, rfl⟩))
  have hF₂ : ∀ r ∈ F₀.2, ∀ q, (r.1 q).2.2 ∈ Icc (0 : ℝ) 1 ∧ straightPoint (r.1 q) ∈
      straightDomain (centres (bookWord w) ((bookSchedule w).time (r.1 q).2.2)) := fun r hr q =>
    hseam _ (hF₀ _ (.inr ⟨r, hr, q, rfl⟩))
  obtain ⟨-, -, ε, hε, h₀, h₁⟩ := Cell.time_ends (bookSchedule w)
  have hσ : ContDiff ℝ ∞ (bookSchedule w).time := Stages.contDiff_staircase _ _
  set K : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := Φ 1 ∘ bookSpot (allLetters n) w (bookSchedule w).time
  have hK : (F₀.map (bookSpot (allLetters n) w (bookSchedule w).time)).map (Φ 1) = F₀.map K :=
    Coordinates.map_bookSpot P hσ hε h₀ h₁ F₀ hF₁ hΦ
      (fun z _ => Eventually.of_forall fun _ => rfl) fun _ _ _ => rfl
  -- the closed diagrams
  have hclose : ∀ col, ((D col).figure ⊔ (Ed col).figure.map (stretchHeight 1 ((1 / 2) ^ m)) ⊔
      (slotBoundary (a col)).cylinder.map
        (stretchHeight (1 + (1 / 2) ^ m) (3 - (1 / 2) ^ m))).map
        (boxMap ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 E.boxTime) =
      (linkFigure P.link (fun j => (col j).out) ⊔
        F₀.map (bookSpot (allLetters n) w (bookSchedule w).time)).map (Φ 1) := fun col => by
    have hcyl := cylinder_stretchHeight_sup (A := slotBoundary (a col)) 1 hS.pos
      (c := 3 - (1 / 2) ^ m) (by linarith [hS.le_one])
    rw [show (1 / 2 : ℝ) ^ m + (3 - (1 / 2) ^ m) = 3 by ring] at hcyl
    have hbox := map_seamBox E.isBox hS F₀ (K := K) fun p hp =>
      ⟨(hF₀ p hp).1, hroom p (hF₀ p hp).2
        ⟨hS.start_pos.le.trans (hF₀ p hp).1.1, (hF₀ p hp).1.2⟩⟩
    have hlink := map_boxMap_slotDiagram E P.isClosedBraidFrom hΦ hvert hstrand hec
      (fun j => (col j).out) (a := a col) (fun _ => rfl) (ha col) (hfig col)
    rw [hEd col, Figure.map_sup (stretchHeight 1 ((1 / 2) ^ m)), sup_assoc, sup_assoc,
      show (slotBoundary (a col)).cylinder.map (stretchHeight 1 ((1 / 2) ^ m)) ⊔
        (slotBoundary (a col)).cylinder.map
          (stretchHeight (1 + (1 / 2) ^ m) (3 - (1 / 2) ^ m)) =
        (slotBoundary (a col)).cylinder.map (stretchHeight 1 3) from hcyl,
      sup_left_comm, Figure.map_sup, hbox, hlink, Figure.map_sup, hK, sup_comm]
  have hinv := isGraphInvariant_slabClosure hθ hD₀ P T _
    (Coordinates.fst_bookSpot_ne_linkStrand P hσ hε h₀ h₁ _ hF₁)
    (Coordinates.snd_bookSpot_ne_linkStrand P hσ hε h₀ h₁ _ hF₂)
    (hT.trans (Coordinates.image_bookSpot P hσ hε h₀ h₁ _ hF₁ hF₂).symm) hΦ hvert E.isBox
    (fun col => slotBoundary (a col)) (fun col => slotBoundary_isCentred (a col)) D Ed m hclose
  convert hinv using 5 with col
  set X := eqToHom (congrArg slotsObj (slotColours_symm ec fun j => (col j).out)).symm ≫
    slotBraid w (slotColours ec fun j => (col j).out) ≫ (slotBoundaryIso (a col)).inv ≫
    (Ed col).presentedVal hθ.1.2 (slotBoundary_isCentred _) (slotBoundary_isCentred _) ≫
    (slotBoundaryIso (a col)).hom with hX
  refine Eq.trans (show _ = ribbonTrace θ X from rfl) ?_
  refine ((TensorCat.ribbonTrace_conj θ (slotBoundaryIso (a col)).symm X).symm.trans
    (congrArg (fun f => ribbonTrace θ f) ?_))
  rw [hval col, hX]
  have key : ∀ {W S T' : C} (i : W ≅ S) (e : S ⟶ T') (B : T' ⟶ S) (q : W ⟶ W),
      i.hom ≫ (e ≫ B ≫ i.inv ≫ q ≫ i.hom) ≫ i.inv = (i.hom ≫ e ≫ B ≫ i.inv) ≫ q :=
    fun i e B q => by simp
  exact key (slotBoundaryIso (a col)) _ _ _

/-- **The invariant of a figure at the seam of a presentation**, one screen for all figures and
all colourings of the braid. -/
theorem exists_isGraphInvariant_slotClosure (hθ : IsModular k θ)
    (hD₀ : D₀ ^ 2 = premodularDim k θ) [Fintype (TensorCat.SimpleClass C)]
    (P : Presentation φ w t d V.orientation g) (Ch : BookChoices s slack)
    {Z : Set ℂ} (hZ : IsCompact Z) (hZd : Z ⊆ straightDomain (slots n)) :
    ∃ (ec : Fin P.m ≃ Component w) (E : BookScene Ch) (t₂ : ℝ),
      (∀ i, (Braid.strandPerm w).SameCycle (P.base (ec.symm (Component.mk w i))) i) ∧
      t₂ ∈ Ioo (0 : ℝ) E.margin ∧
      ∀ F₀ : Figure C, (∀ p : ℝ × ℝ × ℝ,
          (∃ z ∈ F₀.1, z.1 = p) ∨ (∃ r ∈ F₀.2, ∃ q, r.1 q = p) →
            p.2.2 ∈ Icc t₂ E.margin ∧ straightPoint p ∈ Z) →
      ∀ T : InManifold C V.orientation,
        T.figure = Figure.image (𝓡∂ (2 + 1))
          (bookChart P.quot (bookWord w) (bookSchedule w).time) F₀ →
      ∀ Ed : (col : Fin P.m → TensorCat.SimpleClass C) →
          Diagram (slotBoundary fun i => (col (ec.symm (Component.mk w i))).out)
            (slotBoundary fun i => (col (ec.symm (Component.mk w i))).out),
        (∀ col, (Ed col).figure = F₀.map (seamBox E t₂) ⊔
          (slotBoundary fun i => (col (ec.symm (Component.mk w i))).out).cylinder) →
        ReshetikhinTuraev.IsGraphInvariant k θ D₀ T 0
          (ReshetikhinTuraev.surgeryFactor k θ D₀
              (ReshetikhinTuraev.braidClosureValue.signature w) P.m *
            ∑ col : Fin P.m → TensorCat.SimpleClass C, (∏ j, ribbonScalarDim k θ (col j).out) *
              endScalar k (ribbonTrace θ
                (eqToHom (congrArg slotsObj
                    (slotColours_symm ec fun j => (col j).out)).symm ≫
                  slotBraid w (slotColours ec fun j => (col j).out) ≫
                  (slotBoundaryIso fun i => (col (ec.symm (Component.mk w i))).out).inv ≫
                  (Ed col).presentedVal hθ.1.2 (slotBoundary_isCentred _)
                    (slotBoundary_isCentred _) ≫
                  (slotBoundaryIso fun i => (col (ec.symm (Component.mk w i))).out).hom))) := by
  obtain ⟨ec, hec⟩ := Cell.exists_componentEquiv P
  obtain ⟨E, Φ, hΦ, hvert, hstrand, -, hroom⟩ :=
    exists_seamScene Ch (lk := P.link) P.isClosedBraidFrom hZ hZd
  obtain ⟨m, t₂, hS⟩ := exists_isSlab E
  exact ⟨ec, E, t₂, hec, ⟨hS.start_pos, hS.start_lt⟩, fun F₀ hF₀ T hT Ed hEd =>
    isGraphInvariant_slotClosure hθ hD₀ P ec hec E hΦ hvert hstrand hZd hroom hS F₀ hF₀ T hT Ed
      hEd⟩

end FieldTheoryResults.Orbifold

end
