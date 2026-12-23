/-
Checkerboard colourings of connected drawn diagrams.
-/
import Canon.Lemmas.Diagram.CheckerboardRegions.Corners
import Canon.Lemmas.Diagram.PresentsConnected
import Canon.Lemmas.FurtherProofs.HaydenSundberg.SectorRegions
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.Sides

/-!
# Checkerboard colourings of connected diagrams

Every plane diagram has a checkerboard colouring of its regions.  If the diagram is connected and
has a crossing, then the checkerboard colourings of its regions are those of its code.

## Main results

* `Diagram.PlaneDiagram.exists_isCheckerboardColouring`: checkerboard colourings exist.
* `Diagram.PD.exists_isCheckerboardColouring_of_isConnected`: connected diagrams.
-/

open Set Filter ComplexCurve Diagram.RawPD.ComplexDrawing
open FurtherProofs.SingularCube FurtherProofs.HaydenSundberg
open scoped Topology

noncomputable section

namespace Diagram

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k}

/-- **Every plane diagram has a checkerboard colouring.** -/
theorem PlaneDiagram.exists_isCheckerboardColouring (D : PlaneDiagram k) :
    ∃ f, D.IsCheckerboardColouring f := by
  obtain ⟨f, h1, h2⟩ := exists_colouring D
  have hf : IsColouring D f := ⟨h1, h2⟩
  refine ⟨f, fun x y hy => ?_, fun i t ht => ?_⟩
  · refine isPreconnected_connectedComponentIn.constant (Y := Bool) (f := f) (fun z hz => ?_) hy
      (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨y, hy⟩))
    have hoff : ∀ i t, D i t ≠ z := fun i t e =>
      connectedComponentIn_subset _ _ hz (mem_iUnion.2 ⟨i, t, e⟩)
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, nhds_discrete Bool, tendsto_pure]
    exact hf.eventually_eq hoff
  · obtain ⟨ε, hε, h⟩ := exists_band D (j := i) (s₀ := t) fun j s e => by
      by_contra hne
      exact ht ⟨j, i, s, t, e, rfl, hne⟩
    filter_upwards [Ioo_mem_nhdsGT hε] with r hr
    have h3 := (hf.band (h t · (by rw [sub_self, abs_zero]; exact hε)) hr.1 hr.2 hr.1 hr.2).2.2
    rw [sub_eq_add_neg, ← neg_smul] at h3
    exact Bool.eq_not.2 h3

/-- The opposite colours on the regions of a plane diagram. -/
theorem PlaneDiagram.IsCheckerboardColouring.not {f : EuclideanSpace ℝ (Fin 2) → Bool}
    (h : D.IsCheckerboardColouring f) : D.IsCheckerboardColouring fun x => !f x :=
  ⟨fun x y hy => congrArg (!·) (h.1 x y hy),
    fun i t ht => (h.2 i t ht).mono fun _ hr => congrArg (!·) hr⟩

namespace PD

variable {comp : P.Dart → Fin k} {par : P.Dart → ℝ} {χ χ' : P.Dart → Bool}

/-- The opposite colours at the corners. -/
theorem IsCornerColouring.not {f : EuclideanSpace ℝ (Fin 2) → Bool}
    (h : P.IsCornerColouring o D comp par f χ) :
    P.IsCornerColouring o D comp par (fun x => !f x) fun d => !χ d :=
  fun d => (h d).mono fun _ ha => ha.mono fun _ hr => congrArg (!·) hr

/-- Two checkerboard colourings of a code that agree at one corner agree on its piece. -/
theorem IsCheckerboardColouring.eq_of_reachable (h : P.IsCheckerboardColouring χ)
    (h' : P.IsCheckerboardColouring χ') {d d' : P.Dart}
    (hd : Relation.ReflTransGen P.Adj d.1 d'.1) (he : χ d = χ' d) : χ d' = χ' d' := by
  have key : ∀ g g' : ZMod 4 → Bool, (∀ j, g (j + 1) = !g j) → (∀ j, g' (j + 1) = !g' j) →
      ∀ i j, g i = g' i → g j = g' j := by decide
  have hcr : ∀ c i j, χ (c, i) = χ' (c, i) → χ (c, j) = χ' (c, j) := fun c =>
    key (fun j => χ (c, j)) (fun j => χ' (c, j)) (fun j => P.checkerboard_rot h.1 h.2 (c, j))
      fun j => P.checkerboard_rot h'.1 h'.2 (c, j)
  obtain ⟨c, i⟩ := d
  obtain ⟨c', j⟩ := d'
  change Relation.ReflTransGen P.Adj c c' at hd
  induction hd generalizing j with
  | refl => exact hcr c i j he
  | @tail b c' _ hbc ih =>
    obtain ⟨l, rfl⟩ := hbc
    refine hcr _ (P.edge (b, l)).2 j ?_
    exact (h.2 (b, l)).trans ((congrArg (!·) (ih l)).trans (h'.2 (b, l)).symm)

/-- **On a connected diagram the checkerboard colourings of the code are those of the regions.** -/
theorem exists_isCheckerboardColouring_of_isConnected (h : P.IsMarking o D comp par)
    (hD : IsConnected (⋃ i, range (D i))) (hne : D.crossings.Nonempty)
    (hχ : P.IsCheckerboardColouring χ) :
    ∃ f, (D.IsCheckerboardColouring f ∧ P.IsCornerColouring o D comp par f χ) ∧
      ∀ g, D.IsCheckerboardColouring g → P.IsCornerColouring o D comp par g χ →
        EqOn g f (⋃ i, range (D i))ᶜ := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨c, -, -⟩ := h.2.2.2.2.1.surjOn hp
  have h1 := h.numPieces_add_loops_eq_one_iff.2 hD
  have h2 : 0 < P.numPieces := P.numPieces_pos_iff.2 c.pos
  have hpieces : P.numPieces = 1 := by omega
  have hloops : P.loops = 0 := by omega
  obtain ⟨f, hf, hfχ⟩ : ∃ f, D.IsCheckerboardColouring f ∧
      P.IsCornerColouring o D comp par f χ := by
    obtain ⟨f, hf⟩ := D.exists_isCheckerboardColouring
    obtain ⟨χ', hχ', hc, -⟩ := exists_arcColour h hf
    have hreach := fun d : P.Dart => P.reachable_of_numPieces_eq_one hpieces c d.1
    by_cases e : χ' (c, 0) = χ (c, 0)
    · exact ⟨f, hf, (funext fun d => hχ'.eq_of_reachable hχ (hreach d) e : χ' = χ) ▸ hc⟩
    · obtain ⟨χ'', hχ'', hc'', -⟩ := exists_arcColour h hf.not
      rw [hc''.unique hc.not] at hχ''
      exact ⟨_, hf.not, (funext fun d => hχ''.eq_of_reachable hχ (hreach d)
        (Bool.not_eq.2 e) : (fun d => !χ' d) = χ) ▸ hc.not⟩
  refine ⟨f, ⟨hf, hfχ⟩, fun g hg hgχ x hx => ?_⟩
  obtain ⟨A, hc, hv, rfl, rfl⟩ := h.toRaw.exists_complexDrawing
  have : Nonempty P.toRaw.Crossing := ⟨c⟩
  have hP : P.toRaw.IsPieceMap fun _ : P.toRaw.Crossing => () :=
    ⟨fun _ => rfl, fun a b _ => P.reachable_of_numPieces_eq_one hpieces a b⟩
  have hA : ∀ i, ∃ d, A.comp d = i := fun i => by
    by_contra hno
    have : Nonempty {i : Fin k // ∀ t, D i t ∉ D.crossings} :=
      ⟨⟨i, fun t ht => hno (h.exists_comp_eq ht)⟩⟩
    exact (Nat.card_pos (α := {i : Fin k // ∀ t, D i t ∉ D.crossings})).ne'
      (h.2.2.2.2.2.2.symm.trans hloops)
  have hx' : planeToComplex x ∉ A.support := by
    rintro ⟨i, t, e⟩
    exact hx (mem_iUnion.2 ⟨i, t, planeToComplex_injective ((hc i t).symm.trans e)⟩)
  obtain ⟨d, hd⟩ := exists_mem_isRightOf hP hA hx'
  have key : ∀ f, D.IsCheckerboardColouring f → P.IsCornerColouring o D A.comp A.par f χ →
      f x = χ d := fun f hf hfχ => by
    obtain ⟨a, h3, ha⟩ := ((hfχ d).and (Ioo_mem_nhdsGT (A.len_pos d))).exists
    obtain ⟨r, h4, h5⟩ := (h3.and (eventually_eq_of_isRightOf hc hv hf.1 hd ha)).exists
    exact h5.symm.trans h4
  exact (key g hg hgχ).trans (key f hf hfχ).symm

end PD

end Diagram

end
