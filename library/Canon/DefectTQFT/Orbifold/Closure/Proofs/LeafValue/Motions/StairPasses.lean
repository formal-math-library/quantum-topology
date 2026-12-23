/-
Passes of ribbons on shown paths, seams off given levels, and rows from lists of passes.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.Arcs
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.Section
import Canon.Lemmas.RibbonGraph.EvalLaws.Rotate

/-!
# Passes on shown paths

Every pass of a ribbon at a point of a shown path runs along the path, with its colour, and is
framed to the viewer.  Where finitely many levels are crossed transversally the annuli can be run
from points off them without a change of the figure, so a list of passes in their order across is
a row.

## Main results

* `FurtherProofs.Orbifold.pass_of_showsPath`, `pass_of_showsThread`: the passes.
* `FurtherProofs.Orbifold.exists_seamsOff`: the seams moved off the levels.
* `FurtherProofs.Orbifold.exists_row_of_list`: the row of a list.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB RibbonGraphB.Diagram
open FieldTheoryResults.Orbifold
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B}

/-- The passes at one point have the same velocity and framing. -/
theorem pass_unique {r r' : Fin D.graph.ribbons} {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (e : D.strand r s = D.strand r' s') :
    r = r' ∧ deriv (D.strand r) s = deriv (D.strand r) s' ∧
      D.framing r s = D.framing r s' := by
  obtain ⟨rfl, rfl | ⟨ha, h⟩⟩ := D.strand_injective r r' s s' hs hs' e
  · exact ⟨rfl, rfl, rfl⟩
  refine ⟨rfl, ?_⟩
  obtain ⟨hp, hf⟩ := D.annular_periodic r ha
  have hder : ∀ v, deriv (D.strand r) (v + 1) = deriv (D.strand r) v := fun v => by
    rw [← deriv_comp_add_const]
    simp only [hp _]
  rcases (abs_eq zero_le_one).1 h with h | h
  · rw [show s = s' + 1 by linarith]
    exact ⟨hder s', hf s'⟩
  · rw [show s' = s + 1 by linarith]
    exact ⟨(hder s).symm, (hf s).symm⟩

/-- **A pass at a point of a shown path** runs along the path and is framed to the viewer. -/
theorem pass_of_showsPath {X : C} {d : Bool} {γ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (h : ShowsPath D.figure X d γ I) {t : ℝ} (ht : t ∈ I) {r : Fin D.graph.ribbons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (e : D.strand r s = γ t) :
    D.colouring.ribbon r = X ∧ IsToViewer (deriv (D.strand r) s) (D.framing r s) ∧
      ∃ κ : ℝ, 0 < outward d * outward (D.graph.dir r) * κ ∧
        deriv (D.strand r) s = κ • deriv γ t := by
  obtain ⟨r₀, s₀, hs₀, e₀, hX, -, hv, κ, hκ, hd⟩ := exists_strand_of_shows h ht
  obtain ⟨rfl, e₁, e₂⟩ := pass_unique hs hs₀ (e.trans e₀.symm)
  exact ⟨hX, by rwa [e₁, e₂], κ, hκ, by rwa [e₁]⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The height of a thread has speed one. -/
theorem deriv_thread_height {F : Figure C} {c : C × Bool} {γ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (h : ShowsThread F c γ I) {a b z : ℝ} (hab : a < b) (hI : Icc a b ⊆ I) (hz : z ∈ Icc a b) :
    (deriv γ z).2.2 = 1 :=
  (uniqueDiffOn_Icc hab z hz).eq_deriv _
    (((h.1 z (hI hz)).1.differentiableAt (by simp)).hasDerivAt.hasFDerivAt.snd.snd
      |>.hasDerivAt.congr_deriv (by simp) |>.hasDerivWithinAt)
    ((hasDerivWithinAt_id z _).congr (fun w hw => h.2 w (hI hw)) (h.2 z (hI hz)))

/-- **A pass at a point of a thread** is transversal, reads its letter and is framed to the
viewer. -/
theorem pass_of_showsThread {c : C × Bool} {γ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (h : ShowsThread D.figure c γ I) {a b z : ℝ} (hab : a < b) (hI : Icc a b ⊆ I)
    (hz : z ∈ Icc a b) {r : Fin D.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (e : D.strand r s = γ z) :
    (deriv (D.strand r) s).2.2 ≠ 0 ∧ IsToViewer (deriv (D.strand r) s) (D.framing r s) ∧
      D.colouring.ribbon r = c.1 ∧ D.rowSign r s = c.2 := by
  obtain ⟨hX, hv, κ, hκ, hd⟩ := pass_of_showsPath h.1 (hI hz) hs e
  have hh : (deriv (D.strand r) s).2.2 = κ := by
    rw [hd, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, deriv_thread_height h hab hI hz, mul_one]
  refine ⟨fun h0 => ?_, hv, hX, ?_⟩
  · rw [hh] at h0
    simp [h0] at hκ
  · simp only [rowSign, hh]
    rcases c with ⟨c₁, c₂⟩
    cases c₂ <;> cases hdir : D.graph.dir r <;> simp [hdir, outward] at hκ ⊢ <;> linarith

/-- **The seams moved off levels that the ribbons cross**: a diagram with the same figure. -/
theorem exists_seamsOff (D : Diagram A B) {L : Set ℝ} (hL : L.Finite)
    (hreg : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ L → (deriv (D.strand r) s).2.2 ≠ 0) :
    ∃ D' : Diagram A B, D'.figure = D.figure ∧
      ((∀ r, D.graph.dir r = true) → ∀ r, D'.graph.dir r = true) ∧
      ∀ r, D'.graph.annular r = true →
        (D'.strand r 0).2.2 ∉ L ∧ (D'.strand r 1).2.2 ∉ L := by
  have hex : ∀ r, ∃ t : ℝ, (D.graph.annular r = false → t = 0) ∧
      (D.graph.annular r = true → (D.strand r t).2.2 ∉ L) := fun r => by
    cases hr : D.graph.annular r
    · exact ⟨0, fun _ => rfl, fun h => absurd h Bool.false_ne_true⟩
    · by_cases hall : ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ L
      · exfalso
        have hsub : _root_.IsPreconnected ((fun s => (D.strand r s).2.2) '' Icc (0 : ℝ) 1) :=
          isPreconnected_Icc.image _ (D.strand_contDiff r).continuous.snd.snd.continuousOn
        have hfin : ((fun s => (D.strand r s).2.2) '' Icc (0 : ℝ) 1).Subsingleton :=
          Set.not_nontrivial_iff.1 fun hnt => (hsub.infinite_of_nontrivial hnt)
            (hL.subset (image_subset_iff.2 hall))
        refine hreg r (1 / 2) (by norm_num) (hall _ (by norm_num)) ?_
        rw [← (D.hasDerivAt_strand_height r (1 / 2)).deriv]
        rw [EventuallyEq.deriv_eq (f := fun _ => (D.strand r (1 / 2)).2.2) ?_, deriv_const]
        filter_upwards [Icc_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)
          (show (1 / 2 : ℝ) < 1 by norm_num)] with v hv
        exact hfin (mem_image_of_mem _ hv) (mem_image_of_mem _ (by norm_num))
      · push Not at hall
        obtain ⟨s, -, hs⟩ := hall
        exact ⟨s, fun h => absurd h.symm Bool.false_ne_true, fun _ => hs⟩
  choose t ht₀ ht₁ using hex
  refine ⟨D.rotate t ht₀, D.figure_rotate t ht₀, fun h => h, fun r hr => ⟨?_, ?_⟩⟩
  · show (D.strand r (0 + t r)).2.2 ∉ L
    rw [zero_add]
    exact ht₁ r hr
  · show (D.strand r (1 + t r)).2.2 ∉ L
    rw [add_comm, (D.annular_periodic r hr).1 (t r)]
    exact ht₁ r hr

/-- Off the seams a point is passed once. -/
theorem pass_eq {z : ℝ}
    (hseam : ∀ r, D.graph.annular r = true →
      (D.strand r 0).2.2 ≠ z ∧ (D.strand r 1).2.2 ≠ z)
    {r r' : Fin D.graph.ribbons} {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (hz : (D.strand r s).2.2 = z) (e : D.strand r s = D.strand r' s') : r = r' ∧ s = s' := by
  obtain ⟨rfl, rfl | ⟨ha, h⟩⟩ := D.strand_injective r r' s s' hs hs' e
  · exact ⟨rfl, rfl⟩
  exfalso
  rcases (abs_eq zero_le_one).1 h with h | h
  · exact (hseam r ha).2 (by rw [show (1 : ℝ) = s by linarith [hs.2, hs'.1]]; exact hz)
  · exact (hseam r ha).1 (by rw [show (0 : ℝ) = s by linarith [hs.1, hs'.2]]; exact hz)

/-- **The row of a list of passes**: points in their order across, through each of which a ribbon
passes with a given letter, and all passes at the height. -/
theorem exists_row_of_list {z : ℝ}
    (hseam : ∀ r, D.graph.annular r = true →
      (D.strand r 0).2.2 ≠ z ∧ (D.strand r 1).2.2 ≠ z)
    (l : List ((C × Bool) × (ℝ × ℝ × ℝ))) (hlt : l.Pairwise fun x y => x.2.2.1 < y.2.2.1)
    (hmem : ∀ x ∈ l, x.2.2.2 = z ∧ (∃ r, ∃ s ∈ Icc (0 : ℝ) 1, D.strand r s = x.2) ∧
      ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, D.strand r s = x.2 →
        (D.colouring.ribbon r, D.rowSign r s) = x.1)
    (hall : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 = z →
      ∃ x ∈ l, x.2 = D.strand r s) :
    ∃ (n : ℕ) (r : Fin n → Fin D.graph.ribbons) (s : Fin n → ℝ),
      D.IsRowAt z r s ∧ D.rowWord r s = l.map Prod.fst := by
  choose r s hs e using fun i : Fin l.length => (hmem _ (List.get_mem l i)).2.1
  refine ⟨l.length, r, s, ⟨hs, fun i => ?_, fun i j hij => ?_, fun r' u hu hz => ?_⟩, ?_⟩
  · rw [e]
    exact (hmem _ (List.get_mem l i)).1
  · show (D.strand (r i) (s i)).2.1 < (D.strand (r j) (s j)).2.1
    rw [e, e]
    exact List.pairwise_iff_getElem.1 hlt i j i.2 j.2 hij
  · obtain ⟨x, hx, ex⟩ := hall r' u hu hz
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hx
    exact ⟨i, pass_eq hseam hu (hs i) hz (ex.symm.trans (e i).symm)⟩
  · refine List.ext_getElem (by simp [Diagram.rowWord]) fun k hk hk' => ?_
    simp only [Diagram.rowWord, List.getElem_ofFn, List.getElem_map]
    exact (hmem _ (List.get_mem l _)).2.2 _ _ (hs _) (e _)

end FurtherProofs.Orbifold

end
