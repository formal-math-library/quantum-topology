/-
Connectivity of the markings of a surface of genus zero: proof.
-/
import Canon.BordismPresentation.GenusZero.Proofs.Braiding
import Canon.BordismPresentation.GenusZero.Proofs.Fusion
import Canon.BordismPresentation.GenusZero.Proofs.Generation
import Canon.BordismPresentation.GenusZero.Proofs.HoleTwist
import Canon.BordismPresentation.GenusZero.Statements
import Canon.Lemmas.BordismPresentation.GenusZero.Decomposition
import Canon.Lemmas.BordismPresentation.GenusZero.ModelHomeo
import Canon.Lemmas.BordismPresentation.GenusZero.Normalise
import Canon.Lemmas.BordismPresentation.GenusZero.Param
import Canon.Lemmas.BordismPresentation.GenusZero.ParamIsotopy
import Canon.Lemmas.BordismPresentation.GenusZero.TreeMarking

/-!
# The Lego game in genus zero: proof

Every standard marking is the marking of a bracketing in some parametrisation by the model disc
with one boundary circle outside.  Rotations of the bracketing are fusion moves, so the
component depends on the parametrisation alone; it does not change under the elementary
homeomorphisms of the model (braidings and twists), and these generate up to isotopy.
-/

open scoped Manifold ContDiff
open Surface Set Metric

namespace BordismPresentation

namespace GenusZero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {k : ℕ} {Φ₁ Φ₂ Φ₃ : ℂ → S} {t₁ t₂ t₃ : Bracketing Unit}

/-- Markings of one bracketing in one parametrisation are connected. -/
theorem TreeConnected.refl (Φ : ℂ → S) (t : Bracketing Unit) : TreeConnected X Φ t Φ t := by
  intro M M' hM hM' h h'
  obtain rfl := h.unique h'
  exact SimpleGraph.Reachable.refl _

/-- Connectedness of markings of bracketings is symmetric. -/
theorem TreeConnected.symm (h : TreeConnected X Φ₁ t₁ Φ₂ t₂) : TreeConnected X Φ₂ t₂ Φ₁ t₁ :=
  fun M M' hM hM' e e' => (h M' M hM' hM e' e).symm

/-- It is transitive through a bracketing which has a marking. -/
theorem TreeConnected.trans (h : TreeConnected X Φ₁ t₁ Φ₂ t₂)
    (h' : TreeConnected X Φ₂ t₂ Φ₃ t₃) (hΦ : IsParam X k Φ₂) (ht : size t₂ = k) (hk : 2 ≤ k) :
    TreeConnected X Φ₁ t₁ Φ₃ t₃ := by
  intro M M'' hM hM'' e e''
  obtain ⟨M', e', hM'⟩ := exists_isTreeMarking hΦ ht hk
  exact (h M M' hM hM' e e').trans (h' M' M'' hM' hM'' e' e'')

/-- All bracketings of one parametrisation are connected. -/
theorem treeConnected_bracketings {Φ : ℂ → S} (hΦ : IsParam X k Φ) (hk : 2 ≤ k)
    {s t : Bracketing Unit} (hs : size s = k) (ht : size t = k) :
    TreeConnected X Φ s Φ t := by
  have hw : s.word = t.word := List.ext_getElem (hs.trans ht.symm) fun _ _ _ => rfl
  have h := Bracketing.rotationEquiv_of_word_eq hw
  clear hw ht
  suffices H : ∀ u v, Bracketing.RotationEquiv u v → (size u = k ↔ size v = k) ∧
      (size u = k → TreeConnected X Φ u Φ v) from (H s t h).2 hs
  intro u v huv
  induction huv with
  | rel u v hr =>
    exact ⟨by simp only [size, hr.word_eq], fun hu => treeConnected_of_rotates hΦ hk hu hr⟩
  | refl u => exact ⟨Iff.rfl, fun _ => .refl Φ u⟩
  | symm u v _ ih => exact ⟨ih.1.symm, fun hv => (ih.2 (ih.1.2 hv)).symm⟩
  | trans u v w _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1,
      fun hu => (ih.2 hu).trans (ih'.2 (ih.1.1 hu)) hΦ (ih.1.1 hu) hk⟩

/-- A word in the elementary homeomorphisms of the model does not change the component. -/
theorem treeConnected_comp_of_mem_closure (hk : 2 ≤ k) {w : ℂ ≃ₜ ℂ}
    (hw : w ∈ Subgroup.closure (elementaryHomeos k)) {t : Bracketing Unit} (ht : size t = k)
    {Φ : ℂ → S} (hΦ : IsParam X k Φ) : TreeConnected X Φ t (Φ ∘ w) t := by
  induction hw using Subgroup.closure_induction generalizing Φ with
  | mem w hw =>
    have hm := isModelHomeo_of_mem_closure hk (Subgroup.subset_closure hw)
    rcases hw with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
    · obtain ⟨s, hs, hcon⟩ := exists_treeConnected_adjacentTwist hΦ hi
      exact ((treeConnected_bracketings hΦ hk ht hs).trans hcon hΦ hs hk).trans
        (treeConnected_bracketings (hΦ.comp_modelHomeo hm) hk hs ht)
        (hΦ.comp_modelHomeo hm) hs hk
    · exact treeConnected_holeTwist hΦ hj ht
  | one => exact .refl Φ t
  | mul a b ha _ iha ihb =>
    have hΦa := hΦ.comp_modelHomeo (isModelHomeo_of_mem_closure hk ha)
    exact (iha hΦ).trans (ihb hΦa) hΦa ht hk
  | inv a ha iha =>
    have hΦa := hΦ.comp_modelHomeo (isModelHomeo_of_mem_closure hk (inv_mem ha))
    have h := iha hΦa
    have e : (Φ ∘ ⇑a⁻¹) ∘ ⇑a = Φ := funext fun z => congrArg Φ (a.symm_apply_apply z)
    rw [e] at h
    exact h.symm

/-- Markings of bracketings in parametrisations with one outer circle are connected. -/
theorem treeConnected_of_outer_eq {Φ Φ' : ℂ → S} (hk : 2 ≤ k) (hΦ : IsParam X k Φ)
    (hΦ' : IsParam X k Φ') (ho : Φ' '' sphere 0 (nodeRadius k) = Φ '' sphere 0 (nodeRadius k))
    {t t' : Bracketing Unit} (ht : size t = k) (ht' : size t' = k) :
    TreeConnected X Φ t Φ' t' := by
  obtain ⟨g, hg, hgM⟩ := exists_modelHomeo_treeConnected hΦ hΦ' hk ho ht'
  obtain ⟨w, hw, hgw⟩ := exists_mem_closure_modelIsotopic hk hg
  have hm := isModelHomeo_of_mem_closure hk hw
  have h1 := (treeConnected_bracketings hΦ hk ht ht').trans
    (treeConnected_comp_of_mem_closure hk hw ht' hΦ) hΦ ht' hk
  have h2 := h1.trans (treeConnected_of_modelIsotopic hΦ hm hgw ht').symm
    (hΦ.comp_modelHomeo hm) ht' hk
  exact fun M M' hM hM' e e' => h2 M M' hM hM' e ((hgM M').2 e')

end GenusZero

open GenusZero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- Twist, braiding and fusion moves connect the standard markings of a surface of genus zero
with at least three boundary circles.

Route: the published proof joins maximal subdivisions of one marking (a lemma left to the reader,
a form of MacLane's coherence), maps markings to the complex of cut systems, which is connected,
and shows that a fibre is connected because braidings and twists generate the mapping class group
(quoted).  Here
* `GenusZero.exists_isTreeMarking_of_isStandard` takes the place of the cut systems: every
  standard marking is that of a bracketing in a parametrisation by a holed disc;
* `GenusZero.treeConnected_bracketings` is the lemma on subdivisions: all bracketings of one
  parametrisation are connected, a rotation being a fusion
  (`GenusZero.treeConnected_of_rotates`);
* `GenusZero.exists_mem_closure_modelIsotopic` is the generation, proved by motions of points:
  half twists of neighbours and twists about the holes generate the homeomorphisms of the holed
  disc which translate the holes;
* `GenusZero.treeConnected_comp_of_mem_closure` is the connectedness of the fibre: these
  generators act by braidings and twist moves
  (`GenusZero.exists_treeConnected_adjacentTwist`, `GenusZero.treeConnected_holeTwist`).

Departures: no complex of cut systems and no rotation moves; the outer circle is fixed
(`GenusZero.exists_modelHomeo_treeConnected` compares two parametrisations), so no generator
rotates the boundary circles, and no relation between the generators is used. -/
theorem genusZero_markings_connected_proved (X : ESurface I S) {n : ℕ} (hS : IsOfType S 0 n 0)
    (hn : 3 ≤ n) :
    (planarMoveGraph X).Connected := by
  obtain ⟨Φ₀, hΦ₀⟩ := exists_isParam X hS hn
  have hk : 2 ≤ n - 1 := by omega
  obtain ⟨M₀, -, hM₀⟩ := exists_isTreeMarking hΦ₀
    (t := Bracketing.comb () (List.replicate (n - 2) ()))
    (show size _ = n - 1 by simp [size, Bracketing.word_comb]; omega) hk
  have : Nonempty (StandardMarkingClass X) := ⟨stdVertex M₀ hM₀⟩
  refine SimpleGraph.Connected.mk ?_
  rintro ⟨_, M, rfl, hM⟩ ⟨_, M', rfl, hM'⟩
  obtain ⟨Φ, t, hΦ, ht, hΦo, e⟩ := exists_isTreeMarking_of_isStandard hΦ₀ hk hM
  obtain ⟨Φ', t', hΦ', ht', hΦo', e'⟩ := exists_isTreeMarking_of_isStandard hΦ₀ hk hM'
  exact treeConnected_of_outer_eq hk hΦ hΦ' (hΦo'.trans hΦo.symm) ht ht' M M' hM hM' e e'

end BordismPresentation
