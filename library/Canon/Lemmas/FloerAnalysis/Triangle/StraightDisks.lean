/-
Disks between two of the three straight circles of the torus.
-/
import Canon.FloerAnalysis.Domain
import Canon.Lemmas.FloerAnalysis.CLS.Representative
import Canon.Lemmas.FloerAnalysis.Triangle.ScaledTriangle
import Canon.Lemmas.FloerAnalysis.Triangle.TorusTripleComplement

/-!
# Disks between straight circles

The torus without two of the three straight circles is connected, so a class of disks between them
has one multiplicity at all points.  Two of the circles cross once.

## Main results

* `FloerAnalysis.ScaledTriangle.isClassMultiplicity_congr`: the one multiplicity.
* `FloerAnalysis.ScaledTriangle.eq_torusPt_of_mem`: the crossings.
-/

open Complex Set HeegaardFloer
open FloerAnalysis.TorusTriple FloerAnalysis.TriangleModel
open scoped Real

noncomputable section

namespace FloerAnalysis.ScaledTriangle

/-- A class of disks between two of the circles has the same multiplicity at any two points. -/
theorem isClassMultiplicity_congr {j k : Fin 3} (hjk : j ≠ k) {p q : AngleTorus}
    (hp : p ∉ ⋃ i, range (curve i)) (hq : q ∉ ⋃ i, range (curve i))
    {x y : SymmetricProductSpace AngleTorus 1}
    {φ : WhitneyClass (torus (range ∘ fun _ : Fin 1 => curve j))
      (torus (range ∘ fun _ : Fin 1 => curve k)) x y} {n : ℤ}
    (h : IsClassMultiplicity (range ∘ fun _ : Fin 1 => curve j) (range ∘ fun _ : Fin 1 => curve k)
      p φ n) :
    IsClassMultiplicity (range ∘ fun _ : Fin 1 => curve j) (range ∘ fun _ : Fin 1 => curve k)
      q φ n := by
  have hcl : ∀ i, IsClosed (range (curve i)) := fun i =>
    (isCompact_range (isSmoothEmbedding_curve i).isEmbedding.continuous).isClosed
  have off : ∀ {p}, p ∉ ⋃ i, range (curve i) → p ∈ (range (curve j) ∪ range (curve k))ᶜ :=
    fun hp h => hp (h.elim (fun h => mem_iUnion.2 ⟨_, h⟩) fun h => mem_iUnion.2 ⟨_, h⟩)
  have hU := iUnion_const (ι := Fin 1) (range (curve j) ∪ range (curve k))
  refine CLS.hasClassMultiplicity_of_mem_connectedComponentIn
    (a := range ∘ fun _ : Fin 1 => curve j) (b := range ∘ fun _ : Fin 1 => curve k) (p := p)
    (fun _ => hcl j) (fun _ => hcl k) (fun h => off hp (hU ▸ h)) ?_ h
  show q ∈ connectedComponentIn (⋃ _ : Fin 1, range (curve j) ∪ range (curve k))ᶜ p
  rw [hU]
  exact (isPreconnected_compl_union hjk).subset_connectedComponentIn (off hp) Subset.rfl (off hq)

/-- Two of the circles meet in one point. -/
theorem eq_torusPt_of_mem (x : SymmetricProductSpace AngleTorus 1) :
    (x ∈ torus (range ∘ curveA) ∩ torus (range ∘ curveB) → x = torusPt 0) ∧
      (x ∈ torus (range ∘ curveB) ∩ torus (range ∘ curveC) → x = torusPt (π * I)) ∧
      (x ∈ torus (range ∘ curveA) ∩ torus (range ∘ curveC) → x = torusPt π) := by
  obtain ⟨hA, hB, hC⟩ := range_comp_curves
  rw [hA, hB, hC]
  obtain ⟨q, rfl⟩ : ∃ q, SymmetricProductSpace.mk q = x := SymmetricProductSpace.mk_surjective x
  have key : ∀ w : ℂ, (q 0).1 = Circle.exp w.re → (q 0).2 = Circle.exp w.im →
      SymmetricProductSpace.mk q = torusPt w := fun w h h' =>
    congrArg SymmetricProductSpace.mk (funext fun i => by
      rw [Subsingleton.elim i 0]; exact Prod.ext h h')
  simp only [mem_inter_iff, mk_mem_torus_single_iff]
  refine ⟨fun ⟨h, h'⟩ => key _ ?_ ?_, fun ⟨h, h'⟩ => key _ ?_ ?_, fun ⟨h, h'⟩ => key _ ?_ ?_⟩
  · rw [show (q 0).1 = 1 from h', zero_re, Circle.exp_zero]
  · rw [show (q 0).2 = 1 from h, zero_im, Circle.exp_zero]
  · rw [show (q 0).1 = 1 from h]
    simp
  · have h2 : (q 0).1 * (q 0).2 = Circle.exp π := h'
    rw [show (q 0).1 = 1 from h, one_mul] at h2
    simpa using h2
  · have h2 : (q 0).1 * (q 0).2 = Circle.exp π := h'
    rw [show (q 0).2 = 1 from h, mul_one] at h2
    simpa using h2
  · rw [show (q 0).2 = 1 from h]
    simp

end FloerAnalysis.ScaledTriangle

end
