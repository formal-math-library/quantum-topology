/-
A middle class of a winding diagram and the hook of a knot complex.
-/
import Canon.Lemmas.FloerAnalysis.SURG.WindingAssembly
import Canon.Lemmas.FloerAnalysis.SURG.WindingMaps

/-!
# The middle classes and the hooks of the knot complex

The hook that the two selected triangle maps of a winding triple give is that of the levels of
the frame.  In a knot complex of the frame's knot diagram, whose Alexander grading is those levels
plus a constant `κ`, it is the hook of `t + κ`.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.finrank_class_eq_hook`.
-/

open scoped Manifold ContDiff
open HeegaardFloer KnotFloer Set Manifold3 Finsupp Module

noncomputable section

namespace FloerAnalysis.Surgery

namespace WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {a b : ℕ} {t : ℤ}
  {A : (F.tripleW a b).Generator 0 2 → ℤ}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {M : ∀ x y v, (F.tripleW a b).TriClass (i := 0) (j := 1) (l := 2) x y v → Type}
  {θ : (F.tripleW a b).Generator 1 2}

/-- **A middle class is a hook.**  The rank of a class with odd leading counts, off which the
counted pairs go down, is that of the hook of `t + κ` of a knot complex of the knot's diagram
with Alexander grading `A + κ`. -/
theorem finrank_class_eq_hook (h : F.HasSelectedCounts a b A t Jab Jbc Jac M θ)
    {L : Type*} {lab : (F.tripleW a b).Generator 0 1 → L} {l : L}
    (hlab : ∀ x y, ((F.tripleW a b).pair 0 1 (by decide)).hatDifferential Jab
      (single x 1) y ≠ 0 → lab y = lab x)
    (e : {x // lab x ∈ ({l} : Set L)} ≃ (F.tripleW a b).Generator 0 2)
    (diag : ∀ x, ((if A (e x) ≤ t then
        Nat.card ((F.tripleW a b).TrianglePoints (F.columnSelection a b A t) 0 M x.1 θ (e x))
      else Nat.card ((F.tripleZ a b).TrianglePoints (F.rowSelection a b A t) 0 M x.1 θ (e x))) :
        ZMod 2) = 1)
    {R : {x // lab x ∈ ({l} : Set L)} → {x // lab x ∈ ({l} : Set L)} → Prop}
    (offDiag : ∀ x y, x ≠ y → ((if A (e y) ≤ t then
        Nat.card ((F.tripleW a b).TrianglePoints (F.columnSelection a b A t) 0 M x.1 θ (e y))
      else Nat.card ((F.tripleZ a b).TrianglePoints (F.rowSelection a b A t) 0 M x.1 θ (e y))) :
        ZMod 2) ≠ 0 → R x y)
    (acyclic : ∀ x, ¬ Relation.TransGen R x x)
    (C : KnotComplex ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)))
    (hC : C.differential =
      minusDifferential (range ∘ F.lower) (range ∘ F.core) (fun _ : Fin 1 => F.wPoint) Jac)
    {κ : ℤ} (hA : ∀ v, C.alexander v = A v + κ) :
    finrank (ZMod 2) (differentialHomology (levelComponent lab lab {l}
        (((F.tripleW a b).pair 0 1 (by decide)).hatDifferential Jab))) =
      finrank (ZMod 2) (hatSurgeryHomology C (t + κ)) := by
  have fil : ∀ p q, infinityDifferential
      (minusDifferential (range ∘ F.lower) (range ∘ F.core) (fun _ : Fin 1 => F.wPoint) Jac)
      (single p 1) q ≠ 0 → q.2 ≤ p.2 ∧ q.2 + A q.1 ≤ p.2 + A p.1 := fun p q hne => by
    obtain ⟨h1, h2⟩ := infinityDifferential_le C p q (hC.symm ▸ hne)
    rw [hA, hA] at h2
    exact ⟨h1, by omega⟩
  obtain ⟨E⟩ := h.nonempty_classHomology_equiv_hook hlab e diag offDiag acyclic fil
  refine E.finrank_eq.trans ?_
  rw [← hC]
  exact (regionRank_max_shift (D := infinityDifferential C.differential) hA t).symm

end WindingFrame

end FloerAnalysis.Surgery
