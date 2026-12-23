/-
The Spin^c-equivalence classes of the triangles between three straight circles of the torus.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.TriangleSpinClass
import Canon.Lemmas.FloerAnalysis.Triangle.StraightDisks

/-!
# One class for every integer

Three straight circles of the torus that cross each other once are a triple-diagram of the complex
projective plane without three balls.  Its triangles have one class for every integer, the number of
times a triangle covers the first region more often than the hexagon.

## Main results

* `FloerAnalysis.ScaledTriangle.bijective_mk_scaledClass`: the classes.
-/

open Set HeegaardFloer
open FloerAnalysis.TorusTriple FloerAnalysis.TriangleModel

noncomputable section

namespace FloerAnalysis.ScaledTriangle

/-- **The `Spin^c`-equivalence classes of the straight triple**: one for every scaled triangle. -/
theorem bijective_mk_scaledClass :
    Function.Bijective fun m : ℤ => TriangleSpinClass.mk (scaledClass m) := by
  refine ⟨fun m m' h => ?_, fun s => ?_⟩
  · obtain ⟨φ₁, φ₂, φ₃, hs⟩ := (TriangleSpinClass.mk_eq_mk_iff _ _).1 h
    have hoff : ∀ r, regionPoint r ∉ ⋃ j, range (curve j) := fun r =>
      regionSet_subset r (regionPoint_mem r)
    have hoff' : ∀ r, regionPoint r ∉
        ⋃ i, (range ∘ curveA) i ∪ (range ∘ curveB) i ∪ (range ∘ curveC) i := fun r h => by
      obtain ⟨i, (h | h) | h⟩ := mem_iUnion.1 h
      exacts [hoff r (mem_iUnion.2 ⟨1, h⟩), hoff r (mem_iUnion.2 ⟨0, h⟩),
        hoff r (mem_iUnion.2 ⟨2, h⟩)]
    obtain ⟨n, n₁, n₂, n₃, hn, h₁, h₂, h₃, hn'⟩ := hs _ (hoff' 0)
    obtain ⟨k, k₁, k₂, k₃, hk, e₁, e₂, e₃, hk'⟩ := hs _ (hoff' 1)
    have off : ∀ (j : Fin 3) (i : Fin 1), regionPoint 1 ∉ (range ∘ fun _ : Fin 1 => curve j) i :=
      fun j i h => hoff 1 (mem_iUnion.2 ⟨j, h⟩)
    obtain rfl := (CLS.existsUnique_hasClassMultiplicity (off 1) (off 0) φ₁).unique
      (isClassMultiplicity_congr (j := 1) (k := 0) (by decide) (hoff 0) (hoff 1) h₁) e₁
    obtain rfl := (CLS.existsUnique_hasClassMultiplicity (off 0) (off 2) φ₂).unique
      (isClassMultiplicity_congr (j := 0) (k := 2) (by decide) (hoff 0) (hoff 1) h₂) e₂
    obtain rfl := (CLS.existsUnique_hasClassMultiplicity (off 1) (off 2) φ₃).unique
      (isClassMultiplicity_congr (j := 1) (k := 2) (by decide) (hoff 0) (hoff 1) h₃) e₃
    have r0 := (isTriangleMultiplicity_iff m (regionPoint_mem 0)).1 hn
    have r1 := (isTriangleMultiplicity_iff m (regionPoint_mem 1)).1 hk
    have r0' := (isTriangleMultiplicity_iff m' (regionPoint_mem 0)).1 hn'
    have r1' := (isTriangleMultiplicity_iff m' (regionPoint_mem 1)).1 hk'
    have t := two_mul_regionCount m
    have t' := two_mul_regionCount m'
    linarith [t.1, t.2.1, t'.1, t'.2.1]
  · obtain ⟨⟨x, y, v, ψ⟩, rfl⟩ := Quot.exists_rep s
    obtain ⟨hx, hy, hv⟩ := corners_mem ψ
    obtain rfl := (eq_torusPt_of_mem x).1 hx
    obtain rfl := (eq_torusPt_of_mem y).2.1 hy
    obtain rfl := (eq_torusPt_of_mem v).2.2 hv
    obtain ⟨m, rfl⟩ := exists_eq_scaledClass ψ
    exact ⟨m, rfl⟩

end FloerAnalysis.ScaledTriangle

end
