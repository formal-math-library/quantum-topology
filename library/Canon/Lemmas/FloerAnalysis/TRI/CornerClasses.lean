/-
Classes of Whitney disks at the corners of a Whitney triangle.
-/
import Canon.FloerAnalysis.Domain
import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Lemmas.FloerAnalysis.CLS.MultiplicityExistence
import Canon.Lemmas.FloerAnalysis.TRI.RegularTriangleModuli

/-!
# Disks at the corners of triangles

## Main results

* `FloerAnalysis.exists_class_zero`: at a point of two tori there is a class of disks without
  multiplicities.
* `FloerAnalysis.exists_class_neg`: the inverse of a class of disks has the opposite multiplicities.
* `FloerAnalysis.corners_mem`: the corners of a triangle are points of two tori.
-/

open Set HeegaardFloer HeegaardFloer.WhitneyPath

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Set S} {x y v x' : SymmetricProductSpace S d}

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- A point off the three families lies on none of the curves. -/
theorem notMem_of_notMem_iUnion {p : S} (hp : p ∉ ⋃ i, a i ∪ b i ∪ c i) :
    (∀ k, p ∉ a k) ∧ (∀ k, p ∉ b k) ∧ ∀ k, p ∉ c k := by
  simp only [mem_iUnion, mem_union, not_exists, not_or] at hp
  exact ⟨fun k => (hp k).1.1, fun k => (hp k).1.2, fun k => (hp k).2⟩

omit [RiemannSurface S] [Nonempty S] in
/-- A point on two tori has a class of disks without multiplicities. -/
theorem exists_class_zero (hx : x ∈ torus a ∩ torus b) :
    ∃ φ : WhitneyClass (torus a) (torus b) x x,
      ∀ p, (∀ k, p ∉ a k) → IsClassMultiplicity a b p φ 0 :=
  ⟨(classEquiv hx hx).symm (Path.Homotopic.Quotient.refl _), fun _ hp =>
    hasClassMultiplicity_refl SymmetricProductSpace.mk_eq_mk_iff hp hx
      (Equiv.apply_symm_apply _ _)⟩

/-- The inverse of a class of disks has the opposite multiplicities. -/
theorem exists_class_neg (hx : x ∈ torus a ∩ torus b) (hx' : x' ∈ torus a ∩ torus b)
    (φ : WhitneyClass (torus a) (torus b) x x') :
    ∃ φ' : WhitneyClass (torus a) (torus b) x' x, ∀ p n, (∀ k, p ∉ a k) → (∀ k, p ∉ b k) →
      IsClassMultiplicity a b p φ n → IsClassMultiplicity a b p φ' (-n) := by
  refine ⟨(classEquiv hx' hx).symm (classEquiv hx hx' φ).symm, fun p n hpa hpb hn => ?_⟩
  obtain ⟨m, hm⟩ := CLS.exists_hasClassMultiplicity hpa hpb
    ((classEquiv hx' hx).symm (classEquiv hx hx' φ).symm)
  exact hasClassMultiplicity_symm SymmetricProductSpace.isQuotientMap_mk
    SymmetricProductSpace.mk_eq_mk_iff hpa hpb hx hx' (Equiv.apply_symm_apply _ _) hn hm ▸ hm

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The corners of a triangle lie on the tori of their two edges. -/
theorem corners_mem (ψ : TriangleClass (torus a) (torus b) (torus c) x y v) :
    x ∈ torus a ∩ torus b ∧ y ∈ torus b ∩ torus c ∧ v ∈ torus a ∩ torus c := by
  induction ψ using Quot.ind with
  | mk u => exact u.2.vertices_mem

end FloerAnalysis

end
