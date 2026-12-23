/-
The multiplicity of a class of Whitney triangles is well defined.
-/
import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.FloerAnalysis.TRI.DiscWinding
import Canon.Lemmas.FloerAnalysis.TRI.TriangleIndex

/-!
# The multiplicity of a class of triangles

At a point off the three families of curves the intersection number of a representative is the
winding of a section along the boundary, which a homotopy through triangles keeps.

## Main results

* `FloerAnalysis.isTriangleMultiplicity_unique`: a class has one multiplicity at most.
-/

noncomputable section

open Complex Metric Set
open HeegaardFloer
open scoped Manifold

namespace FloerAnalysis

/-- At a point off the three families of curves a class of triangles has one
multiplicity at most, whatever the representative. -/
theorem isTriangleMultiplicity_unique {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b c : Fin d → Set S}
    {x y v : SymmetricProductSpace S d} {p : S} (hp : ∀ k, p ∉ a k ∧ p ∉ b k ∧ p ∉ c k)
    {ψ : TriangleClass (torus a) (torus b) (torus c) x y v} {n n' : ℤ}
    (hn : IsTriangleMultiplicity p ψ n) (hn' : IsTriangleMultiplicity p ψ n') : n = n' := by
  obtain ⟨u, hu, rfl, hun⟩ := hn
  obtain ⟨u', hu', he, hun'⟩ := hn'
  obtain ⟨H⟩ := (Polygon.triangleClass_mk_eq_iff ⟨u, hu⟩ ⟨u', hu'⟩).1 he.symm
  have hq := SymmetricProductSpace.isQuotientMap_mk (S := S) (d := d)
  have hfib := SymmetricProductSpace.mk_eq_mk_iff (S := S) (d := d)
  set F : ℝ × ℂ → SymmetricProductSpace S d := fun a =>
    diskExtension (H.toHomotopy.curry (projIcc 0 1 zero_le_one a.1)) a.2 with hF
  have hFeq : ∀ a : ℝ × ℂ, ∀ h : a.2 ∈ closedBall (0 : ℂ) 1,
      F a = H (projIcc 0 1 zero_le_one a.1, ⟨a.2, h⟩) := fun a h => by
    simp only [hF, diskExtension, dif_pos h]
    rfl
  have hFc : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1).domRestrict F =
        fun a => H (projIcc 0 1 zero_le_one a.1.1, ⟨a.1.2, a.2.2⟩) :=
      funext fun a => hFeq a.1 a.2.2
    rw [this]
    exact H.continuous.comp
      ((continuous_projIcc.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _))
  have hoff : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ sphere (0 : ℂ) 1, ∀ q,
      SymmetricProductSpace.mk q = F (s, z) → ∀ k, q k ≠ p := by
    intro s _ z hz q hq' k hk
    have hzb : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    rw [hFeq (s, z) hzb] at hq'
    have hn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    have hmem : ∀ {e : Fin d → Set S}, (∀ j, p ∉ e j) →
        H (projIcc 0 1 zero_le_one s, ⟨z, hzb⟩) ∉ torus e := by
      rintro e hpe ⟨r, hr, hre⟩
      obtain ⟨σ, rfl⟩ := (hfib r q).1 (hre.trans hq'.symm)
      exact hpe (σ k) (hk ▸ hr (σ k))
    obtain ⟨-, -, -, h1, h2, h3⟩ := H.prop (projIcc 0 1 zero_le_one s)
    rcases le_total 0 z.re with hre | hre
    · exact hmem (fun j => (hp j).1) (h1 ⟨z, hzb⟩ hn hre)
    · rcases le_total z.im 0 with him | him
      · exact hmem (fun j => (hp j).2.1) (h2 ⟨z, hzb⟩ hn hre him)
      · exact hmem (fun j => (hp j).2.2) (h3 ⟨z, hzb⟩ hn hre him)
  have h0 : HasDiscWinding SymmetricProductSpace.mk p (fun z => F (0, z)) n :=
    (hasDiscWinding_of_hasMultiplicity hq hfib hun).congr fun z hz => by
      rw [hFeq (0, z) hz, projIcc_left, diskExtension, dif_pos hz]
      exact (H.apply_zero _).symm
  have h1 : HasDiscWinding SymmetricProductSpace.mk p (fun z => F (1, z)) n' :=
    (hasDiscWinding_of_hasMultiplicity hq hfib hun').congr fun z hz => by
      rw [hFeq (1, z) hz, projIcc_right, diskExtension, dif_pos hz]
      exact (H.apply_one _).symm
  exact (h0.of_homotopy hq hfib hFc hoff).unique hq.surjective h1

end FloerAnalysis
