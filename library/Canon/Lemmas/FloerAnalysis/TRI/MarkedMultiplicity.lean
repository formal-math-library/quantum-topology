/-
Holomorphic triangles of a family over the triangle have no negative multiplicity at a marked point.
-/
import Canon.Lemmas.FloerAnalysis.TRI.Positivity
import Canon.Lemmas.FloerAnalysis.TRI.TriangleMultiplicity

/-!
# Multiplicities at marked points

A family of structures over the triangle is the complex structure near the divisor of a marked
point, so a holomorphic triangle meets this divisor positively.

## Main results

* `FloerAnalysis.nonneg_of_isTriangleFamily`: no multiplicity is negative.
-/

open Set Metric HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

/-- **Positivity at a marked point**: for a family over the triangle the class of a holomorphic
triangle has no negative multiplicity at a marked point. -/
theorem nonneg_of_isTriangleFamily {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b c : Fin d → Set S} {B : Set S}
    {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun q : S => TangentSpace 𝓘(ℝ, ℂ) q}
    {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x} {T : ℝ}
    {J : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJ : IsTriangleFamily a b c B V g Jab Jbc Jac T J) {p : S} (hp : p ∈ B)
    {x y v : SymmetricProductSpace S d} {ψ : TriangleClass (torus a) (torus b) (torus c) x y v}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) J ψ) {n : ℤ} (hn : IsTriangleMultiplicity p ψ n) :
    0 ≤ n := by
  obtain ⟨hW, rfl, hsm, hhol⟩ := hu
  obtain ⟨⟨⟨-, hab, hV, -, hB, -, -⟩, -⟩, ⟨⟨-, hbc, -⟩, -⟩⟩ :=
    hJ.2.1 1 (by norm_num [puncturedTriangle, Complex.ext_iff])
  rw [Set.disjoint_iUnion_right] at hab hbc
  have hpa : ∀ k, p ∉ a k := fun k h => Set.disjoint_left.1 (hab k) hp (Or.inl h)
  have hpb : ∀ k, p ∉ b k := fun k h => Set.disjoint_left.1 (hab k) hp (Or.inr h)
  have hpc : ∀ k, p ∉ c k := fun k h => Set.disjoint_left.1 (hbc k) hp (Or.inr h)
  obtain ⟨G, hG, hGl, hw⟩ := (isTriangleMultiplicity_mk_iff hpa hpb hpc hW).1 hn
  refine (Polygon.nonneg_of_hasWinding (J := J) hV ?_ ?_ hsm (fun z hz _ => hhol z hz) ?_ hG hGl
    hw).1
  · rintro _ ⟨q, ⟨k, rfl⟩, rfl⟩
    exact hB ⟨q, ⟨k, hp⟩, rfl⟩
  · intro z hz x hx w
    refine (hJ.2.1 z ⟨ball_subset_closedBall hz, fun e => ?_⟩).1.2.2.1 0
      (left_mem_Icc.2 zero_le_one) x hx w
    simp only [mem_insert_iff, mem_singleton_iff] at e
    rcases e with rfl | rfl | rfl <;> simp at hz
  · intro z hz
    have hoff := (triangle_boundary_off hpa hpb hpc hW).2 z (mem_sphere_zero_iff_norm.2 hz)
    rintro ⟨q, ⟨k, hk⟩, hq⟩
    exact hoff q (hq.trans (Pinch.diskExtension_coe u z).symm) k hk

end FloerAnalysis

end
