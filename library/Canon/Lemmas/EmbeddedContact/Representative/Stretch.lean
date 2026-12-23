/-
Intersections of surfaces in a product with an interval after the interval has been stretched.
-/
import Canon.Lemmas.Analysis.Artanh
import Canon.Lemmas.EmbeddedContact.Index.Copy
import Canon.Lemmas.EmbeddedContact.Representative.Basic
import Canon.Lemmas.EmbeddedContact.StandardEnd

/-!
# Intersections after a change of the heights

The open interval between `-1` and `1` is stretched to the line by the inverse of the hyperbolic
tangent.  This takes surfaces in the product of a contact manifold with the interval to surfaces in
the symplectisation.  They have the same common points, with the same signs.

## Main definitions

* `EmbeddedContact.Parametrisation.stretch`: a surface with the heights stretched.

## Main results

* `EmbeddedContact.intersectionSign_height`: the sign of a common point after a change of heights.
* `EmbeddedContact.IsBoundedSurface.intersectionCount_stretch`: the number of common points.
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {D D' : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [TopologicalSpace D'] [ChartedSpace ℂ D']
  {g : D → ℝ × M} {g' : D' → ℝ × M} {ρ : ℝ → ℝ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The differential after a change of the heights. -/
theorem pairDeriv_height {z : D} {c : ℝ} (hρ : HasDerivAt ρ c (g z).1)
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z => (g z).1) z) (v : ℂ) :
    pairDeriv (fun z => (ρ (g z).1, (g z).2)) z v =
      (c * (pairDeriv g z v).1, (pairDeriv g z v).2) := by
  refine Prod.ext ?_ rfl
  have h1 := (hρ.hasFDerivAt.hasMFDerivAt.comp z hg.hasMFDerivAt).mfderiv
  exact (congrArg (fun L : ℂ →L[ℝ] ℝ => L v) h1).trans (mul_comm _ _)

/-- The sign of a common point does not change with the heights. -/
theorem intersectionSign_height {z : D} {w : D'} (h : g z = g' w) {c : ℝ} (hc : 0 < c)
    (hρ : HasDerivAt ρ c (g z).1)
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z => (g z).1) z)
    (hg' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun w => (g' w).1) w) :
    intersectionSign α (fun z => (ρ (g z).1, (g z).2)) (fun w => (ρ (g' w).1, (g' w).2)) z w =
      intersectionSign α g g' z w := by
  have h1 (x : M) (a b a' b' : ℝ × EuclideanSpace ℝ (Fin 3)) : volume α x
      ![(c * a.1, a.2), (c * b.1, b.2), (c * a'.1, a'.2), (c * b'.1, b'.2)] =
        c * volume α x ![a, b, a', b'] := by
    have h2 : (![(c * a.1, a.2), (c * b.1, b.2), (c * a'.1, a'.2), (c * b'.1, b'.2)] : Fin 4 → _) =
        fun i => (c * (![a, b, a', b'] i).1, (![a, b, a', b'] i).2) := by
      funext i
      fin_cases i <;> rfl
    rw [h2, volume, volume, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [intersectionSign, pairDeriv_height hρ hg, pairDeriv_height (h ▸ hρ) hg', h1,
    sign_mul, sign_pos hc, one_mul]

/-- The surface `S` in `[-1, 1] × M`, with the interval stretched to the line. -/
def Parametrisation.stretch (S : Parametrisation M) : Parametrisation M :=
  S.withMap fun z => (Real.artanh (S.map z).1, (S.map z).2)

variable {S S' : Parametrisation M}

/-- The stretched surfaces meet in the same points, with the same signs. -/
theorem IsBoundedSurface.intersectionSign_stretch (hS : IsBoundedSurface α S)
    (hS' : IsBoundedSurface α S') {z : S.Domain} (hz : z ∈ S.interior) {w : S'.Domain}
    (hw : w ∈ S'.interior) :
    (S.stretch.map z = S'.stretch.map w ↔ S.map z = S'.map w) ∧ (S.map z = S'.map w →
      intersectionSign α S.stretch.map S'.stretch.map z w =
        intersectionSign α S.map S'.map z w) := by
  obtain ⟨_, _⟩ := And.intro hS.t2Space hS'.t2Space
  have h1 := hS.height_mem z hz
  refine ⟨?_, fun h => intersectionSign_height h (inv_pos.2 (by nlinarith [h1.1, h1.2]))
    (Real.hasDerivAt_artanh h1) ?_ ?_⟩
  · rw [Prod.ext_iff, Prod.ext_iff]
    exact and_congr_left' (Real.artanh_injOn.eq_iff h1 (hS'.height_mem w hw))
  · exact mdifferentiableAt_fst.comp z ((hS.contMDiffOn.contMDiffAt
      (S.isOpen_interior.mem_nhds hz)).mdifferentiableAt (by simp))
  · exact mdifferentiableAt_fst.comp w ((hS'.contMDiffOn.contMDiffAt
      (S'.isOpen_interior.mem_nhds hw)).mdifferentiableAt (by simp))

/-- The stretched surfaces meet transversally if the surfaces do. -/
theorem IsBoundedSurface.transverseOn_stretch (hS : IsBoundedSurface α S)
    (hS' : IsBoundedSurface α S')
    (h : TransverseOn α S.map S'.map (S.interior ×ˢ S'.interior)) :
    TransverseOn α S.stretch.map S'.stretch.map (S.interior ×ˢ S'.interior) := fun r hr he => by
  obtain ⟨h1, h2⟩ := hS.intersectionSign_stretch hS' hr.1 hr.2
  rw [h1] at he
  rw [h2 he]
  exact h r hr he

/-- **The number of common points** does not change when the interval is stretched. -/
theorem IsBoundedSurface.intersectionCount_stretch (hS : IsBoundedSurface α S)
    (hS' : IsBoundedSurface α S') :
    intersectionCount α S.stretch.map S'.stretch.map (S.interior ×ˢ S'.interior) =
      intersectionCount α S.map S'.map (S.interior ×ˢ S'.interior) := by
  have h1 : S.interior ×ˢ S'.interior ∩ {r | S.stretch.map r.1 = S'.stretch.map r.2} =
      S.interior ×ˢ S'.interior ∩ {r | S.map r.1 = S'.map r.2} := by
    ext r
    exact and_congr_right fun hr => (hS.intersectionSign_stretch hS' hr.1 hr.2).1
  exact finsum_mem_congr h1 fun r hr => (hS.intersectionSign_stretch hS' hr.1.1 hr.1.2).2 hr.2

end EmbeddedContact
