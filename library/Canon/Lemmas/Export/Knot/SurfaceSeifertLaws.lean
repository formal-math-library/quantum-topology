import Canon.Export.Knot.SurfaceSeifertMatrix
import Canon.Lemmas.Export.Knot.SeifertCongruence
import Canon.Lemmas.GordonLitherland.Branched.InteriorLoops
import Canon.Lemmas.Knot.SeifertUnimodular

/-!
# The Seifert matrices of one surface

The matrices of the Seifert pairing of one oriented surface are exactly the congruence class of any
of them under unimodular integer matrices. For a surface of genus `g` with one boundary circle they
have size `2 g`, and the antisymmetric part `S - Sᵀ`, the intersection form, has determinant one.

## Main results

* `Export.IsSurfaceSeifertMatrix.congr`, `Export.IsSurfaceSeifertMatrix.iff_congr`
* `Export.IsSurfaceSeifertMatrix.size_eq_and_det_sub_transpose`,
  `Export.IsSurfaceSeifertMatrix.det_sub_transpose`
-/

open Knot
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace Export.IsSurfaceSeifertMatrix

variable {n r : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {S : Matrix (Fin r) (Fin r) ℤ}

/-- **Change of basis**: a unimodular integer matrix turns a Seifert matrix of a surface into
another. -/
theorem congr (h : IsSurfaceSeifertMatrix L F ν S) {P : Matrix (Fin r) (Fin r) ℤ}
    (hP : IsUnit P.det) : IsSurfaceSeifertMatrix L F ν (Pᵀ * S * P) := by
  obtain ⟨hor, x₀, a, b, hsm, hrep, hS⟩ := h
  obtain ⟨⟨g, hg⟩, hint, hedge, hν, hunit, ho⟩ := id hor
  let b' := b.map (Matrix.toLinearEquiv b P hP)
  have hb' : ∀ i, b' i = ∑ j, P j i • b j := fun i => by
    simp [b', Matrix.toLinearEquiv, Matrix.toLin_self]
  choose γ hγ hbγ using hrep
  choose γ' hγ' using fun i => QuotientGroup.mk_surjective (Additive.toMul (b' i))
  choose a' hsm' hrep' _ using fun i =>
    GordonLitherland.exists_contDiff_representsLoop_notMem
      (isConnected_iff_connectedSpace.2 hg.connectedSpace) L.isClosed_carrier hint hedge (γ' i)
  have hb'γ : ∀ i, b' i = Additive.ofMul (Abelianization.of (γ' i)) := fun i =>
    (congrArg Additive.ofMul (hγ' i)).symm
  have key := eventually_curveLinkingNumber_eq_sum (isCompact_iff_compactSpace.2 hg.compactSpace)
    hint hedge hν hunit (fun c w h1 h2 => (ho c w h1 h2).1) a γ hγ hsm a' γ' hrep' hsm' P
    fun i => by rw [← hb'γ, hb']; simp only [hbγ]
  refine ⟨hor, x₀, a', b', hsm', fun i => ⟨γ' i, hrep' i, hb'γ i⟩, ?_⟩
  filter_upwards [key, hS] with ε h1 h2 i k
  refine Eq.trans ?_ (h1 i k).symm
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [h2 j l]
  rfl

/-- **One congruence class**: the Seifert matrices of a surface are the matrices congruent to any
one of them under unimodular integer matrices. -/
theorem iff_congr (h : IsSurfaceSeifertMatrix L F ν S) (S' : Matrix (Fin r) (Fin r) ℤ) :
    IsSurfaceSeifertMatrix L F ν S' ↔
      ∃ P : Matrix (Fin r) (Fin r) ℤ, IsUnit P.det ∧ S' = Pᵀ * S * P := by
  refine ⟨fun h' => ?_, fun ⟨P, hP, e⟩ => e ▸ h.congr hP⟩
  obtain ⟨-, P, Q, hPQ, -, e⟩ := exists_congr_of_onSurface h.1 h.2 h'.2
  exact ⟨P, (Matrix.isUnit_iff_isUnit_det P).1 (IsUnit.of_mul_eq_one _ hPQ), e⟩

/-- The Seifert matrices of a surface have one size. -/
theorem size_eq (h : IsSurfaceSeifertMatrix L F ν S) {r' : ℕ} {S' : Matrix (Fin r') (Fin r') ℤ}
    (h' : IsSurfaceSeifertMatrix L F ν S') : r = r' :=
  (exists_congr_of_onSurface h.1 h.2 h'.2).1

/-- **The intersection form**: for a surface of genus `g` of a knot, the Seifert matrices have size
`2 g`, and `S - Sᵀ` has determinant one. -/
theorem size_eq_and_det_sub_transpose {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsSurfaceSeifertMatrix K F ν S) {g : ℕ} (hg : Surface.IsOfType F g 1 0) :
    r = 2 * g ∧ (S - Sᵀ).det = 1 := by
  obtain ⟨⟨-, hint, hedge, hν, hunit, ho⟩, x₀, a, b, hsm, hrep, hS⟩ := h
  exact det_seifertMatrix_sub_transpose K.isClosed_carrier
    (isCompact_iff_compactSpace.2 hg.compactSpace) hint hedge hν hunit
    (fun γ w h1 h2 => (ho γ w h1 h2).1) hg
    (fun p => ⟨fun hpl hp => (hedge p hp).not_isPlanarAt hp hpl,
      fun hp => (hint p ⟨p.2, hp⟩).isPlanarAt⟩) a hsm b hrep S hS

/-- **The intersection form is unimodular**: for a surface of a knot, `S - Sᵀ` has determinant
one. -/
theorem det_sub_transpose {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsSurfaceSeifertMatrix K F ν S) : (S - Sᵀ).det = 1 :=
  have ⟨_, hg⟩ := h.1.1
  (h.size_eq_and_det_sub_transpose hg).2

end Export.IsSurfaceSeifertMatrix
