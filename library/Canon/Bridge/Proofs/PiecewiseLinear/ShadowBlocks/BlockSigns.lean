/-
Signs of self-bijections of cells with a flat model.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.EuclideanOrientation
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.Dichotomy
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.SphereLinks

/-!
# Signs in a chart

A complex in `ℝⁿ` is oriented by the signs of determinants, for which signed volumes are positive
multiples of determinants.  So a bijection of a cell that is, in a chart onto the cube, an affine
map reversing determinants reverses every orientation.

## Main results

* `HandleCalculus.exists_manifold_plBall`: the cube as a combinatorial manifold.
* `HandleCalculus.exists_pos_rowsDet`: signed volumes in `ℝⁿ`.
* `HandleCalculus.hasSign_neg_one_of_chart`: reflections in charts.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Geometry.SimplicialComplex.Orientation Matrix Canon
  Canon.Ends
open StandardSimplex (verts affineIndependent_verts)

namespace HandleCalculus

/-- The cube is the space of a combinatorial manifold with boundary. -/
theorem exists_manifold_plBall (m : ℕ) :
    ∃ C : SimplicialComplex ℝ (Fin (m + 1) → ℝ),
      C.IsCombinatorialManifoldWithBoundary (m + 1) ∧ C.space = plBall (m + 1) := by
  classical
  set Δ := faceComplex (verts (m + 1)) (affineIndependent_verts (m + 1))
  obtain ⟨v, hv⟩ : (verts (m + 1)).Nonempty := Finset.card_pos.1 (by rw [card_verts]; omega)
  have hvΔ : ({v} : Finset _) ∈ Δ.faces :=
    ⟨Finset.singleton_nonempty v, Finset.singleton_subset_iff.2 hv⟩
  obtain ⟨R, ⟨j, hj, -⟩, -⟩ := exists_isPLCell_starComplex_of_ball (m := m) finite_faceComplex hvΔ
    (by rw [link_faceComplex hv]
        exact isCombinatorialBall_faceComplex _
          (by rw [Finset.card_erase_of_mem hv, card_verts]; omega))
  have hstar : (starComplex Δ v).space = Δ.space := by
    refine congrArg SimplicialComplex.space (SimplicialComplex.ext (Set.ext fun t ↦
      ⟨fun h ↦ h.1, fun h ↦ ⟨h, Finset.insert_nonempty v t, Finset.insert_subset hv h.2⟩⟩))
  obtain ⟨C, hC, hCs⟩ := exists_complex_plBall (m + 1)
  exact ⟨C, isCombinatorialManifoldWithBoundary_of_bijOn
    (isCombinatorialManifoldWithBoundary_sphere_or_ball finite_faceComplex
      (.inr (isCombinatorialBall_faceComplex _ (card_verts _)))) hC
    (f := j) (by rw [hCs, ← hstar]; exact hj), hCs⟩

/-- In `ℝⁿ` a signed volume is a positive multiple of the determinant. -/
theorem exists_pos_rowsDet {n : ℕ} {C : SimplicialComplex ℝ (Fin n → ℝ)}
    {p : Fin (n + 1) → Fin n → ℝ} {c : ℝ}
    (h : (euclideanOrientation C).HasSignedVolume p c) : ∃ k > 0, c = k * rowsDet p := by
  obtain ⟨u, M, hu, -, hM1, hp, rfl⟩ := h
  have hne := rowsDet_ne_zero (SimplicialComplex.affineIndependent_of_isOrderedFace hu)
  refine ⟨((euclideanOrientation C).toFun u : ℝ) * rowsDet u / rowsDet u ^ 2,
    div_pos (euclideanOrientation_apply hu) (by positivity), ?_⟩
  have hdet : rowsDet p = M.det * rowsDet u := by
    rw [rowsDet, rowsDet, ← det_mul]
    congr 1
    ext i j
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · simp [Matrix.mul_apply, hM1]
    · simp [Matrix.mul_apply, hp, Finset.sum_apply]
  rw [hdet]
  field_simp

/-- Changing the sign of the last coordinate reflects the cube and reverses determinants. -/
theorem exists_cubeReflection (m : ℕ) :
    ∃ r : (Fin (m + 1) → ℝ) →ᴬ[ℝ] (Fin (m + 1) → ℝ),
      BijOn r (plBall (m + 1)) (plBall (m + 1)) ∧
      (∀ p : Fin (m + 2) → Fin (m + 1) → ℝ, rowsDet (r ∘ p) = -rowsDet p) ∧
      ∀ x j, r x j = if j = Fin.last m then -(x j) else x j := by
  let r : (Fin (m + 1) → ℝ) →ᴬ[ℝ] (Fin (m + 1) → ℝ) := (ContinuousLinearMap.pi fun j ↦
    if j = Fin.last m then -ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℝ) j
    else ContinuousLinearMap.proj j).toContinuousAffineMap
  have hr : ∀ p j, r p j = if j = Fin.last m then -(p j) else p j := fun p j ↦ by
    simp only [r, ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousLinearMap.coe_pi']
    split_ifs <;> simp
  have hrr : ∀ p, r (r p) = p := fun p ↦ funext fun j ↦ by
    rw [hr, hr]
    split_ifs <;> simp
  have hrm : MapsTo r (plBall (m + 1)) (plBall (m + 1)) := fun p hp j ↦ by
    rw [hr]
    split_ifs <;> simpa using hp j
  refine ⟨r, InvOn.bijOn ⟨fun p _ ↦ hrr p, fun p _ ↦ hrr p⟩ hrm hrm, fun p ↦ ?_, hr⟩
  let d : Fin (m + 2) → ℝ := Fin.cons 1 fun j ↦ if j = Fin.last m then -1 else 1
  have hmul : (Matrix.of fun a ↦ (Fin.cons 1 ((r ∘ p) a) : Fin (m + 2) → ℝ)) =
      (Matrix.of fun a ↦ (Fin.cons 1 (p a) : Fin (m + 2) → ℝ)) * Matrix.diagonal d := by
    ext a j
    rw [Matrix.mul_diagonal]
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · simp [d]
    · simp only [Matrix.of_apply, Fin.cons_succ, Function.comp_apply, hr, d]
      split_ifs <;> simp
  rw [rowsDet, rowsDet, hmul, det_mul, det_diagonal]
  simp [d, Fin.prod_univ_succ (n := m + 1), Finset.prod_ite_eq']

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {m : ℕ} {K P₀ : SimplicialComplex ℝ E} {q : E → Fin (m + 1) → ℝ}

/-- **Reflections in charts.**  A self-bijection that is an affine map reversing determinants in a
chart onto the cube reverses orientation. -/
theorem hasSign_neg_one_of_chart (hK : K.faces.Finite) (hKc : ∀ s ∈ K.faces, s.card ≤ m + 2)
    (ω : K.Orientation (m + 1)) (hP₀ : P₀.IsCombinatorialManifoldWithBoundary (m + 1))
    (hconn : IsConnected P₀.space) (hPK : P₀.space ⊆ K.space)
    (hq : IsPiecewiseAffineBijOn q P₀.space (plBall (m + 1))) {σ : E → E}
    (hσ : IsPiecewiseAffineBijOn σ P₀.space P₀.space)
    {r : (Fin (m + 1) → ℝ) →ᴬ[ℝ] (Fin (m + 1) → ℝ)}
    (hr : BijOn r (plBall (m + 1)) (plBall (m + 1)))
    (hdet : ∀ p : Fin (m + 2) → Fin (m + 1) → ℝ, rowsDet (r ∘ p) = -rowsDet p)
    (hσr : ∀ y ∈ P₀.space, q (σ y) = r (q y)) : HasSign ω ω σ P₀.space (-1) := by
  obtain ⟨C, hC, hCs⟩ := exists_manifold_plBall m
  have hCc : ∀ s ∈ C.faces, s.card ≤ m + 2 := fun s hs ↦
    card_le_of_isCombinatorialManifoldWithBoundary hC hs
  rw [← hCs] at hq hr
  obtain ⟨ε, hε, hsq, -⟩ := exists_hasSign hK hC.1 hKc hCc ω (euclideanOrientation C) hP₀ hconn
    hPK hC.1 subset_rfl hq
  have hsr : HasSign (euclideanOrientation C) (euclideanOrientation C) r C.space (-1) := by
    intro p c c' _ _ hc hc'
    obtain ⟨k, hk, rfl⟩ := exists_pos_rowsDet hc
    obtain ⟨k', hk', rfl⟩ := exists_pos_rowsDet hc'
    rw [hdet]
    nlinarith [mul_nonneg (mul_nonneg hk.le hk'.le) (mul_self_nonneg (rowsDet p))]
  obtain ⟨k, hk, hkinv⟩ := exists_symm_space hP₀.1 hq
  have hback : HasSign (euclideanOrientation C) ω k C.space ε :=
    hsq.symm hk.bijOn.mapsTo fun y hy ↦ hkinv.2 hy
  have hrq : IsPiecewiseAffineBijOn (r ∘ q) P₀.space C.space :=
    (IsPiecewiseAffineBijOn.of_affine r hr).comp hq
  have h₁ := hsq.comp_bijOn hK hC.1 hKc hCc hP₀.1 hC.1 hPK subset_rfl hq
    (isPiecewiseAffineOn_continuousAffineMap r _) hsr
  have h₂ := h₁.comp_bijOn hK hC.1 hKc hCc hP₀.1 hC.1 hPK subset_rfl hrq
    hk.isPiecewiseAffineOn hback
  rw [show ε * -1 * ε = -1 by rcases hε with rfl | rfl <;> norm_num] at h₂
  refine h₂.congr fun y hy ↦ ?_
  rw [Function.comp_apply, Function.comp_apply, ← hσr y hy, hkinv.1 (hσ.bijOn.mapsTo hy)]

end HandleCalculus
