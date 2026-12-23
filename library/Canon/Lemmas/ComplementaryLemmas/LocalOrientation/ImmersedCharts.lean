import Canon.Lemmas.ComplementaryLemmas.LocalOrientation.ComplexCharts
import Canon.Lemmas.Links2.SingularHomology.SimplexFrame
import Mathlib.Geometry.Manifold.Immersion
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The complex orientation of a subset of a complex manifold

Let `Y` be a subset of a complex manifold `X` that is near a point `y` a complex submanifold.
Two charts of `Y` at `y` whose inverses are holomorphic immersions into `X` are holomorphically
compatible, and so they give the same generator of the local homology of `Y` at `y`.
-/

universe u

open CategoryTheory Module AlgebraicTopology Published2.PairHomotopy TopCat
open scoped Topology Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas

/-- Two charts of a subset `Y` of a complex manifold whose inverses are holomorphic immersions at a
point are holomorphically compatible there. -/
theorem differentiableAt_of_isImmersionAt {X E E' : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [ChartedSpace E' X] {Y : Set X} {y : Y} {ψ ψ' : OpenPartialHomeomorph Y E}
    (hy : y ∈ ψ.source) (hy' : y ∈ ψ'.source)
    (hi : Manifold.IsImmersionAt 𝓘(ℂ, E) 𝓘(ℂ, E') ω (fun v => (ψ.symm v : X)) (ψ y))
    (hi' : Manifold.IsImmersionAt 𝓘(ℂ, E) 𝓘(ℂ, E') ω (fun v => (ψ'.symm v : X)) (ψ' y)) :
    DifferentiableAt ℂ (fun v => ψ' (ψ.symm v)) (ψ y) := by
  have h1 : ψ.symm (ψ y) = y := ψ.left_inv hy
  have h2 : ψ'.source ∈ 𝓝 (ψ.symm (ψ y)) := by
    rw [h1]
    exact ψ'.open_source.mem_nhds hy'
  have h3 := ψ.continuousAt_symm (ψ.map_source hy)
  rw [← h1] at hi'
  have h4 := (ContMDiffAt.iff_comp_isImmersionAt (I := 𝓘(ℂ, E)) (x := ψ y)
    (f := fun v => ψ' (ψ.symm v)) hi').2 ⟨(ψ'.continuousOn.continuousAt h2).comp h3,
      hi.contMDiffAt.congr_of_eventuallyEq ?_⟩
  · exact h4.contDiffAt.differentiableAt (by simp)
  · filter_upwards [h3.preimage_mem_nhds h2] with v hv
    exact congrArg Subtype.val (ψ'.left_inv hv)

/-- The edge vectors of the affine simplex with the vertices `-(v₁ + ⋯ + v_n), v₁, …, v_n` form a
basis of the same orientation as `v`. -/
theorem exists_basis_cons_neg_sum {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (v : Basis (Fin n) ℝ E) :
    ∃ b : Basis (Fin n) ℝ E, (∀ i, b i = (Fin.cons (-∑ j, v j) v : Fin (n + 1) → E) i.succ -
      (Fin.cons (-∑ j, v j) v : Fin (n + 1) → E) 0) ∧ b.orientation = v.orientation := by
  have h : v.det (fun i => v i + ∑ j, v j) = 1 + n := by
    have h1 : v.toMatrix (fun i => v i + ∑ j, v j) =
        1 + Matrix.replicateCol (Fin 1) 1 * Matrix.replicateRow (Fin 1) 1 := by
      ext i j
      simp [Basis.toMatrix_apply, Matrix.mul_apply, Matrix.one_apply, Finsupp.single_apply,
        eq_comm]
    refine (congrArg Matrix.det h1).trans
      ((Matrix.det_one_add_replicateCol_mul_replicateRow _ _).trans ?_)
    simp [dotProduct]
  have h0 : 0 < v.det (fun i => v i + ∑ j, v j) := h ▸ by positivity
  obtain ⟨h1, h2⟩ := v.is_basis_iff_det.2 h0.ne'.isUnit
  refine ⟨.mk h1 h2.ge, fun i => ?_, ((v.orientation_eq_iff_det_pos _).2 ?_).symm⟩
  · rw [Basis.mk_apply, Fin.cons_succ, Fin.cons_zero, sub_neg_eq_add]
  · rwa [Basis.coe_mk]

/-- The real basis `e₁, i e₁, …, e_d, i e_d` of `ℂ^d`. -/
def complexFrame {d m : ℕ} (h : m = 2 * d) : Basis (Fin m) ℝ (EuclideanSpace ℂ (Fin d)) :=
  .ofEquivFun (LinearEquiv.symm
    { toFun c := WithLp.toLp 2 fun j => ⟨c ⟨2 * j, by omega⟩, c ⟨2 * j + 1, by omega⟩⟩
      map_add' c c' := rfl
      map_smul' r c := by
        ext j
        exact Complex.ext (Complex.smul_re r ⟨_, _⟩).symm (Complex.smul_im r ⟨_, _⟩).symm
      invFun v i := if (i : ℕ) % 2 = 0 then (v ⟨i / 2, by omega⟩).re else (v ⟨i / 2, by omega⟩).im
      left_inv c := by
        ext i
        dsimp only
        split_ifs with h1
        · exact congrArg c (Fin.ext (by dsimp only; omega))
        · exact congrArg c (Fin.ext (by dsimp only; omega))
      right_inv v := by
        ext j
        refine Complex.ext ?_ ?_
        · dsimp only
          rw [if_pos (by omega)]
          exact congrArg (fun k => (v k).re) (Fin.ext (by dsimp only; omega))
        · dsimp only
          rw [if_neg (by omega)]
          exact congrArg (fun k => (v k).im) (Fin.ext (by dsimp only; omega)) })

/-- The vector with given real coordinates. -/
theorem sum_smul_complexFrame {d m : ℕ} (h : m = 2 * d) (c : Fin m → ℝ) (j : Fin d) :
    (∑ i, c i • complexFrame h i) j = ⟨c ⟨2 * j, by omega⟩, c ⟨2 * j + 1, by omega⟩⟩ := by
  rw [← Basis.equivFun_symm_apply, complexFrame, Basis.equivFun_ofEquivFun]
  rfl

/-- The affine simplex with the vertices `-(v₁ + ⋯ + v_m), v₁, …, v_m`. -/
theorem affine_cons_neg_sum {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {m : ℕ} (v : Fin m → E)
    (t : stdSimplex ℝ (Fin (m + 1))) :
    SingularSimplex.affine (Fin.cons (-∑ i, v i) v : Fin (m + 1) → E) t =
      ∑ i : Fin m, (t i.succ - t 0) • v i := by
  rw [SingularSimplex.affine_apply, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
  module

/-- The affine simplex around `0` with the vertices `-(v₁ + ⋯ + v_m), v₁, …, v_m` for the real basis
`v = e₁, i e₁, …, e_d, i e_d` of `ℂ^d`. -/
def complexSimplex {d m : ℕ} (h : m = 2 * d) :
    C(stdSimplex ℝ (Fin (m + 1)), EuclideanSpace ℂ (Fin d)) :=
  SingularSimplex.affine (Fin.cons (-∑ i, complexFrame h i) (complexFrame h))

/-- The coordinates of the points of this simplex. -/
theorem complexSimplex_apply {d m : ℕ} (h : m = 2 * d) (t : stdSimplex ℝ (Fin (m + 1)))
    (j : Fin d) : complexSimplex h t j =
      ⟨t ⟨2 * j + 1, by omega⟩ - t 0, t ⟨2 * j + 2, by omega⟩ - t 0⟩ := by
  rw [complexSimplex, affine_cons_neg_sum, sum_smul_complexFrame]
  rfl

/-- Its barycentre is `0`. -/
theorem complexSimplex_barycenter {d m : ℕ} (h : m = 2 * d) :
    complexSimplex h stdSimplex.barycenter = 0 :=
  (affine_cons_neg_sum _ _).trans
    (Finset.sum_eq_zero fun _ _ => smul_eq_zero_of_left (sub_self _) _)

/-- The barycentre is an inner point of the standard simplex. -/
theorem barycenter_pos {n : ℕ} (k : Fin (n + 1)) :
    0 < (stdSimplex.barycenter : stdSimplex ℝ (Fin (n + 1))) k := by
  change (0 : ℝ) < ((Fintype.card (Fin (n + 1)) : ℝ))⁻¹
  rw [Fintype.card_fin]
  positivity

/-- The boundary of this simplex does not contain `0`. -/
theorem complexSimplex_ne_zero {d m : ℕ} (h : m = 2 * d) {t : stdSimplex ℝ (Fin (m + 1))}
    (ht : ∃ i, t i = 0) : complexSimplex h t ≠ 0 := by
  obtain ⟨b, hb, -⟩ := exists_basis_cons_neg_sum (complexFrame h)
  rw [← complexSimplex_barycenter h]
  exact affine_ne_of_exists_eq_zero hb barycenter_pos ht

/-- A singular simplex that a chart with `ψ y = 0` carries to the simplex of the complex orientation
has its boundary in the complement of `y`. -/
theorem mem_compl_of_complexChart {Y : Type*} [TopologicalSpace Y] {y : Y} {d m : ℕ} (h : m = 2 * d)
    {ψ : OpenPartialHomeomorph Y (EuclideanSpace ℂ (Fin d))}
    {τ : C(stdSimplex ℝ (Fin (m + 1)), Y)} (h0 : ψ y = 0)
    (hτ : ∀ t, τ t ∈ ψ.source ∧ ∀ j : Fin d,
      ψ (τ t) j = ⟨t ⟨2 * j + 1, by omega⟩ - t 0, t ⟨2 * j + 2, by omega⟩ - t 0⟩)
    (t : stdSimplex ℝ (Fin (m + 1))) (ht : ∃ i, t i = 0) : τ t ∈ ({y}ᶜ : Set Y) := fun hy =>
  complexSimplex_ne_zero h ht ((PiLp.ext fun j => (complexSimplex_apply h t j).trans
    ((hτ t).2 j).symm).trans ((congrArg ψ hy).trans h0))

variable (R : Type u) [CommRing R] {X : TopCat.{u}} {d e m : ℕ} (h : m = 2 * d)
  [ChartedSpace (EuclideanSpace ℂ (Fin e)) X] {Y : Set X} {y : Y}
  {ψ ψ' : OpenPartialHomeomorph Y (EuclideanSpace ℂ (Fin d))}
  {τ τ' : C(stdSimplex ℝ (Fin (m + 1)), Y)}

/-- Let `ψ` and `ψ'` be charts at `y` of a subset `Y` of a complex manifold whose inverses are
holomorphic immersions.  If `ψ` carries the singular simplex `τ` to the simplex of the complex
orientation, and `ψ'` carries `τ'` to an affine simplex around `ψ' y` with a frame of the complex
orientation, then `τ` and `τ'` have the same class in the local homology of `Y` at `y`. -/
theorem simplexClass_eq_of_isImmersionAt_of_affine (hy : y ∈ ψ.source) (h0 : ψ y = 0)
    (hi : Manifold.IsImmersionAt 𝓘(ℂ, EuclideanSpace ℂ (Fin d)) 𝓘(ℂ, EuclideanSpace ℂ (Fin e)) ω
      (fun v => (ψ.symm v : X)) 0)
    (hτ : ∀ t, τ t ∈ ψ.source ∧ ψ (τ t) = complexSimplex h t)
    (hi' : Manifold.IsImmersionAt 𝓘(ℂ, EuclideanSpace ℂ (Fin d)) 𝓘(ℂ, EuclideanSpace ℂ (Fin e)) ω
      (fun v => (ψ'.symm v : X)) (ψ' y))
    {a : Fin (m + 1) → EuclideanSpace ℂ (Fin d)}
    (hτ' : ∀ t, τ' t ∈ ψ'.source ∧ ψ' (τ' t) = SingularSimplex.affine a t)
    {t₀ : stdSimplex ℝ (Fin (m + 1))} (ht₀ : ∀ k, 0 < t₀ k) (h₀ : τ' t₀ = y)
    {b : Basis (Fin m) ℝ (EuclideanSpace ℂ (Fin d))} (hb : ∀ i, b i = a i.succ - a 0)
    (hor : b.orientation = (complexFrame h).orientation) :
    simplexClass R (X := of Y) {y}ᶜ τ = simplexClass R (X := of Y) {y}ᶜ τ' := by
  have hy' : y ∈ ψ'.source := h₀ ▸ (hτ' t₀).1
  obtain ⟨b₀, hb₀, hb₀'⟩ := exists_basis_cons_neg_sum (complexFrame h)
  have h1 : τ stdSimplex.barycenter = y :=
    ψ.injOn (hτ _).1 hy ((hτ _).2.trans ((complexSimplex_barycenter h).trans h0.symm))
  rw [← h0] at hi
  exact simplexClass_eq_of_complexCharts R (X := of Y) ψ ψ'
    (differentiableAt_of_isImmersionAt hy hy' hi hi')
    (differentiableAt_of_isImmersionAt hy' hy hi' hi) hτ hτ' barycenter_pos ht₀ h1 h₀ hb₀ hb
    (hb₀'.trans hor.symm)

/-- **The complex orientation of a subset of a complex manifold.**  Two charts at `y` of a subset of
a complex manifold that map `y` to `0` and whose inverses are holomorphic immersions give the same
local orientation at `y`. -/
theorem simplexClass_eq_of_isImmersionAt (hy : y ∈ ψ.source) (h0 : ψ y = 0)
    (hi : Manifold.IsImmersionAt 𝓘(ℂ, EuclideanSpace ℂ (Fin d)) 𝓘(ℂ, EuclideanSpace ℂ (Fin e)) ω
      (fun v => (ψ.symm v : X)) 0)
    (hτ : ∀ t, τ t ∈ ψ.source ∧ ∀ j : Fin d,
      ψ (τ t) j = ⟨t ⟨2 * j + 1, by omega⟩ - t 0, t ⟨2 * j + 2, by omega⟩ - t 0⟩)
    (hy' : y ∈ ψ'.source) (h0' : ψ' y = 0)
    (hi' : Manifold.IsImmersionAt 𝓘(ℂ, EuclideanSpace ℂ (Fin d)) 𝓘(ℂ, EuclideanSpace ℂ (Fin e)) ω
      (fun v => (ψ'.symm v : X)) 0)
    (hτ' : ∀ t, τ' t ∈ ψ'.source ∧ ∀ j : Fin d,
      ψ' (τ' t) j = ⟨t ⟨2 * j + 1, by omega⟩ - t 0, t ⟨2 * j + 2, by omega⟩ - t 0⟩) :
    simplexClass R (X := of Y) {y}ᶜ τ = simplexClass R (X := of Y) {y}ᶜ τ' := by
  obtain ⟨b, hb, hb'⟩ := exists_basis_cons_neg_sum (complexFrame h)
  have h1 (t : stdSimplex ℝ (Fin (m + 1))) : ψ (τ t) = complexSimplex h t :=
    PiLp.ext fun j => ((hτ t).2 j).trans (complexSimplex_apply h t j).symm
  have h1' (t : stdSimplex ℝ (Fin (m + 1))) : ψ' (τ' t) = complexSimplex h t :=
    PiLp.ext fun j => ((hτ' t).2 j).trans (complexSimplex_apply h t j).symm
  exact simplexClass_eq_of_isImmersionAt_of_affine R h hy h0 hi (fun t => ⟨(hτ t).1, h1 t⟩)
    (by rwa [h0']) (fun t => ⟨(hτ' t).1, h1' t⟩) barycenter_pos
    (ψ'.injOn (hτ' _).1 hy' ((h1' _).trans ((complexSimplex_barycenter h).trans h0'.symm))) hb hb'

end ComplementaryLemmas
