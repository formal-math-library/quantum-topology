/-
The map from the spine complex to the chains of the subdivided truncated triangulation.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Truncated.Transport
import Canon.Lemmas.SpineCalculus.OneLoop.Spine
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The spine inside the truncated triangulation

A tetrahedron of the spine goes to its centre, a face to the two segments through the centre of
the face between the centres at its sides, and an edge to the disc of the triangles around it.
With the coefficients carried by the frames of the edge this commutes with the boundaries.

## Main definitions

* `SpineCalculus.OneLoop.Truncated.inclMatrix`: the matrices of the map.

## Main results

* `SpineCalculus.OneLoop.Truncated.twistedBoundary_mul_inclMatrix`: a chain map.
* `SpineCalculus.OneLoop.Truncated.faceHom_crossVec`: the image of a crossing.
-/

noncomputable section

open Finset Equiv Matrix TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.OneLoop.Truncated

/-! ### Shapes -/

/-- The segment from a set to a smaller one. -/
def segShape (A B : Dims) (h : B.1 ⊂ A.1) : Shape 1 :=
  ⟨![A, B], fun i j hij => by
    fin_cases i <;> fin_cases j <;> first | exact h | simp at hij⟩

/-- The set of the three positive dimensions. -/
def allDims : Dims := ⟨{1, 2, 3}, by decide⟩

/-- The first dimension of an order of the positive ones. -/
def firstDim (σ : Perm (Fin 3)) : Dims :=
  ⟨{(σ 0).succ}, ⟨singleton_nonempty _, fun e => Fin.succ_ne_zero _ (singleton_injective e)⟩⟩

/-- The first two dimensions of an order of the positive ones. -/
def firstTwo (σ : Perm (Fin 3)) : Dims :=
  ⟨{(σ 0).succ, (σ 1).succ}, ⟨insert_nonempty _ _, by revert σ; decide +kernel⟩⟩

/-- The last side of a triangle. -/
def lowShape (σ : Perm (Fin 3)) : Shape 1 :=
  segShape (firstTwo σ) (firstDim σ) (by revert σ; decide +kernel)

/-- The middle side of a triangle. -/
def midShape (σ : Perm (Fin 3)) : Shape 1 :=
  segShape allDims (firstDim σ) (by revert σ; decide +kernel)

/-- The first side of a triangle. -/
def highShape (σ : Perm (Fin 3)) : Shape 1 :=
  segShape allDims (firstTwo σ) (by revert σ; decide +kernel)

/-- The triangle of an order of the positive dimensions. -/
def triShape (σ : Perm (Fin 3)) : Shape 2 :=
  ⟨![allDims, firstTwo σ, firstDim σ], by
    intro i j hij
    revert σ i j
    decide +kernel⟩

/-- The sides of a triangle. -/
theorem select_triShape (σ : Perm (Fin 3)) :
    (triShape σ).select (Fin.succAbove 0) (Fin.strictMono_succAbove 0) = lowShape σ ∧
      (triShape σ).select (Fin.succAbove 1) (Fin.strictMono_succAbove 1) = midShape σ ∧
      (triShape σ).select (Fin.succAbove 2) (Fin.strictMono_succAbove 2) = highShape σ := by
  refine ⟨?_, ?_, ?_⟩ <;> refine Subtype.ext (funext fun i => ?_) <;> fin_cases i <;> rfl

/-- The ends of a segment. -/
theorem select_segShape (A B : Dims) (h : B.1 ⊂ A.1) :
    (segShape A B h).select (Fin.succAbove 0) (Fin.strictMono_succAbove 0) = pointShape B ∧
      (segShape A B h).select (Fin.succAbove 1) (Fin.strictMono_succAbove 1) = pointShape A := by
  refine ⟨?_, ?_⟩ <;> refine Subtype.ext (funext fun i => ?_) <;> fin_cases i <;> rfl

/-- The rotation of the positive dimensions that puts the cells `2`, `3` first. -/
def sideOrder : Perm (Fin 3) := finRotate 3

variable {M : Type} [TopologicalSpace M] {T : GluedTetrahedra M} (hI : ∀ t a, T.ideal t a)
  {x₀ : M} (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t))
  (ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)

/-- The twisted chains of the triangulation. -/
abbrev Chains (n : ℕ) : Type :=
  (triangulation hI).Simplex n × Fin 3 → ℂ

/-! ### Linearity -/

/-- A simplex at a flag, linear in the coefficient. -/
def chainHom {n : ℕ} (c : Shape n) (x : Flag T) : (Fin 3 → ℂ) →ₗ[ℂ] Chains hI n where
  toFun := chainAt hI γ ρ c x
  map_add' := chainAt_add hI γ ρ c x
  map_smul' := chainAt_smul hI γ ρ c x

/-- The twisted boundary, as a linear map. -/
def boundaryHom (n : ℕ) : Chains hI (n + 1) →ₗ[ℂ] Chains hI n :=
  Matrix.mulVecLin
    ((triangulation hI).twistedBoundary (Hyperbolic.adjointPSL.comp ρ) (lifts γ) n)

/-- The boundary of a segment. -/
theorem boundaryHom_segShape (A B : Dims) (h : B.1 ⊂ A.1) (x : Flag T) (u : Fin 3 → ℂ) :
    boundaryHom hI γ ρ 0 (chainHom hI γ ρ (segShape A B h) x u) =
      chainHom hI γ ρ (pointShape B) x u - chainHom hI γ ρ (pointShape A) x u := by
  obtain ⟨h0, h1⟩ := select_segShape A B h
  refine (twistedBoundary_mulVec_chainAt hI γ ρ (segShape A B h) x u).trans ?_
  rw [Fin.sum_univ_two, h0, h1]
  simp [chainHom, sub_eq_add_neg]

/-- The boundary of a triangle. -/
theorem boundaryHom_triShape (σ : Perm (Fin 3)) (x : Flag T) (u : Fin 3 → ℂ) :
    boundaryHom hI γ ρ 1 (chainHom hI γ ρ (triShape σ) x u) =
      chainHom hI γ ρ (lowShape σ) x u - chainHom hI γ ρ (midShape σ) x u +
        chainHom hI γ ρ (highShape σ) x u := by
  obtain ⟨h0, h1, h2⟩ := select_triShape σ
  refine (twistedBoundary_mulVec_chainAt hI γ ρ (triShape σ) x u).trans ?_
  rw [Fin.sum_univ_three, h0, h1, h2]
  simp [chainHom, sub_eq_add_neg]

/-! ### The pieces -/

/-- Two segments with a common centre, from the first cell to the second of an order. -/
def segPair (σ : Perm (Fin 3)) (x : Flag T) : (Fin 3 → ℂ) →ₗ[ℂ] Chains hI 1 :=
  chainHom hI γ ρ (lowShape σ) x - chainHom hI γ ρ (lowShape (σ * swap 0 1)) x

/-- The six triangles of the chamber of a flag on the positive dimensions. -/
def chamber (x : Flag T) : (Fin 3 → ℂ) →ₗ[ℂ] Chains hI 2 :=
  ∑ σ : Perm (Fin 3), ((Perm.sign σ : ℤ) : ℂ) • chainHom hI γ ρ (triShape σ) x

/-- A signed sum over orders that an odd renumbering keeps vanishes. -/
theorem sum_sign_smul_eq_zero {k : ℕ} {A : Type*} [AddCommGroup A] [Module ℂ A]
    (F : Perm (Fin k) → A) (τ : Perm (Fin k)) (hτ : Perm.sign τ = -1)
    (hF : ∀ σ, F (σ * τ) = F σ) : ∑ σ, ((Perm.sign σ : ℤ) : ℂ) • F σ = 0 := by
  have e := Equiv.sum_comp (Equiv.mulRight τ) fun σ => ((Perm.sign σ : ℤ) : ℂ) • F σ
  simp only [Equiv.coe_mulRight, Perm.sign_mul, hτ, hF, mul_neg, mul_one, Units.val_neg,
    Int.cast_neg, neg_smul, sum_neg_distrib] at e
  have h2 : (2 : ℂ) • ∑ σ, ((Perm.sign σ : ℤ) : ℂ) • F σ = 0 := by
    rw [two_smul]
    conv_lhs => arg 1; rw [← e]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- The boundary of a chamber. -/
theorem boundaryHom_chamber (x : Flag T) (u : Fin 3 → ℂ) :
    boundaryHom hI γ ρ 1 (chamber hI γ ρ x u) =
      segPair hI γ ρ sideOrder x u + segPair hI γ ρ 1 x u +
        segPair hI γ ρ (sideOrder * sideOrder) x u := by
  have hmid : ∀ σ, midShape (σ * swap 1 2) = midShape σ := by decide +kernel
  have hhigh : ∀ σ, highShape (σ * swap 0 1) = highShape σ := by decide +kernel
  simp only [chamber, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    boundaryHom_triShape, smul_add, smul_sub, sum_add_distrib, sum_sub_distrib]
  rw [sum_sign_smul_eq_zero (fun σ => chainHom hI γ ρ (midShape σ) x u) (swap 1 2) (by decide)
      fun σ => by rw [hmid],
    sum_sign_smul_eq_zero (fun σ => chainHom hI γ ρ (highShape σ) x u) (swap 0 1) (by decide)
      fun σ => by rw [hhigh],
    sub_zero, add_zero,
    show (univ : Finset (Perm (Fin 3))) = {sideOrder, sideOrder * swap 0 1, 1, 1 * swap 0 1,
      sideOrder * sideOrder, sideOrder * sideOrder * swap 0 1} by decide +kernel]
  have hs : Perm.sign sideOrder = 1 ∧ Perm.sign (swap (0 : Fin 3) 1) = -1 := by decide
  rw [sum_insert (by decide +kernel), sum_insert (by decide +kernel),
    sum_insert (by decide +kernel), sum_insert (by decide +kernel),
    sum_insert (by decide +kernel), sum_singleton]
  simp only [segPair, LinearMap.sub_apply, Perm.sign_mul, hs.1, hs.2, map_one, mul_one, one_mul,
    Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_smul, neg_smul]
  abel

/-- The flag of a side: any with the apex last. -/
def sideFlag (s : T.Tet × Fin 4) : Flag T :=
  (s.1, swap 3 s.2)

/-- The two segments at a side only depend on the side. -/
theorem segPair_sideOrder_eq (t : T.Tet) (π : Perm (Fin 4)) (u : Fin 3 → ℂ) :
    segPair hI γ ρ sideOrder (t, π) u = segPair hI γ ρ sideOrder (sideFlag (t, π 3)) u := by
  have key : ∀ σ ∈ ({sideOrder, sideOrder * swap 0 1} : Finset (Perm (Fin 3))),
      ∀ ν : Perm (Fin 4), ν 3 = 3 →
        ∀ d ∈ ((lowShape σ).1 0).1, ∀ i, ν i ≤ d ↔ i ≤ d := by decide +kernel
  simp only [segPair, LinearMap.sub_apply, chainHom, LinearMap.coe_mk, AddHom.coe_mk, sideFlag]
  congr 1 <;> refine chainAt_sameTet hI γ ρ _ (fun d hd i => ?_) u
  · exact key _ (by simp) ((swap 3 (π 3))⁻¹ * π) (by simp [Perm.mul_apply]) d hd i
  · exact key _ (by simp) ((swap 3 (π 3))⁻¹ * π) (by simp [Perm.mul_apply]) d hd i

/-- The centre of a tetrahedron. -/
def centreHom (t : T.Tet) : (Fin 3 → ℂ) →ₗ[ℂ] Chains hI 0 :=
  chainHom hI γ ρ (pointShape ⟨{3}, by decide⟩) (t, 1)

/-- The boundary of the two segments at a side: the centre of the side less that of its
tetrahedron. -/
theorem boundaryHom_segPair_sideOrder (x : Flag T) (u : Fin 3 → ℂ) :
    boundaryHom hI γ ρ 0 (segPair hI γ ρ sideOrder x u) =
      chainHom hI γ ρ (pointShape ⟨{2}, by decide⟩) x u - centreHom hI γ ρ x.1 u := by
  have h1 : firstDim sideOrder = ⟨{2}, by decide⟩ := by decide +kernel
  have h2 : firstDim (sideOrder * swap 0 1) = ⟨{3}, by decide⟩ := by decide +kernel
  have h3 : firstTwo (sideOrder * swap 0 1) = firstTwo sideOrder := by decide +kernel
  have hc : chainHom hI γ ρ (pointShape ⟨{3}, by decide⟩) x u = centreHom hI γ ρ x.1 u :=
    chainAt_sameTet hI γ ρ _ (fun d hd i => by
      obtain rfl : d = 3 := mem_singleton.1 hd
      exact ⟨fun _ => Fin.le_last i, fun _ => Fin.le_last _⟩) u
  simp only [segPair, LinearMap.sub_apply, map_sub, lowShape, boundaryHom_segShape, h1, h2, h3, hc]
  abel

/-! ### The map -/

variable (V : VertexLift T)

/-- The map on the tetrahedra. -/
def tetHom : (T.Tet × Fin 3 → ℂ) →ₗ[ℂ] Chains hI 0 :=
  ∑ t, (centreHom hI γ ρ t).comp (LinearMap.funLeft ℂ ℂ fun i => (t, i))

/-- The map on the faces. -/
def faceHom : (T.Face × Fin 3 → ℂ) →ₗ[ℂ] Chains hI 1 :=
  ∑ f, (segPair hI γ ρ sideOrder (sideFlag (T.side (f, false))) -
      (segPair hI γ ρ sideOrder (sideFlag (T.side (f, true)))).comp
        (Hyperbolic.adjointMatrixHom (V.mat f)).mulVecLin).comp
    (LinearMap.funLeft ℂ ℂ fun i => (f, i))

open Classical in
/-- The map on the edges. -/
def edgeHom : (T.Edge × Fin 3 → ℂ) →ₗ[ℂ] Chains hI 2 :=
  ∑ e, (∑ s : T.Wedge with T.vertexAt (Wedge.corner T s) = edgeVertex e,
      (chamber hI γ ρ (s.1, s.2.1 * swap 2 3) - chamber hI γ ρ (s.1, s.2.1)).comp
        (V.wedgeFrame s * (V.wedgeFrame (baseWedge e))⁻¹).mulVecLin).comp
    (LinearMap.funLeft ℂ ℂ fun i => (e, i))

open Classical in
/-- The matrices of the map from the spine. -/
def inclMatrix : ∀ n, Matrix ((triangulation hI).Simplex n × Fin 3) (SpineIndex T n) ℂ
  | 0 => LinearMap.toMatrix' (tetHom hI γ ρ)
  | 1 => LinearMap.toMatrix' (faceHom hI γ ρ V)
  | 2 => LinearMap.toMatrix' (edgeHom hI γ ρ V)
  | _ + 3 => 0

/-- The matrix on the tetrahedra gives their map. -/
theorem inclMatrix_zero_mulVec (x : T.Tet × Fin 3 → ℂ) :
    inclMatrix hI γ ρ V 0 *ᵥ x = tetHom hI γ ρ x := by
  rw [inclMatrix]
  exact LinearMap.toMatrix'_mulVec (n := SpineIndex T 0) (tetHom hI γ ρ) x

/-- The matrix on the faces gives their map. -/
theorem inclMatrix_one_mulVec (x : T.Face × Fin 3 → ℂ) :
    inclMatrix hI γ ρ V 1 *ᵥ x = faceHom hI γ ρ V x := by
  rw [inclMatrix]
  exact LinearMap.toMatrix'_mulVec (n := SpineIndex T 1) (faceHom hI γ ρ V) x

/-- The matrix on the edges gives their map. -/
theorem inclMatrix_two_mulVec (x : T.Edge × Fin 3 → ℂ) :
    inclMatrix hI γ ρ V 2 *ᵥ x = edgeHom hI γ ρ V x := by
  rw [inclMatrix]
  exact LinearMap.toMatrix'_mulVec (n := SpineIndex T 2) (edgeHom hI γ ρ V) x

/-- A vector at one tetrahedron goes to its centre. -/
theorem tetHom_placeVec (t : T.Tet) (u : Fin 3 → ℂ) :
    tetHom hI γ ρ (placeVec t u) = centreHom hI γ ρ t u := by
  classical
  simp only [tetHom, LinearMap.sum_apply, LinearMap.comp_apply]
  rw [Fintype.sum_eq_single t fun t' ht' => ?_]
  · exact congrArg (centreHom hI γ ρ t) (funext fun i => by simp [placeVec])
  · rw [show LinearMap.funLeft ℂ ℂ (fun i => (t', i)) (placeVec t u) = 0 from
      funext fun i => by simp [placeVec, ht'], map_zero]

/-- **The image of a crossing**: the two halves of the segment through the side. -/
theorem faceHom_crossVec (t : T.Tet) (b : Fin 4) (u : Fin 3 → ℂ) :
    faceHom hI γ ρ V (V.crossVec t b u) =
      segPair hI γ ρ sideOrder (sideFlag (t, b)) u -
        segPair hI γ ρ sideOrder (sideFlag (T.neighbourSide t b))
          (Hyperbolic.adjointMatrixHom (V.sideMat t b) *ᵥ u) := by
  classical
  obtain ⟨f, i, h⟩ := T.exists_side_eq (t, b)
  obtain ⟨rfl, rfl⟩ : (T.side (f, i)).1 = t ∧ (T.side (f, i)).2 = b := by simp [h]
  simp only [faceHom, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    mulVecLin_apply]
  rw [Fintype.sum_eq_single f fun f' hf => ?_]
  · cases i
    · have e : LinearMap.funLeft ℂ ℂ (fun i => (f, i))
          (V.crossVec (T.side (f, false)).1 (T.side (f, false)).2 u) = u :=
        funext fun i => by simp [VertexLift.crossVec]
      rw [e, T.neighbourSide_side_false, V.sideMat_side_false]
    · have hne : T.side (f, false) ≠ T.side (f, true) := T.side.injective.ne (by simp)
      have e : LinearMap.funLeft ℂ ℂ (fun i => (f, i))
          (V.crossVec (T.side (f, true)).1 (T.side (f, true)).2 u) =
            -(Hyperbolic.adjointMatrixHom (V.mat f)⁻¹ *ᵥ u) :=
        funext fun i => by simp [VertexLift.crossVec, hne, V.sideMat_side_true]
      have hinv : Hyperbolic.adjointMatrixHom (V.mat f) *
          Hyperbolic.adjointMatrixHom (V.mat f)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel, map_one]
      rw [e, T.neighbourSide_side_true, V.sideMat_side_true, mulVec_neg, mulVec_mulVec, hinv,
        one_mulVec, map_neg, map_neg, sub_neg_eq_add, neg_add_eq_sub]
  · have h1 : T.side (f', false) ≠ ((T.side (f, i)).1, (T.side (f, i)).2) := fun e =>
      hf (congrArg Prod.fst (T.side.injective e))
    have h2 : T.side (f', true) ≠ ((T.side (f, i)).1, (T.side (f, i)).2) := fun e =>
      hf (congrArg Prod.fst (T.side.injective e))
    rw [show LinearMap.funLeft ℂ ℂ (fun j => (f', j))
        (V.crossVec (T.side (f, i)).1 (T.side (f, i)).2 u) = 0 from
      funext fun j => by simp [VertexLift.crossVec, h1, h2], mulVec_zero, map_zero, map_zero,
      sub_zero]

variable {V}
  (hρ : ∀ f, (V.mat f : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = ρ (T.crossingLoop γ f))

include hρ in
/-- The faces commute with the boundaries. -/
theorem boundaryHom_faceHom (x : T.Face × Fin 3 → ℂ) :
    boundaryHom hI γ ρ 0 (faceHom hI γ ρ V x) = tetHom hI γ ρ (V.faceBoundary *ᵥ x) := by
  classical
  have h3 : ∀ s : T.Tet × Fin 4, (sideFlag s).2 3 = s.2 := fun s => swap_apply_left 3 s.2
  rw [V.faceBoundary_mulVec, map_sum]
  simp only [map_sub, tetHom_placeVec, faceHom, LinearMap.sum_apply, LinearMap.comp_apply,
    map_sum, LinearMap.sub_apply, boundaryHom_segPair_sideOrder, mulVecLin_apply]
  refine sum_congr rfl fun f _ => ?_
  set y := LinearMap.funLeft ℂ ℂ (fun i => (f, i)) x
  have hcross : chainHom hI γ ρ (pointShape ⟨{2}, by decide⟩) (sideFlag (T.side (f, false))) y =
      chainHom hI γ ρ (pointShape ⟨{2}, by decide⟩) (sideFlag (T.side (f, true)))
        (Hyperbolic.adjointMatrixHom (V.mat f) *ᵥ y) := by
    refine (chainAt_crossFlag hI γ ρ hρ (pointShape ⟨{2}, by decide⟩) (by decide)
      (sideFlag (T.side (f, false))) y).trans ?_
    rw [h3, show (sideFlag (T.side (f, false))).1 = (T.side (f, false)).1 from rfl,
      V.sideMat_side_false]
    have hlast : (crossFlag (sideFlag (T.side (f, false)))).2 3 = (T.side (f, true)).2 := by
      rw [crossFlag_apply_three, h3,
        show (sideFlag (T.side (f, false))).1 = (T.side (f, false)).1 from rfl,
        T.neighbourSide_side_false]
    have hfst : (crossFlag (sideFlag (T.side (f, false)))).1 = (T.side (f, true)).1 := by
      show (T.neighbourSide _ _).1 = _
      rw [h3, show (sideFlag (T.side (f, false))).1 = (T.side (f, false)).1 from rfl,
        T.neighbourSide_side_false]
    rw [show crossFlag (sideFlag (T.side (f, false))) =
      ((T.side (f, true)).1, (crossFlag (sideFlag (T.side (f, false)))).2) from Prod.ext hfst rfl]
    refine chainAt_sameTet hI γ ρ _ (fun d hd i => ?_) _
    have key : ∀ ν : Perm (Fin 4), ν 3 = 3 → ∀ i, ν i ≤ 2 ↔ i ≤ 2 := by decide +kernel
    obtain rfl : d = 2 := mem_singleton.1 hd
    exact key ((swap 3 (T.side (f, true)).2)⁻¹ * (crossFlag (sideFlag (T.side (f, false)))).2)
      (by simp [Perm.mul_apply, hlast]) i
  rw [hcross, show (fun i => x (f, i)) = y from rfl]
  simp only [sideFlag]
  abel

include hρ in
open Classical in
/-- The boundary of the disc around an edge is the image of the boundary of its cell. -/
theorem boundaryHom_disc (h : T.IsOrientedIdeal) (e : T.Edge) (v : Fin 3 → ℂ) :
    boundaryHom hI γ ρ 1 (∑ s : T.Wedge with T.vertexAt (Wedge.corner T s) = edgeVertex e,
        (chamber hI γ ρ (s.1, s.2.1 * swap 2 3) - chamber hI γ ρ (s.1, s.2.1))
          (V.wedgeFrame s *ᵥ ((V.wedgeFrame (baseWedge e))⁻¹ *ᵥ v))) =
      faceHom hI γ ρ V (V.edgeCellBoundary e v) := by
  set w := (V.wedgeFrame (baseWedge e))⁻¹ *ᵥ v with hw
  have hsw : swap (2 : Fin 4) 3 3 = 2 := by decide
  let σ : T.Wedge → Flag T := fun s => (s.1, s.2.1 * swap 2 3)
  have hcross : ∀ s : T.Wedge, crossFlag (σ s) =
      ((nextWedge h s).1, (nextWedge h s).2.1) := fun s => by
    simp [crossFlag, σ, nextWedge, Perm.mul_apply, hsw, mul_assoc]
  have hQ : ∀ (c : Shape 1), 3 ∉ (c.1 0).1 → ∀ s : T.Wedge,
      chainHom hI γ ρ c (σ s) (V.wedgeFrame s *ᵥ w) =
        chainHom hI γ ρ c ((nextWedge h s).1, (nextWedge h s).2.1)
          (V.wedgeFrame (nextWedge h s) *ᵥ w) := fun c hc s => by
    refine (chainAt_crossFlag hI γ ρ hρ c hc (σ s) _).trans ?_
    rw [hcross, mulVec_mulVec, show (σ s).2 3 = s.2.1 2 by simp [σ, Perm.mul_apply, hsw],
      V.wedgeFrame_nextWedge h s]
    rfl
  have hR : ∀ (σ' : Perm (Fin 3)),
      σ' ∈ ({sideOrder * sideOrder, sideOrder * sideOrder * swap 0 1} : Finset (Perm (Fin 3))) →
      ∀ (s : T.Wedge) u, chainHom hI γ ρ (lowShape σ') (σ s) u =
        chainHom hI γ ρ (lowShape σ') (s.1, s.2.1) u := fun σ' hσ' s u => by
    have key : ∀ σ' ∈
        ({sideOrder * sideOrder, sideOrder * sideOrder * swap 0 1} : Finset (Perm (Fin 3))),
        ∀ d ∈ ((lowShape σ').1 0).1, ∀ i, swap (2 : Fin 4) 3 i ≤ d ↔ i ≤ d := by decide +kernel
    refine chainAt_sameTet hI γ ρ _ (fun d hd i => ?_) u
    simpa [σ, Perm.mul_apply] using key σ' hσ' d hd i
  have hQ1 : (3 : Fin 4) ∉ ((lowShape 1).1 0).1 ∧
      (3 : Fin 4) ∉ ((lowShape (1 * swap 0 1)).1 0).1 := by decide +kernel
  have hP : ∀ s : T.Wedge, segPair hI γ ρ sideOrder (s.1, s.2.1) (V.wedgeFrame s *ᵥ w) =
      segPair hI γ ρ sideOrder (sideFlag (s.1, s.2.1 3)) (V.wedgeFrame s *ᵥ w) :=
    fun s => segPair_sideOrder_eq hI γ ρ s.1 s.2.1 _
  have hP' : ∀ s : T.Wedge, segPair hI γ ρ sideOrder (σ s) (V.wedgeFrame s *ᵥ w) =
      segPair hI γ ρ sideOrder (sideFlag (s.1, s.2.1 2)) (V.wedgeFrame s *ᵥ w) := fun s => by
    rw [segPair_sideOrder_eq hI γ ρ s.1 (s.2.1 * swap 2 3)]
    simp [Perm.mul_apply, hsw]
  have hnext : ∀ s : T.Wedge, T.neighbourSide s.1 (s.2.1 2) =
      ((nextWedge h s).1, (nextWedge h s).2.1 3) := fun s => by
    obtain ⟨-, -, -, e3⟩ := nextWedge_apply h s
    rw [e3, T.gluingPerm_apply_self]
    rfl
  simp only [map_sum, LinearMap.sub_apply, map_sub, boundaryHom_chamber,
    VertexLift.edgeCellBoundary,
    ← hw, faceHom_crossVec, mulVec_mulVec, V.wedgeFrame_nextWedge h, hnext]
  change ∑ s : T.Wedge with T.vertexAt (Wedge.corner T s) = edgeVertex e,
      (segPair hI γ ρ sideOrder (σ s) (V.wedgeFrame s *ᵥ w) +
          segPair hI γ ρ 1 (σ s) (V.wedgeFrame s *ᵥ w) +
          segPair hI γ ρ (sideOrder * sideOrder) (σ s) (V.wedgeFrame s *ᵥ w) -
        (segPair hI γ ρ sideOrder (s.1, s.2.1) (V.wedgeFrame s *ᵥ w) +
          segPair hI γ ρ 1 (s.1, s.2.1) (V.wedgeFrame s *ᵥ w) +
          segPair hI γ ρ (sideOrder * sideOrder) (s.1, s.2.1) (V.wedgeFrame s *ᵥ w))) = _
  simp only [hP, hP', sum_sub_distrib, sum_add_distrib]
  have hRs : ∀ s : T.Wedge,
      segPair hI γ ρ (sideOrder * sideOrder) (σ s) (V.wedgeFrame s *ᵥ w) =
        segPair hI γ ρ (sideOrder * sideOrder) (s.1, s.2.1) (V.wedgeFrame s *ᵥ w) := fun s => by
    simp only [segPair, LinearMap.sub_apply]
    rw [hR _ (by simp) s, hR _ (by simp) s]
  have hQs : ∀ s : T.Wedge, segPair hI γ ρ 1 (σ s) (V.wedgeFrame s *ᵥ w) =
      segPair hI γ ρ 1 ((nextWedge h s).1, (nextWedge h s).2.1)
        (V.wedgeFrame (nextWedge h s) *ᵥ w) := fun s => by
    simp only [segPair, LinearMap.sub_apply]
    rw [hQ _ hQ1.1, hQ _ hQ1.2]
  simp only [hRs, hQs]
  rw [sum_nextWedge h (edgeVertex e)
      fun s => segPair hI γ ρ 1 (s.1, s.2.1) (V.wedgeFrame s *ᵥ w),
    sum_nextWedge h (edgeVertex e)
      fun s => segPair hI γ ρ sideOrder (sideFlag (s.1, s.2.1 3)) (V.wedgeFrame s *ᵥ w)]
  abel

include hρ in
/-- The edges commute with the boundaries. -/
theorem boundaryHom_edgeHom (h : T.IsOrientedIdeal) (x : T.Edge × Fin 3 → ℂ) :
    boundaryHom hI γ ρ 1 (edgeHom hI γ ρ V x) = faceHom hI γ ρ V (V.edgeBoundary *ᵥ x) := by
  classical
  rw [V.edgeBoundary_mulVec, map_sum]
  simp only [edgeHom, LinearMap.sum_apply, LinearMap.comp_apply, mulVecLin_apply, map_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [← boundaryHom_disc hI γ ρ hρ h e]
  simp only [map_sum, mulVec_mulVec]
  rfl

include hρ in
/-- **The map commutes with the boundaries.** -/
theorem twistedBoundary_mul_inclMatrix (h : T.IsOrientedIdeal) :
    ∀ n, (triangulation hI).twistedBoundary (Hyperbolic.adjointPSL.comp ρ) (lifts γ) n *
        inclMatrix hI γ ρ V (n + 1) = inclMatrix hI γ ρ V n * V.spineMatrix n
  | 0 => by
    classical
    refine Matrix.ext_of_mulVec_single fun q => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    erw [inclMatrix_one_mulVec hI γ ρ V, inclMatrix_zero_mulVec hI γ ρ V]
    exact boundaryHom_faceHom hI γ ρ hρ _
  | 1 => by
    classical
    refine Matrix.ext_of_mulVec_single fun q => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    erw [inclMatrix_two_mulVec hI γ ρ V, inclMatrix_one_mulVec hI γ ρ V]
    exact boundaryHom_edgeHom hI γ ρ hρ h _
  | n + 2 => by
    show _ * (0 : Matrix _ _ ℂ) = inclMatrix hI γ ρ V (n + 2) * (0 : Matrix _ _ ℂ)
    rw [Matrix.mul_zero, Matrix.mul_zero]

end SpineCalculus.OneLoop.Truncated

end
