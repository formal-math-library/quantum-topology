import Canon.Lemmas.Bordism.Torus.BaseHyperbolic
import Canon.Lemmas.Bordism.Torus.BaseTurn

/-!
# Changes of the frame and the circle of a structure

`B` has a circle factor.  At every point of `B × ℝ²` the direction of this circle and the plane are
a space with coordinates `(c, x, y)`.  A structure on `B × ℝ²` composed over the zero of the plane
with a matrix in these coordinates still has an invertible circle, because the matrix is joined to
`(c, x, y)` or to `(c, x, -y)`.

## Main definitions

* `FurtherTheorems.TorusCircles.frameMap`: the linear map given by a matrix.

## Main results

* `FurtherTheorems.TorusCircles.CircleInvertible.of_frames`: the circle of a structure composed with a
  matrix.
-/

noncomputable section

open Bundle Set Function CategoryTheory HigherCat HigherCat.TwoFold
  HigherBord HigherBord.Torus
open scoped ContDiff Matrix

namespace FurtherTheorems.TorusCircles

variable {κ : Type} [Fintype κ] [DecidableEq κ] {a : κ → ℕ} (i₀ : κ)

/-- The component along the circle and the coordinates of the plane. -/
def frameCoord (x : (i : κ) → Fin (a i + 1) → ℝ) : PlaneSpace a →ₗ[ℝ] Fin 3 → ℝ where
  toFun u := ![circleComp i₀ x u.1, u.2 0, u.2 1]
  map_add' u v := by simp
  map_smul' c u := by simp

/-- The linear map at a point given by a matrix in the coordinates. -/
def frameMap (M : Matrix (Fin 3) (Fin 3) ℝ) (x : (i : κ) → Fin (a i + 1) → ℝ) :
    PlaneSpace a →L[ℝ] PlaneSpace a :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => (u.1 + ((M *ᵥ frameCoord i₀ x u) 0 - circleComp i₀ x u.1) •
          circleField i₀ x, ![(M *ᵥ frameCoord i₀ x u) 1, (M *ᵥ frameCoord i₀ x u) 2])
      map_add' := fun u v => by
        simp only [map_add, Matrix.mulVec_add, Pi.add_apply, Prod.fst_add]
        refine Prod.ext ?_ (by simp)
        simp only [Prod.mk_add_mk]
        module
      map_smul' := fun c u => by
        simp only [map_smul, Matrix.mulVec_smul, Pi.smul_apply, Prod.smul_fst]
        refine Prod.ext ?_ (by simp)
        simp only [Prod.smul_mk, smul_eq_mul, RingHom.id_apply]
        module }

omit [Fintype κ] [DecidableEq κ] in
/-- The coordinates of a vector. -/
theorem frameCoord_apply (x : (i : κ) → Fin (a i + 1) → ℝ) (u : PlaneSpace a) :
    frameCoord i₀ x u = ![circleComp i₀ x u.1, u.2 0, u.2 1] := rfl

/-- The linear map in coordinates. -/
theorem frameMap_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (x : (i : κ) → Fin (a i + 1) → ℝ)
    (u : PlaneSpace a) : frameMap i₀ M x u =
      (u.1 + ((M *ᵥ frameCoord i₀ x u) 0 - circleComp i₀ x u.1) • circleField i₀ x,
        ![(M *ᵥ frameCoord i₀ x u) 1, (M *ᵥ frameCoord i₀ x u) 2]) := rfl

/-- The linear map with the entries of the matrix. -/
theorem frameMap_of (m₀ m₁ m₂ : Fin 3 → ℝ) (x : (i : κ) → Fin (a i + 1) → ℝ) (u : PlaneSpace a) :
    frameMap i₀ (Matrix.of ![m₀, m₁, m₂]) x u =
      (u.1 + (m₀ 0 * circleComp i₀ x u.1 + m₀ 1 * u.2 0 + m₀ 2 * u.2 1 - circleComp i₀ x u.1) •
          circleField i₀ x,
        ![m₁ 0 * circleComp i₀ x u.1 + m₁ 1 * u.2 0 + m₁ 2 * u.2 1,
          m₂ 0 * circleComp i₀ x u.1 + m₂ 1 * u.2 0 + m₂ 2 * u.2 1]) := by
  rw [frameMap_apply, frameCoord_apply]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The linear maps depend continuously on the matrix and the point. -/
theorem continuous_frameMap :
    Continuous fun z : Matrix (Fin 3) (Fin 3) ℝ × ((i : κ) → Fin (a i + 1) → ℝ) =>
      frameMap i₀ z.1 z.2 :=
  continuous_clm_apply.2 fun u => by
    have hc : Continuous fun z : Matrix (Fin 3) (Fin 3) ℝ × ((i : κ) → Fin (a i + 1) → ℝ) =>
        circleComp i₀ z.2 u.1 :=
      ((continuous_circleComp i₀).comp continuous_snd).clm_apply continuous_const
    have hv : Continuous fun z : Matrix (Fin 3) (Fin 3) ℝ × ((i : κ) → Fin (a i + 1) → ℝ) =>
        frameCoord i₀ z.2 u := continuous_pi fun j => by
      fin_cases j
      exacts [hc, continuous_const, continuous_const]
    have hM := fun j => (continuous_apply j).comp (continuous_fst.matrix_mulVec hv)
    exact (continuous_const.add (((hM 0).sub hc).smul ((circleField i₀).continuous.comp
      continuous_snd))).prodMk (continuous_pi (Fin.forall_fin_two.2 ⟨hM 1, hM 2⟩))

variable {i₀}

/-- The linear maps keep tangent vectors. -/
theorem frameMap_mem (ha : a i₀ = 1) (M : Matrix (Fin 3) (Fin 3) ℝ)
    {x : (i : κ) → Fin (a i + 1) → ℝ} (hx : x ∈ sphereProd a) {w w' : Fin (1 + 1) → ℝ}
    {u : PlaneSpace a} (hu : u ∈ tangentSpace (sphereProd a ×ˢ (univ : Set (Fin (1 + 1) → ℝ)))
      (x, w)) : frameMap i₀ M x u ∈ tangentSpace (sphereProd a ×ˢ univ) (x, w') := by
  refine (mem_tangentSpace_sphereProd (z := (x, w')) hx).2 fun i => ?_
  rw [frameMap_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    mul_left_comm (x i _), ← Finset.mul_sum, sum_mul_circleField ha, mul_zero, add_zero]
  exact (mem_tangentSpace_sphereProd (z := (x, w)) hx).1 hu i

/-- The linear maps of invertible matrices are injective. -/
theorem frameMap_eq_zero (ha : a i₀ = 1) {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.det ≠ 0)
    {x : (i : κ) → Fin (a i + 1) → ℝ} (hx : x ∈ sphereProd a) {u : PlaneSpace a}
    (h : frameMap i₀ M x u = 0) : u = 0 := by
  rw [frameMap_apply, Prod.mk_eq_zero] at h
  obtain ⟨h₁, h₂⟩ := h
  have h₀ := congrArg (circleComp i₀ x) h₁
  rw [map_add, map_smul, circleComp_circleField ha hx, smul_eq_mul, mul_one, add_sub_cancel,
    map_zero] at h₀
  have h₃ : frameCoord i₀ x u = 0 := Matrix.eq_zero_of_mulVec_eq_zero hM (funext fun j => by
    fin_cases j
    exacts [h₀, congrFun h₂ 0, congrFun h₂ 1])
  have h₄ : circleComp i₀ x u.1 = 0 := congrFun h₃ 0
  rw [h₀, h₄, sub_zero, zero_smul, add_zero] at h₁
  exact Prod.ext h₁ (funext (Fin.forall_fin_two.2 ⟨congrFun h₃ 1, congrFun h₃ 2⟩))

/-- The reflection of the plane in its first axis, for `ε = -1`. -/
def flipMap (ε : ℝ) : (Fin (1 + 1) → ℝ) →L[ℝ] Fin (1 + 1) → ℝ :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0, ε • ContinuousLinearMap.proj 1]

/-- The reflection in coordinates. -/
theorem flipMap_apply (ε : ℝ) (w : Fin (1 + 1) → ℝ) : flipMap ε w = ![w 0, ε * w 1] :=
  funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

omit [DecidableEq κ] in
/-- The reflection is an isometric involution. -/
theorem isTurn_flipMap {ε : ℝ} (hε : ε ^ 2 = 1) :
    IsTurn fun _ : (i : κ) → Fin (a i + 1) → ℝ => flipMap ε where
  contDiff := contDiff_const
  sumSq_apply x _ w := by
    simp [flipMap_apply, sumSq, Fin.sum_univ_two, mul_pow, hε]
  apply_apply x _ w := by
    rw [flipMap_apply, flipMap_apply]
    refine funext (Fin.forall_fin_two.2 ⟨rfl, ?_⟩)
    show ε * (ε * w 1) = w 1
    rw [← mul_assoc, ← sq, hε, one_mul]

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ}
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj}

/-- **Structures that differ by a matrix have invertible circles together**: over the zero of the
plane `N'` is `N` at the point `q` of the plane, composed with a matrix that is joined to
`(c, x, ε y)`. -/
theorem CircleInvertible.of_frames (hC : IsSymmetricMonoidalComplete C) (ha : a i₀ = 1)
    {hn : n = ∑ i, a i + 2} {N N' : StructuredSubset F E n (PlaneSpace a)}
    {hN : N.carrier = sphereProd a ×ˢ univ} {hN' : N'.carrier = sphereProd a ×ˢ univ}
    (hP : CircleInvertible Z hn N hN) {q : ℝ → Fin (1 + 1) → ℝ} (hq : Continuous q) (hq₁ : q 1 = 0)
    {M : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hM : Continuous M)
    (hdet : ∀ p ∈ Icc (0 : ℝ) 1, (M p).det ≠ 0) {ε : ℝ} (hε : ε ^ 2 = 1)
    (hM₁ : M 1 = Matrix.diagonal ![1, 1, ε])
    (h₀ : ∀ x u (hv : (x, 0) ∈ N'.carrier) (hu : u ∈ tangentSpace N'.carrier (x, 0))
      (hv' : (x, q 0) ∈ N.carrier) (hu' : frameMap i₀ (M 0) x u ∈ tangentSpace N.carrier (x, q 0)),
      N'.total ⟨_, hv⟩ ⟨u, hu⟩ = N.total ⟨_, hv'⟩ ⟨_, hu'⟩) :
    CircleInvertible Z hn N' hN' := by
  have H : IsCentrePath N N' (turnStr N hN (isTurn_flipMap hε)) (fun p x => (x, q p))
      fun p x => frameMap i₀ (M p) x := by
    refine ⟨hN', hN, by fun_prop, (continuous_frameMap i₀).comp
      (f := fun z : ℝ × ((i : κ) → Fin (a i + 1) → ℝ) => (M z.1, z.2)) (by fun_prop),
      fun p _ x hx => hN ▸ ⟨hx, mem_univ _⟩, fun p _ x hx u hu => hN ▸ frameMap_mem ha _ hx hu,
      fun p hp x hx u _ h => frameMap_eq_zero ha (hdet p hp) hx h, h₀,
      fun x u hv hu hv' hu' => N.total_congr (Prod.ext rfl hq₁.symm) ?_⟩
    show (u.1, flipMap ε u.2) = frameMap i₀ (M 1) x u
    rw [hM₁, frameMap_apply, frameCoord_apply, flipMap_apply]
    simp [Matrix.mulVec_diagonal]
  exact (H.circleInvertible hC).2 (hP.turn hC _)

end FurtherTheorems.TorusCircles
