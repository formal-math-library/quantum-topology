/-
Frames of a torsor and trivialisations of its bundle by the range of an idempotent matrix.
-/
import Canon.Lemmas.AffineGroup.Torsor.Frame
import Canon.Lemmas.ClassicalLanglands.BunG.Reduction.Frame

/-!
# Frames and the bundle of a torsor

Let `Spec A → Spec S` be a torsor, `E` its module of equivariant rows for an `n × n` matrix `c` of
coefficients and `e` an idempotent matrix of size `N` over `S`.  A frame `(a, b)` with `a b = e`
gives an isomorphism of the range of `e` with `E`: the range acts on the rows of `a`.

* `RightComodule.IsAlgebraCoaction.IsTorsor.bijective_frameRowsMap`: the isomorphism of a frame.
-/

noncomputable section

open TensorProduct Matrix

universe u

namespace HopfAlgebra.FrameRing

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {N n : ℕ}
  {c : Fin n → Fin n → H} {A : Type u} [CommRing A] [Algebra k A] {P : RightComodule k H A}

/-- The coaction on the values of an equivariant map out of the frames. -/
theorem coact_apply_coord (hc : FDComod.IsComatrix (k := k) c) (θ : FrameRing k N n →ₐ[k] A)
    (hθ : (coaction hc).IsEquivariant P θ.toLinearMap) (s : Bool) (r : Fin N) (j : Fin n) :
    P.coact (θ (coord (s, r, j))) =
      ∑ l, θ (coord (s, r, l)) ⊗ₜ bif s then HopfAlgebra.antipode k (c j l) else c l j := by
  refine (hθ.apply (coord (s, r, j))).symm.trans ?_
  simp [coaction_coord]

/-- The matrix `a` of a point of the frames. -/
def frameMatrix (θ : FrameRing k N n →ₐ[k] A) : Matrix (Fin N) (Fin n) A :=
  .of fun r j ↦ θ (coord (false, r, j))

/-- The matrix `b` of a point of the frames. -/
def coframeMatrix (θ : FrameRing k N n →ₐ[k] A) : Matrix (Fin n) (Fin N) A :=
  .of fun j r ↦ θ (coord (true, r, j))

/-- The relation between the matrices of a point of the frames. -/
theorem coframeMatrix_mul_frameMatrix (θ : FrameRing k N n →ₐ[k] A) :
    coframeMatrix θ * frameMatrix θ = 1 := by
  ext j l
  simp only [Matrix.mul_apply, coframeMatrix, frameMatrix, of_apply, ← map_mul, ← map_sum,
    sum_coord_mul, Matrix.one_apply]
  split <;> simp

/-- The projection of a point of the frames. -/
theorem frameMatrix_mul_coframeMatrix (θ : FrameRing k N n →ₐ[k] A) (r s : Fin N) :
    (frameMatrix θ * coframeMatrix θ) r s = θ (projection k n r s) := by
  simp [Matrix.mul_apply, coframeMatrix, frameMatrix, projection]

/-- Points of the frames with the same `a` and the same projection are equal. -/
theorem ext_of_frameMatrix {θ θ' : FrameRing k N n →ₐ[k] A}
    (ha : frameMatrix θ = frameMatrix θ') (hu : ∀ r s, θ (projection k n r s) =
      θ' (projection k n r s)) : θ = θ' := by
  have hab : frameMatrix θ * coframeMatrix θ = frameMatrix θ' * coframeMatrix θ' := by
    ext r s
    rw [frameMatrix_mul_coframeMatrix, frameMatrix_mul_coframeMatrix, hu]
  have hb : coframeMatrix θ = coframeMatrix θ' := by
    calc coframeMatrix θ = coframeMatrix θ * (frameMatrix θ * coframeMatrix θ) := by
          rw [← Matrix.mul_assoc, coframeMatrix_mul_frameMatrix, Matrix.one_mul]
      _ = coframeMatrix θ * frameMatrix θ * coframeMatrix θ' := by
          rw [hab, ← ha, Matrix.mul_assoc]
      _ = coframeMatrix θ' := by rw [coframeMatrix_mul_frameMatrix, Matrix.one_mul]
  refine algHom_ext fun ⟨t, r, j⟩ ↦ ?_
  cases t
  · exact congrFun (congrFun ha r) j
  · exact congrFun (congrFun hb j) r

end HopfAlgebra.FrameRing

namespace RightComodule.IsAlgebraCoaction.IsTorsor

open HopfAlgebra HopfAlgebra.FrameRing

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {N n : ℕ}
  {c : Fin n → Fin n → H}
  {S A : Type u} [CommRing S] [Algebra k S]
  [CommRing A] [Algebra k A] [Algebra S A] [IsScalarTower k S A]
  {P : RightComodule k H A} {hP : P.IsAlgebraCoaction} (h : hP.IsTorsor S)
  {e : Matrix (Fin N) (Fin N) S}

include h in
/-- The product of an equivariant row with a contragredient column lies in the base. -/
theorem exists_algebraMap_eq_sum_mul (hc : FDComod.IsComatrix (k := k) c) {v w : Fin n → A}
    (hv : v ∈ hP.equivariantRows c h.isInvariantOver)
    (hw : ∀ j, P.coact (w j) = ∑ l, w l ⊗ₜ HopfAlgebra.antipode k (c j l)) :
    ∃ s, algebraMap S A s = ∑ j, v j * w j := by
  refine h.mem_range_algebraMap (mem_invariants.mpr ?_)
  rw [map_sum]
  simp only [hP.coact_mul, (hP.mem_equivariantRows _).1 hv, hw,
    Algebra.TensorProduct.sum_tmul_mul_sum_tmul]
  rw [Finset.sum_comm, sum_tmul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  simp only [← tmul_sum, hc.sum_mul_antipode, tmul_ite, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]

section OfFrame

variable {hc : FDComod.IsComatrix (k := k) c} (θ : FrameRing k N n →ₐ[k] A)
  (hθ : (FrameRing.coaction hc).IsEquivariant P θ.toLinearMap)

/-- The rows of a frame. -/
def frameRows (r : Fin N) : hP.equivariantRows c h.isInvariantOver :=
  ⟨frameMatrix θ r, (hP.mem_equivariantRows _).2 fun j ↦ coact_apply_coord hc θ hθ false r j⟩

/-- The map from the range of `e` to the equivariant rows given by the rows of a frame. -/
def frameRowsMap (e : Matrix (Fin N) (Fin N) S) :
    LinearMap.range e.vecMulLinear →ₗ[S] hP.equivariantRows c h.isInvariantOver :=
  (Fintype.linearCombination S (h.frameRows θ hθ)).domRestrict _

/-- The value of `frameRowsMap`. -/
theorem coe_frameRowsMap (x : LinearMap.range e.vecMulLinear) :
    (h.frameRowsMap θ hθ e x : Fin n → A) = (algebraMap S A ∘ (x : Fin N → S)) ᵥ* frameMatrix θ := by
  ext j
  simp [frameRowsMap, frameRows, Fintype.linearCombination_apply, Matrix.vecMul, dotProduct,
    Algebra.smul_def]

variable (hu : ∀ r s, θ (projection k n r s) = algebraMap S A (e r s))

omit [Algebra k S] [IsScalarTower k S A] in
include hu in
/-- The projection of a frame as a matrix. -/
theorem frameMatrix_mul_coframeMatrix_eq :
    frameMatrix θ * coframeMatrix θ = e.map (algebraMap S A) :=
  Matrix.ext fun r s ↦ (frameMatrix_mul_coframeMatrix θ r s).trans (hu r s)

include h hu in
/-- The projection of a frame is idempotent. -/
theorem mul_self_eq_of_frame : e * e = e := by
  refine Matrix.map_injective h.injective_algebraMap ?_
  show (e * e).map (algebraMap S A) = e.map (algebraMap S A)
  rw [Matrix.map_mul, ← frameMatrix_mul_coframeMatrix_eq θ hu, Matrix.mul_assoc,
    ← Matrix.mul_assoc (coframeMatrix θ), coframeMatrix_mul_frameMatrix, Matrix.one_mul]

include hu in
/-- The rows of a frame with projection `e` identify the range of `e` with the bundle. -/
theorem bijective_frameRowsMap : Function.Bijective (h.frameRowsMap θ hθ e) := by
  have hab := frameMatrix_mul_coframeMatrix_eq θ hu
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨y, hy⟩ := x.2
    have hxe : (x : Fin N → S) ᵥ* e = x := by
      rw [← hy, Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul, h.mul_self_eq_of_frame θ hu]
    refine Subtype.ext ?_
    have h0 : algebraMap S A ∘ ((x : Fin N → S) ᵥ* e) = 0 := by
      ext r
      rw [Function.comp_apply, RingHom.map_vecMul, ← hab, ← Matrix.vecMul_vecMul,
        ← h.coe_frameRowsMap θ hθ x, hx]
      simp
    rw [hxe] at h0
    ext r
    exact h.injective_algebraMap ((congrFun h0 r).trans (map_zero _).symm)
  · choose x hx using fun r ↦ h.exists_algebraMap_eq_sum_mul hc v.2
      (w := fun j ↦ coframeMatrix θ j r) fun j ↦ coact_apply_coord hc θ hθ true r j
    refine ⟨⟨x ᵥ* e, x, rfl⟩, Subtype.ext ?_⟩
    rw [coe_frameRowsMap]
    have hx' : algebraMap S A ∘ x = (v : Fin n → A) ᵥ* coframeMatrix θ := funext hx
    have : algebraMap S A ∘ (x ᵥ* e) = (algebraMap S A ∘ x) ᵥ* e.map (algebraMap S A) :=
      funext fun r ↦ RingHom.map_vecMul _ _ _ _
    rw [this, hx', ← hab, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul]
    simp only [Matrix.mul_assoc, coframeMatrix_mul_frameMatrix, Matrix.mul_one,
      Matrix.vecMul_one]

end OfFrame

end RightComodule.IsAlgebraCoaction.IsTorsor
