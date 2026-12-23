/-
Frames of the tangent spaces of a family of bordisms over a cube.
-/
import Canon.Lemmas.Bordism.Higher.StructureExtension
import Canon.Lemmas.StatementNotions.WebsterWilliamson.GramSchmidt
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UnitInterval

/-!
# Frames over a cube

The planes of a continuous family over a cube have continuous orthonormal frames: an orthonormal
basis of the plane at a corner is carried along the segments from the corner by orthogonal
projections to planes close to each other.  So the vertical tangent spaces of a family of bordisms
have continuous frames over a cube in the family.

## Main results

* `RealGrassmannian.exists_orthonormal_cube`
* `HigherBord.PBordSimplex.exists_basis_cube`
-/

open Set Topology InnerProductSpace Module

namespace RealGrassmannian

open unitInterval

variable {n m : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- The projection to a plane is the sum of the projections to the vectors of an orthonormal
basis. -/
theorem val_apply_eq_sum (P : RealGrassmannian n V) {u : Fin n → V} (hu : Orthonormal ℝ u)
    (hP : ∀ i, u i ∈ P.toSubmodule) (v : V) : P.1 v = ∑ i, inner ℝ (u i) v • u i := by
  have hspan : Submodule.span ℝ (range u) = P.toSubmodule :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (range_subset_iff.2 hP))
      ((finrank_span_eq_card hu.linearIndependent).trans ((Fintype.card_fin n).trans P.2.2.symm))
  rw [val_eq_starProjection]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hP i)) fun w hw => ?_
  rw [← hspan] at hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨j, rfl⟩ := hw
    rw [inner_sub_left, sum_inner]
    simp_rw [real_inner_smul_left, orthonormal_iff_ite.1 hu]
    simp [real_inner_comm]
  | zero => exact inner_zero_right _
  | add w w' _ _ h h' => rw [inner_add_right, h, h', add_zero]
  | smul c w _ h => rw [inner_smul_right, h, mul_zero]

/-- The projection to a plane close to that of some independent vectors keeps them independent. -/
theorem linearIndependent_of_norm_lt {P Q : RealGrassmannian n V} (h : ‖P.1 - Q.1‖ < 1)
    {w : Fin n → V} (hw : LinearIndependent ℝ w) (hP : ∀ i, P.1 (w i) = w i) :
    LinearIndependent ℝ fun i => Q.1 (w i) := by
  refine hw.map (f := (Q.1 : V →ₗ[ℝ] V)) (Submodule.disjoint_def.2 fun x hx hx' => ?_)
  have hPx : P.1 x = x := LinearMap.eqOn_span (f := (P.1 : V →ₗ[ℝ] V)) (g := LinearMap.id)
    (by rintro _ ⟨i, rfl⟩; exact hP i) hx
  by_contra hx0
  have h1 : (P.1 - Q.1) x = x := by
    rw [sub_apply, hPx, show Q.1 x = 0 from hx', sub_zero]
  have h2 := (P.1 - Q.1).le_opNorm x
  rw [h1] at h2
  exact absurd h2 (not_le.2 (mul_lt_of_lt_one_left (norm_pos_iff.2 hx0) h))

/-- **Orthonormal frames over a cube.**  The planes of a continuous family over a cube have
orthonormal bases that depend continuously on the point of the cube. -/
theorem exists_orthonormal_cube (γ : C(Fin m → I, RealGrassmannian n V)) :
    ∃ u : Fin n → C(Fin m → I, V), ∀ y, Orthonormal ℝ (fun i => u i y) ∧
      ∀ i, u i y ∈ (γ y).toSubmodule := by
  let P : (Fin m → I) × I → RealGrassmannian n V := fun q => γ fun i => q.2 * q.1 i
  have hP : Continuous P := γ.continuous.comp (by fun_prop)
  have hid : ∀ q v, (P q).1 ((P q).1 v) = (P q).1 v := fun q v =>
    DFunLike.congr_fun (P q).2.1.isIdempotentElem v
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hP) 1 one_pos
  obtain ⟨N, hN⟩ := exists_nat_gt δ⁻¹
  have hN0 : (0 : ℝ) < N := (inv_pos.2 hδ).trans hN
  let t : ℕ → I := fun j => projIcc 0 1 zero_le_one (j / N)
  have ht : ∀ j, dist (t j) (t (j + 1)) < δ := fun j => by
    refine ((LipschitzWith.projIcc zero_le_one).dist_le_mul _ _).trans_lt ?_
    have e : (j / N - (j + 1 : ℕ) / N : ℝ) = -(N : ℝ)⁻¹ := by
      push_cast
      ring
    rw [NNReal.coe_one, one_mul, Real.dist_eq, e, abs_neg, abs_of_pos (inv_pos.2 hN0)]
    exact inv_lt_of_inv_lt₀ hδ hN
  -- the frame, carried along the segments
  let w₀ : Fin n → V := fun i => (γ 0).orthonormalBasis i
  let T : ℕ → (Fin m → I) → Fin n → V := fun j y => j.rec w₀ fun j w i => (P (y, t (j + 1))).1 (w i)
  have hT : ∀ j, Continuous (T j) ∧ ∀ y, LinearIndependent ℝ (T j y) ∧
      ∀ i, (P (y, t j)).1 (T j y i) = T j y i := fun j => by
    induction j with
    | zero =>
      refine ⟨continuous_const, fun y => ⟨?_, fun i => ?_⟩⟩
      · exact (γ 0).orthonormalBasis.orthonormal.linearIndependent.map'
          (γ 0).toSubmodule.subtype (Submodule.ker_subtype _)
      · have e : P (y, t 0) = γ 0 := congrArg γ (funext fun i => by simp [t])
        rw [e, val_eq_starProjection, Submodule.starProjection_eq_self_iff]
        exact ((γ 0).orthonormalBasis i).2
    | succ j ih =>
      refine ⟨continuous_pi fun i => ?_, fun y => ⟨?_, fun i => hid _ _⟩⟩
      · exact (continuous_subtype_val.comp (hP.comp (by fun_prop))).clm_apply
          ((continuous_apply i).comp ih.1)
      · refine linearIndependent_of_norm_lt ?_ (ih.2 y).1 (ih.2 y).2
        have := h (a := (y, t j)) (b := (y, t (j + 1))) (by
          rw [Prod.dist_eq, dist_self]
          exact max_lt hδ (ht j))
        rwa [Subtype.dist_eq, dist_eq_norm] at this
  have h1 : ∀ y, P (y, t N) = γ y := fun y => congrArg γ (funext fun i => by
    simp [t, div_self hN0.ne'])
  refine ⟨fun i => ⟨fun y => gramSchmidtNormed ℝ (T N y) i,
    WebsterWilliamson.continuous_gramSchmidtNormed (hT N).1 (fun y => ((hT N).2 y).1) i⟩,
      fun y => ⟨gramSchmidtNormed_orthonormal ((hT N).2 y).1, fun i => ?_⟩⟩
  have hspan : Submodule.span ℝ (range (T N y)) ≤ (γ y).toSubmodule :=
    Submodule.span_le.2 (range_subset_iff.2 fun i => by
      rw [← ((hT N).2 y).2 i, h1]
      exact val_apply_mem _ _)
  refine hspan ?_
  rw [← span_gramSchmidt, ← span_gramSchmidtNormed_range]
  exact Submodule.subset_span (mem_range_self i)

end RealGrassmannian

namespace HigherBord

variable {r n d l m : ℕ} {k : Fin d → ℕ}

/-- **Frames over cubes.**  The vertical tangent spaces of a family of bordisms have bases over a
cube in the family that depend continuously on the point of the cube, and so do the coordinates of
the projected vectors. -/
theorem PBordSimplex.exists_basis_cube (σ : PBordSimplex r n d k l)
    (b : C(Fin m → unitInterval, σ.M)) : ∃ B : ∀ y, Basis (Fin n) ℝ (verticalSpace σ.M (b y)),
      (∀ i, Continuous fun y => (B y i : (Fin r → ℝ) × (Fin d → ℝ))) ∧
        ∀ i v, Continuous fun y => (B y).repr (StructureExtension.proj σ (b y) v) i := by
  let γ : C(Fin m → unitInterval, RealGrassmannian n (EuclideanSpace ℝ (Fin r ⊕ Fin d))) :=
    ⟨fun y => σ.gauss (b y), σ.continuous_gauss.comp b.continuous⟩
  obtain ⟨u, hu⟩ := RealGrassmannian.exists_orthonormal_cube γ
  let e : EuclideanSpace ℝ (Fin r ⊕ Fin d) →ₗ[ℝ] (Fin r → ℝ) × (Fin d → ℝ) :=
    (euclid r d).symm.toLinearEquiv
  have he : Function.Injective e := (euclid r d).symm.injective
  let w (y : Fin m → unitInterval) (i : Fin n) : verticalSpace σ.M (b y) :=
    ⟨e (u i y), mem_verticalPlane_iff.1 ((σ.toSubmodule_gauss _) ▸ (hu y).2 i)⟩
  have hwi : ∀ y, LinearIndependent ℝ (w y) := fun y => by
    refine LinearIndependent.of_comp (verticalSpace σ.M (b y)).subtype ?_
    exact (hu y).1.linearIndependent.map' e (LinearMap.ker_eq_bot.2 he)
  have hproj : ∀ y v, StructureExtension.proj σ (b y) v =
      ∑ i, inner ℝ (u i y) (euclid r d v) • w y i := fun y v => by
    refine Subtype.ext ((congrArg e ((γ y).val_apply_eq_sum (hu y).1 (hu y).2 _)).trans ?_)
    rw [map_sum, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  have hcard : ∀ y, Fintype.card (Fin n) = finrank ℝ (verticalSpace σ.M (b y)) := fun y =>
    (Fintype.card_fin n).trans (σ.finrank_verticalSpace (b y).2).symm
  let B (y : Fin m → unitInterval) : Basis (Fin n) ℝ (verticalSpace σ.M (b y)) :=
    .mk (hwi y) ((hwi y).span_eq_top_of_card_eq_finrank' (hcard y)).ge
  have hB : ∀ y, ⇑(B y) = w y := fun y => Basis.coe_mk _ _
  refine ⟨B, fun i => ?_, fun i v => ?_⟩
  · simp only [hB]
    exact (euclid r d).symm.continuous.comp (u i).continuous
  · have : ∀ y, (B y).repr (StructureExtension.proj σ (b y) v) i =
        inner ℝ (u i y) (euclid r d v) := fun y => by
      rw [hproj, ← hB, (B y).repr_sum_self]
    simp only [this]
    exact (u i).continuous.inner continuous_const

end HigherBord
