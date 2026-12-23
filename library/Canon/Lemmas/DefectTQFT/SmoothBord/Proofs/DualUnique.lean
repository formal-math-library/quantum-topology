/-
Labels that exhaust the label sets have at most one compatible system of adjacency maps.
-/
import Canon.FloerAnalysis.TurnedUnknot.SphereLinear
import Canon.Lemmas.DefectTQFT.SmoothBord.Compatibility

/-!
# Uniqueness of dual spheres

A linear map of positive determinant relates two simplices of the same orientation. Its action on
the unit sphere is an isomorphism of the duals of their boundaries. So the decorated dual of the
boundary of a simplex depends on the orientation and on the labels alone, and adjacency maps that
are compatible with the labels of an orbifold datum are determined on these labels.

## Main results

* `OrientedStratified.dualSphere_equivalent`: the duals for two simplices are isomorphic.
* `OrientedStratified.SphereClass.IsDual.equivalent`,
  `OrientedStratified.SphereClass.IsDual.unique`: spheres and classes of spheres.
* `DefectTQFT.DualLabels.IsCompatible.unique`: compatible adjacency maps, if there are no further
  labels.
-/

open Set Filter Topology SignedModel MaximalAtlas Module Manifold Metric
open scoped ContDiff InnerProductSpace

noncomputable section

universe u v w

/-- A linear automorphism of positive determinant preserves the orientation of the sphere. -/
theorem Manifold.preserves_sphereLinear_of_det_pos {n : ℕ}
    {A : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (hA : 0 < LinearMap.det (A.toLinearEquiv :
      EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))) :
    (sphereOrientation n).Preserves (sphereOrientation n) (sphereLinear A) := fun x => by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡 n) x) :=
    finBasis ℝ (EuclideanSpace ℝ (Fin n))
  have hι : MDifferentiableAt (𝓡 n) (𝓡 (n + 1))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → _) x :=
    (contMDiff_coe_sphere x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hf := (A.hasFDerivAt (x := (x : EuclideanSpace ℝ (Fin (n + 1))))).hasMFDerivAt.comp x
    hι.hasMFDerivAt
  have h (o : Orientation (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
      (hb : b.orientation = o.toFun x) : o.PreservesAt (sphereOrientation n) (sphereLinear A) x ↔
        b.orientation = (sphereOrientation n).toFun x := by
    refine (Orientation.preservesAt_sphereRetraction_iff finrank_euclideanSpace_fin
      hf.mdifferentiableAt (linear_coe_sphere_ne_zero A x) b hb).trans
        (Iff.trans ?_ (basis_orientation_eq_sphereOrientation_iff n x b).symm)
    rw [hf.mfderiv]
    refine (iff_of_eq (congrArg (0 < ·) (det_cons_linear A x fun j => ?_))).trans
      (mul_pos_iff_of_pos_left hA)
    rfl
  rcases b.orientation_eq_or_eq_neg ((sphereOrientation n).toFun x) with hb | hb
  · exact (h _ hb.symm).2 hb.symm
  · refine (Orientation.preservesAt_or_neg _ _ ((sphereLinear A).mfderivToContinuousLinearEquiv
      (by simp) x).bijective).resolve_right fun h' => ?_
    have h1 := (h (-sphereOrientation n) ((congrArg Neg.neg hb).trans
      (neg_neg b.orientation)).symm).1 (by simpa only [Orientation.neg_neg] using h'.neg_neg)
    exact Module.Ray.ne_neg_self _ (h1.trans hb)

/-- Reversing all signs twice changes nothing. -/
theorem MaximalAtlas.isIsoAt_push_push {n : ℕ} {D : Set (Fin n → ℝ)} {X : Type*}
    [TopologicalSpace X] {G : StructureGroupoid (SignedModel D)} [ClosedUnderRestriction G]
    (a : MaximalAtlas G X) (hG : ∀ τ ∈ G, (mulSign (-1)).toOpenPartialHomeomorph.symm ≫ₕ
      (τ ≫ₕ (mulSign (-1)).toOpenPartialHomeomorph) ∈ G) (x : X) :
    ((a.push _ rfl hG).push _ rfl hG).IsIsoAt a id x := by
  obtain ⟨e, he, hx⟩ := a.exists_mem_source x
  exact ⟨_, trans_mem_push _ _ rfl hG (trans_mem_push _ _ rfl hG he), e, he,
    ⟨⟨hx, trivial⟩, trivial⟩, fun _ hy => hy.1.1, fun y _ => Prod.ext
      (show (e y).1 = -1 * (-1 * (e y).1) by simp) rfl⟩

namespace OrientedStratified

theorem Stratification.isOrientedIsoAt_rev_rev {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ} {X : Type w}
    [TopologicalSpace X] (S : Stratification C n X) (x : X) : S.rev.rev.IsOrientedIsoAt S id x :=
  ⟨S.orientation.isIsoAt_push_push rev_mem_degreeGroupoid x, .of_forall fun _ _ => Iff.rfl,
    fun j hx => ⟨id, .of_forall fun _ => rfl,
      (S.strataAtlas j).isIsoAt_push_push rev_mem_smoothGroupoid ⟨x, hx⟩⟩⟩

variable {n : ℕ} {L : Fin (n + 1) → Type v} {N : Set (Decorated fullSpace L (Euc n))} {s : ℤˣ}

theorem SphereClass.IsReverse.symm {c c' : SphereClass N} (h : c.IsReverse c') :
    c'.IsReverse c := by
  obtain ⟨S, T, hS, hT, hST⟩ := h
  exact ⟨T, S, hT, hS, hST.symm.rev.trans
    ⟨.refl _, fun x => ⟨S.1.isOrientedIsoAt_rev_rev x, rfl⟩⟩⟩

section Simplices

variable {p q : Fin (n + 2) → Euc (n + 1)}
  (h : 0 < (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det (PL.simplexFrame p) *
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det (PL.simplexFrame q))

include h

/-- A linear map of positive determinant relates two simplices of the same orientation. -/
theorem exists_inner_sub_eq : ∃ T : Euc (n + 1) ≃L[ℝ] Euc (n + 1),
    0 < LinearMap.det (T.toLinearEquiv : Euc (n + 1) →ₗ[ℝ] Euc (n + 1)) ∧
      ∀ v w y, ⟪q v - q w, T y⟫_ℝ = ⟪p v - p w, y⟫_ℝ := by
  let e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  obtain ⟨hl, hs⟩ := (e.toBasis.is_basis_iff_det (v := PL.simplexFrame q)).2
    (isUnit_iff_ne_zero.2 (right_ne_zero_of_mul h.ne'))
  let S := (Basis.mk hl hs.ge).constr ℝ (PL.simplexFrame p)
  have hS : S ∘ PL.simplexFrame q = PL.simplexFrame p := funext fun i =>
    (congrArg S (Basis.mk_apply hl hs.ge i).symm).trans (Basis.constr_basis _ _ _ _)
  have hS' (v) : S (q v - q 0) = p v - p 0 := by
    induction v using Fin.cases with
    | zero => simp
    | succ i => exact congrFun hS i
  let T := (LinearMap.adjoint S).toContinuousLinearMap
  have hT : 0 < T.det := by
    change 0 < LinearMap.det (LinearMap.adjoint S)
    rw [← LinearMap.det_toMatrix e.toBasis, LinearMap.toMatrix_adjoint, Matrix.det_conjTranspose,
      LinearMap.det_toMatrix, star_trivial]
    rw [← hS, Basis.det_comp, mul_assoc] at h
    exact pos_of_mul_pos_left h (mul_self_nonneg _)
  refine ⟨T.toContinuousLinearEquivOfDetNeZero hT.ne', hT, fun v w y => ?_⟩
  refine (LinearMap.adjoint_inner_right S _ _).trans ?_
  rw [← sub_sub_sub_cancel_right (q v) (q w) (q 0), map_sub, hS', hS', sub_sub_sub_cancel_right]

/-- The decorated duals of the boundaries of two simplices of the same orientation are
isomorphic. -/
theorem dualSphere_equivalent (a : ∀ i, L i) (hp : AffineIndependent ℝ p)
    (hq : AffineIndependent ℝ q) : (dualSphere s a hp).Equivalent (dualSphere s a hq) := by
  obtain ⟨T, hT, hi⟩ := exists_inner_sub_eq h
  let r := (sphereLinear T).toHomeomorph
  have h0 (x : UnitSphere n) : ‖T x‖ ≠ 0 := norm_ne_zero_iff.2 (linear_coe_sphere_ne_zero T x)
  have hr (x : UnitSphere n) : 0 < ‖T x‖⁻¹ := inv_pos.2 ((norm_nonneg _).lt_of_ne' (h0 x))
  have hl (x : UnitSphere n) (v w) :
      ⟪q v, (r x : Euc (n + 1))⟫_ℝ - ⟪q w, (r x : Euc (n + 1))⟫_ℝ =
        ‖T x‖⁻¹ * (⟪p v, (x : Euc (n + 1))⟫_ℝ - ⟪p w, (x : Euc (n + 1))⟫_ℝ) := by
    rw [← inner_sub_left, ← inner_sub_left, ← hi, ← inner_smul_right]
    exact congrArg _ (coe_sphereLinear T x)
  refine Stratification.equivalent_decorate a r fun x => ?_
  have h1 := preserves_sphereLinear_of_det_pos hT x
  have ho : (endOrientation (sphereOrientation n)).PreservesAt
      (endOrientation (sphereOrientation n)) r x := by
    unfold endOrientation
    split_ifs
    exacts [h1, h1.neg_neg]
  refine isOrientedIsoAt_ofLargest (isTransverseAt_inner_sphere hp) (isTransverseAt_inner_sphere hq)
    (isIsoAt_ofOrientation ((sphereLinear T).isLocalDiffeomorph x) ho) (e := id)
    (strictMono_id.strictMonoOn _) ?_ (μ := fun x => ‖T x‖⁻¹) (.of_forall fun y =>
      ⟨((T.continuous.comp continuous_subtype_val).norm.inv₀ h0).continuousAt, hr y,
        fun v _ w _ => hl y v w⟩)
  rw [Finset.image_id]
  ext v
  simp only [mem_largest, ← sub_nonneg (b := ⟪_, (r x : Euc (n + 1))⟫_ℝ), hl,
    mul_nonneg_iff_of_pos_left (hr x), sub_nonneg]

end Simplices

/-- Decorated spheres whose classes are dual to simplices of the same orientation, with the same
labels, are isomorphic, whatever neighbourhoods the two classes allow. -/
theorem SphereClass.IsDual.equivalent {N' : Set (Decorated fullSpace L (Euc n))}
    {S : modelledSpheres N} {T : modelledSpheres N'} {a : ∀ i, L i} {ε : ℤˣ}
    (h : SphereClass.IsDual (Quot.mk _ S : SphereClass N) s a ε)
    (h' : SphereClass.IsDual (Quot.mk _ T : SphereClass N') s a ε) : S.1.Equivalent T.1 := by
  obtain ⟨p, hp, _, hS, hε⟩ := h
  obtain ⟨q, hq, _, hT, hε'⟩ := h'
  have hpq := mul_pos hε hε'
  rw [mul_mul_mul_comm] at hpq
  exact (SphereClass.mk_eq_mk_iff.1 hS).symm.trans ((dualSphere_equivalent
    (pos_of_mul_pos_right hpq (mul_self_nonneg _)) a hp hq).trans (SphereClass.mk_eq_mk_iff.1 hT))

/-- At most one class of decorated spheres is dual to the simplices of one orientation. -/
theorem SphereClass.IsDual.unique {c c' : SphereClass N} {a : ∀ i, L i} {ε : ℤˣ}
    (h : c.IsDual s a ε) (h' : c'.IsDual s a ε) : c = c' := by
  obtain ⟨S⟩ := c
  obtain ⟨T⟩ := c'
  exact Quot.sound (h.equivalent h')

end OrientedStratified

namespace DefectTQFT

/-- If there is one label in each dimension, at most one system of adjacency maps assigns to each of
them the dual of the boundary of a simplex. -/
theorem HasDualSpheres.unique {s : ℤˣ} {n : ℕ} {L : Fin (n + 1) → Type u} {a : ∀ i, L i}
    (ha : ∀ i (x : L i), x = a i) {F F' : (adjacencyLevel.{u} n).Maps L}
    (h : HasDualSpheres s n F a) (h' : HasDualSpheres s n F' a) : F = F' := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨F, f, hf⟩ := F
    obtain ⟨F', f', hf'⟩ := F'
    obtain rfl : F = F' := ih (fun i => ha i.succ) h.1 h'.1
    obtain rfl : f = f' := funext fun x => funext fun ε => by
      obtain rfl := ha 0 x
      rcases Int.units_eq_one_or ε with rfl | rfl
      exacts [h.2.unique h'.2, (h.2.of_isReverse (hf _)).unique (h'.2.of_isReverse (hf' _))]
    rfl

/-- **The labels of an orbifold datum determine the adjacency maps** with which they are compatible,
if there are no further labels. -/
theorem DualLabels.IsCompatible.unique {m : ℕ} {L : Fin (m + 2) → Type u} {A : DualLabels L}
    (hA : ∀ i (x : L i.succ), x = A.label i) (h0 : ∀ x, x = A.pos ∨ x = A.neg)
    {F F' : (adjacencyLevel.{u} (m + 1)).Maps L} (h : A.IsCompatible F) (h' : A.IsCompatible F') :
    F = F' := by
  obtain ⟨F, f, hf⟩ := F
  obtain ⟨F', f', hf'⟩ := F'
  obtain rfl : F = F' := h.1.unique hA h'.1
  obtain rfl : f = f' := funext fun x => funext fun ε => by
    rcases h0 x with rfl | rfl <;> rcases Int.units_eq_one_or ε with rfl | rfl
    · exact h.2.1.unique h'.2.1
    · exact (h.2.1.of_isReverse (hf _)).unique (h'.2.1.of_isReverse (hf' _))
    · exact (h.2.2.of_isReverse (hf _).symm).unique (h'.2.2.of_isReverse (hf' _).symm)
    · exact h.2.2.unique h'.2.2
  rfl

end DefectTQFT

end
