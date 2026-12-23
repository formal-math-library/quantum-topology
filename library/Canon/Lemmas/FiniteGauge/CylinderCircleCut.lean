/-
The cut of the cylinder along its middle circle, and the maps of bundles over its two halves.
-/
import Canon.FiniteGauge.CircleCut
import Canon.Lemmas.FiniteGauge.BundleMap
import Canon.Lemmas.FiniteGauge.CylinderModel

/-!
# The cut of the cylinder along its middle circle

The cylinder `[0, 1] × S¹` is cut along the middle circle `{1/2} × S¹` into its two halves, each
of them a cylinder again: the copy of the middle circle in the first half is its boundary
circle `{1} × S¹`, of sign `+`, and the copy in the second half is its boundary circle
`{0} × S¹`, of sign `-`.

## Main definitions

* `FiniteGauge.cylinderParam`, `FiniteGauge.cylinderSigns`: the parametrisations and the signs
  of the two boundary circles of the cylinder.
* `FiniteGauge.cylinderHalfBundleMap R s ψ`: the map of bundles, over the inclusion of a half of
  the cylinder, from the bundle of a model to itself which an automorphism `ψ` of the bundle
  over the circle gives.

## Main results

* `FiniteGauge.isCircleCut_cylinder`: the two halves are a cut of the cylinder along its middle
  circle.
* `FiniteGauge.exists_mk_cylinderFirst_eq_of_bundleMap`: two based bundles over the cylinder
  which are mapped to a third one over the two halves, the chosen points over the middle circle
  going to one point, are the two pieces of the third, cut at this point.
* `FiniteGauge.exists_bundleMap_of_hom_cylinderFirst`: the converse.
-/

namespace FiniteGauge

universe v

open CategoryTheory MulOpposite unitInterval PrincipalBundleB

noncomputable section

/-- The signs of the two boundary circles of the cylinder: `-` for `{0} × S¹` and `+` for
`{1} × S¹`. -/
def cylinderSigns : Fin 2 → ℤˣ :=
  ![-1, 1]

/-- The parametrisations of the two boundary circles `{0} × S¹` and `{1} × S¹` of the
cylinder. -/
def cylinderParam : Fin 2 → C(Circle, I × Circle) :=
  ![⟨fun z => (0, z), by fun_prop⟩, ⟨fun z => (1, z), by fun_prop⟩]

/-- The boundary circles of the cylinder as boundary circles of its two halves: `{0} × S¹`
belongs to the first half and `{1} × S¹` to the second. -/
def cylinderIndex : Fin 2 → Fin 2 ⊕ Fin 2 :=
  ![Sum.inl 0, Sum.inr 1]

/-- The base points of the boundary circles of the cylinder are its marked points. -/
theorem cylinderParam_one (i : Fin 2) : cylinderParam i 1 = cylinderPoints i := by
  fin_cases i <;> rfl

/-- The marked points of the cylinder are the base points of its boundary circles. -/
theorem cylinderPoints_eq (i : Fin 2) : cylinderPoints i = cylinderParam i 1 :=
  (cylinderParam_one i).symm

/-- The halves of the cylinder are embedded. -/
theorem injective_cylinderHalf (s : Fin 2) : Function.Injective (cylinderHalf s) := by
  rintro ⟨t, z⟩ ⟨t', z'⟩ h
  have h1 : (((s : ℕ) : ℝ) + t) / 2 = (((s : ℕ) : ℝ) + t') / 2 :=
    congrArg (fun q : I × Circle => (q.1 : ℝ)) h
  have h2 : z = z' := congrArg Prod.snd h
  exact Prod.ext (Subtype.ext (by linarith)) h2

/-- The first half of the cylinder keeps the marked point `(0, 1)`, the second half keeps the
marked point `(1, 1)`, and the other marked point of the first half is the other marked point of
the second half: the base point of the middle circle. -/
theorem cylinderHalf_cylinderPoints :
    cylinderHalf 0 (cylinderPoints 0) = cylinderPoints 0 ∧
      cylinderHalf 1 (cylinderPoints 1) = cylinderPoints 1 ∧
      cylinderHalf 0 (cylinderPoints 1) = cylinderHalf 1 (cylinderPoints 0) := by
  refine ⟨Prod.ext (Subtype.ext ?_) rfl, Prod.ext (Subtype.ext ?_) rfl,
    Prod.ext (Subtype.ext ?_) rfl⟩ <;>
  simp [cylinderHalf, cylinderPoints]

/-- The halves of the cylinder are closed subspaces. -/
theorem isClosedEmbedding_cylinderHalf (s : Fin 2) :
    Topology.IsClosedEmbedding (cylinderHalf s) :=
  (cylinderHalf s).continuous.isClosedEmbedding (injective_cylinderHalf s)

/-- The two halves of the cylinder meet in the middle circle: a point of the first half and a
point of the second half are one point of the cylinder exactly when they are the points of the
boundary circle `{1} × S¹` of the first half and of the boundary circle `{0} × S¹` of the second
half with the same parameter. -/
theorem cylinderHalf_zero_eq_cylinderHalf_one_iff (a b : I × Circle) :
    cylinderHalf 0 a = cylinderHalf 1 b ↔
      ∃ (_ : Unit) (z : Circle), cylinderParam 1 z = a ∧ cylinderParam 0 z = b := by
  obtain ⟨t, z⟩ := a
  obtain ⟨t', z'⟩ := b
  constructor
  · intro h
    have h1 : (((0 : Fin 2) : ℕ) + (t : ℝ)) / 2 = (((1 : Fin 2) : ℕ) + (t' : ℝ)) / 2 :=
      congrArg (fun q : I × Circle => (q.1 : ℝ)) h
    have h2 : z = z' := congrArg Prod.snd h
    simp only [Fin.val_zero, Nat.cast_zero, Fin.val_one, Nat.cast_one] at h1
    have ht : (t : ℝ) = 1 := by linarith [t.2.2, t'.2.1]
    have ht' : (t' : ℝ) = 0 := by linarith [t.2.2, t'.2.1]
    exact ⟨(), z, Prod.ext (Subtype.ext ht.symm) rfl, Prod.ext (Subtype.ext ht'.symm) h2⟩
  · rintro ⟨-, w, h, h'⟩
    rw [← h, ← h']
    exact Prod.ext (Subtype.ext (by simp [cylinderHalf, cylinderParam])) rfl

/-- The cylinder, with its two boundary circles `{0} × S¹`, of sign `-`, and `{1} × S¹`, of
sign `+`, is cut along the middle circle `{1/2} × S¹` into its two halves, cylinders again: the
copy of the middle circle in the first half is the boundary circle `{1} × S¹`, and the copy in
the second half is the boundary circle `{0} × S¹`. -/
theorem isCircleCut_cylinder :
    IsCircleCut cylinderParam cylinderSigns cylinderParam cylinderSigns cylinderParam
      cylinderSigns (cylinderHalf 0) (cylinderHalf 1) (fun _ : Unit => (1 : Fin 2))
      (fun _ : Unit => (0 : Fin 2)) cylinderIndex := by
  refine ⟨isClosedEmbedding_cylinderHalf 0, isClosedEmbedding_cylinderHalf 1, ?_,
    cylinderHalf_zero_eq_cylinderHalf_one_iff, ?_, fun _ => ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · refine Set.eq_univ_of_forall ?_
    rintro ⟨t, z⟩
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · refine Or.inl ⟨(⟨2 * t, by linarith [t.2.1], by linarith⟩, z), ?_⟩
      exact Prod.ext (Subtype.ext (by simp [cylinderHalf])) rfl
    · refine Or.inr ⟨(⟨2 * t - 1, by linarith, by linarith [t.2.2]⟩, z), ?_⟩
      refine Prod.ext (Subtype.ext ?_) rfl
      simp only [cylinderHalf, ContinuousMap.coe_mk, Fin.val_one, Nat.cast_one]
      ring
  · rintro ⟨u, z⟩ ⟨u', z'⟩ h
    exact Prod.ext rfl (congrArg (fun q : I × Circle => q.2) h)
  · intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [cylinderIndex]
  · ext k
    simp only [Set.mem_range, Set.mem_ofPred_eq, Fin.exists_fin_two, cylinderIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, forall_const]
    rcases k with i | i <;> fin_cases i <;> simp
  · intro j
    fin_cases j
    · exact ⟨ContinuousMap.ext fun z =>
        Prod.ext (Subtype.ext (by simp [cylinderHalf, cylinderParam, cylinderIndex])) rfl, rfl⟩
    · exact ⟨ContinuousMap.ext fun z =>
        Prod.ext (Subtype.ext (by simp [cylinderHalf, cylinderParam, cylinderIndex])) rfl, rfl⟩

/-- A based bundle, read over another name of its marked points. -/
def BasedBundle.copy {Γ : Type v} [Group Γ] {X : Type} [TopologicalSpace X] {ι : Type}
    {y y' : ι → X} (Q : BasedBundle Γ y) (h : ∀ i, y i = y' i) : BasedBundle Γ y' where
  bundle := Q.bundle
  point := Q.point
  proj_point i := (Q.proj_point i).trans (h i)

variable {Γ : Type v} [Group Γ]

/-- The map of bundles over the inclusion of a half of the cylinder, from the bundle of a model
to itself, which an automorphism `ψ` of the bundle over the circle gives: the point `(y, r)`
goes to the point `(y', ψ r)` over the image `y'` of `y` in the half. -/
def cylinderHalfBundleMap (R : PrincipalBundleB Γ Circle) (s : Fin 2) (ψ : R ⟶ R) :
    ContinuousBundleMap (R.pullback cylinderToCircle) (R.pullback cylinderToCircle) where
  toFun := fun q : {r : (I × Circle) × R.TotalSpace // cylinderToCircle r.1 = R.proj r.2} =>
    (⟨(cylinderHalf s q.1.1, ψ.toFun q.1.2), q.2.trans (ψ.proj_toFun q.1.2).symm⟩ :
      {r : (I × Circle) × R.TotalSpace // cylinderToCircle r.1 = R.proj r.2})
  continuous_toFun := Continuous.subtype_mk
    (((cylinderHalf s).continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (ψ.continuous_toFun.comp (continuous_snd.comp continuous_subtype_val))) _
  map_smul' g q := Subtype.ext (Prod.ext rfl (ψ.map_smul' g q.1.2))

/-- The map of bundles over a half of the cylinder covers the inclusion of the half. -/
theorem proj_cylinderHalfBundleMap (R : PrincipalBundleB Γ Circle) (s : Fin 2) (ψ : R ⟶ R)
    (q : (R.pullback cylinderToCircle).TotalSpace) :
    (R.pullback cylinderToCircle).proj ((cylinderHalfBundleMap R s ψ).toFun q) =
      cylinderHalf s ((R.pullback cylinderToCircle).proj q) :=
  rfl

/-- A bundle over the circle with trivial holonomy around the circle at the point `e` has an
automorphism which moves `e` to `e g⁻¹`, for every group element `g`. -/
theorem exists_hom_apply_eq_op_inv_smul (R : PrincipalBundleB Γ Circle) (e : R.TotalSpace)
    (he : R.proj e = 1) (hx : circleLoopHolonomy R e he = 1) (g : Γ) :
    ∃ ψ : R ⟶ R, ψ.toFun e = op g⁻¹ • e := by
  have : LocallyPathConnectedSpace Circle :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  have : PathConnectedSpace Circle := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  refine exists_hom_apply_eq_of_holonomy_eq R R (⟨e, he⟩ : R.proj ⁻¹' {1})
    (⟨op g⁻¹ • e, (R.isQuotientCoveringMap.map_smul _).trans he⟩ : R.proj ⁻¹' {1})
    (monoidHom_eq_of_apply_circleLoop_eq ?_)
  have h := circleLoopHolonomy_op_inv_smul R e he g
  rw [hx, mul_one, mul_inv_cancel] at h
  exact hx.trans h.symm

/-- Two based bundles over the cylinder which are mapped to a third one, `Q`, by maps of bundles
over the inclusions of the two halves, so that the chosen points over the two copies of the
middle circle go to one point `p` and the other chosen points go to the chosen points of `Q`,
are the two pieces of `Q`, cut along the middle circle at `p`. -/
theorem exists_mk_cylinderFirst_eq_of_bundleMap {Q₁ Q₂ Q : BasedBundle Γ cylinderPoints}
    (Φ₁ : ContinuousBundleMap Q₁.bundle Q.bundle)
    (Φ₂ : ContinuousBundleMap Q₂.bundle Q.bundle)
    (h₁ : ∀ e, Q.bundle.proj (Φ₁.toFun e) = cylinderHalf 0 (Q₁.bundle.proj e))
    (h₂ : ∀ e, Q.bundle.proj (Φ₂.toFun e) = cylinderHalf 1 (Q₂.bundle.proj e))
    (hS : Φ₁.toFun (Q₁.point 1) = Φ₂.toFun (Q₂.point 0))
    (h0 : Q.point 0 = Φ₁.toFun (Q₁.point 0)) (h1 : Q.point 1 = Φ₂.toFun (Q₂.point 1)) :
    ∃ (p : Q.bundle.TotalSpace) (hp : Q.bundle.proj p = cylinderMid),
      Quotient.mk (isIsomorphicSetoid (BasedBundle Γ cylinderPoints)) (Q.cylinderFirst p hp) =
          Quotient.mk _ Q₁ ∧
        Quotient.mk (isIsomorphicSetoid (BasedBundle Γ cylinderPoints)) (Q.cylinderSecond p hp) =
          Quotient.mk _ Q₂ := by
  have hp : Q.bundle.proj (Φ₁.toFun (Q₁.point 1)) = cylinderMid := by
    rw [h₁, Q₁.proj_point 1]
    exact Prod.ext (Subtype.ext (by simp [cylinderHalf, cylinderPoints, cylinderMid])) rfl
  refine ⟨Φ₁.toFun (Q₁.point 1), hp, ?_, ?_⟩
  · refine (BasedBundle.mk_eq_mk_iff_nonempty_hom.mpr
      ⟨⟨Φ₁.toPullback (cylinderHalf 0) h₁, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩⟩).symm
    · exact Subtype.ext (Prod.ext (Q₁.proj_point 0) h0.symm)
    · exact Subtype.ext (Prod.ext (Q₁.proj_point 1) rfl)
  · refine (BasedBundle.mk_eq_mk_iff_nonempty_hom.mpr
      ⟨⟨Φ₂.toPullback (cylinderHalf 1) h₂, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩⟩).symm
    · exact Subtype.ext (Prod.ext (Q₂.proj_point 0) hS.symm)
    · exact Subtype.ext (Prod.ext (Q₂.proj_point 1) h1.symm)

/-- The two pieces of a based bundle `Q` over the cylinder, cut along the middle circle at a
point `p`, are mapped to `Q` by maps of bundles over the inclusions of the two halves which take
the chosen points over the two copies of the middle circle to `p` and the other chosen points
to the chosen points of `Q`; so are all based bundles with morphisms to the pieces. -/
theorem exists_bundleMap_of_hom_cylinderFirst {Q₁ Q₂ Q : BasedBundle Γ cylinderPoints}
    (p : Q.bundle.TotalSpace) (hp : Q.bundle.proj p = cylinderMid)
    (f₁ : Q₁ ⟶ Q.cylinderFirst p hp) (f₂ : Q₂ ⟶ Q.cylinderSecond p hp) :
    ∃ (Φ₁ : ContinuousBundleMap Q₁.bundle Q.bundle)
      (Φ₂ : ContinuousBundleMap Q₂.bundle Q.bundle),
      (∀ e, Q.bundle.proj (Φ₁.toFun e) = cylinderHalf 0 (Q₁.bundle.proj e)) ∧
      (∀ e, Q.bundle.proj (Φ₂.toFun e) = cylinderHalf 1 (Q₂.bundle.proj e)) ∧
      Φ₁.toFun (Q₁.point 1) = Φ₂.toFun (Q₂.point 0) ∧
      Q.point 0 = Φ₁.toFun (Q₁.point 0) ∧ Q.point 1 = Φ₂.toFun (Q₂.point 1) := by
  refine ⟨(Hom.toContinuousBundleMap f₁.hom).comp
      (ContinuousBundleMap.ofPullback Q.bundle (cylinderHalf 0)),
    (Hom.toContinuousBundleMap f₂.hom).comp
      (ContinuousBundleMap.ofPullback Q.bundle (cylinderHalf 1)),
    fun e => ?_, fun e => ?_, ?_, ?_, ?_⟩
  · exact (f₁.hom.toFun e).2.symm.trans (congrArg (cylinderHalf 0) (f₁.hom.proj_toFun e))
  · exact (f₂.hom.toFun e).2.symm.trans (congrArg (cylinderHalf 1) (f₂.hom.proj_toFun e))
  · exact (congrArg (fun q => q.1.2) (f₁.map_point 1)).trans
      (congrArg (fun q => q.1.2) (f₂.map_point 0)).symm
  · exact (congrArg (fun q => q.1.2) (f₁.map_point 0)).symm
  · exact (congrArg (fun q => q.1.2) (f₂.map_point 1)).symm

end

end FiniteGauge
