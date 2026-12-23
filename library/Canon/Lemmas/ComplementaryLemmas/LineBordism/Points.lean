/-
The signed points of an object of the bordism category of directed lines.
-/
import Canon.Lemmas.ComplementaryLemmas.LineBordism.Coordinates
import Canon.Lemmas.ComplementaryLemmas.LineBordism.Structure
import Canon.Lemmas.Checks.UncollaredBordism
import Canon.Published2.SignedPoints

/-!
# The signed points of objects on directed lines

For a group with one element an object of the bordism category in dimension one is a finite set of
points on a directed line, with an arrow of time.  A point is positive when the direction of the
line at the point is that of the arrow.

## Main definitions

* `ComplementaryLemmas.LineBordism.sign Y y`: the sign of a point of an object.
* `ComplementaryLemmas.LineBordism.points Y`: the signed points of a finite family of objects.
-/

open Set Function Topology Manifold Module Bordism Checks
open scoped ContDiff HnManifold Bundle

noncomputable section

namespace ComplementaryLemmas.LineBordism

variable {G : Type} [Group G] [TopologicalSpace G] [Subsingleton G]
  {ρ : G →ₜ* Matrix.orthogonalGroup (Fin 1) ℝ}

attribute [local instance] HnObject.t2Space HnObject.nonempty finite_time

open Classical in
/-- The sign of a point: it is positive when the chosen vector goes forward. -/
def sign (Y : HnObject.{0} ρ) (y : Y.time ⁻¹' {0}) : ℤˣ :=
  if Y.PointsForward y (direction Y.germ y) then 1 else -1

theorem sign_eq_one_iff {Y : HnObject.{0} ρ} {y : Y.time ⁻¹' {0}} :
    sign Y y = 1 ↔ Y.PointsForward y (direction Y.germ y) := by
  unfold sign
  split_ifs with h
  · simp [h]
  · simp only [h, iff_false]
    decide

variable {ι κ : Type} {Y₀ : ι → HnObject.{0} ρ} {Y₁ : κ → HnObject.{0} ρ}

/-- The signed points of a finite family of objects. -/
def points [Finite ι] (Y : ι → HnObject.{0} ρ) : BordismB.ClosedOrientedManifold 0 :=
  Published2.SignedPoints.manifold (X := Σ a, (Y a).time ⁻¹' {0}) fun y ↦ sign (Y y.1) y.2

/-- Bases of a line have the same orientation when their vectors are positive multiples. -/
theorem orientation_eq_reindex_iff {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ} (h : m = 1)
    (c : Basis (Fin m) ℝ V) (b : Basis (Fin 1) ℝ V) (i : Fin m) :
    ∃ s : ℝ, b 0 = s • c i ∧
      (c.orientation = (b.reindex (finCongr h.symm)).orientation ↔ 0 < s) := by
  subst h
  obtain rfl := Subsingleton.elim i 0
  refine ⟨c.repr (b 0) 0, ?_, ?_⟩
  · conv_lhs => rw [← c.sum_repr (b 0), Fin.sum_univ_one]
  · rw [finCongr_refl, Basis.reindex_refl, Basis.orientation_eq_iff_det_pos, Basis.det_apply,
      Matrix.det_fin_one, Basis.toMatrix_apply]

/-- At a boundary point an outward vector is positive exactly when the chosen vector goes
outward. -/
theorem orientation_eq_iff {W : HnManifold.{0} (𝓡∂ 1) ρ} {x : W.carrier}
    (c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (TangentSpace (𝓡∂ 1) x))
    {i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))} (hc : WithLp.ofLp (c i) 0 < 0) :
    c.orientation = (orientation W).toFun x ↔ WithLp.ofLp (direction W x) 0 < 0 := by
  obtain ⟨s, h, h'⟩ := orientation_eq_reindex_iff (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) c
    (frame W x).toBasis i
  rw [OrthonormalBasis.coe_toBasis] at h
  have h0 : WithLp.ofLp (direction W x) 0 = s * WithLp.ofLp (c i) 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ WithLp.ofLp v 0) h
  refine h'.trans ?_
  rw [h0]
  exact ⟨fun hs ↦ mul_neg_of_pos_of_neg hs hc, fun hs ↦ not_le.1 fun h ↦
    hs.not_ge (mul_nonneg_of_nonpos_of_nonpos h hc.le)⟩
section Sign

/-- The rate at which time passes along a tangent vector. -/
def timeRate (Y : HnObject.{0} ρ) (y : Y.time ⁻¹' {0}) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  mfderiv (𝓡 1) 𝓘(ℝ, ℝ) Y.time y.1

/-- The chosen vector crosses the object. -/
theorem timeRate_direction_ne_zero (Y : HnObject.{0} ρ) (y : Y.time ⁻¹' {0}) :
    timeRate Y y (direction Y.germ y) ≠ 0 := fun h ↦ Y.mfderiv_time_ne_zero y y.2 <| by
  change timeRate Y y = 0
  ext v
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) (direction_ne_zero Y.germ y) v
  exact (map_smul _ c _).trans ((congrArg (c • ·) h).trans (smul_zero c))

/-- A multiple of the chosen vector goes forward when that vector does and the factor is positive,
or neither. -/
theorem pointsForward_smul_iff {Y : HnObject.{0} ρ} {y : Y.time ⁻¹' {0}} {c : ℝ} (hc : c ≠ 0) :
    Y.PointsForward y (c • direction Y.germ y) ↔ (0 < c ↔ sign Y y = 1) := by
  have key : ∀ r : ℝ, r ≠ 0 → ∀ P : Prop, (P ↔ 0 < c * r) ↔ (0 < c ↔ (P ↔ 0 < r)) := by
    intro r hr P
    rcases hc.lt_or_gt with hc | hc
    · rw [← smul_eq_mul, smul_pos_iff_of_neg_left hc, ← not_le, hr.symm.le_iff_lt]
      have := hc.not_gt
      tauto
    · rw [mul_pos_iff_of_pos_left hc]
      tauto
  rw [sign_eq_one_iff]
  exact (iff_congr Iff.rfl (Iff.of_eq (congrArg (0 < ·) (map_smul (timeRate Y y) c _)))).trans
    (key _ (timeRate_direction_ne_zero Y y) _)

/-- The chosen vector at a point of a bordism has a nonzero coordinate. -/
theorem direction_apply_ne_zero {W : HnManifold.{0} (𝓡∂ 1) ρ} (x : W.carrier) :
    WithLp.ofLp (direction W x) 0 ≠ 0 := fun h ↦ direction_ne_zero W x <|
  WithLp.ofLp_injective 2 (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h)

end Sign

/-- A basis of a space of dimension zero is positive at the points of sign one. -/
theorem orientation_eq_signedPoints_iff {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) S] [IsManifold (𝓡 0) 1 S] (ε : S → ℤˣ) (x : S)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ (TangentSpace (𝓡 0) x)) :
    b.orientation = (Published2.SignedPoints.orientation ε).toFun x ↔ ε x = 1 := by
  let e : Orientation ℝ (EuclideanSpace ℝ (Fin 0)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) :=
    (Manifold.Orientation.euclidean 0).toFun 0
  have hb : b.orientation = e := by
    have hi : IsEmpty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) := by
      rw [finrank_euclideanSpace_fin]
      infer_instance
    refine Eq.trans ?_ (Basis.orientation_reindex _ _)
    exact congrArg Basis.orientation (Basis.eq_of_apply_eq fun i ↦ isEmptyElim i)
  change b.orientation = (if ε x = 1 then e else -e) ↔ _
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ hb⟩
  · exact ⟨fun h' ↦ (Module.Ray.ne_neg_self e (hb.symm.trans h')).elim, fun h' ↦ (h h').elim⟩
/-- A basis of a space of dimension zero is negative at the points of sign minus one. -/
theorem orientation_eq_neg_signedPoints_iff {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) S] [IsManifold (𝓡 0) 1 S] (ε : S → ℤˣ) (x : S)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ (TangentSpace (𝓡 0) x)) :
    b.orientation = (-Published2.SignedPoints.orientation ε).toFun x ↔ ε x ≠ 1 := by
  rw [ne_eq, ← orientation_eq_signedPoints_iff ε x b]
  refine ⟨fun h h' ↦ Module.Ray.ne_neg_self _ (h'.symm.trans h), fun h ↦ ?_⟩
  exact ((congrArg Neg.neg ((b.orientation_ne_iff_eq_neg _).1 (Ne.symm h))).trans
    (_root_.Orientation.neg_neg_eq _)).symm

end ComplementaryLemmas.LineBordism
