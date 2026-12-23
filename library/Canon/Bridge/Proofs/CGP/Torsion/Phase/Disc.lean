/-
The degree of a field of vectors on a meridian disc with a constant rim in a turning frame.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.HasDegree
import Canon.Other.Proofs.Lemmas.Manifold.Unknot.Tube
import Canon.Other.Proofs.Manifold.FirstHomology

/-!
# Degrees of fields on meridian discs

A frame `A` along the rim of a disc carries the coordinates of vectors along the disc to space.
Turned with the rim it is the frame of the radial vectors.  A field of coordinates on the disc
which is constant in the turned frame on the rim has a degree: the class on the cylinder that
shrinks the rim to the centre, closed by the paths of the two frames from the axis.

## Main definitions

* `Canon.FieldDegree.circleCycle`, `Canon.FieldDegree.vec`, `Canon.FieldDegree.axis`,
  `Canon.FieldDegree.rot`, `Canon.FieldDegree.twisted`
* `Canon.FieldDegree.discClass`, `Canon.FieldDegree.HasDiscDegree`,
  `Canon.FieldDegree.HasTurnDegree`

## Main results

* `Canon.FieldDegree.discClass_sub`
* `Canon.FieldDegree.HasDiscDegree.neg`, `Canon.FieldDegree.HasDiscDegree.of_radial`
-/

noncomputable section

open Set Metric

namespace Canon.FieldDegree

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The circle run once anticlockwise, as a cycle. -/
def circleCycle : singularChains Circle 1 := (pathSimplex circlePath.toContinuousMap).toChain

theorem singularBoundary_circleCycle : singularBoundary Circle 0 circleCycle = 0 := by
  rw [circleCycle, singularBoundary_pathSimplex]
  simp

/-- The vector with the coordinates `t` along the core and `z` in the disc. -/
def vec (t : ℝ) (z : ℂ) : E3 := UnknotTube.splitEquiv.symm (t, z)

theorem vec_eq_zero {t : ℝ} {z : ℂ} : vec t z = 0 ↔ t = 0 ∧ z = 0 := by
  simp [vec, Prod.ext_iff]

theorem neg_vec (t : ℝ) (z : ℂ) : -vec t z = vec (-t) (-z) := by
  rw [vec, vec, ← map_neg]
  rfl

/-- The unit vector along the core. -/
def axis : E3 := vec 1 0

theorem axis_ne_zero : axis ≠ 0 := fun h => one_ne_zero (vec_eq_zero.1 h).1

theorem neg_axis_ne_zero : -axis ≠ 0 := neg_ne_zero.2 axis_ne_zero

/-- The rotation of the disc coordinate of a vector by a point of the circle. -/
def rot : C(Circle × E3, E3) :=
  ⟨fun q => UnknotTube.splitEquiv.symm ((UnknotTube.splitEquiv q.2).1,
    (q.1 : ℂ) * (UnknotTube.splitEquiv q.2).2), by
    have h : Continuous fun q : Circle × E3 => UnknotTube.splitEquiv q.2 :=
      UnknotTube.splitEquiv.continuous.comp continuous_snd
    exact UnknotTube.splitEquiv.symm.continuous.comp (h.fst.prodMk
      ((continuous_subtype_val.comp continuous_fst).mul h.snd))⟩

theorem rot_vec (a : Circle) (t : ℝ) (z : ℂ) : rot (a, vec t z) = vec t (a * z) := by
  simp [rot, vec]

theorem rot_axis (a : Circle) : rot (a, axis) = axis := by
  rw [axis, rot_vec, mul_zero]

theorem rot_neg_axis (a : Circle) : rot (a, -axis) = -axis := by
  rw [axis, neg_vec, neg_zero, rot_vec, mul_zero]

theorem isFrame_rot : IsFrame rot where
  ne_zero a v hv h := hv <| by
    have h' := UnknotTube.splitEquiv.symm.map_eq_zero_iff.1 h
    simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, mul_eq_zero, Circle.coe_ne_zero,
      false_or] at h'
    exact UnknotTube.splitEquiv.map_eq_zero_iff.1 (Prod.ext h'.1 h'.2)
  map_neg a v := by
    show UnknotTube.splitEquiv.symm _ = -UnknotTube.splitEquiv.symm _
    rw [map_neg UnknotTube.splitEquiv, ← map_neg UnknotTube.splitEquiv.symm]
    simp

variable {A : C(Circle × E3, E3)}

/-- A frame turned with the rim. -/
def twisted (A : C(Circle × E3, E3)) : C(Circle × E3, E3) :=
  ⟨fun q => A (q.1, rot q), by fun_prop⟩

theorem twisted_apply (A : C(Circle × E3, E3)) (a : Circle) (v : E3) :
    twisted A (a, v) = A (a, rot (a, v)) := rfl

theorem isFrame_twisted (hA : IsFrame A) : IsFrame (twisted A) where
  ne_zero a v hv := hA.ne_zero a _ (isFrame_rot.ne_zero a v hv)
  map_neg a v := by rw [twisted_apply, isFrame_rot.map_neg, hA.map_neg, twisted_apply]

/-- The coordinates on a disc along its radii, read in the frame at the end of each radius. -/
def discFamily (A : C(Circle × E3, E3)) (W : C(ℂ, E3)) : C(Circle × ℝ, E3) :=
  ⟨fun p => A (p.1, W ((p.2 : ℂ) * p.1)), by fun_prop⟩

/-- The class of the coordinates on a disc, from the axis at the centre to the rim. -/
def discClass (A : C(Circle × E3, E3)) (W : C(ℂ, E3)) : DegreeClass :=
  cylinderClass (discFamily A W) circleCycle + arcClass A axis (W 0) circleCycle

/-- The coordinates `W` on a disc with the constant rim `ρ` in the turned frame have the degree
`n`. -/
def HasDiscDegree (A : C(Circle × E3, E3)) (W : C(ℂ, E3)) (ρ : E3) (n : ℤ) : Prop :=
  HasDegree (discClass A W - arcClass (twisted A) axis ρ circleCycle) n

/-- The degree of the turn of the axis over, against the constant turn. -/
def HasTurnDegree (A : C(Circle × E3, E3)) (e : ℤ) : Prop :=
  HasDegree (arcClass A axis (-axis) circleCycle -
    arcClass (twisted A) axis (-axis) circleCycle) e

/-- A family of coordinates on the rim. -/
def rimFamily (A : C(Circle × E3, E3)) (H : C(ℝ × ℂ, E3)) : C(Circle × ℝ, E3) :=
  ⟨fun p => A (p.1, H (p.2, p.1)), by fun_prop⟩

/-- **A homotopy on the disc changes the class by its class on the rim.** -/
theorem discClass_sub (hA : IsFrame A) {H : C(ℝ × ℂ, E3)} (hH : ∀ p, H p ≠ 0) {W W' : C(ℂ, E3)}
    (h0 : ∀ z : ℂ, ‖z‖ ≤ 1 → H (0, z) = W z) (h1 : ∀ z : ℂ, ‖z‖ ≤ 1 → H (1, z) = W' z) :
    discClass A W' - discClass A W = cylinderClass (rimFamily A H) circleCycle := by
  let Q : C((Circle × ℝ) × ℝ, E3) :=
    ⟨fun r => A (r.1.1, H (r.1.2, (r.2 : ℂ) * r.1.1)), by fun_prop⟩
  have h := cylinderClass_square (H := Q) (fun r => hA.ne_zero _ _ (hH _))
    singularBoundary_circleCycle
  have hn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a : Circle, ‖(t : ℂ) * a‖ ≤ 1 := fun t ht a => by
    simp [Circle.norm_coe, abs_of_nonneg ht.1, ht.2]
  have hs : ∀ a t, sideTop Q (a, t) = rimFamily A H (a, t) := fun a t => by
    simp [Q, sideTop, rimFamily]
  rw [cylinderClass_congr_univ (G := sideTop Q) fun a t _ => hs a t,
    cylinderClass_congr_univ (G := sideLeft Q) (G' := discFamily A W) fun a t ht =>
      congrArg (fun v => A (a, v)) (h0 _ (hn t ht a)),
    cylinderClass_congr_univ (G := sideRight Q) (G' := discFamily A W') fun a t ht =>
      congrArg (fun v => A (a, v)) (h1 _ (hn t ht a)),
    cylinderClass_eq_arcClass hA (G := sideBottom Q) ⟨fun t => H (t, 0), by fun_prop⟩
      (fun a t _ => by simp [Q, sideBottom]) (fun t _ => hH _) (a := W 0) (b := W' 0)
      (h0 0 (by simp)) (h1 0 (by simp)) singularBoundary_circleCycle] at h
  have hW0 : W 0 ≠ 0 := h0 0 (by simp) ▸ hH _
  have hW1 : W' 0 ≠ 0 := h1 0 (by simp) ▸ hH _
  rw [discClass, discClass,
    ← arcClass_trans hA axis_ne_zero hW0 hW1 singularBoundary_circleCycle]
  linear_combination (norm := abel) -h

/-- A homotopy on the disc which moves the rim as a path in the turned frame keeps the degree. -/
theorem HasDiscDegree.congr (hA : IsFrame A) {H : C(ℝ × ℂ, E3)} (hH : ∀ p, H p ≠ 0)
    {W W' : C(ℂ, E3)} (h0 : ∀ z : ℂ, ‖z‖ ≤ 1 → H (0, z) = W z)
    (h1 : ∀ z : ℂ, ‖z‖ ≤ 1 → H (1, z) = W' z) {ρ ρ' : E3} (hρ : ρ ≠ 0) (hρ' : ρ' ≠ 0)
    (hrim : cylinderClass (rimFamily A H) circleCycle = arcClass (twisted A) ρ ρ' circleCycle)
    {n : ℤ} (h : HasDiscDegree A W ρ n) : HasDiscDegree A W' ρ' n := by
  unfold HasDiscDegree at h ⊢
  convert h using 1
  rw [← arcClass_trans (isFrame_twisted hA) axis_ne_zero hρ hρ' singularBoundary_circleCycle,
    ← hrim, ← discClass_sub hA hH h0 h1]
  abel

/-- Coordinates that are radially constant in the turned frame. -/
theorem HasDiscDegree.of_radial (hA : IsFrame A) {W : C(ℂ, E3)} (γ : C(ℝ, E3))
    (hW : ∀ a : Circle, ∀ t ∈ Icc (0 : ℝ) 1, W ((t : ℂ) * a) = rot (a, γ t))
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0) {n : ℤ}
    (hn : HasDegree (arcClass A axis (γ 0) circleCycle -
      arcClass (twisted A) axis (γ 0) circleCycle) n)
    (hfix : ∀ a, rot (a, γ 0) = γ 0) : HasDiscDegree A W (γ 1) n := by
  have h0 := hγ 0 ⟨le_rfl, zero_le_one⟩
  have h1 := hγ 1 ⟨zero_le_one, le_rfl⟩
  have hW0 : W 0 = γ 0 := by simpa [hfix] using hW 1 0 ⟨le_rfl, zero_le_one⟩
  unfold HasDiscDegree
  rw [discClass, hW0, cylinderClass_eq_arcClass (isFrame_twisted hA) γ
      (fun a t ht => congrArg (fun v => A (a, v)) (hW a t ht)) hγ rfl rfl
      singularBoundary_circleCycle,
    ← arcClass_trans (isFrame_twisted hA) axis_ne_zero h0 h1 singularBoundary_circleCycle]
  convert hn using 1
  abel

/-- A field radially constant in the turned frame that starts against the axis has the degree of
the turn. -/
theorem HasDiscDegree.of_radial_neg_axis (hA : IsFrame A) {W : C(ℂ, E3)} (γ : C(ℝ, E3))
    (hW : ∀ a : Circle, ∀ t ∈ Icc (0 : ℝ) 1, W ((t : ℂ) * a) = rot (a, γ t))
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0) (h0 : γ 0 = -axis) {e : ℤ} (he : HasTurnDegree A e) :
    HasDiscDegree A W (γ 1) e :=
  .of_radial hA γ hW hγ (by rwa [h0]) fun a => by rw [h0, rot_neg_axis]

/-- **The opposite coordinates have the opposite degree, raised by the degree of the turn.** -/
theorem HasDiscDegree.neg (hA : IsFrame A) {W W' : C(ℂ, E3)} (hW : ∀ z, W z ≠ 0)
    (hW' : ∀ z, W' z = -W z) {ρ : E3} (hρ : ρ ≠ 0) {n e : ℤ} (h : HasDiscDegree A W ρ n)
    (he : HasTurnDegree A e) : HasDiscDegree A W' (-ρ) (-n + e) := by
  have hz := singularBoundary_circleCycle
  have hT := isFrame_twisted hA
  have hx := axis_ne_zero
  have hnx := neg_axis_ne_zero
  have hD : negClass (cylinderClass (discFamily A W) circleCycle) =
      cylinderClass (discFamily A W') circleCycle := by
    rw [negClass_cylinderClass]
    refine congrArg (fun G => cylinderClass G circleCycle) (ContinuousMap.ext fun p => ?_)
    show -A (p.1, W _) = A (p.1, W' _)
    rw [hW', hA.map_neg]
  have h2 := (h.negClass).add he
  unfold HasDiscDegree
  convert h2 using 1
  rw [discClass, discClass, map_sub, map_add, hD, negClass_arcClass hA hx (hW 0) hz,
    negClass_arcClass hT hx hρ hz, hW' 0,
    ← arcClass_trans hA hx hnx (neg_ne_zero.2 (hW 0)) hz,
    ← arcClass_trans hT hx hnx (neg_ne_zero.2 hρ) hz]
  abel

end Canon.FieldDegree
