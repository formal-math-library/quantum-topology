import Canon.Geometry.Manifold.Bordism.Cobordism
import Canon.AlgebraicTopology.HQFT.XManifold
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

open Set Topology Module Manifold Filter Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Bordism.HQFTBridge

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N] {m : ℕ}

/-- The orientation of the model space `E` of sign `s` against the basis `e`: `[e]` for `s = 1`,
`-[e]` for `s = -1`. Used by both maps of the bridge.
Catalogue: none; auxiliary to qt-def-cobordism. -/
def orientationOfSign (e : Basis (Fin m) ℝ E) (s : ℤˣ) : Orientation ℝ E (Fin m) :=
  if s = 1 then e.orientation else -e.orientation

open Classical in
/-- The sign of an orientation of the model space `E` against the basis `e`: `1` if it is `[e]`,
`-1` otherwise (then it is `-[e]`). Used by the map from frames to chart signs.
Catalogue: none; auxiliary to qt-def-cobordism. -/
def signOfOrientation (e : Basis (Fin m) ℝ E) (o : Orientation ℝ E (Fin m)) : ℤˣ :=
  if o = e.orientation then 1 else -1

/-- The value of a sign in `ℝ` is `1` or `-1`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem units_cast_eq_one_or (s : ℤˣ) : ((s : ℤ) : ℝ) = 1 ∨ ((s : ℤ) : ℝ) = -1 := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact Or.inl (by simp)
  · exact Or.inr (by simp)

/-- Sign arithmetic behind the coherence of `toManifoldOrientation`: from
`A p, B q` of one sign, `D' q p > 0` and `D D' = 1`, the product `A B D` is positive.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem sign_aux {A B p q D D' : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (hiff : 0 < A * p ↔ 0 < B * q) (hW : 0 < D' * q * p) (hDD : D * D' = 1) :
    0 < A * B * D := by
  have h1 : 0 < (A * p) * (B * q) := by
    rcases lt_or_gt_of_ne (mul_ne_zero hA hp) with h | h
    · have h' : B * q < 0 :=
        lt_of_le_of_ne (not_lt.1 fun h' => absurd (hiff.2 h') (not_lt.2 h.le)) (mul_ne_zero hB hq)
      exact mul_pos_of_neg_of_neg h h'
    · exact mul_pos h (hiff.1 h)
  have key : A * B * D * (D' * q * p) ^ 2 = (A * p * (B * q)) * (D' * q * p) * (D * D') := by
    ring
  have h2 : 0 < A * B * D * (D' * q * p) ^ 2 := by
    rw [key, hDD, mul_one]
    exact mul_pos h1 hW
  exact (mul_pos_iff_of_pos_right (pow_pos hW 2)).1 h2

/-- Sign arithmetic behind `isPreservedBy_of_isPreserving`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem sign_aux₂ {S S' D q : ℝ} (hS : S = 1 ∨ S = -1) (h : 0 < S * S' * D) :
    (0 < S * q ↔ 0 < S' * (D * q)) := by
  rcases hS with rfl | rfl
  · rw [one_mul] at h ⊢
    rw [← mul_assoc]
    exact (mul_pos_iff_of_pos_left h).symm
  · have h' : 0 < -(S' * D) := by linarith
    have e1 : S' * (D * q) = (-(S' * D)) * (-1 * q) := by ring
    rw [e1]
    exact (mul_pos_iff_of_pos_left h').symm

/-- Sign arithmetic behind `isPreserving_of_isPreservedBy`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem sign_aux₃ {S S' D : ℝ} (hS : S = 1 ∨ S = -1) (hS' : S' ≠ 0) (hD : D ≠ 0)
    (h : 0 < S * 1 ↔ 0 < S' * (D * 1)) : 0 < S * S' * D := by
  rcases hS with rfl | rfl
  · have h2 := h.1 (by norm_num)
    simpa [mul_assoc] using h2
  · have h2 : ¬ 0 < S' * (D * 1) := fun h' => absurd (h.2 h') (by norm_num)
    rw [mul_one] at h2
    have h3 : S' * D < 0 := lt_of_le_of_ne (not_lt.1 h2) (mul_ne_zero hS' hD)
    have e1 : -1 * S' * D = -(S' * D) := by ring
    rw [e1]
    linarith

/-- A basis `b` of `E` has the orientation of sign `s` against `e` iff `s · det_e b > 0`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem orientation_eq_orientationOfSign_iff (e b : Basis (Fin m) ℝ E) (s : ℤˣ) :
    b.orientation = orientationOfSign e s ↔ 0 < ((s : ℤ) : ℝ) * e.det b := by
  have hne : e.det b ≠ 0 := (e.isUnit_det b).ne_zero
  have h1 : (-1 : ℤˣ) ≠ 1 := by decide
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp only [orientationOfSign, if_pos, Units.val_one, Int.cast_one, one_mul]
    exact eq_comm.trans (e.orientation_eq_iff_det_pos b)
  · simp only [orientationOfSign, h1, if_false, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one, neg_one_mul, Left.neg_pos_iff]
    rw [← e.orientation_ne_iff_eq_neg, Ne, eq_comm, e.orientation_eq_iff_det_pos b]
    exact ⟨fun h => lt_of_le_of_ne (not_lt.1 h) hne, fun h => not_lt.2 h.le⟩

/-- Every orientation of `E` is the one of its own sign against `e` (share (a): it gives the round
trip through frames).
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem orientationOfSign_signOfOrientation (e : Basis (Fin m) ℝ E)
    (o : Orientation ℝ E (Fin m)) : orientationOfSign e (signOfOrientation e o) = o := by
  have h1 : (-1 : ℤˣ) ≠ 1 := by decide
  by_cases h : o = e.orientation
  · rw [signOfOrientation, if_pos h, orientationOfSign, if_pos rfl, h]
  · rw [signOfOrientation, if_neg h, orientationOfSign, if_neg h1]
    exact ((e.orientation_ne_iff_eq_neg o).1 h).symm

/-- The sign of the orientation of sign `s` is `s` (it gives the round trip through
chart signs).
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem signOfOrientation_orientationOfSign (e : Basis (Fin m) ℝ E) (s : ℤˣ) :
    signOfOrientation e (orientationOfSign e s) = s := by
  have h1 : (-1 : ℤˣ) ≠ 1 := by decide
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [orientationOfSign, if_pos rfl, signOfOrientation, if_pos rfl]
  · rw [orientationOfSign, if_neg h1, signOfOrientation,
      if_neg (Module.Ray.ne_neg_self e.orientation).symm]

/-- The orientation of sign `-s` is minus the one of sign `s`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem orientationOfSign_neg (e : Basis (Fin m) ℝ E) (s : ℤˣ) :
    orientationOfSign e (-s) = -orientationOfSign e s := by
  have h1 : (-1 : ℤˣ) ≠ 1 := by decide
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [orientationOfSign, if_neg h1, orientationOfSign, if_pos rfl]
  · rw [neg_neg, orientationOfSign, if_pos rfl, orientationOfSign, if_neg h1]
    exact (neg_neg e.orientation).symm

/-- The sign of `-o` is minus the sign of `o`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem signOfOrientation_neg (e : Basis (Fin m) ℝ E) (o : Orientation ℝ E (Fin m)) :
    signOfOrientation e (-o) = -signOfOrientation e o := by
  conv_lhs => rw [← orientationOfSign_signOfOrientation e o, ← orientationOfSign_neg,
    signOfOrientation_orientationOfSign]

/-- The determinant against `e` is continuous on families of `m` vectors of `E` (plumbing of the coherence of `toManifoldOrientation`).
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem continuous_basis_det (e : Basis (Fin m) ℝ E) :
    Continuous fun v : Fin m → E => e.det v := by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis e
  have h : (fun v : Fin m → E => e.det v) =
      fun v => (Matrix.of fun i j => e.coord i (v j)).det := by
    funext v
    rw [e.det_apply]
    rfl
  rw [h]
  exact Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j =>
    (LinearMap.continuous_of_finiteDimensional (e.coord i)).comp (continuous_apply j))

/-- The trivialization of the tangent bundle at `x` reads a tangent vector at `y` through the
chart change from `y` to `x`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem trivializationAt_snd_eq (x y : M) (p : TangentBundle I M) (b : E) (hp : p.proj = y)
    (hb : (p.2 : E) = b) :
    (trivializationAt E (TangentSpace I) x p).2 = tangentCoordChange I y x y b := by
  obtain ⟨p, z⟩ := p
  subst hp
  subst hb
  rfl

/-- From chart signs to frames (first direction): the tangent space at `x` gets the
orientation of the chart sign at `x`, read against the basis `e` of the model space. The frame
near `x₀` is the coordinate frame of the chart at `x₀`.
Width: `e` is a basis of `E` indexed by `Fin m`, so `m` is the dimension of `E` and `E` is
finite-dimensional; the manifold is `C¹`, as both structures ask.
Catalogue: none; auxiliary to qt-def-cobordism. -/
def toTangentOrientation (e : Basis (Fin m) ℝ E) (o : HQFT.ManifoldOrientation I M) :
    TangentOrientation I M m where
  toFun x := orientationOfSign (E := E) e (o.sign x)
  exists_frame x₀ := by
    have : FiniteDimensional ℝ E := Module.Finite.of_basis e
    refine ⟨(chartAt H x₀).source ∩ {y | 0 < (((o.sign x₀ * o.sign y : ℤˣ) : ℤ) : ℝ) *
        LinearMap.det (tangentCoordChange I x₀ y y : E →ₗ[ℝ] E)},
      inter_mem (chart_source_mem_nhds H x₀) (o.eventually_coherent x₀),
      fun i y => TotalSpace.mk' E y ((trivializationAt E (TangentSpace I) x₀).symm y (e i)),
      fun i => ?_, decide (o.sign x₀ = 1), ?_⟩
    · exact ((trivializationAt E (TangentSpace I) x₀).continuousOn_symm.comp
        ((continuous_id.prodMk continuous_const).continuousOn)
        (fun y (hy : y ∈ (chartAt H x₀).source) => ⟨hy, mem_univ _⟩)).mono inter_subset_left
    · rintro y ⟨hy, hdet⟩
      have hdet' : 0 < (((o.sign x₀ * o.sign y : ℤˣ) : ℤ) : ℝ) *
          LinearMap.det (tangentCoordChange I x₀ y y : E →ₗ[ℝ] E) := hdet
      have hdet0 : LinearMap.det (tangentCoordChange I x₀ y y : E →ₗ[ℝ] E) ≠ 0 := by
        intro h
        rw [h, mul_zero] at hdet'
        exact lt_irrefl _ hdet'
      refine ⟨e.map (LinearMap.equivOfDetNeZero _ hdet0), fun i => ⟨rfl, ?_⟩, ?_⟩
      · show tangentCoordChange I x₀ y y (e i) =
          (trivializationAt E (TangentSpace I) x₀).symm y (e i)
        rw [← Trivialization.symmL_apply (R := ℝ) (trivializationAt E (TangentSpace I) x₀)
          (show y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet from hy),
          TangentBundle.symmL_trivializationAt_eq_core hy]
        rfl
      · have hb : ⇑(e.map (LinearMap.equivOfDetNeZero _ hdet0)) =
            (tangentCoordChange I x₀ y y : E →ₗ[ℝ] E) ∘ ⇑e := by
          funext i
          rfl
        show (e.map _).orientation = orientationOfSign (E := E) e (o.sign y) ↔ _
        rw [orientation_eq_orientationOfSign_iff, hb, e.det_comp, e.det_self, mul_one]
        push_cast at hdet'
        rcases Int.units_eq_one_or (o.sign x₀) with h | h
        · rw [h] at hdet'
          simp only [h, decide_true, iff_true]
          simpa only [Units.val_one, Int.cast_one, one_mul] using hdet'
        · have h1 : (-1 : ℤˣ) ≠ 1 := by decide
          rw [h] at hdet'
          simp only [h, h1, decide_false, Bool.false_eq_true, iff_false, not_lt]
          simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul] at hdet'
          linarith

/-- From frames to chart signs: the sign at `x` is
the sign of `toFun x` against the basis `e` of the model space. Coherence: near `x` the frame,
read in the chart at `x`, has a determinant against `e` of constant sign, and the chart change
carries it to the frame read in the chart at each nearby point.
Catalogue: none; auxiliary to qt-def-cobordism. -/
def toManifoldOrientation (e : Basis (Fin m) ℝ E) (t : TangentOrientation I M m) :
    HQFT.ManifoldOrientation I M where
  sign x := signOfOrientation (E := E) e (t.toFun x)
  eventually_coherent x := by
    have : FiniteDimensional ℝ E := Module.Finite.of_basis e
    have key : ∀ y (b : Basis (Fin m) ℝ E), b.orientation = t.toFun y ↔
        0 < ((signOfOrientation (E := E) e (t.toFun y) : ℤ) : ℝ) * e.det b := fun y b => by
      conv_lhs => rw [← orientationOfSign_signOfOrientation (E := E) e (t.toFun y)]
      exact orientation_eq_orientationOfSign_iff e b _
    have hsign : ∀ y, ((signOfOrientation (E := E) e (t.toFun y) : ℤ) : ℝ) ≠ 0 := fun y => by
      exact_mod_cast Units.ne_zero _
    obtain ⟨U, hU, v, hv, s, hs⟩ := t.exists_frame x
    obtain ⟨bx₀, hbx, hbxo⟩ := hs x (mem_of_mem_nhds hU)
    let bx : Basis (Fin m) ℝ E := bx₀
    have hw : ∀ i, ContinuousAt (fun y => (trivializationAt E (TangentSpace I) x (v i y)).2) x :=
      fun i => by
        have h := ((FiberBundle.continuousAt_totalSpace E (v i)).1
          ((hv i).continuousAt hU)).2
        rwa [(hbx i).1] at h
    have hF : ContinuousAt
        (fun y => e.det (fun i => (trivializationAt E (TangentSpace I) x (v i y)).2) * e.det bx)
        x :=
      ((continuous_basis_det e).continuousAt.comp (continuousAt_pi.2 hw)).mul continuousAt_const
    have hx : (fun i => (trivializationAt E (TangentSpace I) x (v i x)).2) = ⇑bx := by
      funext i
      exact (trivializationAt_snd_eq x x (v i x) (bx i) (hbx i).1 (hbx i).2.symm).trans
        (tangentCoordChange_self (mem_extChartAt_source x))
    have hpx : e.det bx ≠ 0 := (e.isUnit_det bx).ne_zero
    have hpos : 0 < e.det (fun i => (trivializationAt E (TangentSpace I) x (v i x)).2) *
        e.det bx := by
      rw [hx]
      exact mul_self_pos.2 hpx
    filter_upwards [hU, chart_source_mem_nhds H x, hF.eventually (lt_mem_nhds hpos)]
      with y hyU hyc hFy
    obtain ⟨by₀, hby, hbyo⟩ := hs y hyU
    let by' : Basis (Fin m) ℝ E := by₀
    have hwy : (fun i => (trivializationAt E (TangentSpace I) x (v i y)).2) =
        (tangentCoordChange I y x y : E →ₗ[ℝ] E) ∘ ⇑by' := by
      funext i
      exact trivializationAt_snd_eq x y (v i y) (by' i) (hby i).1 (hby i).2.symm
    have h2 := e.det_comp (tangentCoordChange I y x y : E →ₗ[ℝ] E) ⇑by'
    have hFy' : 0 < LinearMap.det (tangentCoordChange I y x y : E →ₗ[ℝ] E) * e.det by' *
        e.det bx := by
      rw [← h2, ← hwy]
      exact hFy
    have hyx : y ∈ (extChartAt I x).source := by rwa [extChartAt_source]
    have hyy : y ∈ (extChartAt I y).source := mem_extChartAt_source y
    have hcomp : LinearMap.det (tangentCoordChange I x y y : E →ₗ[ℝ] E) *
        LinearMap.det (tangentCoordChange I y x y : E →ₗ[ℝ] E) = 1 := by
      rw [← LinearMap.det_comp]
      have hid : (tangentCoordChange I x y y : E →ₗ[ℝ] E).comp
          (tangentCoordChange I y x y : E →ₗ[ℝ] E) = LinearMap.id := by
        refine LinearMap.ext fun w => ?_
        simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearMap.id_apply]
        exact (tangentCoordChange_comp ⟨⟨hyy, hyx⟩, hyy⟩).trans (tangentCoordChange_self hyy)
      rw [hid, LinearMap.det_id]
    have hbxo' := (key x bx).symm.trans hbxo
    have hbyo' := (key y by').symm.trans hbyo
    push_cast
    exact sign_aux (hsign x) (hsign y) hpx (e.isUnit_det by').ne_zero (hbxo'.trans hbyo'.symm)
      hFy' hcomp

/-- Two frame orientations with the same orientation at every point are equal (the round trips are equalities; `exists_frame` is a proposition).
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem tangentOrientation_ext {t t' : TangentOrientation I M m}
    (h : ∀ x, t.toFun x = t'.toFun x) : t = t' := by
  obtain ⟨f, hf⟩ := t
  obtain ⟨g, hg⟩ := t'
  have hfg : f = g := funext h
  subst hfg
  rfl

/-- Two chart-sign orientations with the same sign at every point are equal (the round
trips are equalities; `eventually_coherent` is a proposition).
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem manifoldOrientation_ext {o o' : HQFT.ManifoldOrientation I M}
    (h : ∀ x, o.sign x = o'.sign x) : o = o' := by
  obtain ⟨f, hf⟩ := o
  obtain ⟨g, hg⟩ := o'
  have hfg : f = g := funext h
  subst hfg
  rfl

/-- Round trip through frames, an equality: chart signs to frames and back gives the chart signs again.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem toManifoldOrientation_toTangentOrientation (e : Basis (Fin m) ℝ E)
    (o : HQFT.ManifoldOrientation I M) :
    toManifoldOrientation e (toTangentOrientation e o) = o :=
  manifoldOrientation_ext fun x => signOfOrientation_orientationOfSign e (o.sign x)

/-- Round trip through chart signs, an equality: frames to chart signs and back gives the frame orientation again.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem toTangentOrientation_toManifoldOrientation (e : Basis (Fin m) ℝ E)
    (t : TangentOrientation I M m) :
    toTangentOrientation e (toManifoldOrientation e t) = t :=
  tangentOrientation_ext fun x => orientationOfSign_signOfOrientation (E := E) e (t.toFun x)

/-- The map to frames carries `reverse` to `neg`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem toTangentOrientation_reverse (e : Basis (Fin m) ℝ E) (o : HQFT.ManifoldOrientation I M) :
    toTangentOrientation e o.reverse = (toTangentOrientation e o).neg :=
  tangentOrientation_ext fun x => orientationOfSign_neg e (o.sign x)

/-- The map to chart signs carries `neg` to `reverse`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem toManifoldOrientation_neg (e : Basis (Fin m) ℝ E) (t : TangentOrientation I M m) :
    toManifoldOrientation e t.neg = (toManifoldOrientation e t).reverse :=
  manifoldOrientation_ext fun x => signOfOrientation_neg (E := E) e (t.toFun x)

/-- A map that preserves chart-sign orientations preserves the frame orientations that they give. No hypothesis on `f`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem isPreservedBy_of_isPreserving (e : Basis (Fin m) ℝ E) {o : HQFT.ManifoldOrientation I M}
    {o' : HQFT.ManifoldOrientation I N} {f : M → N} (h : o.IsPreserving o' f) :
    (toTangentOrientation e o).IsPreservedBy (toTangentOrientation e o') f := by
  intro x b₀ b₀' hb'
  let b : Basis (Fin m) ℝ E := b₀
  let b' : Basis (Fin m) ℝ E := b₀'
  have hfun : ⇑b' = (show E →L[ℝ] E from mfderiv I I f x).toLinearMap ∘ ⇑b :=
    funext hb'
  have h1 := orientation_eq_orientationOfSign_iff e b (o.sign x)
  have h2 := orientation_eq_orientationOfSign_iff e b' (o'.sign (f x))
  rw [hfun, e.det_comp] at h2
  have hx := h x
  push_cast at hx
  exact h1.trans ((sign_aux₂ (units_cast_eq_one_or _) hx).trans h2.symm)

/-- The converse of `isPreservedBy_of_isPreserving`, where the derivative of `f` has nonzero
determinant at every point. The hypothesis is needed:
`IsPreservedBy` asks nothing at a point where the derivative is singular (no basis is carried
to a basis), while `IsPreserving` fails there in positive dimension.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem isPreserving_of_isPreservedBy (e : Basis (Fin m) ℝ E) {o : HQFT.ManifoldOrientation I M}
    {o' : HQFT.ManifoldOrientation I N} {f : M → N}
    (hdet : ∀ x, LinearMap.det (show E →L[ℝ] E from mfderiv I I f x).toLinearMap ≠ 0)
    (h : (toTangentOrientation e o).IsPreservedBy (toTangentOrientation e o') f) :
    o.IsPreserving o' f := by
  intro x
  have : FiniteDimensional ℝ E := Module.Finite.of_basis e
  have hb : ⇑(e.map (LinearMap.equivOfDetNeZero _ (hdet x))) =
      (show E →L[ℝ] E from mfderiv I I f x).toLinearMap ∘ ⇑e := by
    funext i
    rfl
  have hx : e.orientation = orientationOfSign e (o.sign x) ↔
      (e.map (LinearMap.equivOfDetNeZero _ (hdet x))).orientation =
        orientationOfSign e (o'.sign (f x)) :=
    h x e (e.map (LinearMap.equivOfDetNeZero _ (hdet x))) (fun i => rfl)
  have h1 := orientation_eq_orientationOfSign_iff e e (o.sign x)
  have h2 := orientation_eq_orientationOfSign_iff e
    (e.map (LinearMap.equivOfDetNeZero _ (hdet x))) (o'.sign (f x))
  rw [e.det_self] at h1
  rw [hb, e.det_comp, e.det_self] at h2
  push_cast
  exact sign_aux₃ (units_cast_eq_one_or _) (by exact_mod_cast Units.ne_zero _) (hdet x)
    (h1.symm.trans (hx.trans h2))

/-- Why `isPreserving_of_isPreservedBy` needs its hypothesis: on the real
line, for every chart-sign orientation `o`, the constant map `0` carries the frame orientation
of `o` to itself (vacuously: its derivative carries no basis to a basis), but does not preserve
`o` (its derivative has determinant `0`).
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem isPreservedBy_const_not_isPreserving_line :
    ∀ o : HQFT.ManifoldOrientation (𝓡 1) (EuclideanSpace ℝ (Fin 1)),
      (toTangentOrientation (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis o).IsPreservedBy
          (toTangentOrientation (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis o)
          (fun _ => (0 : EuclideanSpace ℝ (Fin 1))) ∧
        ¬ o.IsPreserving o (fun _ => (0 : EuclideanSpace ℝ (Fin 1))) := by
  intro o
  refine ⟨fun x b b' hb' => ?_, fun h => ?_⟩
  · exfalso
    have h0 := hb' 0
    simp only [mfderiv_const, zero_apply] at h0
    exact b'.ne_zero 0 h0
  · have h0 := h 0
    simp only [mfderiv_const] at h0
    change 0 < (((o.sign 0 * o.sign 0 : ℤˣ) : ℤ) : ℝ) * LinearMap.det
      ((0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) :
        EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) at h0
    rw [ContinuousLinearMap.toLinearMap_zero,
      LinearMap.det_zero' (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis, mul_zero] at h0
    exact lt_irrefl _ h0

/-- On the real line, the chart-sign orientation
of `ℝ¹` with every sign `+1` exists, and the map to frames sends it, at every point, to the
orientation of the standard basis, not to its negative.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem toTangentOrientation_standard_line :
    (∃ o : HQFT.ManifoldOrientation (𝓡 1) (EuclideanSpace ℝ (Fin 1)), ∀ y, o.sign y = 1) ∧
    ∀ o : HQFT.ManifoldOrientation (𝓡 1) (EuclideanSpace ℝ (Fin 1)), (∀ y, o.sign y = 1) →
      ∀ y, (toTangentOrientation (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis o).toFun y =
          (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation ∧
        (toTangentOrientation (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis o).toFun y ≠
          -(EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation := by
  refine ⟨⟨⟨fun _ => 1, fun y => Filter.Eventually.of_forall fun z => ?_⟩, fun _ => rfl⟩,
    fun o ho y => ?_⟩
  · simp only [mul_one, Units.val_one, Int.cast_one, TangentBundle.coordChange_model_space,
      ContinuousLinearMap.toLinearMap_one, map_one, zero_lt_one]
  · have h : (toTangentOrientation (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis o).toFun y =
        (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation := by
      show orientationOfSign _ (o.sign y) = _
      rw [ho y, orientationOfSign, if_pos rfl]
    refine ⟨h, ?_⟩
    rw [h]
    exact Module.Ray.ne_neg_self _

/-- The value on the real line, second way: a frame orientation of `ℝ¹`
that is the orientation of the standard basis at every point exists, and the map to chart signs
sends it to the sign `+1` at every point.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem toManifoldOrientation_standard_line :
    (∃ t : TangentOrientation (𝓡 1) (EuclideanSpace ℝ (Fin 1)) 1,
      ∀ y, t.toFun y = (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation) ∧
    ∀ t : TangentOrientation (𝓡 1) (EuclideanSpace ℝ (Fin 1)) 1,
      (∀ y, t.toFun y = (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation) →
        ∀ y, (toManifoldOrientation (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis t).sign y = 1 := by
  obtain ⟨⟨o, ho⟩, hto⟩ := toTangentOrientation_standard_line
  refine ⟨⟨toTangentOrientation (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis o,
    fun y => (hto o ho y).1⟩, fun t ht y => ?_⟩
  show signOfOrientation (E := EuclideanSpace ℝ (Fin 1)) _ (t.toFun y) = 1
  rw [ht y, signOfOrientation, if_pos rfl]

end Bordism.HQFTBridge
