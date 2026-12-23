/-
Links in space given by a projection to the plane and a height.
-/
import Canon.Diagram.Projection
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.SegmentIsotopy
import Canon.Lemmas.Knot.StandardCurves
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Links given by projection and height

A family of curves in the plane with heights over them is a link in space when the lifted curves
are immersed and injective.  Links that differ only in the height are isotopic when at every
pair of points with one projection the heights come in the same order, and a smooth family of
such data gives an isotopy.

## Main definitions and results

* `Diagram.spacePoint`: the point over a point of the plane at a height.
* `Diagram.IsSpatial`: a projection with a height that lifts to a link.
* `Diagram.SpatiallyJoined`: the two lifted links are isotopic.
* `Diagram.spatiallyJoined_of_family`: a smooth family joins its ends.
* `Diagram.spatiallyJoined_of_heights`: linear interpolation of the heights.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Diagram

variable {k : ℕ}

/-- A point of a family of `k` circles: a component and a parameter. -/
abbrev CirclePoint (k : ℕ) : Type := Fin k × ℝ

/-- Two parameter points are the same point of the circles. -/
def SamePoint (x y : CirclePoint k) : Prop :=
  SameParam x.1 y.1 x.2 y.2

/-- A parameter point is the same point as itself. -/
theorem SamePoint.refl (x : CirclePoint k) : SamePoint x x :=
  ⟨rfl, 0, by simp⟩

/-- Being the same point of the circles is symmetric. -/
theorem SamePoint.symm {x y : CirclePoint k} (h : SamePoint x y) : SamePoint y x := by
  obtain ⟨hc, n, hn⟩ := h
  exact ⟨hc.symm, -n, by push_cast; linarith⟩

/-- Being the same point of the circles is transitive. -/
theorem SamePoint.trans {x y w : CirclePoint k} (h : SamePoint x y) (h' : SamePoint y w) :
    SamePoint x w := by
  obtain ⟨hc, n, hn⟩ := h
  obtain ⟨hc', n', hn'⟩ := h'
  exact ⟨hc.trans hc', n + n', by push_cast; linarith⟩

/-- A periodic function takes one value at one point of the circles. -/
theorem SamePoint.apply_eq {α : Type*} {f : Fin k → ℝ → α}
    (hf : ∀ i, Function.Periodic (f i) (2 * Real.pi)) {x y : CirclePoint k} (h : SamePoint x y) :
    f x.1 x.2 = f y.1 y.2 := by
  obtain ⟨hc, n, hn⟩ := h
  rw [← hc, show x.2 = y.2 + n * (2 * Real.pi) by linarith]
  exact (hf _).int_mul n y.2

/-- The velocity of a periodic curve is periodic. -/
theorem periodic_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {c : ℝ}
    (h : Function.Periodic f c) : Function.Periodic (deriv f) c := fun t => by
  rw [← deriv_comp_add_const, h.funext]

/-- The point over `v` at the height `h`. -/
def spacePoint (v : EuclideanSpace ℝ (Fin 2)) (h : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[v 0, v 1, h]

/-- The first coordinate of a space point is that of its projection. -/
theorem spacePoint_zero (v : EuclideanSpace ℝ (Fin 2)) (h : ℝ) : spacePoint v h 0 = v 0 := by
  simp [spacePoint]

/-- The second coordinate of a space point is that of its projection. -/
theorem spacePoint_one (v : EuclideanSpace ℝ (Fin 2)) (h : ℝ) : spacePoint v h 1 = v 1 := by
  simp [spacePoint]

/-- The third coordinate of a space point is its height. -/
theorem spacePoint_two (v : EuclideanSpace ℝ (Fin 2)) (h : ℝ) : spacePoint v h 2 = h := by
  simp [spacePoint]

/-- A space point determines its projection and its height. -/
theorem spacePoint_inj {v v' : EuclideanSpace ℝ (Fin 2)} {h h' : ℝ} :
    spacePoint v h = spacePoint v' h' ↔ v = v' ∧ h = h' := by
  constructor
  · intro e
    refine ⟨?_, by rw [← spacePoint_two v h, e, spacePoint_two]⟩
    ext i
    fin_cases i
    · simpa [spacePoint_zero] using congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 0) e
    · simpa [spacePoint_one] using congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 1) e
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Linear combinations of space points are formed separately in projection and height. -/
theorem spacePoint_combination (a b : ℝ) (v v' : EuclideanSpace ℝ (Fin 2)) (h h' : ℝ) :
    a • spacePoint v h + b • spacePoint v' h' = spacePoint (a • v + b • v') (a * h + b * h') := by
  ext i
  fin_cases i <;> simp [spacePoint]

/-- A space point is the origin exactly when its projection and height vanish. -/
theorem spacePoint_eq_zero {v : EuclideanSpace ℝ (Fin 2)} {h : ℝ} :
    spacePoint v h = 0 ↔ v = 0 ∧ h = 0 := by
  have e : (0 : EuclideanSpace ℝ (Fin 3)) = spacePoint 0 0 := by
    ext i
    fin_cases i <;> simp [spacePoint]
  rw [e, spacePoint_inj]

/-- Smooth projection and height give a smooth space curve. -/
theorem contDiff_spacePoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EuclideanSpace ℝ (Fin 2)} {g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => spacePoint (f x) (g x) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa [spacePoint] using contDiff_euclidean.1 hf 0
  · simpa [spacePoint] using contDiff_euclidean.1 hf 1
  · simpa [spacePoint] using hg

/-- The velocity of a space curve is the space point of the two velocities. -/
theorem hasDerivAt_spacePoint {f : ℝ → EuclideanSpace ℝ (Fin 2)} {g : ℝ → ℝ}
    {f' : EuclideanSpace ℝ (Fin 2)} {g' t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => spacePoint (f s) (g s)) (spacePoint f' g') t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · simpa [spacePoint] using Knot.hasDerivAt_euclidean_iff.1 hf 0
  · simpa [spacePoint] using Knot.hasDerivAt_euclidean_iff.1 hf 1
  · simpa [spacePoint] using hg

/-- The projection `p` with the height `z` lifts to a link: the lifted curves are smooth, closed,
immersed and injective up to the period. -/
structure IsSpatial (p : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) (z : Fin k → ℝ → ℝ) : Prop where
  /-- The projection is smooth. -/
  contDiff_proj : ∀ i, ContDiff ℝ ∞ (p i)
  /-- The height is smooth. -/
  contDiff_height : ∀ i, ContDiff ℝ ∞ (z i)
  /-- The projection is periodic. -/
  periodic_proj : ∀ i, Function.Periodic (p i) (2 * Real.pi)
  /-- The height is periodic. -/
  periodic_height : ∀ i, Function.Periodic (z i) (2 * Real.pi)
  /-- Where the projection stops the height moves. -/
  immersed : ∀ i t, deriv (p i) t = 0 → deriv (z i) t ≠ 0
  /-- Points with one projection and one height are equal. -/
  injective : ∀ x y : CirclePoint k, p x.1 x.2 = p y.1 y.2 → z x.1 x.2 = z y.1 y.2 → SamePoint x y

variable {p p' : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)} {z z' : Fin k → ℝ → ℝ}

/-- The velocity of a lifted curve lifts the velocities of projection and height. -/
theorem IsSpatial.deriv_lift (h : IsSpatial p z) (i : Fin k) (t : ℝ) :
    deriv (fun s => spacePoint (p i s) (z i s)) t = spacePoint (deriv (p i) t) (deriv (z i) t) :=
  (hasDerivAt_spacePoint ((h.contDiff_proj i).differentiable (by simp) t).hasDerivAt
    ((h.contDiff_height i).differentiable (by simp) t).hasDerivAt).deriv

/-- The link over a spatial projection with height. -/
def IsSpatial.link (h : IsSpatial p z) :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k :=
  Knot.Link.ofContDiff (fun i t => spacePoint (p i t) (z i t))
    (fun i => contDiff_spacePoint (h.contDiff_proj i) (h.contDiff_height i))
    (fun i t => by simp only [h.periodic_proj i t, h.periodic_height i t])
    (fun i t => by
      rw [h.deriv_lift i t, Ne, spacePoint_eq_zero]
      exact fun e => h.immersed i t e.1 e.2)
    (fun i j s t e => by
      obtain ⟨e1, e2⟩ := spacePoint_inj.1 e
      exact h.injective (i, s) (j, t) e1 e2)

/-- The link over spatial data consists of the lifted curves. -/
theorem IsSpatial.link_apply (h : IsSpatial p z) (i : Fin k) (t : ℝ) :
    h.link i t = spacePoint (p i t) (z i t) :=
  rfl

/-- The lifts of the two data are isotopic links. -/
def SpatiallyJoined (p : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) (z : Fin k → ℝ → ℝ)
    (p' : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) (z' : Fin k → ℝ → ℝ) : Prop :=
  ∃ (h : IsSpatial p z) (h' : IsSpatial p' z'), h.link.IsotopicB h'.link

/-- Spatial data are joined to themselves. -/
theorem SpatiallyJoined.refl (h : IsSpatial p z) : SpatiallyJoined p z p z :=
  ⟨h, h, Knot.Link.IsotopicB.refl _⟩

/-- Joining spatial data is symmetric. -/
theorem SpatiallyJoined.symm (h : SpatiallyJoined p z p' z') : SpatiallyJoined p' z' p z := by
  obtain ⟨h, h', e⟩ := h
  exact ⟨h', h, e.symm⟩

/-- Joining spatial data is transitive. -/
theorem SpatiallyJoined.trans {p'' : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}
    {z'' : Fin k → ℝ → ℝ} (h : SpatiallyJoined p z p' z') (h' : SpatiallyJoined p' z' p'' z'') :
    SpatiallyJoined p z p'' z'' := by
  obtain ⟨a, b, e⟩ := h
  obtain ⟨b', c, e'⟩ := h'
  exact ⟨a, c, e.trans e'⟩

/-- The ends of a smooth family of spatial data have isotopic lifts. -/
theorem spatiallyJoined_of_family {P : ℝ → Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}
    {Z : ℝ → Fin k → ℝ → ℝ} (hP : ∀ i, ContDiff ℝ ∞ fun x : ℝ × ℝ => P x.1 i x.2)
    (hZ : ∀ i, ContDiff ℝ ∞ fun x : ℝ × ℝ => Z x.1 i x.2) (h : ∀ s, IsSpatial (P s) (Z s))
    (h0 : P 0 = p ∧ Z 0 = z) (h1 : P 1 = p' ∧ Z 1 = z') : SpatiallyJoined p z p' z' := by
  obtain ⟨rfl, rfl⟩ := h0
  obtain ⟨rfl, rfl⟩ := h1
  exact ⟨h 0, h 1, fun s => (h s).link,
    fun i => (contDiff_spacePoint (hP i) (hZ i)).contMDiff.comp
      (contMDiff_fst.prodMk_space contMDiff_snd), rfl, rfl⟩

/-- Two heights over one projection: where the projection has a double point the heights come in
the same order, and where it stops both heights move the same way.  Then the lifts are
isotopic. -/
theorem spatiallyJoined_of_heights (h : IsSpatial p z) (h' : IsSpatial p z')
    (horder : ∀ x y : CirclePoint k, p x.1 x.2 = p y.1 y.2 → z x.1 x.2 < z y.1 y.2 →
      z' x.1 x.2 < z' y.1 y.2)
    (hstop : ∀ i t, deriv (p i) t = 0 → 0 < deriv (z i) t * deriv (z' i) t) :
    SpatiallyJoined p z p z' := by
  refine ⟨h, h', Knot.Link.isotopic_of_segment _ _ (fun a ha i t e => ?_)
    fun a ha i j s t e => ?_⟩
  · rw [show deriv (h.link i) t = spacePoint (deriv (p i) t) (deriv (z i) t) from h.deriv_lift i t,
      show deriv (h'.link i) t = spacePoint (deriv (p i) t) (deriv (z' i) t) from h'.deriv_lift i t,
      spacePoint_combination, ← add_smul, sub_add_cancel, one_smul, spacePoint_eq_zero] at e
    obtain ⟨e1, e2⟩ := e
    have hs := hstop i t e1
    have hne : deriv (z' i) t ≠ 0 := fun h0 => by rw [h0, mul_zero] at hs; exact lt_irrefl _ hs
    have e3 := congrArg (· * deriv (z' i) t) e2
    simp only [zero_mul, add_mul, mul_assoc] at e3
    rcases ha.1.eq_or_lt with rfl | h0
    · nlinarith [e3, hs]
    · nlinarith [e3, mul_pos h0 (mul_self_pos.2 hne), mul_nonneg (sub_nonneg.2 ha.2) hs.le]
  · simp only [IsSpatial.link_apply, spacePoint_combination, ← add_smul, sub_add_cancel,
      one_smul, spacePoint_inj] at e
    obtain ⟨e1, e2⟩ := e
    by_contra hne
    rcases lt_trichotomy (z i s) (z j t) with hz | hz | hz
    · have hz' := horder (i, s) (j, t) e1 hz
      rcases ha.1.eq_or_lt with rfl | h0
      · simp at e2; linarith
      · nlinarith [mul_lt_mul_of_pos_left hz' h0, mul_le_mul_of_nonneg_left hz.le (sub_nonneg.2 ha.2)]
    · exact hne (h.injective (i, s) (j, t) e1 hz)
    · have hz' := horder (j, t) (i, s) e1.symm hz
      rcases ha.1.eq_or_lt with rfl | h0
      · simp at e2; linarith
      · nlinarith [mul_lt_mul_of_pos_left hz' h0, mul_le_mul_of_nonneg_left hz.le (sub_nonneg.2 ha.2)]

end Diagram
