/-
Links in space of which a part is held.
-/
import Canon.Lemmas.Diagram.Layout.Curves
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Projections with heights of which a part is held

A tangle is a part of a system of closed curves: the rest of each curve joins the end points of an
arc outside the box and is of no interest.  Let `K` be the set of the parameters of this rest, and
`O` the outside of the box in the plane.  A projection with heights is spatial off `K` when the
part off `K` is embedded and lies at positive heights wherever it is over the outside.  Two such
data are joined when smooth families of them that rest near `K` lead from one to the other.

## Main definitions

* `Diagram.IsSpatialOff`: the curves are embedded off the held part.
* `Diagram.JoinedOff`: two such systems are joined by smooth families.
-/

open scoped ContDiff Topology

noncomputable section

namespace Diagram

variable {k : ℕ}

/-- The projection `p` with the height `z` lifts to closed curves that are immersed and injective
off the set `K` of parameters; their points over `O` have positive heights. -/
structure IsSpatialOff (K : Set (CirclePoint k)) (O : Set (EuclideanSpace ℝ (Fin 2)))
    (p : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) (z : Fin k → ℝ → ℝ) : Prop where
  /-- The projection is smooth. -/
  contDiff_proj : ∀ i, ContDiff ℝ ∞ (p i)
  /-- The height is smooth. -/
  contDiff_height : ∀ i, ContDiff ℝ ∞ (z i)
  /-- The projection is periodic. -/
  periodic_proj : ∀ i, Function.Periodic (p i) (2 * Real.pi)
  /-- The height is periodic. -/
  periodic_height : ∀ i, Function.Periodic (z i) (2 * Real.pi)
  /-- Where the projection stops the height moves. -/
  immersed : ∀ x ∉ K, deriv (p x.1) x.2 = 0 → deriv (z x.1) x.2 ≠ 0
  /-- Points with one projection and one height are equal. -/
  injective : ∀ x ∉ K, ∀ y ∉ K, p x.1 x.2 = p y.1 y.2 → z x.1 x.2 = z y.1 y.2 → SamePoint x y
  /-- Over the outside the curves are high. -/
  above : ∀ x ∉ K, p x.1 x.2 ∈ O → 0 < z x.1 x.2

/-- The two data are joined by smooth families of spatial data which rest near the held part. -/
inductive JoinedOff (K : Set (CirclePoint k)) (O : Set (EuclideanSpace ℝ (Fin 2))) :
    (Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) → (Fin k → ℝ → ℝ) →
      (Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) → (Fin k → ℝ → ℝ) → Prop
  | refl {p z} (h : IsSpatialOff K O p z) : JoinedOff K O p z p z
  | symm {p z p' z'} (h : JoinedOff K O p z p' z') : JoinedOff K O p' z' p z
  | trans {p z p' z' p'' z''} (h : JoinedOff K O p z p' z') (h' : JoinedOff K O p' z' p'' z'') :
      JoinedOff K O p z p'' z''
  | family {P : ℝ → Fin k → ℝ → EuclideanSpace ℝ (Fin 2)} {Z : ℝ → Fin k → ℝ → ℝ}
      (hP : ∀ i, ContDiff ℝ ∞ fun x : ℝ × ℝ => P x.1 i x.2)
      (hZ : ∀ i, ContDiff ℝ ∞ fun x : ℝ × ℝ => Z x.1 i x.2)
      (h : ∀ s, IsSpatialOff K O (P s) (Z s))
      (hK : ∀ x ∈ K, ∀ᶠ t in 𝓝 x.2, ∀ s, P s x.1 t = P 0 x.1 t ∧ Z s x.1 t = Z 0 x.1 t) :
      JoinedOff K O (P 0) (Z 0) (P 1) (Z 1)

variable {K : Set (CirclePoint k)} {O : Set (EuclideanSpace ℝ (Fin 2))}
  {p p' : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)} {z z' : Fin k → ℝ → ℝ}

/-- Joined data are spatial. -/
theorem JoinedOff.isSpatialOff (h : JoinedOff K O p z p' z') :
    IsSpatialOff K O p z ∧ IsSpatialOff K O p' z' := by
  induction h with
  | refl h => exact ⟨h, h⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ⟨ih.1, ih'.2⟩
  | family _ _ h _ => exact ⟨h 0, h 1⟩

/-- Joined data agree near the held part. -/
theorem JoinedOff.eventually_eq (h : JoinedOff K O p z p' z') {x : CirclePoint k} (hx : x ∈ K) :
    ∀ᶠ t in 𝓝 x.2, p' x.1 t = p x.1 t ∧ z' x.1 t = z x.1 t := by
  induction h with
  | refl h => exact .of_forall fun _ => ⟨rfl, rfl⟩
  | symm _ ih => exact ih.mono fun _ h => ⟨h.1.symm, h.2.symm⟩
  | trans _ _ ih ih' => exact (ih.and ih').mono fun _ h => ⟨h.2.1.trans h.1.1, h.2.2.trans h.1.2⟩
  | family _ _ _ hK => exact (hK x hx).mono fun _ h => h 1

/-- The ends of a smooth family of spatial data that rests near the held part are joined. -/
theorem joinedOff_of_family {P : ℝ → Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}
    {Z : ℝ → Fin k → ℝ → ℝ} (hP : ∀ i, ContDiff ℝ ∞ fun x : ℝ × ℝ => P x.1 i x.2)
    (hZ : ∀ i, ContDiff ℝ ∞ fun x : ℝ × ℝ => Z x.1 i x.2)
    (h : ∀ s, IsSpatialOff K O (P s) (Z s))
    (hK : ∀ x ∈ K, ∀ᶠ t in 𝓝 x.2, ∀ s, P s x.1 t = p x.1 t ∧ Z s x.1 t = z x.1 t)
    (h0 : P 0 = p ∧ Z 0 = z) (h1 : P 1 = p' ∧ Z 1 = z') : JoinedOff K O p z p' z' := by
  obtain ⟨rfl, rfl⟩ := h0
  obtain ⟨rfl, rfl⟩ := h1
  exact .family hP hZ h hK

/-- **Another height in the same order.**  Two heights over one projection that agree near the held
part are joined, if off it they come in the same order at every double point, are positive over
the outside and move the same way where the projection stops. -/
theorem IsSpatialOff.joinedOff_of_order (h : IsSpatialOff K O p z)
    (hs : ∀ i, ContDiff ℝ ∞ (z' i)) (hper : ∀ i, Function.Periodic (z' i) (2 * Real.pi))
    (horder : ∀ x ∉ K, ∀ y ∉ K, p x.1 x.2 = p y.1 y.2 → z x.1 x.2 < z y.1 y.2 →
      z' x.1 x.2 < z' y.1 y.2)
    (hstop : ∀ x ∉ K, deriv (p x.1) x.2 = 0 → 0 < deriv (z x.1) x.2 * deriv (z' x.1) x.2)
    (habove : ∀ x ∉ K, p x.1 x.2 ∈ O → 0 < z' x.1 x.2)
    (hK : ∀ x ∈ K, ∀ᶠ t in 𝓝 x.2, z' x.1 t = z x.1 t) : JoinedOff K O p z p z' := by
  refine joinedOff_of_family (P := fun _ => p)
    (Z := fun s i t => z i t + Real.smoothTransition s * (z' i t - z i t))
    (fun i => (h.contDiff_proj i).comp contDiff_snd)
    (fun i => ((h.contDiff_height i).comp contDiff_snd).add
      ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        (((hs i).comp contDiff_snd).sub ((h.contDiff_height i).comp contDiff_snd))))
    (fun s => ?_) (fun x hx => (hK x hx).mono fun t ht s => ⟨rfl, by simp [ht]⟩)
    ⟨rfl, by simp [Real.smoothTransition.zero]⟩ ⟨rfl, by simp [Real.smoothTransition.one]⟩
  have h0 := Real.smoothTransition.nonneg s
  have h1 := Real.smoothTransition.le_one s
  set a := Real.smoothTransition s
  have key : ∀ x ∉ K, ∀ y ∉ K, p x.1 x.2 = p y.1 y.2 → z x.1 x.2 < z y.1 y.2 →
      z x.1 x.2 + a * (z' x.1 x.2 - z x.1 x.2) < z y.1 y.2 + a * (z' y.1 y.2 - z y.1 y.2) := by
    intro x hx y hy hxy hlt
    have hlt' := horder x hx y hy hxy hlt
    rcases h1.eq_or_lt with h1 | h1
    · rw [h1]
      linarith
    · nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 hlt), mul_nonneg h0 (sub_pos.2 hlt').le]
  refine ⟨h.contDiff_proj, fun i => (h.contDiff_height i).add
    (contDiff_const.mul ((hs i).sub (h.contDiff_height i))), h.periodic_proj,
    fun i t => by simp only [h.periodic_height i t, hper i t], fun x hx hd => ?_,
    fun x hx y hy hxy hz => ?_, fun x hx hO => ?_⟩
  · have hd1 := ((h.contDiff_height x.1).differentiable (by simp) x.2).hasDerivAt
    have hd2 := ((hs x.1).differentiable (by simp) x.2).hasDerivAt
    have hst := hstop x hx hd
    intro e
    rw [show deriv (fun t => z x.1 t + a * (z' x.1 t - z x.1 t)) x.2 =
      deriv (z x.1) x.2 + a * (deriv (z' x.1) x.2 - deriv (z x.1) x.2) from
      (hd1.add ((hd2.sub hd1).const_mul a)).deriv] at e
    have e' := congrArg (· * deriv (z' x.1) x.2) e
    simp only [zero_mul] at e'
    have hne : deriv (z' x.1) x.2 ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hst
      exact lt_irrefl _ hst
    rcases h0.eq_or_lt with h0 | h0
    · rw [← h0] at e'
      linarith
    · nlinarith [mul_pos h0 (mul_self_pos.2 hne), mul_nonneg (sub_nonneg.2 h1) hst.le]
  · rcases lt_trichotomy (z x.1 x.2) (z y.1 y.2) with hlt | heq | hlt
    · exact absurd hz (key x hx y hy hxy hlt).ne
    · exact h.injective x hx y hy hxy heq
    · exact absurd hz (key y hy x hx hxy.symm hlt).ne'
  · have hz := h.above x hx hO
    have hz' := habove x hx hO
    rcases h0.eq_or_lt with h0 | h0
    · rw [← h0]
      linarith
    · nlinarith [mul_pos h0 hz', mul_nonneg (sub_nonneg.2 h1) hz.le]

end Diagram
