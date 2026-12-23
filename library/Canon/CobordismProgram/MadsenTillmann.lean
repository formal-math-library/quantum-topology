import Canon.AlgebraicTopology.StableHomotopy.Spectrum
import Canon.Topology.InfiniteGrassmannian
import Mathlib.Analysis.Real.Sqrt

/-!
# The Madsen–Tillmann spectrum of a tangential structure

For a map `θ : X → BO(d)`, into the infinite Grassmannian of `d`-planes of `ℝ^∞`, the
Madsen–Tillmann spectrum `MTθ(d)` is the Thom spectrum of the virtual bundle `-θ^*γ_d` over `X`,
of rank `-d`, in its Grassmannian model: over the part `θ⁻¹(Gr_d(ℝ^n))` of `X` the pullback of
the tautological bundle has the pullback of the orthogonal complement as a complement in the
trivial bundle `ℝ^n`, and the `n`-th space is the Thom space of that complement.

## Main definitions

* `CobordismProgram.MadsenTillmann.stage θ n`: the part `θ⁻¹(Gr_d(ℝ^n))` of `X`.
* `CobordismProgram.MadsenTillmann.Disc θ n`: the unit disc bundle of the complement bundle.
* `CobordismProgram.MadsenTillmann.ThomSpace θ n`: its Thom space.
* `CobordismProgram.madsenTillmann θ`: the spectrum `MTθ(d)`.
-/

open scoped unitInterval
open Topology

namespace CobordismProgram

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

namespace MadsenTillmann

/-- The part `X_n = θ⁻¹(Gr_d(ℝ^n))` of `X`: the points whose plane lies in the subspace `ℝ^n` of
the sequences that vanish from the index `n` on. -/
def stage (n : ℕ) : Set X :=
  {x | (θ x).1 ≤ LinearMap.range (TopCat.finiteCoordinates n)}

/-- The unit disc bundle of the pullback to `θ⁻¹(Gr_d(ℝ^n))` of the complement bundle: the pairs
`(x, v)` of a point `x` of `θ⁻¹(Gr_d(ℝ^n))` and a vector `v` of `ℝ^n` of length at most one that
is orthogonal to the plane of `x`, with the topology of a subspace of `X × ℝ^n`. -/
def Disc (n : ℕ) : Type :=
  {p : X × EuclideanSpace ℝ (Fin n) //
    p.1 ∈ stage θ n ∧ (∀ w ∈ (θ p.1).1, ∑ i : Fin n, p.2 i * w i = 0) ∧ ‖p.2‖ ≤ 1}

instance (n : ℕ) : TopologicalSpace (Disc θ n) :=
  instTopologicalSpaceSubtype

/-- The relation on the disc bundle with a point added that glues every vector of length one to
the added point. -/
def Rel (n : ℕ) (a b : Disc θ n ⊕ Unit) : Prop :=
  ∃ p : Disc θ n, a = .inl p ∧ b = .inr () ∧ ‖p.1.2‖ = 1

/-- The Thom space of the complement bundle over `θ⁻¹(Gr_d(ℝ^n))`: its unit disc bundle with a
point added, the unit sphere bundle collapsed to that point, which is the base point. -/
def ThomSpace (n : ℕ) : Type :=
  Quot (Rel θ n)

instance (n : ℕ) : TopologicalSpace (ThomSpace θ n) :=
  instTopologicalSpaceQuot

namespace ThomSpace

/-- The class of a point of the disc bundle in the Thom space. -/
def mk {n : ℕ} (p : Disc θ n) : ThomSpace θ n :=
  Quot.mk _ (.inl p)

/-- The base point of the Thom space. -/
def base (n : ℕ) : ThomSpace θ n :=
  Quot.mk _ (.inr ())

/-- A vector of length one represents the base point. -/
theorem mk_eq_base {n : ℕ} {p : Disc θ n} (h : ‖p.1.2‖ = 1) : mk θ p = base θ n :=
  Quot.sound ⟨p, rfl, rfl, h⟩

end ThomSpace

/-- The vector `(√(1 - s²) v, s)` of `ℝ^{n+1}`, for `s = 2t - 1`: the new coordinate is the
last. -/
noncomputable def raiseVector {n : ℕ} (t : I) (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * v i)
    (2 * (t : ℝ) - 1))

/-- The square length of a raised vector is `(1 - s²) |v|² + s²`. -/
theorem norm_raiseVector_sq {n : ℕ} (t : I) (v : EuclideanSpace ℝ (Fin n)) :
    ‖raiseVector t v‖ ^ 2 =
      (1 - (2 * (t : ℝ) - 1) ^ 2) * ‖v‖ ^ 2 + (2 * (t : ℝ) - 1) ^ 2 := by
  have ht : 0 ≤ 1 - (2 * (t : ℝ) - 1) ^ 2 := by nlinarith [t.2.1, t.2.2]
  simp [EuclideanSpace.real_norm_sq_eq, raiseVector, Fin.sum_univ_castSucc, mul_pow,
    Real.sq_sqrt ht, Finset.mul_sum]

/-- A plane of `ℝ^n` is a plane of `ℝ^{n+1}`. -/
theorem stage_mono {m n : ℕ} (h : m ≤ n) : stage θ m ⊆ stage θ n := by
  rintro x hx w hw
  obtain ⟨u, rfl⟩ := hx hw
  refine ⟨WithLp.toLp 2 fun i => if hi : (i : ℕ) < m then u ⟨i, hi⟩ else 0, ?_⟩
  ext i
  simp only [TopCat.finiteCoordinates_apply]
  split_ifs <;> first | rfl | omega

/-- The point one level up in the disc bundle, at the height `s = 2t - 1` of the new coordinate:
`(x, v) ↦ (x, (√(1 - s²) v, s))`. -/
noncomputable def raise {n : ℕ} (t : I) (p : Disc θ n) : Disc θ (n + 1) :=
  ⟨(p.1.1, raiseVector t p.1.2), stage_mono θ n.le_succ p.2.1, fun w hw => by
    have hlast : w n = 0 := by
      obtain ⟨u, rfl⟩ := p.2.1 hw
      rw [TopCat.finiteCoordinates_apply, dif_neg (lt_irrefl n)]
    simp only [raiseVector, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      Fin.val_castSucc, Fin.val_last, hlast, mul_zero, add_zero, mul_assoc, ← Finset.mul_sum,
      p.2.2.1 w hw], by
    have h : ‖p.1.2‖ ^ 2 ≤ 1 := by nlinarith [p.2.2.2, norm_nonneg p.1.2]
    have ht : 0 ≤ 1 - (2 * (t : ℝ) - 1) ^ 2 := by nlinarith [t.2.1, t.2.2]
    nlinarith [norm_raiseVector_sq t p.1.2, norm_nonneg (raiseVector t p.1.2),
      mul_le_mul_of_nonneg_left h ht]⟩

/-- Raising is continuous in the height and the point together. -/
theorem continuous_raise {n : ℕ} : Continuous fun q : I × Disc θ n => raise θ q.1 q.2 := by
  have hp : Continuous fun q : I × Disc θ n => q.2.1 :=
    continuous_subtype_val.comp continuous_snd
  have ht : Continuous fun q : I × Disc θ n => (q.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  refine Continuous.subtype_mk (hp.fst.prodMk
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))) _
  induction i using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last]
    fun_prop
  | cast j =>
    simp only [Fin.snoc_castSucc]
    exact (Real.continuous_sqrt.comp (by fun_prop)).mul
      ((PiLp.continuous_apply 2 _ j).comp hp.snd)

/-- Raising respects the collapse of the unit sphere bundle. -/
theorem norm_raise {n : ℕ} (t : I) {p : Disc θ n}
    (h : ‖p.1.2‖ = 1 ∨ t = 0 ∨ t = 1) : ‖(raise θ t p).1.2‖ = 1 := by
  have key : ‖(raise θ t p).1.2‖ ^ 2 = 1 := by
    show ‖raiseVector t p.1.2‖ ^ 2 = 1
    rw [norm_raiseVector_sq]
    rcases h with h | rfl | rfl
    · rw [h]; ring
    all_goals norm_num
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 key

/-- The structure map of the spectrum on `[0, 1] × Thom(X_n)`. -/
noncomputable def structFun {n : ℕ} (q : I × ThomSpace θ n) : ThomSpace θ (n + 1) :=
  Quot.lift (Sum.elim (fun p => ThomSpace.mk θ (raise θ q.1 p)) fun _ => ThomSpace.base θ (n + 1))
    (by rintro _ _ ⟨p, rfl, rfl, hp⟩; exact ThomSpace.mk_eq_base θ (norm_raise θ q.1 (.inl hp)))
    q.2

/-- The structure map is continuous. -/
theorem continuous_structFun {n : ℕ} :
    Continuous (structFun θ : I × ThomSpace θ n → ThomSpace θ (n + 1)) := by
  refine isQuotientMap_quot_mk.continuous_lift_prod_right ?_
  have h : Continuous (Sum.elim (fun q : I × Disc θ n => ThomSpace.mk θ (raise θ q.1 q.2))
      (fun _ : I × Unit => ThomSpace.base θ (n + 1)) ∘ Homeomorph.prodSumDistrib) :=
    ((continuous_quot_mk.comp (continuous_inl.comp (continuous_raise θ))).sumElim
      continuous_const).comp (Homeomorph.continuous _)
  refine h.congr ?_
  rintro ⟨t, p | u⟩ <;> rfl

/-- The ends of the interval go to the base point. -/
theorem structFun_eq_base {n : ℕ} (t : I) (ht : t = 0 ∨ t = 1) (z : ThomSpace θ n) :
    structFun θ (t, z) = ThomSpace.base θ (n + 1) := by
  induction z using Quot.ind with
  | _ a => exact a.rec (fun p => ThomSpace.mk_eq_base θ (norm_raise θ t (.inr ht))) fun _ => rfl

end MadsenTillmann

open MadsenTillmann in
/-- The **Madsen–Tillmann spectrum** `MTθ(d)` of a map `θ : X → BO(d)`, the Thom spectrum of the
virtual bundle `-θ^*γ_d` of rank `-d` over `X`, in the Grassmannian model. Its `n`-th space is
the Thom space of the bundle over `θ⁻¹(Gr_d(ℝ^n))` whose fibre at `x` is the orthogonal
complement of the plane `θ x` in `ℝ^n`, a bundle of rank `n - d`; the structure map from the
suspension of the `n`-th space to the next one comes from the isomorphism of the complement in
`ℝ^{n+1}` of a plane of `ℝ^n` with its complement in `ℝ^n` plus the new, last, axis.

See more: schommer-pries-invertible-tft p.12
See more: gmtw-homotopy-type-cobordism p.22
Convention: θ is any continuous map, a fibration where a theorem asks it; the Thom space is the unit disc bundle with a separate base point, the sphere bundle collapsed to it, a single point for n < d; on a suspension (t, v) goes to (√(1 - s²) v, s), s = 2t - 1. -/
noncomputable def madsenTillmann : SequentialSpectrum.{0} where
  space n := ThomSpace θ n
  base n := ThomSpace.base θ n
  structMap _ := ⟨structFun θ, continuous_structFun θ⟩
  structMap_zero _ := structFun_eq_base θ 0 (.inl rfl)
  structMap_one _ := structFun_eq_base θ 1 (.inr rfl)
  structMap_base _ _ := rfl

end CobordismProgram
