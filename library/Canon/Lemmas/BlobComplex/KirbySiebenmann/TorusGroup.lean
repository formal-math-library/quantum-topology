/-
Piecewise-linear homeomorphisms of a disc times a torus, as periodic maps.
-/
import Canon.Lemmas.PL.SelectionInverse
import Mathlib.Topology.Algebra.GroupWithZero

/-!
# Piecewise-linear homeomorphisms of a disc times a torus

The piecewise-linear homeomorphisms of `[0, 1]^j × T^q` that fix the boundary are described by their
lifts to the universal cover.  The coordinates form a finite type `ι`, and `S` is the set of those
that belong to the torus.

## Main definitions

* `KirbySiebenmann.torusGroup S`: the group of these homeomorphisms.
* `KirbySiebenmann.toCover c f`: the lift of `f` to a covering torus, on a smaller disc.
* `KirbySiebenmann.IsIsotopic S f g`: the two are joined by a piecewise-linear isotopy.
-/

open Function Set Topology

namespace KirbySiebenmann

variable {ι : Type*}

/-- Multiplication of the coordinates by numbers other than zero. -/
noncomputable def stretch (c : ι → ℝˣ) : (ι → ℝ) ≃ₜ (ι → ℝ) :=
  .piCongrRight fun i => .mulLeft₀ (c i) (c i).ne_zero

@[simp] theorem stretch_apply (c : ι → ℝˣ) (x : ι → ℝ) (i : ι) :
    stretch c x i = c i * x i := rfl

theorem stretch_mul (c d : ι → ℝˣ) : stretch (c * d) = stretch c * stretch d := by
  ext x i
  exact mul_assoc _ _ _

@[simp] theorem stretch_one : stretch (1 : ι → ℝˣ) = 1 := by
  ext x i
  exact one_mul _

theorem stretch_inv (c : ι → ℝˣ) : stretch c⁻¹ = (stretch c)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← stretch_mul, inv_mul_cancel, stretch_one])

theorem isAffineSelectionAt_stretch (c : ι → ℝˣ) (x : ι → ℝ) :
    PL.IsAffineSelectionAt id (stretch c) x :=
  PL.isAffineSelectionAt_of_eventually_eq_affine
    (LinearMap.toAffineMap (LinearMap.pi fun i => (c i : ℝ) • LinearMap.proj i))
    (.of_forall fun _ => rfl)

/-- The lift to a covering: the homeomorphism read in stretched coordinates. -/
noncomputable def toCover (c : ι → ℝˣ) (f : (ι → ℝ) ≃ₜ (ι → ℝ)) : (ι → ℝ) ≃ₜ (ι → ℝ) :=
  (stretch c)⁻¹ * f * stretch c

/-- The factors that stand for a covering of the torus and a smaller disc. -/
def IsCovering (S : Set ι) (c : ι → ℝˣ) : Prop :=
  (∀ i ∈ S, ∃ n : ℤ, (c i : ℝ) = n) ∧ ∀ i ∉ S, 1 ≤ (c i : ℝ)

theorem isCovering_of_natCast {c : ι → ℝˣ} (h : ∀ i, ∃ n : ℕ, (c i : ℝ) = n) (S : Set ι) :
    IsCovering S c := by
  refine ⟨fun i _ => (h i).imp' _ fun n hn => hn.trans (Int.cast_natCast n).symm, fun i _ => ?_⟩
  obtain ⟨n, hn⟩ := h i
  rw [hn, Nat.one_le_cast, Nat.one_le_iff_ne_zero]
  rintro rfl
  exact (c i).ne_zero (hn.trans Nat.cast_zero)

/-- The factor two in every direction. -/
noncomputable def twice : ι → ℝˣ := fun _ => .mk0 2 two_ne_zero

theorem isCovering_twice_pow (S : Set ι) (n : ℕ) : IsCovering S (twice ^ n) :=
  isCovering_of_natCast (fun _ => ⟨2 ^ n, by simp [twice]⟩) S

theorem isCovering_mulSingle [DecidableEq ι] (S : Set ι) (i : ι) (n : ℕ) :
    IsCovering S (Pi.mulSingle i (twice i ^ n)) :=
  isCovering_of_natCast (fun j => by
    by_cases hj : j = i
    · subst hj
      exact ⟨2 ^ n, by simp [twice]⟩
    · exact ⟨1, by simp [hj]⟩) S

theorem toCover_mul_left (c d : ι → ℝˣ) (f : (ι → ℝ) ≃ₜ (ι → ℝ)) :
    toCover (c * d) f = toCover d (toCover c f) := by
  simp only [toCover, stretch_mul, mul_inv_rev, mul_assoc]

theorem toCover_mul (c : ι → ℝˣ) (f g : (ι → ℝ) ≃ₜ (ι → ℝ)) :
    toCover c (f * g) = toCover c f * toCover c g := by
  simp only [toCover, mul_assoc, mul_inv_cancel_left]

@[simp] theorem toCover_one (c : ι → ℝˣ) : toCover c 1 = 1 := by
  simp [toCover]

theorem toCover_apply (c : ι → ℝˣ) (f : (ι → ℝ) ≃ₜ (ι → ℝ)) (x : ι → ℝ) :
    toCover c f x = stretch c⁻¹ (f (stretch c x)) := by
  rw [toCover, ← stretch_inv]
  rfl

theorem stretch_twice_pow (n : ℕ) (x : ι → ℝ) : stretch (twice ^ n) x = (2 : ℝ) ^ n • x :=
  funext fun i => by simp [twice]

theorem stretch_twice_pow_inv (n : ℕ) (x : ι → ℝ) :
    stretch (twice ^ n)⁻¹ x = ((2 : ℝ) ^ n)⁻¹ • x :=
  funext fun i => by simp [twice]

variable [Finite ι] {S : Set ι}

/-- The inverse of a piecewise-linear homeomorphism is piecewise linear. -/
theorem isAffineSelectionAt_symm {f : (ι → ℝ) ≃ₜ (ι → ℝ)}
    (hf : ∀ x, PL.IsAffineSelectionAt id f x) (x : ι → ℝ) :
    PL.IsAffineSelectionAt id f.symm x := by
  cases nonempty_fintype ι
  obtain ⟨u, hu, A, hA⟩ := hf (f.symm x)
  have h : PL.IsAffineSelectionAt (Subtype.val : ↥(univ : Set (ι → ℝ)) → ι → ℝ)
      (fun y => f y.1) ⟨f.symm x, mem_univ _⟩ :=
    ⟨Subtype.val ⁻¹' u, continuous_subtype_val.continuousAt hu, A, fun y hy => hA y hy⟩
  obtain ⟨v, hv, B, hB⟩ := h.inverse (κ := Unit) (C := fun _ => univ) (fun _ => convex_univ)
    (iUnion_const _).symm Filter.univ_mem (f.continuous.comp continuous_subtype_val).continuousOn
    fun y _ z _ h => Subtype.ext (f.injective h)
  refine ⟨{y | ⟨f.symm y, mem_univ _⟩ ∈ v}, ?_, B, fun y hy => ?_⟩
  · exact (f.symm.continuous.subtype_mk fun _ => mem_univ _).continuousAt hv
  · obtain ⟨b, hb, h⟩ := hB _ hy
    exact ⟨b, hb, h.trans (congrArg b (f.apply_symm_apply y))⟩

/-- The group of the **piecewise-linear homeomorphisms of a disc times a torus** that fix the
boundary.  The coordinates in `S` are those of the torus, the others run through the unit interval.
A homeomorphism is given by its lift to the universal cover, which is the identity over the boundary
of the disc, so that it commutes with the translations by the lattice. -/
def torusGroup (S : Set ι) : Subgroup ((ι → ℝ) ≃ₜ (ι → ℝ)) where
  carrier := {f | (∀ x, PL.IsAffineSelectionAt id f x) ∧
    (∀ (v : ι → ℤ) (x : ι → ℝ), (∀ i ∉ S, v i = 0) →
      f (x + fun i => (v i : ℝ)) = f x + fun i => (v i : ℝ)) ∧
    ∀ x : ι → ℝ, ∀ i ∉ S, x i ∉ Ioo (0 : ℝ) 1 → f x = x}
  one_mem' := ⟨fun x => PL.isAffineSelectionAt_of_eventually_eq_affine (AffineMap.id ℝ _)
    (.of_forall fun _ => rfl), fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  mul_mem' {f g} hf hg := ⟨fun x => (hf.1 (g x)).comp (f' := g) (hg.1 x) g.continuous.continuousAt,
    fun v x hv => (congrArg f (hg.2.1 v x hv)).trans (hf.2.1 v _ hv), fun x i hi hx =>
      (congrArg f (hg.2.2 x i hi hx)).trans (hf.2.2 x i hi hx)⟩
  inv_mem' {f} hf := ⟨isAffineSelectionAt_symm hf.1, fun v x hv => f.symm_apply_eq.2 (by
      rw [hf.2.1 v _ hv]; exact congrArg (· + _) (f.apply_symm_apply x).symm), fun x i hi hx =>
    f.symm_apply_eq.2 (hf.2.2 x i hi hx).symm⟩

/-- Two homeomorphisms are joined by a **piecewise-linear isotopy**: a piecewise-linear map of the
time and the point together. -/
def IsIsotopic (S : Set ι) (f g : (ι → ℝ) ≃ₜ (ι → ℝ)) : Prop :=
  ∃ H : ℝ → (ι → ℝ) → ι → ℝ, Continuous (uncurry H) ∧
    (∀ p, PL.IsAffineSelectionAt id (uncurry H) p) ∧
      (∀ t, ∃ e ∈ torusGroup S, ∀ x, e x = H t x) ∧ (∀ x, H 0 x = f x) ∧ ∀ x, H 1 x = g x

theorem toCover_mem {c : ι → ℝˣ} (hc : IsCovering S c) {f : (ι → ℝ) ≃ₜ (ι → ℝ)}
    (hf : f ∈ torusGroup S) : toCover c f ∈ torusGroup S := by
  refine ⟨fun x => ?_, fun v x hv => ?_, fun x i hi hx => ?_⟩
  · have h := (hf.1 (stretch c x)).comp (f' := stretch c) (isAffineSelectionAt_stretch c x)
      (stretch c).continuous.continuousAt
    have h' := (isAffineSelectionAt_stretch c⁻¹ (f (stretch c x))).comp (f' := f * stretch c) h
      (f * stretch c).continuous.continuousAt
    rwa [stretch_inv] at h'
  · choose! n hn using hc.1
    have h : stretch c (x + fun i => (v i : ℝ)) =
        stretch c x + fun i => ((n i * v i : ℤ) : ℝ) := funext fun i => by
      by_cases hi : i ∈ S
      · simp [mul_add, hn i hi]
      · simp [hv i hi]
    have h2 := hf.2.1 (fun i => n i * v i) (stretch c x) fun i hi => by simp [hv i hi]
    show (stretch c)⁻¹ (f (stretch c _)) = (stretch c)⁻¹ (f (stretch c x)) + _
    rw [h, h2, ← stretch_inv]
    refine funext fun i => ?_
    by_cases hi : i ∈ S
    · have := (c i).ne_zero
      simp only [stretch_apply, Pi.add_apply, mul_add, Int.cast_mul, ← hn i hi, Pi.inv_apply,
        Units.val_inv_eq_inv_val]
      field_simp
    · simp [hv i hi]
  · show (stretch c)⁻¹ (f (stretch c x)) = x
    rw [hf.2.2 (stretch c x) i hi fun h => hx ⟨?_, ?_⟩]
    · exact (stretch c).symm_apply_apply x
    · exact (mul_pos_iff_of_pos_left (zero_lt_one.trans_le (hc.2 i hi))).1 h.1
    · refine lt_of_not_ge fun h' => h.2.not_ge ?_
      exact one_le_mul_of_one_le_of_one_le (hc.2 i hi) h'

end KirbySiebenmann
