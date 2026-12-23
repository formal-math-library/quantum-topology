/-
Weak approximation in a number field.
-/
import Canon.Lemmas.ComplementaryLemmas.ClassField.IdeleNorm
import Mathlib.NumberTheory.NumberField.InfiniteAdeleRing

/-!
# Weak approximation in a number field

A number field is dense in the product of its completions at the infinite places and at finitely
many finite places. So every idele is at these places the product of an element of the field and an
`M`-th power.

* `ComplementaryLemmas.WeakApproximation.exists_mem`: weak approximation.
* `ComplementaryLemmas.WeakApproximation.exists_eq_mul_pow_mul`: the form for ideles.
-/

open IsDedekindDomain HeightOneSpectrum NumberField ComplementaryLemmas.AdeleTensor
open ComplementaryLemmas.IdeleNorm Filter
open scoped WithZero Topology

namespace ComplementaryLemmas.WeakApproximation

variable {F : Type*} [Field F] [NumberField F] (T : Finset (HeightOneSpectrum (𝓞 F)))

/-- The absolute values of the finite places in `T` and of the infinite places. -/
noncomputable def absoluteValue : T ⊕ InfinitePlace F → AbsoluteValue F ℝ :=
  Sum.elim (fun v => HeightOneSpectrum.adicAbv F v.1) Subtype.val

/-- An element of a prime has absolute value less than `1` there. -/
theorem adicAbv_lt_one_iff (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) :
    HeightOneSpectrum.adicAbv F v (algebraMap (𝓞 F) F x) < 1 ↔ x ∈ v.asIdeal :=
  v.adicAbv_coe_lt_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal v) x

/-- The absolute values are not trivial. -/
theorem isNontrivial_absoluteValue (i : T ⊕ InfinitePlace F) :
    (absoluteValue T i).IsNontrivial := by
  rcases i with v | w
  · obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.1.ne_bot
    exact ⟨algebraMap (𝓞 F) F x, (FaithfulSMul.algebraMap_eq_zero_iff (𝓞 F) F).not.2 hx0,
      ((adicAbv_lt_one_iff v.1 x).2 hx).ne⟩
  · exact w.isNontrivial

/-- The absolute values are not equivalent. -/
theorem pairwise_not_isEquiv :
    Pairwise fun i j => ¬(absoluteValue T i).IsEquiv (absoluteValue T j) := by
  have h1 (v : T) (w : InfinitePlace F) :
      ¬(absoluteValue T (.inl v)).IsEquiv (absoluteValue T (.inr w)) := fun h => by
    have h2 := (h.lt_one_iff (x := ((Ideal.absNorm v.1.asIdeal : ℕ) : F))).1 (by
      rw [← map_natCast (algebraMap (𝓞 F) F)]
      exact (adicAbv_lt_one_iff v.1 _).2 (Ideal.absNorm_mem _))
    have h3 : (absoluteValue T (.inr w)) ((Ideal.absNorm v.1.asIdeal : ℕ) : F) =
      Ideal.absNorm v.1.asIdeal := InfinitePlace.map_natCast w _
    rw [h3, Nat.cast_lt_one] at h2
    exact v.1.ne_bot (Ideal.absNorm_eq_zero_iff.1 h2)
  rintro (v | v) (w | w) hvw
  · intro h
    refine hvw (congrArg Sum.inl (Subtype.ext (HeightOneSpectrum.ext
      (v.1.isMaximal.eq_of_le w.1.isPrime.ne_top fun x hx => ?_))))
    exact (adicAbv_lt_one_iff w.1 x).1 (h.lt_one_iff.1 ((adicAbv_lt_one_iff v.1 x).2 hx))
  · exact h1 v w
  · exact fun h => h1 w v h.symm
  · exact (InfinitePlace.eq_iff_isEquiv (K := F)).not.1 fun h => hvw (congrArg Sum.inr h)

/-- A number field has elements with prescribed approximate values at the infinite places and
finitely many finite places. -/
theorem exists_mem {a : ∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletion F}
    {U : ∀ v : HeightOneSpectrum (𝓞 F), Set (v.adicCompletion F)} (hU : ∀ v, U v ∈ 𝓝 (a v))
    {b : ∀ w : InfinitePlace F, w.Completion} {W : ∀ w : InfinitePlace F, Set w.Completion}
    (hW : ∀ w, W w ∈ 𝓝 (b w)) : ∃ x : F, (∀ v ∈ T, algebraMap F (v.adicCompletion F) x ∈ U v) ∧
      ∀ w, algebraMap F w.Completion x ∈ W w := by
  let O : ∀ i : T ⊕ InfinitePlace F, Set (WithAbs (absoluteValue T i)) := fun i => match i with
    | .inl v => {x | algebraMap F (v.1.adicCompletion F) (WithAbs.equiv _ x) ∈ interior (U v)}
    | .inr w => {x | algebraMap F w.Completion (WithAbs.equiv _ x) ∈ interior (W w)}
  have hO (i) : IsOpen (O i) ∧ (O i).Nonempty := by
    rcases i with v | w
    · have h1 : Isometry ((FinitePlace.embedding v.1).comp
          (WithAbs.equiv (absoluteValue T (.inl v))).toRingHom) :=
        AddMonoidHomClass.isometry_of_norm _ fun x => FinitePlace.norm_embedding v.1 _
      obtain ⟨x, hx⟩ := (denseRange_algebraMap (K := F) (v := v.1)).exists_mem_open
        isOpen_interior ⟨a v, mem_interior_iff_mem_nhds.2 (hU v)⟩
      exact ⟨isOpen_interior.preimage h1.continuous, (WithAbs.equiv _).symm x, hx⟩
    · obtain ⟨x, hx⟩ := (InfinitePlace.Completion.denseRange_coe w).exists_mem_open
        isOpen_interior ⟨b w, mem_interior_iff_mem_nhds.2 (hW w)⟩
      exact ⟨isOpen_interior.preimage (InfinitePlace.Completion.continuous_coe w), x, hx⟩
  obtain ⟨x, hx⟩ := (AbsoluteValue.denseRange_algebraMap_pi (isNontrivial_absoluteValue T)
    (pairwise_not_isEquiv T)).exists_mem_open (isOpen_set_pi Set.finite_univ fun i _ => (hO i).1)
    (Set.univ_pi_nonempty_iff.2 fun i => (hO i).2)
  exact ⟨x, fun v hv => interior_subset (hx (.inl ⟨v, hv⟩) trivial),
    fun w => interior_subset (hx (.inr w) trivial)⟩

/-- If the elements near `1` of a topological field are `M`-th powers, the elements near `a` differ
from `a` by an `M`-th power. -/
theorem eventually_exists_mul_pow_eq {K : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalDivisionRing K] [T1Space K] {M : ℕ} (h : ∀ᶠ x in 𝓝 (1 : K), ∃ y : K, y ^ M = x)
    {a : K} (ha : a ≠ 0) : ∀ᶠ x in 𝓝 a, ∃ y : K, x * y ^ M = a := by
  have h1 : Tendsto (fun x => a * x⁻¹) (𝓝 a) (𝓝 1) := by
    rw [← mul_inv_cancel₀ ha]
    exact (continuousAt_inv₀ ha).tendsto.const_mul a
  filter_upwards [h1.eventually h, isOpen_ne.mem_nhds ha] with x ⟨y, hy⟩ hx
  exact ⟨y, by rw [hy, mul_left_comm, mul_inv_cancel₀ hx, mul_one]⟩

/-- The idele with given components at the infinite places and the component `1` at the finite
places. -/
noncomputable def infiniteIdele : (InfiniteAdeleRing F)ˣ →* (AdeleRing (𝓞 F) F)ˣ :=
  Units.map (MonoidHom.inl (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))

/-- Every idele is the product of an element of the field, an `M`-th power and an idele that is `1`
at the infinite places and at finitely many given finite places. -/
theorem exists_eq_mul_pow_mul (α : (AdeleRing (𝓞 F) F)ˣ) {M : ℕ} (hM : M ≠ 0) :
    ∃ (x : Fˣ) (γ δ : (AdeleRing (𝓞 F) F)ˣ),
      α = Units.map (algebraMap F (AdeleRing (𝓞 F) F)).toMonoidHom x * γ ^ M * δ ∧
      (∀ w, infinitePart w (δ : AdeleRing (𝓞 F) F) = 1) ∧
      ∀ v ∈ T, finitePart v (δ : AdeleRing (𝓞 F) F) = 1 := by
  obtain ⟨x, hx, hx'⟩ := exists_mem T
    (fun v => eventually_exists_mul_pow_eq (LocalPowers.eventually_exists_pow_eq_finite v hM)
      (α.isUnit.map (finitePart v)).ne_zero)
    (fun w => eventually_exists_mul_pow_eq (LocalPowers.eventually_exists_pow_eq_infinite w hM)
      (α.isUnit.map (infinitePart w)).ne_zero)
  choose! y hy using hx
  choose z hz using hx'
  have hx0 : x ≠ 0 := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    rintro rfl
    exact (α.isUnit.map (infinitePart w)).ne_zero (by rw [← hz w, map_zero, zero_mul])
  have hy0 (v) (hv : v ∈ T) : y v ≠ 0 := fun h => (α.isUnit.map (finitePart v)).ne_zero
    (by rw [← hy v hv, h, zero_pow hM, mul_zero])
  have hz0 (w) : z w ≠ 0 := fun h => (α.isUnit.map (infinitePart w)).ne_zero
    (by rw [← hz w, h, zero_pow hM, mul_zero])
  set X := Units.map (algebraMap F (AdeleRing (𝓞 F) F)).toMonoidHom (Units.mk0 x hx0) with hX
  set γ : (AdeleRing (𝓞 F) F)ˣ :=
    infiniteIdele (MulEquiv.piUnits.symm fun w => Units.mk0 (z w) (hz0 w)) *
      ∏ v ∈ T.attach, localIdele v.1 (Units.mk0 (y v.1) (hy0 v.1 v.2)) with hγ
  refine ⟨Units.mk0 x hx0, γ, α * (X * γ ^ M)⁻¹, by rw [mul_comm, inv_mul_cancel_right],
    fun w => map_mul_inv_eq_one (infinitePart w) ?_,
    fun v hv => map_mul_inv_eq_one (finitePart v) ?_⟩
  · rw [← hz w, Units.val_mul, map_mul, Units.val_pow_eq_pow_val, map_pow, hγ, Units.val_mul,
      map_mul, Units.coe_prod, map_prod,
      Finset.prod_eq_one fun v _ => infinitePart_localIdele v.1 w _, mul_one]
    rfl
  · rw [← hy v hv, Units.val_mul, map_mul, Units.val_pow_eq_pow_val, map_pow, hγ, Units.val_mul,
      map_mul, Units.coe_prod, map_prod,
      Finset.prod_eq_single_of_mem ⟨v, hv⟩ (Finset.mem_attach _ _) fun u _ hu =>
        finitePart_localIdele_of_ne u.1 (fun h => hu (Subtype.ext h.symm)) _,
      finitePart_localIdele_same]
    change _ = _ * (1 * y v) ^ M
    rw [one_mul]
    rfl

end ComplementaryLemmas.WeakApproximation
