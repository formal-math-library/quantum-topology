/-
Continuous paths of piecewise-linear homeomorphisms of a disc times a torus.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.TorusGroup
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Connected.PathConnected

/-!
# Continuous paths of piecewise-linear homeomorphisms

Two piecewise-linear homeomorphisms of `[0, 1]^j × T^q` are joined if there is a path of
piecewise-linear homeomorphisms between them that is continuous in the time and the point together.
The path need not be piecewise linear in the time.

## Main results

* `KirbySiebenmann.IsJoined.one`: a homeomorphism that is joined to its own lift to the double cover
  is joined to the identity.
-/

open Function Set Topology unitInterval

namespace KirbySiebenmann

variable {ι : Type*} [Finite ι] {S : Set ι}

/-- The maps in the group. -/
def torusMaps (S : Set ι) : Set C(ι → ℝ, ι → ℝ) :=
  {F | ∃ f ∈ torusGroup S, ∀ x, f x = F x}

/-- Two homeomorphisms are **joined** if there is a continuous path of piecewise-linear
homeomorphisms between them. -/
def IsJoined (S : Set ι) (f g : (ι → ℝ) ≃ₜ (ι → ℝ)) : Prop :=
  JoinedIn (torusMaps S) ⟨f, f.continuous⟩ ⟨g, g.continuous⟩

variable {f g : (ι → ℝ) ≃ₜ (ι → ℝ)}

theorem isJoined_iff : IsJoined S f g ↔ ∃ F : I → (ι → ℝ) → ι → ℝ, Continuous (uncurry F) ∧
    (∀ t, ∃ e ∈ torusGroup S, ∀ x, e x = F t x) ∧ (∀ x, F 0 x = f x) ∧ ∀ x, F 1 x = g x := by
  refine ⟨fun ⟨γ, hγ⟩ => ⟨fun t => γ t, ContinuousMap.continuous_uncurry_of_continuous
    γ.toContinuousMap, hγ, fun x => congr($(γ.source) x), fun x => congr($(γ.target) x)⟩, ?_⟩
  rintro ⟨F, hF, hS, h0, h1⟩
  exact ⟨⟨⟨fun t => ⟨F t, hF.comp (.prodMk_right t)⟩,
    ContinuousMap.continuous_of_continuous_uncurry _ hF⟩, ContinuousMap.ext h0,
    ContinuousMap.ext h1⟩, hS⟩

theorem IsJoined.of_continuousOn {F : ℝ → (ι → ℝ) → ι → ℝ}
    (hF : ContinuousOn (uncurry F) (I ×ˢ univ))
    (hS : ∀ t ∈ I, ∃ e ∈ torusGroup S, ∀ x, e x = F t x) (h0 : ∀ x, F 0 x = f x)
    (h1 : ∀ x, F 1 x = g x) : IsJoined S f g :=
  isJoined_iff.2 ⟨fun t => F t, hF.comp_continuous (continuous_subtype_val.prodMap continuous_id)
    fun x => ⟨x.1.2, trivial⟩, fun t => hS t t.2, h0, h1⟩

theorem IsJoined.refl (hf : f ∈ torusGroup S) : IsJoined S f f :=
  JoinedIn.refl ⟨f, hf, fun _ => rfl⟩

theorem IsJoined.symm (h : IsJoined S f g) : IsJoined S g f := JoinedIn.symm h

theorem IsJoined.trans {k : (ι → ℝ) ≃ₜ (ι → ℝ)} (h : IsJoined S f g) (h' : IsJoined S g k) :
    IsJoined S f k := JoinedIn.trans h h'

theorem IsJoined.mul {f' g' : (ι → ℝ) ≃ₜ (ι → ℝ)} (h : IsJoined S f g) (h' : IsJoined S f' g') :
    IsJoined S (f * f') (g * g') := by
  obtain ⟨F, hF, hS, h0, h1⟩ := isJoined_iff.1 h
  obtain ⟨F', hF', hS', h0', h1'⟩ := isJoined_iff.1 h'
  refine isJoined_iff.2 ⟨fun t x => F t (F' t x), hF.comp (continuous_fst.prodMk hF'), fun t => ?_,
    fun x => ?_, fun x => ?_⟩
  · obtain ⟨e, he, h⟩ := hS t
    obtain ⟨e', he', h'⟩ := hS' t
    exact ⟨e * e', mul_mem he he', fun x => (h _).trans (congrArg _ (h' x))⟩
  · exact (h0 _).trans (congrArg f (h0' x))
  · exact (h1 _).trans (congrArg g (h1' x))

theorem IsJoined.cover {c : ι → ℝˣ} (hc : IsCovering S c) (h : IsJoined S f g) :
    IsJoined S (toCover c f) (toCover c g) :=
  (JoinedIn.map h ((ContinuousMap.continuous_postcomp ⟨_, (stretch c).symm.continuous⟩).comp
    (ContinuousMap.continuous_precomp ⟨_, (stretch c).continuous⟩))).mono (by
      rintro _ ⟨F, ⟨e, he, h⟩, rfl⟩
      exact ⟨_, toCover_mem hc he, fun x => congrArg (stretch c).symm (h (stretch c x))⟩)

/-- A homeomorphism is joined to the same homeomorphism on a smaller disc. -/
theorem isJoined_toCover (hf : f ∈ torusGroup S) {c : ι → ℝˣ} (hS : ∀ i ∈ S, c i = 1)
    (hc : ∀ i ∉ S, 1 ≤ (c i : ℝ)) : IsJoined S f (toCover c f) := by
  have h (i : ι) : 1 ≤ (c i : ℝ) := by
    by_cases hi : i ∈ S
    · simp [hS i hi]
    · exact hc i hi
  have hpos {t : ℝ} (ht : t ∈ I) (i : ι) : 1 ≤ 1 + t * (c i - 1) :=
    le_add_of_nonneg_right (mul_nonneg ht.1 (sub_nonneg.2 (h i)))
  refine .of_continuousOn (F := fun t x i => (1 + t * (c i - 1 : ℝ))⁻¹ *
    f (fun j => (1 + t * (c j - 1 : ℝ)) * x j) i) ?_ (fun t ht => ?_) (fun x => ?_) fun x => ?_
  · refine continuousOn_pi.2 fun i => .mul (.inv₀ (by fun_prop) fun p hp =>
      (zero_lt_one.trans_le (hpos hp.1 i)).ne') ?_
    exact (Continuous.comp (continuous_apply i) (f.continuous.comp (by fun_prop))).continuousOn
  · refine ⟨KirbySiebenmann.toCover (fun i => .mk0 _ (zero_lt_one.trans_le (hpos ht i)).ne') f,
      toCover_mem ⟨fun i hi => ⟨1, by simp [hS i hi]⟩, fun i _ => hpos ht i⟩ hf, fun x => ?_⟩
    rw [KirbySiebenmann.toCover, ← stretch_inv]
    rfl
  · simp
  · rw [KirbySiebenmann.toCover, ← stretch_inv]
    refine funext fun i => ?_
    simp only [one_mul, add_sub_cancel]
    exact congrArg (· * _) (Units.val_inv_eq_inv_val (c i)).symm

/-- The displacement of a point under the homeomorphisms of the group is that of a point of the unit
cube. -/
theorem exists_sub_eq (S : Set ι) (x : ι → ℝ) :
    ∃ y ∈ Icc (0 : ι → ℝ) 1, ∀ f ∈ torusGroup S, f x - x = f y - y := by
  classical
  by_cases h : ∃ i ∉ S, x i ∉ Ioo (0 : ℝ) 1
  · obtain ⟨i, hi, hx⟩ := h
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, fun f hf => by
      rw [hf.2.2 x i hi hx, hf.2.2 0 i hi (by simp), sub_self, sub_self]⟩
  · push Not at h
    refine ⟨fun i => if i ∈ S then Int.fract (x i) else x i, ⟨fun i => ?_, fun i => ?_⟩,
      fun f hf => ?_⟩
    · by_cases hi : i ∈ S
      · simp [hi, Int.fract_nonneg]
      · simp [hi, (h i hi).1.le]
    · by_cases hi : i ∈ S
      · simp [hi, (Int.fract_lt_one _).le]
      · simp [hi, (h i hi).2.le]
    · have hx : x = (fun i => if i ∈ S then Int.fract (x i) else x i) +
          fun i => ((if i ∈ S then ⌊x i⌋ else 0 : ℤ) : ℝ) := funext fun i => by
        by_cases hi : i ∈ S <;> simp [hi, Int.fract_add_floor]
      conv_lhs => rw [hx, hf.2.1 _ _ fun i hi => if_neg hi]
      abel

/-- The displacement is bounded. -/
theorem isBounded_range_sub {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {F : T → (ι → ℝ) → ι → ℝ} (hF : Continuous (uncurry F))
    (hS : ∀ t, ∃ e ∈ torusGroup S, ∀ x, e x = F t x) :
    Bornology.IsBounded (range fun p : T × (ι → ℝ) => F p.1 p.2 - p.2) := by
  cases nonempty_fintype ι
  have h : IsCompact (univ ×ˢ Icc 0 1 : Set (T × (ι → ℝ))) := isCompact_univ.prod isCompact_Icc
  refine (h.image (hF.sub continuous_snd)).isBounded.subset ?_
  rintro _ ⟨⟨t, x⟩, rfl⟩
  obtain ⟨y, hy, h⟩ := exists_sub_eq S x
  obtain ⟨e, he, he'⟩ := hS t
  exact ⟨(t, y), ⟨trivial, hy⟩, by simp [← he', h e he]⟩

/-- **The telescope.**  A homeomorphism that is joined to its own lift to the double cover is joined
to the identity. -/
theorem IsJoined.one (h : IsJoined S f (toCover twice f)) : IsJoined S f 1 := by
  cases nonempty_fintype ι
  obtain ⟨γ, hγ, hS, h0, h1⟩ := isJoined_iff.1 h
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (isBounded_range_sub hγ hS)
  let φ (y : ι → ℝ) (r : ℝ) : ι → ℝ :=
    (2 : ℝ) ^ r • γ (projIcc 0 1 zero_le_one r) ((2 : ℝ) ^ (-r) • y) - y
  have hφ : Continuous fun p : (ι → ℝ) × ℝ => φ p.1 (Int.fract p.2) := by
    refine ContinuousOn.comp_fract' (Continuous.continuousOn ?_) fun y => ?_
    · have h2 : Continuous fun r : ℝ => (2 : ℝ) ^ r := Real.continuous_const_rpow two_ne_zero
      have h3 : Continuous (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
      exact ((h2.comp continuous_snd).smul (hγ.comp ((h3.comp continuous_snd).prodMk
        ((h2.comp continuous_snd.neg).smul continuous_fst)))).sub continuous_fst
    · have e0 : projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := projIcc_left zero_le_one
      have e1 : projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := projIcc_right zero_le_one
      have h2 := stretch_twice_pow 1 ((2 : ℝ) ^ (-1 : ℝ) • y)
      have h3 (x : ι → ℝ) := stretch_twice_pow_inv 1 x
      simp only [pow_one, smul_smul] at h2 h3
      simp only [φ, e0, e1, h0, h1, toCover_apply, h2, h3, smul_smul]
      norm_num [Real.rpow_neg_one]
  have hb (y : ι → ℝ) {r : ℝ} (hr : r ∈ I) : ‖φ y r‖ ≤ 2 * C := by
    have h2 : (0 : ℝ) < 2 ^ r := Real.rpow_pos_of_pos two_pos _
    have e : φ y r = (2 : ℝ) ^ r • (γ (projIcc 0 1 zero_le_one r) ((2 : ℝ) ^ (-r) • y) -
        (2 : ℝ) ^ (-r) • y) := by
      rw [smul_sub, smul_smul, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_smul]
    rw [e, norm_smul, Real.norm_of_nonneg h2.le]
    refine mul_le_mul ((Real.rpow_le_rpow_of_exponent_le one_le_two hr.2).trans_eq
      (Real.rpow_one 2)) (hC _ ⟨(_, _), rfl⟩) (norm_nonneg _) zero_le_two
  refine IsJoined.symm (.of_continuousOn (F := fun t x =>
    x + t • φ (t⁻¹ • x) (Int.fract (-Real.logb 2 t))) ?_ (fun t ht => ?_) (fun x => ?_) fun x => ?_)
  · refine continuous_snd.continuousOn.add fun p hp => ?_
    rcases hp.1.1.eq_or_lt with h | h
    · have e : p.1 • φ (p.1⁻¹ • p.2) (Int.fract (-Real.logb 2 p.1)) = 0 := by rw [← h, zero_smul]
      have h' : Filter.Tendsto (fun q : ℝ × (ι → ℝ) => q.1 * (2 * C)) (𝓝[I ×ˢ univ] p) (𝓝 0) := by
        have := ((continuous_fst (X := ℝ) (Y := ι → ℝ)).mul_const (2 * C)).continuousWithinAt
          (s := I ×ˢ univ) (x := p)
        rwa [ContinuousWithinAt, ← h, zero_mul] at this
      refine (squeeze_zero_norm' ?_ h').trans (congrArg 𝓝 e.symm).le
      filter_upwards [self_mem_nhdsWithin] with q hq
      rw [norm_smul, Real.norm_of_nonneg hq.1.1]
      exact mul_le_mul_of_nonneg_left (hb _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩) hq.1.1
    · refine ContinuousAt.continuousWithinAt (continuousAt_fst.smul ?_)
      refine (hφ.continuousAt (x := (p.1⁻¹ • p.2, -Real.logb 2 p.1))).comp
        (f := fun q : ℝ × (ι → ℝ) => (q.1⁻¹ • q.2, -Real.logb 2 q.1)) ?_
      exact ((continuousAt_fst.inv₀ h.ne').smul continuousAt_snd).prodMk
        ((Real.continuousAt_log h.ne').comp continuousAt_fst |>.div_const _).neg
  · rcases ht.1.eq_or_lt with rfl | h
    · exact ⟨1, one_mem _, fun x => by simp⟩
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Int.floor_nonneg.2
        (neg_nonneg.2 (Real.logb_nonpos one_lt_two ht.1 ht.2)))
      obtain ⟨e, he, he'⟩ := hS (projIcc 0 1 zero_le_one (Int.fract (-Real.logb 2 t)))
      refine ⟨toCover (twice ^ n) e, toCover_mem (isCovering_twice_pow S n) he, fun x => ?_⟩
      have h2 : (2 : ℝ) ^ (Int.fract (-Real.logb 2 t)) = t⁻¹ * ((2 : ℝ) ^ n)⁻¹ := by
        rw [Int.fract, hn, Real.rpow_sub two_pos, Real.rpow_neg two_pos.le,
          Real.rpow_logb two_pos (by norm_num) h, Int.cast_natCast,
          Real.rpow_natCast, div_eq_mul_inv]
      have h3 : (2 : ℝ) ^ (-Int.fract (-Real.logb 2 t)) * t⁻¹ = 2 ^ n := by
        rw [Real.rpow_neg two_pos.le, h2, mul_inv, inv_inv, inv_inv, mul_right_comm,
          mul_inv_cancel₀ h.ne', one_mul]
      simp only [φ, toCover_apply, stretch_twice_pow, stretch_twice_pow_inv, he', smul_sub,
        smul_smul, h3, mul_inv_cancel₀ h.ne', one_smul, add_sub_cancel]
      rw [h2, ← mul_assoc, mul_inv_cancel₀ h.ne', one_mul]
  · simp
  · simp [φ, projIcc_left, h0]

end KirbySiebenmann
