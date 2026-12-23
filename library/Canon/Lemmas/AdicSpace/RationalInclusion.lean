import Canon.AlgebraicGeometry.Adic.PreAdicSpace
import Canon.Lemmas.AdicSpace.SeparatingValuation
import Canon.Lemmas.HuberRing.RationalBasis
import Canon.Topology.Algebra.HuberRing.PowerBoundedSubring
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# Maps to complete rings over a rational subset

Let `f : A → B` be a continuous map from a Huber pair `(A, A⁺)` to a complete pair `(B, B⁺)` such
that the points of `Spa(A, A⁺)` that come from `B` lie in the rational subset `U(T/s)`. Then `s`
is invertible in `B` and the fractions `t/s`, `t ∈ T`, are power-bounded, as the universal property
of `A⟨T/s⟩` asks.

* `IsIntegral.isPowerBounded`: what is integral over power-bounded elements is power-bounded.
* `IsTopologicallyNilpotent.isUnit_one_sub`: the geometric series in a complete ring.
* `HuberPair.exists_mul_eq_one_of_forall_mem_rationalOpen`: the statement above.
-/

noncomputable section

open Filter Polynomial TopologicalSpace Topology

universe u

/-- In a nonarchimedean ring an element that is integral over a subring of power-bounded elements
is power-bounded. -/
theorem IsIntegral.isPowerBounded {R : Type*} [CommRing R] [TopologicalSpace R]
    [NonarchimedeanRing R] {S : Subring R} (hS : (S : Set R) ⊆ powerBounded R) {y : R}
    (hy : IsIntegral S y) : IsPowerBounded y := by
  classical
  obtain ⟨f, hf, hfy⟩ := hy
  let X : Finset R := (f.map S.subtype).coeffs
  have hX : ∀ x ∈ X, IsPowerBounded x := fun x hx => by
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 hx
    rw [coeff_map]
    exact hS (f.coeff n).2
  let Z : Subring R := Subring.closure X
  have hyZ : IsIntegral Z y := by
    refine ⟨(f.map S.subtype).toSubring Z Subring.subset_closure,
      (monic_toSubring _ _ _).2 (hf.map _), ?_⟩
    rw [← eval_map]
    have h : ((f.map S.subtype).toSubring Z Subring.subset_closure).map (algebraMap Z R) =
        f.map S.subtype := by
      ext n
      rw [coeff_map]
      exact coeff_toSubring _ _ _
    rw [h, eval_map]
    exact hfy
  obtain ⟨G, hG⟩ := hyZ.fg_adjoin_singleton
  intro U hU
  obtain ⟨U', hU'⟩ := NonarchimedeanRing.is_nonarchimedean U hU
  have hW : (⋂ g ∈ G, {w : R | w * g ∈ U'}) ∈ 𝓝 (0 : R) :=
    (biInter_finset_mem G).2 fun g _ => (continuous_mul_const g).continuousAt.preimage_mem_nhds
      (by rw [zero_mul]; exact U'.isOpen.mem_nhds U'.zero_mem)
  obtain ⟨W, hW'⟩ := NonarchimedeanRing.is_nonarchimedean _ hW
  obtain ⟨V, hV, hVX⟩ :=
    TopologicalRing.exists_nhds_mul_closure_subset X hX W (W.isOpen.mem_nhds W.zero_mem)
  have hVZ : ∀ v ∈ V, ∀ z ∈ Z, v * z ∈ W := fun v hv z hz => by
    refine AddSubgroup.closure_induction (p := fun z _ => v * z ∈ W) (fun z hz => hVX v hv z hz)
      ?_ (fun a b _ _ ha hb => ?_) (fun a _ ha => ?_) (Subring.mem_closure_iff.1 hz)
    · rw [mul_zero]
      exact W.zero_mem
    · rw [mul_add]
      exact W.add_mem ha hb
    · rw [mul_neg]
      exact W.neg_mem ha
  refine ⟨V, hV, fun v hv => ?_⟩
  rintro _ ⟨n, rfl⟩
  have hn : y ^ n ∈ Submodule.span Z (G : Set R) := by
    rw [hG]
    exact pow_mem (Algebra.self_mem_adjoin_singleton Z y) n
  have key : ∀ x ∈ Submodule.span Z (G : Set R), ∀ z ∈ Z, v * (z * x) ∈ U' := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem g hg =>
      intro z hz
      rw [← mul_assoc]
      exact Set.mem_iInter₂.1 (hW' (hVZ v hv z hz)) g hg
    | zero => exact fun z _ => by rw [mul_zero, mul_zero]; exact U'.zero_mem
    | add a b _ _ ha hb =>
      exact fun z hz => by rw [mul_add, mul_add]; exact U'.add_mem (ha z hz) (hb z hz)
    | smul c a _ ha =>
      intro z hz
      have h := ha (z * c) (Z.mul_mem hz c.2)
      rwa [mul_assoc] at h
  have h := key _ hn 1 Z.one_mem
  rw [one_mul] at h
  exact hU' h

/-- A power-bounded element stays power-bounded in the completion. -/
theorem IsPowerBounded.coe_completion {R : Type*} [CommRing R] [UniformSpace R]
    [IsUniformAddGroup R] [IsTopologicalRing R] {x : R} (hx : IsPowerBounded x) :
    IsPowerBounded (x : UniformSpace.Completion R) := by
  intro U hU
  obtain ⟨U', hU', hcl, hsub⟩ := exists_mem_nhds_isClosed_subset hU
  obtain ⟨V, hV, h⟩ := hx (((↑) : R → UniformSpace.Completion R) ⁻¹' U')
    ((UniformSpace.Completion.continuous_coe R).continuousAt.preimage_mem_nhds
      (by rwa [UniformSpace.Completion.coe_zero]))
  refine ⟨closure ((↑) '' V), ?_, ?_⟩
  · have h1 := UniformSpace.Completion.isDenseInducing_coe.closure_image_mem_nhds hV
    rwa [UniformSpace.Completion.coe_zero] at h1
  · rintro v hv _ ⟨n, rfl⟩
    refine hsub (closure_minimal (t := {w | w * (x : UniformSpace.Completion R) ^ n ∈ U'}) ?_
      (hcl.preimage (continuous_mul_const _)) hv)
    rintro _ ⟨w, hw, rfl⟩
    have h1 := h w hw _ ⟨n, rfl⟩
    rw [Set.mem_preimage, UniformSpace.Completion.coe_mul] at h1
    have h2 : ((x ^ n : R) : UniformSpace.Completion R) = (x : UniformSpace.Completion R) ^ n :=
      map_pow UniformSpace.Completion.coeRingHom x n
    rwa [h2] at h1

/-- In a complete Hausdorff nonarchimedean ring `1 - x` is a unit for every topologically
nilpotent `x`. -/
theorem IsTopologicallyNilpotent.isUnit_one_sub {R : Type*} [CommRing R] [UniformSpace R]
    [IsUniformAddGroup R] [NonarchimedeanRing R] [CompleteSpace R] [T0Space R] {x : R}
    (hx : IsTopologicallyNilpotent x) : IsUnit (1 - x) := by
  have hs : Summable fun n : ℕ => x ^ n :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (by rwa [Nat.cofinite_eq_atTop])
  exact IsUnit.of_mul_eq_one _ hs.one_sub_mul_tsum_pow

namespace HuberPair

variable {A : Type u} [CommRing A] [TopologicalSpace A]

/-- Let `f : A → B` be a continuous ring homomorphism to a complete Hausdorff nonarchimedean ring
and `S` an open subring of `B` that contains the image of `A⁺` and has power-bounded elements only.
If the points of `Spa(A, A⁺)` that are restrictions of valuations of `B` with values at most `1` on
`S` lie in `U(T/s)`, then `s` is invertible in `B` and the `t/s`, `t ∈ T`, are power-bounded. -/
theorem exists_mul_eq_one_of_forall_mem_rationalOpen (P : HuberPair A) {B : Type u} [CommRing B]
    [UniformSpace B] [IsUniformAddGroup B] [NonarchimedeanRing B] [CompleteSpace B] [T0Space B]
    {f : A →+* B} (hf : Continuous f) {S : Subring B} (hSo : IsOpen (S : Set B))
    (hSb : (S : Set B) ⊆ powerBounded B) (hS : ∀ a ∈ P.plus, f a ∈ S) {T : Finset A} {s : A}
    (h : ∀ (x : Spa P) (Γ₀ : Type u) [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation B Γ₀),
      (∀ c ∈ S, w c ≤ 1) → (∀ a b, x.1.vle a b ↔ w (f a) ≤ w (f b)) →
        x ∈ Spa.rationalOpen P T s) :
    ∃ u, f s * u = 1 ∧ ∀ t ∈ T, IsPowerBounded (f t * u) := by
  have key : ∀ (Γ₀ : Type u) [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation B Γ₀),
      (ValuativeRel.ofValuation (w.comap f)).IsContinuous → (∀ c ∈ S, w c ≤ 1) →
        (∀ t ∈ T, w (f t) ≤ w (f s)) ∧ w (f s) ≠ 0 := by
    intro Γ₀ _ w hw hw1
    have hx := h ⟨ValuativeRel.ofValuation (w.comap f), hw, fun a ha => by
      change w (f a) ≤ w (f 1)
      rw [map_one, map_one]
      exact hw1 _ (hS a ha)⟩ Γ₀ w hw1 fun _ _ => Iff.rfl
    refine ⟨hx.1, fun h0 => hx.2 ?_⟩
    change w (f s) ≤ w (f 0)
    rw [h0]
    exact zero_le
  have hnil : ∀ i : A, IsTopologicallyNilpotent i → IsTopologicallyNilpotent (f i) := by
    intro i hi
    have h1 := (hf.tendsto 0).comp hi
    simp only [map_zero, Function.comp_def, map_pow] at h1
    exact h1
  have hC : ∀ (i : A) (c : B), IsTopologicallyNilpotent i → ∃ n : ℕ, f i ^ n * c ∈ S := by
    intro i c hi
    have h1 : Tendsto (fun n : ℕ => f i ^ n * c) atTop (𝓝 (0 * c)) := (hnil i hi).mul_const c
    rw [zero_mul] at h1
    exact (h1.eventually (hSo.mem_nhds S.zero_mem)).exists
  have hu : IsUnit (f s) := by
    by_contra hu
    obtain ⟨m, hm, hsm⟩ := exists_max_ideal_of_mem_nonunits hu
    let _ : Field (B ⧸ m) := Ideal.Quotient.field m
    let π : B →+* B ⧸ m := Ideal.Quotient.mk m
    have hπs : π (f s) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hsm
    have hπS : ∀ a ∈ P.plus, (π.comp f) a ∈ S.map π := fun a ha => ⟨_, hS a ha, rfl⟩
    by_cases hint : ∀ z : B ⧸ m, IsIntegral (S.map π) z
    · have : Algebra.IsIntegral (S.map π) (B ⧸ m) := ⟨hint⟩
      have hSf : IsField (S.map π) :=
        isField_of_isIntegral_of_isField (S := B ⧸ m) Subtype.val_injective (Field.toIsField _)
      have h0 : ∀ i : A, IsTopologicallyNilpotent i → π (f i) = 0 := by
        intro i hi
        by_contra hgi
        obtain ⟨⟨_, b, hb, rfl⟩, hb1⟩ := hSf.mul_inv_cancel
          (a := ⟨π (f i), hπS i (P.mem_plus_of_isTopologicallyNilpotent hi)⟩)
          fun h1 => hgi (congrArg Subtype.val h1)
        have hb2 : π (f i) * π b = 1 := congrArg Subtype.val hb1
        have hn : IsTopologicallyNilpotent (f i * b) := by
          intro U hU
          obtain ⟨V, hV, hVU⟩ := hSb hb U hU
          refine mem_map.2 (mem_of_superset (mem_map.1 (hnil i hi hV)) fun n hn => ?_)
          change (f i * b) ^ n ∈ U
          rw [mul_pow]
          exact hVU _ hn _ ⟨n, rfl⟩
        refine (hn.isUnit_one_sub.map π).ne_zero ?_
        rw [map_sub, map_one, map_mul]
        exact sub_eq_zero.2 hb2.symm
      let V : ValuationSubring (B ⧸ m) := ⊤
      have hV1 : ∀ z, V.valuation z ≤ 1 := fun z => (V.valuation_le_one_iff z).2 trivial
      refine (key V.ValueGroup (V.valuation.comap π) (fun b => isOpen_iff_mem_nhds.2 fun a ha => ?_)
        fun c _ => hV1 _).2 ?_
      · have hab : V.valuation (π (f a)) < V.valuation (π (f b)) := not_le.1 ha
        have hga : π (f a) = 0 := by
          by_contra h1
          have h2 := mul_le_mul_left (hV1 (π (f a))⁻¹) (V.valuation (π (f a)))
          rw [← map_mul, inv_mul_cancel₀ h1, map_one, one_mul] at h2
          exact absurd (hab.trans_le (hV1 _)) (not_lt.2 h2)
        obtain ⟨A₀, hA₀, I, -, hI⟩ := P.isHuberRing.exists_isRingOfDefinition
        have := P.isHuberRing
        have hU : ((↑) '' ((I ^ 1 : Ideal A₀) : Set A₀) : Set A) ∈ 𝓝 (0 : A) :=
          (hA₀.isOpenMap_subtype_val _ ((isAdic_iff.1 hI).1 1)).mem_nhds
            ⟨0, Ideal.zero_mem _, rfl⟩
        have hsub : Tendsto (fun y : A => y - a) (𝓝 a) (𝓝 0) := by
          have := (continuous_sub_right a).tendsto a
          rwa [sub_self] at this
        filter_upwards [hsub hU] with y hy
        obtain ⟨i, hi, hiy⟩ := hy
        rw [pow_one] at hi
        have hgy : π (f y) = π (f a) := by
          rw [← sub_eq_zero, ← map_sub, ← map_sub, ← show (i : A) = y - a from hiy]
          exact h0 _ (hI.isTopologicallyNilpotent_coe hi)
        refine not_le.2 ?_
        change V.valuation (π (f y)) < V.valuation (π (f b))
        rwa [hgy]
      · change V.valuation (π (f s)) = 0
        rw [hπs, map_zero]
    · obtain ⟨z, hz⟩ := not_forall.1 hint
      obtain ⟨Γ₀, _, w, hw, hw1, -⟩ := P.exists_valuation_of_not_isIntegral (π.comp f) (S.map π)
        hπS (fun i c hi => by
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
          obtain ⟨n, hn⟩ := hC i b hi
          exact ⟨n, _, hn, by rw [map_mul, map_pow]; rfl⟩) hz
      refine (key Γ₀ (w.comap π) hw fun c hc => hw1 _ ⟨c, hc, rfl⟩).2 ?_
      change w (π (f s)) = 0
      rw [hπs, map_zero]
  obtain ⟨u, hu⟩ := hu.exists_right_inv
  refine ⟨u, hu, fun t ht => ?_⟩
  by_contra hpb
  obtain ⟨Γ₀, _, w, hw, hw1, hwz⟩ := P.exists_valuation_of_not_isIntegral f S hS hC
    fun hint => hpb (IsIntegral.isPowerBounded hSb hint)
  obtain ⟨hT, hs0⟩ := key Γ₀ w hw hw1
  refine absurd hwz (not_lt.2 (le_of_mul_le_mul_right ?_ (pos_iff_ne_zero.2 hs0)))
  rw [← map_mul, mul_assoc, mul_comm u, hu, mul_one, one_mul]
  exact hT t ht

end HuberPair

namespace Spa

variable {A : Type u} [CommRing A] [TopologicalSpace A]

/-- The fraction `t/s` in `A(T/s)`. -/
abbrev ratio (T : Finset A) (s t : A) : RationalLocalization T s :=
  IsLocalization.mk' (Localization.Away s) t (⟨s, Submonoid.mem_powers s⟩ : Submonoid.powers s)

/-- `A(T/s)` is a nonarchimedean ring over `A`, in which the `t/s`, `t ∈ T`, are power-bounded. -/
theorem rationalLocalization_mem (T : Finset A) (s : A) :
    NonarchimedeanRing (RationalLocalization T s) ∧
      Continuous (algebraMap A (RationalLocalization T s)) ∧
        ∀ t ∈ T, IsPowerBounded (ratio T s t) := by
  refine ⟨{ is_nonarchimedean := fun U hU => ?_ }, ?_, fun t ht =>
    RingTopology.isBounded_sInf fun _ hτ => hτ.2.2 t ht⟩
  · have hU' : U ∈ @nhds (Localization.Away s) (rationalLocalizationTopology T s).toTopologicalSpace
      0 := hU
    obtain ⟨G, hG, hGU⟩ := RingTopology.exists_addSubgroup_subset_sInf (fun _ hτ => hτ.1) hU'
    exact ⟨⟨G, hG⟩, hGU⟩
  · have hle : RingTopology.coinduced (algebraMap A (Localization.Away s)) ≤
        rationalLocalizationTopology T s :=
      le_sInf fun τ hτ => sInf_le (continuous_iff_coinduced_le.1 hτ.2.1)
    exact continuous_le_rng hle (RingTopology.coinduced_continuous _)

/-- `A⁺[T/s] ⊆ A(T/s)`: the subring generated by the image of `A⁺` and the `t/s`, `t ∈ T`. -/
abbrev plusRatios (P : HuberPair A) (T : Finset A) (s : A) : Subring (RationalLocalization T s) :=
  Subring.closure (algebraMap A (RationalLocalization T s) '' (P.plus : Set A) ∪
    ratio T s '' (T : Set A))

/-- In `A(T/s)` some subring `A₀[T/s]` is a bounded neighbourhood of `0`, the power-bounded elements
of `A` are power-bounded, and the subring `A⁺[T/s]` is open. -/
theorem exists_isBounded_subring (P : HuberPair A) {T : Finset A} (s : A)
    (hT : IsOpen (Ideal.span (T : Set A) : Set A)) :
    (∃ R₀ : Subring (RationalLocalization T s), (R₀ : Set (RationalLocalization T s)) ∈ 𝓝 0 ∧
      TopologicalRing.IsBounded (R₀ : Set (RationalLocalization T s))) ∧
      (∀ a : A, IsPowerBounded a → IsPowerBounded (algebraMap A (RationalLocalization T s) a)) ∧
        IsOpen (plusRatios P T s : Set (RationalLocalization T s)) := by
  have := P.isHuberRing
  obtain ⟨A₀, hA₀, I, hIfg, hI⟩ := P.isHuberRing.exists_isRingOfDefinition
  let R := RationalLocalization T s
  let φ : A →+* R := algebraMap A R
  let R₀ : Subring R := Subring.closure (φ '' (A₀ : Set A) ∪ ratio T s '' (T : Set A))
  let J (n : ℕ) : AddSubgroup R := AddSubgroup.closure
    {z : R | ∃ i ∈ I ^ n, ∃ r ∈ R₀, z = φ (i : A) * r}
  have hb : (𝓝 (0 : R)).HasBasis (fun _ : ℕ => True) fun n => (J n : Set R) :=
    rationalLocalizationTopology_hasBasis T s hT A₀ hA₀ I hIfg hI
  have hmul : ∀ (S : Set R) (m n : ℕ), (∀ i ∈ I ^ m, ∀ r ∈ R₀, ∀ y ∈ S,
      φ (i : A) * r * y ∈ J n) → ∀ v ∈ J m, ∀ y ∈ S, v * y ∈ J n := by
    intro S m n h v hv y hy
    induction hv using AddSubgroup.closure_induction with
    | mem v hv =>
      obtain ⟨i, hi, r, hr, rfl⟩ := hv
      exact h i hi r hr y hy
    | zero =>
      rw [zero_mul]
      exact AddSubgroup.zero_mem _
    | add a b _ _ ha hb =>
      rw [add_mul]
      exact AddSubgroup.add_mem _ ha hb
    | neg a _ ha =>
      rw [neg_mul]
      exact AddSubgroup.neg_mem _ ha
  refine ⟨⟨R₀, mem_of_superset (hb.mem_of_mem (i := 0) trivial) ?_, fun U hU => ?_⟩,
    fun a ha U hU => ?_, ?_⟩
  · refine (AddSubgroup.closure_le (K := R₀.toAddSubgroup)).2 ?_
    rintro _ ⟨i, -, r, hr, rfl⟩
    exact R₀.mul_mem (Subring.subset_closure (Or.inl ⟨i, i.2, rfl⟩)) hr
  · obtain ⟨n, -, hn⟩ := hb.mem_iff.1 hU
    exact ⟨_, hb.mem_of_mem (i := n) trivial, fun v hv y hy => hn (hmul R₀ n n
      (fun i hi r hr y hy => AddSubgroup.subset_closure ⟨i, hi, r * y, R₀.mul_mem hr hy,
        mul_assoc _ _ _⟩) v hv y hy)⟩
  · obtain ⟨n, -, hn⟩ := hb.mem_iff.1 hU
    obtain ⟨hIo, hIn⟩ := isAdic_iff.1 hI
    obtain ⟨V, hV, hVa⟩ := ha ((↑) '' ((I ^ n : Ideal A₀) : Set A₀))
      ((hA₀.isOpenMap_subtype_val _ (hIo n)).mem_nhds ⟨0, Ideal.zero_mem _, rfl⟩)
    obtain ⟨m, hm⟩ := hIn (Subtype.val ⁻¹' V)
      (continuous_subtype_val.continuousAt.preimage_mem_nhds (by rwa [ZeroMemClass.coe_zero]))
    refine ⟨_, hb.mem_of_mem (i := m) trivial, fun v hv y hy => hn (hmul _ m n
      (fun i hi r hr y hy => ?_) v hv y hy)⟩
    obtain ⟨k, rfl⟩ := hy
    obtain ⟨j, hj, hjk⟩ := hVa i (hm hi) _ ⟨k, rfl⟩
    refine AddSubgroup.subset_closure ⟨j, hj, r, hr, ?_⟩
    change φ (i : A) * r * φ a ^ k = φ (j : A) * r
    rw [hjk, map_mul, map_pow, mul_right_comm]
  · have hnil : ∀ j ∈ I, (j : A) ∈ P.plus := fun j hj =>
      P.mem_plus_of_isTopologicallyNilpotent (hI.isTopologicallyNilpotent_coe hj)
    refine AddSubgroup.isOpen_of_mem_nhds (plusRatios P T s).toAddSubgroup
      (mem_of_superset (hb.mem_of_mem (i := 1) trivial) ?_)
    refine (AddSubgroup.closure_le (K := (plusRatios P T s).toAddSubgroup)).2 ?_
    rintro _ ⟨i, hi, r, hr, rfl⟩
    rw [pow_one] at hi
    have key : ∀ x : R, (∀ j ∈ I, φ (j : A) * x ∈ plusRatios P T s) →
        ∀ j ∈ I, φ (j : A) * (r * x) ∈ plusRatios P T s := by
      induction hr using Subring.closure_induction with
      | mem r hr =>
        intro x hx j hj
        rcases hr with ⟨a, ha, rfl⟩ | ⟨t, ht, rfl⟩
        · rw [← mul_assoc, ← map_mul]
          exact hx (j * ⟨a, ha⟩) (I.mul_mem_right _ hj)
        · rw [mul_left_comm]
          exact Subring.mul_mem _ (Subring.subset_closure (Or.inr ⟨t, ht, rfl⟩)) (hx j hj)
      | zero => exact fun x _ j _ => by rw [zero_mul, mul_zero]; exact Subring.zero_mem _
      | one => exact fun x hx j hj => by rw [one_mul]; exact hx j hj
      | add a b _ _ ha hb =>
        exact fun x hx j hj => by
          rw [add_mul, mul_add]; exact Subring.add_mem _ (ha x hx j hj) (hb x hx j hj)
      | neg a _ ha =>
        exact fun x hx j hj => by rw [neg_mul, mul_neg]; exact Subring.neg_mem _ (ha x hx j hj)
      | mul a b _ _ ha hb => exact fun x hx => by rw [mul_assoc]; exact ha _ (hb x hx)
    have h1 := key 1 (fun j hj => by
      rw [mul_one]; exact Subring.subset_closure (Or.inl ⟨_, hnil j hj, rfl⟩)) i hi
    rwa [mul_one] at h1

/-- `A⁺[T/s]` has a closure in `A⟨T/s⟩`, which is a subring. -/
abbrev closedPlusRatios (P : HuberPair A) (T : Finset A) (s : A) :
    Subring (RationalCompletion T s) :=
  ((plusRatios P T s).map UniformSpace.Completion.coeRingHom).topologicalClosure

/-- The closure of `A⁺[T/s]` in `A⟨T/s⟩` is open. -/
theorem isOpen_closedPlusRatios (P : HuberPair A) {T : Finset A} (s : A)
    (hT : IsOpen (Ideal.span (T : Set A) : Set A)) :
    IsOpen (closedPlusRatios P T s : Set (RationalCompletion T s)) := by
  have hV := (exists_isBounded_subring P s hT).2.2.mem_nhds (Subring.zero_mem _)
  have h1 := UniformSpace.Completion.isDenseInducing_coe.closure_image_mem_nhds hV
  rw [UniformSpace.Completion.coe_zero] at h1
  exact AddSubgroup.isOpen_of_mem_nhds (closedPlusRatios P T s).toAddSubgroup h1

/-- The power-bounded elements of `A⟨T/s⟩` are a neighbourhood of `0`. -/
theorem powerBounded_rationalCompletion_mem_nhds (P : HuberPair A) {T : Finset A} (s : A)
    (hT : IsOpen (Ideal.span (T : Set A) : Set A)) :
    powerBounded (RationalCompletion T s) ∈ 𝓝 0 := by
  obtain ⟨R₀, hR₀, hbd⟩ := (exists_isBounded_subring P s hT).1
  have h0 := UniformSpace.Completion.isDenseInducing_coe.closure_image_mem_nhds hR₀
  rw [UniformSpace.Completion.coe_zero] at h0
  refine mem_of_superset h0 fun x hx U hU => ?_
  obtain ⟨U', hU', hcl, hsub⟩ := exists_mem_nhds_isClosed_subset hU
  obtain ⟨V, hV, h⟩ := hbd (((↑) : RationalLocalization T s → RationalCompletion T s) ⁻¹' U')
    ((UniformSpace.Completion.continuous_coe _).continuousAt.preimage_mem_nhds
      (by rwa [UniformSpace.Completion.coe_zero]))
  have h1 := UniformSpace.Completion.isDenseInducing_coe.closure_image_mem_nhds hV
  rw [UniformSpace.Completion.coe_zero] at h1
  refine ⟨_, h1, ?_⟩
  rintro v hv _ ⟨n, rfl⟩
  have hxn := Subring.pow_mem (R₀.map UniformSpace.Completion.coeRingHom).topologicalClosure hx n
  refine hsub (closure_minimal (t := {w | w * x ^ n ∈ U'}) ?_
    (hcl.preimage (continuous_mul_const _)) hv)
  rintro _ ⟨w, hw, rfl⟩
  refine closure_minimal (t := {y | (w : RationalCompletion T s) * y ∈ U'}) ?_
    (hcl.preimage (continuous_const_mul _)) hxn
  rintro _ ⟨r, hr, rfl⟩
  have h3 := h w hw r hr
  rwa [Set.mem_preimage, UniformSpace.Completion.coe_mul] at h3

/-- The elements of the closure of `A⁺[T/s]` in `A⟨T/s⟩` are power-bounded. -/
theorem closedPlusRatios_subset_powerBounded (P : HuberPair A) {T : Finset A} (s : A)
    (hT : IsOpen (Ideal.span (T : Set A) : Set A)) :
    (closedPlusRatios P T s : Set (RationalCompletion T s)) ⊆
      powerBounded (RationalCompletion T s) := by
  have := (rationalLocalization_mem T s).1
  have hadj : plusRatios P T s ≤ powerBoundedSubring (RationalLocalization T s) := by
    refine Subring.closure_le.2 ?_
    rintro _ (⟨a, ha, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact (exists_isBounded_subring P s hT).2.1 a (P.isRingOfIntegralElements.2.2 ha)
    · exact (rationalLocalization_mem T s).2.2 t ht
  have hle : (plusRatios P T s).map UniformSpace.Completion.coeRingHom ≤
      powerBoundedSubring (RationalCompletion T s) := by
    rintro _ ⟨y, hy, rfl⟩
    exact IsPowerBounded.coe_completion (hadj hy)
  exact Subring.topologicalClosure_minimal _ hle
    ((powerBoundedSubring (RationalCompletion T s)).toAddSubgroup.isClosed_of_isOpen
      (AddSubgroup.isOpen_of_mem_nhds _ (powerBounded_rationalCompletion_mem_nhds P s hT)))

/-- If `U(T'/s') ⊆ U(T/s)`, then `s` is invertible in `A⟨T'/s'⟩` and the fractions `t/s`, `t ∈ T`,
are power-bounded there. -/
theorem exists_mul_eq_one_of_rationalOpen_subset (P : HuberPair A) {T T' : Finset A} {s s' : A}
    (hT' : IsOpen (Ideal.span (T' : Set A) : Set A))
    (h : rationalOpen P T' s' ⊆ rationalOpen P T s) :
    ∃ u, toRationalCompletion T' s' s * u = 1 ∧
      ∀ t ∈ T, IsPowerBounded (toRationalCompletion T' s' t * u) := by
  have := (rationalLocalization_mem T' s').1
  have hS : ∀ y ∈ plusRatios P T' s', (y : RationalCompletion T' s') ∈ closedPlusRatios P T' s' :=
    fun y hy => Subring.le_topologicalClosure _ ⟨y, hy, rfl⟩
  refine P.exists_mul_eq_one_of_forall_mem_rationalOpen
    ((UniformSpace.Completion.continuous_coe _).comp (rationalLocalization_mem T' s').2.1)
    (isOpen_closedPlusRatios P s' hT') (closedPlusRatios_subset_powerBounded P s' hT')
    (fun a ha => hS _ (Subring.subset_closure (Or.inl ⟨a, ha, rfl⟩)))
    fun x Γ₀ _ w hw1 hx => h ⟨fun t ht => (hx t s').2 ?_, fun h0 => ?_⟩
  · have ht' : toRationalCompletion T' s' t =
        (ratio T' s' t : RationalCompletion T' s') * toRationalCompletion T' s' s' := by
      have h1 : algebraMap A (RationalLocalization T' s') t =
          ratio T' s' t * algebraMap A (RationalLocalization T' s') s' :=
        (IsLocalization.mk'_spec (Localization.Away s') t
          (⟨s', Submonoid.mem_powers s'⟩ : Submonoid.powers s')).symm
      change ((algebraMap A (RationalLocalization T' s') t : RationalLocalization T' s') :
        RationalCompletion T' s') = _
      rw [h1, UniformSpace.Completion.coe_mul]
      rfl
    rw [ht', map_mul]
    exact mul_le_of_le_one_left zero_le
      (hw1 _ (hS _ (Subring.subset_closure (Or.inr ⟨t, ht, rfl⟩))))
  · have h1 := (hx s' 0).1 h0
    have hu' : IsUnit (algebraMap A (RationalLocalization T' s') s') :=
      IsLocalization.Away.algebraMap_isUnit (S := Localization.Away s') s'
    have hu : IsUnit (toRationalCompletion T' s' s') :=
      hu'.map UniformSpace.Completion.coeRingHom
    rw [map_zero, map_zero, le_zero_iff] at h1
    exact (hu.map w).ne_zero h1

end Spa

end
