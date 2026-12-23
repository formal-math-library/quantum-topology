import Canon.Lemmas.AdicSpace.IntegralElements
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# Division on the locus `πt ≠ 0` of an adic spectrum

Let `(A, A⁺)` be a Huber pair and `π`, `t` elements of `A` such that `A` carries the `(π, t)`-adic
topology. On a rational subset `U(T/s)` where `πt` has no zero, the function `πt` is a unit that
divides some power of `π` and some power of `t`, with quotients in the closure of `A⁺[T/s]`.

* `exists_relation`: the relation in `A[1/s]` behind this, found by a valuation.
* `exists_pow_mul_subset`: `A[T/s]` is a bounded subring of `A⟨T/s⟩`.
* `exists_pow_eq_mul`, `isUnit_toCompletedRing`, `exists_mul_mem`: the division.
-/

noncomputable section

open TopologicalSpace Topology Spa StalkValuation Polynomial

universe u

namespace ComplementaryLemmas.CoverSections

/-- An element of a subring whose inverse is integral over the subring has its inverse there. -/
theorem mem_of_isIntegral_of_mul_eq_one {C : Type*} [CommRing C] {S : Subring C} {u v : C}
    (hu : u ∈ S) (huv : u * v = 1) (hv : IsIntegral S v) : v ∈ S := by
  obtain ⟨f, hf, hfv⟩ := hv
  let _ : Invertible v := invertibleOfLeftInverse v u huv
  have h := eval₂_reverse_mul_pow (algebraMap S C) v f
  rw [hfv] at h
  have hinv : ⅟v = u := rfl
  have hv' : IsUnit v := isUnit_of_invertible v
  have h0 : eval₂ (algebraMap S C) u f.reverse = 0 :=
    (hv'.pow f.natDegree).mul_left_eq_zero.1 (hinv ▸ h)
  rw [← X_mul_divX_add f.reverse, coeff_zero_reverse, hf.leadingCoeff, eval₂_add, eval₂_mul,
    eval₂_X, eval₂_C, map_one] at h0
  have h1 : v = -eval₂ (algebraMap S C) u f.reverse.divX := by
    linear_combination v * h0 - eval₂ (algebraMap S C) u f.reverse.divX * huv
  have h2 : eval₂ (algebraMap S C) u f.reverse.divX =
      algebraMap S C (f.reverse.divX.eval ⟨u, hu⟩) := eval₂_at_apply (algebraMap S C) ⟨u, hu⟩
  rw [h1, h2]
  exact neg_mem (SetLike.coe_mem _)

/-- The subring of the fractions `b + u'b'/uᵏ` with `b` and `b'` in a given subring. -/
def fractions {B : Type*} [CommRing B] {B₀ : Subring B} {u u' : B} (hu : u ∈ B₀) (hu' : u' ∈ B₀)
    (C : Type*) [CommRing C] [Algebra B C] : Subring C where
  carrier := {c | ∃ k : ℕ, ∃ b ∈ B₀, ∃ b' ∈ B₀,
    algebraMap B C u ^ k * c = algebraMap B C (u ^ k * b + u' * b')}
  mul_mem' := by
    rintro x y ⟨k, b, hb, b', hb', h⟩ ⟨l, c, hc, c', hc', h'⟩
    refine ⟨k + l, b * c, mul_mem hb hc, u ^ k * b * c' + u ^ l * c * b' + u' * b' * c', ?_, ?_⟩
    · exact add_mem (add_mem (mul_mem (mul_mem (pow_mem hu _) hb) hc')
        (mul_mem (mul_mem (pow_mem hu _) hc) hb')) (mul_mem (mul_mem hu' hb') hc')
    · rw [pow_add, mul_mul_mul_comm, h, h', ← map_mul]
      congr 1
      ring
  one_mem' := ⟨0, 1, one_mem _, 0, zero_mem _, by simp⟩
  add_mem' := by
    rintro x y ⟨k, b, hb, b', hb', h⟩ ⟨l, c, hc, c', hc', h'⟩
    refine ⟨k + l, b + c, add_mem hb hc, u ^ l * b' + u ^ k * c', ?_, ?_⟩
    · exact add_mem (mul_mem (pow_mem hu _) hb') (mul_mem (pow_mem hu _) hc')
    · have h₁ : algebraMap B C u ^ (k + l) * (x + y) = algebraMap B C u ^ l *
          (algebraMap B C u ^ k * x) + algebraMap B C u ^ k * (algebraMap B C u ^ l * y) := by ring
      rw [h₁, h, h', ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_add]
      congr 1
      ring
  zero_mem' := ⟨0, 0, zero_mem _, 0, zero_mem _, by simp⟩
  neg_mem' := by
    rintro x ⟨k, b, hb, b', hb', h⟩
    refine ⟨k, -b, neg_mem hb, -b', neg_mem hb', ?_⟩
    rw [mul_neg, h, ← map_neg]
    congr 1
    ring

theorem algebraMap_mem_fractions {B : Type*} [CommRing B] {B₀ : Subring B} {u u' : B} (hu : u ∈ B₀)
    (hu' : u' ∈ B₀) {C : Type*} [CommRing C] [Algebra B C] {b : B} (hb : b ∈ B₀) :
    algebraMap B C b ∈ fractions hu hu' C :=
  ⟨0, b, hb, 0, zero_mem _, by simp⟩

variable {A : Type u} [CommRing A] [TopologicalSpace A] (P : HuberPair A)

theorem mem_plus {I : Ideal A} (hA : IsAdic I) {i : A} (hi : i ∈ I) : i ∈ P.plus :=
  have := P.isHuberRing.toIsTopologicalRing
  P.mem_plus_of_isTopologicallyNilpotent (Filter.tendsto_def.2 fun s hs => by
    obtain ⟨n, hn⟩ := (isAdic_iff.1 hA).2 s hs
    exact Filter.mem_atTop_sets.2 ⟨n, fun m hm =>
      hn (Ideal.pow_le_pow_right hm (Ideal.pow_mem_pow hi m))⟩)

section Relation

variable {u u' : A} (hA : IsAdic (Ideal.span {u, u'})) (q : RationalPresentation A)

theorem algebraMap_mem_plusAdjoin {a : A} (ha : a ∈ P.plus) :
    algebraMap A q.AwayRing a ∈ q.plusAdjoin P :=
  Subring.subset_closure (Or.inl ⟨a, ha, rfl⟩)

include hA in
theorem left_mem_plusAdjoin : algebraMap A q.AwayRing u ∈ q.plusAdjoin P :=
  algebraMap_mem_plusAdjoin P q (mem_plus P hA (Ideal.subset_span (Set.mem_insert _ _)))

include hA in
theorem right_mem_plusAdjoin : algebraMap A q.AwayRing u' ∈ q.plusAdjoin P :=
  algebraMap_mem_plusAdjoin P q (mem_plus P hA (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))

/-- High powers of a topologically nilpotent element bring a fraction of `A[1/s][1/u]` into the
subring of the fractions `b + u'b'/uᵏ`. -/
theorem exists_pow_mul_mem_fractions {C : Type*} [CommRing C] [Algebra q.AwayRing C]
    [IsLocalization.Away (algebraMap A q.AwayRing u) C] {i : A} (hi : IsTopologicallyNilpotent i)
    (c : C) : ∃ n : ℕ, algebraMap q.AwayRing C (algebraMap A q.AwayRing i) ^ n * c ∈
      fractions (left_mem_plusAdjoin P hA q) (right_mem_plusAdjoin P hA q) C := by
  have := P.isHuberRing.toIsTopologicalRing
  obtain ⟨k, b, hb⟩ := IsLocalization.Away.surj (algebraMap A q.AwayRing u) c
  have hD : {a : A | algebraMap A q.AwayRing a * b ∈ q.plusAdjoin P} ∈ 𝓝 (0 : A) :=
    ((q.isOpen_plusAdjoin P).preimage
      ((H_topology_mem_holds q).2.1.mul continuous_const)).mem_nhds (by
        change algebraMap A q.AwayRing 0 * b ∈ q.plusAdjoin P
        rw [map_zero, zero_mul]
        exact zero_mem _)
  obtain ⟨M, hM⟩ := (isAdic_iff.1 hA).2 _ hD
  obtain ⟨m, hm⟩ := hi.exists_pow_mem_of_mem_nhds
    (((isAdic_iff.1 hA).1 M).mem_nhds (zero_mem _))
  obtain ⟨M', hM'⟩ : ∃ M', Ideal.span {u, u'} ^ M' ≤ Ideal.span {u ^ k, u'} :=
    Ideal.exists_pow_le_of_le_radical_of_fg (Ideal.span_le.2 <| by
      rintro _ (rfl | rfl)
      · exact ⟨k, Ideal.subset_span (Set.mem_insert _ _)⟩
      · exact Ideal.le_radical (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
      (Submodule.fg_span (Set.toFinite _))
  obtain ⟨m', hm'⟩ := hi.exists_pow_mem_of_mem_nhds
    (((isAdic_iff.1 hA).1 M').mem_nhds (zero_mem _))
  obtain ⟨x, y, hxy⟩ := Ideal.mem_span_pair.1 (hM' hm')
  refine ⟨m' + m, k, _, hM (Ideal.mul_mem_left _ x hm), _, hM (Ideal.mul_mem_left _ y hm), ?_⟩
  rw [mul_left_comm, mul_comm (_ ^ k) c, hb, ← map_pow, ← map_pow, ← map_mul, pow_add, ← hxy]
  congr 1
  simp only [map_mul, map_add, map_pow]
  ring

/-- A valuation of `A[1/s][1/u]` whose restriction to `A` is continuous, and that is at most one on
the fractions `b + u'b'/uᵏ`, vanishes at `u'`. -/
theorem valuation_eq_zero {C : Type*} [CommRing C] [Algebra q.AwayRing C]
    [IsLocalization.Away (algebraMap A q.AwayRing u) C] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] {w : Valuation C Γ₀}
    (hw : (ValuativeRel.ofValuation (w.comap
      ((algebraMap q.AwayRing C).comp (algebraMap A q.AwayRing)))).IsContinuous)
    (hw1 : ∀ c ∈ fractions (left_mem_plusAdjoin P hA q) (right_mem_plusAdjoin P hA q) C, w c ≤ 1) :
    w (algebraMap q.AwayRing C (algebraMap A q.AwayRing u')) = 0 := by
  have := P.isHuberRing.toIsTopologicalRing
  let g : A →+* C := (algebraMap q.AwayRing C).comp (algebraMap A q.AwayRing)
  let v : C := IsLocalization.Away.invSelf (algebraMap A q.AwayRing u)
  have huv (M : ℕ) : (g u * v) ^ M = 1 := by
    rw [show g u * v = 1 from IsLocalization.Away.mul_invSelf (algebraMap A q.AwayRing u), one_pow]
  by_contra h0
  have ho : IsOpen {a : A | ¬ w (g u') ≤ w (g a)} := hw u'
  obtain ⟨M, hM⟩ := (isAdic_iff.1 hA).2 _ (ho.mem_nhds (x := 0) (by
    change ¬ w (g u') ≤ w (g 0)
    rw [map_zero, map_zero, le_zero_iff]
    exact h0))
  refine hM (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert _ _)) M) ?_
  have h₁ : w (g u' * v ^ M) ≤ 1 := hw1 _ ⟨M, 0, zero_mem _, 1, one_mem _, by
    change g u ^ M * (g u' * v ^ M) = _
    rw [mul_zero, zero_add, mul_one]
    change _ = g u'
    linear_combination g u' * huv M⟩
  have h₂ : g u' = g u' * v ^ M * g (u ^ M) := by
    rw [map_pow]
    linear_combination - g u' * huv M
  rw [h₂, map_mul]
  exact mul_le_of_le_one_left zero_le h₁

include hA in
/-- On a rational subset `U(T/s)` where `uu'` has no zero, `uu'` divides a power of `u` up to a
factor `1 - ub`. -/
theorem exists_relation (hq : ∀ x ∈ rationalOpen P q.T q.s, ¬ x.1.vle (u * u') 0) :
    ∃ N : ℕ, ∃ b ∈ q.plusAdjoin P, ∃ b' ∈ q.plusAdjoin P,
      algebraMap A q.AwayRing u ^ N * (1 - algebraMap A q.AwayRing u * b) =
        algebraMap A q.AwayRing (u * u') * b' := by
  let C := Localization.Away (algebraMap A q.AwayRing u)
  let g : A →+* C := (algebraMap q.AwayRing C).comp (algebraMap A q.AwayRing)
  have hu₀ := left_mem_plusAdjoin P hA q
  let S : Subring C := fractions hu₀ (right_mem_plusAdjoin P hA q) C
  let v : C := IsLocalization.Away.invSelf (algebraMap A q.AwayRing u)
  have huv : g u * v = 1 := IsLocalization.Away.mul_invSelf (algebraMap A q.AwayRing u)
  have hB {b : q.AwayRing} (hb : b ∈ q.plusAdjoin P) : algebraMap q.AwayRing C b ∈ S :=
    algebraMap_mem_fractions _ _ hb
  have hint : IsIntegral S v := by
    by_contra hv
    obtain ⟨Γ₀, _, w, hw, hw1, -⟩ := P.exists_valuation_of_not_isIntegral g S
      (fun a ha => hB (algebraMap_mem_plusAdjoin P q ha))
      (fun i c hi => exists_pow_mul_mem_fractions P hA q hi c) hv
    have hs : IsUnit (algebraMap A q.AwayRing q.s) :=
      IsLocalization.Away.algebraMap_isUnit (S := Localization.Away q.s) q.s
    refine hq ⟨ValuativeRel.ofValuation (w.comap g), hw, fun a ha => ?_⟩
      ⟨fun a ha => ?_, ?_⟩ ?_
    · change w (g a) ≤ w (g 1)
      rw [map_one, map_one]
      exact hw1 _ (hB (algebraMap_mem_plusAdjoin P q ha))
    · change w (g a) ≤ w (g q.s)
      have h₁ : frac q a * algebraMap A q.AwayRing q.s = algebraMap A q.AwayRing a :=
        IsLocalization.mk'_spec (Localization.Away q.s) a
          (⟨q.s, Submonoid.mem_powers q.s⟩ : Submonoid.powers q.s)
      rw [RingHom.comp_apply, RingHom.comp_apply, ← h₁, map_mul, map_mul]
      exact mul_le_of_le_one_left zero_le (hw1 _ (hB (Subring.subset_closure
        (Or.inr ⟨a, ha, rfl⟩))))
    · change ¬ w (g q.s) ≤ w (g 0)
      rw [map_zero, map_zero, le_zero_iff]
      exact ((hs.map (algebraMap q.AwayRing C)).map w).ne_zero
    · change w (g (u * u')) ≤ w (g 0)
      rw [map_mul, map_mul]
      change w (g u) * w (algebraMap q.AwayRing C (algebraMap A q.AwayRing u')) ≤ _
      rw [valuation_eq_zero P hA q hw hw1, mul_zero]
      exact zero_le
  obtain ⟨k, b, hb, b', hb', h⟩ := mem_of_isIntegral_of_mul_eq_one (hB hu₀) huv hint
  have h₁ : algebraMap q.AwayRing C (algebraMap A q.AwayRing u ^ k) =
      algebraMap q.AwayRing C (algebraMap A q.AwayRing u *
        (algebraMap A q.AwayRing u ^ k * b + algebraMap A q.AwayRing u' * b')) := by
    rw [map_mul, ← h, map_pow]
    change g u ^ k = g u * (g u ^ k * v)
    linear_combination - g u ^ k * huv
  obtain ⟨M, hM⟩ := IsLocalization.Away.exists_of_eq (algebraMap A q.AwayRing u) h₁
  refine ⟨M + k, b, hb, algebraMap A q.AwayRing u ^ M * b', mul_mem (pow_mem hu₀ _) hb', ?_⟩
  rw [map_mul]
  linear_combination hM

end Relation

section Bounded

/-- In a ring over `A` finitely many power-bounded elements generate a bounded `A`-algebra. -/
theorem exists_pow_mul_closure_subset {R : Type*} [CommRing R] [TopologicalSpace R]
    [NonarchimedeanRing R] [IsTopologicalRing A] {I : Ideal A} (hA : IsAdic I) {f : A →+* R}
    (hf : Continuous f) (X : Finset R) (hX : ∀ x ∈ X, IsPowerBounded x) {U : Set R} (hU : U ∈ 𝓝 0) :
    ∃ M : ℕ, ∀ i ∈ I ^ M, ∀ r ∈ Subring.closure (Set.range f ∪ X), f i * r ∈ U := by
  obtain ⟨G, hG⟩ := NonarchimedeanRing.is_nonarchimedean U hU
  obtain ⟨V, hV, hVG⟩ := TopologicalRing.exists_nhds_mul_closure_subset X hX G
    (G.isOpen.mem_nhds (zero_mem G))
  obtain ⟨M, hM⟩ := (isAdic_iff.1 hA).2 (f ⁻¹' V)
    (hf.continuousAt.preimage_mem_nhds (by rwa [map_zero]))
  refine ⟨M, fun i hi r hr => hG ?_⟩
  rw [Subring.mem_closure_iff] at hr
  induction hr using AddSubgroup.closure_induction with
  | mem m hm =>
    rw [Submonoid.closure_union, SetLike.mem_coe, Submonoid.mem_sup] at hm
    obtain ⟨y, hy, z, hz, rfl⟩ := hm
    obtain ⟨a, rfl⟩ : y ∈ f.range.toSubmonoid := Submonoid.closure_le.2 (fun _ h => h) hy
    rw [← mul_assoc]
    change f i * f a * z ∈ G
    rw [← map_mul]
    exact hVG _ (hM (Ideal.mul_mem_right a _ hi)) z hz
  | zero => rw [mul_zero]; exact zero_mem G
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | neg a _ ha => rw [mul_neg]; exact neg_mem ha

instance nonarchimedeanRing (q : RationalPresentation A) : NonarchimedeanRing q.AwayRing where
  is_nonarchimedean U hU := by
    obtain ⟨G, hG, hGU⟩ := (H_topology_mem_holds q).1 U hU
    exact ⟨⟨G, hG⟩, hGU⟩

/-- The closure of `A[T/s]` in `A⟨T/s⟩`. -/
def adjoin (q : RationalPresentation A) : Subring q.CompletedRing :=
  ((Subring.closure (Set.range (algebraMap A q.AwayRing) ∪ frac q '' (q.T : Set A))).map
    UniformSpace.Completion.coeRingHom).topologicalClosure

/-- The closure of `A⁺[T/s]` in `A⟨T/s⟩`. -/
def adjoinPlus (q : RationalPresentation A) : Subring q.CompletedRing :=
  ((q.plusAdjoin P).map UniformSpace.Completion.coeRingHom).topologicalClosure

theorem adjoinPlus_le (q : RationalPresentation A) : adjoinPlus P q ≤ adjoin q :=
  closure_mono (Set.image_mono (Subring.closure_mono (Set.union_subset_union_left _
    (Set.image_subset_range _ _))))

theorem adjoinPlus_le_plusSubring (q : RationalPresentation A) :
    adjoinPlus P q ≤ q.plusSubring P :=
  closure_mono (Set.image_mono fun x hx =>
    (integralClosure (q.plusAdjoin P) q.AwayRing).algebraMap_mem ⟨x, hx⟩)

theorem toCompletedRing_mem_adjoinPlus (q : RationalPresentation A) {a : A} (ha : a ∈ P.plus) :
    q.toCompletedRing a ∈ adjoinPlus P q :=
  subset_closure ⟨_, algebraMap_mem_plusAdjoin P q ha, rfl⟩

include P in
/-- The closure of `A[T/s]` is bounded in `A⟨T/s⟩`. -/
theorem exists_pow_mul_subset {I : Ideal A} (hA : IsAdic I) (q : RationalPresentation A)
    {U : Set q.CompletedRing} (hU : U ∈ 𝓝 0) :
    ∃ M : ℕ, ∀ i ∈ I ^ M, ∀ r ∈ adjoin q, q.toCompletedRing i * r ∈ U := by
  classical
  have := P.isHuberRing.toIsTopologicalRing
  obtain ⟨G, hG⟩ := NonarchimedeanRing.is_nonarchimedean U hU
  obtain ⟨M, hM⟩ := exists_pow_mul_closure_subset hA (H_topology_mem_holds q).2.1
    (q.T.image (frac q)) (fun x hx => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
      exact (H_topology_mem_holds q).2.2 t ht)
    ((UniformSpace.Completion.continuous_coe q.AwayRing).continuousAt.preimage_mem_nhds
      (G.isOpen.mem_nhds (zero_mem G)))
  refine ⟨M, fun i hi r hr => hG ?_⟩
  refine closure_minimal (t := {r | q.toCompletedRing i * r ∈ G}) ?_
    (G.isClosed.preimage (continuous_const_mul _)) hr
  rintro _ ⟨y, hy, rfl⟩
  have h := hM i hi y (by rwa [Finset.coe_image])
  change ((algebraMap A q.AwayRing i : q.AwayRing) : q.CompletedRing) * (y : q.CompletedRing) ∈ G
  rw [← UniformSpace.Completion.coe_mul]
  exact h

end Bounded

section Unit

variable (q : RationalPresentation A)

/-- The elements `1 - ub` with `u` in the ideal of definition are units of `A⟨T/s⟩`. -/
theorem exists_one_sub_mul {I : Ideal A} (hA : IsAdic I) {u : A} (hu : u ∈ I) {b : q.AwayRing}
    (hb : b ∈ q.plusAdjoin P) :
    ∃ y ∈ adjoinPlus P q, (1 - q.toCompletedRing u * (b : q.CompletedRing)) * y = 1 := by
  let z : q.CompletedRing := q.toCompletedRing u * (b : q.CompletedRing)
  have hb' : (b : q.CompletedRing) ∈ adjoinPlus P q := subset_closure ⟨b, hb, rfl⟩
  have hz' : z ∈ adjoinPlus P q :=
    mul_mem (toCompletedRing_mem_adjoinPlus P q (mem_plus P hA hu)) hb'
  have hz : Filter.Tendsto (fun n : ℕ => z ^ n) Filter.cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop]
    refine Filter.tendsto_def.2 fun U hU => ?_
    obtain ⟨M, hM⟩ := exists_pow_mul_subset P hA q hU
    refine Filter.mem_atTop_sets.2 ⟨M, fun m hm => ?_⟩
    change (q.toCompletedRing u * (b : q.CompletedRing)) ^ m ∈ U
    rw [mul_pow, ← map_pow]
    exact hM _ (Ideal.pow_le_pow_right hm (Ideal.pow_mem_pow hu m)) _
      (pow_mem (adjoinPlus_le P q hb') m)
  have hs : Summable (fun n : ℕ => z ^ n) :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero hz
  exact ⟨∑' n, z ^ n, isClosed_closure.mem_of_tendsto hs.hasSum.tendsto_sum_nat
    (Filter.Eventually.of_forall fun n => (adjoinPlus P q).sum_mem fun i _ => pow_mem hz' i),
      hs.one_sub_mul_tsum_pow⟩

/-- On a rational subset where `uu'` has no zero some power of `u` is divisible by `uu'`. -/
theorem exists_pow_eq_mul {u u' : A} (hA : IsAdic (Ideal.span {u, u'}))
    (hq : ∀ x ∈ rationalOpen P q.T q.s, ¬ x.1.vle (u * u') 0) :
    ∃ N : ℕ, ∃ b ∈ adjoinPlus P q, q.toCompletedRing u ^ N = q.toCompletedRing (u * u') * b := by
  obtain ⟨N, b, hb, b', hb', h⟩ := exists_relation P hA q hq
  obtain ⟨y, hy, h₁⟩ := exists_one_sub_mul P q hA (Ideal.subset_span (Set.mem_insert _ _)) hb
  refine ⟨N, (b' : q.CompletedRing) * y, mul_mem (subset_closure ⟨b', hb', rfl⟩) hy, ?_⟩
  have h₂ := congrArg (UniformSpace.Completion.coeRingHom (α := q.AwayRing)) h
  rw [map_mul, map_mul, map_pow, map_sub, map_mul, map_one] at h₂
  change q.toCompletedRing u ^ N * (1 - q.toCompletedRing u * (b : q.CompletedRing)) =
    q.toCompletedRing (u * u') * (b' : q.CompletedRing) at h₂
  linear_combination y * h₂ - q.toCompletedRing u ^ N * h₁

/-- An open prime ideal is the kernel of a point of `Spa(A, A⁺)` with the values `0` and `1`. -/
theorem exists_point (𝔭 : Ideal A) [𝔭.IsPrime] (h : IsOpen (𝔭 : Set A)) :
    ∃ x : Spa P, ∀ a b, x.1.vle a b ↔ (b ∈ 𝔭 → a ∈ 𝔭) := by
  classical
  let v : Valuation A (WithZero (Multiplicative ℤ)) :=
    (1 : Valuation (A ⧸ 𝔭) (WithZero (Multiplicative ℤ))).comap (Ideal.Quotient.mk 𝔭)
  have hv : ∀ a b, v a ≤ v b ↔ (b ∈ 𝔭 → a ∈ 𝔭) := by
    intro a b
    change (1 : Valuation (A ⧸ 𝔭) (WithZero (Multiplicative ℤ))) (Ideal.Quotient.mk 𝔭 a) ≤
      (1 : Valuation (A ⧸ 𝔭) (WithZero (Multiplicative ℤ))) (Ideal.Quotient.mk 𝔭 b) ↔ _
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem]
    by_cases hb : Ideal.Quotient.mk 𝔭 b = 0
    · rw [hb, map_zero, le_zero_iff, Valuation.one_apply_eq_zero_iff]
      exact ⟨fun h _ => h, fun h => h rfl⟩
    · rw [Valuation.one_apply_of_ne_zero hb]
      exact ⟨fun _ h => absurd h hb, fun _ => Valuation.one_apply_le_one _⟩
  refine ⟨⟨ValuativeRel.ofValuation v, fun b => ?_, fun a _ => (hv a 1).2 fun h1 =>
    absurd h1 ((Ideal.ne_top_iff_one 𝔭).1 Ideal.IsPrime.ne_top')⟩, hv⟩
  change IsOpen {a | ¬ v b ≤ v a}
  by_cases hb : b ∈ 𝔭
  · convert isOpen_empty
    ext a
    simp [hv, hb]
  · convert h
    ext a
    simp [hv, hb]

variable {π t : A} (hA : IsAdic (Ideal.span {π, t}))
  (hq : ∀ x ∈ rationalOpen P q.T q.s, ¬ x.1.vle (π * t) 0)

include hA hq

/-- On a rational subset where `πt` has no zero some power of `t` is divisible by `πt`. -/
theorem exists_pow_eq_mul' :
    ∃ N : ℕ, ∃ b ∈ adjoinPlus P q, q.toCompletedRing t ^ N = q.toCompletedRing (π * t) * b := by
  rw [mul_comm]
  exact exists_pow_eq_mul P q (by rwa [Set.pair_comm]) fun x hx => mul_comm π t ▸ hq x hx

/-- On a rational subset where `πt` has no zero it is a unit. -/
theorem isUnit_toCompletedRing : IsUnit (q.toCompletedRing (π * t)) := by
  by_contra hn
  obtain ⟨𝔪, h𝔪, hf⟩ := exists_max_ideal_of_mem_nonunits hn
  obtain ⟨N, b, -, hb⟩ := exists_pow_eq_mul P q hA hq
  obtain ⟨N', b', -, hb'⟩ := exists_pow_eq_mul' P q hA hq
  let 𝔭 := 𝔪.comap q.toCompletedRing
  have hπ : π ∈ 𝔭 := h𝔪.isPrime.mem_of_pow_mem N (hb ▸ 𝔪.mul_mem_right b hf)
  have ht : t ∈ 𝔭 := h𝔪.isPrime.mem_of_pow_mem N' (hb' ▸ 𝔪.mul_mem_right b' hf)
  have := P.isHuberRing.toIsTopologicalRing
  have hp : IsOpen (𝔭 : Set A) := 𝔭.toAddSubgroup.isOpen_of_mem_nhds (g := 0)
    (Filter.mem_of_superset (((isAdic_iff.1 hA).1 1).mem_nhds (zero_mem _)) (by
      rw [pow_one]
      exact Ideal.span_le.2 (by rintro _ (rfl | rfl) <;> assumption)))
  obtain ⟨x, hx⟩ := exists_point P 𝔭 hp
  have hs : q.s ∉ 𝔭 := fun h => h𝔪.ne_top (𝔪.eq_top_of_isUnit_mem h
    ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away q.s) q.s).map
      (UniformSpace.Completion.coeRingHom (α := q.AwayRing))))
  exact hq x ⟨fun a _ => (hx _ _).2 fun h => absurd h hs, fun h => hs ((hx _ _).1 h (zero_mem _))⟩
    ((hx _ _).2 fun _ => hf)

/-- On a rational subset where `πt` has no zero, it divides the high powers of `π` and `t`. -/
theorem exists_mul_mem : ∃ v, q.toCompletedRing (π * t) * v = 1 ∧ ∃ N, ∀ n ≥ N,
    q.toCompletedRing π ^ n * v ∈ adjoinPlus P q ∧
      q.toCompletedRing t ^ n * v ∈ adjoinPlus P q := by
  obtain ⟨v, hv⟩ := (isUnit_toCompletedRing P q hA hq).exists_right_inv
  obtain ⟨N, b, hb, h⟩ := exists_pow_eq_mul P q hA hq
  obtain ⟨N', b', hb', h'⟩ := exists_pow_eq_mul' P q hA hq
  have key {a : A} {k n : ℕ} {d : q.CompletedRing} (ha : a ∈ Ideal.span {π, t})
      (hd : d ∈ adjoinPlus P q) (h : q.toCompletedRing a ^ k = q.toCompletedRing (π * t) * d)
      (hkn : k ≤ n) : q.toCompletedRing a ^ n * v ∈ adjoinPlus P q := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
    have h₁ : q.toCompletedRing a ^ (k + m) * v = q.toCompletedRing a ^ m * d := by
      rw [pow_add, h]
      linear_combination q.toCompletedRing a ^ m * d * hv
    rw [h₁]
    exact mul_mem (pow_mem (toCompletedRing_mem_adjoinPlus P q (mem_plus P hA ha)) _) hd
  exact ⟨v, hv, max N N', fun n hn =>
    ⟨key (Ideal.subset_span (Set.mem_insert _ _)) hb h ((le_max_left _ _).trans hn),
      key (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) hb' h' ((le_max_right _ _).trans hn)⟩⟩

end Unit

end ComplementaryLemmas.CoverSections
