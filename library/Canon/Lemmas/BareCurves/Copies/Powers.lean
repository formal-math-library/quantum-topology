/-
Lemmas only: the number of disjoint unions of spheres.
-/
import Canon.Lemmas.BareCurves.Copies.Lifts
import Canon.Lemmas.BareCurves.Copies.Values
import Canon.Lemmas.BareCurves.Value.AreaQuanta
import Canon.Lemmas.BareCurves.Value.IteratedValue

/-!
# Disjoint unions of spheres

Let the areas of closed curves be multiples of `α`.  The curves of area `D α` with the greatest
Euler characteristic `2 D` consist of `D` spheres of area `α`.  Their value `x D` is determined by
`x 1`: for two copies of the manifold it is `2 ^ D x D`, and also the sum of the `x p x (D - p)`.

## Main result

* `BareCurves.exists_sphereValues`: the values `x D = x 1 ^ D / D!`.
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- A sequence whose square is obtained by doubling the variable is exponential. -/
theorem eq_pow_div_factorial_of_sum_eq {x : ℕ → ℚ}
    (hx : ∀ D, 2 ^ D * x D = ∑ p ∈ Finset.range (D + 1), x p * x (D - p)) (h1 : x 1 ≠ 0) (D : ℕ) :
    x D = x 1 ^ D / D.factorial := by
  have h0 : x 0 = 1 := by
    have h := hx 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
    exact mul_right_cancel₀ h1 (by linarith)
  have hy (D : ℕ) : 2 ^ D * (x 1 ^ D / D.factorial) = ∑ p ∈ Finset.range (D + 1),
      x 1 ^ p / p.factorial * (x 1 ^ (D - p) / (D - p).factorial) := by
    have h : (2 : ℚ) ^ D = ∑ p ∈ Finset.range (D + 1), (D.choose p : ℚ) := by
      exact_mod_cast (Nat.sum_range_choose D).symm
    rw [h, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := Finset.mem_range_succ_iff.1 hp
    rw [Nat.cast_choose ℚ hp', ← Nat.add_sub_cancel' hp', pow_add, Nat.add_sub_cancel' hp']
    field_simp
  induction D using Nat.strong_induction_on with
  | _ D ih =>
  obtain _ | _ | D := D
  · simp [h0]
  · simp
  have h2 := hx (D + 2)
  have h3 := hy (D + 2)
  rw [Finset.sum_range_succ, Finset.sum_range_succ'] at h2 h3
  rw [Finset.sum_congr rfl fun p hp => by
    have := Finset.mem_range.1 hp
    rw [ih (p + 1) (by lia), ih (D + 2 - (p + 1)) (by lia)]] at h2
  simp [h0] at h2 h3
  have h4 : (2 : ℚ) < 2 ^ (D + 2) := by
    rw [pow_succ, pow_succ]
    nlinarith [one_le_pow₀ (n := D) (one_le_two (α := ℚ))]
  have h5 : (2 ^ (D + 2) - 2) * (x (D + 2) - x 1 ^ (D + 2) / (D + 2).factorial) = 0 := by
    linear_combination h2 - h3
  exact sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left (by linarith))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [IsEmpty M]
  {o : Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop} {i : M → X}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}

/-- **Disjoint unions of spheres**: let the areas of closed curves be multiples of `α`.  The curves
of area `D α` that have Euler characteristic at least `2 D` have a value `x D`, and it is
`x 1 ^ D / D!` if `x 1` is not zero. -/
theorem exists_sphereValues (h : IsAdmissiblePath closes σ (fun _ => J) i) {α ε : ℝ} (hα : 0 < α)
    (hε : 0 < ε) (harea : ∀ u : BareMap (range i), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun →
      ∃ k : ℤ, area u σ = k * α)
    (hnear : ∀ (u : BareMap (range i)) (J₁ : u.carrier → EndoField E X),
      (∀ q, IsWithin σ J ε (u.toFun q) (J₁ q (u.toFun q)) (J (u.toFun q))) → u.IsHolomorphic J₁ →
        IsNearlyHolomorphic σ J u ∧
          ∀ k : ℕ, area u σ = k * α → Nat.card (ConnectedComponents u.carrier) ≤ k)
    (hconf : ∀ (D : ℕ) (n : ℤ), ∃ (K : Set X) (b δ : ℝ), IsCompact K ∧ 0 < δ ∧
      IsConfined (L := range i) σ J (areaClass σ (D * α)) n K b δ) :
    ∃ x : ℕ → ℚ, (∀ D : ℕ, IsValue closes (areaClass σ (D * α)) (2 * D) σ J
      (fun _ : BareMap (range i) => (1 : ℚ)) (x D)) ∧
        (x 1 ≠ 0 → ∀ D, x D = x 1 ^ D / D.factorial) := by
  let g (D : ℕ) (m : ℤ) : ℚ := if m < 2 * D then 0 else 1
  have hval (D : ℕ) : ∃ x, ∀ n ≤ (2 * D : ℤ), IsValue closes (areaClass σ (D * α)) n σ J
      (fun u : BareMap (range i) => g D (eulerCharacteristic u.carrier)) x := by
    have h1 (n : ℤ) (hn : n ≤ 2 * D) : ∃ x, IsValue closes (areaClass σ (D * α)) n σ J
        (fun u : BareMap (range i) => g D (eulerCharacteristic u.carrier)) x := by
      obtain ⟨K, b, δ, hK, hδ, hKb⟩ := hconf D n
      exact h.exists_isValue_eulerCharacteristic hK hδ hKb fun m hm => if_pos (hm.trans_le hn)
    obtain ⟨x, hx⟩ := h1 (2 * D) le_rfl
    refine ⟨x, fun n hn => ?_⟩
    obtain ⟨y, hy⟩ := h1 n hn
    exact hy.eq_of_le hx hn (fun u hu => if_pos hu) ▸ hy
  choose x hx using hval
  refine ⟨x, fun D => (hx D _ le_rfl).congr fun u _ hn _ => if_neg hn.not_gt,
    eq_pow_div_factorial_of_sum_eq fun D => ?_⟩
  -- two copies
  obtain ⟨V, _, _, _, w, hw⟩ := h.exists_isSmoothEmbedding
  have : T2Space X := hw.isEmbedding.t2Space
  obtain ⟨w', hw'⟩ := exists_isSmoothEmbedding_sum hw
  obtain ⟨σ', h'⟩ := exists_isLocalCopy isLocalDiffeomorph_sumElim_id σ J
  let i' : M → X ⊕ X := isEmptyElim
  have h₂ : IsAdmissiblePath closes σ' (fun _ => pullField (Sum.elim id id) J) i' :=
    h.of_isLocalCopy h' ⟨V × ℝ, inferInstance, inferInstance, inferInstance, w', hw'⟩
  have hA (a : ℝ) {u : BareMap (range i)} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun) :=
    exists_mem_areaClass_iff (σ := σ) (fun _ _ h3 h4 _ h5 h6 =>
      area_eq_of_isSmoothEmbedding hw h.isLagrangianEmbedding h3 h4 h5 h6) a hu
  have hA' (u v : BareMap (range i')) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun)
      (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v.toFun) (A) (h3 : HasClass (range i') u.toFun A)
      (h4 : HasClass (range i') v.toFun A) : area u σ' = area v σ' :=
    area_eq_of_isSmoothEmbedding hw' h₂.isLagrangianEmbedding hu hv h3 h4
  obtain ⟨y, hy⟩ : ∃ y, IsValue closes (areaClass σ' (D * α)) (2 * D) σ'
      (pullField (Sum.elim id id) J)
        (fun u : BareMap (range i') => g D (eulerCharacteristic u.carrier)) y := by
    obtain ⟨K, b, δ, hK, hδ, hKb⟩ := hconf D (2 * D)
    have h3 : IsCompact (Sum.elim id id ⁻¹' K : Set (X ⊕ X)) := by
      rw [preimage_sumElim]
      exact (hK.image continuous_inl).union (hK.image continuous_inr)
    refine h₂.exists_isValue_eulerCharacteristic h3 hδ (h'.isConfined hKb fun u hu hu' => ?_)
      fun m hm => if_pos hm
    rw [hA _ (h'.contMDiff_push_iff.2 hu), h'.area_push hu]
    exact (exists_mem_areaClass_iff hA' _ hu).1 hu'
  -- every union of spheres has `2 ^ D` lifts
  have h3 : y = (2 : ℚ) ^ D • x D := by
    refine IsValue.eq_two_pow_smul h' h h₂ hε (fun u J₁ h3 h4 h5 h6 => ?_) (hx D _ le_rfl) hy
    have h7 := (StatementNotions.CurveArea.eulerCharacteristic_le_two_mul_card u.carrier).2
    exact le_antisymm ((hnear u J₁ h3 h4).2 D h6) (by lia)
  rw [← smul_eq_mul, ← h3, Finset.sum_range]
  -- and it consists of curves in both copies
  have g₁ := h'.isOpenPart (closes := closes) (i := i) (i' := i') (s := .inl)
    (ContMDiff.inl (n := ∞)) rfl
  have g₂ := h'.isOpenPart (closes := closes) (i := i) (i' := i') (s := .inr)
    (ContMDiff.inr (n := ∞)) rfl
  let P (u : BareMap (range i')) : Prop := ∃ J₁ : u.carrier → EndoField E (X ⊕ X),
    (∀ q, IsWithin σ' (pullField (Sum.elim id id) J) ε (u.toFun q) (J₁ q (u.toFun q))
      (pullField (Sum.elim id id) J (u.toFun q))) ∧ u.IsHolomorphic J₁
  have hJ := (h.isSmoothFamily 0).isAlmostComplexStructure
  have hσ := h.isTamed 0
  have hP {u : BareMap (range i')} (hu : P u) :
      IsNearlyHolomorphic σ' (pullField (Sum.elim id id) J) u ∧
        ∃ p : ℕ, area u σ' = p * α ∧ eulerCharacteristic u.carrier ≤ 2 * p := by
    obtain ⟨J₁, h4, h5⟩ := hu
    obtain ⟨J₂, h6, h7⟩ := h'.exists_isHolomorphic_push (i := i) h4 h5
    obtain ⟨h8, h9⟩ := hnear (h'.push u) J₂ h6 h7
    refine ⟨h'.isNearlyHolomorphic_push_iff.1 h8, ?_⟩
    obtain ⟨k, hk⟩ := harea _ h7.1
    have h10 : 0 ≤ area (h'.push (i := i) u) σ := by
      rcases isEmpty_or_nonempty (h'.push (i := i) u).carrier with h10 | ⟨⟨p⟩⟩
      exacts [(area_of_isEmpty _).ge, (h8.area_pos hJ hσ p).le]
    rw [hk] at h10
    obtain ⟨p, rfl⟩ :=
      Int.eq_ofNat_of_zero_le (Int.cast_nonneg_iff.1 (nonneg_of_mul_nonneg_left h10 hα))
    rw [Int.cast_natCast] at hk
    have h11 := (StatementNotions.CurveArea.eulerCharacteristic_le_two_mul_card u.carrier).2
    have h12 : Nat.card (ConnectedComponents u.carrier) ≤ p := h9 p hk
    exact ⟨p, (h'.area_push h5.1).symm.trans hk, by lia⟩
  have hinj {p q : ℕ} (h4 : (p : ℝ) * α = q * α) : p = q :=
    Nat.cast_injective (mul_right_cancel₀ hα.ne' h4)
  have : TopologicalSpace.MetrizableSpace (X ⊕ X) := hw'.isEmbedding.metrizableSpace
  have : T4Space (X ⊕ X) := inferInstance
  have hi' : IsClosedEmbedding i' :=
    ⟨h₂.isLagrangianEmbedding.1.isEmbedding, h₂.isClosed_range⟩
  refine IsValue.eq_sum_of_isCompl (h'.isTamed hσ).toIsAlmostComplexStructure (h'.isTamed hσ) hi'
    hA' g₁ g₂ isCompl_range_inl_range_inr (κ := Fin (D + 1)) (a := D * α) (b := fun p => p * α)
    (fun p q hpq => Fin.ext (hinj hpq)) (n := 2 * D) (n' := 0) hε (P := P)
    (fun u J₁ h4 h5 => ⟨J₁, h4, h5⟩) (fun u hu => (hP hu).1)
    (fun u v hu hv _ _ h4 h5 => ?_) (f := fun u => g D (eulerCharacteristic u.carrier))
    (fun u hu => if_pos hu)
    (f₂ := fun p u v => g p (eulerCharacteristic u.carrier) *
      g (D - p) (eulerCharacteristic v.carrier))
    (f₁ := fun p u => g p (eulerCharacteristic u.carrier) * x (D - p))
    (fun p u v h4 _ _ _ _ h5 h6 => ?_) hy (fun p u => ?_) fun p => ?_
  · obtain ⟨-, p, hp, hp'⟩ := hP hu
    obtain ⟨-, q, hq, hq'⟩ := hP hv
    rw [hp, hq, ← add_mul, ← Nat.cast_add] at h4
    have h6 := hinj h4
    exact ⟨⟨p, by lia⟩, hp, by lia, by lia⟩
  · obtain ⟨J₁, h7, h8⟩ := h4
    obtain ⟨h9, h10⟩ := isHolomorphic_of_sum h8
    obtain ⟨-, q, hq, hq'⟩ := hP (u := u) ⟨_, fun q => h7 (.inl q), h9⟩
    obtain ⟨-, r, hr, hr'⟩ := hP (u := v) ⟨_, fun q => h7 (.inr q), h10⟩
    obtain rfl := hinj (hq.symm.trans h5)
    have hp := Nat.lt_succ_iff.1 p.2
    rw [hr, ← sub_mul, ← Nat.cast_sub hp] at h6
    obtain rfl := hinj h6
    simp only [g, eulerCharacteristic_sum]
    split_ifs <;> first | (simp; done) | (exfalso; omega)
  · have hp := Nat.lt_succ_iff.1 p.2
    filter_upwards [eventually_le_atBot (2 * (D - p : ℕ) : ℤ)] with m hm
    have h4 := (hx (D - p) m hm).map (LinearMap.mulLeft ℚ (g p (eulerCharacteristic u.carrier)))
    rw [Nat.cast_sub hp, sub_mul] at h4
    exact h4
  · exact (hx p 0 (by lia)).map (LinearMap.mulRight ℚ (x (D - p)))

end BareCurves
