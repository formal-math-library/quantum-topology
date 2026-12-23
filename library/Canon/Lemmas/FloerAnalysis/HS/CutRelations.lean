/-
Relations between cuts and the periodic domains of two families among several.
-/
import Canon.Lemmas.FloerAnalysis.ISO.SideIndicator

/-!
# Relations between cuts

Circles that together bound a region give a relation between their cuts: an integral combination
of the cut functions plus an integer function that vanishes outside the region extends
continuously.  When every cut of the families other than two is related in this way to cuts of
the second of them, a lift of a multi-periodic domain gives a periodic domain of the two, with the
same values outside the regions.

## Main results

* `FloerAnalysis.Isotopy.exists_hasCutRelation`: relations from indicators of sides.
* `FloerAnalysis.Isotopy.exists_isPeriodicDomain_of_relations`: the domain of two families.
-/

open Set Filter Topology Manifold3

noncomputable section

namespace FloerAnalysis.Isotopy

variable {X : Type*} [TopologicalSpace X] {κ ι : Type*} [Fintype κ] [Fintype ι]
  {F : κ → CutFamily X ι}

/-- The combination of the cut functions with the coefficients `r`, plus the integer function
`g`, agrees near every point, off the cuts, with a function continuous there. -/
def HasCutRelation (F : κ → CutFamily X ι) (r : κ → ι → ℤ) (g : X → ℤ) : Prop :=
  ∀ p, ∃ E : X → ℝ, ContinuousAt E p ∧
    ∀ᶠ x in 𝓝 p, x ∉ ⋃ a, (F a).union → ∑ a, (F a).combo (r a) x + g x = E x

/-- **Relations from indicators.**  Connected cuts in an open set `T` have indicators of sides
there, of which a combination with coefficient one at `c₀` vanishes outside a closed part `K`.
Then they are related, with coefficient one at `c₀`, by a function that vanishes outside `K`. -/
theorem exists_hasCutRelation {ν : Type*} [Fintype ν] {T K : Set X} (hT : IsOpen T)
    (hK : IsClosed K) (hKT : K ⊆ T) {s : ν → κ × ι} (hs : Function.Injective s)
    (hsub : ∀ c, (F (s c).1).curve (s c).2 ⊆ T) {g : ν → X → ℤ}
    (hg : ∀ c, IsSideIndicator T ((F (s c).1).curve (s c).2) (g c)) {k : ν → ℤ} {c₀ : ν}
    (h₀ : k c₀ = 1)
    (hzero : ∀ x ∈ T, x ∉ K → (∀ c, x ∉ (F (s c).1).curve (s c).2) → ∑ c, k c * g c x = 0) :
    ∃ (r : κ → ι → ℤ) (G : X → ℤ), HasCutRelation F r G ∧ r (s c₀).1 (s c₀).2 = 1 ∧
      (∀ a i, (a, i) ∉ range s → r a i = 0) ∧
      ∀ x ∉ K, x ∉ ⋃ a, (F a).union → G x = 0 := by
  classical
  have hsign : ∀ c, ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ p ∈ (F (s c).1).curve (s c).2 ∩ T,
      ∃ (U : Set X) (E : X → ℝ), IsOpen U ∧ p ∈ U ∧ ContinuousOn E U ∧
        ∀ x ∈ U, x ∉ (F (s c).1).curve (s c).2 →
          (F (s c).1).cut (s c).2 x + σ * g c x = E x := fun c =>
    (hg c).exists_sign hT ((F (s c).1).isCut _)
      (by rw [inter_eq_left.2 (hsub c)]; exact ((F (s c).1).isConnected _).isPreconnected)
  choose σ hσ1 hσ using hsign
  have hsq : ∀ c, (σ c : ℝ) * σ c = 1 := fun c => by rcases hσ1 c with h | h <;> simp [h]
  have hD : ∀ {x}, x ∉ ⋃ a, (F a).union → ∀ c, x ∉ (F (s c).1).curve (s c).2 := fun {x} hx c h =>
    hx (mem_iUnion.2 ⟨_, (F (s c).1).mem_union.2 ⟨_, h⟩⟩)
  set τ : ν → ℤ := fun c => σ c₀ * k c * σ c with hτ
  set r : κ → ι → ℤ := fun a i => ∑ c, if s c = (a, i) then τ c else 0 with hr
  set G : X → ℤ := T.indicator fun x => σ c₀ * ∑ c, k c * g c x with hG
  have hcombo : ∀ x, ∑ a, (F a).combo (r a) x =
      ∑ c, (τ c : ℝ) * (F (s c).1).cut (s c).2 x := fun x => by
    simp only [hr, CutFamily.combo]
    push_cast
    simp only [Finset.sum_mul]
    rw [← Fintype.sum_prod_type' (f := fun a i => ∑ c, _), Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single (s c) (fun ai _ h => by rw [if_neg (Ne.symm h), zero_mul])
      fun h => absurd (Finset.mem_univ _) h, if_pos rfl]
  refine ⟨r, G, fun p => ?_, ?_, fun a i h => Finset.sum_eq_zero fun c _ =>
    if_neg fun e => h ⟨c, e⟩, fun x hx hxD => ?_⟩
  · by_cases hp : p ∈ T
    · have hone : ∀ c, ∃ E : X → ℝ, ContinuousAt E p ∧ ∀ᶠ x in 𝓝 p, x ∉ ⋃ a, (F a).union →
          (σ c : ℝ) * (F (s c).1).cut (s c).2 x + g c x = E x := by
        intro c
        by_cases hpC : p ∈ (F (s c).1).curve (s c).2
        · obtain ⟨U, E, hU, hpU, hE, hE1⟩ := hσ c p ⟨hpC, hp⟩
          refine ⟨fun x => σ c * E x,
            continuousAt_const.mul (hE.continuousAt (hU.mem_nhds hpU)), ?_⟩
          filter_upwards [hU.mem_nhds hpU] with x hx hxD
          rw [← hE1 x hx (hD hxD c), mul_add, ← mul_assoc, hsq, one_mul]
        · refine ⟨fun x => (σ c : ℝ) * (F (s c).1).cut (s c).2 x + g c x, ?_,
            Eventually.of_forall fun x _ => rfl⟩
          refine (continuousAt_const.mul (((F (s c).1).isCut _).continuousOn.continuousAt
            (((F (s c).1).isCut _).isClosed.isOpen_compl.mem_nhds hpC))).add ?_
          exact continuous_of_discreteTopology.continuousAt.comp ((hg c).continuousOn.continuousAt
            ((hT.sdiff ((F (s c).1).isCut _).isClosed).mem_nhds ⟨hp, hpC⟩))
      choose E hE hE1 using hone
      refine ⟨fun x => ∑ c, ((σ c₀ * k c : ℤ) : ℝ) * E c x,
        tendsto_finsetSum _ fun c _ => (hE c).const_mul _, ?_⟩
      filter_upwards [hT.mem_nhds hp, eventually_all.2 hE1] with x hxT hx hxD
      rw [hcombo, hG, indicator_of_mem hxT]
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← hx c hxD, hτ]
      push_cast
      ring
    · have hpC : ∀ c, p ∉ (F (s c).1).curve (s c).2 := fun c h => hp (hsub c h)
      refine ⟨fun x => ∑ c, (τ c : ℝ) * (F (s c).1).cut (s c).2 x,
        tendsto_finsetSum _ fun c _ => (((F (s c).1).isCut _).continuousOn.continuousAt
          (((F (s c).1).isCut _).isClosed.isOpen_compl.mem_nhds (hpC c))).const_mul _, ?_⟩
      filter_upwards [hK.isOpen_compl.mem_nhds fun h => hp (hKT h)] with x hx hxD
      rw [hcombo, hG]
      by_cases hxT : x ∈ T
      · simp [indicator_of_mem hxT, hzero x hxT hx (hD hxD)]
      · simp [indicator_of_notMem hxT]
  · rw [hr]
    simp only [Prod.mk.eta, hs.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true, hτ, h₀,
      mul_one]
    rcases hσ1 c₀ with h | h <;> simp [h]
  · rw [hG]
    by_cases hxT : x ∈ T
    · rw [indicator_of_mem hxT, hzero x hxT hx (hD hxD), mul_zero]
    · exact indicator_of_notMem hxT _

/-- **A periodic domain of two families.**  If each cut of the other families with non-zero
coefficient is related to cuts of the second family by a function that vanishes at the base
points and at the points of `V`, a lifted domain that vanishes at the base points gives a periodic
domain of the first two families with the same values at the points of `V`. -/
theorem exists_isPeriodicDomain_of_relations {φ : X → ℤ} {N : κ → ι → ℤ} {L : C(X, ℝ)}
    (hL : ∀ x ∉ ⋃ a, (F a).union, L x = φ x + ∑ a, (F a).combo (N a) x) {a₀ a₁ : κ}
    (hne : a₀ ≠ a₁) {b V : Set X} (hb : ∀ y ∈ b, y ∉ ⋃ a, (F a).union) (hbφ : ∀ y ∈ b, φ y = 0)
    (hrel : ∀ a i, a ≠ a₀ → a ≠ a₁ → N a i ≠ 0 →
      ∃ (r : κ → ι → ℤ) (g : X → ℤ), HasCutRelation F r g ∧ r a i = 1 ∧
        (∀ a' i', a' ≠ a₁ → (a', i') ≠ (a, i) → r a' i' = 0) ∧
        ∀ x ∈ b ∪ V, x ∉ ⋃ a, (F a).union → g x = 0) :
    ∃ ψ : X → ℤ, IsPeriodicDomain univ (F a₀).union (F a₁).union b ψ ∧
      ∀ x ∈ V, x ∉ ⋃ a, (F a).union → ψ x = φ x := by
  classical
  set M : κ → ι → ℤ := fun a i => if a = a₀ ∨ a = a₁ then 0 else N a i with hM
  have hall : ∀ a i, ∃ (r : κ → ι → ℤ) (g : X → ℤ), HasCutRelation F r g ∧
      (M a i ≠ 0 → r a i = 1 ∧ ∀ a' i', a' ≠ a₁ → (a', i') ≠ (a, i) → r a' i' = 0) ∧
      ∀ x ∈ b ∪ V, x ∉ ⋃ a, (F a).union → g x = 0 := by
    intro a i
    by_cases h : M a i = 0
    · exact ⟨0, 0, fun p => ⟨0, continuousAt_const, Eventually.of_forall fun x _ => by
        simp [CutFamily.combo]⟩, fun h' => absurd h h', fun _ _ _ => rfl⟩
    · obtain ⟨hor, hN⟩ : ¬(a = a₀ ∨ a = a₁) ∧ N a i ≠ 0 := by
        by_cases h' : a = a₀ ∨ a = a₁
        · exact absurd (if_pos h') h
        · exact ⟨h', fun h0 => h ((if_neg h').trans h0)⟩
      obtain ⟨h0, h1⟩ := not_or.1 hor
      obtain ⟨r, g, hr, hr1, hr0, hg⟩ := hrel a i h0 h1 hN
      exact ⟨r, g, hr, fun _ => ⟨hr1, hr0⟩, hg⟩
  choose r g hrel' hr hg using hall
  set n : κ → ι → ℤ := fun a' j => N a' j - ∑ a, ∑ i, M a i * r a i a' j with hn
  have hn0 : ∀ a' j, a' ≠ a₀ → a' ≠ a₁ → n a' j = 0 := by
    intro a' j h0 h1
    have hM' : M a' j = N a' j := if_neg (not_or.2 ⟨h0, h1⟩)
    have hz : ∀ a i, (a, i) ≠ (a', j) → M a i * r a i a' j = 0 := fun a i hne => by
      rcases eq_or_ne (M a i) 0 with h | h
      · rw [h, zero_mul]
      · rw [(hr a i h).2 a' j h1 hne.symm, mul_zero]
    rw [hn, sub_eq_zero, ← Fintype.sum_prod_type' (f := fun a i => M a i * r a i a' j),
      Finset.sum_eq_single (a', j) (fun ai _ h => hz ai.1 ai.2 h)
        fun h => absurd (Finset.mem_univ _) h, ← hM']
    rcases eq_or_ne (M a' j) 0 with h | h
    · simp [h]
    · simp [(hr a' j h).1]
  set D := (⋃ a, (F a).union)ᶜ with hD
  set S : X → ℝ := fun x =>
    (φ x : ℝ) - ∑ a, ∑ i, (M a i : ℝ) * g a i x + ∑ a, (F a).combo (n a) x with hS
  have hcomb : ∀ x, ∑ a', (F a').combo (n a') x = ∑ a', (F a').combo (N a') x -
      ∑ a, ∑ i, (M a i : ℝ) * ∑ a', (F a').combo (r a i a') x := fun x => by
    simp only [CutFamily.combo, hn, Finset.mul_sum]
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    congr 1
    simp only [← mul_assoc]
    refine (Finset.sum_congr rfl fun a' _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
    exact Finset.sum_congr rfl fun a _ =>
      (Finset.sum_congr rfl fun a' _ => Finset.sum_comm).trans Finset.sum_comm
  have hlim : ∀ p, ∃ y, Tendsto S (𝓝[D] p) (𝓝 y) ∧ (p ∈ D → y = S p) := by
    intro p
    choose E hE hE1 using fun a i => hrel' a i p
    set H : X → ℝ := fun x => L x - ∑ a, ∑ i, (M a i : ℝ) * E a i x
    have hH : ContinuousAt H p :=
      L.continuous.continuousAt.sub (tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun i _ =>
        (hE a i).const_mul _)
    have hev : ∀ᶠ x in 𝓝 p, x ∈ D → S x = H x := by
      filter_upwards [eventually_all.2 fun a => eventually_all.2 fun i => hE1 a i] with x hx hxD
      simp only [hS, H, hL x hxD, hcomb]
      rw [← Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
        congrArg ((M a i : ℝ) * ·) (hx a i hxD)]
      simp only [mul_add, Finset.sum_add_distrib]
      ring
    exact ⟨H p, (hH.tendsto.mono_left nhdsWithin_le_nhds).congr' (by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev] with x hx h using (h hx).symm),
      fun hp => (hev.self_of_nhds hp).symm⟩
  have hdense : Dense D := dense_compl_iUnion
  choose y hy hyD using hlim
  let L' : C(X, ℝ) := ⟨extendFrom D S, continuous_extendFrom hdense fun p => ⟨y p, hy p⟩⟩
  have hL' : ∀ x ∈ D, L' x = S x := fun x hx => by
    show extendFrom D S x = _
    rw [extendFrom_eq (hdense x) (hy x), hyD x hx]
  have htwo : ∀ x, ∑ a, (F a).combo (n a) x =
      (F a₀).combo (n a₀) x + (F a₁).combo (n a₁) x := fun x => by
    rw [← Finset.sum_pair hne (f := fun a => (F a).combo (n a) x)]
    refine (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    simp [CutFamily.combo, hn0 a _ ha.1 ha.2]
  have hval : ∀ x ∈ D, liftValue (F a₀) (F a₁) (n a₀) (n a₁) L' x =
      (φ x - ∑ a, ∑ i, M a i * g a i x : ℤ) := fun x hx => by
    rw [liftValue, hL' x hx]
    simp only [hS, htwo]
    push_cast
    ring
  have hzero : ∀ x ∈ b ∪ V, x ∈ D → ∑ a, ∑ i, M a i * g a i x = 0 := fun x hx hxD =>
    Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun i _ => by rw [hg a i x hx hxD, mul_zero]
  have hlift : IsPeriodicLift (F a₀) (F a₁) b (n a₀) (n a₁) L' := by
    refine ⟨congrFun (Continuous.ext_on hdense ?_
      ((AddCircle.continuous_mk' 1).comp L'.continuous) fun x hx => ?_), fun x hx => ?_⟩
    · simp only [AddCircle.coe_add]
      exact ((F a₀).continuous_coe_combo _).add ((F a₁).continuous_coe_combo _)
    · show (((F a₀).combo (n a₀) x + (F a₁).combo (n a₁) x : ℝ) : AddCircle (1 : ℝ)) =
        (L' x : AddCircle (1 : ℝ))
      have h := hval x hx
      rw [liftValue, sub_eq_iff_eq_add] at h
      rw [h]
      refine (?_ : _ = _).symm
      rw [AddCircle.coe_add, (AddCircle.coe_eq_zero_iff 1).2 ⟨_, zsmul_one _⟩, zero_add]
    · rw [hval x (hb x hx), hbφ x hx, hzero x (Or.inl hx) (hb x hx)]
      simp
  obtain ⟨ψ, hψ, hψv⟩ := hlift.exists_isPeriodicDomain
  refine ⟨ψ, hψ, fun x hx hxD => ?_⟩
  have h := (hψv x).symm.trans (hval x hxD)
  rw [hzero x (Or.inr hx) hxD, sub_zero] at h
  exact_mod_cast h

end FloerAnalysis.Isotopy
