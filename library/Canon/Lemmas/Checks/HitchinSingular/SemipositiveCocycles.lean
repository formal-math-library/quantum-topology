/-
Large spaces of cocycles on which the Hermitian cup product is not negative.
-/
import Canon.Lemmas.Checks.HitchinSingular.HandleVelocities

/-!
# Semipositive spaces of cocycles

Let `X` be a space of matrices that is invariant under the conjugations by a tuple in `SU(n)`.  We
look for spaces of cocycles with values in `X` on which the Hermitian form of the cup product is not
negative and which contain no infinitesimal conjugation.  The matrices fixed by a handle give such
cocycles, and so do the velocities of one handle.  Together they show that there is a space whose
dimension exceeds that of the fixed matrices by two, unless the genus is two and `X` is a line.

## Main definitions

* `HitchinSingular.handleFixed`, `HitchinSingular.fixed`: the matrices fixed by one handle and those
  fixed by the tuple.
* `HitchinSingular.IsSemipositive`: the spaces of cocycles.

## Main results

* `HitchinSingular.exists_isSemipositive`: a large one exists.
-/

open Matrix FlatConnection FurtherTheory.Faithful Goldman Module LaszloCone
open scoped ComplexOrder commutatorElement

noncomputable section

namespace HitchinSingular

variable {g n : ℕ} {a : Tuple g n} {X Y : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)} {i j k : Fin g}
  {u v : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ}
  {U : Submodule ℂ (Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ)}

variable (a X) in
/-- The matrices of `X` that are fixed by the conjugations of one handle. -/
def handleFixed (i : Fin g) : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {x | x ∈ X ∧ ∀ k, wordAd a (FreeGroup.of (i, k)) x = x}
  add_mem' hx hy := ⟨add_mem hx.1 hy.1, fun k => by rw [map_add, hx.2, hy.2]⟩
  zero_mem' := ⟨zero_mem _, fun _ => map_zero _⟩
  smul_mem' c x hx := ⟨X.smul_mem c hx.1, fun k => by rw [map_smul, hx.2]⟩

variable (a X) in
/-- The matrices of `X` that are fixed by the conjugations of the tuple. -/
def fixed : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) := ⨅ i, handleFixed a X i

/-- The matrices fixed by the tuple are fixed by every handle. -/
theorem fixed_le (i : Fin g) : fixed a X ≤ handleFixed a X i := iInf_le _ i

variable (a X U) in
/-- A space of cocycles with values in `X` on which the Hermitian form of the cup product is not
negative and which contains no infinitesimal conjugation but zero. -/
structure IsSemipositive : Prop where
  le : U ≤ cocycles a
  mem : ∀ u ∈ U, ∀ s, u s ∈ X
  nonneg : ∀ u ∈ U, 0 ≤ (Complex.I * cup a (fun x => star (u x)) u).re
  eq_zero : ∀ u ∈ U, ∀ z ∈ X, (u = fun s => z - wordAd a (FreeGroup.of s) z) → u = 0

/-- A cocycle pairs to zero with the infinitesimal conjugations. -/
theorem cup_star_coboundary (hu : u ∈ cocycles a) (z : Matrix (Fin n) (Fin n) ℂ) :
    cup a (fun x => star (u x)) (fun s => z - wordAd a (FreeGroup.of s) z) = 0 := by
  have h := star_mem_cocycles hu
  rw [← neg_eq_zero, ← cup_swap h, cup_coboundary z h]

/-- A velocity of a handle is a cocycle. -/
theorem IsHandleVelocity.mem_cocycles (hv : IsHandleVelocity a X i v) : v ∈ cocycles a :=
  mem_cocycles_of_commutators hv.commutator

/-- The velocity of a handle is orthogonal to the velocities whose matrices at the handle are
orthogonal to its values. -/
theorem IsHandleVelocity.cup_eq_zero (hX : IsInvariant a X) (hv : IsHandleVelocity a X i v)
    (h : ∀ k, ∀ x ∈ X, Matrix.trace (star (u (i, k)) * x) = 0) :
    cup a (fun x => star (u x)) v = 0 := by
  have h1 : ∀ s, leftValue a v (FreeGroup.of s) ∈ X := fun s => by
    rw [leftValue_of]
    exact hX _ _ (hv.mem s)
  rw [cup_swap hv.mem_cocycles, cup_eq_sum hv.commutator, neg_eq_zero]
  refine Finset.sum_eq_zero fun j _ => ?_
  rcases eq_or_ne j i with rfl | hj
  · have h2 : Matrix.trace (star (u (j, 1)) * leftValue a v (handleA j)) = 0 := h 1 _ (h1 (j, 0))
    have h3 : Matrix.trace (star (u (j, 0)) * leftValue a v (handleB j)) = 0 := h 0 _ (h1 (j, 1))
    rw [traceForm_apply, traceForm_apply, trace_mul_comm, h2, trace_mul_comm, h3, sub_zero]
  · have h2 : ∀ k, leftValue a v (FreeGroup.of (j, k)) = 0 := fun k => by
      rw [leftValue_of, hv.eq_zero j hj, map_zero]
    rw [handleA, handleB, h2, h2, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, sub_zero]

/-- **The matrices fixed by the handles** give a space of cocycles on which the form is positive. -/
theorem exists_isSemipositive_handleFixed (a : Tuple g n)
    (X : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) : ∃ U, IsSemipositive a X U ∧
      finrank ℂ U = ∑ i, finrank ℂ (handleFixed a X i) ∧
        ∀ u ∈ U, (∀ i, ∃ x ∈ handleFixed a X i, ∀ k, ∃ c : ℂ, u (i, k) = c • x) ∧
          (cup a (fun x => star (u x)) u = 0 → u = 0) := by
  let Φ : (∀ i, handleFixed a X i) →ₗ[ℂ] Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ :=
    twinVelocity ∘ₗ LinearMap.pi fun i => (handleFixed a X i).subtype ∘ₗ LinearMap.proj i
  have hΦ : Function.Injective Φ := fun φ ψ h => funext fun i => Subtype.ext (by
    simpa [Φ, twinVelocity] using congrFun h (i, 0))
  have hval : ∀ φ s, Φ φ s = (if s.2 = 0 then 1 else -Complex.I) • (φ s.1).1 := fun φ s => rfl
  have hspec := fun φ : ∀ i, handleFixed a X i =>
    twinVelocity_spec (a := a) (φ := fun i => (φ i).1) fun i k => (φ i).2.2 k
  have hmem : ∀ φ, Φ φ ∈ cocycles a := fun φ => (hspec φ).1
  have hpos : ∀ φ, cup a (fun x => star (Φ φ x)) (Φ φ) = 0 → Φ φ = 0 := fun φ h => by
    by_contra h0
    have h1 := (hspec φ).2 fun h1 => h0 ((congrArg twinVelocity h1).trans (map_zero _))
    change 0 < (Complex.I * cup a (fun x => star (Φ φ x)) (Φ φ)).re at h1
    rw [h, mul_zero, Complex.zero_re] at h1
    exact lt_irrefl _ h1
  refine ⟨LinearMap.range Φ, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨φ, rfl⟩
    exact hmem φ
  · rintro _ ⟨φ, rfl⟩ s
    rw [hval]
    exact X.smul_mem _ (φ s.1).2.1
  · rintro _ ⟨φ, rfl⟩
    by_cases h0 : (fun i => (φ i).1) = 0
    · have h1 : Φ φ = 0 := (congrArg twinVelocity h0).trans (map_zero _)
      rw [h1, map_zero, mul_zero, Complex.zero_re]
    · exact ((hspec φ).2 h0).le
  · rintro _ ⟨φ, rfl⟩ z - h
    exact hpos φ ((congrArg (cup a _) h).trans (cup_star_coboundary (hmem φ) z))
  · rw [LinearMap.finrank_range_of_inj hΦ, finrank_pi_fintype]
  · rintro _ ⟨φ, rfl⟩
    exact ⟨fun i => ⟨φ i, (φ i).2, fun k => ⟨_, hval φ (i, k)⟩⟩, hpos φ⟩

/-- **One more cocycle.**  A semipositive space can be enlarged by the velocity of a handle that is
orthogonal to it and lies outside the sum with the infinitesimal conjugations. -/
theorem IsSemipositive.sup_span (hU : IsSemipositive a X U) (hv : IsHandleVelocity a X i v)
    (ho : ∀ u ∈ U, cup a (fun x => star (u x)) v = 0)
    (h : ∀ u ∈ U, ∀ z ∈ X, u + v ≠ fun s => z - wordAd a (FreeGroup.of s) z) :
    IsSemipositive a X (U ⊔ Submodule.span ℂ {v}) ∧
      finrank ℂ U + 1 ≤ finrank ℂ ↥(U ⊔ Submodule.span ℂ {v}) := by
  have hc := hv.mem_cocycles
  have h0 : ∀ u ∈ U, ∀ c : ℂ, ∀ z ∈ X, (u + c • v = fun s => z - wordAd a (FreeGroup.of s) z) →
      c = 0 := fun u hu c z hz h1 => by
    by_contra hc0
    refine h (c⁻¹ • u) (U.smul_mem _ hu) (c⁻¹ • z) (X.smul_mem _ hz) ?_
    have h2 := congrArg (c⁻¹ • ·) h1
    simp only [smul_add, inv_smul_smul₀ hc0] at h2
    rw [h2]
    funext s
    simp [smul_sub]
  have hvU : v ∉ U := fun h1 => one_ne_zero (h0 (-v) (U.neg_mem h1) 1 0 X.zero_mem (by
    funext s
    simp))
  have hsup : ∀ w ∈ U ⊔ Submodule.span ℂ {v}, ∃ u ∈ U, ∃ c : ℂ, w = u + c • v := fun w hw => by
    obtain ⟨u, hu, y, hy, h1⟩ := Submodule.mem_sup.1 hw
    obtain ⟨c, h2⟩ := Submodule.mem_span_singleton.1 hy
    exact ⟨u, hu, c, by rw [h2, h1]⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact sup_le hU.le ((Submodule.span_singleton_le_iff_mem _ _).2 hc)
  · intro w hw s
    obtain ⟨u, hu, c, rfl⟩ := hsup w hw
    exact X.add_mem (x := u s) (y := c • v s) (hU.mem u hu s) (X.smul_mem c (hv.mem s))
  · intro w hw
    obtain ⟨u, hu, c, rfl⟩ := hsup w hw
    have h1 : cup a (fun x => star (v x)) u = 0 := by
      have h2 := cup_star (a := a) (u := fun x => star (u x)) (v := v)
      simp only [star_star, ho u hu, star_zero] at h2
      rw [← neg_eq_zero, ← cup_swap (star_mem_cocycles hc), h2]
    have h2 : (fun x => star ((u + c • v) x)) =
        (fun x => star (u x)) + star c • fun x => star (v x) := by
      funext x
      simp
    have h3 : Complex.I * cup a (fun x => star ((u + c • v) x)) (u + c • v) =
        Complex.I * cup a (fun x => star (u x)) u +
          (Complex.normSq c : ℂ) * (Complex.I * cup a (fun x => star (v x)) v) := by
      rw [h2, ← Complex.mul_conj]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, ho u hu,
        h1, Complex.star_def]
      ring
    rw [h3, Complex.add_re, Complex.re_ofReal_mul]
    exact add_nonneg (hU.nonneg u hu) (mul_nonneg (Complex.normSq_nonneg c) hv.nonneg)
  · intro w hw z hz h1
    obtain ⟨u, hu, c, rfl⟩ := hsup w hw
    have h2 := h0 u hu c z hz h1
    rw [h2, zero_smul, add_zero] at h1 ⊢
    exact hU.eq_zero u hu z hz h1
  · have h1 := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span ℂ {v})
    have h2 : U ⊓ Submodule.span ℂ {v} = ⊥ := by
      rw [← disjoint_iff, Submodule.disjoint_span_singleton]
      exact fun h => absurd h hvU
    rw [h2, finrank_bot, finrank_span_singleton (K := ℂ) (v := v) fun h0 => hvU (by
      rw [h0]
      exact U.zero_mem), add_zero] at h1
    exact h1.ge

/-- **A semipositive line** of velocities of one handle. -/
theorem isSemipositive_span (hv : IsHandleVelocity a X i v)
    (h : ∀ z ∈ X, v ≠ fun s => z - wordAd a (FreeGroup.of s) z) :
    IsSemipositive a X (Submodule.span ℂ {v}) ∧ 1 ≤ finrank ℂ (Submodule.span ℂ {v}) := by
  have h0 : IsSemipositive a X ⊥ := ⟨bot_le, fun u hu s => by
    rw [(Submodule.mem_bot ℂ).1 hu]
    exact X.zero_mem, fun u hu => by
    rw [(Submodule.mem_bot ℂ).1 hu]
    simp, fun u hu _ _ _ => (Submodule.mem_bot ℂ).1 hu⟩
  have h1 := h0.sup_span hv (fun u hu => by
    rw [(Submodule.mem_bot ℂ).1 hu]
    simp only [Pi.zero_apply, star_zero]
    exact LinearMap.map_zero₂ _ _) fun u hu z hz => by
      rw [(Submodule.mem_bot ℂ).1 hu, zero_add]
      exact h z hz
  rwa [finrank_bot, zero_add, bot_sup_eq] at h1

/-! ### The case without fixed matrices -/

/-- The matrices of an infinitesimal conjugation that does not move a handle are fixed by it. -/
theorem mem_handleFixed {z : Matrix (Fin n) (Fin n) ℂ} (hz : z ∈ X)
    (h : ∀ l, z - wordAd a (FreeGroup.of (k, l)) z = 0) : z ∈ handleFixed a X k :=
  ⟨hz, fun l => (sub_eq_zero.1 (h l)).symm⟩

/-- Two handles give a semipositive plane when a third one fixes no matrix of `X`. -/
theorem exists_isSemipositive_of_three (hX : IsInvariant a X) (hX0 : X ≠ ⊥)
    (hk : handleFixed a X k = ⊥) (hik : k ≠ i) (hjk : k ≠ j) (hij : i ≠ j) :
    ∃ U, IsSemipositive a X U ∧ 2 ≤ finrank ℂ U := by
  obtain ⟨u, hu0, hu⟩ := exists_isHandleVelocity hX hX0 i
  obtain ⟨v, hv0, hv⟩ := exists_isHandleVelocity hX hX0 j
  have h0 : ∀ z ∈ X, (∀ l, z - wordAd a (FreeGroup.of (k, l)) z = 0) → z = 0 := fun z hz h => by
    have h1 := mem_handleFixed hz h
    rwa [hk, Submodule.mem_bot] at h1
  obtain ⟨h1, h2⟩ := isSemipositive_span hu fun z hz h => hu0 (by
    rw [h, h0 z hz fun l => by rw [← hu.eq_zero k hik l, h]]
    funext s
    simp)
  obtain ⟨h3, h4⟩ := h1.sup_span hv (fun w hw => hv.cup_eq_zero hX fun l x _ => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [Pi.smul_apply, hu.eq_zero j hij.symm, smul_zero, star_zero, zero_mul, trace_zero])
      fun w hw z hz h => hv0 (by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    have h3 : ∀ s, c • u s + v s = z - wordAd a (FreeGroup.of s) z := congrFun h
    have h4 := h0 z hz fun l => by
      rw [← h3, hu.eq_zero k hik, hv.eq_zero k hjk, smul_zero, add_zero]
    funext ⟨m, l⟩
    rcases eq_or_ne m j with rfl | hm
    · simpa [h4, hu.eq_zero m hij.symm] using h3 (m, l)
    · exact hv.eq_zero m hm l)
  exact ⟨_, h3, by omega⟩

/-- A handle that fixes no matrix of `X` and one that fixes at most a line of them give a
semipositive plane when `X` has dimension at least two. -/
theorem exists_isSemipositive_of_two (hX : IsInvariant a X) (hN : 2 ≤ finrank ℂ X)
    (hk : handleFixed a X k = ⊥) (hj : finrank ℂ (handleFixed a X j) ≤ 1) (hjk : j ≠ k) :
    ∃ U, IsSemipositive a X U ∧ 2 ≤ finrank ℂ U := by
  have hX0 : X ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at hN
    omega
  obtain ⟨u, hu0, hu⟩ := exists_isHandleVelocity hX hX0 k
  obtain ⟨u', hu', hne⟩ := exists_isHandleVelocity_notMem hX k hu.mem (.inr hN)
  have hδ : ∀ (c : ℂ) (z : Matrix (Fin n) (Fin n) ℂ) s,
      c • z - wordAd a (FreeGroup.of s) (c • z) = c • (z - wordAd a (FreeGroup.of s) z) :=
    fun c z s => by rw [map_smul, smul_sub]
  -- a space of velocities that vanish at the handle can be enlarged by one of the two
  have key : ∀ U₀, IsSemipositive a X U₀ → 1 ≤ finrank ℂ U₀ → (∀ t ∈ U₀, ∀ l, t (k, l) = 0) →
      (∀ t ∈ U₀, ∀ t' ∈ U₀, ∀ z ∈ X, ∀ z' ∈ X,
        (t + u = fun s => z - wordAd a (FreeGroup.of s) z) →
        (t' + u' = fun s => z' - wordAd a (FreeGroup.of s) z') → False) →
      ∃ U, IsSemipositive a X U ∧ 2 ≤ finrank ℂ U := fun U₀ h0 h1 h2 h3 => by
    have ho : ∀ {v}, IsHandleVelocity a X k v → ∀ t ∈ U₀, cup a (fun x => star (t x)) v = 0 :=
      fun hv t ht => hv.cup_eq_zero hX fun l x _ => by
        rw [h2 t ht, star_zero, zero_mul, trace_zero]
    by_cases h4 : ∀ t ∈ U₀, ∀ z ∈ X, t + u ≠ fun s => z - wordAd a (FreeGroup.of s) z
    · obtain ⟨h5, h6⟩ := h0.sup_span hu (ho hu) h4
      exact ⟨_, h5, by omega⟩
    · push Not at h4
      obtain ⟨t, ht, z, hz, h4⟩ := h4
      obtain ⟨h5, h6⟩ := h0.sup_span hu' (ho hu') fun t' ht' z' hz' h5 =>
        h3 t ht t' ht' z hz z' hz' h4 h5
      exact ⟨_, h5, by omega⟩
  by_cases hj0 : handleFixed a X j = ⊥
  · obtain ⟨w, hw0, hw⟩ := exists_isHandleVelocity hX hX0 j
    have h0 : ∀ {z} (_ : z ∈ X) {m}, handleFixed a X m = ⊥ →
        (∀ l, z - wordAd a (FreeGroup.of (m, l)) z = 0) → z = 0 := fun hz m hm h => by
      have h1 := mem_handleFixed hz h
      rwa [hm, Submodule.mem_bot] at h1
    obtain ⟨h1, h2⟩ := isSemipositive_span hw fun z hz h => hw0 (by
      rw [h, h0 hz hk fun l => by rw [← hw.eq_zero k hjk.symm l, h]]
      funext s
      simp)
    refine key _ h1 h2 (fun t ht l => ?_) fun t ht t' ht' z hz z' hz' h h' => ?_
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ht
      rw [Pi.smul_apply, hw.eq_zero k hjk.symm, smul_zero]
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ht
      obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.1 ht'
      have h3 : ∀ s, c • w s + u s = z - wordAd a (FreeGroup.of s) z := congrFun h
      have h4 : ∀ s, c' • w s + u' s = z' - wordAd a (FreeGroup.of s) z' := congrFun h'
      have hc : c ≠ 0 := fun hc => hu0 (funext fun s => by
        have h5 := h0 hz hj0 fun l => by rw [← h3, hc, zero_smul, hu.eq_zero j hjk, zero_add]
        simpa [hc, h5] using h3 s)
      have h5 : c' • z - c • z' = 0 := h0 (sub_mem (X.smul_mem _ hz) (X.smul_mem _ hz')) hj0
        fun l => by
          rw [map_sub, sub_sub_sub_comm, hδ, hδ, ← h3, ← h4, hu.eq_zero j hjk, hu'.eq_zero j hjk,
            add_zero, add_zero, smul_comm, sub_self]
      refine hne (c⁻¹ * c') (funext fun s => ?_)
      have h6 := hδ c' z s
      rw [sub_eq_zero.1 h5, hδ, ← h3, ← h4, smul_add, smul_add, smul_comm c c', add_right_inj] at h6
      rw [Pi.smul_apply, mul_smul, ← h6, inv_smul_smul₀ hc]
  · obtain ⟨T, hT, hTd, hTp⟩ := exists_isSemipositive_handleFixed a X
    have hj1 : finrank ℂ (handleFixed a X j) = 1 := hj.antisymm
      (Nat.one_le_iff_ne_zero.2 fun h => hj0 (Submodule.finrank_eq_zero.1 h))
    have hTk : ∀ t ∈ T, ∀ l, t (k, l) = 0 := fun t ht l => by
      obtain ⟨x, hx, h⟩ := (hTp t ht).1 k
      obtain ⟨c, h⟩ := h l
      rw [hk, Submodule.mem_bot] at hx
      rw [h, hx, smul_zero]
    have hz : ∀ t ∈ T, ∀ z ∈ X, ∀ {v}, IsHandleVelocity a X k v →
        (t + v = fun s => z - wordAd a (FreeGroup.of s) z) →
          z ∈ handleFixed a X j ∧ v = fun s => z - wordAd a (FreeGroup.of s) z :=
      fun t ht z hz v hv h => by
        have h1 := cup_star_coboundary (hT.le ht) z
        rw [← h, map_add, hv.cup_eq_zero hX fun l x _ => by
          rw [hTk t ht, star_zero, zero_mul, trace_zero], add_zero] at h1
        rw [(hTp t ht).2 h1, zero_add] at h
        exact ⟨mem_handleFixed hz fun l => by rw [← hv.eq_zero j hjk l, h], h⟩
    refine key T hT (hTd.symm ▸ hj1.ge.trans (Finset.single_le_sum (f := fun i =>
      finrank ℂ (handleFixed a X i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))) hTk
        fun t ht t' ht' z hzX z' hzX' h h' => ?_
    obtain ⟨h1, h2⟩ := hz t ht z hzX hu h
    obtain ⟨h3, h4⟩ := hz t' ht' z' hzX' hu' h'
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨z, h1⟩ : handleFixed a X j) fun h => hu0 (by
      rw [h2, show z = 0 from congrArg Subtype.val h]
      funext s
      simp)).1 hj1 ⟨z', h3⟩
    obtain rfl : c • z = z' := congrArg Subtype.val hc
    exact hne c (h4.trans (funext fun s => by rw [hδ, h2]; rfl))

/-! ### The general case -/

/-- The matrices fixed by the generators are fixed by all words. -/
theorem wordAd_of_mem_fixed {z : Matrix (Fin n) (Fin n) ℂ} (hz : z ∈ fixed a X)
    (w : FreeGroup (Fin g × Fin 2)) : wordAd a w z = z := by
  have h : ∀ s, wordAd a (FreeGroup.of s) z = z := fun s =>
    ((Submodule.mem_iInf _).1 hz s.1).2 s.2
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of s => exact h s
  | inv_of s _ =>
    conv_lhs => rw [← h s]
    simp
  | mul x y hx hy => rw [map_mul, Module.End.mul_apply, hy, hx]

/-- The matrices of `X` that are orthogonal to the fixed ones. -/
def unfixed (a : Tuple g n) (X : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {x | x ∈ X ∧ ∀ z ∈ fixed a X, Matrix.trace (star z * x) = 0}
  add_mem' hx hy := ⟨add_mem hx.1 hy.1, fun z hz => by
    rw [mul_add, trace_add, hx.2 z hz, hy.2 z hz, add_zero]⟩
  zero_mem' := ⟨zero_mem _, fun z _ => by rw [mul_zero, trace_zero]⟩
  smul_mem' c x hx := ⟨X.smul_mem c hx.1, fun z hz => by
    rw [mul_smul_comm, trace_smul, hx.2 z hz, smul_zero]⟩

/-- The matrices orthogonal to the fixed ones form an invariant space. -/
theorem isInvariant_unfixed (hX : IsInvariant a X) : IsInvariant a (unfixed a X) :=
  fun w x hx => ⟨hX w x hx.1, fun z hz => by
    have h := traceForm_wordAd (a := a) w (star z) x
    rwa [wordAd_star, wordAd_of_mem_fixed hz, traceForm_apply, traceForm_apply, hx.2 z hz] at h⟩

/-- **A large semipositive space**: its dimension exceeds that of the matrices fixed by the tuple by
two, unless the genus is two and `X` is a line. -/
theorem exists_isSemipositive (hX : IsInvariant a X) (hX0 : X ≠ ⊥) (hg : 2 ≤ g)
    (h : g = 2 → 2 ≤ finrank ℂ X) :
    ∃ U, IsSemipositive a X U ∧ finrank ℂ (fixed a X) + 2 ≤ finrank ℂ U := by
  obtain ⟨T, hT, hTd, hTp⟩ := exists_isSemipositive_handleFixed a X
  by_cases hS : finrank ℂ (fixed a X) + 2 ≤ ∑ i, finrank ℂ (handleFixed a X i)
  · exact ⟨T, hT, hS.trans hTd.ge⟩
  rw [not_le, Nat.lt_succ_iff] at hS
  have hle : ∀ i, finrank ℂ (fixed a X) ≤ finrank ℂ (handleFixed a X i) := fun i =>
    Submodule.finrank_mono (fixed_le i)
  have hone : ∀ i, finrank ℂ (handleFixed a X i) ≤ ∑ i, finrank ℂ (handleFixed a X i) := fun i =>
    Finset.single_le_sum (f := fun i => finrank ℂ (handleFixed a X i)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have hsum : ∀ m, (∀ i, m ≤ finrank ℂ (handleFixed a X i)) →
      g * m ≤ ∑ i, finrank ℂ (handleFixed a X i) := fun m hm => by
    simpa using Finset.card_nsmul_le_sum Finset.univ _ _ fun i _ => hm i
  by_cases h0 : finrank ℂ (fixed a X) = 0
  · rw [h0, zero_add] at hS ⊢
    obtain ⟨k, hk⟩ : ∃ k, handleFixed a X k = ⊥ := by
      by_contra! h1
      have h2 := hsum 1 fun i =>
        Nat.one_le_iff_ne_zero.2 fun h => h1 i (Submodule.finrank_eq_zero.1 h)
      omega
    have : Nontrivial (Fin g) := Fin.nontrivial_iff_two_le.2 hg
    obtain ⟨i, hi⟩ := exists_ne k
    by_cases hg2 : g = 2
    · exact exists_isSemipositive_of_two hX (h hg2) hk ((hone i).trans hS) hi
    · have h3 : 2 < Fintype.card (Fin g) := by
        rw [Fintype.card_fin]
        omega
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {k, i})
        (t := Finset.univ) (lt_of_le_of_lt Finset.card_le_two h3)
      exact exists_isSemipositive_of_three (j := j) hX hX0 hk hi.symm (fun h => hj (by simp [h]))
        fun h => hj (by simp [h])
  · -- the genus is two and the fixed matrices form a line
    have h1 := hsum _ hle
    have h2 := Nat.mul_le_mul_right (finrank ℂ (fixed a X)) hg
    have hf : finrank ℂ (fixed a X) = 1 := by omega
    have hg2 : g = 2 := by
      rw [hf, mul_one] at h1
      omega
    subst hg2
    have hi : ∀ i, fixed a X = handleFixed a X i := fun i => by
      refine Submodule.eq_of_le_of_finrank_le (fixed_le i) ?_
      have h3 := hle 0
      have h4 := hle 1
      rw [Fin.sum_univ_two] at hS
      fin_cases i
      · show finrank ℂ (handleFixed a X 0) ≤ _
        omega
      · show finrank ℂ (handleFixed a X 1) ≤ _
        omega
    have hne : unfixed a X ≠ ⊥ := fun hu => by
      obtain ⟨w, hw0, hw⟩ := finrank_eq_one_iff'.1 hf
      have hw0' : Matrix.trace (star w.1 * w.1) ≠ 0 := fun h3 =>
        hw0 (Subtype.ext (trace_conjTranspose_mul_self_eq_zero_iff.1 h3))
      have h3 : X ≤ fixed a X := fun x hx => by
        have h4 : x - (Matrix.trace (star w.1 * x) / Matrix.trace (star w.1 * w.1)) • w.1 ∈
            unfixed a X := by
          refine ⟨sub_mem hx (X.smul_mem _ (fixed_le 0 w.2).1), fun z hz => ?_⟩
          obtain ⟨c, hc⟩ := hw ⟨z, hz⟩
          obtain rfl : c • w.1 = z := congrArg Subtype.val hc
          rw [star_smul, smul_mul_assoc, trace_smul, mul_sub, trace_sub, mul_smul_comm, trace_smul,
            smul_eq_mul (_ / _), div_mul_cancel₀ _ hw0', sub_self, smul_zero]
        rw [hu, Submodule.mem_bot, sub_eq_zero] at h4
        rw [h4]
        exact Submodule.smul_mem _ _ w.2
      have h4 := Submodule.finrank_mono h3
      have h5 := h rfl
      omega
    obtain ⟨v, hv0, hv⟩ := exists_isHandleVelocity (isInvariant_unfixed hX) hne 0
    have ho : ∀ t ∈ T, cup a (fun x => star (t x)) v = 0 := fun t ht =>
      hv.cup_eq_zero (isInvariant_unfixed hX) fun l x hx => by
        obtain ⟨y, hy, h3⟩ := (hTp t ht).1 0
        obtain ⟨c, h3⟩ := h3 l
        rw [h3, star_smul, smul_mul_assoc, trace_smul, hx.2 y (hi 0 ▸ hy), smul_zero]
    obtain ⟨h3, h4⟩ := hT.sup_span (i := 0) ⟨fun s => (hv.mem s).1, hv.eq_zero, hv.commutator,
      hv.nonneg⟩ ho fun t ht z hz h3 => by
        have h4 := cup_star_coboundary (hT.le ht) z
        rw [← h3, map_add, ho t ht, add_zero] at h4
        rw [(hTp t ht).2 h4, zero_add] at h3
        have h5 := mem_handleFixed (k := 1) hz fun l => by
          rw [← hv.eq_zero 1 one_ne_zero l, h3]
        rw [← hi 1] at h5
        exact hv0 (h3.trans (funext fun s => by rw [wordAd_of_mem_fixed h5, sub_self]; rfl))
    exact ⟨_, h3, by omega⟩

end HitchinSingular

end
