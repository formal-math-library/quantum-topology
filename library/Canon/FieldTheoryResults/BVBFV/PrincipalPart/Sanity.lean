/-
Tests of the principal part of a state.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.PrincipalPart
import Canon.Lemmas.FieldTheoryResults.BVBFV.TestFunctional.OnePoint
import Canon.FieldTheoryResults.BVBFV.PrincipalPart

/-!
# Tests of the principal part
-/

noncomputable section

open scoped Manifold ContDiff
open BVBFV Function FieldTheoryResults.BVBFV.TestFunctional

set_option maxSynthPendingDepth 3

namespace FieldTheoryResults.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι ρ : Type} {deg : ρ → ℕ} {aPart : Set N}
  {k : ℕ} {oN : Manifold.Orientation (𝓡 n) N}

section Part

variable {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}
  {r : List ((Bool × ι × ρ) × ℝ)} {b : Fin k → Bool} {i : Fin k → ι} {e : ℤ}
  {Φ Φ' : FieldFunction n N aPart (singleFields b i)}

/-- **Every order of a state has one principal part.** -/
theorem existsUnique_isPrincipalPart (hA : IsClopen aPart) (hF : IsRegularState oN F) :
    ∃! Φ, IsPrincipalPart oN F r b i e Φ := by
  obtain ⟨κ, -, h⟩ := exists_isPrincipalPart hA ((hF r k (singleFields b i)).2 e)
  exact ⟨_, h, fun Φ h' => h'.unique hA h⟩

/-- **On fields without common points** it is the whole coefficient. -/
theorem isPrincipalPart_eq_orderCoefficient (h : IsPrincipalPart oN F r b i e Φ) {q : Fin k → ℕ}
    {β : ∀ a, KindForms n N aPart ((singleFields b i a).inDegree (q a))}
    (hβ : ∀ a a', a ≠ a' → ∀ y, (β a).1 y = 0 ∨ (β a').1 y = 0) :
    Φ q β = orderCoefficient F r (singleFields b i) e q β :=
  (h.apply_of_disjoint hβ).symm

/-- The principal part of a sum. -/
theorem isPrincipalPart_add {G : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}
    (h : IsPrincipalPart oN F r b i e Φ) (h' : IsPrincipalPart oN G r b i e Φ') :
    IsPrincipalPart oN (F + G) r b i e (Φ + Φ') := by
  obtain ⟨ts, us, ht, hu, h⟩ := h
  obtain ⟨ts', us', ht', hu', h'⟩ := h'
  refine ⟨ts ++ ts', us ++ us', List.forall_mem_append.2 ⟨ht, ht'⟩,
    List.forall_mem_append.2 ⟨hu, hu'⟩, fun q β => ⟨?_, ?_⟩⟩
  · simp [(h q β).1, (h' q β).1]
  · have h1 := (h q β).2
    have h2 := (h' q β).2
    simp only [orderCoefficient] at h1 h2
    simp only [orderCoefficient, Pi.add_apply, HahnSeries.coeff_add, h1, h2, List.map_append,
      List.sum_append]
    ring

end Part

/-- The functionals that are given by one integral for each number of fields are regular. -/
theorem isRegularState_ofTerms (oN : Manifold.Orientation (𝓡 n) N)
    (t : ∀ k, ConfigurationTerm n N k) :
    IsRegularState (ι := ι) (aPart := aPart) oN (ofTerms oN t) := by
  intro r k c
  obtain rfl : r = [] := List.eq_nil_iff_forall_not_mem.2 fun x => x.1.2.2.elim
  simp only [orderCoefficient_ofTerms]
  refine ⟨⟨0, fun e he q β => if_neg he.ne⟩, fun e => ?_⟩
  by_cases he : e = 0
  · exact ⟨[t k], fun q β => by simp [he]⟩
  · exact ⟨[], fun q β => by simp [he]⟩

section Example

variable {m : ℕ → ℕ} {p : ∀ k, Fin k → Fin (m k)}

/-- **Fields at one point**: if two of `k` fields sit at one point, the principal part of the
integral of their product is zero. -/
theorem isPrincipalPart_iff_of_not_injective (hA : IsClopen aPart) (hp : ¬ Injective (p k))
    (b : Fin k → Bool) (i : Fin k → ι) (e : ℤ) (Φ : FieldFunction n N aPart (singleFields b i)) :
    IsPrincipalPart oN (ofTerms oN fun k => fieldsAt (p k)) [] b i e Φ ↔ Φ = 0 := by
  suffices h : IsPrincipalPart (aPart := aPart) oN (ofTerms oN fun k => fieldsAt (p k)) [] b i e 0
    from ⟨fun h' => h'.unique hA h, fun h' => h' ▸ h⟩
  refine ⟨[], if e = 0 then [fieldsAt (p k)] else [], by simp, fun u hu => ?_, fun q β =>
    ⟨by simp, ?_⟩⟩
  · obtain rfl : u = fieldsAt (p k) := by
      split_ifs at hu
      · exact List.mem_singleton.1 hu
      · exact absurd hu List.not_mem_nil
    exact hp
  · rw [orderCoefficient_ofTerms]
    split_ifs <;> simp

/-- **Fields at distinct points**: if the `k` fields sit at distinct points, the integral of their
product is its own principal part. -/
theorem isPrincipalPart_iff_of_injective (hA : IsClopen aPart) (hp : Injective (p k))
    (b : Fin k → Bool) (i : Fin k → ι) (e : ℤ) (Φ : FieldFunction n N aPart (singleFields b i)) :
    IsPrincipalPart oN (ofTerms oN fun k => fieldsAt (p k)) [] b i e Φ ↔
      Φ = orderCoefficient (ofTerms oN fun k => fieldsAt (p k)) [] (singleFields b i) e := by
  suffices h : IsPrincipalPart (aPart := aPart) oN (ofTerms oN fun k => fieldsAt (p k)) [] b i e
      (orderCoefficient (ofTerms oN fun k => fieldsAt (p k)) [] (singleFields b i) e) from
    ⟨fun h' => h'.unique hA h, fun h' => h' ▸ h⟩
  refine ⟨if e = 0 then [fieldsAt (p k)] else [], [], fun u hu => ?_, by simp, fun q β => ⟨?_, ?_⟩⟩
  · obtain rfl : u = fieldsAt (p k) := by
      split_ifs at hu
      · exact List.mem_singleton.1 hu
      · exact absurd hu List.not_mem_nil
    exact hp
  · rw [orderCoefficient_ofTerms]
    split_ifs <;> simp
  · simp

/-- The integral of the product of some fields at one point is not zero. -/
theorem orderCoefficient_onePoint_ne_zero [Nonempty N] (i : Fin (k + 1) → ι) :
    orderCoefficient (aPart := Set.univ) (ofTerms oN fun _ => fieldsAt fun _ => (0 : Fin 1)) []
      (singleFields (fun _ => true) i) 0 ≠ 0 := fun h => by
  obtain ⟨q, β, hβ⟩ := exists_value_onePoint_ne_zero oN (singleFields (fun _ => true) i)
    fun _ => rfl
  refine hβ ?_
  rw [orderCoefficient_ofTerms] at h
  exact congrFun₂ h q β

end Example

section State

variable {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}

/-- **Every state has one principal part.** -/
theorem existsUnique_isPrincipalState (hA : IsClopen aPart) (hF : IsRegularState oN F) :
    ∃! Φ, IsPrincipalState oN F Φ := by
  choose Φ hΦ hu using fun r k (b : Fin k → Bool) (i : Fin k → ι) e =>
    existsUnique_isPrincipalPart (r := r) (b := b) (i := i) (e := e) hA hF
  exact ⟨Φ, hΦ, fun Ψ hΨ => funext fun r => funext fun k => funext fun b => funext fun i =>
    funext fun e => hu r k b i e _ (hΨ r k b i e)⟩

/-- **On at most one field** it is the whole state. -/
theorem isPrincipalState_eq_orderCoefficient
    {Φ : List ((Bool × ι × ρ) × ℝ) → ∀ (k : ℕ) (b : Fin k → Bool) (i : Fin k → ι),
      ℤ → FieldFunction n N aPart (singleFields b i)} (h : IsPrincipalState oN F Φ) (hk : k ≤ 1)
    (r : List ((Bool × ι × ρ) × ℝ)) (b : Fin k → Bool) (i : Fin k → ι) (e : ℤ) :
    Φ r k b i e = orderCoefficient F r (singleFields b i) e := by
  have : Subsingleton (Fin k) := Fin.subsingleton_iff_le_one.2 hk
  funext q β
  exact isPrincipalPart_eq_orderCoefficient (h r k b i e)
    fun a a' ha => absurd (Subsingleton.elim a a') ha

open Classical in
/-- **Fields at given points**: of the integrals of the products of `k` fields, of which the field
`a` sits at the point `p k a`, the principal part has those in which no two fields sit at one
point. -/
theorem isPrincipalState_fieldsAt_iff (hA : IsClopen aPart) {m : ℕ → ℕ}
    {p : ∀ k, Fin k → Fin (m k)}
    {Φ : List ((Bool × ι × Empty) × ℝ) → ∀ (k : ℕ) (b : Fin k → Bool) (i : Fin k → ι),
      ℤ → FieldFunction n N aPart (singleFields b i)} :
    IsPrincipalState oN (ofTerms oN fun k => fieldsAt (p k)) Φ ↔
      ∀ k b i e, Φ [] k b i e = if Injective (p k) then
        orderCoefficient (ofTerms oN fun k => fieldsAt (p k)) [] (singleFields b i) e else 0 := by
  have key : ∀ k b i e, IsPrincipalPart oN (ofTerms oN fun k => fieldsAt (p k)) [] b i e
      (Φ [] k b i e) ↔ Φ [] k b i e = if Injective (p k) then
        orderCoefficient (ofTerms oN fun k => fieldsAt (p k)) [] (singleFields b i) e else 0 :=
    fun k b i e => by
      by_cases hp : Injective (p k)
      · rw [isPrincipalPart_iff_of_injective hA hp, if_pos hp]
      · rw [isPrincipalPart_iff_of_not_injective hA hp, if_neg hp]
  refine ⟨fun h k b i e => (key k b i e).1 (h [] k b i e), fun h r k b i e => ?_⟩
  obtain rfl : r = [] := List.eq_nil_iff_forall_not_mem.2 fun x _ => x.1.2.2.elim
  exact (key k b i e).2 (h k b i e)

/-- **A state without principal part** vanishes on fields without common points, and only such a
state does. -/
theorem hasNoPrincipalPart_iff (hA : IsClopen aPart) (hF : IsRegularState oN F) :
    HasNoPrincipalPart oN F ↔ ∀ (r : List ((Bool × ι × ρ) × ℝ)) (k : ℕ) (b : Fin k → Bool)
      (i : Fin k → ι) (e : ℤ) (q : Fin k → ℕ)
      (β : ∀ a, KindForms n N aPart ((singleFields b i a).inDegree (q a))),
      (∀ a a', a ≠ a' → ∀ y, (β a).1 y = 0 ∨ (β a').1 y = 0) →
        orderCoefficient F r (singleFields b i) e q β = 0 :=
  ⟨fun h r k b i e _ _ hβ => (h r k b i e).apply_of_disjoint hβ, fun h r k b i e =>
    (isPrincipalPart_zero_iff hA ((hF r k (singleFields b i)).2 e)).2 fun _ β hβ =>
      h r k b i e _ β hβ⟩

/-- **Fields with common points**: a state whose integrals all have two fields at one point has no
principal part. -/
theorem hasNoPrincipalPart_ofTerms {t : ∀ k, ConfigurationTerm n N k}
    (ht : ∀ k, (t k).weight ≠ 0 → ¬ Injective (t k).place) :
    HasNoPrincipalPart (ι := ι) (aPart := aPart) oN (ofTerms oN t) := by
  intro r k b i e
  obtain rfl : r = [] := List.eq_nil_iff_forall_not_mem.2 fun x _ => x.1.2.2.elim
  by_cases h : (t k).weight = 0
  · refine ⟨[], [], by simp, by simp, fun q β => ⟨rfl, ?_⟩⟩
    rw [orderCoefficient_ofTerms]
    simp [ConfigurationTerm.value, h]
  · refine ⟨[], if e = 0 then [t k] else [], by simp, fun u hu => ?_, fun q β => ⟨rfl, ?_⟩⟩
    · obtain rfl : u = t k := by
        split_ifs at hu
        · exact List.mem_singleton.1 hu
        · exact absurd hu List.not_mem_nil
      exact ht k h
    · rw [orderCoefficient_ofTerms]
      split_ifs <;> simp

/-- **One field**: the integral of a field over the manifold has a principal part. -/
theorem not_hasNoPrincipalPart_onePoint [Nonempty N] [Nonempty ι] :
    ¬ HasNoPrincipalPart (ι := ι) (aPart := Set.univ) oN
      (ofTerms oN fun _ => fieldsAt fun _ => (0 : Fin 1)) := fun h =>
  orderCoefficient_onePoint_ne_zero (k := 0) (fun _ => Classical.arbitrary ι)
    (isPrincipalState_eq_orderCoefficient h le_rfl [] _ _ 0).symm

end State

end FieldTheoryResults.BVBFV

end
