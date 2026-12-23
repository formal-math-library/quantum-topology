/-
The action of field automorphisms on the roots of unity, as a finite idele of the rational numbers.
-/
import Canon.Lemmas.ComplementaryLemmas.Automorphic.IdeleQuotient
import Canon.NumberTheory.Cyclotomic.Character

/-!
# The cyclotomic character with values in the finite ideles

The automorphisms of a field act on its roots of unity through the product of the groups of units of
the `p`-adic integers. This file regards this action as a homomorphism to the finite ideles of `ℚ`.

* `ComplementaryLemmas.CyclotomicIdele.exists_finset_mem`: the open subgroups of the finite ideles.
* `ComplementaryLemmas.CyclotomicIdele.cyclotomicIdele`: the homomorphism.
* `ComplementaryLemmas.CyclotomicIdele.continuous_cyclotomicIdele`: it is continuous on Galois groups.
* `ComplementaryLemmas.CyclotomicIdele.cyclotomicIdele_eq_of_comp`: it is compatible with extensions.
* `ComplementaryLemmas.CyclotomicIdele.exists_forall_cyclotomicIdele_mem`: modulo an open subgroup it
  depends only on the roots of unity of some order.
-/

open IsDedekindDomain HeightOneSpectrum
open scoped WithZero RestrictedProduct

namespace ComplementaryLemmas.CyclotomicIdele

section Units

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- The finite idele with given unit components. -/
noncomputable def unitIdele :
    (Π v : HeightOneSpectrum R, (v.adicCompletionIntegers K)ˣ) →* (FiniteAdeleRing R K)ˣ :=
  (Units.map
    { toFun x := RestrictedProduct.structureMap
        (fun v : HeightOneSpectrum R => v.adicCompletion K)
        (fun v => (v.adicCompletionIntegers K : Set (v.adicCompletion K))) Filter.cofinite x
      map_one' := rfl
      map_mul' _ _ := rfl }).comp MulEquiv.piUnits.symm.toMonoidHom

/-- The components of the finite idele with given unit components. -/
@[simp]
theorem unitIdele_apply (u : Π v : HeightOneSpectrum R, (v.adicCompletionIntegers K)ˣ)
    (v : HeightOneSpectrum R) :
    (unitIdele u : FiniteAdeleRing R K) v = (u v : v.adicCompletionIntegers K) := rfl

/-- The finite idele with given unit components is a unit at every place. -/
theorem unitIdele_mem_integralUnits (u : Π v : HeightOneSpectrum R, (v.adicCompletionIntegers K)ˣ) :
    unitIdele u ∈ integralUnits R K := fun v =>
  adicCompletionIntegers.isUnit_iff_valued_eq_one.1 (u v).isUnit

/-- The finite idele with given unit components depends continuously on them. -/
theorem continuous_unitIdele : Continuous (unitIdele (R := R) (K := K)) := by
  have h := (RestrictedProduct.isEmbedding_structureMap
    (R := fun v : HeightOneSpectrum R => v.adicCompletion K)
    (A := fun v => (v.adicCompletionIntegers K : Set (v.adicCompletion K)))
    (𝓕 := Filter.cofinite)).continuous
  exact Units.continuous_iff.2
    ⟨h.comp (continuous_pi fun v => Units.continuous_val.comp (continuous_apply v)),
      h.comp (continuous_pi fun v => Units.continuous_coe_inv.comp (continuous_apply v))⟩

/-- The finite ideles that are units at every place have unit components. -/
theorem exists_unitIdele_eq {a : (FiniteAdeleRing R K)ˣ} (ha : a ∈ integralUnits R K) :
    ∃ u, unitIdele u = a := by
  have ha' : a⁻¹ ∈ integralUnits R K := inv_mem ha
  exact ⟨fun v => ⟨⟨(a : FiniteAdeleRing R K) v, (ha v).le⟩,
    ⟨((a⁻¹ : (FiniteAdeleRing R K)ˣ) : FiniteAdeleRing R K) v, (ha' v).le⟩,
    Subtype.ext (congrArg (fun x : FiniteAdeleRing R K => x v) a.mul_inv),
    Subtype.ext (congrArg (fun x : FiniteAdeleRing R K => x v) a.inv_mul)⟩,
    Units.ext (FiniteAdeleRing.ext K fun v => rfl)⟩

/-- An open subgroup of the finite ideles contains the units that are `1` at certain finitely many
places. -/
theorem exists_finset_mem {U : Subgroup (FiniteAdeleRing R K)ˣ}
    (hU : IsOpen (U : Set (FiniteAdeleRing R K)ˣ)) :
    ∃ S : Finset (HeightOneSpectrum R), ∀ a ∈ integralUnits R K,
      (∀ v ∈ S, (a : FiniteAdeleRing R K) v = 1) → a ∈ U := by
  obtain ⟨S, V, hV, hSV⟩ := isOpen_pi_iff.1 (hU.preimage continuous_unitIdele) 1
    (by rw [Set.mem_preimage, map_one]; exact U.one_mem)
  refine ⟨S, fun a ha haS => ?_⟩
  obtain ⟨u, rfl⟩ := exists_unitIdele_eq ha
  refine hSV fun v hv => ?_
  have h1 : u v = 1 := Units.ext (Subtype.ext (haS v hv))
  exact h1 ▸ (hV v hv).2

end Units

section Character

open Rat.HeightOneSpectrum

section Padic

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R ℚ] [IsFractionRing R ℚ]
  [IsIntegralClosure R ℤ ℚ] (q : HeightOneSpectrum R)

/-- The integers in the completion of `ℚ` at a prime number `p` are the `p`-adic integers. -/
noncomputable def padicIntRingEquiv : q.adicCompletionIntegers ℚ ≃+* ℤ_[primesEquiv q] :=
  (adicCompletionIntegers.padicIntEquiv q).toAlgEquiv.toRingEquiv

/-- The inverse of the identification with the `p`-adic integers is continuous. -/
theorem continuous_padicIntRingEquiv_symm : Continuous (padicIntRingEquiv q).symm :=
  (adicCompletionIntegers.padicIntEquiv q).symm.continuous

end Padic

/-- The finite idele of `ℚ` with given `p`-adic units as components. -/
noncomputable def padicIdele :
    (Π q : HeightOneSpectrum ℤ, ℤ_[primesEquiv q]ˣ) →* (FiniteAdeleRing ℤ ℚ)ˣ :=
  unitIdele.comp <| MonoidHom.pi fun q =>
    (Units.map (padicIntRingEquiv q).symm.toMonoidHom).comp (Pi.evalMonoidHom _ q)

/-- A finite idele of `ℚ` depends continuously on its `p`-adic components. -/
theorem continuous_padicIdele : Continuous padicIdele :=
  continuous_unitIdele.comp <| continuous_pi fun q =>
    (Continuous.units_map _ (continuous_padicIntRingEquiv_symm q)).comp (continuous_apply q)

variable (L : Type*) [Field L]

/-- The action of the automorphisms of a field on its roots of unity, as a finite idele of `ℚ`. -/
noncomputable def cyclotomicIdele : (L ≃+* L) →* (FiniteAdeleRing ℤ ℚ)ˣ :=
  padicIdele.comp <| MonoidHom.pi fun q => cyclotomicCharacter L (primesEquiv q)

/-- The action on the roots of unity is continuous on Galois groups. -/
theorem continuous_cyclotomicIdele (K : Type*) [Field K] [Algebra K L] :
    Continuous ((cyclotomicIdele L).comp (MulSemiringAction.toRingAut Gal(L/K) L)) :=
  continuous_padicIdele.comp <| continuous_pi fun q =>
    cyclotomicCharacter.continuous (primesEquiv q) K L

variable {L}

/-- A unit in the `p`-adic integers is the value of the cyclotomic character if it describes the
action on the roots of unity. -/
theorem cyclotomicCharacter_eq {p : ℕ} [Fact p.Prime] [∀ i, HasEnoughRootsOfUnity L (p ^ i)]
    {σ : L ≃+* L} {z : ℤ_[p]}
    (h : ∀ n, ∀ t : L, t ^ p ^ n = 1 → σ t = t ^ (PadicInt.toZModPow n z).val) :
    (cyclotomicCharacter L p σ : ℤ_[p]) = z := by
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  rw [cyclotomicCharacter.toZModPow]
  refine (modularCyclotomicCharacter.unique L _ σ fun t ht => h n t ?_).symm
  rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).1 ht, Units.val_one]

/-- An automorphism that raises the roots of unity of `p`-power order to the power `m` has the
component `m` at `p`. -/
theorem cyclotomicIdele_apply_eq_natCast (q : HeightOneSpectrum ℤ)
    [∀ i, HasEnoughRootsOfUnity L ((primesEquiv q : ℕ) ^ i)] {σ : L ≃+* L} {m : ℕ}
    (h : ∀ n, ∀ t : L, t ^ (primesEquiv q : ℕ) ^ n = 1 → σ t = t ^ m) :
    (cyclotomicIdele L σ : FiniteAdeleRing ℤ ℚ) q = m := by
  have h1 : (cyclotomicCharacter L (primesEquiv q) σ : ℤ_[primesEquiv q]) = m :=
    cyclotomicCharacter_eq fun n t ht => by
      rw [h n t ht, map_natCast, ZMod.val_natCast, ← pow_eq_pow_mod m ht]
  have h2 : ((padicIntRingEquiv q).symm (cyclotomicCharacter L (primesEquiv q) σ :
      ℤ_[primesEquiv q]) : q.adicCompletion ℚ) = m := by
    rw [h1, map_natCast]
    rfl
  exact h2

/-- The idele of an automorphism depends only on the action on a subfield with all roots of
unity. -/
theorem cyclotomicIdele_eq_of_comp {L' : Type*} [Field L'] (ι : L →+* L')
    [∀ (q : HeightOneSpectrum ℤ) n, HasEnoughRootsOfUnity L ((primesEquiv q : ℕ) ^ n)]
    [∀ (q : HeightOneSpectrum ℤ) n, HasEnoughRootsOfUnity L' ((primesEquiv q : ℕ) ^ n)]
    {σ : L' ≃+* L'} {τ : L ≃+* L} (h : ∀ x, σ (ι x) = ι (τ x)) :
    cyclotomicIdele L' σ = cyclotomicIdele L τ := by
  refine congrArg padicIdele (funext fun q => ?_)
  change cyclotomicCharacter L' (primesEquiv q) σ = cyclotomicCharacter L (primesEquiv q) τ
  refine Units.ext (cyclotomicCharacter_eq fun n t ht => ?_)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot L ((primesEquiv q : ℕ) ^ n)
  obtain ⟨i, -, rfl⟩ := (hζ.map_of_injective ι.injective).eq_pow_of_pow_eq_one ht
  rw [← map_pow, h, cyclotomicCharacter.spec (primesEquiv q) τ (ζ ^ i) (n := n), map_pow ι]
  rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

/-- The finite ideles of `ℚ` that are units at every prime have `p`-adic units as components. -/
theorem exists_padicIdele_eq {a : (FiniteAdeleRing ℤ ℚ)ˣ} (ha : a ∈ integralUnits ℤ ℚ) :
    ∃ u, padicIdele u = a := by
  obtain ⟨u, rfl⟩ := exists_unitIdele_eq ha
  refine ⟨fun q => Units.map (padicIntRingEquiv q).toMonoidHom (u q), ?_⟩
  refine congrArg unitIdele (funext fun q => Units.ext ?_)
  exact (padicIntRingEquiv q).symm_apply_apply (u q)

/-- A neighbourhood of `1` in the `p`-adic units contains the units that are `1` modulo some power
of `p`. -/
theorem exists_toZModPow_mem {p : ℕ} [Fact p.Prime] {V : Set ℤ_[p]ˣ} (hV : V ∈ nhds 1) :
    ∃ n, ∀ u : ℤ_[p]ˣ, PadicInt.toZModPow n (u : ℤ_[p]) = 1 → u ∈ V := by
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 (Units.isOpenEmbedding_val.image_mem_nhds.2 hV)
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
  refine ⟨n, fun u hu => ?_⟩
  have h1 : (u : ℤ_[p]) ∈ Metric.ball ((1 : ℤ_[p]ˣ) : ℤ_[p]) ε := by
    rw [mem_ball_iff_norm, Units.val_one]
    refine ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).2 ?_).trans_lt hn
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, hu, map_one, sub_self]
  obtain ⟨v, hv, hvu⟩ := hεV h1
  rwa [← Units.ext hvu]

/-- An open subgroup of the finite ideles of `ℚ` contains the units that are `1` modulo certain
prime powers. -/
theorem exists_forall_padicIdele_mem {U : Subgroup (FiniteAdeleRing ℤ ℚ)ˣ}
    (hU : IsOpen (U : Set (FiniteAdeleRing ℤ ℚ)ˣ)) :
    ∃ (S : Finset (HeightOneSpectrum ℤ)) (n : HeightOneSpectrum ℤ → ℕ),
      ∀ u, (∀ q ∈ S, PadicInt.toZModPow (n q) (u q : ℤ_[primesEquiv q]) = 1) →
        padicIdele u ∈ U := by
  obtain ⟨S, V, hV, hSV⟩ := isOpen_pi_iff.1 (hU.preimage continuous_padicIdele) 1
    (by rw [Set.mem_preimage, map_one]; exact U.one_mem)
  choose! n hn using fun q (hq : q ∈ S) => exists_toZModPow_mem ((hV q hq).1.mem_nhds (hV q hq).2)
  exact ⟨S, n, fun u hu => hSV fun q hq => hn q hq (u q) (hu q hq)⟩

/-- The cyclotomic character modulo a power of `p` of an automorphism that raises the roots of unity
to the power `m`. -/
theorem toZModPow_cyclotomicCharacter {p : ℕ} [Fact p.Prime] [∀ i, HasEnoughRootsOfUnity L (p ^ i)]
    {σ : L ≃+* L} {n m : ℕ} (h : ∀ t : L, t ^ p ^ n = 1 → σ t = t ^ m) :
    PadicInt.toZModPow n (cyclotomicCharacter L p σ : ℤ_[p]) = m := by
  rw [cyclotomicCharacter.toZModPow]
  refine (modularCyclotomicCharacter.unique L _ σ fun t ht => ?_).symm
  have ht' : (t : L) ^ p ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).1 ht, Units.val_one]
  rw [h t ht', ZMod.val_natCast, ← pow_eq_pow_mod m ht']

/-- The automorphisms that fix the roots of unity of some order have their ideles in a given open
subgroup. -/
theorem exists_forall_cyclotomicIdele_mem
    [∀ (q : HeightOneSpectrum ℤ) n, HasEnoughRootsOfUnity L ((primesEquiv q : ℕ) ^ n)]
    {U : Subgroup (FiniteAdeleRing ℤ ℚ)ˣ} (hU : IsOpen (U : Set (FiniteAdeleRing ℤ ℚ)ˣ)) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ σ : L ≃+* L, (∀ ζ : L, ζ ^ N = 1 → σ ζ = ζ) → cyclotomicIdele L σ ∈ U := by
  obtain ⟨S, n, hS⟩ := exists_forall_padicIdele_mem hU
  refine ⟨∏ q ∈ S, (primesEquiv q : ℕ) ^ n q, Finset.prod_ne_zero_iff.2 fun q _ =>
    pow_ne_zero _ (primesEquiv q).2.ne_zero, fun σ hσ => hS _ fun q hq => ?_⟩
  refine (toZModPow_cyclotomicCharacter (m := 1) fun t ht => ?_).trans Nat.cast_one
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun q => (primesEquiv q : ℕ) ^ n q) hq
  rw [pow_one, hσ t (by rw [hk, pow_mul, ht, one_pow])]

end Character

end ComplementaryLemmas.CyclotomicIdele
