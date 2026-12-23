import Canon.Lemmas.ComplementaryLemmas.Automorphic.IdeleQuotient
import Canon.Lemmas.ComplementaryLemmas.Automorphic.NormComparison
import Canon.Lemmas.ComplementaryLemmas.QuotientHaar.Product
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.GroupTheory.FiniteAbelian.Duality

/-!
# Characters of the idèle classes of the rational numbers

The idèles `ℝˣ × (𝔸ᶠ)ˣ` of `ℚ` are the topological product of `ℚˣ ℝ_{>0}` and the compact group of
the idèles that are `1` at the real place and units at every prime. So some non-trivial character of
the idèles is trivial on `ℚˣ ℝ_{>0}`.

## Main results

* `ComplementaryLemmas.isCompl_principalIdeles`: the decomposition of the idèles of `ℚ`.
* `ComplementaryLemmas.exists_ideleCharacter_ne_one`: a non-trivial character of the idèle classes.
-/

open IsDedekindDomain

noncomputable section

namespace ComplementaryLemmas

/-- The subgroup `ℚˣ ℝ_{>0}` of the idèles of `ℚ`. -/
abbrev principalIdeles : Subgroup (ℝˣ × (FiniteAdeleRing ℤ ℚ)ˣ) :=
  rationalIdeles ⊔ (Units.posSubgroup ℝ).prod ⊥

/-- The finite idèles of `ℚ` are a Hausdorff group. -/
instance t2Space_finiteIdele_rat : T2Space (FiniteAdeleRing ℤ ℚ)ˣ := by
  have : T2Space (FiniteAdeleRing ℤ ℚ) := inferInstanceAs (T2Space
    (RestrictedProduct (fun v : HeightOneSpectrum ℤ => v.adicCompletion ℚ)
      (fun v => v.adicCompletionIntegers ℚ) Filter.cofinite))
  infer_instance

/-- The finite idèles of `ℚ` are a locally compact group. -/
instance locallyCompactSpace_finiteIdele_rat : LocallyCompactSpace (FiniteAdeleRing ℤ ℚ)ˣ := by
  obtain ⟨L, hL⟩ := compactOpenBasis_finiteIdele_rat.ex_mem
  exact hL.2.locallyCompactSpace_of_mem_nhds_of_group (hL.1.mem_nhds L.one_mem)

/-- The elements of `ℚˣ ℝ_{>0}`. -/
theorem mem_principalIdeles {x : ℝˣ × (FiniteAdeleRing ℤ ℚ)ˣ} : x ∈ principalIdeles ↔
    ∃ q : ℚˣ, ∃ r ∈ Units.posSubgroup ℝ, (Units.map (algebraMap ℚ ℝ : ℚ →* ℝ) q * r,
      FiniteAdeleRing.unitEmbedding ℤ ℚ q) = x := by
  rw [Subgroup.mem_sup]
  constructor
  · rintro ⟨_, ⟨q, rfl⟩, ⟨r, s⟩, ⟨hr, hs⟩, rfl⟩
    obtain rfl : s = 1 := hs
    exact ⟨q, r, hr, Prod.ext rfl (mul_one _).symm⟩
  · rintro ⟨q, r, hr, rfl⟩
    exact ⟨_, ⟨q, rfl⟩, (r, 1), ⟨hr, rfl⟩, Prod.ext rfl (mul_one _)⟩

/-- A rational number that is a unit at every prime is `1` or `-1`. -/
theorem rat_eq_one_or_neg_one {q : ℚˣ}
    (h : ∀ v : HeightOneSpectrum ℤ, v.valuation ℚ (q : ℚ) = 1) : q = 1 ∨ q = -1 := by
  obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one ℚ (q : ℚ) fun v => (h v).le
  obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one ℚ ((q⁻¹ : ℚˣ) : ℚ)
    fun v => by rw [Units.val_inv_eq_inv_val, map_inv₀, h v, inv_one]
  have hab : a * b = 1 := by
    have h1 : (a : ℚ) * b = 1 := (congrArg₂ (· * ·) ha hb).trans q.mul_inv
    exact_mod_cast h1
  refine (Int.eq_one_or_neg_one_of_mul_eq_one hab).imp (fun h1 => ?_) fun h1 => ?_ <;>
    · rw [← Units.val_inj, ← ha, h1]
      simp

/-- The group `ℚˣ ℝ_{>0}` is `σ`-compact. -/
instance sigmaCompactSpace_principalIdeles : SigmaCompactSpace principalIdeles := by
  have h1 : IsClosed (Units.posSubgroup ℝ : Set ℝˣ) := by
    have h : (Units.posSubgroup ℝ : Set ℝˣ) = Units.val ⁻¹' Set.Ici 0 :=
      Set.ext fun u => u.ne_zero.symm.le_iff_lt.symm
    exact h ▸ isClosed_Ici.preimage Units.continuous_val
  have h2 : SigmaCompactSpace ℝˣ := sigmaCompactSpace_units
  have h3 : SigmaCompactSpace (Units.posSubgroup ℝ) :=
    h1.isClosedEmbedding_subtypeVal.sigmaCompactSpace
  refine isSigmaCompact_iff_sigmaCompactSpace.1 ?_
  let f : ℚˣ → Units.posSubgroup ℝ → ℝˣ × (FiniteAdeleRing ℤ ℚ)ˣ := fun q r =>
    (Units.map (algebraMap ℚ ℝ : ℚ →* ℝ) q * r, FiniteAdeleRing.unitEmbedding ℤ ℚ q)
  have h4 : (principalIdeles : Set (ℝˣ × (FiniteAdeleRing ℤ ℚ)ˣ)) = ⋃ q, Set.range (f q) := by
    ext x
    rw [SetLike.mem_coe, mem_principalIdeles, Set.mem_iUnion]
    exact exists_congr fun q => ⟨fun ⟨r, hr, h⟩ => ⟨⟨r, hr⟩, h⟩, fun ⟨r, h⟩ => ⟨r, r.2, h⟩⟩
  have h5 : Countable ℚˣ := Units.val_injective.countable
  rw [h4]
  exact isSigmaCompact_iUnion _ fun q => isSigmaCompact_range (by fun_prop)

/-- Every idèle of `ℚ` is uniquely the product of an element of `ℚˣ ℝ_{>0}` and an idèle that is `1`
at the real place and a unit at every prime. -/
theorem isCompl_principalIdeles : IsCompl principalIdeles integralIdeles := by
  refine ⟨Subgroup.disjoint_def.2 fun {x} hx hx' => ?_, codisjoint_iff.2 rationalIdeles_sup_sup⟩
  obtain ⟨q, r, hr, rfl⟩ := mem_principalIdeles.1 hx
  have h1 : Units.map (algebraMap ℚ ℝ : ℚ →* ℝ) q * r = 1 := hx'.1
  have h2 : ∀ v : HeightOneSpectrum ℤ, v.valuation ℚ (q : ℚ) = 1 := fun v =>
    (v.valuedAdicCompletion_eq_valuation' (q : ℚ)).symm.trans (hx'.2 v)
  rcases rat_eq_one_or_neg_one h2 with rfl | rfl
  · exact Prod.ext h1 (map_one _)
  · have h3 : -(r : ℝ) = 1 := by simpa using congrArg Units.val h1
    have h4 : 0 < (r : ℝ) := hr
    linarith

/-- A non-trivial compact totally disconnected commutative group has a non-trivial character. -/
theorem exists_character_ne_one {C : Type*} [CommGroup C] [TopologicalSpace C]
    [IsTopologicalGroup C] [CompactSpace C] [TotallyDisconnectedSpace C] {c : C} (hc : c ≠ 1) :
    ∃ χ : C →* Circle, Continuous χ ∧ χ c ≠ 1 := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := c)) hc.symm
  have hNo : IsOpen (N.toSubgroup : Set C) := N.isOpen'
  have : Finite (C ⧸ N.toSubgroup) := N.toSubgroup.quotient_finite_of_isOpen hNo
  have : DiscreteTopology (C ⧸ N.toSubgroup) := QuotientGroup.discreteTopology hNo
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (C ⧸ N.toSubgroup)
    Circle (a := QuotientGroup.mk c) fun h => hN ((QuotientGroup.eq_one_iff c).1 h) rfl
  refine ⟨(Units.coeHom Circle).comp (φ.comp (QuotientGroup.mk' N.toSubgroup)),
    (continuous_of_discreteTopology (f := fun x => (φ x : Circle))).comp
      QuotientGroup.continuous_mk, fun h => hφ (Units.ext h)⟩

/-- In the finite idèles of `ℚ` the element `-1` is not `1`. -/
theorem finiteIdele_neg_one_ne_one : (-1 : (FiniteAdeleRing ℤ ℚ)ˣ) ≠ 1 := fun h => by
  let v : HeightOneSpectrum ℤ := Rat.HeightOneSpectrum.primesEquiv.symm ⟨2, Nat.prime_two⟩
  have h1 : (-1 : v.adicCompletion ℚ) = 1 :=
    congrArg (fun x : (FiniteAdeleRing ℤ ℚ)ˣ => (x : FiniteAdeleRing ℤ ℚ) v) h
  have : CharZero (v.adicCompletion ℚ) := algebraRat.charZero _
  exact one_ne_zero (neg_eq_self.1 h1)

/-- There is a non-trivial character of the idèles of `ℚ` that is trivial on `ℚˣ ℝ_{>0}`. -/
theorem exists_ideleCharacter_ne_one : ∃ χ : ℝˣ × (FiniteAdeleRing ℤ ℚ)ˣ →* Circle,
    Continuous χ ∧ (∀ s ∈ principalIdeles, χ s = 1) ∧ χ ≠ 1 := by
  have hi : Function.Injective fun x : integralIdeles => x.1.2 := fun x y h =>
    Subtype.ext (Prod.ext (x.2.1.trans y.2.1.symm) h)
  have : TotallyDisconnectedSpace integralIdeles := ⟨isTotallyDisconnected_of_image
    (continuous_snd.comp continuous_subtype_val).continuousOn hi
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  let c : integralIdeles := ⟨(1, -1), rfl, fun v => (Valuation.map_neg _ _).trans (map_one _)⟩
  obtain ⟨χ, hχ, hc⟩ := exists_character_ne_one (c := c) fun h =>
    finiteIdele_neg_one_ne_one (congrArg (fun x : integralIdeles => x.1.2) h)
  let e := productEquiv isCompl_principalIdeles
  refine ⟨(χ.comp (MonoidHom.snd _ _)).comp e.symm.toMulEquiv.toMonoidHom,
    (hχ.comp continuous_snd).comp e.symm.continuous, fun s hs => ?_, fun h => hc ?_⟩
  · have h1 : e.symm s = (⟨s, hs⟩, 1) := e.toEquiv.symm_apply_eq.2 (mul_one s).symm
    exact (congrArg (fun p => χ p.2) h1).trans (map_one χ)
  · have h1 := DFunLike.congr_fun h (e (1, c))
    exact (congrArg (fun p => χ p.2) (e.toEquiv.symm_apply_apply (1, c))).symm.trans h1

end ComplementaryLemmas
