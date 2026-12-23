/-
The invariant signatures of the square of the triangulated Fermat surface.
-/
import Canon.Lemmas.CassonGordon.CyclicSurface.Signature
import Canon.Lemmas.CassonGordon.Signature.FixedPart
import Canon.Lemmas.Knot.CassonGordon.LensDefect

/-!
# The invariant signatures of the square of the Fermat surface

The reflection in the classes fixed by a subgroup has the values `-1` at the characters killing
the subgroup and `1` at the others.  So the signature on these classes sums the products of
eigen-signatures over such characters; for the weights `(1, 2)` these are the sawtooth sums.

## Main results

* `Knot.CassonGordon.SquareSurface.exists_signatureOn_fixedPart`.
* `Knot.CassonGordon.SquareSurface.exists_signatureOn_fixedPart_two`: the sawtooth sums.
-/

open Set Function AlgebraicTopology Finset
open scoped unitInterval

noncomputable section

namespace Knot.CassonGordon.SquareSurface

open CyclicSurface

variable {N : ℕ} [NeZero N] {b : ZMod N}

/-- A cocycle has a primitive near a pair of last vertices. -/
theorem exists_primitive_cornerStar (x y : ZMod N) {k : ℕ}
    {φ : singularCochain (CyclicSurface N × CyclicSurface N) ℚ (k + 1)}
    (hφ : singularCoboundary ℚ (CyclicSurface N × CyclicSurface N) ℚ (k + 1) φ = 0) :
    ∃ a, IsVanishingOn (φ - singularCoboundary ℚ (CyclicSurface N × CyclicSurface N) ℚ k a)
      (star 2 x ×ˢ star 2 y) := by
  obtain ⟨t, ht⟩ := exists_star_eq_face 2 x
  obtain ⟨u, hu⟩ := exists_star_eq_face 2 y
  rw [ht, hu]
  obtain ⟨H, hH⟩ := exists_contraction {2} (Finset.singleton_nonempty 2) t
  obtain ⟨K, hK⟩ := exists_contraction {2} (Finset.singleton_nonempty 2) u
  let S : Set (CyclicSurface N × CyclicSurface N) :=
    face {2} t.vertex ×ˢ face {2} u.vertex
  let i : C(PUnit, ↥S) := ContinuousMap.const _
    ⟨(faceCentre {2} (Finset.singleton_nonempty 2) t,
      faceCentre {2} (Finset.singleton_nonempty 2) u), faceCentre_mem {2} (Finset.singleton_nonempty 2) t,
      faceCentre_mem {2} (Finset.singleton_nonempty 2) u⟩
  let G : C(I × ↥S, ↥S) :=
    ⟨fun z => ⟨((H (z.1, ⟨z.2.1.1, z.2.2.1⟩) : CyclicSurface N),
      (K (z.1, ⟨z.2.1.2, z.2.2.2⟩) : CyclicSurface N)),
      (H (z.1, ⟨z.2.1.1, z.2.2.1⟩)).2, (K (z.1, ⟨z.2.1.2, z.2.2.2⟩)).2⟩, by fun_prop⟩
  have hhom : (i.comp (ContinuousMap.const _ PUnit.unit)).Homotopic (ContinuousMap.id ↥S) :=
    ⟨(⟨G, fun z => Subtype.ext (Prod.ext (congrArg Subtype.val (hH ⟨z.1.1, z.2.1⟩).1)
        (congrArg Subtype.val (hK ⟨z.1.2, z.2.2⟩).1)),
      fun z => Subtype.ext (Prod.ext (hH ⟨z.1.1, z.2.1⟩).2 (hK ⟨z.1.2, z.2.2⟩).2)⟩ :
        ContinuousMap.Homotopy _ _).symm⟩
  have hz : singularCochainMap ℚ ℚ (k + 1) ((subsetInclusion S).comp i) φ ∈
      singularCocyclesB ℚ PUnit ℚ (k + 1) := by
    rw [mem_singularCocycles_iff, ← singularCochainMap_singularCoboundary, hφ, map_zero]
  obtain ⟨c, hc⟩ := mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_zero_iff.1
    ((subsingleton_singularCohomology_of_subsingleton (R := ℚ) (X := PUnit) (A := ℚ)
      k.succ_ne_zero).elim (Submodule.Quotient.mk ⟨_, hz⟩) 0))
  exact exists_primitive_of_homotopy i _ hhom (by rw [hφ]; exact isVanishingOn_zero _ _) hc.symm

variable [Fact (1 < N)]

omit [Fact (1 < N)] in
/-- A set covering the surface with the stars of the fixed points supports every class. -/
theorem classesIn_eq_top_of_cover (m : ℕ) {W : Set (SquareSurface N b)}
    (hW : ∀ p ∉ W, ∃ x y : ZMod N, p ∈ (star 2 x ×ˢ star 2 y : Set (SquareSurface N b))) :
    classesIn W (m + 1) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨φ, hφ, rfl⟩ := exists_cocycleClass_eq z
  let s : ZMod N × ZMod N → Set (SquareSurface N b) := fun q => star 2 q.1 ×ˢ star 2 q.2
  have hso : ∀ q, IsOpen (s q) := fun q => (isOpen_star 2 q.1).prod (isOpen_star 2 q.2)
  have hsd : Pairwise (onFun Disjoint s) := fun q q' hne => Set.disjoint_left.2 fun p hp hp' => by
    rcases ne_or_eq q.1 q'.1 with h | h
    · exact Set.disjoint_left.1 (disjoint_star 2 h) hp.1 hp'.1
    · exact Set.disjoint_left.1 (disjoint_star 2 fun e => hne (Prod.ext h e)) hp.2 hp'.2
  have h0 := mem_singularCocycles_iff.1 hφ
  obtain ⟨c, hc⟩ := exists_primitive_iUnion (s := s) hso hsd
    (by rw [h0]; exact isVanishingOn_zero _ _) fun q => exists_primitive_cornerStar q.1 q.2 h0
  have hsupp : φ - singularCoboundary ℚ (SquareSurface N b) ℚ m c ∈
      compactSupportCocycles W (m + 1) := by
    refine ⟨⟨(⋃ q, s q)ᶜ, (isOpen_iUnion hso).isClosed_compl.isCompact, fun p hp => ?_,
      by rwa [compl_compl]⟩, ?_⟩
    · by_contra hpW
      obtain ⟨x, y, hxy⟩ := hW p hpW
      exact hp (mem_iUnion.2 ⟨(x, y), hxy⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, singularCoboundary_sq_apply, h0, sub_zero]
  have hmem := mk_mem_classesIn hsupp
  convert hmem using 1
  refine (Submodule.Quotient.eq _).2 ?_
  change φ - (φ - singularCoboundary ℚ (SquareSurface N b) ℚ m c) ∈
    singularCoboundariesB ℚ (SquareSurface N b) ℚ (m + 1)
  rw [sub_sub_cancel]
  exact mem_singularCoboundaries_succ_iff.2 ⟨c, rfl⟩

omit [Fact (1 < N)] in
/-- The unit weight has all values one. -/
theorem characterValue_one (t : ZMod N) :
    characterValue (1 : MonoidAlgebra ℚ (Multiplicative (ZMod N))) t = 1 := by
  classical
  simp [characterValue, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    apply_ite (Rat.cast : ℚ → ℝ), ite_mul]

omit [Fact (1 < N)] in
open Classical in
/-- The values of the reflection in the classes fixed by a subgroup. -/
theorem characterValue_subgroupReflection (H : Subgroup (Multiplicative (ZMod N))) [Fintype H]
    (t : ZMod N) :
    characterValue (MonoidAlgebra.subgroupReflection H) t =
      if ∀ h ∈ H, t * h.toAdd = 0 then -1 else 1 := by
  have hval : characterValue (MonoidAlgebra.subgroupReflection H) t = 1 -
      2 * ((Nat.card H : ℝ)⁻¹ *
        (∑ h : H, ZMod.stdAddChar (t * Multiplicative.toAdd (h : Multiplicative (ZMod N)))).re) := by
    simp only [characterValue, MonoidAlgebra.subgroupReflection, MonoidAlgebra.subgroupAverage,
      MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_sum,
      Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
      MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply, smul_eq_mul,
      Rat.cast_sub, Rat.cast_mul, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
      apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, sub_mul,
      Finset.sum_sub_distrib, Complex.re_sum, Finset.mul_sum, Finset.sum_mul, ite_mul, one_mul,
      zero_mul]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    simp only [toAdd_one, mul_zero, AddChar.map_zero_eq_one, Complex.one_re]
    rw [Finset.sum_comm]
    refine congrArg (1 - ·) (Finset.sum_congr rfl fun h _ => ?_)
    rw [Finset.sum_eq_single (h : Multiplicative (ZMod N))
      (fun g _ hg => by simp [hg.symm]) (fun hh => absurd (Finset.mem_univ _) hh)]
    simp [mul_assoc]
  rw [hval]
  split_ifs with ht
  · have h1 : ∀ h : H, ZMod.stdAddChar
        (t * Multiplicative.toAdd (h : Multiplicative (ZMod N))) = 1 := fun h => by
      rw [ht _ h.2, AddChar.map_zero_eq_one]
    simp [h1]
    norm_num
  · obtain ⟨a, ha, hat⟩ : ∃ a ∈ H, t * Multiplicative.toAdd a ≠ 0 := by
      by_contra h
      exact ht fun a ha => not_not.1 fun e => h ⟨a, ha, e⟩
    have hne : ZMod.stdAddChar (t * Multiplicative.toAdd a) ≠ 1 := fun e =>
      hat (ZMod.injective_stdAddChar (e.trans (AddChar.map_zero_eq_one _).symm))
    have he : ZMod.stdAddChar (t * Multiplicative.toAdd a) *
        (∑ h : H, ZMod.stdAddChar (t * Multiplicative.toAdd (h : Multiplicative (ZMod N)))) =
        ∑ h : H, ZMod.stdAddChar (t * Multiplicative.toAdd (h : Multiplicative (ZMod N))) := by
      rw [Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft ⟨a, ha⟩) _ _ fun h => by
        rw [← AddChar.map_add_eq_mul, ← mul_add]
        rfl
    have hS : (∑ h : H,
        ZMod.stdAddChar (t * Multiplicative.toAdd (h : Multiplicative (ZMod N)))) = 0 := by
      by_contra h
      exact hne ((mul_eq_right₀ h).1 he)
    rw [hS]
    simp

open Classical in
/-- **The signatures on the classes fixed by the subgroups.** -/
theorem exists_signatureOn_fixedPart :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ (H : Subgroup (Multiplicative (ZMod N))) [Fintype H],
      (Oriented.selfPairing (isOrientation_chainOrientation (N := N) (b := b))
          (rfl : 2 + 2 = 4)).signatureOn
        (LinearMap.BilinForm.fixedPart H
          (cohomologyRep (Multiplicative (ZMod N)) (SquareSurface N b) 2)) =
      ε * ∑ i, ∑ i', if ∀ h ∈ H, (i + b * i') * h.toAdd = 0 then
        eigenSignature i * eigenSignature i' else 0 := by
  obtain ⟨ε, hε, hw⟩ := exists_signatureOn_weighted (N := N) (b := b)
  refine ⟨ε, hε, fun H _ => ?_⟩
  set hO := isOrientation_chainOrientation (N := N) (b := b)
  have : FiniteDimensional ℚ (singularCohomologyB ℚ (SquareSurface N b) ℚ 2) :=
    Oriented.finiteDimensional_middle hO (by norm_num) (rfl : 2 + 2 = 4)
  have h1 := hw 1 (by simp [MonoidAlgebra.one_def])
  have h2 := hw _ (MonoidAlgebra.mapDomain_inv_subgroupReflection H)
  rw [LinearMap.BilinForm.weighted_one] at h1
  rw [LinearMap.BilinForm.signatureOn_weighted_reflection H
    (Oriented.selfPairing_isSymm hO (rfl : 2 + 2 = 4) (by decide))
    fun g x y => Oriented.selfPairing_cohomologyRep hO smul_mapsOrientation rfl g x y, h1] at h2
  simp only [characterValue_one, characterValue_subgroupReflection, apply_ite SignType.sign,
    sign_one, Left.sign_neg, SignType.coe_one, one_mul, apply_ite (fun s : SignType => (s : ℤ)),
    SignType.coe_neg, ite_mul, neg_one_mul] at h2
  have hsplit : ∀ i i' : ZMod N, (if ∀ h ∈ H, (i + b * i') * h.toAdd = 0 then
      -(eigenSignature i * eigenSignature i') else eigenSignature i * eigenSignature i') =
      eigenSignature i * eigenSignature i' - 2 * if ∀ h ∈ H, (i + b * i') * h.toAdd = 0 then
        eigenSignature i * eigenSignature i' else 0 := fun i i' => by
    split_ifs <;> ring
  simp only [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub] at h2
  linarith

omit [Fact (1 < N)] in
/-- The eigen-signature is minus the sawtooth. -/
theorem sawtooth_intCast (x : ℤ) :
    Knot.LensDefect.sawtooth N x = -eigenSignature (x : ZMod N) := by
  have hv : ((x : ZMod N).val : ℤ) = x % N := ZMod.val_intCast x
  have h0 : (x : ZMod N) = 0 ↔ x % N = 0 := by
    rw [← ZMod.val_eq_zero, ← hv]
    omega
  rw [LensDefect.sawtooth, eigenSignature]
  simp only [h0, hv]
  split_ifs <;> ring

omit [Fact (1 < N)] in
/-- The sawtooth sum is the convolution of the eigen-signatures. -/
theorem sawtoothSum_val (s : ZMod N) :
    Knot.LensDefect.sawtoothSum N s.val =
      ∑ i : ZMod N, eigenSignature i * eigenSignature (s - 2 * i) := by
  have h0 : eigenSignature (0 : ZMod N) = 0 := if_pos rfl
  rw [← Finset.sum_erase _ (a := (0 : ZMod N)) (f := fun i => eigenSignature i *
    eigenSignature (s - 2 * i)) (by rw [h0, zero_mul])]
  refine Finset.sum_nbij' (fun l => ((l : ℤ) : ZMod N)) (fun i => (i.val : ℤ)) (fun l hl => ?_)
    (fun i hi => ?_) (fun l hl => ?_) (fun i _ => ?_) fun l _ => ?_
  · rw [Finset.mem_Ico] at hl
    refine Finset.mem_erase.2 ⟨fun e => ?_, Finset.mem_univ _⟩
    have := ZMod.val_intCast (n := N) l
    rw [e, ZMod.val_zero, Int.emod_eq_of_lt (by omega) hl.2] at this
    omega
  · rw [Finset.mem_Ico]
    have := ZMod.val_lt i
    have := (ZMod.val_ne_zero i).2 (Finset.ne_of_mem_erase hi)
    omega
  · rw [Finset.mem_Ico] at hl
    rw [ZMod.val_intCast, Int.emod_eq_of_lt (by omega) hl.2]
  · simp
  · rw [sawtooth_intCast, sawtooth_intCast, neg_mul_neg]
    push_cast
    rw [ZMod.natCast_zmod_val]

open Classical in
/-- **For the weights `(1, 2)` the sawtooth sums.** -/
theorem exists_signatureOn_fixedPart_two :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ (H : Subgroup (Multiplicative (ZMod N))) [Fintype H],
      (Oriented.selfPairing (isOrientation_chainOrientation (N := N) (b := 2))
          (rfl : 2 + 2 = 4)).signatureOn
        (LinearMap.BilinForm.fixedPart H
          (cohomologyRep (Multiplicative (ZMod N)) (SquareSurface N 2) 2)) =
      ε * ∑ s ∈ univ.filter (fun s : ZMod N => ∀ h ∈ H, s * h.toAdd = 0),
        Knot.LensDefect.sawtoothSum N s.val := by
  obtain ⟨ε, hε, h⟩ := exists_signatureOn_fixedPart (N := N) (b := 2)
  refine ⟨ε, hε, fun H _ => (h H).trans (congrArg (ε * ·) ?_)⟩
  have hr : ∀ s : ZMod N, (if ∀ h ∈ H, s * h.toAdd = 0 then
      ∑ i : ZMod N, eigenSignature i * eigenSignature (s - 2 * i) else 0) =
      ∑ i : ZMod N, if ∀ h ∈ H, s * h.toAdd = 0 then
        eigenSignature i * eigenSignature (s - 2 * i) else 0 := fun s => by
    split_ifs <;> simp
  simp only [Finset.sum_filter, sawtoothSum_val, hr]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ => ?_
  exact Fintype.sum_equiv (Equiv.addRight (2 * i')) _ _ fun i => by
    simp only [Equiv.coe_addRight, add_sub_cancel_right, mul_comm (eigenSignature i)]

end Knot.CassonGordon.SquareSurface
