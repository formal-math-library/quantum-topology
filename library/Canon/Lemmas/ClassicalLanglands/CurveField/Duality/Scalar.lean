/-
Every functional on the adeles killing a divisor and the diagonal is a differential.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Residue.Theorem
import Canon.Lemmas.ClassicalLanglands.CurveField.RiemannRoch
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Functionals on the adeles of the field

A differential gives a functional on the adeles by the sum of the residues; it kills the diagonal
and the bounded adeles of some divisor.  Conversely such functionals form a line over the field:
for a divisor of very negative degree the first cohomology is too small to hold two independent
ones multiplied by all sections of a large positive divisor.

## Main definitions

* `CurveField.mulAdele`, `CurveField.principalAdeles`, `CurveField.residuePairing`.

## Main results

* `CurveField.exists_residuePairing_eq`, `CurveField.residuePairing_injective`.
-/

open AlgebraicSet KaehlerDifferential Module

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]

/-- The adeles are stable under the field. -/
theorem smul_mem_adeles_regular (f : K) {a : Place k K → K}
    (ha : a ∈ adeles (regular : Place k K → Submodule k K)) :
    f • a ∈ adeles (regular : Place k K → Submodule k K) :=
  ((finite_setOf_notMem f).union ha).subset fun x hx => by
    by_contra h
    exact hx (mem_regular.2 (mul_mem (not_not.1 fun h' => h (Or.inl h'))
      (mem_regular.1 (not_not.1 fun h' => h (Or.inr h')))))

/-- Multiplication of adeles by elements of the field. -/
def mulAdele : K →ₗ[k] adeles (regular : Place k K → Submodule k K) →ₗ[k]
    adeles (regular : Place k K → Submodule k K) :=
  LinearMap.mk₂ k (fun f a => ⟨f • a.1, smul_mem_adeles_regular f a.2⟩)
    (fun f g a => Subtype.ext (add_smul f g a.1))
    (fun c f a => Subtype.ext (smul_assoc c f a.1))
    (fun f a b => Subtype.ext (smul_add f a.1 b.1))
    (fun c f a => Subtype.ext (smul_comm f c a.1))

/-- The values of a product. -/
@[simp]
theorem coe_mulAdele (f : K) (a : adeles (regular : Place k K → Submodule k K)) :
    (mulAdele f a : Place k K → K) = f • (a : Place k K → K) :=
  rfl

omit [IsAlgClosed k] [IsCurveField k K] in
/-- The adele with one value. -/
theorem single_mem_adeles_regular [DecidableEq (Place k K)] (x : Place k K) (f : K) :
    Pi.single x f ∈ adeles (regular : Place k K → Submodule k K) :=
  (Set.finite_singleton x).subset fun y hy => by_contra fun hne => hy <| by
    rw [Pi.single_eq_of_ne (fun h : y = x => hne h)]
    exact zero_mem _

/-- The bounded adeles of a divisor and the diagonal, in the adeles of the field. -/
def principalAdeles (D : Place k K →₀ ℤ) :
    Submodule k (adeles (regular : Place k K → Submodule k K)) :=
  (principalPart (divisorLattice D)).comap
    (adeles (regular : Place k K → Submodule k K)).subtype

/-- The functionals killing a divisor are the dual of its first cohomology. -/
theorem finrank_dualAnnihilator_principalAdeles (D : Place k K →₀ ℤ) :
    Module.Finite k (principalAdeles D).dualAnnihilator ∧
      finrank k (principalAdeles D).dualAnnihilator = finrank k (H1 (divisorLattice D)) := by
  have h : adeles (regular : Place k K → Submodule k K) = adeles (divisorLattice D) :=
    adeles_congr (D.hasFiniteSupport.subset fun x hx hD => hx (by
      rw [divisorLattice, hD, neg_zero, ordGE_zero]))
  have hgen : ∀ A : Submodule k (Place k K → K), A = adeles (divisorLattice D) →
      FiniteDimensional k (A ⧸ (principalPart (divisorLattice D)).comap A.subtype) ∧
        finrank k (A ⧸ (principalPart (divisorLattice D)).comap A.subtype) =
          finrank k (H1 (divisorLattice D)) := by
    rintro _ rfl
    exact ⟨(isLatticeFamily_divisorLattice D).isFiniteFamily.2, rfl⟩
  obtain ⟨hfin, hdim⟩ := hgen _ h
  have : FiniteDimensional k (adeles (regular : Place k K → Submodule k K) ⧸ principalAdeles D) :=
    hfin
  refine ⟨Module.Finite.equiv (principalAdeles D).dualQuotEquivDualAnnihilator, ?_⟩
  rw [← (principalAdeles D).dualQuotEquivDualAnnihilator.finrank_eq, Subspace.dual_finrank_eq]
  exact hdim

omit [IsAlgClosed k] [IsCurveField k K] in
/-- A larger divisor has more principal adeles. -/
theorem principalAdeles_mono {D E : Place k K →₀ ℤ} (h : D ≤ E) :
    principalAdeles D ≤ principalAdeles E := by
  refine Submodule.comap_mono (sup_le_sup_right ?_ _)
  exact fun a ha => mem_boundedAdeles.2 fun x => (mem_boundedAdeles.1 ha x).imp_right
    fun hx => le_trans (neg_le_neg (h x)) hx

/-- Multiplication by a section moves a divisor. -/
theorem mulAdele_mem_principalAdeles {D E : Place k K →₀ ℤ} {f : K}
    (hf : f ∈ H0 (divisorLattice E)) {a : adeles (regular : Place k K → Submodule k K)}
    (ha : a ∈ principalAdeles (D - E)) : mulAdele f a ∈ principalAdeles D := by
  obtain ⟨b, hb, _, ⟨v, rfl⟩, hab⟩ := Submodule.mem_sup.1 (Submodule.mem_comap.1 ha)
  refine Submodule.mem_sup.2 ⟨f • b, mem_boundedAdeles.2 fun x => ?_, _, ⟨f * v, rfl⟩, ?_⟩
  · have h := mul_mem_ordGE (mem_H0.1 hf x) (mem_boundedAdeles.1 hb x)
    rw [Finsupp.sub_apply, show -E x + -(D x - E x) = -D x by ring] at h
    exact h
  · rw [Submodule.subtype_apply, coe_mulAdele]
    rw [Submodule.subtype_apply] at hab
    rw [← hab, smul_add]
    rfl

variable [CharZero k]

/-- A differential is regular at almost every place. -/
theorem finite_setOf_notMem_regularForms (ω : Ω[K⁄k]) :
    {x : Place k K | ω ∉ regularForms x}.Finite := by
  obtain ⟨t, ht⟩ := exists_transcendental (k := k) (K := K)
  obtain ⟨f, rfl⟩ := Submodule.mem_span_singleton.1
    (span_D_eq_top ht ▸ Submodule.mem_top : ω ∈ Submodule.span K {D k K t})
  refine ((finite_setOf_notMem f).union (finite_setOf_notMem t)).subset fun x hx => ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
  exact hx (smul_mem_regularForms h.1 (D_mem_regularForms h.2))

/-- The residues of an adele times a differential are almost all zero. -/
theorem finite_support_placeResidue_smul (ω : Ω[K⁄k]) {a : Place k K → K}
    (ha : a ∈ adeles (regular : Place k K → Submodule k K)) :
    (Function.support fun x => placeResidue x (a x • ω)).Finite :=
  (ha.union (finite_setOf_notMem_regularForms ω)).subset fun x hx => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hx (placeResidue_eq_zero (smul_mem_regularForms (mem_regular.1 h.1) h.2))

/-- **The functional of a differential: the sum of the residues.** -/
noncomputable def residuePairing :
    Ω[K⁄k] →ₗ[k] adeles (regular : Place k K → Submodule k K) →ₗ[k] k :=
  LinearMap.mk₂ k (fun ω a => ∑ᶠ x, placeResidue x (a.1 x • ω))
    (fun ω ω' a => by
      simp only [smul_add, map_add]
      exact finsum_add_distrib (finite_support_placeResidue_smul ω a.2)
        (finite_support_placeResidue_smul ω' a.2))
    (fun c ω a => by
      simp only [smul_comm _ c ω, map_smul, smul_eq_mul]
      exact (mul_finsum _ c).symm)
    (fun ω a b => by
      simp only [Submodule.coe_add, Pi.add_apply, add_smul, map_add]
      exact finsum_add_distrib (finite_support_placeResidue_smul ω a.2)
        (finite_support_placeResidue_smul ω b.2))
    (fun c ω a => by
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_assoc, map_smul, smul_eq_mul]
      exact (mul_finsum _ c).symm)

/-- The value of the functional. -/
theorem residuePairing_apply (ω : Ω[K⁄k]) (a : adeles (regular : Place k K → Submodule k K)) :
    residuePairing ω a = ∑ᶠ x, placeResidue x (a.1 x • ω) :=
  rfl

/-- The functional at an adele with one value. -/
theorem residuePairing_single [DecidableEq (Place k K)] (ω : Ω[K⁄k]) (x : Place k K) (f : K) :
    residuePairing ω ⟨Pi.single x f, single_mem_adeles_regular x f⟩ = placeResidue x (f • ω) := by
  rw [residuePairing_apply, finsum_eq_single _ x fun y hy => by simp [hy]]
  simp

/-- The functional of a multiple. -/
theorem residuePairing_mulAdele (ω : Ω[K⁄k]) (f : K)
    (a : adeles (regular : Place k K → Submodule k K)) :
    residuePairing ω (mulAdele f a) = residuePairing (f • ω) a := by
  simp only [residuePairing_apply, coe_mulAdele, Pi.smul_apply, smul_eq_mul, smul_smul, mul_comm]

/-- A form whose multiples all have residue zero at a place is zero. -/
theorem eq_zero_of_forall_placeResidue (x : Place k K) {ω : Ω[K⁄k]}
    (h : ∀ f : K, placeResidue x (f • ω) = 0) : ω = 0 := by
  by_contra hω
  obtain ⟨n, hn⟩ := exists_smul_mem_regularForms_iff x hω
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
  have hmem := (hn (π ^ (n - 1))).1 fun g _ => by rw [smul_smul]; exact h _
  have := hmem.resolve_left (zpow_ne_zero _ hπ0)
  rw [ord_zpow, hπ] at this
  omega

/-- **A differential is determined by its functional.** -/
theorem residuePairing_injective : Function.Injective (residuePairing : Ω[K⁄k] →ₗ[k] _) := by
  classical
  refine (injective_iff_map_eq_zero _).2 fun ω hω => ?_
  obtain ⟨t, ht⟩ := exists_transcendental (k := k) (K := K)
  obtain ⟨x, -⟩ := exists_notMem_ring (K := K) ht
  refine eq_zero_of_forall_placeResidue x fun f => ?_
  rw [← residuePairing_single, hω, LinearMap.zero_apply]

/-- The functional of a differential kills the diagonal and some divisor. -/
theorem exists_residuePairing_mem_dualAnnihilator (ω : Ω[K⁄k]) :
    ∃ D : Place k K →₀ ℤ, residuePairing ω ∈ (principalAdeles D).dualAnnihilator := by
  classical
  rcases eq_or_ne ω 0 with rfl | hω
  · exact ⟨0, by simp⟩
  choose n hn using fun x : Place k K => exists_smul_mem_regularForms_iff x hω
  set B := (finite_setOf_notMem_regularForms ω).toFinset
  refine ⟨Finsupp.onFinset B (fun x => if x ∈ B then -n x else 0) fun x hx => by
    by_contra h; simp [h] at hx, (Submodule.mem_dualAnnihilator _).2 fun a ha => ?_⟩
  obtain ⟨b, hb, _, ⟨v, rfl⟩, hab⟩ := Submodule.mem_sup.1 (Submodule.mem_comap.1 ha)
  rw [Submodule.subtype_apply] at hab
  rw [residuePairing_apply, ← finsum_placeResidue_eq_zero (k := k) (v • ω)]
  refine finsum_congr fun x => ?_
  rw [← hab, Pi.add_apply, diag_apply, add_smul, map_add, add_eq_right]
  have hbx := mem_boundedAdeles.1 hb x
  rw [divisorLattice, Finsupp.onFinset_apply] at hbx
  refine placeResidue_eq_zero ?_
  by_cases hx : x ∈ B
  · rw [if_pos hx, neg_neg] at hbx
    exact (hn x _).2 hbx
  · rw [if_neg hx, neg_zero, ordGE_zero] at hbx
    exact smul_mem_regularForms (mem_regular.1 hbx)
      (not_not.1 fun h => hx ((finite_setOf_notMem_regularForms ω).mem_toFinset.2 h))

omit [IsAlgClosed k] [IsCurveField k K] [CharZero k] in
/-- The degree is additive. -/
theorem degree_sub (D E : Place k K →₀ ℤ) : degree (D - E) = degree D - degree E :=
  Finsupp.sum_sub_index fun _ _ _ => rfl

/-- **Every functional killing a divisor and the diagonal is a differential.** -/
theorem exists_residuePairing_eq {D : Place k K →₀ ℤ}
    {μ : adeles (regular : Place k K → Submodule k K) →ₗ[k] k}
    (hμ : μ ∈ (principalAdeles D).dualAnnihilator) : ∃ ω : Ω[K⁄k], residuePairing ω = μ := by
  classical
  by_contra! hno
  obtain ⟨t, ht⟩ := exists_transcendental (k := k) (K := K)
  obtain ⟨P, -⟩ := exists_notMem_ring (K := K) ht
  obtain ⟨π, -, hπ⟩ := exists_ord_eq_one P
  set η := KaehlerDifferential.D k K π
  have hη : η ≠ 0 := D_ne_zero_of_ord_eq_one P hπ
  obtain ⟨D', hD'⟩ := exists_residuePairing_mem_dualAnnihilator η
  set D₀ := D ⊓ D'
  have hμ₀ := Submodule.dualAnnihilator_anti (principalAdeles_mono (inf_le_left : D₀ ≤ D)) hμ
  have hη₀ := Submodule.dualAnnihilator_anti (principalAdeles_mono (inf_le_right : D₀ ≤ D')) hD'
  set N := 3 * genus k K + (degree D₀).natAbs + 3
  set E : Place k K →₀ ℤ := Finsupp.single P (N : ℤ)
  have hdE : degree E = N := Finsupp.sum_single_index rfl
  let H := H0 (divisorLattice E)
  have := (isLatticeFamily_divisorLattice E).isFiniteFamily.1
  let T : H × H →ₗ[k] (principalAdeles (D₀ - E)).dualAnnihilator :=
    LinearMap.codRestrict _
      ((((LinearMap.llcomp k _ _ _ μ) ∘ₗ mulAdele) ∘ₗ H.subtype).coprod
        (((LinearMap.llcomp k _ _ _ (residuePairing η)) ∘ₗ mulAdele) ∘ₗ H.subtype))
      fun p => (Submodule.mem_dualAnnihilator _).2 fun a ha => by
        simp [(Submodule.mem_dualAnnihilator _).1 hμ₀ _ (mulAdele_mem_principalAdeles p.1.2 ha),
          (Submodule.mem_dualAnnihilator _).1 hη₀ _ (mulAdele_mem_principalAdeles p.2.2 ha)]
  have hT : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun ⟨⟨f, hf⟩, ⟨g, hg⟩⟩ hfg => ?_
    have hrel : ∀ a, μ (mulAdele f a) + residuePairing η (mulAdele g a) = 0 := fun a => by
      have h := LinearMap.congr_fun (congrArg Subtype.val hfg) a
      simpa [T] using h
    have hf0 : f = 0 := by_contra fun hf0 => hno ((-(g * f⁻¹)) • η) <| LinearMap.ext fun a => by
      have h := hrel (mulAdele f⁻¹ a)
      rw [show mulAdele f (mulAdele f⁻¹ a) = a from
        Subtype.ext (by simp [smul_smul, hf0]), residuePairing_mulAdele, residuePairing_mulAdele,
        smul_smul, mul_comm f⁻¹ g] at h
      rw [neg_smul, map_neg, LinearMap.neg_apply]
      exact (eq_neg_of_add_eq_zero_left h).symm
    subst hf0
    have hg0 : g • η = 0 := residuePairing_injective <| LinearMap.ext fun a => by
      rw [← residuePairing_mulAdele, map_zero, LinearMap.zero_apply]
      simpa using hrel a
    obtain rfl : g = 0 := (smul_eq_zero.1 hg0).resolve_right hη
    rfl
  obtain ⟨hfin, hdim⟩ := finrank_dualAnnihilator_principalAdeles (D₀ - E)
  have hle := LinearMap.finrank_le_finrank_of_injective hT
  rw [Module.finrank_prod, hdim] at hle
  have hlow := chi_divisorLattice E
  have hhigh := chi_divisorLattice (D₀ - E)
  have hneg : degree (D₀ - E) < 0 := by rw [degree_sub, hdE]; omega
  rw [chi, H0_divisorLattice_eq_bot hneg, finrank_bot, degree_sub] at hhigh
  rw [chi] at hlow
  have hH : finrank k H = finrank k (H0 (divisorLattice E)) := rfl
  have hN : N = 3 * genus k K + (degree D₀).natAbs + 3 := rfl
  omega

end CurveField
