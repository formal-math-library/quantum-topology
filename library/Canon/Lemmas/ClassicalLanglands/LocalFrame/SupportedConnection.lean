/-
Connections on smooth closed subsets give holonomic modules nearby.
-/
import Canon.Lemmas.ClassicalLanglands.LocalFrame.AdaptedConnection
import Canon.Lemmas.ClassicalLanglands.LocalFrame.AdaptedSmooth

/-!
# Modules supported on a smooth closed subset with a connection as kernel

Let `I` be an ideal of a smooth algebra with coordinates with a smooth quotient and `M` a module
over the differential operators killed by powers of the functions of `I` whose elements killed by
`I` are finitely generated over the functions. Near each prime over `I` the localisations of `M`
are holonomic: this is the direct image of a connection along a closed immersion.

## Main results

* `DerivedGeometry.CoordinateSystem.exists_forall_hasCharDimLE_of_finite_torsion`
-/

noncomputable section

universe u

namespace DerivedGeometry.CoordinateSystem

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A] [Algebra.Smooth k A]
  {n : ℕ} (c : CoordinateSystem k A (Fin n)) {I : Ideal A} [Algebra.Smooth k (A ⧸ I)]
  {M : Type u} [AddCommGroup M] [Module (differentialOperators k A) M]
  (htor : ∀ a ∈ I, ∀ m : M, ∃ p : ℕ, c.differentialFrame.coeff (a ^ p) • m = 0) (T : Finset M)
  (hT : ∀ t ∈ T, ∀ a ∈ I, c.differentialFrame.coeff a • t = 0)
  (hgen : ∀ m : M, (∀ a ∈ I, c.differentialFrame.coeff a • m = 0) →
    ∃ f : M → A, m = ∑ t ∈ T, c.differentialFrame.coeff (f t) • t)

include htor hT hgen in
/-- **Connections on a smooth closed subset are holonomic.** -/
theorem exists_forall_hasCharDimLE_of_finite_torsion (q : Ideal A) [q.IsPrime] (hq : I ≤ q) :
    ∃ g : A, g ∉ q ∧ ∀ (B : Type u) [CommRing B] [Algebra A B] [Algebra k B] [IsScalarTower k A B]
      [IsLocalization.Away g B] (ψ : differentialOperators k A →+* differentialOperators k B)
      (M' : Type u) [AddCommGroup M'] [Module (differentialOperators k B) M'] (ℓ : M →+ M'),
      DifferentialFrame.IsModuleLocalization (Submonoid.powers g) c.differentialFrame
        (c.localization (Submonoid.powers g) B).differentialFrame ψ ℓ →
      (c.localization (Submonoid.powers g) B).differentialFrame.HasCharDimLE M' n := by
  obtain ⟨g, r, d, h, hg, hn, hhI, H⟩ := c.exists_adapted_of_smooth q hq
  refine ⟨g, hg, fun B _ _ _ _ _ ψ M' _ _ ℓ hℓ => ?_⟩
  classical
  obtain ⟨c', hc', hJ⟩ := H B
  let := kernelModule c' M'
  have : Algebra.FiniteType k B := Algebra.FiniteType.trans (S := A) inferInstance
    (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers g) B)
  have : Algebra.Smooth k (B ⧸ c'.subspaceIdeal) := by
    have : IsLocalization.Away (Ideal.Quotient.mk I g) (B ⧸ I.map (algebraMap A B)) := by
      have := (inferInstance : IsLocalization
        (Algebra.algebraMapSubmonoid (A ⧸ I) (Submonoid.powers g)) (B ⧸ I.map (algebraMap A B)))
      rwa [Algebra.algebraMapSubmonoid, Submonoid.map_powers] at this
    have : Algebra.Smooth (A ⧸ I) (B ⧸ I.map (algebraMap A B)) :=
      Algebra.Smooth.of_isLocalization_Away (Ideal.Quotient.mk I g)
    have : IsScalarTower k (A ⧸ I) (B ⧸ I.map (algebraMap A B)) := .of_algebraMap_eq fun x =>
      congrArg (Ideal.Quotient.mk _) (IsScalarTower.algebraMap_apply k A B x)
    have : Algebra.Smooth k (B ⧸ I.map (algebraMap A B)) :=
      Algebra.Smooth.comp k (A ⧸ I) (B ⧸ I.map (algebraMap A B))
    exact Algebra.Smooth.of_equiv (Ideal.quotientEquivAlgOfEq k hJ.symm)
  have htor' : c'.slice.IsTorsion M' := fun y j => by
    obtain ⟨s, hs, m, e⟩ := hℓ.surj y
    obtain ⟨p, hp⟩ := htor _ (hhI j) m
    refine ⟨p, hℓ.coeff_smul_injective hs ?_⟩
    show (c.localization (Submonoid.powers g) B).differentialFrame.coeff _ •
      (c.localization (Submonoid.powers g) B).differentialFrame.coeff (c'.coord (.inr j) ^ p) • y =
        (c.localization (Submonoid.powers g) B).differentialFrame.coeff _ • (0 : M')
    rw [hc', ← map_pow, smul_zero, ← mul_smul, ← map_mul, mul_comm, map_mul, mul_smul, e,
      hℓ.coeff_smul, hp, map_zero]
  refine hasCharDimLE_of_finite_kernel _ c' hn htor' ?_
  have hmem : ∀ t ∈ T, ℓ t ∈ c'.slice.kernel M' := fun t ht j => by
    show (c.localization (Submonoid.powers g) B).differentialFrame.coeff (c'.coord (.inr j)) •
      ℓ t = 0
    rw [hc', hℓ.coeff_smul, hT t ht _ (hhI j), map_zero]
  let τ : T → c'.slice.kernel M' := fun t => ⟨ℓ t.1, hmem t.1 t.2⟩
  refine ⟨⟨Finset.univ.image τ, eq_top_iff.2 fun y _ => ?_⟩⟩
  obtain ⟨s, hs, m, e⟩ := hℓ.surj (y : M')
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨G, hG⟩ := IsNoetherian.noetherian I
  have hkill : ∀ a ∈ I, ∃ u ∈ Submonoid.powers g,
      c.differentialFrame.coeff u • c.differentialFrame.coeff a • m = 0 := fun a ha => by
    refine hℓ.exists_of_eq_zero _ ?_
    have h0 : (c.localization (Submonoid.powers g) B).differentialFrame.coeff (algebraMap A B a) •
        (y : M') = 0 := by
      have hy := (c'.slice.coe_coeff_smul (algebraMap A B a) y).symm
      rw [show c'.slice.proj (algebraMap A B a) = 0 from Ideal.Quotient.eq_zero_iff_mem.2
        (hJ.symm ▸ Ideal.mem_map_of_mem _ ha), map_zero, zero_smul] at hy
      exact hy
    rw [← hℓ.coeff_smul, ← e, ← mul_smul, ← map_mul, mul_comm, map_mul, mul_smul, h0, smul_zero]
  choose! u hu hkill using hkill
  have hGI : ∀ a ∈ G, a ∈ I := fun a ha => hG ▸ Ideal.subset_span ha
  have hm : ∀ a ∈ I,
      c.differentialFrame.coeff a • c.differentialFrame.coeff (∏ b ∈ G, u b) • m = 0 := by
    intro a ha
    rw [← mul_smul, ← map_mul, mul_comm, map_mul, mul_smul]
    rw [← hG] at ha
    induction ha using Submodule.span_induction with
    | mem b hb =>
      rw [← Finset.mul_prod_erase G u (Finset.mem_coe.1 hb), mul_comm, map_mul, mul_smul,
        hkill b (hGI b hb), smul_zero]
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, add_smul, smul_add, ha, hb, add_zero]
    | smul r a _ ha =>
      rw [smul_eq_mul, map_mul, mul_smul, ← mul_smul, ← map_mul, mul_comm _ r, map_mul, mul_smul,
        ha, smul_zero]
  obtain ⟨f, hf⟩ := hgen _ hm
  obtain ⟨v, hv⟩ := (IsLocalization.map_units B
    (⟨_, mul_mem (prod_mem fun b hb => hu b (hGI b hb)) hs⟩ : Submonoid.powers g)).exists_left_inv
  have hy : y = ∑ t : T, Ideal.Quotient.mk c'.subspaceIdeal (v * algebraMap A B (f t)) • τ t := by
    refine Subtype.ext ?_
    rw [AddSubgroup.val_finsetSum]
    calc (y : M') = (c.localization (Submonoid.powers g) B).differentialFrame.coeff v •
        ℓ (c.differentialFrame.coeff (∏ b ∈ G, u b) • m) := by
          rw [← hℓ.coeff_smul, ← e, ← mul_smul, ← map_mul, ← mul_smul, ← map_mul, mul_assoc,
            ← map_mul, hv, map_one, one_smul]
      _ = _ := by
          rw [hf, map_sum, Finset.smul_sum, ← Finset.sum_coe_sort]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [← hℓ.coeff_smul, ← mul_smul, ← map_mul]
          exact (c'.slice.coe_coeff_smul _ (τ t)).symm
  rw [hy]
  refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ t))

end DerivedGeometry.CoordinateSystem
