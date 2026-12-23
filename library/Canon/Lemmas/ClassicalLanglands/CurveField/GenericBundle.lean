/-
A generic flat bundle on a curve has no infinitesimal automorphisms.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.Basic
import Canon.Lemmas.ClassicalLanglands.CurveField.RationalWeights
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Restrict
import Mathlib.Algebra.Lie.Killing

/-!
# Bundles of Lie algebras without sections

Let a bundle of semisimple Lie algebras on a curve of genus at least two be its own dual under the
Killing form. At the generic point of a versal family of flat bundles all sections extend to the
deformations, and these satisfy at most as many equations as there are sections. Then there are no
sections: a generic flat bundle has no infinitesimal automorphisms.

## Main results

* `CurveField.H0_eq_bot_of_finrank_le`, `CurveField.H0_eq_bot_of_finrank_quotient_le`.
-/

open AlgebraicSet KaehlerDifferential LieAlgebra Module Polynomial

namespace LieAlgebra.IsKilling

/-- Adjoint operators have trace zero. -/
theorem trace_ad_eq_zero {K V : Type*} [Field K] [LieRing V] [LieAlgebra K V]
    [FiniteDimensional K V] [IsKilling K V] (v : V) : LinearMap.trace K V (ad K V v) = 0 := by
  have hB := IsKilling.killingForm_nondegenerate K V
  let t : Dual K V := LinearMap.trace K V ∘ₗ (ad K V : V →ₗ[K] End K V)
  obtain ⟨w, hw⟩ := (LinearMap.BilinForm.toDual _ hB).surjective t
  have h1 (v) : killingForm K V w v = LinearMap.trace K V (ad K V v) := LinearMap.congr_fun hw v
  have h2 (u : V) : ⁅w, u⁆ = 0 := hB.1 _ fun v => by
    have h3 : ad K V ⁅u, v⁆ = ad K V u * ad K V v - ad K V v * ad K V u :=
      LinearMap.ext fun z => lie_lie u v z
    rw [LieModule.traceForm_apply_lie_apply, h1, h3, map_sub, LinearMap.trace_mul_comm, sub_self]
  have h3 : ad K V w = 0 := LinearMap.ext h2
  rw [← h1, killingForm_apply_apply, h3, LinearMap.zero_comp, map_zero]

end LieAlgebra.IsKilling

namespace CurveField

variable {k K : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K]
  [IsCurveField k K] {V : Type*}

/-- On a curve of genus at least two a space as small as the sections cannot contain the products
of all sections with all regular forms. -/
theorem genus_le_one_of_forall_comp_mem [AddCommGroup V] [Module k V] [Module K V]
    [IsScalarTower k K V] {L : Place k K → Submodule k V} [FiniteDimensional k (H0 L)]
    (h0 : H0 L ≠ ⊥) {B : V →ₗ[K] Dual K V} (hB : Function.Injective B)
    {C : Submodule k (V →ₗ[K] Ω[K⁄k])} [FiniteDimensional k C]
    (hC : finrank k C ≤ finrank k (H0 L)) (h : ∀ s ∈ H0 L,
      ∀ ψ ∈ dualForms (regular : Place k K → Submodule k K), ψ ∘ₗ B s ∈ C) : genus k K ≤ 1 := by
  let J (ψ : dualForms (regular : Place k K → Submodule k K)) : H0 L →ₗ[k] C :=
    ((ψ.1.compRight K ∘ₗ B).restrictScalars k).restrict fun s hs => h s hs ψ ψ.2
  have hJ {ψ} {s : H0 L} (hs : s ≠ 0) (hψ : (ψ : K →ₗ[K] Ω[K⁄k]) ∘ₗ B s = 0) : ψ = 0 := by
    have h1 : B s ≠ 0 := fun h => hs (Subtype.ext (hB (h.trans (map_zero B).symm)))
    refine LinearMap.ext fun f => ?_
    obtain ⟨v, rfl⟩ := LinearMap.surjective h1 f
    exact LinearMap.congr_fun hψ v
  rw [← show finrank k (dualForms (regular : Place k K → Submodule k K)) = genus k K from
    finrank_dualForms isLatticeFamily_regular]
  by_contra! hg
  have : Nontrivial (dualForms (regular : Place k K → Submodule k K)) :=
    nontrivial_of_finrank_pos (R := k) (zero_lt_one.trans hg)
  obtain ⟨ψ, hψ⟩ := exists_ne (0 : dualForms (regular : Place k K → Submodule k K))
  refine hg.not_ge (finrank_le_one ψ fun χ => ?_)
  have h1 : Function.Injective (J ψ) := (injective_iff_map_eq_zero _).2 fun s hs => by
    by_contra h
    exact hψ (Subtype.ext (hJ h (congrArg Subtype.val hs)))
  have h2 : finrank k (H0 L) = finrank k C :=
    (LinearMap.finrank_le_finrank_of_injective h1).antisymm hC
  let e := LinearEquiv.ofInjectiveOfFinrankEq (J ψ) h1 h2
  have : Nontrivial (H0 L) := (Submodule.nontrivial_iff_ne_bot).2 h0
  obtain ⟨c, hc⟩ := End.exists_eigenvalue (e.symm.toLinearMap ∘ₗ J χ)
  obtain ⟨s, hs, hs'⟩ := hc.exists_hasEigenvector
  rw [End.mem_eigenspace_iff, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_eq] at hs
  refine ⟨c, (sub_eq_zero.1 (Subtype.ext (hJ hs' ?_))).symm⟩
  have h3 : χ.1 ∘ₗ B s = c • ψ.1 ∘ₗ B s := by
    rw [map_smul] at hs
    exact congrArg Subtype.val hs
  rw [Submodule.coe_sub, LinearMap.sub_comp, h3]
  exact sub_self _

variable [LieRing V] [LieAlgebra K V] [FiniteDimensional K V] [IsKilling K V] [Module k V]
  [IsScalarTower k K V] {L : Place k K → Submodule k V}

/-- **A bundle with few equations has no sections.** Let a bundle of semisimple Lie algebras be its
own dual on a curve of genus at least two. If a space no larger than that of the sections contains
all brackets of sections with forms and all products of nilpotent sections with regular forms, then
there are no sections. -/
theorem H0_eq_bot_of_finrank_le (hg : 2 ≤ genus k K) (hL : IsLatticeFamily L)
    (hb : ∀ x, ∀ u ∈ L x, ∀ v ∈ L x, ⁅u, v⁆ ∈ L x)
    (hd : ∀ x v, v ∈ L x ↔ ∀ u ∈ L x, killingForm K V v u ∈ x.ring)
    {C : Submodule k (V →ₗ[K] Ω[K⁄k])} [FiniteDimensional k C]
    (hC : finrank k C ≤ finrank k (H0 L))
    (h1 : ∀ s ∈ H0 L, ∀ φ ∈ dualForms L, φ ∘ₗ ad K V s ∈ C)
    (h2 : ∀ s ∈ H0 L, IsNilpotent (ad K V s) →
      ∀ ψ ∈ dualForms (regular : Place k K → Submodule k K), ψ ∘ₗ killingForm K V s ∈ C) :
    H0 L = ⊥ := by
  let : LieAlgebra k V :=
    { lie_smul c u v := by rw [← algebraMap_smul K c v, lie_smul, algebraMap_smul] }
  have hfin : FiniteDimensional k (H0 L) := hL.isFiniteFamily.1
  let A : LieSubalgebra k V :=
    { H0 L with
      lie_mem' hu hv := mem_H0.2 fun x => hb x _ (mem_H0.1 hu x) _ (mem_H0.1 hv x) }
  have hA : FiniteDimensional k A := hfin
  have hκ : Function.Injective (killingForm K V) :=
    LinearMap.ker_eq_bot.1 (IsKilling.ker_killingForm_eq_bot K V)
  have hT (s) (hs : s ∈ H0 L) (x) (v) (hv : v ∈ L x) : ad K V s v ∈ L x :=
    hb x s (mem_H0.1 hs x) v hv
  obtain ⟨h, hh, U, hU, hdim⟩ := exists_nilpotent_subspace (k := k) (K := K)
    IsKilling.trace_ad_eq_zero A fun s hs =>
      (exists_map_eq_charpoly hL (hT s hs)).imp fun p hp => ⟨IsAlgClosed.splits p, hp⟩
  obtain ⟨r, hr, hr'⟩ := exists_isIdempotentElem_aeval_mul hL (hT h hh)
  set T := ad K V h
  set π := aeval T r * T
  have hπ (x) (v) (hv : v ∈ L x) : π v ∈ L x := aeval_apply_mem (hT h hh x) r (hT h hh x v hv)
  -- the two parts are orthogonal
  have h3 (n : ℕ) : ∀ v u : V, (T ^ n) v = 0 → killingForm K V v ((T ^ n) u) = 0 := by
    induction n with
    | zero => exact fun v u hv => by rw [show v = 0 from hv, map_zero, LinearMap.zero_apply]
    | succ n ih =>
      intro v u hv
      rw [pow_succ', End.mul_apply, ← neg_eq_zero]
      exact (LieModule.traceForm_apply_lie_apply' K V V h v _).symm.trans (ih _ _ hv)
  have hc : Commute T (aeval T r) := by
    simpa only [aeval_X] using (Commute.all (X : k[X]) r).map (aeval T)
  have h4 {v} (hv : π v = 0) (u) : killingForm K V v (π u) = 0 := by
    obtain ⟨n, hn⟩ := (End.mem_maxGenEigenspace _ _ _).1
      (hr' ▸ LinearMap.mem_ker.2 hv : v ∈ T.maxGenEigenspace 0)
    rw [zero_smul, sub_zero] at hn
    have h5 : π ^ n = T ^ n * aeval T r ^ n := by rw [← hc.mul_pow, hc.eq]
    rw [← hr.pow_succ_eq n, pow_succ, h5]
    exact h3 n v _ hn
  -- the image is a self-dual bundle
  let W := LinearMap.range π
  have hπW (v : W) : π v = v := by
    obtain ⟨_, u, rfl⟩ := v
    exact LinearMap.congr_fun hr u
  let p : V →ₗ[K] W := π.rangeRestrict
  let B := (killingForm K V).restrict W
  have hB' (v : W) (u : V) : killingForm K V v u = B v (p u) := by
    have h5 : π (u - π u) = 0 := by rw [map_sub, ← End.mul_apply, hr, sub_self]
    have h6 := h4 h5 v
    rw [hπW, LieModule.traceForm_comm, map_sub, sub_eq_zero] at h6
    exact h6
  have hB : B.Nondegenerate := by
    have h5 : B.IsRefl := fun v u h => (LieModule.traceForm_comm K V V u v).trans h
    refine h5.nondegenerate_iff_separatingLeft.2
      fun v hv => Subtype.ext ((IsKilling.killingForm_nondegenerate K V).1 v fun u => ?_)
    exact (hB' v u).trans (hv _)
  have hLW := hL.restrict W
  have hχ := chi_eq_of_selfDual hLW hB fun x v => by
    rw [mem_restrict, hd]
    exact ⟨fun h u hu => h u hu, fun h u hu => hB' v u ▸ h (p u) (hπ x u hu)⟩
  -- the forms of the image and of the nilpotent sections
  have : Nontrivial (dualForms (regular : Place k K → Submodule k K)) := by
    refine nontrivial_of_finrank_pos (R := k) ?_
    rw [finrank_dualForms isLatticeFamily_regular]
    exact zero_lt_two.trans_le hg
  obtain ⟨ψ, hψ⟩ := exists_ne (0 : dualForms (regular : Place k K → Submodule k K))
  have := hLW.isFiniteFamily.1
  have := hLW.isFiniteFamily.2
  have : Module.Finite k (dualForms (restrict L W)) :=
    Module.Finite.equiv (LinearEquiv.ofBijective _ (bijective_dualityPairing hLW)).symm
  have : Module.Finite k U := Submodule.finiteDimensional_of_le fun s hs => (hU s hs).1
  let J₁ : dualForms (restrict L W) →ₗ[k] C :=
    ((LinearMap.lcomp K Ω[K⁄k] p).restrictScalars k).restrict fun φ hφ => by
      have h5 : (φ ∘ₗ p ∘ₗ aeval T r) ∘ₗ T = φ ∘ₗ p := LinearMap.ext fun v => congrArg φ
        (Subtype.ext (LinearMap.congr_fun hr v))
      exact show φ ∘ₗ p ∈ C from h5 ▸ h1 h hh _ fun x v hv =>
        hφ x _ (hπ x _ (aeval_apply_mem (hT h hh x) r hv))
  let J₂ : U →ₗ[k] C := ((ψ.1.compRight K ∘ₗ killingForm K V).restrictScalars k).restrict
    fun s hs => h2 s (hU s hs).1 (hU s hs).2.1 ψ ψ.2
  have hJ : Function.Injective (J₁.coprod J₂) := by
    refine (injective_iff_map_eq_zero _).2 fun ⟨φ, s⟩ hs => ?_
    have h5 (v : V) : φ.1 (p v) + ψ.1 (killingForm K V s v) = 0 :=
      LinearMap.congr_fun (congrArg Subtype.val hs) v
    have h6 : φ = 0 := Subtype.ext (LinearMap.ext fun w => by
      have h7 := h4 (LinearMap.mem_ker.1 (hr' ▸ (hU s s.2).2.2)) w
      have h8 := h5 w
      rwa [← hπW w, h7, map_zero, add_zero, hπW, show p w = w from Subtype.ext (hπW w)] at h8)
    refine Prod.ext h6 (Subtype.ext (hκ ((map_zero (killingForm K V)).symm ▸ ?_)))
    by_contra h7
    refine hψ (Subtype.ext (LinearMap.ext fun f => ?_))
    obtain ⟨v, rfl⟩ := LinearMap.surjective h7 f
    have h8 := h5 v
    rwa [h6, ZeroMemClass.coe_zero, LinearMap.zero_apply, zero_add] at h8
  have h5 := LinearMap.finrank_le_finrank_of_injective hJ
  rw [finrank_prod, finrank_dualForms hLW] at h5
  let g : H0 L →ₗ[k] H0 (restrict L W) := (p.restrictScalars k).restrict fun s hs =>
    mem_H0.2 fun x => hπ x s (mem_H0.1 hs x)
  have h6 := g.finrank_range_add_finrank_ker
  have h7 : (LinearMap.ker g).map (H0 L).subtype ≤
      A.toSubmodule ⊓ (T.maxGenEigenspace 0).restrictScalars k := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨s.2, hr' ▸ LinearMap.mem_ker.2 (congrArg (fun w => (w.1.1 : V)) hs)⟩
  have h8 := (Submodule.finrank_map_subtype_eq _ _).symm.trans_le (Submodule.finrank_mono h7)
  have h9 := (LinearMap.range g).finrank_le
  have h10 : finrank K W + finrank K (T.maxGenEigenspace 0) = finrank K V := by
    rw [← hr']
    exact π.finrank_range_add_finrank_ker
  rw [chi] at hχ
  have h11 : finrank K W = 0 := by
    by_contra h11
    have h12 : (finrank K W : ℤ) * 2 ≤ finrank K W * genus k K := by
      gcongr
      exact_mod_cast hg
    rw [mul_sub, mul_one] at hχ
    omega
  have h12 : T.maxGenEigenspace 0 = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  have h13 : A.toSubmodule ⊓ (⊤ : Submodule K V).restrictScalars k = H0 L := inf_top_eq _
  rw [h12, finrank_top, Nat.sub_self, h13] at hdim
  have h14 : U = H0 L := Submodule.eq_of_le_of_finrank_le (fun s hs => (hU s hs).1) hdim
  by_contra h0
  refine absurd (genus_le_one_of_forall_comp_mem h0 hκ hC fun s hs => ?_) (by omega)
  exact h2 s hs (hU s (h14 ▸ hs)).2.1

/-- **A bundle with many deformations that keep its sections has none.** The same in terms of
adeles whose bracket with every section and whose product with every nilpotent section is
principal, if their classes leave no more equations than there are sections. -/
theorem H0_eq_bot_of_finrank_quotient_le (hg : 2 ≤ genus k K) (hL : IsLatticeFamily L)
    (hb : ∀ x, ∀ u ∈ L x, ∀ v ∈ L x, ⁅u, v⁆ ∈ L x)
    (hd : ∀ x v, v ∈ L x ↔ ∀ u ∈ L x, killingForm K V v u ∈ x.ring) {S : Set (adeles L)}
    (hS : finrank k (H1 L ⧸ Submodule.span k (Submodule.mkQ _ '' S)) ≤ finrank k (H0 L))
    (h1 : ∀ a ∈ S, ∀ s ∈ H0 L, (fun x => ⁅s, a.1 x⁆) ∈ principalPart L)
    (h2 : ∀ a ∈ S, ∀ s ∈ H0 L, IsNilpotent (ad K V s) →
      (fun x => killingForm K V s (a.1 x)) ∈
        principalPart (regular : Place k K → Submodule k K)) : H0 L = ⊥ := by
  have := hL.isFiniteFamily.2
  let e := LinearEquiv.ofBijective _ (bijective_dualityPairing hL)
  have : Module.Finite k (dualForms L) := Module.Finite.equiv e.symm
  let Z := Submodule.span k (Submodule.mkQ ((principalPart L).comap (adeles L).subtype) '' S)
  let C := (Z.dualAnnihilator.comap e.toLinearMap).map (dualForms L).subtype
  have hC : finrank k C = finrank k (H1 L ⧸ Z) := by
    rw [Submodule.finrank_map_subtype_eq, Submodule.comap_equiv_eq_map_symm,
      LinearEquiv.finrank_map_eq, ← Z.dualQuotEquivDualAnnihilator.finrank_eq,
      Subspace.dual_finrank_eq]
  have h3 {φ} (hφ : φ ∈ dualForms L) (h : ∀ a ∈ S, formPairing hL φ a = 0) : φ ∈ C := by
    refine ⟨⟨φ, hφ⟩, (Submodule.mem_dualAnnihilator _).2 fun z hz => ?_, rfl⟩
    refine (Submodule.span_le (p := LinearMap.ker (e ⟨φ, hφ⟩))).2 ?_ hz
    rintro _ ⟨a, ha, rfl⟩
    exact h a ha
  refine H0_eq_bot_of_finrank_le hg hL hb hd (hC.trans_le hS)
    (fun s hs φ hφ => h3 (fun x v hv => hφ x _ (hb x s (mem_H0.1 hs x) v hv)) fun a ha => ?_)
    fun s hs hs' ψ hψ => h3 (fun x v hv => hψ x _ ((hd x s).1 (mem_H0.1 hs x) v hv)) fun a ha => ?_
  · have h4 := h1 a ha s hs
    exact formPairing_eq_zero hL hφ (a := ⟨_, principalPart_le_adeles hL h4⟩) h4
  · have h4 := h2 a ha s hs hs'
    exact formPairing_eq_zero isLatticeFamily_regular hψ
      (a := ⟨_, principalPart_le_adeles isLatticeFamily_regular h4⟩) h4

end CurveField
