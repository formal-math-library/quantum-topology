/-
Riemann–Roch for lattice families on a curve field.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Lattice.Change
import Canon.Lemmas.ClassicalLanglands.CurveField.Lattice.Finiteness
import Canon.Lemmas.ClassicalLanglands.CurveField.Lattice.Local
import Mathlib.Data.Finsupp.Basic

/-!
# Riemann–Roch

A lattice family of rank `r` has finite-dimensional cohomology and Euler characteristic
`r (1 - g) - ∑ ord (det)`, the determinants being those of local bases against one global basis.
Multiplication by a nonzero element is an isomorphism of families, so its divisor has degree zero.

## Main definitions

* `CurveField.divisorLattice`, `CurveField.degree`, `CurveField.principal`.

## Main results

* `CurveField.chi_basisLattice`, `CurveField.chi_eq`, `CurveField.finsum_ord_eq_zero`,
  `CurveField.chi_divisorLattice`, `CurveField.H0_divisorLattice_eq_bot`.
-/

open AlgebraicSet Module

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- An isomorphism of spaces induces one of the adeles, carrying principal parts along. -/
theorem isFiniteFamily_map (e : V ≃ₗ[k] W) {L : Place k K → Submodule k V}
    (hL : IsFiniteFamily L) :
    IsFiniteFamily (fun x => (L x).map e.toLinearMap) ∧
      chi (fun x => (L x).map e.toLinearMap) = chi L := by
  set L' := fun x => (L x).map e.toLinearMap
  let E : (Place k K → V) ≃ₗ[k] Place k K → W := LinearEquiv.piCongrRight fun _ => e
  have hmem : ∀ x v, e v ∈ L' x ↔ v ∈ L x := fun x v =>
    ⟨fun ⟨u, hu, huv⟩ => e.injective huv ▸ hu, fun h => ⟨v, h, rfl⟩⟩
  have hA : (adeles L).map E.toLinearMap = adeles L' := by
    ext a
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact Set.Finite.subset hb fun x hx h => hx ((hmem x _).2 h)
    · intro ha
      exact ⟨E.symm a, Set.Finite.subset ha fun x hx h => hx (by
        rw [← hmem] at *
        simpa [E] using h), E.apply_symm_apply a⟩
  have hP : (principalPart L).map E.toLinearMap = principalPart L' := by
    rw [principalPart, principalPart, Submodule.map_sup]
    congr 1
    · ext a
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact mem_boundedAdeles.2 fun x => (hmem x _).2 (mem_boundedAdeles.1 hb x)
      · intro ha
        exact ⟨E.symm a, mem_boundedAdeles.2 fun x => (hmem x _).1
          (by simpa [E] using mem_boundedAdeles.1 ha x), E.apply_symm_apply a⟩
    · rw [← LinearMap.range_comp, show E.toLinearMap ∘ₗ diag k K V = diag k K W ∘ₗ e.toLinearMap
        from rfl, LinearMap.range_comp_of_range_eq_top _ e.range]
  let e1 : H1 L ≃ₗ[k] H1 L' :=
    Submodule.Quotient.equiv _ _ (E.submoduleMap (adeles L) ≪≫ₗ LinearEquiv.ofEq _ _ hA) <| by
      ext ⟨a, ha⟩
      constructor
      · rintro ⟨b, hb, hab⟩
        rw [← hab, Submodule.mem_comap, ← hP]
        exact ⟨_, hb, rfl⟩
      · intro h
        rw [Submodule.mem_comap, ← hP] at h
        obtain ⟨b, hb, hba⟩ := h
        obtain ⟨c, hc, hca⟩ : a ∈ (adeles L).map E.toLinearMap := hA ▸ ha
        obtain rfl : b = c := E.injective (hba.trans hca.symm)
        exact ⟨⟨b, hc⟩, hb, Subtype.ext hba⟩
  have h0 : (H0 L).map e.toLinearMap = H0 L' := by
    ext w
    rw [Submodule.mem_map, mem_H0]
    exact ⟨fun ⟨v, hv, hvw⟩ x => hvw ▸ (hmem x v).2 (mem_H0.1 hv x), fun h =>
      ⟨e.symm w, mem_H0.2 fun x => (hmem x _).1 (by simpa using h x), e.apply_symm_apply w⟩⟩
  let e0 : H0 L ≃ₗ[k] H0 L' := e.submoduleMap (H0 L) ≪≫ₗ LinearEquiv.ofEq _ _ h0
  have := hL.1
  have := hL.2
  refine ⟨⟨Module.Finite.equiv e0, Module.Finite.equiv e1⟩, ?_⟩
  rw [chi, chi, e0.finrank_eq, e1.finrank_eq]

variable [IsAlgClosed k] [IsCurveField k K]

/-- The rings have finite cohomology. -/
theorem isFiniteFamily_regular : IsFiniteFamily (regular : Place k K → Submodule k K) :=
  ⟨Module.finite_of_finrank_pos (by rw [finrank_H0_regular]; omega), finiteDimensional_H1_regular⟩

/-- The standard family of rank `r`. -/
theorem isFiniteFamily_coord (ι : Type*) [Fintype ι] :
    IsFiniteFamily (fun x : Place k K => coordLattice x (0 : ι → ℤ)) ∧
      chi (fun x : Place k K => coordLattice x (0 : ι → ℤ)) =
        Fintype.card ι * (1 - genus k K : ℤ) := by
  set L := fun x : Place k K => coordLattice x (0 : ι → ℤ)
  set R := (regular : Place k K → Submodule k K)
  have hLR : ∀ x v, v ∈ L x ↔ ∀ i, v i ∈ R x := fun x v => by
    rw [mem_coordLattice]
    simp [R, ordGE_zero]
  have hfin := isFiniteFamily_regular (k := k) (K := K)
  have hcoord : ∀ {a : Place k K → ι → K}, a ∈ adeles L → ∀ i, (fun x => a x i) ∈ adeles R :=
    fun ha i => Set.Finite.subset ha fun x hx h => hx ((hLR x _).1 h i)
  let Φ : adeles L →ₗ[k] ι → H1 R := LinearMap.pi fun i =>
    Submodule.mkQ _ ∘ₗ
      { toFun := fun a => ⟨fun x => a.1 x i, hcoord a.2 i⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hΦ : Function.Surjective Φ := fun z => by
    choose a ha using fun i => Submodule.mkQ_surjective _ (z i)
    refine ⟨⟨fun x i => (a i).1 x, ?_⟩, funext ha⟩
    refine (Set.finite_iUnion fun i => (a i).2).subset fun x hx => ?_
    simp only [Set.mem_ofPred_eq, hLR, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  have hker : LinearMap.ker Φ = (principalPart L).comap (adeles L).subtype := by
    ext ⟨a, ha⟩
    rw [LinearMap.mem_ker, Submodule.mem_comap]
    constructor
    · intro h
      have hi : ∀ i, (fun x => a x i) ∈ principalPart R := fun i =>
        Submodule.mem_comap.1 ((Submodule.Quotient.mk_eq_zero _).1 (congrFun h i :) :)
      choose β hβ γ hγ hsum using fun i => Submodule.mem_sup.1 (hi i)
      choose w hw using hγ
      refine Submodule.mem_sup.2 ⟨fun x i => β i x,
        mem_boundedAdeles.2 fun x => (hLR x _).2 fun i => mem_boundedAdeles.1 (hβ i) x,
        _, ⟨fun i => w i, rfl⟩, ?_⟩
      funext x i
      have := congrFun (hsum i) x
      rw [← hw i] at this
      exact this
    · intro h
      obtain ⟨β, hβ, γ, ⟨w, rfl⟩, hsum⟩ := Submodule.mem_sup.1 h
      funext i
      refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup.2 ⟨fun x => β x i,
        mem_boundedAdeles.2 fun x => (hLR x _).1 (mem_boundedAdeles.1 hβ x) i, _, ⟨w i, rfl⟩, ?_⟩)
      funext x
      exact congrFun (congrFun hsum x) i
  let e1 : H1 L ≃ₗ[k] ι → H1 R :=
    Submodule.quotEquivOfEq _ _ hker.symm ≪≫ₗ Φ.quotKerEquivOfSurjective hΦ
  let e0 : H0 L ≃ₗ[k] ι → H0 R :=
    { toFun := fun v i => ⟨v.1 i, mem_H0.2 fun x => (hLR x _).1 (mem_H0.1 v.2 x) i⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun v => ⟨fun i => v i, mem_H0.2 fun x => (hLR x _).2 fun i => mem_H0.1 (v i).2 x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have := hfin.1
  have := hfin.2
  have : Module.Free k (H1 R) := Module.Free.of_divisionRing k (H1 R)
  have : Module.Free k (H0 R) := Module.Free.of_divisionRing k (H0 R)
  refine ⟨⟨Module.Finite.equiv e0.symm, Module.Finite.equiv e1.symm⟩, ?_⟩
  rw [chi, e0.finrank_eq, e1.finrank_eq, finrank_pi_fintype, finrank_pi_fintype, genus,
    finrank_H0_regular]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  push_cast
  ring

variable [Module K V] [IsScalarTower k K V]

/-- **The Euler characteristic of the family of one basis.** -/
theorem chi_basisLattice {ι : Type*} [Fintype ι] (b : Basis ι K V) :
    IsFiniteFamily (fun x : Place k K => basisLattice b x) ∧
      chi (fun x : Place k K => basisLattice b x) = Fintype.card ι * (1 - genus k K : ℤ) := by
  let e : (ι → K) ≃ₗ[k] V := b.equivFun.symm.restrictScalars k
  obtain ⟨h1, h2⟩ := isFiniteFamily_coord (k := k) (K := K) ι
  obtain ⟨h3, h4⟩ := isFiniteFamily_map e h1
  have heq : (fun x : Place k K => (coordLattice x (0 : ι → ℤ)).map e.toLinearMap) =
      fun x => basisLattice b x := by
    funext x
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩ i
      have := mem_coordLattice.1 hw i
      rw [Pi.zero_apply, ordGE_zero, mem_regular] at this
      rw [← Basis.equivFun_apply]
      change b.equivFun (b.equivFun.symm w) i ∈ x.ring
      rwa [LinearEquiv.apply_symm_apply]
    · intro hv
      refine ⟨b.equivFun v, mem_coordLattice.2 fun i => ?_, b.equivFun.symm_apply_apply v⟩
      rw [Pi.zero_apply, ordGE_zero, mem_regular, Basis.equivFun_apply]
      exact hv i
  rw [heq] at h3 h4
  exact ⟨h3, h4.trans h2⟩

/-- **Riemann–Roch for lattice families.** -/
theorem chi_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {L : Place k K → Submodule k V}
    (b : Basis ι K V) (bx : Place k K → Basis ι K V) (hbx : ∀ x, L x = basisLattice (bx x) x)
    (hfin : {x | L x ≠ basisLattice b x}.Finite) :
    IsFiniteFamily L ∧ (Function.support fun x => ord x (b.det (bx x))).Finite ∧
      chi L = Fintype.card ι * (1 - genus k K : ℤ) - ∑ᶠ x, ord x (b.det (bx x)) := by
  obtain ⟨h1, h2⟩ := chi_basisLattice (k := k) b
  have hidx : ∀ x, relIndex (L x) (basisLattice b x) = -ord x (b.det (bx x)) := fun x => by
    rw [hbx]; exact (relIndex_basisLattice b (bx x) x).2
  have hsupp : (Function.support fun x => ord x (b.det (bx x))) ⊆ ↑hfin.toFinset := fun x hx => by
    refine hfin.mem_toFinset.2 fun heq => hx ?_
    have := hidx x
    rw [heq, (relIndex_self _).2] at this
    exact neg_eq_zero.1 this.symm
  obtain ⟨h3, h4⟩ := chi_eq_add_sum (L := fun x => basisLattice b x) (L' := L) hfin.toFinset
    (fun x hx => (not_not.1 fun h => hx (hfin.mem_toFinset.2 h) : L x = basisLattice b x).symm)
    (fun x _ => by rw [hbx]; exact (relIndex_basisLattice b (bx x) x).1) h1
  refine ⟨h3, hfin.toFinset.finite_toSet.subset hsupp, ?_⟩
  rw [h4, h2, finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_congr rfl fun x _ => hidx x,
    Finset.sum_neg_distrib, ← sub_eq_add_neg]

/-- A lattice family has finite-dimensional cohomology. -/
theorem IsLatticeFamily.isFiniteFamily {L : Place k K → Submodule k V} (hL : IsLatticeFamily L) :
    IsFiniteFamily L := by
  obtain ⟨b, hb⟩ := hL.exists_generic
  choose bx hbx using hL.exists_basis
  exact (chi_eq b bx hbx hb).1

variable (k) in
/-- **A principal divisor has degree zero.** -/
theorem finsum_ord_eq_zero (f : K) : ∑ᶠ x : Place k K, ord x f = 0 := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  let e : K ≃ₗ[K] K := LinearEquiv.smulOfUnit (Units.mk0 f hf)
  let b : Basis (Fin 1) K K := Basis.singleton (Fin 1) K
  obtain ⟨h1, h2⟩ := isFiniteFamily_map (e.restrictScalars k) (chi_basisLattice (k := k) b).1
  have hlat : ∀ x : Place k K, (basisLattice b x).map (e.restrictScalars k).toLinearMap =
      basisLattice (b.map e) x := fun x => by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩ i
      simpa [Basis.map] using hw i
    · intro hv
      exact ⟨e.symm v, fun i => hv i, e.apply_symm_apply v⟩
  obtain ⟨-, -, h3⟩ := chi_eq (k := k) (L := fun x => basisLattice (b.map e) x) b (fun _ => b.map e)
    (fun _ => rfl) (finite_setOf_basisLattice_ne (b.map e) b)
  simp only [hlat] at h2
  rw [h3, (chi_basisLattice (k := k) b).2, sub_eq_self] at h2
  have hdet : b.det (b.map e) = f := by
    rw [Basis.det_apply, Matrix.det_fin_one]
    simp [Basis.toMatrix_apply, b, e]
    exact mul_one f
  rwa [hdet] at h2

/-- The degree of a divisor. -/
def degree (D : Place k K →₀ ℤ) : ℤ :=
  D.sum fun _ n => n

/-- The family of a divisor: at `x` the elements of order at least `- D x`. -/
def divisorLattice (D : Place k K →₀ ℤ) (x : Place k K) : Submodule k K :=
  ordGE x (-D x)

/-- The divisor of an element; that of `0` is `0`. -/
noncomputable def principal (f : K) : Place k K →₀ ℤ :=
  Finsupp.ofSupportFinite (fun x => ord x f) (finite_setOf_ord_ne_zero f)

/-- The coefficients of a principal divisor. -/
@[simp]
theorem principal_apply (f : K) (x : Place k K) : principal f x = ord x f :=
  rfl

/-- A principal divisor has degree zero. -/
theorem degree_principal (f : K) : degree (principal (k := k) f) = 0 := by
  rw [degree, ← finsum_ord_eq_zero k f,
    finsum_eq_sum_of_support_subset _ (s := (principal (k := k) f).support) fun x hx => by
      rw [Finset.mem_coe, Finsupp.mem_support_iff]; exact hx]
  rfl

omit [IsAlgClosed k] [IsCurveField k K] in
/-- The family of a divisor is a lattice family. -/
theorem isLatticeFamily_divisorLattice (D : Place k K →₀ ℤ) :
    IsLatticeFamily (divisorLattice D) := by
  let e : Fin 1 ≃ Fin (finrank K K) := finCongr (finrank_self K).symm
  let b := (Basis.singleton (Fin 1) K).reindex e
  have hb : ∀ (x : Place k K) (f : K), f ∈ basisLattice b x ↔ f ∈ x.ring := fun x f => by
    simp [b]
  refine ⟨fun x => ?_, b, D.hasFiniteSupport.subset fun x hx hDx => hx ?_⟩
  · obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
    refine ⟨b.map (LinearEquiv.smulOfUnit (Units.mk0 (π ^ (-D x)) (zpow_ne_zero _ hπ0))), ?_⟩
    ext f
    have hrepr : f ∈ basisLattice
        (b.map (LinearEquiv.smulOfUnit (Units.mk0 (π ^ (-D x)) (zpow_ne_zero _ hπ0)))) x ↔
        (π ^ (-D x))⁻¹ * f ∈ x.ring := by
      rw [← hb x]
      exact Iff.rfl
    rw [hrepr, divisorLattice, mem_ordGE]
    rcases eq_or_ne f 0 with rfl | hf
    · simp
    rw [mem_ring_iff x (mul_ne_zero (inv_ne_zero (zpow_ne_zero _ hπ0)) hf),
      ord_mul x (inv_ne_zero (zpow_ne_zero _ hπ0)) hf, ord_inv, ord_zpow, hπ, or_iff_right hf]
    omega
  · ext f
    rw [hb, divisorLattice, show D x = 0 from Finsupp.notMem_support_iff.1 (by simpa using hDx),
      neg_zero, ordGE_zero, mem_regular]

/-- **Riemann–Roch for divisors.** -/
theorem chi_divisorLattice (D : Place k K →₀ ℤ) :
    chi (divisorLattice D) = degree D + 1 - genus k K := by
  obtain ⟨-, h2⟩ := chi_eq_add_sum (L := regular) (L' := divisorLattice D) D.support
    (fun x hx => by
      rw [divisorLattice, Finsupp.notMem_support_iff.1 hx, neg_zero, ordGE_zero])
    (fun x _ => (relIndex_ordGE x (-D x)).1) isFiniteFamily_regular
  rw [h2, chi_regular, degree, Finsupp.sum, Finset.sum_congr rfl fun x _ =>
    show relIndex (divisorLattice D x) (regular x) = D x by
      rw [divisorLattice, (relIndex_ordGE x (-D x)).2, neg_neg]]
  ring

/-- A divisor of negative degree has no sections. -/
theorem H0_divisorLattice_eq_bot {D : Place k K →₀ ℤ} (hD : degree D < 0) :
    H0 (divisorLattice D) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun f hf => by_contra fun hf0 => ?_
  have h : ∀ x, 0 ≤ ord x f + D x := fun x => by
    have := (mem_H0.1 hf x).resolve_left hf0
    omega
  have hz := finsum_ord_eq_zero k f
  have hsum : 0 ≤ ∑ᶠ x, (ord x f + D x) := finsum_nonneg h
  rw [finsum_add_distrib (finite_setOf_ord_ne_zero f) D.hasFiniteSupport, hz, zero_add,
    finsum_eq_sum_of_support_subset (fun x => D x) (s := D.support) fun x hx => by
      rw [Finset.mem_coe, Finsupp.mem_support_iff]; exact hx] at hsum
  exact absurd hsum (not_le.2 hD)

end CurveField
