import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.Characters
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.MaximalTorus
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.RootDatum.Basic
import Canon.Lemmas.SatakeTheory.Parabolic.Inner
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Central points of a reductive group

A character of a connected reductive group `H` that is a rational combination of roots on a maximal
torus is trivial.  So over an algebraically closed field with a valuation ring there is a point of
the torus on which the roots are `1` and the characters of `H` have given valuations.  A point of
the torus on which the roots are `1` is central: the Lie algebra generates the group, and all its
weights are sums of roots.

## Main results

* `HopfAlgebra.RootDecomposition.rTensor_comul_torusPoint`,
  `HopfAlgebra.BorelTorus.rTensor_comul_torusPoint`: central points of the torus.
* `HopfAlgebra.exists_central_point`: central points with given valuations of the characters.
-/

noncomputable section

universe u

open PositiveGradedBialgebra Module SatakeTheory.Parabolic
open scoped TensorProduct

/-- Let a group `P` map to a lattice `X` and meet the rational span of a subgroup `N` only in zero.
A homomorphism on `P` that lifts to `Kˣ` in single elements lifts to a homomorphism on `X` that is
trivial on this span. -/
private theorem exists_character_lift {K : Type u} [Field K] [IsAlgClosed K] {X P Γ : Type u}
    [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [AddCommGroup P] [CommGroup Γ]
    (N : Submodule ℤ X) {ρ : P →+ X} (hρ : ∀ p, ∀ n : ℤ, n ≠ 0 → n • ρ p ∈ N → p = 0)
    {v : Kˣ →* Γ} {g : P →+ Additive Γ} (hg : ∀ p, ∃ c, v c = (g p).toMul) :
    ∃ t : X →+ Additive Kˣ, (∀ x ∈ N, t x = 0) ∧ ∀ p, v (t (ρ p)).toMul = (g p).toMul := by
  have hinj : Function.Injective ρ := (injective_iff_map_eq_zero ρ).2 fun p hp =>
    hρ p 1 one_ne_zero (by rw [hp, smul_zero]; exact N.zero_mem)
  have : Module.Finite ℤ P := .of_injective ρ.toIntLinearMap hinj
  have : Module.Free ℤ P := .of_equiv (LinearEquiv.ofInjective ρ.toIntLinearMap hinj).symm
  let S : Submodule ℤ X := N.dualAnnihilator.dualCoannihilator
  have hS : ∀ x ∈ S, ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ N := by
    intro x hx
    let q := (Submodule.torsion ℤ (X ⧸ N)).mkQ ∘ₗ N.mkQ
    have h : q x = 0 := (forall_dual_apply_eq_zero_iff ℤ _).1 fun l =>
      (Submodule.mem_dualCoannihilator x).1 hx (l ∘ₗ q) ((Submodule.mem_dualAnnihilator _).2
        fun y hy => by simp [q, (Submodule.Quotient.mk_eq_zero N).2 hy])
    obtain ⟨n, hn⟩ := (Submodule.mem_torsion_iff _).1 ((Submodule.Quotient.mk_eq_zero _).1 h)
    exact ⟨n, nonZeroDivisors.coe_ne_zero n, (Submodule.Quotient.mk_eq_zero N).1 hn⟩
  choose c hc using fun j => hg (Free.chooseBasis ℤ P j)
  let f := (Free.chooseBasis ℤ P).constr ℤ fun j => Additive.ofMul (c j)
  have hf : v.toAdditive.toIntLinearMap ∘ₗ f = g.toIntLinearMap :=
    (Free.chooseBasis ℤ P).ext fun j => by
      simp only [f, LinearMap.comp_apply, Basis.constr_basis]
      exact congrArg Additive.ofMul (hc j)
  let _ : DivisibleBy (Additive Kˣ) ℕ := divisibleByOfSMulRightSurj _ _ fun hn x => by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x.toMul : K) (Nat.pos_of_ne_zero hn)
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact x.toMul.ne_zero (hy.symm.trans (zero_pow hn))
    exact ⟨Additive.ofMul (Units.mk0 y hy0), congrArg Additive.ofMul (Units.ext hy)⟩
  let _ := AddGroup.divisibleByIntOfDivisibleByNat (Additive Kˣ)
  obtain ⟨t, ht⟩ := (Module.Baer.of_divisible (Additive Kˣ)).extension_property_addMonoidHom
    (S.mkQ.toAddMonoidHom.comp ρ) ((injective_iff_map_eq_zero _).2 fun p hp => by
      obtain ⟨n, hn, h⟩ := hS _ ((Submodule.Quotient.mk_eq_zero S).1 hp)
      exact hρ p n hn h) f.toAddMonoidHom
  exact ⟨t.comp S.mkQ.toAddMonoidHom, fun x hx => (congrArg t ((Submodule.Quotient.mk_eq_zero S).2
    (N.le_dualAnnihilator_dualCoannihilator hx))).trans (map_zero t), fun p =>
      (congrArg (fun c : Additive Kˣ => v c.toMul) (DFunLike.congr_fun ht p)).trans
        (congrArg Additive.toMul (LinearMap.congr_fun hf p))⟩

namespace HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]

open Algebra.TensorProduct (includeLeft includeRight) in
/-- A point that commutes with the universal point is central. -/
private theorem rTensor_comul_of_mul_eq {K : Type u} [CommRing K] [Algebra k K] {z : H →ₐ[k] K}
    (h : Points.ofAlgHom k H ((includeLeft : K →ₐ[k] K ⊗[k] H).comp z) *
        Points.ofAlgHom k H includeRight =
      Points.ofAlgHom k H includeRight * Points.ofAlgHom k H (includeLeft.comp z)) (a : H) :
    z.toLinearMap.rTensor H (Coalgebra.comul a) =
      z.toLinearMap.rTensor H (TensorProduct.comm k H H (Coalgebra.comul a)) := by
  have h := congr(pointHom $h a)
  rw [pointHom_mul, pointHom_mul] at h
  refine Eq.trans ?_ (h.trans ?_)
  · induction Coalgebra.comul (R := k) a using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul b c =>
      rw [Algebra.TensorProduct.lift_tmul]
      change _ = z b ⊗ₜ 1 * 1 ⊗ₜ c
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rfl
    | add b c hb hc => rw [map_add, map_add, hb, hc]
  · induction Coalgebra.comul (R := k) a using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul b c =>
      rw [Algebra.TensorProduct.lift_tmul]
      change 1 ⊗ₜ b * z c ⊗ₜ 1 = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rfl
    | add b c hb hc => rw [map_add, map_add, map_add, hb, hc]

/-- A point of a torus that moves no function is central. -/
private theorem rTensor_comul_of_grading {φ : H →ₐc[k] AddMonoidAlgebra k X} {K : Type u}
    [CommRing K] [Algebra k K] {τ : Multiplicative X →* K} (hτ : ∀ x, τ (.ofAdd x) ≠ 1 →
      ∀ b ∈ (innerAction φ).grading x, b = 0) (a : H) :
    ((AddMonoidAlgebra.lift k K X τ).comp
      (φ : H →ₐ[k] AddMonoidAlgebra k X)).toLinearMap.rTensor H (Coalgebra.comul a) =
    ((AddMonoidAlgebra.lift k K X τ).comp
      (φ : H →ₐ[k] AddMonoidAlgebra k X)).toLinearMap.rTensor H
        (TensorProduct.comm k H H (Coalgebra.comul a)) := by
  let g₀ : Points k H (K ⊗[k] H) := Points.ofAlgHom k H Algebra.TensorProduct.includeRight
  let τ' : Multiplicative X →* K ⊗[k] H :=
    ((Algebra.TensorProduct.includeLeft : K →ₐ[k] K ⊗[k] H) : K →* K ⊗[k] H).comp τ
  have h : (innerAction φ).act τ' g₀ = g₀ := by
    refine Points.toAlgHom_injective (AlgHom.ext fun b => ?_)
    refine (CharacterAction.pointHom_act_apply _ τ' g₀ b).trans (Eq.trans ?_
      (congrArg (pointHom g₀) ((innerAction φ).sum_coaction b)))
    rw [Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : τ (Multiplicative.ofAdd x) = 1
    · have h : τ' (Multiplicative.ofAdd x) = τ (Multiplicative.ofAdd x) ⊗ₜ 1 := rfl
      rw [h, hx, ← Algebra.TensorProduct.one_def, mul_one]
    · rw [hτ x hx _ (CharacterAction.coeff_coaction_mem _ b x), map_zero, zero_mul]
  rw [SatakeTheory.Parabolic.innerAction, mul_inv_eq_iff_eq_mul, ← pointsMap_torusPoint, torusPoint,
    Points.pointsMap_ofAlgHom] at h
  exact rTensor_comul_of_mul_eq h a

section Roots

variable {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι Y : Type*} [Finite ι] [AddCommGroup Y]
  {R : RootDatum ι X Y} (F : RootDecomposition φ R) [IsAlgClosed k] [CharZero k]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [Module.Free ℤ X]

include F

/-- A character that is a rational combination of roots on the torus is trivial. -/
private theorem eq_one_of_smul_mem_rootSpan {χ : H} (hχ : IsGroupLikeElem k χ) {x : X}
    (hx : φ χ = AddMonoidAlgebra.single x 1) {n : ℤ} (hn : n ≠ 0) (hnx : n • x ∈ R.rootSpan ℤ) :
    χ = 1 := by
  have := Fintype.ofFinite ι
  have hlie : ∀ m : X →+ k, PointDerivation.toForm k H (torusLie φ m) χ = m x := fun m => by
    rw [toForm_torusLie, hx, characterForm_single, one_mul]
  have hco : ∀ i, R.coroot' i x = 0 := fun i => by
    have h := hlie (corootMap k R i)
    rw [← F.lie_neg, toForm_lie_eq_zero hχ, corootMap_apply] at h
    exact_mod_cast h.symm
  have hform : R.RootForm x = 0 := LinearMap.ext fun y => by
    simp [RootPairing.rootForm_apply_apply, hco]
  have h0 : n • x = 0 := by
    have h := R.disjoint_rootSpan_ker_rootForm.le_bot (x := n • x)
      ⟨hnx, by rw [SetLike.mem_coe, LinearMap.mem_ker, map_smul, hform, smul_zero]⟩
    simpa using h
  have hx0 : x = 0 := (smul_eq_zero.1 h0).resolve_left hn
  refine eq_one_of_isGroupLikeElem hχ fun ξ => ?_
  obtain ⟨m, c, rfl⟩ := F.exists_eq_add_sum ξ
  rw [map_add, LinearMap.add_apply, hlie, hx0, map_zero, zero_add, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h := toForm_lie_eq_zero hχ (torusLie φ (corootMap k R i)) (F.rootVec i)
  rw [F.lie_torus, map_smul, LinearMap.smul_apply, corootMap_apply] at h
  rw [map_smul, LinearMap.smul_apply, (smul_eq_zero.1 h).resolve_left ?_, smul_zero]
  simp

/-- The torus acts by conjugation with sums of roots as weights. -/
private theorem eq_zero_of_mem_grading {Q : AddSubgroup X} (hQ : ∀ i, R.root i ∈ Q) {x : X}
    (hx : x ∉ Q) {a : H} (ha : a ∈ (innerAction φ).grading x) : a = 0 := by
  classical
  suffices h : a ∈ generatedIdeal (⊤ : Submodule k (PointDerivation k H)) by
    rwa [generatedIdeal_top] at h
  refine (mem_generatedIdeal _).2 fun ψ hψ => ?_
  induction hψ using Algebra.adjoin_induction generalizing x a with
  | mem ψ hψ =>
    obtain ⟨ξ, -, rfl⟩ := hψ
    refine (forall_toForm_eq_zero_iff_mem_torusRootSpan F (S := (· ∈ Q)) Q.zero_mem).2 ?_ x hx a ha
    have h : {i | R.root i ∈ Q} = Set.univ := Set.eq_univ_of_forall hQ
    rw [h, RootDecomposition.torusRootSpan, RootDecomposition.rootSpan, Set.image_univ,
      F.span_eq_top]
    trivial
  | algebraMap r =>
    rw [LinearMap.convAlgebraMap_apply, counit_eq_zero_of_mem _ ha fun h => hx (h ▸ Q.zero_mem)]
    simp
  | add ψ ψ' _ _ h h' => rw [WithConv.ofConv_add, LinearMap.add_apply, h hx ha, h' hx ha, add_zero]
  | mul ψ ψ' _ _ h h' =>
    rw [LinearMap.convMul_apply]
    have ht := (innerAction φ).comul_mem x ha
    generalize Coalgebra.comul (R := k) a = t at ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨y, z, hyz, b, hb, c, hc, rfl⟩ := ht
      rw [TensorProduct.map_tmul, LinearMap.mul'_apply]
      by_cases hy : y ∈ Q
      · rw [h' (fun hz => hx (hyz ▸ Q.add_mem hy hz)) hc, mul_zero]
      · rw [h hy hb, zero_mul]
    | zero => rw [map_zero, map_zero]
    | add t t' _ _ ht ht' => rw [map_add, map_add, ht, ht', add_zero]
    | smul c t _ ht => rw [map_smul, map_smul, ht, smul_zero]

/-- **A point of the torus where the roots are `1` is central.** -/
theorem RootDecomposition.rTensor_comul_torusPoint {K : Type u} [CommRing K] [Algebra k K]
    {τ : Multiplicative X →* K} (hτ : ∀ i, τ (.ofAdd (R.root i)) = 1) (a : H) :
    let z : H →ₐ[k] K := (AddMonoidAlgebra.lift k K X τ).comp (φ : H →ₐ[k] AddMonoidAlgebra k X)
    z.toLinearMap.rTensor H (Coalgebra.comul a) =
      z.toLinearMap.rTensor H (TensorProduct.comm k H H (Coalgebra.comul a)) :=
  rTensor_comul_of_grading (fun _ hx _ => eq_zero_of_mem_grading F
    (Q := (MonoidHom.ker τ.toHomUnits).toAddSubgroup') (fun i => Units.ext (hτ i))
      fun h => hx (congrArg Units.val h)) a

end Roots

/-- **A point of the torus where the positive roots are `1` is central.** -/
theorem BorelTorus.rTensor_comul_torusPoint [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H)
    (P : BorelTorus k H X) {K : Type u} [CommRing K] [Algebra k K] {τ : Multiplicative X →* K}
    (hτ : ∀ α ∈ P.positiveRoots, τ (.ofAdd α) = 1) (a : H) :
    let z : H →ₐ[k] K := (AddMonoidAlgebra.lift k K X τ).comp (P.torus : H →ₐ[k] _)
    z.toLinearMap.rTensor H (Coalgebra.comul a) =
      z.toLinearMap.rTensor H (TensorProduct.comm k H H (Coalgebra.comul a)) := by
  obtain ⟨ι, _, R, _, _, ⟨F⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun _ hξ =>
    hH.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus hξ
  obtain ⟨b, hb⟩ := F.exists_base_borel_eq
  have hpos (i) (hi : b.IsPos i) : τ (.ofAdd (R.root i)) = 1 :=
    hτ _ (F.positiveRoots_eq hb ▸ ⟨i, hi, rfl⟩)
  refine F.rTensor_comul_torusPoint (fun i => ?_) a
  by_cases hi : b.IsPos i
  · exact hpos i hi
  · have h := hpos (R.reflectionPerm i i) ((RootPairing.Base.IsPos.neg_iff_not b i).2 hi)
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, ofAdd_neg] at h
    have h' := map_mul τ (.ofAdd (R.root i))⁻¹ (.ofAdd (R.root i))
    rw [inv_mul_cancel, map_one, h, one_mul] at h'
    exact h'.symm

/-- **Central points of a reductive group with given valuations of the characters.** -/
theorem exists_central_point [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
    (hH : IsReductive k H) {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K]
    {V : ValuationSubring K} {ϖ : H → K} (h0 : ∀ χ, IsGroupLikeElem k χ → ϖ χ ≠ 0)
    (hmul : ∀ χ χ', IsGroupLikeElem k χ → IsGroupLikeElem k χ' →
      V.valuation (ϖ (χ * χ')) = V.valuation (ϖ χ * ϖ χ')) :
    ∃ z : H →ₐ[k] K,
      (∀ a, z.toLinearMap.rTensor H (Coalgebra.comul a) =
        z.toLinearMap.rTensor H (TensorProduct.comm k H H (Coalgebra.comul a))) ∧
      ∀ χ, IsGroupLikeElem k χ → V.valuation (z χ) = V.valuation (ϖ χ) := by
  have := hH.1
  obtain ⟨X, _, _, _, φ, hφ, hmax⟩ := exists_minimal_isTorus_ker (k := k) (H := H)
  obtain ⟨ι, _, R, -, -, ⟨F⟩⟩ := hH.exists_rootDecomposition hφ fun ξ hξ =>
    hH.mem_range_torusLieHom_of_forall_lie_eq_zero hφ hmax hξ
  choose ρ hρ using fun χ : GroupLike k H =>
    AddMonoidAlgebra.isGroupLikeElem_iff_mem_range_single_one.1 (χ.2.map φ)
  let r : Additive (GroupLike k H) →+ X := AddMonoidHom.mk' (fun χ => ρ χ.toMul) fun χ χ' =>
    AddMonoidAlgebra.single_left_injective (one_ne_zero' k) (by
      refine (hρ _).trans ((map_mul φ _ _).trans ?_)
      rw [← hρ, ← hρ, AddMonoidAlgebra.single_mul_single, one_mul])
  let g : GroupLike k H →* V.ValueGroupˣ := MonoidHom.mk'
    (fun χ => Units.mk0 (V.valuation (ϖ χ)) ((map_ne_zero _).2 (h0 _ χ.2)))
    fun χ χ' => Units.ext ((hmul _ _ χ.2 χ'.2).trans (map_mul _ _ _))
  obtain ⟨t, ht, hv⟩ := exists_character_lift (R.rootSpan ℤ) (ρ := r)
    (fun χ n hn h => congrArg Additive.ofMul (GroupLike.val_injective
      (eq_one_of_smul_mem_rootSpan F χ.toMul.2 (hρ χ.toMul).symm hn h)))
    (v := Units.map (V.valuation : K →* V.ValueGroup)) (g := g.toAdditive)
    fun χ => ⟨Units.mk0 (ϖ χ.toMul) (h0 _ χ.toMul.2), Units.ext rfl⟩
  let τ : Multiplicative X →* K := (Units.coeHom K).comp t.toMultiplicativeLeft
  refine ⟨(AddMonoidAlgebra.lift k K X τ).comp (φ : H →ₐ[k] AddMonoidAlgebra k X), fun a => ?_,
    fun χ hχ => ?_⟩
  · exact F.rTensor_comul_torusPoint (fun i => congrArg (fun c : Additive Kˣ => (c.toMul : K))
      (ht _ (Submodule.subset_span ⟨i, rfl⟩))) a
  · have h := congrArg Units.val (hv (Additive.ofMul ⟨χ, hχ⟩))
    refine Eq.trans (congrArg V.valuation ?_) h
    change AddMonoidAlgebra.lift k K X τ (φ χ) = _
    rw [← hρ ⟨χ, hχ⟩, AddMonoidAlgebra.lift_single, one_smul]
    rfl

end HopfAlgebra
