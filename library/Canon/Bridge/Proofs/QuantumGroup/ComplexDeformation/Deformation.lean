import Canon.Bridge.Proofs.QuantumGroup.ComplexDeformation.SingularMultiplicity
import Canon.Bridge.Proofs.QuantumGroup.ComplexDeformation.UqModule
import Canon.Lemmas.QuantumGroup.HighestWeight.WeightsSimple
import Canon.Lemmas.RootSystem.WordPositivity
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.DeformationCriterion
import Canon.QuantumGroup.Deformation
import Mathlib.Algebra.Category.ModuleCat.Algebra

/-!
# The deformation of a module as a quantum deformation

Let `V` be a module of a simple Lie algebra, read as a module of Serre's Lie algebra of a datum.
The sum of the simple modules of the quantum group with the multiplicities of the primitive
vectors of `V` is, as a weight representation, a quantum deformation of `V`: at parameter one the
singular vectors of `V` are its primitive vectors, and they determine the weight multiplicities.

## Main results

* `Bridge.ComplexDeformation.exists_isQuantumDeformation`
* `Bridge.ComplexDeformation.span_primitive_eq_top`
-/

noncomputable section

open ModuleCat

namespace Bridge.ComplexDeformation

open QuantumGroup
open Canon.WeightRepresentation (singular mem_singular ofLieModule piRep)

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [LieAlgebra.IsSimple ℂ g] {ι : Type*} [Fintype ι] [DecidableEq ι] {H : LieSubalgebra ℂ g}
  {b : LieAlgebra.Basis ι H} {C : CartanDatum ι} {hC : ∀ i j, C.cartan i j = b.A j i}
  {hd : ∃ i, C.d i = 1}
  {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
  [FiniteDimensional ℂ V]
  {I : Type} [DecidableEq I] {D : Canon.CartanDatum I} {e : I ≃ ι}
  {V' : Type} [AddCommGroup V'] [Module ℂ V'] [LieRingModule (D.lieAlgebra ℂ) V']
  [LieModule ℂ (D.lieAlgebra ℂ) V'] [FiniteDimensional ℂ V']

/-- A datum with the matrix and symmetrisers of one of finite type has finite type. -/
theorem IsDatumMatch.isFiniteType {I' ι' : Type*} [Fintype ι'] {D' : Canon.CartanDatum I'}
    {C' : CartanDatum ι'} {e' : I' ≃ ι'} (h : IsDatumMatch D' C' e') (hD : D'.IsFiniteType) :
    C'.IsFiniteType := by
  classical
  have := hD.1
  let := Fintype.ofFinite I'
  intro β hβ
  have h0 : Finsupp.equivFunOnFinite.symm (β ∘ e') ≠ 0 := fun h0 => hβ (funext fun i => by
    simpa using DFunLike.congr_fun h0 (e'.symm i))
  refine (hD.2 _ h0).trans_eq ?_
  rw [CartanDatum.rootNorm_eq_sum, Finset.sum_comm,
    ← Finsupp.univ_sum_single (Finsupp.equivFunOnFinite.symm _), map_sum, ← e'.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, LinearMap.sum_apply, ← e'.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Canon.CartanDatum.dot, h.cartan, h.d_eq]
  ring

variable (h : IsDatumMatch D C e) {hD : D.IsFiniteType} (ψ : V ≃ₗ[ℂ] V')
  (he : ∀ i v, ψ ⁅b.e (e i), v⁆ = ⁅D.lieE ℂ i, ψ v⁆)
  (hh : ∀ i v, ψ ⁅b.h (e i), v⁆ = ⁅D.lieH ℂ i, ψ v⁆)

include hD he hh

omit [FiniteDimensional ℂ g] [LieAlgebra.IsSimple ℂ g] [FiniteDimensional ℂ V] [DecidableEq ι] in
/-- At parameter one the singular vectors are the primitive vectors. -/
theorem finrank_singular_ofLieModule (ν : I → ℤ) :
    Module.finrank ℂ (singular (ofLieModule V' hD) ν) =
      Module.finrank ℂ (b.primitiveVectorSpace V (reindexWeight e ν)) := by
  have hmap : singular (ofLieModule V' hD) ν =
      (b.primitiveVectorSpace V (reindexWeight e ν)).map ψ.toLinearMap := by
    ext w
    obtain ⟨v, rfl⟩ := ψ.surjective w
    refine mem_singular.trans (Iff.trans ?_
      ((Submodule.mem_map_equiv (e := ψ) _).trans (by rw [ψ.symm_apply_apply])).symm)
    refine (and_comm.trans (and_congr ?_ ?_))
    · refine e.forall_congr fun {i} => ?_
      change ⁅D.lieE ℂ i, ψ v⁆ = 0 ↔ ⁅b.e (e i), v⁆ = 0
      rw [← he, LinearEquiv.map_eq_zero_iff]
    · refine (Canon.WeightRepresentation.mem_lieWeightSpace (V := V')).trans
        (e.forall_congr fun {i} => ?_)
      change ⁅D.lieH ℂ i, ψ v⁆ = (ν i : ℂ) • ψ v ↔ _
      rw [← hh, ← map_smul, ψ.injective.eq_iff, reindexWeight_apply, e.symm_apply_apply]
  exact (congrArg (fun N : Submodule ℂ V' => Module.finrank ℂ N) hmap).trans
    (LinearEquiv.finrank_map_eq ψ _)

omit [FiniteDimensional ℂ g] [LieAlgebra.IsSimple ℂ g] [FiniteDimensional ℂ V] [DecidableEq ι] in
/-- The weights of primitive vectors are finitely many. -/
theorem exists_finset_primitive :
    ∃ S : Finset (ι → ℤ), ∀ x, x ∉ S → Module.finrank ℂ (b.primitiveVectorSpace V x) = 0 := by
  classical
  obtain ⟨t, ht⟩ := (ofLieModule V' hD).exists_weights
  refine ⟨t.image (reindexWeight e), fun x hx => ?_⟩
  obtain ⟨ν, rfl⟩ := (reindexWeight e).surjective x
  rw [← finrank_singular_ofLieModule (hD := hD) ψ he hh ν,
    show singular (ofLieModule V' hD) ν = ⊥ from le_bot_iff.1 (le_of_le_of_eq
      (fun w hw => (mem_singular.1 hw).1)
      (ht ν fun hν => hx (Finset.mem_image_of_mem _ hν))), finrank_bot]

include h in
/-- A deformation of a module is, as a weight representation, a quantum deformation. -/
theorem exists_isQuantumDeformation {q : ℂˣ} (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    ∃ (W : Canon.WeightRepresentation D.weightLattice q)
      (χ : deformation b V C hC hd q hq ≃ₗ[ℂ] W.space),
      (∀ i m, χ (Uq.E ℂ q (RootDatum.rootLattice C) (e i) • m) = W.E i (χ m)) ∧
      (∀ i m, χ (Uq.F ℂ q (RootDatum.rootLattice C) (e i) • m) = W.F i (χ m)) ∧
      (∀ μ m, χ m ∈ W.weightSpace μ ↔
        m ∈ QuantumGroup.weightSpace q (RootDatum.rootLattice C) (deformation b V C hC hd q hq)
          (C.weight (reindexWeight e μ))) ∧
      Canon.WeightRepresentation.IsQuantumDeformation V' W := by
  classical
  have hCf := h.isFiniteType hD
  have hq' : ∀ n : ℕ, 0 < n → q ^ n ≠ 1 := fun n hn => hq n hn.ne'
  obtain ⟨S, hS⟩ := exists_finset_primitive (hD := hD) ψ he hh
  let m : (ι → ℤ) → ℕ := fun x => Module.finrank ℂ (b.primitiveVectorSpace V x)
  let J : Type _ := Σ x : S, Fin (m x.1)
  let J₀ := Fin (Fintype.card J)
  let σ : J₀ ≃ J := (Fintype.equivFin J).symm
  let x : J₀ → ι → ℤ := fun j => (σ j).1.1
  let l : J₀ → I → ℤ := fun j => (reindexWeight e).symm (x j)
  have hsing : ∀ ν, Module.finrank ℂ (singular (ofLieModule V' hD) ν) =
      Nat.card {j // l j = ν} := by
    intro ν
    rw [finrank_singular_ofLieModule (hD := hD) ψ he hh ν]
    have e₁ : {j // l j = ν} ≃ {p : J // p.1.1 = reindexWeight e ν} :=
      σ.subtypeEquiv fun j => by simp [l, x, AddEquiv.symm_apply_eq]
    rw [Nat.card_congr e₁]
    by_cases hν : reindexWeight e ν ∈ S
    · have e₂ : {p : J // p.1.1 = reindexWeight e ν} ≃ Fin (m (reindexWeight e ν)) :=
        { toFun := fun p => Fin.cast (by rw [p.2]) p.1.2
          invFun := fun r => ⟨⟨⟨_, hν⟩, r⟩, rfl⟩
          left_inv := by
            rintro ⟨⟨⟨y, hy⟩, r⟩, hp⟩
            obtain rfl : y = reindexWeight e ν := hp
            rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e₂, Nat.card_fin]
    · have : IsEmpty {p : J // p.1.1 = reindexWeight e ν} := ⟨fun p => hν (p.2 ▸ p.1.1.2)⟩
      rw [Nat.card_of_isEmpty]
      exact hS _ hν
  have hl : ∀ j, D.weightLattice.IsDominant (l j) := fun j => by
    obtain ⟨v, hv⟩ : ∃ v : singular (ofLieModule V' hD) (l j), v ≠ 0 := by
      have : Nonempty {j' // l j' = l j} := ⟨⟨j, rfl⟩⟩
      have : Nontrivial (singular (ofLieModule V' hD) (l j)) :=
        Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [hsing]; exact Nat.card_pos)
      exact exists_ne 0
    exact Canon.WeightRepresentation.isDominant_of_singular_one hD _ v.2
      fun h0 => hv (Subtype.ext h0)
  have hx : ∀ j, C.IsDominant (x j) := fun j i => by
    obtain ⟨i, rfl⟩ := e.surjective i
    have h1 := hl j i
    change 0 ≤ x j (e i) at h1
    exact h1
  let M : J₀ → Type _ := fun j =>
    SimpleModule q (RootDatum.rootLattice C) (C.weight (x j))
  have hfin : ∀ j, FiniteDimensional ℂ (M j) := fun j =>
    finiteDimensional_simpleModule hCf hq (hx j)
  have hvac : ∀ j, simpleVac q (RootDatum.rootLattice C) (C.weight (x j)) ∈
      QuantumGroup.weightSpace q (RootDatum.rootLattice C) (M j) (C.weight (x j)) := fun j =>
    K_smul_simpleVac q (RootDatum.rootLattice C) _
  have hM : ∀ j, ⨆ y : ι → ℤ,
      QuantumGroup.weightSpace q (RootDatum.rootLattice C) (M j) (C.weight y) = ⊤ := fun j => by
    rw [eq_top_iff, ← Uq.iSup_weightSpace_of_span (hvac j)
      (E_smul_simpleVac q (RootDatum.rootLattice C) _)
      (span_simpleVac q (RootDatum.rootLattice C) _)]
    refine iSup₂_le fun wt hwt => ?_
    obtain ⟨ν, -, rfl⟩ := hwt
    exact le_iSup (fun y : ι → ℤ =>
      QuantumGroup.weightSpace q (RootDatum.rootLattice C) (M j) (C.weight y)) _
  let L := fun j => ofUqModule (M j) hq (hM j) h
  -- the deformation is the product of the modules
  let N : J → Type _ := fun p => SimpleModule q (RootDatum.rootLattice C) (C.weight p.1.1)
  let f₀ : deformation b V C hC hd q hq →ₗ[Uq ℂ q (RootDatum.rootLattice C)] ∀ p, N p :=
    LinearMap.pi fun p =>
      LinearMap.proj (R := Uq ℂ q (RootDatum.rootLattice C)) p.2 ∘ₗ
        DirectSum.component (Uq ℂ q (RootDatum.rootLattice C)) (ι → ℤ)
          (fun y => Fin (m y) → SimpleModule q (RootDatum.rootLattice C) (C.weight y)) p.1.1
  have hf₀ : Function.Bijective f₀ := by
    constructor
    · refine (injective_iff_map_eq_zero f₀).2 fun u hu =>
        DirectSum.ext_component (Uq ℂ q (RootDatum.rootLattice C)) fun y => funext fun r => ?_
      by_cases hy : y ∈ S
      · exact congrFun hu ⟨⟨y, hy⟩, r⟩
      · exact absurd r.2 (by simp [hS y hy])
    · intro u
      refine ⟨∑ y : S, DirectSum.lof (Uq ℂ q (RootDatum.rootLattice C)) (ι → ℤ)
        (fun y => Fin (m y) → SimpleModule q (RootDatum.rootLattice C) (C.weight y)) y.1
        (fun r => u ⟨y, r⟩), funext fun p => ?_⟩
      change DirectSum.component (Uq ℂ q (RootDatum.rootLattice C)) (ι → ℤ)
        (fun y => Fin (m y) → SimpleModule q (RootDatum.rootLattice C) (C.weight y)) p.1.1
          (∑ y : S, _) p.2 = u p
      rw [map_sum, Finset.sum_eq_single p.1 (fun y _ hy => by
          rw [DirectSum.component.of, dif_neg fun hh => hy (Subtype.ext hh)])
        (by simp), DirectSum.component.lof_self]
  let T : deformation b V C hC hd q hq ≃ₗ[Uq ℂ q (RootDatum.rootLattice C)] ∀ j, M j :=
    (LinearEquiv.ofBijective f₀ hf₀).trans
      (LinearEquiv.piCongrLeft' (Uq ℂ q (RootDatum.rootLattice C)) N σ.symm)
  let f := T.toLinearMap
  have hf : Function.Bijective f := T.bijective
  let χ : deformation b V C hC hd q hq ≃ₗ[ℂ] (piRep L).space :=
    (((LinearEquiv.ofBijective f hf).restrictScalars ℂ).trans
      (LinearEquiv.piCongrRight fun j => coordEquiv (k := ℂ) (M j)))
  have hχ : ∀ u j, χ u j = coordEquiv (k := ℂ) (M j) (f u j) := fun _ _ => rfl
  refine ⟨piRep L, χ, fun i u => funext fun j => ?_, fun i u => funext fun j => ?_,
    fun μ u => ?_, Canon.WeightRepresentation.isQuantumDeformation_of_finrank hD hq'
      fun μ => ?_⟩
  · rw [hχ, map_smul, Pi.smul_apply]
    exact (ofUqModule_E_apply (M j) hq (hM j) h i _).symm
  · rw [hχ, map_smul, Pi.smul_apply]
    exact (ofUqModule_F_apply (M j) hq (hM j) h i _).symm
  · refine (Canon.WeightRepresentation.mem_piRep_weightSpace L).trans
      ⟨fun hu y => ?_, fun hu j => ?_⟩
    · refine hf.1 ?_
      rw [map_smul, LinearMap.map_smul_of_tower]
      funext j
      exact (mem_ofUqModule_weightSpace (M j) hq (hM j) h).1 (hu j) y
    · exact (mem_ofUqModule_weightSpace (M j) hq (hM j) h).2
        (map_mem_weightSpace ((LinearMap.proj j).comp f) hu)
  · rw [Canon.WeightRepresentation.finrank_piRep_weightSpace]
    refine (finrank_weightSpace_eq_sum_generic hD hq' l hl L
      (fun j => coordEquiv (k := ℂ) (M j) (simpleVac q (RootDatum.rootLattice C) (C.weight (x j))))
      (fun j => (mem_singular_ofUqModule (M j) hq (hM j) h).2
        ⟨?_, E_smul_simpleVac q (RootDatum.rootLattice C) _⟩)
      (fun j => (LinearEquiv.map_ne_zero_iff _).2 (simpleVac_ne_zero _ _ _))
      (fun j => span_monomialF_ofUqModule (M j) hq (hM j) h (hvac j)
        (E_smul_simpleVac q (RootDatum.rootLattice C) _)
        (span_simpleVac q (RootDatum.rootLattice C) _))
      (ofLieModule V' hD) hsing μ).symm
    simp only [l, AddEquiv.apply_symm_apply]
    exact hvac j

omit hD he hh

omit [Fintype ι] [DecidableEq ι] [DecidableEq I] in
/-- A module of the quantum group that is a weight representation is generated by its primitive
weight vectors. -/
theorem span_primitive_eq_top (hD : D.IsFiniteType) {q : ℂˣ}
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {M : Type*} [AddCommGroup M] [Module ℂ M]
    [Module (Uq ℂ q (RootDatum.rootLattice C)) M]
    [IsScalarTower ℂ (Uq ℂ q (RootDatum.rootLattice C)) M]
    {W : Canon.WeightRepresentation D.weightLattice q} (χ : M ≃ₗ[ℂ] W.space)
    (hE : ∀ i m, χ (Uq.E ℂ q (RootDatum.rootLattice C) (e i) • m) = W.E i (χ m))
    (hF : ∀ i m, χ (Uq.F ℂ q (RootDatum.rootLattice C) (e i) • m) = W.F i (χ m))
    (hW : ∀ μ m, χ m ∈ W.weightSpace μ ↔ m ∈ QuantumGroup.weightSpace q
      (RootDatum.rootLattice C) M (C.weight (reindexWeight e μ))) :
    Submodule.span (Uq ℂ q (RootDatum.rootLattice C))
      {v : M | (∃ x : ι → ℤ, v ∈ QuantumGroup.weightSpace q (RootDatum.rootLattice C) M
        (C.weight x)) ∧ ∀ i, Uq.E ℂ q (RootDatum.rootLattice C) i • v = 0} = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  have key : (⊤ : Submodule ℂ W.space) ≤ ((Submodule.span (Uq ℂ q (RootDatum.rootLattice C))
      {v : M | (∃ x : ι → ℤ, v ∈ QuantumGroup.weightSpace q (RootDatum.rootLattice C) M
        (C.weight x)) ∧ ∀ i, Uq.E ℂ q (RootDatum.rootLattice C) i • v = 0}).restrictScalars
          ℂ).map χ.toLinearMap := by
    rw [← (W.isSingularlyGenerated_of_generic hD fun n hn => hq n hn.ne').eq_top]
    refine Canon.lowerSpan_le ?_ ?_
    · rintro w ⟨μ, -, hw⟩
      obtain ⟨v, rfl⟩ := χ.surjective w
      obtain ⟨hw, hEw⟩ := mem_singular.1 hw
      refine ⟨v, Submodule.subset_span ⟨⟨_, (hW μ v).1 hw⟩, fun i => ?_⟩, rfl⟩
      obtain ⟨i, rfl⟩ := e.surjective i
      exact χ.injective (by rw [hE, hEw, map_zero])
    · rintro i _ ⟨v, hv, rfl⟩
      exact ⟨_, Submodule.smul_mem _ (Uq.F ℂ q (RootDatum.rootLattice C) (e i)) hv, hF i v⟩
  obtain ⟨v', hv', hvv'⟩ := key (Submodule.mem_top (x := χ v))
  rwa [← χ.injective hvv']

end Bridge.ComplexDeformation

end
