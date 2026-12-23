import Canon.Bridge.Proofs.FockRosly.SymbolAction
import Canon.Lemmas.QuantumGroup.HadicWeightRep
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.WeightFunctor

/-!
# The classical action on a weight representation of the h-adic quantum group

In finite type an isomorphism `U_ħ ≅ U(𝔤)⟦ħ⟧` that fixes the `H i` gives an action of Serre's Lie
algebra on every weight representation, whatever the square lengths of the simple roots are: `H i`
acts by the coroot, `e i` and `f i` shift the weights by the simple roots, morphisms are linear for
it, and a weight vector killed by the `E i` is killed by the `e i`.

## Main definitions

* `Bridge.FockRosly.restoredAction`: the action of the enveloping algebra.

## Main results

* `Bridge.FockRosly.restoredAction_natural`: morphisms intertwine the actions.
* `Bridge.FockRosly.restoredAction_E_mem`: the action of `e i` raises weights by `α i`.
* `Bridge.FockRosly.restoredAction_E_eq_zero`: highest vectors are highest for the action.
-/

noncomputable section

open PowerSeries
open CartanMatrix (Generators)

namespace Bridge.FockRosly

open QuantumGroup (HadicWeightRep IsCartanForm)
open QuantumGroup.HadicWeightRep (weightSpace mem_weightSpace)
open Canon (adicEval adicEval_C adicEval_eq adicEval_intertwine constSeries)
open Canon.FormalQuantumGroup
open Canon.FormalQuantumGroup.Classical (serreGen lie_H_E lie_H_F lie_E_F_self)

attribute [local instance] Canon.WeightRepresentation.endAlgebra
  Canon.WeightRepresentation.endAlgebra_isScalarTower
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)} {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} [Fact (∀ i, α i ∈ Λ)] {D : Canon.CartanDatum ι}
  (hA : ∀ i j, 2 * B (α i) (α j) = B (α i) (α i) * (D.a i j : ℂ))
  (τ : EnvelopingTrivialisation D (scaling B α)) (M : HadicWeightRep Λ B α)

/-- The action of the formal quantum group on a weight representation. -/
def formalAction :
    Canon.FormalQuantumGroup D.a (scaling B α) →ₐ[ℂ] Module.End ℂ⟦X⟧ M.M :=
  liftEval (symbolAction M) fun _ h => adicEval_symbolAction_rel hA M h

/-- The action of the enveloping algebra of Serre's Lie algebra on a weight representation,
through the isomorphism. -/
def restoredAction : UniversalEnvelopingAlgebra ℂ (D.lieAlgebra ℂ) →ₐ[ℂ]
    Module.End ℂ⟦X⟧ M.M :=
  (formalAction hA M).comp (τ.equiv.symm.toAlgHom.comp (constSeries ℂ _))

/-- The extension of `restoredAction` to series is the action of `U_ħ` through the isomorphism. -/
theorem adicEval_restoredAction
    (u : PowerSeries (UniversalEnvelopingAlgebra ℂ (D.lieAlgebra ℂ))) :
    adicEval (restoredAction hA τ M) u = formalAction hA M (τ.equiv.symm u) :=
  (AlgHom.congr_fun (adicEval_eq (restoredAction hA τ M)
    ((formalAction hA M).comp τ.equiv.symm.toAlgHom) (fun _ => rfl) (by
      change formalAction hA M (τ.equiv.symm PowerSeries.X) = _
      rw [τ.symm_X, formalAction, liftEval_mk, Canon.adicEval_X])) u).symm

/-- A series in the symbols acts as its image acts through the restored action. -/
theorem adicEval_restoredAction_extend (u : PowerSeries (Free ι ℂ)) :
    adicEval (restoredAction hA τ M) (Canon.HAdic.extend τ.series u) =
      adicEval (symbolAction M) u := by
  rw [adicEval_restoredAction, ← τ.equiv_mk, AlgEquiv.symm_apply_apply, formalAction,
    liftEval_mk]

/-- The series of a symbol acts as the symbol. -/
theorem adicEval_restoredAction_series (x : Free ι ℂ) :
    adicEval (restoredAction hA τ M) (τ.series x) = symbolAction M x := by
  rw [adicEval_restoredAction, τ.symm_series, formalAction, liftEval_mk, adicEval_C]

/-- The generator `h i` acts by the coroot. -/
theorem restoredAction_H (i : ι) :
    restoredAction hA τ M (UniversalEnvelopingAlgebra.ι ℂ (serreGen D ℂ (Generators.H i))) =
      M.H (coroot B α i) := by
  change formalAction hA M (τ.equiv.symm (PowerSeries.C _)) = _
  rw [← τ.series_H, τ.symm_series, formalAction, liftEval_mk, adicEval_C, symbolAction_H]

/-- Each element of the enveloping algebra acts as a series in the symbols. -/
theorem exists_series_restoredAction (x : UniversalEnvelopingAlgebra ℂ (D.lieAlgebra ℂ)) :
    ∃ u : PowerSeries (Free ι ℂ), restoredAction hA τ M x = adicEval (symbolAction M) u := by
  obtain ⟨u, hu⟩ := RingCon.mk'_surjective
    (c := (definingIdeal D.a (scaling B α)).ringCon) (τ.equiv.symm (PowerSeries.C x))
  refine ⟨u, ?_⟩
  change formalAction hA M (τ.equiv.symm (PowerSeries.C x)) = _
  rw [show τ.equiv.symm (PowerSeries.C x) =
      Canon.FormalQuantumGroup.mk D.a (scaling B α) u from hu.symm, formalAction, liftEval_mk]

omit M in
/-- A linear map that intertwines the symbols intertwines the restored actions. -/
theorem restoredAction_intertwine {M N : HadicWeightRep Λ B α} (f : M.M →ₗ[ℂ⟦X⟧] N.M)
    (h : ∀ a, f ∘ₗ symbolAction M a = symbolAction N a ∘ₗ f)
    (x : UniversalEnvelopingAlgebra ℂ (D.lieAlgebra ℂ)) :
    f ∘ₗ restoredAction hA τ M x = restoredAction hA τ N x ∘ₗ f := by
  obtain ⟨u, hu⟩ := RingCon.mk'_surjective
    (c := (definingIdeal D.a (scaling B α)).ringCon) (τ.equiv.symm (PowerSeries.C x))
  change f ∘ₗ formalAction hA M (τ.equiv.symm (PowerSeries.C x)) =
    formalAction hA N (τ.equiv.symm (PowerSeries.C x)) ∘ₗ f
  rw [show τ.equiv.symm (PowerSeries.C x) =
      Canon.FormalQuantumGroup.mk D.a (scaling B α) u from hu.symm, formalAction, formalAction,
    liftEval_mk, liftEval_mk]
  exact adicEval_intertwine _ _ f h u

omit M in
/-- Morphisms intertwine the restored actions. -/
theorem restoredAction_natural {M N : HadicWeightRep Λ B α} (f : M ⟶ N)
    (x : UniversalEnvelopingAlgebra ℂ (D.lieAlgebra ℂ)) :
    f.hom ∘ₗ restoredAction hA τ M x = restoredAction hA τ N x ∘ₗ f.hom :=
  restoredAction_intertwine hA τ f.hom (symbolAction_natural f) x

/-- An element of `𝔥` killed by the simple roots commutes with the restored action. -/
theorem commute_H_restoredAction {x : 𝔥} (hx : ∀ i, α i x = 0)
    (y : UniversalEnvelopingAlgebra ℂ (D.lieAlgebra ℂ)) :
    Commute (M.H x) (restoredAction hA τ M y) :=
  restoredAction_intertwine hA τ (M.H x) (H_comp_symbolAction M hx) y

/-- The restored action turns brackets into commutators. -/
theorem restoredAction_lie (x y : D.lieAlgebra ℂ) :
    restoredAction hA τ M (UniversalEnvelopingAlgebra.ι ℂ ⁅x, y⁆) =
      restoredAction hA τ M (UniversalEnvelopingAlgebra.ι ℂ x) *
          restoredAction hA τ M (UniversalEnvelopingAlgebra.ι ℂ y) -
        restoredAction hA τ M (UniversalEnvelopingAlgebra.ι ℂ y) *
          restoredAction hA τ M (UniversalEnvelopingAlgebra.ι ℂ x) := by
  rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul]

variable [Fintype ι] (hD : D.IsFiniteType)

include hA hD in
include hD in
/-- An element of weight `γ` for the coroots has the weight `γ` for all of `𝔥`, if `γ` is a
combination of simple roots. -/
theorem lie_H_restoredAction (γ : ι →₀ ℂ)
    {y : UniversalEnvelopingAlgebra ℂ (D.lieAlgebra ℂ)}
    (h : ∀ i, restoredAction hA τ M
          (UniversalEnvelopingAlgebra.ι ℂ (serreGen D ℂ (Generators.H i))) *
          restoredAction hA τ M y -
        restoredAction hA τ M y * restoredAction hA τ M
          (UniversalEnvelopingAlgebra.ι ℂ (serreGen D ℂ (Generators.H i))) =
        C (Finsupp.linearCombination ℂ α γ (coroot B α i)) • restoredAction hA τ M y) (x : 𝔥) :
    M.H x * restoredAction hA τ M y - restoredAction hA τ M y * M.H x =
      C (Finsupp.linearCombination ℂ α γ x) • restoredAction hA τ M y := by
  obtain ⟨c, hc⟩ := exists_coroot_combination hA hD x
  set x' := x - ∑ i, c i • coroot B α i with hx'
  have hγ : Finsupp.linearCombination ℂ α γ x' = 0 := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun j _ => by rw [LinearMap.smul_apply, hc j, smul_zero]
  have hx : x = x' + ∑ i, c i • coroot B α i := by rw [hx', sub_add_cancel]
  rw [hx, map_add, map_add, hγ, zero_add, map_sum, map_sum, add_mul, mul_add,
    (commute_H_restoredAction hA τ M hc y).eq, add_sub_add_left_eq_sub, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h' := h i
  rw [restoredAction_H] at h'
  rw [map_smulₛₗ, smul_mul_assoc, mul_smul_comm, ← smul_sub, h', map_smul, smul_eq_mul, map_mul,
    smul_smul]

include hD in
/-- An element of weight `γ` shifts weights by `γ`. -/
theorem restoredAction_mem_weightSpace (γ : ι →₀ ℂ)
    {y : UniversalEnvelopingAlgebra ℂ (D.lieAlgebra ℂ)}
    (h : ∀ i, restoredAction hA τ M
          (UniversalEnvelopingAlgebra.ι ℂ (serreGen D ℂ (Generators.H i))) *
          restoredAction hA τ M y -
        restoredAction hA τ M y * restoredAction hA τ M
          (UniversalEnvelopingAlgebra.ι ℂ (serreGen D ℂ (Generators.H i))) =
        C (Finsupp.linearCombination ℂ α γ (coroot B α i)) • restoredAction hA τ M y)
    {l : Module.Dual ℂ 𝔥} {v : M.M} (hv : v ∈ weightSpace M.H l) :
    restoredAction hA τ M y v ∈
      weightSpace M.H (l + Finsupp.linearCombination ℂ α γ) := by
  rw [mem_weightSpace]
  intro x
  have e := LinearMap.congr_fun (lie_H_restoredAction hA τ M hD γ h x) v
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at e
  rw [mem_weightSpace.1 hv x, map_smul, sub_eq_iff_eq_add] at e
  rw [e, LinearMap.add_apply, map_add, add_smul, add_comm]

omit [Fintype ι] in
/-- The action of `e j` has weight `α j` for the coroots. -/
theorem lie_coroot_restoredAction_E (i j : ι) :
    restoredAction hA τ M (UniversalEnvelopingAlgebra.ι ℂ (serreGen D ℂ (Generators.H i))) *
        restoredAction hA τ M (UniversalEnvelopingAlgebra.ι ℂ (serreGen D ℂ (Generators.E j))) -
      restoredAction hA τ M (UniversalEnvelopingAlgebra.ι ℂ (serreGen D ℂ (Generators.E j))) *
        restoredAction hA τ M (UniversalEnvelopingAlgebra.ι ℂ (serreGen D ℂ (Generators.H i))) =
      C (α j (coroot B α i)) • restoredAction hA τ M
        (UniversalEnvelopingAlgebra.ι ℂ (serreGen D ℂ (Generators.E j))) := by
  rw [← restoredAction_lie, lie_H_E, root_apply_coroot hA, map_smul, map_smul,
    Canon.WeightRepresentation.endAlgebra_smul]

omit [Fintype ι] in
/-- The action of `f j` has weight `-α j` for the coroots. -/
theorem lie_coroot_restoredAction_F (i j : ι) :
    restoredAction hA τ M (UniversalEnvelopingAlgebra.ι ℂ (serreGen D ℂ (Generators.H i))) *
        restoredAction hA τ M (UniversalEnvelopingAlgebra.ι ℂ (serreGen D ℂ (Generators.F j))) -
      restoredAction hA τ M (UniversalEnvelopingAlgebra.ι ℂ (serreGen D ℂ (Generators.F j))) *
        restoredAction hA τ M (UniversalEnvelopingAlgebra.ι ℂ (serreGen D ℂ (Generators.H i))) =
      -(C (α j (coroot B α i)) • restoredAction hA τ M
        (UniversalEnvelopingAlgebra.ι ℂ (serreGen D ℂ (Generators.F j)))) := by
  rw [← restoredAction_lie, lie_H_F, root_apply_coroot hA, map_smul, map_smul,
    Canon.WeightRepresentation.endAlgebra_smul, map_neg, neg_smul]

include hD in
/-- The action of `e j` raises weights by `α j`. -/
theorem restoredAction_E_mem (j : ι) {l : Module.Dual ℂ 𝔥} {v : M.M}
    (hv : v ∈ weightSpace M.H l) :
    restoredAction hA τ M (UniversalEnvelopingAlgebra.ι ℂ (serreGen D ℂ (Generators.E j))) v ∈
      weightSpace M.H (l + α j) := by
  have h := restoredAction_mem_weightSpace hA τ M hD (Finsupp.single j 1)
    (y := UniversalEnvelopingAlgebra.ι ℂ (serreGen D ℂ (Generators.E j)))
    (fun i => by rw [Finsupp.linearCombination_single, one_smul]
                 exact lie_coroot_restoredAction_E hA τ M i j) hv
  rwa [Finsupp.linearCombination_single, one_smul] at h

include hD in
/-- The action of `f j` lowers weights by `α j`. -/
theorem restoredAction_F_mem (j : ι) {l : Module.Dual ℂ 𝔥} {v : M.M}
    (hv : v ∈ weightSpace M.H l) :
    restoredAction hA τ M (UniversalEnvelopingAlgebra.ι ℂ (serreGen D ℂ (Generators.F j))) v ∈
      weightSpace M.H (l - α j) := by
  have h := restoredAction_mem_weightSpace hA τ M hD (Finsupp.single j (-1))
    (y := UniversalEnvelopingAlgebra.ι ℂ (serreGen D ℂ (Generators.F j)))
    (fun i => by
      rw [Finsupp.linearCombination_single, LinearMap.smul_apply, neg_one_smul, map_neg, neg_smul]
      exact lie_coroot_restoredAction_F hA τ M i j) hv
  rwa [Finsupp.linearCombination_single, neg_one_smul, ← sub_eq_add_neg] at h

omit τ [Fintype ι] in
include hA in
/-- On a weight vector a commutator of `E i` and `F j` is a scalar. -/
theorem exists_commutator_eq_smul (i j : ι) {l : Module.Dual ℂ 𝔥} {v : M.M}
    (hv : v ∈ weightSpace M.H l) : ∃ s : ℂ⟦X⟧, M.E i (M.F j v) - M.F j (M.E i v) = s • v := by
  have h := LinearMap.congr_fun (adicEval_symbolAction_rel hA M (Rel.E_F i j)) v
  rw [map_sub, adicEval_C, LinearMap.sub_apply, LinearMap.zero_apply, sub_eq_zero, map_sub,
    map_mul, map_mul, symbolAction_E, symbolAction_F, LinearMap.sub_apply, Module.End.mul_apply,
    Module.End.mul_apply] at h
  rw [h]
  split_ifs with hij
  · have hH : symbolAction M (freeH i) v = C (l (coroot B α i)) • v := by
      rw [symbolAction_H]
      exact mem_weightSpace.1 hv _
    have e := Canon.WeightRepresentation.adicEval_map_apply_eigenvector _ hH
      (kRatio (scaling B α) i (Polynomial.X : Polynomial ℂ))
    rw [mapAlgHom_kRatio, Polynomial.aeval_X] at e
    exact ⟨_, e⟩
  · exact ⟨0, by simp⟩

omit τ [Fintype ι] in
include hA in
/-- The words in the `F i` on a highest vector span a subspace that the symbols keep. -/
theorem symbolAction_apply_mem_span {l : Module.Dual ℂ 𝔥} {v : M.M}
    (hv : v ∈ weightSpace M.H l) (hE : ∀ i, M.E i v = 0) (a : Free ι ℂ) :
    symbolAction M a v ∈
      Submodule.span ℂ⟦X⟧ (Set.range fun w : List ι => (w.map M.F).prod v) := by
  set S := Submodule.span ℂ⟦X⟧ (Set.range fun w : List ι => (w.map M.F).prod v)
  have hmem : ∀ w : List ι, (w.map M.F).prod v ∈ S := fun w => Submodule.subset_span ⟨w, rfl⟩
  have hwt : ∀ w : List ι, ∃ ν, (w.map M.F).prod v ∈ weightSpace M.H ν := fun w => by
    induction w with
    | nil => exact ⟨l, by simpa using hv⟩
    | cons j w ih =>
      obtain ⟨ν, h⟩ := ih
      exact ⟨ν - α j, by simpa using QuantumGroup.HadicWeightRep.F_mem_weightSpace M j h⟩
  have hstep : ∀ (T : Module.End ℂ⟦X⟧ M.M),
      (∀ w : List ι, T ((w.map M.F).prod v) ∈ S) → ∀ y ∈ S, T y ∈ S := fun T hT y hy =>
    Submodule.span_le (p := S.comap T).2 (by rintro _ ⟨w, rfl⟩; exact hT w) hy
  have hF : ∀ i, ∀ y ∈ S, M.F i y ∈ S := fun i => hstep _ fun w => by simpa using hmem (i :: w)
  have hH : ∀ x, ∀ y ∈ S, M.H x y ∈ S := fun x => hstep _ fun w => by
    obtain ⟨ν, h⟩ := hwt w
    rw [mem_weightSpace.1 h x]
    exact S.smul_mem _ (hmem w)
  have hE' : ∀ i, ∀ y ∈ S, M.E i y ∈ S := fun i => hstep _ fun w => by
    induction w with
    | nil => simp [hE]
    | cons j w ih =>
      obtain ⟨ν, h⟩ := hwt w
      simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
      obtain ⟨s, hs⟩ := exists_commutator_eq_smul hA M i j h
      rw [eq_add_of_sub_eq hs]
      exact S.add_mem (S.smul_mem _ (hmem w)) (hF j _ ih)
  suffices ∀ y ∈ S, symbolAction M a y ∈ S from this v (by simpa using hmem [])
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    intro y hy
    rw [AlgHom.commutes]
    exact S.smul_mem (C r) hy
  | grade1 x =>
    obtain i | i | i := x
    · exact fun y hy => (symbolAction_H M i).symm ▸ hH _ y hy
    · exact fun y hy => (symbolAction_E M i).symm ▸ hE' i y hy
    · exact fun y hy => (symbolAction_F M i).symm ▸ hF i y hy
  | mul a b ha hb => intro y hy; rw [map_mul, Module.End.mul_apply]; exact ha _ (hb y hy)
  | add a b ha hb => intro y hy; rw [map_add]; exact S.add_mem (ha y hy) (hb y hy)

include hD in
/-- A weight vector killed by the `E i` is killed by the action of the `e i`. -/
theorem restoredAction_E_eq_zero {l : Module.Dual ℂ 𝔥} {v : M.M}
    (hv : v ∈ weightSpace M.H l) (hE : ∀ i, M.E i v = 0) (j : ι) :
    restoredAction hA τ M (UniversalEnvelopingAlgebra.ι ℂ (serreGen D ℂ (Generators.E j))) v =
      0 := by
  set ν := l + α j with hν
  set S := Submodule.span ℂ⟦X⟧ (Set.range fun w : List ι => (w.map M.F).prod v)
  set T := ⨆ μ ≠ ν, weightSpace M.H μ
  have hwt : ∀ w : List ι, ∃ n : ι → ℕ,
      (w.map M.F).prod v ∈ weightSpace M.H (l - ∑ i, (n i : ℂ) • α i) := fun w => by
    induction w with
    | nil => exact ⟨0, by simpa using hv⟩
    | cons k w ih =>
      obtain ⟨n, h⟩ := ih
      refine ⟨n + Pi.single k 1, ?_⟩
      have := QuantumGroup.HadicWeightRep.F_mem_weightSpace M k h
      simpa [Pi.single_apply, apply_ite (Nat.cast (R := ℂ)), add_smul, Finset.sum_add_distrib,
        ite_smul, sub_sub] using this
  have hST : S ≤ T := Submodule.span_le.2 (by
    rintro _ ⟨w, rfl⟩
    obtain ⟨n, h⟩ := hwt w
    refine Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem ?_ h)
    intro he
    rw [hν, sub_eq_add_neg, add_right_inj] at he
    have h0 : ∑ i, ((n i : ℂ) + if i = j then 1 else 0) • α i = 0 := by
      rw [Finset.sum_congr rfl fun i _ => add_smul _ _ _, Finset.sum_add_distrib]
      simp [← he]
    have := Fintype.linearIndependent_iff.1
      (IsCartanForm.linearIndependent (B := B) (α := α)) _ h0 j
    rw [if_pos rfl] at this
    exact Nat.cast_add_one_ne_zero (n j) this)
  have hc : IsCompl (weightSpace M.H ν) T := isCompl_weightSpace M ν
  let p := (weightSpace M.H ν).projection T hc
  obtain ⟨u, hu⟩ := exists_series_restoredAction hA τ M
    (UniversalEnvelopingAlgebra.ι ℂ (serreGen D ℂ (Generators.E j)))
  have hz := restoredAction_E_mem hA τ M hD j hv
  rw [hu] at hz ⊢
  refine Eq.trans (Submodule.projection_apply_of_mem_left hc hz).symm
    (Canon.eq_zero_of_X_pow_smul (k := ℂ) fun N => ?_)
  obtain ⟨r, hr⟩ := Canon.adicSum_spec (k := ℂ)
    (fun m => symbolAction M (PowerSeries.coeff m u)) N
  refine ⟨p (r v), ?_⟩
  rw [Canon.adicEval_apply, sub_eq_iff_eq_add.1 hr, LinearMap.add_apply, map_add,
    LinearMap.smul_apply, map_smul, add_eq_left]
  rw [LinearMap.sum_apply, map_sum]
  exact Finset.sum_eq_zero fun m _ => by
    rw [LinearMap.smul_apply, map_smul, Submodule.projection_apply_of_mem_right hc
      (hST (symbolAction_apply_mem_span hA M hv hE _)), smul_zero]

end Bridge.FockRosly

end
