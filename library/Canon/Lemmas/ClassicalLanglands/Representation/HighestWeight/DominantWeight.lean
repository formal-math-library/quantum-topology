/-
Every dominant character is the highest weight of a representation.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.ComoduleAction
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.HomComodule
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.Irreducible
import Canon.Lemmas.RootDatum.HighestWeight.TensorProduct

/-!
# Existence of representations with a given highest weight

For a group with a triangular frame the weights of singular vectors are closed under addition
and, with `s`, contain `2 s - αᵢ` when `⟨s, αᵢ^∨⟩ ≠ 0`. As every function is a matrix coefficient,
their differences are all characters. A dominant `l` with `t = s + l` is then the weight of a
singular linear map from a representation of highest weight `s` to one of highest weight `t`.

## Main results

* `HopfAlgebra.TriangularFrame.IsHighest.add`: tensor products.
* `HopfAlgebra.TriangularFrame.exists_isHighest_add_eq`: differences give all characters.
* `HopfAlgebra.TriangularFrame.exists_simple_of_dominant`: every dominant character.
-/

noncomputable section

open CategoryTheory RootPairing Function

open scoped TensorProduct

universe u v w

namespace HopfAlgebra.TriangularFrame

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H] {X : Type w}
  [AddCommGroup X] {ι Y : Type*} [AddCommGroup Y] {P : RootDatum ι X Y}
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {b : P.Base} (F : TriangularFrame φ b)
  [CharZero k] [Module.Free ℤ X]

/-- `l` is the weight of a nonzero singular vector of some representation. -/
def IsHighest (l : X) : Prop :=
  ∃ M : FDComod k H, ∃ v : M, (F.weightRep M).IsSingular l v ∧ v ≠ 0

variable {F}

/-- The weights of singular vectors are closed under addition. -/
theorem IsHighest.add {l m : X} (hl : F.IsHighest l) (hm : F.IsHighest m) :
    F.IsHighest (l + m) := by
  obtain ⟨M, v, hv, hv0⟩ := hl
  obtain ⟨N, w, hw, hw0⟩ := hm
  refine ⟨M.tensorObj N, v ⊗ₜ[k] w, ⟨?_, fun i => ?_⟩, fun h => ?_⟩
  · refine (M.tensorObj N).mem_weightSpace_of_forall_torusLie fun l' => ?_
    rw [FDComod.lieAction_tensorObj, LinearMap.add_apply]
    refine (congrArg₂ (· + ·) (LinearMap.rTensor_tmul ..) (LinearMap.lTensor_tmul ..)).trans ?_
    rw [M.lieAction_torusLie_of_mem hv.mem, N.lieAction_torusLie_of_mem hw.mem, map_add, add_smul,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    rfl
  · change (M.tensorObj N).lieAction (F.e i) (v ⊗ₜ[k] w) = 0
    rw [FDComod.lieAction_tensorObj, LinearMap.add_apply]
    refine (congrArg₂ (· + ·) (LinearMap.rTensor_tmul ..) (LinearMap.lTensor_tmul ..)).trans ?_
    rw [show M.lieAction (F.e i) v = 0 from hv.e_eq_zero i,
      show N.lieAction (F.e i) w = 0 from hw.e_eq_zero i, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero]
    exact add_zero _
  · obtain ⟨c, hc⟩ := Module.Projective.exists_dual_ne_zero k hv0
    obtain ⟨d, hd⟩ := Module.Projective.exists_dual_ne_zero k hw0
    have h0 := congrArg (fun z => LinearMap.mul' k k (TensorProduct.map c d z)) h
    exact mul_ne_zero hc hd ((by simp : c v * d w = _).trans (h0.trans (by simp)))

omit [CharZero k] [Module.Free ℤ X] in
/-- The Leibniz rule for the operators on the square of a representation. -/
theorem lieAction_tensorObj_self (M : FDComod k H) (ξ : PointDerivation k H) (x y : M) :
    (M.tensorObj M).lieAction ξ (x ⊗ₜ[k] y) =
      M.lieAction ξ x ⊗ₜ[k] y + x ⊗ₜ[k] M.lieAction ξ y := by
  rw [FDComod.lieAction_tensorObj]
  rfl

/-- With `s`, also `2 s - αᵢ` is the weight of a singular vector if `⟨s, αᵢ^∨⟩ ≠ 0`. -/
theorem IsHighest.add_sub_root {s : X} (hs : F.IsHighest s) {i : b.support}
    (hi : P.coroot' i s ≠ 0) : F.IsHighest (s + s - P.root i) := by
  classical
  obtain ⟨M, v, hv, hv0⟩ := hs
  set w : M := (F.weightRep M).f i v with hw
  have hwmem := (F.weightRep M).f_mem i s v hv.mem
  have hew : ∀ j, (F.weightRep M).e j w = if j = i then ((P.coroot' j s : ℤ) : k) • v else 0 := by
    intro j
    have h := (F.weightRep M).comm j i s v hv.mem
    rwa [hv.e_eq_zero, map_zero, sub_zero] at h
  have hw0 : w ≠ 0 := fun h => by
    have h' := hew i
    rw [h, map_zero, if_pos rfl, eq_comm, smul_eq_zero, Int.cast_eq_zero] at h'
    exact h'.elim hi hv0
  let T := M.tensorObj M
  refine ⟨T, (w ⊗ₜ[k] v - v ⊗ₜ[k] w : M.carrier ⊗[k] M.carrier), ⟨?_, fun j => ?_⟩, fun h => ?_⟩
  · refine T.mem_weightSpace_of_forall_torusLie fun l => ?_
    refine (map_sub (T.lieAction (torusLie φ l)) _ _).trans ?_
    rw [lieAction_tensorObj_self, lieAction_tensorObj_self,
      show M.lieAction (torusLie φ l) w = _ from M.lieAction_torusLie_of_mem hwmem l,
      M.lieAction_torusLie_of_mem hv.mem]
    show _ = l (s + s - P.root i) • (w ⊗ₜ[k] v - v ⊗ₜ[k] w)
    simp only [map_sub, map_add, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', hw]
    module
  · show T.lieAction (F.e j) _ = 0
    refine (map_sub (T.lieAction (F.e j)) _ _).trans ?_
    rw [lieAction_tensorObj_self, lieAction_tensorObj_self,
      show M.lieAction (F.e j) v = 0 from hv.e_eq_zero j,
      show M.lieAction (F.e j) w = _ from hew j]
    split_ifs
    · simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    · simp
  · have hne : s - P.root i ≠ s := fun e => P.ne_zero i (sub_eq_self.1 e)
    have h' : w ⊗ₜ[k] v - v ⊗ₜ[k] w = (0 : M.carrier ⊗[k] M.carrier) := h
    have h0 := congrArg (TensorProduct.map ((F.weightRep M).component (s - P.root i))
      ((F.weightRep M).component s)) h'
    rw [map_sub, TensorProduct.map_tmul, TensorProduct.map_tmul,
      (F.weightRep M).component_apply_of_mem _ hwmem,
      (F.weightRep M).component_apply_of_mem _ hv.mem,
      (F.weightRep M).component_apply_of_mem _ hv.mem,
      (F.weightRep M).component_apply_of_mem _ hwmem, if_pos rfl, if_pos rfl, if_neg hne,
      if_neg hne.symm, map_zero] at h0
    simp only [TensorProduct.zero_tmul, sub_zero] at h0
    obtain ⟨c, hc⟩ := Module.Projective.exists_dual_ne_zero k hw0
    obtain ⟨d, hd⟩ := Module.Projective.exists_dual_ne_zero k hv0
    have h1 := congrArg (fun z => LinearMap.mul' k k (TensorProduct.map c d z)) h0
    exact mul_ne_zero hc hd ((by simp [hw] : c w * d v = _).trans (h1.trans (by simp)))

omit [CharZero k] [Module.Free ℤ X] in
/-- A linear form that is not zero on some function acts on some representation. -/
theorem exists_act_ne_zero (ψ : H →ₗ[k] k) {a : H} (ha : ψ a ≠ 0) :
    ∃ M : FDComod k H, FDComod.act ψ M ≠ 0 := by
  obtain ⟨M, hM⟩ := FDComod.exists_mem_coeffSpan (k := k) a
  refine ⟨M, fun h => ha ?_⟩
  have hle : FDComod.coeffSpan M ≤ LinearMap.ker ψ := iSup_le fun η => by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, ← FDComod.apply_act, h, LinearMap.zero_apply, map_zero]
  exact hle hM

variable [Fintype ι] [P.IsReduced]

include F in
/-- Every simple coroot is nonzero on some weight of a singular vector. -/
theorem exists_isHighest_coroot'_ne_zero (i : b.support) :
    ∃ s, F.IsHighest s ∧ P.coroot' i s ≠ 0 := by
  classical
  by_contra hcon
  set J : Set b.support := {j | ∀ s, F.IsHighest s → P.coroot' j s = 0} with hJ
  have hiJ : i ∈ J := fun s hs => by
    by_contra h
    exact hcon ⟨s, hs, h⟩
  have hadj : ∀ c ∉ J, ∀ j ∈ J, P.coroot' (j : b.support) (P.root (c : b.support)) = 0 := by
    intro c hc j hj
    obtain ⟨s, hs, hsc⟩ : ∃ s, F.IsHighest s ∧ P.coroot' c s ≠ 0 := by
      by_contra h
      exact hc fun s hs => by
        by_contra h'
        exact h ⟨s, hs, h'⟩
    have h := hj _ (hs.add_sub_root hsc)
    rw [map_sub, map_add, hj s hs, add_zero, zero_sub, neg_eq_zero] at h
    exact h
  obtain ⟨a, ha⟩ := F.surjective (AddMonoidAlgebra.single (P.root i) 1)
  obtain ⟨M, hM⟩ := exists_act_ne_zero (PointDerivation.toForm k H
    (torusLie φ (corootMap k P i))) (a := a) (by
      rw [toForm_torusLie, ha, characterForm_single, one_mul, corootMap_apply,
        P.root_coroot'_eq_pairing, P.pairing_same]
      simp)
  refine hM ?_
  rw [← FDComod.lieAction_apply]
  set ρ := F.weightRep M
  have htop : (⨆ (μ : X) (_ : P.coroot' i μ = 0), ρ.wt μ) = ⊤ := by
    refine ρ.eq_top_of_forall_lowerVec_mem fun s v hv w => ?_
    by_cases hv0 : v = 0
    · have : ρ.lowerVec v w = 0 := by
        induction w with
        | nil => exact hv0
        | cons c w ih => rw [Base.WeightRep.lowerVec, ih, map_zero]
      rw [this]
      exact Submodule.zero_mem _
    have key : ∀ w, ρ.lowerVec v w = 0 ∨ ∀ j ∈ J,
        P.coroot' (j : b.support) (s - b.rootSum w) = 0 ∧ ρ.e j (ρ.lowerVec v w) = 0 := by
      intro w
      induction w with
      | nil =>
        exact .inr fun j hj =>
          ⟨by simpa using hj s ⟨M, v, hv, hv0⟩, hv.e_eq_zero j⟩
      | cons c w ih =>
        rcases ih with h | h
        · exact .inl (by rw [Base.WeightRep.lowerVec, h, map_zero])
        by_cases hc : c ∈ J
        · by_cases hx : ρ.lowerVec v w = 0
          · exact .inl (by rw [Base.WeightRep.lowerVec, hx, map_zero])
          obtain ⟨p, hp⟩ := ρ.opposite.exists_e_pow_eq_zero c (ρ.lowerVec v w)
          obtain ⟨m, hm, hfm⟩ := ρ.exists_nat_of_singular c (ρ.lowerVec_mem hv.mem w) hx
            (h c hc).2 hp
          rw [(h c hc).1, eq_comm, Int.natCast_eq_zero] at hm
          subst hm
          exact .inl (by simpa [Base.WeightRep.lowerVec] using hfm)
        refine .inr fun j hj => ⟨?_, ?_⟩
        · rw [Base.rootSum_cons, add_comm, sub_add_eq_sub_sub, map_sub, (h j hj).1,
            hadj c hc j hj, sub_zero]
        · rw [Base.WeightRep.lowerVec, ρ.e_f_apply_of_ne (fun e : j = c => hc (e ▸ hj)), (h j hj).2,
            map_zero]
    rcases key w with h | h
    · rw [h]
      exact Submodule.zero_mem _
    · exact Submodule.mem_iSup_of_mem _
        (Submodule.mem_iSup_of_mem (h i hiJ).1 (ρ.lowerVec_mem hv.mem w))
  refine LinearMap.ext fun x => ?_
  have hle : (⨆ (μ : X) (_ : P.coroot' i μ = 0), ρ.wt μ) ≤
      LinearMap.ker (M.lieAction (torusLie φ (corootMap k P i))) := iSup₂_le fun μ hμ y hy => by
    rw [LinearMap.mem_ker, M.lieAction_torusLie_of_mem hy, corootMap_apply, hμ, Int.cast_zero,
      zero_smul]
  exact LinearMap.mem_ker.1 (hle (htop ▸ Submodule.mem_top : x ∈ _))

variable [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

omit [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
include F in
/-- Every character is a difference of weights of singular vectors. -/
theorem exists_isHighest_add_eq (x : X) :
    ∃ s t, F.IsHighest s ∧ F.IsHighest t ∧ x + s = t := by
  classical
  obtain ⟨s₀, hs₀⟩ : ∃ s, F.IsHighest s := by
    obtain ⟨M, hM⟩ := FDComod.exists_mem_coeffSpan (k := k) (1 : H)
    have : Nontrivial M := not_subsingleton_iff_nontrivial.1 fun _ => by
      have hle : FDComod.coeffSpan M ≤ ⊥ := iSup_le fun η => by
        rintro _ ⟨v, rfl⟩
        simp [Subsingleton.elim v 0]
      have h1 := congrArg (Coalgebra.counit (R := k)) ((Submodule.mem_bot k).1 (hle hM))
      simp at h1
    obtain ⟨s, v, hv, -, hv0⟩ :=
      Base.WeightRep.exists_singular (F.weightRep M).isStable_top top_ne_bot
    exact ⟨s, M, v, hv, hv0⟩
  set D : Set X := {x | ∃ s t, F.IsHighest s ∧ F.IsHighest t ∧ x + s = t}
  have hmem : ∀ s, F.IsHighest s → s ∈ D := fun s hs => ⟨s₀, _, hs₀, hs.add hs₀, rfl⟩
  have hsub : ∀ x ∈ D, ∀ y ∈ D, x - y ∈ D := by
    rintro x ⟨s, t, hs, ht, rfl⟩ y ⟨s', t', hs', ht', rfl⟩
    exact ⟨_, _, hs.add ht', ht.add hs', by abel⟩
  have hzero : (0 : X) ∈ D := ⟨s₀, s₀, hs₀, hs₀, zero_add _⟩
  have hroot : ∀ i : b.support, P.root i ∈ D := fun i => by
    obtain ⟨s, hs, hsi⟩ := exists_isHighest_coroot'_ne_zero (F := F) i
    exact ⟨_, _, hs.add_sub_root hsi, hs.add hs, by abel⟩
  have hsum : ∀ w, b.rootSum w ∈ D := by
    intro w
    induction w with
    | nil => simpa using hzero
    | cons i w ih =>
      rw [Base.rootSum_cons, ← sub_neg_eq_add]
      exact hsub _ (hroot i) _ (by simpa using hsub _ hzero _ ih)
  by_contra hx
  obtain ⟨a, ha⟩ := F.surjective (AddMonoidAlgebra.single x 1)
  obtain ⟨M, hM⟩ := exists_act_ne_zero (FDComod.weightFunctional φ x) (a := a) (by
    show (φ.toCoalgHom.toLinearMap a : AddMonoidAlgebra k X).coeff x ≠ 0
    rw [show φ.toCoalgHom.toLinearMap a = φ a from rfl, ha]
    simp)
  refine hM ?_
  have htop : (⨆ (μ : X) (_ : μ ∈ D), (F.weightRep M).wt μ) = ⊤ := by
    refine (F.weightRep M).eq_top_of_forall_lowerVec_mem fun s v hv w => ?_
    by_cases hv0 : v = 0
    · have : (F.weightRep M).lowerVec v w = 0 := by
        induction w with
        | nil => exact hv0
        | cons c w ih => rw [Base.WeightRep.lowerVec, ih, map_zero]
      rw [this]
      exact Submodule.zero_mem _
    exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem
      (hsub _ (hmem s ⟨M, v, hv, hv0⟩) _ (hsum w))
      ((F.weightRep M).lowerVec_mem hv.mem w))
  have hle : (⨆ (μ : X) (_ : μ ∈ D), (F.weightRep M).wt μ) ≤
      LinearMap.ker (FDComod.act (FDComod.weightFunctional φ x) M) := iSup₂_le fun μ hμ y hy => by
    rw [LinearMap.mem_ker, FDComod.act_weightFunctional_eq φ M hy]
    exact if_neg fun e : μ = x => hx (e ▸ hμ : x ∈ D)
  exact LinearMap.ext fun y => LinearMap.mem_ker.1 (hle (htop ▸ Submodule.mem_top : y ∈ _))

omit [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
include F in
/-- Every dominant character is the weight of a singular vector. -/
theorem isHighest_of_dominant {l : X} (hl : ∀ i ∈ b.support, 0 ≤ P.coroot' i l) :
    F.IsHighest l := by
  obtain ⟨s, t, ⟨M, v, hv, hv0⟩, ⟨N, u, hu, hu0⟩, rfl⟩ := exists_isHighest_add_eq (F := F) l
  obtain ⟨p, hp, hpid⟩ := hv.isStable_lowerSpan.exists_proj
  have := b.finiteDimensional_highestSubmodule k hl
  obtain ⟨g, hg0, hgw, hge⟩ := Base.WeightRep.exists_shiftHom
    (Base.isSimple_highestSubmodule (k := k) hl) (hv.isSimple_lowerSpan hv0)
    (hu.isSimple_lowerSpan hu0) (Base.isSingular_highestSubmodule (k := k) l)
    (fun h => by simpa using DFunLike.congr_fun (congrArg Subtype.val h) [])
    (w := ⟨v, (F.weightRep M).self_mem_lowerSpan v⟩) (m := s)
    (u := ⟨u, (F.weightRep N).self_mem_lowerSpan u⟩)
    ⟨hv.mem, fun i => Subtype.ext (hv.e_eq_zero i)⟩ (fun h => hv0 (congrArg Subtype.val h))
    ⟨hu.mem, fun i => Subtype.ext (hu.e_eq_zero i)⟩ (fun h => hu0 (congrArg Subtype.val h))
  set G : M →ₗ[k] N := ((F.weightRep N).lowerSpan u).subtype ∘ₗ g ∘ₗ p with hG
  have hGw : ∀ μ, ∀ y ∈ (F.weightRep M).wt μ, G y ∈ (F.weightRep N).wt (l + μ) :=
    fun μ y hy => hgw μ _ (hp.wt_mem μ y hy)
  have hGe : ∀ i y, G ((F.weightRep M).e i y) = (F.weightRep N).e i (G y) := fun i y => by
    simp only [hG, LinearMap.comp_apply, Submodule.subtype_apply, hp.map_e, hge]
    rfl
  obtain ⟨K, Φ, hΦ⟩ := FDComod.exists_homComodule M N
  refine ⟨K, Φ.symm G, ⟨K.mem_weightSpace_of_forall_torusLie fun l' => Φ.injective ?_,
    fun i => Φ.injective ?_⟩, fun h => ?_⟩
  · rw [hΦ, map_smul, LinearEquiv.apply_symm_apply]
    refine (F.weightRep M).hom_ext fun μ y hy => ?_
    show N.lieAction (torusLie φ l') (G y) - G (M.lieAction (torusLie φ l') y) = l' l • G y
    rw [
      N.lieAction_torusLie_of_mem (hGw μ y hy), M.lieAction_torusLie_of_mem hy, map_smul, map_add,
      add_smul, add_sub_cancel_right]
  · show Φ (K.lieAction (F.e i) _) = _
    rw [hΦ, map_zero, LinearEquiv.apply_symm_apply, sub_eq_zero]
    exact LinearMap.ext fun y => (hGe i y).symm
  · have hG0 : G = 0 := by
      have h' := congrArg Φ h
      rwa [LinearEquiv.apply_symm_apply, map_zero] at h'
    refine hg0 (LinearMap.ext fun z => Subtype.ext ?_)
    have h2 := LinearMap.congr_fun hG0 (z : M)
    simpa [hG, hpid z] using h2

include F in
/-- **Every dominant character is the highest weight of an irreducible representation.** -/
theorem exists_simple_of_dominant {l : X} (hl : ∀ i ∈ b.support, 0 ≤ P.coroot' i l) :
    ∃ N : FDComod k H, Simple N ∧ ∃ x : N, (F.weightRep N).IsSingular l x ∧ x ≠ 0 := by
  obtain ⟨M, v, hv, hv0⟩ := isHighest_of_dominant (F := F) hl
  exact exists_simple_isSingular hv hv0

end HopfAlgebra.TriangularFrame
