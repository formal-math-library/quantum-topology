import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Adjoint
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Derivative
import Canon.RepresentationTheory.Lie.HarishChandraPair.Restriction

/-!
# Modules over the pairs of subgroups

A module over a Harish-Chandra pair `(h, K)` is a module over the pair `(h, H)` for every subgroup
`H` of `K`. A smaller subgroup has a smaller Lie algebra, and the Lie algebra of a normal subgroup
is an ideal of `𝔨`, on the quotient by which the subgroup acts trivially.

## Main definitions

* `ComplementaryLemmas.HarishChandraPair.restrict`: the restriction of a module to a subgroup.
* `ComplementaryLemmas.HarishChandraPair.restrictOfLe`: the restriction from one subgroup to a smaller one.
* `ComplementaryLemmas.HarishChandraPair.restrictToSubmodule`: a submodule that `K` keeps.
* `ComplementaryLemmas.HarishChandraPair.trivialModule`: an `h`-module with the trivial action of `K`.

## Main results

* `ComplementaryLemmas.HarishChandraPair.lie_mem_lieAlgebra_ofSubgroup`
* `ComplementaryLemmas.HarishChandraPair.Ad_sub_mem_lieAlgebra_ofSubgroup`
-/

noncomputable section

open HopfAlgebra LieAlgebra

namespace ComplementaryLemmas.HarishChandraPair

variable {k h K V : Type*} [Field k] [LieRing h] [LieAlgebra k h] [Group K]
  {P : LieAlgebra.HarishChandraPair k h K} [AddCommGroup V] [Module k V] [LieRingModule h V]
  [LieModule k h V]

/-- A `(h, K)`-module as a module over the pair `(h, H)` of a subgroup `H` of `K`. -/
def restrict (M : P.GKModule V) (H : Subgroup K) : (ofSubgroup P H).GKModule V where
  rep := M.rep.comp H.subtype
  locallyFinite v := (M.locallyFinite v).imp fun _ hW ↦ ⟨hW.1, hW.2.1, fun κ ↦ hW.2.2 κ⟩
  hasDerivative ℓ := (M.hasDerivative ℓ).comp_hom H.subtype
    (RegularFunctions.comp_subtype_mem P.regular H)
  rep_lie κ := M.rep_lie κ

/-- A module over the pair of a subgroup is a module over the pair of every smaller subgroup. -/
def restrictOfLe {H' H : Subgroup K} (hle : H' ≤ H) (M : (ofSubgroup P H).GKModule V) :
    (ofSubgroup P H').GKModule V where
  rep := M.rep.comp (Subgroup.inclusion hle)
  locallyFinite v := (M.locallyFinite v).imp fun _ hW ↦ ⟨hW.1, hW.2.1, fun κ ↦ hW.2.2 _⟩
  hasDerivative ℓ := (M.hasDerivative ℓ).comp_hom (Subgroup.inclusion hle) <| by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨f, hf, rfl⟩
  rep_lie κ := M.rep_lie (Subgroup.inclusion hle κ)

/-- A module over the pair of the whole group, as a subgroup of itself, is a `(h, K)`-module. -/
def restrictOfTop (M : (ofSubgroup P ⊤).GKModule V) : P.GKModule V where
  rep := M.rep.comp (Subgroup.topEquiv.symm : K ≃* (⊤ : Subgroup K)).toMonoidHom
  locallyFinite v := (M.locallyFinite v).imp fun _ hW ↦ ⟨hW.1, hW.2.1, fun κ ↦ hW.2.2 _⟩
  hasDerivative ℓ := (M.hasDerivative ℓ).comp_hom
    (Subgroup.topEquiv.symm : K ≃* (⊤ : Subgroup K)).toMonoidHom <| by
      rintro _ ⟨f, hf, rfl⟩
      exact hf
  rep_lie κ := M.rep_lie ⟨κ, Subgroup.mem_top κ⟩

/-- An `h`-submodule that `K` keeps is a `(h, K)`-module. -/
def restrictToSubmodule (M : P.GKModule V) (W : LieSubmodule k h V)
    (hW : ∀ κ, ∀ w ∈ W, M.rep κ w ∈ W) : P.GKModule W :=
  let ρ : Representation k K W :=
    { toFun κ := (M.rep κ).restrict (p := W.toSubmodule) (q := W.toSubmodule) (hW κ)
      map_one' := LinearMap.ext fun w ↦ Subtype.ext <| by
        rw [LinearMap.coe_restrict_apply, map_one]; rfl
      map_mul' κ κ' := LinearMap.ext fun w ↦ Subtype.ext <| by
        rw [LinearMap.coe_restrict_apply, map_mul]; rfl }
  have h := M.isAlgebraic.of_injective (ρ := ρ) (a := fun ξ ↦ LieModule.toEnd k h W (P.lieEquiv ξ))
    W.toSubmodule.subtype W.toSubmodule.injective_subtype (fun _ _ ↦ rfl) fun _ _ ↦ rfl
  { rep := ρ
    locallyFinite := h.locallyFinite
    hasDerivative := h.hasDerivative
    rep_lie := fun κ x w ↦ Subtype.ext (M.rep_lie κ x w) }

variable (P V) in
/-- An `h`-module with the trivial action of `K`, when the Lie algebra of `K` acts by zero and `x`
and `Ad κ x` act in the same way. -/
def trivialModule (h𝔨 : ∀ x ∈ P.lieAlgebra, ∀ v : V, ⁅x, v⁆ = 0)
    (hAd : ∀ κ (x : h) (v : V), ⁅(P.Ad κ : Module.End k h) x, v⁆ = ⁅x, v⁆) : P.GKModule V :=
  have h : P.regular.IsAlgebraic (Representation.trivial k K V)
      fun ξ ↦ LieModule.toEnd k h V (P.lieEquiv ξ) := by
    have h₀ : (fun ξ ↦ LieModule.toEnd k h V (P.lieEquiv ξ)) = fun _ ↦ 0 :=
      funext fun ξ ↦ LinearMap.ext fun v ↦ h𝔨 _ (P.lieEquiv ξ).2 v
    exact h₀ ▸ RegularFunctions.isAlgebraic_trivial
  { rep := Representation.trivial k K V
    locallyFinite := h.locallyFinite
    hasDerivative := h.hasDerivative
    rep_lie := fun κ x v ↦ (hAd κ x v).symm }

/-- A smaller subgroup has a smaller Lie algebra. -/
theorem lieAlgebra_ofSubgroup_mono {H' H : Subgroup K} (hle : H' ≤ H) :
    (ofSubgroup P H').lieAlgebra ≤ (ofSubgroup P H).lieAlgebra := fun x hx ↦ by
  rw [mem_lieAlgebra_ofSubgroup] at hx ⊢
  exact hx.imp fun ξ h ↦ ⟨h.1, fun f hf ↦ h.2 f fun κ hκ ↦ hf κ (hle hκ)⟩

/-- The Lie algebra of `K`, as a subgroup of itself, is `𝔨`. -/
theorem lieAlgebra_ofSubgroup_top : (ofSubgroup P ⊤).lieAlgebra = P.lieAlgebra := by
  refine LieSubalgebra.ext _ _ fun x ↦ ?_
  rw [mem_lieAlgebra_ofSubgroup]
  constructor
  · rintro ⟨ξ, rfl, -⟩
    exact (P.lieEquiv ξ).2
  · intro hx
    obtain ⟨ξ, hξ⟩ := P.lieEquiv.surjective ⟨x, hx⟩
    refine ⟨ξ, congrArg Subtype.val hξ, fun f hf ↦ ?_⟩
    rw [RegularFunctions.Ring.ext fun κ ↦ (hf κ trivial).trans (map_zero _).symm, map_zero]

/-- The Lie algebra of the trivial subgroup is zero. -/
theorem lieAlgebra_ofSubgroup_bot : (ofSubgroup P ⊥).lieAlgebra = ⊥ := by
  refine LieSubalgebra.ext _ _ fun x ↦ ?_
  rw [mem_lieAlgebra_ofSubgroup, LieSubalgebra.mem_bot]
  refine ⟨?_, fun hx ↦ ⟨0, by rw [map_zero]; exact hx.symm, fun _ _ ↦ by rw [map_zero]; rfl⟩⟩
  rintro ⟨ξ, rfl, hξ⟩
  have h0 : ξ = 0 := PointDerivation.ext fun f ↦ by
    have h1 := hξ (f - P.regular.eval 1 f • 1) fun κ hκ ↦ by
      rw [Subgroup.mem_bot.1 hκ, map_sub, map_smul, map_one, smul_eq_mul, mul_one, sub_self]
    rw [map_sub, map_smul, PointDerivation.toForm_one, smul_zero, sub_zero] at h1
    rw [h1, map_zero]
    rfl
  rw [h0, map_zero]
  rfl

section Normal

variable {H : Subgroup K} [H.Normal]

/-- The Lie algebra of a normal subgroup is stable under `Ad`. -/
theorem Ad_mem_lieAlgebra_ofSubgroup (κ : K) {x : h} (hx : x ∈ (ofSubgroup P H).lieAlgebra) :
    (P.Ad κ : Module.End k h) x ∈ (ofSubgroup P H).lieAlgebra := by
  rw [mem_lieAlgebra_ofSubgroup] at hx ⊢
  obtain ⟨ξ, rfl, hξ⟩ := hx
  refine ⟨_, P.lieEquiv_adjoint κ ξ, fun f hf ↦ ?_⟩
  rw [PointDerivation.adjoint_apply]
  refine hξ _ fun y hy ↦ ?_
  rw [RegularFunctions.eval_pointConjugation]
  exact hf _ (‹H.Normal›.conj_mem y hy κ)

/-- The Lie algebra of a normal subgroup is an ideal of `𝔨`. -/
theorem lie_mem_lieAlgebra_ofSubgroup {x y : h} (hx : x ∈ P.lieAlgebra)
    (hy : y ∈ (ofSubgroup P H).lieAlgebra) : ⁅x, y⁆ ∈ (ofSubgroup P H).lieAlgebra := by
  obtain ⟨ξ, hξ⟩ := P.lieEquiv.surjective ⟨x, hx⟩
  obtain rfl : (P.lieEquiv ξ : h) = x := congrArg Subtype.val hξ
  obtain ⟨ζ, rfl, hζ⟩ := (mem_lieAlgebra_ofSubgroup P).1 hy
  refine (mem_lieAlgebra_ofSubgroup P).2 ⟨⁅ξ, ζ⁆, by rw [LieEquiv.map_lie]; rfl, fun f hf ↦ ?_⟩
  obtain ⟨q, hq, hq'⟩ := P.regular.hasDerivative_adjoint f ζ
  have h0 : q = 0 := RegularFunctions.Ring.ext fun κ ↦ by
    rw [hq, map_zero, LinearMap.flip_apply, RegularFunctions.adjoint_apply,
      PointDerivation.adjoint_apply]
    refine hζ _ fun y hy ↦ ?_
    rw [RegularFunctions.eval_pointConjugation]
    exact hf _ (‹H.Normal›.conj_mem y hy κ)
  have h1 := hq' ξ
  rw [h0, map_zero] at h1
  exact h1.symm

/-- A normal subgroup acts trivially on the quotient of `𝔨` by its Lie algebra. -/
theorem Ad_sub_mem_lieAlgebra_ofSubgroup {κ : K} (hκ : κ ∈ H) {x : h} (hx : x ∈ P.lieAlgebra) :
    (P.Ad κ : Module.End k h) x - x ∈ (ofSubgroup P H).lieAlgebra := by
  obtain ⟨ξ, hξ⟩ := P.lieEquiv.surjective ⟨x, hx⟩
  obtain rfl : (P.lieEquiv ξ : h) = x := congrArg Subtype.val hξ
  refine (mem_lieAlgebra_ofSubgroup P).2
    ⟨PointDerivation.adjoint (P.regular.eval κ) ξ - ξ, ?_, fun f hf ↦ ?_⟩
  · rw [map_sub]
    exact congrArg (· - (P.lieEquiv ξ : h)) (P.lieEquiv_adjoint κ ξ)
  -- the function `x ↦ f (x⁻¹ κ x κ⁻¹)` vanishes
  obtain ⟨n, a, b, hab⟩ := RegularFunctions.exists_eq_sum_tmul (Coalgebra.comul (R := k) f)
  have hmul (y z : K) : P.regular.eval (y * z) f =
      ∑ i, P.regular.eval y (a i) * P.regular.eval z (b i) := by
    rw [← RegularFunctions.eval₂_comul, hab, map_sum]
    simp only [RegularFunctions.eval₂_tmul]
  have h0 : ∑ i, antipode k (a i) * pointConjugation (P.regular.eval κ) (b i) = 0 :=
    RegularFunctions.Ring.ext fun y ↦ by
      simp only [map_sum, map_mul, RegularFunctions.eval_antipode, map_zero,
        RegularFunctions.eval_pointConjugation]
      rw [← hmul]
      refine hf _ ?_
      rw [mul_assoc κ, ← mul_assoc, ← mul_assoc]
      exact H.mul_mem (‹H.Normal›.conj_mem' κ hκ y) (H.inv_mem hκ)
  have h1 : f = ∑ i, P.regular.eval 1 (a i) • b i := RegularFunctions.Ring.ext fun y ↦ by
    rw [← one_mul y, hmul, map_sum, one_mul]
    simp only [map_smul, smul_eq_mul]
  have h2 : f = ∑ i, P.regular.eval 1 (b i) • a i := RegularFunctions.Ring.ext fun y ↦ by
    rw [← mul_one y, hmul, map_sum, mul_one]
    simp only [map_smul, smul_eq_mul, mul_comm]
  have h3 := congrArg (PointDerivation.toForm k P.regular.Ring ξ) h0
  simp only [map_sum, PointDerivation.toForm_mul, RegularFunctions.counit_eq, map_zero,
    RegularFunctions.eval_antipode, RegularFunctions.eval_pointConjugation, inv_one, mul_one,
    mul_inv_cancel, RegularFunctions.toForm_antipode, Finset.sum_add_distrib, neg_mul,
    Finset.sum_neg_distrib] at h3
  rw [map_sub, LinearMap.sub_apply, PointDerivation.adjoint_apply, ← h3, sub_eq_add_neg]
  congr 1
  · conv_lhs => rw [h1]
    simp only [map_sum, map_smul, smul_eq_mul]
  · conv_lhs => rw [h2]
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

end Normal

end ComplementaryLemmas.HarishChandraPair
