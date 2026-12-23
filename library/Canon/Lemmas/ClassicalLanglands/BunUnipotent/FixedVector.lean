/-
Unipotent groups fix vectors, and only they do.
-/
import Canon.Lemmas.Comodule.TrivialInvariant
import Canon.Lemmas.SatakeCategory.DualGroup.Reductive

/-!
# Fixed vectors and unipotent groups

If all points of an affine algebraic group are unipotent and the base field is algebraically closed
of characteristic zero, then the group fixes a vector other than zero in every representation other
than zero (Kolchin). Over any field the converse holds: if every representation other than zero has
such a vector, then by induction on the dimension all points are unipotent.

## Main results

* `BunUnipotent.exists_coact_eq_tmul_one`: the fixed vector.
* `BunUnipotent.isUnipotentPoint_of_forall_exists_coact_eq_tmul_one`: the converse.
-/

noncomputable section

open scoped TensorProduct

open CategoryTheory HopfAlgebra WithConv

universe u v

namespace BunUnipotent

variable {k : Type u} [Field k] {A : Type v} [CommRing A] [HopfAlgebra k A]

/-- The line through a vector is the image of the trivial representation exactly when the vector
is fixed. -/
theorem toSpanSingleton_mem_homSubmodule_iff (V : FDComod k A) (v : V) :
    LinearMap.toSpanSingleton k V v ∈
        FDComod.homSubmodule (FDComod.trivialRep (k := k) A k) V ↔ V.coact v = v ⊗ₜ[k] 1 := by
  have h₁ : V.coact (LinearMap.toSpanSingleton k V v 1) = V.coact v := congrArg _ (one_smul k v)
  have h₂ : (LinearMap.toSpanSingleton k V v).rTensor A ((1 : k) ⊗ₜ[k] (1 : A)) = v ⊗ₜ[k] 1 :=
    congrArg (· ⊗ₜ[k] (1 : A)) (one_smul k v)
  exact ⟨fun h => h₁.symm.trans ((LinearMap.congr_fun h (1 : k)).trans h₂),
    fun h => LinearMap.ext_ring (h₁.trans (h.trans h₂.symm))⟩

/-- **Kolchin's theorem** for affine algebraic groups: if all points are unipotent, every
representation other than zero has a fixed vector other than zero. -/
theorem exists_coact_eq_tmul_one [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k A]
    (hA : ∀ g : A →ₐ[k] k, IsUnipotentPoint k g) (V : FDComod k A) [Nontrivial V] :
    ∃ v : V, v ≠ 0 ∧ V.coact v = v ⊗ₜ[k] 1 := by
  have : IsReduced A := isReduced_of_charZero (k := k)
  obtain ⟨v, -, hv, hfix⟩ := Module.End.exists_ne_zero_forall_eq_self_of_isNilpotent
    (MonoidHom.mrange (SatakeCategory.pointAct V)) (by
      rintro _ ⟨g, rfl⟩
      exact SatakeCategory.isNilpotent_act_sub_one_of_isUnipotentPoint _ (hA g.ofConv) V)
    ⊤ top_ne_bot fun _ _ _ _ => trivial
  have hact (φ : A →ₗ[k] k) : FDComod.act φ V v = φ 1 • v := by
    refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun ξ => ?_)
    have hξ : FDComod.coeffMap V ξ v - algebraMap k A (ξ v) = 0 :=
      OpenOrbit.eq_zero_of_forall_point (k := k) _ fun g => by
        have h := congrArg ξ (hfix _ ⟨toConv g, rfl⟩)
        rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero]
        exact (FDComod.apply_act V ξ g.toLinearMap v).symm.trans h
    rw [map_sub, FDComod.apply_act, sub_eq_zero.1 hξ, Algebra.algebraMap_eq_smul_one]
    simp [mul_comm]
  refine ⟨v, hv, (toSpanSingleton_mem_homSubmodule_iff V v).1
    (FDComod.mem_homSubmodule_of_forall_act_comm _ fun φ => LinearMap.ext_ring ?_)⟩
  have h : FDComod.act φ (FDComod.trivialRep (k := k) A k) (1 : k) = φ 1 :=
    mul_one (φ 1)
  exact (congrArg (fun c : k => c • v) h).trans
    ((hact φ).symm.trans (congrArg _ (one_smul k v).symm))

/-- If every representation other than zero has a fixed vector other than zero, every point acts
unipotently on all representations. -/
theorem isNilpotent_act_sub_one (h : ∀ (V : FDComod k A) [Nontrivial V],
      ∃ v : V, v ≠ 0 ∧ V.coact v = v ⊗ₜ[k] 1) (g : A →ₐ[k] k) (V : FDComod k A) :
    IsNilpotent (FDComod.act g.toLinearMap V - 1) := by
  induction hn : Module.finrank k V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
  rcases subsingleton_or_nontrivial V with _ | _
  · exact ⟨1, Subsingleton.elim _ _⟩
  obtain ⟨v, hv, hfix⟩ := h V
  let f : FDComod.trivialRep (k := k) A k ⟶ V :=
    ⟨LinearMap.toSpanSingleton k V v, (toSpanSingleton_mem_homSubmodule_iff V v).2 hfix⟩
  have hrank : Module.finrank k V = Module.finrank k k + Module.finrank k (FDComod.cokernel f) :=
    FDComod.finrank_of_shortExact (FDComod.shortExact_cokernelπ f (smul_left_injective k hv))
  rw [Module.finrank_self] at hrank
  obtain ⟨m, hm⟩ := ih _ (by omega) (FDComod.cokernel f) rfl
  have hπ : (FDComod.act g.toLinearMap (FDComod.cokernel f) - 1).comp
      (FDComod.Hom.toLinearMap (FDComod.cokernelπ f)) =
        (FDComod.Hom.toLinearMap (FDComod.cokernelπ f)).comp (FDComod.act g.toLinearMap V - 1) := by
    rw [LinearMap.sub_comp, LinearMap.comp_sub, FDComod.act_comm]
    rfl
  refine ⟨m + 1, LinearMap.ext fun w => ?_⟩
  have hw : ((FDComod.act g.toLinearMap V - 1) ^ m) w ∈
      LinearMap.range (FDComod.Hom.toLinearMap f) := by
    rw [← FDComod.ker_cokernelπ, LinearMap.mem_ker, ← LinearMap.comp_apply,
      ← Module.End.commute_pow_left_of_commute hπ, hm]
    rfl
  obtain ⟨(c : k), hc⟩ := hw
  have hgv : FDComod.act g.toLinearMap V v = v := by
    rw [FDComod.act_apply, hfix]
    simp
  rw [pow_succ', Module.End.mul_apply, ← hc]
  change (FDComod.act g.toLinearMap V - 1) (c • v) = 0
  rw [map_smul, LinearMap.sub_apply, hgv, Module.End.one_apply, sub_self, smul_zero]

/-- **The converse of Kolchin's theorem**: if every representation other than zero has a fixed
vector other than zero, all points are unipotent. -/
theorem isUnipotentPoint_of_forall_exists_coact_eq_tmul_one
    (h : ∀ (V : FDComod k A) [Nontrivial V], ∃ v : V, v ≠ 0 ∧ V.coact v = v ⊗ₜ[k] 1)
    (g : A →ₐ[k] k) : IsUnipotentPoint k g := by
  intro a
  obtain ⟨V, ha⟩ := FDComod.exists_mem_coeffSpan (k := k) a
  obtain ⟨n, hn⟩ := isNilpotent_act_sub_one h g V
  refine ⟨n, ?_⟩
  change a ∈ LinearMap.ker ((FDComod.regAct g.toLinearMap - 1) ^ n)
  refine (iSup_le fun ξ => ?_ : FDComod.coeffSpan V ≤ _) ha
  rintro _ ⟨v, rfl⟩
  have hξ : (FDComod.regAct g.toLinearMap - 1).comp (FDComod.coeffMap V ξ) =
      (FDComod.coeffMap V ξ).comp (FDComod.act g.toLinearMap V - 1) :=
    LinearMap.ext fun w => by simp [FDComod.coeffMap_act]
  rw [LinearMap.mem_ker, ← LinearMap.comp_apply, Module.End.commute_pow_left_of_commute hξ, hn,
    LinearMap.comp_zero, LinearMap.zero_apply]

end BunUnipotent
