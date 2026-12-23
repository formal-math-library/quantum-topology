/-
The brackets of the pushes where the twists of blocks die.
-/
import Canon.Casson.Morita.Proofs.JohnsonKernel.PushProduct
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.PushClass

/-!
# The brackets of the pushes

Let a homomorphism kill the twists of blocks.  The image of the group of the pushes has class
two, so the image of a bracket is central in it, is bilinear, and depends on the classes alone.
If the homomorphism loses nothing of the action, every push acting trivially is a product of
brackets of the generators; if moreover it kills the inner elements, those of the two pushes of
each handle have product one.

## Main results

* `FiniteTypeFoundations.JohnsonKernel.bracketHom`: the bracket as a homomorphism.
* `FiniteTypeFoundations.JohnsonKernel.bracketHom_eq_prod`: it is read on the classes.
* `FiniteTypeFoundations.JohnsonKernel.map_pushBracket_congr`: it depends on the classes alone.
* `FiniteTypeFoundations.JohnsonKernel.map_mem_bracketPairs`: the pushes acting trivially.
* `FiniteTypeFoundations.JohnsonKernel.prod_bracketHom_eq_one`: the relation.
-/

noncomputable section

open scoped commutatorElement

namespace FiniteTypeFoundations.JohnsonKernel

open Surface.Johnson (wordStabilizer)
open MoritaCore (Vec omega blockTwist)

variable {n : ℕ} {G : Type*} [Group G]

/-- The twist of the first handle commutes with the pushes. -/
theorem commute_alpha_of_mem_pushGroup {u : wordStabilizer (n + 2)} (hu : u ∈ pushGroup n) :
    Commute (alpha 0) u := by
  refine Subgroup.mem_centralizer_iff.1 ((Subgroup.closure_le
    (Subgroup.centralizer {(alpha 0 : wordStabilizer (n + 2))})).2 ?_ hu) _ rfl
  rintro _ (rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩) <;> refine Subgroup.mem_centralizer_iff.2 ?_ <;>
    rintro _ rfl
  exacts [rfl, (commute_alpha_push k).1, (commute_alpha_push k).2]

/-- The bracket with the order changed is the inverse. -/
theorem pushBracket_swap {u v : wordStabilizer (n + 2)} (hu : u ∈ pushGroup n)
    (hv : v ∈ pushGroup n) : pushBracket v u = (pushBracket u v)⁻¹ := by
  have hc : ⁅v, u⁆ ∈ pushGroup n := mul_mem (mul_mem (mul_mem hv hu) (inv_mem hv)) (inv_mem hu)
  rw [pushBracket, pushBracket, mul_inv_rev, commutatorElement_inv,
    MoritaCore.omega_swap (pushVec v), ← zpow_neg, mul_neg, ← neg_mul, neg_neg]
  exact (((commute_alpha_of_mem_pushGroup hc).zpow_left _).eq).symm.trans (by ring_nf)

/-- The bracket with the twist of the first handle is one. -/
theorem pushBracket_alpha {v : wordStabilizer (n + 2)} (hv : v ∈ pushGroup n) :
    pushBracket (alpha 0) v = 1 := by
  rw [pushBracket, commutatorElement_eq_one_iff_commute.2 (commute_alpha_of_mem_pushGroup hv),
    pushVec_alpha]
  simp

variable (π : wordStabilizer (n + 2) →* G)

/-- The image of the group of the pushes. -/
abbrev pushImage : Subgroup G := (pushGroup n).map π

/-- The centre of the image is commutative. -/
instance centreCommGroup : CommGroup (Subgroup.center (pushImage π)) :=
  { (inferInstance : Group (Subgroup.center (pushImage π))) with mul_comm := mul_comm' }

variable (hπ : ∀ p h (hph : p + h ≤ n + 2), π (blockTwist p h hph) = 1)
include hπ

/-- The images of commutators and of the twist of the first handle are central. -/
theorem commute_map_pushGroup {u v w : wordStabilizer (n + 2)} (hu : u ∈ pushGroup n)
    (hv : v ∈ pushGroup n) (hw : w ∈ pushGroup n) (k : ℤ) :
    Commute (π (⁅u, v⁆ * alpha 0 ^ k)) (π w) := by
  rw [map_mul]
  exact (commute_commutatorElement_push π hπ hu hv hw).mul_left
    (((commute_alpha_of_mem_pushGroup hw).zpow_left k).map π)

/-- The image of a bracket, in the centre of the image of the pushes. -/
def bracketValue (u v : pushGroup n) : Subgroup.center (pushImage π) :=
  ⟨⟨π (pushBracket u.1 v.1), Subgroup.mem_map_of_mem π (pushBracket_mem u.2 v.2)⟩,
    Subgroup.mem_center_iff.2 fun ⟨_, w, hw, e⟩ => Subtype.ext (by
      subst e
      exact ((commute_map_pushGroup π hπ u.2 v.2 hw _).eq).symm)⟩

omit hπ in
/-- The element of the centre in the group. -/
abbrev centreVal : Subgroup.center (pushImage π) →* G :=
  (pushImage π).subtype.comp (Subgroup.center (pushImage π)).subtype

omit hπ in
/-- The value is injective. -/
theorem centreVal_injective : Function.Injective (centreVal π) :=
  Subtype.val_injective.comp Subtype.val_injective

/-- **The bracket is additive.** -/
theorem map_pushBracket_mul {u u' v : wordStabilizer (n + 2)} (hu : u ∈ pushGroup n)
    (hu' : u' ∈ pushGroup n) (hv : v ∈ pushGroup n) :
    π (pushBracket (u * u') v) = π (pushBracket u v) * π (pushBracket u' v) := by
  have hc : π u * π ⁅u', v⁆ * (π u)⁻¹ = π ⁅u', v⁆ := by
    rw [(commute_commutatorElement_push π hπ hu' hv hu).symm.eq, mul_inv_cancel_right]
  have hcc : Commute (π ⁅u', v⁆) (π ⁅u, v⁆) :=
    commute_commutatorElement_push π hπ hu' hv
      (mul_mem (mul_mem (mul_mem hu hv) (inv_mem hu)) (inv_mem hv))
  have hxc : Commute (π (alpha 0) ^ (-2 * omega (pushVec u) (pushVec v))) (π ⁅u', v⁆) :=
    (((commute_alpha_of_mem_pushGroup (mul_mem (mul_mem (mul_mem hu' hv) (inv_mem hu'))
      (inv_mem hv))).map π).zpow_left _)
  have e : ⁅u * u', v⁆ = u * ⁅u', v⁆ * u⁻¹ * ⁅u, v⁆ := by group
  simp only [pushBracket, pushVec_mul hu hu', map_add, LinearMap.add_apply, mul_add, map_mul,
    map_zpow, e, map_inv, zpow_add, hc]
  rw [hcc.eq]
  simp only [mul_assoc]
  rw [← mul_assoc (π ⁅u', v⁆), ← hxc.eq, mul_assoc]

/-- **The bracket as a homomorphism** in the first push. -/
def bracketHom (v : pushGroup n) : pushGroup n →* Subgroup.center (pushImage π) :=
  MonoidHom.mk' (fun u => bracketValue π hπ u v) fun u u' =>
    centreVal_injective π (map_pushBracket_mul π hπ u.2 u'.2 v.2)

/-- Its values. -/
theorem centreVal_bracketHom (u v : pushGroup n) :
    centreVal π (bracketHom π hπ v u) = π (pushBracket u.1 v.1) := rfl

/-- The homomorphism with the order changed. -/
theorem bracketHom_swap (u v : pushGroup n) :
    bracketHom π hπ u v = (bracketHom π hπ v u)⁻¹ := by
  refine centreVal_injective π ?_
  rw [centreVal_bracketHom, map_inv, centreVal_bracketHom, pushBracket_swap u.2 v.2, map_inv]

/-- It kills the twist of the first handle. -/
theorem bracketHom_alpha (v : pushGroup n) :
    bracketHom π hπ v ⟨alpha 0, alpha_push_mem_pushGroup.1⟩ = 1 := by
  refine centreVal_injective π ?_
  rw [centreVal_bracketHom, pushBracket_alpha v.2, map_one, map_one]

omit hπ in
/-- The bracket of two generators in the group of the pushes. -/
abbrev genPush (a : Fin (n + 1) ⊕ Fin (n + 1)) : pushGroup n := ⟨pushGen a, pushGen_mem a⟩

/-- **The bracket is read on the classes.** -/
theorem bracketHom_eq_prod (u v : pushGroup n) :
    bracketHom π hπ v u = ∏ a, ∏ b,
      bracketHom π hπ (genPush b) (genPush a) ^ (pushVec u.1 a * pushVec v.1 b) := by
  rw [eq_prod_pushVec _ (bracketHom_alpha π hπ v) u]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [bracketHom_swap π hπ v, eq_prod_pushVec _ (bracketHom_alpha π hπ _) v, ← Finset.prod_inv_distrib,
    ← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [bracketHom_swap π hπ (genPush a) (genPush b)]
  simp [inv_zpow', ← zpow_mul, mul_comm]

/-- **The bracket depends on the classes alone.** -/
theorem map_pushBracket_congr {u u' v v' : wordStabilizer (n + 2)} (hu : u ∈ pushGroup n)
    (hu' : u' ∈ pushGroup n) (hv : v ∈ pushGroup n) (hv' : v' ∈ pushGroup n)
    (h : pushVec u = pushVec u') (h' : pushVec v = pushVec v') :
    π (pushBracket u v) = π (pushBracket u' v') := by
  rw [← centreVal_bracketHom π hπ ⟨u, hu⟩ ⟨v, hv⟩, ← centreVal_bracketHom π hπ ⟨u', hu'⟩ ⟨v', hv'⟩,
    bracketHom_eq_prod, bracketHom_eq_prod π hπ ⟨u', hu'⟩]
  simp only [h, h']

omit hπ in
/-- The group of the brackets of the generators. -/
def bracketPairs (n : ℕ) : Subgroup (wordStabilizer (n + 2)) :=
  Subgroup.closure (Set.range fun p : (Fin (n + 1) ⊕ Fin (n + 1)) × (Fin (n + 1) ⊕ Fin (n + 1)) =>
    pushBracket (pushGen p.1) (pushGen p.2))

omit hπ in
/-- It consists of pushes acting trivially. -/
theorem bracketPairs_le : bracketPairs n ≤ pushGroup n ⊓ (homologyHom (n + 2)).ker := by
  refine (Subgroup.closure_le _).2 ?_
  rintro _ ⟨⟨a, b⟩, rfl⟩
  exact ⟨pushBracket_mem (pushGen_mem a) (pushGen_mem b),
    homologyHom_pushBracket (pushGen_mem a) (pushGen_mem b)⟩

/-- The brackets come from those of the generators. -/
theorem map_pushBracket_mem_bracketPairs {u v : wordStabilizer (n + 2)} (hu : u ∈ pushGroup n)
    (hv : v ∈ pushGroup n) : π (pushBracket u v) ∈ (bracketPairs n).map π := by
  rw [← centreVal_bracketHom π hπ ⟨u, hu⟩ ⟨v, hv⟩, bracketHom_eq_prod]
  show _ ∈ ((bracketPairs n).map π)
  refine Subgroup.mem_comap.1 (prod_mem fun a _ => prod_mem fun b _ => zpow_mem ?_ _)
  exact ⟨_, Subgroup.subset_closure ⟨(a, b), rfl⟩, rfl⟩

/-- **The pushes that act trivially** are products of the brackets of the generators. -/
theorem map_mem_bracketPairs (hker : π.ker ≤ (homologyHom (n + 2)).ker)
    {θ : wordStabilizer (n + 2)} (hθ : θ ∈ pushGroup n) (h1 : homologyHom (n + 2) θ = 1) :
    π θ ∈ (bracketPairs n).map π := by
  set U := pushImage π
  set X := (bracketPairs n ⊔ Subgroup.zpowers (alpha 0)).map π with hX
  set N := X.subgroupOf U
  have hcen : X ≤ Subgroup.centralizer (U : Set G) := by
    rw [hX, Subgroup.map_sup, MonoidHom.map_zpowers, sup_le_iff, Subgroup.zpowers_le]
    refine ⟨?_, ?_⟩
    · rw [bracketPairs, MonoidHom.map_closure, Subgroup.closure_le]
      rintro _ ⟨_, ⟨⟨a, b⟩, rfl⟩, rfl⟩ _ ⟨w, hw, rfl⟩
      exact ((commute_map_pushGroup π hπ (pushGen_mem a) (pushGen_mem b) hw _).eq).symm
    · rintro _ ⟨w, hw, rfl⟩
      exact (((commute_alpha_of_mem_pushGroup hw).map π).eq).symm
  have : N.Normal := ⟨fun x hx y => by
    have h := hcen hx y.1 y.2
    rw [show y * x * y⁻¹ = x from Subtype.ext (by
      show y.1 * x.1 * y.1⁻¹ = x.1
      rw [show y.1 * x.1 = x.1 * y.1 from h, mul_inv_cancel_right])]
    exact hx⟩
  have hcomm : ∀ x y : U, ⁅x, y⁆ ∈ N := by
    intro x y
    obtain ⟨u, hu, hux⟩ := x.2
    obtain ⟨v, hv, hvy⟩ := y.2
    refine Subgroup.mem_subgroupOf.2 ?_
    have e : π ⁅u, v⁆ = π (pushBracket u v) * π (alpha 0) ^ (2 * omega (pushVec u) (pushVec v)) := by
      rw [pushBracket, map_mul, map_zpow, mul_assoc, ← zpow_add]
      simp
    rw [show ((⁅x, y⁆ : U) : G) = π ⁅u, v⁆ by
        rw [map_commutatorElement, hux, hvy]; exact map_commutatorElement U.subtype x y,
      e, hX, Subgroup.map_sup]
    exact mul_mem (Subgroup.mem_sup_left (map_pushBracket_mem_bracketPairs π hπ hu hv))
      (Subgroup.mem_sup_right (zpow_mem (Subgroup.mem_map_of_mem π (Subgroup.mem_zpowers _)) _))
  let _ : CommGroup (U ⧸ N) :=
    { (inferInstance : Group (U ⧸ N)) with
      mul_comm := fun x y => by
        induction x using QuotientGroup.induction_on with
        | H x => induction y using QuotientGroup.induction_on with
          | H y =>
            rw [← commute_iff_eq, ← commutatorElement_eq_one_iff_commute,
              ← QuotientGroup.mk'_apply N x, ← QuotientGroup.mk'_apply N y,
              ← map_commutatorElement, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
            exact hcomm x y }
  let ψ : pushGroup n →* U ⧸ N := (QuotientGroup.mk' N).comp (π.subgroupMap (pushGroup n))
  have hx : ψ ⟨alpha 0, alpha_push_mem_pushGroup.1⟩ = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2
      (Subgroup.mem_map_of_mem π (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))))
  have hv : pushVec θ = 0 :=
    pushVec_eq (p := 0) (q := 1) (by rw [h1]; rfl)
  have hψ : ψ ⟨θ, hθ⟩ = 1 := by rw [eq_prod_pushVec ψ hx]; simp [hv]
  have hmem : π θ ∈ X := Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq_one_iff _).1 hψ)
  obtain ⟨φ, hφ, hφθ⟩ := hmem
  rw [SetLike.mem_coe, ← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right _ _ (by
    intro p hp
    have hc := commute_alpha_of_mem_pushGroup (bracketPairs_le hp).1
    refine Subgroup.mem_normalizer_iff.2 fun y => ?_
    constructor <;> intro hy
    · obtain ⟨k, rfl⟩ := hy
      exact ⟨k, by simp only; rw [← (hc.zpow_left k).eq, mul_inv_cancel_right]⟩
    · obtain ⟨k, hk⟩ := hy
      exact ⟨k, by simp only at hk ⊢; rw [eq_mul_inv_iff_mul_eq, ← (hc.zpow_left k).symm.eq,
        mul_left_cancel_iff] at hk; exact hk⟩)] at hφ
  obtain ⟨p, hp, _, ⟨k, rfl⟩, rfl⟩ := hφ
  simp only at hφθ
  have hk : homologyHom (n + 2) (p * alpha 0 ^ k) = 1 := by
    have h := hker (x := (p * alpha 0 ^ k) * θ⁻¹) (by simp [← hφθ])
    rwa [MonoidHom.mem_ker, map_mul, map_inv, h1, inv_one, mul_one] at h
  rw [map_mul, (bracketPairs_le hp).2, one_mul] at hk
  have hk0 : k = 0 := by
    have h := homologyHom_alpha_zpow k 0 (0 : Vec (n + 1))
    rw [hk] at h
    simpa using (withHandle_inj h).1.symm
  exact ⟨p, hp, by rw [← hφθ, hk0, zpow_zero, mul_one]⟩

/-- **The relation**: the brackets of the two pushes of each handle have product one, where the
inner elements die as well. -/
theorem prod_bracketHom_eq_one (hinner : ∀ θ w, Realises θ w → π θ = 1) :
    ∏ k : Fin (n + 1), bracketHom π hπ (genPush (.inr k)) (genPush (.inl k)) = 1 := by
  set x : Subgroup.center (pushImage π) := ⟨⟨π (alpha 0),
      Subgroup.mem_map_of_mem π alpha_push_mem_pushGroup.1⟩,
    Subgroup.mem_center_iff.2 fun ⟨_, w, hw, e⟩ => Subtype.ext (by
      subst e; exact (((commute_alpha_of_mem_pushGroup hw).map π).eq).symm)⟩
  set c : Fin (n + 1) → Subgroup.center (pushImage π) :=
    fun k => bracketHom π hπ (genPush (.inr k)) (genPush (.inl k))
  have hk : ∀ k : Fin (n + 1), π (pushCommutator (n := n) k) = centreVal π ((c k)⁻¹ * x⁻¹ ^ 2) := by
    intro k
    have e : bracketHom π hπ ((genPush (.inl k))⁻¹) ((genPush (.inr k))⁻¹) = (c k)⁻¹ := by
      rw [map_inv, bracketHom_swap π hπ ((genPush (.inl k))⁻¹) (genPush (.inr k)), inv_inv,
        map_inv]
    have hw : omega (pushVec (pushGen (.inr k))⁻¹) (pushVec (pushGen (.inl k))⁻¹) = -1 := by
      have hi : ∀ a : Fin (n + 1) ⊕ Fin (n + 1), pushVec (pushGen a)⁻¹ = -Pi.single a 1 := fun a => by
        have h := pushVec_mul (inv_mem (pushGen_mem a)) (pushGen_mem a)
        rw [inv_mul_cancel, pushVec_pushGen,
          show pushVec (1 : wordStabilizer (n + 2)) = 0 from
            congrArg Multiplicative.toAdd (map_one (pushVecHom n))] at h
        exact eq_neg_of_add_eq_zero_left h.symm
      simp [hi]
    rw [← e, map_mul, centreVal_bracketHom, map_pow, map_inv]
    show π (pushCommutator (n := n) k) =
      π (pushBracket (pushGen (.inr k))⁻¹ (pushGen (.inl k))⁻¹) * (π (alpha 0))⁻¹ ^ 2
    rw [pushBracket, hw, map_mul, map_zpow, mul_assoc]
    simp [pushCommutator, pushGen, pushA, pushB, commutatorElement_def, mul_assoc, zpow_ofNat]
  have h := map_prod_pushCommutator π hπ hinner
  rw [map_list_prod, List.map_ofFn, Function.comp_def, funext hk,
    ← Function.comp_def (centreVal π), ← List.map_ofFn, ← map_list_prod, List.prod_ofFn,
    Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, show (π (alpha 0)) = centreVal π x from rfl, ← map_pow, ← map_inv] at h
  have h' := centreVal_injective π h
  rw [← pow_mul, inv_pow, show 2 * (n + 1) = 2 * n + 2 by ring] at h'
  simpa using h'

end FiniteTypeFoundations.JohnsonKernel

end
