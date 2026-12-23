/-
The Tambara–Yamagami ring as the extension of a group ring by one basis vector.
-/
import Canon.Lemmas.ZPlusRing.Basic
import Canon.TambaraYamagami.FusionRing

/-!
# The Tambara–Yamagami ring as an extension of the group ring

The ring `TY_G` of a finite group `G` is introduced as the extension `ℤG ⊕ ℤX` of the based ring
`ℤG` by one basis vector `X` with `g X = X g = X` and `X ^ 2 = ∑ g`.  The library builds this ring
on the pairs of an element of the group ring and an integer.  Here `TambaraYamagami.FusionRing G`
is recognised among all rings with a basis indexed by the elements of `G` and one further index.

* `Checks.TambaraYamagamiRing.existsUnique_ringEquiv_of_relations`: a ring whose basis satisfies
  these relations is `TY_G`, by exactly one isomorphism that matches the bases.
* `Checks.TambaraYamagamiRing.relations_of_isBasedRing`: in a based ring that extends `ℤG` by one
  basis vector `X` the relations hold as soon as `X` does not occur in `X ^ 2`.
* `Checks.TambaraYamagamiRing.existsUnique_ringEquiv`: so every such based ring is `TY_G`.
-/

open Module TambaraYamagami

namespace Checks.TambaraYamagamiRing

universe u v

variable (G : Type u) [Group G] [Finite G] {A : Type v} [Ring A] (b : Basis (Option G) ℤ A)

/-- **The Tambara–Yamagami ring is determined by its relations.**  A ring with a basis formed by
the elements of `G`, multiplied as in `G`, and one further element `X` with `g X = X g = X` and
`X ^ 2 = ∑ g` is `TY_G`: exactly one isomorphism of rings matches the bases. -/
theorem existsUnique_ringEquiv_of_relations
    (hmul : ∀ g h, b (some g) * b (some h) = b (some (g * h)))
    (hleft : ∀ g, b (some g) * b none = b none) (hright : ∀ g, b none * b (some g) = b none)
    (hsq : b none * b none = ∑ᶠ g : G, b (some g)) :
    ∃! e : (FusionRing G).carrier ≃+* A, ∀ o, e ((FusionRing G).basis o) = b o := by
  cases nonempty_fintype G
  let L : (FusionRing G).carrier ≃ₗ[ℤ] A := (FusionRing G).basis.equiv b (Equiv.refl _)
  have hL : ∀ o, L ((FusionRing G).basis o) = b o := fun o =>
    (FusionRing G).basis.equiv_apply o b (Equiv.refl _)
  have key : (LinearMap.mul ℤ (FusionRing G).carrier).compr₂ L.toLinearMap =
      (LinearMap.mul ℤ A).compl₁₂ L.toLinearMap L.toLinearMap := by
    refine (FusionRing G).basis.ext fun s => (FusionRing G).basis.ext fun t => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      LinearEquiv.coe_coe, hL]
    cases s with
    | some g =>
      cases t with
      | some h => rw [FusionRing.Carrier.basis_some_mul_some, hL, hmul]
      | none => rw [FusionRing.Carrier.basis_some_mul_none, hL, hleft]
    | none =>
      cases t with
      | some h => rw [FusionRing.Carrier.basis_none_mul_some, hL, hright]
      | none =>
        rw [FusionRing.Carrier.basis_none_mul_none, hsq, finsum_eq_sum_of_fintype,
          finsum_eq_sum_of_fintype, map_sum]
        exact Finset.sum_congr rfl fun g _ => hL (some g)
  refine ⟨{ L.toAddEquiv with map_mul' := fun x y => LinearMap.congr_fun₂ key x y }, hL, ?_⟩
  intro e he
  refine RingEquiv.ext fun x => ?_
  exact LinearMap.congr_fun ((FusionRing G).basis.ext (f₁ := e.toAddEquiv.toIntLinearEquiv)
    (f₂ := L.toLinearMap) fun o => (he o).trans (hL o).symm) x

variable {b} in
omit [Finite G] in
/-- In a based ring that extends the group ring by one basis vector `X` which does not occur in
`X ^ 2`, the only basis element occurring in the identity is the unit of `G`. -/
theorem unitIndices_eq (hb : IsBasedRing b)
    (hmul : ∀ g h, b (some g) * b (some h) = b (some (g * h)))
    (hX : b.repr (b none * b none) none = 0) : ZPlusRingB.unitIndices b = {some 1} := by
  obtain ⟨hz, star, hinv, hanti, h1, h0⟩ := hb
  have hsub : ∀ i ∈ ZPlusRingB.unitIndices b, i = some 1 := by
    intro i hi
    have h := ZPlusRingB.basis_mul_self_of_mem_unitIndices hz hi
    cases i with
    | none =>
      rw [h, Basis.repr_self, Finsupp.single_eq_same] at hX
      exact absurd hX one_ne_zero
    | some g =>
      rw [hmul] at h
      exact congrArg some (mul_eq_left.mp (Option.some_injective _ (b.injective h)))
  refine Set.Subset.antisymm hsub ?_
  rintro _ rfl
  by_contra hmem
  have hempty : ZPlusRingB.unitIndices b = ∅ :=
    Set.eq_empty_of_forall_notMem fun i hi => hmem (hsub i hi ▸ hi)
  have hone := ZPlusRingB.one_eq_finsum hinv hanti h1 h0
  rw [hempty, finsum_mem_empty] at hone
  exact b.ne_zero none (by rw [← one_mul (b none), hone, zero_mul])

variable {b} in
/-- **One new basis vector forces the relations.**  Let a based ring have a basis formed by the
elements of `G`, multiplied as in `G`, and one further element `X` that does not occur in
`X ^ 2`.  Then `g X = X g = X` for every `g` and `X ^ 2 = ∑ g`. -/
theorem relations_of_isBasedRing (hb : IsBasedRing b)
    (hmul : ∀ g h, b (some g) * b (some h) = b (some (g * h)))
    (hX : b.repr (b none * b none) none = 0) :
    (∀ g, b (some g) * b none = b none) ∧ (∀ g, b none * b (some g) = b none) ∧
      b none * b none = ∑ᶠ g : G, b (some g) := by
  classical
  cases nonempty_fintype G
  have hI := unitIndices_eq G hb hmul hX
  obtain ⟨hz, star, hinv, hanti, h1, h0⟩ := hb
  have hone : b (some 1) = 1 := by
    rw [ZPlusRingB.one_eq_finsum hinv hanti h1 h0, hI, finsum_mem_singleton]
  have hstar : ∀ g, star (some g) = some g⁻¹ := by
    intro g
    by_contra hne
    have h := h0 (some g⁻¹) (some g) (Ne.symm hne)
    rw [hmul, inv_mul_cancel, ZPlusRingB.tau_basis, if_pos (by rw [hI]; rfl)] at h
    exact one_ne_zero h
  have hnone : star none = none := by
    rcases hs : star none with _ | g
    · rfl
    · have h := hinv none
      rw [hs, hstar] at h
      exact absurd h (Option.some_ne_none _)
  -- the elements of `G` do not occur in `g X`
  have hcoord : ∀ g k, b.repr (b (some g) * b none) (some k) = 0 := by
    intro g k
    rw [ZPlusRingB.repr_mul_eq_tau hinv h1 h0, hstar, ← mul_assoc, hmul]
    exact h0 _ _ (by rw [hnone]; exact Option.some_ne_none _)
  have hmult : ∀ g, b (some g) * b none = b.repr (b (some g) * b none) none • b none := by
    intro g
    refine b.repr.injective (Finsupp.ext fun o => ?_)
    rw [map_zsmul, Finsupp.smul_apply, Basis.repr_self, smul_eq_mul, Finsupp.single_apply]
    cases o with
    | none => rw [if_pos rfl, mul_one]
    | some k => rw [hcoord, if_neg (Option.some_ne_none k).symm, mul_zero]
  have hleft : ∀ g, b (some g) * b none = b none := by
    intro g
    have h : b.repr (b (some g⁻¹) * b none) none * b.repr (b (some g) * b none) none = 1 := by
      have e : b (some g⁻¹) * (b (some g) * b none) = b none := by
        rw [← mul_assoc, hmul, inv_mul_cancel, hone, one_mul]
      rw [hmult g, mul_smul_comm, hmult g⁻¹, smul_smul] at e
      have e' := congrArg (fun x => b.repr x none) e
      rw [map_zsmul, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul,
        mul_one, mul_comm] at e'
      exact e'
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' h with ⟨-, h2⟩ | ⟨-, h2⟩
    · rw [hmult g, h2, one_smul]
    · have := hz.1 (some g) none none
      omega
  have hright : ∀ g, b none * b (some g) = b none := by
    intro g
    have h := hanti (b (some g⁻¹)) (b none)
    rw [hleft, Basis.constr_basis, Basis.constr_basis, hnone, hstar, inv_inv] at h
    exact h.symm
  refine ⟨hleft, hright, b.repr.injective (Finsupp.ext fun o => ?_)⟩
  rw [finsum_eq_sum_of_fintype, map_sum, Finsupp.finsetSum_apply]
  simp_rw [Basis.repr_self, Finsupp.single_apply]
  cases o with
  | none => rw [hX]; simp
  | some k =>
    have h : ZPlusRingB.tau b (b none * b none) = 1 := by
      have h2 := h1 none
      rwa [hnone] at h2
    rw [ZPlusRingB.repr_mul_eq_tau hinv h1 h0, hstar, ← mul_assoc, hleft, h]
    simp

variable {b} in
/-- **The Tambara–Yamagami ring among the based rings.**  A based ring that extends the group
ring of `G` by one basis vector `X` which does not occur in `X ^ 2` is `TY_G`: exactly one
isomorphism of rings matches the bases. -/
theorem existsUnique_ringEquiv (hb : IsBasedRing b)
    (hmul : ∀ g h, b (some g) * b (some h) = b (some (g * h)))
    (hX : b.repr (b none * b none) none = 0) :
    ∃! e : (FusionRing G).carrier ≃+* A, ∀ o, e ((FusionRing G).basis o) = b o :=
  have h := relations_of_isBasedRing G hb hmul hX
  existsUnique_ringEquiv_of_relations G b hmul h.1 h.2.1 h.2.2

end Checks.TambaraYamagamiRing
