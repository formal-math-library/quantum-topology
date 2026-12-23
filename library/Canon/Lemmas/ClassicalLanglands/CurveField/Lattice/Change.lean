/-
The effect on the cohomology of changing a lattice family at finitely many places.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Lattice.Basic
import Canon.Lemmas.ClassicalLanglands.CurveField.Lattice.RelativeIndex

/-!
# Changing finitely many lattices

When `L ≤ L'` differ at one place `x` there is an exact sequence
`0 → H⁰L → H⁰L' → L'ₓ/Lₓ → H¹L → H¹L' → 0`.  So finiteness passes from one family to the other and
the Euler characteristic changes by the relative index.

## Main definitions

* `CurveField.IsFiniteFamily`.

## Main results

* `CurveField.chi_eq_add_relIndex`, `CurveField.chi_eq_add_sum`.
-/

open AlgebraicSet Module

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {V : Type*} [AddCommGroup V] [Module k V]

/-- Both cohomology spaces are finite dimensional. -/
def IsFiniteFamily (L : Place k K → Submodule k V) : Prop :=
  FiniteDimensional k (H0 L) ∧ FiniteDimensional k (H1 L)

/-- Membership in the sections. -/
theorem mem_H0 {L : Place k K → Submodule k V} {v : V} : v ∈ H0 L ↔ ∀ x, v ∈ L x :=
  Submodule.mem_iInf L

section OnePlace

variable {L L' : Place k K → Submodule k V} {x : Place k K} (hle : L x ≤ L' x)
  (heq : ∀ y, y ≠ x → L y = L' y)

include hle heq

omit hle in
/-- The adeles of the two families agree. -/
private theorem adeles_eq : adeles L = adeles L' :=
  adeles_congr ((Set.finite_singleton x).subset fun y hy => by
    by_contra h
    exact hy (heq y h))

/-- The families compare everywhere. -/
private theorem le_everywhere (y : Place k K) : L y ≤ L' y := by
  rcases eq_or_ne y x with rfl | h
  · exact hle
  · exact (heq y h).le

/-- **One place, comparable lattices.** -/
theorem chi_eq_add_quotDim (hfin : IsFiniteOver (L' x) (L x)) :
    (IsFiniteFamily L ↔ IsFiniteFamily L') ∧
      (IsFiniteFamily L → chi L' = chi L + quotDim (L' x) (L x)) := by
  classical
  have hA := adeles_eq heq
  have hall := le_everywhere hle heq
  have hQ : FiniteDimensional k (L' x ⧸ (L x).comap (L' x).subtype) := hfin
  -- evaluation at `x`
  let ev : H0 L' →ₗ[k] L' x ⧸ (L x).comap (L' x).subtype :=
    ((L x).comap (L' x).subtype).mkQ ∘ₗ
      Submodule.inclusion (fun v hv => mem_H0.1 hv x : H0 L' ≤ L' x)
  -- the connecting map
  let sing : L' x →ₗ[k] adeles L :=
    (LinearMap.single k (fun _ : Place k K => V) x ∘ₗ (L' x).subtype).codRestrict (adeles L)
      fun v => (Set.finite_singleton x).subset fun y hy => by
        by_contra h
        exact hy (by simp [Pi.single_eq_of_ne (show y ≠ x from h)])
  let δ : (L' x ⧸ (L x).comap (L' x).subtype) →ₗ[k] H1 L :=
    Submodule.mapQ _ _ sing fun v hv => by
      refine Submodule.mem_sup_left (mem_boundedAdeles.2 fun y => ?_)
      change (Pi.single x (v : V) : Place k K → V) y ∈ L y
      rcases eq_or_ne y x with rfl | h
      · rw [Pi.single_eq_same]; exact hv
      · rw [Pi.single_eq_of_ne h]; exact zero_mem _
  -- the restriction
  let e : adeles L ≃ₗ[k] adeles L' := LinearEquiv.ofEq _ _ hA
  let π : H1 L →ₗ[k] H1 L' :=
    Submodule.mapQ _ _ e.toLinearMap fun a ha => by
      refine (sup_le_sup_right ?_ _ : principalPart L ≤ principalPart L') ha
      exact fun b hb => mem_boundedAdeles.2 fun y => hall y (mem_boundedAdeles.1 hb y)
  have hπ : Function.Surjective π := fun z => by
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ z
    exact ⟨Submodule.Quotient.mk (e.symm a), congrArg Submodule.Quotient.mk (e.apply_symm_apply a)⟩
  have hev : LinearMap.ker ev = (H0 L).comap (H0 L').subtype := by
    ext ⟨v, hv⟩
    rw [LinearMap.mem_ker, Submodule.mem_comap]
    change ((L x).comap (L' x).subtype).mkQ ⟨v, mem_H0.1 hv x⟩ = 0 ↔ v ∈ H0 L
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨fun h => mem_H0.2 fun y => ?_, fun h => mem_H0.1 h x⟩
    rcases eq_or_ne y x with rfl | hy
    · exact h
    · exact (heq y hy).symm ▸ mem_H0.1 hv y
  have hδ : LinearMap.ker δ = ev.range := by
    ext z
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ z
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    change (Submodule.Quotient.mk (sing v) : H1 L) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    constructor
    · intro h
      obtain ⟨β, hβ, γ, ⟨w, rfl⟩, hw⟩ := Submodule.mem_sup.1 h
      have hwy : ∀ y, β y + w = (Pi.single x (v : V) : Place k K → V) y := fun y => congrFun hw y
      have hβ' := mem_boundedAdeles.1 hβ
      have hwL : w ∈ H0 L' := mem_H0.2 fun y => by
        rw [show w = (Pi.single x (v : V) : Place k K → V) y - β y from eq_sub_of_add_eq' (hwy y)]
        refine sub_mem ?_ (hall y (hβ' y))
        rcases eq_or_ne y x with rfl | hy
        · rw [Pi.single_eq_same]; exact v.2
        · rw [Pi.single_eq_of_ne hy]; exact zero_mem _
      refine ⟨⟨w, hwL⟩, (Submodule.Quotient.eq _).2 ?_⟩
      have h2 := hwy x
      rw [Pi.single_eq_same] at h2
      change w - (v : V) ∈ L x
      rw [← h2, show w - (β x + w) = -β x by abel]
      exact neg_mem (hβ' x)
    · rintro ⟨⟨w, hwL⟩, hw⟩
      have hwv : w - (v : V) ∈ L x :=
        (Submodule.Quotient.eq ((L x).comap (L' x).subtype)).1 hw
      refine Submodule.mem_sup.2 ⟨(Pi.single x (v : V) : Place k K → V) - diag k K V w,
        mem_boundedAdeles.2 fun y => ?_, _, ⟨w, rfl⟩, by rw [sub_add_cancel]; rfl⟩
      rw [Pi.sub_apply, diag_apply]
      rcases eq_or_ne y x with rfl | hy
      · rw [Pi.single_eq_same, ← neg_sub]; exact neg_mem hwv
      · rw [Pi.single_eq_of_ne hy, zero_sub]
        exact neg_mem ((heq y hy).symm ▸ mem_H0.1 hwL y)
  have hkerπ : LinearMap.ker π = δ.range := by
    ext z
    constructor
    · intro hz
      obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ z
      have hz' : (a : Place k K → V) ∈ principalPart L' :=
        Submodule.mem_comap.1 ((Submodule.Quotient.mk_eq_zero _).1 (LinearMap.mem_ker.1 hz :) :)
      obtain ⟨β, hβ, γ, hγ, hsum⟩ := Submodule.mem_sup.1 hz'
      have hβ' := mem_boundedAdeles.1 hβ
      refine ⟨Submodule.Quotient.mk ⟨β x, hβ' x⟩, (Submodule.Quotient.eq _).2 ?_⟩
      change (Pi.single x (β x) : Place k K → V) - (a : Place k K → V) ∈ principalPart L
      rw [← hsum, sub_add_eq_sub_sub, sub_eq_add_neg _ γ]
      refine Submodule.add_mem_sup (mem_boundedAdeles.2 fun y => ?_) (neg_mem hγ)
      rw [Pi.sub_apply]
      rcases eq_or_ne y x with rfl | hy
      · rw [Pi.single_eq_same, sub_self]; exact zero_mem _
      · rw [Pi.single_eq_of_ne hy, zero_sub]; exact neg_mem ((heq y hy).symm ▸ hβ' y)
    · rintro ⟨z, rfl⟩
      obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ z
      refine (Submodule.Quotient.mk_eq_zero _).2
        (Submodule.mem_sup_left (mem_boundedAdeles.2 fun y => ?_))
      change (Pi.single x (v : V) : Place k K → V) y ∈ L' y
      rcases eq_or_ne y x with rfl | hy
      · rw [Pi.single_eq_same]; exact v.2
      · rw [Pi.single_eq_of_ne hy]; exact zero_mem _
  let e0 : ((H0 L).comap (H0 L').subtype) ≃ₗ[k] H0 L :=
    Submodule.comapSubtypeEquivOfLe fun v hv => mem_H0.2 fun y => hall y (mem_H0.1 hv y)
  have hiff : IsFiniteFamily L ↔ IsFiniteFamily L' := by
    constructor
    · rintro ⟨h0, h1⟩
      have : FiniteDimensional k (H0 L) := h0
      have : FiniteDimensional k (H1 L) := h1
      refine ⟨?_, Module.Finite.of_surjective π hπ⟩
      have : Module.Finite k (LinearMap.ker ev) := hev ▸ Module.Finite.equiv e0.symm
      have : Module.Finite k (H0 L' ⧸ LinearMap.ker ev) :=
        Module.Finite.equiv ev.quotKerEquivRange.symm
      exact Module.Finite.of_submodule_quotient (LinearMap.ker ev)
    · rintro ⟨h0, h1⟩
      have : FiniteDimensional k (H0 L') := h0
      have : FiniteDimensional k (H1 L') := h1
      refine ⟨Module.Finite.equiv e0, ?_⟩
      have : Module.Finite k (LinearMap.ker π) := hkerπ ▸ Module.Finite.range δ
      have : Module.Finite k (H1 L ⧸ LinearMap.ker π) :=
        Module.Finite.equiv (π.quotKerEquivOfSurjective hπ).symm
      exact Module.Finite.of_submodule_quotient (LinearMap.ker π)
  refine ⟨hiff, fun hL => ?_⟩
  have : FiniteDimensional k (H1 L) := hL.2
  have : FiniteDimensional k (H0 L') := (hiff.1 hL).1
  have d1 := ev.finrank_range_add_finrank_ker
  have d2 := δ.finrank_range_add_finrank_ker
  have d3 := π.finrank_range_add_finrank_ker
  rw [hev, e0.finrank_eq] at d1
  rw [hδ] at d2
  rw [hkerπ, LinearMap.range_eq_top.2 hπ, finrank_top] at d3
  rw [chi, chi, quotDim]
  omega

end OnePlace

/-- **One place.** -/
theorem chi_eq_add_relIndex {L L' : Place k K → Submodule k V} {x : Place k K}
    (heq : ∀ y, y ≠ x → L y = L' y) (hc : IsCommensurable (L' x) (L x)) (hL : IsFiniteFamily L) :
    IsFiniteFamily L' ∧ chi L' = chi L + relIndex (L' x) (L x) := by
  classical
  let M := Function.update L x (L' x ⊓ L x)
  have hMx : M x = L' x ⊓ L x := Function.update_self ..
  have hMy : ∀ y, y ≠ x → M y = L y := fun y hy => Function.update_of_ne hy ..
  have hf1 : IsFiniteOver (L x) (M x) := by
    rw [hMx, inf_comm]; exact (quotDim_inf _ _).1.2 hc.2
  have hf2 : IsFiniteOver (L' x) (M x) := by
    rw [hMx]; exact (quotDim_inf _ _).1.2 hc.1
  have h1 := chi_eq_add_quotDim (L := M) (L' := L) (hMx ▸ inf_le_right) hMy hf1
  have h2 := chi_eq_add_quotDim (L := M) (L' := L') (hMx ▸ inf_le_left)
    (fun y hy => (hMy y hy).trans (heq y hy)) hf2
  have hM := h1.1.2 hL
  refine ⟨h2.1.1 hM, ?_⟩
  rw [h2.2 hM, h1.2 hM, (relIndex_eq_of_le (hMx ▸ inf_le_left) (hMx ▸ inf_le_right) hf2 hf1).2]
  ring

/-- **Finitely many places.** -/
theorem chi_eq_add_sum {L L' : Place k K → Submodule k V} (S : Finset (Place k K))
    (heq : ∀ x ∉ S, L x = L' x) (hc : ∀ x ∈ S, IsCommensurable (L' x) (L x))
    (hL : IsFiniteFamily L) :
    IsFiniteFamily L' ∧ chi L' = chi L + ∑ x ∈ S, relIndex (L' x) (L x) := by
  classical
  induction S using Finset.induction_on generalizing L' with
  | empty =>
    obtain rfl : L = L' := funext fun x => heq x (Finset.notMem_empty x)
    exact ⟨hL, by simp⟩
  | insert a S ha ih =>
    obtain ⟨h1, h2⟩ := ih (L' := Function.update L' a (L a))
      (fun x hx => by
        rcases eq_or_ne x a with rfl | hxa
        · rw [Function.update_self]
        · rw [Function.update_of_ne hxa]
          exact heq x fun h => (Finset.mem_insert.1 h).elim hxa hx)
      (fun x hx => by
        rw [Function.update_of_ne fun h : x = a => ha (h ▸ hx)]
        exact hc x (Finset.mem_insert_of_mem hx))
    obtain ⟨h3, h4⟩ := chi_eq_add_relIndex (L := Function.update L' a (L a)) (L' := L') (x := a)
      (fun y hy => Function.update_of_ne hy ..)
      (by rw [Function.update_self]; exact hc a (Finset.mem_insert_self a S)) h1
    refine ⟨h3, ?_⟩
    rw [Function.update_self] at h4
    rw [h4, h2, Finset.sum_insert ha, Finset.sum_congr rfl fun x hx => by
      rw [Function.update_of_ne fun h : x = a => ha (h ▸ hx)]]
    ring

end CurveField
