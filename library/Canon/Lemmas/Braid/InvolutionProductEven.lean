/-
The even elements of a free product of groups of order two form a free group.
-/
import Canon.Lemmas.Braid.SphereOrbifold
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# The even elements of a free product of groups of order two

In the free product of `n + 1` groups of order two the elements of even length form a free group
on the products `x_i x_{i+1}`: the free product acts on two copies of that free group, and the
even elements act on the first by left multiplication.  For five generators the square of the
product of all is the image of an explicit word, whose normal closure is the kernel of the map
onto the even part of the orbifold group of the sphere with six cone points.

## Main results

* `InvolutionProduct.evenHom_injective`, `InvolutionProduct.range_evenHom`.
* `SphereOrbifold.ker_mk_comp_evenHom`, `SphereOrbifold.range_mk_comp_evenHom`.
-/

noncomputable section

namespace InvolutionProduct

open Multiplicative

variable {n : ℕ}

/-- The map of the free group sending the letter `i` to `x_i x_{i+1}`. -/
def evenHom (n : ℕ) : FreeGroup (Fin n) →* InvolutionProduct (Fin (n + 1)) :=
  FreeGroup.lift fun i => gen i.castSucc * gen i.succ

/-- The value on a letter. -/
@[simp]
theorem evenHom_of (i : Fin n) : evenHom n (FreeGroup.of i) = gen i.castSucc * gen i.succ := by
  simp [evenHom]

/-- The word mapped to `x_0 x_j`. -/
def offset (j : Fin (n + 1)) : FreeGroup (Fin n) := Fin.partialProd (fun i => FreeGroup.of i) j

/-- The image of `offset j` is `x_0 x_j`. -/
theorem evenHom_offset (j : Fin (n + 1)) : evenHom n (offset j) = gen 0 * gen j := by
  induction j using Fin.induction with
  | zero => simp [offset]
  | succ i ih =>
    rw [offset, Fin.partialProd_succ, map_mul, ← offset, ih, evenHom_of, mul_assoc,
      gen_mul_gen_cancel_left]

/-- The permutation of two copies of the free group by a generator. -/
def cosetPerm (j : Fin (n + 1)) : Equiv.Perm (FreeGroup (Fin n) × Bool) where
  toFun p := bif p.2 then ((offset j)⁻¹ * p.1, false) else (offset j * p.1, true)
  invFun p := bif p.2 then ((offset j)⁻¹ * p.1, false) else (offset j * p.1, true)
  left_inv := fun ⟨w, b⟩ => by cases b <;> simp
  right_inv := fun ⟨w, b⟩ => by cases b <;> simp

/-- The action on two copies of the free group. -/
def cosetAction (n : ℕ) :
    InvolutionProduct (Fin (n + 1)) →* Equiv.Perm (FreeGroup (Fin n) × Bool) :=
  lift cosetPerm fun j => Equiv.ext fun ⟨w, b⟩ => by cases b <;> simp [cosetPerm]

/-- An element of the free group acts on the first copy by left multiplication. -/
theorem cosetAction_evenHom (v w : FreeGroup (Fin n)) :
    cosetAction n (evenHom n v) (w, false) = (v * w, false) := by
  induction v using FreeGroup.induction_on generalizing w with
  | C1 => simp
  | of i =>
    simp [cosetAction, cosetPerm, offset, Fin.partialProd_succ, mul_assoc]
  | inv_of i ih =>
    rw [map_inv, map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq, ih, mul_inv_cancel_left]
  | mul x y hx hy => simp [hx, hy, mul_assoc]

/-- **The map of the free group is injective.** -/
theorem evenHom_injective : Function.Injective (evenHom n) := fun v v' h => by
  have h' := congrArg (fun g => (cosetAction n g (1, false)).1) h
  simpa [cosetAction_evenHom] using h'

/-- **The image of the free group consists of the even elements.** -/
theorem range_evenHom :
    (evenHom n).range = (parity : InvolutionProduct (Fin (n + 1)) →* _).ker := by
  refine le_antisymm ?_ fun g hg => ?_
  · rintro _ ⟨v, rfl⟩
    rw [MonoidHom.mem_ker, ← MonoidHom.comp_apply,
      show (parity : InvolutionProduct (Fin (n + 1)) →* _).comp (evenHom n) = 1 from
        FreeGroup.ext_hom _ _ fun i => by simp [← ofAdd_add, CharTwo.add_self_eq_zero],
      MonoidHom.one_apply]
  let place : FreeGroup (Fin n) × Bool → InvolutionProduct (Fin (n + 1)) := fun p =>
    bif p.2 then gen 0 * evenHom n p.1 else evenHom n p.1
  have step : ∀ (j : Fin (n + 1)) p, place (cosetPerm j p) = gen j * place p := by
    rintro j ⟨w, b⟩
    cases b <;> simp [place, cosetPerm, evenHom_offset, mul_assoc]
  have key : ∀ (l : List (Fin (n + 1))) p,
      place (cosetAction n (l.map gen).prod p) = (l.map gen).prod * place p := by
    intro l
    induction l with
    | nil => simp
    | cons j l ih =>
      intro p
      rw [List.map_cons, List.prod_cons, map_mul, Equiv.Perm.mul_apply, mul_assoc, ← ih p]
      simp [cosetAction, step]
  have h1 := key (word g) (1, false)
  rw [prod_word, show place (1, false) = 1 by simp [place], mul_one] at h1
  obtain ⟨⟨w, b⟩, hp⟩ : ∃ p, cosetAction n g (1, false) = p := ⟨_, rfl⟩
  rw [hp] at h1
  cases b with
  | false => exact ⟨w, h1⟩
  | true =>
    have hw : parity (evenHom n w) = 1 := by
      rw [← MonoidHom.comp_apply,
        show (parity : InvolutionProduct (Fin (n + 1)) →* _).comp (evenHom n) = 1 from
          FreeGroup.ext_hom _ _ fun i => by simp [← ofAdd_add, CharTwo.add_self_eq_zero],
        MonoidHom.one_apply]
    rw [MonoidHom.mem_ker, ← h1] at hg
    simp [place, hw] at hg

/-- The word whose image is the square of the product of five generators. -/
def squareWord : FreeGroup (Fin 4) :=
  FreeGroup.of 0 * FreeGroup.of 2 *
    (FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2 * FreeGroup.of 3)⁻¹ *
      FreeGroup.of 1 * FreeGroup.of 3

/-- The image of `squareWord` is the square of the product of all generators. -/
theorem evenHom_squareWord : evenHom 4 squareWord = allProd 5 * allProd 5 := by
  simp [squareWord, allProd, List.ofFn_succ, mul_assoc]

end InvolutionProduct

namespace SphereOrbifold

open InvolutionProduct

/-- **The kernel on the free group** is the normal closure of `squareWord`. -/
theorem ker_mk_comp_evenHom :
    (mk.comp (evenHom 4)).ker = Subgroup.normalClosure {squareWord} := by
  set N := Subgroup.normalClosure {squareWord}
  have hN : N.Normal := Subgroup.normalClosure_normal
  have hR : squareWord ∈ N := Subgroup.subset_normalClosure rfl
  let P := allProd 5
  refine le_antisymm ?_ (Subgroup.normalClosure_le_normal ?_)
  swap
  · rintro _ rfl
    rw [SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.comp_apply, evenHom_squareWord, map_mul]
    exact last_mul_last
  -- conjugation by the product of all generators preserves the image
  have hrange : ∀ v, ∃ v', evenHom 4 v' = P * evenHom 4 v * P⁻¹ := fun v => by
    have hv : evenHom 4 v ∈ (InvolutionProduct.parity (α := Fin 5)).ker :=
      range_evenHom.le ⟨v, rfl⟩
    exact range_evenHom.ge ((MonoidHom.normal_ker _).conj_mem _ hv P)
  have hP : N ≤ (N.map (evenHom 4)).comap
      ((MulAut.conj P).toMonoidHom.comp (evenHom 4)) := by
    refine (Subgroup.closure_le _).2 fun x hx => ?_
    obtain ⟨_, rfl, hc⟩ := Group.mem_conjugatesOfSet_iff.1 hx
    obtain ⟨w, rfl⟩ := isConj_iff.1 hc
    obtain ⟨w', hw'⟩ := hrange w
    refine ⟨w' * squareWord * w'⁻¹, hN.conj_mem _ hR w', ?_⟩
    simp [hw', evenHom_squareWord, P, mul_assoc]
  have hnormal : (N.map (evenHom 4)).Normal := ⟨fun m hm g => by
    obtain ⟨v, hv, rfl⟩ := hm
    have hsplit : ∃ e, g = evenHom 4 e ∨ g = evenHom 4 e * P := by
      rcases (show InvolutionProduct.parity g = 1 ∨
          InvolutionProduct.parity g = Multiplicative.ofAdd 1 by
            rcases (show ∀ t : ZMod 2, t = 0 ∨ t = 1 by decide)
              (Multiplicative.toAdd (InvolutionProduct.parity g)) with h | h
            exacts [.inl (toAdd_eq_zero.1 h), .inr (Multiplicative.toAdd.injective h)]) with
        hp | hp
      · obtain ⟨e, he⟩ := range_evenHom.ge hp
        exact ⟨e, .inl he.symm⟩
      · obtain ⟨e, he⟩ := range_evenHom.ge (show g * P⁻¹ ∈ _ by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hp, ← SphereOrbifold.parity_mk,
            show SphereOrbifold.mk P = last 5 from rfl, parity_last (by decide), mul_inv_cancel])
        exact ⟨e, .inr (by rw [he, inv_mul_cancel_right])⟩
    obtain ⟨e, rfl | rfl⟩ := hsplit
    · exact ⟨e * v * e⁻¹, hN.conj_mem _ hv e, by simp⟩
    · obtain ⟨v', hv', hv''⟩ := hP hv
      refine ⟨e * v' * e⁻¹, hN.conj_mem _ hv' e, ?_⟩
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hv''
      simp [hv'', mul_assoc]⟩
  intro v hv
  have hmem : evenHom 4 v ∈ N.map (evenHom 4) := by
    refine Subgroup.normalClosure_le_normal ?_ ((QuotientGroup.eq_one_iff _).1 hv)
    rintro _ rfl
    exact ⟨squareWord, hR, evenHom_squareWord⟩
  obtain ⟨v', hv', h⟩ := hmem
  exact evenHom_injective h ▸ hv'

/-- **The image of the free group in the orbifold group** consists of the even elements. -/
theorem range_mk_comp_evenHom :
    (mk.comp (evenHom 4)).range = (parity : SphereOrbifold 5 →* _).ker := by
  refine le_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨v, rfl⟩
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, parity_mk]
    exact range_evenHom.le ⟨v, rfl⟩
  · obtain ⟨u, rfl⟩ := mk_surjective y
    obtain ⟨v, rfl⟩ := range_evenHom.ge (show InvolutionProduct.parity u = 1 from hy)
    exact ⟨v, rfl⟩

end SphereOrbifold
