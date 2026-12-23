import Canon.Lemmas.FiniteTypeFoundations.Diagrams.ContractStages
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Sums over gluings in stages

A way of gluing a set `S` of legs, with the pairs constrained by a relation `r`, is an involution
that moves exactly the legs of `S`, each to a leg related to it. When `S` is the union of two parts
that `r` does not relate, gluing `S` is gluing the first part and then, among the legs left, the
second.

## Main definitions and results

* `FiniteTypeFoundations.Gluing`: the ways of gluing.
* `FiniteTypeFoundations.gluingStages`: the splitting of a gluing.
* `FiniteTypeFoundations.sum_contract_stages`: sums of contractions in two stages.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

variable {L : Type*}

/-- The involutions that move exactly the legs in `S`, each to a leg related to it by `r`. -/
abbrev Gluing (r : L → L → Prop) (S : L → Prop) : Type _ :=
  {m : L → L // (∀ l, m (m l) = l) ∧ ∀ l, (m l ≠ l ↔ S l) ∧ (S l → r l (m l))}

/-- Finitely many legs have finitely many gluings. -/
instance Gluing.instFintype [Fintype L] (r : L → L → Prop) (S : L → Prop) :
    Fintype (Gluing r S) := by
  classical
  exact inferInstanceAs (Fintype
    {m : L → L // (∀ l, m (m l) = l) ∧ ∀ l, (m l ≠ l ↔ S l) ∧ (S l → r l (m l))})

variable {r : L → L → Prop} {S : L → Prop}

/-- A gluing moves a leg of `S`. -/
theorem Gluing.ne (g : Gluing r S) {l : L} (h : S l) : g.1 l ≠ l :=
  (g.2.2 l).1.mpr h

/-- A gluing relates a leg of `S` to its image. -/
theorem Gluing.rel (g : Gluing r S) {l : L} (h : S l) : r l (g.1 l) :=
  (g.2.2 l).2 h

/-- A gluing fixes what is outside `S`. -/
theorem Gluing.eq_self (g : Gluing r S) {l : L} (h : ¬ S l) : g.1 l = l :=
  not_not.mp fun e => h ((g.2.2 l).1.mp e)

/-- The image of a leg of `S` is in `S`. -/
theorem Gluing.mem (g : Gluing r S) {l : L} (h : S l) : S (g.1 l) :=
  (g.2.2 _).1.mp (by rw [g.2.1]; exact (g.ne h).symm)

/-- Gluings carry along a bijection of the legs. -/
def Gluing.congr {M : Type*} (e : L ≃ M) {r' : M → M → Prop} {S' : M → Prop}
    (hS : ∀ l, S l ↔ S' (e l)) (hr : ∀ l l', S l → S l' → (r l l' ↔ r' (e l) (e l'))) :
    Gluing r S ≃ Gluing r' S' where
  toFun g := ⟨fun x => e (g.1 (e.symm x)), fun x => by simp [g.2.1], fun x => by
    obtain ⟨l, rfl⟩ := e.surjective x
    simp only [Equiv.symm_apply_apply, ne_eq, e.injective.eq_iff, ← hS]
    exact ⟨(g.2.2 l).1, fun h => (hr _ _ h (g.mem h)).mp (g.rel h)⟩⟩
  invFun g := ⟨fun l => e.symm (g.1 (e l)), fun l => by simp [g.2.1], fun l => by
    refine ⟨by rw [ne_eq, e.symm_apply_eq, hS]; exact (g.2.2 (e l)).1, fun h => ?_⟩
    have h' := g.mem ((hS l).mp h)
    exact (hr _ _ h (by rw [hS, e.apply_symm_apply]; exact h')).mpr
      (by rw [e.apply_symm_apply]; exact g.rel ((hS l).mp h))⟩
  left_inv g := Subtype.ext (funext fun l => by simp)
  right_inv g := Subtype.ext (funext fun x => by simp)

section stages

variable [DecidableEq L] {S₁ S₂ : L → Prop}

/-- The first part of a gluing of two parts, as a map of legs. -/
def firstGluingPart (S₁ : L → Prop) (m : L → L) (l : L) : L :=
  open Classical in if S₁ l then m l else l

variable (hS : ∀ l, S l ↔ S₁ l ∨ S₂ l)
  (hr : ∀ l l', r l l' → S l → S l' → (S₁ l ↔ S₁ l'))

omit [DecidableEq L] in
include hS hr in
/-- The first part of a gluing of two parts glues the first part. -/
theorem firstGluingPart_spec (g : Gluing r S) :
    (∀ l, firstGluingPart S₁ g.1 (firstGluingPart S₁ g.1 l) = l) ∧
      ∀ l, (firstGluingPart S₁ g.1 l ≠ l ↔ S₁ l) ∧ (S₁ l → r l (firstGluingPart S₁ g.1 l)) := by
  constructor
  · intro l
    by_cases h : S₁ l
    · have hl : S l := (hS l).mpr (Or.inl h)
      have h' : S₁ (g.1 l) := (hr _ _ (g.rel hl) hl (g.mem hl)).mp h
      simp [firstGluingPart, h, h', g.2.1]
    · simp [firstGluingPart, h]
  · intro l
    by_cases h : S₁ l
    · have hl : S l := (hS l).mpr (Or.inl h)
      simp [firstGluingPart, h, g.ne hl, g.rel hl]
    · simp [firstGluingPart, h]

include hS hr in
/-- **A gluing of two parts is a gluing of the first part and, on the legs left, of the
second.** -/
def gluingStages :
    Gluing r S ≃ Σ g₁ : Gluing r S₁,
      Gluing (fun x y : {l : L // g₁.1 l = l} => r x.1 y.1) (fun x => S₂ x.1) where
  toFun g :=
    ⟨⟨firstGluingPart S₁ g.1, firstGluingPart_spec hS hr g⟩,
      ⟨fun x => ⟨g.1 x.1, by
          have hx : ¬ S₁ x.1 := fun h => (((firstGluingPart_spec hS hr g).2 x.1).1.mpr h) x.2
          refine not_not.mp fun hne => ?_
          have h1 : S₁ (g.1 x.1) := ((firstGluingPart_spec hS hr g).2 _).1.mp hne
          by_cases hl : S x.1
          · exact hx ((hr _ _ (g.rel hl) hl (g.mem hl)).mpr h1)
          · rw [g.eq_self hl] at h1
            exact hx h1⟩,
        fun x => Subtype.ext (g.2.1 x.1), fun x => by
          have hx : ¬ S₁ x.1 := fun h => (((firstGluingPart_spec hS hr g).2 x.1).1.mpr h) x.2
          constructor
          · rw [ne_eq, Subtype.ext_iff]
            exact ⟨fun h => ((hS _).mp ((g.2.2 x.1).1.mp h)).resolve_left hx,
              fun h => g.ne ((hS _).mpr (Or.inr h))⟩
          · exact fun h => g.rel ((hS _).mpr (Or.inr h))⟩⟩
  invFun p :=
    ⟨joinInv p.1.1 p.2.1, joinInv_joinInv p.1.2.1 p.2.2.1, fun l => by
      by_cases h : S₁ l
      · rw [joinInv_of_ne _ _ (p.1.ne h)]
        exact ⟨iff_of_true (p.1.ne h) ((hS l).mpr (Or.inl h)), fun _ => p.1.rel h⟩
      · obtain ⟨x, rfl⟩ : ∃ x : {l : L // p.1.1 l = l}, x.1 = l := ⟨⟨l, p.1.eq_self h⟩, rfl⟩
        rw [joinInv_of_fixed]
        refine ⟨?_, fun hl => p.2.rel (((hS _).mp hl).resolve_left h)⟩
        rw [ne_eq, ← Subtype.ext_iff]
        exact (p.2.2.2 x).1.trans ⟨fun h2 => (hS _).mpr (Or.inr h2),
          fun h2 => ((hS _).mp h2).resolve_left h⟩⟩
  left_inv g := Subtype.ext (funext fun l => by
    have hp := ((firstGluingPart_spec hS hr g).2 l).1
    by_cases h : S₁ l
    · simp only
      rw [joinInv_of_ne _ _ (hp.mpr h)]
      simp [firstGluingPart, h]
    · simp only
      exact dif_pos (not_not.mp fun e => h (hp.mp e)))
  right_inv := by
    rintro ⟨g₁, g₂⟩
    have h1 : ∀ l, firstGluingPart S₁ (joinInv g₁.1 g₂.1) l = g₁.1 l := fun l => by
      by_cases h : S₁ l
      · simp [firstGluingPart, h, joinInv_of_ne _ _ (g₁.ne h)]
      · simp [firstGluingPart, h, g₁.eq_self h]
    have hext : ∀ (a b : Σ g₁ : Gluing r S₁,
        Gluing (fun x y : {l : L // g₁.1 l = l} => r x.1 y.1) (fun x => S₂ x.1)),
        a.1.1 = b.1.1 → (∀ l, joinInv a.1.1 a.2.1 l = joinInv b.1.1 b.2.1 l) → a = b := by
      rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ e1 e2
      obtain rfl : a₁ = b₁ := Subtype.ext e1
      refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun x => Subtype.ext ?_)))
      have := e2 x.1
      rwa [joinInv_of_fixed, joinInv_of_fixed] at this
    refine hext _ _ (funext h1) fun l => ?_
    by_cases h : g₁.1 l = l
    · exact dif_pos ((h1 l).trans h)
    · rw [joinInv_of_ne _ _ h]
      exact (dif_neg fun e => h ((h1 l).symm.trans e)).trans (h1 l)

variable [Fintype L] {R : Type*} [CommRing R] (δ : R)
  {M : Type*} [AddCommGroup M] [Module R M]

include hS hr in
/-- **Sums of contractions in two stages.** A sum over the gluings of the second part applied to
a sum over those of the first is a sum over the gluings of both. -/
theorem sum_contract_stages (x : Space R L)
    (F : ∀ g : Gluing r S, Space R {l : L // g.1 l = l} →ₗ[R] M) :
    ∑ g : Gluing r S, F g (Space.contract R δ g.1 g.2.1 x) =
      ∑ g₁ : Gluing r S₁,
        ∑ g₂ : Gluing (fun a b : {l : L // g₁.1 l = l} => r a.1 b.1) (fun a => S₂ a.1),
          F ((gluingStages hS hr).symm ⟨g₁, g₂⟩)
            (Space.relabelLegs R joinInvFixed.symm
              (Space.contract R δ g₂.1 g₂.2.1 (Space.contract R δ g₁.1 g₁.2.1 x))) := by
  rw [← Equiv.sum_comp (gluingStages hS hr).symm, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun g₁ _ => Finset.sum_congr rfl fun g₂ _ => congrArg _ ?_
  have key : Space.relabelLegs R joinInvFixed.symm
      (Space.contract R δ g₂.1 g₂.2.1 (Space.contract R δ g₁.1 g₁.2.1 x)) =
        Space.contract R δ (joinInv g₁.1 g₂.1) (joinInv_joinInv g₁.2.1 g₂.2.1) x := by
    rw [contract_contract δ g₁.2.1 g₂.2.1, Space.relabelLegs_relabelLegs, Equiv.self_trans_symm,
      LMO.relabelLegs_refl]
  exact key.symm

end stages

end FiniteTypeFoundations

end
