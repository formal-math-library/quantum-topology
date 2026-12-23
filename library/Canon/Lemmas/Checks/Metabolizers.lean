/-
Metabolizers of nonsingular pairings are the subgroups that are their own orthogonals.
-/
import Canon.GroupTheory.Metabolizer
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Metabolizers of nonsingular pairings

A subgroup `L` of a finite abelian group with a nonsingular pairing into `ℚ/ℤ`, such as a linking
form, is a metabolizer exactly when `L` is its own orthogonal.

* `Checks.Metabolizers.isMetabolizer_iff`: the two forms agree.
-/

namespace Checks.Metabolizers

/-- The rational circle inside the characters of the complex numbers. -/
theorem exists_injective_character :
    ∃ e : AddChar (AddCircle (1 : ℚ)) ℂ, Function.Injective e := by
  let f : AddCircle (1 : ℚ) →+ AddCircle (1 : ℝ) := QuotientAddGroup.map _ _
    (Rat.castHom ℝ).toAddMonoidHom fun x hx => by
      obtain ⟨z, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
      exact AddSubgroup.mem_zmultiples_iff.2 ⟨z, by simp⟩
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun x hx => by
    induction x using QuotientAddGroup.induction_on with
    | H q =>
      change ((q : ℝ) : AddCircle (1 : ℝ)) = 0 at hx
      obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff _).1 hx
      rw [zsmul_one] at hz
      exact (AddCircle.coe_eq_zero_iff _).2 ⟨z, by rw [zsmul_one]; exact_mod_cast hz⟩
  exact ⟨⟨fun a => (AddCircle.toCircle (f a) : ℂ), by simp, fun a b => by
    simp [AddCircle.toCircle_add]⟩,
    fun a b h => hf (AddCircle.injective_toCircle one_ne_zero (Circle.coe_injective h))⟩

/-- A finite abelian group has no more homomorphisms to the rational circle than elements. -/
theorem card_hom_le (G : Type*) [AddCommGroup G] [Finite G] :
    Finite (G →+ AddCircle (1 : ℚ)) ∧ Nat.card (G →+ AddCircle (1 : ℚ)) ≤ Nat.card G := by
  cases nonempty_fintype G
  obtain ⟨e, he⟩ := exists_injective_character
  have h : Function.Injective fun f : G →+ AddCircle (1 : ℚ) => e.compAddMonoidHom f :=
    fun f g h => AddMonoidHom.ext fun a => he (DFunLike.congr_fun h a)
  refine ⟨Finite.of_injective _ h, (Nat.card_le_card_of_injective _ h).trans_eq ?_⟩
  rw [Nat.card_eq_fintype_card, AddChar.card_eq, Nat.card_eq_fintype_card]

variable {H : Type*} [AddCommGroup H] [Finite H]

/-- For a pairing of a finite abelian group into the rational circle with trivial left radical, the
metabolizers are the subgroups that are their own orthogonals. -/
theorem isMetabolizer_iff (l : H →+ H →+ AddCircle (1 : ℚ)) (hl : Function.Injective l)
    (L : AddSubgroup H) :
    AddMonoidHom.IsMetabolizer l L ↔ ∀ x, x ∈ L ↔ ∀ y ∈ L, l x y = 0 := by
  -- the orthogonal of `L` embeds into the dual of the quotient
  let P : AddSubgroup H :=
    { carrier := {x | ∀ y ∈ L, l x y = 0}
      zero_mem' := fun y _ => by simp
      add_mem' := fun {a b} ha hb y hy => by simp [ha y hy, hb y hy]
      neg_mem' := fun {a} ha y hy => by simp [ha y hy] }
  let g : P →+ H ⧸ L →+ AddCircle (1 : ℚ) :=
    AddMonoidHom.mk' (fun x => QuotientAddGroup.lift L (l x.1) x.2) fun a b => by
      refine AddMonoidHom.ext fun q => ?_
      induction q using QuotientAddGroup.induction_on with
      | H c => exact DFunLike.congr_fun (map_add l a.1 b.1) c
  have hg : Function.Injective g := (injective_iff_map_eq_zero g).2 fun x hx => by
    have h : l x.1 = 0 := AddMonoidHom.ext fun b => DFunLike.congr_fun hx (b : H ⧸ L)
    exact Subtype.ext (hl (h.trans (map_zero l).symm))
  have := (card_hom_le (H ⧸ L)).1
  have hP : Nat.card P ≤ Nat.card (H ⧸ L) :=
    (Nat.card_le_card_of_injective g hg).trans (card_hom_le (H ⧸ L)).2
  have hcard := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup L
  have hL0 : 0 < Nat.card L := Nat.card_pos
  constructor
  · rintro ⟨-, h0, h2⟩ x
    have hLP : L ≤ P := fun x hx => h0 x hx
    have h3 : Nat.card (H ⧸ L) = Nat.card L := by
      rw [← h2, pow_two] at hcard
      exact (Nat.eq_of_mul_eq_mul_right hL0 hcard).symm
    have h4 : L = P := AddSubgroup.eq_of_le_of_card_ge hLP (hP.trans_eq h3)
    exact ⟨fun hx => h0 x hx, fun hx => h4 ▸ (show x ∈ P from hx)⟩
  · intro h
    refine ⟨inferInstance, fun x hx => (h x).1 hx, ?_⟩
    let f : H ⧸ L →+ L →+ AddCircle (1 : ℚ) :=
      QuotientAddGroup.lift L (AddMonoidHom.mk' (fun a => (l a).comp L.subtype)
          fun a b => by rw [map_add, AddMonoidHom.add_comp])
        fun a ha => AddMonoidHom.ext fun y => (h a).1 ha y.1 y.2
    have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun q hq => by
      induction q using QuotientAddGroup.induction_on with
      | H a =>
        exact (QuotientAddGroup.eq_zero_iff a).2
          ((h a).2 fun y hy => DFunLike.congr_fun hq ⟨y, hy⟩)
    have := (card_hom_le L).1
    have h1 : Nat.card (H ⧸ L) ≤ Nat.card L :=
      (Nat.card_le_card_of_injective f hf).trans (card_hom_le L).2
    have h2 : P = L := AddSubgroup.ext fun x => (h x).symm
    rw [h2] at hP
    rw [pow_two, hcard, h1.antisymm hP]

end Checks.Metabolizers
