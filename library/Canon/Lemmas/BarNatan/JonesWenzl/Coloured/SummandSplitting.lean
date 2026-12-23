/-
Split extensions from sets of summands, and induction on complexes with finitely many summands.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.OneSummand
import Canon.Lemmas.BarNatan.JonesWenzl.SplittingTrans
import Canon.Lemmas.Homology.SummandPart

/-!
# Splitting off summands

## Main definitions and results

* `BarNatan.TwistedSum.twistedSumSplitting`: a twisted sum as a split extension.
* `BarNatan.TwistedSum.summandSplitting`: a set of summands that no entry of the differential
  leaves spans a subcomplex, with split quotient.
* `BarNatan.exists_topSplitting`: a summand in the top degree splits off.
* `BarNatan.finite_summand_induction`: induction on complexes with finitely many summands.
-/

open CategoryTheory Limits

noncomputable section

namespace BarNatan

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] {c : ComplexShape ℤ}

namespace TwistedSum

/-- A twisted sum is a split extension of its two parts. -/
def twistedSumSplitting {A B : HomologicalComplex (Mat_ C) c} (t : Twist A B) :
    Splitting A B (twistedSum t) :=
  have hi : ∀ i, (incl t).f i = intoSum (𝟙 (A.X i)) 0 := fun i => by
    ext x y
    rcases y with y | y <;> rfl
  have hp : ∀ i, (proj t).f i = fromSum 0 (𝟙 (B.X i)) := fun i => by
    ext x y
    rcases x with x | x <;> rfl
  { incl := incl t
    proj := proj t
    ret := fun i => fromSum (𝟙 (A.X i)) 0
    sec := fun i => intoSum 0 (𝟙 (B.X i))
    incl_ret := fun i => by
      rw [hi]
      exact (intoSum_comp_fromSum _ _ _ _).trans (by simp)
    sec_proj := fun i => by
      rw [hp]
      exact (intoSum_comp_fromSum _ _ _ _).trans (by simp)
    total := fun i => by
      rw [hi, hp]
      refine (congrArg₂ (· + ·) (fromSum_comp_intoSum _ _ _ _ comp_zero)
        (fromSum_comp_intoSum _ _ _ _ zero_comp)).trans ((triHom_add _ _ _ _ _ _).trans ?_)
      exact (triHom_congr (by simp) (by simp) (by simp)).trans triHom_id
    incl_proj := fun i => by
      rw [hi, hp]
      exact (intoSum_comp_fromSum _ _ _ _).trans (by simp) }

variable (K : HomologicalComplex (Mat_ C) c) (p : ∀ i, (K.X i).ι → Bool)

/-- The summands labelled `true` form a split subcomplex when no entry of the differential leads
from them to the others. -/
def summandSplitting (hp : ∀ i j a b, p i a = true → p j b = false → K.d i j a b = 0) :
    Splitting
      (K.summandPart p HomologicalComplex.subLevel (K.isFilteredLabel_of_bool p hp) true)
      (K.summandPart p HomologicalComplex.subLevel (K.isFilteredLabel_of_bool p hp) false) K where
  incl := K.inclPart p HomologicalComplex.subLevel (K.isFilteredLabel_of_bool p hp) true
    fun i j a b ha hb => hp i j a b ha (eq_false_of_ne_true hb)
  proj := K.projPart p HomologicalComplex.subLevel (K.isFilteredLabel_of_bool p hp) false
    fun i j a b ha hb => hp i j a b (eq_true_of_ne_false ha) hb
  ret i := K.partProj p true i
  sec i := K.partIncl p false i
  incl_ret i := (K.bool_part_split p i).1
  sec_proj i := (K.bool_part_split p i).2.1
  total i := (K.bool_part_split p i).2.2.2
  incl_proj i := (K.bool_part_split p i).2.2.1

end TwistedSum

open TwistedSum

/-- A summand from which no entry of the differential leaves, as a split subcomplex. -/
theorem exists_topSplitting (K : CochainComplex (Mat_ C) ℤ) (r : ℤ) (z : (K.X r).ι)
    (hz : ∀ j b, K.d r j z b = 0) :
    ∃ (A B : CochainComplex (Mat_ C) ℤ) (_ : Splitting A B K)
      (_ : A ≅ oneSummand (ComplexShape.up ℤ) r ((K.X r).X z))
      (φ : ∀ i, (B.X i).ι → (K.X i).ι),
      (∀ i, Function.Injective (φ i)) ∧ (∀ x, φ r x ≠ z) ∧
        (∀ i x, (B.X i).X x = (K.X i).X (φ i x)) ∧
        ∀ i a, (i = r → ¬ HEq a z) → ∃ x, φ i x = a := by
  classical
  let p : ∀ i, (K.X i).ι → Bool := fun i a => decide (i = r ∧ HEq a z)
  have hp : ∀ i j a b, p i a = true → p j b = false → K.d i j a b = 0 := by
    intro i j a b ha _
    obtain ⟨rfl, h⟩ := of_decide_eq_true ha
    obtain rfl := eq_of_heq h
    exact hz j b
  refine ⟨_, _, summandSplitting K p hp, HomologicalComplex.isoOfSummandEquiv
    (fun i =>
      { toFun := fun a => ⟨(of_decide_eq_true a.2).1⟩
        invFun := fun h => ⟨h.down ▸ z, decide_eq_true ⟨h.down, by
          obtain ⟨h⟩ := h
          subst h
          rfl⟩⟩
        left_inv := fun a => by
          obtain ⟨a, ha⟩ := a
          obtain ⟨rfl, h⟩ := of_decide_eq_true ha
          exact Subtype.ext (eq_of_heq h).symm
        right_inv := fun _ => Subsingleton.elim (α := PLift _) _ _ })
    (fun i a => eqToIso (by
      obtain ⟨a, ha⟩ := a
      obtain ⟨rfl, h⟩ := of_decide_eq_true ha
      obtain rfl := eq_of_heq h
      rfl)) (fun i j hij a b => ?_), fun i a => a.1, fun i => Subtype.val_injective,
    fun x hx => ?_, fun i x => rfl, fun i a ha => ⟨⟨a, decide_eq_false fun h => ha h.1 h.2⟩, rfl⟩⟩
  · obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    obtain ⟨rfl, -⟩ := of_decide_eq_true ha
    obtain ⟨rfl, -⟩ := of_decide_eq_true hb
    simp at hij
  · have h := of_decide_eq_false x.2
    exact h ⟨rfl, heq_of_eq hx⟩

/-- A complex with summands in finitely many degrees has finitely many summands. -/
theorem finite_summands {K : HomologicalComplex (Mat_ C) c}
    (h : {i | Nonempty (K.X i).ι}.Finite) : Finite (Σ i, (K.X i).ι) :=
  Set.finite_univ_iff.1 ((h.biUnion fun i _ => Set.finite_range (Sigma.mk i)).subset
    fun x _ => Set.mem_biUnion (show Nonempty _ from ⟨x.2⟩) ⟨x.2, rfl⟩)

/-- **Induction on complexes with finitely many summands**, each satisfying `G`: it is enough to
treat complexes without summands and extensions of a complex with the property by one summand. -/
theorem finite_summand_induction {P : CochainComplex (Mat_ C) ℤ → Prop} {G : ℤ → C → Prop}
    (hzero : ∀ K : CochainComplex (Mat_ C) ℤ, (∀ i, IsEmpty (K.X i).ι) → P K)
    (hstep : ∀ (r : ℤ) (X : C) (A B K : CochainComplex (Mat_ C) ℤ), G r X → P B →
      {i | Nonempty (B.X i).ι}.Finite → (∀ i x, G i ((B.X i).X x)) → Splitting A B K →
        (A ≅ oneSummand (ComplexShape.up ℤ) r X) → P K)
    (K : CochainComplex (Mat_ C) ℤ) (hf : {i | Nonempty (K.X i).ι}.Finite)
    (hG : ∀ i x, G i ((K.X i).X x)) : P K := by
  obtain ⟨N, hN⟩ : ∃ N, Nat.card (Σ i, (K.X i).ι) = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing K with
  | _ N ih =>
    by_cases hne : ∃ i, Nonempty (K.X i).ι
    · obtain ⟨r, ⟨z⟩, hr⟩ := Set.exists_max_image _ id hf hne
      obtain ⟨A, B, s, e, φ, hφ, hφz, hX, -⟩ := exists_topSplitting K r z fun j b => by
        by_contra hd
        have hrel : r + 1 = j := by
          by_contra hrel
          exact hd (by rw [K.shape r j hrel]; rfl)
        have := hr j ⟨b⟩
        simp only [id] at this
        omega
      have hfB : {i | Nonempty (B.X i).ι}.Finite := hf.subset fun i ⟨x⟩ => ⟨φ i x⟩
      have hGB : ∀ i x, G i ((B.X i).X x) := fun i x => by
        rw [hX]
        exact hG i _
      have := finite_summands hf
      refine hstep r _ A B K (hG r z) (ih _ ?_ B hfB hGB rfl) hfB hGB s e
      subst hN
      let ψ : (Σ i, (B.X i).ι) → Σ i, (K.X i).ι := fun x => ⟨x.1, φ x.1 x.2⟩
      have hψ : Function.Injective ψ := by
        rintro ⟨i, x⟩ ⟨i', x'⟩ h
        obtain ⟨rfl, h⟩ := Sigma.mk.inj h
        exact congrArg (Sigma.mk i) (hφ i (eq_of_heq h))
      refine lt_of_le_of_ne (Nat.card_le_card_of_injective ψ hψ) fun hc => ?_
      have hbij := (Nat.bijective_iff_injective_and_card ψ).2 ⟨hψ, hc⟩
      obtain ⟨⟨i, x⟩, hx⟩ := hbij.2 ⟨r, z⟩
      obtain ⟨rfl, hx⟩ := Sigma.mk.inj hx
      exact hφz x (eq_of_heq hx)
    · exact hzero K fun i => not_nonempty_iff.1 fun h => hne ⟨i, h⟩

end BarNatan

end
