import Canon.Lemmas.Bicategory.GradedWords.Pauli.Pivotal
import Canon.Lemmas.Bicategory.GradedWords.Pauli.Simple
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Dimensions in the 2-category of words with two Pauli involutions

The category of 1-endomorphisms of an object has the dimension `4 |G|`: its simple objects are the
lines with two signs, each of squared norm `1`.  The back 2-spherical trace of the identity of
`𝟙 X` is `χ (2 X)` twice, which is `-1` for a suitable character and an object of odd class.  The
2-category has four classes of simple objects, two in each component.

## Main results

* `GradedWords.Pauli.homDim_self`: the dimension of a category of 1-endomorphisms.
* `GradedWords.Pauli.backTrace_id_id`: the trace of the identity of an identity 1-morphism.
* `GradedWords.Pauli.natCard_simpleClasses`: the number of all classes of simple objects.
* `GradedWords.Pauli.exists_char`: a character that gives an object of dimension `-1`.
-/

universe u v

open CategoryTheory Bicategory Limits

namespace GradedWords.Pauli

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k]

/-- The matrix of a multiple of a 2-morphism. -/
theorem mat_smul {x y : Pauli G k} {V W : x ⟶ y} (r : k) (α : V ⟶ W) :
    mat (r • α) = r • mat α :=
  rfl

/-- The squared norm of a line with two signs is `1`. -/
theorem squaredNorm_signLine [CharZero k] [Finite G] {A X : Pauli G k}
    (h : sign k (X.as - A.as) = 1) (g : G) (s t : Bool) :
    squaredNorm k (signLine h g s t) = 1 := by
  set f := signLine h g s t
  have hl : squaredNorm k f = squaredNormWith k (adjunction (1 : AddChar (ZMod 8 × ZMod 2) k) f)
      (adjunction 1 (dual f)) (eqToIso (dual_dual f).symm) :=
    squaredNorm_eq_squaredNormWith k (fun p _ _ t η => whiskerLeft_smul p t η)
      (fun t η r => smul_whiskerRight t η r) _ _ _
      ((isStandardFamily_signLine h).exists_eq_smul_id (g, s, t))
  have hc : ((Ix f.X.letters).card : k) = 1 := by
    simp only [f]
    rw [Ix_line, Finset.card_singleton, Nat.cast_one]
  have h1 : (adjunction (1 : AddChar (ZMod 8 × ZMod 2) k) f).unit ≫
      (eqToIso (dual_dual f).symm).hom ▷ dual f ≫ (adjunction 1 (dual f)).counit =
      (1 : k) • 𝟙 (𝟙 A) := by
    apply InvolutionPair.hom_ext
    rw [eqToIso.hom]
    change ((1 : k) • cup f.X) ≫
      tensorHom (InvolutionPair.Hom.hom (eqToHom (dual_dual f).symm)) (𝟙 f.X.dual) ≫
        ((1 : k) • cap f.X.dual) = _
    rw [InvolutionPair.eqToHom_hom, one_smul, one_smul]
    exact (cup_comp_cap_dual f.X (Word.dual_dual f.X).symm).trans
      (congrArg (· • 𝟙 (Word.nil : Word G k)) hc)
  have h2 : (adjunction (1 : AddChar (ZMod 8 × ZMod 2) k) (dual f)).unit ≫
      dual f ◁ (eqToIso (dual_dual f).symm).inv ≫ (adjunction 1 f).counit =
      (1 : k) • 𝟙 (𝟙 X) := by
    apply InvolutionPair.hom_ext
    rw [eqToIso.inv]
    change ((1 : k) • cup f.X.dual) ≫
      tensorHom (𝟙 f.X.dual) (InvolutionPair.Hom.hom (eqToHom (dual_dual f).symm.symm)) ≫
        ((1 : k) • cap f.X) = _
    rw [InvolutionPair.eqToHom_hom, one_smul, one_smul]
    exact (cup_dual_comp_cap f.X (Word.dual_dual f.X)).trans
      (congrArg (· • 𝟙 (Word.nil : Word G k)) hc)
  rw [hl, squaredNormWith, h1, h2, endScalar_smul_id k (id_id_ne_zero A),
    endScalar_smul_id k (id_id_ne_zero X), one_mul]

/-- The category of 1-endomorphisms of an object has dimension `4 |G|`. -/
theorem homDim_self [CharZero k] [Fintype G] (X : Pauli G k) :
    homDim k X X = 4 * (Fintype.card G : k) := by
  have hS := isStandardFamily_signLine (G := G) (sign_sub_self (k := k) X.as)
  rw [homDim_eq_sum k (fun p _ _ t η => whiskerLeft_smul p t η)
    (fun t η r => smul_whiskerRight t η r) (ι := G × Bool × Bool)
    (fun p => signLine (sign_sub_self (k := k) X.as) p.1 p.2.1 p.2.2) hS.simple
    (fun i j ⟨e⟩ => hS.eq_of_iso e)
    (fun V hV => hS.exists_iso_of_simple V) hS.exists_eq_smul_id]
  simp only [squaredNorm_signLine, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_bool, nsmul_eq_mul, mul_one]
  push_cast
  ring

variable (b : Bichar G k) (χ : AddChar (ZMod 8 × ZMod 2) k)

/-- The back 2-spherical trace of the identity of the identity of an object. -/
theorem backTrace_id_id (X : Pauli G k) :
    (pivotal b χ).backTrace (𝟙 (𝟙 X)) =
      (χ (X.as + X.as) * χ (X.as + X.as)) • 𝟙 (𝟙 (semistrict b).tensorUnit) := by
  apply hom₂_ext_row
  intro p hp
  obtain rfl : p = [] := mem_Ix_nil.1 hp
  rw [mat_backTrace, mat_smul, Pi.smul_apply, letters_id, sum_Ix_nil, mat_id, mat_id,
    letters_id, letters_id]
  have hid : ∀ q, (idMat (Ix []) : List (G × ℕ) → List (G × ℕ) → k) [] q =
      (Pi.single [] 1 : List (G × ℕ) → k) q :=
    fun q => by simp [idMat, Pi.single_apply, eq_comm, mem_Ix_nil]
  rw [hid, Pi.single_eq_same, mul_one, funext hid]

/-- In the 2-category over a finite group there are four classes of simple objects. -/
theorem natCard_simpleClasses [CharZero k] [Finite G] :
    Nat.card (Quot fun X Y : {X : Pauli G k // IsSimple X} =>
      Nonempty (Bicategory.Equivalence X.1 Y.1)) = 4 := by
  let q : ZMod 8 × ZMod 2 → ZMod 2 × ZMod 2 := fun x => ((x.1.val : ZMod 2), x.2)
  have hq : ∀ x y : ZMod 8 × ZMod 2, signInt (y - x) = 1 ↔ q x = q y := by
    decide +revert
  have hs : ∀ p : ZMod 2 × ZMod 2, q ((p.1.val : ZMod 8), p.2) = p := by
    decide +revert
  let cls : Quot (fun X Y : {X : Pauli G k // IsSimple X} =>
      Nonempty (Bicategory.Equivalence X.1 Y.1)) → ZMod 2 × ZMod 2 :=
    Quot.lift (fun X => q X.1.as) (by
      rintro X Y ⟨e⟩
      refine (hq _ _).1 ?_
      rcases signInt_cases (Y.1.as - X.1.as) with h | h | h
      · exact h
      · exact ((isEmpty_equivalence (by simp [sign, h])).false e).elim
      · have h0 : IsZero e.hom := isZero_of_sign_eq_zero e.hom (by simp [sign, h])
        refine absurd ?_ (id_id_ne_zero X.1)
        have hz : 𝟙 e.hom = 0 := (IsZero.iff_id_eq_zero _).1 h0
        have h1 : 𝟙 (e.hom ≫ e.inv) = 0 := by
          rw [← id_whiskerRight, hz, ← zero_smul k (𝟙 e.hom), smul_whiskerRight, zero_smul]
        rw [← cancel_epi e.unit.inv, ← cancel_mono e.unit.hom]
        simpa using h1)
  rw [Nat.card_eq_of_bijective cls ⟨?_, fun p => ⟨Quot.mk _ ⟨⟨(p.1.val : ZMod 8), p.2⟩,
    isSimple _⟩, hs p⟩⟩, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card]
  intro a a'
  induction a using Quot.ind with | mk X => ?_
  induction a' using Quot.ind with | mk Y => ?_
  exact fun he => Quot.sound (nonempty_equivalence (by
    simp [sign, (hq X.1.as Y.1.as).2 he]))

omit [DecidableEq G] [AddCommGroup G] in
/-- Over an algebraically closed field there is a character under which the class `1` has a
value whose fourth power is `-1`. -/
theorem exists_char [IsAlgClosed k] :
    ∃ χ : AddChar (ZMod 8 × ZMod 2) k, χ (1, 0) ^ 4 = -1 := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (n := 4) (by norm_num)
  have h8 : ζ ^ 8 = 1 := by rw [show 8 = 4 * 2 by rfl, pow_mul, hζ, neg_one_sq]
  refine ⟨(AddChar.zmodChar 8 h8).compAddMonoidHom (AddMonoidHom.fst _ _), ?_⟩
  change (AddChar.zmodChar 8 h8) 1 ^ 4 = -1
  rw [AddChar.zmodChar_apply, show (1 : ZMod 8).val = 1 from rfl, pow_one, hζ]

end GradedWords.Pauli
