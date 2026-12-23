/-
Tests for the 2-category of symmetric monoidal categories.
-/
import Canon.FieldTheoryResults.ConcreteTwoCategory.SymmetricMonoidal
import Canon.Lemmas.FurtherNotions.ChargedWord
import Canon.Models.CategoryTheory.SignedLine
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Cartesian.InfSemilattice
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.GroupTheory.Perm.Fin

/-!
# Tests for the 2-category of symmetric monoidal categories

Signed lines are an object, the sign of the odd lines a 2-morphism of the identity, the sign of all
lines none. Forgetting the sign of the symmetry gives another object, and the identity functor is
no morphism between the two. Among propositions there is a 2-morphism that is not invertible. In a
fibre product products and signs are taken componentwise.

Words of charges with phases show what a functor carries: its identity functor has two structures,
which no 2-morphism relates by the identity. In the fibre product of the second one with the framed
words the phase of the functor enters the triples, and the reference phase of the chosen pairs.
Along an isofibration the strict fibre product is equivalent to the pseudo one as a symmetric
monoidal category.
-/

noncomputable section

namespace FieldTheoryResults.ConcreteTwoCategory.SymmetricMonoidalTests

open CategoryTheory Limits MonoidalCategory SignedLine FurtherNotions
open scoped CategoryTheory.Limits.CategoricalPullback

/-- Signed lines with the Koszul symmetry. -/
abbrev fermionicStr : SymMonStr SignedLine :=
  ⟨inferInstance, inferInstance⟩

/-- The braiding of signed lines without sign. -/
@[instance_reducible]
def bosonicBraiding : BraidedCategory SignedLine where
  braiding a b := isoMk false (Bool.xor_comm a.odd b.odd)
  braiding_naturality_right _ _ _ f :=
    Subtype.ext ((Bool.xor_false f.1).trans (Bool.false_xor f.1).symm)
  braiding_naturality_left f _ := Subtype.ext ((Bool.xor_false f.1).trans (Bool.false_xor f.1).symm)
  hexagon_forward _ _ _ := Subtype.ext rfl
  hexagon_reverse _ _ _ := Subtype.ext rfl

/-- Signed lines with the symmetry without sign. -/
abbrev bosonicStr : SymMonStr SignedLine :=
  ⟨inferInstance, { bosonicBraiding with symmetry := fun _ _ => Subtype.ext rfl }⟩

/-- **A category without objects has no symmetric monoidal structure.** -/
theorem isEmpty_symMonStr_empty : IsEmpty (SymMonStr (Discrete PEmpty.{1})) :=
  ⟨fun S => ((S.monoidal.tensorUnit).as).elim⟩

/-- **In a structure, exchanging two objects twice is the identity.** -/
theorem symMonStr_symmetry {C : Type} [Category.{0} C] (S : SymMonStr C) (a b : C) :
    (letI := S.monoidal; letI := S.symmetric.toBraidedCategory;
      (β_ a b).hom ≫ (β_ b a).hom) = 𝟙 (S.monoidal.tensorObj a b) :=
  @SymmetricCategory.symmetry C _ S.monoidal S.symmetric a b

/-- **Multiplication of permutations carries no symmetric monoidal structure.** -/
theorem symMonStr_monoidal_ne (S : SymMonStr (Discrete (Equiv.Perm (Fin 3)))) :
    S.monoidal ≠ Discrete.monoidal (Equiv.Perm (Fin 3)) := by
  rcases S with ⟨M, hS⟩
  rintro rfl
  have h : (Equiv.swap (0 : Fin 3) 1) * Equiv.swap 1 2 = Equiv.swap 1 2 * Equiv.swap 0 1 :=
    Discrete.eq_of_hom (@BraidedCategory.braiding _ _ _ hS.toBraidedCategory
      (⟨Equiv.swap (0 : Fin 3) 1⟩ : Discrete (Equiv.Perm (Fin 3))) ⟨Equiv.swap 1 2⟩).hom
  revert h
  decide

/-- **Exchanging two copies of an object need not be the identity**: two odd lines exchange by
`-1`. -/
theorem exists_symMonStr_braiding_ne :
    ∃ (C : Type) (_ : Category.{0} C) (S : SymMonStr C) (a : C),
      (letI := S.monoidal; letI := S.symmetric.toBraidedCategory; (β_ a a).hom) ≠
        𝟙 (S.monoidal.tensorObj a a) :=
  ⟨SignedLine, inferInstance, fermionicStr, ⟨true⟩,
    fun h => Bool.false_ne_true (congrArg Subtype.val h).symm⟩

/-- Signed lines as an object. -/
abbrev fermions : smc.{0, 0}.Obj :=
  ⟨SignedLine, fermionicStr⟩

/-- Signed lines without sign in the symmetry, as an object. -/
abbrev bosons : smc.{0, 0}.Obj :=
  ⟨SignedLine, bosonicStr⟩

/-- **The identity functor is a morphism from signed lines to themselves.** -/
theorem exists_smc_identity : ∃ f : fermions ⟶ fermions, f.toFunctor = 𝟭 SignedLine :=
  ⟨𝟙 fermions, rfl⟩

/-- **It is none to signed lines without sign**: two odd lines exchange by `-1`. -/
theorem isEmpty_smc_mapStr_bosonic : IsEmpty (smc.MapStr fermionicStr bosonicStr (𝟭 SignedLine)) :=
  ⟨fun a => by
    have h := congrArg Subtype.val
      (@Functor.LaxBraided.braided _ _ _ fermionicStr.symmetric.toBraidedCategory _ _ _
        bosonicStr.symmetric.toBraidedCategory (𝟭 SignedLine)
        (@Functor.Braided.toLaxBraided _ _ _ fermionicStr.symmetric.toBraidedCategory _ _ _
          bosonicStr.symmetric.toBraidedCategory _ a) ⟨true⟩ ⟨true⟩)
    change xor (Subtype.val (@Functor.LaxMonoidal.μ _ _ _ _ _ _ (𝟭 SignedLine)
      a.toLaxMonoidal (⟨true⟩ : SignedLine) ⟨true⟩)) true =
      xor false (Subtype.val (@Functor.LaxMonoidal.μ _ _ _ _ _ _ (𝟭 SignedLine)
        a.toLaxMonoidal (⟨true⟩ : SignedLine) ⟨true⟩)) at h
    generalize Subtype.val (@Functor.LaxMonoidal.μ _ _ _ _ _ _ (𝟭 SignedLine)
      a.toLaxMonoidal (⟨true⟩ : SignedLine) ⟨true⟩) = u at h
    cases u <;> simp at h⟩

/-- **The functor to the odd line is no morphism**: it does not keep the unit. -/
theorem isEmpty_smc_mapStr_odd : IsEmpty (smc.MapStr fermionicStr fermionicStr
    ((Functor.const SignedLine).obj ⟨true⟩)) :=
  ⟨fun a => Bool.false_ne_true
    (show (⟨false⟩ : SignedLine) ⟶ ⟨true⟩ from @Functor.LaxMonoidal.ε SignedLine _ _ SignedLine _ _
      ((Functor.const SignedLine).obj (⟨true⟩ : SignedLine)) a.toLaxMonoidal).2⟩

/-- The natural automorphism with the sign `u` of the identity, by parity. -/
def signs (u : Bool → Bool) : 𝟭 SignedLine ≅ 𝟭 SignedLine :=
  NatIso.ofComponents (fun a => isoMk (u a.odd) rfl) fun {a b} f => Subtype.ext (by
    change xor f.1 (u b.odd) = xor (u a.odd) f.1
    rw [← congrArg u (f.2 : a.odd = b.odd)]
    exact Bool.xor_comm _ _)

/-- **The sign of the odd lines is a 2-morphism.** -/
theorem smc_isTwoCell_parity : smc.IsTwoCell (smc.idStr fermionicStr) (smc.idStr fermionicStr)
    (signs id).hom :=
  { unit := Subtype.ext rfl
    tensor := fun a b => Subtype.ext (by
      change xor false (xor a.odd b.odd) = xor (xor a.odd b.odd) false
      rw [Bool.false_xor, Bool.xor_false]) }

/-- **The sign of all lines is no 2-morphism**: it changes the unit. -/
theorem not_smc_isTwoCell_sign : ¬ smc.IsTwoCell (smc.idStr fermionicStr)
    (smc.idStr fermionicStr) (signs fun _ => true).hom := fun h => by
  have h' : xor false true = false := congrArg Subtype.val (NatTrans.IsMonoidal.unit (self := h))
  exact absurd h' Bool.false_ne_true.symm

section Propositions

open scoped SemilatticeInf

/-- Propositions with implication and conjunction. -/
abbrev propStr : SymMonStr Prop :=
  ⟨inferInstance, inferInstance⟩

/-- The constant functor at the true proposition. -/
abbrev constTrue : Prop ⥤ Prop :=
  (Functor.const Prop).obj True

/-- It is symmetric monoidal. -/
@[instance_reducible]
def constTrueBraided : constTrue.Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => λ_ (𝟙_ Prop)
      μIso_hom_natural_left := fun _ _ => Subsingleton.elim _ _
      μIso_hom_natural_right := fun _ _ => Subsingleton.elim _ _
      associativity := fun _ _ _ => Subsingleton.elim _ _
      left_unitality := fun _ => Subsingleton.elim _ _
      right_unitality := fun _ => Subsingleton.elim _ _ }
  braided _ _ := Subsingleton.elim _ _

/-- **A 2-morphism need not be invertible**: that every proposition implies the true one is a
2-morphism from the identity to this functor. -/
theorem exists_smc_isTwoCell_not_isIso : ∃ α : 𝟭 Prop ⟶ constTrue,
    smc.IsTwoCell (smc.idStr propStr) constTrueBraided α ∧ ¬ IsIso α :=
  let := constTrueBraided
  ⟨{ app := fun _ => homOfLE le_top },
    { unit := Subsingleton.elim _ _, tensor := fun _ _ => Subsingleton.elim _ _ },
    fun h => leOfHom (h.out.choose.app False) trivial⟩

end Propositions

/-- Abelian groups with the tensor product. -/
abbrev groupStr : SymMonStr (ModuleCat.{0} ℤ) :=
  ⟨inferInstance, inferInstance⟩

/-- **On abelian groups zero is no 2-morphism of the identity.** -/
theorem not_smc_isTwoCell_zero : ¬ smc.{1, 0}.IsTwoCell (smc.{1, 0}.idStr groupStr)
    (smc.{1, 0}.idStr groupStr) (0 : 𝟭 (ModuleCat.{0} ℤ) ⟶ 𝟭 (ModuleCat.{0} ℤ)) := fun h => by
  have h' := congrArg (fun m : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => m.hom (1 : ℤ))
    (NatTrans.IsMonoidal.unit (self := h))
  exact zero_ne_one (α := ℤ) h'

/-- The constant functor at the zero group. -/
abbrev zeroFunctor : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ :=
  (Functor.const _).obj (ModuleCat.of ℤ PUnit)

/-- It is lax symmetric monoidal. -/
@[instance_reducible]
def zeroLax : zeroFunctor.LaxBraided :=
  have hh (X : ModuleCat.{0} ℤ) (f g : X ⟶ ModuleCat.of ℤ PUnit.{1}) : f = g :=
    ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  { ε := 0
    μ := fun _ _ => 0
    μ_natural_left := fun _ _ => hh _ _ _
    μ_natural_right := fun _ _ => hh _ _ _
    associativity := fun _ _ _ => hh _ _ _
    left_unitality := fun _ => hh _ _ _
    right_unitality := fun _ => hh _ _ _
    braided := fun _ _ => hh _ _ _ }

/-- **A lax functor is no morphism**: the constant functor at the zero group is lax symmetric
monoidal, but no functor in `smc`, since it does not keep the unit. -/
theorem isEmpty_smc_mapStr_lax : Nonempty zeroFunctor.LaxBraided ∧
    IsEmpty (smc.MapStr groupStr groupStr zeroFunctor) := by
  refine ⟨⟨zeroLax⟩, ⟨fun a => ?_⟩⟩
  have e : ModuleCat.of ℤ ℤ ≅ ModuleCat.of ℤ PUnit.{1} :=
    @Functor.Monoidal.εIso _ _ _ _ _ _ zeroFunctor a.toMonoidal
  exact zero_ne_one (e.toLinearEquiv.injective
    (Subsingleton.elim (α := PUnit) (e.toLinearEquiv (0 : ℤ)) (e.toLinearEquiv (1 : ℤ))))

/-- **Nor is it an invertible one.** -/
theorem not_smc_isTwoIso_sign :
    ¬ IsTwoIso (𝟙 fermions) (𝟙 fermions) fun a => isoMk true (rfl : a.odd = a.odd) := by
  rintro ⟨α, hα, hc⟩
  have hu := congrArg Subtype.val (NatTrans.IsMonoidal.unit (self := hα))
  have hc' := congrArg (fun e => Subtype.val e.hom) (hc (⟨false⟩ : SignedLine))
  revert hu hc'
  change xor false (Subtype.val (α.hom.app ⟨false⟩)) = false →
    Subtype.val (α.hom.app ⟨false⟩) = true → False
  intro hu hc'
  simp [hc'] at hu

/-! ### Fibre products -/

/-- The pair of two copies of a line, related by the sign `u`. -/
def twisted (a : SignedLine) (u : Bool) : (𝟭 SignedLine) ⊡ (𝟭 SignedLine) :=
  ⟨a, a, isoMk u rfl⟩

/-- **In the pseudo fibre product the signs multiply, and the unit has none.** -/
theorem pullbackMonoidal_signs (a b : SignedLine) (u v : Bool) :
    ((pullbackMonoidal (𝟭 SignedLine) (𝟭 SignedLine)).tensorObj (twisted a u)
        (twisted b v)).iso.hom.1 = xor u v ∧
      (pullbackMonoidal (𝟭 SignedLine) (𝟭 SignedLine)).tensorUnit.iso.hom.1 = false := by
  rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> cases u <;> cases v <;> exact ⟨rfl, rfl⟩

/-- The identity of signed lines lifts isomorphisms. -/
instance : IsIsofibration (𝟭 SignedLine) where
  exists_lift _ y e := ⟨y, e, rfl, by simp⟩

/-- **In the strict fibre product parities add, and the unit is even.** -/
theorem strictMonoidal_parity (x y : StrictPullback (𝟭 SignedLine) (𝟭 SignedLine)) :
    ((strictMonoidal (𝟭 SignedLine) (𝟭 SignedLine)).tensorObj x y).fst.odd =
        xor x.fst.odd y.fst.odd ∧
      ((strictMonoidal (𝟭 SignedLine) (𝟭 SignedLine)).tensorObj x y).snd.odd =
        xor x.snd.odd y.snd.odd ∧
      (strictMonoidal (𝟭 SignedLine) (𝟭 SignedLine)).tensorUnit.fst.odd = false :=
  ⟨((Functor.Monoidal.μIso (StrictPullback.π₁ (𝟭 SignedLine) (𝟭 SignedLine)) x y).hom.2).symm,
    ((Functor.Monoidal.μIso (StrictPullback.π₂ (𝟭 SignedLine) (𝟭 SignedLine)) x y).hom.2).symm,
    ((Functor.Monoidal.εIso (StrictPullback.π₁ (𝟭 SignedLine) (𝟭 SignedLine))).hom.2).symm⟩

/-! ### Charged words -/

/-- Words of charges, written one after the other. -/
abbrev wordStr : SymMonStr ChargedWord :=
  ⟨inferInstance, inferInstance⟩

/-- **A functor can be a morphism in several ways**: the identity of charged words also with the
phase `a b` for words of total charges `a` and `b`. -/
theorem exists_ne_smc_mapStr : ∃ a b : smc.MapStr wordStr wordStr (𝟭 ChargedWord), a ≠ b := by
  refine ⟨smc.idStr wordStr, ChargedWord.twisted, fun h => ?_⟩
  have h1 := congrArg (fun a : smc.MapStr wordStr wordStr (𝟭 ChargedWord) => Subtype.val
    (@Functor.LaxMonoidal.μ _ _ _ _ _ _ (𝟭 ChargedWord) a.toLaxMonoidal ⟨[1]⟩ ⟨[1]⟩)) h
  exact zero_ne_one h1

/-- **The identity between these two is no 2-morphism**: it keeps the unit, but not the
products. -/
theorem not_smc_isTwoCell_twisted :
    ¬ smc.IsTwoCell (smc.idStr wordStr) ChargedWord.twisted (𝟙 (𝟭 ChargedWord)) := fun h => by
  have h1 := congrArg Subtype.val (NatTrans.IsMonoidal.tensor (self := h) ⟨[1]⟩ ⟨[1]⟩)
  revert h1
  change ((0 : ℤ) + 0 = 0 + 0 + 1 * 1) → False
  decide

/-- **A morphism need not be faithful**: the constant functor at the empty word is one. -/
theorem nonempty_smc_mapStr_const : Nonempty
      (smc.MapStr wordStr wordStr ((Functor.const ChargedWord).obj (𝟙_ ChargedWord))) ∧
    ¬ ((Functor.const ChargedWord).obj (𝟙_ ChargedWord)).Faithful :=
  ⟨⟨ChargedWord.constEmpty⟩, fun h => by
    have e : (⟨0, rfl⟩ : 𝟙_ ChargedWord ⟶ 𝟙_ ChargedWord) = ⟨1, rfl⟩ := h.map_injective rfl
    exact zero_ne_one (congrArg Subtype.val e)⟩

/-- The triples of a word, a framed word and a phase, for the identity functor with the phases
`a b`. -/
abbrev twistedTriples : MonoidalCategory ((𝟭 ChargedWord) ⊡ FramedWord.toWord) :=
  letI := ChargedWord.twisted
  pullbackMonoidal (𝟭 ChargedWord) FramedWord.toWord

/-- **In the pseudo fibre product words are written in their order.** -/
theorem pullbackMonoidal_words (x y : (𝟭 ChargedWord) ⊡ FramedWord.toWord) :
    (twistedTriples.tensorObj x y).fst.letters = x.fst.letters ++ y.fst.letters ∧
      (twistedTriples.tensorObj x y).snd.letters = x.snd.letters ++ y.snd.letters :=
  ⟨rfl, rfl⟩

/-- **The phases are added, up to the phase of the first functor.** -/
theorem pullbackMonoidal_phase (x y : (𝟭 ChargedWord) ⊡ FramedWord.toWord) :
    (twistedTriples.tensorObj x y).iso.hom.1 =
      x.iso.hom.1 + y.iso.hom.1 - x.fst.charge * y.fst.charge := by
  change -(x.fst.charge * y.fst.charge) + (x.iso.hom.1 + y.iso.hom.1 + 0) = _
  ring

/-- Isomorphisms lift to framed words: the phase goes into the reference phase. -/
instance : IsIsofibration FramedWord.toWord where
  exists_lift x y e := ⟨⟨y.letters, x.frame + e.hom.1⟩, FramedWord.isoMk e.hom.2, rfl,
    (Category.comp_id _).trans (Subtype.ext (add_sub_cancel_left x.frame e.hom.1))⟩

/-- The pairs of a word and a framed word over it, for the identity functor with the phases
`a b`. -/
abbrev twistedPairs : MonoidalCategory (StrictPullback (𝟭 ChargedWord) FramedWord.toWord) :=
  letI := ChargedWord.twisted
  strictMonoidal (𝟭 ChargedWord) FramedWord.toWord

/-- **In the strict fibre product words are written in their order too.** -/
theorem strictMonoidal_words (x y : StrictPullback (𝟭 ChargedWord) FramedWord.toWord) :
    (twistedPairs.tensorObj x y).fst.letters = x.fst.letters ++ y.fst.letters :=
  rfl

/-- **The second component of a product carries the phase of the first functor**: its reference
phase is the sum of the two reference phases and the product of the charges. -/
theorem strictMonoidal_frame (x y : StrictPullback (𝟭 ChargedWord) FramedWord.toWord) :
    (twistedPairs.tensorObj x y).snd.frame =
      x.snd.frame + y.snd.frame + x.fst.charge * y.fst.charge := by
  let := ChargedWord.twisted
  let := pullbackMonoidal (𝟭 ChargedWord) FramedWord.toWord
  let t := (StrictPullback.toPseudo (𝟭 ChargedWord) FramedWord.toWord).obj x ⊗
    (StrictPullback.toPseudo (𝟭 ChargedWord) FramedWord.toWord).obj y
  have h : 0 + (-(x.fst.charge * y.fst.charge) + ((eqToHom x.eq).1 + (eqToHom y.eq).1 + 0)) =
      (eqToHom (StrictPullback.strictify t).eq).1 +
        (x.snd.frame + y.snd.frame - (StrictPullback.strictify t).snd.frame) :=
    congrArg Subtype.val (StrictPullback.strictifyIso t).hom.w
  rw [ChargedWord.eqToHom_val, ChargedWord.eqToHom_val, ChargedWord.eqToHom_val] at h
  change (StrictPullback.strictify t).snd.frame = _
  omega

section Equivalence

universe u v

variable {A B C : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C] [MonoidalCategory A]
  [SymmetricCategory A] [MonoidalCategory B] [SymmetricCategory B] [MonoidalCategory C]
  [SymmetricCategory C]

/-- **Along an isofibration the strict fibre product is the pseudo one**: the pairs with one image
are equivalent to the triples as a symmetric monoidal category. -/
theorem exists_equivalence_pseudo (F : A ⥤ B) (G : C ⥤ B) [F.Braided] [G.Braided]
    [IsIsofibration G] :
    letI := pullbackMonoidal F G
    letI := pullbackBraided F G
    ∃ e : StrictPullback F G ≌ F ⊡ G, e.functor = StrictPullback.toPseudo F G ∧
      Nonempty e.functor.Braided :=
  have : (StrictPullback.toPseudo F G).IsEquivalence := { }
  ⟨(StrictPullback.toPseudo F G).asEquivalence, rfl, ⟨toPseudoBraided F G⟩⟩

end Equivalence

end FieldTheoryResults.ConcreteTwoCategory.SymmetricMonoidalTests

end
