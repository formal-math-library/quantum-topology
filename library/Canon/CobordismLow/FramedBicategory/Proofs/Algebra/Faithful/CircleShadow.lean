/-
States with handles from the shadow at a Frobenius object.
-/
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Faithful.ForestMasks
import Canon.Other.Proofs.Lemmas.Category.Frobenius.NormalForm.Separation

/-!
# States with handles from the shadow at a Frobenius object

A braided functor that takes all circles of a rotating Frobenius structure to one commutative
Frobenius object, rotations to identities and the operations to the operations of that object, has
states with handles: those of the object. They tell closed genera apart when the object does.

## Main definitions

* `CobordismLow.FramedFrobenius.CircleShadow`: such a functor.
* `CobordismLow.FramedFrobenius.CircleShadow.closingStates`: its states with handles.
-/

universe v u v' u'

open CategoryTheory MonoidalCategory Canon
open scoped MonObj ComonObj

noncomputable section

namespace CobordismLow.FramedFrobenius

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {E : Type u'} [Category.{v'} E] [MonoidalCategory E] [SymmetricCategory E]

/-- A functor taking every circle to one Frobenius object, rotations to identities and the
operations to those of the object. -/
structure CircleShadow (F : FramedFrobenius C) (G : C ⥤ E) [G.Braided] (A : E) [MonObj A]
    [ComonObj A] where
  /-- Every circle is taken to the object. -/
  iso : ∀ q : ℤ, G.obj (F.X q) ≅ A
  /-- A rotation is taken to the identity. -/
  map_rot : ∀ q : ℤ, G.map (F.rot q).hom = 𝟙 _
  /-- The product is taken to the product. -/
  map_mul : ∀ {p q s : ℤ} (h : p + q = s),
    Functor.LaxMonoidal.μ G (F.X p) (F.X q) ≫ G.map (F.mul h) ≫ (iso s).hom =
      ((iso p).hom ⊗ₘ (iso q).hom) ≫ μ[A]
  /-- The disc is taken to the unit. -/
  map_one : Functor.LaxMonoidal.ε G ≫ G.map F.one ≫ (iso 0).hom = η[A]
  /-- The disc on the other side is taken to the counit. -/
  map_counit : (iso 2).inv ≫ G.map F.counit = ε[A] ≫ Functor.LaxMonoidal.ε G
  /-- A pair is taken to the coproduct of the unit. -/
  map_pair : ∀ {p q : ℤ} (h : p + q = 2), Functor.LaxMonoidal.ε G ≫ G.map (F.pair h) =
    η[A] ≫ Δ[A] ≫ ((iso p).inv ⊗ₘ (iso q).inv) ≫ Functor.LaxMonoidal.μ G (F.X p) (F.X q)

namespace CircleShadow

variable {F : FramedFrobenius C} {G : C ⥤ E} [G.Braided] {A : E} [MonObj A] [ComonObj A]
  (S : F.CircleShadow G A)

include S in
/-- Any number of rotations is taken to the identity. -/
theorem map_spin (q n : ℤ) : G.map (F.spin q n) = 𝟙 _ := by
  have h : G.mapAut (F.X q) (F.rot q) = 1 := Iso.ext (S.map_rot q)
  have e := congrArg Iso.hom (map_zpow (G.mapAut (F.X q)) (F.rot q) n)
  rw [h, one_zpow] at e
  exact e

/-- The state with `k` handles on a circle. -/
def state (k : ℕ) (q : ℤ) : 𝟙_ E ⟶ G.obj (F.X q) :=
  genusState A k ≫ (S.iso q).inv

variable [IsFrobeniusObj A] [IsCommMonObj A]

omit [IsCommMonObj A] in
/-- A product of states adds the handles. -/
theorem state_mul (k l : ℕ) {p q s : ℤ} (h : p + q = s) :
    mergeStates G (S.state k p) (S.state l q) ≫ G.map (F.mul h) = S.state (k + l) s := by
  rw [← cancel_mono (S.iso s).hom]
  simp only [mergeStates, state, Category.assoc, Iso.inv_hom_id, Category.comp_id, S.map_mul,
    tensorHom_comp_tensorHom_assoc]
  exact genusState_mul k l

omit [IsCommMonObj A] [IsFrobeniusObj A] in
/-- A handle is the state with one handle. -/
theorem state_handle (a b : ℤ) :
    Functor.LaxMonoidal.ε G ≫ G.map (F.handle a b) = S.state 1 2 := by
  rw [← cancel_mono (S.iso 2).hom]
  simp only [handle, Functor.map_comp, Category.assoc, reassoc_of% (S.map_pair _)]
  rw [← Functor.LaxMonoidal.μ_natural_left_assoc, S.map_mul, S.map_spin, id_whiskerRight,
    Category.id_comp, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, Iso.inv_hom_id,
    id_tensorHom_id, Category.id_comp]
  simp [state, genusState, Canon.handle]

/-- The closed invariant with the given genera. -/
abbrev closedInvariant (l : List ℕ) : FrobeniusWord.Invariant 0 where
  closed := l
  rel := ⊥
  genus := Fin.elim0
  genus_congr i := i.elim0

omit [IsFrobeniusObj A] [IsCommMonObj A] in
/-- Scalars of a list of genera are the closed state. -/
theorem foldr_scalar (l : List ℕ) :
    l.foldr (fun g s => mergeStates G (S.state g 2 ≫ G.map F.counit) s ≫
        G.map (λ_ (𝟙_ C)).hom) (Functor.LaxMonoidal.ε G) =
      FrobeniusWord.state A (closedInvariant l) ≫ Functor.LaxMonoidal.ε G := by
  have hmerge : ∀ a b : 𝟙_ E ⟶ 𝟙_ E,
      mergeStates G (a ≫ Functor.LaxMonoidal.ε G) (b ≫ Functor.LaxMonoidal.ε G) ≫
          G.map (λ_ (𝟙_ C)).hom = (b ≫ a) ≫ Functor.LaxMonoidal.ε G := by
    intro a b
    rw [unit_comp_comm b a]
    simp only [mergeStates, Category.assoc, ← tensorHom_comp_tensorHom]
    have h := mergeStates_unit_left G (Functor.LaxMonoidal.ε G)
    simp only [mergeStates, Category.assoc] at h
    rw [tensorHom_def a, Category.assoc, whiskerRight_id]
    simp only [Category.assoc, id_whiskerLeft, ← unitors_equal, ← unitors_inv_equal,
      Iso.inv_hom_id_assoc]
    rw [h]
  induction l with
  | nil => exact (Category.id_comp _).symm
  | cons g l ih =>
    rw [List.foldr_cons, ih, state, Category.assoc, S.map_counit, ← Category.assoc (genusState A g)]
    erw [hmerge]
    refine congrArg (· ≫ Functor.LaxMonoidal.ε G) ?_
    rw [← FrobeniusWord.closedAct_zero]
    exact (FrobeniusWord.state_addClosed A g (closedInvariant l)).symm

/-- The states with handles of a shadow, when the object tells closed genera apart. -/
def closingStates (hsep : ∀ U U' : FrobeniusWord.Invariant 0,
      FrobeniusWord.state A U = FrobeniusWord.state A U' → U.closed = U'.closed) :
    F.ClosingStates G where
  state := S.state
  state_spin k q n := by rw [S.map_spin, Category.comp_id]
  state_one := by
    rw [← cancel_mono (S.iso 0).hom, Category.assoc, S.map_one]
    simp [state, genusState]
  state_mul := S.state_mul
  state_handle := S.state_handle
  perm_of_eq l l' h := by
    rw [S.foldr_scalar, S.foldr_scalar] at h
    exact Multiset.coe_eq_coe.1 (hsep _ _ ((cancel_mono (Functor.LaxMonoidal.ε G)).1 h))

end CircleShadow

end CobordismLow.FramedFrobenius
