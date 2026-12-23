/-
The shift by the integers defined by an autoequivalence.
-/
import Mathlib.CategoryTheory.Shift.Induced
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# The shift defined by an autoequivalence

An autoequivalence `e : C ≌ C` of a category extends to a shift of `C` by the integers whose
shift by `1` is isomorphic to `e.functor`.

Powers of `e` compose only up to isomorphism, so we first replace `C` by the equivalent category
`ShiftSeq e` of sequences `X : ℤ → C` with isomorphisms `e (X n) ≅ X (n + 1)`, on which reindexing
is a shift whose coherence isomorphisms are identities up to the associativity of addition, and
then move this shift to `C` along evaluation at `0`.

## Main definitions and results

* `CategoryTheory.Equivalence.ShiftSeq`: the category of sequences along `e`.
* `CategoryTheory.Equivalence.shiftSeqEval`: evaluation at `0`, an equivalence `ShiftSeq e ⥤ C`.
* `CategoryTheory.Equivalence.hasShiftInt`: the shift of `C` by the integers.
* `CategoryTheory.Equivalence.hasShiftIntOneIso`: its shift by `1` is `e.functor`.
* `CategoryTheory.additive_shiftFunctor_of_one`: if the shift by `1` is additive, so are all
  shifts by integers.
-/

noncomputable section

namespace CategoryTheory

open Category

universe v u

variable {C : Type u} [Category.{v} C]

namespace Equivalence

variable (e : C ≌ C)

/-- A sequence along an autoequivalence `e`: objects indexed by the integers, each identified
with the image under `e` of the one before. -/
structure ShiftSeq where
  /-- the terms of the sequence -/
  obj : ℤ → C
  /-- the identification of each term with the image of the one before -/
  next : ∀ n m : ℤ, n + 1 = m → (e.functor.obj (obj n) ≅ obj m)

namespace ShiftSeq

variable {e}

/-- A morphism of sequences along `e`: a family of morphisms compatible with the
identifications. -/
@[ext]
structure Hom (X Y : ShiftSeq e) where
  /-- the components of the morphism -/
  app : ∀ n, X.obj n ⟶ Y.obj n
  /-- compatibility with the identifications -/
  comm : ∀ n m (h : n + 1 = m),
    e.functor.map (app n) ≫ (Y.next n m h).hom = (X.next n m h).hom ≫ app m

attribute [reassoc] Hom.comm

instance category : Category (ShiftSeq e) where
  Hom := Hom
  id X := { app := fun n => 𝟙 _, comm := by intros; simp }
  comp f g :=
    { app := fun n => f.app n ≫ g.app n
      comm := fun n m h => by
        rw [Functor.map_comp, assoc, g.comm n m h, f.comm_assoc n m h] }

/-- Morphisms of sequences are equal if their components are. -/
@[ext]
lemma hom_ext {X Y : ShiftSeq e} {f g : X ⟶ Y} (h : ∀ n, f.app n = g.app n) : f = g :=
  Hom.ext (funext h)

/-- The components of an identity morphism are identities. -/
@[simp] lemma id_app (X : ShiftSeq e) (n : ℤ) : Hom.app (𝟙 X) n = 𝟙 _ := rfl

/-- Composition of morphisms of sequences is componentwise. -/
@[simp, reassoc] lemma comp_app {X Y Z : ShiftSeq e} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℤ) :
    (f ≫ g).app n = f.app n ≫ g.app n := rfl

/-- The components of an equality morphism are equality morphisms. -/
@[simp] lemma eqToHom_app {X Y : ShiftSeq e} (h : X = Y) (n : ℤ) :
    Hom.app (eqToHom h) n = eqToHom (by rw [h]) := by
  subst h
  rfl

/-- An isomorphism of sequences from isomorphisms of their terms. -/
def isoMk {X Y : ShiftSeq e} (f : ∀ n, X.obj n ≅ Y.obj n)
    (hf : ∀ n m (h : n + 1 = m),
      e.functor.map (f n).hom ≫ (Y.next n m h).hom = (X.next n m h).hom ≫ (f m).hom) :
    X ≅ Y where
  hom := { app := fun n => (f n).hom, comm := hf }
  inv :=
    { app := fun n => (f n).inv
      comm := fun n m h => by
        rw [← cancel_mono (f m).hom, assoc, assoc, Iso.inv_hom_id, comp_id, ← hf n m h,
          ← Functor.map_comp_assoc, Iso.inv_hom_id, Functor.map_id, id_comp] }

/-- The components of an isomorphism of sequences. -/
@[simp] lemma isoMk_hom_app {X Y : ShiftSeq e} (f : ∀ n, X.obj n ≅ Y.obj n) (hf) (n : ℤ) :
    Hom.app (isoMk f hf).hom n = (f n).hom := rfl

/-- The components of the inverse of an isomorphism of sequences. -/
@[simp] lemma isoMk_inv_app {X Y : ShiftSeq e} (f : ∀ n, X.obj n ≅ Y.obj n) (hf) (n : ℤ) :
    Hom.app (isoMk f hf).inv n = (f n).inv := rfl

/-- The identifications of a sequence do not depend on how their indices are written. -/
@[reassoc]
lemma next_eqToHom (X : ShiftSeq e) {n n' m m' : ℤ} (hn : n = n') (hm : m = m')
    (h : n + 1 = m) (h' : n' + 1 = m') :
    e.functor.map (eqToHom (congrArg X.obj hn)) ≫ (X.next n' m' h').hom =
      (X.next n m h).hom ≫ eqToHom (congrArg X.obj hm) := by
  subst hn hm
  simp

/-- The components of a morphism of sequences do not depend on how their index is written. -/
@[reassoc]
lemma app_eqToHom {X Y : ShiftSeq e} (f : X ⟶ Y) {n n' : ℤ} (h : n = n') :
    f.app n ≫ eqToHom (congrArg Y.obj h) = eqToHom (congrArg X.obj h) ≫ f.app n' := by
  subst h
  simp

variable (e) in
/-- Reindexing of sequences by `k`. -/
@[simps]
def reindex (k : ℤ) : ShiftSeq e ⥤ ShiftSeq e where
  obj X :=
    { obj := fun n => X.obj (k + n)
      next := fun n m h => X.next (k + n) (k + m) (by omega) }
  map f :=
    { app := fun n => f.app (k + n)
      comm := fun n m h => f.comm _ _ _ }

variable (e) in
/-- Reindexing by `0` is the identity. -/
def reindexZero : reindex e 0 ≅ 𝟭 (ShiftSeq e) :=
  NatIso.ofComponents
    (fun X => isoMk (fun n => eqToIso (congrArg X.obj (zero_add n)))
      (fun n m _ => X.next_eqToHom (zero_add n) (zero_add m) _ _))
    (fun f => ShiftSeq.hom_ext fun n => app_eqToHom f (zero_add n))

variable (e) in
/-- Reindexing by `a + b` is reindexing by `a` and then by `b`. -/
def reindexAdd (a b : ℤ) : reindex e (a + b) ≅ reindex e a ⋙ reindex e b :=
  NatIso.ofComponents
    (fun X => isoMk (fun n => eqToIso (congrArg X.obj (add_assoc a b n)))
      (fun n m _ => X.next_eqToHom (add_assoc a b n) (add_assoc a b m) _ _))
    (fun f => ShiftSeq.hom_ext fun n => app_eqToHom f (add_assoc a b n))

/-- The components of the identification of reindexing by `a + b`. -/
lemma reindexAdd_hom_app_app (a b : ℤ) (X : ShiftSeq e) (n : ℤ) :
    Hom.app ((reindexAdd e a b).hom.app X) n = eqToHom (congrArg X.obj (add_assoc a b n)) := rfl

/-- The components of the identification of reindexing by `0`. -/
lemma reindexZero_inv_app_app (X : ShiftSeq e) (n : ℤ) :
    Hom.app ((reindexZero e).inv.app X) n = eqToHom (congrArg X.obj (zero_add n).symm) := rfl

instance hasShift : HasShift (ShiftSeq e) ℤ :=
  hasShiftMk _ _
    { F := reindex e
      zero := reindexZero e
      add := reindexAdd e
      assoc_hom_app := by
        intros
        apply ShiftSeq.hom_ext
        intro
        simp [reindexAdd_hom_app_app]
        erw [eqToHom_trans, eqToHom_trans, eqToHom_trans]
      zero_add_hom_app := by
        intros
        apply ShiftSeq.hom_ext
        intro
        simp [reindexAdd_hom_app_app, reindexZero_inv_app_app]
        erw [eqToHom_trans]
        rfl
      add_zero_hom_app := by
        intros
        apply ShiftSeq.hom_ext
        intro
        simp [reindexAdd_hom_app_app, reindexZero_inv_app_app]
        erw [eqToHom_trans]
        rfl }

/-- The shift of a sequence by `k` is reindexing by `k`. -/
lemma shiftFunctor_eq (k : ℤ) : shiftFunctor (ShiftSeq e) k = reindex e k := rfl

end ShiftSeq

open ShiftSeq

/-- The canonical sequence through an object: its images under the powers of `e`. -/
def shiftSeqTerm (X : C) : ℤ → C
  | .ofNat k => k.rec X fun _ Y => e.functor.obj Y
  | .negSucc k => k.rec (e.inverse.obj X) fun _ Y => e.inverse.obj Y

/-- The identification of a term of the canonical sequence with the image of the one before. -/
def shiftSeqTermNext (X : C) :
    ∀ n : ℤ, e.functor.obj (e.shiftSeqTerm X n) ≅ e.shiftSeqTerm X (n + 1)
  | .ofNat _ => Iso.refl _
  | .negSucc 0 => e.counitIso.app _
  | .negSucc (_ + 1) => e.counitIso.app _

/-- The canonical sequence through an object. -/
def shiftSeqOf (X : C) : ShiftSeq e where
  obj := e.shiftSeqTerm X
  next n _ h := e.shiftSeqTermNext X n ≪≫ eqToIso (congrArg _ h)

/-- Evaluation of sequences at `0`. -/
@[simps]
def shiftSeqEval : ShiftSeq e ⥤ C where
  obj X := X.obj 0
  map f := f.app 0

instance faithful_shiftSeqEval : e.shiftSeqEval.Faithful where
  map_injective {X Y f g} h := by
    apply ShiftSeq.hom_ext
    intro n
    induction n using Int.induction_on with
    | zero => exact h
    | succ k ih => rw [← cancel_epi (X.next k _ rfl).hom, ← f.comm, ← g.comm, ih]
    | pred k ih =>
      apply e.functor.map_injective
      rw [← cancel_mono (Y.next (-(k : ℤ) - 1) (-(k : ℤ)) (by omega)).hom, f.comm, g.comm, ih]

/-- The components of the morphism of sequences that extends a morphism between the terms of
index `0`. -/
def shiftSeqExtend {X Y : ShiftSeq e} (f : X.obj 0 ⟶ Y.obj 0) : ∀ n, X.obj n ⟶ Y.obj n
  | .ofNat k => Nat.rec (motive := fun k : ℕ => X.obj (Int.ofNat k) ⟶ Y.obj (Int.ofNat k)) f
      (fun k g => (X.next (Int.ofNat k) (Int.ofNat (k + 1)) rfl).inv ≫ e.functor.map g ≫
        (Y.next (Int.ofNat k) (Int.ofNat (k + 1)) rfl).hom) k
  | .negSucc k => Nat.rec (motive := fun k : ℕ => X.obj (Int.negSucc k) ⟶ Y.obj (Int.negSucc k))
      (e.functor.preimage ((X.next _ 0 rfl).hom ≫ f ≫ (Y.next _ 0 rfl).inv))
      (fun k g => e.functor.preimage ((X.next _ (Int.negSucc k) rfl).hom ≫ g ≫
        (Y.next _ (Int.negSucc k) rfl).inv)) k

/-- The extension of a morphism between the terms of index `0` commutes with the
identifications. -/
lemma shiftSeqExtend_comm {X Y : ShiftSeq e} (f : X.obj 0 ⟶ Y.obj 0) :
    ∀ n m (h : n + 1 = m), e.functor.map (e.shiftSeqExtend f n) ≫ (Y.next n m h).hom =
      (X.next n m h).hom ≫ e.shiftSeqExtend f m := by
  rintro (k | (_ | k)) m rfl
  · exact ((X.next (Int.ofNat k) _ rfl).hom_inv_id_assoc _).symm
  · show e.functor.map (e.functor.preimage _) ≫ _ = _ ≫ f
    rw [Functor.map_preimage, assoc, assoc]
    exact congrArg _ ((congrArg (f ≫ ·) (Y.next _ 0 rfl).inv_hom_id).trans (comp_id f))
  · show e.functor.map (e.functor.preimage _) ≫ _ = _ ≫ e.shiftSeqExtend f (Int.negSucc k)
    rw [Functor.map_preimage, assoc, assoc]
    exact congrArg _ ((congrArg (e.shiftSeqExtend f (Int.negSucc k) ≫ ·)
      (Y.next _ (Int.negSucc k) rfl).inv_hom_id).trans (comp_id _))

instance full_shiftSeqEval : e.shiftSeqEval.Full where
  map_surjective f := ⟨{ app := e.shiftSeqExtend f, comm := e.shiftSeqExtend_comm f }, rfl⟩

instance essSurj_shiftSeqEval : e.shiftSeqEval.EssSurj where
  mem_essImage X := ⟨e.shiftSeqOf X, ⟨Iso.refl _⟩⟩

instance isEquivalence_shiftSeqEval : e.shiftSeqEval.IsEquivalence where

/-- The shift by `k` of `C` defined by `e`, as a functor. -/
def shiftSeqTransport (k : ℤ) : C ⥤ C :=
  e.shiftSeqEval.inv ⋙ shiftFunctor (ShiftSeq e) k ⋙ e.shiftSeqEval

/-- The shift by `k` of `C` is carried by evaluation from that of the sequences. -/
def shiftSeqTransportIso (k : ℤ) :
    e.shiftSeqEval ⋙ e.shiftSeqTransport k ≅ shiftFunctor (ShiftSeq e) k ⋙ e.shiftSeqEval :=
  Functor.isoWhiskerRight e.shiftSeqEval.asEquivalence.unitIso.symm
    (shiftFunctor (ShiftSeq e) k ⋙ e.shiftSeqEval)

/-- The shift of `C` by the integers defined by an autoequivalence. -/
@[instance_reducible]
def hasShiftInt : HasShift C ℤ :=
  HasShift.induced e.shiftSeqEval ℤ e.shiftSeqTransport e.shiftSeqTransportIso

/-- The shift by `1` of sequences evaluates to `e`. -/
def shiftSeqEvalOneIso :
    shiftFunctor (ShiftSeq e) (1 : ℤ) ⋙ e.shiftSeqEval ≅ e.shiftSeqEval ⋙ e.functor :=
  NatIso.ofComponents (fun X => (X.next 0 (1 + 0) rfl).symm) (fun {X Y} f => by
    show Hom.app f (1 + 0) ≫ (Y.next 0 (1 + 0) rfl).inv =
      (X.next 0 (1 + 0) rfl).inv ≫ e.functor.map (f.app 0)
    rw [Iso.eq_inv_comp, ← assoc, Iso.comp_inv_eq]
    exact (f.comm 0 (1 + 0) rfl).symm)

/-- The shift by `1` defined by an autoequivalence is its functor. -/
def hasShiftIntOneIso :
    letI := e.hasShiftInt
    shiftFunctor C (1 : ℤ) ≅ e.functor :=
  show e.shiftSeqTransport 1 ≅ e.functor from
    Functor.isoWhiskerLeft e.shiftSeqEval.inv e.shiftSeqEvalOneIso ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight e.shiftSeqEval.asEquivalence.counitIso e.functor ≪≫
      e.functor.leftUnitor

end Equivalence

/-- If the shift by `1` of a preadditive category is additive, so are all its shifts by
integers. -/
lemma additive_shiftFunctor_of_one [Preadditive C] [HasShift C ℤ]
    [(shiftFunctor C (1 : ℤ)).Additive] (n : ℤ) : (shiftFunctor C n).Additive := by
  have h₁ : ∀ a : ℤ, (shiftFunctor C a).Additive → (shiftFunctor C (a + 1)).Additive :=
    fun a ha => Functor.additive_of_iso (shiftFunctorAdd C a 1).symm
  have : (shiftEquiv C (1 : ℤ)).functor.Additive := inferInstanceAs (shiftFunctor C 1).Additive
  have h₀ : (shiftFunctor C (-1 : ℤ)).Additive := (shiftEquiv C (1 : ℤ)).inverse_additive
  induction n using Int.induction_on with
  | zero => exact Functor.additive_of_iso (shiftFunctorZero C ℤ).symm
  | succ k ih => exact h₁ _ ih
  | pred k ih => exact Functor.additive_of_iso (shiftFunctorAdd' C (-(k : ℤ)) (-1) _ rfl).symm

/-- All the shifts defined by an additive autoequivalence are additive. -/
lemma Equivalence.additive_hasShiftInt [Preadditive C] (e : C ≌ C) [e.functor.Additive] (n : ℤ) :
    letI := e.hasShiftInt
    (shiftFunctor C n).Additive := by
  let := e.hasShiftInt
  have : (shiftFunctor C (1 : ℤ)).Additive := Functor.additive_of_iso e.hasShiftIntOneIso.symm
  exact additive_shiftFunctor_of_one n

end CategoryTheory
