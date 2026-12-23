import Canon.CategoryTheory.StrictNCategory.Gaunt
import Mathlib.Data.Fin.VecNotation
import Mathlib.SetTheory.Cardinal.Finite

universe u

namespace CategoryTheory.GauntSanity

/-- In a strict 0-category only identical cells compose, trivially. -/
theorem comp_of_zero {C : Type u} (S : StrictNCategory 0 C) (j : ℕ) (a b : C)
    (h : S.tgt j a = S.src j b) : b = a ∧ S.comp j a b = a := by
  rw [S.tgt_of_le j a (Nat.zero_le _), S.src_of_le j b (Nat.zero_le _)] at h
  subst h
  have := S.id_comp j a
  rw [S.src_of_le j a (Nat.zero_le _)] at this
  exact ⟨rfl, this⟩

/-- Strict `n`-functors are determined by their maps of cells. -/
theorem strictNFunctor_ext {n : ℕ} {C D : Type u} {S : StrictNCategory n C}
    {T : StrictNCategory n D} {F G : StrictNFunctor S T} (h : F.toFun = G.toFun) : F = G := by
  cases F; cases G; cases h; rfl

/-- Closes the fields of a strict 1-category given by `∗_0` tables, after splitting the
dimension arguments into `0` and `j + 1`: level `0` by `decide +kernel`, levels `≥ 1` trivially. -/
local macro "table_tac" : tactic => `(tactic|
  first
  | (intros; exfalso; omega)
  | (intros; exact ⟨rfl, rfl, rfl, rfl⟩)
  | (intros; exact ⟨rfl, rfl⟩)
  | (intros; rfl)
  | (intros; exact ⟨rfl, ‹_›⟩)
  | decide +kernel)

/-- The one-object groupoid `ℤ/2` as a strict 1-category on `Fin 2`: `0` the object, `1` the
generator, `∗_0` addition mod 2. -/
def zmodTwoStr : StrictNCategory 1 (Fin 2) where
  src j a := match j with | 0 => (![0, 0] : Fin 2 → Fin 2) a | _ + 1 => a
  tgt j a := match j with | 0 => (![0, 0] : Fin 2 → Fin 2) a | _ + 1 => a
  comp j a b := match j with
    | 0 => (![![0, 1], ![1, 0]] : Fin 2 → Fin 2 → Fin 2) a b
    | _ + 1 => a
  src_of_le := by rintro (_ | j) <;> table_tac
  tgt_of_le := by rintro (_ | j) <;> table_tac
  bdry_low := by rintro (_ | i) (_ | j) <;> table_tac
  bdry_high := by rintro (_ | i) (_ | j) <;> table_tac
  bdry_comp := by rintro (_ | j) <;> table_tac
  bdry_comp_high := by rintro (_ | i) (_ | j) <;> table_tac
  id_comp := by rintro (_ | j) <;> table_tac
  comp_id := by rintro (_ | j) <;> table_tac
  assoc := by rintro (_ | j) <;> table_tac
  interchange := by rintro (_ | i) (_ | j) <;> table_tac

/-- The walking isomorphism as a strict 1-category on `Fin 4`: objects `0, 1`, `2 : 0 ⟶ 1` and
its inverse `3 : 1 ⟶ 0` (diagrammatic `∗_0`; non-composable pairs give the first argument). -/
def walkingIsoStr : StrictNCategory 1 (Fin 4) where
  src j a := match j with | 0 => (![0, 1, 0, 1] : Fin 4 → Fin 4) a | _ + 1 => a
  tgt j a := match j with | 0 => (![0, 1, 1, 0] : Fin 4 → Fin 4) a | _ + 1 => a
  comp j a b := match j with
    | 0 => (![![0, 0, 2, 0], ![1, 1, 1, 3], ![2, 2, 2, 0], ![3, 3, 1, 3]] :
        Fin 4 → Fin 4 → Fin 4) a b
    | _ + 1 => a
  src_of_le := by rintro (_ | j) <;> table_tac
  tgt_of_le := by rintro (_ | j) <;> table_tac
  bdry_low := by rintro (_ | i) (_ | j) <;> table_tac
  bdry_high := by rintro (_ | i) (_ | j) <;> table_tac
  bdry_comp := by rintro (_ | j) <;> table_tac
  bdry_comp_high := by rintro (_ | i) (_ | j) <;> table_tac
  id_comp := by rintro (_ | j) <;> table_tac
  comp_id := by rintro (_ | j) <;> table_tac
  assoc := by rintro (_ | j) <;> table_tac
  interchange := by rintro (_ | i) (_ | j) <;> table_tac

/-- The walking retraction as a strict 1-category on `Fin 5`: objects `0, 1`, `s = 2 : 0 ⟶ 1`,
`r = 3 : 1 ⟶ 0` with `s ∗_0 r = 0` (`r ∘ s = id`), and the idempotent `e = r ∗_0 s = 4 : 1 ⟶ 1`. -/
def retractStr : StrictNCategory 1 (Fin 5) where
  src j a := match j with | 0 => (![0, 1, 0, 1, 1] : Fin 5 → Fin 5) a | _ + 1 => a
  tgt j a := match j with | 0 => (![0, 1, 1, 0, 1] : Fin 5 → Fin 5) a | _ + 1 => a
  comp j a b := match j with
    | 0 => (![![0, 0, 2, 0, 0], ![1, 1, 1, 3, 4], ![2, 2, 2, 0, 2], ![3, 3, 4, 3, 3],
        ![4, 4, 4, 3, 4]] : Fin 5 → Fin 5 → Fin 5) a b
    | _ + 1 => a
  src_of_le := by rintro (_ | j) <;> table_tac
  tgt_of_le := by rintro (_ | j) <;> table_tac
  bdry_low := by rintro (_ | i) (_ | j) <;> table_tac
  bdry_high := by rintro (_ | i) (_ | j) <;> table_tac
  bdry_comp := by rintro (_ | j) <;> table_tac
  bdry_comp_high := by rintro (_ | i) (_ | j) <;> table_tac
  id_comp := by rintro (_ | j) <;> table_tac
  comp_id := by rintro (_ | j) <;> table_tac
  assoc := by rintro (_ | j) <;> table_tac
  interchange := by rintro (_ | i) (_ | j) <;> table_tac

/-- The discrete strict `n`-category on a set `X`: every cell is an identity. -/
def discreteStr (n : ℕ) (X : Type u) : StrictNCategory n X where
  src _ a := a
  tgt _ a := a
  comp _ a _ := a
  src_of_le _ _ _ := rfl
  tgt_of_le _ _ _ := rfl
  bdry_low _ _ _ _ := ⟨rfl, rfl, rfl, rfl⟩
  bdry_high _ _ _ _ := ⟨rfl, rfl, rfl, rfl⟩
  bdry_comp _ _ _ h := ⟨rfl, h⟩
  bdry_comp_high _ _ _ _ _ _ := ⟨rfl, rfl⟩
  id_comp _ _ := rfl
  comp_id _ _ := rfl
  assoc _ _ _ _ _ _ := rfl
  interchange _ _ _ _ _ _ _ _ _ _ := rfl

/-- The strict 2-category with one object, no 1-morphism but its identity, and the group `ℤ/2`
of 2-morphisms of that identity, on `Fin 2`: `0` is the object with its identities, `1` the
2-morphism that is not an identity, and `∗_0`, `∗_1` are both addition mod 2. -/
def bTwoStr : StrictNCategory 2 (Fin 2) where
  src j a := match j with | 0 | 1 => 0 | _ + 2 => a
  tgt j a := match j with | 0 | 1 => 0 | _ + 2 => a
  comp j a b := match j with | 0 | 1 => a + b | _ + 2 => a
  src_of_le := by rintro (_ | _ | j) <;> table_tac
  tgt_of_le := by rintro (_ | _ | j) <;> table_tac
  bdry_low := by rintro (_ | _ | i) (_ | _ | j) <;> table_tac
  bdry_high := by rintro (_ | _ | i) (_ | _ | j) <;> table_tac
  bdry_comp := by rintro (_ | _ | j) <;> table_tac
  bdry_comp_high := by rintro (_ | _ | i) (_ | _ | j) <;> table_tac
  id_comp := by rintro (_ | _ | j) <;> table_tac
  comp_id := by rintro (_ | _ | j) <;> table_tac
  assoc := by rintro (_ | _ | j) <;> table_tac
  interchange := by rintro (_ | _ | i) (_ | _ | j) <;> table_tac

@[simp] theorem bTwoStr_src_zero (a : Fin 2) : bTwoStr.src 0 a = 0 := rfl

@[simp] theorem bTwoStr_src_one (a : Fin 2) : bTwoStr.src 1 a = 0 := rfl

@[simp] theorem bTwoStr_tgt_zero (a : Fin 2) : bTwoStr.tgt 0 a = 0 := rfl

@[simp] theorem bTwoStr_tgt_one (a : Fin 2) : bTwoStr.tgt 1 a = 0 := rfl

@[simp] theorem bTwoStr_comp_zero (a b : Fin 2) : bTwoStr.comp 0 a b = a + b := rfl

@[simp] theorem bTwoStr_comp_one (a b : Fin 2) : bTwoStr.comp 1 a b = a + b := rfl

/-- The groupoid `ℤ/2` has a nontrivial automorphism, so it is
not gaunt. This catches a gauntness condition that holds vacuously, for example because one of
the hypotheses of the definition has been replaced by another.
Catalogue: qt-def-gaunt-category. -/
theorem zmodTwoStr_not_isGaunt : ¬ zmodTwoStr.IsGaunt := fun h =>
  absurd (h 0 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)

/-- Non-instance: the walking isomorphism has no nontrivial automorphism but a non-identity
isomorphism, so it is not gaunt. This catches a condition that only excludes nontrivial
automorphisms. It also catches the variant where the left-inverse equation `b ∗ a = t a` is
written `b ∗ a = t b`.
Catalogue: qt-def-gaunt-category. -/
theorem walkingIsoStr_not_isGaunt : ¬ walkingIsoStr.IsGaunt := fun h =>
  absurd (h 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)

/-- Characterisation (qt-def-gaunt-category: gaunt means every `∗_j`-invertible cell is a
`j`-cell): the walking retraction is gaunt although `s` has a one-sided inverse `r`. Catches a
one-sided invertibility hypothesis (the left-inverse equation dropped).
Catalogue: qt-def-gaunt-category. -/
theorem retractStr_isGaunt : retractStr.IsGaunt := by
  rintro (_ | j)
  · decide +kernel
  · intros; rfl

/-- Test (qt-def-gaunt-category): a discrete category (a set) is gaunt. Catches a gauntness
condition no strict `n`-category with an object satisfies.
Catalogue: qt-def-gaunt-category. -/
theorem discreteStr_isGaunt (n : ℕ) (X : Type u) : (discreteStr n X).IsGaunt :=
  fun _ _ _ _ _ _ _ _ => rfl

/-- Agreement with `ObjectProperty.FullSubcategory`: the objects of `GauntNCat n` are exactly the
strict `n`-categories that are gaunt. Catches a full subcategory on a weaker property (gauntness asked of the 1-morphisms alone).
Catalogue: qt-def-gaunt-category. -/
theorem gauntNCat_iff {n : ℕ} (C : StrictNCat.{u} n) :
    (∃ X : GauntNCat.{u} n, ObjectProperty.FullSubcategory.obj X = C) ↔ C.str.IsGaunt := by
  refine ⟨?_, fun h => ⟨⟨C, h⟩, rfl⟩⟩
  rintro ⟨X, rfl⟩
  exact X.property

/-- Non-instance: the groupoid `ℤ/2` is not an object of `GauntNCat 1`. Catches a full
subcategory on a property the groupoid `ℤ/2` satisfies.
Catalogue: qt-def-gaunt-category. -/
theorem not_exists_gauntNCat_zmodTwo :
    ¬ ∃ X : GauntNCat.{0} 1, X.obj = (⟨Fin 2, zmodTwoStr⟩ : StrictNCat.{0} 1) := by
  rintro ⟨X, hX⟩
  have h := X.property
  rw [hX] at h
  exact zmodTwoStr_not_isGaunt h

/-- Non-instance (qt-def-gaunt-category: the condition is asked of the invertible `k`-morphisms
for every `k ≥ 1`): the strict 2-category with one object, one 1-morphism and the 2-morphisms
`ℤ/2` is not gaunt, although its only 1-morphism is an identity: its 2-morphism `1` is its own
`∗_1`-inverse and is not a 1-cell.
Catalogue: qt-def-gaunt-category. -/
theorem bTwoStr_not_isGaunt : ¬ bTwoStr.IsGaunt := fun h =>
  absurd (h 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)

/-- In the strict 2-category `bTwoStr` every 1-cell is a 0-cell: it has no 1-morphism but the
identity, so its failure to be gaunt lies in dimension 2 alone. -/
theorem bTwoStr_src_zero_of_src_one (a : Fin 2) (h : bTwoStr.src 1 a = a) :
    bTwoStr.src 0 a = a :=
  h

/-- Non-instance: the strict 2-category with one object, one 1-morphism and the 2-morphisms
`ℤ/2` is not an object of `GauntNCat 2`. Catches a full subcategory on the strict `n`-categories
whose invertible 1-morphisms are identities, with nothing asked in higher dimensions.
Catalogue: qt-def-gaunt-category. -/
theorem not_exists_gauntNCat_bTwo :
    ¬ ∃ X : GauntNCat.{0} 2, X.obj = (⟨Fin 2, bTwoStr⟩ : StrictNCat.{0} 2) := by
  rintro ⟨X, hX⟩
  have h := X.property
  rw [hX] at h
  exact bTwoStr_not_isGaunt h

/-- Test (the Decisions of the module, Schommer-Pries §27.4): in `C_2` the top cell `4` has
`0`-source `0`, `0`-target `1`, `1`-source `2`, `1`-target `3`, and is a `2`-cell. Catches a
degenerate globe whose source and target coincide and swapped source and target.
Catalogue: qt-def-the-category-n-of-cells. -/
theorem globeStr_two_two_boundary :
    ((globeStr.{0} 2 2).src 0 ⟨⟨4, by decide⟩⟩).down.val = 0 ∧
      ((globeStr.{0} 2 2).tgt 0 ⟨⟨4, by decide⟩⟩).down.val = 1 ∧
      ((globeStr.{0} 2 2).src 1 ⟨⟨4, by decide⟩⟩).down.val = 2 ∧
      ((globeStr.{0} 2 2).tgt 1 ⟨⟨4, by decide⟩⟩).down.val = 3 ∧
      ((globeStr.{0} 2 2).src 2 ⟨⟨4, by decide⟩⟩).down.val = 4 := by
  decide

/-- Test (qt-def-the-category-n-of-cells): the walking `1`-cell `C_1` has three cells, two
objects and one arrow. Catches a `globe` that forgets `k` (always `C_0`).
Catalogue: qt-def-the-category-n-of-cells. -/
theorem natCard_globe_one_one : Nat.card (globe.{0} 1 1).obj.carrier = 3 := by
  change Nat.card (ULift.{0} (Fin (2 * 1 + 1))) = 3
  simp

/-- The empty strict `n`-category. -/
def emptyStr (n : ℕ) : StrictNCategory n (ULift.{u} Empty) where
  src _ a := a
  tgt _ a := a
  comp _ a _ := a
  src_of_le _ a := isEmptyElim a
  tgt_of_le _ a := isEmptyElim a
  bdry_low _ _ a := isEmptyElim a
  bdry_high _ _ a := isEmptyElim a
  bdry_comp _ a := isEmptyElim a
  bdry_comp_high _ _ a := isEmptyElim a
  id_comp _ a := isEmptyElim a
  comp_id _ a := isEmptyElim a
  assoc _ a := isEmptyElim a
  interchange _ _ a := isEmptyElim a

/-- The empty gaunt `n`-category. -/
def emptyGaunt (n : ℕ) : GauntNCat.{u} n :=
  ⟨⟨_, emptyStr n⟩, fun _ a => isEmptyElim a⟩

instance (n : ℕ) : IsEmpty (emptyGaunt.{u} n).obj.carrier :=
  inferInstanceAs (IsEmpty (ULift Empty))

/-- The unique map out of the empty gaunt `n`-category. -/
def emptyGaunt.to {n : ℕ} (X : GauntNCat.{u} n) : emptyGaunt.{u} n ⟶ X :=
  ObjectProperty.homMk
    ⟨fun a => isEmptyElim a, fun _ a => isEmptyElim a, fun _ a => isEmptyElim a,
      fun _ a => isEmptyElim a⟩

/-- The inclusion `C_0 ⟶ C_1` of the source (`i = 0`) or target (`i = 1`) object. -/
def globeZeroToOne (i : Fin 2) : globe.{u} 1 0 ⟶ globe.{u} 1 1 :=
  ObjectProperty.homMk
    { toFun := fun _ => ⟨⟨i.val, Nat.lt_of_lt_of_le i.2 (by decide)⟩⟩
      map_src := fun j _ => by
        change _ = (globeStr 1 1).src j _
        have := i.2
        simp only [globeStr, ULift.ext_iff, Fin.ext_iff]
        split_ifs <;> omega
      map_tgt := fun j _ => by
        change _ = (globeStr 1 1).tgt j _
        have := i.2
        simp only [globeStr, ULift.ext_iff, Fin.ext_iff]
        split_ifs <;> omega
      map_comp := fun j _ _ _ => by
        change _ = (globeStr 1 1).comp j _ _
        simp only [globeStr]
        split_ifs <;> rfl }

/-- `∅ = C_0 ×_{C_1} C_0`, the pullback of the source and target inclusions. -/
theorem isPullback_emptyGaunt :
    IsPullback (emptyGaunt.to (globe.{u} 1 0)) (emptyGaunt.to (globe.{u} 1 0))
      (globeZeroToOne 0) (globeZeroToOne 1) := by
  have empty : ∀ s : Limits.PullbackCone (globeZeroToOne.{u} 0) (globeZeroToOne 1),
      IsEmpty s.pt.obj.carrier := fun s => ⟨fun c => by
    have := congrArg (fun h => (h.hom.toFun c).down.val) s.condition
    exact absurd (show (0 : ℕ) = 1 from this) (by decide)⟩
  have ext : ∀ {X Y : GauntNCat.{u} 1} [IsEmpty X.obj.carrier] (a b : X ⟶ Y), a = b :=
    fun _ _ => ObjectProperty.hom_ext _ (strictNFunctor_ext (funext fun c => isEmptyElim c))
  refine ⟨⟨ext _ _⟩, ⟨Limits.PullbackCone.IsLimit.mk (ext _ _)
    (fun s => ObjectProperty.homMk ⟨fun c => (empty s).elim c, fun _ c => (empty s).elim c,
      fun _ c => (empty s).elim c, fun _ c => (empty s).elim c⟩) ?_ ?_ ?_⟩⟩
  · intro s; have := empty s; exact ext _ _
  · intro s; have := empty s; exact ext _ _
  · intro s m _ _; have := empty s; exact ext _ _

/-- The map `C_0 ⟶ P` picking a cell `a` of a gaunt `0`-category (every cell is an object). -/
def globeZeroPick {P : GauntNCat.{u} 0} (a : P.obj.carrier) : globe.{u} 0 0 ⟶ P :=
  ObjectProperty.homMk
    { toFun := fun _ => a
      map_src := fun j _ => (P.obj.str.src_of_le j a (Nat.zero_le _)).symm
      map_tgt := fun j _ => (P.obj.str.tgt_of_le j a (Nat.zero_le _)).symm
      map_comp := fun j _ _ _ => by
        refine (comp_of_zero P.obj.str j a a ?_).2.symm
        rw [P.obj.str.tgt_of_le j a (Nat.zero_le _), P.obj.str.src_of_le j a (Nat.zero_le _)] }

/-- Maps into a gaunt category with at most one cell agree. -/
theorem hom_ext_of_subsingleton {n : ℕ} {X Y : GauntNCat.{u} n} [Subsingleton Y.obj.carrier]
    (f g : X ⟶ Y) : f = g :=
  ObjectProperty.hom_ext _ (strictNFunctor_ext (funext fun _ => Subsingleton.elim _ _))

/-- The discrete gaunt `0`-category on `Bool`. -/
def boolGaunt : GauntNCat.{u} 0 :=
  ⟨⟨_, discreteStr 0 (ULift.{u} Bool)⟩, discreteStr_isGaunt 0 _⟩

/-- Characterisation (qt-def-the-category-n-of-cells): `Υ_1` contains the walking arrow `C_1`.
Catches a class generated by `C_0` alone.
Catalogue: qt-def-the-category-n-of-cells. -/
theorem isCellular_globe_one_one : IsCellular 1 (globe.{u} 1 1) :=
  .cell 1

/-- Characterisation (qt-def-the-category-n-of-cells, closure under pullbacks over cells): the
empty gaunt 1-category is cellular, as `C_0 ×_{C_1} C_0` along source and target. Catches a
class not closed under pullbacks.
Catalogue: qt-def-the-category-n-of-cells. -/
theorem isCellular_emptyGaunt : IsCellular 1 (emptyGaunt.{u} 1) :=
  .of_isPullback 1 isPullback_emptyGaunt (.cell 0) (.cell 0)

/-- Every cellular gaunt `0`-category has at most one cell: `C_0` is a point, and retracts and
pullbacks of points are points. Catches closure under objects that merely have a cellular
retract.
Catalogue: qt-def-the-category-n-of-cells. -/
theorem subsingleton_of_isCellular_zero {X : GauntNCat.{u} 0} (h : IsCellular 0 X) :
    Subsingleton X.obj.carrier := by
  induction h with
  | cell k =>
    obtain rfl : k = 0 := Fin.fin_one_eq_zero k
    exact inferInstanceAs (Subsingleton (ULift (Fin 1)))
  | of_retract r _ ih =>
    refine ⟨fun a b => ?_⟩
    have h (c) := congrArg (fun φ => φ.hom.toFun c) r.retract
    exact (h a).symm.trans ((congrArg r.r.hom.toFun (Subsingleton.elim _ _)).trans (h b))
  | of_isPullback k hP _ _ ihX ihY =>
    refine ⟨fun a b => ?_⟩
    have := hP.hom_ext (hom_ext_of_subsingleton (globeZeroPick a ≫ _) (globeZeroPick b ≫ _))
      (hom_ext_of_subsingleton (globeZeroPick a ≫ _) (globeZeroPick b ≫ _))
    exact congrArg (fun φ => φ.hom.toFun ⟨0⟩) this

/-- Non-instance: the discrete gaunt `0`-category on two objects is not cellular (it has the
point as a retract, but is not a retract or pullback of points).
Catalogue: qt-def-the-category-n-of-cells. -/
theorem not_isCellular_boolGaunt : ¬ IsCellular 0 boolGaunt.{u} := fun h =>
  Bool.noConfusion (congrArg ULift.down
    (@Subsingleton.elim _ (subsingleton_of_isCellular_zero h) (⟨false⟩ : ULift Bool) ⟨true⟩))

/-- An object of the ambient category underlies an object of a full subcategory exactly when it
has the defining property. -/
@[simp]
theorem exists_fullSubcategory_obj_eq {C : Type*} [Category C] (P : ObjectProperty C) (X : C) :
    (∃ Y : P.FullSubcategory, Y.obj = X) ↔ P X :=
  ⟨fun ⟨Y, h⟩ => h ▸ Y.property, fun h => ⟨⟨X, h⟩, rfl⟩⟩

/-- Agreement with `ObjectProperty.FullSubcategory`: the objects of `CellCategory n` are exactly
the cellular gaunt `n`-categories. Catches a full subcategory on a larger class (every
gaunt `n`-category).
Catalogue: qt-def-the-category-n-of-cells. -/
theorem cellCategory_iff {n : ℕ} (X : GauntNCat.{u} n) :
    (∃ Y : CellCategory.{u} n, ObjectProperty.FullSubcategory.obj Y = X) ↔ IsCellular n X := by
  refine ⟨?_, fun h => ⟨⟨X, h⟩, rfl⟩⟩
  rintro ⟨Y, rfl⟩
  exact Y.property

/-- Non-instance: the two-point discrete gaunt `0`-category is not an object of `Υ_0`.
Catalogue: qt-def-the-category-n-of-cells. -/
theorem not_exists_cellCategory_boolGaunt :
    ¬ ∃ Y : CellCategory.{u} 0, Y.obj = boolGaunt.{u} := by
  rintro ⟨Y, hY⟩
  have h := Y.property
  rw [hY] at h
  exact not_isCellular_boolGaunt h

end CategoryTheory.GauntSanity

namespace CategoryTheory.GauntSanity

/-- Test (qt-def-gaunt-category), stated by table: a strict 1-category on `Fin 2` with the
`∗_0` table of `ℤ/2` (one object `0`, generator `1`, `1 ∗ 1 = 0`) is not gaunt. Catches a vacuous
gauntness condition.
Catalogue: qt-def-gaunt-category. -/
theorem exists_zmodTwoTable_not_isGaunt :
    ∃ S : StrictNCategory 1 (Fin 2), S.src 0 = ![0, 0] ∧ S.tgt 0 = ![0, 0] ∧
      S.comp 0 = ![![0, 1], ![1, 0]] ∧ ¬ S.IsGaunt :=
  ⟨zmodTwoStr, rfl, rfl, rfl, zmodTwoStr_not_isGaunt⟩

/-- Non-instance, stated by table: a strict 1-category on `Fin 4` with the `∗_0` table of the
walking isomorphism `2 : 0 ⟶ 1`, `3 : 1 ⟶ 0` is not gaunt. As with `walkingIsoStr_not_isGaunt`,
this catches a gauntness condition that is too weak to exclude non-identity isomorphisms.
Catalogue: qt-def-gaunt-category. -/
theorem exists_walkingIsoTable_not_isGaunt :
    ∃ S : StrictNCategory 1 (Fin 4), S.src 0 = ![0, 1, 0, 1] ∧ S.tgt 0 = ![0, 1, 1, 0] ∧
      S.comp 0 = ![![0, 0, 2, 0], ![1, 1, 1, 3], ![2, 2, 2, 0], ![3, 3, 1, 3]] ∧
      ¬ S.IsGaunt :=
  ⟨walkingIsoStr, rfl, rfl, rfl, walkingIsoStr_not_isGaunt⟩

/-- Characterisation, stated by table: a strict 1-category on `Fin 5` with the `∗_0` table of the
walking retraction (`s = 2`, `r = 3`, `s ∗_0 r = 0`) is gaunt. Catches a one-sided inverse
hypothesis.
Catalogue: qt-def-gaunt-category. -/
theorem exists_retractTable_isGaunt :
    ∃ S : StrictNCategory 1 (Fin 5), S.src 0 = ![0, 1, 0, 1, 1] ∧ S.tgt 0 = ![0, 1, 1, 0, 1] ∧
      S.comp 0 = ![![0, 0, 2, 0, 0], ![1, 1, 1, 3, 4], ![2, 2, 2, 0, 2], ![3, 3, 4, 3, 3],
        ![4, 4, 4, 3, 4]] ∧ S.IsGaunt :=
  ⟨retractStr, rfl, rfl, rfl, retractStr_isGaunt⟩

/-- Non-instance, stated by table: no object of `GauntNCat 1` is a strict 1-category on `Fin 2`
with the `∗_0` table of `ℤ/2`. Catches a full subcategory on a property `ℤ/2` satisfies.
Catalogue: qt-def-gaunt-category. -/
theorem not_exists_gauntNCat_zmodTwoTable :
    ¬ ∃ (X : GauntNCat.{0} 1) (S : StrictNCategory 1 (Fin 2)), S.src 0 = ![0, 0] ∧
      S.tgt 0 = ![0, 0] ∧ S.comp 0 = ![![0, 1], ![1, 0]] ∧ X.obj = ⟨Fin 2, S⟩ := by
  rintro ⟨X, S, hs, ht, hc, hX⟩
  have h := X.property
  rw [hX] at h
  have := h 0 1 1 (S.src_of_le 1 1 le_rfl) (by rw [hs, ht]) (by rw [hs, ht])
    (by rw [hs, hc]; rfl) (by rw [ht, hc]; rfl)
  rw [hs] at this
  exact absurd this (by decide : ¬ (![0, 0] : Fin 2 → Fin 2) 1 = 1)

/-- Test (qt-def-the-category-n-of-cells): in the object `C_1` of `GauntNCat 1` the cell `2` is
an arrow `0 ⟶ 1` and a `1`-cell. Catches a `globe` that forgets `k` (for it, `C_1` has no cell `2`).
Catalogue: qt-def-the-category-n-of-cells. -/
theorem globe_one_one_arrow :
    ((globe.{0} 1 1).obj.str.src 0 ⟨⟨2, by decide⟩⟩).down.val = 0 ∧
      ((globe.{0} 1 1).obj.str.tgt 0 ⟨⟨2, by decide⟩⟩).down.val = 1 ∧
      ((globe.{0} 1 1).obj.str.src 1 ⟨⟨2, by decide⟩⟩).down.val = 2 := by
  decide

/-- Test (qt-def-the-category-n-of-cells): `C_1`, as an object of `Υ_1` by the generating
constructor, has the arrow `2 : 0 ⟶ 1`. Catches a class generated by `C_0` alone and a
`Υ_n` whose membership is not `IsCellular`.
Catalogue: qt-def-the-category-n-of-cells. -/
theorem cellCategory_globe_one_one_arrow :
    ((⟨globe.{0} 1 1, .cell 1⟩ : CellCategory.{0} 1).obj.obj.str.src 0
        ⟨⟨2, by decide⟩⟩).down.val = 0 ∧
      ((⟨globe.{0} 1 1, .cell 1⟩ : CellCategory.{0} 1).obj.obj.str.tgt 0
        ⟨⟨2, by decide⟩⟩).down.val = 1 := by
  decide

/-- Characterisation (qt-def-the-category-n-of-cells): every object of `Υ_0` has at most one
cell. Catches a `Υ_0` containing the two-point set (as a definition admitting every gaunt `n`-category would).
Catalogue: qt-def-the-category-n-of-cells. -/
theorem subsingleton_of_cellCategory_zero (Y : CellCategory.{0} 0) :
    Subsingleton Y.obj.obj.carrier :=
  subsingleton_of_isCellular_zero Y.property

/-- Characterisation (qt-def-the-category-n-of-cells, closure under pullbacks over cells): `Υ_1`
has an object with no cells, `C_0 ×_{C_1} C_0`. Catches a class not closed under pullbacks
(every cellular object is then nonempty).
Catalogue: qt-def-the-category-n-of-cells. -/
theorem exists_cellCategory_one_isEmpty :
    ∃ Y : CellCategory.{0} 1, IsEmpty Y.obj.obj.carrier :=
  ⟨⟨emptyGaunt 1, isCellular_emptyGaunt⟩, inferInstanceAs (IsEmpty (ULift Empty))⟩

/-- The empty gaunt `n`-category is not a cell: every cell `C_k` has the cell `0`. -/
@[simp]
theorem emptyGaunt_ne_globe (n : ℕ) (k : Fin (n + 1)) : emptyGaunt.{u} n ≠ globe n k := by
  intro h
  have hc : IsEmpty (globe.{u} n k).obj.carrier := by
    rw [← h]
    infer_instance
  exact hc.false (⟨⟨0, Nat.succ_pos _⟩⟩ : ULift.{u} (Fin (2 * k.val + 1)))

/-- Value (closure under pullbacks over cells): the empty gaunt `1`-category, the fibre product
`C_0 ×_{C_1} C_0` of the two objects of the walking arrow, underlies an object of `Υ_1`; it is
not a cell, so `Υ_1` is more than the full subcategory on the cells. -/
theorem exists_cellCategory_obj_eq_emptyGaunt :
    ∃ Y : CellCategory.{0} 1, Y.obj = emptyGaunt.{0} 1 :=
  ⟨⟨emptyGaunt 1, isCellular_emptyGaunt⟩, rfl⟩

/-- Fullness (the morphisms of `Υ_n` are all functors between its objects): the morphisms of
`Υ_n` from `X` to `Y` are the strict `n`-functors between the underlying strict
`n`-categories. -/
def cellCategoryHomEquiv {n : ℕ} (X Y : CellCategory.{u} n) :
    (X ⟶ Y) ≃ StrictNFunctor X.obj.obj.str Y.obj.obj.str where
  toFun f := f.hom.hom
  invFun F := ObjectProperty.homMk (ObjectProperty.homMk F)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The morphism of `Υ_1` from `C_0` to `C_1` that picks the source (`i = 0`) or the target
(`i = 1`) of the walking arrow. -/
def cellZeroToOne (i : Fin 2) :
    (⟨globe.{u} 1 0, .cell 0⟩ : CellCategory.{u} 1) ⟶ ⟨globe.{u} 1 1, .cell 1⟩ :=
  ObjectProperty.homMk (globeZeroToOne i)

/-- Value: `Υ_1` has exactly two morphisms from `C_0` to `C_1`, the inclusions of the two objects
of the walking arrow: a functor from the point picks an object, and the arrow `2` is not one. -/
theorem natCard_cellCategory_hom_globe_zero_globe_one :
    Nat.card ((⟨globe.{0} 1 0, .cell 0⟩ : CellCategory.{0} 1) ⟶ ⟨globe.{0} 1 1, .cell 1⟩) = 2 := by
  rw [← Nat.card_fin 2]
  refine (Nat.card_eq_of_bijective cellZeroToOne.{0} ⟨fun i j h => ?_, fun f => ?_⟩).symm
  · have h' := congrArg (fun f => (f.hom.hom.toFun ⟨⟨0, by decide⟩⟩).down.val) h
    exact Fin.ext h'
  · have hsrc := f.hom.hom.map_src 0 ⟨⟨0, by decide⟩⟩
    have hval : (f.hom.hom.toFun ⟨⟨0, by decide⟩⟩).down.val < 2 := by
      have h1 := congrArg (fun c : ULift.{0} (Fin (2 * 1 + 1)) => c.down.val) hsrc
      change (f.hom.hom.toFun ⟨⟨0, by decide⟩⟩).down.val =
        ((globeStr.{0} 1 1).src 0 (f.hom.hom.toFun ⟨⟨0, by decide⟩⟩)).down.val at h1
      have h2 := (f.hom.hom.toFun ⟨⟨0, by decide⟩⟩).down.2
      simp only [globeStr] at h1
      split_ifs at h1 <;> omega
    refine ⟨⟨_, hval⟩, ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
      (strictNFunctor_ext (funext fun c => ?_)))⟩
    obtain ⟨⟨c, hc⟩⟩ := c
    have hc0 : c = 0 := Nat.lt_one_iff.mp hc
    subst hc0
    rfl

end CategoryTheory.GauntSanity
