/-
A-infinity modules over differential graded categories.
-/
import Canon.Lemmas.StatementNotions.ChainPairing.Associativity
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Enriched.Basic

/-!
# A∞ modules over differential graded categories

A left A∞ module over a differential graded category `C` consists of complexes `B X` for the objects
`X` of `C` and of operations which take a string of morphisms `X₀ ⟶ X₁ ⟶ … ⟶ Xₙ` and an element of
`B Xₙ` to an element of `B X₀`.  For a category with one object this is an A∞ module over a
differential graded algebra, `ChainFactorization.AInfinityModule`.

## Main definitions

* `ChainFactorization.DGCategory.AInfinityModule R B`: the left A∞ module structures on `B`.
* `ChainFactorization.DGCategory.IsCoherentAction R e`: the action `e` of `C` on `B` is associative
  up to coherent homotopy.
-/

open CategoryTheory MonoidalCategory DirectSum FieldTheoryResults.BlobAction StatementNotions.ChainPairing

universe v u

noncomputable section

namespace ChainFactorization.DGCategory

variable (R : Type u) [CommRing R] {C : Type v}
  [EnrichedCategory (ChainComplex (ModuleCat.{u} R) ℕ) C]

/-- The morphisms of all degrees from `X` to `Y`. -/
abbrev TotalHom (X Y : C) : Type u := totalModule (X ⟶[ChainComplex (ModuleCat.{u} R) ℕ] Y)

/-- The composition of morphisms of all degrees. -/
abbrev totalComp (X Y Z : C) : TotalHom R X Y →ₗ[R] TotalHom R Y Z →ₗ[R] TotalHom R X Z :=
  totalPairing (eComp (ChainComplex (ModuleCat.{u} R) ℕ) X Y Z)

/-- The identity, as a morphism of degree zero. -/
def totalId (X : C) : TotalHom R X X :=
  lof R ℕ _ 0 (((HomologicalComplex.singleObjXSelf (.down ℕ) 0 (ModuleCat.of R R)).inv ≫
    (eId (ChainComplex (ModuleCat.{u} R) ℕ) X).f 0).hom 1)

theorem exists_totalId (X : C) : ∃ e, unitHom e = eId (ChainComplex (ModuleCat.{u} R) ℕ) X ∧
    totalId R X = lof R ℕ _ 0 e := by
  refine ⟨_, HomologicalComplex.from_single_hom_ext ?_, rfl⟩
  refine (HomologicalComplex.mkHomFromSingle_f _ _).trans ((Iso.eq_inv_comp _).1 ?_)
  exact ModuleCat.hom_ext (LinearMap.ext_ring (one_smul R _))

theorem totalId_comp {X Y : C} (f : TotalHom R X Y) : totalComp R X X Y (totalId R X) f = f := by
  obtain ⟨e, he, h⟩ := exists_totalId R X
  suffices h : totalComp R X X Y (totalId R X) = LinearMap.id from congr($h f)
  refine DirectSum.linearMap_ext R fun q => LinearMap.ext fun y => ?_
  rw [h]
  refine (totalPairing_lof _ (zero_add q) _ y).trans (congrArg (lof R ℕ _ q) ?_)
  refine (unit_left_iff _ _ (𝟙 _)).1 ?_ y
  rw [he]
  exact (Iso.inv_comp_eq _).1 (e_id_comp _ X Y)

theorem totalComp_id {X Y : C} (f : TotalHom R X Y) : totalComp R X Y Y f (totalId R Y) = f := by
  obtain ⟨e, he, h⟩ := exists_totalId R Y
  suffices h : (totalComp R X Y Y).flip (totalId R Y) = LinearMap.id from congr($h f)
  refine DirectSum.linearMap_ext R fun q => LinearMap.ext fun y => ?_
  rw [h]
  refine (totalPairing_lof _ (add_zero q) y _).trans (congrArg (lof R ℕ _ q) ?_)
  refine (unit_right_iff _ _ (𝟙 _)).1 ?_ y
  rw [he]
  exact (Iso.inv_comp_eq _).1 (e_comp_id _ X Y)

theorem totalComp_assoc {X Y Z W : C} (f : TotalHom R X Y) (g : TotalHom R Y Z)
    (h : TotalHom R Z W) : totalComp R X Z W (totalComp R X Y Z f g) h =
      totalComp R X Y W f (totalComp R Y Z W g h) := by
  suffices H : (totalComp R X Y Z).compr₂ (totalComp R X Z W) =
      (LinearMap.llcomp R _ _ _).flip (totalComp R Y Z W) ∘ₗ
        (LinearMap.llcomp R _ _ _) ∘ₗ totalComp R X Y W from congr($H f g h)
  refine DirectSum.linearMap_ext R fun p => LinearMap.ext fun x =>
    DirectSum.linearMap_ext R fun q => LinearMap.ext fun y =>
      DirectSum.linearMap_ext R fun r => LinearMap.ext fun z => ?_
  have key := (assoc_iff _ _ _ _).1 ((Iso.inv_comp_eq _).1
    (e_assoc (ChainComplex (ModuleCat.{u} R) ℕ) X Y Z W)) rfl (add_assoc p q r).symm x y z
  change totalComp R X Z W (totalComp R X Y Z (lof R ℕ _ p x) (lof R ℕ _ q y)) (lof R ℕ _ r z) =
    totalComp R X Y W (lof R ℕ _ p x) (totalComp R Y Z W (lof R ℕ _ q y) (lof R ℕ _ r z))
  rw [totalPairing_lof _ rfl, totalPairing_lof _ rfl, key, totalPairing_lof _ rfl,
    totalPairing_lof _ (add_assoc p q r).symm]

/-- The category with the objects of `C` and the morphisms of all degrees. -/
def TotalCategory (C : Type v) [EnrichedCategory (ChainComplex (ModuleCat.{u} R) ℕ) C] : Type v := C

instance : Category (TotalCategory R C) where
  Hom := TotalHom R (C := C)
  id := totalId R (C := C)
  comp := fun f g => totalComp R (C := C) _ _ _ f g
  id_comp := totalId_comp R (C := C)
  comp_id := totalComp_id R (C := C)
  assoc := totalComp_assoc R (C := C)

variable {R} in
/-- The string of morphisms that remains of a string `a` of morphisms between the objects
`X 0, X 1, …` when the inner object `X (i + 1)` is left out: the two morphisms at it are
composed. -/
def leaveOut {j : ℕ} (X : Fin (j + 2) → C)
    (a : ∀ i : Fin (j + 1), TotalHom R (X i.castSucc) (X i.succ)) (i k : Fin j) :
    TotalHom R (X (i.succ.castSucc.succAbove k.castSucc)) (X (i.succ.castSucc.succAbove k.succ)) :=
  (ComposableArrows.mkOfObjOfMapSucc (C := TotalCategory R C) X a).map
    (homOfLE ((Fin.strictMono_succAbove _).monotone k.castSucc_lt_succ.le))

/-- A **left A∞ module** structure over a differential graded category `C` on complexes `B X`:
operations that take `n` composable morphisms between the objects `X 0, …, X n` and an element of
`B (X n)` to an element of `B (X 0)`, raise the degree by `n - 1`, and satisfy the relations of
`ChainFactorization.AInfinityModule`, in which the product is the composition of morphisms. -/
structure AInfinityModule (B : C → ChainComplex (ModuleCat.{u} R) ℕ) where
  /-- The operation along a string of objects with the ends `x` and `y`. -/
  op {n : ℕ} (X : Fin (n + 1) → C) {x y : C} (hx : X 0 = x) (hy : X (Fin.last n) = y) :
    MultilinearMap R (fun i : Fin n => TotalHom R (X i.castSucc) (X i.succ))
      (totalModule (B y) →ₗ[R] totalModule (B x))
  /-- The operation with `n` morphisms raises the degree by `n - 1`. -/
  degree {n : ℕ} (X : Fin (n + 1) → C) (p : Fin n → ℕ)
    (a : ∀ i, (X i.castSucc ⟶[ChainComplex (ModuleCat.{u} R) ℕ] X i.succ).X (p i)) (b : ℕ)
    (y : (B (X (Fin.last n))).X b) :
    op X rfl rfl (fun i => lof R ℕ _ (p i) (a i)) (lof R ℕ _ b y) ∈
      LinearMap.range (lof R ℕ (fun n => (B (X 0)).X n) (∑ i, p i + b + n - 1))
  /-- Without morphisms the operation is the differential. -/
  op_zero (x : C) : op (n := 0) (fun _ => x) rfl rfl (fun i => i.elim0) = totalD (B x)
  /-- The A∞ relation on `j + 1` morphisms of degrees `p` and one element. -/
  relation {j : ℕ} (X : Fin (j + 2) → C) (p : Fin (j + 1) → ℕ)
    (a : ∀ i : Fin (j + 1), TotalHom R (X i.castSucc) (X i.succ))
    (_ : ∀ i, a i ∈ LinearMap.range (lof R ℕ _ (p i)))
    (y : totalModule (B (X (Fin.last (j + 1))))) :
    (∑ r : Fin (j + 2),
        (-1 : R) ^ ((r : ℕ) + (j + 2 - r) *
          ∑ i ∈ Finset.univ.filter (fun i : Fin (j + 1) => (i : ℕ) < r), p i) •
          op (n := r) (fun i => X (i.castLE r.isLt)) rfl rfl
            (fun i => a (i.castLE (Nat.le_of_lt_succ r.isLt)))
            (op (n := j + 1 - r)
              (fun i => X ⟨r + i, by have h1 := i.isLt; have h2 := r.isLt; omega⟩) rfl
              (congrArg X (a₂ := Fin.last (j + 1))
                (Fin.ext (Nat.add_sub_of_le (Nat.le_of_lt_succ r.isLt))))
              (fun i => a ⟨r + i, by have h1 := i.isLt; have h2 := r.isLt; omega⟩) y)) +
      (-1 : R) ^ (j + 1) • (∑ i : Fin (j + 1),
        (-1 : R) ^ (∑ l ∈ Finset.univ.filter (· < i), p l) •
          op X rfl rfl (Function.update a i (totalD _ (a i))) y) +
      (∑ i : Fin j, (-1 : R) ^ (i : ℕ) •
        op (fun k => X (i.succ.castSucc.succAbove k)) (by simp) (by simp) (leaveOut X a i) y) = 0

variable {R} in
/-- An action of a differential graded category on complexes is **associative up to coherent
homotopy** if it consists of the operations with one morphism of a left A∞ module. -/
def IsCoherentAction {B : C → ChainComplex (ModuleCat.{u} R) ℕ}
    (e : ∀ X Y : C, (X ⟶[ChainComplex (ModuleCat.{u} R) ℕ] Y) ⊗ B Y ⟶ B X) : Prop :=
  ∃ m : AInfinityModule R B, ∀ (X Y : C) (p q : ℕ)
    (a : (X ⟶[ChainComplex (ModuleCat.{u} R) ℕ] Y).X p) (b : (B Y).X q),
    m.op (n := 1) ![X, Y] rfl rfl (fun | 0 => lof R ℕ _ p a) (lof R ℕ _ q b) =
      lof R ℕ _ (p + q) (pairing (e X Y) rfl a b)

end ChainFactorization.DGCategory

end
