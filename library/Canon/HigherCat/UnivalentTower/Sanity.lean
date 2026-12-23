import Canon.HigherCat.UnivalentTower
import Canon.HigherCat.DwyerKan.Witnesses.LevelwiseEquivalence
import Canon.HigherCat.Extension.Sanity
import Canon.HigherCat.NFold.Sanity
import Canon.HigherCat.Truncation.Sanity
import Canon.Lemmas.HigherCat.BarHom
import Canon.Lemmas.HigherCat.BarTwoSlice
import Canon.Lemmas.HigherCat.LoopingHybrid
import Canon.Lemmas.HigherCat.SuspensionSegal
import Canon.Lemmas.HigherCat.ToConstGamma

/-!
# Tests of univalent ∞-categories

Spaces and `(∞, 1)`-categories are univalent ∞-categories. The delooping of a group is not
1-univalent, and its double delooping is 1-univalent but not 2-univalent. Univalence in higher
dimensions implies 1-univalence, because the comparison maps of the tower are equivalences,
and in dimension 1 it is the completeness of the first stage.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace

/-! ### Single stages -/

/-- Putting `⦋0⦌` after a place of the zero multi-index changes nothing. -/
theorem zeroAfter_zeroIndex {n : ℕ} (i : Fin n) : zeroAfter i (zeroIndex n) = zeroIndex n :=
  funext fun j => by simp [zeroAfter, zeroIndex]

/-- The cells of a complete n-fold Segal space are univalent. -/
theorem hasUnivalentCells_of_isCompleteNFoldSegal :
    ∀ {n : ℕ} {X : NUpleSimplicialSpace.{u} n}, IsCompleteNFoldSegal X → HasUnivalentCells X
  | 0, _, _ => trivial
  | n + 1, X, h => by
    refine ⟨?_, fun x y => hasUnivalentCells_of_isCompleteNFoldSegal ?_⟩
    · have := h.2.2 0 (zeroIndex (n + 1))
      rwa [zeroAfter_zeroIndex] at this
    · have h' := IsHybrid.homSpace (m := 0) (X := X)
        ⟨h.1, h.2.1, fun i _ => h.2.2 i, fun j hj => absurd hj (by omega)⟩ x y
      exact ⟨h'.1, h'.2.1, fun i => h'.2.2.1 i (Nat.zero_le _)⟩

/-- The delooping of a non-trivial commutative group is not univalent. -/
theorem not_hasUnivalentCells_bar_one (G : Type u) [AddCommGroup G] [Nontrivial G] :
    ¬ HasUnivalentCells (bar 1 G) := fun h =>
  not_isCompleteSegalSpace_bar_slice G 0 (zeroIndex 1)
    (fun j hj => absurd (Subsingleton.elim (α := Fin 1) j 0) hj) h.1

/-- The double delooping of a non-trivial commutative group is not univalent, although its
first direction is complete: the arrows of its object form the delooping of the group. -/
theorem not_hasUnivalentCells_bar_two (G : Type u) [AddCommGroup G] [Nontrivial G] :
    ¬ HasUnivalentCells (bar 2 G) := fun h =>
  not_isCompleteSegalSpace_bar_slice G 0 (zeroIndex 1)
    (fun j hj => absurd (Subsingleton.elim (α := Fin 1) j 0) hj)
    ((h.2 (barSet.zero G _) (barSet.zero G _)).1.of_iso
      (Functor.isoWhiskerLeft (sliceFunctor 0 (zeroIndex 1)).op (barHomIso G _ _)))

/-- Two different objects can also fail univalence: a suspension is not univalent when the
arrows between its two objects are not. -/
theorem not_hasUnivalentCells_suspension (G : Type u) [AddCommGroup G] [Nontrivial G] :
    ¬ HasUnivalentCells (suspension.obj (bar 1 G)) := fun h => by
  have := isIso_suspensionToHom (bar 1 G)
  exact not_isCompleteSegalSpace_bar_slice G 0 (zeroIndex 1)
    (fun j hj => absurd (Subsingleton.elim (α := Fin 1) j 0) hj)
    ((h.2 (suspensionPt _ 0) (suspensionPt _ 1)).1.of_iso
      (Functor.isoWhiskerLeft (sliceFunctor 0 (zeroIndex 1)).op
        (asIso (suspensionToHom (bar 1 G))).symm))

namespace InftyCatTower

/-! ### Examples -/

/-- A Kan complex as an ∞-category: every stage is constant. -/
def ofKan (K : SSet.{u}) [SSet.KanComplex K] : InftyCatTower.{u} where
  stage n := NUpleSimplicialSpace.const n K
  isNFoldSegal n := isNFoldSegal_const n K
  kanComplex_stage_zero := inferInstanceAs (SSet.KanComplex K)
  step n := 𝟙 (NUpleSimplicialSpace.const n K)
  isWeakEquivalence_step _ _ := isWeakEquivalence_id K

/-- A space is a univalent ∞-category. -/
theorem isUnivalent_ofKan (K : SSet.{u}) [SSet.KanComplex K] : (ofKan K).IsUnivalent :=
  fun n _ => hasUnivalentCells_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_const_of_kanComplex n K)

/-- The repeated extensions of a diagram with one direction. -/
def extendOne (X : NUpleSimplicialSpace.{u} 1) : (n : ℕ) → NUpleSimplicialSpace.{u} (n + 1)
  | 0 => X
  | n + 1 => (extensionFunctor (n + 1)).obj (extendOne X n)

/-- The repeated extensions of a diagram with two directions. -/
def extendTwo (X : NUpleSimplicialSpace.{u} 2) : (n : ℕ) → NUpleSimplicialSpace.{u} (n + 2)
  | 0 => X
  | n + 1 => (extensionFunctor (n + 2)).obj (extendTwo X n)

/-- The repeated extensions of a 1-fold Segal space are fold Segal spaces. -/
theorem isNFoldSegal_extendOne {X : NUpleSimplicialSpace.{u} 1} (h : IsNFoldSegal X) :
    ∀ n, IsNFoldSegal (extendOne X n)
  | 0 => h
  | n + 1 => isNFoldSegal_extensionFunctor_obj
      (fun k => (isNFoldSegal_extendOne h n).1.kanComplex_obj 0 k)
      (isNFoldSegal_extendOne h n)

/-- The repeated extensions of a 2-fold Segal space are fold Segal spaces. -/
theorem isNFoldSegal_extendTwo {X : NUpleSimplicialSpace.{u} 2} (h : IsNFoldSegal X) :
    ∀ n, IsNFoldSegal (extendTwo X n)
  | 0 => h
  | n + 1 => isNFoldSegal_extensionFunctor_obj
      (fun k => (isNFoldSegal_extendTwo h n).1.kanComplex_obj 0 k)
      (isNFoldSegal_extendTwo h n)

/-- The components of an identity and of an equality of diagrams are weak equivalences. -/
theorem isWeakEquivalence_app_eqToHom {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n} (h : X = Y)
    (k : (Fin n → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((eqToHom h).app k) := by
  subst h
  exact isWeakEquivalence_id _

/-- A 1-fold Segal space as an ∞-category with only invertible cells above dimension `1`. -/
def ofOne (X : NUpleSimplicialSpace.{u} 1) (h : IsNFoldSegal X) : InftyCatTower.{u} where
  stage
    | 0 => (truncation 0 1).obj X
    | n + 1 => extendOne X n
  isNFoldSegal
    | 0 => isNFoldSegal_truncation_obj h
    | n + 1 => isNFoldSegal_extendOne h n
  kanComplex_stage_zero := h.1.kanComplex_obj 0 _
  step
    | 0 => eqToHom rfl
    | n + 1 => eqToHom (truncation_obj_extension (extendOne X n)).symm
  isWeakEquivalence_step n k := by
    cases n <;> dsimp only <;> exact isWeakEquivalence_app_eqToHom _ _

/-- A 2-fold Segal space as an ∞-category with only invertible cells above dimension `2`. -/
def ofTwo (X : NUpleSimplicialSpace.{u} 2) (h : IsNFoldSegal X) : InftyCatTower.{u} where
  stage
    | 0 => (truncation 0 1).obj ((truncation 1 1).obj X)
    | 1 => (truncation 1 1).obj X
    | n + 2 => extendTwo X n
  isNFoldSegal
    | 0 => isNFoldSegal_truncation_obj (isNFoldSegal_truncation_obj h)
    | 1 => isNFoldSegal_truncation_obj h
    | n + 2 => isNFoldSegal_extendTwo h n
  kanComplex_stage_zero := h.1.kanComplex_obj 0 _
  step
    | 0 => eqToHom rfl
    | 1 => eqToHom rfl
    | n + 2 => eqToHom (truncation_obj_extension (extendTwo X n)).symm
  isWeakEquivalence_step
    | 0, _ => by dsimp only; exact isWeakEquivalence_app_eqToHom _ _
    | 1, _ => by dsimp only; exact isWeakEquivalence_app_eqToHom _ _
    | _ + 2, _ => by dsimp only; exact isWeakEquivalence_app_eqToHom _ _

/-- An `(∞, 1)`-category is a univalent ∞-category. -/
theorem isUnivalent_ofOne {X : NUpleSimplicialSpace.{u} 1} (h : IsCompleteNFoldSegal X) :
    (ofOne X h.1).IsUnivalent := by
  have key : ∀ n, IsCompleteNFoldSegal (extendOne X n) := fun n => by
    induction n with
    | zero => exact h
    | succ n ih => exact isCompleteNFoldSegal_extensionFunctor_obj ih
  intro n hn
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact hasUnivalentCells_of_isCompleteNFoldSegal (key n)

/-- A category in which all isomorphisms are identities, here a partial order, is univalent. -/
theorem isUnivalent_nerve_fin_two :
    (ofOne _ (isCompleteNFoldSegal_nerve_of_partialOrder (ULift.{u} (Fin 2))).1).IsUnivalent :=
  isUnivalent_ofOne (isCompleteNFoldSegal_nerve_of_partialOrder (ULift.{u} (Fin 2)))

/-- The delooping of a group, a category with one object, is not 1-univalent. -/
theorem not_isNUnivalent_one_bar (G : Type u) [AddCommGroup G] [Nontrivial G] :
    ¬ (ofOne (bar 1 G) (bar_isNFoldSegal G)).IsNUnivalent 1 :=
  not_hasUnivalentCells_bar_one G

/-- In particular it is an ∞-category that is not univalent. -/
theorem not_isUnivalent_bar (G : Type u) [AddCommGroup G] [Nontrivial G] :
    ¬ (ofOne (bar 1 G) (bar_isNFoldSegal G)).IsUnivalent :=
  fun h => not_isNUnivalent_one_bar G (h 1 le_rfl)

/-- The double delooping of a group is 1-univalent, but not 2-univalent. -/
theorem isNUnivalent_one_and_not_two_bar (G : Type u) [AddCommGroup G] [Nontrivial G] :
    (ofTwo (bar 2 G) (bar_isNFoldSegal G)).IsNUnivalent 1 ∧
      ¬ (ofTwo (bar 2 G) (bar_isNFoldSegal G)).IsNUnivalent 2 := by
  refine ⟨⟨?_, fun _ _ => trivial⟩, not_hasUnivalentCells_bar_two G⟩
  show IsCompleteSegalSpace (((truncation 1 1).obj (bar 2 G)).slice 0 (zeroIndex 1))
  rw [truncation_obj_slice]
  exact isCompleteSegalSpace_bar_two_slice G _
    (congrArg SimplexCategory.len
      (Fin.snoc_last (α := fun _ => SimplexCategory) ⦋0⦌ (zeroIndex 1)))

/-- The double delooping of a group is not univalent. -/
theorem not_isUnivalent_bar_two (G : Type u) [AddCommGroup G] [Nontrivial G] :
    ¬ (ofTwo (bar 2 G) (bar_isNFoldSegal G)).IsUnivalent :=
  fun h => (isNUnivalent_one_and_not_two_bar G).2 (h 2 one_le_two)

/-! ### Properties -/

/-- A univalent ∞-category has univalent cells in dimension `2`. -/
theorem isUnivalent_isNUnivalent_two :
    ∀ C : InftyCatTower.{u}, C.IsUnivalent → C.IsNUnivalent 2 :=
  fun _ h => h 2 one_le_two

/-- In dimension `1` univalence is the completeness of the underlying Segal space. -/
theorem isNUnivalent_one_iff (C : InftyCatTower.{u}) :
    C.IsNUnivalent 1 ↔ IsCompleteNFoldSegal (C.stage 1) := by
  refine ⟨fun h => ⟨C.isNFoldSegal 1, fun k => (C.isNFoldSegal 1).1.kanComplex_obj 0 k,
    fun i k => ?_⟩, hasUnivalentCells_of_isCompleteNFoldSegal⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have e : ∀ l : Fin 1 → SimplexCategory,
      (C.stage 1).slice 0 l = (C.stage 1).slice 0 (zeroIndex 1) := fun l =>
    congrArg (fun F => Functor.op F ⋙ C.stage 1) (congrArg Functor.pi' (funext fun j => by
      rw [if_pos (Subsingleton.elim j 0), if_pos (Subsingleton.elim j 0)]))
  rw [e]
  exact h.1

/-- Every object of the first stage is equivalent to one of stage `0`: there are objects in the
one exactly when there are objects in the other. -/
theorem nonempty_obj_stage_zero (C : InftyCatTower.{u}) :
    Nonempty (C.stage 1).Obj → Nonempty (C.stage 0).Obj := by
  rintro ⟨x⟩
  have hk : (appendZeroFunctor 0 1).obj (zeroIndex 0) = zeroIndex 1 := funext fun j => by
    obtain rfl : j = Fin.last 0 := Subsingleton.elim (α := Fin 1) _ _
    exact appendZeroFunctor_obj_last 0 _
  have h := (C.isWeakEquivalence_step 0 (zeroIndex 0)).bijective_mapπ₀
  change Nonempty (((C.stage 0).obj (op (zeroIndex 0))) _⦋0⦌)
  have x' : (((C.stage 1).obj (op ((appendZeroFunctor 0 1).obj (zeroIndex 0))))) _⦋0⦌ := by
    rw [hk]; exact x
  obtain ⟨c, -⟩ := h.2 (SSet.π₀.mk x')
  obtain ⟨v, -⟩ := SSet.π₀.mk_surjective c
  exact ⟨v⟩

/-- The first directions of two consecutive stages are both complete or both not, as the
comparison map between the stages is an equivalence. -/
theorem isCompleteSegalSpace_slice_succ_iff (C : InftyCatTower.{u}) (n : ℕ) :
    IsCompleteSegalSpace ((C.stage (n + 2)).slice 0 (zeroIndex (n + 2))) ↔
      IsCompleteSegalSpace ((C.stage (n + 1)).slice 0 (zeroIndex (n + 1))) := by
  have hs : ((truncation (n + 1) 1).obj (C.stage (n + 2))).slice 0 (zeroIndex (n + 1)) =
      (C.stage (n + 2)).slice 0 (zeroIndex (n + 2)) := by
    rw [truncation_obj_slice]
    congr 1
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [zeroIndex]
  rw [← hs]
  exact (isCompleteSegalSpace_iff_of_levelwise
    (Functor.whiskerLeft (sliceFunctor 0 (zeroIndex (n + 1))).op (C.step (n + 1)))
    (fun m => (C.isNFoldSegal (n + 1)).1.kanComplex_obj 0 _)
    (fun m => (C.isNFoldSegal (n + 2)).1.kanComplex_obj 0 _)
    (fun m => C.isWeakEquivalence_step (n + 1) _)).symm

/-- Univalence up to any dimension includes 1-univalence. -/
theorem isNUnivalent_one_of (C : InftyCatTower.{u}) (n : ℕ) (h : C.IsNUnivalent (n + 1)) :
    C.IsNUnivalent 1 := by
  refine ⟨?_, fun _ _ => trivial⟩
  have h' : IsCompleteSegalSpace ((C.stage (n + 1)).slice 0 (zeroIndex (n + 1))) := h.1
  clear h
  induction n with
  | zero => exact h'
  | succ n ih => exact ih ((isCompleteSegalSpace_slice_succ_iff C n).1 h')

end InftyCatTower

end HigherCat
