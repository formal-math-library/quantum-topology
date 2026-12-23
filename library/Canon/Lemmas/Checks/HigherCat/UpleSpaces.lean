/-
The definitions of n-uple and n-fold Segal spaces, written with natural numbers as indices.
-/
import Canon.HigherCat.NFold
import Canon.Lemmas.HigherCat.UnderlyingSegalGlobular

/-!
# Higher Segal spaces as diagrams on a power of the opposite simplex category

Calaque and Scheimbauer, sections 2.2 and 2.3, take functors `X : (Δᵒᵖ)ⁿ ⥤ Space` and put the
following conditions on them, for all natural numbers `k₁, …, kₙ`.

* Segal: each `X_{k₁, …, kᵢ₋₁, •, kᵢ₊₁, …, kₙ}` is a Segal space.
* Globular: each `X_{k₁, …, kᵢ₋₁, 0, •, …, •}`, a diagram in `n - i` directions, is essentially
  constant.
* Complete: each `X_{k₁, …, kᵢ₋₁, •, 0, …, 0}` is a complete Segal space.

## Main statements

* `Checks.UpleSpaces.diagramEquivalence`: n-uple simplicial spaces are these functors.
* `Checks.UpleSpaces.isNUpleSegal_iff`, `Checks.UpleSpaces.isEssentiallyConstant_iff`,
  `Checks.UpleSpaces.isNFoldSegal_iff`, `Checks.UpleSpaces.isCompleteNFoldSegal_iff`
* `Checks.UpleSpaces.objEquiv`: objects are maps from the point.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace Checks.UpleSpaces

/-- The opposite of a power of the simplex category is the power of its opposite. -/
def powerOp (n : ℕ) : (Fin n → SimplexCategory)ᵒᵖ ≌ (Fin n → SimplexCategoryᵒᵖ) where
  functor := { obj k i := op (k.unop i), map f i := (f.unop i).op }
  inverse := { obj k := op fun i => (k i).unop, map f := Quiver.Hom.op fun i => (f i).unop }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- A functor from the n-th power of the opposite simplex category to spaces. -/
abbrev Diagram (n : ℕ) := (Fin n → SimplexCategoryᵒᵖ) ⥤ SSet.{u}

/-- The n-uple simplicial spaces are the functors `(Δᵒᵖ)ⁿ ⥤ Space`. -/
def diagramEquivalence (n : ℕ) : NUpleSimplicialSpace.{u} n ≌ Diagram.{u} n :=
  (powerOp n).congrLeft

/-- The functor `(Δᵒᵖ)ⁿ ⥤ Space` of an n-uple simplicial space. -/
abbrev diagram {n : ℕ} (X : NUpleSimplicialSpace.{u} n) : Diagram.{u} n :=
  (diagramEquivalence n).functor.obj X

namespace Diagram

variable {n : ℕ} (D : Diagram.{u} n)

/-- The space `X_{k₁, …, kₙ}`. -/
abbrev level (k : Fin n → ℕ) : SSet.{u} := D.obj fun i => op ⦋k i⦌

/-- The simplicial space `X_{k₁, …, kᵢ₋₁, •, kᵢ₊₁, …, kₙ}`. -/
def line (i : Fin n) (k : {j // j ≠ i} → ℕ) : SimplicialObject SSet.{u} :=
  Functor.pi' (fun j => if h : j = i then 𝟭 SimplexCategoryᵒᵖ
    else (Functor.const _).obj (op ⦋k ⟨j, h⟩⦌)) ⋙ D

/-- The simplicial space `X_{k₁, …, kᵢ₋₁, •, 0, …, 0}`. -/
def lastLine (i : Fin n) (k : Fin i → ℕ) : SimplicialObject SSet.{u} :=
  D.line i fun j => if h : j.1 < i then k ⟨j.1, h⟩ else 0

/-- The diagram `X_{k₁, …, kᵢ₋₁, 0, •, …, •}` in the directions after the `i`-th. -/
def tail (i : Fin n) (k : Fin i → ℕ) : Diagram.{u} (n - (i + 1)) :=
  Functor.pi' (fun j => if h : j < i then (Functor.const _).obj (op ⦋k ⟨j, h⟩⦌)
    else if h' : i < j then Pi.eval (fun _ => SimplexCategoryᵒᵖ) ⟨j - (i + 1), by omega⟩
    else (Functor.const _).obj (op ⦋0⦌)) ⋙ D

/-- The map to `X` from the constant diagram on `X_{0, …, 0}` made of the degeneracy maps. -/
def degeneracies : (Functor.const _).obj (D.level 0) ⟶ D where
  app k := D.map fun i => ((k i).unop.const ⦋0⦌ 0).op
  naturality k l f := by
    change 𝟙 _ ≫ D.map _ = D.map _ ≫ D.map f
    rw [Category.id_comp, ← D.map_comp]
    exact congrArg D.map (funext fun i => Quiver.Hom.unop_inj
      (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- A diagram is essentially constant when the degeneracy maps are a weak equivalence to it from
the constant diagram on `X_{0, …, 0}`. -/
def IsEssentiallyConstant : Prop := ∀ k, IsWeakEquivalence (D.degeneracies.app k)

end Diagram

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} n)

/-- The opposite of a functor into a power of the simplex category, through its entries. -/
theorem pi'_comp_powerOp_inverse {A : Type*} [Category* A] {F : Fin n → Aᵒᵖ ⥤ SimplexCategoryᵒᵖ}
    {G : Fin n → A ⥤ SimplexCategory} (h : ∀ j, F j = (G j).op) :
    Functor.pi' F ⋙ (powerOp n).inverse = (Functor.pi' G).op := by
  obtain rfl : F = fun j => (G j).op := funext h
  rfl

/-- Letting one index of a diagram vary is taking a slice. -/
theorem line_diagram (i : Fin n) (k : Fin n → SimplexCategory) :
    (diagram X).line i (fun j => (k j).len) = X.slice i k :=
  congrArg (· ⋙ X) (pi'_comp_powerOp_inverse fun j => by split_ifs <;> rfl)

/-- **n-uple Segal spaces.** Every simplicial space `X_{k₁, …, kᵢ₋₁, •, kᵢ₊₁, …, kₙ}` is a Segal
space. -/
theorem isNUpleSegal_iff : IsNUpleSegal X ↔ ∀ i k, IsSegalSpace ((diagram X).line i k) := by
  refine ⟨fun h i k => ?_, fun h i k => line_diagram X i k ▸ h i _⟩
  have := h i fun j => if h : j = i then ⦋0⦌ else ⦋k ⟨j, h⟩⦌
  rw [← line_diagram] at this
  convert this with j
  rw [dif_neg j.2]

/-- **Essentially constant diagrams.** The constant diagram on `X_{0, …, 0}` is weakly equivalent
to `X` through the degeneracy maps. -/
theorem isEssentiallyConstant_iff : HigherCat.IsEssentiallyConstant X ↔
    (diagram X).IsEssentiallyConstant :=
  ⟨fun h k => h fun i => (k i).unop, fun h k => h fun i => op (k i)⟩

/-- The diagram with a `0` at place `i` depends on the later indices alone. -/
theorem freezeFunctor_op_comp (i : Fin n) (k : Fin n → SimplexCategory) :
    (freezeFunctor i k).op ⋙ X =
      (Functor.pi' fun j : Fin (n - (i + 1)) => Pi.eval (fun _ : Fin n => SimplexCategory)
        ⟨j + (i + 1), by omega⟩).op ⋙ (diagramEquivalence _).inverse.obj
          ((diagram X).tail i fun j => (k ⟨j, j.2.trans i.2⟩).len) := by
  refine (congrArg (· ⋙ X) (pi'_comp_powerOp_inverse (F := fun j => _ ⋙ _ ⋙ _)
    fun j => ?_)).symm
  rcases lt_trichotomy j i with h | rfl | h
  · rw [dif_pos h, if_pos h]
    rfl
  · rw [dif_neg (lt_irrefl _), dif_neg (lt_irrefl _), if_neg (lt_irrefl _), if_pos rfl]
    rfl
  · rw [dif_neg h.not_gt, dif_pos h, if_neg h.not_gt, if_neg h.ne']
    exact congrArg (fun m => (Pi.eval (fun _ : Fin n => SimplexCategory) m).op)
      (Fin.ext (Nat.sub_add_cancel h))

/-- With a `0` at place `i`, being constant in all directions is being constant in the later
ones. -/
theorem isEssentiallyConstant_freezeFunctor_iff (i : Fin n) (k : Fin n → SimplexCategory) :
    HigherCat.IsEssentiallyConstant ((freezeFunctor i k).op ⋙ X) ↔
      ((diagram X).tail i fun j => (k ⟨j, j.2.trans i.2⟩).len).IsEssentiallyConstant := by
  let R : (Fin n → SimplexCategory) ⥤ (Fin (n - (i + 1)) → SimplexCategory) :=
    Functor.pi' fun j => Pi.eval (fun _ : Fin n => SimplexCategory) ⟨j + (i + 1), by omega⟩
  let E : (Fin (n - (i + 1)) → SimplexCategory) ⥤ (Fin n → SimplexCategory) :=
    Functor.pi' fun j => if h : i < j
      then Pi.eval (fun _ => SimplexCategory) ⟨j - (i + 1), by omega⟩
      else (Functor.const _).obj ⦋0⦌
  have hER : E ⋙ R = 𝟭 _ := by
    refine Functor.pi_ext _ _ fun j => ?_
    refine (dif_pos (c := i < ⟨j + (i + 1), by omega⟩) (Fin.lt_def.2 (by simp; omega))).trans ?_
    exact congrArg (Pi.eval fun _ => SimplexCategory) (Fin.ext (Nat.add_sub_cancel ..))
  rw [freezeFunctor_op_comp]
  let Y := (diagramEquivalence.{u} _).inverse.obj
    ((diagram X).tail i fun j => (k ⟨j, j.2.trans i.2⟩).len)
  refine ⟨fun h => (isEssentiallyConstant_iff Y).1 ?_, fun h l => ?_⟩
  · have e : (E ⋙ R).op ⋙ Y = Y := by rw [hER]; rfl
    rw [← e]
    exact fun l => h.isWeakEquivalence_map_op _
  · exact ((isEssentiallyConstant_iff Y).2 h).isWeakEquivalence_map_op _

/-- **n-fold Segal spaces.** They are the n-uple Segal spaces for which each diagram
`X_{k₁, …, kᵢ₋₁, 0, •, …, •}` in `n - i` directions is essentially constant. -/
theorem isNFoldSegal_iff : IsNFoldSegal X ↔
    (∀ i k, IsSegalSpace ((diagram X).line i k)) ∧
      ∀ (i : Fin n) (k : Fin i → ℕ), ((diagram X).tail i k).IsEssentiallyConstant := by
  refine and_congr (isNUpleSegal_iff X) (forall_congr' fun i => ⟨fun h k => ?_, fun h k =>
    (isEssentiallyConstant_freezeFunctor_iff X i k).2 (h _)⟩)
  convert (isEssentiallyConstant_freezeFunctor_iff X i _).1
    (h fun j => if h : j < i then ⦋k ⟨j, h⟩⦌ else ⦋0⦌) with j
  rw [dif_pos (Fin.lt_def.2 j.2)]

/-- Letting one index vary, with the later ones `0`, is taking a slice. -/
theorem lastLine_diagram (i : Fin n) (k : Fin n → SimplexCategory) :
    (diagram X).lastLine i (fun j => (k ⟨j, j.2.trans i.2⟩).len) = X.slice i (zeroAfter i k) := by
  rw [← line_diagram]
  refine congrArg ((diagram X).line i) (funext fun j => ?_)
  rcases lt_or_gt_of_ne j.2 with h | h
  · rw [dif_pos h, zeroAfter, if_neg h.not_gt]
  · rw [dif_neg h.not_gt, zeroAfter, if_pos h]

/-- **Complete n-fold Segal spaces.** They are the n-fold Segal spaces, with Kan complexes as
levels, for which each `X_{k₁, …, kᵢ₋₁, •, 0, …, 0}` is a complete Segal space. -/
theorem isCompleteNFoldSegal_iff : IsCompleteNFoldSegal X ↔
    IsNFoldSegal X ∧ (∀ k, SSet.KanComplex ((diagram X).level k)) ∧
      ∀ (i : Fin n) (k : Fin i → ℕ), IsCompleteSegalSpace ((diagram X).lastLine i k) := by
  refine and_congr_right fun _ => and_congr ⟨fun h k => h _, fun h k => h fun i => (k i).len⟩
    (forall_congr' fun i => ⟨fun h k => ?_, fun h k => lastLine_diagram X i k ▸ h _⟩)
  have := h fun j => if h : j < i then ⦋k ⟨j, h⟩⦌ else ⦋0⦌
  rw [← lastLine_diagram] at this
  convert this with j
  rw [dif_pos (Fin.lt_def.2 j.2)]

/-- **Objects.** They are the maps from the point, the constant diagram on the `0`-simplex. -/
noncomputable def objEquiv : X.Obj ≃ (NUpleSimplicialSpace.const n Δ[0] ⟶ X) where
  toFun x :=
    { app k := SSet.yonedaEquiv.symm x ≫ X.map (toZero k.unop).op
      naturality k l f := by
        rw [Category.assoc, ← X.map_comp]
        exact (Category.id_comp _).trans (congrArg (fun g => SSet.yonedaEquiv.symm x ≫ X.map g)
          (Quiver.Hom.unop_inj (funext fun i => SimplexCategory.isTerminalZero.hom_ext _ _))) }
  invFun f := SSet.yonedaEquiv (f.app (op (zeroIndex n)))
  left_inv x := by
    have h : toZero (zeroIndex n) = 𝟙 _ :=
      funext fun i => SimplexCategory.isTerminalZero.hom_ext _ _
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm x ≫ X.map (toZero (zeroIndex n)).op) = x
    rw [h, op_id, X.map_id, Category.comp_id, Equiv.apply_symm_apply]
  right_inv f := by
    ext k : 2
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) ≫ _ = _
    rw [Equiv.symm_apply_apply, ← f.naturality (toZero k.unop).op]
    exact Category.id_comp _

end Checks.UpleSpaces
