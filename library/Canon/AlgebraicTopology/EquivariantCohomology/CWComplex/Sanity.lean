import Canon.AlgebraicTopology.EquivariantCohomology.CWComplex
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Tests for the vertices of an equivariant cell complex

The vertices are the points of the `0`-skeleton. In the `G`-CW complex with one free cell
`G × D⁰`, `G` of order two, the two points are exchanged by the group, and both are vertices.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra TopCat Action

namespace ComplementaryLemmas.CWComplexSanity

section General

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {X : Action TopCat.{u} G} (c : OrdinaryCWComplex X)

/-- Every point of the `0`-skeleton lies in a cell of dimension `0`. -/
theorem exists_cell (y : (c.cells.F.obj 1).V) :
    ∃ (k : (c.cells.attachCells 0 (not_isMax 0)).ι),
      y ∈ Set.range (TopCat.Hom.hom ((c.cells.attachCells 0 (not_isMax 0)).cell k).hom) := by
  let a := c.cells.attachCells 0 (not_isMax 0)
  let P : (c.cells.F.obj 1).V → Prop := fun y =>
    ∃ k : a.ι, y ∈ Set.range (TopCat.Hom.hom (a.cell k).hom)
  have hP (g : G) (y : (c.cells.F.obj 1).V) (h : P y) :
      P (TopCat.Hom.hom ((c.cells.F.obj 1).ρ g) y) := by
    obtain ⟨k, b, rfl⟩ := h
    exact ⟨k, _, DFunLike.congr_fun (congrArg TopCat.Hom.hom ((a.cell k).comm g)) b⟩
  have hP' (g : G) (y : (c.cells.F.obj 1).V) :
      P (TopCat.Hom.hom ((c.cells.F.obj 1).ρ g) y) ↔ P y := by
    refine ⟨fun h => ?_, hP g y⟩
    have h' := hP g⁻¹ _ h
    have e : TopCat.Hom.hom ((c.cells.F.obj 1).ρ g⁻¹)
        (TopCat.Hom.hom ((c.cells.F.obj 1).ρ g) y) = y := by
      have := congrArg (fun f => TopCat.Hom.hom f y) ((c.cells.F.obj 1).ρ.map_mul g⁻¹ g)
      rw [inv_mul_cancel, map_one] at this
      exact this.symm
    rwa [e] at h'
  let W : TopCat.{u} := TopCat.trivial.obj (ULift.{u} Prop)
  let φ : c.cells.F.obj 1 ⟶ Action.trivial G W :=
    { hom := TopCat.adj₂.homEquiv _ _ (TypeCat.ofHom fun y => ULift.up (P y))
      comm := fun g => TopCat.ext fun y => ULift.ext _ _ (propext (hP' g y)) }
  let ψ : c.cells.F.obj 1 ⟶ Action.trivial G W :=
    { hom := TopCat.adj₂.homEquiv _ _ (TypeCat.ofHom fun _ => ULift.up True)
      comm := fun _ => rfl }
  have h : φ = ψ := a.hom_ext
    ((initialIsInitial.ofIso c.cells.isoBot.symm).hom_ext _ _) fun k =>
      Action.Hom.ext (TopCat.ext fun b => ULift.ext _ _ (eq_true ⟨k, b, rfl⟩))
  have h' := congrArg (fun f : c.cells.F.obj 1 ⟶ Action.trivial G W =>
    (TopCat.Hom.hom f.hom y).down) h
  exact of_eq_true h'

/-- **The vertices are the points of the `0`-skeleton.** -/
theorem isVertex_iff (x : X.V) : c.IsVertex x ↔ x ∈ c.skeletonSet 0 := by
  constructor
  · rintro ⟨⟨j, hj, k⟩, h0, b, rfl⟩
    obtain rfl : j = 0 := h0
    exact ⟨TopCat.Hom.hom ((c.cells.attachCells 0 hj).cell k).hom b, rfl⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨k, b, rfl⟩ := exists_cell c y
    exact ⟨⟨0, not_isMax 0, k⟩, rfl, b, rfl⟩

end General

section FreeCell

/-- The trivial subgroup of the group of order two. -/
def trivialSubgroup : ClosedSubgroup ℤˣ := ⟨⊥, isClosed_discrete _⟩

/-- The boundary `G × ∂D⁰` of the free cell, the empty space. -/
abbrev freeBoundary : Action TopCat.{0} ℤˣ :=
  orbit ℤˣ (trivialSubgroup : Subgroup ℤˣ) ⊗ trivial ℤˣ (diskBoundary.{0} 0)

/-- The free cell `G × D⁰`, two points exchanged by the group. -/
abbrev freeCell : Action TopCat.{0} ℤˣ :=
  orbit ℤˣ (trivialSubgroup : Subgroup ℤˣ) ⊗ trivial ℤˣ (disk.{0} 0)

/-- The inclusion `G × ∂D⁰ ⟶ G × D⁰`. -/
abbrev freeInclusion : freeBoundary ⟶ freeCell :=
  orbitCellInclusion (trivialSubgroup : Subgroup ℤˣ) 0

theorem isEmpty_freeBoundary : IsEmpty freeBoundary.V := by
  constructor
  intro x
  obtain ⟨y, hy⟩ :=
    TopCat.Hom.hom (SemiCartesianMonoidalCategory.snd _ _ : _ ⟶ diskBoundary.{0} 0) x
  have h : y = 0 := Subsingleton.elim _ _
  subst h
  simp at hy

/-- The empty space is initial. -/
def isInitialFreeBoundary : IsInitial freeBoundary := by
  have := isEmpty_freeBoundary
  exact IsInitial.ofUniqueHom
    (fun Y => ⟨TopCat.ofHom ⟨fun x => (isEmpty_freeBoundary.false x).elim,
      continuous_of_const fun x => (isEmpty_freeBoundary.false x).elim⟩,
      fun g => TopCat.ext fun x => (isEmpty_freeBoundary.false x).elim⟩)
    fun Y m => Action.Hom.ext (TopCat.ext fun x => (isEmpty_freeBoundary.false x).elim)

/-- The filtration with one step. -/
def filtrationObj : ℕ → Action TopCat.{0} ℤˣ
  | 0 => freeBoundary
  | _ + 1 => freeCell

/-- The steps of the filtration. -/
def filtrationStep : ∀ n, filtrationObj n ⟶ filtrationObj (n + 1)
  | 0 => freeInclusion
  | _ + 1 => 𝟙 freeCell

/-- The filtration as a functor. -/
def filtration : ℕ ⥤ Action TopCat.{0} ℤˣ := Functor.ofSequence filtrationStep

/-- The maps of the filtration to the cell. -/
def filtrationTo : ∀ n, filtrationObj n ⟶ freeCell
  | 0 => freeInclusion
  | _ + 1 => 𝟙 freeCell

/-- The cone of the filtration over the cell. -/
def filtrationIncl : filtration ⟶ (Functor.const ℕ).obj freeCell :=
  NatTrans.ofSequence (app := filtrationTo) fun n => by
    change (Functor.ofSequence filtrationStep).map _ ≫ _ = _
    rw [Functor.ofSequence_map_homOfLE_succ]
    cases n <;> rfl

theorem filtrationTo_comp (s : Cocone filtration) :
    ∀ n, filtrationTo n ≫ (s.ι.app 1 : freeCell ⟶ s.pt) = s.ι.app n := by
  have hs : ∀ n, filtrationStep n ≫ s.ι.app (n + 1) = s.ι.app n := fun n => by
    rw [← s.w (homOfLE (Nat.le_add_right n 1))]
    congr 1
    exact (Functor.ofSequence_map_homOfLE_succ filtrationStep n).symm
  intro n
  induction n with
  | zero => exact hs 0
  | succ n ih =>
    cases n with
    | zero => exact Category.id_comp _
    | succ n => exact ih.trans ((hs (n + 1)).symm.trans (Category.id_comp _))

/-- The `G`-CW structure of `G × D⁰` with one free cell of dimension `0`. -/
def freeComplex : OrdinaryCWComplex freeCell where
  cells :=
    { F := filtration
      isoBot := isInitialFreeBoundary.uniqueUpToIso initialIsInitial
      incl := filtrationIncl
      isColimit :=
        { desc := fun s => s.ι.app 1
          fac := fun s n => filtrationTo_comp s n
          uniq := fun s m h => (Category.id_comp m).symm.trans (h 1) }
      fac := initialIsInitial.hom_ext _ _
      attachCells := fun j _ => match j with
        | 0 =>
          { ι := PUnit
            π := fun _ => trivialSubgroup
            cofan₁ := Cofan.mk freeBoundary fun _ => 𝟙 _
            cofan₂ := Cofan.mk freeCell fun _ => 𝟙 _
            isColimit₁ := Cofan.IsColimit.mk _ (fun s => s.inj ⟨⟩) (fun s _ => Category.id_comp _)
              (fun s m h => (Category.id_comp m).symm.trans (h ⟨⟩))
            isColimit₂ := Cofan.IsColimit.mk _ (fun s => s.inj ⟨⟩) (fun s _ => Category.id_comp _)
              (fun s m h => (Category.id_comp m).symm.trans (h ⟨⟩))
            m := freeInclusion
            hm := fun _ => (Category.id_comp _).trans (Category.comp_id _).symm
            g₁ := 𝟙 freeBoundary
            g₂ := 𝟙 freeCell
            isPushout := by
              rw [show filtration.map (homOfLE (Order.le_succ 0)) = freeInclusion from
                Functor.ofSequence_map_homOfLE_succ filtrationStep 0]
              exact @IsPushout.of_horiz_isIso _ _ _ _ _ _ _ _ _ _ (IsIso.id freeBoundary)
                (IsIso.id freeCell) ⟨(Category.id_comp _).trans (Category.comp_id _).symm⟩ }
        | n + 1 =>
          { ι := PEmpty
            π := fun i => i.elim
            cofan₁ := Cofan.mk freeBoundary fun i => i.elim
            cofan₂ := Cofan.mk freeBoundary fun i => i.elim
            isColimit₁ := Cofan.IsColimit.mk _ (fun s => isInitialFreeBoundary.to _)
              (fun s i => i.elim) (fun s m h => isInitialFreeBoundary.hom_ext _ _)
            isColimit₂ := Cofan.IsColimit.mk _ (fun s => isInitialFreeBoundary.to _)
              (fun s i => i.elim) (fun s m h => isInitialFreeBoundary.hom_ext _ _)
            m := 𝟙 freeBoundary
            hm := fun i => i.elim
            g₁ := isInitialFreeBoundary.to _
            g₂ := isInitialFreeBoundary.to _
            isPushout := by
              rw [show filtration.map (homOfLE (Order.le_succ (n + 1))) = 𝟙 freeCell from
                Functor.ofSequence_map_homOfLE_succ filtrationStep (n + 1)]
              exact @IsPushout.of_vert_isIso _ _ _ _ _ _ _ _ _ _ (IsIso.id freeBoundary)
                (IsIso.id freeCell) ⟨isInitialFreeBoundary.hom_ext _ _⟩ } }
  continuous_action := continuous_prod_of_discrete_left.2 fun g =>
    (TopCat.Hom.hom (freeCell.ρ g)).continuous

/-- Both points of a free cell of dimension `0` are vertices, although the group moves them. -/
theorem freeComplex_isVertex (x : freeCell.V) : freeComplex.IsVertex x :=
  (isVertex_iff freeComplex x).2 ⟨x, rfl⟩

/-- The element `-1` of the group moves every point of the free cell. -/
theorem freeCell_moves (x : freeCell.V) : TopCat.Hom.hom (freeCell.ρ (-1)) x ≠ x := by
  intro h
  let p : freeCell.V ⟶ (orbit ℤˣ (trivialSubgroup : Subgroup ℤˣ)).V :=
    SemiCartesianMonoidalCategory.fst _ _
  have hc : freeCell.ρ (-1) ≫ p = p ≫ (orbit ℤˣ (trivialSubgroup : Subgroup ℤˣ)).ρ (-1) :=
    CartesianMonoidalCategory.tensorHom_fst _ _
  have h1 := DFunLike.congr_fun (congrArg TopCat.Hom.hom hc) x
  let q : ℤˣ ⧸ (trivialSubgroup : Subgroup ℤˣ) := TopCat.Hom.hom p x
  have h2 : (-1 : ℤˣ) • q = q := h1.symm.trans (congrArg (TopCat.Hom.hom p) h)
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective q
  rw [← hg] at h2
  have h3 : ((-1 : ℤˣ) * g)⁻¹ * g = 1 := Subgroup.mem_bot.1 (QuotientGroup.eq.1 h2)
  clear h2 hg
  revert g
  decide

end FreeCell

end ComplementaryLemmas.CWComplexSanity

end
