/-
The transport of boundaries along the columns of members with rows of curves.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Edges
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.EdgePaths
import Canon.FusionFieldTheory.Proofs.Extension.ColumnTransport
import Canon.FusionFieldTheory.Proofs.Extension.PinnedMembers
import Canon.FusionFieldTheory.Proofs.Extension.RowValuationPath

/-!
# Transport of boundaries along pinned columns

Let members in two directions have curves as their rows, their values at those rows being those of
a theory of curves, and let their columns be constant in the second direction up to weak
equivalence. Then pinned members form Kan complexes, the boundaries at their vertices are
transported along their columns, and this transport is multiplicative.

## Main definitions

* `FusionFieldTheory.Extension.RowMembers`: members with curves as rows.
* `FusionFieldTheory.Extension.RowMembers.Pins`: members with a pinned value.
* `FusionFieldTheory.Extension.RowMembers.pinMap`: faces of pinned members.

## Main results

* `FusionFieldTheory.Extension.RowMembers.isWeakEquivalence_pinMap`: degenerate columns.
* `FusionFieldTheory.Extension.RowMembers.exists_boundary`: boundaries at pinned vertices.
* `FusionFieldTheory.Extension.RowMembers.exists_transport`: their transport along columns.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat
  HigherCat.Bridge HomotopicalAlgebra SSet.modelCategoryQuillen
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels join joinIndex inRight lineIndex lineMap)
open FusionFieldTheory.CircleValue (cellMap)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

variable {F : Local.Diagram 1} {M : Local.Diagram 2}

/-- Degenerate columns of values are weakly equivalent to their vertices. -/
theorem isWeakEquivalence_degenerateColumn (hF : Canon.IsInjectivelyFibrant M)
    (hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)) (m b : ℕ) :
    HigherCat.IsWeakEquivalence
      ((labelCells M m _⦋0⦌).map (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0).op) := by
  let i := SimplexCategory.const ⦋0⦌ ⦋b⦌ 0
  have h := rlp_map_column hF hM (m := m) i
    (Function.injective_of_subsingleton (α := Fin 1) _)
  refine IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_of_rlp (fun {A A'} j _ => h j ‹Mono j›) :
      HigherCat.IsWeakEquivalence ((labelCells M m _⦋0⦌).map i.op)) ?_
  rw [← Functor.map_comp, ← op_comp, Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) (i ≫ _) (𝟙 _), op_id,
    CategoryTheory.Functor.map_id]
  exact isWeakEquivalence_id _

/-- Members in two directions with curves as their rows, their values there being those of the
curves, constant along their columns up to weak equivalence. -/
structure RowMembers (φ : forgetLast ⋙ F ⟶ M) (m : ℕ) where
  /-- The members. -/
  members : Local.Diagram 2
  /-- Their values. -/
  value : members ⟶ M
  /-- The curves of the rows. -/
  slice (a : ℕ) : members.obj (Local.Index.mk m (cellIndex a 0)) ⟶ F.obj (lineIndex m ⦋a⦌)
  /-- The curves of faces of rows are the faces of the curves. -/
  slice_map {a a' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) :
    members.map (cellMap m θ (𝟙 ⦋0⦌)) ≫ slice a' = slice a ≫ F.map (lineMap m θ)
  /-- The values at rows are those of the curves. -/
  value_row (a : ℕ) : value.app _ = slice a ≫ curveCells φ m a 0
  /-- Members are Kan complexes. -/
  kanComplex (a b : ℕ) : SSet.KanComplex (members.obj (Local.Index.mk m (cellIndex a b)))
  /-- Columns are degenerate up to weak equivalence. -/
  isWeakEquivalence_column (b : ℕ) : HigherCat.IsWeakEquivalence
    (members.map (cellMap m (𝟙 ⦋0⦌) (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0)))

/-- An equation between composites holds for morphisms with the same arrows. -/
theorem comp_eq_comp_of_arrow {Z : SimplicialObject SSet.{0}} {hZ : IsSegalSpace Z}
    {p q r s p' q' r' s' : HoPoint hZ} {f : p ⟶ q} {g : q ⟶ s} {h : p ⟶ r} {k : r ⟶ s}
    {f' : p' ⟶ q'} {g' : q' ⟶ s'} {h' : p' ⟶ r'} {k' : r' ⟶ s'} (e : f ≫ g = h ≫ k)
    (hf : HoPoint.arrow f = HoPoint.arrow f') (hg : HoPoint.arrow g = HoPoint.arrow g')
    (hh : HoPoint.arrow h = HoPoint.arrow h') (hk : HoPoint.arrow k = HoPoint.arrow k') :
    f' ≫ g' = h' ≫ k' := by
  obtain ⟨p⟩ := p
  obtain ⟨q⟩ := q
  obtain ⟨r⟩ := r
  obtain ⟨s⟩ := s
  obtain ⟨p'⟩ := p'
  obtain ⟨q'⟩ := q'
  obtain ⟨r'⟩ := r'
  obtain ⟨s'⟩ := s'
  obtain rfl : p = p' := congrArg Sigma.fst hf
  obtain rfl : q = q' := congrArg (fun w : HoArrow Z ↦ w.tgt) hf
  obtain rfl : r = r' := congrArg (fun w : HoArrow Z ↦ w.tgt) hh
  obtain rfl : s = s' := congrArg (fun w : HoArrow Z ↦ w.tgt) hk
  rw [← HoPoint.arrow_injective hf, ← HoPoint.arrow_injective hg, ← HoPoint.arrow_injective hh,
    ← HoPoint.arrow_injective hk]
  exact e

namespace RowMembers

variable {φ : forgetLast ⋙ F ⟶ M} {m : ℕ} (D : RowMembers φ m) {a b a' b' a'' b'' : ℕ}

attribute [local instance] RowMembers.kanComplex

/-- Members with a pinned value. -/
abbrev Pins (a b : ℕ) : SSet.{0} :=
  pullback (((pinnedι (labelCells M m)).app (op ⦋a⦌)).app (op ⦋b⦌))
    (D.value.app (Local.Index.mk m (cellIndex a b)))

/-- Pinned members form a Kan complex. -/
theorem kanComplex_pins (hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)) (a b : ℕ) :
    SSet.KanComplex (D.Pins a b) :=
  have := D.kanComplex a b
  have := (isSegalSpace_pinned_row (isSegalSpace_cells_row hM m) (op ⦋a⦌)).kanComplex_obj (op ⦋b⦌)
  have := fibration_pinnedι_app (isSegalSpace_cells_row hM m) (op ⦋a⦌) (op ⦋b⦌)
  kanComplex_pullback

/-- The faces of cells of labels in both directions. -/
theorem labelCells_map (θ : ⦋a'⦌ ⟶ ⦋a⦌) (θ' : ⦋b'⦌ ⟶ ⦋b⦌) :
    ((labelCells M m).map θ.op).app (op ⦋b⦌) ≫ (labelCells M m _⦋a'⦌).map θ'.op =
      M.map (cellMap m θ θ') := by
  refine Eq.trans (show _ = M.map (cellMap m θ (𝟙 ⦋b⦌)) ≫ M.map (cellMap m (𝟙 ⦋a'⦌) θ') from rfl) ?_
  rw [← M.map_comp, cellMap_comp, Category.id_comp, Category.comp_id]

/-- A face of pinned members. -/
def pinMap (θ : ⦋a'⦌ ⟶ ⦋a⦌) (θ' : ⦋b'⦌ ⟶ ⦋b⦌) : D.Pins a b ⟶ D.Pins a' b' :=
  pullback.map _ _ _ _
    (((pinned (labelCells M m)).map θ.op).app (op ⦋b⦌) ≫
      (pinned (labelCells M m) _⦋a'⦌).map θ'.op)
    (D.members.map (cellMap m θ θ')) (M.map (cellMap m θ θ'))
    (by
      rw [← labelCells_map θ θ', Category.assoc, ((pinnedι _).app (op ⦋a'⦌)).naturality,
        ← Category.assoc, ← NatTrans.comp_app, ← (pinnedι (labelCells M m)).naturality,
        NatTrans.comp_app, Category.assoc])
    (D.value.naturality _).symm

theorem pinMap_fst (θ : ⦋a'⦌ ⟶ ⦋a⦌) (θ' : ⦋b'⦌ ⟶ ⦋b⦌) :
    D.pinMap θ θ' ≫ pullback.fst _ _ = pullback.fst _ _ ≫
      ((pinned (labelCells M m)).map θ.op).app (op ⦋b⦌) ≫
        (pinned (labelCells M m) _⦋a'⦌).map θ'.op :=
  pullback.lift_fst _ _ _

theorem pinMap_snd (θ : ⦋a'⦌ ⟶ ⦋a⦌) (θ' : ⦋b'⦌ ⟶ ⦋b⦌) :
    D.pinMap θ θ' ≫ pullback.snd _ _ = pullback.snd _ _ ≫ D.members.map (cellMap m θ θ') :=
  pullback.lift_snd _ _ _

/-- Faces of faces of pinned members. -/
theorem pinMap_comp (θ : ⦋a'⦌ ⟶ ⦋a⦌) (θ' : ⦋b'⦌ ⟶ ⦋b⦌) (ψ : ⦋a''⦌ ⟶ ⦋a'⦌)
    (ψ' : ⦋b''⦌ ⟶ ⦋b'⦌) :
    D.pinMap θ θ' ≫ D.pinMap ψ ψ' = D.pinMap (ψ ≫ θ) (ψ' ≫ θ') := by
  apply pullback.hom_ext
  · rw [Category.assoc, pinMap_fst, ← Category.assoc, pinMap_fst, pinMap_fst, Category.assoc,
      Category.assoc, op_comp, op_comp, Functor.map_comp, Functor.map_comp, NatTrans.comp_app,
      Category.assoc]
    rw [← Category.assoc ((pinned (labelCells M m) _⦋a'⦌).map θ'.op),
      ((pinned (labelCells M m)).map ψ.op).naturality]
    simp only [Category.assoc]
  · rw [Category.assoc, pinMap_snd, ← Category.assoc, pinMap_snd, pinMap_snd, Category.assoc,
      ← Functor.map_comp, cellMap_comp]

/-- The identity face of pinned members. -/
theorem pinMap_id : D.pinMap (𝟙 ⦋a⦌) (𝟙 ⦋b⦌) = 𝟙 _ := by
  have e : cellMap m (𝟙 ⦋a⦌) (𝟙 ⦋b⦌) = 𝟙 _ := by
    refine Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
    fin_cases i <;> rfl
  apply pullback.hom_ext
  · rw [pinMap_fst, op_id, op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
    simp
  · rw [pinMap_snd, e, D.members.map_id]
    simp

/-- The degeneracy of pinned columns is a weak equivalence. -/
theorem isWeakEquivalence_pinMap (hF : Canon.IsInjectivelyFibrant M)
    (hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)) (b : ℕ) :
    HigherCat.IsWeakEquivalence
      (D.pinMap (𝟙 ⦋0⦌) (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0)) := by
  let Y := labelCells M m
  let c := SimplexCategory.const ⦋b⦌ ⦋0⦌ 0
  have hY : HigherCat.IsWeakEquivalence ((Y _⦋0⦌).map c.op) :=
    isWeakEquivalence_degenerateColumn hF hM m b
  have hs : D.value.app (Local.Index.mk m (cellIndex 0 0)) ≫ (Y _⦋0⦌).map c.op =
      D.members.map (cellMap m (𝟙 ⦋0⦌) c) ≫ D.value.app (Local.Index.mk m (cellIndex 0 b)) :=
    (D.value.naturality _).symm
  have e : D.pinMap (𝟙 ⦋0⦌) c = pinnedDegeneracy hs := by
    apply pullback.hom_ext
    · rw [pinMap_fst, op_id, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
      exact (pullback.lift_fst _ _ _).symm
    · rw [pinMap_snd]
      exact (pullback.lift_snd _ _ _).symm
  exact e ▸ isWeakEquivalence_pinnedColumns (isSegalSpace_cells_row hM m)
    (D.isWeakEquivalence_column b) hY hs

/-- The curve of a pinned member over one level. -/
abbrev curve (a : ℕ) : D.Pins a 0 ⟶ F.obj (lineIndex m ⦋a⦌) :=
  pullback.snd _ _ ≫ D.slice a

/-- The pinned value of a member over one level lies over the values of its curve. -/
theorem fst_pinnedι (a : ℕ) :
    pullback.fst _ _ ≫ ((pinnedι (labelCells M m)).app (op ⦋a⦌)).app (op ⦋0⦌) =
      D.curve a ≫ curveCells φ m a 0 := by
  rw [Category.assoc, ← D.value_row]
  exact pullback.condition

section Boundary

variable {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ M.obj (Local.Index.mk m (cellIndex 0 0))}
  {u : levelPoint (pinned (labelCells M m)) 0}
  (hW : IsStrictBoundary φ W m h₀) (hu : imageAt (pinnedι _) u = headValue h₀ 0)

/-- The boundaries at pinned vertices. -/
def boundary : D.Pins 0 0 ⟶ (pinned (labelCells M m) _⦋1⦌) _⦋0⦌ :=
  (exists_boundaryMap hW hu (D.curve 0) (pullback.fst _ _) (D.fst_pinnedι 0)).choose

theorem isPinnedBox_boundary (n : ℕ) (z : (D.Pins 0 0) _⦋n⦌) :
    IsPinnedBox W (a := 0) (b := 0) (n := n) ((D.boundary hW hu).app (op ⦋n⦌) z)
      (cutsAt (SimplexCategory.σ (0 : Fin 1)) ((D.curve 0).app (op ⦋n⦌) z))
      ![(SSet.const u : D.Pins 0 0 ⟶ _).app (op ⦋n⦌) z,
        (pullback.fst _ _ : D.Pins 0 0 ⟶ _).app (op ⦋n⦌) z] :=
  (exists_boundaryMap hW hu (D.curve 0) (pullback.fst _ _)
    (D.fst_pinnedι 0)).choose_spec n z

/-- The paths of pinned members. -/
theorem isSegalSpace_pins (hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)) (a b : ℕ) :
    IsSegalSpace (constSimplicialSpace (D.Pins a b)) :=
  have := D.kanComplex_pins hM a b
  isSegalSpace_const _

/-- A boundary at a pinned vertex is its value. -/
theorem boundary_eq_of_isBoundary {z : (D.Pins 0 0) _⦋0⦌}
    {E : levelPoint (pinned (labelCells M m)) 1}
    (h : IsBoundary W u ((D.curve 0).app (op ⦋0⦌) z)
      ((pullback.fst _ _ : D.Pins 0 0 ⟶ _).app (op ⦋0⦌) z) E) :
    (D.boundary hW hu).app (op ⦋0⦌) z = E := by
  refine IsPinnedBox.unique (D.isPinnedBox_boundary hW hu 0 z) ?_
  rw [show (SSet.const u : D.Pins 0 0 ⟶ _).app (op ⦋0⦌) z = u from
    (congrArg (fun θ : ⦋0⦌ ⟶ ⦋0⦌ ↦ ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌).map θ.op u)
      (Subsingleton.elim _ (𝟙 _))).trans (by rw [op_id, CategoryTheory.Functor.map_id]; rfl)]
  exact h

/-- A path of boundaries at a path of pinned vertices is its value. -/
theorem boundary_eq_of_isBoundaryPath {z : (D.Pins 0 0) _⦋1⦌}
    {E : ((pinned (labelCells M m) _⦋1⦌) _⦋0⦌) _⦋1⦌}
    (h : IsBoundaryPath W u ((D.curve 0).app (op ⦋1⦌) z)
      ((pullback.fst _ _ : D.Pins 0 0 ⟶ _).app (op ⦋1⦌) z) E) :
    (D.boundary hW hu).app (op ⦋1⦌) z = E := by
  refine IsPinnedBox.unique (D.isPinnedBox_boundary hW hu 1 z) ?_
  rw [show (SSet.const u : D.Pins 0 0 ⟶ _).app (op ⦋1⦌) z = stillPin u from
    congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ ↦ ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌).map θ.op u)
      (Subsingleton.elim _ _)]
  exact h

variable (hM : IsSymmetricMonoidalComplete (Functor.curry.obj M))

/-- The boundaries at an end of pinned columns, as a functor of their paths. -/
abbrev endBoundary {b : ℕ} (j : Fin (b + 1)) :
    HoPoint (D.isSegalSpace_pins hM 0 b) ⥤ HoPoint ((isMarked_label hM m).isPinned.segal 1) :=
  pathMap ((isMarked_label hM m).isPinned.segal 1) (D.isSegalSpace_pins hM 0 b)
    (D.pinMap (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋b⦌ j) ≫ D.boundary hW hu)

/-- Degenerate columns have their vertex at both ends. -/
theorem const_comp_pinMap {b : ℕ} (j : Fin (b + 1)) :
    D.pinMap (𝟙 ⦋0⦌) (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0) ≫
      D.pinMap (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋b⦌ j) = 𝟙 _ := by
  rw [pinMap_comp, Category.comp_id, Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) (_ ≫ _) (𝟙 _), pinMap_id]

/-- **The transport of boundaries along columns.** The boundaries at the two ends of pinned
columns are isomorphic naturally along paths, by identities on degenerate columns. -/
theorem exists_transport (hF : Canon.IsInjectivelyFibrant M) :
    ∃ ω : D.endBoundary hW hu hM (b := 1) 0 ≅ D.endBoundary hW hu hM (b := 1) 1,
      ∀ x, ∃ e, ω.hom.app ((HoPoint.map (hZ := D.isSegalSpace_pins hM 0 0)
        (hZ' := D.isSegalSpace_pins hM 0 1) (constSpaceMap (D.pinMap (𝟙 ⦋0⦌)
          (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)))).obj x) = eqToHom e :=
  have := D.kanComplex_pins hM 0 0
  have := D.kanComplex_pins hM 0 1
  exists_columnTransport (D.isWeakEquivalence_pinMap hF hM 1) (D.const_comp_pinMap 0)
    (D.const_comp_pinMap 1) _

/-- The transport of boundaries along columns. -/
def transport (hF : Canon.IsInjectivelyFibrant M) :
    D.endBoundary hW hu hM (b := 1) 0 ≅ D.endBoundary hW hu hM (b := 1) 1 :=
  (D.exists_transport hW hu hM hF).choose

theorem transport_degenerate (hF : Canon.IsInjectivelyFibrant M)
    (x : HoPoint (D.isSegalSpace_pins hM 0 0)) :
    ∃ e, (D.transport hW hu hM hF).hom.app ((HoPoint.map (hZ := D.isSegalSpace_pins hM 0 0)
      (hZ' := D.isSegalSpace_pins hM 0 1) (constSpaceMap (D.pinMap (𝟙 ⦋0⦌)
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)))).obj x) = eqToHom e :=
  (D.exists_transport hW hu hM hF).choose_spec x

/-- An end of a pinned row, as a functor of paths. -/
abbrev rowEnd (v : Fin 2) :
    HoPoint (D.isSegalSpace_pins hM 1 0) ⥤ HoPoint ((isMarked_label hM m).isPinned.segal 1) :=
  pathMap ((isMarked_label hM m).isPinned.segal 1) (D.isSegalSpace_pins hM 1 0)
    (D.pinMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋0⦌) ≫ D.boundary hW hu)

/-- The pinned rows, as a functor of paths. -/
abbrev rows :
    HoPoint (D.isSegalSpace_pins hM 1 0) ⥤ HoPoint ((isMarked_label hM m).isPinned.segal 1) :=
  pathMap ((isMarked_label hM m).isPinned.segal 1) (D.isSegalSpace_pins hM 1 0)
    (pullback.fst _ _)

variable {e a' b' : LabelBicat hM m}

/-- **Values along arrows of paths of pinned rows.** -/
theorem exists_value_natural {x y : HoPoint (D.isSegalSpace_pins hM 1 0)} (t : x ⟶ y)
    {Fa Fa' : e ⟶ a'} {R R' : a' ⟶ b'} {Fb Fb' : e ⟶ b'}
    (hR : R.edge = (pullback.fst _ _ : D.Pins 1 0 ⟶ _).app (op ⦋0⦌) x.point)
    (hR' : R'.edge = (pullback.fst _ _ : D.Pins 1 0 ⟶ _).app (op ⦋0⦌) y.point)
    {V : Fa ≫ R ⟶ Fb} {V' : Fa' ≫ R' ⟶ Fb'}
    (hV : IsRowValue W u ((D.curve 1).app (op ⦋0⦌) x.point) V)
    (hV' : IsRowValue W u ((D.curve 1).app (op ⦋0⦌) y.point) V') :
    ∃ (wa : Fa ≅ Fa') (η : R ≅ R') (wb : Fb ≅ Fb'),
      HoPoint.arrow (Z := pinned (labelCells M m) _⦋1⦌) (p := Fa.point) (q := Fa'.point) wa.hom =
        HoPoint.arrow (Z := pinned (labelCells M m) _⦋1⦌) ((D.rowEnd hW hu hM 0).map t) ∧
      HoPoint.arrow (p := Fb.point) (q := Fb'.point) wb.hom =
        HoPoint.arrow ((D.rowEnd hW hu hM 1).map t) ∧
      HoPoint.arrow (p := R.point) (q := R'.point) η.hom =
        HoPoint.arrow ((D.rows hM).map t) ∧
      V ≫ wb.hom = wa.hom ▷ R ≫ Fa' ◁ η.hom ≫ V' := by
  have := D.kanComplex_pins hM 1 0
  obtain ⟨P, hP₀, hP₁, hP⟩ := exists_pathArrow_eq (HoPoint.arrow t)
  obtain ⟨z, rfl⟩ := SSet.yonedaEquiv.symm.surjective P
  have inj : ∀ {c c' : (D.Pins 1 0) _⦋0⦌},
      (SSet.const c : Δ[0] ⟶ D.Pins 1 0) = SSet.const c' → c = c' := fun h ↦
    ((SSet.yonedaEquiv_const _).symm.trans (congrArg SSet.yonedaEquiv h)).trans
      (SSet.yonedaEquiv_const _)
  rw [intervalVertex, ← SSet.stdSimplex.δ_one_eq_const,
    SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero] at hP₀
  rw [intervalVertex, ← SSet.stdSimplex.δ_zero_eq_const,
    SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero] at hP₁
  replace hP₀ : (D.Pins 1 0).δ 1 z = x.point := inj hP₀
  replace hP₁ : (D.Pins 1 0).δ 0 z = y.point := inj hP₁
  let Γ := (pullback.fst _ _ : D.Pins 1 0 ⟶ _).app (op ⦋1⦌) z
  let κ₁ := (D.curve 1).app (op ⦋1⦌) z
  obtain ⟨wa, η, wb, ⟨E₀, hE₀, ha⟩, ⟨E₁, hE₁, hb⟩, hη, h⟩ := IsRowValue.path hW hu
    (κ₁ := κ₁) ((SSet.δ_naturality_apply _ 1 z).symm.trans (congrArg _ hP₀))
    ((SSet.δ_naturality_apply _ 0 z).symm.trans (congrArg _ hP₁)) Γ
    (congrArg (fun k ↦ k.app (op ⦋1⦌) z) (D.fst_pinnedι 1))
    (((SSet.δ_naturality_apply _ 1 z).symm.trans (congrArg _ hP₀)).trans hR.symm)
    (((SSet.δ_naturality_apply _ 0 z).symm.trans (congrArg _ hP₁)).trans hR'.symm) hV hV'
  have side : ∀ (v : Fin 2) {E : ((pinned (labelCells M m) _⦋1⦌) _⦋0⦌) _⦋1⦌},
      IsBoundaryPath W u (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) κ₁) (columnAt v Γ) E →
      HoPoint.arrow ((D.rowEnd hW hu hM v).map t) =
        (pathArrow (SSet.yonedaEquiv.symm E)).map
          (constMap (pinned (labelCells M m) _⦋1⦌)) := by
    intro v E hE
    refine (arrow_pathMap_map _ t hP.symm).trans (congrArg (fun k ↦ (pathArrow k).map _)
      ((SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm ?_)))
    let z' := (D.pinMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋0⦌)).app (op ⦋1⦌) z
    have hκ : (D.curve 0).app (op ⦋1⦌) z' = cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) κ₁ := by
      refine congrArg (fun k ↦ k.app (op ⦋1⦌) z) (?_ : D.pinMap _ _ ≫ D.curve 0 = D.curve 1 ≫ _)
      rw [← Category.assoc, pinMap_snd, Category.assoc, D.slice_map, Category.assoc]
    have hx : (pullback.fst _ _ : D.Pins 0 0 ⟶ _).app (op ⦋1⦌) z' = columnAt v Γ := by
      refine congrArg (fun k ↦ k.app (op ⦋1⦌) z) (?_ : D.pinMap _ _ ≫ pullback.fst _ _ =
        pullback.fst _ _ ≫ vertexApp (pinned (labelCells M m)) (op ⦋1⦌) (op ⦋0⦌) v)
      rw [pinMap_fst]
      refine congrArg (_ ≫ ·) ?_
      rw [op_id, CategoryTheory.Functor.map_id, Category.comp_id]
    refine D.boundary_eq_of_isBoundaryPath hW hu (z := z') ?_
    rw [hκ, hx]
    exact hE
  refine ⟨wa, η, wb, ha.trans (side 0 hE₀).symm, hb.trans (side 1 hE₁).symm, hη.trans ?_, h⟩
  exact ((arrow_pathMap_map _ t hP.symm).trans (congrArg (fun k ↦ (pathArrow k).map _)
    (SSet.yonedaEquiv_symm_comp _ _))).symm

/-- An end of pinned columns. -/
abbrev colEnd (j : Fin 2) : D.Pins 0 1 ⟶ D.Pins 0 0 :=
  D.pinMap (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)

variable {hF : Canon.IsInjectivelyFibrant M}

/-- An isomorphism of boundaries at the ends of a pinned column which is its transport. -/
def IsTransport (hF : Canon.IsInjectivelyFibrant M) (c : (D.Pins 0 1) _⦋0⦌) {P P' : e ⟶ a'}
    (ω : P ≅ P') : Prop :=
  HoPoint.arrow (p := P.point) (q := P'.point) ω.hom =
    HoPoint.arrow ((D.transport hW hu hM hF).hom.app ⟨c⟩)

/-- **Transports exist.** -/
theorem exists_isTransport (hF : Canon.IsInjectivelyFibrant M) (c : (D.Pins 0 1) _⦋0⦌)
    {P P' : e ⟶ a'}
    (hP : IsBoundary W u ((D.colEnd 0 ≫ D.curve 0).app (op ⦋0⦌) c)
      ((D.colEnd 0 ≫ pullback.fst _ _).app (op ⦋0⦌) c) P.edge)
    (hP' : IsBoundary W u ((D.colEnd 1 ≫ D.curve 0).app (op ⦋0⦌) c)
      ((D.colEnd 1 ≫ pullback.fst _ _).app (op ⦋0⦌) c) P'.edge) :
    ∃ ω : P ≅ P', D.IsTransport hW hu hM hF c ω := by
  obtain ⟨w, hw⟩ := HoPoint.exists_arrow_eq
    (HoPoint.arrow ((D.transport hW hu hM hF).hom.app ⟨c⟩)) (p := P.point) (q := P'.point)
    ((point_pathMap_obj (hZ := (isMarked_label hM m).isPinned.segal 1) _ _).trans
      (D.boundary_eq_of_isBoundary hW hu hP))
    ((point_pathMap_obj (hZ := (isMarked_label hM m).isPinned.segal 1) _ _).trans
      (D.boundary_eq_of_isBoundary hW hu hP'))
  have : IsIso (C := HoPoint ((isMarked_label hM m).isPinned.segal 1)) w := by
    rw [HoPoint.isIso_iff, hw, ← HoPoint.isIso_iff]
    infer_instance
  exact ⟨isoOfCell (asIso w), hw⟩

theorem IsTransport.unique {c : (D.Pins 0 1) _⦋0⦌} {P P' : e ⟶ a'} {ω ω' : P ≅ P'}
    (h : D.IsTransport hW hu hM hF c ω) (h' : D.IsTransport hW hu hM hF c ω') : ω = ω' :=
  Iso.ext (HoPoint.arrow_injective (h.trans h'.symm))

/-- **Transports are natural** along paths of pinned columns. -/
theorem IsTransport.natural {z : (D.Pins 0 1) _⦋1⦌} {P P' Q Q' : e ⟶ a'} {ω : P ≅ Q}
    {ω' : P' ≅ Q'} (h : D.IsTransport hW hu hM hF ((D.Pins 0 1).δ 1 z) ω)
    (h' : D.IsTransport hW hu hM hF ((D.Pins 0 1).δ 0 z) ω') {w : P ≅ P'} {w' : Q ≅ Q'}
    (hw : IsBoundaryIso W u ((D.colEnd 0 ≫ D.curve 0).app (op ⦋1⦌) z)
      ((D.colEnd 0 ≫ pullback.fst _ _).app (op ⦋1⦌) z) w)
    (hw' : IsBoundaryIso W u ((D.colEnd 1 ≫ D.curve 0).app (op ⦋1⦌) z)
      ((D.colEnd 1 ≫ pullback.fst _ _).app (op ⦋1⦌) z) w') :
    w.hom ≫ ω'.hom = ω.hom ≫ w'.hom := by
  obtain ⟨E, hE, he⟩ := hw
  obtain ⟨E', hE', he'⟩ := hw'
  have := D.kanComplex_pins hM 0 1
  have hend : ∀ i : Fin 2,
      pathEnd (SSet.yonedaEquiv.symm z) i = (D.Pins 0 1).δ (Fin.rev i) z := fun i ↦ by
    fin_cases i
    · show SSet.yonedaEquiv (intervalVertex 0 ≫ SSet.yonedaEquiv.symm z) = _
      rw [intervalVertex, ← SSet.stdSimplex.δ_one_eq_const,
        SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
        SSet.yonedaEquiv_const]
      rfl
    · show SSet.yonedaEquiv (intervalVertex 1 ≫ SSet.yonedaEquiv.symm z) = _
      rw [intervalVertex, ← SSet.stdSimplex.δ_zero_eq_const,
        SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
        SSet.yonedaEquiv_const]
      rfl
  obtain ⟨t, ht⟩ := HoPoint.exists_arrow_eq (hZ := D.isSegalSpace_pins hM 0 1)
    (pathArrow (SSet.yonedaEquiv.symm z)) (p := ⟨(D.Pins 0 1).δ 1 z⟩)
    (q := ⟨(D.Pins 0 1).δ 0 z⟩) (hend 0) (hend 1)
  have side : ∀ (j : Fin 2) {E : ((pinned (labelCells M m) _⦋1⦌) _⦋0⦌) _⦋1⦌},
      IsBoundaryPath W u ((D.colEnd j ≫ D.curve 0).app (op ⦋1⦌) z)
        ((D.colEnd j ≫ pullback.fst _ _).app (op ⦋1⦌) z) E →
      HoPoint.arrow ((D.endBoundary hW hu hM j).map t) =
        (pathArrow (SSet.yonedaEquiv.symm E)).map
          (constMap (pinned (labelCells M m) _⦋1⦌)) := fun j {E} hE ↦
    (arrow_pathMap_map _ t ht).trans (congrArg (fun k ↦ (pathArrow k).map _)
      ((SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm
        (D.boundary_eq_of_isBoundaryPath hW hu hE))))
  exact comp_eq_comp_of_arrow ((D.transport hW hu hM hF).hom.naturality t)
    ((side 0 hE).trans he.symm) h'.symm h.symm ((side 1 hE').trans he'.symm)

/-- **Transports along columns joined to degenerate ones.** The transport carries the path of
boundaries of the lower ends to that of the upper ends. -/
theorem IsTransport.comp_eq {T : SSet.{0}} {hT : IsSegalSpace (constSimplicialSpace T)}
    (col : T ⟶ D.Pins 0 1) {x c : HoPoint hT} (t : x ⟶ c) {x₀ : (D.Pins 0 0) _⦋0⦌}
    (hx : col.app (op ⦋0⦌) x.point =
      (D.pinMap (𝟙 ⦋0⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).app (op ⦋0⦌) x₀)
    {P P' : e ⟶ a'} {ω : P ≅ P'}
    (h : D.IsTransport hW hu hM hF (col.app (op ⦋0⦌) c.point) ω)
    {p : HoPoint ((isMarked_label hM m).isPinned.segal 1)} (g₀ : p ⟶ P.point)
    (g₁ : p ⟶ P'.point)
    (h₀ : HoPoint.arrow g₀ = HoPoint.arrow ((pathMap ((isMarked_label hM m).isPinned.segal 1) hT
      (col ≫ D.colEnd 0 ≫ D.boundary hW hu)).map t))
    (h₁ : HoPoint.arrow g₁ = HoPoint.arrow ((pathMap ((isMarked_label hM m).isPinned.segal 1) hT
      (col ≫ D.colEnd 1 ≫ D.boundary hW hu)).map t)) :
    g₀ ≫ ω.hom = g₁ := by
  let t' := (HoPoint.map (hZ' := D.isSegalSpace_pins hM 0 1) (constSpaceMap col)).map t
  have hmap : ∀ j : Fin 2, HoPoint.arrow ((D.endBoundary hW hu hM j).map t') =
      HoPoint.arrow ((pathMap ((isMarked_label hM m).isPinned.segal 1) hT
        (col ≫ D.colEnd j ≫ D.boundary hW hu)).map t) := fun j ↦ by
    rw [HoPoint.arrow_map, HoPoint.arrow_map, HoPoint.arrow_map, HoArrow.map_map,
      ← Category.assoc, ← Functor.map_comp]
  have key : ∀ y : HoPoint (D.isSegalSpace_pins hM 0 1), y.point =
      (D.pinMap (𝟙 ⦋0⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).app (op ⦋0⦌) x₀ →
      ∃ e, (D.transport hW hu hM hF).hom.app y = eqToHom e := by
    rintro ⟨y⟩ rfl
    exact D.transport_degenerate hW hu hM hF ⟨x₀⟩
  obtain ⟨e, he⟩ := key ((HoPoint.map (hZ' := D.isSegalSpace_pins hM 0 1)
    (constSpaceMap col)).obj x) hx
  have hn := (D.transport hW hu hM hF).hom.naturality t'
  rw [he] at hn
  refine (comp_eq_comp_of_arrow hn ((hmap 0).trans h₀.symm) h.symm (h' := 𝟙 p) ?_
    ((hmap 1).trans h₁.symm)).trans (Category.id_comp _)
  rw [HoPoint.arrow_eqToHom, HoPoint.arrow_id]
  exact congrArg HoArrow.id ((congrArg (fun a : HoArrow _ ↦ a.src) ((hmap 0).trans h₀.symm)))

/-- **The transport of a degenerate column is the identity.** -/
theorem IsTransport.degenerate {x : (D.Pins 0 0) _⦋0⦌} {P : e ⟶ a'} {ω : P ≅ P}
    (h : D.IsTransport hW hu hM hF
      ((D.pinMap (𝟙 ⦋0⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).app (op ⦋0⦌) x) ω) :
    ω = Iso.refl P := by
  obtain ⟨e, he⟩ := D.transport_degenerate hW hu hM hF ⟨x⟩
  refine Iso.ext (HoPoint.arrow_injective (p := P.point) (q := P.point) ?_)
  have h' := h.trans ((congrArg HoPoint.arrow he).trans (HoPoint.arrow_eqToHom e))
  exact h'.trans (congrArg HoArrow.id (congrArg (fun a : HoArrow _ ↦ a.src) h').symm)

/-- **Transports compose**: the transport of the long side of a column of two intervals is the
composite of those of its parts. -/
theorem IsTransport.comp {c : (D.Pins 0 2) _⦋0⦌} {P₀ P₁ P₂ : e ⟶ a'} {ω₀ : P₀ ≅ P₁}
    {ω₁ : P₁ ≅ P₂} {ω₂ : P₀ ≅ P₂}
    (h₀ : D.IsTransport hW hu hM hF
      ((D.pinMap (𝟙 ⦋0⦌) (SimplexCategory.δ (2 : Fin 3))).app (op ⦋0⦌) c) ω₀)
    (h₁ : D.IsTransport hW hu hM hF
      ((D.pinMap (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 3))).app (op ⦋0⦌) c) ω₁)
    (h₂ : D.IsTransport hW hu hM hF
      ((D.pinMap (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 3))).app (op ⦋0⦌) c) ω₂) :
    ω₂ = ω₀ ≪≫ ω₁ := by
  have := D.kanComplex_pins hM 0 2
  let deg := D.pinMap (𝟙 ⦋0⦌) (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)
  obtain ⟨q, hq⟩ := (D.isWeakEquivalence_pinMap hF hM 2).bijective_mapπ₀.2 (.mk c)
  obtain ⟨x, rfl⟩ := q.mk_surjective
  obtain ⟨t⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := D.isSegalSpace_pins hM 0 2)
    (p := ⟨deg.app (op ⦋0⦌) x⟩) (q := ⟨c⟩) ((SSet.mapπ₀_mk deg x).symm.trans hq)
  let vert := fun v : Fin 3 ↦ D.pinMap (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋2⦌ v)
  let E := fun v : Fin 3 ↦ pathMap ((isMarked_label hM m).isPinned.segal 1)
    (D.isSegalSpace_pins hM 0 2) (vert v ≫ D.boundary hW hu)
  have vtx : ∀ (k : Fin 3) (j : Fin 2),
      D.pinMap (𝟙 ⦋0⦌) (SimplexCategory.δ k) ≫ D.colEnd j =
        vert ((SimplexCategory.δ k).toOrderHom j) := fun k j ↦ by
    rw [pinMap_comp, Category.comp_id]
    exact congrArg (D.pinMap _)
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl)))
  have hsrc : ∀ v, ((E v).obj ⟨deg.app (op ⦋0⦌) x⟩).point =
      (D.boundary hW hu).app (op ⦋0⦌) x := fun v ↦
    (point_pathMap_obj _ _).trans (congrArg (fun k ↦ ((k : D.Pins 0 0 ⟶ _) ≫
      D.boundary hW hu).app (op ⦋0⦌) x) (D.const_comp_pinMap v))
  have htgt : ∀ (k : Fin 3) (j : Fin 2),
      ((D.endBoundary hW hu hM j).obj
        ⟨(D.pinMap (𝟙 ⦋0⦌) (SimplexCategory.δ k)).app (op ⦋0⦌) c⟩).point =
      ((E ((SimplexCategory.δ k).toOrderHom j)).obj ⟨c⟩).point := fun k j ↦ by
    rw [point_pathMap_obj, point_pathMap_obj, ← vtx k j]
    rfl
  have e₀ : ((E 0).obj ⟨c⟩).point = P₀.edge :=
    ((htgt 2 0).symm.trans (congrArg (fun a : HoArrow _ ↦ a.src) h₀).symm)
  have e₁ : ((E 1).obj ⟨c⟩).point = P₁.edge :=
    ((htgt 2 1).symm.trans (congrArg (fun a : HoArrow _ ↦ a.tgt) h₀).symm)
  have e₂ : ((E 2).obj ⟨c⟩).point = P₂.edge :=
    ((htgt 0 1).symm.trans (congrArg (fun a : HoArrow _ ↦ a.tgt) h₁).symm)
  let p : HoPoint ((isMarked_label hM m).isPinned.segal 1) := ⟨(D.boundary hW hu).app (op ⦋0⦌) x⟩
  obtain ⟨g₀, k₀⟩ := HoPoint.exists_arrow_eq (HoPoint.arrow ((E 0).map t.hom)) (p := p)
    (q := P₀.point) (hsrc 0) e₀
  obtain ⟨g₁, k₁⟩ := HoPoint.exists_arrow_eq (HoPoint.arrow ((E 1).map t.hom)) (p := p)
    (q := P₁.point) (hsrc 1) e₁
  obtain ⟨g₂, k₂⟩ := HoPoint.exists_arrow_eq (HoPoint.arrow ((E 2).map t.hom)) (p := p)
    (q := P₂.point) (hsrc 2) e₂
  have step : ∀ (k : Fin 3) {Q Q' : e ⟶ a'} {ω : Q ≅ Q'} (g : p ⟶ Q.point) (g' : p ⟶ Q'.point),
      HoPoint.arrow g = HoPoint.arrow ((E ((SimplexCategory.δ k).toOrderHom 0)).map t.hom) →
      HoPoint.arrow g' = HoPoint.arrow ((E ((SimplexCategory.δ k).toOrderHom 1)).map t.hom) →
      D.IsTransport hW hu hM hF
        ((D.pinMap (𝟙 ⦋0⦌) (SimplexCategory.δ k)).app (op ⦋0⦌) c) ω →
      g ≫ ω.hom = g' := fun k Q Q' ω g g' hg hg' hω ↦
    IsTransport.comp_eq D hW hu hM (D.pinMap (𝟙 ⦋0⦌) (SimplexCategory.δ k)) t.hom (x₀ := x)
      (congrArg (fun f ↦ f.app (op ⦋0⦌) x) (show deg ≫ D.pinMap (𝟙 ⦋0⦌) (SimplexCategory.δ k) =
        D.pinMap (𝟙 ⦋0⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) by
          rw [pinMap_comp, Category.comp_id, Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) (_ ≫ _) _]))
      hω g g' (hg.trans (by rw [← Category.assoc, vtx]))
      (hg'.trans (by rw [← Category.assoc, vtx]))
  have := HoPoint.isIso_constSpace t.hom
  have : IsIso g₀ := by
    rw [HoPoint.isIso_iff, k₀, ← HoPoint.isIso_iff]
    infer_instance
  refine Iso.ext ((cancel_epi g₀).1 ?_)
  rw [Iso.trans_hom]
  refine (step 1 g₀ g₂ k₀ k₂ h₂).trans (Eq.symm ((Category.assoc _ _ _).symm.trans ?_))
  exact (congrArg (· ≫ _) (step 2 g₀ g₁ k₀ k₁ h₀)).trans (step 0 g₁ g₂ k₁ k₂ h₁)

end Boundary

end RowMembers

end FusionFieldTheory.Extension
