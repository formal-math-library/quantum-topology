/-
Values on the rows of a pinned square joined to a degenerate one.
-/
import Canon.FusionFieldTheory.Proofs.Extension.BoundaryTransport
import Canon.Lemmas.InfinityCat.KanFibrewise

/-!
# Values on the rows of a square joined to a degenerate one

A pinned member whose member lies in the component of a degenerate one lies in the component of a
pinned degenerate one, the pins of degenerate columns being those of their vertices up to paths.
So the values on its two rows commute with the square and the transports along its two columns.

## Main results

* `FusionFieldTheory.Extension.RowMembers.exists_iso_degenerate`: pinned degenerate members.
* `FusionFieldTheory.Extension.RowMembers.value_square`: **values commute with regular squares**.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.Bridge HomotopicalAlgebra
  SSet.modelCategoryQuillen
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open FusionFieldTheory.CircleValue (cellMap)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension.RowMembers

variable {F : Local.Diagram 1} {M : Local.Diagram 2} {φ : forgetLast ⋙ F ⟶ M} {m : ℕ}
  (D : RowMembers φ m)

attribute [local instance] RowMembers.kanComplex

/-- The degeneracy of pinned rows. -/
abbrev rowDegeneracy : D.Pins 1 0 ⟶ D.Pins 1 1 :=
  D.pinMap (𝟙 ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)

/-- **Pinned members over components of degenerate members** are joined to pinned degenerate
ones. -/
theorem exists_iso_degenerate (hF : Canon.IsInjectivelyFibrant M)
    (hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)) (c : (D.Pins 1 1) _⦋0⦌)
    (d₀ : (D.members.obj (Local.Index.mk m (cellIndex 1 0))) _⦋0⦌)
    (hc : SSet.π₀.mk ((pullback.snd _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) c) = SSet.π₀.mk
      ((D.members.map (cellMap m (𝟙 ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))).app (op ⦋0⦌) d₀)) :
    ∃ x, Nonempty ((⟨D.rowDegeneracy.app (op ⦋0⦌) x⟩ : HoPoint (D.isSegalSpace_pins hM 1 1)) ≅
      ⟨c⟩) := by
  let Y := labelCells M m
  let P := pinned Y
  have hrows := isSegalSpace_cells_row hM m
  let σ := SimplexCategory.const ⦋1⦌ ⦋0⦌ 0
  let N := fun b : ℕ ↦ D.value.app (Local.Index.mk m (cellIndex 1 b))
  let sd := (D.members.map (cellMap m (𝟙 ⦋1⦌) σ)).app (op ⦋0⦌) d₀
  -- a member over the degenerate one
  have := D.kanComplex 1 1
  have : Fibration (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌)) :=
    fibration_pinnedι_app hrows (op ⦋1⦌) (op ⦋1⦌)
  let snd₁ : D.Pins 1 1 ⟶ _ := pullback.snd _ _
  have : Fibration snd₁ := fibration_of_isPullback (IsPullback.of_hasPullback _ _)
  obtain ⟨γ⟩ := Canon.nonempty_edge_of_π₀_mk_eq hc
  obtain ⟨Γ, hΓ, hΓ'⟩ := InfinityCat.exists_edge_of_fibration snd₁ c γ.edge γ.src_eq
  let c' := (D.Pins 1 1).δ 0 Γ
  have hc' : snd₁.app (op ⦋0⦌) c' = sd :=
    (SSet.δ_naturality_apply snd₁ 0 Γ).trans ((congrArg _ hΓ').trans γ.tgt_eq)
  -- the pins of the columns of degenerate members
  have hv : ∀ v : Fin 2, vertexApp Y (op ⦋1⦌) (op ⦋0⦌) v ≫ (Y _⦋0⦌).map σ.op =
      (Y _⦋1⦌).map σ.op ≫ vertexApp Y (op ⦋1⦌) (op ⦋1⦌) v :=
    fun v ↦ ((Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).naturality σ.op).symm
  have hN : N 0 ≫ (Y _⦋1⦌).map σ.op =
      D.members.map (cellMap m (𝟙 ⦋1⦌) σ) ≫ N 1 := (D.value.naturality _).symm
  let col := fun v : Fin 2 ↦ (SSet.const sd : Δ[0] ⟶ _) ≫ N 1 ≫
    vertexApp Y (op ⦋1⦌) (op ⦋1⦌) v
  let vtx := fun v : Fin 2 ↦ (SSet.const d₀ : Δ[0] ⟶ _) ≫ N 0 ≫
    vertexApp Y (op ⦋1⦌) (op ⦋0⦌) v
  have hs : ∀ v, vtx v ≫ (Y _⦋0⦌).map σ.op = 𝟙 Δ[0] ≫ col v := fun v ↦ by
    rw [Category.id_comp]
    refine ((Category.assoc _ _ _).trans (congrArg ((SSet.const d₀ : Δ[0] ⟶ _) ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (N 0 ≫ ·) (hv v)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hN).trans
          (Category.assoc _ _ _))))))).trans ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (SSet.const_comp _ _))
  let T := PinnedSides (Y := Y) (col 0) (col 1)
  let pr : Fin 2 → (MonoidalCategoryStruct.tensorObj ((P _⦋0⦌) _⦋1⦌) ((P _⦋0⦌) _⦋1⦌) ⟶
      (P _⦋0⦌) _⦋1⦌) := ![CartesianMonoidalCategory.fst _ _, CartesianMonoidalCategory.snd _ _]
  obtain ⟨L, hL, hLv⟩ := exists_pinned_lift (Y := Y) (a := op ⦋1⦌) (b := op ⦋1⦌)
    (T := T) (SSet.const ((N 1).app (op ⦋0⦌) sd))
    (fun v ↦ pullback.fst _ _ ≫ pr v) fun v ↦ by
      have h := (pullback.condition : _ = (_ : T ⟶ _))
      refine Eq.trans ?_ (SSet.const_comp _ _).symm
      fin_cases v
      · have := congrArg (· ≫ CartesianMonoidalCategory.fst _ _) h
        simp [pr, col] at this ⊢
        exact this
      · have := congrArg (· ≫ CartesianMonoidalCategory.snd _ _) h
        simp [pr, col] at this ⊢
        exact this
  let Φ : T ⟶ D.Pins 1 1 := pullback.lift L (SSet.const sd)
    (hL.trans (SSet.const_comp _ _).symm)
  -- the pins of the member
  have hcv : ∀ v : Fin 2, (SSet.yonedaEquiv.symm c' ≫ pullback.fst _ _ ≫
      vertexApp P (op ⦋1⦌) (op ⦋1⦌) v) ≫ ((pinnedι Y).app (op ⦋0⦌)).app (op ⦋1⦌) = col v :=
    fun v ↦ by
    simp only [Category.assoc, col]
    rw [pinnedι_vertexApp]
    refine (congrArg (SSet.yonedaEquiv.symm c' ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) pullback.condition).trans (Category.assoc _ _ _)))).trans ?_
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    rw [SSet.yonedaEquiv_symm_comp, hc', SSet.yonedaEquiv_symm_zero]
  let q₀ : Δ[0] ⟶ T := pullback.lift (CartesianMonoidalCategory.lift
      (SSet.yonedaEquiv.symm c' ≫ pullback.fst _ _ ≫ vertexApp P (op ⦋1⦌) (op ⦋1⦌) 0)
      (SSet.yonedaEquiv.symm c' ≫ pullback.fst _ _ ≫ vertexApp P (op ⦋1⦌) (op ⦋1⦌) 1)) (𝟙 _)
    (by rw [CartesianMonoidalCategory.lift_map, hcv, hcv, Category.id_comp])
  have e₂ : SSet.yonedaEquiv.symm c' ≫ snd₁ = SSet.const sd := by
    rw [SSet.yonedaEquiv_symm_comp, hc', SSet.yonedaEquiv_symm_zero]
  have hfst : Φ ≫ pullback.fst _ _ = L := pullback.lift_fst _ _ _
  have hsnd : Φ ≫ pullback.snd _ _ = SSet.const sd := pullback.lift_snd _ _ _
  have hend : q₀ ≫ Φ = SSet.yonedaEquiv.symm c' := by
    apply pullback.hom_ext
    · refine (Category.assoc _ _ _).trans ((congrArg (q₀ ≫ ·) hfst).trans
        (pinned_hom_ext (Y := Y) (a := op ⦋1⦌) (b := op ⦋1⦌) ?_ fun v ↦ ?_))
      · refine ((Category.assoc _ _ _).trans ((congrArg (q₀ ≫ ·) hL).trans
          (SSet.comp_const _ _))).trans (Eq.symm ?_)
        exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₂).trans (SSet.const_comp _ _))))
      · refine ((Category.assoc _ _ _).trans (congrArg (q₀ ≫ ·) (hLv v))).trans ?_
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pr v)
          (pullback.lift_fst _ _ _)).trans ?_)
        fin_cases v
        · exact (CartesianMonoidalCategory.lift_fst _ _).trans (Category.assoc _ _ _).symm
        · exact (CartesianMonoidalCategory.lift_snd _ _).trans (Category.assoc _ _ _).symm
    · exact ((Category.assoc _ _ _).trans ((congrArg (q₀ ≫ ·) hsnd).trans
        (SSet.comp_const _ _))).trans e₂.symm
  -- degenerate pins in its component
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have hσ : HigherCat.IsWeakEquivalence ((Y _⦋0⦌).map σ.op) :=
    isWeakEquivalence_degenerateColumn hF hM m 1
  obtain ⟨r, hr⟩ := ((isWeakEquivalence_pinnedSides (Y := Y) hrows (isWeakEquivalence_id Δ[0]) hσ
    (hs 0) (hs 1)).bijective_mapπ₀).2 (.mk (SSet.yonedaEquiv q₀))
  obtain ⟨r, rfl⟩ := r.mk_surjective
  obtain ⟨g, rfl⟩ := SSet.yonedaEquiv.surjective r
  obtain ⟨K, hK, hKv⟩ := exists_pinned_lift (Y := Y) (a := op ⦋1⦌) (b := op ⦋0⦌)
    (T := Δ[0]) (SSet.const ((N 0).app (op ⦋0⦌) d₀))
    (fun v ↦ g ≫ pullback.fst _ _ ≫ ![CartesianMonoidalCategory.fst _ _,
      CartesianMonoidalCategory.snd _ _] v) fun v ↦ by
      have h := congrArg (g ≫ ·) (pullback.condition (f := sidesι Y 0)
        (g := CartesianMonoidalCategory.lift (vtx 0) (vtx 1)))
      refine Eq.trans ?_ (SSet.const_comp _ _).symm
      fin_cases v
      · have := congrArg (· ≫ CartesianMonoidalCategory.fst _ _) h
        simp [vtx] at this ⊢
        exact this
      · have := congrArg (· ≫ CartesianMonoidalCategory.snd _ _) h
        simp [vtx] at this ⊢
        exact this
  let x₀ : Δ[0] ⟶ D.Pins 1 0 := pullback.lift K (SSet.const d₀)
    (hK.trans (SSet.const_comp _ _).symm)
  have hstart : x₀ ≫ D.rowDegeneracy = (g ≫ sidesDegeneracy (hs 0) (hs 1)) ≫ Φ := by
    apply pullback.hom_ext
    · have hdeg : D.rowDegeneracy ≫ pullback.fst _ _ =
          pullback.fst _ _ ≫ (P _⦋1⦌).map σ.op := by
        rw [rowDegeneracy, pinMap_fst, op_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
          Category.id_comp]
      have hl : (x₀ ≫ D.rowDegeneracy) ≫ pullback.fst _ _ = K ≫ (P _⦋1⦌).map σ.op :=
        (Category.assoc _ _ _).trans ((congrArg (x₀ ≫ ·) hdeg).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullback.lift_fst _ _ _))))
      refine hl.trans (Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hfst)).symm)
      refine pinned_hom_ext (Y := Y) (a := op ⦋1⦌) (b := op ⦋1⦌) ?_ fun v ↦ ?_
      · refine Eq.trans ?_ (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hL)).trans
          (SSet.comp_const _ _)).symm
        refine ((Category.assoc _ _ _).trans ((congrArg (K ≫ ·)
          (((pinnedι Y).app (op ⦋1⦌)).naturality σ.op)).trans ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) hK).trans (SSet.const_comp _ _))))).trans (congrArg SSet.const ?_)
        exact congrArg (fun k ↦ k.app (op ⦋0⦌) d₀) hN
      · refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hLv v))).symm
        have hP : (P _⦋1⦌).map σ.op ≫ vertexApp P (op ⦋1⦌) (op ⦋1⦌) v =
            vertexApp P (op ⦋1⦌) (op ⦋0⦌) v ≫ (P _⦋0⦌).map σ.op :=
          (P.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).naturality σ.op
        refine ((Category.assoc _ _ _).trans ((congrArg (K ≫ ·) hP).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hKv v))))).trans ?_
        refine Eq.trans ?_ (Category.assoc _ _ _).symm
        refine ((Category.assoc _ _ _).trans (congrArg (g ≫ ·) (Eq.trans ?_
          ((congrArg (· ≫ pr v) (pullback.lift_fst _ _ _)).symm.trans (Category.assoc _ _ _)))))
        refine (Category.assoc _ _ _).trans ((congrArg (pullback.fst _ _ ≫ ·) ?_).trans
          (Category.assoc _ _ _).symm)
        fin_cases v
        · exact (CartesianMonoidalCategory.tensorHom_fst _ _).symm
        · exact (CartesianMonoidalCategory.tensorHom_snd _ _).symm
    · refine ((Category.assoc _ _ _).trans ((congrArg (x₀ ≫ ·) (D.pinMap_snd _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans
          (SSet.const_comp _ _))))).trans ?_
      exact (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hsnd)).trans
        (SSet.comp_const _ _)).symm
  refine ⟨SSet.yonedaEquiv x₀, HoPoint.nonempty_iso_of_π₀_eq ?_⟩
  have h₁ : SSet.π₀.mk c = SSet.π₀.mk c' :=
    (SSet.π₀.sound (SSet.Edge.mk Γ hΓ rfl))
  have h₂ := congrArg (SSet.mapπ₀ Φ) hr
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h₂
  simp only [← SSet.yonedaEquiv_comp] at h₂
  rw [hend, Equiv.apply_symm_apply, ← hstart] at h₂
  rw [SSet.yonedaEquiv_comp] at h₂
  exact h₂.trans h₁.symm

/-- A row of pinned members of two levels. -/
abbrev squareRow (j : Fin 2) : D.Pins 1 1 ⟶ D.Pins 1 0 :=
  D.pinMap (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)

/-- A column of pinned members of two levels. -/
abbrev squareColumn (v : Fin 2) : D.Pins 1 1 ⟶ D.Pins 0 1 :=
  D.pinMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋1⦌)

variable {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ M.obj (Local.Index.mk m (cellIndex 0 0))}
  {u : levelPoint (pinned (labelCells M m)) 0}
  (hW : IsStrictBoundary φ W m h₀) (hu : imageAt (pinnedι _) u = headValue h₀ 0)
  (hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)) {e a' b' : LabelBicat hM m}

/-- **Values commute with squares joined to degenerate ones**: the values on the rows of such a
pinned square commute with it and the transports of boundaries along its two columns. -/
theorem value_square (hF : Canon.IsInjectivelyFibrant M) (c : (D.Pins 1 1) _⦋0⦌)
    (d₀ : (D.members.obj (Local.Index.mk m (cellIndex 1 0))) _⦋0⦌)
    (hc : SSet.π₀.mk ((pullback.snd _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) c) = SSet.π₀.mk
      ((D.members.map (cellMap m (𝟙 ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))).app (op ⦋0⦌) d₀))
    {R₀ R₁ : a' ⟶ b'} {Fa₀ Fa₁ : e ⟶ a'} {Fb₀ Fb₁ : e ⟶ b'}
    (hR₀ : edgeSource (pinned (labelCells M m) _⦋1⦌)
      ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) c) = R₀.edge)
    (hR₁ : edgeTarget (pinned (labelCells M m) _⦋1⦌)
      ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) c) = R₁.edge)
    {V₀ : Fa₀ ≫ R₀ ⟶ Fb₀} {V₁ : Fa₁ ≫ R₁ ⟶ Fb₁}
    (hV₀ : IsRowValue W u ((D.squareRow 0 ≫ D.curve 1).app (op ⦋0⦌) c) V₀)
    (hV₁ : IsRowValue W u ((D.squareRow 1 ≫ D.curve 1).app (op ⦋0⦌) c) V₁)
    {ωa : Fa₀ ≅ Fa₁} {ωb : Fb₀ ≅ Fb₁}
    (ha : D.IsTransport hW hu hM hF ((D.squareColumn 0).app (op ⦋0⦌) c) ωa)
    (hb : D.IsTransport hW hu hM hF ((D.squareColumn 1).app (op ⦋0⦌) c) ωb) :
    V₀ ≫ ωb.hom = ωa.hom ▷ R₀ ≫ Fa₁ ◁
      (HoPoint.edgeHom (p := R₀.point) (q := R₁.point)
        ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) c) hR₀ hR₁ : R₀ ⟶ R₁) ≫ V₁ := by
  let P := pinned (labelCells M m)
  let hP := (isMarked_label hM m).isPinned.segal 1
  obtain ⟨x, ⟨t⟩⟩ := D.exists_iso_degenerate hF hM c d₀ hc
  -- the rows along the path
  have hrow : ∀ j : Fin 2, D.rowDegeneracy ≫ D.squareRow j = 𝟙 _ := fun j ↦ by
    rw [pinMap_comp, Category.comp_id, Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) (_ ≫ _) (𝟙 _), pinMap_id]
  have hfst : ∀ j : Fin 2, D.squareRow j ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (P _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op := fun j ↦ by
    rw [squareRow, pinMap_fst, op_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp]
  have ht : ∀ j : Fin 2, ∃ tj : (⟨x⟩ : HoPoint (D.isSegalSpace_pins hM 1 0)) ⟶
      ⟨(D.squareRow j).app (op ⦋0⦌) c⟩, HoPoint.arrow tj =
        (HoPoint.arrow t.hom).map (constSpaceMap (D.squareRow j)) := fun j ↦
    HoPoint.exists_arrow_eq _ (congrArg (fun k ↦ k.app (op ⦋0⦌) x) (hrow j)) rfl
  choose tj htj using ht
  have hst : ∀ r : levelPoint P 1,
      levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) r = startOf r ∧
      levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) r = endOf r :=
    fun r ↦ ⟨congrArg (levelMap · r) (by decide), congrArg (levelMap · r) (by decide)⟩
  let fx := (pullback.fst _ _ : D.Pins 1 0 ⟶ _).app (op ⦋0⦌) x
  obtain ⟨φc, -⟩ := HoPoint.exists_arrow_eq (HoPoint.arrow ((D.rows hM).map (tj 0)))
    (p := (⟨fx⟩ : HoPoint hP)) (q := R₀.point) (point_pathMap_obj (hZ := hP) _ _)
    ((point_pathMap_obj (hZ := hP) _ _).trans
      ((congrArg (fun k ↦ k.app (op ⦋0⦌) c) (hfst 0)).trans hR₀))
  let Rx : a' ⟶ b' := ⟨fx, (markOf_eq_of_cell (h := isMarked_label hM m) φc).1.trans R₀.start_eq,
    (markOf_eq_of_cell (h := isMarked_label hM m) φc).2.trans R₀.end_eq⟩
  have hue : markOf (pinnedMark _) u = e.mark := by
    refine Eq.trans ?_ Fa₀.start_eq
    exact congrArg (markOf _) ((((hV₀.isBoundary.1).column 0).trans
      (degenerateColumn_zero _)).symm.trans (hst _).1)
  have hκ : mapPoint (pinnedι _) Rx.edge =
      (curveCells φ m 1 0).app (op ⦋0⦌) ((D.curve 1).app (op ⦋0⦌) x) :=
    congrArg (fun k ↦ k.app (op ⦋0⦌) x) (D.fst_pinnedι 1)
  obtain ⟨Fx, hFx⟩ := exists_isBoundary (e := e) (a := a') hW hu hue
    (x := startOf Rx.edge) ((hst _).1 ▸ imageAt_vertex_of_row hκ 0) Rx.start_eq
  obtain ⟨Gx, hGx⟩ := exists_isBoundary (e := e) (a := b') hW hu hue
    (x := endOf Rx.edge) ((hst _).2 ▸ imageAt_vertex_of_row hκ 1) Rx.end_eq
  obtain ⟨V, hV⟩ := exists_isRowValue hW hu hκ hFx hGx
  obtain ⟨wa₀, η₀, wb₀, hwa₀, hwb₀, hη₀, e₀⟩ := D.exists_value_natural hW hu hM (tj 0)
    (R := Rx) rfl (hR₀.symm.trans (congrArg (fun k ↦ k.app (op ⦋0⦌) c) (hfst 0)).symm) hV hV₀
  obtain ⟨wa₁, η₁, wb₁, hwa₁, hwb₁, hη₁, e₁⟩ := D.exists_value_natural hW hu hM (tj 1)
    (R := Rx) rfl (hR₁.symm.trans (congrArg (fun k ↦ k.app (op ⦋0⦌) c) (hfst 1)).symm) hV hV₁
  -- along the two columns
  have hend : ∀ (j v : Fin 2),
      HoPoint.arrow ((D.rowEnd hW hu hM v).map (tj j)) =
        HoPoint.arrow ((pathMap hP (D.isSegalSpace_pins hM 1 1)
          (D.squareColumn v ≫ D.colEnd j ≫ D.boundary hW hu)).map t.hom) := fun j v ↦ by
    rw [HoPoint.arrow_map, HoPoint.arrow_map, htj, HoArrow.map_map, ← Category.assoc,
      ← Functor.map_comp]
    refine congrArg (fun k ↦ (HoPoint.arrow t.hom).map (constSpaceMap k ≫ constMap _)) ?_
    rw [← Category.assoc, ← Category.assoc, pinMap_comp, pinMap_comp]
    simp only [Category.comp_id, Category.id_comp]
  have hcol : ∀ v : Fin 2, (D.squareColumn v).app (op ⦋0⦌) (D.rowDegeneracy.app (op ⦋0⦌) x) =
      (D.pinMap (𝟙 ⦋0⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).app (op ⦋0⦌)
        ((D.pinMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋0⦌)).app (op ⦋0⦌) x) := fun v ↦ by
    refine congrArg (fun k : D.Pins 1 0 ⟶ D.Pins 0 1 ↦ k.app (op ⦋0⦌) x) (?_ : _ ≫ _ = _ ≫ _)
    rw [pinMap_comp, pinMap_comp]
    simp only [Category.comp_id, Category.id_comp]
  have hA : wa₀.hom ≫ ωa.hom = wa₁.hom :=
    IsTransport.comp_eq D hW hu hM (D.squareColumn 0) t.hom (hcol 0) ha (p := Fx.point)
      wa₀.hom wa₁.hom (hwa₀.trans (hend 0 0)) (hwa₁.trans (hend 1 0))
  have hB : wb₀.hom ≫ ωb.hom = wb₁.hom :=
    IsTransport.comp_eq D hW hu hM (D.squareColumn 1) t.hom (hcol 1) hb (p := Gx.point)
      wb₀.hom wb₁.hom (hwb₀.trans (hend 0 1)) (hwb₁.trans (hend 1 1))
  -- along the square
  have hdeg : D.rowDegeneracy ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (P _⦋1⦌).σ (0 : Fin 1) := by
    rw [rowDegeneracy, pinMap_fst, op_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp]
    exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ ↦ pullback.fst _ _ ≫ (P _⦋1⦌).map θ.op)
      (Subsingleton.elim _ _)
  have := D.kanComplex_pins hM 1 1
  have := D.kanComplex_pins hM 1 0
  let f := fun j : Fin 2 ↦ (pullback.fst _ _ : D.Pins 1 1 ⟶ _) ≫
    (P _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op
  obtain ⟨ee, hk⟩ := comp_edgeHom_of_degenerate (hZ := hP) (f := f 0) (g := f 1) rfl rfl hdeg
    (x := (⟨x⟩ : HoPoint (D.isSegalSpace_pins hM 1 0))) (c := ⟨c⟩) t.hom
  have hf : ∀ j, HoPoint.arrow ((pathMap hP (D.isSegalSpace_pins hM 1 1) (f j)).map t.hom) =
      HoPoint.arrow ((D.rows hM).map (tj j)) := fun j ↦ by
    rw [HoPoint.arrow_map, HoPoint.arrow_map, htj, HoArrow.map_map, ← Category.assoc,
      ← Functor.map_comp, hfst]
  have hK : η₀.hom ≫ (HoPoint.edgeHom (p := R₀.point) (q := R₁.point)
      ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) c) hR₀ hR₁ : R₀ ⟶ R₁) = η₁.hom := by
    refine (comp_eq_comp_of_arrow hk ((hf 0).trans hη₀.symm)
      ((HoPoint.arrow_edgeHom _ _ _).trans (HoPoint.arrow_edgeHom _ _ _).symm)
      (h' := 𝟙 Rx.point) ?_ ((hf 1).trans hη₁.symm)).trans (Category.id_comp _)
    rw [HoPoint.arrow_eqToHom, HoPoint.arrow_id]
    exact congrArg HoArrow.id (congrArg (fun a : HoArrow _ ↦ a.src) ((hf 0).trans hη₀.symm))
  exact value_square_of_paths e₀ e₁ hA hB hK

end FusionFieldTheory.Extension.RowMembers
