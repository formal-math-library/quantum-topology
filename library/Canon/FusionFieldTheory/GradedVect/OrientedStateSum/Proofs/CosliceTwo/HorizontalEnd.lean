/-
A horizontal edge of the undercategories which starts at the unit is its end.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.ClosedEdges

/-!
# Horizontal edges out of the unit

A horizontal simplex of the décalage of a target is a chain of cells whose head is at the unit.
For an edge which starts at the unit, the first of its two cells is degenerate, so by the Segal
condition it is the composite, which is its end. The same holds for the replacements, and so
closed edges over the grids are their vertical parts.

## Main results

* `FusionFieldTheory.CosliceTwo.isWeakEquivalence_fst_comp_of_section`
* `FusionFieldTheory.CosliceTwo.isWeakEquivalence_levels_decalage_end`
* `FusionFieldTheory.CosliceTwo.isWeakEquivalence_closedHor_end`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open CobordismLow.Local (Index IsTarget model vertexIndex)
open FusionFieldTheory.Codiagonal (pairIndex pairHom shiftLevels colLevels shiftHead shiftTail
  cellsAt cellsMap unitColumn decalageLeg unitLeg)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

section Generic

/-- Edges with a pinned start, followed to their end, along weak equivalences. -/
theorem isWeakEquivalence_fst_comp_iff {A B W A' B' W' : SSet.{0}} [SSet.KanComplex A]
    [SSet.KanComplex B] [SSet.KanComplex W] [SSet.KanComplex A'] [SSet.KanComplex B']
    [SSet.KanComplex W'] {s t : A ⟶ B} {o : W ⟶ B} {s' t' : A' ⟶ B'} {o' : W' ⟶ B'} {α : A ⟶ A'}
    {β : B ⟶ B'} {κ : W ⟶ W'} (hα : IsWeakEquivalence α) (hβ : IsWeakEquivalence β)
    (hκ : IsWeakEquivalence κ) (hs : s ≫ β = α ≫ s') (ht : t ≫ β = α ≫ t')
    (ho : o ≫ β = κ ≫ o') :
    IsWeakEquivalence (hoPullback.fst s o ≫ t) ↔
      IsWeakEquivalence (hoPullback.fst s' o' ≫ t') := by
  have h := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence hα hκ hβ hs ho
  have := kanComplex_hoPullback s o
  have := kanComplex_hoPullback s' o'
  have e : hoPullback.map α κ β hs ho ≫ hoPullback.fst s' o' ≫ t' =
      (hoPullback.fst s o ≫ t) ≫ β := by
    rw [hoPullback.map_fst_assoc, Category.assoc, ht]
  exact ⟨fun H ↦ h.of_comp_left (e ▸ H.comp hβ), fun H ↦ hβ.of_comp_right (e ▸ h.comp H)⟩

/-- A pair over a product with an invertible first leg is its second coordinates. -/
theorem isWeakEquivalence_map_snd_snd {X A A' Z Y : SSet.{0}} [SSet.KanComplex X]
    [SSet.KanComplex A] [SSet.KanComplex A'] [SSet.KanComplex Z] [SSet.KanComplex Y] (f : X ⟶ A)
    (v : X ⟶ Z) (α : A' ⟶ A) (u : Y ⟶ Z) (hα : IsWeakEquivalence α) :
    IsWeakEquivalence (hoPullback.map (f := lift f v) (g := α ⊗ₘ u) (f' := v) (g' := u) (𝟙 X)
      (snd A' Y) (snd A Z) (by simp) (by simp)) :=
  (congrArg IsWeakEquivalence (hoPullback.map_congr _ _ rfl (Category.comp_id _)
    (Category.comp_id _))).mp (Codiagonal.isWeakEquivalence_hoPullback_map_pair rfl rfl hα
      (isWeakEquivalence_id X) (isWeakEquivalence_id Y) (isWeakEquivalence_id Z)
      (f' := v) (g' := u) (by simp) (by simp) (by simp) (by simp))

variable {A B Z Z' E : SSet.{0}} [SSet.KanComplex A] [SSet.KanComplex B] [SSet.KanComplex Z]
  [SSet.KanComplex Z'] [SSet.KanComplex E] {h₁ : A ⟶ Z'} {h₀ : B ⟶ Z} {e₁ : E ⟶ Z'} {e : E ⟶ Z}
  {src tgt : A ⟶ B} {s : B ⟶ A} {σ : Z ⟶ B} {ε : Z' ⟶ Z} {γ : Z ⟶ Z'}

/-- **The edges out of a degenerate one are their ends.** Let `s` adjoin a degenerate first edge,
so that the edges with degenerate first edge are the images of `s`, a section of the ends. With
the heads pinned along `e`, an edge which starts at the pinned degenerate object is its end. -/
theorem isWeakEquivalence_fst_comp_of_section (hsq : IsHomotopyPullback s h₀ src σ)
    (hσ : σ ≫ h₀ = 𝟙 Z) (hst : s ≫ tgt = 𝟙 B) (hγε : γ ≫ ε = 𝟙 Z) (hγ : IsWeakEquivalence γ)
    (ks : h₁ ≫ ε = src ≫ h₀) (kt : h₁ ≫ ε = tgt ≫ h₀) (ksec : h₀ ≫ γ = s ≫ h₁)
    (ke : e₁ ≫ ε = 𝟙 E ≫ e) (ke' : e ≫ γ = 𝟙 E ≫ e₁) :
    IsWeakEquivalence
      (hoPullback.fst (hoPullback.map (f := h₁) (g := e₁) (f' := h₀) (g' := e) src (𝟙 E) ε ks ke)
          (hoPullback.lift (a := e ≫ σ) (b := 𝟙 E) (f := h₀) (g := e)
            (by rw [Category.assoc, hσ, Category.comp_id, Category.id_comp])) ≫
        hoPullback.map tgt (𝟙 E) ε kt ke) := by
  have := kanComplex_hoPullback h₁ e₁
  have := kanComplex_hoPullback h₀ e
  have := kanComplex_hoPullback (𝟙 Z) e
  let R := hoPullback.map (f := h₁) (g := e₁) (f' := h₀) (g' := e) src (𝟙 E) ε ks ke
  let T : hoPullback h₀ e ⟶ hoPullback h₁ e₁ := hoPullback.map s (𝟙 E) γ ksec ke'
  let Q : hoPullback h₀ e ⟶ hoPullback (𝟙 Z) e :=
    hoPullback.map h₀ (𝟙 E) (𝟙 Z) rfl (by simp)
  let M : hoPullback (𝟙 Z) e ⟶ hoPullback h₀ e :=
    hoPullback.map σ (𝟙 E) (𝟙 Z) (by simp [hσ]) (by simp)
  have wE : 𝟙 E ≫ 𝟙 E = 𝟙 E ≫ 𝟙 E := rfl
  have wZ : γ ≫ ε = 𝟙 Z ≫ 𝟙 Z := hγε.trans (Category.comp_id _).symm
  have hZ : IsHomotopyPullback γ (𝟙 Z) ε (𝟙 Z) := by
    refine .of_isWeakEquivalence_lift wZ ((isWeakEquivalence_hoPullback_fst_of_isIso ε (𝟙 Z))
      |>.of_comp_right ?_)
    rwa [hoPullback.lift_fst]
  have w : T ≫ R = Q ≫ M :=
    Codiagonal.hoPullback_map_square _ _ _ _ _ _ _ _ hsq.w wE wZ
  have hl : IsWeakEquivalence (hoPullback.lift w) :=
    HigherCat.Bridge.isWeakEquivalence_lift_hoPullback_map _ _ _ _ _ _ _ _
      hsq.isWeakEquivalence_lift (isHomotopyPullback_id_left (𝟙 E)).isWeakEquivalence_lift
      hZ.isWeakEquivalence_lift w
  have hM : IsWeakEquivalence (hoPullback.fst R M ≫
      hoPullback.map tgt (𝟙 E) ε kt ke) := by
    refine hl.of_comp_left ?_
    rw [hoPullback.lift_fst_assoc, hoPullback.map_comp]
    refine (congrArg IsWeakEquivalence ?_).mpr (isWeakEquivalence_id _)
    exact (hoPullback.map_congr _ _ hst (Category.id_comp _) hγε).trans (hoPullback.map_id _ _)
  refine (isWeakEquivalence_fst_comp_iff (isWeakEquivalence_id _) (isWeakEquivalence_id _)
    (isWeakEquivalence_hoPullback_lift_id_left e) ?_ ?_ ?_).2 hM
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · refine (Category.comp_id _).trans (Eq.trans ?_ (hoPullback.lift_map _ _ _ _ _ _).symm)
    exact hoPullback.lift_congr _ (by simp) (by simp)

end Generic

/-! ### The cells of the décalage along a row -/

/-- A degenerate first edge adjoined. -/
def doubleFirst :
    shiftLevels.obj (pairIndex ⦋1⦌ ⦋0⦌) ⟶ shiftLevels.obj (pairIndex ⦋0⦌ ⦋0⦌) :=
  fun i ↦ match i with
    | 0 => SimplexCategory.σ (n := 1) 0
    | 1 => 𝟙 _

/-- The collapse of an edge to its head. -/
def collapseHead : shiftLevels.obj (pairIndex ⦋0⦌ ⦋0⦌) ⟶ colLevels.obj (pairIndex ⦋0⦌ ⦋0⦌) :=
  fun i ↦ match i with
    | 0 => SimplexCategory.const ⦋1⦌ ⦋0⦌ 0
    | 1 => 𝟙 _

/-- An edge as the shift of a point. -/
def edgeShift : pairIndex ⦋1⦌ ⦋0⦌ ⟶ shiftLevels.obj (pairIndex ⦋0⦌ ⦋0⦌) :=
  fun i ↦ match i with
    | 0 => 𝟙 _
    | 1 => 𝟙 _

/-- A point as its first column. -/
def pointColumn : pairIndex ⦋0⦌ ⦋0⦌ ⟶ colLevels.obj (pairIndex ⦋0⦌ ⦋0⦌) :=
  fun i ↦ match i with
    | 0 => 𝟙 _
    | 1 => 𝟙 _

/-- A vertex of a horizontal edge. -/
abbrev edgePlace (j : Fin 2) : pairIndex ⦋0⦌ ⦋0⦌ ⟶ pairIndex ⦋1⦌ ⦋0⦌ :=
  pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) (𝟙 ⦋0⦌)

/-- The collapse of a horizontal edge. -/
abbrev edgeCollapse : pairIndex ⦋1⦌ ⦋0⦌ ⟶ pairIndex ⦋0⦌ ⦋0⦌ :=
  pairHom (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌)

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)

/-- The cells with a head at the unit. -/
abbrev headPins : Index 2 ⥤ SSet.{0} :=
  hoPullbackFunctor (cellsMap C shiftHead) (unitColumn C)

/-- The décalage to the cells with a head at the unit, forgetting the rows. -/
abbrev toHeadPins : hoPullbackFunctor (decalageLeg C) (unitLeg C) ⟶ headPins C :=
  hoPullbackFunctor.map (𝟙 _) (snd _ _) (snd _ _)
    (NatTrans.ext (funext fun _ ↦ (lift_snd _ _).trans (Category.id_comp _).symm))
    (NatTrans.ext (funext fun _ ↦ tensorHom_snd _ _))

variable {C} (hC : IsTarget C) (r : ℕ)

/-- Maps of cells at moved indices compose. -/
theorem cells_map_comp {a b c : Fin 2 → SimplexCategory} {f : a ⟶ b} {g : b ⟶ c} {k : a ⟶ c}
    (h : f ≫ g = k) :
    (C.obj (r : SegalGamma)).map g.op ≫ (C.obj (r : SegalGamma)).map f.op =
      (C.obj (r : SegalGamma)).map k.op := by
  rw [← Functor.map_comp, ← op_comp, h]

include hC

/-- Cells with a degenerate first edge are edges with their head. -/
theorem isHomotopyPullback_doubleFirst :
    IsHomotopyPullback ((C.obj (r : SegalGamma)).map doubleFirst.op)
      ((cellsMap C shiftHead).app (Index.mk r (pairIndex ⦋0⦌ ⦋0⦌)))
      ((cellsAt C shiftLevels).map (vertexIndex r (edgePlace 0)))
      ((C.obj (r : SegalGamma)).map collapseHead.op) := by
  let X := C.obj (r : SegalGamma)
  have hK := fun K x ↦ Codiagonal.kanComplex_cellsAt hC K (Index.mk r x)
  have := hK shiftLevels (pairIndex ⦋1⦌ ⦋0⦌); have := hK shiftLevels (pairIndex ⦋0⦌ ⦋0⦌)
  have := hK colLevels (pairIndex ⦋0⦌ ⦋0⦌); have := hK (𝟭 _) (pairIndex ⦋1⦌ ⦋0⦌)
  have := hK (𝟭 _) (pairIndex ⦋0⦌ ⦋0⦌)
  have hk : ∀ k, SSet.KanComplex (X.obj k) := fun k ↦ hC.kan ((r : SegalGamma), k)
  have h := Codiagonal.isHomotopyPullback_shiftLevels hC r (pairIndex ⦋1⦌ ⦋0⦌)
  have ep : Codiagonal.vertexHom (Codiagonal.colVertices (pairIndex ⦋1⦌ ⦋0⦌)) = edgePlace 0 := by
    funext i
    fin_cases i <;> rfl
  rw [ep] at h
  replace h : IsHomotopyPullback (X.map (shiftLevels.map (edgePlace 0)).op)
      (X.map (shiftTail.app (pairIndex ⦋1⦌ ⦋0⦌)).op) (X.map (shiftTail.app (pairIndex ⦋0⦌ ⦋0⦌)).op)
      (X.map ((𝟭 (Fin 2 → SimplexCategory)).map (edgePlace 0)).op) := by
    rw [← Codiagonal.cellsAt_map_vertexIndex r shiftLevels,
      ← Codiagonal.cellsAt_map_vertexIndex r (𝟭 _), ← Codiagonal.cellsMap_app r shiftTail,
      ← Codiagonal.cellsMap_app r shiftTail]
    exact h
  rw [Codiagonal.cellsAt_map_vertexIndex, Codiagonal.cellsMap_app]
  have hi : ∀ {a b : Fin 2 → SimplexCategory} (ι : a ⟶ b), (∀ i, IsIso (ι i)) →
      IsWeakEquivalence (X.map ι.op) := fun ι hι ↦ by
    have : IsIso ι := (isIso_pi_iff _).2 hι
    exact isWeakEquivalence_of_isIso _
  refine (isHomotopyPullback_flip_iff _ _ _ _).1 ((h.paste_iff ?_).1 ?_)
  · rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
    refine congrArg (fun k ↦ X.map (Quiver.Hom.op k)) (funext fun i ↦ ?_)
    fin_cases i <;> ext x : 3 <;> fin_cases x <;> rfl
  · rw [cells_map_comp r (k := edgeShift) (by
        funext i; fin_cases i <;> ext x : 3 <;> fin_cases x <;> rfl),
      cells_map_comp r (k := pointColumn) (by
        funext i; fin_cases i <;> ext x : 3 <;> fin_cases x <;> rfl)]
    have he := hi edgeShift fun i ↦ by fin_cases i <;> exact inferInstanceAs (IsIso (𝟙 _))
    have hp := hi pointColumn fun i ↦ by fin_cases i <;> exact inferInstanceAs (IsIso (𝟙 _))
    have := hk (op (pairIndex ⦋1⦌ ⦋0⦌)); have := hk (op (pairIndex ⦋0⦌ ⦋0⦌))
    refine (isHomotopyPullback_iff_of_isWeakEquivalence he hp (isWeakEquivalence_id _)
      (isWeakEquivalence_id _) ?_ ?_ ?_ ?_ ?_ ?_).2 ((isHomotopyPullback_flip_iff _ _ _ _).1
        (isHomotopyPullback_id_left (X.map ((𝟭 _).map (edgePlace 0)).op)))
    · rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
      refine congrArg (fun k ↦ X.map (Quiver.Hom.op k)) (funext fun i ↦ ?_)
      fin_cases i <;> ext x : 3 <;> fin_cases x <;> rfl
    · rfl
    · rfl
    · simp
    · rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
      refine congrArg (fun k ↦ X.map (Quiver.Hom.op k)) (funext fun i ↦ ?_)
      fin_cases i <;> ext x : 3 <;> fin_cases x <;> rfl
    · simp

omit hC in
/-- The collapse of an edge is a section of its head. -/
theorem collapseHead_shiftHead :
    (C.obj (r : SegalGamma)).map collapseHead.op ≫
      (cellsMap C shiftHead).app (Index.mk r (pairIndex ⦋0⦌ ⦋0⦌)) = 𝟙 _ := by
  rw [Codiagonal.cellsMap_app, cells_map_comp r (k := 𝟙 _) (by
    funext i; fin_cases i <;> ext x : 3 <;> fin_cases x <;> rfl),
      op_id, CategoryTheory.Functor.map_id]

/-- The degenerate pinned object over the unit. -/
def pinnedDegenerate :
    (C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex) ⟶
      (headPins C).obj (Index.mk r (pairIndex ⦋0⦌ ⦋0⦌)) :=
  hoPullback.lift (a := (unitColumn C).app (Index.mk r (pairIndex ⦋0⦌ ⦋0⦌)) ≫
      (C.obj (r : SegalGamma)).map collapseHead.op) (b := 𝟙 _)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (collapseHead_shiftHead r)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)))

/-- Cells whose first edge is the pinned degenerate object are their ends. -/
theorem isWeakEquivalence_headPins_end :
    IsWeakEquivalence
      (hoPullback.fst ((headPins C).map (vertexIndex r (edgePlace 0))) (pinnedDegenerate r) ≫
        (headPins C).map (vertexIndex r (edgePlace 1))) := by
  have hK := fun K x ↦ Codiagonal.kanComplex_cellsAt hC K x
  let d₀ := Index.mk r (pairIndex ⦋0⦌ ⦋0⦌)
  let d₁ := Index.mk r (pairIndex ⦋1⦌ ⦋0⦌)
  have := hK shiftLevels d₀; have := hK shiftLevels d₁
  have := hK colLevels d₀; have := hK colLevels d₁
  have : SSet.KanComplex ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) := hC.kan ((0 : ℕ), _)
  have : ∀ d : Index 2, SSet.KanComplex (((Functor.const (Index 2)).obj
      ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex))).obj d) := fun _ ↦ hC.kan ((0 : ℕ), _)
  let u (j : Fin 2) := vertexIndex r (edgePlace j)
  let c := vertexIndex r edgeCollapse
  have hcu : ∀ j, c ≫ u j = 𝟙 d₀ := fun j ↦ by
    rw [CobordismLow.Local.vertexIndex_comp, Codiagonal.pairHom_comp, hom_zero_ext
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ j ≫ _) (𝟙 _), Category.comp_id, Codiagonal.pairHom_id]
    rfl
  have hcol : ∀ j, (cellsAt C colLevels).map (u j) = (cellsAt C colLevels).map (u 0) := by
    intro j
    rw [Codiagonal.cellsAt_map_vertexIndex, Codiagonal.cellsAt_map_vertexIndex]
    refine congrArg (fun k ↦ (C.obj (r : SegalGamma)).map (Quiver.Hom.op k)) (funext fun i ↦ ?_)
    fin_cases i <;> rfl
  have hγ : IsWeakEquivalence ((cellsAt C colLevels).map c) := by
    have : IsIso (colLevels.map edgeCollapse) := by
      refine (isIso_pi_iff _).2 fun i ↦ ?_
      fin_cases i <;> exact inferInstanceAs (IsIso (𝟙 _))
    rw [Codiagonal.cellsAt_map_vertexIndex]
    exact isWeakEquivalence_of_isIso _
  refine (congrArg IsWeakEquivalence ?_).mp (isWeakEquivalence_fst_comp_of_section
    (h₁ := (cellsMap C shiftHead).app d₁) (h₀ := (cellsMap C shiftHead).app d₀)
    (e₁ := (unitColumn C).app d₁) (e := (unitColumn C).app d₀)
    (src := (cellsAt C shiftLevels).map (u 0)) (tgt := (cellsAt C shiftLevels).map (u 1))
    (ε := (cellsAt C colLevels).map (u 0)) (γ := (cellsAt C colLevels).map c)
    (isHomotopyPullback_doubleFirst hC r) (collapseHead_shiftHead r) ?_ ?_ hγ
    ((cellsMap C shiftHead).naturality (u 0)).symm
    ((congrArg (_ ≫ ·) (hcol 1).symm).trans ((cellsMap C shiftHead).naturality (u 1)).symm) ?_
    ((unitColumn C).naturality (u 0)).symm ((unitColumn C).naturality c).symm)
  · refine congrArg (hoPullback.fst _ _ ≫ ·) ?_
    exact hoPullback.map_congr _ _ rfl rfl (hcol 1).symm
  · rw [Codiagonal.cellsAt_map_vertexIndex, cells_map_comp r (k := 𝟙 _) (by
      funext i; fin_cases i <;> ext x : 3 <;> fin_cases x <;> rfl),
      op_id, CategoryTheory.Functor.map_id]
    rfl
  · rw [← Functor.map_comp, hcu, CategoryTheory.Functor.map_id]
  · rw [Codiagonal.cellsMap_app, Codiagonal.cellsMap_app, Codiagonal.cellsAt_map_vertexIndex,
      ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
    refine congrArg (fun k ↦ (C.obj (r : SegalGamma)).map (Quiver.Hom.op k)) (funext fun i ↦ ?_)
    fin_cases i <;> ext x : 3 <;> fin_cases x <;> rfl

/-- The cells of the zero label form weakly contractible spaces. -/
theorem isWeakEquivalence_toUnit_zeroCells (k : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (toUnit ((C.obj (0 : ℕ)).obj k)) := by
  have h := hC.special 0 k
  have hiso : IsIso (toUnit (∏ᶜ fun _ : Fin 0 ↦ (C.obj ((1 : ℕ) : SegalGamma)).obj k)) :=
    ⟨Limits.Pi.lift fun i ↦ i.elim0, Limits.Pi.hom_ext _ _ fun i ↦ i.elim0, toUnit_unique _ _⟩
  rw [toUnit_unique (toUnit ((C.obj (0 : ℕ)).obj k))
    (Limits.Pi.lift (fun β : Fin 0 ↦ (C.map (SegalGamma.segalMorphism 0 β)).app k) ≫ toUnit _)]
  exact h.comp (@isWeakEquivalence_of_isIso _ _ _ hiso)

/-- At the zero label the degenerate pinned object is a weak equivalence. -/
theorem isWeakEquivalence_pinnedDegenerate_zero :
    IsWeakEquivalence (pinnedDegenerate (C := C) 0) := by
  let d := Index.mk (0 : ℕ) (pairIndex ⦋0⦌ ⦋0⦌)
  have := Codiagonal.kanComplex_cellsAt hC shiftLevels d
  have := Codiagonal.kanComplex_cellsAt hC colLevels d
  have : SSet.KanComplex (((Functor.const (Index 2)).obj
      ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex))).obj d) := hC.kan ((0 : ℕ), _)
  have h : IsWeakEquivalence ((cellsMap C shiftHead).app d) := by
    refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_toUnit_zeroCells hC _) ?_
    exact (congrArg IsWeakEquivalence (toUnit_unique _ _)).mp
      (isWeakEquivalence_toUnit_zeroCells hC (op (shiftLevels.obj (pairIndex ⦋0⦌ ⦋0⦌))))
  refine (isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence h ((unitColumn C).app d))
    |>.of_comp_right ?_
  rw [pinnedDegenerate, hoPullback.lift_snd]
  exact isWeakEquivalence_id _

omit hC in
/-- The degenerate pinned object moves with the label. -/
theorem pinnedDegenerate_label (g : @Quiver.Hom SegalGamma _ ((0 : ℕ)) r) :
    pinnedDegenerate (C := C) 0 ≫ (headPins C).map
        (X := Index.mk (0 : ℕ) (pairIndex ⦋0⦌ ⦋0⦌)) (Y := Index.mk r (pairIndex ⦋0⦌ ⦋0⦌))
          (g, 𝟙 _) =
      pinnedDegenerate r := by
  let f : Index.mk (0 : ℕ) (pairIndex ⦋0⦌ ⦋0⦌) ⟶ Index.mk r (pairIndex ⦋0⦌ ⦋0⦌) := (g, 𝟙 _)
  have hl : ∀ K, (cellsAt C K).map f = (C.map g).app (op (K.obj (pairIndex ⦋0⦌ ⦋0⦌))) := fun K ↦ by
    change (C.map g).app _ ≫ (C.obj _).map (K.op.map (𝟙 _)) = _
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  refine (hoPullback.lift_map _ _ _ _ ((cellsMap C shiftHead).naturality f).symm
    ((unitColumn C).naturality f).symm).trans (hoPullback.lift_congr _ ?_ (Category.comp_id _))
  rw [hl, Category.assoc, (C.map g).naturality collapseHead.op, ← Category.assoc, ← hl colLevels]
  exact congrArg (· ≫ _) (((unitColumn C).naturality f).symm.trans (Category.id_comp _))

/-- On rows without height the décalage is the cells with a head at the unit. -/
theorem isWeakEquivalence_toHeadPins (a : SimplexCategory) :
    IsWeakEquivalence ((toHeadPins C).app (Index.mk r (pairIndex a ⦋0⦌))) := by
  let d := Index.mk r (pairIndex a ⦋0⦌)
  let E := (C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)
  have hK := fun K ↦ Codiagonal.kanComplex_cellsAt hC K d
  have := hK shiftLevels; have := hK colLevels; have := hK (𝟭 _); have := hK Codiagonal.rowLevels
  have : SSet.KanComplex E := hC.kan ((0 : ℕ), _)
  have hi : IsIso (Codiagonal.rowCollapse.app (pairIndex a ⦋0⦌)) :=
    (isIso_pi_iff _).2 fun i ↦ by
      fin_cases i
      · exact inferInstanceAs (IsIso (𝟙 a))
      · refine ⟨𝟙 _, ?_, ?_⟩ <;> exact hom_zero_ext _ _
  have hα : IsWeakEquivalence ((cellsMap C Codiagonal.rowCollapse).app d) := by
    rw [Codiagonal.cellsMap_app]
    exact isWeakEquivalence_of_isIso _
  have : SSet.KanComplex (((Functor.const (Index 2)).obj E).obj d) := hC.kan ((0 : ℕ), _)
  exact isWeakEquivalence_map_snd_snd ((cellsMap C shiftTail).app d)
    ((cellsMap C shiftHead).app d) ((cellsMap C Codiagonal.rowCollapse).app d)
    ((unitColumn C).app d) hα

/-- **In the décalage an edge out of the unit is its end.** -/
theorem isWeakEquivalence_decalage_end (g : @Quiver.Hom SegalGamma _ ((0 : ℕ)) r) :
    let H := hoPullbackFunctor (decalageLeg C) (unitLeg C)
    IsWeakEquivalence (hoPullback.fst (H.map (vertexIndex r (edgePlace 0)))
        (H.map (X := Index.mk (0 : ℕ) (pairIndex ⦋0⦌ ⦋0⦌)) (Y := Index.mk r (pairIndex ⦋0⦌ ⦋0⦌))
          (g, 𝟙 _)) ≫ H.map (vertexIndex r (edgePlace 1))) := by
  intro H
  let d := Index.mk (0 : ℕ) (pairIndex ⦋0⦌ ⦋0⦌)
  let f : d ⟶ Index.mk r (pairIndex ⦋0⦌ ⦋0⦌) := (g, 𝟙 _)
  have kP : ∀ x, SSet.KanComplex ((headPins C).obj x) := fun x ↦
    have := Codiagonal.kanComplex_cellsAt hC shiftLevels x
    have := Codiagonal.kanComplex_cellsAt hC colLevels x
    have : SSet.KanComplex (((Functor.const (Index 2)).obj
      ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex))).obj x) := hC.kan ((0 : ℕ), _)
    kanComplex_hoPullback _ _
  have kD : ∀ x, SSet.KanComplex (H.obj x) := Codiagonal.kanComplex_decalageDiagram hC
  have : SSet.KanComplex ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) := hC.kan ((0 : ℕ), _)
  have hP : IsWeakEquivalence (hoPullback.fst ((headPins C).map (vertexIndex r (edgePlace 0)))
      ((headPins C).map f) ≫ (headPins C).map (vertexIndex r (edgePlace 1))) :=
    (isWeakEquivalence_fst_comp_iff (isWeakEquivalence_id _) (isWeakEquivalence_id _)
      (isWeakEquivalence_pinnedDegenerate_zero hC)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (pinnedDegenerate_label r g).symm)).1
        (isWeakEquivalence_headPins_end hC r)
  exact (isWeakEquivalence_fst_comp_iff (isWeakEquivalence_toHeadPins hC r _)
    (isWeakEquivalence_toHeadPins hC r _) (isWeakEquivalence_toHeadPins hC 0 _)
    ((toHeadPins C).naturality _) ((toHeadPins C).naturality _) ((toHeadPins C).naturality f)).2 hP

/-- **In the replacement of the décalage an edge out of the unit is its end.** -/
theorem isWeakEquivalence_levels_decalage_end :
    let D := Codiagonal.decalage C
    IsWeakEquivalence (hoPullback.fst
        ((levelEvalMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌)).app D)
        ((levelUnit ⦋0⦌ ⦋0⦌).app D) ≫
      (levelEvalMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)).app D) := by
  intro D
  have hD : IsTarget D := Codiagonal.isTarget_decalage hC
  have kL : ∀ (r : ℕ) (k : (Fin 2 → SimplexCategory)ᵒᵖ),
      SSet.KanComplex ((Codiagonal.levels D r).obj k) := fun r k ↦ Codiagonal.kanComplex_level hD k
  have kD : ∀ x, SSet.KanComplex ((hoPullbackFunctor (decalageLeg C) (unitLeg C)).obj x) :=
    Codiagonal.kanComplex_decalageDiagram hC
  let x : (Fin 2 → SimplexCategory)ᵒᵖ := op (pairIndex ⦋0⦌ ⦋0⦌)
  have kR : ∀ (r : ℕ) (k : (Fin 2 → SimplexCategory)ᵒᵖ),
      SSet.KanComplex ((D.obj (r : SegalGamma)).obj k) := fun r k ↦ hD.kan ((r : SegalGamma), k)
  let g : @Quiver.Hom SegalGamma _ ((0 : ℕ)) ((1 : ℕ)) := SegalGamma.unitHom (1 : ℕ)
  have ho : (D.map g).app x ≫ (Codiagonal.toLevels D 1).app x =
      (Codiagonal.toLevels D 0).app x ≫ (levelUnit ⦋0⦌ ⦋0⦌).app D := by
    have h := (Canon.InjectiveReplacement.unit (Functor.uncurry.obj D)).naturality
      (X := Index.mk (0 : ℕ) (pairIndex ⦋0⦌ ⦋0⦌)) (Y := Index.mk (1 : ℕ) (pairIndex ⦋0⦌ ⦋0⦌))
      (g, 𝟙 _)
    have e : (Functor.uncurry.obj D).map (X := Index.mk (0 : ℕ) (pairIndex ⦋0⦌ ⦋0⦌))
        (Y := Index.mk (1 : ℕ) (pairIndex ⦋0⦌ ⦋0⦌)) (g, 𝟙 _) = (D.map g).app x := by
      change (D.map g).app x ≫ (D.obj _).map (𝟙 x) = _
      rw [CategoryTheory.Functor.map_id]
      exact Category.comp_id _
    rw [e] at h
    exact h
  exact (isWeakEquivalence_fst_comp_iff (Codiagonal.isWeakEquivalence_toLevels D 1 _)
    (Codiagonal.isWeakEquivalence_toLevels D 1 x) (Codiagonal.isWeakEquivalence_toLevels D 0 x)
    ((Codiagonal.toLevels D 1).naturality (edgePlace 0).op)
    ((Codiagonal.toLevels D 1).naturality (edgePlace 1).op) ho).1
      (isWeakEquivalence_decalage_end hC 1 g)

omit hC in
/-- **A horizontal edge over the grids starting at the unit is its end.** -/
theorem isWeakEquivalence_closedHor_end {Z : Canon.GammaSpace.{0} 3}
    (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace) (hZ' : Canon.IsInjectivelyFibrant Z)
    (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((hoPullbackFunctor.fst _ _ ≫
      gridValueMap Z Codiagonal.decalageFunctor
        (levelEvalMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)) :
          closedHor Z ⟶ gridObjects Z).app q) := by
  have hD := isTarget_gridDecalage hZ hZ' q
  let D := Codiagonal.decalage ((gridPower Z).obj q)
  have kL : ∀ m a b,
      SSet.KanComplex ((gridValue Z Codiagonal.decalageFunctor (levelEval m a b)).obj q) :=
    fun m a b ↦ kanComplex_levelEval a b D hD
  have := kanComplex_unitObjects hZ hZ' q
  have : SSet.KanComplex ((gridObjects Z).obj q) := kL 1 ⦋0⦌ ⦋0⦌
  have : ∀ m a b, SSet.KanComplex ((levelEval m a b).obj D) :=
    fun m a b ↦ kanComplex_levelEval a b D hD
  have : SSet.KanComplex ((totalEval 0 ⦋0⦌).obj D) := Codiagonal.kanComplex_obj hD _
  have hκ : IsWeakEquivalence ((restrictPoint 0).app D) := by
    have := Codiagonal.isIso_restrict_zero D 0
    exact isWeakEquivalence_of_isIso
      (Codiagonal.restrict D 0 (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (Codiagonal.isBelow_point _ _))
  exact (isWeakEquivalence_fst_comp_iff (o := (objectUnit Z).app q) (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) hκ ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _)).2
      (isWeakEquivalence_levels_decalage_end (isTarget_gridPower hZ hZ' q))

end FusionFieldTheory.CosliceTwo
