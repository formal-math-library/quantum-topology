import Canon.CobordismLow.DimensionTwo.Proofs.Generation.MemberClasses
import Canon.CobordismProgram.Retract.Proofs.Formal.Collapse
import Canon.CobordismSingularities.LoopMorphisms
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Homotopy

/-!
# Maps out of pointed cells

A map out of the pointed cell of multi-index `c` with the part `B` going to the unit is a cell of
multi-index `c` with one label whose restriction along every morphism of `B` comes from no label.
A family of such cells over a simplicial set `K` gives a map out of the product of the pointed
cell with `K`, so an edge between two such cells gives a homotopy of their maps out of the pointed
cell, compatible with maps of multi-indices, and cells in one component are equivalences for a
target together.

## Main definitions

* `CobordismSingularities.topIndex c`, `partArrow`, `labelArrow`: the indices and arrows.
* `CobordismSingularities.UnitPart.IsTrivialFamily B g`: a family of cells with trivial boundary.
* `CobordismSingularities.UnitPart.familyHom B g hg`: the map out of the product with the
  parameters.
* `CobordismSingularities.UnitPart.trivialCells B F`: the space of cells with trivial boundary.
* `CobordismSingularities.UnitPart.cellHom B p`: the map out of the pointed cell of a vertex.

## Main results

* `CobordismSingularities.UnitPart.hom_ext`: maps out of a pointed cell are determined by
  their cells.
* `CobordismSingularities.UnitPart.insertParam_zero_edgeHom`, `insertParam_one_edgeHom`: the ends
  of the homotopy of an edge.
* `CobordismSingularities.UnitPart.isEquivFor_cellHom_iff`: cells in one component.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  CobordismLow.Local
open CobordismProgram.Retract (IsEquivFor)

noncomputable section

namespace CobordismSingularities

variable {n : ℕ}

/-- The index of the cells of multi-index `c` with one label. -/
abbrev topIndex (c : Fin n → SimplexCategory) : Index n := Index.mk 1 c

/-- The arrow that sends the label to `j` and restricts along `φ`. -/
abbrev labelArrow {c : Fin n → SimplexCategory} (d : Index n) (φ : d.2.unop ⟶ c)
    (j : Fin (Nat.succ d.1)) : topIndex c ⟶ d :=
  (SegalGamma.ofFun (m := 1) (m' := (d.1 : ℕ)) fun _ => j, φ.op)

/-- The arrow that keeps the label and restricts along `φ`. -/
abbrev partArrow {c l : Fin n → SimplexCategory} (φ : l ⟶ c) : topIndex c ⟶ topIndex l :=
  (𝟙 (topIndex c).1, φ.op)

/-- The arrow that forgets the label and restricts along `φ`. -/
abbrev forgetArrow {c l : Fin n → SimplexCategory} (φ : l ⟶ c) : topIndex c ⟶ topIndex l :=
  labelArrow (topIndex l) φ 0

/-- Forgetting the label and moving the labels is labelling by the base point. -/
theorem forgetArrow_comp {c l : Fin n → SimplexCategory} (φ : l ⟶ c) {d : Index n}
    (a : topIndex l ⟶ d) : forgetArrow φ ≫ a = labelArrow d (a.2.unop ≫ φ) 0 := by
  refine Prod.ext (SegalGamma.hom_ext fun t => ?_) rfl
  induction t using Fin.cases with
  | zero => exact a.1.hom.map_point
  | succ t => exact a.1.hom.map_point

/-- Moving the labels of a labelled restriction. -/
theorem labelArrow_comp {c : Fin n → SimplexCategory} {d d' : Index n} (φ : d.2.unop ⟶ c)
    (j : Fin (Nat.succ d.1)) (f : d ⟶ d') :
    labelArrow d φ j ≫ f = labelArrow d' (f.2.unop ≫ φ) (f.1.hom.toFun j) := by
  refine Prod.ext (SegalGamma.hom_ext fun t => ?_) rfl
  induction t using Fin.cases with
  | zero => exact f.1.hom.map_point
  | succ t => rfl

namespace UnitPart

variable {c : Fin n → SimplexCategory} (B : UnitPart c) {F G : Diagram n} {K K' : SSet.{0}}

/-- A family of cells over `K` with trivial boundary on the part `B`: its restriction along each
morphism of `B` is unchanged when the label is forgotten. -/
def IsTrivialFamily (g : K ⟶ F.obj (topIndex c)) : Prop :=
  ∀ ⦃l : Fin n → SimplexCategory⦄ (φ : l ⟶ c), B.Mem φ →
    g ≫ F.map (forgetArrow φ) = g ≫ F.map (partArrow φ)

variable {B}

/-- On a morphism of the part a family with trivial boundary only sees the base point. -/
theorem IsTrivialFamily.map_eq {g : K ⟶ F.obj (topIndex c)} (hg : B.IsTrivialFamily g)
    {d : Index n} (φ : d.2.unop ⟶ c) (hφ : B.Mem φ) (j : Fin (Nat.succ d.1)) :
    g ≫ F.map (labelArrow d φ j) = g ≫ F.map (labelArrow d φ 0) := by
  let a : topIndex d.2.unop ⟶ d :=
    (SegalGamma.ofFun (m := 1) (m' := (d.1 : ℕ)) fun _ => j, 𝟙 d.2)
  have ej : partArrow φ ≫ a = labelArrow d φ j := Prod.ext (Category.id_comp _) (Category.comp_id _)
  have e0 : forgetArrow φ ≫ a = labelArrow d φ 0 := by
    rw [forgetArrow_comp]
    exact congrArg (labelArrow d · 0) (Category.id_comp φ)
  rw [← ej, ← e0, F.map_comp, F.map_comp, ← Category.assoc, ← hg φ hφ, Category.assoc]

variable (B)

/-- The map out of the product of the pointed cell with the parameters given by a family of cells
with trivial boundary. -/
def familyHom (g : K ⟶ F.obj (topIndex c)) (hg : B.IsTrivialFamily g) :
    pointedCellDiagram.{0} B ⋙ tensorRight K ⟶ F where
  app d :=
    { app := fun L => ↾fun z => (g ≫ F.map (labelArrow d z.1.down.1.1 z.1.down.1.2)).app L z.2
      naturality := fun L L' w => by
        ext z
        exact NatTrans.naturality_apply (g ≫ F.map (labelArrow d z.1.down.1.1 z.1.down.1.2)) w z.2 }
  naturality d d' f := by
    classical
    ext L z
    let φ := z.1.down.1.1
    let j := z.1.down.1.2
    show (g ≫ F.map (labelArrow d' (f.2.unop ≫ φ)
        (if B.Mem (f.2.unop ≫ φ) then 0 else f.1.hom.toFun j))).app L z.2 =
      ((g ≫ F.map (labelArrow d φ j)) ≫ F.map f).app L z.2
    rw [Category.assoc, ← F.map_comp, labelArrow_comp]
    split
    next hB => rw [hg.map_eq _ hB (f.1.hom.toFun j)]
    next hB => rfl

/-- The space of cells of `F` of multi-index `c` with one label and with trivial boundary. -/
def trivialCells (F : Diagram n) : (F.obj (topIndex c)).Subcomplex where
  obj L := {x | ∀ ⦃l : Fin n → SimplexCategory⦄ (φ : l ⟶ c), B.Mem φ →
    (F.map (forgetArrow φ)).app L x = (F.map (partArrow φ)).app L x}
  map {_ _} w x hx l φ hφ :=
    ((NatTrans.naturality_apply (F.map (forgetArrow φ)) w x).trans
      (congrArg ((F.obj (topIndex l)).map w) (hx φ hφ))).trans
      (NatTrans.naturality_apply (F.map (partArrow φ)) w x).symm

variable {B}

/-- The simplices of the space of cells with trivial boundary give families. -/
theorem isTrivialFamily_of_mem {L : SimplexCategoryᵒᵖ} {x : (F.obj (topIndex c)).obj L}
    (hx : x ∈ (B.trivialCells F).obj L) : B.IsTrivialFamily (SSet.yonedaEquiv.symm x) :=
  fun l φ hφ => SSet.yonedaEquiv.injective
    (by rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact hx φ hφ)

variable (B) in
/-- The map out of a pointed cell given by a vertex with trivial boundary. -/
def cellHom (p : (F.obj (topIndex c)) _⦋0⦌) (hp : p ∈ (B.trivialCells F).obj (op ⦋0⦌)) :
    pointedCellDiagram.{0} B ⟶ F :=
  insertParam _ (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{0}))) ≫
    B.familyHom _ (isTrivialFamily_of_mem hp)

/-- The value of the map of a vertex at a label and a morphism. -/
theorem cellHom_app_apply (p : (F.obj (topIndex c)) _⦋0⦌)
    (hp : p ∈ (B.trivialCells F).obj (op ⦋0⦌)) (d : Index n) (L : SimplexCategoryᵒᵖ)
    (z : ((pointedCellDiagram.{0} B).obj d).obj L) :
    ((B.cellHom p hp).app d).app L z =
      (F.map (labelArrow d z.down.1.1 z.down.1.2)).app L
        ((F.obj (topIndex c)).map (SimplexCategory.const L.unop ⦋0⦌ 0).op p) := by
  refine congrArg ((F.map (labelArrow d z.down.1.1 z.down.1.2)).app L) ?_
  show (F.obj (topIndex c)).map _ p = (F.obj (topIndex c)).map _ p
  exact congrArg (fun w => (F.obj (topIndex c)).map w p)
    (congrArg Quiver.Hom.op (Subsingleton.elim _ _))

open scoped Classical in
variable (B) in
/-- The top element of a pointed cell. -/
def top : ((pointedCellDiagram.{0} B).obj (topIndex c)) _⦋0⦌ :=
  ULift.up ⟨(𝟙 c, if B.Mem (𝟙 c) then 0 else 1), fun h => if_pos h⟩

/-- A pointed cell is generated by its top element. -/
theorem map_top (d : Index n) (z : {p : (d.2.unop ⟶ c) × Fin (Nat.succ d.1) //
    B.Mem p.1 → p.2 = 0}) :
    ((pointedCellDiagram.{0} B).map (labelArrow d z.1.1 z.1.2)).app (op ⦋0⦌) B.top =
      ULift.up z := by
  classical
  refine congrArg ULift.up (Subtype.ext (Prod.ext (Category.comp_id _) ?_))
  show (if B.Mem (z.1.1 ≫ 𝟙 c) then (0 : Fin (Nat.succ d.1))
    else (SegalGamma.ofFun (m := 1) (m' := (d.1 : ℕ)) fun _ => z.1.2).hom.toFun
      (if B.Mem (𝟙 c) then 0 else 1)) = z.1.2
  rw [Category.comp_id]
  split
  next h => exact (z.2 h).symm
  next h =>
    rw [if_neg fun h' => h ((iff_of_eq (congrArg (fun t => B.Mem t) (Category.comp_id _))).1
      (B.comp z.1.1 h'))]
    rfl

/-- The top element has trivial boundary, and so has its image under every map. -/
theorem app_top_mem (σ : pointedCellDiagram.{0} B ⟶ F) :
    (σ.app (topIndex c)).app (op ⦋0⦌) B.top ∈ (B.trivialCells F).obj (op ⦋0⦌) := by
  classical
  intro l φ hφ
  have key : ∀ a : topIndex c ⟶ topIndex l, a.2 = φ.op →
      ((pointedCellDiagram.{0} B).map a).app (op ⦋0⦌) B.top =
        ULift.up ⟨(φ, 0), fun _ => rfl⟩ := fun a ha => by
    refine congrArg ULift.up (Subtype.ext (Prod.ext ?_ (if_pos ?_)))
    · show a.2.unop ≫ 𝟙 c = φ
      rw [ha, Category.comp_id]
      rfl
    · show B.Mem (a.2.unop ≫ 𝟙 c)
      rw [ha, Category.comp_id]
      exact hφ
  refine ((ConcreteCategory.congr_hom (NatTrans.congr_app (σ.naturality (forgetArrow φ)) _)
      B.top).symm.trans ?_).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (σ.naturality (partArrow φ)) _) B.top)
  exact congrArg ((σ.app (topIndex l)).app (op ⦋0⦌))
    ((key (forgetArrow φ) rfl).trans (key (partArrow φ) rfl).symm)

/-- Maps out of a pointed cell agree when they agree at the top element. -/
theorem hom_ext {σ τ : pointedCellDiagram.{0} B ⟶ F}
    (h : (σ.app (topIndex c)).app (op ⦋0⦌) B.top = (τ.app (topIndex c)).app (op ⦋0⦌) B.top) :
    σ = τ := by
  ext d L z
  have e : ∀ ρ : pointedCellDiagram.{0} B ⟶ F, (ρ.app d).app L z =
      (F.obj d).map (SimplexCategory.const L.unop ⦋0⦌ 0).op
        ((F.map (labelArrow d z.down.1.1 z.down.1.2)).app (op ⦋0⦌)
          ((ρ.app (topIndex c)).app (op ⦋0⦌) B.top)) := fun ρ => by
    refine (NatTrans.naturality_apply (ρ.app d) (SimplexCategory.const L.unop ⦋0⦌ 0).op
      (ULift.up z.down : ((pointedCellDiagram.{0} B).obj d) _⦋0⦌)).trans (congrArg _ ?_)
    refine (congrArg ((ρ.app d).app (op ⦋0⦌)) (map_top d z.down).symm).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (ρ.naturality (labelArrow d z.down.1.1 z.down.1.2)) _) B.top
  exact (e σ).trans ((congrArg _ (congrArg _ h)).trans (e τ).symm)

/-- The map of a vertex sends the top element to it. -/
theorem cellHom_app_top (p : (F.obj (topIndex c)) _⦋0⦌)
    (hp : p ∈ (B.trivialCells F).obj (op ⦋0⦌)) :
    ((B.cellHom p hp).app (topIndex c)).app (op ⦋0⦌) B.top = p := by
  classical
  refine (cellHom_app_apply p hp _ _ _).trans ?_
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]
  show (F.map (labelArrow (topIndex c) (𝟙 c) (if B.Mem (𝟙 c) then 0 else 1))).app _ p = p
  have e : labelArrow (topIndex c) (𝟙 c) 1 = 𝟙 (topIndex c) := by
    refine Prod.ext (SegalGamma.hom_ext fun t => ?_) rfl
    induction t using Fin.cases with
    | zero => rfl
    | succ t => fin_cases t; rfl
  have e' : partArrow (𝟙 c) = 𝟙 (topIndex c) := rfl
  split
  next h =>
    refine (hp (𝟙 c) h).trans ?_
    rw [e', F.map_id]
    rfl
  next h =>
    rw [e, F.map_id]
    rfl

/-- The map of a vertex followed by a map of diagrams. -/
theorem cellHom_comp (p : (F.obj (topIndex c)) _⦋0⦌)
    (hp : p ∈ (B.trivialCells F).obj (op ⦋0⦌)) (η : F ⟶ G) {q : (G.obj (topIndex c)) _⦋0⦌}
    (hq : q ∈ (B.trivialCells G).obj (op ⦋0⦌)) (e : (η.app _).app _ p = q) :
    B.cellHom p hp ≫ η = B.cellHom q hq :=
  hom_ext ((congrArg ((η.app _).app _) (cellHom_app_top p hp)).trans
    (e.trans (cellHom_app_top q hq).symm))

/-- The cell with trivial boundary of a `Γ`-object gives the same map as its evaluation. -/
theorem cellNat_eq_cellHom {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (p : ((A.obj (1 : ℕ)).obj (op c)) _⦋0⦌) (hp : B.IsTrivialOn p)
    (hp' : p ∈ (B.trivialCells (Functor.uncurry.obj A)).obj (op ⦋0⦌)) :
    B.cellNat p hp = B.cellHom (F := Functor.uncurry.obj A) p hp' := by
  classical
  refine hom_ext (Eq.trans ?_ (cellHom_app_top (F := Functor.uncurry.obj A) p hp').symm)
  show ((A.obj (1 : ℕ)).obj (op c)).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
      (((A.map (SegalGamma.ofFun (m := 1) (m' := 1) fun _ =>
        if B.Mem (𝟙 c) then 0 else 1)).app (op c)).app _
          (((A.obj (1 : ℕ)).map (𝟙 c).op).app _ p)) = p
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]
  split
  next h =>
    refine (hp (𝟙 c) h).trans ?_
    rw [op_id, CategoryTheory.Functor.map_id]
    rfl
  next h =>
    have e : SegalGamma.ofFun (m := 1) (m' := 1) (fun _ => 1) = 𝟙 _ :=
      SegalGamma.hom_ext fun t => by
      induction t using Fin.cases with
      | zero => rfl
      | succ t => fin_cases t; rfl
    rw [e, op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    rfl

/-- The cells with trivial boundary of a `Γ`-object. -/
theorem mem_trivialCells_of_isTrivialOn {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    {p : ((A.obj (1 : ℕ)).obj (op c)) _⦋0⦌} (hp : B.IsTrivialOn p) :
    p ∈ (B.trivialCells (Functor.uncurry.obj A)).obj (op ⦋0⦌) := fun l φ hφ => by
  show ((A.obj (1 : ℕ)).map φ.op).app _ (((A.map (SegalGamma.ofFun (m := 1) (m' := 1) fun _ =>
      0)).app (op c)).app _ p) = ((A.obj (1 : ℕ)).map φ.op).app _
        (((A.map (@CategoryStruct.id SegalGamma _ (1 : ℕ))).app (op c)).app _ p)
  rw [CategoryTheory.Functor.map_id]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app ((A.map (SegalGamma.ofFun (m := 1)
    (m' := 1) fun _ => 0)).naturality φ.op) _) p).symm.trans (hp φ hφ)

/-! ### Cells in one component -/

section Path

variable {p q : (B.trivialCells F : SSet.{0}) _⦋0⦌}

/-- An edge of cells with trivial boundary, as a map out of the cylinder of the pointed cell. -/
def edgeHom (e : SSet.Edge p q) : pointedCellDiagram.{0} B ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ F :=
  B.familyHom _ (isTrivialFamily_of_mem e.edge.2)

/-- The end of the cylinder at a vertex of the parameters is the map of the cell there. -/
theorem insertParam_edgeHom (e : SSet.Edge p q) (i : Fin 2) (r : (B.trivialCells F : SSet.{0}) _⦋0⦌)
    (hr : (F.obj (topIndex c)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op e.edge.1 = r.1) :
    insertParam _ (SSet.stdSimplex.obj₀Equiv.symm i) ≫ edgeHom e = B.cellHom r.1 r.2 := by
  refine hom_ext (Eq.trans ?_ (cellHom_app_top r.1 r.2).symm)
  refine Eq.trans ?_ ((cellHom_app_top r.1 r.2).trans rfl)
  refine Eq.trans ?_ (cellHom_app_apply r.1 r.2 _ _ _).symm
  refine congrArg ((F.map (labelArrow (topIndex c) B.top.down.1.1 B.top.down.1.2)).app _) ?_
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]
  refine Eq.trans ?_ hr
  show (F.obj (topIndex c)).map _ e.edge.1 = (F.obj (topIndex c)).map _ e.edge.1
  exact congrArg (fun w => (F.obj (topIndex c)).map w e.edge.1)
    (congrArg Quiver.Hom.op (by ext k; rfl))

/-- The cylinder starts at the first cell. -/
theorem insertParam_zero_edgeHom (e : SSet.Edge p q) :
    insertParam _ (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ edgeHom e =
      B.cellHom p.1 p.2 := by
  refine insertParam_edgeHom e 0 p ((congrArg (fun w => (F.obj (topIndex c)).map w e.edge.1)
    (congrArg Quiver.Hom.op ?_)).trans (congrArg Subtype.val e.src_eq))
  decide

/-- The cylinder stops at the second cell. -/
theorem insertParam_one_edgeHom (e : SSet.Edge p q) :
    insertParam _ (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ edgeHom e =
      B.cellHom q.1 q.2 := by
  refine insertParam_edgeHom e 1 q ((congrArg (fun w => (F.obj (topIndex c)).map w e.edge.1)
    (congrArg Quiver.Hom.op ?_)).trans (congrArg Subtype.val e.tgt_eq))
  decide

/-- **Cells in one component restrict homotopically.** -/
theorem isHomotopic_precomp_cellHom (h : SSet.π₀.mk p = SSet.π₀.mk q) (Z : Diagram n) :
    Canon.IsHomotopic (Canon.mapSpace.precomp (B.cellHom p.1 p.2) Z)
      (Canon.mapSpace.precomp (B.cellHom q.1 q.2) Z) := by
  rw [SSet.π₀.mk_eq_mk_iff] at h
  induction h with
  | rel a b e =>
    obtain ⟨e⟩ := e
    exact .of_homotopy _
      (Canon.mapSpace.ι₀_precompHomotopy (H := edgeHom e) (fun d =>
        NatTrans.congr_app (insertParam_zero_edgeHom e) d) Z)
      (Canon.mapSpace.ι₁_precompHomotopy (H := edgeHom e) (fun d =>
        NatTrans.congr_app (insertParam_one_edgeHom e) d) Z)
  | refl a => exact .of_eq rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

/-- **Cells in one component are equivalences for a target together.** -/
theorem isEquivFor_cellHom_iff {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (h : SSet.π₀.mk p = SSet.π₀.mk q) :
    IsEquivFor C (B.cellHom p.1 p.2) ↔ IsEquivFor C (B.cellHom q.1 q.2) :=
  ⟨fun hp => hp.congr_isHomotopic (isHomotopic_precomp_cellHom h _),
    fun hq => hq.congr_isHomotopic (isHomotopic_precomp_cellHom h _).symm⟩

end Path

end UnitPart

end CobordismSingularities

end
