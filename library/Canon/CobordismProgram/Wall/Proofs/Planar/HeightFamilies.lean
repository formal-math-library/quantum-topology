import Canon.CobordismProgram.Wall.Proofs.Planar.StandardSheets
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.CommonGrid
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.EdgeParam
import Canon.Lemmas.SSet.KanHomotopy
import Mathlib.AlgebraicTopology.SimplicialSet.Finite

/-!
# Families of heights over simplicial sets

A bounded height over each simplex of a simplicial set, natural in the simplex, is a map to the
sheets with rising walls with a given label, through the standard sheets.  A family over the
cylinder is a homotopy between those of its ends, and the chain read at a simplex is the same at
both ends.  A family whose intervals are inside those of another with the same height is joined to
it by moving the intervals linearly.

## Main definitions

* `CobordismProgram.Walls.Planar.BoundedHeight q a`: a grid with a bounded height.
* `CobordismProgram.Walls.Planar.HeightFamily q S`: bounded heights over the simplices.
* `CobordismProgram.Walls.Planar.HeightFamily.Joined`: ends of a family over the cylinder.

## Main results

* `CobordismProgram.Walls.Planar.HeightFamily.nonempty_homotopy`: joined families are homotopic.
* `CobordismProgram.Walls.Planar.HeightFamily.joined_of_refines`: shrinking the intervals.
* `CobordismProgram.Walls.Planar.eventually_forall_simplices`: uniformity over finitely many
  simplices.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat
open CobordismLow (Opens.fieldBord Local.Index)
open CobordismProgram.Chains (Chain)

noncomputable section

namespace CobordismProgram.Walls.Planar

open CobordismLow

/-- Over finitely many simplices a natural property which holds eventually at each simplex holds
eventually at all of them. -/
theorem eventually_forall_simplices {S : SSet.{0}} [S.Finite] {α : Type*} {l : Filter α}
    (P : ∀ {L : SimplexCategoryᵒᵖ}, S.obj L → α → Prop)
    (hmap : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : S.obj L) (x : α),
      P z x → P (S.map f z) x)
    (h : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L), ∀ᶠ x in l, P z x) :
    ∀ᶠ x in l, ∀ (L : SimplexCategoryᵒᵖ) (z : S.obj L), P z x := by
  have hN : ∀ᶠ x in l, ∀ y : S.N, P y.simplex x := eventually_all.2 fun y ↦ h y.simplex
  filter_upwards [hN] with x hx L z
  obtain ⟨L⟩ := L
  induction L using SimplexCategory.rec with | _ n
  obtain ⟨m, f, -, y, rfl⟩ := S.exists_nonDegenerate z
  exact hmap _ _ _ (hx (SSet.N.mk _ y.2))

/-- The combination of two grids by nothing is the first. -/
theorem combine_eq_of_eq_zero {n l : ℕ} {k : Fin n → ℕ} (I J : IntervalGrid k l)
    {u : C(TopologicalSimplex l, unitInterval)} (hu : ∀ s, (u s : ℝ) = 0) : I.combine J u = I := by
  funext i
  ext j s <;> simp [IntervalGrid.combine, IntervalFamily.combine, hu]

/-- The combination of two grids by everything is the second. -/
theorem combine_eq_of_eq_one {n l : ℕ} {k : Fin n → ℕ} (I J : IntervalGrid k l)
    {u : C(TopologicalSimplex l, unitInterval)} (hu : ∀ s, (u s : ℝ) = 1) : I.combine J u = J := by
  funext i
  ext j s <;> simp [IntervalGrid.combine, IntervalFamily.combine, hu]

variable {m : ℕ} {q : (Fin 2 → SimplexCategory)ᵒᵖ} {a b c : SimplexCategory}

/-- A height on smaller intervals is a height. -/
theorem IsSheetHeight.mono {I J : IntervalGrid (fun i ↦ (q.unop i).len) a.len}
    {F : (Fin 2 → ℝ) × TopologicalSimplex a.len → ℝ} (h : IsSheetHeight I F)
    (hlo : ∀ i j s, (I i).lo j s ≤ (J i).lo j s) (hhi : ∀ i j s, (J i).hi j s ≤ (I i).hi j s) :
    IsSheetHeight J F :=
  have hbox : J.box ⊆ I.box := fun z hz i ↦
    ⟨(hlo i 0 z.2).trans_lt (hz i).1, (hz i).2.trans_le (hhi i _ z.2)⟩
  { smooth := h.smooth.mono hbox
    rises := fun z hz ↦ h.rises z (hbox hz)
    cut₀ := fun z hz j hj ↦
      h.cut₀ z (hbox hz) j ⟨(hlo 0 j z.2).trans hj.1, hj.2.trans (hhi 0 j z.2)⟩
    cut₁ := fun z hz j hj ↦
      h.cut₁ z (hbox hz) j ⟨(hlo 1 j z.2).trans hj.1, hj.2.trans (hhi 1 j z.2)⟩ }

/-- The intervals of one radius about given centres. -/
def centredGrid {n l : ℕ} {k : Fin n → ℕ}
    (e : ∀ i, Fin (k i + 1) → TopologicalSimplex l → ℝ) (hc : ∀ i j, Continuous (e i j))
    (hm : ∀ i s, Monotone fun j ↦ e i j s) {r : ℝ} (hr : 0 < r) : IntervalGrid k l := fun i ↦
  { lo := fun j s ↦ e i j s - r
    hi := fun j s ↦ e i j s + r
    continuous_lo := fun j ↦ (hc i j).sub continuous_const
    continuous_hi := fun j ↦ (hc i j).add continuous_const
    lo_lt_hi := fun _ _ ↦ by linarith
    monotone_lo := fun s _ _ h ↦ sub_le_sub_right (hm i s h) r
    monotone_hi := fun s _ _ h ↦ add_le_add_left (hm i s h) r }

/-- The centres of the intervals of one radius. -/
@[simp]
theorem mid_centredGrid {n l : ℕ} {k : Fin n → ℕ}
    (e : ∀ i, Fin (k i + 1) → TopologicalSimplex l → ℝ) (hc : ∀ i j, Continuous (e i j))
    (hm : ∀ i s, Monotone fun j ↦ e i j s) {r : ℝ} (hr : 0 < r) (i : Fin n) (j : Fin (k i + 1))
    (s : TopologicalSimplex l) : (centredGrid e hc hm hr i).mid j s = e i j s := by
  simp only [IntervalFamily.mid, centredGrid]
  ring

/-! ### Bounded heights -/

/-- A grid with a bounded height of sheets with rising walls. -/
structure BoundedHeight (q : (Fin 2 → SimplexCategory)ᵒᵖ) (a : SimplexCategory) where
  /-- The grid. -/
  grid : IntervalGrid (fun i ↦ (q.unop i).len) a.len
  /-- The height. -/
  height : (Fin 2 → ℝ) × TopologicalSimplex a.len → ℝ
  isSheetHeight : IsSheetHeight grid height
  isBounded : Bornology.IsBounded (height '' grid.box)

namespace BoundedHeight

/-- Bounded heights with one grid and equal over the box. -/
structure Same (X Y : BoundedHeight q a) : Prop where
  grid_eq : X.grid = Y.grid
  eqOn : EqOn X.height Y.height X.grid.box

/-- A bounded height is the same as itself. -/
theorem Same.refl (X : BoundedHeight q a) : X.Same X := ⟨rfl, eqOn_refl _ _⟩

/-- Being the same is transitive. -/
theorem Same.trans {X Y Z : BoundedHeight q a} (h : X.Same Y) (h' : Y.Same Z) : X.Same Z :=
  ⟨h.grid_eq.trans h'.grid_eq, h.eqOn.trans (h.grid_eq ▸ h'.eqOn)⟩

/-- The bounded height pulled back along a map of simplices. -/
def pull (X : BoundedHeight q b) (f : a ⟶ b) : BoundedHeight q a where
  grid := X.grid.reindex (fun _ ↦ OrderHom.id) f
  height z := X.height (z.1, TopologicalSimplex.map f z.2)
  isSheetHeight := X.isSheetHeight.pull (𝟙 q) f
  isBounded := X.isBounded.subset (by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, X.grid.mapsTo_box_reindex _ f hz, rfl⟩)

/-- Pulling back twice is pulling back along the composite. -/
theorem pull_pull (X : BoundedHeight q c) (g : b ⟶ c) (f : a ⟶ b) :
    ((X.pull g).pull f).Same (X.pull (f ≫ g)) :=
  ⟨IntervalGrid.reindex_reindex _ _ _ _ _, fun z _ ↦
    congrArg (fun s ↦ X.height (z.1, s))
      (DFunLike.congr_fun (TopologicalSimplex.map_comp f g) z.2).symm⟩

/-- The chain of a bounded height. -/
def chain (X : BoundedHeight q a) : Chain q :=
  readHeight X.isSheetHeight (stdSimplex.vertex 0)

/-- The chain at any parameter. -/
theorem readHeight_eq_chain (X : BoundedHeight q a) (s : TopologicalSimplex a.len) :
    readHeight X.isSheetHeight s = X.chain :=
  X.isSheetHeight.readHeight_eq _ _

/-- The same bounded heights have one chain. -/
theorem Same.chain_eq {X Y : BoundedHeight q a} (h : X.Same Y) : X.chain = Y.chain :=
  readHeight_congr _ _ h.grid_eq h.eqOn _

/-- Pulling back keeps the chain. -/
theorem chain_pull (X : BoundedHeight q b) (f : a ⟶ b) : (X.pull f).chain = X.chain := by
  refine (X.isSheetHeight.readHeight_pull (𝟙 q) f _).trans ?_
  rw [Chain.pull_id, readHeight_eq_chain]

/-- The standard sheet of a bounded height with a label or none. -/
def data (X : BoundedHeight q a) (β : Option (Fin m)) :
    GraphData 2 m (fun i ↦ (q.unop i).len) a :=
  standardData X.isSheetHeight X.isBounded β

/-- The standard sheet depends only on the height over the box. -/
theorem Same.bordism_data {X Y : BoundedHeight q a} (h : X.Same Y) (β : Option (Fin m)) :
    (X.data β).bordism = (Y.data β).bordism :=
  GraphData.bordism_ext _ h.grid_eq rfl fun z hz _ ↦
    ⟨show axisPoint (X.height z) = axisPoint (Y.height z) by rw [h.eqOn hz], rfl⟩

/-- Reindexing the standard sheet gives that of the pulled back height. -/
theorem reindex_bordism_data (X : BoundedHeight q b) (β : Option (Fin m)) (f : a ⟶ b) :
    StructuredFamily.reindex (X.data β).bordism some (fun _ ↦ OrderHom.id) f =
      ((X.pull f).data β).bordism := by
  rw [GraphData.reindex_bordism]
  refine GraphData.bordism_ext _ rfl ?_ fun z _ _ ↦ ⟨rfl, rfl⟩
  change β.bind some = β
  cases β <;> rfl

/-- The intervals are inside those of another, with the same height. -/
structure Refines (Y X : BoundedHeight q a) : Prop where
  lo_le : ∀ i j s, (X.grid i).lo j s ≤ (Y.grid i).lo j s
  hi_le : ∀ i j s, (Y.grid i).hi j s ≤ (X.grid i).hi j s
  eqOn : EqOn Y.height X.height Y.grid.box

end BoundedHeight

/-! ### Families -/

/-- **A family of bounded heights** over the simplices of a simplicial set, natural in them. -/
structure HeightFamily (q : (Fin 2 → SimplexCategory)ᵒᵖ) (S : SSet.{0}) where
  /-- The bounded height over a simplex. -/
  value : ∀ {L : SimplexCategoryᵒᵖ}, S.obj L → BoundedHeight q L.unop
  same_map : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : S.obj L),
    ((value z).pull f.unop).Same (value (S.map f z))

namespace HeightFamily

variable {S T : SSet.{0}}

/-- A family pulled back along a map of simplicial sets. -/
def comp (D : HeightFamily q S) (g : T ⟶ S) : HeightFamily q T where
  value z := D.value (g.app _ z)
  same_map f z := by
    rw [NatTrans.naturality_apply g f z]
    exact D.same_map f _

/-- Families with the same bounded height at every simplex. -/
def Same (D E : HeightFamily q S) : Prop :=
  ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L), (D.value z).Same (E.value z)

/-- All bounded heights of a family read as one chain. -/
def HasChain (D : HeightFamily q S) (e : Chain q) : Prop :=
  ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L), (D.value z).chain = e

/-- The chains along a map of simplices. -/
theorem chain_map (D : HeightFamily q S) {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : S.obj L) :
    (D.value (S.map f z)).chain = (D.value z).chain :=
  (D.same_map f z).chain_eq.symm.trans (BoundedHeight.chain_pull _ _)

/-- The constant family of a bounded height over the point. -/
def const (S : SSet.{0}) (X : BoundedHeight q ⦋0⦌) : HeightFamily q S where
  value {L} _ := X.pull (SimplexCategory.const L.unop ⦋0⦌ 0)
  same_map {L L'} f _ := by
    refine (X.pull_pull _ _).trans ?_
    rw [SimplexCategory.isTerminalZero.hom_ext (f.unop ≫ SimplexCategory.const L.unop ⦋0⦌ 0)
      (SimplexCategory.const L'.unop ⦋0⦌ 0)]
    exact BoundedHeight.Same.refl _

/-- **Ends of a family over the cylinder.** -/
def Joined (D E : HeightFamily q S) : Prop :=
  ∃ H : HeightFamily q (S ⊗ Δ[1]), (H.comp SSet.ι₀).Same D ∧ (H.comp SSet.ι₁).Same E

/-- Joined families have the same chains. -/
theorem Joined.chain_eq {D E : HeightFamily q S} (h : D.Joined E) {L : SimplexCategoryᵒᵖ}
    (z : S.obj L) : (D.value z).chain = (E.value z).chain := by
  obtain ⟨H, h₀, h₁⟩ := h
  let v : S _⦋0⦌ := S.map (SimplexCategory.const ⦋0⦌ L.unop 0).op z
  let e : (S ⊗ Δ[1] : SSet.{0}) _⦋1⦌ := (S.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v,
    SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  have key : ∀ j : Fin 2, (H.value ((S ⊗ Δ[1] : SSet.{0}).map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op e)).chain = (H.value e).chain := fun j ↦ H.chain_map _ e
  have hface : ∀ j : Fin 2, (S ⊗ Δ[1] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op e =
      (v, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)) := fun j ↦ by
    refine Prod.ext ?_ rfl
    change S.map _ (S.map _ v) = v
    rw [← Functor.map_comp_apply, ← op_comp,
      SimplexCategory.isTerminalZero.hom_ext (_ ≫ _) (𝟙 ⦋0⦌), op_id, Functor.map_id_apply]
  rw [← D.chain_map (SimplexCategory.const ⦋0⦌ L.unop 0).op z,
    ← E.chain_map (SimplexCategory.const ⦋0⦌ L.unop 0).op z, ← (h₀ v).chain_eq, ← (h₁ v).chain_eq]
  have k₀ := key 0
  have k₁ := key 1
  rw [hface] at k₀ k₁
  exact k₀.trans k₁.symm

section Sheets

variable {d : Local.Index 2}

/-- **The standard sheets of a family**, with a label or none. -/
def toSheets (D : HeightFamily d.2 S) (β : Option (Fin d.1)) :
    S ⟶ risingSheets.toDiagram.obj d where
  app _ := ↾fun z ↦ ⟨((D.value z).data β).bordism,
    mem_risingSheets_bordism (isRisingData_standardData _ _ β)⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun z ↦
    Subtype.ext (((D.same_map f z).bordism_data β).symm.trans
      (BoundedHeight.reindex_bordism_data _ β f.unop).symm)

/-- The same families have the same standard sheets. -/
theorem toSheets_eq_of_same {D E : HeightFamily d.2 S} (h : D.Same E) (β : Option (Fin d.1)) :
    D.toSheets β = E.toSheets β :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ((h z).bordism_data β)

/-- The standard sheets of a constant family are a constant map. -/
theorem toSheets_const (S : SSet.{0}) (X : BoundedHeight d.2 ⦋0⦌) (β : Option (Fin d.1)) :
    (const S X).toSheets β = SSet.const (⟨(X.data β).bordism,
      mem_risingSheets_bordism (isRisingData_standardData _ _ β)⟩ :
        (risingSheets.toDiagram.obj d) _⦋0⦌) :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    Subtype.ext (BoundedHeight.reindex_bordism_data X β _).symm

/-- **Joined families have homotopic sheets**, also along chains of joins. -/
theorem nonempty_homotopy {D E : HeightFamily d.2 S} (h : Relation.EqvGen Joined D E)
    (β : Option (Fin d.1)) : Nonempty (SSet.Homotopy (D.toSheets β) (E.toSheets β)) := by
  have : SSet.KanComplex (risingSheets.toDiagram.obj d) := kanComplex_risingSheets d
  induction h with
  | rel D E h =>
    obtain ⟨H, h₀, h₁⟩ := h
    exact ⟨SSet.RelativeMorphism.Homotopy.mk (H.toSheets β) (toSheets_eq_of_same h₀ β)
      (toSheets_eq_of_same h₁ β) (by ext k ⟨⟨x, hx⟩, _⟩; exact False.elim hx)⟩
  | refl D => exact ⟨SSet.RelativeMorphism.Homotopy.refl _⟩
  | symm _ _ _ ih => exact SSet.KanHomotopy.homotopy_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact SSet.KanHomotopy.homotopy_trans ih₁ ih₂

end Sheets

/-- **Shrinking the intervals joins families.** -/
theorem joined_of_refines {D E : HeightFamily q S}
    (h : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L), (E.value z).Refines (D.value z)) :
    D.Joined E := by
  let I : ∀ {L : SimplexCategoryᵒᵖ}, (S ⊗ Δ[1] : SSet.{0}).obj L →
      IntervalGrid (fun i ↦ (q.unop i).len) L.unop.len := fun x ↦
    (D.value x.1).grid.combine (E.value x.1).grid (edgeParam x.2)
  have hlo : ∀ {L : SimplexCategoryᵒᵖ} (x : (S ⊗ Δ[1] : SSet.{0}).obj L) i j s,
      ((D.value x.1).grid i).lo j s ≤ (I x i).lo j s := fun x i j s ↦ by
    have := mul_le_mul_of_nonneg_left ((h x.1).lo_le i j s) (edgeParam x.2 s).2.1
    simp only [I, IntervalGrid.combine, IntervalFamily.combine]
    linarith
  have hhi : ∀ {L : SimplexCategoryᵒᵖ} (x : (S ⊗ Δ[1] : SSet.{0}).obj L) i j s,
      (I x i).hi j s ≤ ((D.value x.1).grid i).hi j s := fun x i j s ↦ by
    have := mul_le_mul_of_nonneg_left ((h x.1).hi_le i j s) (edgeParam x.2 s).2.1
    simp only [I, IntervalGrid.combine, IntervalFamily.combine]
    linarith
  have hbox : ∀ {L : SimplexCategoryᵒᵖ} (x : (S ⊗ Δ[1] : SSet.{0}).obj L),
      (I x).box ⊆ (D.value x.1).grid.box := fun x z hz i ↦
    ⟨(hlo x i 0 z.2).trans_lt (hz i).1, (hz i).2.trans_le (hhi x i _ z.2)⟩
  refine ⟨⟨fun x ↦ ⟨I x, (D.value x.1).height, (D.value x.1).isSheetHeight.mono (hlo x) (hhi x),
    (D.value x.1).isBounded.subset (image_mono (hbox x))⟩, fun f x ↦ ⟨?_, ?_⟩⟩,
    fun z ↦ ⟨?_, eqOn_refl _ _⟩, fun z ↦ ⟨?_, ?_⟩⟩
  · change (I x).reindex (fun _ ↦ OrderHom.id) f.unop = (D.value (S.map f x.1)).grid.combine
      (E.value (S.map f x.1)).grid (edgeParam ((Δ[1] : SSet.{0}).map f x.2))
    rw [← (D.same_map f x.1).grid_eq, ← (E.same_map f x.1).grid_eq, edgeParam_map]
    rfl
  · intro z hz
    exact (D.same_map f x.1).eqOn (show _ ∈ ((D.value x.1).pull f.unop).grid.box from
      fun i ↦ hbox x ((I x).mapsTo_box_reindex (fun _ ↦ OrderHom.id) f.unop hz) i)
  · refine combine_eq_of_eq_zero _ _ fun s ↦ ?_
    exact edgeParam_ι₀ z s
  · refine combine_eq_of_eq_one _ _ fun s ↦ ?_
    exact edgeParam_ι₁ z s
  · intro w hw
    refine ((h z).eqOn ?_).symm
    exact combine_eq_of_eq_one (D.value z).grid (E.value z).grid
      (u := edgeParam ((SSet.ι₁ : S ⟶ _).app _ z).2) (fun s ↦ edgeParam_ι₁ z s) ▸ hw

end HeightFamily

end CobordismProgram.Walls.Planar
