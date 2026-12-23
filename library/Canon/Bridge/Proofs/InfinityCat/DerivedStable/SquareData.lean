import Canon.Bridge.Proofs.InfinityCat.DerivedStable.SquareTail
import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.Triangle
import Canon.Lemmas.InfinityCat.Stable.SquareTransfer

/-!
# Squares in a differential graded nerve by their values

A square is five cycles of degree `0` and two elements of degree `1`: its four sides, its diagonal
and the two homotopies of the diagonal with the composites of the sides.

## Main definitions and results

* `InfinityCat.DGNerve.SquareData`, `InfinityCat.DGNerve.SquareData.IsValuesOf`.
* `InfinityCat.DGNerve.exists_squareData`, `InfinityCat.DGNerve.SquareData.exists_square`.
* `InfinityCat.DGNerve.SquareData.span_eq`: squares with the same two first sides have one span.
-/

universe w v u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat.DGNerve

open EnrichedDGCategory Simplex

/-- The values of a square with corners `a`, `b` to the right, `c` below and `d` opposite. -/
structure SquareData (k : Type w) [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C]
    (a b c d : C) : Type v where
  /-- The upper side. -/
  top : (hom (k := k) a b).X 0
  /-- The left side. -/
  left : (hom (k := k) a c).X 0
  /-- The right side. -/
  right : (hom (k := k) b d).X 0
  /-- The lower side. -/
  bottom : (hom (k := k) c d).X 0
  /-- The diagonal. -/
  diag : (hom (k := k) a d).X 0
  /-- The homotopy through the upper right corner. -/
  upperCell : (hom (k := k) a d).X 1
  /-- The homotopy through the lower left corner. -/
  lowerCell : (hom (k := k) a d).X 1
  d_top : ((hom (k := k) a b).d 0 (-1)).hom top = 0
  d_left : ((hom (k := k) a c).d 0 (-1)).hom left = 0
  d_right : ((hom (k := k) b d).d 0 (-1)).hom right = 0
  d_bottom : ((hom (k := k) c d).d 0 (-1)).hom bottom = 0
  d_diag : ((hom (k := k) a d).d 0 (-1)).hom diag = 0
  d_upperCell : ((hom (k := k) a d).d 1 0).hom upperCell =
    comp (k := k) 0 0 0 (add_zero 0) right top - diag
  d_lowerCell : ((hom (k := k) a d).d 1 0).hom lowerCell =
    comp (k := k) 0 0 0 (add_zero 0) bottom left - diag

namespace SquareData

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C] {P : Set C}
  {a b c d : C}

/-- The upper triangle. -/
def upper (D : SquareData k a b c d) : Simplex k C 2 :=
  triangle D.top D.right D.diag D.upperCell D.d_top D.d_right D.d_diag D.d_upperCell

/-- The lower triangle. -/
def lower (D : SquareData k a b c d) : Simplex k C 2 :=
  triangle D.left D.bottom D.diag D.lowerCell D.d_left D.d_bottom D.d_diag D.d_lowerCell

/-- The data are those of the square. -/
structure IsValuesOf (D : SquareData k a b c d)
    (z : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ (objectsIn k P : SSet.{max u v})) : Prop where
  upper_eq : (z.app _ (unitSquareTriangle 1 0).simplex).1 = D.upper
  lower_eq : (z.app _ (unitSquareTriangle 0 1).simplex).1 = D.lower

variable {D : SquareData k a b c d}
  {z : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ (objectsIn k P : SSet.{max u v})}

/-- The objects at the corners, read off the two triangles. -/
theorem obj_triangle (i j : Fin 2) (l : Fin (2 + 1)) {V : C}
    (h : Simplex.obj (z.app _ (unitSquareTriangle i j).simplex).1 l = V) :
    Simplex.obj (z.app _ (unitSquareVertex (![0, i, 1] l) (![0, j, 1] l))).1 0 = V := by
  refine Eq.trans ?_ h
  have e := NatTrans.naturality_apply z (SimplexCategory.const ⦋0⦌ ⦋2⦌ l).op
    (unitSquareTriangle i j).simplex
  refine Eq.trans ?_ (congrArg (fun x => Simplex.obj (Subtype.val x) 0) e)
  refine congrArg (fun x => Simplex.obj (z.app _ x).1 0) (Prod.ext ?_ ?_) <;>
    exact SSet.stdSimplex.ext _ _ fun r => by fin_cases l <;> fin_cases r <;> rfl

namespace IsValuesOf

variable (h : D.IsValuesOf z)
include h

/-- The first corner. -/
theorem obj₀₀ : Simplex.obj (z.app _ (unitSquareVertex 0 0)).1 0 = a :=
  obj_triangle 1 0 0 (congrArg (fun t => Simplex.obj t 0) h.upper_eq)

/-- The corner to the right. -/
theorem obj₁₀ : Simplex.obj (z.app _ (unitSquareVertex 1 0)).1 0 = b :=
  obj_triangle 1 0 1 (congrArg (fun t => Simplex.obj t 1) h.upper_eq)

/-- The corner below. -/
theorem obj₀₁ : Simplex.obj (z.app _ (unitSquareVertex 0 1)).1 0 = c :=
  obj_triangle 0 1 1 (congrArg (fun t => Simplex.obj t 1) h.lower_eq)

/-- The last corner. -/
theorem obj₁₁ : Simplex.obj (z.app _ (unitSquareVertex 1 1)).1 0 = d :=
  obj_triangle 1 0 2 (congrArg (fun t => Simplex.obj t 2) h.upper_eq)

end IsValuesOf

/-- **Data with corners in the class are those of a square.** -/
theorem exists_square (D : SquareData k a b c d) (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (hd : d ∈ P) : ∃ z : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ (objectsIn k P : SSet.{max u v}),
      D.IsValuesOf z := by
  let Y : SSet.{max u v} := objectsIn k P
  have hmem : ∀ t : Simplex k C 2, t.obj 0 ∈ P → t.obj 1 ∈ P → t.obj 2 ∈ P →
      t ∈ (objectsIn k P).obj (op ⦋2⦌) := fun t h₀ h₁ h₂ =>
    (mem_objectsIn_iff _).2 fun w => by fin_cases w <;> assumption
  let U : Y _⦋2⦌ := ⟨D.upper, hmem _ ha hb hd⟩
  let L : Y _⦋2⦌ := ⟨D.lower, hmem _ ha hc hd⟩
  let vx : ∀ (X : C), X ∈ P → Y _⦋0⦌ := fun X hX =>
    ⟨(nerveToDGNerve k C).app (op ⦋0⦌) (ComposableArrows.mk₀ (ZeroCycles.mk X)),
      (mem_objectsIn_iff _).2 fun _ => hX⟩
  have hv : ∀ (x : Y _⦋0⦌) (X : C) (hX : X ∈ P), Simplex.obj x.1 0 = X → x = vx X hX :=
    fun x X hX e => Subtype.ext (simplex_zero_ext e)
  let ef : Edge (vx a ha) (vx c hc) := Edge.mk (Y.δ 2 L) (hv _ _ ha rfl) (hv _ _ hc rfl)
  let eg : Edge (vx c hc) (vx d hd) := Edge.mk (Y.δ 0 L) (hv _ _ hc rfl) (hv _ _ hd rfl)
  let eg' : Edge (vx a ha) (vx b hb) := Edge.mk (Y.δ 2 U) (hv _ _ ha rfl) (hv _ _ hb rfl)
  let ef' : Edge (vx b hb) (vx d hd) := Edge.mk (Y.δ 0 U) (hv _ _ hb rfl) (hv _ _ hd rfl)
  let eh : Edge (vx a ha) (vx d hd) := Edge.mk (Y.δ 1 U) (hv _ _ ha rfl) (hv _ _ hd rfl)
  have hL : Y.δ 1 L = eh.edge := by
    refine Subtype.ext (edge_ext (funext fun w => by fin_cases w <;> rfl) ?_)
    have hch : IsChain (n := 1) 0 1 (Fin.elim0 : Fin 0 → Fin (1 + 1)) :=
      ⟨Fin.zero_le _, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩
    exact (heq_of_eq (rawValue_eq _ hch)).trans (heq_of_eq (rawValue_eq _ hch).symm)
  obtain ⟨z, h₁, h₂⟩ := exists_square_map (C := Y) (f'' := ef) (g := eg) (g'' := eg') (f := ef')
    (h := eh) (Edge.CompStruct.mk L rfl rfl hL) (Edge.CompStruct.mk U rfl rfl rfl)
  exact ⟨z, congrArg Subtype.val h₂, congrArg Subtype.val h₁⟩

/-- **Every square has data.** -/
theorem exists_squareData
    (z : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ (objectsIn k P : SSet.{max u v})) :
    ∃ D : SquareData k (Simplex.obj (z.app _ (unitSquareVertex 0 0)).1 0)
      (Simplex.obj (z.app _ (unitSquareVertex 1 0)).1 0)
      (Simplex.obj (z.app _ (unitSquareVertex 0 1)).1 0)
      (Simplex.obj (z.app _ (unitSquareVertex 1 1)).1 0), D.IsValuesOf z := by
  obtain ⟨φ, ψ, χ, H, hφ, hψ, hχ, hH, e⟩ := exists_eq_triangle
    (z.app _ (unitSquareTriangle 1 0).simplex).1 (obj_triangle 1 0 0 rfl).symm
      (obj_triangle 1 0 1 rfl).symm (obj_triangle 1 0 2 rfl).symm
  obtain ⟨φ', ψ', χ', H', hφ', hψ', hχ', hH', e'⟩ := exists_eq_triangle
    (z.app _ (unitSquareTriangle 0 1).simplex).1 (obj_triangle 0 1 0 rfl).symm
      (obj_triangle 0 1 1 rfl).symm (obj_triangle 0 1 2 rfl).symm
  have hdiag : χ' = χ := by
    have hd : (objectsIn k P : SSet.{max u v}).δ 1 (z.app _ (unitSquareTriangle 0 1).simplex) =
        (objectsIn k P : SSet.{max u v}).δ 1 (z.app _ (unitSquareTriangle 1 0).simplex) :=
      ((unitSquareTriangle 0 1).map z).d₁.trans ((unitSquareTriangle 1 0).map z).d₁.symm
    have hd' := congrArg Subtype.val hd
    change Simplex.map (z.app _ (unitSquareTriangle 0 1).simplex).1 _ =
      Simplex.map (z.app _ (unitSquareTriangle 1 0).simplex).1 _ at hd'
    rw [e, e'] at hd'
    have hch : IsChain (n := 1) 0 1 (Fin.elim0 : Fin 0 → Fin (1 + 1)) :=
      ⟨Fin.zero_le _, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩
    exact eq_of_heq ((heq_of_eq (rawValue_eq _ hch).symm).trans
      ((rawValue_heq (m := 0) (i := 0) (j := 1) (c := Fin.elim0) hd' rfl rfl rfl
        fun t => t.elim0).trans (heq_of_eq (rawValue_eq _ hch))))
  subst hdiag
  exact ⟨⟨φ, φ', ψ, ψ', χ', H, H', hφ, hφ', hψ, hψ', hχ, hH, hH'⟩, e, e'⟩

/-- **Squares with the same two first sides have the same span.** -/
theorem span_eq [Quasicategory (objectsIn k P : SSet.{max u v})] {d' : C}
    {D' : SquareData k a b c d'}
    {z' : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ (objectsIn k P : SSet.{max u v})}
    (h : D.IsValuesOf z) (h' : D'.IsValuesOf z') (htop : D.top = D'.top)
    (hleft : D.left = D'.left) : squareSpan.ι ≫ z = squareSpan.ι ≫ z' := by
  let Y : SSet.{max u v} := objectsIn k P
  have key : ∀ z : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ Y,
      squareSpanIsoHorn.inv ≫ squareSpan.ι ≫ z = hornSpan ((unitSquareEdge 0 0 1 0).map z)
        ((unitSquareEdge 0 0 0 1).map z) := fun z => by
    rw [← ι₀_spanCollapse_comp, ← whiskerRight_squareCollapse, Category.assoc, ι₀_comp_assoc,
      ← Category.assoc ι₀, ι₀_squareCollapse, Category.id_comp, Category.assoc]
  refine (cancel_epi squareSpanIsoHorn.inv).1 ((key z).trans (Eq.trans ?_ (key z').symm))
  have hch : IsChain (n := 1) 0 1 (Fin.elim0 : Fin 0 → Fin (1 + 1)) :=
    ⟨Fin.zero_le _, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩
  have htop' : ((unitSquareEdge 0 0 1 0).map z).edge = ((unitSquareEdge 0 0 1 0).map z').edge := by
    rw [← ((unitSquareTriangle 1 0).map z).d₂, ← ((unitSquareTriangle 1 0).map z').d₂]
    refine Subtype.ext ?_
    show Simplex.map (z.app _ (unitSquareTriangle 1 0).simplex).1 _ =
      Simplex.map (z'.app _ (unitSquareTriangle 1 0).simplex).1 _
    rw [h.upper_eq, h'.upper_eq]
    refine edge_ext (funext fun w => by fin_cases w <;> rfl) ?_
    exact (heq_of_eq (rawValue_eq _ hch)).trans
      ((heq_of_eq htop).trans
        (heq_of_eq (rawValue_eq (D'.upper.map (SimplexCategory.δ 2).toOrderHom) hch)).symm)
  have hleft' : ((unitSquareEdge 0 0 0 1).map z).edge =
      ((unitSquareEdge 0 0 0 1).map z').edge := by
    rw [← ((unitSquareTriangle 0 1).map z).d₂, ← ((unitSquareTriangle 0 1).map z').d₂]
    refine Subtype.ext ?_
    show Simplex.map (z.app _ (unitSquareTriangle 0 1).simplex).1 _ =
      Simplex.map (z'.app _ (unitSquareTriangle 0 1).simplex).1 _
    rw [h.lower_eq, h'.lower_eq]
    refine edge_ext (funext fun w => by fin_cases w <;> rfl) ?_
    exact (heq_of_eq (rawValue_eq _ hch)).trans
      ((heq_of_eq hleft).trans
        (heq_of_eq (rawValue_eq (D'.lower.map (SimplexCategory.δ 2).toOrderHom) hch)).symm)
  unfold hornSpan
  refine horn₂₀.isPushout.hom_ext ?_ ?_
  · rw [horn₂₀.isPushout.inl_desc, horn₂₀.isPushout.inl_desc, htop']
  · rw [horn₂₀.isPushout.inr_desc, horn₂₀.isPushout.inr_desc, hleft']

end SquareData

end InfinityCat.DGNerve
