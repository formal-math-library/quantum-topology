import Canon.DerivedGeometry.Derivation
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# The shape of a derivation as a retract of the prism

The shape of a derivation is obtained from the prism `Δ[2] × Δ[1]` by identifying the last
vertices of its two rows: the top row is `a ≤ b₀ ≤ b'`, the bottom one `b ≤ e ≤ b'`.  The
identification has a section, so diagrams of that shape are the diagrams on the prism that are
constant in this sense; it is enough that the tetrahedron on the top row and the last vertex
factors through the top row.

## Main definitions and results

* `DerivedGeometry.Prism.collapse` and `DerivedGeometry.Prism.expand`, with
  `DerivedGeometry.Prism.expand_collapse`.
* `DerivedGeometry.Prism.topSimplex`, `DerivedGeometry.Prism.side`: the tetrahedron on the top row
  and the last vertex, and the triangle on the first vertices of the rows and the last vertex.
* `DerivedGeometry.Prism.collapse_expand_comp`: the criterion to factor through the collapse.
-/

universe v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace DerivedGeometry.Prism

open DerivationShape

/-- The prism on a triangle. -/
abbrev prism : SSet.{v} := Δ[2] ⊗ Δ[1]

/-- The row `i` of the prism. -/
abbrev row (i : Fin 2) : (Δ[2] : SSet.{v}) ⟶ prism :=
  lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i))

/-- The vertex of the shape under a vertex of the prism. -/
def vertexMap (c : Fin 3) (r : Fin 2) : DerivationShape :=
  if r = 0 then ![base, overBase true, target] c else ![overBase false, extension, target] c

theorem monotone_vertexMap {c c' : Fin 3} {r r' : Fin 2} (hc : c ≤ c') (hr : r ≤ r') :
    vertexMap c r ≤ vertexMap c' r' := by
  revert c c' r r'
  decide

/-- The column of a vertex of the shape, in the chosen section. -/
def colOf (x : DerivationShape) : Fin 3 :=
  match x with
  | .base => 0
  | .overBase true => 1
  | .overBase false => 0
  | .extension => 1
  | .target => 2

/-- The row of a vertex of the shape, in the chosen section. -/
def rowOf (x : DerivationShape) : Fin 2 :=
  match x with
  | .base => 0
  | .overBase true => 0
  | .overBase false => 1
  | .extension => 1
  | .target => 1

theorem monotone_colOf : Monotone colOf := by
  intro x y h
  rcases x with _ | ⟨_ | _⟩ | _ | _ <;> rcases y with _ | ⟨_ | _⟩ | _ | _ <;>
    first
    | decide
    | exact absurd h (by decide)

theorem monotone_rowOf : Monotone rowOf := by
  intro x y h
  rcases x with _ | ⟨_ | _⟩ | _ | _ <;> rcases y with _ | ⟨_ | _⟩ | _ | _ <;>
    first
    | decide
    | exact absurd h (by decide)

theorem vertexMap_colOf (x : DerivationShape) : vertexMap (colOf x) (rowOf x) = x := by
  rcases x with _ | ⟨_ | _⟩ | _ | _ <;> rfl

/-- The collapse of the prism onto the shape of a derivation. -/
def collapse : prism.{v} ⟶ nerve (ULift.{v} DerivationShape) where
  app d := ↾fun x => Monotone.functor
    (f := fun i : Fin (d.unop.len + 1) => ULift.up.{v}
      (vertexMap (SSet.stdSimplex.asOrderHom x.1 i) (SSet.stdSimplex.asOrderHom x.2 i)))
    fun _ _ h => monotone_vertexMap ((SSet.stdSimplex.asOrderHom x.1).monotone h)
      ((SSet.stdSimplex.asOrderHom x.2).monotone h)
  naturality _ _ _ := rfl

/-- The section of the collapse. -/
def expand : nerve (ULift.{v} DerivationShape) ⟶ prism.{v} where
  app d := ↾fun F : ComposableArrows (ULift.{v} DerivationShape) d.unop.len =>
    ((SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom (n := d.unop.len) (m := 2)
        ⟨fun i => colOf (F.obj i).down,
          fun _ _ h => monotone_colOf (ULift.down_le.2 (leOfHom (F.map (homOfLE h))))⟩)),
     (SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom (n := d.unop.len) (m := 1)
        ⟨fun i => rowOf (F.obj i).down,
          fun _ _ h => monotone_rowOf (ULift.down_le.2 (leOfHom (F.map (homOfLE h))))⟩)))
  naturality _ _ _ := rfl

/-- A simplex of the nerve of the shape is determined by its vertices. -/
theorem shape_ext {m : ℕ} {F F' : ComposableArrows (ULift.{v} DerivationShape) m}
    (h : ∀ i, (F.obj i).down = (F'.obj i).down) : F = F' :=
  CategoryTheory.Functor.ext (fun i => ULift.ext _ _ (h i)) fun _ _ _ => Subsingleton.elim _ _

/-- The collapse retracts the section. -/
theorem expand_collapse : expand.{v} ≫ collapse = 𝟙 _ := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun F => ?_)
  exact shape_ext fun i => vertexMap_colOf _

/-- The vertices of the tetrahedron on the top row and the last vertex. -/
def topSimplex : (Δ[3] : SSet.{v}) ⟶ prism :=
  lift (SSet.stdSimplex.map (SimplexCategory.mkHom (n := 3) (m := 2)
    ⟨![0, 1, 2, 2], Fin.monotone_iff_le_succ.2 (by decide)⟩))
    (SSet.stdSimplex.map (SimplexCategory.mkHom (n := 3) (m := 1)
      ⟨![0, 0, 0, 1], Fin.monotone_iff_le_succ.2 (by decide)⟩))

/-- The triangle on the first vertices of the two rows and the last vertex. -/
def side : (Δ[2] : SSet.{v}) ⟶ prism :=
  lift (SSet.stdSimplex.map (SimplexCategory.mkHom (n := 2) (m := 2)
    ⟨![0, 0, 2], Fin.monotone_iff_le_succ.2 (by decide)⟩))
    (SSet.stdSimplex.map (SimplexCategory.mkHom (n := 2) (m := 1)
      ⟨![0, 1, 1], Fin.monotone_iff_le_succ.2 (by decide)⟩))

theorem row_zero_collapse : row.{v} 0 ≫ collapse = sourceTriangle := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
  exact shape_ext fun i => rfl

theorem row_one_collapse : row.{v} 1 ≫ collapse = extensionTriangle := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
  exact shape_ext fun i => rfl

theorem side_collapse : side.{v} ≫ collapse = algebraTriangle := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
  refine shape_ext fun i => ?_
  have key : ∀ a : Fin 3,
      vertexMap (![0, 0, 2] a) (![0, 1, 1] a) = ![base, overBase false, target] a := by decide
  exact key _

theorem topSimplex_collapse :
    topSimplex.{v} ≫ collapse = SSet.stdSimplex.σ 2 ≫ sourceTriangle := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
  refine shape_ext fun i => ?_
  have key : ∀ a : Fin 4, vertexMap (![0, 1, 2, 2] a) (![0, 0, 0, 1] a) =
      ![base, overBase true, target] (Fin.predAbove 2 a) := by decide
  exact key _

theorem sourceTriangle_expand :
    sourceTriangle ≫ expand.{v} = SSet.stdSimplex.δ 2 ≫ topSimplex := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
  refine Prod.ext ?_ ?_
  · refine SSet.stdSimplex.ext _ _ fun i => ?_
    have key : ∀ a : Fin 3, colOf (![base, overBase true, target] a) =
        (![0, 1, 2, 2] : Fin 4 → Fin 3) (Fin.succAbove 2 a) := by decide
    exact key _
  · refine SSet.stdSimplex.ext _ _ fun i => ?_
    have key : ∀ a : Fin 3, rowOf (![base, overBase true, target] a) =
        (![0, 0, 0, 1] : Fin 4 → Fin 2) (Fin.succAbove 2 a) := by decide
    exact key _

theorem algebraTriangle_expand : algebraTriangle ≫ expand.{v} = side := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
  refine Prod.ext ?_ ?_
  · refine SSet.stdSimplex.ext _ _ fun i => ?_
    have key : ∀ a : Fin 3, colOf (![base, overBase false, target] a) =
        (![0, 0, 2] : Fin 3 → Fin 3) a := by decide
    exact key _
  · refine SSet.stdSimplex.ext _ _ fun i => ?_
    have key : ∀ a : Fin 3, rowOf (![base, overBase false, target] a) =
        (![0, 1, 1] : Fin 3 → Fin 2) a := by decide
    exact key _

theorem extensionTriangle_expand : extensionTriangle ≫ expand.{v} = row 1 := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
  refine Prod.ext ?_ ?_
  · refine SSet.stdSimplex.ext _ _ fun i => ?_
    have key : ∀ a : Fin 3, colOf (![overBase false, extension, target] a) = a := by decide
    exact key _
  · refine SSet.stdSimplex.ext _ _ fun i => ?_
    have key : ∀ a : Fin 3, rowOf (![overBase false, extension, target] a) = 1 := by decide
    exact key _

/-- The top row and the last vertex of the bottom row, in the prism. -/
def inTop (c : Fin 3) (r : Fin 2) : Prop := r = 0 ∨ c = 2

instance (c : Fin 3) (r : Fin 2) : Decidable (inTop c r) :=
  inferInstanceAs (Decidable (r = 0 ∨ c = 2))

/-- The vertex of the tetrahedron over a vertex of the prism. -/
def topIndex (c : Fin 3) (r : Fin 2) : Fin 4 :=
  if r = 1 then 3 else c.castSucc

/-- The vertex of the tetrahedron over the image of a vertex under the collapse and section. -/
def topIndex' (c : Fin 3) (r : Fin 2) : Fin 4 :=
  if r = 1 ∨ c = 2 then 3 else c.castSucc

/-- A simplex of the prism that the collapse followed by the section changes lies, with its
image, on the tetrahedron of the top row, over one simplex of the top row. -/
theorem fixed_or_mem_topSimplex {d : SimplexCategoryᵒᵖ} (x : prism.{v}.obj d) :
    (collapse ≫ expand).app d x = x ∨ ∃ y y' : (Δ[3] : SSet.{v}).obj d,
      topSimplex.app d y = x ∧ topSimplex.app d y' = (collapse ≫ expand).app d x ∧
        (SSet.stdSimplex.σ 2).app d y = (SSet.stdSimplex.σ 2).app d y' := by
  obtain ⟨⟨m⟩⟩ := d
  let c : Fin (m + 1) →o Fin 3 := SSet.stdSimplex.asOrderHom x.1
  let r : Fin (m + 1) →o Fin 2 := SSet.stdSimplex.asOrderHom x.2
  have hcol : ∀ i, SSet.stdSimplex.asOrderHom ((collapse ≫ expand).app (op ⦋m⦌) x).1 i =
      colOf (vertexMap (c i) (r i)) := fun i => rfl
  have hrow : ∀ i, SSet.stdSimplex.asOrderHom ((collapse ≫ expand).app (op ⦋m⦌) x).2 i =
      rowOf (vertexMap (c i) (r i)) := fun i => rfl
  by_cases h : ∃ j, c j = 2 ∧ r j = 0
  · refine Or.inr ?_
    obtain ⟨j, hjc, hjr⟩ := h
    have hin : ∀ i, inTop (c i) (r i) := fun i => by
      rcases le_total i j with hij | hij
      · exact Or.inl (le_antisymm ((r.monotone hij).trans hjr.le) (Fin.zero_le _))
      · exact Or.inr (le_antisymm (Fin.le_last _) (hjc.ge.trans (c.monotone hij)))
    have mono : ∀ (a a' : Fin 3) (b b' : Fin 2), a ≤ a' → b ≤ b' →
        topIndex a b ≤ topIndex a' b' ∧ topIndex' a b ≤ topIndex' a' b' := by decide
    refine ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom (n := m) (m := 3)
        ⟨fun i => topIndex (c i) (r i), fun _ _ hl =>
          (mono _ _ _ _ (c.monotone hl) (r.monotone hl)).1⟩),
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom (n := m) (m := 3)
        ⟨fun i => topIndex' (c i) (r i), fun _ _ hl =>
          (mono _ _ _ _ (c.monotone hl) (r.monotone hl)).2⟩), ?_, ?_, ?_⟩
    · refine Prod.ext (SSet.stdSimplex.ext _ _ fun i => ?_) (SSet.stdSimplex.ext _ _ fun i => ?_)
      · have key : ∀ (a : Fin 3) (b : Fin 2), inTop a b →
            (![0, 1, 2, 2] : Fin 4 → Fin 3) (topIndex a b) = a := by decide
        exact key _ _ (hin i)
      · have key : ∀ (a : Fin 3) (b : Fin 2), inTop a b →
            (![0, 0, 0, 1] : Fin 4 → Fin 2) (topIndex a b) = b := by decide
        exact key _ _ (hin i)
    · refine Prod.ext (SSet.stdSimplex.ext _ _ fun i => ?_) (SSet.stdSimplex.ext _ _ fun i => ?_)
      · have key : ∀ (a : Fin 3) (b : Fin 2), inTop a b →
            (![0, 1, 2, 2] : Fin 4 → Fin 3) (topIndex' a b) = colOf (vertexMap a b) := by decide
        exact (key _ _ (hin i)).trans (hcol i).symm
      · have key : ∀ (a : Fin 3) (b : Fin 2), inTop a b →
            (![0, 0, 0, 1] : Fin 4 → Fin 2) (topIndex' a b) = rowOf (vertexMap a b) := by decide
        exact (key _ _ (hin i)).trans (hrow i).symm
    · refine SSet.stdSimplex.ext _ _ fun i => ?_
      have key : ∀ (a : Fin 3) (b : Fin 2), inTop a b →
          Fin.predAbove (2 : Fin 3) (topIndex a b) = Fin.predAbove 2 (topIndex' a b) := by decide
      exact key _ _ (hin i)
  · refine Or.inl ?_
    have key : ∀ (a : Fin 3) (b : Fin 2), ¬(a = 2 ∧ b = 0) →
        colOf (vertexMap a b) = a ∧ rowOf (vertexMap a b) = b := by decide
    exact Prod.ext
      (SSet.stdSimplex.ext _ _ fun i => (hcol i).trans (key _ _ fun hi => h ⟨i, hi⟩).1)
      (SSet.stdSimplex.ext _ _ fun i => (hrow i).trans (key _ _ fun hi => h ⟨i, hi⟩).2)

/-- A diagram on the prism whose tetrahedron on the top row and the last vertex factors through
the top row is fixed by the collapse followed by the section. -/
theorem collapse_expand_comp {T W : SSet.{v}} (G : prism.{v} ⊗ T ⟶ W) (K : (Δ[2] : SSet.{v}) ⊗ T ⟶ W)
    (h : topSimplex ▷ T ≫ G = SSet.stdSimplex.σ 2 ▷ T ≫ K) :
    (collapse ≫ expand) ▷ T ≫ G = G := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  obtain ⟨x, t⟩ := x
  rcases fixed_or_mem_topSimplex x with hx | ⟨y, y', hy, hy', hσ⟩
  · exact congrArg (fun z => G.app d (z, t)) hx
  · have e : ∀ z, G.app d (topSimplex.app d z, t) = K.app d ((SSet.stdSimplex.σ 2).app d z, t) :=
      fun z => congrArg (fun F : (Δ[3] : SSet.{v}) ⊗ T ⟶ W => F.app d (z, t)) h
    change G.app d ((collapse ≫ expand).app d x, t) = G.app d (x, t)
    rw [← hy', e, ← hσ, ← e, hy]

end DerivedGeometry.Prism
