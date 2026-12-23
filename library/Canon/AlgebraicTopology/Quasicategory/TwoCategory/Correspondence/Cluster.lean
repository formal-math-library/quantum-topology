import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence.CoAdmissible
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Real.Basic

universe v u

open CategoryTheory Limits Opposite CategoryTheory.Prod

namespace CategoryTheory

/-- The lattice point `(i, j)` of `{0,…,m} × {0,…,n}` as the point `(i, j)` of the real plane.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §2.6.2, unnumbered.
Catalogue: ht-def-cluster. -/
def Cluster.toPlane {m n : ℕ} (p : Fin (m + 1) × Fin (n + 1)) : ℝ × ℝ :=
  (((p.1 : ℕ) : ℝ), ((p.2 : ℕ) : ℝ))

/-- A subset `Q` of `{0,…,m} × {0,…,n}` is convex if every lattice point lying in the real convex
hull of `Q` belongs to `Q`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §2.6.2, unnumbered.
Catalogue: ht-def-cluster. -/
def Cluster.IsConvex {m n : ℕ} (Q : Set (Fin (m + 1) × Fin (n + 1))) : Prop :=
  ∀ p, Cluster.toPlane p ∈ convexHull ℝ (Cluster.toPlane '' Q) → p ∈ Q

/-- A cluster, presented by a convex subset `Q` of `{0,…,m} × {0,…,n}`; its triple
`(Q, Q_vert, Q_horiz)` is `Cluster.Shape`, `Cluster.vert`, `Cluster.horiz`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §2.6.2, unnumbered.
Catalogue: ht-def-cluster. -/
structure Cluster where
  /-- The vertical size `m` of the ambient grid `{0,…,m} × {0,…,n}`. -/
  m : ℕ
  /-- The horizontal size `n` of the ambient grid `{0,…,m} × {0,…,n}`. -/
  n : ℕ
  /-- The convex subset `Q`. -/
  carrier : Set (Fin (m + 1) × Fin (n + 1))
  /-- `Q` is convex. -/
  isConvex : Cluster.IsConvex carrier

namespace Cluster

variable (Q : Cluster)

/-- The underlying category `Q` of a cluster: the full subcategory of `[m] × [n]` on `Q`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §2.6.2, unnumbered.
Catalogue: ht-def-cluster. -/
abbrev Shape :=
  ObjectProperty.FullSubcategory fun x : Fin (Q.m + 1) × Fin (Q.n + 1) => x ∈ Q.carrier

/-- `Q_vert`: the vertical arrows `(i, j) → (i', j)` of `Q`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §2.6.2, unnumbered.
Catalogue: ht-def-cluster. -/
def vert : MorphismProperty Q.Shape := fun x y _ => x.obj.2 = y.obj.2

/-- `Q_horiz`: the horizontal arrows `(i, j) → (i, j')` of `Q`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §2.6.2, unnumbered.
Catalogue: ht-def-cluster. -/
def horiz : MorphismProperty Q.Shape := fun x y _ => x.obj.1 = y.obj.1

/-- The cluster `Q(n)`: the subset `({0,…,n} × {0,…,n})^{≥dgnl}` of the pairs `(i, j)` with
`i ≤ j`; its underlying category is `([n] × [n])^{≥dgnl}`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §2.6.4, unnumbered.
Catalogue: ht-con-the-diagonal-truncated-cluster-q-n. -/
def diag (n : ℕ) : Cluster where
  m := n
  n := n
  carrier := {p | p.1 ≤ p.2}
  isConvex p hp := by
    have h := convexHull_min (t := {z : ℝ × ℝ | z.1 - z.2 ≤ 0})
      (by rintro _ ⟨q, hq, rfl⟩; simpa [toPlane] using hq)
      (convex_halfSpace_le ⟨fun _ _ => by simp; ring, fun _ _ => by simp [mul_sub]⟩ 0) hp
    have h' : ((p.1 : ℕ) : ℝ) ≤ ((p.2 : ℕ) : ℝ) := by simpa [toPlane] using h
    exact Fin.le_iff_val_le_val.2 (by exact_mod_cast h')

/-- The underlying category of `Q^{horiz-op}`: the full subcategory of `[m] × [n]ᵒᵖ` on `Q`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §2.7.1, unnumbered.
Catalogue: ht-con-the-admissible-grid-category-q-horiz-op-c-adm-vert-horiz-att. -/
abbrev HorizOpShape :=
  ObjectProperty.FullSubcategory fun x : Fin (Q.m + 1) × (Fin (Q.n + 1))ᵒᵖ =>
    (x.1, x.2.unop) ∈ Q.carrier

/-- The horizontal arrows `(i, j) → (i, j')` of `Q^{horiz-op}`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §2.7.1, unnumbered.
Catalogue: ht-con-the-admissible-grid-category-q-horiz-op-c-adm-vert-horiz-att. -/
def HorizOpShape.horizontal : MorphismProperty Q.HorizOpShape := fun x y _ => x.obj.1 = y.obj.1

/-- The box `[a 0, a 1] × [b 0, b 1]ᵒᵖ` inside `Q^{horiz-op}`, for corners in `Q`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §2.7.1, unnumbered.
Catalogue: ht-con-the-admissible-grid-category-q-horiz-op-c-adm-vert-horiz-att. -/
def box (a : Fin 2 →o Fin (Q.m + 1)) (b : Fin 2 →o Fin (Q.n + 1))
    (h : ∀ k l, (a k, b l) ∈ Q.carrier) : Fin 2 × (Fin 2)ᵒᵖ ⥤ Q.HorizOpShape :=
  ObjectProperty.lift _ (a.monotone.functor.prod b.monotone.functor.op) fun x => h x.1 x.2.unop

/-- The opposite `Qᵒᵖ` of the underlying category, as the full subcategory of `[m]ᵒᵖ × [n]ᵒᵖ` on
`Q`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.6.3, unnumbered.
Catalogue: ht-def-cluster-indexed-diagram-category-def-q-vert-c. -/
abbrev OpShape :=
  ObjectProperty.FullSubcategory fun x : (Fin (Q.m + 1))ᵒᵖ × (Fin (Q.n + 1))ᵒᵖ =>
    (x.1.unop, x.2.unop) ∈ Q.carrier

end Cluster

namespace AdmissibleTriple

variable {C : Type u} [Category.{v} C] (T : AdmissibleTriple C) (Q : Cluster)

/-- A `Q^{horiz-op}`-grid: a diagram on `Q^{horiz-op}` every box of which (all four corners in `Q`)
is a Cartesian grid, so vertical maps in `vert` and horizontal maps in `horiz`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §2.7.1, unnumbered.
Catalogue: ht-con-the-admissible-grid-category-q-horiz-op-c-adm-vert-horiz-att. -/
def IsClusterGrid (c : Q.HorizOpShape ⥤ C) : Prop :=
  ∀ (a : Fin 2 →o Fin (Q.m + 1)) (b : Fin 2 →o Fin (Q.n + 1)) (h : ∀ k l, (a k, b l) ∈ Q.carrier),
    T.IsCartesianGrid (Q.box a b h ⋙ c)

/-- `Q^{horiz-op}(C)^adm_{vert;horiz}`: the 1-full subcategory of `Maps(Q^{horiz-op}, C)` on the
`Q^{horiz-op}`-grids, 1-morphisms generated by the maps with components in `vert` and horizontal
defects in `adm` (as `Grid^{≥n dgnl}(C)^adm_{vert;horiz}`).
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §2.7.1, unnumbered.
Catalogue: ht-con-the-admissible-grid-category-q-horiz-op-c-adm-vert-horiz-att. -/
abbrev ClusterGrid :=
  OneFullSubcategory (T.vertAdmDefect (Cluster.HorizOpShape.horizontal Q)).multiplicativeClosure
    fun c => T.IsClusterGrid Q c

end AdmissibleTriple

namespace CoAdmissibleClass

variable {C : Type u} [Category.{v} C] {T : AdmissibleTriple C} (K : CoAdmissibleClass T)
  (Q : Cluster)

/-- The objects of `def^Q_vert(C)`: diagrams on `Qᵒᵖ` whose maps in `j` are in `adm` and whose
maps in `i` are in `co-adm`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.6.3, unnumbered.
Catalogue: ht-def-cluster-indexed-diagram-category-def-q-vert-c. -/
structure IsClusterDefGridVert (c : Q.OpShape ⥤ C) : Prop where
  adm_mem {x y : Q.OpShape} (a : x ⟶ y) (h : x.obj.1 = y.obj.1) : T.adm (c.map a)
  coAdm_mem {x y : Q.OpShape} (a : x ⟶ y) (h : x.obj.2 = y.obj.2) : K.coAdm (c.map a)

/-- The generating 1-morphisms of `def^Q_vert(C)`: components in `vert`, and for `j` fixed the
square `c_{i,j} → c_{i',j}` over `c'_{i,j} → c'_{i',j}` has defect in `adm ∩ co-adm`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.6.3, unnumbered.
Catalogue: ht-def-cluster-indexed-diagram-category-def-q-vert-c. -/
def clusterDefGridVertHom : MorphismProperty (Q.OpShape ⥤ C) :=
  fun _ c' α => ∃ hv : ∀ x, T.vert (α.app x), ∀ ⦃x y⦄ (a : x ⟶ y) (_ : x.obj.2 = y.obj.2)
    (hg : K.coAdm (c'.map a)), T.DefectIn (T.adm ⊓ K.coAdm) ⟨α.naturality a⟩ (hv y)
      (K.coAdm_le_horiz _ hg)

/-- `def^Q_vert(C)^{adm∩co-adm}_{co-adm,adm}`: the 1-full subcategory of `Maps(Qᵒᵖ, C)` on
`IsClusterDefGridVert`. Its 1-morphisms are generated by `clusterDefGridVertHom`. For the full
rectangle it is the grid category `…^{m,n}(C)` of diagrams satisfying `IsDefGridVert`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.6.3, unnumbered.
Catalogue: ht-def-cluster-indexed-diagram-category-def-q-vert-c. -/
abbrev ClusterDefGridVert :=
  OneFullSubcategory (K.clusterDefGridVertHom Q).multiplicativeClosure
    fun c => K.IsClusterDefGridVert Q c

end CoAdmissibleClass

end CategoryTheory
