import Canon.CobordismLow.DimensionOne.Proofs.Local.Faces
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.ConeExtension

/-!
# The shape of an outer cell

An element of the diagram corepresented by `(⟨2⟩, [n + 1])` is a map of labels and a simplex of
`Δ[n + 1]`.  The outer cell consists of the elements which give both labels one value when the
simplex meets the apex `n + 1`: it is the simplex of one label glued, along the face opposite to
the apex, to the face of two labels, the strand and the child.  A downward closed family of sets
of the other vertices cuts out the elements whose vertices other than the apex lie in it, with
those that kill the child.

Monotone maps of vertices which keep the apex act on these shapes.

## Main definitions

* `CobordismLow.DimensionOne.outerPart`: the shape of an outer cell at a family of sets.
* `CobordismLow.DimensionOne.outerCell`, `outerBoundary`, `outerBase`: the cell, its boundary
  and its part at the last vertex before the apex.
* `CobordismLow.DimensionOne.vertexPull`: the action of a map of vertices.

## Main results

* `CobordismLow.DimensionOne.isShape_outerPart`: the shape axioms.
* `CobordismLow.DimensionOne.exists_vertexPull_eq`: elements on the vertices in the image of an
  injective map come from its source.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismLow.DimensionOne

open Local

variable {n n' : ℕ} {d : Index} {l : SimplexCategoryᵒᵖ}

/-- The diagram in which outer cells live. -/
abbrev outerAmbient (n : ℕ) : Diagram :=
  corep (Index.mk 2 (n + 1))

/-- An element of the ambient diagram of an outer cell as a map of indices. -/
def elementHom (z : ((outerAmbient n).obj d).obj l) : Index.mk 2 (n + 1) ⟶ d :=
  z

/-- The simplex of an element. -/
def elementVertices (z : ((outerAmbient n).obj d).obj l) :
    Fin ((d.2.unop 0).len + 1) →o Fin (n + 1 + 1) :=
  vertexMap (elementHom z)

/-- The map of labels of an element. -/
def elementLabel (z : ((outerAmbient n).obj d).obj l) : Fin 3 → Fin (Nat.succ d.1) :=
  labelMap (m := d.1) (a := d.2) (elementHom z)

/-- The vertices of an element other than the apex. -/
def elementSpan (z : ((outerAmbient n).obj d).obj l) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun i ↦ ∃ x, elementVertices z x = i.castSucc

/-- An element of the outer cell: at the apex the two labels have one value. -/
def IsOuter (z : ((outerAmbient n).obj d).obj l) : Prop :=
  ∀ x, elementVertices z x = Fin.last (n + 1) → elementLabel z 1 = elementLabel z 2

/-- An element killing the child. -/
def KillsChild (z : ((outerAmbient n).obj d).obj l) : Prop :=
  elementLabel z 2 = 0

/-- A map of indices acts on simplices by composition. -/
theorem elementVertices_map {d' : Index} (a : d ⟶ d') (z : ((outerAmbient n).obj d).obj l)
    (x : Fin ((d'.2.unop 0).len + 1)) :
    elementVertices (((outerAmbient n).map a).app l z) x =
      elementVertices z ((a.2.unop 0).toOrderHom x) :=
  rfl

/-- The shape of an outer cell at a family of sets of vertices. -/
def outerPart (n : ℕ) (A : LowerSet (Finset (Fin (n + 1)))) : Sub (outerAmbient n) :=
  Sub.ofMem (fun z ↦ IsOuter z ∧ (KillsChild z ∨ elementSpan z = ∅ ∨ elementSpan z ∈ A))
    (fun _ _ h ↦ h) fun a _ z ⟨h, h'⟩ ↦ ⟨fun x hx ↦ congrArg a.1.hom.toFun
      (h _ ((elementVertices_map a z x).symm.trans hx)),
      by
        have hle : elementSpan (((outerAmbient n).map a).app _ z) ⊆ elementSpan z := fun i hi ↦ by
          obtain ⟨x, hx⟩ := (Finset.mem_filter.1 hi).2
          exact Finset.mem_filter.2
            ⟨Finset.mem_univ _, _, (elementVertices_map a z x).symm.trans hx⟩
        exact h'.imp (fun h ↦ (congrArg a.1.hom.toFun h).trans a.1.hom.map_point)
          (Or.imp (fun h ↦ Finset.subset_empty.1 (hle.trans h.le)) (A.lower hle))⟩

/-- Membership in a shape. -/
theorem mem_outerPart {A : LowerSet (Finset (Fin (n + 1)))}
    {z : ((outerAmbient n).obj d).obj l} :
    (outerPart n A).Mem z ↔
      IsOuter z ∧ (KillsChild z ∨ elementSpan z = ∅ ∨ elementSpan z ∈ A) :=
  Iff.rfl

/-- Outer cells are shapes. -/
theorem isShape_outerPart (n : ℕ) : IsShape (outerPart n) where
  mem_sup A B {_ _} z := by
    simp only [mem_outerPart, LowerSet.mem_sup_iff]
    tauto
  mem_inf A B {_ _} z := by
    simp only [mem_outerPart, LowerSet.mem_inf_iff]
    tauto

/-- The outer cell. -/
abbrev outerCell (n : ℕ) : Sub (outerAmbient n) :=
  outerPart n (LowerSet.Iic Finset.univ)

/-- The boundary of the outer cell: all but the parent and the child. -/
abbrev outerBoundary (n : ℕ) : Sub (outerAmbient n) :=
  outerPart n (LowerSet.Iio Finset.univ)

/-- The part of the outer cell at its last vertex before the apex: the strand and the last
edge. -/
abbrev outerBase (n : ℕ) : Sub (outerAmbient n) :=
  outerPart n (LowerSet.Iic {Fin.last n})

/-- The boundary lies in the outer cell. -/
theorem outerBoundary_le_outerCell (n : ℕ) : outerBoundary n ≤ outerCell n :=
  (isShape_outerPart n).mono fun _ hU ↦ LowerSet.mem_Iic_iff.2 (LowerSet.mem_Iio_iff.1 hU).le

/-- When there is a vertex before the last, the part at the last vertex lies in the boundary. -/
theorem outerBase_le_outerBoundary (hn : 0 < n) : outerBase n ≤ outerBoundary n :=
  (isShape_outerPart n).mono fun U hU ↦ LowerSet.mem_Iio_iff.2 (lt_of_le_of_ne
    (Finset.subset_univ U) fun h ↦ by
      have h₀ := Finset.mem_singleton.1 (LowerSet.mem_Iic_iff.1 hU
        (h ▸ Finset.mem_univ (0 : Fin (n + 1))))
      exact hn.ne (congrArg Fin.val h₀))

section Vertices

variable (e : Fin (n' + 1 + 1) →o Fin (n + 1 + 1))

/-- The map of ambient diagrams given by a map of vertices. -/
def vertexPull : outerAmbient n' ⟶ outerAmbient n :=
  corepMap (((𝟙 _, Quiver.Hom.op fun _ ↦ SimplexCategory.Hom.mk e) :
    Index.mk 2 (n + 1) ⟶ Index.mk 2 (n' + 1)))

/-- A map of vertices acts on simplices by composition. -/
theorem elementVertices_vertexPull (z : ((outerAmbient n').obj d).obj l)
    (x : Fin ((d.2.unop 0).len + 1)) :
    elementVertices (((vertexPull e).app d).app l z) x = e (elementVertices z x) :=
  rfl

/-- An injective map of vertices is injective on elements. -/
theorem injective_vertexPull (he : Function.Injective e) (d : Index) (l : SimplexCategoryᵒᵖ) :
    Function.Injective (((vertexPull e).app d).app l) := fun z z' h ↦ by
  have h₁ : elementLabel z = elementLabel z' :=
    congrArg (fun w ↦ elementLabel (n := n) (d := d) (l := l) w) h
  have h₂ : ∀ x, elementVertices z x = elementVertices z' x := fun x ↦
    he (congrArg (fun w ↦ elementVertices (n := n) (d := d) (l := l) w x) h)
  refine Prod.ext (InducedCategory.hom_ext (Pointed.Hom.ext h₁)) (Quiver.Hom.unop_inj ?_)
  funext i
  obtain rfl := Subsingleton.elim i 0
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h₂))

variable {e}

/-- An element whose vertices lie in the image of an injective map of vertices comes from its
source. -/
theorem exists_vertexPull_eq (he : Function.Injective e) {z : ((outerAmbient n).obj d).obj l}
    (h : ∀ x, ∃ j, e j = elementVertices z x) : ∃ y, ((vertexPull e).app d).app l y = z := by
  choose j hj using h
  have hmono : Monotone j := fun x x' hx ↦
    ((e.monotone.strictMono_of_injective he).le_iff_le).1
      (hj x ▸ hj x' ▸ (elementVertices z).monotone hx)
  refine ⟨((elementHom z).1, Quiver.Hom.op fun i ↦ (show _ ⟶ _ from by
    obtain rfl := Subsingleton.elim i 0
    exact SimplexCategory.Hom.mk ⟨j, hmono⟩)), ?_⟩
  refine Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj ?_)
  funext i
  obtain rfl := Subsingleton.elim i 0
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext hj))

variable (hlast : ∀ j, e j = Fin.last (n + 1) → j = Fin.last (n' + 1))

include hlast

/-- A map of vertices which sends only the apex to the apex keeps outer cells. -/
theorem IsOuter.vertexPull {z : ((outerAmbient n').obj d).obj l} (h : IsOuter z) :
    IsOuter (((DimensionOne.vertexPull e).app d).app l z) := fun x hx ↦
  h x (hlast _ hx)

/-- A map of vertices which sends only the apex to the apex maps shapes to shapes. -/
theorem outerPart_le_preimage {A' : LowerSet (Finset (Fin (n' + 1)))}
    {A : LowerSet (Finset (Fin (n + 1)))} (hA : ∀ U ∈ A',
      (Finset.univ.filter fun i : Fin (n + 1) ↦ ∃ j ∈ U, e j.castSucc = i.castSucc) ∈ A)
    (happ : e (Fin.last (n' + 1)) = Fin.last (n + 1)) :
    outerPart n' A' ≤ Sub.preimage (vertexPull e) (outerPart n A) := fun _ _ z hz ↦ by
  obtain ⟨h, h'⟩ := mem_outerPart.1 hz
  refine ⟨h.vertexPull hlast, ?_⟩
  have hspan : ∀ i, i ∈ elementSpan (((vertexPull e).app _).app _ z) →
      ∃ j ∈ elementSpan z, e j.castSucc = i.castSucc := fun i hi ↦ by
    obtain ⟨x, hx⟩ := (Finset.mem_filter.1 hi).2
    rw [elementVertices_vertexPull] at hx
    have hne : elementVertices z x ≠ Fin.last (n' + 1) := fun h ↦
      Fin.castSucc_ne_last i (hx.symm.trans (h ▸ happ))
    exact ⟨(elementVertices z x).castPred hne, Finset.mem_filter.2
      ⟨Finset.mem_univ _, x, (Fin.castSucc_castPred _ hne).symm⟩,
      by rw [Fin.castSucc_castPred]; exact hx⟩
  refine h'.imp id (Or.imp (fun h ↦ ?_) fun h ↦ A.lower (fun i hi ↦
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hspan i hi⟩) (hA _ h))
  refine Finset.eq_empty_of_forall_notMem fun i hi ↦ ?_
  obtain ⟨j, hj, -⟩ := hspan i hi
  exact Finset.notMem_empty j (h ▸ hj)

omit hlast in
/-- The vertices of an element before the apex, from those of its image. -/
theorem mem_elementSpan_vertexPull {z : ((outerAmbient n').obj d).obj l} {j : Fin (n' + 1)}
    (hj : j ∈ elementSpan z) {i : Fin (n + 1)} (hi : e j.castSucc = i.castSucc) :
    i ∈ elementSpan (((vertexPull e).app d).app l z) := by
  obtain ⟨x, hx⟩ := (Finset.mem_filter.1 hj).2
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, x, by rw [elementVertices_vertexPull, hx, hi]⟩

end Vertices

end CobordismLow.DimensionOne
