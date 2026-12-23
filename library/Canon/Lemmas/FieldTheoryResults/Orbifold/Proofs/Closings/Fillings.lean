/-
The fillings of lists of surfaces made of fillings of the atoms.
-/
import Canon.Homfly.GraphBasis.Proofs.Spine.Components
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Closings.Lists
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DisjointUnion

/-!
# Fillings of lists

Given a filling of every atom, the union of a bracketed list of atoms is filled by the disjoint
union of copies of these fillings, one for every leaf.  Graphs in the fillings of two lists give
one graph in that of their product, and in every theory its vector is the product of their
vectors; the empty list has the graph without ribbons, with the vector of the unit.

## Main definitions

* `FieldTheoryResults.Orbifold.ListLeaf l`: the atoms of a list, with their labels.
* `FieldTheoryResults.Orbifold.listFilling N l`: the filling of a list.
* `FieldTheoryResults.Orbifold.ListLeaf.map N l i`: the copy of a filling in it.
* `FieldTheoryResults.Orbifold.joinGraph`: the graph of a product of lists.

## Main results

* `FieldTheoryResults.Orbifold.fillingVector_joinGraph`: its vector is the product.
* `FieldTheoryResults.Orbifold.fillingVector_listFilling_none`: the vector of the empty list.
-/

open scoped Manifold ContDiff TensorProduct
open CategoryTheory MonoidalCategory BordismB DGGPR DefectTQFT Set Function

noncomputable section

universe v u w

namespace FieldTheoryResults.Orbifold

variable {I : Type w}

/-- The leaves of a bracketed list that carry atoms. -/
def ListLeaf : FreeMagma (Option I) → Type
  | .of none => Empty
  | .of (some _) => Unit
  | .mul l l' => ListLeaf l ⊕ ListLeaf l'

namespace ListLeaf

/-- There are finitely many leaves. -/
instance instFintype : ∀ l : FreeMagma (Option I), Fintype (ListLeaf l)
  | .of none => inferInstanceAs (Fintype Empty)
  | .of (some _) => inferInstanceAs (Fintype Unit)
  | .mul l l' => @instFintypeSum _ _ (instFintype l) (instFintype l')

/-- The atom at a leaf. -/
def label : ∀ {l : FreeMagma (Option I)}, ListLeaf l → I
  | .of none, i => i.elim
  | .of (some a), _ => a
  | .mul _ _, .inl i => label i
  | .mul _ _, .inr i => label i

variable (A : I → BordismB.ExtendedSurface)

/-- The surface of the atom at a leaf inside the union of the list. -/
def surfaceMap : ∀ (l : FreeMagma (Option I)) (i : ListLeaf l),
    (A i.label).surface.carrier → (listSurface A l).surface.carrier
  | .of none, i => i.elim
  | .of (some _), _ => id
  | .mul l _, .inl i => Sum.inl ∘ surfaceMap l i
  | .mul _ l', .inr i => Sum.inr ∘ surfaceMap l' i

end ListLeaf

variable {A : I → BordismB.ExtendedSurface}
  (N : ∀ a, ExtendedBordismB BordismB.ExtendedSurface.empty (A a))

/-- The filling of a list: the disjoint union of the fillings at its leaves. -/
def listFilling : ∀ l, ExtendedBordismB BordismB.ExtendedSurface.empty (listSurface A l)
  | .of none => trivialCylinder BordismB.ExtendedSurface.empty
  | .of (some a) => N a
  | .mul l l' =>
    ⟨((listFilling l).toBordismB.sum (listFilling l').toBordismB).relabelIn
        (ClosedOrientedManifold.sumEmpty BordismB.ExtendedSurface.empty.surface).symm
        (Manifold.Orientation.Preserves.diffeomorph_symm
          (ClosedOrientedManifold.preserves_sumEmpty _)),
      (listFilling l).weight + (listFilling l').weight⟩

/-- The weight of the filling is the sum of those at the leaves. -/
theorem weight_listFilling :
    ∀ l, (listFilling N l).weight = ∑ i : ListLeaf l, (N i.label).weight
  | .of none => (Finset.sum_of_isEmpty (ι := Empty) _).symm
  | .of (some a) => (Fintype.sum_unique (ι := Unit) fun _ => (N a).weight).symm
  | .mul l l' => by
    show (listFilling N l).weight + (listFilling N l').weight = _
    rw [weight_listFilling l, weight_listFilling l']
    exact (Fintype.sum_sum_type fun i : ListLeaf l ⊕ ListLeaf l' =>
      (N (ListLeaf.label (l := .mul l l') i)).weight).symm

/-- The copy of the filling at a leaf in the filling of the list. -/
def ListLeaf.map : ∀ (l : FreeMagma (Option I)) (i : ListLeaf l),
    (N i.label).toBordismB.carrier → (listFilling N l).toBordismB.carrier
  | .of none, i => i.elim
  | .of (some _), _ => id
  | .mul l _, .inl i => Sum.inl ∘ ListLeaf.map l i
  | .mul _ l', .inr i => Sum.inr ∘ ListLeaf.map l' i

namespace ListLeaf

/-- The copies are local diffeomorphisms. -/
theorem isLocalDiffeomorph_map : ∀ (l : FreeMagma (Option I)) (i : ListLeaf l),
    IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (ListLeaf.map N l i)
  | .of none, i => i.elim
  | .of (some _), _ => (Diffeomorph.refl _ _ _).isLocalDiffeomorph
  | .mul l _, .inl i => fun x =>
    IsLocalDiffeomorphAt.comp (hf := isLocalDiffeomorph_map l i x)
      (hg := isLocalDiffeomorphAt_inl _)
  | .mul _ l', .inr i => fun x =>
    IsLocalDiffeomorphAt.comp (hf := isLocalDiffeomorph_map l' i x)
      (hg := isLocalDiffeomorphAt_inr _)

/-- The copies are differentiable. -/
theorem mdifferentiable_map (l : FreeMagma (Option I)) (i : ListLeaf l) :
    MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (ListLeaf.map N l i) :=
  (isLocalDiffeomorph_map N l i).mdifferentiable (by simp)

/-- The copies are injective. -/
theorem injective_map : ∀ (l : FreeMagma (Option I)) (i : ListLeaf l),
    Injective (ListLeaf.map N l i)
  | .of none, i => i.elim
  | .of (some _), _ => injective_id
  | .mul l _, .inl i => Sum.inl_injective.comp (injective_map l i)
  | .mul _ l', .inr i => Sum.inr_injective.comp (injective_map l' i)

/-- The copies preserve the orientations. -/
theorem preserves_map : ∀ (l : FreeMagma (Option I)) (i : ListLeaf l),
    (N i.label).toBordismB.orientation.Preserves (listFilling N l).toBordismB.orientation
      (ListLeaf.map N l i)
  | .of none, i => i.elim
  | .of (some _), _ => Manifold.Orientation.Preserves.id _
  | .mul l _, .inl i => fun x =>
    (Manifold.Orientation.preserves_inl _ _ (ListLeaf.map N l i x)).comp (preserves_map l i x)
      ((isLocalDiffeomorphAt_inl (n := ∞) _).mdifferentiableAt (by simp))
      (mdifferentiable_map N l i x)
  | .mul _ l', .inr i => fun x =>
    (Manifold.Orientation.preserves_inr _ _ (ListLeaf.map N l' i x)).comp (preserves_map l' i x)
      ((isLocalDiffeomorphAt_inr (n := ∞) _).mdifferentiableAt (by simp))
      (mdifferentiable_map N l' i x)

/-- The copies cover the filling, without overlaps. -/
theorem existsUnique_mem_range : ∀ (l : FreeMagma (Option I))
    (x : (listFilling N l).toBordismB.carrier), ∃! i, x ∈ range (ListLeaf.map N l i)
  | .of none, x => ((BordismB.isEmpty_cylinder_empty 2).false x).elim
  | .of (some _), x => ⟨Unit.unit, ⟨x, rfl⟩, fun _ _ => rfl⟩
  | .mul l l', .inl x => by
    obtain ⟨i, ⟨y, hy⟩, hu⟩ := existsUnique_mem_range l x
    refine ⟨.inl i, ⟨y, congrArg Sum.inl hy⟩, ?_⟩
    rintro (j | j) ⟨z, hz⟩
    · exact congrArg Sum.inl (hu j ⟨z, Sum.inl_injective hz⟩)
    · exact absurd hz Sum.inr_ne_inl
  | .mul l l', .inr x => by
    obtain ⟨i, ⟨y, hy⟩, hu⟩ := existsUnique_mem_range l' x
    refine ⟨.inr i, ⟨y, congrArg Sum.inr hy⟩, ?_⟩
    rintro (j | j) ⟨z, hz⟩
    · exact absurd hz Sum.inl_ne_inr
    · exact congrArg Sum.inr (hu j ⟨z, Sum.inr_injective hz⟩)

/-- The collar of the filling is that of the copies. -/
theorem map_outCollar : ∀ (l : FreeMagma (Option I)) (i : ListLeaf l)
    (p : EuclideanHalfSpace 1 × (A i.label).surface.carrier),
    ListLeaf.map N l i ((N i.label).toBordismB.outCollar p) =
      (listFilling N l).toBordismB.outCollar (p.1, surfaceMap A l i p.2)
  | .of none, i, _ => i.elim
  | .of (some _), _, _ => rfl
  | .mul l _, .inl i, p => congrArg Sum.inl (map_outCollar l i p)
  | .mul _ l', .inr i, p => congrArg Sum.inr (map_outCollar l' i p)

end ListLeaf

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable (m : ∀ l, Set (MarkedPoint C (listSurface A l).surface)) (hf : ∀ l, (m l).Finite)
  (hi : ∀ l, (m l).InjOn MarkedPoint.pt)

/-- The union of a list with given marks. -/
abbrev markedList (l : FreeMagma (Option I)) : DecoratedSurface C :=
  ⟨listSurface A l, m l, hf l, hi l⟩

variable {m hf hi}
  (hsum : ∀ l l', (markedList m hf hi l).sum (markedList m hf hi l') =
    markedList m hf hi (FreeMagma.mul l l'))

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
include hsum in
/-- The marks of a product of lists are those of the lists. -/
theorem marks_markedList_mul (l l' : FreeMagma (Option I)) :
    ((markedList m hf hi l).sum (markedList m hf hi l')).marks = m (FreeMagma.mul l l') := by
  have h := hsum l l'
  simp only [markedList, DecoratedSurface.sum] at h ⊢
  injection h

/-- The juxtaposition of graphs in the fillings of two lists. -/
def joinGraph {l l' : FreeMagma (Option I)}
    (G : CobordismGraph (S := DecoratedSurface.empty) (S' := markedList m hf hi l)
      (listFilling N l).toBordismB)
    (G' : CobordismGraph (S := DecoratedSurface.empty) (S' := markedList m hf hi l')
      (listFilling N l').toBordismB) :
    CobordismGraph (S := DecoratedSurface.empty) (S' := markedList m hf hi (FreeMagma.mul l l'))
      (listFilling N (.mul l l')).toBordismB :=
  copyMarks ((G.juxtapose G' (δ := 1 / 8) ⟨by norm_num, le_rfl⟩).relabelIn
      (SurfaceIso.sumEmpty (DecoratedSurface.empty (C := C))).symm) rfl
    (marks_markedList_mul hsum l l')

variable {k : Type v} [Field k] [BraidedCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {r : k} (Z : RTTheory k θ r)

/-- The vector of the juxtaposition is the product of the vectors. -/
theorem fillingVector_joinGraph {l l' : FreeMagma (Option I)}
    (G : CobordismGraph (S := DecoratedSurface.empty) (S' := markedList m hf hi l)
      (listFilling N l).toBordismB)
    (G' : CobordismGraph (S := DecoratedSurface.empty) (S' := markedList m hf hi l')
      (listFilling N l').toBordismB) :
    fillingVector Z.map Z.unit (S := markedList m hf hi (FreeMagma.mul l l'))
        ⟨_, joinGraph N hsum G G', (listFilling N (.mul l l')).weight⟩ =
      ((Z.μ (markedList m hf hi l) (markedList m hf hi l')).hom ≫
        eqToHom (congrArg Z.obj (hsum l l'))).hom
          (fillingVector Z.map Z.unit (S := markedList m hf hi l)
              ⟨_, G, (listFilling N l).weight⟩ ⊗ₜ[k]
            fillingVector Z.map Z.unit (S := markedList m hf hi l')
              ⟨_, G', (listFilling N l').weight⟩) := by
  have hδ : (1 / 8 : ℝ) ∈ Ioc (0 : ℝ) (1 / 8) := ⟨by norm_num, le_rfl⟩
  let M : DecoratedCobordism DecoratedSurface.empty (markedList m hf hi l) :=
    ⟨_, G, (listFilling N l).weight⟩
  let M' : DecoratedCobordism DecoratedSurface.empty (markedList m hf hi l') :=
    ⟨_, G', (listFilling N l').weight⟩
  let X : DecoratedCobordism (DecoratedSurface.empty.sum DecoratedSurface.empty)
      ((markedList m hf hi l).sum (markedList m hf hi l')) :=
    ⟨M.toBordismB.sum M'.toBordismB, G.juxtapose G' hδ, M.weight + M'.weight⟩
  have hX : M.IsDisjointUnion M' X :=
    ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _, G.figure_juxtapose_fst G' hδ,
      G.figure_juxtapose_snd G' hδ, rfl⟩
  have hv : fillingVector Z.map Z.unit (X.relabelIn (SurfaceIso.sumEmpty
      (DecoratedSurface.empty (C := C))).symm) =
      (Z.μ (markedList m hf hi l) (markedList m hf hi l')).hom.hom
        (fillingVector Z.map Z.unit M ⊗ₜ[k] fillingVector Z.map Z.unit M') :=
    SkeinStructure.GraphBasis.fillingVector_sum Z.isGraphTQFT.1 hX
  rw [ModuleCat.comp_apply, ← hv]
  have e := map_copyMarks Z (E := BordismB.ExtendedSurface.empty)
    (E' := (listSurface A l).sum (listSurface A l'))
    ((G.juxtapose G' hδ).relabelIn
      (SurfaceIso.sumEmpty (DecoratedSurface.empty (C := C))).symm)
    (fn := DecoratedSurface.empty.finite_marks) (jn := DecoratedSurface.empty.injOn_pt)
    (fn' := hf (FreeMagma.mul l l')) (jn' := hi (FreeMagma.mul l l')) rfl
    (marks_markedList_mul hsum l l') rfl (hsum l l')
    ((listFilling N l).weight + (listFilling N l').weight)
  exact congrArg (fun f => ModuleCat.Hom.hom f (Z.unit.hom.hom (1 : k))) e.symm

omit [Field k] [BraidedCategory C] [Preadditive C] in
/-- The empty list is filled by the cylinder without ribbons. -/
theorem exists_graph_listFilling_none :
    ∃ G : CobordismGraph (S := DecoratedSurface.empty) (S' := markedList m hf hi (.of none))
      (listFilling N (.of none)).toBordismB, G.figure = (∅, ∅) :=
  ⟨CobordismGraph.withoutRibbons (S := DecoratedSurface.empty)
      (S' := markedList m hf hi (.of none)) rfl (eq_empty_of_forall_notMem fun p _ =>
        isEmptyElim (α := BordismB.ExtendedSurface.empty.surface.carrier) p.pt) _,
    CobordismGraph.figure_withoutRibbons _ _ _⟩

/-- A graph without figure in the filling of the empty list has the vector of the unit. -/
theorem fillingVector_listFilling_none
    (h₀ : DecoratedSurface.empty = markedList m hf hi (.of none))
    (G : CobordismGraph (S := DecoratedSurface.empty) (S' := markedList m hf hi (.of none))
      (listFilling N (.of none)).toBordismB) (hG : G.figure = (∅, ∅)) :
    fillingVector Z.map Z.unit (S := markedList m hf hi (.of none))
        ⟨_, G, (listFilling N (.of none)).weight⟩ =
      (Z.unit.hom ≫ eqToHom (congrArg Z.obj h₀)).hom (1 : k) := by
  let W := BordismB.cylinder BordismB.ExtendedSurface.empty.surface
  have hm : (∅ : Set (MarkedPoint C BordismB.ExtendedSurface.empty.surface)) =
      m (.of none) :=
    (eq_empty_of_forall_notMem fun p _ =>
      isEmptyElim (α := BordismB.ExtendedSurface.empty.surface.carrier) p.pt).symm
  let G₀ : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
      (S' := DecoratedSurface.empty) W :=
    CobordismGraph.withoutRibbons (S := DecoratedSurface.empty)
      (S' := DecoratedSurface.empty) rfl rfl W
  let G₁ := copyMarks (E := BordismB.ExtendedSurface.empty)
    (E' := BordismB.ExtendedSurface.empty) (fn := DecoratedSurface.empty.finite_marks)
    (jn := DecoratedSurface.empty.injOn_pt) (fn' := hf (.of none)) (jn' := hi (.of none))
    G₀ rfl hm
  have hG₁ : G.figure = G₁.figure := hG.trans
    (CobordismGraph.figure_withoutRibbons (S := DecoratedSurface.empty)
      (S' := DecoratedSurface.empty) rfl rfl W).symm
  refine (congrArg (fun f => ModuleCat.Hom.hom (Z.unit.hom ≫ f) (1 : k))
    (Z.isGraphTQFT.1.map_congr
      (⟨_, G, (listFilling N (.of none)).weight⟩ :
        DecoratedCobordism DecoratedSurface.empty (markedList m hf hi (.of none)))
      ⟨_, G₁, (listFilling N (.of none)).weight⟩
      ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _,
        (BordismFigure.map_id_eq _).trans hG₁, rfl⟩)).trans ?_
  have hid : Z.map (⟨W, G₀, 0⟩ : DecoratedCobordism (DecoratedSurface.empty :
      DecoratedSurface C) DecoratedSurface.empty) = 𝟙 _ :=
    Z.isGraphTQFT.1.map_id _ _ (SkeinStructure.GraphBasis.isMappingCylinder_plain_cylinder
      (A := DecoratedSurface.empty) rfl)
  have e := map_copyMarks Z (E := BordismB.ExtendedSurface.empty)
    (E' := BordismB.ExtendedSurface.empty) G₀
    (fn := DecoratedSurface.empty.finite_marks) (jn := DecoratedSurface.empty.injOn_pt)
    (fn' := hf (.of none)) (jn' := hi (.of none)) rfl hm rfl h₀ 0
  have e' := (Category.id_comp _).symm.trans
    ((congrArg (· ≫ eqToHom (congrArg Z.obj h₀)) hid.symm).trans e)
  exact congrArg (fun f => ModuleCat.Hom.hom f (Z.unit.hom.hom (1 : k))) e'.symm

end FieldTheoryResults.Orbifold

end
