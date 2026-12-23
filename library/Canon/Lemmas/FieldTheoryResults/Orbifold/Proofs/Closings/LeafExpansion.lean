/-
Lists of combinations of vectors of fillings, expanded over the leaves.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Closings.Fillings

/-!
# Lists of combinations of vectors of fillings

When the vector of every atom is a combination of vectors of graphs in its filling, the vector of
a list is the combination, over all choices of one graph for every leaf, of the vectors of the
graphs in the filling of the list whose figures are the unions of the chosen ones.  Two leaves with
the same atom choose independently.

## Main definitions

* `FieldTheoryResults.Orbifold.leafFigure N l T`: the union of figures given leaf by leaf.

## Main results

* `FieldTheoryResults.Orbifold.exists_graphs_leafExpansion`: the expansion for marked lists.
* `FieldTheoryResults.Orbifold.exists_graphs_listVector_sum`: for surfaces without marks.
* `FieldTheoryResults.Orbifold.IsStateSum.exists_graphs_listValue_sum`: for the dual surfaces of a state sum.
-/

open scoped Manifold ContDiff TensorProduct
open CategoryTheory MonoidalCategory BordismB DGGPR DefectTQFT Set Function

noncomputable section

universe v u w x

namespace FieldTheoryResults.Orbifold

variable {I : Type w} {A : I → BordismB.ExtendedSurface}
  (N : ∀ a, ExtendedBordismB BordismB.ExtendedSurface.empty (A a))
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The union in the filling of a list of the images of figures given leaf by leaf. -/
def leafFigure (l : FreeMagma (Option I))
    (T : ∀ i : ListLeaf l, BordismFigure C (N i.label).toBordismB.carrier) :
    BordismFigure C (listFilling N l).toBordismB.carrier :=
  (⋃ i, ((T i).map (ListLeaf.map N l i)).1, ⋃ i, ((T i).map (ListLeaf.map N l i)).2)

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- An atom has the figure of its leaf. -/
theorem leafFigure_some (a : I)
    (T : ∀ i : ListLeaf (.of (some a)), BordismFigure C (N (ListLeaf.label i)).toBordismB.carrier) :
    leafFigure N (.of (some a)) T = T Unit.unit := by
  refine Prod.ext ?_ ?_
  · refine (iSup_unique (ι := Unit) _).trans ?_
    exact congrArg Prod.fst (BordismFigure.map_id_eq (T Unit.unit))
  · refine (iSup_unique (ι := Unit) _).trans ?_
    exact congrArg Prod.snd (BordismFigure.map_id_eq (T Unit.unit))

variable {m : ∀ l, Set (MarkedPoint C (listSurface A l).surface)} {hf : ∀ l, (m l).Finite}
  {hi : ∀ l, (m l).InjOn MarkedPoint.pt}
  (hsum : ∀ l l', (markedList m hf hi l).sum (markedList m hf hi l') =
    markedList m hf hi (FreeMagma.mul l l'))

/-- The figure of the juxtaposition of graphs given leaf by leaf. -/
theorem figure_joinGraph_leafFigure {l l' : FreeMagma (Option I)}
    (G : CobordismGraph (S := DecoratedSurface.empty) (S' := markedList m hf hi l)
      (listFilling N l).toBordismB)
    (G' : CobordismGraph (S := DecoratedSurface.empty) (S' := markedList m hf hi l')
      (listFilling N l').toBordismB)
    (T : ∀ i : ListLeaf (.mul l l'),
      BordismFigure C (N (ListLeaf.label i)).toBordismB.carrier)
    (hG : G.figure = leafFigure N l fun i => T (.inl i))
    (hG' : G'.figure = leafFigure N l' fun i => T (.inr i)) :
    (joinGraph N hsum G G').figure = leafFigure N (.mul l l') T := by
  have e : ∀ {l₀ : FreeMagma (Option I)} {Y : Type} [TopologicalSpace Y]
      [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y]
      (f : (listFilling N l₀).toBordismB.carrier → Y),
      MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f →
      ∀ T₀ : ∀ i : ListLeaf l₀, BordismFigure C (N i.label).toBordismB.carrier,
      (leafFigure N l₀ T₀).map f =
        (⋃ i, ((T₀ i).map (f ∘ ListLeaf.map N l₀ i)).1,
          ⋃ i, ((T₀ i).map (f ∘ ListLeaf.map N l₀ i)).2) := by
    intro l₀ Y _ _ f hf' T₀
    refine Prod.ext ?_ ?_ <;>
    · refine image_iUnion.trans (iUnion_congr fun i => ?_)
      rw [← BordismFigure.map_map_eq _ _ _ (ListLeaf.mdifferentiable_map N l₀ i) hf']
      rfl
  have hl := e (Sum.inl : _ → (listFilling N l).toBordismB.carrier ⊕
    (listFilling N l').toBordismB.carrier)
    (fun x => (isLocalDiffeomorphAt_inl (n := ∞) x).mdifferentiableAt (by simp))
    fun i => T (.inl i)
  have hr := e (Sum.inr : _ → (listFilling N l).toBordismB.carrier ⊕
    (listFilling N l').toBordismB.carrier)
    (fun x => (isLocalDiffeomorphAt_inr (n := ∞) x).mdifferentiableAt (by simp))
    fun i => T (.inr i)
  rw [← hG] at hl
  rw [← hG'] at hr
  refine Prod.ext ?_ ?_
  · refine (G.figure_juxtapose_fst G' ⟨by norm_num, le_rfl⟩).trans ?_
    refine (congrArg₂ (· ∪ ·) (congrArg Prod.fst hl) (congrArg Prod.fst hr)).trans ?_
    refine Eq.trans ?_ (iUnion_sum (α := ListLeaf l) (β := ListLeaf l')
      (s := fun i => ((T i).map (ListLeaf.map N (.mul l l') i)).1)).symm
    rfl
  · refine (G.figure_juxtapose_snd G' ⟨by norm_num, le_rfl⟩).trans ?_
    refine (congrArg₂ (· ∪ ·) (congrArg Prod.snd hl) (congrArg Prod.snd hr)).trans ?_
    refine Eq.trans ?_ (iUnion_sum (α := ListLeaf l) (β := ListLeaf l')
      (s := fun i => ((T i).map (ListLeaf.map N (.mul l l') i)).2)).symm
    rfl

variable {k : Type v} [Field k] [BraidedCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {r : k} (Z : RTTheory k θ r)

open scoped Classical in
include hsum in
/-- **The expansion over the leaves.**  Let the vectors `y` of marked lists be products of those
of the atoms, these being combinations of vectors of graphs in the fillings.  Then the vector of a
list is the combination over choices at the leaves of vectors of graphs with the unions of the
chosen figures. -/
theorem exists_graphs_leafExpansion (h₀ : DecoratedSurface.empty = markedList m hf hi (.of none))
    {J : I → Type x} [∀ a, Fintype (J a)]
    (G : ∀ a, J a → CobordismGraph (S := DecoratedSurface.empty)
      (S' := markedList m hf hi (.of (some a))) (N a).toBordismB)
    (c : ∀ a, J a → k) (y : ∀ l, Z.obj (markedList m hf hi l))
    (hnone : y (.of none) = (Z.unit.hom ≫ eqToHom (congrArg Z.obj h₀)).hom (1 : k))
    (hsome : ∀ a, y (.of (some a)) = ∑ j, c a j • fillingVector Z.map Z.unit
      (S := markedList m hf hi (.of (some a))) ⟨_, G a j, (N a).weight⟩)
    (hmul : ∀ l l', y (.mul l l') = ((Z.μ (markedList m hf hi l) (markedList m hf hi l')).hom ≫
      eqToHom (congrArg Z.obj (hsum l l'))).hom (y l ⊗ₜ[k] y l')) :
    ∀ l, ∃ G' : (∀ i : ListLeaf l, J i.label) → CobordismGraph (S := DecoratedSurface.empty)
        (S' := markedList m hf hi l) (listFilling N l).toBordismB,
      (∀ f, (G' f).figure = leafFigure N l fun i => (G i.label (f i)).figure) ∧
      y l = ∑ f : ∀ i : ListLeaf l, J i.label, (∏ i : ListLeaf l, c i.label (f i)) •
        fillingVector Z.map Z.unit (S := markedList m hf hi l)
          ⟨_, G' f, (listFilling N l).weight⟩
  | .of none => by
    obtain ⟨G₀, hG₀⟩ := exists_graph_listFilling_none N (m := m) (hf := hf) (hi := hi)
    have : IsEmpty (ListLeaf (.of none : FreeMagma (Option I))) := inferInstanceAs (IsEmpty Empty)
    refine ⟨fun _ => G₀, fun f => hG₀.trans ?_, ?_⟩
    · exact Prod.ext (iUnion_of_empty _).symm (iUnion_of_empty _).symm
    rw [Fintype.sum_unique, Fintype.prod_empty, one_smul, hnone]
    exact (fillingVector_listFilling_none N Z h₀ G₀ hG₀).symm
  | .of (some a) => by
    refine ⟨fun f => G a (f Unit.unit), fun f =>
      (leafFigure_some N a fun i => (G i.label (f i)).figure).symm, ?_⟩
    rw [hsome a]
    let e : J a ≃ (∀ i : ListLeaf (.of (some a)), J i.label) :=
      (Equiv.funUnique Unit (J a)).symm
    refine Fintype.sum_equiv e _ _ fun j => ?_
    congr 1
    exact (Fintype.prod_unique (ι := Unit) fun _ => c a j).symm
  | .mul l l' => by
    obtain ⟨G₁, hG₁, h₁⟩ := exists_graphs_leafExpansion h₀ G c y hnone hsome hmul l
    obtain ⟨G₂, hG₂, h₂⟩ := exists_graphs_leafExpansion h₀ G c y hnone hsome hmul l'
    let e : (∀ i : ListLeaf (.mul l l'), J i.label) ≃
        (∀ i : ListLeaf l, J i.label) × (∀ i : ListLeaf l', J i.label) :=
      Equiv.sumPiEquivProdPi fun i : ListLeaf l ⊕ ListLeaf l' =>
        J (ListLeaf.label (l := .mul l l') i)
    refine ⟨fun f => joinGraph N hsum (G₁ fun i => f (.inl i)) (G₂ fun i => f (.inr i)),
      fun f => figure_joinGraph_leafFigure N hsum _ _ _ (hG₁ _) (hG₂ _), ?_⟩
    rw [hmul l l', h₁, h₂, TensorProduct.sum_tmul]
    simp only [TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul, map_sum, map_smul]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e.symm _ _ fun p => ?_
    rw [fillingVector_joinGraph N hsum Z]
    congr 1
    exact (Fintype.prod_sum_type (α₁ := ListLeaf l) (α₂ := ListLeaf l') fun i =>
      c (ListLeaf.label (l := .mul l l') i) (e.symm p i)).symm

open scoped Classical in
/-- **Lists of combinations of vectors of fillings without marks**, expanded over the leaves. -/
theorem exists_graphs_listVector_sum {J : I → Type x} [∀ a, Fintype (J a)]
    (G : ∀ a, J a → CobordismGraph (S := DecoratedSurface.empty)
      (S' := DecoratedSurface.ofExtended (C := C) (A a)) (N a).toBordismB)
    (c : ∀ a, J a → k) (l : FreeMagma (Option I)) :
    ∃ G' : (∀ i : ListLeaf l, J i.label) → CobordismGraph (S := DecoratedSurface.empty)
        (S' := DecoratedSurface.ofExtended (C := C) (listSurface A l))
        (listFilling N l).toBordismB,
      (∀ f, (G' f).figure = leafFigure N l fun i => (G i.label (f i)).figure) ∧
      listVector A Z (fun a => ∑ j, c a j • fillingVector Z.map Z.unit
          ⟨_, G a j, (N a).weight⟩) l =
        ∑ f : ∀ i : ListLeaf l, J i.label, (∏ i : ListLeaf l, c i.label (f i)) •
          fillingVector Z.map Z.unit ⟨_, G' f, (listFilling N l).weight⟩ :=
  exists_graphs_leafExpansion N (m := fun _ => ∅) (hf := fun _ => finite_empty)
    (hi := fun _ => injOn_empty _) (fun _ _ => ofExtended_sum _ _) Z rfl G c
    (listVector A Z fun a => ∑ j, c a j • fillingVector Z.map Z.unit ⟨_, G a j, (N a).weight⟩)
    (congrArg (fun f => ModuleCat.Hom.hom f (1 : k)) (Category.comp_id Z.unit.hom).symm)
    (fun _ => rfl) (fun _ _ => rfl) l

variable [MonoidalPreadditive C] [MonoidalLinear k C] {D : SpecialOrbifoldDatum k θ}
  {V : StateValues D Z}

open scoped Classical in
/-- **Lists of combinations of vectors of fillings of dual surfaces**, expanded over the
leaves. -/
theorem IsStateSum.exists_graphs_listValue_sum (hV : IsStateSum D Z V)
    (σ : ∀ a, OrderedTriangulation (A a).surface) {J : I → Type x} [∀ a, Fintype (J a)]
    (G : ∀ a, J a → CobordismGraph (S := DecoratedSurface.empty)
      (S' := D.dualSurface (A a) (σ a)) (N a).toBordismB)
    (c : ∀ a, J a → k) (l : FreeMagma (Option I)) :
    ∃ G' : (∀ i : ListLeaf l, J i.label) → CobordismGraph (S := DecoratedSurface.empty)
        (S' := D.dualSurface (listSurface A l) (hV.listTriangulation A σ l))
        (listFilling N l).toBordismB,
      (∀ f, (G' f).figure = leafFigure N l fun i => (G i.label (f i)).figure) ∧
      hV.listValue A σ (fun a => ∑ j, c a j • fillingVector Z.map Z.unit
          ⟨_, G a j, (N a).weight⟩) l =
        ∑ f : ∀ i : ListLeaf l, J i.label, (∏ i : ListLeaf l, c i.label (f i)) •
          fillingVector Z.map Z.unit ⟨_, G' f, (listFilling N l).weight⟩ :=
  exists_graphs_leafExpansion N
    (m := fun l => (D.dualSurface (listSurface A l) (hV.listTriangulation A σ l)).marks)
    (hf := fun l => (D.dualSurface _ (hV.listTriangulation A σ l)).finite_marks)
    (hi := fun l => (D.dualSurface _ (hV.listTriangulation A σ l)).injOn_pt)
    (fun _ _ => hV.dualSurface_unionTriangulation _ _ _ _) Z (hV.dualSurface_empty _) G c
    (hV.listValue A σ fun a => ∑ j, c a j • fillingVector Z.map Z.unit ⟨_, G a j, (N a).weight⟩)
    rfl (fun _ => rfl) (fun _ _ => rfl) l

end FieldTheoryResults.Orbifold

end
