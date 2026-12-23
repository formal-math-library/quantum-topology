import Canon.CobordismGeneral.Algebras.Proofs.Reflect.Bicategorical
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Adjunction
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Product

/-!
# Maps of marked spaces reflecting adjunctions

A map of marked bisimplicial spaces that is an equivalence on the edges between any two marks
reflects adjunctions: when the image of an edge is, up to paths, the right adjoint in a simplex
with the two triangle identities, the edge has a left adjoint in the source.

## Main results

* `CobordismGeneral.Algebras.exists_adjunction_right`, `exists_adjunction_left`
* `CobordismGeneral.Algebras.exists_leftAdjoint_of_triangleData`,
  `exists_rightAdjoint_of_triangleData`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

namespace CobordismGeneral.Algebras

variable {W W' : SimplicialObject (SimplicialObject SSet.{u})} {S S' : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'} {h : IsMarked σ}
  {h' : IsMarked σ'}

/-- An edge between marks with the component of another has the marks of that one, and is
isomorphic to it. -/
theorem exists_iso_of_π₀_eq {a b c d : MarkedBicat h} (f : a ⟶ b) (g : c ⟶ d)
    (e : SSet.π₀.mk (MarkedArr.edge f) = SSet.π₀.mk (MarkedArr.edge g)) :
    a = c ∧ b = d ∧ ∀ g' : a ⟶ b, MarkedArr.edge g' = MarkedArr.edge g → Nonempty (f ≅ g') := by
  obtain ⟨a⟩ := a; obtain ⟨b⟩ := b; obtain ⟨c⟩ := c; obtain ⟨d⟩ := d
  refine ⟨congrArg _ (((MarkedArr.start_eq f).symm.trans
      (IsMarked.mark_eq_of_π₀_eq σ (IsMarked.π₀_levelMap_eq _ e))).trans (MarkedArr.start_eq g)),
    congrArg _ (((MarkedArr.end_eq f).symm.trans
      (IsMarked.mark_eq_of_π₀_eq σ (IsMarked.π₀_levelMap_eq _ e))).trans (MarkedArr.end_eq g)),
    fun g' hg => ?_⟩
  obtain ⟨i⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := h.isPinned.segal 1)
    (p := MarkedArr.point f) (q := MarkedArr.point g')
    (e.trans (congrArg SSet.π₀.mk hg).symm)
  exact ⟨isoOfCell i⟩

/-- A simplex with the two triangle identities over an edge between marks is an adjunction with
that edge as right adjoint. -/
theorem exists_adjunction_right {a b : MarkedBicat h} (g : b ⟶ a) {ω : levelPoint W 4}
    (hg : SSet.π₀.mk (edgeOf W ω 2 3) = SSet.π₀.mk (MarkedArr.edge g))
    {α : h.isPinned.Cell (edgeOf W ω 1 2) (edgeOf W ω 3 4)}
    {β : h.isPinned.Cell (edgeOf W ω 0 1) (edgeOf W ω 2 3)} [IsIso α] [IsIso β]
    {η : h.isPinned.Cell (edgeOf W ω 1 1) (edgeOf W ω 1 3)}
    {ε : h.isPinned.Cell (edgeOf W ω 0 2) (edgeOf W ω 2 2)}
    (hd : h.isPinned.IsTriangleData α β η ε) :
    ∃ f : a ⟶ b, MarkedArr.edge f = edgeOf W ω 1 2 ∧ Nonempty (f ⊣ g) := by
  obtain ⟨a', b', f', g', hf', hg', ⟨adj⟩⟩ := exists_adjunction hd
  obtain ⟨rfl, rfl, hi⟩ := exists_iso_of_π₀_eq g' g ((congrArg SSet.π₀.mk hg').trans hg)
  obtain ⟨i⟩ := hi g rfl
  exact ⟨f', hf', ⟨adj.ofIsoRight i⟩⟩

/-- A simplex with the two triangle identities over an edge between marks is an adjunction with
that edge as left adjoint. -/
theorem exists_adjunction_left {a b : MarkedBicat h} (f : a ⟶ b) {ω : levelPoint W 4}
    (hf : SSet.π₀.mk (edgeOf W ω 1 2) = SSet.π₀.mk (MarkedArr.edge f))
    {α : h.isPinned.Cell (edgeOf W ω 1 2) (edgeOf W ω 3 4)}
    {β : h.isPinned.Cell (edgeOf W ω 0 1) (edgeOf W ω 2 3)} [IsIso α] [IsIso β]
    {η : h.isPinned.Cell (edgeOf W ω 1 1) (edgeOf W ω 1 3)}
    {ε : h.isPinned.Cell (edgeOf W ω 0 2) (edgeOf W ω 2 2)}
    (hd : h.isPinned.IsTriangleData α β η ε) :
    ∃ g : b ⟶ a, MarkedArr.edge g = edgeOf W ω 2 3 ∧ Nonempty (f ⊣ g) := by
  obtain ⟨a', b', f', g', hf', hg', ⟨adj⟩⟩ := exists_adjunction hd
  obtain ⟨rfl, rfl, hi⟩ := exists_iso_of_π₀_eq f' f ((congrArg SSet.π₀.mk hf').trans hf)
  obtain ⟨i⟩ := hi f rfl
  exact ⟨g', hg', ⟨adj.ofIsoLeft i⟩⟩

variable (F : MarkMap h h') [∀ a b, (F.homFunctor a b).IsEquivalence]

/-- When the image of an edge is, up to paths, the right adjoint of a simplex with the two
triangle identities, the edge has a left adjoint, sent to the left adjoint of the simplex. -/
theorem exists_leftAdjoint_of_triangleData {a b : MarkedBicat h} (g : b ⟶ a)
    {ω : levelPoint W' 4}
    (hg : SSet.π₀.mk (edgeOf W' ω 2 3) = SSet.π₀.mk (mapPoint F.space (MarkedArr.edge g)))
    {α : h'.isPinned.Cell (edgeOf W' ω 1 2) (edgeOf W' ω 3 4)}
    {β : h'.isPinned.Cell (edgeOf W' ω 0 1) (edgeOf W' ω 2 3)} [IsIso α] [IsIso β]
    {η : h'.isPinned.Cell (edgeOf W' ω 1 1) (edgeOf W' ω 1 3)}
    {ε : h'.isPinned.Cell (edgeOf W' ω 0 2) (edgeOf W' ω 2 2)}
    (hd : h'.isPinned.IsTriangleData α β η ε) :
    ∃ f : a ⟶ b, Nonempty (f ⊣ g) ∧
      Nonempty ((⟨mapPoint F.space (MarkedArr.edge f)⟩ : HoPoint (h'.isPinned.segal 1)) ≅
        ⟨edgeOf W' ω 1 2⟩) := by
  obtain ⟨f', hf', ⟨adj⟩⟩ := exists_adjunction_right (F.arr g) hg hd
  have : ∀ x y : MarkedBicat h, (F.pseudofunctor.mapFunctor x y).Full := fun x y =>
    show (F.homFunctor x y).Full from inferInstance
  have : ∀ x y : MarkedBicat h, (F.pseudofunctor.mapFunctor x y).Faithful := fun x y =>
    show (F.homFunctor x y).Faithful from inferInstance
  have : ∀ x y : MarkedBicat h, (F.pseudofunctor.mapFunctor x y).EssSurj := fun x y =>
    show (F.homFunctor x y).EssSurj from inferInstance
  obtain ⟨f, hf, ⟨i⟩⟩ := exists_leftAdjoint_of_map F.pseudofunctor (g := g) adj
  refine ⟨f, hf, ?_⟩
  rw [← hf']
  exact ⟨⟨i.hom, i.inv, i.hom_inv_id, i.inv_hom_id⟩⟩

/-- When the image of an edge is, up to paths, the left adjoint of a simplex with the two
triangle identities, the edge has a right adjoint, sent to the right adjoint of the simplex. -/
theorem exists_rightAdjoint_of_triangleData {a b : MarkedBicat h} (f : a ⟶ b)
    {ω : levelPoint W' 4}
    (hf : SSet.π₀.mk (edgeOf W' ω 1 2) = SSet.π₀.mk (mapPoint F.space (MarkedArr.edge f)))
    {α : h'.isPinned.Cell (edgeOf W' ω 1 2) (edgeOf W' ω 3 4)}
    {β : h'.isPinned.Cell (edgeOf W' ω 0 1) (edgeOf W' ω 2 3)} [IsIso α] [IsIso β]
    {η : h'.isPinned.Cell (edgeOf W' ω 1 1) (edgeOf W' ω 1 3)}
    {ε : h'.isPinned.Cell (edgeOf W' ω 0 2) (edgeOf W' ω 2 2)}
    (hd : h'.isPinned.IsTriangleData α β η ε) :
    ∃ g : b ⟶ a, Nonempty (f ⊣ g) ∧
      Nonempty ((⟨mapPoint F.space (MarkedArr.edge g)⟩ : HoPoint (h'.isPinned.segal 1)) ≅
        ⟨edgeOf W' ω 2 3⟩) := by
  obtain ⟨g', hg', ⟨adj⟩⟩ := exists_adjunction_left (F.arr f) hf hd
  have : ∀ x y : MarkedBicat h, (F.pseudofunctor.mapFunctor x y).Full := fun x y =>
    show (F.homFunctor x y).Full from inferInstance
  have : ∀ x y : MarkedBicat h, (F.pseudofunctor.mapFunctor x y).Faithful := fun x y =>
    show (F.homFunctor x y).Faithful from inferInstance
  have : ∀ x y : MarkedBicat h, (F.pseudofunctor.mapFunctor x y).EssSurj := fun x y =>
    show (F.homFunctor x y).EssSurj from inferInstance
  obtain ⟨g, hg, ⟨i⟩⟩ := exists_rightAdjoint_of_map F.pseudofunctor (f := f) adj
  refine ⟨g, hg, ?_⟩
  rw [← hg']
  exact ⟨⟨i.hom, i.inv, i.hom_inv_id, i.inv_hom_id⟩⟩

end CobordismGeneral.Algebras
