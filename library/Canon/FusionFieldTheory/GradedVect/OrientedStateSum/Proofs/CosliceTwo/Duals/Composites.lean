import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Product
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.ConstantPins
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerAdjoint
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorAdjunction

/-!
# Left adjoints of composites

A 1-morphism of a pinned space has a left adjoint when the edge of its image is in the component
of the long side of a triangle whose short sides have left adjoints, and left adjoints of edges
are carried along maps of bisimplicial spaces.  So the left adjoints of the edges of two lines
give those of their composites in the space to which both lines map.

## Main results

* `FusionFieldTheory.CosliceTwo.exists_leftAdjoint_of_triangle`
* `FusionFieldTheory.CosliceTwo.exists_leftAdjoint_valueArr_map`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- A 1-morphism between invertible ones keeps a left adjoint. -/
theorem exists_leftAdjoint_conj {B : Type*} [Bicategory B] {a b x y : B} {j : a ⟶ x} {g : x ⟶ y}
    {k : y ⟶ b} {f : a ⟶ b} (hj : IsInvertible j) (hk : IsInvertible k)
    (hg : ∃ l : y ⟶ x, Nonempty (Bicategory.Adjunction l g)) (i : j ≫ g ≫ k ≅ f) :
    ∃ l : b ⟶ a, Nonempty (Bicategory.Adjunction l f) := by
  obtain ⟨j', ⟨u⟩, ⟨v⟩⟩ := hj
  obtain ⟨k', ⟨u'⟩, ⟨v'⟩⟩ := hk
  obtain ⟨l, ⟨adj⟩⟩ := hg
  obtain ⟨J⟩ := Bicategory.nonempty_adjunction_of_iso_id v.symm u.symm
  obtain ⟨K⟩ := Bicategory.nonempty_adjunction_of_iso_id v'.symm u'.symm
  exact ⟨k' ≫ l ≫ j',
    ⟨((K.comp (adj.comp J)).ofIsoRight (Bicategory.associator j g k ≪≫ i))⟩⟩

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}
  {hr : ∀ a, IsSegalSpace (Y.obj a)} {hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}

/-- A left adjoint of an edge as a 1-morphism between any names of its ends. -/
theorem exists_leftAdjoint_valueArr_congr {e : levelPoint Y 1} {x y : levelPoint Y 0}
    (hx : startOf e = x) (hy : endOf e = y)
    (h : ∃ l, Nonempty (Bicategory.Adjunction l
      (valueArr hr hc e (rfl : startOf e = startOf e) (rfl : endOf e = endOf e)))) :
    ∃ l, Nonempty (Bicategory.Adjunction l (valueArr hr hc e hx hy)) := by
  subst hx hy
  exact h

/-- **Left adjoints of the short sides of a triangle give one of a 1-morphism over its long
side.** -/
theorem exists_leftAdjoint_of_triangle (t : levelPoint Y 2)
    (h₀₁ : ∃ l, Nonempty (Bicategory.Adjunction l (valueArr hr hc (edgeOf Y t 0 1)
      (rfl : startOf (edgeOf Y t 0 1) = _) (rfl : endOf (edgeOf Y t 0 1) = _))))
    (h₁₂ : ∃ l, Nonempty (Bicategory.Adjunction l (valueArr hr hc (edgeOf Y t 1 2)
      (rfl : startOf (edgeOf Y t 1 2) = _) (rfl : endOf (edgeOf Y t 1 2) = _))))
    {a b : MarkedBicat (isMarked_pinned hr hc)} (f : a ⟶ b)
    (hf : SSet.π₀.mk (mapPoint (pinnedι Y) f.edge) = SSet.π₀.mk (edgeOf Y t 0 2)) :
    ∃ l : b ⟶ a, Nonempty (Bicategory.Adjunction l f) := by
  obtain ⟨a₁, b₁⟩ := IsPinned.levelMap_edge_vertex t (by decide : (0 : Fin 3) ≤ 1)
  obtain ⟨a₂, b₂⟩ := IsPinned.levelMap_edge_vertex t (by decide : (1 : Fin 3) ≤ 2)
  obtain ⟨a₃, b₃⟩ := IsPinned.levelMap_edge_vertex t (by decide : (0 : Fin 3) ≤ 2)
  have hm : endOf (edgeOf Y t 0 1) = startOf (edgeOf Y t 1 2) := b₁.trans a₂.symm
  have hs : startOf (edgeOf Y t 0 1) = startOf (edgeOf Y t 0 2) := a₁.trans a₃.symm
  have he : endOf (edgeOf Y t 1 2) = endOf (edgeOf Y t 0 2) := b₂.trans b₃.symm
  obtain ⟨j, k, hj, hk, ⟨i⟩⟩ := exists_conj_valueArr hr hc (edgeOf Y t 0 2) rfl rfl f hf
  obtain ⟨c⟩ := nonempty_valueArr_comp_iso hr hc t (hx := hs) (hy := hm) (hy' := rfl)
    (hz := he) (hx' := rfl) (hz' := rfl)
  obtain ⟨l, ⟨p⟩⟩ := exists_leftAdjoint_valueArr_congr hs hm h₀₁
  obtain ⟨l', ⟨q⟩⟩ := exists_leftAdjoint_valueArr_congr rfl he h₁₂
  exact exists_leftAdjoint_conj hj hk ⟨_, ⟨(q.comp p).ofIsoRight c.symm⟩⟩ i.symm

variable {Y₁ : SimplicialObject (SimplicialObject SSet.{u})}
  {hr₁ : ∀ a, IsSegalSpace (Y₁.obj a)} {hc₁ : ∀ b, IsSegalSpace (Y₁ ⋙ (evaluation _ _).obj b)}

/-- **A left adjoint of an edge gives one of its image.** -/
theorem exists_leftAdjoint_valueArr_map (φ : Y₁ ⟶ Y) (e : levelPoint Y₁ 1)
    (h : ∃ l, Nonempty (Bicategory.Adjunction l
      (valueArr hr₁ hc₁ e (rfl : startOf e = startOf e) (rfl : endOf e = endOf e))))
    {e' : levelPoint Y 1} (he : mapPoint φ e = e') {x y : levelPoint Y 0} (hx : startOf e' = x)
    (hy : endOf e' = y) :
    ∃ l, Nonempty (Bicategory.Adjunction l (valueArr hr hc e' hx hy)) := by
  subst he
  obtain ⟨l, ⟨adj⟩⟩ := h
  have hs : mapPoint φ (startOf e) = x := (levelMap_mapPoint φ _ e).symm.trans hx
  have ht : mapPoint φ (endOf e) = y := (levelMap_mapPoint φ _ e).symm.trans hy
  subst hs ht
  let F := pinnedMarkMap φ hr₁ hc₁ hr hc
  have hm : F.pseudofunctor.map (valueArr hr₁ hc₁ e (rfl : startOf e = startOf e)
      (rfl : endOf e = endOf e)) = valueArr hr hc (mapPoint φ e) hx hy :=
    MarkedArr.ext' (mapPoint_pinnedMap_pinAt φ e)
  exact ⟨_, ⟨(F.pseudofunctor.mapAdjunction adj).ofIsoRight (eqToIso hm)⟩⟩

end FusionFieldTheory.CosliceTwo
