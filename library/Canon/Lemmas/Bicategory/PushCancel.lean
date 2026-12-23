/-
Cancellation for images of triangles in a bicategory.
-/
import Canon.CategoryTheory.Bicategory.Basic
import Canon.Lemmas.Bicategory.PushTriangle
import Canon.Lemmas.Bicategory.WhiskerEquivalence

/-!
# Cancellation for images of triangles in a bicategory

A 1-cell `r : z ⟶ z'` takes triangles over `z` to triangles over `z'`. If it takes a composite of
triangles and one of its parts to given triangles, then it does so with the other part.

* `CategoryTheory.Bicategory.IsPush.of_triangleComm`: triangles with a 2-cell over both objects.
* `CategoryTheory.Bicategory.IsPush.of_comp_left`,
  `CategoryTheory.Bicategory.IsPush.of_comp_right`: the parts of a composite.
* `CategoryTheory.Bicategory.exists_isPush`: triangles over an equivalence, with their images.
* `CategoryTheory.Bicategory.TriangleComm.exists_right`: the second part of a composite with a given
  2-cell over `z`.
-/

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c z z' : B}

namespace IsEquivalence

/-- Whiskering on the left with an equivalence is injective. -/
theorem whiskerLeft_cancel {f : a ⟶ b} (hf : IsEquivalence f) {g h : b ⟶ c} {s t : g ⟶ h}
    (e : f ◁ s = f ◁ t) : s = t := by
  obtain ⟨f', ⟨η⟩, ⟨ε⟩⟩ := hf
  exact (precompEquivalenceOfIso η ε c).functor.map_injective e

/-- Whiskering on the right with an equivalence is injective. -/
theorem whiskerRight_cancel {f : b ⟶ c} (hf : IsEquivalence f) {g h : a ⟶ b} {s t : g ⟶ h}
    (e : s ▷ f = t ▷ f) : s = t := by
  obtain ⟨f', ⟨η⟩, ⟨ε⟩⟩ := hf
  exact (postcompEquivalenceOfIso η ε a).functor.map_injective e

/-- Every 1-cell factors through an equivalence. -/
theorem exists_comp_iso {f : a ⟶ b} (hf : IsEquivalence f) (g : a ⟶ c) :
    ∃ h : b ⟶ c, Nonempty (f ≫ h ≅ g) := by
  obtain ⟨f', ⟨η⟩, -⟩ := hf
  exact ⟨f' ≫ g, ⟨(α_ _ _ _).symm ≪≫ whiskerRightIso η.symm g ≪≫ λ_ g⟩⟩

end IsEquivalence

namespace IsPush

variable {r : z ⟶ z'} {x : a ⟶ z} {y : b ⟶ z} {w : c ⟶ z} {x' : a ⟶ z'} {y' : b ⟶ z'} {w' : c ⟶ z'}
  {u u₂ : a ⟶ b} {v : b ⟶ c} {n : u ≫ y ≅ x} {n' : u ≫ y' ≅ x'} {m : v ≫ w ≅ y} {m' : v ≫ w' ≅ y'}
  {i : x ≫ r ≅ x'} {j : y ≫ r ≅ y'} {k : w ≫ r ≅ w'}

/-- The image of a triangle, from that of a triangle with a 2-cell to it over both objects. -/
theorem of_triangleComm {n₂ : u₂ ≫ y ≅ x} {n₂' : u₂ ≫ y' ≅ x'} (hn : IsPush r n n' i j)
    {t : u ≅ u₂} (h : TriangleComm n n₂ t.hom) (h' : TriangleComm n' n₂' t.hom) :
    IsPush r n₂ n₂' i j := by
  unfold IsPush TriangleComm at *
  rw [← cancel_epi (t.hom ▷ (y ≫ r)), ← whisker_exchange_assoc, h', hn, ← h]
  simp

theorem comp_iff : IsPush r (compTri n m) (compTri n' m') i k ↔
    u ◁ (v ◁ k.hom ≫ m'.hom) ≫ n'.hom =
      u ◁ ((α_ v w r).inv ≫ m.hom ▷ r) ≫ (α_ u y r).inv ≫ n.hom ▷ r ≫ i.hom := by
  unfold IsPush
  simp only [compTri, Iso.trans_hom, whiskerLeftIso_hom]
  rw [comp_whiskerLeft_assoc, ← cancel_epi (α_ u v (w ≫ r)).hom]
  simp

/-- The first part of a composite. -/
theorem of_comp_left (h : IsPush r (compTri n m) (compTri n' m') i k) (hm : IsPush r m m' j k) :
    IsPush r n n' i j := by
  rw [comp_iff, show _ = _ from hm] at h
  rw [IsPush, ← cancel_epi (u ◁ ((α_ v w r).inv ≫ m.hom ▷ r)), ← h]
  simp

/-- The second part of a composite. -/
theorem of_comp_right (h : IsPush r (compTri n m) (compTri n' m') i k) (hn : IsPush r n n' i j)
    (hu : IsEquivalence u) : IsPush r m m' j k := by
  rw [comp_iff, ← show _ = _ from hn, ← whiskerLeft_comp_assoc, cancel_mono] at h
  exact (hu.whiskerLeft_cancel h).trans (Category.assoc _ _ _)

end IsPush

/-- A triangle over an equivalence, with its image. -/
theorem exists_isPush {r : z ⟶ z'} {x : a ⟶ z} {x' : a ⟶ z'} {y : b ⟶ z} {y' : b ⟶ z'}
    (hy : IsEquivalence y) (i : x ≫ r ≅ x') (j : y ≫ r ≅ y') :
    ∃ (u : a ⟶ b) (n : u ≫ y ≅ x) (n' : u ≫ y' ≅ x'), IsPush r n n' i j := by
  obtain ⟨f, -, ⟨ε⟩⟩ := hy
  refine ⟨x ≫ f, α_ x f y ≪≫ whiskerLeftIso x ε ≪≫ ρ_ x, whiskerLeftIso _ j.symm ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (α_ x f y ≪≫ whiskerLeftIso x ε ≪≫ ρ_ x) r ≪≫ i, ?_⟩
  simp [IsPush]

/-- If the first 1-cell of a composite is an equivalence, then the second triangle can be chosen for
a given 2-cell over `z`. -/
theorem TriangleComm.exists_right {x : a ⟶ z} {y : b ⟶ z} {w : c ⟶ z} {p : a ⟶ b} {q : b ⟶ c}
    {u : a ⟶ c} (hp : IsEquivalence p) (n : u ≫ w ≅ x) (m : p ≫ y ≅ x) (t : u ≅ p ≫ q) :
    ∃ k : q ≫ w ≅ y, TriangleComm n (compTri m k) t.hom := by
  obtain ⟨p', ⟨η⟩, ⟨ε⟩⟩ := hp
  obtain ⟨k, hk⟩ := (whiskerLeftIsoEquiv η ε (q ≫ w) y).surjective
    ((α_ p q w).symm ≪≫ whiskerRightIso t.symm w ≪≫ n ≪≫ m.symm)
  replace hk : p ◁ k.hom = (α_ p q w).inv ≫ t.inv ▷ w ≫ n.hom ≫ m.inv := congrArg Iso.hom hk
  exact ⟨k, by simp [TriangleComm, compTri, hk]⟩

end CategoryTheory.Bicategory
