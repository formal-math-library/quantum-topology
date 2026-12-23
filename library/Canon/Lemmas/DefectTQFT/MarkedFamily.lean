/-
Triangulation families carried along a marking.
-/
import Canon.Lemmas.CategoryTheory.Matching
import Canon.Lemmas.DefectTQFT.TriangulationFamily

/-!
# Triangulation families carried along a marking

When the objects and morphisms of `B` that a triangulation family from `C` uses are marked with
objects and morphisms of `B'`, the marked ones form a triangulation family from `C` to `B'`; so
decorated complexes can be replaced by the decorated manifolds that they triangulate.

## Main definitions

* `DefectTQFT.TriangulationFamily.marked`: the family from `C` to `B'`.
* `DefectTQFT.TriangulationFamily.TensorData.Marks`: marks of the coherence isomorphisms.
* `DefectTQFT.TriangulationFamily.TensorData.marked`: the tensor data of the family to `B'`.

## Main results

* `DefectTQFT.TriangulationFamily.TensorData.marked_braiding`: it respects braidings.
-/

open CategoryTheory MonoidalCategory

universe v u v₁ u₁ v₂ u₂ w w'

noncomputable section

namespace DefectTQFT

namespace TriangulationFamily

variable {C : Type u} [Category.{v} C] {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B]
  [BraidedCategory B] {B' : Type u₂} [Category.{v₂} B'] [MonoidalCategory B'] [BraidedCategory B']
  (S : TriangulationFamily.{v, u, v₁, u₁, w} C B) (M : Marking.{w'} B B')

/-- The objects and morphisms of the family `S` are marked. -/
structure IsMarked : Prop where
  exists_mark : ∀ {X : C} (t : S.State X), ∃ Y, Nonempty (M.Mark (S.obj t) Y)
  exists_rel : ∀ {X Y : C} {f : X ⟶ Y} {t : S.State X} {t' : S.State Y} {φ : S.obj t ⟶ S.obj t'},
    S.Triangulates f t t' φ → ∀ {P Q : B'} (a : M.Mark (S.obj t) P) (b : M.Mark (S.obj t') Q),
      ∃ g, M.Rel a b φ g

variable {S M}

/-- The family of the marked objects and morphisms. -/
def marked (h : S.IsMarked M) : TriangulationFamily C B' where
  State X := Σ (t : S.State X) (Y : B'), M.Mark (S.obj t) Y
  nonempty X :=
    have ⟨t⟩ := S.nonempty X
    have ⟨Y, ⟨a⟩⟩ := h.exists_mark t
    ⟨t, Y, a⟩
  obj s := s.2.1
  Triangulates f s s' g := ∃ φ, S.Triangulates f s.1 s'.1 φ ∧ M.Rel s.2.2 s'.2.2 φ g
  exists_triangulates f s s' :=
    have ⟨φ, hφ⟩ := S.exists_triangulates f s.1 s'.1
    have ⟨g, hg⟩ := h.exists_rel hφ s.2.2 s'.2.2
    ⟨g, φ, hφ, hg⟩
  comp := by
    rintro X Y Z f g s s' s'' m m' ⟨φ, hφ, h⟩ ⟨φ', hφ', h'⟩
    exact ⟨φ ≫ φ', S.comp hφ hφ', M.comp h h'⟩

variable [MonoidalCategory C]

/-- Marks of the empty state and of products of states that match the isomorphisms of tensor data
with identities. -/
structure TensorData.Marks (T : S.TensorData) (M : Marking.{w'} B B') where
  /-- The mark of the empty state. -/
  unit : M.Mark (S.obj T.unit) (𝟙_ B')
  rel_unit : M.Rel M.unit unit T.εIso.hom (𝟙 _)
  rel_unit_inv : M.Rel unit M.unit T.εIso.inv (𝟙 _)
  /-- The mark of a product of states. -/
  tensor : ∀ {X Y : C} {t : S.State X} {t' : S.State Y} {P Q : B'}, M.Mark (S.obj t) P →
    M.Mark (S.obj t') Q → M.Mark (S.obj (T.tensor t t')) (P ⊗ Q)
  rel_tensor : ∀ {X Y : C} {t : S.State X} {t' : S.State Y} {P Q : B'} (a : M.Mark (S.obj t) P)
    (b : M.Mark (S.obj t') Q), M.Rel (M.tensor a b) (tensor a b) (T.μIso t t').hom (𝟙 _)
  rel_tensor_inv : ∀ {X Y : C} {t : S.State X} {t' : S.State Y} {P Q : B'}
    (a : M.Mark (S.obj t) P) (b : M.Mark (S.obj t') Q),
    M.Rel (tensor a b) (M.tensor a b) (T.μIso t t').inv (𝟙 _)

namespace TensorData

variable {T : S.TensorData} (m : T.Marks M) (h : S.IsMarked M)

/-- The tensor data of the family of the marked objects and morphisms. -/
def marked : (TriangulationFamily.marked h).TensorData where
  unit := ⟨T.unit, 𝟙_ B', m.unit⟩
  tensor s s' := ⟨T.tensor s.1 s'.1, s.2.1 ⊗ s'.2.1, m.tensor s.2.2 s'.2.2⟩
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  triangulates_unit := ⟨𝟙 _, T.triangulates_unit, M.id _⟩
  triangulates_tensor := by
    rintro X Y X' Y' f g s r s' r' φ φ' ⟨ψ, hψ, hr⟩ ⟨ψ', hψ', hr'⟩
    exact ⟨_, T.triangulates_tensor hψ hψ',
      M.comp (m.rel_tensor_inv _ _) (M.comp (M.tensorHom hr hr') (m.rel_tensor _ _))⟩
  triangulates_associator s s' s'' := by
    obtain ⟨c, d, e, hc, hd, he, hα⟩ := T.triangulates_associator s.1 s'.1 s''.1
    obtain ⟨c', hc'⟩ := h.exists_rel hc s.2.2 s.2.2
    obtain ⟨d', hd'⟩ := h.exists_rel hd s'.2.2 s'.2.2
    obtain ⟨e', he'⟩ := h.exists_rel he s''.2.2 s''.2.2
    refine ⟨c', d', e', ⟨c, hc, hc'⟩, ⟨d, hd, hd'⟩, ⟨e, he, he'⟩, _, hα, ?_⟩
    rw [← tensorHom_id, ← id_tensorHom, ← tensorHom_id, ← id_tensorHom]
    exact M.comp (m.rel_tensor_inv _ _) (M.comp (M.tensorHom (m.rel_tensor_inv _ _) (M.id _))
      (M.comp (M.associator _ _ _) (M.comp (M.tensorHom hc' (M.tensorHom hd' he'))
        (M.comp (M.tensorHom (M.id _) (m.rel_tensor _ _)) (m.rel_tensor _ _)))))
  triangulates_leftUnitor s := by
    obtain ⟨c, hc, hl⟩ := T.triangulates_leftUnitor s.1
    obtain ⟨c', hc'⟩ := h.exists_rel hc s.2.2 s.2.2
    refine ⟨c', ⟨c, hc, hc'⟩, _, hl, ?_⟩
    rw [← tensorHom_id, ← tensorHom_id]
    exact M.comp (m.rel_tensor_inv _ _) (M.comp (M.tensorHom m.rel_unit_inv (M.id _))
      (M.comp (M.leftUnitor _) hc'))
  triangulates_rightUnitor s := by
    obtain ⟨c, hc, hl⟩ := T.triangulates_rightUnitor s.1
    obtain ⟨c', hc'⟩ := h.exists_rel hc s.2.2 s.2.2
    refine ⟨c', ⟨c, hc, hc'⟩, _, hl, ?_⟩
    rw [← id_tensorHom, ← id_tensorHom]
    exact M.comp (m.rel_tensor_inv _ _) (M.comp (M.tensorHom (M.id _) m.rel_unit_inv)
      (M.comp (M.rightUnitor _) hc'))

/-- When cylinders composed with the braiding triangulate the braiding, so do marked ones. -/
theorem marked_braiding [BraidedCategory C] (hβ : ∀ {X Y : C} (t : S.State X) (u : S.State Y),
      ∃ c d, S.Triangulates (𝟙 X) t t c ∧ S.Triangulates (𝟙 Y) u u d ∧
      S.Triangulates (β_ X Y).hom (T.tensor t u) (T.tensor u t)
        ((T.μIso t u).inv ≫ (β_ (S.obj t) (S.obj u)).hom ≫ (d ⊗ₘ c) ≫ (T.μIso u t).hom))
    {X Y : C} (s : (TriangulationFamily.marked h).State X)
    (s' : (TriangulationFamily.marked h).State Y) :
    ∃ c d, (TriangulationFamily.marked h).Triangulates (𝟙 X) s s c ∧
      (TriangulationFamily.marked h).Triangulates (𝟙 Y) s' s' d ∧
      (TriangulationFamily.marked h).Triangulates (β_ X Y).hom ((marked m h).tensor s s')
        ((marked m h).tensor s' s) (((marked m h).μIso s s').inv ≫ (β_ s.2.1 s'.2.1).hom ≫
          (d ⊗ₘ c) ≫ ((marked m h).μIso s' s).hom) := by
  obtain ⟨c, d, hc, hd, hb⟩ := hβ s.1 s'.1
  obtain ⟨c', hc'⟩ := h.exists_rel hc s.2.2 s.2.2
  obtain ⟨d', hd'⟩ := h.exists_rel hd s'.2.2 s'.2.2
  exact ⟨c', d', ⟨c, hc, hc'⟩, ⟨d, hd, hd'⟩, _, hb, M.comp (m.rel_tensor_inv _ _)
    (M.comp (M.braiding _ _) (M.comp (M.tensorHom hd' hc') (m.rel_tensor _ _)))⟩

end TensorData

end TriangulationFamily

end DefectTQFT

end
