/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Gauge
import Canon.Lemmas.HQFT.StateSum.Existence.Gluing
import Canon.Lemmas.HQFT.StateSum.Relative.Collared
import Canon.Lemmas.HQFT.StateSum.Relative.CollarSupport

/-!
# The state sum of a filling between the collars of its bases

The filling and the two collars are glued along the bases, so the state sum of the collared
filling is the product of the matrices of the collars and of the filling: the endpoint of the
comparison of two fillings.

* `HQFT.StateSum.Filling.endsEdgeWeight`, `HQFT.StateSum.Filling.endsTriangleWeight`: the
  weights of the two collars with colourings frozen at their tops.
* `HQFT.StateSum.Filling.endsSum_eq_mul`: the collars are disjoint.
* `HQFT.StateSum.Filling.collaredSum_eq_mul`: the product.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open StateSum (IsFlatOn positionalSum positionalTerm)
open scoped Manifold

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X} (φ : FundamentalGroup.Concat X x ≃* G)
  (R : Reps k γ)

section Marks

variable {M₀ M₁ : XManifold.{u} X x 2} (m₀ : Mark x M₀) (m₁ : Mark x M₁)

/-- The first mark in the disjoint union. -/
abbrev inBase₀ (u : Fin m₀.T.numVertices) : BaseVertex m₀ m₁ := toLex (Sum.inl u)

/-- The second mark in the disjoint union. -/
abbrev inBase₁ (u : Fin m₁.T.numVertices) : BaseVertex m₀ m₁ := toLex (Sum.inr u)

theorem inBase₀_injective : Function.Injective (inBase₀ m₀ m₁) := fun _ _ h =>
  Sum.inl.inj (toLex.injective h)

theorem inBase₁_injective : Function.Injective (inBase₁ m₀ m₁) := fun _ _ h =>
  Sum.inr.inj (toLex.injective h)

/-- The disjoint union is glued from the two marks along nothing. -/
theorem isGluing_baseUnion :
    IsGluing (⊥ : PreAbstractSimplicialComplex (Fin 0))
      m₀.T.complex.toPreAbstractSimplicialComplex m₁.T.complex.toPreAbstractSimplicialComplex
      (baseUnion m₀ m₁) Fin.elim0 Fin.elim0 (inBase₀ m₀ m₁) (inBase₁ m₀ m₁) where
  left₀ := ⟨fun a => a.elim0, fun a => a.elim0, fun s hs => absurd hs (Set.notMem_empty s)⟩
  right₀ := ⟨fun a => a.elim0, fun a => a.elim0, fun s hs => absurd hs (Set.notMem_empty s)⟩
  left := ⟨inBase₀_injective m₀ m₁, fun a b h _ => Sum.Lex.inl_lt_inl_iff.2 h,
    fun s hs => Or.inl ⟨s, hs, rfl⟩⟩
  right := ⟨inBase₁_injective m₀ m₁, fun a b h _ => Sum.Lex.inr_lt_inr_iff.2 h,
    fun s hs => Or.inr ⟨s, hs, rfl⟩⟩
  comm a := a.elim0
  exists_mem _ hs := hs
  inter t₁ ht₁ t₂ _ h := by
    obtain ⟨a, ha⟩ := (m₀.T.complex.isRelLowerSet_faces ht₁).1
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 (h ▸ Finset.mem_image_of_mem _ ha :
      inBase₀ m₀ m₁ a ∈ t₂.image (inBase₁ m₀ m₁))
    exact absurd (toLex.injective hb) Sum.inr_ne_inl
  card_le s hs := absurd hs (Set.notMem_empty s)

/-- Every simplex of the disjoint union has three vertices or fewer. -/
theorem card_le_three_of_mem_baseUnion {s : Finset (BaseVertex m₀ m₁)}
    (hs : s ∈ (baseUnion m₀ m₁).faces) : s.card ≤ 3 := by
  rcases hs with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  · exact Finset.card_image_le.trans (m₀.T.card_le_of_chartedSpace (n := 2) hr)
  · exact Finset.card_image_le.trans (m₁.T.card_le_of_chartedSpace (n := 2) hr)

/-- Every simplex of the disjoint union lies in a triangle. -/
theorem exists_triangle_superset_baseUnion {s : Finset (BaseVertex m₀ m₁)}
    (hs : s ∈ (baseUnion m₀ m₁).faces) :
    ∃ Z ∈ (baseUnion m₀ m₁).faces, s ⊆ Z ∧ Z.card = 3 := by
  rcases hs with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  · obtain ⟨Z, hZ, hsub, h3⟩ := m₀.exists_triangle_superset hr
    exact ⟨_, Or.inl ⟨Z, hZ, rfl⟩, Finset.image_subset_image hsub,
      (Finset.card_image_of_injective _ (inBase₀_injective m₀ m₁)).trans h3⟩
  · obtain ⟨Z, hZ, hsub, h3⟩ := m₁.exists_triangle_superset hr
    exact ⟨_, Or.inr ⟨Z, hZ, rfl⟩, Finset.image_subset_image hsub,
      (Finset.card_image_of_injective _ (inBase₁_injective m₀ m₁)).trans h3⟩

section Weights

variable {Λ : Type*} (c₀ : m₀.Col φ R) (c₁ : m₁.Col φ R)

open Classical in
theorem collaredEdgeWeight_bottom₀ (e : m₀.T.complex.toPreAbstractSimplicialComplex.OrdEdge)
    (g : G) :
    collaredEdgeWeight m₀ m₁ φ R (Λ := Λ) c₀ c₁ (CollarVertex.bottom (inBase₀ m₀ m₁ e.1.1))
        (CollarVertex.bottom (inBase₀ m₀ m₁ e.1.2)) g =
      fun j => if j = m₀.label φ R c₀.1 e then 1 else 0 := by
  refine Function.Injective.extend_apply (fun a b h => Subtype.ext ?_) _ _ e
  simp only [Prod.mk.injEq, CollarVertex.bottom.injEq, EmbeddingLike.apply_eq_iff_eq,
    Sum.inl.injEq] at h
  exact Prod.ext h.1 h.2

open Classical in
theorem collaredEdgeWeight_bottom₁ (e : m₁.T.complex.toPreAbstractSimplicialComplex.OrdEdge)
    (g : G) :
    collaredEdgeWeight m₀ m₁ φ R (Λ := Λ) c₀ c₁ (CollarVertex.bottom (inBase₁ m₀ m₁ e.1.1))
        (CollarVertex.bottom (inBase₁ m₀ m₁ e.1.2)) g =
      fun j => if j = m₁.label φ R c₁.1 e then R.weight j else 0 := by
  refine (Function.extend_apply' _ _ _ fun ⟨_, h⟩ => by simp at h).trans ?_
  refine Function.Injective.extend_apply (fun a b h => Subtype.ext ?_) _ _ e
  simp only [Prod.mk.injEq, CollarVertex.bottom.injEq, EmbeddingLike.apply_eq_iff_eq,
    Sum.inr.injEq] at h
  exact Prod.ext h.1 h.2

open Classical in
theorem collaredEdgeWeight_of_not_bottom (a : CollarVertex (BaseVertex m₀ m₁) Λ)
    {b : CollarVertex (BaseVertex m₀ m₁) Λ} (hb : ∀ u, b ≠ CollarVertex.bottom u) (g : G) :
    collaredEdgeWeight m₀ m₁ φ R c₀ c₁ a b g = fun j => if j.1 = g then R.weight j else 0 :=
  (Function.extend_apply' _ _ _ fun ⟨_, h⟩ => hb _ (congrArg Prod.snd h).symm).trans
    (Function.extend_apply' _ _ _ fun ⟨_, h⟩ => hb _ (congrArg Prod.snd h).symm)

open Classical in
theorem collaredTriangleWeight_bottom₀
    (t : m₀.T.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    collaredTriangleWeight m₀ m₁ φ R (Λ := Λ) c₀ c₁
        (CollarVertex.bottom (inBase₀ m₀ m₁ t.1.1))
        (CollarVertex.bottom (inBase₀ m₀ m₁ t.1.2.1))
        (CollarVertex.bottom (inBase₀ m₀ m₁ t.1.2.2)) =
      fun i => if i = (c₀.2 t : ℕ) then 1 else 0 := by
  refine Function.Injective.extend_apply (fun a b h => Subtype.ext ?_) _ _ t
  simp only [Prod.mk.injEq, CollarVertex.bottom.injEq, EmbeddingLike.apply_eq_iff_eq,
    Sum.inl.injEq] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)

open Classical in
theorem collaredTriangleWeight_bottom₁
    (t : m₁.T.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    collaredTriangleWeight m₀ m₁ φ R (Λ := Λ) c₀ c₁
        (CollarVertex.bottom (inBase₁ m₀ m₁ t.1.1))
        (CollarVertex.bottom (inBase₁ m₀ m₁ t.1.2.1))
        (CollarVertex.bottom (inBase₁ m₀ m₁ t.1.2.2)) =
      fun i => if i = (c₁.2 t : ℕ) then 1 else 0 := by
  refine (Function.extend_apply' _ _ _ fun ⟨_, h⟩ => by simp at h).trans ?_
  refine Function.Injective.extend_apply (fun a b h => Subtype.ext ?_) _ _ t
  simp only [Prod.mk.injEq, CollarVertex.bottom.injEq, EmbeddingLike.apply_eq_iff_eq,
    Sum.inr.injEq] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)

theorem collaredTriangleWeight_of_not_bottom (a b : CollarVertex (BaseVertex m₀ m₁) Λ)
    {c : CollarVertex (BaseVertex m₀ m₁) Λ} (hc : ∀ u, c ≠ CollarVertex.bottom u) :
    collaredTriangleWeight m₀ m₁ φ R c₀ c₁ a b c = fun _ => 1 :=
  (Function.extend_apply' _ _ _ fun ⟨_, h⟩ => hc _ (congrArg (fun p => p.2.2) h).symm).trans
    (Function.extend_apply' _ _ _ fun ⟨_, h⟩ => hc _ (congrArg (fun p => p.2.2) h).symm)

end Weights

end Marks

namespace Filling

variable {W : XCobordism.{u} X x 2} {m₀ : Mark x W.xBase₀} {m₁ : Mark x W.xBase₁}
  (F : Filling W m₀ m₁)

theorem baseMap_injective : Function.Injective F.baseMap := fun a b h => by
  obtain ⟨a, rfl⟩ := toLex.surjective a
  obtain ⟨b, rfl⟩ := toLex.surjective b
  rcases a with a | a <;> rcases b with b | b <;>
    simp only [baseMap_inl, baseMap_inr] at h
  · rw [F.injective₀ h]
  · exact absurd h (F.ι₀_ne_ι₁ a b)
  · exact absurd h.symm (F.ι₀_ne_ι₁ b a)
  · rw [F.injective₁ h]

/-- The disjoint union of the bases is a part of the filling. -/
theorem isOrdEmbedding_baseMap : IsOrdEmbedding F.baseMap (baseUnion m₀ m₁)
    F.T.complex.toPreAbstractSimplicialComplex where
  injective := F.baseMap_injective
  lt a b hab hf := by
    rcases hf with ⟨s, hs, h : s.image (inBase₀ m₀ m₁) = _⟩ |
      ⟨s, hs, h : s.image (inBase₁ m₀ m₁) = _⟩
    · obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1
        (h.symm ▸ Finset.mem_insert_self _ _ : a ∈ s.image (inBase₀ m₀ m₁))
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1
        (h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _) :
          b ∈ s.image (inBase₀ m₀ m₁))
      exact F.lt₀ _ _ (Sum.Lex.inl_lt_inl_iff.1 hab) (m₀.T.down_closed s hs _
        (Finset.insert_subset ha' (Finset.singleton_subset_iff.2 hb')) (Finset.insert_nonempty _ _))
    · obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1
        (h.symm ▸ Finset.mem_insert_self _ _ : a ∈ s.image (inBase₁ m₀ m₁))
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1
        (h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _) :
          b ∈ s.image (inBase₁ m₀ m₁))
      exact F.lt₁ _ _ (Sum.Lex.inr_lt_inr_iff.1 hab) (m₁.T.down_closed s hs _
        (Finset.insert_subset ha' (Finset.singleton_subset_iff.2 hb')) (Finset.insert_nonempty _ _))
  mem s hs := by
    rcases hs with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ <;> rw [Finset.image_image]
    exacts [F.mem₀ r hr, F.mem₁ r hr]

section Degrees

variable {F} {h : Fin F.T.numVertices → Fin F.T.numVertices → G}
  (hflat : ∀ f ∈ F.T.faces, IsFlatOn h f)

include hflat in
theorem flat_self (v : Fin F.T.numVertices) {s : Finset (Fin F.T.numVertices)}
    (hs : s ∈ F.T.faces) (hv : v ∈ s) : h v v = 1 :=
  mul_eq_left.1 (hflat s hs v hv v hv v hv).symm

omit hflat in
/-- The vertex standing for a vertex of the collar of the incoming base. -/
theorem project_map₀ (a : CollarVertex (Fin m₀.T.numVertices) (Fin m₀.T.numVertices)) :
    CollarVertex.project F.baseMap (CollarVertex.map (inBase₀ m₀ m₁) F.ι₀ a) = F.ι₀ a.foot := by
  rcases a with v | u | σ
  · rfl
  · rfl
  · refine congrArg F.baseMap ((Finset.min'_eq_iff _ _ _).2 ⟨Finset.mem_image_of_mem _
      (Finset.min'_mem _ _), fun b hb => ?_⟩)
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hb
    exact Sum.Lex.inl_mono (Finset.min'_le _ _ hc)

omit hflat in
/-- The vertex standing for a vertex of the collar of the outgoing base. -/
theorem project_map₁ (a : CollarVertex (Fin m₁.T.numVertices) (Fin m₁.T.numVertices)) :
    CollarVertex.project F.baseMap (CollarVertex.map (inBase₁ m₀ m₁) F.ι₁ a) = F.ι₁ a.foot := by
  rcases a with v | u | σ
  · rfl
  · rfl
  · refine congrArg F.baseMap ((Finset.min'_eq_iff _ _ _).2 ⟨Finset.mem_image_of_mem _
      (Finset.min'_mem _ _), fun b hb => ?_⟩)
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hb
    exact Sum.Lex.inr_mono (Finset.min'_le _ _ hc)

include hflat in
/-- Degrees that agree with those of a base on its edges agree with those of its collar. -/
theorem deg_foot_eq_collarDeg {N : XManifold.{u} X x 2} (m : Mark x N)
    {ι : Fin m.T.numVertices → Fin F.T.numVertices}
    (hι : ∀ s ∈ m.T.faces, s.image ι ∈ F.T.faces)
    (hh : ∀ u v, {u, v} ∈ m.T.faces → h (ι u) (ι v) = m.deg φ u v)
    {t : Finset (CollarVertex (Fin m.T.numVertices) (Fin m.T.numVertices))}
    (ht : t ∈ m.collarComplex.faces) {a b} (ha : a ∈ t) (hb : b ∈ t) :
    h (ι a.foot) (ι b.foot) = m.collarDeg φ a b := by
  obtain ⟨σ, hσ, hsub⟩ := exists_foot_mem_of_mem_collar ht
  unfold Mark.collarDeg
  split_ifs with hab
  · rw [hab]
    exact flat_self hflat _ (hι σ hσ) (Finset.mem_image_of_mem _ (hsub b hb))
  · exact hh _ _ (m.T.down_closed σ hσ _
      (Finset.insert_subset (hsub a ha) (Finset.singleton_subset_iff.2 (hsub b hb)))
      (Finset.insert_nonempty _ _))

end Degrees

variable (c₀ a : m₀.Col φ R) (c₁ b : m₁.Col φ R)
  (h : Fin F.T.numVertices → Fin F.T.numVertices → G)

open Classical in
/-- The weights of the labels on the two collars of a filling, with the colourings `a` and `b`
frozen at their tops: at the top of the incoming collar with the dimension, at that of the
outgoing collar with weight one; elsewhere those of the collared filling. -/
def endsEdgeWeight (x y : CollarVertex (BaseVertex m₀ m₁) (BaseVertex m₀ m₁)) : R.Label → k :=
  Function.extend
    (fun e : m₀.T.complex.toPreAbstractSimplicialComplex.OrdEdge =>
      ((CollarVertex.top (inBase₀ m₀ m₁ e.1.1), CollarVertex.top (inBase₀ m₀ m₁ e.1.2)) :
        CollarVertex (BaseVertex m₀ m₁) (BaseVertex m₀ m₁) ×
          CollarVertex (BaseVertex m₀ m₁) (BaseVertex m₀ m₁)))
    (fun e j => if j = m₀.label φ R a.1 e then R.weight j else 0)
    (Function.extend
      (fun e : m₁.T.complex.toPreAbstractSimplicialComplex.OrdEdge =>
        ((CollarVertex.top (inBase₁ m₀ m₁ e.1.1), CollarVertex.top (inBase₁ m₀ m₁ e.1.2)) :
          CollarVertex (BaseVertex m₀ m₁) (BaseVertex m₀ m₁) ×
            CollarVertex (BaseVertex m₀ m₁) (BaseVertex m₀ m₁)))
      (fun e j => if j = m₁.label φ R b.1 e then 1 else 0)
      (fun p => collaredEdgeWeight m₀ m₁ φ R c₀ c₁ (CollarVertex.mapTop F.baseMap p.1)
        (CollarVertex.mapTop F.baseMap p.2)
        (h (CollarVertex.project F.baseMap (CollarVertex.mapTop F.baseMap p.1))
          (CollarVertex.project F.baseMap (CollarVertex.mapTop F.baseMap p.2))))) (x, y)

open Classical in
/-- The weights of the states on the two collars of a filling, with the colourings frozen. -/
def endsTriangleWeight (x y z : CollarVertex (BaseVertex m₀ m₁) (BaseVertex m₀ m₁)) : ℕ → k :=
  Function.extend
    (fun t : m₀.T.complex.toPreAbstractSimplicialComplex.OrdTriangle =>
      ((CollarVertex.top (inBase₀ m₀ m₁ t.1.1), CollarVertex.top (inBase₀ m₀ m₁ t.1.2.1),
          CollarVertex.top (inBase₀ m₀ m₁ t.1.2.2)) :
        CollarVertex (BaseVertex m₀ m₁) (BaseVertex m₀ m₁) ×
          CollarVertex (BaseVertex m₀ m₁) (BaseVertex m₀ m₁) ×
            CollarVertex (BaseVertex m₀ m₁) (BaseVertex m₀ m₁)))
    (fun t i => if i = (a.2 t : ℕ) then 1 else 0)
    (Function.extend
      (fun t : m₁.T.complex.toPreAbstractSimplicialComplex.OrdTriangle =>
        ((CollarVertex.top (inBase₁ m₀ m₁ t.1.1), CollarVertex.top (inBase₁ m₀ m₁ t.1.2.1),
            CollarVertex.top (inBase₁ m₀ m₁ t.1.2.2)) :
          CollarVertex (BaseVertex m₀ m₁) (BaseVertex m₀ m₁) ×
            CollarVertex (BaseVertex m₀ m₁) (BaseVertex m₀ m₁) ×
              CollarVertex (BaseVertex m₀ m₁) (BaseVertex m₀ m₁)))
      (fun t i => if i = (b.2 t : ℕ) then 1 else 0)
      (fun p => collaredTriangleWeight m₀ m₁ φ R c₀ c₁ (CollarVertex.mapTop F.baseMap p.1)
        (CollarVertex.mapTop F.baseMap p.2.1) (CollarVertex.mapTop F.baseMap p.2.2))) (x, y, z)

section Ends

open Classical in
theorem endsEdgeWeight_top₀ (e : m₀.T.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    F.endsEdgeWeight φ R c₀ a c₁ b h (CollarVertex.top (inBase₀ m₀ m₁ e.1.1))
        (CollarVertex.top (inBase₀ m₀ m₁ e.1.2)) =
      fun j => if j = m₀.label φ R a.1 e then R.weight j else 0 := by
  refine Function.Injective.extend_apply (fun a b h => Subtype.ext ?_) _ _ e
  simp only [Prod.mk.injEq, CollarVertex.top.injEq, EmbeddingLike.apply_eq_iff_eq,
    Sum.inl.injEq] at h
  exact Prod.ext h.1 h.2

open Classical in
theorem endsEdgeWeight_top₁ (e : m₁.T.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    F.endsEdgeWeight φ R c₀ a c₁ b h (CollarVertex.top (inBase₁ m₀ m₁ e.1.1))
        (CollarVertex.top (inBase₁ m₀ m₁ e.1.2)) =
      fun j => if j = m₁.label φ R b.1 e then 1 else 0 := by
  refine (Function.extend_apply' _ _ _ fun ⟨_, h⟩ => by simp at h).trans ?_
  refine Function.Injective.extend_apply (fun a b h => Subtype.ext ?_) _ _ e
  simp only [Prod.mk.injEq, CollarVertex.top.injEq, EmbeddingLike.apply_eq_iff_eq,
    Sum.inr.injEq] at h
  exact Prod.ext h.1 h.2

theorem endsEdgeWeight_of_not_top (x : CollarVertex (BaseVertex m₀ m₁) (BaseVertex m₀ m₁))
    {y : CollarVertex (BaseVertex m₀ m₁) (BaseVertex m₀ m₁)}
    (hy : ∀ v, y ≠ CollarVertex.top v) :
    F.endsEdgeWeight φ R c₀ a c₁ b h x y =
      collaredEdgeWeight m₀ m₁ φ R c₀ c₁ (CollarVertex.mapTop F.baseMap x)
        (CollarVertex.mapTop F.baseMap y)
        (h (CollarVertex.project F.baseMap (CollarVertex.mapTop F.baseMap x))
          (CollarVertex.project F.baseMap (CollarVertex.mapTop F.baseMap y))) :=
  (Function.extend_apply' _ _ _ fun ⟨_, h⟩ => hy _ (congrArg Prod.snd h).symm).trans
    (Function.extend_apply' _ _ _ fun ⟨_, h⟩ => hy _ (congrArg Prod.snd h).symm)

open Classical in
theorem endsTriangleWeight_top₀ (t : m₀.T.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    F.endsTriangleWeight φ R c₀ a c₁ b (CollarVertex.top (inBase₀ m₀ m₁ t.1.1))
        (CollarVertex.top (inBase₀ m₀ m₁ t.1.2.1)) (CollarVertex.top (inBase₀ m₀ m₁ t.1.2.2)) =
      fun i => if i = (a.2 t : ℕ) then 1 else 0 := by
  refine Function.Injective.extend_apply (fun a b h => Subtype.ext ?_) _ _ t
  simp only [Prod.mk.injEq, CollarVertex.top.injEq, EmbeddingLike.apply_eq_iff_eq,
    Sum.inl.injEq] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)

open Classical in
theorem endsTriangleWeight_top₁ (t : m₁.T.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    F.endsTriangleWeight φ R c₀ a c₁ b (CollarVertex.top (inBase₁ m₀ m₁ t.1.1))
        (CollarVertex.top (inBase₁ m₀ m₁ t.1.2.1)) (CollarVertex.top (inBase₁ m₀ m₁ t.1.2.2)) =
      fun i => if i = (b.2 t : ℕ) then 1 else 0 := by
  refine (Function.extend_apply' _ _ _ fun ⟨_, h⟩ => by simp at h).trans ?_
  refine Function.Injective.extend_apply (fun a b h => Subtype.ext ?_) _ _ t
  simp only [Prod.mk.injEq, CollarVertex.top.injEq, EmbeddingLike.apply_eq_iff_eq,
    Sum.inr.injEq] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)

theorem endsTriangleWeight_of_not_top
    (x y : CollarVertex (BaseVertex m₀ m₁) (BaseVertex m₀ m₁))
    {z : CollarVertex (BaseVertex m₀ m₁) (BaseVertex m₀ m₁)}
    (hz : ∀ v, z ≠ CollarVertex.top v) :
    F.endsTriangleWeight φ R c₀ a c₁ b x y z =
      collaredTriangleWeight m₀ m₁ φ R c₀ c₁ (CollarVertex.mapTop F.baseMap x)
        (CollarVertex.mapTop F.baseMap y) (CollarVertex.mapTop F.baseMap z) :=
  (Function.extend_apply' _ _ _ fun ⟨_, h⟩ => hz _ (congrArg (fun p => p.2.2) h).symm).trans
    (Function.extend_apply' _ _ _ fun ⟨_, h⟩ => hz _ (congrArg (fun p => p.2.2) h).symm)

end Ends

variable {Pos : Set (Fin 3 → BaseVertex m₀ m₁)}
  (hflat : ∀ f ∈ F.T.faces, IsFlatOn h f)
  (hh₀ : ∀ u v, {u, v} ∈ m₀.T.faces → h (F.ι₀ u) (F.ι₀ v) = m₀.deg φ u v)
  (hh₁ : ∀ u v, {u, v} ∈ m₁.T.faces → h (F.ι₁ u) (F.ι₁ v) = m₁.deg φ u v)
  (hpos₀ : ∀ r, (fun i => inBase₀ m₀ m₁ (r i)) ∈ Pos ↔ r ∈ m₀.negativeTriangles)
  (hpos₁ : ∀ r, (fun i => inBase₁ m₀ m₁ (r i)) ∈ Pos ↔
    r ∘ Equiv.swap 0 1 ∈ m₁.negativeTriangles)

include hflat hh₀ hh₁ hpos₀ hpos₁ in
/-- The two collars are disjoint: their state sum is the product of the entries of the two
collars. -/
theorem endsSum_eq_mul :
    positionalSum R.gp R.gn ∅ (F.endsEdgeWeight φ R c₀ a c₁ b h)
        (F.endsTriangleWeight φ R c₀ a c₁ b)
        (collar (baseUnion m₀ m₁) (baseUnion m₀ m₁).faces singleton id)
        {w | CollarVertex.mapTop F.baseMap ∘ w ∈ collarOrderings F.baseMap Pos} =
      positionalSum R.gp R.gn ∅ (m₀.collarEdgeWeight φ R c₀ a)
          (m₀.collarTriangleWeight φ R c₀ a) m₀.collarComplex
          (collarOrderings id m₀.negativeTriangles) *
        positionalSum R.gp R.gn ∅ (m₁.collarEdgeWeight φ R b c₁)
          (m₁.collarTriangleWeight φ R b c₁) m₁.collarComplex
          (collarOrderings id m₁.negativeTriangles) := by
  classical
  have hb := isGluing_baseUnion m₀ m₁
  have e₀ : IsOrdEmbedding (CollarVertex.map (inBase₀ m₀ m₁) (inBase₀ m₀ m₁)) m₀.collarComplex
      (collar (baseUnion m₀ m₁) (baseUnion m₀ m₁).faces singleton id) :=
    hb.left.collarMap hb.left.injective hb.left.mem (fun _ => rfl) hb.left.lt
  have e₁ : IsOrdEmbedding
      (CollarVertex.map (inBase₁ m₀ m₁) (inBase₁ m₀ m₁) ∘ CollarVertex.swap) m₁.collarComplex
      (collar (baseUnion m₀ m₁) (baseUnion m₀ m₁).faces singleton id) :=
    isOrdEmbedding_swap.trans
      (hb.right.collarMap hb.right.injective hb.right.mem (fun _ => rfl) hb.right.lt)
  have hglue : IsGluing (⊥ : PreAbstractSimplicialComplex (Fin 0)) m₀.collarComplex
      m₁.collarComplex (collar (baseUnion m₀ m₁) (baseUnion m₀ m₁).faces singleton id)
      Fin.elim0 Fin.elim0 (CollarVertex.map (inBase₀ m₀ m₁) (inBase₀ m₀ m₁))
      (CollarVertex.map (inBase₁ m₀ m₁) (inBase₁ m₀ m₁) ∘ CollarVertex.swap) :=
    { left₀ := ⟨fun a => a.elim0, fun a => a.elim0, fun s hs => absurd hs (Set.notMem_empty s)⟩
      right₀ := ⟨fun a => a.elim0, fun a => a.elim0, fun s hs => absurd hs (Set.notMem_empty s)⟩
      left := e₀
      right := e₁
      comm := fun a => a.elim0
      card_le := fun s hs => absurd hs (Set.notMem_empty s)
      exists_mem := fun t ht => by
        obtain ⟨σ, hσ, hbot, htop, hc⟩ := exists_subset_of_mem_collar ht
        rcases hσ with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
        · refine Or.inl (exists_image_eq_of_mem_collar (ι := id) (ι' := id) hb.left.injective
            hb.left.injective (fun _ => rfl) hr (fun s hs hne => ?_) ht hbot htop hc)
          exact mem_faces_of_subset hr (by simpa using hs) hne
        · obtain ⟨s, hs, rfl⟩ := exists_image_eq_of_mem_collar (ι := id) (ι' := id)
            (L := m₁.T.complex.toPreAbstractSimplicialComplex)
            (A := m₁.T.complex.toPreAbstractSimplicialComplex.faces) (g := inBase₁ m₀ m₁)
            (f := inBase₁ m₀ m₁)
            hb.right.injective hb.right.injective (fun _ => rfl) hr
            (fun s hs hne => mem_faces_of_subset hr (by simpa using hs) hne) ht hbot htop hc
          exact Or.inr ⟨s.image CollarVertex.swap, isOrdEmbedding_swap.mem s hs, by
            rw [Finset.image_image]
            exact Finset.image_congr fun y _ => by simp⟩
      inter := fun t₁ ht₁ t₂ _ he => by
        obtain ⟨y, hy⟩ := (m₀.collarComplex.isRelLowerSet_faces ht₁).1
        obtain ⟨z, -, hz⟩ := Finset.mem_image.1 (he ▸ Finset.mem_image_of_mem _ hy :
          CollarVertex.map (inBase₀ m₀ m₁) (inBase₀ m₀ m₁) y ∈
            t₂.image (CollarVertex.map (inBase₁ m₀ m₁) (inBase₁ m₀ m₁) ∘ CollarVertex.swap))
        exfalso
        rcases y with v | u | σ <;> rcases z with v' | u' | σ' <;>
          simp [CollarVertex.map, CollarVertex.swap] at hz
        obtain ⟨u, hu⟩ := σ.2
        have := Finset.mem_image_of_mem (inBase₀ m₀ m₁) hu
        rw [show (σ.1.image (inBase₀ m₀ m₁)) = σ'.1.image (inBase₁ m₀ m₁) from hz.symm] at this
        obtain ⟨u', -, hu'⟩ := Finset.mem_image.1 this
        exact Sum.inr_ne_inl (toLex.injective hu') }
  have hm₀ : ∀ y, CollarVertex.mapTop F.baseMap (CollarVertex.map (inBase₀ m₀ m₁)
      (inBase₀ m₀ m₁) y) = CollarVertex.map (inBase₀ m₀ m₁) F.ι₀ y :=
    fun y => congrFun (CollarVertex.mapTop_comp_map F.baseMap) y
  have hm₁ : ∀ y, CollarVertex.mapTop F.baseMap (CollarVertex.map (inBase₁ m₀ m₁)
      (inBase₁ m₀ m₁) y) = CollarVertex.map (inBase₁ m₀ m₁) F.ι₁ y :=
    fun y => congrFun (CollarVertex.mapTop_comp_map F.baseMap) y
  refine _root_.StateSum.positionalSum_eq_mul hglue rfl (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    ?_ ?_ ?_ ?_ ?_ ?_ (m₀.finite_support_collarTerm φ R c₀ a _)
    (m₁.finite_support_collarTerm φ R b c₁ _)
  · intro σ
    have e : CollarVertex.mapTop F.baseMap ∘ CollarVertex.map (inBase₀ m₀ m₁) (inBase₀ m₀ m₁) ∘
        σ.toFun =
        CollarVertex.map (inBase₀ m₀ m₁) F.ι₀ ∘ σ.toFun := funext fun i => hm₀ _
    rw [Set.mem_ofPred_eq, e]
    refine (map_comp_mem_collarOrderings_iff (ι := id) (ι' := F.baseMap) hb.left.injective
      F.injective₀ (fun _ => rfl) Pos σ.toFun).trans ?_
    refine Eq.to_iff (congrArg (fun P => σ.toFun ∈ collarOrderings id P) ?_)
    exact Set.ext fun r => hpos₀ r
  · intro σ
    have e : CollarVertex.mapTop F.baseMap ∘
        (CollarVertex.map (inBase₁ m₀ m₁) (inBase₁ m₀ m₁) ∘ CollarVertex.swap) ∘ σ.toFun =
        CollarVertex.map (inBase₁ m₀ m₁) F.ι₁ ∘ CollarVertex.swap ∘ σ.toFun := funext fun i => hm₁ _
    rw [Set.mem_ofPred_eq, e]
    refine (map_comp_mem_collarOrderings_iff (ι := id) (ι' := F.baseMap) hb.right.injective
      F.injective₁ (fun _ => rfl) Pos (CollarVertex.swap ∘ σ.toFun)).trans
      ((swap_comp_mem_collarOrderings_iff _ σ.toFun).trans ?_)
    refine Eq.to_iff (congrArg (fun P => σ.toFun ∈ collarOrderings id P) ?_)
    refine Set.ext fun r => (hpos₁ _).trans ?_
    rw [Function.comp_assoc, ← Equiv.coe_trans, Equiv.swap_swap]
    rfl
  · intro e
    rcases ordEdge_collar_cases e with ⟨u, v, huv, hf, he⟩ | ⟨u, v, huv, hf, he⟩ | ⟨σ, hσ⟩
    · rw [he]
      refine (Mark.collarEdgeWeight_bottom φ R m₀ c₀ a ⟨(u, v), huv, hf⟩).trans ?_
      refine ((F.endsEdgeWeight_of_not_top φ R c₀ a c₁ b h _ fun v => ?_).trans ?_).symm
      · simp [CollarVertex.map]
      · exact (collaredEdgeWeight_bottom₀ φ R m₀ m₁ c₀ c₁ ⟨(u, v), huv, hf⟩ _)
    · rw [he]
      exact (Mark.collarEdgeWeight_top φ R m₀ c₀ a ⟨(u, v), huv, hf⟩).trans
        (F.endsEdgeWeight_top₀ φ R c₀ a c₁ b h ⟨(u, v), huv, hf⟩).symm
    · rw [hσ, Mark.collarEdgeWeight_centre,
        F.endsEdgeWeight_of_not_top φ R c₀ a c₁ b h _ (fun v => by simp [CollarVertex.map]),
        collaredEdgeWeight_of_not_bottom φ R m₀ m₁ c₀ c₁ _
          (fun u => by simp [CollarVertex.map, CollarVertex.mapTop]), hm₀, hm₀, project_map₀,
        project_map₀, deg_foot_eq_collarDeg φ hflat m₀ F.mem₀ hh₀ e.2.2 (by simp) (by simp [hσ])]
  · intro e
    rcases ordEdge_collar_cases e with ⟨u, v, huv, hf, he⟩ | ⟨u, v, huv, hf, he⟩ | ⟨σ, hσ⟩
    · rw [he]
      exact (Mark.collarEdgeWeight_bottom φ R m₁ b c₁ ⟨(u, v), huv, hf⟩).trans
        (F.endsEdgeWeight_top₁ φ R c₀ a c₁ b h ⟨(u, v), huv, hf⟩).symm
    · rw [he]
      refine (Mark.collarEdgeWeight_top φ R m₁ b c₁ ⟨(u, v), huv, hf⟩).trans ?_
      refine ((F.endsEdgeWeight_of_not_top φ R c₀ a c₁ b h _ fun v => ?_).trans ?_).symm
      · simp [CollarVertex.map, CollarVertex.swap]
      · exact (collaredEdgeWeight_bottom₁ φ R m₀ m₁ c₀ c₁ ⟨(u, v), huv, hf⟩ _)
    · simp only [Function.comp_apply]
      rw [hσ, Mark.collarEdgeWeight_centre,
        F.endsEdgeWeight_of_not_top φ R c₀ a c₁ b h _
          (fun v => by simp [CollarVertex.map, CollarVertex.swap]),
        collaredEdgeWeight_of_not_bottom φ R m₀ m₁ c₀ c₁ _
          (fun u => by simp [CollarVertex.map, CollarVertex.mapTop, CollarVertex.swap]),
        hm₁, hm₁, project_map₁, project_map₁, CollarVertex.foot_swap, CollarVertex.foot_swap,
        deg_foot_eq_collarDeg φ hflat m₁ F.mem₁ hh₁ e.2.2 (by simp) (by simp [hσ])]
  · intro t
    rcases ordTriangle_collar_cases t with
      ⟨x, y, z, hxy, hyz, hf, ht⟩ | ⟨x, y, z, hxy, hyz, hf, ht⟩ | ⟨σ, hσ⟩
    · rw [ht]
      refine (Mark.collarTriangleWeight_bottom φ R m₀ c₀ a ⟨(x, y, z), hxy, hyz, hf⟩).trans ?_
      refine ((F.endsTriangleWeight_of_not_top φ R c₀ a c₁ b _ _ fun v => ?_).trans ?_).symm
      · simp [CollarVertex.map]
      · exact (collaredTriangleWeight_bottom₀ φ R m₀ m₁ c₀ c₁ ⟨(x, y, z), hxy, hyz, hf⟩)
    · rw [ht]
      exact (Mark.collarTriangleWeight_top φ R m₀ c₀ a ⟨(x, y, z), hxy, hyz, hf⟩).trans
        (F.endsTriangleWeight_top₀ φ R c₀ a c₁ b ⟨(x, y, z), hxy, hyz, hf⟩).symm
    · rw [hσ, Mark.collarTriangleWeight_centre,
        F.endsTriangleWeight_of_not_top φ R c₀ a c₁ b _ _ (fun v => by simp [CollarVertex.map]),
        collaredTriangleWeight_of_not_bottom φ R m₀ m₁ c₀ c₁ _ _
          (fun u => by simp [CollarVertex.map, CollarVertex.mapTop])]
  · intro t
    rcases ordTriangle_collar_cases t with
      ⟨x, y, z, hxy, hyz, hf, ht⟩ | ⟨x, y, z, hxy, hyz, hf, ht⟩ | ⟨σ, hσ⟩
    · rw [ht]
      exact (Mark.collarTriangleWeight_bottom φ R m₁ b c₁ ⟨(x, y, z), hxy, hyz, hf⟩).trans
        (F.endsTriangleWeight_top₁ φ R c₀ a c₁ b ⟨(x, y, z), hxy, hyz, hf⟩).symm
    · rw [ht]
      refine (Mark.collarTriangleWeight_top φ R m₁ b c₁ ⟨(x, y, z), hxy, hyz, hf⟩).trans ?_
      refine ((F.endsTriangleWeight_of_not_top φ R c₀ a c₁ b _ _ fun v => ?_).trans ?_).symm
      · simp [CollarVertex.map, CollarVertex.swap]
      · exact (collaredTriangleWeight_bottom₁ φ R m₀ m₁ c₀ c₁ ⟨(x, y, z), hxy, hyz, hf⟩)
    · simp only [Function.comp_apply]
      rw [hσ, Mark.collarTriangleWeight_centre,
        F.endsTriangleWeight_of_not_top φ R c₀ a c₁ b _ _
          (fun v => by simp [CollarVertex.map, CollarVertex.swap]),
        collaredTriangleWeight_of_not_bottom φ R m₀ m₁ c₀ c₁ _ _
          (fun u => by simp [CollarVertex.map, CollarVertex.mapTop, CollarVertex.swap])]


section Bases

omit hflat hh₀ hh₁ hpos₀ hpos₁

/-- A colouring of a mark from labels of its degrees and states below their ranks. -/
theorem exists_col_eq {N : XManifold.{u} X x 2} (m : Mark x N)
    (ℓ : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge → R.Label)
    (hℓ : ∀ e, (ℓ e).1 = m.deg φ e.1.1 e.1.2)
    (s : m.T.complex.toPreAbstractSimplicialComplex.OrdTriangle → ℕ)
    (hs : ∀ t, s t < R.rank (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2)) :
    ∃ c : m.Col φ R, m.label φ R c.1 = ℓ ∧ ∀ t, (c.2 t : ℕ) = s t := by
  have hl : ∀ e, ∃ q : Fin (R.n (m.deg φ e.1.1 e.1.2)), (⟨_, q⟩ : R.Label) = ℓ e := fun e => by
    have hg := hℓ e
    generalize ℓ e = j at hg
    obtain ⟨g, q⟩ := j
    subst hg
    exact ⟨q, rfl⟩
  choose q hq using hl
  have hlab : m.label φ R q = ℓ := funext hq
  exact ⟨⟨q, fun t => ⟨s t, hlab ▸ hs t⟩⟩, hlab, fun t => rfl⟩

open Classical in
theorem edgeWeightAt_ι₀ (e : m₀.T.complex.toPreAbstractSimplicialComplex.OrdEdge) (g : G) :
    F.edgeWeightAt φ R a b (F.ι₀ e.1.1) (F.ι₀ e.1.2) g =
      fun j => if j = m₀.label φ R a.1 e then 1 else 0 :=
  (Subtype.val_injective.comp (OrdEdge.push_injective F.isOrdEmbedding₀)).extend_apply _ _ e

open Classical in
theorem edgeWeightAt_ι₁ (e : m₁.T.complex.toPreAbstractSimplicialComplex.OrdEdge) (g : G) :
    F.edgeWeightAt φ R a b (F.ι₁ e.1.1) (F.ι₁ e.1.2) g =
      fun j => if j = m₁.label φ R b.1 e then R.weight j else 0 :=
  (Function.extend_apply' _ _ _ fun ⟨_, he⟩ => F.ι₀_ne_ι₁ _ _ (congrArg Prod.fst he)).trans
    ((Subtype.val_injective.comp (OrdEdge.push_injective F.isOrdEmbedding₁)).extend_apply _ _ e)

open Classical in
theorem edgeWeightAt_of_notMem (e : F.T.complex.toPreAbstractSimplicialComplex.OrdEdge)
    (he : e ∉ Set.range (OrdEdge.push F.isOrdEmbedding_baseMap)) (g : G) :
    F.edgeWeightAt φ R a b e.1.1 e.1.2 g = fun j => if j.1 = g then R.weight j else 0 :=
  (Function.extend_apply' _ _ _ fun ⟨e', he'⟩ => he
      ⟨OrdEdge.push (isGluing_baseUnion m₀ m₁).left e', Subtype.ext he'⟩).trans
    (Function.extend_apply' _ _ _ fun ⟨e', he'⟩ => he
      ⟨OrdEdge.push (isGluing_baseUnion m₀ m₁).right e', Subtype.ext he'⟩)

/-- Every ordered triangle of a filling is a face of a tetrahedron. -/
theorem exists_ordTetrahedron (t : F.T.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    ∃ σ : F.T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
      t = σ.face0 ∨ t = σ.face1 ∨ t = σ.face2 ∨ t = σ.face3 :=
  F.isOfClass.exists_ordTetrahedron (by simp) t

include hh₀ hh₁ in
/-- The terms of the sum of a filling at given degrees have finite support. -/
theorem finite_support_degTerm (P : Set (Fin 4 → Fin F.T.numVertices)) :
    (Function.support (positionalTerm R.gp R.gn ∅
      (fun u v => F.edgeWeightAt φ R a b u v (h u v)) (F.triangleWeight φ R a b)
      F.T.complex.toPreAbstractSimplicialComplex P)).Finite := by
  classical
  refine R.finite_support_positionalTerm (Set.toFinite _) h (fun e j hj => ?_)
    fun t => Or.inr (F.exists_ordTetrahedron t)
  by_cases he : e ∈ Set.range (OrdEdge.push F.isOrdEmbedding_baseMap)
  · obtain ⟨e', rfl⟩ := he
    rcases (isGluing_baseUnion m₀ m₁).exists_mem _ e'.2.2 with ⟨s, hs, hs'⟩ | ⟨s, hs, hs'⟩
    · obtain ⟨e'', rfl⟩ := (isGluing_baseUnion m₀ m₁).left.exists_push_edge e' hs hs'
      have hj' : F.edgeWeightAt φ R a b (F.ι₀ e''.1.1) (F.ι₀ e''.1.2)
          (h (F.ι₀ e''.1.1) (F.ι₀ e''.1.2)) j ≠ 0 := hj
      rw [F.edgeWeightAt_ι₀ φ R a b] at hj'
      rw [(ite_ne_right_iff.1 hj').1]
      exact (hh₀ _ _ e''.2.2).symm
    · obtain ⟨e'', rfl⟩ := (isGluing_baseUnion m₀ m₁).right.exists_push_edge e' hs hs'
      have hj' : F.edgeWeightAt φ R a b (F.ι₁ e''.1.1) (F.ι₁ e''.1.2)
          (h (F.ι₁ e''.1.1) (F.ι₁ e''.1.2)) j ≠ 0 := hj
      rw [F.edgeWeightAt_ι₁ φ R a b] at hj'
      rw [(ite_ne_right_iff.1 hj').1]
      exact (hh₁ _ _ e''.2.2).symm
  · rw [F.edgeWeightAt_of_notMem φ R a b e he] at hj
    exact (ite_ne_right_iff.1 hj).1

include hh₀ hh₁ in
/-- The terms of the state sum of the two collars have finite support. -/
theorem finite_support_endsTerm
    (P : Set (Fin 4 → CollarVertex (BaseVertex m₀ m₁) (BaseVertex m₀ m₁))) :
    (Function.support (positionalTerm R.gp R.gn ∅ (F.endsEdgeWeight φ R c₀ a c₁ b h)
      (F.endsTriangleWeight φ R c₀ a c₁ b)
      (collar (baseUnion m₀ m₁) (baseUnion m₀ m₁).faces singleton id) P)).Finite := by
  classical
  have hb := isGluing_baseUnion m₀ m₁
  refine R.finite_support_positionalTerm (Set.toFinite _)
    (fun x y => h (CollarVertex.project F.baseMap (CollarVertex.mapTop F.baseMap x))
      (CollarVertex.project F.baseMap (CollarVertex.mapTop F.baseMap y)))
    (fun e j hj => ?_) fun t => ?_
  · rcases ordEdge_collar_cases e with ⟨u, v, huv, hf, he⟩ | ⟨u, v, huv, hf, he⟩ | ⟨σ, hσ⟩
    · rw [he] at hj ⊢
      rw [F.endsEdgeWeight_of_not_top φ R c₀ a c₁ b h _ (fun w => by simp)] at hj
      rcases hb.exists_mem _ hf with ⟨s, hs, hs'⟩ | ⟨s, hs, hs'⟩
      · obtain ⟨e', he'⟩ := hb.left.exists_push_edge ⟨(u, v), huv, hf⟩ hs hs'
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (congrArg Subtype.val he')
        have hj' : collaredEdgeWeight m₀ m₁ φ R (Λ := Fin F.T.numVertices) c₀ c₁
            (CollarVertex.bottom (inBase₀ m₀ m₁ e'.1.1))
            (CollarVertex.bottom (inBase₀ m₀ m₁ e'.1.2))
            (h (F.ι₀ e'.1.1) (F.ι₀ e'.1.2)) j ≠ 0 := hj
        rw [collaredEdgeWeight_bottom₀ φ R m₀ m₁ c₀ c₁] at hj'
        rw [(ite_ne_right_iff.1 hj').1]
        exact (hh₀ _ _ e'.2.2).symm
      · obtain ⟨e', he'⟩ := hb.right.exists_push_edge ⟨(u, v), huv, hf⟩ hs hs'
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (congrArg Subtype.val he')
        have hj' : collaredEdgeWeight m₀ m₁ φ R (Λ := Fin F.T.numVertices) c₀ c₁
            (CollarVertex.bottom (inBase₁ m₀ m₁ e'.1.1))
            (CollarVertex.bottom (inBase₁ m₀ m₁ e'.1.2))
            (h (F.ι₁ e'.1.1) (F.ι₁ e'.1.2)) j ≠ 0 := hj
        rw [collaredEdgeWeight_bottom₁ φ R m₀ m₁ c₀ c₁] at hj'
        rw [(ite_ne_right_iff.1 hj').1]
        exact (hh₁ _ _ e'.2.2).symm
    · rw [he] at hj ⊢
      rcases hb.exists_mem _ hf with ⟨s, hs, hs'⟩ | ⟨s, hs, hs'⟩
      · obtain ⟨e', he'⟩ := hb.left.exists_push_edge ⟨(u, v), huv, hf⟩ hs hs'
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (congrArg Subtype.val he')
        have hj' : F.endsEdgeWeight φ R c₀ a c₁ b h (CollarVertex.top (inBase₀ m₀ m₁ e'.1.1))
            (CollarVertex.top (inBase₀ m₀ m₁ e'.1.2)) j ≠ 0 := hj
        rw [F.endsEdgeWeight_top₀] at hj'
        rw [(ite_ne_right_iff.1 hj').1]
        exact (hh₀ _ _ e'.2.2).symm
      · obtain ⟨e', he'⟩ := hb.right.exists_push_edge ⟨(u, v), huv, hf⟩ hs hs'
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (congrArg Subtype.val he')
        have hj' : F.endsEdgeWeight φ R c₀ a c₁ b h (CollarVertex.top (inBase₁ m₀ m₁ e'.1.1))
            (CollarVertex.top (inBase₁ m₀ m₁ e'.1.2)) j ≠ 0 := hj
        rw [F.endsEdgeWeight_top₁] at hj'
        rw [(ite_ne_right_iff.1 hj').1]
        exact (hh₁ _ _ e'.2.2).symm
    · rw [hσ, F.endsEdgeWeight_of_not_top φ R c₀ a c₁ b h _ (fun w => by simp),
        collaredEdgeWeight_of_not_bottom φ R m₀ m₁ c₀ c₁ _
          (fun w => by simp [CollarVertex.mapTop])] at hj
      rw [hσ]
      exact (ite_ne_right_iff.1 hj).1
  · rcases ordTriangle_collar_cases t with
      ⟨x, y, z, hxy, hyz, hf, ht⟩ | ⟨x, y, z, hxy, hyz, hf, ht⟩ | ⟨σ, hσ⟩
    · rcases hb.exists_mem _ hf with ⟨s, hs, hs'⟩ | ⟨s, hs, hs'⟩
      · obtain ⟨t', ht'⟩ := hb.left.exists_push_triangle ⟨(x, y, z), hxy, hyz, hf⟩ hs hs'
        obtain ⟨rfl, h'⟩ := Prod.ext_iff.1 (congrArg Subtype.val ht')
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h'
        refine Or.inl ⟨(c₀.2 t' : ℕ) + 1, fun i hi => ?_⟩
        rw [ht] at hi
        rw [F.endsTriangleWeight_of_not_top φ R c₀ a c₁ b _ _ (fun w => by simp)] at hi
        have hi' : collaredTriangleWeight m₀ m₁ φ R (Λ := Fin F.T.numVertices) c₀ c₁
            (CollarVertex.bottom (inBase₀ m₀ m₁ t'.1.1))
            (CollarVertex.bottom (inBase₀ m₀ m₁ t'.1.2.1))
            (CollarVertex.bottom (inBase₀ m₀ m₁ t'.1.2.2)) i ≠ 0 := hi
        rw [collaredTriangleWeight_bottom₀ φ R m₀ m₁ c₀ c₁] at hi'
        rw [(ite_ne_right_iff.1 hi').1]
        exact Nat.lt_succ_self _
      · obtain ⟨t', ht'⟩ := hb.right.exists_push_triangle ⟨(x, y, z), hxy, hyz, hf⟩ hs hs'
        obtain ⟨rfl, h'⟩ := Prod.ext_iff.1 (congrArg Subtype.val ht')
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h'
        refine Or.inl ⟨(c₁.2 t' : ℕ) + 1, fun i hi => ?_⟩
        rw [ht] at hi
        rw [F.endsTriangleWeight_of_not_top φ R c₀ a c₁ b _ _ (fun w => by simp)] at hi
        have hi' : collaredTriangleWeight m₀ m₁ φ R (Λ := Fin F.T.numVertices) c₀ c₁
            (CollarVertex.bottom (inBase₁ m₀ m₁ t'.1.1))
            (CollarVertex.bottom (inBase₁ m₀ m₁ t'.1.2.1))
            (CollarVertex.bottom (inBase₁ m₀ m₁ t'.1.2.2)) i ≠ 0 := hi
        rw [collaredTriangleWeight_bottom₁ φ R m₀ m₁ c₀ c₁] at hi'
        rw [(ite_ne_right_iff.1 hi').1]
        exact Nat.lt_succ_self _
    · rcases hb.exists_mem _ hf with ⟨s, hs, hs'⟩ | ⟨s, hs, hs'⟩
      · obtain ⟨t', ht'⟩ := hb.left.exists_push_triangle ⟨(x, y, z), hxy, hyz, hf⟩ hs hs'
        obtain ⟨rfl, h'⟩ := Prod.ext_iff.1 (congrArg Subtype.val ht')
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h'
        refine Or.inl ⟨(a.2 t' : ℕ) + 1, fun i hi => ?_⟩
        rw [ht] at hi
        have hi' : F.endsTriangleWeight φ R c₀ a c₁ b (CollarVertex.top (inBase₀ m₀ m₁ t'.1.1))
            (CollarVertex.top (inBase₀ m₀ m₁ t'.1.2.1))
            (CollarVertex.top (inBase₀ m₀ m₁ t'.1.2.2)) i ≠ 0 := hi
        rw [F.endsTriangleWeight_top₀] at hi'
        rw [(ite_ne_right_iff.1 hi').1]
        exact Nat.lt_succ_self _
      · obtain ⟨t', ht'⟩ := hb.right.exists_push_triangle ⟨(x, y, z), hxy, hyz, hf⟩ hs hs'
        obtain ⟨rfl, h'⟩ := Prod.ext_iff.1 (congrArg Subtype.val ht')
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h'
        refine Or.inl ⟨(b.2 t' : ℕ) + 1, fun i hi => ?_⟩
        rw [ht] at hi
        have hi' : F.endsTriangleWeight φ R c₀ a c₁ b (CollarVertex.top (inBase₁ m₀ m₁ t'.1.1))
            (CollarVertex.top (inBase₁ m₀ m₁ t'.1.2.1))
            (CollarVertex.top (inBase₁ m₀ m₁ t'.1.2.2)) i ≠ 0 := hi
        rw [F.endsTriangleWeight_top₁] at hi'
        rw [(ite_ne_right_iff.1 hi').1]
        exact Nat.lt_succ_self _
    · exact Or.inr (exists_ordTetrahedron_of_centre
        (fun _ hs => exists_triangle_superset_baseUnion m₀ m₁ hs) t hσ)

/-- The collared filling is glued from the filling and the two collars along the bases. -/
theorem isGluing_collaredComplex :
    IsGluing (baseUnion m₀ m₁) F.T.complex.toPreAbstractSimplicialComplex
      (collar (baseUnion m₀ m₁) (baseUnion m₀ m₁).faces singleton id) F.collaredComplex
      F.baseMap CollarVertex.top CollarVertex.top (CollarVertex.mapTop F.baseMap) where
  left₀ := F.isOrdEmbedding_baseMap
  right₀ := ⟨CollarVertex.top_injective, fun _ _ h _ => CollarVertex.top_lt_top.2 h, fun s hs => by
    have htop : topPart (s.image (CollarVertex.top (U := BaseVertex m₀ m₁))) = s :=
      topPart_eq_of_forall fun v => by simp
    have hbot : bottomPart (s.image (CollarVertex.top (U := BaseVertex m₀ m₁))) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun v => by simp
    refine ⟨((baseUnion m₀ m₁).isRelLowerSet_faces hs).1.image _, fun σ hσ => by simp at hσ,
      Or.inl hbot, Or.inr ⟨htop.symm ▸ hs, s, hs, by simp [htop]⟩, fun σ hσ => by simp at hσ,
      fun r hr hne => mem_faces_of_subset hs (htop ▸ hr) hne⟩⟩
  left := ⟨CollarVertex.top_injective, fun _ _ h _ => CollarVertex.top_lt_top.2 h,
    fun s hs => Or.inl ⟨s, hs, rfl⟩⟩
  right := by
    have e : CollarVertex.mapTop (U := BaseVertex m₀ m₁) F.baseMap =
        CollarVertex.map id F.baseMap := funext fun y => by
      cases y <;> simp [CollarVertex.mapTop, CollarVertex.map]
    rw [e]
    have hc := (IsOrdEmbedding.collarMap (ι := id) (ι' := F.baseMap) (g := id)
      (A := (baseUnion m₀ m₁).faces) (A' := F.T.complex.faces)
      (⟨Function.injective_id, fun _ _ h _ => h, fun s hs => by simpa using hs⟩ :
        IsOrdEmbedding id (baseUnion m₀ m₁) (baseUnion m₀ m₁))
      F.baseMap_injective F.isOrdEmbedding_baseMap.mem (fun _ => rfl)
      F.isOrdEmbedding_baseMap.lt)
    exact ⟨hc.injective, hc.lt, fun s hs => Or.inr (hc.mem s hs)⟩
  comm _ := rfl
  exists_mem t ht := by
    rcases ht with ⟨r, hr, rfl⟩ | ht
    · exact Or.inl ⟨r, hr, rfl⟩
    · obtain ⟨σ, hσ, hbot, htop, hc⟩ := exists_subset_of_mem_collar ht
      obtain ⟨s, hs, hst⟩ := exists_image_eq_of_mem_collar (ι := id) (ι' := F.baseMap) (g := id)
        (f := F.baseMap) (A := (baseUnion m₀ m₁).faces) Function.injective_id F.baseMap_injective
        (fun _ => rfl) hσ (fun r hr hne => mem_faces_of_subset hσ (by simpa using hr) hne) ht
        (by simpa using hbot) (by simpa using htop) (by simpa using hc)
      refine Or.inr ⟨s, hs, (Finset.image_congr fun y _ => ?_).trans hst⟩
      cases y <;> simp [CollarVertex.mapTop, CollarVertex.map]
  inter t₁ ht₁ t₂ ht₂ he := by
    obtain ⟨-, -, -, -, -, hdown⟩ := ht₂
    have ht : topPart t₂ ∈ (baseUnion m₀ m₁).faces ∧ (topPart t₂).image F.baseMap = t₁ := by
      have h1 : (topPart t₂).image F.baseMap = t₁ := Finset.ext fun v => by
        refine ⟨fun hv => ?_, fun hv => ?_⟩
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv
          obtain ⟨w, hw, hwe⟩ := Finset.mem_image.1 (he.symm ▸
            Finset.mem_image_of_mem (CollarVertex.mapTop F.baseMap) (mem_topPart.1 hy) :
              CollarVertex.top (F.baseMap y) ∈ t₁.image CollarVertex.top)
          exact CollarVertex.top.inj hwe ▸ hw
        · obtain ⟨y, hy, hye⟩ := Finset.mem_image.1 (he ▸ Finset.mem_image_of_mem _ hv :
            CollarVertex.top v ∈ t₂.image (CollarVertex.mapTop F.baseMap))
          rcases y with w | w | w <;> simp [CollarVertex.mapTop] at hye
          exact hye ▸ Finset.mem_image_of_mem _ (mem_topPart.2 hy)
      refine ⟨hdown _ subset_rfl ((Finset.image_nonempty (f := F.baseMap)).1 ?_), h1⟩
      rw [h1]
      exact (F.T.complex.isRelLowerSet_faces ht₁).1
    exact ⟨_, ht⟩
  card_le _ hs := card_le_three_of_mem_baseUnion m₀ m₁ hs

end Bases

include hflat hh₀ hh₁ hpos₀ hpos₁ in
/-- **The collared filling.**  The state sum of a filling between the collars of its bases, at
flat degrees that agree with the marks, is the product of the collar of the outgoing base, the
matrix of the filling and the collar of the incoming base. -/
theorem collaredSum_eq_mul :
    (PivotalCategoryB.categoryDim k (R.S 1))⁻¹ ^ (F.T.numVertices + m₁.T.numVertices +
        m₀.T.complex.faces.ncard + m₁.T.complex.faces.ncard) *
      positionalSum R.gp R.gn ∅
        (fun u v => collaredEdgeWeight m₀ m₁ φ R c₀ c₁ u v
          (h (CollarVertex.project F.baseMap u) (CollarVertex.project F.baseMap v)))
        (collaredTriangleWeight m₀ m₁ φ R c₀ c₁) F.collaredComplex
        ((CollarVertex.top ∘ ·) '' F.T.signedOrderings (fun s => -F.sign s) ∪
          collarOrderings F.baseMap Pos) =
      (m₁.collarValue φ R *
        (Matrix.of fun b a => (PivotalCategoryB.categoryDim k (R.S 1))⁻¹ ^
          (F.T.numVertices - m₀.T.numVertices) * F.degSum φ R a b h) *
        m₀.collarValue φ R) c₁ c₀ := by
  classical
  have hb := isGluing_baseUnion m₀ m₁
  have hg := F.isGluing_collaredComplex
  have hE := _root_.StateSum.isUnion_edge hb
  have hT := _root_.StateSum.isUnion_triangle hb
  have : IsEmpty (⊥ : PreAbstractSimplicialComplex (Fin 0)).OrdEdge := ⟨fun e => e.1.1.elim0⟩
  have : IsEmpty (⊥ : PreAbstractSimplicialComplex (Fin 0)).OrdTriangle := ⟨fun e => e.1.1.elim0⟩
  choose lab hlab₀ hlab₁ using fun c : m₀.Col φ R × m₁.Col φ R =>
    hE.exists_glue (m₀.label φ R c.1.1) (m₁.label φ R c.2.1) isEmptyElim
  choose st hst₀ hst₁ using fun c : m₀.Col φ R × m₁.Col φ R =>
    hT.exists_glue (fun t => (c.1.2 t : ℕ)) (fun t => (c.2.2 t : ℕ)) isEmptyElim
  have hinj : Function.Injective fun c : m₀.Col φ R × m₁.Col φ R => (lab c, st c) := by
    intro c d hcd
    simp only [Prod.mk.injEq] at hcd
    refine Prod.ext (m₀.col_injective φ R (Prod.ext ?_ ?_))
      (m₁.col_injective φ R (Prod.ext ?_ ?_))
    · exact (hlab₀ c).symm.trans ((congrArg (· ∘ _) hcd.1).trans (hlab₀ d))
    · exact (hst₀ c).symm.trans ((congrArg (· ∘ _) hcd.2).trans (hst₀ d))
    · exact (hlab₁ c).symm.trans ((congrArg (· ∘ _) hcd.1).trans (hlab₁ d))
    · exact (hst₁ c).symm.trans ((congrArg (· ∘ _) hcd.2).trans (hst₁ d))
  have hhas : ∀ w ∈ collarOrderings F.baseMap Pos,
      ∃ i σ, w i = CollarVertex.centre σ := by
    rintro w ⟨_, _, _, π, -, -, Z, _, _, _, -, -, -, -, hw⟩
    refine ⟨π.symm 3, Z, ?_⟩
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hnd₀ : ∀ e : (baseUnion m₀ m₁).OrdEdge, ∀ w, (CollarVertex.top (F.baseMap e.1.2) :
      CollarVertex (BaseVertex m₀ m₁) (Fin F.T.numVertices)) ≠ CollarVertex.bottom w :=
    fun e w => by simp
  have hkey := _root_.StateSum.positionalSum_eq_sum_mul hg lab st hinj (gp := R.gp) (gn := R.gn)
    (Q := ∅) (Q₁ := ∅) (Q₂ := ∅)
    (P := (CollarVertex.top ∘ ·) '' F.T.signedOrderings (fun s => -F.sign s) ∪
      collarOrderings F.baseMap Pos)
    (P₁ := F.T.signedOrderings fun s => -F.sign s)
    (P₂ := {w | CollarVertex.mapTop F.baseMap ∘ w ∈ collarOrderings F.baseMap Pos})
    (de := fun u v => collaredEdgeWeight m₀ m₁ φ R c₀ c₁ u v
      (h (CollarVertex.project F.baseMap u) (CollarVertex.project F.baseMap v)))
    (de₁ := fun c u v => F.edgeWeightAt φ R c.1 c.2 u v (h u v))
    (de₂ := fun c => F.endsEdgeWeight φ R c₀ c.1 c₁ c.2 h)
    (wt := collaredTriangleWeight m₀ m₁ φ R c₀ c₁)
    (wt₁ := fun c => F.triangleWeight φ R c.1 c.2)
    (wt₂ := fun c => F.endsTriangleWeight φ R c₀ c.1 c₁ c.2)
    (fun _ => Iff.rfl) (fun _ => Iff.rfl) ?hP₁ ?hP₂
    ?he₁ ?he₂ ?he₀₁ ?he₀₂ ?he₀ ?ht₁ ?ht₂ ?ht₀₁ ?ht₀₂ ?ht₀ ?hcol
    (fun c => F.finite_support_degTerm φ R c.1 c.2 h hh₀ hh₁ _)
    (fun c => F.finite_support_endsTerm φ R c₀ c.1 c₁ c.2 h hh₀ hh₁ _)
  case hP₁ =>
    refine fun σ => ⟨fun hσ => ?_, fun hσ => Or.inl ⟨_, hσ, rfl⟩⟩
    rcases hσ with ⟨v, hv, he⟩ | hσ
    · obtain rfl := CollarVertex.top_injective.comp_left (α := Fin 4) he
      exact hv
    · obtain ⟨i, τ, hi⟩ := hhas _ hσ
      simp at hi
  case hP₂ =>
    refine fun σ => ⟨fun hσ => ?_, Or.inr⟩
    rcases hσ with ⟨v, -, he⟩ | hσ
    · exfalso
      have hall : ∀ i, ∃ u, σ.toFun i = CollarVertex.top u := fun i => by
        have := congrFun he i
        simp only [Function.comp_apply] at this
        cases hy : σ.toFun i <;> simp [hy, CollarVertex.mapTop] at this
        exact ⟨_, rfl⟩
      choose u hu using hall
      obtain ⟨-, -, -, -, -, hdown⟩ := σ.2.2.2.2
      have hinj : Function.Injective u := fun i j hij =>
        σ.toFun_injective (by rw [hu, hu, hij])
      have hmem : Finset.univ.image u ∈ (baseUnion m₀ m₁).faces :=
        hdown _ (fun y hy => by
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
          refine mem_topPart.2 (σ.image_toFun.subset ?_)
          exact hu i ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
          (Finset.univ_nonempty.image u)
      have := card_le_three_of_mem_baseUnion m₀ m₁ hmem
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at this
      omega
    · exact hσ
  case he₁ =>
    intro c e he
    exact (F.edgeWeightAt_of_notMem φ R c.1 c.2 e he _).trans
      (collaredEdgeWeight_of_not_bottom φ R m₀ m₁ c₀ c₁ _ (fun w => by simp) _).symm
  case he₂ =>
    intro c e he
    refine F.endsEdgeWeight_of_not_top φ R c₀ c.1 c₁ c.2 h _ fun w hw => he ?_
    rcases ordEdge_collar_cases e with ⟨u, v, huv, hf, he⟩ | ⟨u, v, huv, hf, he⟩ | ⟨σ, hσ⟩
    · simp [he] at hw
    · exact ⟨⟨(u, v), huv, hf⟩, Subtype.ext he.symm⟩
    · simp [hσ] at hw
  case ht₁ =>
    intro c t ht
    refine Eq.trans ?_ (collaredTriangleWeight_of_not_bottom φ R m₀ m₁ c₀ c₁ _ _
      (fun w => by simp)).symm
    exact (Function.extend_apply' _ _ _ fun ⟨t', ht'⟩ => ht
        ⟨OrdTriangle.push hb.left t', Subtype.ext ht'⟩).trans
      (Function.extend_apply' _ _ _ fun ⟨t', ht'⟩ => ht
        ⟨OrdTriangle.push hb.right t', Subtype.ext ht'⟩)
  case ht₂ =>
    intro c t ht
    refine F.endsTriangleWeight_of_not_top φ R c₀ c.1 c₁ c.2 _ _ fun w hw => ht ?_
    rcases ordTriangle_collar_cases t with
      ⟨x, y, z, hxy, hyz, hf, he⟩ | ⟨x, y, z, hxy, hyz, hf, he⟩ | ⟨σ, hσ⟩
    · simp [he] at hw
    · exact ⟨⟨(x, y, z), hxy, hyz, hf⟩, Subtype.ext he.symm⟩
    · simp [hσ] at hw
  case he₀₁ =>
    intro c e j hj
    rcases hE.cover e with ⟨e', rfl⟩ | ⟨e', rfl⟩
    · have hj' : F.edgeWeightAt φ R c.1 c.2 (F.ι₀ e'.1.1) (F.ι₀ e'.1.2)
          (h (F.ι₀ e'.1.1) (F.ι₀ e'.1.2)) j ≠ 0 := hj
      rw [F.edgeWeightAt_ι₀] at hj'
      exact (ite_ne_right_iff.1 hj').1.trans (congrFun (hlab₀ c) e').symm
    · have hj' : F.edgeWeightAt φ R c.1 c.2 (F.ι₁ e'.1.1) (F.ι₁ e'.1.2)
          (h (F.ι₁ e'.1.1) (F.ι₁ e'.1.2)) j ≠ 0 := hj
      rw [F.edgeWeightAt_ι₁] at hj'
      exact (ite_ne_right_iff.1 hj').1.trans (congrFun (hlab₁ c) e').symm
  case he₀₂ =>
    intro c e j hj
    rcases hE.cover e with ⟨e', rfl⟩ | ⟨e', rfl⟩
    · have hj' : F.endsEdgeWeight φ R c₀ c.1 c₁ c.2 h
          (CollarVertex.top (inBase₀ m₀ m₁ e'.1.1))
          (CollarVertex.top (inBase₀ m₀ m₁ e'.1.2)) j ≠ 0 := hj
      rw [F.endsEdgeWeight_top₀] at hj'
      exact (ite_ne_right_iff.1 hj').1.trans (congrFun (hlab₀ c) e').symm
    · have hj' : F.endsEdgeWeight φ R c₀ c.1 c₁ c.2 h
          (CollarVertex.top (inBase₁ m₀ m₁ e'.1.1))
          (CollarVertex.top (inBase₁ m₀ m₁ e'.1.2)) j ≠ 0 := hj
      rw [F.endsEdgeWeight_top₁] at hj'
      exact (ite_ne_right_iff.1 hj').1.trans (congrFun (hlab₁ c) e').symm
  case he₀ =>
    intro c e
    rcases hE.cover e with ⟨e', rfl⟩ | ⟨e', rfl⟩
    · rw [show lab c (e'.push hb.left) = m₀.label φ R c.1.1 e' from congrFun (hlab₀ c) e']
      change F.edgeWeightAt φ R c.1 c.2 (F.ι₀ e'.1.1) (F.ι₀ e'.1.2) _ _ *
        F.endsEdgeWeight φ R c₀ c.1 c₁ c.2 h (CollarVertex.top (inBase₀ m₀ m₁ e'.1.1))
          (CollarVertex.top (inBase₀ m₀ m₁ e'.1.2)) _ = _
      rw [F.edgeWeightAt_ι₀, F.endsEdgeWeight_top₀,
        collaredEdgeWeight_of_not_bottom φ R m₀ m₁ c₀ c₁ _ (hnd₀ _)]
      dsimp only
      rw [if_pos rfl, if_pos rfl, one_mul, if_pos]
      exact (hh₀ _ _ e'.2.2).symm
    · rw [show lab c (e'.push hb.right) = m₁.label φ R c.2.1 e' from congrFun (hlab₁ c) e']
      change F.edgeWeightAt φ R c.1 c.2 (F.ι₁ e'.1.1) (F.ι₁ e'.1.2) _ _ *
        F.endsEdgeWeight φ R c₀ c.1 c₁ c.2 h (CollarVertex.top (inBase₁ m₀ m₁ e'.1.1))
          (CollarVertex.top (inBase₁ m₀ m₁ e'.1.2)) _ = _
      rw [F.edgeWeightAt_ι₁, F.endsEdgeWeight_top₁,
        collaredEdgeWeight_of_not_bottom φ R m₀ m₁ c₀ c₁ _ (hnd₀ _)]
      dsimp only
      rw [if_pos rfl, if_pos rfl, mul_one, if_pos]
      exact (hh₁ _ _ e'.2.2).symm
  case ht₀₁ =>
    intro c t i hi
    rcases hT.cover t with ⟨t', rfl⟩ | ⟨t', rfl⟩
    · have hi' : F.triangleWeight φ R c.1 c.2 (F.ι₀ t'.1.1) (F.ι₀ t'.1.2.1) (F.ι₀ t'.1.2.2) i ≠ 0 :=
        hi
      rw [F.triangleWeight_ι₀] at hi'
      exact (ite_ne_right_iff.1 hi').1.trans (congrFun (hst₀ c) t').symm
    · have hi' : F.triangleWeight φ R c.1 c.2 (F.ι₁ t'.1.1) (F.ι₁ t'.1.2.1) (F.ι₁ t'.1.2.2) i ≠ 0 :=
        hi
      rw [F.triangleWeight_ι₁] at hi'
      exact (ite_ne_right_iff.1 hi').1.trans (congrFun (hst₁ c) t').symm
  case ht₀₂ =>
    intro c t i hi
    rcases hT.cover t with ⟨t', rfl⟩ | ⟨t', rfl⟩
    · have hi' : F.endsTriangleWeight φ R c₀ c.1 c₁ c.2
          (CollarVertex.top (inBase₀ m₀ m₁ t'.1.1)) (CollarVertex.top (inBase₀ m₀ m₁ t'.1.2.1))
          (CollarVertex.top (inBase₀ m₀ m₁ t'.1.2.2)) i ≠ 0 := hi
      rw [F.endsTriangleWeight_top₀] at hi'
      exact (ite_ne_right_iff.1 hi').1.trans (congrFun (hst₀ c) t').symm
    · have hi' : F.endsTriangleWeight φ R c₀ c.1 c₁ c.2
          (CollarVertex.top (inBase₁ m₀ m₁ t'.1.1)) (CollarVertex.top (inBase₁ m₀ m₁ t'.1.2.1))
          (CollarVertex.top (inBase₁ m₀ m₁ t'.1.2.2)) i ≠ 0 := hi
      rw [F.endsTriangleWeight_top₁] at hi'
      exact (ite_ne_right_iff.1 hi').1.trans (congrFun (hst₁ c) t').symm
  case ht₀ =>
    intro c t
    have hw : ∀ w, (CollarVertex.top (F.baseMap t.1.2.2) :
        CollarVertex (BaseVertex m₀ m₁) (Fin F.T.numVertices)) ≠ CollarVertex.bottom w :=
      fun w => by simp
    rw [collaredTriangleWeight_of_not_bottom φ R m₀ m₁ c₀ c₁ _ _ hw]
    rcases hT.cover t with ⟨t', rfl⟩ | ⟨t', rfl⟩
    · rw [show st c (t'.push hb.left) = (c.1.2 t' : ℕ) from congrFun (hst₀ c) t']
      change F.triangleWeight φ R c.1 c.2 (F.ι₀ t'.1.1) (F.ι₀ t'.1.2.1) (F.ι₀ t'.1.2.2) _ *
        F.endsTriangleWeight φ R c₀ c.1 c₁ c.2 (CollarVertex.top (inBase₀ m₀ m₁ t'.1.1))
          (CollarVertex.top (inBase₀ m₀ m₁ t'.1.2.1))
          (CollarVertex.top (inBase₀ m₀ m₁ t'.1.2.2)) _ = _
      rw [F.triangleWeight_ι₀, F.endsTriangleWeight_top₀]
      simp
    · rw [show st c (t'.push hb.right) = (c.2.2 t' : ℕ) from congrFun (hst₁ c) t']
      change F.triangleWeight φ R c.1 c.2 (F.ι₁ t'.1.1) (F.ι₁ t'.1.2.1) (F.ι₁ t'.1.2.2) _ *
        F.endsTriangleWeight φ R c₀ c.1 c₁ c.2 (CollarVertex.top (inBase₁ m₀ m₁ t'.1.1))
          (CollarVertex.top (inBase₁ m₀ m₁ t'.1.2.1))
          (CollarVertex.top (inBase₁ m₀ m₁ t'.1.2.2)) _ = _
      rw [F.triangleWeight_ι₁, F.endsTriangleWeight_top₁]
      simp
  case hcol =>
    intro p hp
    obtain ⟨-, -, he⟩ := _root_.StateSum.apply_ne_zero_of_positionalTerm (Set.toFinite _) hp
    let f := hg.left₀.trans hg.left
    have hdeg : ∀ e : (baseUnion m₀ m₁).OrdEdge,
        (p.1 (e.push f)).1 = h (F.baseMap e.1.1) (F.baseMap e.1.2) := fun e => by
      have hne := he (e.push f)
      change collaredEdgeWeight m₀ m₁ φ R c₀ c₁ (CollarVertex.top (F.baseMap e.1.1))
        (CollarVertex.top (F.baseMap e.1.2)) (h (F.baseMap e.1.1) (F.baseMap e.1.2)) _ ≠ 0 at hne
      rw [collaredEdgeWeight_of_not_bottom φ R m₀ m₁ c₀ c₁ _ (hnd₀ _)] at hne
      exact (ite_ne_right_iff.1 hne).1
    have hrank : ∀ t : (baseUnion m₀ m₁).OrdTriangle, p.2 (t.push f) <
        R.rank (p.1 (t.edge0.push f)) (p.1 (t.edge1.push f)) (p.1 (t.edge2.push f)) := fun t => by
      obtain ⟨σ, hσ⟩ := F.exists_ordTetrahedron (t.push hg.left₀)
      refine R.lt_rank_of_positionalTerm_ne_zero (Set.toFinite _) hp (t := t.push f)
        ⟨σ.push hg.left, ?_⟩
      rcases hσ with hσ | hσ | hσ | hσ
      exacts [Or.inl (congrArg (OrdTriangle.push hg.left) hσ),
        Or.inr (Or.inl (congrArg (OrdTriangle.push hg.left) hσ)),
        Or.inr (Or.inr (Or.inl (congrArg (OrdTriangle.push hg.left) hσ))),
        Or.inr (Or.inr (Or.inr (congrArg (OrdTriangle.push hg.left) hσ)))]
    obtain ⟨a, hla, hsa⟩ := exists_col_eq φ R m₀ (fun e => p.1 ((e.push hb.left).push f))
      (fun e => (hdeg _).trans (hh₀ _ _ e.2.2)) (fun t => p.2 ((t.push hb.left).push f))
      fun t => hrank (t.push hb.left)
    obtain ⟨b, hlb, hsb⟩ := exists_col_eq φ R m₁ (fun e => p.1 ((e.push hb.right).push f))
      (fun e => (hdeg _).trans (hh₁ _ _ e.2.2)) (fun t => p.2 ((t.push hb.right).push f))
      fun t => hrank (t.push hb.right)
    refine ⟨(a, b), funext fun e => ?_, funext fun t => ?_⟩
    · rcases hE.cover e with ⟨e', rfl⟩ | ⟨e', rfl⟩
      · exact (congrFun (hlab₀ (a, b)) e').trans (congrFun hla e')
      · exact (congrFun (hlab₁ (a, b)) e').trans (congrFun hlb e')
    · rcases hT.cover t with ⟨t', rfl⟩ | ⟨t', rfl⟩
      · exact (congrFun (hst₀ (a, b)) t').trans (hsa t')
      · exact (congrFun (hst₁ (a, b)) t').trans (hsb t')
  have hexp : F.T.numVertices + m₁.T.numVertices + m₀.T.complex.faces.ncard +
      m₁.T.complex.faces.ncard = (m₁.T.numVertices + m₁.T.complex.faces.ncard) +
        (F.T.numVertices - m₀.T.numVertices) +
        (m₀.T.numVertices + m₀.T.complex.faces.ncard) := by
    have := Fintype.card_le_of_injective _ F.injective₀
    simp only [Fintype.card_fin] at this
    omega
  rw [hkey, hexp, pow_add, pow_add, Finset.mul_sum, Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [F.endsSum_eq_mul φ R c₀ a c₁ b h hflat hh₀ hh₁ hpos₀ hpos₁, Mark.collarValue,
    Mark.collarValue, degSum]
  ring

end Filling

end HQFT.StateSum

end
