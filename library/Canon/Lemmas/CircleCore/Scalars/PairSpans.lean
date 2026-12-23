import Mathlib.CategoryTheory.Whiskering

/-!
# Products with scalars through categories of pairs

In a symmetric monoidal higher category the product of a morphism with an endomorphism of the unit
is the fold of a morphism of pairs. Here this is put in terms of categories and functors, so that it
is clear that functors which extend to pairs keep such products.

## Main definitions

* `AdditionalLemmas.CircleCore.PairSpan`, `AdditionalLemmas.CircleCore.PairSpan.IsMultiple`

## Main results

* `AdditionalLemmas.CircleCore.PairSpan.IsMultiple.map`: functors of pairs keep products.
* `AdditionalLemmas.CircleCore.PairSpan.IsMultiple.of_map`: full and faithful ones reflect them.
-/

open CategoryTheory

namespace AdditionalLemmas.CircleCore

/-- A category `P` of pairs over a category `A`: each object of `A` gives a pair, and each pair has
a first part and a fold in `A` and a second part in `K`. -/
structure PairSpan (A P K : Type*) [Category A] [Category P] [Category K] where
  /-- The pairs with trivial second part. -/
  incl : A ⥤ P
  /-- The first part of a pair. -/
  first : P ⥤ A
  /-- The fold of a pair. -/
  fold : P ⥤ A
  /-- The second part of a pair. -/
  side : P ⥤ K
  /-- The first part of a pair with trivial second part. -/
  inclFirst : incl ⋙ first ≅ 𝟭 A
  /-- The fold of a pair with trivial second part. -/
  inclFold : incl ⋙ fold ≅ 𝟭 A

variable {A P K B Q : Type*} [Category A] [Category P] [Category K] [Category B] [Category Q]

/-- A morphism between pairs, seen under a retraction `F` to the first category. -/
def retractMap {I : A ⥤ P} {F : P ⥤ A} (e : I ⋙ F ≅ 𝟭 A) {v w : A} (t : I.obj v ⟶ I.obj w) :
    v ⟶ w :=
  e.inv.app v ≫ F.map t ≫ e.hom.app w

/-- Functors that commute with inclusions and retractions commute with the images of morphisms. -/
theorem retractMap_conj {I : A ⥤ P} {F : P ⥤ A} (e : I ⋙ F ≅ 𝟭 A) {J : B ⥤ Q} {G : Q ⥤ B}
    (e' : J ⋙ G ≅ 𝟭 B) {W : A ⥤ B} {V : P ⥤ Q} (α : I ⋙ V ≅ W ⋙ J) (β : V ⋙ G ≅ F ⋙ W) {v w : A}
    (t : I.obj v ⟶ I.obj w) :
    retractMap e' (α.inv.app v ≫ V.map t ≫ α.hom.app w) = W.map (retractMap e t) := by
  let δ : W ≅ W := (Functor.rightUnitor W).symm ≪≫ (Functor.isoWhiskerLeft W e').symm ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight α.symm G ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft I β ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e W ≪≫ Functor.leftUnitor W
  have hδ (v) : δ.hom.app v = e'.inv.app (W.obj v) ≫ G.map (α.inv.app v) ≫
      β.hom.app (I.obj v) ≫ W.map (e.hom.app v) := by
    simp [δ]
  have hδ' (v) : δ.inv.app v = W.map (e.inv.app v) ≫ β.inv.app (I.obj v) ≫
      G.map (α.hom.app v) ≫ e'.hom.app (W.obj v) := by
    simp [δ]
  have hβ : G.map (V.map t) = β.hom.app _ ≫ W.map (F.map t) ≫ β.inv.app _ := by
    simpa using β.hom.naturality_assoc t (β.inv.app _)
  have he {v} {Z : B} (f : W.obj (F.obj (I.obj v)) ⟶ Z) :
      W.map (e.hom.app v) ≫ W.map (e.inv.app v) ≫ f = f :=
    (W.mapIso (e.app v)).hom_inv_id_assoc f
  have h : retractMap e' (α.inv.app v ≫ V.map t ≫ α.hom.app w) =
      δ.hom.app v ≫ W.map (retractMap e t) ≫ δ.inv.app w := by
    simp [retractMap, hδ, hδ', hβ, he]
  rw [h, δ.inv.naturality, Iso.hom_inv_id_app_assoc]

/-- The morphism `θ` is the product of `η` with `φ`: the fold of a morphism of pairs with the parts
`η` and `φ`. -/
def PairSpan.IsMultiple (S : PairSpan A P K) {a : K} (φ : a ⟶ a) {v w : A} (η θ : v ⟶ w) : Prop :=
  ∃ t : S.incl.obj v ⟶ S.incl.obj w,
    retractMap S.inclFirst t = η ∧ retractMap S.inclFold t = θ ∧
      ∃ i : S.side.obj (S.incl.obj v) ≅ a,
        S.side.map t = (i.hom ≫ φ ≫ i.inv) ≫ S.side.map (S.incl.map η)

section Map

variable {S : PairSpan A P K} {T : PairSpan B Q K} {a : K} {φ : a ⟶ a} {v w : A} {η θ : v ⟶ w}
  (W : A ⥤ B) (V : P ⥤ Q) (α : S.incl ⋙ V ≅ W ⋙ T.incl) (β : V ⋙ T.first ≅ S.first ⋙ W)
  (γ : V ⋙ T.fold ≅ S.fold ⋙ W) (ζ : V ⋙ T.side ≅ S.side)

/-- The second parts of the pairs with trivial second part under functors of pairs. -/
def PairSpan.sideIso (v : A) : T.side.obj (T.incl.obj (W.obj v)) ≅ S.side.obj (S.incl.obj v) :=
  T.side.mapIso (α.symm.app v) ≪≫ ζ.app (S.incl.obj v)

/-- The second part of the image of a morphism of pairs. -/
theorem PairSpan.side_conj (t : S.incl.obj v ⟶ S.incl.obj w) :
    T.side.map (α.inv.app v ≫ V.map t ≫ α.hom.app w) =
      (sideIso W V α ζ v).hom ≫ S.side.map t ≫ (sideIso W V α ζ w).inv := by
  have hζ : T.side.map (V.map t) = ζ.hom.app _ ≫ S.side.map t ≫ ζ.inv.app _ := by
    simp
  rw [T.side.map_comp, T.side.map_comp, hζ]
  simp only [sideIso, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv,
    Iso.app_hom, Iso.app_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]

/-- The second part of the image of a morphism with trivial second part. -/
theorem PairSpan.side_incl :
    T.side.map (T.incl.map (W.map η)) =
      (sideIso W V α ζ v).hom ≫ S.side.map (S.incl.map η) ≫ (sideIso W V α ζ w).inv := by
  rw [← side_conj]
  congr 1
  simpa using (α.inv.naturality_assoc η (α.hom.app _))

include α β γ ζ

/-- **Functors of pairs keep products.** -/
theorem PairSpan.IsMultiple.map (h : S.IsMultiple φ η θ) :
    T.IsMultiple φ (W.map η) (W.map θ) := by
  obtain ⟨t, rfl, rfl, i, h⟩ := h
  refine ⟨α.inv.app v ≫ V.map t ≫ α.hom.app w, retractMap_conj _ _ α β t,
    retractMap_conj _ _ α γ t, sideIso W V α ζ v ≪≫ i, ?_⟩
  rw [side_conj W V α ζ, side_incl W V α ζ, h]
  simp

/-- Full and faithful functors of pairs reflect products. -/
theorem PairSpan.IsMultiple.of_map [W.Faithful] [V.Full]
    (h : T.IsMultiple φ (W.map η) (W.map θ)) : S.IsMultiple φ η θ := by
  obtain ⟨t, h₁, h₂, i, h⟩ := h
  obtain ⟨t, rfl⟩ : ∃ t' : S.incl.obj v ⟶ S.incl.obj w,
      t = α.inv.app v ≫ V.map t' ≫ α.hom.app w := by
    obtain ⟨t', ht'⟩ := V.map_surjective (α.hom.app v ≫ t ≫ α.inv.app w)
    exact ⟨t', by simp [ht']⟩
  rw [retractMap_conj S.inclFirst _ α β] at h₁
  rw [retractMap_conj S.inclFold _ α γ] at h₂
  refine ⟨t, W.map_injective h₁, W.map_injective h₂, (sideIso W V α ζ v).symm ≪≫ i, ?_⟩
  rw [side_conj W V α ζ, side_incl W V α ζ] at h
  simpa using congrArg (fun f => (sideIso W V α ζ v).inv ≫ f ≫ (sideIso W V α ζ w).hom) h

end Map

end AdditionalLemmas.CircleCore
