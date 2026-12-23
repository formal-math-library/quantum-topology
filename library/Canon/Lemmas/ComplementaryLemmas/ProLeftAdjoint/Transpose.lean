import Canon.Lemmas.ComplementaryLemmas.ProLeftAdjoint.CommaEquivalence

/-!
# Transposition is an equivalence of comma objects

For an adjunction `F ⊣ G` of quasicategories the arrows `x ⟶ G y` are equivalent to the arrows
`F x ⟶ y`, over the pairs of objects `x` and `y`.

## Main results

* `ComplementaryLemmas.exists_isEquivalenceOver_comma_adjunction`: transposition.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.MapEdge

namespace ComplementaryLemmas

attribute [local instance] InfinityCat.Adjunction.quasicategory_obj

/-- **Transposition**: the arrows `x ⟶ G y` are equivalent, over the pairs of objects, to the arrows
`F x ⟶ y`. -/
theorem exists_isEquivalenceOver_comma_adjunction {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : InfinityCat.Adjunction F G) :
    ∃ Φ : comma (𝟙 C.obj) G.hom ⟶ comma F.hom (𝟙 D.obj),
      IsEquivalenceOver (comma.toProd (𝟙 C.obj) G.hom) (comma.toProd F.hom (𝟙 D.obj)) Φ := by
  let A := comma F.hom (𝟙 D.obj)
  let M := comma (𝟙 C.obj) G.hom
  let πA : A ⟶ C.obj ⊗ D.obj := comma.toProd _ _
  let πM : M ⟶ C.obj ⊗ D.obj := comma.toProd _ _
  let τA : A ⊗ Δ[1] ⟶ D.obj := commaCylinder (𝟙 A)
  let τM : M ⊗ Δ[1] ⟶ C.obj := commaCylinder (𝟙 M)
  have τA₀ : ι₀ ≫ τA = (πA ≫ fst _ _) ≫ F.hom := by simp [τA, πA, ι₀_commaCylinder, A]
  have τA₁ : ι₁ ≫ τA = πA ≫ snd _ _ := by simp [τA, πA, ι₁_commaCylinder, A]
  have τM₀ : ι₀ ≫ τM = πM ≫ fst _ _ := by simp [τM, πM, ι₀_commaCylinder, M]
  have τM₁ : ι₁ ≫ τM = (πM ≫ snd _ _) ≫ G.hom := by simp [τM, πM, ι₁_commaCylinder, M]
  obtain ⟨h, h₀, h₁, hh⟩ := exists_cls_eq
    (cls (((πA ≫ fst _ _) ▷ Δ[1]) ≫ adj.unit) (adj.ι₀_whisker_unit _) (adj.ι₁_whisker_unit _) ≫
      cls (τA ≫ G.hom) (by rw [← Category.assoc, τA₀]) (by rw [← Category.assoc, τA₁]))
  obtain ⟨k, k₀, k₁, hk⟩ := exists_cls_eq
    (cls (τM ≫ F.hom) (by rw [← Category.assoc, τM₀] :
        ι₀ ≫ τM ≫ F.hom = (πM ≫ fst _ _) ≫ F.hom)
      (by rw [← Category.assoc, τM₁] : ι₁ ≫ τM ≫ F.hom = ((πM ≫ snd _ _) ≫ G.hom) ≫ F.hom) ≫
      cls (((πM ≫ snd _ _) ▷ Δ[1]) ≫ adj.counit) (adj.ι₀_whisker_counit _)
        (adj.ι₁_whisker_counit _))
  obtain ⟨Ψ, hΨc, hΨ⟩ := exists_commaCylinder_eq (p := 𝟙 C.obj) (q := G.hom) πA h
    (by rw [h₀, Category.comp_id]) (by rw [h₁, Category.assoc])
  obtain ⟨Φ, hΦc, hΦ⟩ := exists_commaCylinder_eq (p := F.hom) (q := 𝟙 D.obj) πM k
    (by rw [k₀, Category.assoc]) (by rw [k₁, Category.comp_id])
  have hΦτ : (Φ ▷ Δ[1]) ≫ τA = k := by rw [← commaCylinder_comp, Category.comp_id, hΦc]
  have hΨτ : (Ψ ▷ Δ[1]) ≫ τM = h := by rw [← commaCylinder_comp, Category.comp_id, hΨc]
  have hΦπ : Φ ≫ πA = πM := hΦ
  have hΨπ : Ψ ≫ πM = πA := hΨ
  have eM : commaCylinder (Φ ≫ Ψ) = (Φ ▷ Δ[1]) ≫ h := by rw [commaCylinder_comp, hΨc]
  have eA : commaCylinder (Ψ ≫ Φ) = (Ψ ▷ Δ[1]) ≫ k := by rw [commaCylinder_comp, hΦc]
  refine ⟨Φ, hΦ, Ψ, hΨ, ?_, ?_⟩
  · refine areNaturallyEquivalentOver_comma _ _ (by rw [Category.id_comp, Category.assoc, hΨ, hΦ])
      (hs := τM₀) (ht := τM₁)
      (hs' := by rw [eM, ι₀_comp_assoc, h₀, ← Category.assoc, hΦπ])
      (ht' := by rw [eM, ι₁_comp_assoc, h₁, ← Category.assoc, ← Category.assoc, hΦπ])
      ((adj.cls_transpose k₀ k₁ τM₀ τM₁ hk.symm).symm.trans ?_)
    obtain ⟨σ, s₂, s₀, s₁⟩ := (cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 (cls_comp_precomp Φ hh.symm)
    exact (cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨σ,
      s₂.trans (by rw [← comp_whiskerRight_assoc, ← Category.assoc, hΦπ]),
      s₀.trans (by rw [← Category.assoc, hΦτ]), s₁.trans eM.symm⟩
  · refine areNaturallyEquivalentOver_comma _ _ (by rw [Category.id_comp, Category.assoc, hΦ, hΨ])
      (hs' := τA₀) (ht' := τA₁)
      (hs := by rw [eA, ι₀_comp_assoc, k₀, ← Category.assoc, ← Category.assoc, hΨπ])
      (ht := by rw [eA, ι₁_comp_assoc, k₁, ← Category.assoc, hΨπ])
      (Eq.trans ?_ (adj.cls_transpose_symm τA₀ τA₁ h₀ h₁ hh.symm))
    obtain ⟨σ, s₂, s₀, s₁⟩ := (cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 (cls_comp_precomp Ψ hk.symm)
    exact ((cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨σ, s₂.trans (by rw [← Category.assoc, hΨτ]),
      s₀.trans (by rw [← comp_whiskerRight_assoc, ← Category.assoc, hΨπ]), s₁.trans eA.symm⟩).symm

end ComplementaryLemmas
