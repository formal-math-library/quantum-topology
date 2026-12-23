import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Hybrid

universe u

open CategoryTheory

namespace CategoryTheory.NFoldSimplicialObject

/-- The printed form of the universal property: the image in `Ho` of the completion map `X → X̂`
is universal among maps in `Ho` from `X` to (∞,n)-categories: each such map `f` factors as the
completion map followed by exactly one map `X̂ → D` of `Ho`.
Catalogue: qt-def-completion-of-an-n-fold-segal-space. -/
theorem Completion.existsUnique_factor {n : ℕ} {X : NFoldSimplicialObject n DeltaGenerated.{u}}
    (c : Completion X) (D : InftyNCategory.{u} n)
    (f : (levelwiseWeakEquivalences n).Q.obj X ⟶ (levelwiseWeakEquivalences n).Q.obj D.obj) :
    ∃! g : (levelwiseWeakEquivalences n).Q.obj c.obj.obj ⟶
        (levelwiseWeakEquivalences n).Q.obj D.obj,
      (levelwiseWeakEquivalences n).Q.map c.map ≫ g = f := by
  obtain ⟨g, hg⟩ := (c.bijective D).2 f
  exact ⟨g, hg, fun g' hg' => (c.bijective D).1 (hg'.trans hg.symm)⟩

/-- Any two completions of `X` have isomorphic objects in `Ho`, by an isomorphism that carries
the first completion map to the second.
Catalogue: qt-def-completion-of-an-n-fold-segal-space. -/
theorem Completion.exists_iso_map_comp {n : ℕ} {X : NFoldSimplicialObject n DeltaGenerated.{u}}
    (c c' : Completion X) :
    ∃ e : (levelwiseWeakEquivalences n).Q.obj c.obj.obj ≅
        (levelwiseWeakEquivalences n).Q.obj c'.obj.obj,
      (levelwiseWeakEquivalences n).Q.map c.map ≫ e.hom =
        (levelwiseWeakEquivalences n).Q.map c'.map := by
  obtain ⟨g, hg⟩ := (c.bijective c'.obj).2 ((levelwiseWeakEquivalences n).Q.map c'.map)
  obtain ⟨h, hh⟩ := (c'.bijective c.obj).2 ((levelwiseWeakEquivalences n).Q.map c.map)
  have hg' : (levelwiseWeakEquivalences n).Q.map c.map ≫ g =
      (levelwiseWeakEquivalences n).Q.map c'.map := hg
  have hh' : (levelwiseWeakEquivalences n).Q.map c'.map ≫ h =
      (levelwiseWeakEquivalences n).Q.map c.map := hh
  refine ⟨⟨g, h, (c.bijective c.obj).1 ?_, (c'.bijective c'.obj).1 ?_⟩, hg'⟩
  · show _ ≫ g ≫ h = _ ≫ 𝟙 _
    rw [← Category.assoc, hg', hh', Category.comp_id]
  · show _ ≫ h ≫ g = _ ≫ 𝟙 _
    rw [← Category.assoc, hh', hg', Category.comp_id]

/-- When `X` is itself an (∞,n)-category `C`, its completion map `C → Ĉ` is an isomorphism in
`Ho`: the completion of an (∞,n)-category gives the (∞,n)-category back.
Catalogue: qt-def-completion-of-an-n-fold-segal-space. -/
theorem Completion.isIso_map {n : ℕ} {C : InftyNCategory.{u} n} (c : Completion C.obj) :
    IsIso ((levelwiseWeakEquivalences n).Q.map c.map) := by
  obtain ⟨g, hg⟩ := (c.bijective C).2 (𝟙 _)
  have hg' : (levelwiseWeakEquivalences n).Q.map c.map ≫ g = 𝟙 _ := hg
  refine ⟨⟨g, hg', (c.bijective c.obj).1 ?_⟩⟩
  show _ ≫ g ≫ _ = _ ≫ 𝟙 _
  rw [← Category.assoc, hg', Category.id_comp, Category.comp_id]

end CategoryTheory.NFoldSimplicialObject
