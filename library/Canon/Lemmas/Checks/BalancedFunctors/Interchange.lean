/-
The relative Deligne tensor product is functorial in both of its factors.
-/
import Canon.Lemmas.TensorCat.Dual.InducedAdjoint
import Canon.Lemmas.TensorCat.InducedDiagramFunctor

/-!
# The interchange law of the relative Deligne tensor product

Bimodule functors `F : M ⟶ M'` and `G : N ⟶ N'` induce a bimodule functor `M ⊠ N ⟶ M' ⊠ N'`, and
transformations `F ⟶ F'` and `G ⟶ G'` induce a transformation between the induced functors. This
is functorial: composing in each factor and then inducing agrees with inducing and then composing,
up to an isomorphism that is natural in the four functors, and identities induce an identity. These
are the laws that composition along an object has to satisfy in the 3-category of finite tensor
categories.

## Main statements

* `Checks.Interchange.isInducedDiagram_stack`: composites of induced diagrams are induced.
* `Checks.Interchange.nonempty_iso_stack`: the two ways to compose four diagrams agree.
* `Checks.Interchange.exists_interchanger`, `Checks.Interchange.nonempty_iso_id`: composition along
  an object, as a functor of two bimodule functors, respects composites and identities.
-/

open CategoryTheory MonoidalCategory TensorCat SubThreeCat FinBimodCat Prod

universe w v u

namespace Checks.Interchange

variable {k : Type w} [Field k] {A B C : FinTensorCat.{w, v, u} k} {M M' M'' : FinBimodCat k A B}
  {N N' N'' : FinBimodCat k B C} {P P' P'' : FinBimodCat k A C} {J : Type*} [Category J]

/-- Two diagrams of the same shape, of bimodule functors and of transformations between them,
composed one after the other. -/
def stack (Φ : J ⥤ (M ⟶ M')) (Ψ : J ⥤ (M' ⟶ M'')) : J ⥤ (M ⟶ M'') where
  obj j := Φ.obj j ≫ Ψ.obj j
  map {i j} s := Bicategory.whiskerRight (Φ.map s) (Ψ.obj i) ≫
    Bicategory.whiskerLeft (Φ.obj j) (Ψ.map s)
  map_comp {x y z} s t := by
    simp only [Functor.map_comp, Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp,
      Category.assoc]
    rw [Bicategory.whisker_exchange_assoc]

variable {c : Composite M N P} {c' : Composite M' N' P'} {c'' : Composite M'' N'' P''}
  {Φ₁ : J ⥤ (M ⟶ M')} {Φ₂ : J ⥤ (N ⟶ N')} {Φ₃ : J ⥤ (P ⟶ P')} {Ψ₁ : J ⥤ (M' ⟶ M'')}
  {Ψ₂ : J ⥤ (N' ⟶ N'')} {Ψ₃ : J ⥤ (P' ⟶ P'')}

/-- **The interchange law.** If two diagrams induce a third one on composites, and two diagrams that
follow them do as well, then so do the diagrams composed one after the other. -/
theorem isInducedDiagram_stack (h : IsInducedDiagram c c' Φ₁ Φ₂ Φ₃)
    (h' : IsInducedDiagram c' c'' Ψ₁ Ψ₂ Ψ₃) :
    IsInducedDiagram c c'' (stack Φ₁ Ψ₁) (stack Φ₂ Ψ₂) (stack Φ₃ Ψ₃) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  refine ⟨fun j m n => (Ψ₃.obj j).toFunctor.mapIso (e j m n) ≪≫
    e' j ((Φ₁.obj j).toFunctor.obj m) ((Φ₂.obj j).toFunctor.obj n), fun {i j} s =>
    ⟨IsInducedFunctorIso.comp (he s).1 (he' s).1, IsInducedFunctorIso.comp (he s).2.1 (he' s).2.1,
      fun m n => ?_⟩⟩
  have h₁ := congrArg (Ψ₃.obj i).toFunctor.map ((he s).2.2 m n)
  have h₂ := (he' s).2.2 ((Φ₁.obj j).toFunctor.obj m) ((Φ₂.obj j).toFunctor.obj n)
  have h₃ := (he' s).1.1 ((Φ₁.map s).1.app m) ((Φ₂.map s).1.app n)
  have h₄ := (Ψ₃.map s).1.naturality (e j m n).hom
  have h₅ := (c''.functor.functor.map ((Ψ₁.map s).1.app ((Φ₁.obj j).toFunctor.obj m))).naturality
    ((Ψ₂.obj i).toFunctor.map ((Φ₂.map s).1.app n))
  simp only [Functor.map_comp, Category.assoc] at h₁ h₃
  change ((Ψ₃.obj i).toFunctor.map ((Φ₃.map s).1.app ((c.functor.functor.obj m).obj n)) ≫
      (Ψ₃.map s).1.app ((Φ₃.obj j).toFunctor.obj ((c.functor.functor.obj m).obj n))) ≫
      (Ψ₃.obj j).toFunctor.map (e j m n).hom ≫
        (e' j ((Φ₁.obj j).toFunctor.obj m) ((Φ₂.obj j).toFunctor.obj n)).hom =
    ((Ψ₃.obj i).toFunctor.map (e i m n).hom ≫
      (e' i ((Φ₁.obj i).toFunctor.obj m) ((Φ₂.obj i).toFunctor.obj n)).hom) ≫
        (c''.functor.functor.map ((Ψ₁.obj i).toFunctor.map ((Φ₁.map s).1.app m) ≫
          (Ψ₁.map s).1.app ((Φ₁.obj j).toFunctor.obj m))).app
            ((Ψ₂.obj i).toFunctor.obj ((Φ₂.obj i).toFunctor.obj n)) ≫
          (c''.functor.functor.obj ((Ψ₁.obj j).toFunctor.obj ((Φ₁.obj j).toFunctor.obj m))).map
            ((Ψ₂.obj i).toFunctor.map ((Φ₂.map s).1.app n) ≫
              (Ψ₂.map s).1.app ((Φ₂.obj j).toFunctor.obj n))
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [← reassoc_of% h₄, reassoc_of% h₁, h₂, reassoc_of% h₃, reassoc_of% h₅]

/-- Of four diagrams, two in each factor, the composite does not depend on the order: composing
along the object `B` first, or one after the other first, gives isomorphic diagrams. -/
theorem nonempty_iso_stack {Ω : J ⥤ (P ⟶ P'')} (h : IsInducedDiagram c c' Φ₁ Φ₂ Φ₃)
    (h' : IsInducedDiagram c' c'' Ψ₁ Ψ₂ Ψ₃)
    (h'' : IsInducedDiagram c c'' (stack Φ₁ Ψ₁) (stack Φ₂ Ψ₂) Ω) :
    Nonempty (stack Φ₃ Ψ₃ ≅ Ω) :=
  nonempty_iso_of_isInducedDiagram (isInducedDiagram_stack h h') h''

/-- Let `T`, `T'` and `T''` be composition along the object `B`, as functors of two bimodule
functors. They respect composites, by an isomorphism natural in all four bimodule functors
`M ⟶ M' ⟶ M''` and `N ⟶ N' ⟶ N''`. -/
theorem exists_interchanger {T : (M ⟶ M') × (N ⟶ N') ⥤ (P ⟶ P')}
    {T' : (M' ⟶ M'') × (N' ⟶ N'') ⥤ (P' ⟶ P'')} {T'' : (M ⟶ M'') × (N ⟶ N'') ⥤ (P ⟶ P'')}
    (h : IsInducedDiagram c c' (fst _ _) (snd _ _) T)
    (h' : IsInducedDiagram c' c'' (fst _ _) (snd _ _) T')
    (h'' : IsInducedDiagram c c'' (fst _ _) (snd _ _) T'') :
    Nonempty (stack (fst ((M ⟶ M') × (N ⟶ N')) ((M' ⟶ M'') × (N' ⟶ N'')) ⋙ T) (snd _ _ ⋙ T') ≅
      (stack (fst _ _ ⋙ fst _ _) (snd _ _ ⋙ fst _ _)).prod'
        (stack (fst _ _ ⋙ snd _ _) (snd _ _ ⋙ snd _ _)) ⋙ T'') := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  obtain ⟨e'', he''⟩ := h''
  exact nonempty_iso_stack (c' := c') (c'' := c'') (Φ₁ := fst _ _ ⋙ fst _ _)
    (Φ₂ := fst _ _ ⋙ snd _ _) (Ψ₁ := snd _ _ ⋙ fst _ _) (Ψ₂ := snd _ _ ⋙ snd _ _)
    ⟨fun j => e j.1, fun s => he s.1⟩ ⟨fun j => e' j.2, fun s => he' s.2⟩
    ⟨fun j => e'' (j.1.1 ≫ j.2.1, j.1.2 ≫ j.2.2), fun s => he'' _⟩

/-- Composition along an object sends two identity functors to the identity. -/
theorem nonempty_iso_id {T : (M ⟶ M) × (N ⟶ N) ⥤ (P ⟶ P)}
    (h : IsInducedDiagram c c (fst _ _) (snd _ _) T) : Nonempty (T.obj (𝟙 M, 𝟙 N) ≅ 𝟙 P) := by
  obtain ⟨e, he⟩ := h
  exact IsInducedFunctor.nonempty_iso c.isRelativeDeligneProduct P.isFiniteAbelian.abelian
    P.leftAction_bilinear.1 P.rightAction_bilinear.1 P.leftAction_bilinear.1
    P.rightAction_bilinear.1 ⟨e (𝟙 M, 𝟙 N), (he (𝟙 _)).1⟩ ⟨_, c.isInducedIso_refl⟩

end Checks.Interchange
