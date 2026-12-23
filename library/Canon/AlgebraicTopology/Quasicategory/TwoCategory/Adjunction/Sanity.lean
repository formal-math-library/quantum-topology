import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Adjunction
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialNerve
import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat

universe v u

open CategoryTheory Bicategory

namespace SSet.QCat

/-- The identity functor of an ∞-category is adjoint to itself, with the identity
2-cells as unit and co-unit. -/
theorem adjunction_id_unit_counit (X : SSet.QCat.{u}) :
    ∃ adj : Bicategory.Adjunction (𝟙 X) (𝟙 X),
      adj.unit = eqToHom (Bicategory.Strict.id_comp (𝟙 X)).symm ∧
        adj.counit = eqToHom (Bicategory.Strict.id_comp (𝟙 X)) :=
  ⟨Bicategory.Adjunction.id X, by simp [Bicategory.Adjunction.id, Strict.rightUnitor_eqToIso],
    by simp [Bicategory.Adjunction.id, Strict.rightUnitor_eqToIso]⟩

/-- Degenerate case: the map from the empty ∞-category to the point `Δ[0]` is not a left adjoint,
since there is no 1-morphism `Δ[0] ⟶ ∅` back. -/
theorem not_isLeftAdjoint_toPoint_empty :
    ¬ Bicategory.IsLeftAdjoint
      (SSet.QCat.toPoint ⟨nerve (Discrete PEmpty.{u + 1}), inferInstance⟩) := by
  rintro ⟨⟨⟨g, -⟩⟩⟩
  exact ((g.hom.app (Opposite.op (SimplexCategory.mk 0))
    (SSet.stdSimplex.obj₀Equiv.symm 0)).obj 0).as.elim

end SSet.QCat

/-- Test of the right-adjoint variant: in the 2-category `Cat`, a functor admits a left adjoint
as a 1-morphism exactly when it admits one as a functor. -/
theorem CategoryTheory.Functor.isRightAdjoint_toCatHom_iff {C D : Type u} [Category.{v} C]
    [Category.{v} D] (G : D ⥤ C) : Bicategory.IsRightAdjoint G.toCatHom ↔ G.IsRightAdjoint := by
  constructor
  · rintro ⟨⟨L, adj⟩⟩
    exact ⟨L.toFunctor, ⟨Adjunction.ofCat adj⟩⟩
  · rintro ⟨F, ⟨adj⟩⟩
    exact Bicategory.IsRightAdjoint.mk adj.toCat

namespace CategoryTheory.SimplicialCategory

/-- The carrier admits a standard (∞,2)-category: the simplicial thickening of a linear order, whose
Hom-simplicial sets are nerves of categories of paths (quasicategories, not Kan complexes). -/
theorem simplicialThickening_isQuasicategoricallyEnriched (J : Type u) [LinearOrder J] :
    IsQuasicategoricallyEnriched (SimplicialThickening J) :=
  ⟨fun i j => (inferInstance : SSet.Quasicategory (nerve (i ⟶ j)))⟩

/-- A mate along identity squares with one and the same adjunction is invertible. -/
private lemma isIso_mate_of_eq_id {B : Type*} [Bicategory B] [Bicategory.Strict B] {a b : B}
    {l : a ⟶ b} {r : b ⟶ a}
    (adj : Bicategory.Adjunction l r) (g : a ⟶ a) (h : b ⟶ b) (hg : g = 𝟙 a) (hh : h = 𝟙 b)
    (e : r ≫ g = h ≫ r) : IsIso ((Bicategory.mateEquiv adj adj).symm (eqToHom e)) := by
  subst hg hh
  have : eqToHom e = (ρ_ r).hom ≫ (λ_ r).inv := by
    simp [Strict.rightUnitor_eqToIso, Strict.leftUnitor_eqToIso]
  rw [this, ← Bicategory.mateEquiv_leftUnitor_hom_rightUnitor_inv adj, Equiv.symm_apply_apply]
  infer_instance

/-- Invertibility of the mate does not depend on the chosen left adjoints. -/
private lemma isIso_mate_of_isIso {B : Type*} [Bicategory B] {a b c d : B} {g : a ⟶ c}
    {h : b ⟶ d} {l₁ l₁' : a ⟶ b} {r₁ : b ⟶ a} {l₂ l₂' : c ⟶ d} {r₂ : d ⟶ c}
    (adj₁ : Bicategory.Adjunction l₁ r₁) (adj₁' : Bicategory.Adjunction l₁' r₁)
    (adj₂ : Bicategory.Adjunction l₂ r₂) (adj₂' : Bicategory.Adjunction l₂' r₂)
    (σ : r₁ ≫ g ⟶ h ≫ r₂) [IsIso ((Bicategory.mateEquiv adj₁ adj₂).symm σ)] :
    IsIso ((Bicategory.mateEquiv adj₁' adj₂').symm σ) := by
  have h₁ : (Bicategory.mateEquiv adj₁ adj₂').symm σ =
      Bicategory.leftAdjointSquareConjugate.vcomp ((Bicategory.mateEquiv adj₁ adj₂).symm σ)
        ((Bicategory.conjugateEquiv adj₂ adj₂').symm (𝟙 r₂)) := by
    rw [Equiv.symm_apply_eq, Bicategory.mateEquiv_conjugateEquiv_vcomp adj₁ adj₂ adj₂',
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    simp [Bicategory.rightAdjointSquareConjugate.vcomp]
  have h₂ : (Bicategory.mateEquiv adj₁' adj₂').symm σ =
      Bicategory.leftAdjointConjugateSquare.vcomp
        ((Bicategory.conjugateEquiv adj₁' adj₁).symm (𝟙 r₁))
        ((Bicategory.mateEquiv adj₁ adj₂').symm σ) := by
    rw [Equiv.symm_apply_eq, Bicategory.conjugateEquiv_mateEquiv_vcomp adj₁' adj₁ adj₂',
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    simp [Bicategory.rightAdjointConjugateSquare.vcomp]
  rw [h₂, h₁]
  simp only [Bicategory.leftAdjointConjugateSquare.vcomp,
    Bicategory.leftAdjointSquareConjugate.vcomp]
  infer_instance

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  [IsQuasicategoricallyEnriched C]

/-- `(– ∘ 𝟙 s)` is the identity functor. -/
private lemma precomp_id (s t : C) : precomp (𝟙 s) t = 𝟙 (homQCat s t) :=
  ObjectProperty.hom_ext _ (eHomWhiskerRight_id SSet s t)

/-- Degenerate case `β = 𝟙 s`: the Beck–Chevalley condition relative to an identity says exactly
that `(α ∘ –)` on `Maps_T(s, –)` admits a left adjoint. -/
theorem isBeckChevalley_id_iff {t₀ t₁ : C} (α : t₀ ⟶ t₁) (s : C) :
    IsBeckChevalley α (𝟙 s) ↔ Bicategory.IsRightAdjoint (postcomp s α) := by
  constructor
  · rintro ⟨L₁, -, adj₁, -, -⟩
    exact Bicategory.IsRightAdjoint.mk adj₁
  · intro _
    exact ⟨_, _, Bicategory.Adjunction.ofIsRightAdjoint _,
      Bicategory.Adjunction.ofIsRightAdjoint _,
      isIso_mate_of_eq_id _ _ _ (precomp_id s t₁) (precomp_id s t₀)
        (postcomp_comp_precomp α (𝟙 s))⟩

/-- Well-definedness: if `α` satisfies the Beck–Chevalley condition relative to `β`, then the
mate is invertible for every choice of left adjoints `(α ∘ –)_L`. -/
theorem IsBeckChevalley.isIso_mate {t₀ t₁ : C} {α : t₀ ⟶ t₁} {s₀ s₁ : C} {β : s₀ ⟶ s₁}
    (hαβ : IsBeckChevalley α β) {L₁ : homQCat s₁ t₁ ⟶ homQCat s₁ t₀}
    {L₀ : homQCat s₀ t₁ ⟶ homQCat s₀ t₀} (adj₁ : Bicategory.Adjunction L₁ (postcomp s₁ α))
    (adj₀ : Bicategory.Adjunction L₀ (postcomp s₀ α)) :
    IsIso ((Bicategory.mateEquiv adj₁ adj₀).symm (eqToHom (postcomp_comp_precomp α β))) := by
  obtain ⟨M₁, M₀, bdj₁, bdj₀, hiso⟩ := hαβ
  have : IsIso ((Bicategory.mateEquiv bdj₁ bdj₀).symm (eqToHom (postcomp_comp_precomp α β))) :=
    hiso
  exact isIso_mate_of_isIso bdj₁ adj₁ bdj₀ adj₀ _

omit [IsQuasicategoricallyEnriched C] in
/-- Every right adjoint 1-morphism of `T^{ordn}` lies in `D`. -/
theorem admitsLeftAdjoint_of_adjunction {s t : C} {l : t ⟶ s} {r : s ⟶ t}
    (adj : Bicategory.Adjunction (B := HomotopyBicategory.{v} C) (a := t) (b := s) l r) :
    admitsLeftAdjoint C r :=
  Bicategory.IsRightAdjoint.mk adj

omit [IsQuasicategoricallyEnriched C] in
/-- `D` (the 1-morphisms that admit a left adjoint) is a subcategory: it contains the
identities and is closed under composition. -/
theorem admitsLeftAdjoint_isMultiplicative : (admitsLeftAdjoint C).IsMultiplicative where
  id_mem X :=
    Bicategory.IsRightAdjoint.mk (Bicategory.Adjunction.id (B := HomotopyBicategory.{v} C) X)
  comp_mem f g hf hg := by
    obtain ⟨⟨⟨lf, adjf⟩⟩⟩ := hf
    obtain ⟨⟨⟨lg, adjg⟩⟩⟩ := hg
    exact Bicategory.IsRightAdjoint.mk (adjg.comp adjf)

/-- Degenerate case: in `𝔠[Δ¹]`, the simplicial thickening of `[1] = Fin 2`, the edge `0 ⟶ 1` is
not in `D`: a left adjoint would be a 1-morphism `1 ⟶ 0`, and `Hom(1, 0)` is empty. -/
theorem not_admitsLeftAdjoint_simplicialThickening_fin_two :
    ¬ admitsLeftAdjoint (SimplicialThickening (Fin 2))
      ({ I := {0, 1} } : SimplicialThickening.Path (0 : Fin 2) 1) := by
  rintro ⟨⟨⟨l, -⟩⟩⟩
  exact absurd (SimplicialThickening.Path.le (J := Fin 2) (i := 1) (j := 0) l) (by decide)

end CategoryTheory.SimplicialCategory

namespace SSet.QCat

/-- The (∞,2)-category `1-Cat` of (∞,1)-categories: `SSet.QCat` with the internal Homs `B^A`
(the existing instance of `Canon.AlgebraicTopology.Quasicategory.Cosmos.Basic`), the source's own
`T = 1-Cat`. -/
theorem isQuasicategoricallyEnriched :
    SimplicialCategory.IsQuasicategoricallyEnriched SSet.QCat.{u} :=
  inferInstance

end SSet.QCat

