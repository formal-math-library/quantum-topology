import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence.Extension
import Canon.Lemmas.ComplementaryLemmas.TriDiagram.Mate

/-!
# The functor of a factorization diagram exists

Let `Φ` satisfy the base-change condition, let admissible maps have right adjoints under `Φ`, and
let `E` be the extension of `Φ` to `adm ∩ co-adm`. Then the 2-cell that `E` attaches to a square
with defect in `adm ∩ co-adm` satisfies the Beck–Chevalley condition, and every factorization
diagram has a functor `s`.
-/

universe v u w w' w''

open CategoryTheory Limits Opposite Bicategory

namespace ComplementaryLemmas.TriDiagram

variable {C : Type u} [Category.{v} C] {T : AdmissibleTriple C} {K : CoAdmissibleClass T}
  {S : Type w} [Bicategory.{w', w''} S] {Φ : Corr K.coAdmTriple.toCorrespondenceClasses ⥤ᵖ S}

/-- Under the base-change condition, the 2-cell of a square with defect in `adm ∩ co-adm`, whose
vertical maps are admissible, satisfies the Beck–Chevalley condition. -/
theorem isBeckChevalley_squareCell (hΦ : K.BaseChangeCondition Φ) (E : K.AdmExtension Φ)
    {X X₀₀ X₁₁ X₁₀ P : C} {ε₀ : X ⟶ X₀₀} {γ₁ : X ⟶ X₁₁} {γ₀ : X₀₀ ⟶ X₁₀} {ε₁ : X₁₁ ⟶ X₁₀}
    {p : P ⟶ X₀₀} {q : P ⟶ X₁₁} (h : IsPullback p q γ₀ ε₁) (δ : X ⟶ P) (h₁ : δ ≫ p = ε₀)
    (h₂ : δ ≫ q = γ₁) (hδ : (T.adm ⊓ K.coAdm) δ) (hε₀ : K.coAdm ε₀) (hε₁ : K.coAdm ε₁)
    (hγ₀ : T.adm γ₀) (hγ₁ : T.adm γ₁) (hq : T.adm q)
    [IsLeftAdjoint ((Corr.restrictVert Φ).map (T.vert.locHom q (T.adm_le_vert _ hq)))] :
    IsBeckChevalley (E.squareCell h δ h₁ h₂ hδ hε₀ hε₁ (T.adm_le_vert _ hγ₀)
      (T.adm_le_vert _ hγ₁)) := by
  intro r₁ r₂ adj₁ adj₂
  have hp : K.coAdm p :=
    (K.coAdm_isStableUnderBaseChangeAgainst.isStableUnderBaseChangeAlong _
      (T.adm_le_vert _ hγ₀)).of_isPullback h.flip hε₁
  exact isIso_mateEquiv_counit adj₁ (getRightAdjoint
    ((Corr.restrictVert Φ).map (T.vert.locHom q (T.adm_le_vert _ hq)))).adj (E.adj δ hδ) adj₂ _ _
      (hΦ h hp hε₁ hγ₀ hq _ _ adj₁ _)

/-- Under the base-change condition, the 2-cell that the extension `E` attaches to a commutative
square with admissible vertical maps satisfies the Beck–Chevalley condition. -/
theorem isBeckChevalley_defectCell (hΦ : K.BaseChangeCondition Φ)
    (hadj : ∀ {X Y : C} (f : X ⟶ Y) (hf : T.adm f),
      IsLeftAdjoint ((Corr.restrictVert Φ).map (T.vert.locHom f (T.adm_le_vert _ hf))))
    (E : K.AdmExtension Φ) {X X₀₀ X₁₁ X₁₀ : C} {ε₀ : X ⟶ X₀₀} {γ₁ : X ⟶ X₁₁} {γ₀ : X₀₀ ⟶ X₁₀}
    {ε₁ : X₁₁ ⟶ X₁₀} (sq : CommSq ε₀ γ₁ γ₀ ε₁) (hε₀ : K.coAdm ε₀) (hε₁ : K.coAdm ε₁)
    (hγ₀ : T.adm γ₀) (hγ₁ : T.adm γ₁)
    (hδ : T.DefectIn (T.adm ⊓ K.coAdm) sq (T.adm_le_vert _ hγ₀) (K.coAdm_le_horiz _ hε₁)) :
    IsBeckChevalley (E.defectCell sq hε₀ hε₁ (T.adm_le_vert _ hγ₀) (T.adm_le_vert _ hγ₁) hδ) := by
  have := hasPullback_ofHasPullbacksAgainst (P := T.horiz) (P' := T.vert)
    (K.coAdm_le_horiz _ hε₁) (T.adm_le_vert _ hγ₀)
  have := hasPullback_symmetry ε₁ γ₀
  have hq : T.adm (pullback.snd γ₀ ε₁) :=
    (T.adm_isStableUnderBaseChangeAgainst_horiz.isStableUnderBaseChangeAlong ε₁
      (K.coAdm_le_horiz _ hε₁)).of_isPullback (IsPullback.of_hasPullback γ₀ ε₁) hγ₀
  have := hadj _ hq
  exact isBeckChevalley_squareCell hΦ E _ _ _ _ hδ hε₀ hε₁ hγ₀ hγ₁ hq

/-- Every diagram has a functor `s`, when `Φ` satisfies the base-change condition and the admissible
maps have right adjoints. -/
theorem nonempty_triDiagramFunctor (hΦ : K.BaseChangeCondition Φ)
    (hadj : ∀ {X Y : C} (f : X ⟶ Y) (hf : T.adm f),
      IsLeftAdjoint ((Corr.restrictVert Φ).map (T.vert.locHom f (T.adm_le_vert _ hf))))
    (E : K.AdmExtension Φ) {l m n : ℕ} {c : CoAdmissibleClass.TriShape l m n ⥤ C}
    (hc : K.IsTriDiagram c) : Nonempty (CoAdmissibleClass.TriDiagramFunctor E c hc) := by
  have hadj' {x y : CoAdmissibleClass.TriShape l m n} (a : x ⟶ y) (h : x.2 = y.2) :=
    hadj _ (hc.adm_mem a (Prod.ext_iff.1 h).1 (Prod.ext_iff.1 h).2)
  exact ⟨{
    shriek := fun a h => (hadj' a h).nonempty.some.right
    adj := fun a h => (hadj' a h).nonempty.some.adj
    isIso_mate := fun a b b' a' ha hb hb' ha' w =>
      isBeckChevalley_defectCell hΦ hadj E _ _ _
        (hc.adm_mem b' (Prod.ext_iff.1 hb').1 (Prod.ext_iff.1 hb').2)
        (hc.adm_mem b (Prod.ext_iff.1 hb).1 (Prod.ext_iff.1 hb).2) _ _ _ _ _ }⟩

end ComplementaryLemmas.TriDiagram
