import Canon.Bridge.Proofs.InfinityCat.ExtensionOverNerve
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.RelativeLocalization.Comparison
import Canon.Lemmas.InfinityCat.SegalConservative

/-!
# Symmetric monoidal functors out of a symmetric monoidal localization

Let `l` be a map over the nerve of a category that is a localization and keeps coCartesian
edges.  A map out of its target keeps coCartesian edges as soon as its composite with `l` does,
up to natural equivalence over the base, and such maps are determined over the base by their
composites with `l`.  So a symmetric monoidal functor that inverts the class of a symmetric
monoidal localization extends along it to a symmetric monoidal functor, uniquely over pointed
finite sets.

## Main results

* `InfinityCat.isCoCartesianEdge_app_of_isLocalizationAt`
* `InfinityCat.areNaturallyEquivalentOver_of_comp_localization`
* `InfinityCat.exists_symMonFunctor_extension`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

noncomputable section

namespace InfinityCat

variable {X L V : SSet.{u}} {C : Type u} [Category.{0} C]

/-- The image of an edge out of an essential image is coCartesian when, along a map that keeps
coCartesian edges, the composite is. -/
theorem isCoCartesianEdge_app_of_isLocalizationAt [Quasicategory X] [Quasicategory L]
    {W : X _⦋1⦌ → Prop} {l : X ⟶ L} (hloc : IsLocalizationAt W l) {pX : X ⟶ nerve C}
    {p : L ⟶ nerve C} {q : V ⟶ nerve C} (hX : IsCoCartesianFibration pX) (hl : l ≫ p = pX)
    (hlc : ∀ e, IsCoCartesianEdge pX e → IsCoCartesianEdge p (l.app _ e))
    (hq : IsCoCartesianFibration q) {φ : L ⟶ V} {h : X ⟶ V}
    (hne : AreNaturallyEquivalentOver q (l ≫ φ) h)
    (hhc : ∀ e, IsCoCartesianEdge pX e → IsCoCartesianEdge q (h.app _ e))
    {e : L _⦋1⦌} (he : IsCoCartesianEdge p e) : IsCoCartesianEdge q (φ.app _ e) := by
  have hqi : InnerFibration q := hq.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  have hp : InnerFibration p := innerFibration_of_quasicategory_nerve p
  obtain ⟨x, ⟨i⟩⟩ := exists_vertexIso_of_isLocalizationAt hloc (L.δ 1 e)
  obtain ⟨g, hg⟩ := exists_isInvertibleEdge_of_iso i
  obtain ⟨⟨g', r', ⟨c⟩, ⟨c'⟩⟩⟩ : Nonempty (IsInvertibleEdge g) := ⟨hg⟩
  have hgi : L.IsInvertibleEdge g.edge := isInvertibleEdge_of_left_right g c c'
  obtain ⟨a₀, a₁, a₂, f₁, f₂, hb⟩ : ∃ (a₀ a₁ a₂ : C) (f₁ : a₀ ⟶ a₁) (f₂ : a₁ ⟶ a₂),
      p.app _ g.edge = ComposableArrows.mk₁ f₁ ∧ p.app _ e = ComposableArrows.mk₁ f₂ := by
    refine ⟨_, _, _, nerve.homEquiv (g.map p), nerve.homEquiv ((Edge.mk' e).map p),
      app_eq_mk₁_homEquiv p g, app_eq_mk₁_homEquiv p (Edge.mk' e)⟩
  obtain ⟨t, ht₂, ht₀, ht⟩ := exists_two_simplex_of_innerFibration hp g.edge e g.tgt_eq
    (ComposableArrows.mk₂ f₁ f₂) ((nerve.δ₂_mk₂_eq f₁ f₂).trans hb.1.symm)
    ((nerve.δ₀_mk₂_eq f₁ f₂).trans hb.2.symm)
  have hgc : IsCoCartesianEdge p g.edge := isCoCartesianEdge_of_isInvertibleEdge hp g hgi
  have hlong : IsCoCartesianEdge p (L.δ 1 t) :=
    IsCoCartesianEdge.long_of_triangle hp t (ht₂.symm ▸ hgc) (ht₀.symm ▸ he)
  have hsrc : L.δ 1 (L.δ 1 t) = l.app _ x := by
    rw [← g.src_eq, ← ht₂]
    exact SSet.δ_comp_δ_self_apply (S := L) (i := 1) t
  -- a coCartesian edge out of `x` over the long edge
  obtain ⟨b, hb₁, hb₀, hbc⟩ := hX.2 x (p.app _ (L.δ 1 t)) (by
    rw [← hl]
    exact (δ_naturality_apply p 1 _).symm.trans (congrArg (p.app _) hsrc))
  let el : Edge (l.app _ x) (L.δ 0 (L.δ 1 t)) := Edge.mk (L.δ 1 t) hsrc rfl
  let el₁ : Edge (l.app _ x) (L.δ 0 (l.app _ b)) :=
    Edge.mk (l.app _ b) ((δ_naturality_apply l 1 b).symm.trans (congrArg (l.app _) hb₁)) rfl
  obtain ⟨hy, s, -, hcomp, hs⟩ := (hlc b hbc).exists_comparison (e := el₁) (e₁ := el) hlong
    ((congrArg (fun ψ : X ⟶ nerve C => ψ.app _ b) hl).trans hb₀)
  have hsi : L.IsInvertibleEdge s.edge := (SSet.isInvertibleEdge_iff_isIso_homMk s).2 hs
  obtain ⟨d⟩ := (TwoCells.nonempty_compStruct_iff el₁ s el).2 hcomp
  -- its image under `φ` is coCartesian
  have hφb : IsCoCartesianEdge q (φ.app _ (l.app _ b)) :=
    (CatTransfer.isCoCartesianEdge_app_iff hq hne b).2 (hhc b hbc)
  have hφs : IsCoCartesianEdge q (φ.app _ s.edge) :=
    isCoCartesianEdge_of_isInvertibleEdge hqi (s.map φ)
      (LocalizationExistence.isInvertibleEdge_app φ hsi)
  have hφlong : IsCoCartesianEdge q (φ.app _ (L.δ 1 t)) := by
    have h := IsCoCartesianEdge.long_of_triangle hqi (φ.app _ d.simplex)
      (by rw [← δ_naturality_apply, d.d₂]; exact hφb)
      (by rw [← δ_naturality_apply, d.d₀]; exact hφs)
    rwa [← δ_naturality_apply, d.d₁] at h
  have h := IsCoCartesianEdge.second_of_triangle hqi (φ.app _ t)
    (by
      rw [← δ_naturality_apply, ht₂]
      exact isCoCartesianEdge_of_isInvertibleEdge hqi (g.map φ)
        (LocalizationExistence.isInvertibleEdge_app φ hgi))
    (by rw [← δ_naturality_apply]; exact hφlong)
  rwa [← δ_naturality_apply, ht₀] at h

/-- Maps over the nerve of a category out of a localization that agree over it after the
localization agree over it. -/
theorem areNaturallyEquivalentOver_of_comp_localization [Quasicategory V] {W : X _⦋1⦌ → Prop}
    {l : X ⟶ L} (hloc : IsLocalizationAt W l) {p : L ⟶ nerve C} {q : V ⟶ nerve C}
    (hq : IsCoCartesianFibration q) {φ φ' : L ⟶ V} (hφ : φ ≫ q = p) (hφ' : φ' ≫ q = p)
    (hne : AreNaturallyEquivalentOver q (l ≫ φ) (l ≫ φ')) :
    AreNaturallyEquivalentOver q φ φ' := by
  have hqi := hq.1
  obtain ⟨α, α₀, α₁, hαq, hα⟩ := hne.exists_invertibleTransformation
  obtain ⟨γ, γ₀, γ₁, hγq, hγ⟩ := exists_transformation_over hloc q hasRigidTransformations_nerve
    hφ hφ' α α₀ α₁ (by rw [hαq, Category.assoc, hφ]) hα
  exact areNaturallyEquivalentOver_of_transformation γ γ₀ γ₁ (by rw [hγq, hφ]) hγ

/-- **A symmetric monoidal functor that inverts the class of a symmetric monoidal localization
extends along it to a symmetric monoidal functor.** -/
theorem exists_symMonFunctor_extension {X L V : SSet.{u}} [Quasicategory X] [Quasicategory L]
    [Quasicategory V] {W : X _⦋1⦌ → Prop} {l : X ⟶ L} (hloc : IsLocalizationAt W l)
    {pX : X ⟶ NFin.{u}} {p : L ⟶ NFin.{u}} {q : V ⟶ NFin.{u}}
    (hX : IsCoCartesianFibration pX) (hl : IsSymMonFunctor pX p l)
    (hq : IsCoCartesianFibration q) {h : X ⟶ V} (hh : IsSymMonFunctor pX q h)
    (hW : LocalizationExistence.InvertsEdges W h) :
    ∃ φ : L ⟶ V, IsSymMonFunctor p q φ ∧ AreNaturallyEquivalentOver q (l ≫ φ) h := by
  obtain ⟨φ, hφ, hne⟩ := exists_extension_over_nerve (C := FinPtd.{u}) hloc hq p h
    (hh.1.trans hl.1.symm) hW
  exact ⟨φ, ⟨hφ, fun e he => isCoCartesianEdge_app_of_isLocalizationAt (C := FinPtd.{u}) hloc hX
    hl.1 hl.2 hq hne hh.2 he⟩, hne⟩

end InfinityCat
