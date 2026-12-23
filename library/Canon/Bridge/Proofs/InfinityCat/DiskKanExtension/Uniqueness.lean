/-
Uniqueness of families of symmetric monoidal left Kan extensions.
-/
import Canon.Bridge.Proofs.InfinityCat.DiskKanExtension.Parametrised
import Canon.HomologyTheories.Proofs.KanExtension.SectionColimit
import Canon.HomologyTheories.Proofs.Parametrised.Uniqueness

/-!
# Uniqueness of families of symmetric monoidal left Kan extensions

Over a coCartesian fibration `π : X ⟶ N(Fin_*)` with split slices on a property of vertices, two
families of symmetric monoidal functors with a parameter, each member a left Kan extension from
the vertices with the property at the objects over `⟨1⟩`, are equivalent over finite pointed sets
as soon as they are on these vertices: both are equivalent to one extension by colimits.

See more: Lurie, *Higher topos theory*, Proposition 4.3.2.15.

## Main results

* `InfinityCat.DiskKanExtension.areNaturallyEquivalentOver_of_restrict`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Rectification HomologyTheories
open Canon.RelativeExtension (slice)
open FactorizationHomology.Bridge (HasSectionColimit)

noncomputable section

namespace InfinityCat.DiskKanExtension

variable {X C V : SSet.{u + 1}} {π : X ⟶ NFin.{u + 1}} {P : X _⦋0⦌ → Prop}
  {q : V ⟶ NFin.{u + 1}}

/-- Two families of symmetric monoidal functors, left Kan extensions from the vertices with a
property at every parameter and object over `⟨1⟩`, are equivalent as soon as they are equivalent
on these vertices. -/
theorem areNaturallyEquivalentOver_of_restrict [hq : IsSymmetricMonoidal q] [Quasicategory C]
    (hπ : IsCoCartesianFibration π)
    (hP : ∀ (v : X _⦋0⦌) (f : NFin.{u + 1} _⦋1⦌), NFin.δ 1 f = π.app _ v → P v →
      ∃ e : X _⦋1⦌, X.δ 1 e = v ∧ π.app _ e = f ∧ IsCoCartesianEdge π e ∧ P (X.δ 0 e))
    {Q : SSet.{u + 1} → Prop} (hQ : (symmetricMonoidal hq).IsGoodShapes Q)
    (hQc : ∀ {K : SSet.{u + 1}}, Q K → ∀ a : K ⟶ (symmetricMonoidal hq).underlying,
      ∃ k z, ι₀ ≫ k = a ∧ IsColimitCylinder k z)
    (hsplit : ∀ x, ¬ P x → SplitsInto π P Q x)
    (hcyl : ∀ (x : X _⦋0⦌) (f : NFin.{u + 1} _⦋1⦌), NFin.δ 1 f = π.app _ x →
      NFin.δ 0 f = NFin.pt 1 → ∃ e : X _⦋1⦌, X.δ 1 e = x ∧ π.app _ e = f ∧
        IsCoCartesianEdge π e ∧ HasCofinalCylinder π P e)
    {G₁ G₂ : X ⊗ C ⟶ V} (hG₁ : G₁ ≫ q = fst X C ≫ π) (hG₂ : G₂ ≫ q = fst X C ≫ π)
    (h₁s : ∀ c, IsSymMonFunctor π q (atVertex c ≫ G₁))
    (h₂s : ∀ c, IsSymMonFunctor π q (atVertex c ≫ G₂))
    (h₁k : ∀ c x₀, IsLeftKanExtendedAt q π (X.fullSubcomplex_o P) (atVertex c ≫ G₁) x₀)
    (h₂k : ∀ c x₀, IsLeftKanExtendedAt q π (X.fullSubcomplex_o P) (atVertex c ≫ G₂) x₀)
    (α : AreNaturallyEquivalentOver q
      (((X ⊗ C).fullSubcomplex_o (prodVertices P C)).ι ≫ G₁)
      (((X ⊗ C).fullSubcomplex_o (prodVertices P C)).ι ≫ G₂)) :
    AreNaturallyEquivalentOver q G₁ G₂ := by
  have := hπ.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory X := quasicategory_of_innerFibration π
  have hin : InnerFibration q := hq.isCoCartesianFibration.1
  have : InnerFibration (show V ⟶ nerve FinPtd.{u + 1} from q) := hin
  have : Quasicategory V :=
    quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u + 1} from q)
  let W' := (X ⊗ C).fullSubcomplex_o (prodVertices P C)
  have hA : ∀ (c : C _⦋0⦌) (e : (X.fullSubcomplex_o P : SSet.{u + 1}) _⦋1⦌),
      IsCoCartesianEdge π e.1 → IsCoCartesianEdge q ((partAt P c ≫ W'.ι ≫ G₁).app _ e) :=
    fun c e he ↦ (h₁s c).2 e.1 he
  obtain ⟨l, hl, Φ, g, hΦ, hΦc, hgq, hg, hgA⟩ :=
    exists_parametrised_extension hq hπ hP hQ hQc hsplit (W'.ι ≫ G₁)
      (by rw [Category.assoc, hG₁]) hA
  have hgs : ∀ c, IsSymMonFunctor π q (atVertex c ≫ g ≫ elementsToTotal q) := fun c ↦ by
    refine isSymMonFunctor_atVertex_of_extension hΦc hg hq hπ hgq c (fun e he ↦ ?_) hcyl
    exact AreNaturallyEquivalentOver.isCoCartesianEdge hin
      (AreNaturallyEquivalentOver.precomp_of_quasicategory hgA.symm_of_nerve (partAt P c))
      (hA c e he)
  have hlG : AreNaturallyEquivalentOver q (W'.ι ≫ G₁) (l ≫ elementsToTotal q) :=
    hgA.symm_of_nerve.trans_of_nerve (areNaturallyEquivalentOver_restrict_extension hq hl Φ hΦ hg)
  have hT : ∀ x, ∃ m, π.app _ x = NFin.pt m ∧ ∀ i : Fin m, ∃ r : X _⦋1⦌,
      X.δ 1 r = x ∧ π.app _ r = (NFin.rho m i).edge ∧ IsCoCartesianEdge π r ∧
        π.app _ (X.δ 0 r) = NFin.pt 1 := fun x ↦ by
    obtain ⟨m, hm⟩ : ∃ m, π.app _ x = NFin.pt m :=
      ⟨(Canon.RelativeExtension.vertexObj (π ≫ toSegalNerve) x).card, ComposableArrows.ext₀ rfl⟩
    refine ⟨m, hm, fun i ↦ ?_⟩
    obtain ⟨r, h₁, h₂, h₃⟩ := hπ.2 x (NFin.rho m i).edge ((NFin.rho m i).src_eq.trans hm.symm)
    exact ⟨r, h₁, h₂, h₃, (SSet.δ_naturality_apply π 0 r).trans
      ((congrArg (NFin.δ 0) h₂).trans (NFin.rho m i).tgt_eq)⟩
  have hx : ∀ {F : X ⟶ V}, F ≫ q = π →
      (∀ x₀, IsLeftKanExtendedAt q π (X.fullSubcomplex_o P) F x₀) →
      ∀ (b : X ⟶ elements q)
        (hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = π),
        AreNaturallyEquivalentOver q (b ≫ elementsToTotal q) F →
          ∀ x, π.app _ x = NFin.pt 1 → ¬ P x → HasSectionColimit P b hb x :=
    fun hF hk b hb e x hx _ ↦ (isLeftKanExtendedAt_iff_hasSectionColimit b hb
      ⟨x, (vertex_mem_fibre_iff _ _ _).2 hx⟩
      (rightAnodyne_fibre_slicePart hπ (fun v ↦ isCoCartesianEdge_σ_zero hπ.1 v) hP)).1
        (IsLeftKanExtendedAt.of_areNaturallyEquivalentOver hF e.symm_of_nerve (hk _))
  have e₁ := areNaturallyEquivalentOver_extension hT hl Φ hΦ hΦc hg hgs hG₁ h₁s
    (fun c ↦ hx (h₁s c).1 (h₁k c)) hlG
  have e₂ := areNaturallyEquivalentOver_extension hT hl Φ hΦ hΦc hg hgs hG₂ h₂s
    (fun c ↦ hx (h₂s c).1 (h₂k c)) (α.symm_of_nerve.trans_of_nerve hlG)
  exact e₁.symm_of_nerve.trans_of_nerve e₂

end InfinityCat.DiskKanExtension
