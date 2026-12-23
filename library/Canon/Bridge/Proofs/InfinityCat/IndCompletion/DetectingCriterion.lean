import Canon.Bridge.Proofs.InfinityCat.IndCompletion.FullyFaithfulTransport
import Canon.Bridge.Proofs.InfinityCat.Equivalence.FullyFaithful
import Canon.InfinityCat.IndCompletionPredicate
import Canon.Lemmas.FoundationalLemmas.FullyFaithful.MapSpaceComparison
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.PresentableGenerators.Generators
import Canon.Lemmas.InfinityCat.Proofs.StableGeneration

/-!
# Compact values that detect invertible edges exhibit an Ind-completion

Let `f : C ⟶ A` be fully faithful with compact values, `C` have finite colimits that `f`
preserves, and let the values of a small skeleton of `C` detect invertible edges of the
cocomplete `A`.  Finite diagrams of values come from `C`, so these values are closed under finite
colimits up to equivalence and every object of `A` is a filtered colimit of them: `f` exhibits an
Ind-completion.

See more: Lurie, *Higher topos theory*, Proposition 5.3.5.11.

## Main results

* `InfinityCat.exists_isEquivalence_lift`: the full subcategory of values.
* `InfinityCat.exists_isColimitCocone_of_isFullyFaithful`: colimits of diagrams of values.
* `InfinityCat.isIndCompletion_of_detecting`: the criterion.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Cardinal

namespace InfinityCat

open MapEdge (cls mapVertex)

variable {C A : SSet.{u}} [Quasicategory C] [Quasicategory A] {f : C ⟶ A} {N : SSet.{u}}

/-- A fully faithful functor lands in an equivalence in the full subcategory on the objects
equivalent to its values. -/
theorem exists_isEquivalence_lift (hf : IsFullyFaithful f) :
    ∃ g : C ⟶ (fullSubcomplex A {d | ∃ (c : C _⦋0⦌) (e : Edge (f.app _ c) d), IsInvertibleEdge e} :
        SSet.{u}),
      g ≫ (fullSubcomplex A {d | ∃ (c : C _⦋0⦌) (e : Edge (f.app _ c) d),
        IsInvertibleEdge e}).ι = f ∧ IsEquivalence g := by
  let Q : Set (A _⦋0⦌) := {d | ∃ (c : C _⦋0⦌) (e : Edge (f.app _ c) d), IsInvertibleEdge e}
  have hQ := isFullInclusion_infinityCat_fullSubcomplex (X := A) Q
  have := quasicategory_fullSubcomplex Q
  have hfQ : ∀ a, f.app _ a ∈ Q := fun a => ⟨a, Edge.id _, isInvertibleEdge_id _⟩
  let g : C ⟶ (fullSubcomplex A Q : SSet.{u}) :=
    Subcomplex.lift f (range_le_fullSubcomplex f hfQ)
  have hg : g ≫ (fullSubcomplex A Q).ι = f := Subcomplex.lift_ι _ _
  refine ⟨g, hg, ?_⟩
  refine isEquivalence_of_isFullyFaithful_of_essSurj
    (isFullyFaithful_of_fullInclusion hQ (hg.symm ▸ hf)) fun d => ?_
  obtain ⟨c, e, he⟩ := (vertex_mem_fullSubcomplex_iff _).1 d.2
  let e' : Edge (g.app _ c) d := Edge.mk
    ⟨e.edge, mem_fullSubcomplex_of_edge e (hfQ c) ⟨c, e, he⟩⟩ (Subtype.ext e.src_eq)
    (Subtype.ext e.tgt_eq)
  exact ⟨c, e', isInvertibleEdge_of_edge_eq
    (f := Edge.mk' (X := (fullSubcomplex A Q : SSet.{u})) e'.edge) rfl
    (isInvertibleEdge_fullSubcomplex _ (isInvertibleEdge_of_edge_eq (f := e) rfl he))⟩

/-- A diagram of objects equivalent to values of a fully faithful functor has a colimit equivalent
to a value, if the source has colimits of its shape and the functor preserves them. -/
theorem exists_isColimitCocone_of_isFullyFaithful (hf : IsFullyFaithful f)
    (hN : HasColimitsOfShape N A) (hC : HasColimitsOfShape N C)
    (hpres : PreservesColimitsOfShape N f) (p : N ⟶ A)
    (hp : ∀ k, ∃ (c : C _⦋0⦌) (e : Edge (f.app _ c) (p.app _ k)), IsInvertibleEdge e) :
    ∃ (h : N ⊗ Δ[1] ⟶ A) (x : A _⦋0⦌) (c : C _⦋0⦌), ι₀ ≫ h = p ∧ IsColimitCocone h x ∧
      Nonempty (Truncated.HomotopyCategory.mk (V := (truncation 2).obj A) x ≅
        Truncated.HomotopyCategory.mk (f.app _ c)) := by
  let Q : Set (A _⦋0⦌) := {d | ∃ (c : C _⦋0⦌) (e : Edge (f.app _ c) d), IsInvertibleEdge e}
  have := quasicategory_fullSubcomplex (X := A) Q
  obtain ⟨g, hg, -, -, G, -, hG⟩ := exists_isEquivalence_lift hf
  let p₀ : N ⟶ (fullSubcomplex A Q : SSet.{u}) :=
    Subcomplex.lift p (range_le_fullSubcomplex p hp)
  obtain ⟨h', c, h'₀, hh'⟩ := hC (p₀ ≫ G)
  obtain ⟨h, x, h₀, hh⟩ := hN p
  obtain ⟨H, H₀, H₁, hH⟩ := (hG.comp_left p₀).comp_right (fullSubcomplex A Q).ι
  have H₀' : ι₀ ≫ H = (p₀ ≫ G) ≫ f := by
    rw [H₀, Category.assoc, Category.assoc, hg, Category.assoc]
  have H₁' : ι₁ ≫ H = p := by
    rw [H₁, Category.comp_id]
    exact Subcomplex.lift_ι _ _
  have := MapEdge.isIso_cls H H₀' H₁' hH
  refine ⟨h, x, c, h₀, hh, ?_⟩
  obtain ⟨i⟩ := (hpres h' c hh').nonempty_iso_of_isIso hh
    (show ι₀ ≫ h' ≫ f = (p₀ ≫ G) ≫ f by rw [← Category.assoc, h'₀]) h₀ (asIso (cls H H₀' H₁'))
  exact ⟨i.symm⟩

/-- **Compact values that detect invertible edges exhibit an Ind-completion.** -/
theorem isIndCompletion_of_detecting (hA : ∀ K : SSet.{u}, (∀ d, Small.{w} (K.obj d)) →
      HasColimitsOfShape K A) (hfill : HasSmallFillers.{w} A) (hf : IsFullyFaithful f)
    (hcpt : ∀ a, SSet.IsCardinalCompact.{w} ℵ₀ (f.app _ a))
    (T : Set (C _⦋0⦌)) [Small.{w} T]
    (hT : ∀ a, ∃ t ∈ T, Nonempty (Truncated.HomotopyCategory.mk (V := (truncation 2).obj A)
      (f.app _ a) ≅ Truncated.HomotopyCategory.mk (f.app _ t)))
    (hC : ∀ N : SSet.{u}, HasCardinalLT (Σ n, N.nonDegenerate n) (ℵ₀ : Cardinal.{w}) →
      HasColimitsOfShape N C)
    (hpres : ∀ N : SSet.{u}, HasCardinalLT (Σ n, N.nonDegenerate n) (ℵ₀ : Cardinal.{w}) →
      PreservesColimitsOfShape N f)
    (hdet : DetectsInvertible (f.app (op ⦋0⦌) '' T)) :
    IsIndCompletion.{w} f := by
  refine ⟨inferInstance, inferInstance, fun K hK p _ => ?_, hf.toQuasicategory, hcpt,
    fun P hP hcl x => ?_⟩
  · obtain ⟨h, x, h₀, hh⟩ := hA K hK p
    obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := p) h x h₀ hh.1
    rw [← hc, ← ha] at hh
    exact ⟨c, hh.sset⟩
  · have hclosed : ∀ N : SSet.{u}, HasCardinalLT (Σ n, N.nonDegenerate n) (ℵ₀ : Cardinal.{w}) →
        ∀ p : N ⟶ A, (∀ k, p.app _ k ∈ f.app (op ⦋0⦌) '' T) →
          ∃ (h : N ⊗ Δ[1] ⟶ A) (x : A _⦋0⦌), ι₀ ≫ h = p ∧ IsColimitCocone h x ∧
            x ∈ f.app (op ⦋0⦌) '' T := fun N hN p hp => by
      have := hN.small
      obtain ⟨h, y, c, h₀, hh, ⟨i⟩⟩ := exists_isColimitCocone_of_isFullyFaithful hf
        (hA N fun d => small_obj_of_hasCardinalLT hN d) (hC N hN) (hpres N hN) p fun k => by
          obtain ⟨t, -, ht⟩ := hp k
          exact ⟨t, (Edge.id _).ofEq rfl ht, isInvertibleEdge_of_edge_eq (f := Edge.id _) rfl
            (isInvertibleEdge_id _)⟩
      obtain ⟨t, ht, ⟨j⟩⟩ := hT c
      obtain ⟨a, ha⟩ := TwoCells.exists_homMk_eq (i ≪≫ j).hom
      obtain ⟨h', h'₀, h'₁, hcls⟩ := MapEdge.exists_cls_eq (cls h h₀ hh.choose ≫ constCls N a)
      exact ⟨h', _, h'₀, hh.of_cls_comp_constCls_eq h₀ hh.choose h'₀ h'₁ a
        ((isInvertibleEdge_iff_isIso_class a).2 (ha ▸ inferInstance)) hcls.symm,
        t, ht, rfl⟩
    obtain ⟨K, hK, h, hKf, hh, hk⟩ := exists_isColimitCocone_of_detecting
      Cardinal.isRegular_aleph0 hfill hA (f.app (op ⦋0⦌) '' T)
      (by rintro _ ⟨a, -, rfl⟩; exact hcpt a) hclosed hdet x
    obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h x rfl hh.1
    rw [← hc, ← ha] at hh
    refine ha ▸ hcl K hK _ c hKf hh.sset fun k => ?_
    obtain ⟨t, -, ht⟩ := hk k
    exact ht ▸ hP t

end InfinityCat
