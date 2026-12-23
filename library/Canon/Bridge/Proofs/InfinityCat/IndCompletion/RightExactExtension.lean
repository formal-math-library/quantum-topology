import Canon.Bridge.Proofs.InfinityCat.IndCompletion.DetectingCriterion
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.RightAdjoint
import Canon.Lemmas.InfinityCat.ColimitVertexMove
import Canon.Lemmas.InfinityCat.FullyFaithfulMapSpaces
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.Monadicity.SplitAbsolute

/-!
# Right adjoints of extensions of right exact functors

Let `j : C ⟶ D` exhibit an Ind-completion of an infinity-category with finite colimits that `j`
preserves and with a small set `S` of objects up to equivalence.  A finite diagram of values of
`j` has a colimit at a value, and a functor out of `D` whose restriction along `j` is right exact
preserves it.  So the filtered extension of a right exact functor has a right adjoint.

See more: Lurie, *Higher topos theory*, Proposition 5.5.1.9.

## Main results

* `InfinityCat.exists_isColimitCocone_values`: finite colimits of values.
* `InfinityCat.IsIndCompletion.exists_adjunction_of_isRightExact`: the right adjoint.
* `InfinityCat.IsIndCompletion.preservesSmallColimits_of_isRightExact`: such functors preserve
  small colimits.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open MapEdge (cls mapVertex)

variable {C D E : SSet.{u}} [Quasicategory C] [Quasicategory D] [Quasicategory E] {j : C ⟶ D}

/-- A finite diagram of values of a fully faithful right exact functor has a colimit at a value
from a given set of representatives, and a functor whose restriction to the source is right
exact preserves it. -/
theorem exists_isColimitCocone_values (hC : SSet.HasFiniteColimits C)
    (hj : SSet.Quasicategory.IsFullyFaithful j) (hjx : SSet.IsRightExact j) (S : Set (C _⦋0⦌))
    (hS : ∀ a, ∃ s ∈ S, ∃ e : Edge (j.app _ s) (j.app _ a), IsInvertibleEdge e) {F : D ⟶ E}
    (hF : SSet.IsRightExact (j ≫ F)) (N : SSet.{u}) [N.Finite] (p : N ⟶ D)
    (hp : ∀ k : N _⦋0⦌, p.app _ k ∈ j.app (op ⦋0⦌) '' S) :
    ∃ (h : N ⊗ Δ[1] ⟶ D) (x : D _⦋0⦌), ι₀ ≫ h = p ∧ IsColimitCocone h x ∧
      x ∈ j.app (op ⦋0⦌) '' S ∧ IsColimitCocone (h ≫ F) (F.app _ x) := by
  -- the diagram is equivalent to the image of a diagram in the source
  let Q : Set (D _⦋0⦌) := {d | ∃ (c : C _⦋0⦌) (e : Edge (j.app _ c) d), IsInvertibleEdge e}
  have hQ := isFullInclusion_infinityCat_fullSubcomplex (X := D) Q
  have := quasicategory_fullSubcomplex Q
  have hjQ : ∀ a, j.app _ a ∈ Q := fun a => ⟨a, Edge.id _, isInvertibleEdge_id _⟩
  obtain ⟨g, hg⟩ : ∃ g : C ⟶ (fullSubcomplex D Q : SSet.{u}), g ≫ (fullSubcomplex D Q).ι = j :=
    ⟨Subcomplex.lift j (range_le_fullSubcomplex j hjQ), Subcomplex.lift_ι _ _⟩
  have hgj : ∀ a : C _⦋0⦌, (g.app _ a).1 = j.app _ a := fun a =>
    congrArg (fun φ : C ⟶ D => φ.app _ a) hg
  have hgE : IsEquivalence g := by
    refine isEquivalence_of_isFullyFaithful_of_essSurj
      (isFullyFaithful_of_fullInclusion hQ (hg.symm ▸ isFullyFaithful_iff.2 hj)) fun d => ?_
    obtain ⟨c, e, he⟩ := (vertex_mem_fullSubcomplex_iff _).1 d.2
    let e' : Edge (g.app _ c) d := Edge.mk
      ⟨e.edge, mem_fullSubcomplex_of_edge e (hjQ c) ⟨c, e, he⟩⟩
      (Subtype.ext (e.src_eq.trans (hgj c).symm)) (Subtype.ext e.tgt_eq)
    exact ⟨c, e', isInvertibleEdge_of_edge_eq
      (f := Edge.mk' (X := (fullSubcomplex D Q : SSet.{u})) e'.edge) rfl
      (isInvertibleEdge_fullSubcomplex _ (isInvertibleEdge_of_edge_eq (f := e) rfl he))⟩
  obtain ⟨-, -, G, -, hG⟩ := hgE
  let p₀ : N ⟶ (fullSubcomplex D Q : SSet.{u}) :=
    Subcomplex.lift p (range_le_fullSubcomplex p fun k => by
      obtain ⟨t, -, ht⟩ := hp k
      exact ⟨t, (Edge.id _).ofEq rfl ht,
        isInvertibleEdge_of_edge_eq (f := Edge.id _) rfl (isInvertibleEdge_id _)⟩)
  have hq : AreNaturallyEquivalent ((p₀ ≫ G) ≫ j) p := by
    have h := (hG.comp_left p₀).comp_right (fullSubcomplex D Q).ι
    rwa [Category.comp_id, Category.assoc, Category.assoc, hg, ← Category.assoc,
      Subcomplex.lift_ι] at h
  -- its colimit, in the source and moved to the diagram
  obtain ⟨h₀, c, hh₀, hc⟩ := hasColimitsOfShape_of_hasFiniteColimits hC N (p₀ ≫ G)
  have hcj : IsColimitCocone (h₀ ≫ j) (j.app _ c) :=
    (isRightExact_iff_isColimitCocone j).1 hjx N _ _ hc
  have hcF : IsColimitCocone ((h₀ ≫ j) ≫ F) (F.app _ (j.app _ c)) := by
    rw [Category.assoc]
    exact (isRightExact_iff_isColimitCocone (j ≫ F)).1 hF N _ _ hc
  have hι : ι₀ ≫ h₀ ≫ j = (p₀ ≫ G) ≫ j := by rw [← Category.assoc, hh₀]
  obtain ⟨h₁, x, hh₁, hx, hxF⟩ := hcj.exists_of_areNaturallyEquivalent (hι.symm ▸ hq)
  -- the apex is isomorphic to a chosen value
  obtain ⟨H, H₀, H₁, hH⟩ := hq
  have := MapEdge.isIso_cls H H₀ H₁ hH
  obtain ⟨i⟩ := hcj.nonempty_iso_of_isIso hx hι hh₁ (asIso (cls H H₀ H₁))
  obtain ⟨s, hs, e, he⟩ := hS c
  obtain ⟨i'⟩ := nonempty_hoIso_of_edge e he
  obtain ⟨u, hu⟩ := exists_isInvertibleEdge_of_iso (a := x) (b := j.app _ s)
    (i.symm ≪≫ i'.symm)
  obtain ⟨h₂, hh₂, hy⟩ := hx.exists_of_invertible_edge u hu
  exact ⟨h₂, _, hh₂.trans hh₁, hy, ⟨s, hs, rfl⟩, hx.comp_of_comp (hxF E F hcF) hh₂ hy⟩

/-- A functor out of an Ind-completion of a small category with finite colimits that preserves
filtered colimits preserves all small colimits if it is right exact on the small category. -/
theorem IsIndCompletion.preservesSmallColimits_of_isRightExact [Small.{w} (C _⦋0⦌)]
    (hj : IsIndCompletion.{w} j) (hC : SSet.HasFiniteColimits C) (hjr : SSet.IsRightExact j)
    (hD : HasSmallFillers.{w} D) (hE : HasSmallFillers.{w} E) {F : D ⟶ E}
    (hF : PreservesFilteredColimits.{w} F) (hr : SSet.IsRightExact (j ≫ F)) :
    SSet.PreservesSmallColimits.{w} F := by
  rw [preservesSmallColimits_iff]
  intro K _ h x hh
  obtain ⟨_, _, -, hff, -, -⟩ := id hj
  exact hh.map_of_overObjects (hj.exists_isStronglyFinal_overObjects hD hE hF Set.univ
    (fun a => ⟨a, Set.mem_univ _, Edge.id _, isInvertibleEdge_id _⟩) fun N _ p hp =>
      exists_isColimitCocone_values hC hff hjr Set.univ
        (fun a => ⟨a, Set.mem_univ _, Edge.id _, isInvertibleEdge_id _⟩) hr N p hp)

omit [Quasicategory C] [Quasicategory D] [Quasicategory E] in
/-- **Right adjoints of extensions of right exact functors.** A functor out of an Ind-completion
that preserves small filtered colimits and is right exact on the source has a right adjoint. -/
theorem IsIndCompletion.exists_adjunction_of_isRightExact {D D' : SSet.QCat.{u}}
    {j : C ⟶ D.obj} (hj : IsIndCompletion.{w} j) (hD : HasSmallFillers.{w} D.obj)
    (hD' : HasSmallFillers.{w} D'.obj) {F : D ⟶ D'} (hF : PreservesFilteredColimits.{w} F.hom)
    (hC : SSet.HasFiniteColimits C) (hjx : SSet.IsRightExact j)
    (hjF : SSet.IsRightExact (j ≫ F.hom)) (S : Set (C _⦋0⦌)) [Small.{w} S]
    (hS : ∀ a, ∃ s ∈ S, ∃ e : Edge (j.app _ s) (j.app _ a), IsInvertibleEdge e) :
    ∃ G : D' ⟶ D, Nonempty (Adjunction F G) := by
  obtain ⟨hCq, hDq, -, hff, -⟩ := id hj
  have : Quasicategory C := hCq
  have : Quasicategory D.obj := D.property
  have : Quasicategory D'.obj := D'.property
  exact hj.exists_adjunction hD hD' hF S hS fun N _ p hp =>
    exists_isColimitCocone_values hC hff hjx S hS hjF N p hp

end InfinityCat
