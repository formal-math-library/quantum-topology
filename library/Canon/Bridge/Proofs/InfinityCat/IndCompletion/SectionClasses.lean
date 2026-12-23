import Canon.Bridge.Proofs.InfinityCat.IndCompletion.DetectingCriterion
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.SmallFillers
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.SectionsSmall.CoCartesianSectionClasses

/-!
# Small skeleta of subcategories of coCartesian sections

Fully faithful functors reflect isomorphisms of objects, so a small set meeting all isomorphism
classes of values gives one for the source.  So a category fully faithful in the coCartesian
sections of a fibrewise Ind-completion with essentially small fibres, with values in the family
itself, has a small skeleton when restriction of sections to a small quasicategory is fully
faithful.

See more: Lurie, *Higher topos theory*, Proposition 5.4.1.2.

## Main results

* `InfinityCat.nonempty_iso_of_isFullyFaithful`: reflection of isomorphisms.
* `InfinityCat.IsFibrewiseIndCompletion.exists_small_classes`: the small skeleton.
-/

universe w u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

/-- Fully faithful functors reflect isomorphisms of objects. -/
theorem nonempty_iso_of_isFullyFaithful {C A : SSet.{u}} [Quasicategory C] [Quasicategory A]
    {f : C ⟶ A} (hf : IsFullyFaithful f) {a b : C _⦋0⦌}
    (i : hoObj (f.app _ a) ≅ hoObj (f.app _ b)) : Nonempty (hoObj a ≅ hoObj b) := by
  obtain ⟨g, hgf, hge⟩ := exists_isEquivalence_lift hf
  obtain ⟨-, hQ, G, hG, -⟩ := hge
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso (a := f.app _ a) (b := f.app _ b) i
  have hval : ∀ c, (g.app _ c).1 = f.app _ c := fun c =>
    congrArg (fun φ : C ⟶ A => φ.app (op ⦋0⦌) c) hgf
  let e' : Edge (g.app _ a) (g.app _ b) := Edge.mk
    ⟨e.edge, mem_fullSubcomplex_of_edge e ⟨a, Edge.id _, isInvertibleEdge_id _⟩
      ⟨b, Edge.id _, isInvertibleEdge_id _⟩⟩
    (Subtype.ext (e.src_eq.trans (hval a).symm)) (Subtype.ext (e.tgt_eq.trans (hval b).symm))
  have he' : IsInvertibleEdge e' := isInvertibleEdge_of_edge_eq (f := Edge.mk' e'.edge) rfl
    (isInvertibleEdge_fullSubcomplex _ (isInvertibleEdge_of_edge_eq (f := e) rfl he))
  obtain ⟨j⟩ := nonempty_hoIso_of_edge _ (he'.map G)
  obtain ⟨ja⟩ := vertexIso_app_of_areNaturallyEquivalent hG a
  obtain ⟨jb⟩ := vertexIso_app_of_areNaturallyEquivalent hG b
  exact ⟨ja ≪≫ j ≪≫ jb.symm⟩

/-- **A small skeleton.**  A category fully faithful in the coCartesian sections of a fibrewise
Ind-completion of a family with essentially small fibres, with values in the family, has a small
set meeting all isomorphism classes when restriction of the sections along a map from a small
quasicategory is fully faithful. -/
theorem IsFibrewiseIndCompletion.exists_small_classes {S X Z K : SSet.{w + 1}} [Quasicategory S]
    [Quasicategory K] {p : X ⟶ S} {q : Z ⟶ S} {i : X ⟶ Z}
    (hi : IsFibrewiseIndCompletion.{w} p q i)
    (hsmall : ∀ s : S _⦋0⦌, ∃ (J : SSet.{w + 1}) (_ : ∀ n, Small.{w} (J.obj n))
      (φ : J ⟶ (fibre p s : SSet.{w + 1})), IsEquivalence φ)
    {j : K ⟶ S} (hK : ∀ d, Small.{w} (K.obj d))
    (hff : IsFullyFaithful (coCartesianSectionsRestrict q (fst S Δ[0]) j))
    {C : SSet.{w + 1}} [Quasicategory C]
    {Θ : C ⟶ (coCartesianSections q (fst S Δ[0]) : SSet.{w + 1})} (hΘ : IsFullyFaithful Θ)
    (hval : ∀ a s, ∃ b : (fibre p s : SSet.{w + 1}) _⦋0⦌,
      (coCartesianSectionsEval q (fst S Δ[0]) s).app _ (Θ.app _ a) = i.app _ b.1) :
    ∃ T : Set (C _⦋0⦌), Small.{w} T ∧ ∀ a, ∃ t ∈ T, Nonempty (hoObj a ≅ hoObj t) := by
  obtain ⟨-, hq, -, ⟨h, hind⟩, -⟩ := hi
  have := hq.1
  have := HomInitial.quasicategory_point.{w + 1}
  have := quasicategory_coCartesianSections_of_innerFibration q (fst S (Δ[0] : SSet.{w + 1}))
  have := quasicategory_coCartesianSections_of_innerFibration q
    (j ▷ (Δ[0] : SSet.{w + 1}) ≫ fst S (Δ[0] : SSet.{w + 1}))
  choose J hJ φ hφ using hsmall
  have := hJ
  let g : K ⊗ (Δ[0] : SSet.{w + 1}) ⟶ S := j ▷ Δ[0] ≫ fst _ _
  let ev : ∀ k, (coCartesianSections q g : SSet.{w + 1}) ⟶
      (fibre q (j.app _ k) : SSet.{w + 1}) := fun k =>
    Subcomplex.lift (coCartesianSectionsEval q g k) (range_le_fibre _ _ _ (by
      rw [coCartesianSectionsEval_comp]
      change lift _ _ ≫ j ▷ _ ≫ fst _ _ = _
      rw [whiskerRight_fst, lift_fst_assoc, const_comp]))
  obtain ⟨T₁, hT₁, hcov⟩ := exists_small_coCartesianSection_classes (q := q) (M := j) hq
    (g := g) (whiskerRight_fst _ _) hK
    (fun k => (hind (j.app _ k)).hasSmallFillers (hφ (j.app _ k))) ev (fun k => Subcomplex.lift_ι _ _)
    (fun k => (fibreMap i h (j.app _ k)).app _ '' Set.range ((φ (j.app _ k)).app (op ⦋0⦌)))
  let F := Θ ≫ coCartesianSectionsRestrict q (fst S Δ[0]) j
  have hF : IsFullyFaithful F := isFullyFaithful_comp_of_quasicategory hΘ hff
  have hT : ∀ a, ∃ t ∈ T₁, Nonempty (hoObj (F.app _ a) ≅ hoObj t) := fun a => hcov _ fun k => by
    obtain ⟨b, hb⟩ := hval a (j.app _ k)
    obtain ⟨c, ⟨e⟩⟩ := (hφ (j.app _ k)).exists_vertexIso_app b
    have := (hind (j.app _ k)).choose
    refine ⟨_, ⟨_, ⟨c, rfl⟩, rfl⟩, ?_⟩
    have hev : (ev k).app _ (F.app _ a) = (fibreMap i h (j.app _ k)).app _ b := by
      refine Subtype.ext (Eq.trans ?_ hb)
      exact congrArg
        (fun φ : (coCartesianSections q (fst S Δ[0]) : SSet.{w + 1}) ⟶ Z => φ.app _ (Θ.app _ a))
        (coCartesianSectionsRestrict_comp_eval q (fst S Δ[0]) j k)
    rw [hev]
    exact ⟨(hoFunctor.map (fibreMap i h (j.app _ k))).toFunctor.mapIso e.symm⟩
  classical
  have := hT₁
  let U : Set ((coCartesianSections q g : SSet.{w + 1}) _⦋0⦌) :=
    {t | t ∈ T₁ ∧ ∃ a, Nonempty (hoObj (F.app _ a) ≅ hoObj t)}
  have : Small.{w} U := small_subset (show U ⊆ T₁ from fun x hx => hx.1)
  have hU : ∀ t : U, ∃ a, Nonempty (hoObj (F.app _ a) ≅ hoObj t.1) := fun t => t.2.2
  choose a ha using hU
  refine ⟨Set.range a, small_range _, fun c => ?_⟩
  obtain ⟨t, ht, ⟨i₁⟩⟩ := hT c
  obtain ⟨i₂⟩ := ha ⟨t, ht, c, ⟨i₁⟩⟩
  exact ⟨_, ⟨_, rfl⟩, nonempty_iso_of_isFullyFaithful hF (i₁ ≪≫ i₂.symm)⟩

end InfinityCat
