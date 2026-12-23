/-
Extended families of symmetric monoidal functors with their universal property.
-/
import Canon.Bridge.Proofs.InfinityCat.DiskKanExtension.Parametrised
import Canon.ChainFactorization.DefectTriple.Proofs.KanMembers

/-!
# Families extended from a part with their universal property

Let `π : X ⟶ N(Fin_*)` be a coCartesian fibration with split slices and cofinal cylinders on a
property of vertices.  A family of symmetric monoidal functors on the vertices with the property
extends to a family of symmetric monoidal functors on `X`, whose members are extended by
colimits, and it maps to every family with an equivalent restriction, invertibly on the part and
where that family is itself extended by colimits.

See more: Lurie, *Higher algebra*, Proposition 3.1.3.20; *Higher topos theory*, 4.3.2.17.

## Main results

* `FieldTheoryResults.DefectTriple.exists_partFamily`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Rectification InfinityCat.DiskKanExtension HomologyTheories
open FactorizationHomology.Bridge (HasSectionColimit exists_transformation_of_extension)

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {X C V : SSet.{u}} {π : X ⟶ NFin.{u}} {P : X _⦋0⦌ → Prop} {q : V ⟶ NFin.{u}}

/-- An edge of a full part that is coCartesian in the whole is coCartesian in the part. -/
theorem isCoCartesianEdge_fullSubcomplex_o_ι_comp {e : (X.fullSubcomplex_o P : SSet.{u}) _⦋1⦌}
    (he : IsCoCartesianEdge π e.1) :
    IsCoCartesianEdge ((X.fullSubcomplex_o P).ι ≫ π) e := by
  have key : ∀ {S : X.Subcomplex}, S = InfinityCat.fullSubcomplex X {v | P v} →
      ∀ a : (S : SSet.{u}) _⦋1⦌, IsCoCartesianEdge π a.1 → IsCoCartesianEdge (S.ι ≫ π) a := by
    rintro _ rfl a ha
    exact InfinityCat.isCoCartesianEdge_fullSubcomplex_ι_comp π _ a ha
  refine key ?_ e he
  ext k σ
  refine ⟨fun h v => ?_, fun h i => h _⟩
  obtain ⟨i, rfl⟩ := SimplexCategory.exists_eq_const_of_zero v
  exact h i

/-- The part at a parameter of a family on the part times the parameters is its member. -/
theorem partAt_prodIso_hom (c : C _⦋0⦌) :
    partAt P c ≫ (fullSubcomplexProdIso P).hom =
      atVertex (X := (X.fullSubcomplex_o P : SSet.{u})) c := by
  rw [partAt, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **The extended family.**  A family of symmetric monoidal functors on the vertices with the
property extends to a family whose members are symmetric monoidal and extended by colimits, with
a transformation to every family with an equivalent restriction, invertible on the part and at
the extended members. -/
theorem exists_partFamily [Quasicategory C] (hq : InfinityCat.IsSymmetricMonoidal q)
    (hπ : IsCoCartesianFibration π)
    (hP : ∀ (v : X _⦋0⦌) (f : NFin.{u} _⦋1⦌), NFin.δ 1 f = π.app _ v → P v →
      ∃ e : X _⦋1⦌, X.δ 1 e = v ∧ π.app _ e = f ∧ IsCoCartesianEdge π e ∧ P (X.δ 0 e))
    {Q : SSet.{u} → Prop} (hQ : (symmetricMonoidal hq).IsGoodShapes Q)
    (hQc : ∀ {K : SSet.{u}}, Q K → ∀ a : K ⟶ (symmetricMonoidal hq).underlying,
      ∃ k z, ι₀ ≫ k = a ∧ IsColimitCylinder k z)
    (hsplit : ∀ x, ¬ P x → SplitsInto π P Q x)
    (hcyl : ∀ (x : X _⦋0⦌) (f : NFin.{u} _⦋1⦌), NFin.δ 1 f = π.app _ x →
      NFin.δ 0 f = NFin.pt 1 → ∃ e : X _⦋1⦌, X.δ 1 e = x ∧ π.app _ e = f ∧
        IsCoCartesianEdge π e ∧ HasCofinalCylinder π P e)
    (ev : (X.fullSubcomplex_o P : SSet.{u}) ⊗ C ⟶ V)
    (hev : ev ≫ q = fst _ C ≫ (X.fullSubcomplex_o P).ι ≫ π)
    (hsm : ∀ c, IsSymMonFunctor ((X.fullSubcomplex_o P).ι ≫ π) q (atVertex c ≫ ev)) :
    ∃ G : X ⊗ C ⟶ V, G ≫ q = fst X C ≫ π ∧
      AreNaturallyEquivalentOver q ((X.fullSubcomplex_o P).ι ▷ C ≫ G) ev ∧
      (∀ c : C _⦋0⦌, IsSymMonFunctor π q (atVertex c ≫ G) ∧
        IsExtendedFrom π P q (atVertex c ≫ G)) ∧
      ∀ G' : X ⊗ C ⟶ V, G' ≫ q = fst X C ≫ π →
        AreNaturallyEquivalentOver q ((X.fullSubcomplex_o P).ι ▷ C ≫ G') ev →
        ∃ h : (X ⊗ C) ⊗ Δ[1] ⟶ V, ι₀ ≫ h = G ∧ ι₁ ≫ h = G' ∧
          h ≫ q = fst _ _ ≫ fst X C ≫ π ∧
          ∀ (x : X _⦋0⦌) (c : C _⦋0⦌), (P x ∨ IsExtendedFrom π P q (atVertex c ≫ G')) →
            IsEquivalenceEdge_o (Edge.mk' (track h ((x, c) : (X ⊗ C) _⦋0⦌))) := by
  have := hπ.1
  have hin : InnerFibration q := hq.isCoCartesianFibration.1
  have : InnerFibration (show V ⟶ nerve FinPtd.{u} from q) := hin
  have : Quasicategory V := quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u} from q)
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory X := quasicategory_of_innerFibration π
  let W := X.fullSubcomplex_o P
  let W' := (X ⊗ C).fullSubcomplex_o (prodVertices P C)
  let j : (W' : SSet.{u}) ⟶ (W : SSet.{u}) ⊗ C := (fullSubcomplexProdIso P).hom
  have hj : j ≫ W.ι ▷ C = W'.ι := rfl
  have hg₀ : (j ≫ ev) ≫ q = W'.ι ≫ fst X C ≫ π := by
    rw [Category.assoc, hev, ← hj, Category.assoc, whiskerRight_fst_assoc]
  have hpart : ∀ c : C _⦋0⦌, partAt P c ≫ j ≫ ev = atVertex c ≫ ev := fun c ↦ by
    rw [← Category.assoc, partAt_prodIso_hom]
  have hA : ∀ (c : C _⦋0⦌) (e : (W : SSet.{u}) _⦋1⦌), IsCoCartesianEdge π e.1 →
      IsCoCartesianEdge q ((partAt P c ≫ j ≫ ev).app _ e) := fun c e he ↦ by
    rw [hpart]
    exact (hsm c).2 e (isCoCartesianEdge_fullSubcomplex_o_ι_comp he)
  obtain ⟨l, hl, Φ, g, hΦ, hΦc, hgq, hg, hgA⟩ :=
    exists_parametrised_extension hq hπ hP hQ hQc hsplit (j ≫ ev) hg₀ hA
  obtain ⟨G, hGdef⟩ : ∃ G, G = g ≫ elementsToTotal q := ⟨_, rfl⟩
  have hrest : AreNaturallyEquivalentOver q (W.ι ▷ C ≫ G) ev := by
    have h := hgA.precomp_of_quasicategory (fullSubcomplexProdIso P).inv
    rw [← Category.assoc (fullSubcomplexProdIso P).inv, fullSubcomplexProdIso_inv_ι,
      ← hGdef] at h
    simpa only [j, Iso.inv_hom_id_assoc] using h
  have hb : (g ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = fst X C ≫ π := by
    rw [Category.assoc, elementsToRelativeNerve_base (I := FinPtd.{u}) (p := q)]
    exact (congrArg (g ≫ ·) (elementsToTotal_comp (I := FinPtd.{u}) (p := q))).symm.trans
      ((Category.assoc _ _ _).symm.trans hgq)
  refine ⟨G, hGdef ▸ hgq, hrest, fun c ↦ ?_, fun G' hG' α ↦ ?_⟩
  · subst hGdef
    refine ⟨isSymMonFunctor_atVertex_of_extension hΦc hg hq hπ hgq c (fun e he ↦ ?_) hcyl, ?_⟩
    · exact AreNaturallyEquivalentOver.isCoCartesianEdge hin
        (AreNaturallyEquivalentOver.precomp_of_quasicategory hgA.symm_of_nerve (partAt P c))
        (hA c e he)
    have hbc : ((atVertex c ≫ g) ≫ elementsToRelativeNerve q) ≫
        relativeNerveBase (straighten q) = π := by
      refine Eq.trans ?_ (atVertex_fst_comp c)
      exact (congrArg (· ≫ _) (Category.assoc _ _ _)).trans
        ((Category.assoc _ _ _).trans (congrArg (atVertex c ≫ ·) hb))
    refine ⟨atVertex c ≫ g, hbc, ?_, fun x _ ↦
      (@hasSectionColimit_atVertex_iff _ _ _ _ _ _ hq g hb c hbc x).2
        (hasSectionColimit_of_extension hq Φ hΦc hb hg _)⟩
    rw [Category.assoc]
    exact AreNaturallyEquivalentOver.refl_of_quasicategory q _
  · have hα : AreNaturallyEquivalentOver q (W'.ι ≫ G') (l ≫ elementsToTotal q) := by
      have h := α.precomp_of_quasicategory j
      rw [← Category.assoc j, hj] at h
      exact h.trans_of_nerve ((AreNaturallyEquivalentOver.symm_of_nerve hgA).trans_of_nerve
        (areNaturallyEquivalentOver_restrict_extension hq hl Φ hΦ hg))
    obtain ⟨h, h₀, h₁, hhq, b, hb', hbG, hi⟩ :=
      exists_transformation_of_extension hq hl Φ hΦ hΦc hg hG' hα
    refine ⟨h, h₀.trans hGdef.symm, h₁, hhq, fun x c hxc ↦ hi _ fun hx ↦ ?_⟩
    exact hasSectionColimit_of_member hq hb' hbG c (hxc.resolve_left hx) hx

end FieldTheoryResults.DefectTriple

end
