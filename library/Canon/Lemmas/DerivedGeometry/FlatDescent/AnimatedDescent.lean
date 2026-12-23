import Canon.DerivedGeometry.DerivedStack
import Canon.DerivedGeometry.DG.ModuleFamily
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdges
import Canon.Lemmas.DerivedGeometry.FlatDescent.AnimatedMaps
import Canon.Lemmas.InfinityCat.CechNerveEquivalence
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.CoCartesianSectionsEquivalentFamilies
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.InfinityCat.Monadicity.VertexReplacement
import Canon.Lemmas.InfinityCat.Segal.FamilySegal
import Canon.Lemmas.InfinityCat.SegalConservative

/-!
# Flat descent over animated algebras

When semifree algebras model animated algebras, an augmented Čech conerve of a faithfully flat map
of animated algebras comes, up to natural equivalence, from one of a faithfully flat map of
semifree algebras.  So a model over animated algebras of the family of modules has descent along
it, given flat descent for semifree algebras.

## Main results

* `DerivedGeometry.exists_conerve_of_animated`: the conerve of semifree algebras.
* `DerivedGeometry.isEquivalence_restrict_of_toAnimated`: transport to animated algebras.
* `DerivedGeometry.isEquivalence_restrict_of_flatDescent`: descent of the model.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A vertex of semifree algebras is a semifree algebra. -/
theorem exists_eq_algebraVertex_dg (v : (DGAlgebra k) _⦋0⦌) :
    ∃ R : {R : CommDGAlgCat.{u} k // IsSemifree R}, v = algebraVertex R :=
  ⟨_, (CoherentNerve.eq_vertexOf_obj v).trans rfl⟩

/-- The augmentation, as a vertex. -/
abbrev augmentationIndex : (nerve (AsSmall.{u + 1} AugmentedSimplexCategory) : SSet.{u + 1}) _⦋0⦌ :=
  nerveEquiv.symm (AsSmall.up.obj WithInitial.star)

variable [Algebra ℚ k]

/-- An augmented Čech conerve of a faithfully flat map of animated algebras is, up to natural
equivalence, that of a faithfully flat map of semifree algebras starting at its source. -/
theorem exists_conerve_of_animated (hT : InfinityCat.IsEquivalence (toAnimated k))
    {A B : (animatedAlgebras k) _⦋0⦌} (f : SSet.Edge A B)
    (hf : animatedAlgebras.IsFaithfullyFlat f.edge)
    {X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ animatedAlgebras k}
    (hX : IsAugmentedCechConerve f X) :
    ∃ (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1)
      (Y : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ DGAlgebra k),
      CommDGAlgCat.IsFaithfullyFlatMap φ ∧ IsAugmentedCechConerve (algebraEdge φ) Y ∧
        Y.app (op ⦋0⦌) augmentationIndex = algebraVertex R ∧
        AreNaturallyEquivalent (Y ≫ toAnimated k) X := by
  obtain ⟨hD, hA, G, h₁, h₂⟩ := id hT
  have hG : InfinityCat.IsEquivalence G := ⟨hA, hD, toAnimated k, h₂.symm, h₁.symm⟩
  have hX₀ := hG.isAugmentedCechConerve_comp f hX
  obtain ⟨e₀, he₀⟩ := hX₀.exists_edge
  have hy : ∀ v, ∃ y, (v = augmentationIndex → y = G.app _ A) ∧
      ∃ e : SSet.Edge y ((X ≫ G).app _ v), IsInvertibleEdge e := fun v => by
    by_cases hv : v = augmentationIndex
    · subst hv
      exact ⟨_, fun _ => rfl, e₀, he₀⟩
    · exact ⟨_, fun h => absurd h hv, Edge.id _, isInvertibleEdge_id _⟩
  choose y hy₁ e he using hy
  obtain ⟨Y, hY, hYX⟩ := exists_areNaturallyEquivalent_of_vertices (X ≫ G) y e he
  -- the map of semifree algebras is faithfully flat
  obtain ⟨H, H₀, H₁, hH⟩ := id h₂
  have hc : ∀ v, IsInvertibleEdge (MapEdge.component H H₀ H₁ v) := fun v =>
    isInvertibleEdge_of_edge_eq (f := Edge.mk' (SSet.yonedaEquiv
      (lift (SSet.const v) (𝟙 Δ[1]) ≫ H))) rfl (hH v)
  have hsq := homMk_component_square H H₀ H₁ f
  rw [show f.map (𝟙 (animatedAlgebras k)) = f from Edge.ext rfl] at hsq
  have hiso := (isInvertibleEdge_iff_isIso_class _).1 (hc B)
  obtain ⟨j, hj⟩ := TwoCells.exists_homMk_eq
    (CategoryTheory.inv (homMk (V := (truncation 2).obj (animatedAlgebras k))
      (MapEdge.component H H₀ H₁ B).toTruncated))
  have hff : animatedAlgebras.IsFaithfullyFlat (f.map (G ≫ toAnimated k)).edge :=
    hf.of_homMk_eq (hc A) (j := j) ((isInvertibleEdge_iff_isIso_class j).2 (hj ▸ inferInstance))
      (by rw [hj, ← Category.assoc, hsq, Category.assoc, IsIso.hom_inv_id, Category.comp_id])
  -- replace the vertices by algebras
  suffices key : ∀ (a b : (DGAlgebra k) _⦋0⦌) (g : SSet.Edge a b),
      animatedAlgebras.IsFaithfullyFlat ((toAnimated k).app (op ⦋1⦌) g.edge) →
      IsAugmentedCechConerve g Y → Y.app (op ⦋0⦌) augmentationIndex = a →
      ∃ (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1)
        (Y' : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ DGAlgebra k),
        CommDGAlgCat.IsFaithfullyFlatMap φ ∧ IsAugmentedCechConerve (algebraEdge φ) Y' ∧
          Y'.app (op ⦋0⦌) augmentationIndex = algebraVertex R ∧
          AreNaturallyEquivalent (Y' ≫ toAnimated k) X from
    key _ _ (f.map G) hff (hX₀.of_areNaturallyEquivalent hYX) ((hY _).trans (hy₁ _ rfl))
  intro a b g hg hgY ha
  obtain ⟨R, rfl⟩ := exists_eq_algebraVertex_dg a
  obtain ⟨S, rfl⟩ := exists_eq_algebraVertex_dg b
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq g
  obtain rfl : algebraEdge φ = g := Edge.ext hφ
  refine ⟨R, S, φ, Y, isFaithfullyFlatMap_of_toAnimated φ hg, hgY, ha, ?_⟩
  have h := h₂.comp_left X
  rw [Category.comp_id, ← Category.assoc] at h
  exact (hYX.comp_right (toAnimated k)).trans h

omit [Algebra ℚ k] in
/-- Restriction of coCartesian sections of a model over animated algebras is an equivalence if
that of the family of modules over a naturally equivalent family of semifree algebras is one. -/
theorem isEquivalence_restrict_of_toAnimated (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hM : IsCoCartesianFibration (moduleFamilyProj k)) {XM : SSet.{u + 1}}
    {qM : XM ⟶ (animatedAlgebras k : SSet.{u + 1}) ⊗ NFin.{u + 1}} (hqM : IsCoCartesianFibration qM)
    {j : moduleFamily k ⟶ XM} (hj : InfinityCat.IsEquivalence j)
    (hw : j ≫ qM = moduleFamilyProj k ≫ toAnimated k ▷ NFin.{u + 1})
    {K K' : SSet.{u + 1}} [Quasicategory K] [Quasicategory K'] (ι : K' ⟶ K) {Y : K ⟶ DGAlgebra k}
    {X : K ⟶ animatedAlgebras k} (hYX : AreNaturallyEquivalent (Y ≫ toAnimated k) X)
    (hY : InfinityCat.IsEquivalence
      (coCartesianSectionsRestrict (moduleFamilyProj k) (Y ▷ NFin.{u + 1}) ι)) :
    InfinityCat.IsEquivalence (coCartesianSectionsRestrict qM (X ▷ NFin.{u + 1}) ι) := by
  obtain ⟨hD, hA, -⟩ := id hT
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := hM.1
  have := hqM.1
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := quasicategory_tensor_NFin (animatedAlgebras k : SSet.{u + 1})
  let t := toAnimated k ▷ NFin.{u + 1}
  have ht : InfinityCat.IsEquivalence t := hT.whiskerRight _
  have hw₁ : ι ▷ NFin.{u + 1} ≫ (Y ▷ NFin.{u + 1} ≫ t) =
      (ι ▷ NFin.{u + 1} ≫ Y ▷ NFin.{u + 1}) ≫ t :=
    (Category.assoc _ _ _).symm
  obtain ⟨J, hJ, hJι⟩ := exists_isEquivalence_coCartesianSections_postcomp hM hqM ht hj hw
    (Y ▷ NFin.{u + 1})
  obtain ⟨J₁, hJ₁, hJ₁ι⟩ := exists_isEquivalence_coCartesianSections_postcomp hM hqM ht hj hw
    (ι ▷ NFin.{u + 1} ≫ Y ▷ NFin.{u + 1})
  have hsq := coCartesianSectionsRestrictTo_postcomp ι hw₁ rfl hJι hJ₁ι
  have hr := (isEquivalence_coCartesianSectionsRestrictTo_iff (q := moduleFamilyProj k) ι rfl).2 hY
  have hY' : InfinityCat.IsEquivalence (coCartesianSectionsRestrict qM
      ((Y ≫ toAnimated k) ▷ NFin.{u + 1} ≫ 𝟙 _) ι) := by
    rw [Category.comp_id, comp_whiskerRight,
      ← isEquivalence_coCartesianSectionsRestrictTo_iff ι hw₁]
    exact hJ.of_comp_left (hsq ▸ hr.comp hJ₁)
  have h := isEquivalence_coCartesianSectionsRestrict_of_families hqM (𝟙 _) hYX ι hY'
  rwa [Category.comp_id] at h

/-- **A model of the family of modules over animated algebras has descent along augmented Čech
conerves of faithfully flat maps**, given flat descent for semifree algebras. -/
theorem isEquivalence_restrict_of_flatDescent (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hM : IsCoCartesianFibration (moduleFamilyProj k)) {XM : SSet.{u + 1}}
    {qM : XM ⟶ (animatedAlgebras k : SSet.{u + 1}) ⊗ NFin.{u + 1}} (hqM : IsCoCartesianFibration qM)
    {j : moduleFamily k ⟶ XM} (hj : InfinityCat.IsEquivalence j)
    (hw : j ≫ qM = moduleFamilyProj k ≫ toAnimated k ▷ NFin.{u + 1})
    (hflat : ∀ (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
      CommDGAlgCat.IsFaithfullyFlatMap φ →
      ∀ X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ DGAlgebra k,
        IsAugmentedCechConerve (algebraEdge φ) X →
        X.app (op ⦋0⦌) augmentationIndex = algebraVertex R →
          InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
            (X ▷ NFin.{u + 1}) cosimplicialInclusion))
    {A B : (animatedAlgebras k) _⦋0⦌} (f : SSet.Edge A B)
    (hf : animatedAlgebras.IsFaithfullyFlat f.edge)
    {X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ animatedAlgebras k}
    (hX : IsAugmentedCechConerve f X) :
    InfinityCat.IsEquivalence
      (coCartesianSectionsRestrict qM (X ▷ NFin.{u + 1}) cosimplicialInclusion) := by
  obtain ⟨R, S, φ, Y, hφ, hY, hR, hYX⟩ := exists_conerve_of_animated hT f hf hX
  exact isEquivalence_restrict_of_toAnimated hT hM hqM hj hw _ hYX (hflat R S φ hφ Y hY hR)

end DerivedGeometry

end
