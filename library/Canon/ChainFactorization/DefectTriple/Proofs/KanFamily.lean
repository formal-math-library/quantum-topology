/-
Families of chiral homology functors with their universal property.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.CollageMembers
import Canon.ChainFactorization.DefectTriple.Proofs.KanMembers

/-!
# The family of chiral homology functors of a family of algebras

A family of algebras over the little cubes extends to a family on the collage whose members are
topological chiral homology.  It receives a transformation to every family that agrees with it on
the cubes, invertible where the latter is itself extended by colimits.

See more: Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, Theorem 2.15;
Lurie, *Higher topos theory*, Proposition 4.3.2.17.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.collageCubes`: the numbers of cubes as families of unions of cubes.
* `FieldTheoryResults.DefectTriple.exists_kanFamily`: the family and its universal property.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Rectification HomologyTheories
open Canon (SegalGamma)
open FactorizationHomology FactorizationHomology.CubeCollage
open FactorizationHomology.Bridge (HasSectionColimit exists_transformation_of_extension)

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {n : ℕ}

/-- The numbers of cubes, in the universe of the values. -/
abbrev collageCubes (n : ℕ) : SSet.{u + 1} :=
  SSet.uliftFunctor.{u + 1, 0}.obj (cubesPart n : SSet.{0})

/-- The inclusion of the numbers of cubes in the collage. -/
abbrev collageCubesι (n : ℕ) : collageCubes.{u} n ⟶ collage.{u} n :=
  SSet.uliftFunctor.{u + 1, 0}.map (cubesPart n).ι

/-- The part of the collage on the numbers of cubes, as lifted simplicial subset. -/
def cubesPointMap (n : ℕ) :
    ((collage.{u} n).fullSubcomplex_o IsCubesPoint : SSet.{u + 1}) ⟶ collageCubes.{u} n where
  app _ := ↾fun σ ↦ ⟨⟨σ.1.down, fun i ↦ σ.2 i⟩⟩
  naturality _ _ _ := rfl

/-- The numbers of cubes map to the part of the collage on them. -/
def cubesPartMap (n : ℕ) :
    collageCubes.{u} n ⟶ ((collage.{u} n).fullSubcomplex_o IsCubesPoint : SSet.{u + 1}) where
  app _ := ↾fun σ ↦ ⟨⟨σ.down.1⟩, fun i ↦ σ.down.2 i⟩
  naturality _ _ _ := rfl

/-- The part with a parameter is the numbers of cubes with the parameter. -/
def collagePartMap (n : ℕ) (C : SSet.{u + 1}) :
    ((collage.{u} n ⊗ C).fullSubcomplex_o (prodVertices IsCubesPoint C) : SSet.{u + 1}) ⟶
      collageCubes.{u} n ⊗ C :=
  (fullSubcomplexProdIso IsCubesPoint).hom ≫ cubesPointMap n ▷ C

/-- The numbers of cubes with the parameter map to the part. -/
def partInv (n : ℕ) (C : SSet.{u + 1}) :
    collageCubes.{u} n ⊗ C ⟶
      ((collage.{u} n ⊗ C).fullSubcomplex_o (prodVertices IsCubesPoint C) : SSet.{u + 1}) :=
  cubesPartMap n ▷ C ≫ (fullSubcomplexProdIso IsCubesPoint).inv

/-- The part is included through the numbers of cubes. -/
theorem collagePartMap_ι (n : ℕ) (C : SSet.{u + 1}) :
    collagePartMap.{u} n C ≫ collageCubesι n ▷ C =
      ((collage.{u} n ⊗ C).fullSubcomplex_o (prodVertices IsCubesPoint C)).ι :=
  rfl

/-- The numbers of cubes are included through the part. -/
theorem partInv_ι (n : ℕ) (C : SSet.{u + 1}) :
    partInv.{u} n C ≫ ((collage.{u} n ⊗ C).fullSubcomplex_o (prodVertices IsCubesPoint C)).ι =
      collageCubesι n ▷ C :=
  rfl

/-- The numbers of cubes, through the part and back. -/
theorem partInv_collagePartMap (n : ℕ) (C : SSet.{u + 1}) :
    partInv.{u} n C ≫ collagePartMap n C = 𝟙 _ :=
  rfl

variable {C V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- **The family of chiral homology functors.**  A family of algebras over the little cubes
extends to the collage; its members are symmetric monoidal on the families of pieces, topological
chiral homology, invert the forgetting of sides and are extended by colimits; and it maps to every
family with the same restriction to cubes, invertibly on cubes and at extended members. -/
theorem exists_kanFamily [Quasicategory C] (hq : InfinityCat.IsSymmetricMonoidal q)
    (hS : (symmetricMonoidal hq).IsGood)
    (ev : (cubeFamilies.{u + 1} n : SSet.{u + 1}) ⊗ C ⟶ V)
    (hev : ev ≫ q = fst _ C ≫ cubeFamilies.proj n)
    (hsm : ∀ c, IsSymMonFunctor (cubeFamilies.proj n) q (atVertex c ≫ ev)) :
    ∃ G : collage.{u} n ⊗ C ⟶ V, G ≫ q = fst _ C ≫ collageBase n ∧
      AreNaturallyEquivalentOver q (collageCubesι n ▷ C ≫ G) (cubesToFamilies n ▷ C ≫ ev) ∧
      (∀ c : C _⦋0⦌,
        IsSymMonFunctor (FrOp.proj n) q (upOfFrOp n ≫ atVertex c ≫ G) ∧
        IsSymMonFunctor (cubeFamilies.proj n) q
          ((cubeFamilies n).ι ≫ upOfFrOp n ≫ atVertex c ≫ G) ∧
        (∃ F₁ : (underlying (FrOp.proj.{u + 1} n) : SSet.{u + 1}) ⟶
            (underlying q : SSet.{u + 1}),
          F₁ ≫ (underlying q).ι = (underlying (FrOp.proj n)).ι ≫ upOfFrOp n ≫ atVertex c ≫ G ∧
            IsChiralHomologyFunctor q
              ((cubeFamilies n).ι ≫ upOfFrOp n ≫ atVertex c ≫ G) F₁) ∧
        (∀ v, IsCubesVertex v →
          IsCoCartesianEdge q ((atVertex c ≫ G).app _ (upSimplex (forgetEdge v)))) ∧
        IsExtendedFrom (collageBase n) IsCubesPoint q (atVertex c ≫ G)) ∧
      ∀ G' : collage.{u} n ⊗ C ⟶ V, G' ≫ q = fst _ C ≫ collageBase n →
        AreNaturallyEquivalentOver q (collageCubesι n ▷ C ≫ G') (cubesToFamilies n ▷ C ≫ ev) →
        ∃ h : (collage.{u} n ⊗ C) ⊗ Δ[1] ⟶ V, ι₀ ≫ h = G ∧ ι₁ ≫ h = G' ∧
          h ≫ q = fst _ _ ≫ fst _ C ≫ collageBase n ∧
          ∀ (x : (collage.{u} n) _⦋0⦌) (c : C _⦋0⦌),
            (IsCubesPoint x ∨ IsExtendedFrom (collageBase n) IsCubesPoint q (atVertex c ≫ G')) →
              IsEquivalenceEdge_o (Edge.mk' (track h ((x, c) : (collage.{u} n ⊗ C) _⦋0⦌))) := by
  have hin : InnerFibration q := hq.isCoCartesianFibration.1
  have : InnerFibration (show V ⟶ nerve FinPtd.{u + 1} from q) := hin
  have : Quasicategory V := quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u + 1} from q)
  have : Quasicategory (collage.{u} n) := quasicategory_uliftFunctor (CubeCollage.nerve n)
  let g₀ := collagePartMap.{u} n C ≫ cubesToFamilies n ▷ C ≫ ev
  have hg₀ : g₀ ≫ q =
      ((collage.{u} n ⊗ C).fullSubcomplex_o (prodVertices IsCubesPoint C)).ι ≫
        fst _ C ≫ collageBase n := by
    rw [← collagePartMap_ι n C, Category.assoc, Category.assoc, Category.assoc, hev,
      whiskerRight_fst_assoc, whiskerRight_fst_assoc, cubesToFamilies_proj]
    rfl
  obtain ⟨l, hl, Φ, g, hΦ, hΦc, hgq, hg, hgA⟩ := exists_collage_extension hq hS g₀ hg₀
  obtain ⟨G, hGdef⟩ : ∃ G, G = g ≫ elementsToTotal q := ⟨_, rfl⟩
  have hpart : AreNaturallyEquivalentOver q (collageCubesι n ▷ C ≫ G)
      (cubesToFamilies n ▷ C ≫ ev) := by
    have h := hgA.precomp_of_quasicategory (partInv.{u} n C)
    rw [← Category.assoc (partInv.{u} n C), partInv_ι, ← hGdef] at h
    simp only [g₀, ← Category.assoc, partInv_collagePartMap, Category.id_comp] at h
    exact h
  have hp : ∀ (c : C _⦋0⦌) {k m : ℕ} {e : Fin m → Fin k} (he : Function.Injective e),
      IsCoCartesianEdge q ((atVertex c ≫ g ≫ elementsToTotal q).app _
        (upSimplex (projEdge n he).1)) := fun c k m e he ↦ by
    have h := hpart.precomp_of_quasicategory (atVertex (X := collageCubes.{u} n) c)
    refine AreNaturallyEquivalentOver.isCoCartesianEdge hin (hGdef ▸ h.symm_of_nerve)
      (e := (upSimplex (projEdge n he) : (collageCubes.{u} n) _⦋1⦌)) ?_
    exact isCoCartesianEdge_cubesToFamilies_partProj (hsm c) he (projEdge n he) rfl
  have hb : (g ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) =
      fst _ C ≫ collageBase n := by
    rw [Category.assoc, elementsToRelativeNerve_base (I := FinPtd.{u + 1}) (p := q)]
    exact (congrArg (g ≫ ·) (elementsToTotal_comp (I := FinPtd.{u + 1}) (p := q))).symm.trans
      ((Category.assoc _ _ _).symm.trans hgq)
  refine ⟨G, hGdef ▸ hgq, hpart, fun c ↦ ?_, fun G' hG' α ↦ ?_⟩
  · subst hGdef
    obtain ⟨h₁, h₂⟩ := isSymMonFunctor_atVertex hΦc hgq hg hq c (hp c)
    refine ⟨h₁, h₂, exists_isChiralHomologyFunctor_atVertex hΦc hgq hg hq c (hp c),
      fun v hv ↦ isCoCartesianEdge_forgetEdge hΦc hgq hg hq c hv, ?_⟩
    have hbc : ((atVertex c ≫ g) ≫ elementsToRelativeNerve q) ≫
        relativeNerveBase (straighten q) = collageBase.{u} n := by
      refine Eq.trans ?_ (atVertex_fst_comp c)
      exact (congrArg (· ≫ _) (Category.assoc _ _ _)).trans
        ((Category.assoc _ _ _).trans (congrArg (atVertex c ≫ ·) hb))
    refine ⟨atVertex c ≫ g, hbc, ?_, fun x _ ↦
      (@hasSectionColimit_atVertex_iff _ _ _ _ _ _ hq g hb c hbc x).2
        (hasSectionColimit_of_extension hq Φ hΦc hb hg _)⟩
    rw [Category.assoc]
    exact AreNaturallyEquivalentOver.refl_of_quasicategory q _
  · have hα : AreNaturallyEquivalentOver q
        (((collage.{u} n ⊗ C).fullSubcomplex_o (prodVertices IsCubesPoint C)).ι ≫ G')
        (l ≫ elementsToTotal q) := by
      have h := α.precomp_of_quasicategory (collagePartMap.{u} n C)
      rw [← Category.assoc (collagePartMap.{u} n C), collagePartMap_ι] at h
      exact h.trans_of_nerve ((AreNaturallyEquivalentOver.symm_of_nerve hgA).trans_of_nerve
        (areNaturallyEquivalentOver_restrict_extension hq hl Φ hΦ hg))
    obtain ⟨h, h₀, h₁, hhq, b, hb', hbG, hi⟩ :=
      exists_transformation_of_extension hq hl Φ hΦ hΦc hg hG' hα
    refine ⟨h, h₀.trans hGdef.symm, h₁, hhq, fun x c hxc ↦ hi _ fun hx ↦ ?_⟩
    exact hasSectionColimit_of_member hq hb' hbG c (hxc.resolve_left hx) hx

end FieldTheoryResults.DefectTriple
