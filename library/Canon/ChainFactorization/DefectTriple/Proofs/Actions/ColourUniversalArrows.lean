/-
Universal arrows to the two colours of actions, from sections on split families.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Actions.SplitTransport
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.CubeCurrying
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.SplitCurrying
import Canon.InfinityCat.TensorPairing.Proofs.UniversalArrows
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.EquivalenceFullyFaithful
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.InfinityCat.UniversalArrowFullyFaithful
import Canon.Lemmas.InfinityCat.CechConerveEdge
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Free.AbsorptionCriterion

/-!
# Universal arrows to the algebra and the module of an action

Actions are sections on split families of the power along single cubes and pairs of an algebra
and an object are its sections without absorption.  So an arrow to the algebra and the module of
an action is universal when the arrows of sections without absorption which correspond to it are
universal to forgetting the absorptions (Lurie, *Higher algebra*, 4.2.1.13 and 4.2.4.2).

## Main results

* `FieldTheoryResults.DefectTriple.isEquivalence_lift_swap`: a product of equivalences with the factors
  exchanged.
* `FieldTheoryResults.DefectTriple.exists_isUniversalArrow_colours`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat ChainFactorization FactorizationHomology
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- A product of two equivalences with the factors exchanged is an equivalence. -/
theorem isEquivalence_lift_swap {A B A' B' : SSet.{u}} {f : A ⟶ A'} {g : B ⟶ B'}
    (hf : IsEquivalence f) (hg : IsEquivalence g) :
    IsEquivalence (lift (snd A B ≫ g) (fst A B ≫ f)) := by
  obtain ⟨hA, hA', f', hf₁, hf₂⟩ := hf
  obtain ⟨hB, hB', g', hg₁, hg₂⟩ := hg
  refine ⟨quasicategory_tensorObj _ _, quasicategory_tensorObj _ _,
    lift (snd B' A' ≫ f') (fst B' A' ≫ g'), ?_, ?_⟩
  · have e : lift (snd A B ≫ g) (fst A B ≫ f) ≫ lift (snd B' A' ≫ f') (fst B' A' ≫ g') =
        lift (fst A B ≫ f ≫ f') (snd A B ≫ g ≫ g') := by
      simp only [comp_lift, lift_snd_assoc, lift_fst_assoc, Category.assoc]
    rw [e]
    have h := (hf₁.comp_left (fst A B)).prod_lift (hg₁.comp_left (snd A B))
    rwa [Category.comp_id, Category.comp_id, lift_fst_snd] at h
  · have e : lift (snd B' A' ≫ f') (fst B' A' ≫ g') ≫ lift (snd A B ≫ g) (fst A B ≫ f) =
        lift (fst B' A' ≫ g' ≫ g) (snd B' A' ≫ f' ≫ f) := by
      simp only [comp_lift, lift_snd_assoc, lift_fst_assoc, Category.assoc]
    rw [e]
    have h := (hg₂.comp_left (fst B' A')).prod_lift (hf₂.comp_left (snd B' A'))
    rwa [Category.comp_id, Category.comp_id, lift_fst_snd] at h

/-- Universality along an equivalence of sources and of targets. -/
theorem isUniversalArrow_of_square {D D' C C' X : SSet.{u}} [Quasicategory D] [Quasicategory D']
    [Quasicategory C] [Quasicategory C'] [Quasicategory X] {U : D ⟶ X} {G : D' ⟶ C'}
    {K : C' ⟶ C} {k : X ⟶ C} {R : D ⟶ D'} (hR : IsEquivalence R) (hK : IsEquivalence K)
    (hk : IsEquivalence k) (hsq : U ≫ k = R ≫ G ≫ K) {x : X _⦋0⦌} {z : D _⦋0⦌}
    (e : Edge x (U.app _ z))
    (h : ∀ (a : C' _⦋0⦌) (ε : Edge a (G.app _ (R.app _ z))) (f : Edge (k.app _ x) (K.app _ a)),
      IsInvertibleEdge f →
      Nonempty (Edge.CompStruct f (ε.map K) ((e.map k).ofEq rfl
        (congrArg (fun φ : D ⟶ C => φ.app _ z) hsq))) → IsUniversalArrow G ε) :
    IsUniversalArrow U e := by
  let e' : Edge (k.app _ x) ((R ≫ G ≫ K).app _ z) :=
    (e.map k).ofEq rfl (congrArg (fun φ : D ⟶ C => φ.app _ z) hsq)
  obtain ⟨a, f, hf⟩ : ∃ (a : C' _⦋0⦌) (f : Edge (k.app _ x) (K.app _ a)),
      IsInvertibleEdge f := by
    have := isEquivalence_hoFunctor_map hK
    obtain ⟨⟨⟨a⟩⟩, ⟨m⟩⟩ := Functor.EssSurj.mem_essImage
      (F := (hoFunctor.map K).toFunctor) (HomotopyCategory.mk (k.app _ x))
    obtain ⟨f, hf⟩ := TwoCells.exists_homMk_eq (E := C) (x := k.app _ x) (y := K.app _ a) m.inv
    refine ⟨a, f, (isInvertibleEdge_iff_isIso_class f).2 ?_⟩
    rw [hf]
    exact m.isIso_inv
  obtain ⟨g, hg₁, -⟩ := ((isInvertibleEdge_iff_isIso_class _).1 hf).out
  obtain ⟨ε, hε⟩ : ∃ ε : Edge a (G.app _ (R.app _ z)),
      HomotopyCategory.homMk f.toTruncated ≫ HomotopyCategory.homMk (ε.map K).toTruncated =
        HomotopyCategory.homMk e'.toTruncated := by
    have := isEquivalence_hoFunctor_map hK
    obtain ⟨m, hm⟩ := (hoFunctor.map K).toFunctor.map_surjective
      (g ≫
          HomotopyCategory.homMk e'.toTruncated :
        (hoFunctor.map K).toFunctor.obj (HomotopyCategory.mk a) ⟶
          (hoFunctor.map K).toFunctor.obj (HomotopyCategory.mk (G.app _ (R.app _ z))))
    obtain ⟨ε, rfl⟩ := TwoCells.exists_homMk_eq (E := C') m
    refine ⟨ε, ?_⟩
    exact (congrArg (HomotopyCategory.homMk f.toTruncated ≫ ·) hm).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ HomotopyCategory.homMk e'.toTruncated) hg₁).trans (Category.id_comp _)))
  have h₁ : IsUniversalArrow (G ≫ K) (d := R.app _ z) (ε.map K) :=
    (h a ε f hf ((TwoCells.nonempty_compStruct_iff _ _ _).2 hε)).map_of_isEquivalence hK
  have h₂ : IsUniversalArrow (G ≫ K) (d := R.app _ z) e' := h₁.comp_left hf hε
  have h₃ : IsUniversalArrow (R ≫ G ≫ K) (d := z) e' :=
    h₂.comp_of_compStruct (isUniversalArrow_id_of_isHomotopyEquivalence R
      (isFullyFaithful_iff.1 hR.isFullyFaithful_mapSpace z))
      ((Edge.map_id (R.app _ z) (G ≫ K)).symm ▸ Edge.CompStruct.compId e')
  refine IsUniversalArrow.of_map_fullyFaithful (G := U) (H := k) hk.isFullyFaithful_mapSpace ?_
  have key : ∀ (F : D ⟶ C), R ≫ G ≫ K = F →
      ∀ e'' : Edge (k.app _ x) (F.app _ z), e''.edge = e'.edge → IsUniversalArrow F e'' := by
    rintro F rfl e'' he''
    rwa [Edge.ext he'']
  exact key _ hsq.symm (e.map k) rfl

/-- The power along single cubes. -/
private abbrev singleCubesPowers (d : ℕ) {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    (_ : IsSymmetricMonoidal q) :=
  partPowers (cubeFamilies.proj.{u} d) q (singleCubes.{u} d)

/-- The projection of the power along single cubes. -/
private abbrev singleCubesProj (d : ℕ) {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    (hq : IsSymmetricMonoidal q) : (singleCubesPowers d hq : SSet.{u}) ⟶ NFin.{u} :=
  partPowers.proj (cubeFamilies.proj.{u} d) q (singleCubes.{u} d)

/-- **Arrows to the algebra and the module of an action are universal when the corresponding
arrows of sections without absorption are universal to forgetting absorptions.** -/
theorem exists_isUniversalArrow_colours (d : ℕ) {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    (hq : IsSymmetricMonoidal q) :
    ∃ (R : (FunBitensor moduleEnvelope (cubeFamilies.proj.{u} d) q : SSet.{u}) ⟶
          (splitKeepingSections (singleCubesProj d hq) : SSet.{u}))
      (kA : (FunBitensor algebraEnvelope (cubeFamilies.proj.{u} d) q : SSet.{u}) ⟶
        (NonAbsorbing.algebraSections (singleCubesProj d hq) : SSet.{u}))
      (kd : (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) ⟶
        (fibre (singleCubesProj d hq)
          ((nerveMap NonAbsorbing.index).app _ NonAbsorbing.moduleVertex) : SSet.{u}))
      (hsq : lift (restrictToModuleColour (cubeFamilies.proj.{u} d) q)
            (restrictToAlgebraFamilies (cubeFamilies.proj.{u} d) q) ≫
          lift (snd _ _ ≫ kA) (fst _ _ ≫ kd) =
        R ≫ restrictNonAbsorbing (singleCubesProj d hq) ≫
          lift (NonAbsorbing.restrictAlgebras (singleCubesProj d hq))
            (NonAbsorbing.moduleValue (singleCubesProj d hq))),
      powerVariables (nerve SplitFamily.{u}) (singleCubes.{u} d : SSet.{u}) _ ≫
          (singleCubes.{u} d : SSet.{u}) ◁ (MonoidalClosed.uncurry (R ≫ Subfunctor.ι _) ≫
            (singleCubesPowers d hq).ι) ≫ powers.eval q _ =
        splitPartInclusion (singleCubes.{u} d) ▷ _ ≫
          MonoidalClosed.uncurry (FunBitensor moduleEnvelope (cubeFamilies.proj.{u} d) q).ι ∧
      (∃ i : NonAbsorbing.Algebras.{u} ⥤ hasNoModulePoint.{u}.FullSubcategory,
        i ⋙ algebraInclusion = NonAbsorbing.algebraInclusion ⋙ NonAbsorbing.inclusion ∧
          powerVariables (nerve NonAbsorbing.Algebras.{u}) (singleCubes.{u} d : SSet.{u}) _ ≫
              (singleCubes.{u} d : SSet.{u}) ◁ (MonoidalClosed.uncurry (kA ≫ Subfunctor.ι _) ≫
                (singleCubesPowers d hq).ι) ≫ powers.eval q _ =
            (nerveMap i ⊗ₘ (singleCubes.{u} d).ι) ▷ _ ≫
              MonoidalClosed.uncurry
                (FunBitensor algebraEnvelope (cubeFamilies.proj.{u} d) q).ι) ∧
      (singleCubes.{u} d : SSet.{u}) ◁ (kd ≫ Subfunctor.ι _ ≫
            (singleCubesPowers d hq).ι) ≫ powers.eval q _ =
        (singleCubes.{u} d).ι ▷ _ ≫
          MonoidalClosed.uncurry (FunTensor (cubeFamilies.proj.{u} d) q).ι ∧
      IsEquivalence R ∧ IsEquivalence kA ∧ IsEquivalence kd ∧
      ∀ {x : ((FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) ⊗
            (FunBitensor algebraEnvelope (cubeFamilies.proj.{u} d) q : SSet.{u}) : SSet.{u}) _⦋0⦌}
        {z : (FunBitensor moduleEnvelope (cubeFamilies.proj.{u} d) q : SSet.{u}) _⦋0⦌}
        (e : Edge x ((lift (restrictToModuleColour (cubeFamilies.proj.{u} d) q)
          (restrictToAlgebraFamilies (cubeFamilies.proj.{u} d) q)).app _ z)),
        (∀ a (ε : Edge a ((restrictNonAbsorbing (singleCubesProj d hq)).app _ (R.app _ z)))
          (f : Edge ((lift (snd _ _ ≫ kA) (fst _ _ ≫ kd)).app _ x)
            ((lift (NonAbsorbing.restrictAlgebras (singleCubesProj d hq))
              (NonAbsorbing.moduleValue (singleCubesProj d hq))).app _ a)),
          IsInvertibleEdge f →
          Nonempty (Edge.CompStruct f
            (ε.map (lift (NonAbsorbing.restrictAlgebras (singleCubesProj d hq))
              (NonAbsorbing.moduleValue (singleCubesProj d hq))))
            ((e.map (lift (snd _ _ ≫ kA) (fst _ _ ≫ kd))).ofEq rfl
              (congrArg (fun φ => φ.app _ z) hsq))) →
          IsUniversalArrow (restrictNonAbsorbing (singleCubesProj d hq)) ε) →
        IsUniversalArrow (lift (restrictToModuleColour (cubeFamilies.proj.{u} d) q)
          (restrictToAlgebraFamilies (cubeFamilies.proj.{u} d) q)) e := by
  obtain ⟨R, kA, kd, hR, hvA, hvd, hA, hd, hRe, hkA, hkd⟩ := exists_splitTransport d hq
  have hsq : lift (restrictToModuleColour (cubeFamilies.proj.{u} d) q)
        (restrictToAlgebraFamilies (cubeFamilies.proj.{u} d) q) ≫
      lift (snd _ _ ≫ kA) (fst _ _ ≫ kd) =
      R ≫ restrictNonAbsorbing _ ≫
        lift (NonAbsorbing.restrictAlgebras _) (NonAbsorbing.moduleValue _) := by
    simp only [comp_lift, lift_snd_assoc, lift_fst_assoc, hA, hd]
  refine ⟨R, kA, kd, hsq, hR, hvA, hvd, hRe, hkA, hkd, fun {x z} e h => ?_⟩
  have hp := isSymmetricMonoidal_cubePowers d hq
  have hK := NonAbsorbing.isEquivalence_restrictAlgebras_moduleValue (singleCubesProj d hq) hp
  have hk := isEquivalence_lift_swap hkd hkA
  have := hRe.1
  have := hRe.2.1
  have := hK.1
  have := hK.2.1
  have := hk.1
  exact isUniversalArrow_of_square hRe hK hk hsq e h

end FieldTheoryResults.DefectTriple

end
