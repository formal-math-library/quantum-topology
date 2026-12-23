import Canon.Lemmas.ChainFactorization.HochschildBifunctors
import Canon.Lemmas.InfinityCat.KanEdges
import Canon.Lemmas.InfinityCat.PrLDuality.OppositeArrows
import Canon.Lemmas.InfinityCat.RelativeAdjoint.FinalUnique
import Canon.Lemmas.FieldTheoryResults.DefectTriple.CentreFinal
import Canon.Lemmas.FieldTheoryResults.DefectTriple.UncurriedEquivalence

/-!
# Higher Hochschild cohomology is unique

Left modules in the algebras over the little cubes that depend functorially on equivalences of
algebras, and are final among those with the same module, are determined up to natural equivalence
(Lurie, *Higher topos theory*, 2.4.4.9).

## Main results

* `ChainFactorization.areNaturallyEquivalentOver_of_final_sections`: families of final sections.
* `ChainFactorization.IsHigherHochschildCohomology.areNaturallyEquivalentOver`.
* `ChainFactorization.IsHigherHochschildCohomology.iff_isHomTerminal`: it is the centre.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial
  SSet Limits InfinityCat FactorizationHomology FieldTheoryResults.DefectTriple

noncomputable section

namespace ChainFactorization

/-- Two families of sections with one restriction along a monomorphism are naturally equivalent if
their members are final among the sections with the same restriction. -/
theorem areNaturallyEquivalentOver_of_final_sections {P Q V S T : SSet.{u}} [KanComplex T]
    {q : V ⟶ S} [InnerFibration q] [Quasicategory S] {v : Q ⟶ S} (i : P ⟶ Q) [Mono i]
    {A : Set (((ihom Q).obj V) _⦋0⦌)}
    (hA : ∀ x y : ((ihom Q).obj V) _⦋0⦌, AreNaturallyEquivalentOver q
      ((homVertexEquiv Q V).symm x) ((homVertexEquiv Q V).symm y) → x ∈ A → y ∈ A)
    {f : T ⟶ (ihom P).obj V} {s s' : T ⟶ (fullSections q v A : SSet.{u})}
    (hs : s ≫ (fullSections q v A).ι ≫ (pre i).app V = f)
    (hs' : s' ≫ (fullSections q v A).ι ≫ (pre i).app V = f)
    (hf : ∀ t, ∃ h : s.app _ t ∈ (fibre ((fullSections q v A).ι ≫ (pre i).app V)
      (f.app _ t)).obj _, IsHomTerminal (fibre ((fullSections q v A).ι ≫ (pre i).app V)
        (f.app _ t) : SSet.{u}) ⟨s.app _ t, h⟩)
    (hf' : ∀ t, ∃ h : s'.app _ t ∈ (fibre ((fullSections q v A).ι ≫ (pre i).app V)
      (f.app _ t)).obj _, IsHomTerminal (fibre ((fullSections q v A).ι ≫ (pre i).app V)
        (f.app _ t) : SSet.{u}) ⟨s'.app _ t, h⟩) :
    AreNaturallyEquivalentOver q (uncurry (s ≫ (fullSections q v A).ι))
      (uncurry (s' ≫ (fullSections q v A).ι)) := by
  let r := SectionKan.restrict (q := q) (P := A) (Q := Set.univ) i (rfl : i ≫ v = i ≫ v)
    fun _ _ _ => Set.mem_univ _
  let k := (InfinityCat.core (fullSections q (i ≫ v) Set.univ : SSet.{u})).ι
  let g : T ⟶ (InfinityCat.core (fullSections q (i ≫ v) Set.univ : SSet.{u}) : SSet.{u}) :=
    Subcomplex.lift (s ≫ r) (range_le_core_of_kanComplex _)
  let π := pullback.snd (pullback.snd r k) g
  have := SectionKan.quasicategory_fullSections q (i ≫ v) Set.univ
  have : KanComplex (InfinityCat.core (fullSections q (i ≫ v) Set.univ : SSet.{u}) : SSet.{u}) :=
    kanComplex_core_of_innerHorns _
  have hπ : IsCoCartesianFibration π := .of_isPullback (IsPullback.of_hasPullback _ _)
    (isCoCartesianFibration_restrict i rfl (fun _ _ _ => Set.mem_univ _) hA k)
  have := hπ.1
  have sq₀ := (IsPullback.of_hasPullback (pullback.snd r k) g).paste_horiz
    (IsPullback.of_hasPullback r k)
  have sq : IsPullback (pullback.fst (pullback.snd r k) g ≫ pullback.fst r k) π
      ((fullSections q v A).ι ≫ (pre i).app V) f := by
    have h : IsPullback (pullback.fst (pullback.snd r k) g ≫ pullback.fst r k) π
        (r ≫ (fullSections q (i ≫ v) Set.univ).ι)
          ((g ≫ k) ≫ (fullSections q (i ≫ v) Set.univ).ι) :=
      .of_isLimit (PullbackCone.isLimitOfCompMono _ _ _ _ sq₀.isLimit)
    have e : (g ≫ k) ≫ (fullSections q (i ≫ v) Set.univ).ι = f := by
      rw [show g ≫ k = s ≫ r from Subcomplex.lift_ι _ _, Category.assoc, SectionKan.restrict_ι, hs]
    rw [e, SectionKan.restrict_ι] at h
    exact h
  have final {z : T ⟶ (fullSections q v A : SSet.{u})}
      (hz : z ≫ (fullSections q v A).ι ≫ (pre i).app V = f)
      (hfz : ∀ t, ∃ h : z.app _ t ∈ (fibre ((fullSections q v A).ι ≫ (pre i).app V)
        (f.app _ t)).obj _, IsHomTerminal (fibre ((fullSections q v A).ι ≫ (pre i).app V)
          (f.app _ t) : SSet.{u}) ⟨z.app _ t, h⟩) (t : T _⦋0⦌) :
      IsFinalOver π ((sq.lift z (𝟙 T) (hz.trans (Category.id_comp f).symm)).app _ t) := by
    let σ := sq.lift z (𝟙 T) (hz.trans (Category.id_comp f).symm)
    have hσ : σ.app _ t ∈ (fibre π t).obj _ := (vertex_mem_fibre_iff π t _).2
      (ConcreteCategory.congr_hom (NatTrans.congr_app (sq.lift_snd _ _ _) (op ⦋0⦌)) t)
    obtain ⟨h, ht⟩ := hfz t
    let e := fibreIsoOfIsPullback sq t
    have : Quasicategory (fibre π t : SSet.{u}) := quasicategory_fibre _ _
    have := quasicategory_of_iso e
    refine hπ.isFinalOver_of_isStronglyFinal_fibre (z := ⟨_, hσ⟩) ?_
    have hz' : e.hom.app _ (⟨_, hσ⟩ : (fibre π t : SSet.{u}) _⦋0⦌) = ⟨z.app _ t, h⟩ :=
      Subtype.ext ((ConcreteCategory.congr_hom (NatTrans.congr_app
        (fibreIsoOfIsPullback_hom_ι sq t) (op ⦋0⦌)) _).trans (ConcreteCategory.congr_hom
          (NatTrans.congr_app (sq.lift_fst z (𝟙 T) _) (op ⦋0⦌)) t))
    have key := ((isStronglyFinal_iff_isHomTerminal _).2 ht).app_of_isIso (φ := e.inv)
    rw [← hz'] at key
    exact (congrArg IsStronglyFinal (ConcreteCategory.congr_hom
      (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) (⟨_, hσ⟩ : (fibre π t : SSet.{u}) _⦋0⦌))).mp key
  obtain ⟨H, h₀, h₁, -, hH⟩ := (areNaturallyEquivalentOver_of_isFinalOver
    ((sq.lift_snd _ _ _).trans (sq.lift_snd _ _ _).symm) (final hs hf)
      (final hs' hf')).exists_invertibleTransformation
  have hm : ((pullback.fst (pullback.snd r k) g ≫ pullback.fst r k) ≫ (fullSections q v A).ι) ≫
      (ihom Q).map q = SSet.const (homVertexEquiv Q S v) := by
    have h : (fullSections q v A).ι ≫ (ihom Q).map q = SSet.const (homVertexEquiv Q S v) :=
      (congrArg (Subcomplex.homOfLE (inf_le_left : fullSections q v A ≤ sections q v) ≫ ·)
        (fibre_ι_comp _ _)).trans (comp_const _ _)
    rw [Category.assoc, h, comp_const]
  have key := areNaturallyEquivalentOver_uncurry _ _ hm ⟨H, h₀, h₁, hH⟩
  rwa [sq.lift_fst_assoc, sq.lift_fst_assoc] at key

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {d : ℕ}

/-- Two families of actions on the algebras over the little cubes, functorial in equivalences of
algebras and final at each algebra, have naturally equivalent algebras on the products of little
intervals with little cubes. -/
theorem areNaturallyEquivalentOver_of_isHomTerminal (hq : IsCoCartesianFibration q)
    {S S' : (InfinityCat.core (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) : SSet.{u}) ⟶
      (moduleBifunctors (singleCubesProj.{u} d) q : SSet.{u})}
    (hS : S ≫ moduleBifunctors.module (singleCubesProj.{u} d) q = littleCubesPart q d)
    (hS' : S' ≫ moduleBifunctors.module (singleCubesProj.{u} d) q = littleCubesPart q d)
    (hB : ∀ B, ∃ h : S.app _ B ∈ (fibre (moduleBifunctors.module (singleCubesProj.{u} d) q)
        ((littleCubesPart q d).app _ B)).obj _,
      IsHomTerminal (fibre (moduleBifunctors.module (singleCubesProj.{u} d) q)
        ((littleCubesPart q d).app _ B) : SSet.{u}) ⟨S.app _ B, h⟩)
    (hB' : ∀ B, ∃ h : S'.app _ B ∈ (fibre (moduleBifunctors.module (singleCubesProj.{u} d) q)
        ((littleCubesPart q d).app _ B)).obj _,
      IsHomTerminal (fibre (moduleBifunctors.module (singleCubesProj.{u} d) q)
        ((littleCubesPart q d).app _ B) : SSet.{u}) ⟨S'.app _ B, h⟩) :
    AreNaturallyEquivalentOver q
      (uncurry (S ≫ (moduleBifunctors _ q).ι ≫
        (pre (littleIntervalModules ▷ (singleCubes.{u} d : SSet.{u}))).app V))
      (uncurry (S' ≫ (moduleBifunctors _ q).ι ≫
        (pre (littleIntervalModules ▷ (singleCubes.{u} d : SSet.{u}))).app V)) := by
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) := inferInstance
  have : KanComplex (InfinityCat.core (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) :
    SSet.{u}) := kanComplex_core_of_innerHorns _
  let i : (singleCubes.{u} d : SSet.{u}) ⟶ (moduleOperad.{u} : SSet.{u}) ⊗ _ :=
    lift (SSet.const moduleOperad.module) (𝟙 _)
  have : Mono i := (SplitMono.mk (snd _ _) (lift_snd _ _) : SplitMono i).mono
  have hu := CatTransfer.areNaturallyEquivalentOver_comp_left
    ((littleIntervalModules.{u} ▷ (singleCubes.{u} d : SSet.{u})) ▷ _)
    (areNaturallyEquivalentOver_of_final_sections (q := q) (S := NFin.{u}) i (fun x y hxy hx => ?_)
      hS hS' hB hB')
  · rw [← uncurry_pre_app, ← uncurry_pre_app] at hu
    exact hu
  · exact fun e e' he he' => ⟨(congrArg (fun F => NFin.IsInertEdge (F.app (op ⦋1⦌) (e, e')))
      (CatTransfer.comp_eq_of_areNaturallyEquivalentOver hxy)).mpr (hx e e' he he').1,
        (hxy.isCoCartesianEdge_app_iff hq (e, e')).1 (hx e e' he he').2⟩

/-- **Higher Hochschild cohomology is unique**: two functors that are it agree on the products of
little intervals with little cubes, naturally in the algebra. -/
theorem IsHigherHochschildCohomology.areNaturallyEquivalentOver
    {HC HC' : (InfinityCat.core (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) : SSet.{u}) ⟶
      (InfinityCat.core (FunTensor (cubeFamilies.proj.{u} (d + 1)) q : SSet.{u}) : SSet.{u})}
    (h : IsHigherHochschildCohomology q d HC) (h' : IsHigherHochschildCohomology q d HC') :
    AreNaturallyEquivalentOver q
      (uncurry (HC ≫ (InfinityCat.core _).ι ≫ (FunTensor (cubeFamilies.proj.{u} (d + 1)) q).ι ≫
        (pre (((singleCubes.{u} 1).ι ⊗ₘ (singleCubes.{u} d).ι) ≫
          FurtherTheory.cubesProduct (Nat.add_comm 1 d))).app V))
      (uncurry (HC' ≫ (InfinityCat.core _).ι ≫ (FunTensor (cubeFamilies.proj.{u} (d + 1)) q).ι ≫
        (pre (((singleCubes.{u} 1).ι ⊗ₘ (singleCubes.{u} d).ι) ≫
          FurtherTheory.cubesProduct (Nat.add_comm 1 d))).app V)) := by
  have hq : IsCoCartesianFibration q := h.1.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  obtain ⟨-, S, hS, hB, hE⟩ := isHigherHochschildCohomology_iff.1 h
  obtain ⟨-, S', hS', hB', hE'⟩ := isHigherHochschildCohomology_iff.1 h'
  exact CatTransfer.areNaturallyEquivalentOver_trans hq
    (CatTransfer.areNaturallyEquivalentOver_trans hq
      (CatTransfer.areNaturallyEquivalentOver_symm hq hE)
      (areNaturallyEquivalentOver_of_isHomTerminal hq hS hS' (fun B => (hB B).1)
        fun B => (hB' B).1)) hE'

/-- **Higher Hochschild cohomology is the centre**: where it exists, a functor is it as soon as it
has the structure of the centres, given by actions on the algebras that are final among all actions
on them.  That the values of the centres are the centralizers of the identities then follows
(Lurie, *Higher algebra*, 5.3.1.30). -/
theorem IsHigherHochschildCohomology.iff_isHomTerminal
    {HC₀ HC : (InfinityCat.core (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) : SSet.{u}) ⟶
      (InfinityCat.core (FunTensor (cubeFamilies.proj.{u} (d + 1)) q : SSet.{u}) : SSet.{u})}
    (h₀ : IsHigherHochschildCohomology q d HC₀) :
    IsHigherHochschildCohomology q d HC ↔
      ∃ S : (InfinityCat.core (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) : SSet.{u}) ⟶
          (algebraModules (singleCubesProj.{u} d) q : SSet.{u}),
        S ≫ algebraModules.module (singleCubesProj.{u} d) q = littleCubesPart q d ∧
          (∀ B, ∃ h : S.app _ B ∈ (fibre (algebraModules.module (singleCubesProj.{u} d) q)
              ((littleCubesPart q d).app _ B)).obj _,
            IsHomTerminal (fibre (algebraModules.module (singleCubesProj.{u} d) q)
              ((littleCubesPart q d).app _ B) : SSet.{u}) ⟨S.app _ B, h⟩) ∧
          AreNaturallyEquivalentOver q
            (uncurry (S ≫ algebraModules.bifunctor _ q ≫
              (pre (littleIntervalModules ▷ (singleCubes.{u} d : SSet.{u}))).app V))
            (uncurry (HC ≫ (InfinityCat.core _).ι ≫
              (FunTensor (cubeFamilies.proj.{u} (d + 1)) q).ι ≫
                (pre (((singleCubes.{u} 1).ι ⊗ₘ (singleCubes.{u} d).ι) ≫
                  FurtherTheory.cubesProduct (Nat.add_comm 1 d))).app V)) := by
  refine ⟨fun ⟨_, S, hS, hB, hE⟩ => ⟨S, hS, fun B => (hB B).1, hE⟩, fun ⟨S, hS, hB, hE⟩ => ?_⟩
  obtain ⟨hq, S₀, hS₀, hB₀, -⟩ := isHigherHochschildCohomology_iff.1 h₀
  refine isHigherHochschildCohomology_iff.2 ⟨hq, S₀, hS₀, hB₀, ?_⟩
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have := quasicategory_cubeFamilies.{u} d
  have : Quasicategory (singleCubes.{u} d : SSet.{u}) := quasicategory_fullSubcomplex _
  obtain ⟨Φ, hΦ, hι⟩ := exists_isIso_bifunctor (singleCubesProj.{u} d) hq.1
  have hm := comp_module hι
  have key := areNaturallyEquivalentOver_of_isHomTerminal hq.1 hS₀ (S' := S ≫ Φ)
    (by rw [Category.assoc, hm, hS]) (fun B => (hB₀ B).1) fun B => by
      obtain ⟨-, -, -, hB', -⟩ := exists_cubeModules_isEquivalence hq.1 B.1
      have : Quasicategory (fibre (moduleBifunctors.module (singleCubesProj.{u} d) q)
        ((littleCubesPart q d).app _ B) : SSet.{u}) := hB'
      exact (exists_isHomTerminal_fibre_iff Φ hm _ (S.app _ B)).1 (hB B)
  rw [Category.assoc, reassoc_of% hι] at key
  exact CatTransfer.areNaturallyEquivalentOver_trans hq.1 key hE

end ChainFactorization
