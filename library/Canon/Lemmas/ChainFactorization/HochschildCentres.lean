import Canon.Lemmas.ChainFactorization.HochschildBifunctors
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence

/-!
# Higher Hochschild cohomology from centres on the envelopes

## Main results

* `ChainFactorization.isHigherHochschildCohomology_of_centres`.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial
  SSet InfinityCat FactorizationHomology

noncomputable section

namespace ChainFactorization

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {d : ℕ}

/-- A family of centres, as actions on the envelopes, whose values are the centralizers of the
identities gives higher Hochschild cohomology. -/
theorem isHigherHochschildCohomology_of_centres (hq : IsSymmetricMonoidal q)
    {HC : (core (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) : SSet.{u}) ⟶
      (core (FunTensor (cubeFamilies.proj.{u} (d + 1)) q : SSet.{u}) : SSet.{u})}
    (S : (core (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) : SSet.{u}) ⟶
      (ihom (nerve ModuleFamily.{u} ⊗ (cubeFamilies.{u} d : SSet.{u}))).obj V)
    (hS : Subcomplex.range S ≤ FunBitensor moduleEnvelope (cubeFamilies.proj.{u} d) q)
    (hm : S ≫ (MonoidalClosed.pre (moduleInclusion (cubeFamilies.{u} d : SSet.{u}))).app V =
      (core _).ι ≫ (FunTensor (cubeFamilies.proj.{u} d) q).ι)
    (hZ : ∀ B : (core (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) : SSet.{u}) _⦋0⦌,
      ∃ h : S.app _ B ∈ (algebraActions (cubeFamilies.proj.{u} d) q B.1).obj _,
        IsCentre (cubeFamilies.proj.{u} d) q B.1 ⟨S.app _ B, h⟩)
    (hE : ∀ (B : (core (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) : SSet.{u}) _⦋0⦌)
      (X : (underlying (singleCubesProj.{u} d) : SSet.{u}) _⦋0⦌),
      IsModuleCentralizer (singleCubesProj.{u} d) q
        ((singleCubes.{u} d).ι ≫ (homVertexEquiv _ V).symm B.1.1) X.1
        (pointedModules.ι ≫ lift moduleOperad.ι (SSet.const ((singleCubes.{u} d).ι.app _ X.1)) ≫
          (homVertexEquiv _ V).symm (S.app _ B)))
    (hHC : AreNaturallyEquivalentOver q
      (MonoidalClosed.uncurry (S ≫ (MonoidalClosed.pre
        (FurtherTheory.intervalModules ▷ (cubeFamilies.{u} d : SSet.{u}))).app V))
      (MonoidalClosed.uncurry (HC ≫ (core _).ι ≫
        (FunTensor (cubeFamilies.proj.{u} (d + 1)) q).ι ≫
          (MonoidalClosed.pre (FurtherTheory.cubesProduct (Nat.add_comm 1 d))).app V))) :
    IsHigherHochschildCohomology q d HC := by
  have hr : Subcomplex.range (S ≫ (MonoidalClosed.pre
      (moduleOperad.ι ⊗ₘ (singleCubes.{u} d).ι)).app V) ≤
        moduleBifunctors (singleCubesProj.{u} d) q := by
    rw [FieldTheoryResults.DefectTriple.moduleBifunctors_eq _ q _
      FieldTheoryResults.DefectTriple.isInertEdgeOver_singleCubes_iff, ← Subcomplex.lift_ι S hS,
      Category.assoc, Subcomplex.range_comp]
    refine (Subcomplex.image_le_range _ _).trans
      (SectionKan.range_pre_le _ rfl fun s hs _ e e' he he' => ?_)
    refine (congrArg (fun g => IsCoCartesianEdge q (g.app (op ⦋1⦌) (e, e')))
      (homVertexEquiv_symm_pre_app (moduleOperad.ι ⊗ₘ (singleCubes.{u} d).ι) s)).mpr ?_
    exact hs _ _ he he'
  have hm' : lift (SSet.const moduleOperad.module) (𝟙 _) ≫
      (moduleOperad.ι ⊗ₘ (singleCubes.{u} d).ι) =
        (singleCubes.{u} d).ι ≫ moduleInclusion (cubeFamilies.{u} d : SSet.{u}) := by
    ext Δ x <;> rfl
  refine isHigherHochschildCohomology_iff.2
    ⟨hq, Subcomplex.lift _ hr, ?_, fun B => ⟨?_, fun X => ?_⟩, ?_⟩
  · rw [moduleBifunctors.module, Subcomplex.lift_ι_assoc, Category.assoc, ← NatTrans.comp_app,
      ← MonoidalClosed.pre_map,
      hm', MonoidalClosed.pre_map, NatTrans.comp_app, reassoc_of% hm]
    rfl
  · obtain ⟨i, hi, hie⟩ := FieldTheoryResults.DefectTriple.exists_cubeModules_isEquivalence hq.1 B.1
    obtain ⟨h, hz⟩ := hZ B
    let z : (algebraActions (cubeFamilies.proj.{u} d) q B.1 : SSet.{u}) _⦋0⦌ := ⟨S.app _ B, h⟩
    have e : (i.app (op ⦋0⦌) z).1.1 =
        ((MonoidalClosed.pre (moduleOperad.ι ⊗ₘ (singleCubes.{u} d).ι)).app V).app _ (S.app _ B) :=
      congrArg (fun f => f.app (op ⦋0⦌) z) hi
    have e' : (i.app (op ⦋0⦌) z).1 = (Subcomplex.lift _ hr).app _ B := Subtype.ext e
    refine ⟨e' ▸ (i.app _ z).2, ?_⟩
    exact (congrArg (IsHomTerminal _) (Subtype.ext e')).mp ((hie.isHomTerminal_app_iff _).2 hz)
  · have e : ∀ {X : SSet.{u}} (f : X ⟶ _), (homVertexEquiv X V).symm
        (((MonoidalClosed.pre f).app V).app _ (S.app _ B)) =
          f ≫ (homVertexEquiv _ V).symm (S.app _ B) :=
      fun f => homVertexEquiv_symm_pre_app f _
    refine (congrArg₂ (fun A f => IsModuleCentralizer (singleCubesProj.{u} d) q A X.1 f) ?_ ?_).mpr
      (hE B X)
    · exact homVertexEquiv_symm_pre_app (singleCubes.{u} d).ι B.1.1
    · refine (congrArg (pointedModules.ι ≫ lift (𝟙 _) (SSet.const X.1) ≫ ·)
        (e (moduleOperad.ι ⊗ₘ (singleCubes.{u} d).ι))).trans ?_
      rw [lift_map_assoc, Category.id_comp, const_comp]
  · have key := CatTransfer.areNaturallyEquivalentOver_comp_left
      (((singleCubes.{u} 1).ι ⊗ₘ (singleCubes.{u} d).ι) ▷
        (core (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) : SSet.{u})) hHC
    refine (congrArg₂ (AreNaturallyEquivalentOver q) ?_ ?_).mp key
    · rw [← SectionKan.uncurry_pre, Category.assoc, ← NatTrans.comp_app, ← MonoidalClosed.pre_map,
        Subcomplex.lift_ι_assoc, Category.assoc, ← NatTrans.comp_app, ← MonoidalClosed.pre_map]
      rfl
    · rw [← SectionKan.uncurry_pre, MonoidalClosed.pre_map, NatTrans.comp_app]
      simp only [Category.assoc]

end ChainFactorization

end
