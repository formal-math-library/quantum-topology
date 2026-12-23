import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.MonoidalTransports
import Canon.DerivedGeometry.SurfaceTFT.Proofs.TensorColimits.LeftAdjoint
import Canon.Lemmas.InfinityCat.FoldTransport
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# The tensor of presentable quasicategories preserves colimits in each variable

Transport along the fold, restricted to pairs with one member fixed, preserves all colimits, when
the quasicategories of colimit preserving functors are presentable; hence functors associated to
edges of the base preserve sifted colimits (Lurie, *Higher algebra*, Remark 4.8.1.18 and
Proposition 3.2.3.1).

## Main results

* `FieldTheoryResults.SurfaceTFT.PairCategory.preservesColimitsOfShape_fold_left`
* `FieldTheoryResults.SurfaceTFT.PairCategory.preservesColimitsOfShape_fold_right`
* `FieldTheoryResults.SurfaceTFT.PairCategory.preservesColimitsOfShape_of_isAssociatedFunctor`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite InfinityCat
  InfinityCat.PresentableFamily Limits
open SSet hiding fullSubcomplex core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

noncomputable section

namespace FieldTheoryResults.SurfaceTFT.PairCategory

/-- The fibre over one point. -/
abbrev Underlying : SSet.{u + 1} :=
  (fibre PrLTensor.proj.{w, u} (NFin.pt.{u + 1} 1) : SSet.{u + 1})

/-- A vertex of the underlying quasicategory is that of a presentable quasicategory. -/
theorem exists_eq_fixedVertex (y : Underlying.{w, u} _⦋0⦌) : ∃ V, y = fixedVertex V := by
  have hy := eq_single_of_fst_eq_one (y.1.obj ⟨⟨0⟩⟩) ((isOver_of_mem_ofSimplex y.2).card ⟨0⟩)
  exact ⟨_, Subtype.ext (CoherentNerve.vertex_ext hy)⟩

/-- Natural equivalence does not affect the colimits preserved. -/
theorem preservesColimitsOfShape_congr {K X Y : SSet.{u}} [Quasicategory Y] {P Q : X ⟶ Y}
    (h : AreNaturallyEquivalent P Q) (hP : PreservesColimitsOfShape K P) :
    PreservesColimitsOfShape K Q :=
  fun c x hc => (IsColimitCocone.comp_iff_of_areNaturallyEquivalent h hc.1).1 (hP c x hc)

variable (hB : HasUniversalBilinearMaps.{w, u}) (hS : HasUniversalObject.{w, u})
  (hH : ∀ V D : PresentableObj.{w, u}, InfinityCat.IsPresentable.{w}
    (fullSubcomplex ((ihom V.carrier).obj D.carrier)
      (cocontinuousMaps.{w} V.carrier D.carrier) : SSet.{u}))
  {F G₀ G₁ : (fibre PrLTensor.proj.{w, u} (NFin.pt.{u + 1} 2) : SSet.{u + 1}) ⟶ Underlying.{w, u}}
  (hF : IsAssociatedFunctor PrLTensor.proj.{w, u} (NFin.fold 2) F)
  (hG₀ : IsAssociatedFunctor PrLTensor.proj.{w, u} (NFin.rho 2 0) G₀)
  (hG₁ : IsAssociatedFunctor PrLTensor.proj.{w, u} (NFin.rho 2 1) G₁)
  (K : SSet.{u + 1})
  {W : Underlying.{w, u} ⟶ fibre PrLTensor.proj.{w, u} (NFin.pt.{u + 1} 2)}
  (y : Underlying.{w, u} _⦋0⦌)

include hB hS hH hF hG₀ hG₁

/-- **Tensoring on the right with a fixed presentable quasicategory preserves colimits.** -/
theorem preservesColimitsOfShape_fold_left (h₀ : AreNaturallyEquivalent (W ≫ G₀) (𝟙 _))
    (h₁ : AreNaturallyEquivalent (W ≫ G₁) (SSet.const y)) :
    PreservesColimitsOfShape K (W ≫ F) := by
  obtain ⟨V, rfl⟩ := exists_eq_fixedVertex y
  have hp := PrLTensor.isSymmetricMonoidal_proj hB hS
  have := hp.isCoCartesianFibration.1
  have := innerFibration_toInterval V
  have : Quasicategory Underlying.{w, u} := quasicategory_fibre _ _
  obtain ⟨L, hL, hLT⟩ := exists_associatedFunctor_tensor V hB hS (hH V) F hF
  have := isIso_toPair_comp_memberFunctor V
  let j := inv (toPair V ≫ PrLTensor.memberFunctor 2 (0 : Fin 2))
  have hW : AreNaturallyEquivalent (W ≫ F) ((j ≫ toPair V) ≫ F) := by
    refine hp.areNaturallyEquivalent_fold_congr hF hF hG₀ hG₁
      (PrLTensor.isAssociatedFunctor_memberFunctor 2 0)
      (PrLTensor.isAssociatedFunctor_memberFunctor 2 1) ?_ ?_
    · rwa [Category.assoc, IsIso.inv_hom_id]
    · rwa [Category.assoc, toPair_comp_memberFunctor_one, comp_const]
  rw [Category.assoc] at hW
  refine preservesColimitsOfShape_congr (P := j ≫ L ≫ toSingle V)
    (hW.trans (hLT.comp_left j)).symm fun h x hh => ?_
  have h₁' := preservesColimitsOfShape_of_isIso j h x hh
  obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h ≫ j) (h ≫ j) (j.app _ x) rfl h₁'.1
  rw [← hc, ← ha] at h₁'
  have h₂' := (mapsToColimit_iff_isColimitCocone L c).1 (hL K _ c h₁'.sset)
  rw [hc, ha] at h₂'
  have := isIso_toSingle V
  have h₃' := preservesColimitsOfShape_of_isIso (toSingle V) _ _ h₂'
  simpa only [Category.assoc, NatTrans.comp_app, CategoryTheory.comp_apply] using h₃'

/-- **Tensoring on the left with a fixed presentable quasicategory preserves colimits.** -/
theorem preservesColimitsOfShape_fold_right (h₀ : AreNaturallyEquivalent (W ≫ G₀) (SSet.const y))
    (h₁ : AreNaturallyEquivalent (W ≫ G₁) (𝟙 _)) :
    PreservesColimitsOfShape K (W ≫ F) := by
  have hp := PrLTensor.isSymmetricMonoidal_proj hB hS
  have := hp.isCoCartesianFibration.1
  have : Quasicategory Underlying.{w, u} := quasicategory_fibre _ _
  obtain ⟨W', hW'⟩ := hp.exists_family_of_members (G := ![G₀, G₁])
    (fun i => by fin_cases i <;> assumption) ![𝟙 _, SSet.const y]
  exact preservesColimitsOfShape_congr
    (hp.areNaturallyEquivalent_fold_comm hF hG₀ hG₁ ((hW' 0).trans h₁.symm)
      ((hW' 1).trans h₀.symm))
    (preservesColimitsOfShape_fold_left hB hS hH hF hG₀ hG₁ K y (hW' 0) (hW' 1))

omit hF hG₀ hG₁ in
/-- **The functors associated to the edges of the base preserve sifted colimits.** -/
theorem preservesColimitsOfShape_of_isAssociatedFunctor (hK : SSet.IsSifted_o K)
    {s t : NFin.{u + 1} _⦋0⦌} (f : Edge s t)
    {Φ : (fibre PrLTensor.proj.{w, u} s : SSet.{u + 1}) ⟶ fibre PrLTensor.proj.{w, u} t}
    (hΦ : IsAssociatedFunctor PrLTensor.proj.{w, u} f Φ) :
    PreservesColimitsOfShape K Φ := by
  have hp := PrLTensor.isSymmetricMonoidal_proj hB hS
  have := hp.isCoCartesianFibration.1
  let C : SymmetricMonoidalInfinityCategory.{u + 1} := ⟨PrLTensor.{w, u}, PrLTensor.proj, hp⟩
  obtain ⟨G, hG, -, -, s', hs', hs''⟩ := hp.segal 2
  obtain ⟨F₂, hF₂⟩ := hp.isCoCartesianFibration.exists_isAssociatedFunctor (NFin.fold.{u + 1} 2)
  let U : SSet.{u + 1} := Underlying.{w, u}
  let π : Fin 2 → (U ⊗ U ⟶ U) := ![fst U U, snd U U]
  have hπ : lift (G 0) (G 1) ≫ Pi.lift π = Pi.lift G := by
    refine Pi.hom_ext _ _ fun i => ?_
    rw [Category.assoc, Pi.lift_π, Pi.lift_π]
    fin_cases i
    · exact lift_fst _ _
    · exact lift_snd _ _
  have hT : C.IsTensorProduct (Pi.lift π ≫ s' ≫ F₂) := by
    refine ⟨F₂, G, hF₂, hG, ?_⟩
    have h := hs'.comp_right F₂
    rw [Category.id_comp, ← hπ, Category.assoc, Category.assoc] at h
    exact h
  have hmem : ∀ (M : U ⟶ U ⊗ U) (i : Fin 2),
      AreNaturallyEquivalent ((M ≫ Pi.lift π ≫ s') ≫ G i) (M ≫ π i) := fun M i => by
    simpa using AreNaturallyEquivalent.comp_left (hs''.comp_right (Pi.π _ i)) (M ≫ Pi.lift π)
  refine SymmetricMonoidalInfinityCategory.preservesColimitsOfShape_of_isAssociatedFunctor C hK hT
    (fun y => ?_) (fun y => ?_) f hΦ
  · have e := preservesColimitsOfShape_fold_left hB hS hH hF₂ (hG 0) (hG 1) K y
      (lift_fst (C := SSet.{u + 1}) (𝟙 U) (SSet.const y) ▸
        hmem (lift (𝟙 U) (SSet.const y)) 0)
      (lift_snd (C := SSet.{u + 1}) (𝟙 U) (SSet.const y) ▸
        hmem (lift (𝟙 U) (SSet.const y)) 1)
    simpa only [Category.assoc] using e
  · have e := preservesColimitsOfShape_fold_right hB hS hH hF₂ (hG 0) (hG 1) K y
      (lift_fst (C := SSet.{u + 1}) (SSet.const y) (𝟙 U) ▸
        hmem (lift (SSet.const y) (𝟙 U)) 0)
      (lift_snd (C := SSet.{u + 1}) (SSet.const y) (𝟙 U) ▸
        hmem (lift (SSet.const y) (𝟙 U)) 1)
    simpa only [Category.assoc] using e

end FieldTheoryResults.SurfaceTFT.PairCategory
