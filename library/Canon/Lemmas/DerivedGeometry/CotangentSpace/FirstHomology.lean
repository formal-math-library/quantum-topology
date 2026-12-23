import Canon.Lemmas.Algebra.Homology.MapsToInjective
import Canon.Lemmas.DerivedGeometry.CotangentSpace.ChainMaps
import Canon.Lemmas.InfinityCat.EquivalenceOverBaseChange
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeformationFibration
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.SingleDegree

/-!
# The first homology of a cotangent space

Over a field the maps from a complex to a suspended module are, up to homotopy, the linear maps
from its first homology to the module. So the first homology of the cotangent space of a prestack
at a point over a field `K` pairs perfectly with the deformations of the point over `K ⊕ V[1]`.

## Main results

* `DerivedGeometry.exists_components_equiv_hom`: the maps to suspended modules.
* `DerivedGeometry.exists_isDeformationPairing`: the pairing.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat CommDGAlgCat EnrichedDGCategory
  LanglandsSpectral HomologicalComplex
open DerivedGeometry.Prestack (IsCotangentSpace)

noncomputable section

namespace DerivedGeometry

section Functionals

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k} {L : ChainComplex (ModuleCat.{u} K) ℤ}

/-- Modules over a field are injective. -/
theorem injective_of_isField (hK : IsField K) (V : ModuleCat.{u} K) : Injective V := by
  let := hK.toField
  exact (Module.injective_iff_injective_object K V).1 (Module.injective_of_isSemisimpleRing K V)

variable (K) in
/-- The normalised chains of a suspended module are the module in cohomological degree `-1`. -/
def suspendedSingleIso : (suspendedModules K ⋙ normalisedChains K) ⋙
      (ChainComplex.cochainComplexEquivalence (ModuleCat.{u} K)).functor ≅
    single (ModuleCat.{u} K) (ComplexShape.up ℤ) (-1) :=
  (Functor.isoWhiskerRight (oneNormalisedIso K) _).symm ≪≫
    singleIsoOfVanishing (-1) (by simp)
      (oneComplexes ⋙ (ChainComplex.cochainComplexEquivalence (ModuleCat.{u} K)).functor)
      (fun A n hn => (isZero_single_obj_X (ComplexShape.down ℤ) 1 A (-n) (by omega)).of_iso
        ((HomologicalComplex.eval _ _ (-n)).mapIso (oneSingleIso.app A)))
      (NatIso.ofComponents (fun A => Iso.refl A)
        fun f => (Category.comp_id f).trans (Category.id_comp f).symm)

/-- The linear map on the first homology of a chain map to a suspended module. -/
def firstFunctional {V : ModuleCat.{u} K}
    (φ : reindexUp _ L ⟶ reindexUp _ ((normalisedChains K).obj ((suspendedModules K).obj V))) :
    (reindexUp _ L).homology (-1) ⟶ V :=
  homologyMap (φ ≫ (suspendedSingleIso K).hom.app V) (-1) ≫
    (singleObjHomologySelfIso (ComplexShape.up ℤ) (-1) V).hom

/-- Transport along a linear map composes with it. -/
theorem IsChainMapOf.firstFunctional_eq {V W : ModuleCat.{u} K} {ψ : V ⟶ W}
    {a : (objectFibre (mapsFromOver L) ((suspendedModules K).obj V)) _⦋0⦌}
    {b : (objectFibre (mapsFromOver L) ((suspendedModules K).obj W)) _⦋0⦌} {φ χ}
    (ha : IsChainMapOf a φ) (hb : IsChainMapOf b χ)
    (h : (componentsFunctor (leftFibrations_mapsFromOver L)).map ((suspendedModules K).map ψ)
      (π₀.mk a) = π₀.mk b) : firstFunctional χ = firstFunctional φ ≫ ψ := by
  obtain ⟨H⟩ := ha.nonempty_homotopy hb
    (exists_transports_of_map_eq (leftFibrations_mapsFromOver L) _ h)
  have hn : (ChainComplex.cochainComplexEquivalence (ModuleCat.{u} K)).functor.map
      ((normalisedChains K).map ((suspendedModules K).map ψ)) ≫ (suspendedSingleIso K).hom.app W =
        (suspendedSingleIso K).hom.app V ≫ (single _ _ (-1)).map ψ :=
    (suspendedSingleIso K).hom.naturality ψ
  rw [firstFunctional, firstFunctional, ← (H.compRight _).homologyMap_eq, Category.assoc, hn,
    ← Category.assoc, HomologicalComplex.homologyMap_comp, Category.assoc,
    singleObjHomologySelfIso_hom_naturality, Category.assoc]

/-- **The maps from a complex of vector spaces to suspended modules are the linear maps on its
first homology**, naturally in the module. -/
theorem exists_components_equiv_hom (hK : IsField K) :
    ∃ ρ : ∀ V : ModuleCat.{u} K,
        π₀ (objectFibre (mapsFromOver L) ((suspendedModules K).obj V)) ≃
          ((reindexUp _ L).homology (-1) ⟶ V),
      ∀ {V W : ModuleCat.{u} K} (ψ : V ⟶ W) c, ρ W ((componentsFunctor
        (leftFibrations_mapsFromOver L)).map ((suspendedModules K).map ψ) c) = ρ V c ≫ ψ := by
  choose φ hφ using fun V : ModuleCat.{u} K => fun a : (objectFibre (mapsFromOver L)
    ((suspendedModules K).obj V)) _⦋0⦌ => exists_isChainMapOf a
  let r {V : ModuleCat.{u} K} (c : π₀ (objectFibre (mapsFromOver L)
    ((suspendedModules K).obj V))) := (π₀.mk_surjective c).choose
  have hr : ∀ {V : ModuleCat.{u} K} (c : π₀ (objectFibre (mapsFromOver L)
    ((suspendedModules K).obj V))), π₀.mk (r c) = c := fun c => (π₀.mk_surjective c).choose_spec
  refine ⟨fun V => Equiv.ofBijective (fun c => firstFunctional (φ V (r c))) ⟨fun c c' h => ?_,
    fun l => ?_⟩, fun ψ c => (hφ _ _).firstFunctional_eq (hφ _ _)
      ((congrArg _ (hr c)).trans (hr _).symm)⟩
  · have := injective_of_isField hK V
    have e : ∀ f : reindexUp _ L ⟶ reindexUp _ ((normalisedChains K).obj
        ((suspendedModules K).obj V)),
        (f ≫ (suspendedSingleIso K).hom.app V) ≫ (suspendedSingleIso K).inv.app V = f := fun f =>
      (Category.assoc _ _ _).trans ((congrArg (f ≫ ·)
        ((suspendedSingleIso K).hom_inv_id_app V)).trans (Category.comp_id f))
    obtain ⟨H⟩ := CochainComplex.nonempty_homotopy_to_single ((cancel_mono _).1 h)
    exact (hr c).symm.trans (((hφ V (r c)).π₀_mk_eq (hφ V (r c'))
      ((Homotopy.ofEq (e _).symm).trans ((H.compRight ((suspendedSingleIso K).inv.app V)).trans
        (Homotopy.ofEq (e _))))).trans (hr c'))
  · have := injective_of_isField hK V
    obtain ⟨g, hg⟩ := CochainComplex.exists_homologyMap_single_eq l
    obtain ⟨a, ha⟩ := exists_point_isChainMapOf (g ≫ (suspendedSingleIso K).inv.app V)
    let F := componentsFunctor (leftFibrations_mapsFromOver L)
    refine ⟨π₀.mk a, (ha.firstFunctional_eq (ψ := 𝟙 V) (hφ _ _)
      ((ConcreteCategory.congr_hom ((congrArg F.map ((suspendedModules K).map_id V)).trans
        (F.map_id _)) (π₀.mk a)).trans (hr _).symm)).trans
      ((Category.comp_id _).trans (Eq.trans (congrArg (fun f => homologyMap f (-1) ≫ _) ?_) hg))⟩
    exact (Category.assoc _ _ _).trans ((congrArg (g ≫ ·)
      ((suspendedSingleIso K).inv_hom_id_app V)).trans (Category.comp_id g))

end Functionals

/-- An equivalence of left fibrations over a category is bijective on components. -/
theorem bijective_componentsMap_app {C : Type (u + 1)} [Category.{u} C]
    {D D' : Over (nerve C : SSet.{u + 1})} (hD : leftFibrations D.hom) (hD' : leftFibrations D'.hom)
    {f : D ⟶ D'} (hf : IsEquivalenceOver D.hom D'.hom f.left) (x : C) :
    Function.Bijective ((componentsMap hD hD' f).app x) := by
  have := hD.innerFibration
  have := hD'.innerFibration
  have := kanComplex_fibre_of_leftFibration hD (objectVertex x)
  have := kanComplex_fibre_of_leftFibration hD' (objectVertex x)
  have := HigherCat.kanComplex_stdSimplex_zero.{u + 1}
  exact ((SSet.isEquivalence_iff_isWeakEquivalence _).1 (hf.isEquivalence_baseChange
    (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _) (pullback.lift_fst _ _ _)
    ((pullback.lift_snd _ _ _).trans (Category.comp_id _)))).bijective_mapπ₀

variable {k : Type u} [Field k] [CharZero k] {K : CommAlgCat.{u} k} {Y : Prestack k}
  {σ : Y.points _⦋0⦌} {L : ChainComplex (ModuleCat.{u} K) ℤ}

/-- **The first homology of the cotangent space at a point pairs perfectly with the deformations of
the point over `K ⊕ V[1]`.** -/
theorem exists_isDeformationPairing (hK : IsField K) (hL : IsCotangentSpace K Y σ L) :
    ∃ β : ∀ m : ℕ, ShiftDeformation K (Fin m → K) σ →
      (reindexUp _ L).homology (-1) →ₗ[K] (Fin m → K), IsDeformationPairing β := by
  obtain ⟨hσ, -, -, e, he⟩ := hL
  have hD := leftFibrations_deformationsOver (K := K) hσ
  have hL := leftFibrations_mapsFromOver L
  let f : deformationsOver K Y σ ⟶ mapsFromOver L := Over.homMk e he.1
  have hf := bijective_componentsMap_app hD hL (f := f) he
  obtain ⟨ρ, hρ⟩ := exists_components_equiv_hom (L := L) hK
  let b (m : ℕ) (d : ShiftDeformation K (Fin m → K) σ) :
      (reindexUp _ L).homology (-1) ⟶ ModuleCat.of K (Fin m → K) :=
    ρ _ ((componentsMap hD hL f).app _ (bridgeComponent hσ d))
  refine ⟨fun m d => (b m d).hom, ⟨fun h => ?_, fun ψ d d' h => ?_, fun l => ?_, fun h => ?_⟩⟩
  · exact congrArg (fun c => (ρ _ ((componentsMap hD hL f).app _ c)).hom)
      ((bridgeComponent_eq_iff hσ).2 h)
  · refine congrArg ModuleCat.Hom.hom (Eq.trans (congrArg (ρ _) ?_) (hρ (ModuleCat.ofHom ψ) _))
    exact (congrArg _ (componentsFunctor_map_bridgeComponent hσ hD ψ h).symm).trans
      (ConcreteCategory.congr_hom ((componentsMap hD hL f).naturality _) _)
  · obtain ⟨c, hc⟩ := (hf _).2 ((ρ (ModuleCat.of K (Fin 1 → K))).symm
      (ModuleCat.ofHom (LinearMap.pi fun _ => l)))
    obtain ⟨d, rfl⟩ := surjective_bridgeComponent (V := Fin 1 → K) hσ c
    exact ⟨d, fun s => congrArg (fun g : _ ⟶ ModuleCat.of K (Fin 1 → K) => g.hom s 0)
      ((congrArg (ρ _) hc).trans ((ρ _).apply_symm_apply _))⟩
  · exact (bridgeComponent_eq_iff hσ).1 ((hf _).1 ((ρ _).injective (ModuleCat.hom_ext h)))

end DerivedGeometry

end
