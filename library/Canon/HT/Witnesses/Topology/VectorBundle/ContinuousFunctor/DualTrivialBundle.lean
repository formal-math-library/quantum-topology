import Canon.Topology.VectorBundle.ContinuousFunctor
import Mathlib.Topology.VectorBundle.Constructions
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Basic

open CategoryTheory Bundle Topology FGModuleCat RealIsoCat

section DualTrivialThree

noncomputable abbrev Bundle.dualTrivThreeFunctor : (Fin 1 → RealIsoCat.{0}) ⥤ RealIsoCat.{0} :=
  Pi.eval (fun _ : Fin 1 => RealIsoCat.{0}) 0 ⋙ dualFunctor

abbrev Bundle.DualTrivThreeFiber : ℝ → Type :=
  FunctorBundle (Pi.eval (fun _ : Fin 1 => RealIsoCat.{0}) 0 ⋙ dualFunctor)
    (fun (b : ℝ) _ => mk (Bundle.Trivial ℝ (Fin 3 → ℝ) b))

abbrev Bundle.DualTrivThreeTotal : Type :=
  TotalSpace (Module.Dual ℝ (Fin 3 → ℝ)) Bundle.DualTrivThreeFiber

theorem Bundle.dualTrivThreeTotal_topology_eq :
    (inferInstance : TopologicalSpace Bundle.DualTrivThreeTotal) =
      functorBundleTopology Bundle.dualTrivThreeFunctor (V := fun _ => mk (Fin 3 → ℝ))
        fun _ => linearCoordSystems (Fin 3 → ℝ) (Bundle.Trivial ℝ (Fin 3 → ℝ)) :=
  rfl

noncomputable def Bundle.dualTrivThreeCoordEquiv :
    Module.Dual ℝ (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
  ((Pi.basisFun ℝ (Fin 3)).constr (M' := ℝ) ℝ).symm

noncomputable local instance Bundle.dualTrivThreeNormedAddCommGroup :
    NormedAddCommGroup (Module.Dual ℝ (Fin 3 → ℝ)) :=
  NormedAddCommGroup.induced (Module.Dual ℝ (Fin 3 → ℝ)) (Fin 3 → ℝ)
    Bundle.dualTrivThreeCoordEquiv Bundle.dualTrivThreeCoordEquiv.injective

noncomputable local instance Bundle.dualTrivThreeNormedSpace :
    NormedSpace ℝ (Module.Dual ℝ (Fin 3 → ℝ)) :=
  NormedSpace.induced ℝ (Module.Dual ℝ (Fin 3 → ℝ)) (Fin 3 → ℝ) Bundle.dualTrivThreeCoordEquiv

theorem Bundle.dualTrivThree_isModuleTopology :
    IsModuleTopology ℝ (Module.Dual ℝ (Fin 3 → ℝ)) :=
  isModuleTopologyOfFiniteDimensional

theorem Bundle.dualTrivThree_continuous_coordInv
    (c0 : LocalCoordSystem (mk (Fin 3 → ℝ)) fun b : ℝ => mk (Bundle.Trivial ℝ (Fin 3 → ℝ) b))
    (hc0 : c0 ∈ linearCoordSystems (Fin 3 → ℝ) (Bundle.Trivial ℝ (Fin 3 → ℝ)))
    (w : Fin 3 → ℝ) :
    Continuous fun b : c0.baseSet => ((toLinearEquiv (c0.iso b.1 b.2)).symm w : Fin 3 → ℝ) := by
  obtain ⟨p, rfl⟩ := hc0
  have hmk : Continuous fun b : ℝ =>
      (⟨b, w⟩ : TotalSpace (Fin 3 → ℝ) (Bundle.Trivial ℝ (Fin 3 → ℝ))) :=
    (Bundle.Trivial.homeomorphProd ℝ (Fin 3 → ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have he : Continuous fun b : p.1.baseSet => (p.1 ⟨b.1, w⟩).2 :=
    continuous_snd.comp (p.1.continuousOn.comp_continuous (hmk.comp continuous_subtype_val)
      fun b => p.1.mem_source.2 b.2)
  exact he

def Bundle.dualTrivThreeToProd (x : Bundle.DualTrivThreeTotal) :
    ℝ × Module.Dual ℝ (Fin 3 → ℝ) :=
  (x.proj, x.2)

def Bundle.dualTrivThreeOfProd (p : ℝ × Module.Dual ℝ (Fin 3 → ℝ)) :
    Bundle.DualTrivThreeTotal :=
  ⟨p.1, p.2⟩

theorem Bundle.dualTrivThree_chart_coord
    (c : ∀ _ : Fin 1, LocalCoordSystem (mk (Fin 3 → ℝ))
      fun b : ℝ => mk (Bundle.Trivial ℝ (Fin 3 → ℝ) b))
    (q : {b // ∀ i, b ∈ (c i).baseSet} ×
      FunctorModel Bundle.dualTrivThreeFunctor (fun _ => mk (Fin 3 → ℝ)))
    (j : Fin 3) :
    Bundle.dualTrivThreeCoordEquiv
        (Bundle.dualTrivThreeToProd (functorChart (T := Bundle.dualTrivThreeFunctor) c q)).2 j =
      (show (Fin 3 → ℝ) →ₗ[ℝ] ℝ from q.2)
        ((toLinearEquiv ((c 0).iso q.1.1 (q.1.2 0))).symm (Pi.basisFun ℝ (Fin 3) j)) :=
  rfl

theorem Bundle.dualTrivThree_continuous_chart_coord
    (c : ∀ _ : Fin 1, LocalCoordSystem (mk (Fin 3 → ℝ))
      fun b : ℝ => mk (Bundle.Trivial ℝ (Fin 3 → ℝ) b))
    (hc : ∀ i, c i ∈ linearCoordSystems (Fin 3 → ℝ) (Bundle.Trivial ℝ (Fin 3 → ℝ)))
    (j : Fin 3) :
    Continuous fun q : {b // ∀ i, b ∈ (c i).baseSet} ×
        FunctorModel Bundle.dualTrivThreeFunctor (fun _ => mk (Fin 3 → ℝ)) =>
      Bundle.dualTrivThreeCoordEquiv
        (Bundle.dualTrivThreeToProd (functorChart (T := Bundle.dualTrivThreeFunctor) c q)).2 j := by
  have hM : IsModuleTopology ℝ
      (FunctorModel Bundle.dualTrivThreeFunctor fun _ => mk (Fin 3 → ℝ)) := ⟨rfl⟩
  let evM : FunctorModel Bundle.dualTrivThreeFunctor (fun _ => mk (Fin 3 → ℝ)) →ₗ[ℝ]
      (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun φ => φ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hev := IsModuleTopology.continuous_bilinear_of_finite_left evM
  have hbase : Continuous fun q : {b // ∀ i, b ∈ (c i).baseSet} ×
      FunctorModel Bundle.dualTrivThreeFunctor (fun _ => mk (Fin 3 → ℝ)) =>
        (⟨q.1.1, q.1.2 0⟩ : (c 0).baseSet) :=
    (continuous_subtype_val.comp continuous_fst).subtype_mk _
  refine (hev.comp (continuous_snd.prodMk ((Bundle.dualTrivThree_continuous_coordInv (c 0) (hc 0)
    (Pi.basisFun ℝ (Fin 3) j)).comp hbase))).congr fun q => ?_
  exact (Bundle.dualTrivThree_chart_coord c q j).symm

theorem Bundle.continuous_dualTrivThreeToProd : Continuous Bundle.dualTrivThreeToProd := by
  show Continuous[functorBundleTopology Bundle.dualTrivThreeFunctor (V := fun _ => mk (Fin 3 → ℝ))
    (fun _ => linearCoordSystems (Fin 3 → ℝ) (Bundle.Trivial ℝ (Fin 3 → ℝ))), _]
    Bundle.dualTrivThreeToProd
  refine continuous_iSup_dom.2 fun c => continuous_iSup_dom.2 fun hc =>
    continuous_coinduced_dom.2 ?_
  have hcon : Continuous (Bundle.dualTrivThreeCoordEquiv.symm :
      (Fin 3 → ℝ) → Module.Dual ℝ (Fin 3 → ℝ)) :=
    IsModuleTopology.continuous_of_linearMap Bundle.dualTrivThreeCoordEquiv.symm.toLinearMap
  have h2 := (hcon.comp (continuous_pi (Bundle.dualTrivThree_continuous_chart_coord c hc))).congr
    fun q => Bundle.dualTrivThreeCoordEquiv.symm_apply_apply
      (Bundle.dualTrivThreeToProd (functorChart (T := Bundle.dualTrivThreeFunctor) c q)).2
  have h1 : Continuous fun q : {b // ∀ i, b ∈ (c i).baseSet} ×
      FunctorModel Bundle.dualTrivThreeFunctor (fun _ => mk (Fin 3 → ℝ)) =>
        (Bundle.dualTrivThreeToProd (functorChart (T := Bundle.dualTrivThreeFunctor) c q)).1 :=
    continuous_subtype_val.comp continuous_fst
  exact h1.prodMk h2

noncomputable def Bundle.dualTrivThreeGlobalCoord :
    ∀ _ : Fin 1, LocalCoordSystem (mk (Fin 3 → ℝ))
      fun b : ℝ => mk (Bundle.Trivial ℝ (Fin 3 → ℝ) b) := fun _ =>
  ⟨(Bundle.Trivial.trivialization ℝ (Fin 3 → ℝ)).baseSet,
    (Bundle.Trivial.trivialization ℝ (Fin 3 → ℝ)).open_baseSet,
    fun b hb => homMk ((Bundle.Trivial.trivialization ℝ (Fin 3 → ℝ)).linearEquivAt ℝ b hb).symm⟩

noncomputable def Bundle.dualTrivThreeIdDM : Module.Dual ℝ (Fin 3 → ℝ) →ₗ[ℝ]
    FunctorModel Bundle.dualTrivThreeFunctor (fun _ => mk (Fin 3 → ℝ)) :=
  { toFun := fun φ => φ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

theorem Bundle.dualTrivThree_globalChart_apply (p : ℝ × Module.Dual ℝ (Fin 3 → ℝ)) :
    functorChart (T := Bundle.dualTrivThreeFunctor) Bundle.dualTrivThreeGlobalCoord
        ((⟨p.1, fun _ => Set.mem_univ p.1⟩ :
          {b // ∀ i, b ∈ (Bundle.dualTrivThreeGlobalCoord i).baseSet}),
          Bundle.dualTrivThreeIdDM p.2) =
      Bundle.dualTrivThreeOfProd p := by
  apply congrArg (TotalSpace.mk (F := Module.Dual ℝ (Fin 3 → ℝ))
    (E := Bundle.DualTrivThreeFiber) p.1)
  exact LinearMap.ext fun _ => rfl

theorem Bundle.continuous_dualTrivThreeOfProd : Continuous Bundle.dualTrivThreeOfProd := by
  have hc : ∀ i, Bundle.dualTrivThreeGlobalCoord i ∈
      linearCoordSystems (Fin 3 → ℝ) (Bundle.Trivial ℝ (Fin 3 → ℝ)) :=
    fun _ => ⟨⟨Bundle.Trivial.trivialization ℝ (Fin 3 → ℝ), inferInstance⟩, rfl⟩
  have hchart : Continuous[_, functorBundleTopology Bundle.dualTrivThreeFunctor
      (fun _ => linearCoordSystems (Fin 3 → ℝ) (Bundle.Trivial ℝ (Fin 3 → ℝ)))]
      (functorChart (T := Bundle.dualTrivThreeFunctor) Bundle.dualTrivThreeGlobalCoord) :=
    continuous_iff_coinduced_le.2 (le_iSup₂_of_le Bundle.dualTrivThreeGlobalCoord hc le_rfl)
  have hM : IsModuleTopology ℝ
      (FunctorModel Bundle.dualTrivThreeFunctor fun _ => mk (Fin 3 → ℝ)) := ⟨rfl⟩
  have := IsModuleTopology.topologicalAddGroup ℝ
    (FunctorModel Bundle.dualTrivThreeFunctor fun _ => mk (Fin 3 → ℝ))
  have hg : Continuous fun p : ℝ × Module.Dual ℝ (Fin 3 → ℝ) =>
      ((⟨p.1, fun _ => Set.mem_univ p.1⟩ :
        {b // ∀ i, b ∈ (Bundle.dualTrivThreeGlobalCoord i).baseSet}),
        Bundle.dualTrivThreeIdDM p.2) :=
    (continuous_fst.subtype_mk _).prodMk
      ((LinearMap.continuous_of_finiteDimensional Bundle.dualTrivThreeIdDM).comp continuous_snd)
  exact (hchart.comp hg).congr Bundle.dualTrivThree_globalChart_apply

noncomputable def Bundle.dualTrivThreeHomeomorph :
    Bundle.DualTrivThreeTotal ≃ₜ ℝ × Module.Dual ℝ (Fin 3 → ℝ) where
  toFun := Bundle.dualTrivThreeToProd
  invFun := Bundle.dualTrivThreeOfProd
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Bundle.continuous_dualTrivThreeToProd
  continuous_invFun := Bundle.continuous_dualTrivThreeOfProd

noncomputable def Bundle.dualTrivThreeFiberHomeomorph (b : ℝ) :
    Bundle.DualTrivThreeFiber b ≃ₜ Module.Dual ℝ (Fin 3 → ℝ) :=
  haveI : IsModuleTopology ℝ (Bundle.DualTrivThreeFiber b) := ⟨rfl⟩
  haveI := IsModuleTopology.topologicalAddGroup ℝ (Bundle.DualTrivThreeFiber b)
  let L : Bundle.DualTrivThreeFiber b ≃ₗ[ℝ] Module.Dual ℝ (Fin 3 → ℝ) :=
    { toFun := fun v => v, invFun := fun v => v, map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  { toEquiv := L.toEquiv
    continuous_toFun := IsModuleTopology.continuous_of_linearMap L.toLinearMap
    continuous_invFun := LinearMap.continuous_of_finiteDimensional L.symm.toLinearMap }

noncomputable def Bundle.dualTrivThreeTrivialization :
    Trivialization (Module.Dual ℝ (Fin 3 → ℝ))
      (π (Module.Dual ℝ (Fin 3 → ℝ)) Bundle.DualTrivThreeFiber) where
  toOpenPartialHomeomorph := Bundle.dualTrivThreeHomeomorph.toOpenPartialHomeomorph
  baseSet := Set.univ
  open_baseSet := isOpen_univ
  source_eq := rfl
  target_eq := Set.univ_prod_univ.symm
  proj_toFun _ _ := rfl

local instance Bundle.dualTrivThreeTrivialization_isLinear :
    Bundle.dualTrivThreeTrivialization.IsLinear ℝ where
  linear _ _ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem Bundle.dualTrivThreeTrivialization_coordChangeL (b : ℝ) :
    Bundle.dualTrivThreeTrivialization.coordChangeL ℝ Bundle.dualTrivThreeTrivialization b =
      ContinuousLinearEquiv.refl ℝ (Module.Dual ℝ (Fin 3 → ℝ)) := by
  ext v
  rw [Trivialization.coordChangeL_apply']
  exacts [rfl, ⟨Set.mem_univ _, Set.mem_univ _⟩]

noncomputable local instance Bundle.dualTrivThreeFiberBundle :
    FiberBundle (Module.Dual ℝ (Fin 3 → ℝ)) Bundle.DualTrivThreeFiber where
  totalSpaceMk_isInducing' b :=
    Bundle.dualTrivThreeHomeomorph.symm.isInducing.comp
      (isInducing_const_prod.2 (Bundle.dualTrivThreeFiberHomeomorph b).isInducing)
  trivializationAtlas' := {Bundle.dualTrivThreeTrivialization}
  trivializationAt' _ := Bundle.dualTrivThreeTrivialization
  mem_baseSet_trivializationAt' := Set.mem_univ
  trivialization_mem_atlas' _ := Set.mem_singleton _

theorem Bundle.dualTrivThree_vectorBundle :
    VectorBundle ℝ (Module.Dual ℝ (Fin 3 → ℝ)) Bundle.DualTrivThreeFiber where
  trivialization_linear' e he := by
    obtain rfl : e = Bundle.dualTrivThreeTrivialization := he.out
    exact Bundle.dualTrivThreeTrivialization_isLinear
  continuousOn_coordChange' e e' he he' := by
    obtain rfl : e = Bundle.dualTrivThreeTrivialization := he.out
    obtain rfl : e' = Bundle.dualTrivThreeTrivialization := he'.out
    simp only [Bundle.dualTrivThreeTrivialization_coordChangeL]
    exact continuous_const.continuousOn

theorem Bundle.dualTrivThree_trivializationAt_baseSet (b : ℝ) :
    (trivializationAt (Module.Dual ℝ (Fin 3 → ℝ)) Bundle.DualTrivThreeFiber b).baseSet =
      Set.univ :=
  rfl

theorem Bundle.functorBundle_dual_trivial_vectorBundle_model :
    VectorBundle ℝ (Module.Dual ℝ (Fin 3 → ℝ))
        (FunctorBundle (Pi.eval (fun _ : Fin 1 => RealIsoCat.{0}) 0 ⋙ dualFunctor)
          (fun (b : ℝ) _ => mk (Bundle.Trivial ℝ (Fin 3 → ℝ) b))) ∧
      ∃ H : TotalSpace (Module.Dual ℝ (Fin 3 → ℝ))
          (FunctorBundle (Pi.eval (fun _ : Fin 1 => RealIsoCat.{0}) 0 ⋙ dualFunctor)
            (fun (b : ℝ) _ => mk (Bundle.Trivial ℝ (Fin 3 → ℝ) b))) ≃ₜ
          ℝ × Module.Dual ℝ (Fin 3 → ℝ),
        (∀ x, (H x).1 = x.proj) ∧
          ∀ b : ℝ, IsLinearMap ℝ fun v : FunctorBundle
            (Pi.eval (fun _ : Fin 1 => RealIsoCat.{0}) 0 ⋙ dualFunctor)
            (fun (b : ℝ) _ => mk (Bundle.Trivial ℝ (Fin 3 → ℝ) b)) b => (H ⟨b, v⟩).2 :=
  ⟨Bundle.dualTrivThree_vectorBundle, Bundle.dualTrivThreeHomeomorph, fun _ => rfl,
    fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩

end DualTrivialThree
