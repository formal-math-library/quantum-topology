import Canon.ClassicalLanglands.DiscreteDModule
import Canon.DerivedGeometry.DModulePullback

/-!
# D-modules on two points

On two rational points the module supported on one of them, the constant map to the other point,
the zero module and zero maps of D-modules over maps.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite DerivedGeometry Limits

namespace ClassicalLanglands.TwoPoints

variable (k : Type) [Field k]

/-- Two rational points. -/
abbrev space : Over (Spec (CommRingCat.of k)) :=
  discretePoints k Bool

/-- The map sending both points to the first one. -/
def toFirst : space k ⟶ space k :=
  Over.homMk (Sigma.desc fun _ : Bool => pointInclusion k false)
    (Sigma.hom_ext _ _ fun b => by
      change Sigma.ι _ b ≫ Sigma.desc _ ≫ (discretePoints k Bool).hom = _
      rw [Sigma.ι_desc_assoc, pointInclusion_hom]
      exact (pointInclusion_hom k b).symm)

/-- The line at the second point. -/
abbrev skyscraper : SheafOfModules.{0} (differentialOperatorSheaf (space k)) :=
  ofFamily k fun b : Bool => ModuleCat.of k (Fin (cond b 1 0) → k)

/-- The zero module. -/
abbrev zeroModule : SheafOfModules.{0} (differentialOperatorSheaf (space k)) :=
  ofFamily k fun _ : Bool => ModuleCat.of k PUnit

theorem subsingleton_zeroModule (U : (space k).left.Opens) :
    Subsingleton (DSections (zeroModule k) U) :=
  inferInstanceAs (Subsingleton (PointsIn k U → PUnit))

variable {k}

theorem operatorSMul_zero {Y : Over (Spec (CommRingCat.of k))}
    (N : SheafOfModules.{0} (differentialOperatorSheaf Y)) {U : Y.left.Opens}
    (v : differentialOperatorsOn Y U) : operatorSMul N v 0 = 0 :=
  smul_zero (A := N.val.obj (op U))
    (show (differentialOperatorSheaf Y).obj.obj (op U) from v)

/-- The zero map of D-modules over a map of schemes. -/
def zeroMap {X Y : Over (Spec (CommRingCat.of k))} (f : Y ⟶ X)
    (M : SheafOfModules.{0} (differentialOperatorSheaf X))
    (N : SheafOfModules.{0} (differentialOperatorSheaf Y)) : DModuleMap f M N where
  app _ := 0
  app_restrict _ _ := (map_zero _).symm
  app_smul _ _ _ := (operatorSMul_zero _ _).symm
  app_derivative U m r a n _ := fun U' h v _ => by
    have h0 : restrictDSection N h (0 : DSections N (f.left ⁻¹ᵁ U)) = 0 := map_zero _
    refine ((congrArg (operatorSMul N v) h0).trans (operatorSMul_zero N v)).trans ?_
    exact (Finset.sum_eq_zero fun i _ => (congrArg _ h0).trans (operatorSMul_zero N _)).symm

theorem toFirst_preimage_component :
    (toFirst k).left ⁻¹ᵁ component k (Y := Bool) false = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨⟨b, x⟩, rfl⟩ := (sigmaMk fun _ : Bool => Spec (CommRingCat.of k)).surjective z
  refine (mem_component k).2 ⟨x, ?_⟩
  change _ = (toFirst k).left.base _
  rw [sigmaMk_mk]
  exact (congrArg (fun g : Spec (CommRingCat.of k) ⟶ (space k).left => g.base x)
    (Sigma.ι_desc (fun _ : Bool => pointInclusion k false) b).symm).trans
      (Scheme.Hom.comp_apply _ _ _)

/-- A map over the constant map to the first point out of the skyscraper at the second is zero. -/
theorem app_toFirst_eq_zero {N : SheafOfModules.{0} (differentialOperatorSheaf (space k))}
    (φ : DModuleMap (toFirst k) (skyscraper k) N) (U : (space k).left.Opens)
    (m : DSections (skyscraper k) U) : φ.app U m = 0 := by
  by_cases h : component k (Y := Bool) false ≤ U
  · have hs : Subsingleton (DSections (skyscraper k) (component k (Y := Bool) false)) := by
      refine ⟨fun s t => funext fun y => funext fun i => ?_⟩
      have hy : y.1 = false := (component_le_component_iff k).1 y.2
      exact absurd i.2 (by simp [hy])
    have e := φ.app_restrict h m
    rw [Subsingleton.elim (restrictDSection (skyscraper k) h m) 0, map_zero] at e
    have hle : (toFirst k).left ⁻¹ᵁ U ≤ (toFirst k).left ⁻¹ᵁ component k (Y := Bool) false := by
      rw [toFirst_preimage_component]
      exact le_top
    have e' := congrArg (restrictDSection N hle) e
    rw [map_zero] at e'
    refine (Eq.trans ?_ e'.symm)
    refine ((ConcreteCategory.congr_hom (N.val.presheaf.map_id _) _).symm.trans ?_)
    exact ConcreteCategory.congr_hom (N.val.presheaf.map_comp
      (homOfLE (((TopologicalSpace.Opens.map (toFirst k).left.base).map (homOfLE h)).le)).op
      (homOfLE hle).op) (φ.app U m)
  · have hbot : (toFirst k).left ⁻¹ᵁ U = ⊥ := eq_bot_iff.2 fun z hz => h (by
      refine component_le_of_mem k (y := false) ?_ hz
      exact (toFirst_preimage_component (k := k)).ge (show z ∈ (⊤ : (space k).left.Opens) from trivial))
    have hs := subsingleton_obj_bot k N
    revert hs
    rw [← hbot]
    exact fun hs => Subsingleton.elim (α := DSections N ((toFirst k).left ⁻¹ᵁ U)) _ _

theorem exists_ne_zero :
    ∃ m : DSections (skyscraper k) (component k (Y := Bool) true), m ≠ 0 :=
  ⟨(fun y i => (1 : k) : ∀ y : PointsIn k (component k (Y := Bool) true),
      Fin (cond y.1 1 0) → k),
    fun h => one_ne_zero (congrFun (congrFun h ⟨true, le_rfl⟩) (0 : Fin 1))⟩

end ClassicalLanglands.TwoPoints

end
