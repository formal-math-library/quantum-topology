/-
States on the unit are 2-morphisms of its identity.
-/
import Canon.Lemmas.CircleCore.Labels.UnitSheets
import Canon.Lemmas.HigherCat.HomSpaceProduct

/-!
# States on the unit

The states on the identity of the unit map to the 2-morphisms of the theory and to the strict double
loops. Both maps agree.

## Main results

* `AdditionalLemmas.CircleCore.curve_unitLoop`: the identity of the unit is the unit, as a chain.
* `AdditionalLemmas.CircleCore.toTwoHom_unitLoop`: the two maps agree.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherFusion
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

section Chains

variable {n : ℕ} {Y : NUpleSimplicialSpace.{u} (n + 1)} (y : Y.Obj)

/-- Strict chains of length one as arrows with constant paths. -/
theorem toEndChains_comp_chainEdge :
    toEndChains ⦋1⦌ ≫ chainEdge y (𝟙 ⦋1⦌) =
      toHomSpace (strictChains.ι y ⦋1⦌) (strictChains.ι_comp_vertex _ 0)
        (strictChains.ι_comp_vertex _ 1) := by
  have h : endChainsMap y (𝟙 ⦋1⦌) = 𝟙 _ := (endChains Y y).map_id (op ⦋1⦌)
  rw [chainEdge, h, Category.id_comp]
  refine (lift_comp_hoPullbackFunctor_map _ _ _ _ _ _ (𝟙 _) _ ?_ ?_).trans (Category.id_comp _)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The strict identity is the identity. -/
theorem objMap_strictIdentities_toHom :
    objMap (toEndChains ⦋1⦌ ≫ chainEdge y (𝟙 ⦋1⦌)) (strictIdentities y ⦋1⦌) = Y.idHom y :=
  (congrArg (objMap (chainEdge y (𝟙 ⦋1⦌))) (objMap_toEndChains y ⦋1⦌)).trans
    (objMap_chainEdge_idChain y (𝟙 ⦋1⦌))

end Chains

section Unit

variable {n : ℕ} {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 3)} {m : SegalGamma}
  (hR : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L)) (e : (R.obj (0 : ℕ)).Obj)

include hR in
/-- The ends of an arrow with the unit at both ends. -/
theorem loopCellsι_end (i : Fin 2) : loopCellsι (n := n + 1) R m ≫
    (R.obj m).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op =
      HigherCat.toPoint _ ≫ (R.obj m).objPoint (gammaBase R e m) := by
  ext k l T
  obtain ⟨t, ht⟩ := (hasUnitEnd_iff hR e T.1 i).1 (T.2 i)
  obtain rfl : t = ((HigherCat.toPoint (loopCells (n := n + 1) R m)).app k).app l T :=
    SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
  exact ht.symm

/-- The arrows with the unit at both ends as strict endomorphisms of the unit. -/
def loopCellsToChains : loopCells (n := n + 1) R m ⟶ strictChains (gammaBase R e m) ⦋1⦌ :=
  strictChains.lift (loopCellsι (n := n + 1) R m) (loopCellsι_end hR e)

/-- The identity of the unit. -/
theorem objMap_loopCellsToChains :
    objMap (loopCellsToChains (m := m) hR e) (unitLoop e) = strictIdentities _ ⦋1⦌ := by
  refine Subtype.ext (Eq.trans ?_ (ι_strictIdentities (x := gammaBase R e m) ⦋1⦌).symm)
  have h := congrArg (fun t => t.app (op ⦋0⦌) e) ((R.map (SegalGamma.unitHom m)).naturality
    (toZero ((consFunctor (n + 2)).obj (⦋1⦌, zeroIndex (n + 2)))).op)
  exact h

/-- The comparison with the endomorphisms of the unit. -/
theorem loopCellsToChains_comp : loopCellsToChains (m := m) hR e ≫ toEndChains ⦋1⦌ ≫
    chainEdge _ (𝟙 ⦋1⦌) = loopCellsToHom hR e := by
  rw [toEndChains_comp_chainEdge]
  unfold loopCellsToHom toHomSpace
  exact (lift_eq_comp_lift _ _ _ rfl (toPoint_unique _ _)).symm

/-- The identity of the unit, among the endomorphisms of the unit. -/
theorem objMap_loopCellsToHom_unitLoop :
    objMap (loopCellsToHom (m := m) hR e) (unitLoop e) = (R.obj m).idHom (gammaBase R e m) := by
  have h₁ : objMap (toEndChains ⦋1⦌ ≫ chainEdge (gammaBase R e m) (𝟙 ⦋1⦌))
      (objMap (loopCellsToChains hR e) (unitLoop e)) = (R.obj m).idHom (gammaBase R e m) := by
    rw [objMap_loopCellsToChains]
    exact objMap_strictIdentities_toHom _
  have h₂ := congrArg (fun t => objMap t (unitLoop e)) (loopCellsToChains_comp (m := m) hR e)
  have key {n : ℕ} {A B C : NUpleSimplicialSpace.{u} n} (f : A ⟶ B) (g : B ⟶ C) (x : A.Obj) :
      objMap (f ≫ g) x = objMap g (objMap f x) := rfl
  exact h₂.symm.trans ((key _ _ _).trans h₁)

variable (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L)))

/-- The identity of the unit as a chain without steps. -/
theorem curve_unitLoop : curve (n := n + 1) (unitLoop (m := m) e).1 = unitObj h₀ _ := by
  let φ := (toZero ((consFunctor (n + 1)).obj (⦋0⦌, zeroIndex (n + 1)))).op
  let z := ((R.obj (0 : ℕ)).map
    (toZero ((consFunctor (n + 2)).obj (⦋1⦌, zeroIndex (n + 2)))).op).app (op ⦋0⦌) e
  have h₁ := congrArg (fun t => t.app (op ⦋0⦌) z)
    (((curryMap (R.map (SegalGamma.unitHom m))).app (op ⦋1⦌)).naturality φ)
  have h₂ (y) := congrArg (fun t => objMap t y)
    (grids_map_gamma R (SegalGamma.unitHom m) (op ⦋1⦌) (op ⦋0⦌))
  refine h₁.symm.trans ((h₂ _).symm.trans ?_)
  exact congrArg (objMap ((grids R).map (SegalGamma.unitHom m ×ₘ 𝟙 _))) (grids_zero_ext h₀
    (b := (op ⦋1⦌, op ⦋0⦌)) (k := op (zeroIndex (n + 1))) (l := op ⦋0⦌) _ _)

/-- **States on the unit as 2-morphisms** are the corresponding strict double loops. -/
theorem toTwoHom_unitLoop
    (h : objMap (𝟙 _) (objMap (loopCellsToHom (n := n + 1) hR e) (unitLoop e)) =
      (R.obj (1 : ℕ)).idHom (gammaBase R e (1 : ℕ))) :
    Fillings.toTwoHom (n := n + 1) hR e (unitLoop e) ≫ homSpaceMapOfEq (𝟙 _) h h =
      unitStates h₀ e (curve_unitLoop e h₀) ≫ toLoops := by
  have hl := objMap_loopCellsToChains (m := (1 : ℕ)) hR e
  have hk := objMap_strictIdentities_toHom (gammaBase R e (1 : ℕ))
  have h₁ := toHomSpace_comp (loopCellsToChains hR e) hl hl
    (Fillings.toLoops_source (n := n + 1) hR e)
    (Fillings.toLoops_target (n := n + 1) (unitLoop e)) (strictChains.ι_comp_vertex _ 0)
    (strictChains.ι_comp_vertex _ 1) (unitStates h₀ e (curve_unitLoop e h₀)) rfl
  have hlk : objMap (loopCellsToChains hR e ≫ toEndChains ⦋1⦌ ≫ chainEdge _ (𝟙 ⦋1⦌)) (unitLoop e) =
      (R.obj (1 : ℕ)).idHom (gammaBase R e (1 : ℕ)) :=
    (congrArg (objMap (toEndChains ⦋1⦌ ≫ chainEdge _ (𝟙 ⦋1⦌))) hl).trans hk
  have h₂ := (homSpaceMapOfEq_comp (loopCellsToHom (m := (1 : ℕ)) hR e) (𝟙 _)
    rfl rfl h h h h).symm.trans
    ((homSpaceMapOfEq_congr ((Category.comp_id _).trans (loopCellsToChains_comp hR e).symm) h h
      hlk hlk).trans (homSpaceMapOfEq_comp (loopCellsToChains hR e)
        (toEndChains ⦋1⦌ ≫ chainEdge (gammaBase R e (1 : ℕ)) (𝟙 ⦋1⦌)) hl hl hk hk _ _))
  have h₃ := toLoops_eq (x := gammaBase R e (1 : ℕ)) (h := hk)
  rw [← Category.assoc, toEndChains_comp_chainEdge] at h₃
  have paste {C : Type _} [Category C] {A B D E F G : C} {a : A ⟶ B} {b : B ⟶ D} {d : D ⟶ E}
      {p : B ⟶ F} {k : F ⟶ E} {v : A ⟶ G} {t : G ⟶ F} {l : G ⟶ E} (h₁ : a ≫ p = v ≫ t)
      (h₂ : b ≫ d = p ≫ k) (h₃ : l = t ≫ k) : (a ≫ b) ≫ d = v ≫ l := by
    rw [Category.assoc, h₂, h₃, reassoc_of% h₁]
  exact paste h₁ h₂ h₃

end Unit

end AdditionalLemmas.CircleCore
