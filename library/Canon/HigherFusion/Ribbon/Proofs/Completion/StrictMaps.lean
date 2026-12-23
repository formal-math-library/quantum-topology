import Canon.Bridge.Proofs.HigherCat.Completion.Universal
import Canon.HigherFusion.Ribbon.Proofs.Completion.Homotopy

/-!
# Coherent transformations as strict maps

A coherent transformation is a strict map into the replacement of its target.  Its components, its
components in path components and its restrictions are read on that map.

## Main definitions

* `StatementNotions.RibbonCompletion.strictMap`: the strict map of a coherent transformation.

## Main results

* `StatementNotions.RibbonCompletion.isLevelwiseWeakEquivalence_strictMap_iff`
* `StatementNotions.RibbonCompletion.π₀_mk_eq_iff`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CartesianMonoidalCategory (fst lift lift_fst lift_fst_assoc)
open Canon (mapSpace)

noncomputable section

namespace StatementNotions.RibbonCompletion

variable {J : Type} [SmallCategory J] {F G : J ⥤ SSet.{0}}

/-- Every coherent transformation is given by a strict map into the replacement. -/
theorem exists_strictMap (φ : (coherentNat F G) _⦋0⦌) :
    ∃ u : F ⟶ Canon.InjectiveReplacement.obj G,
      (Bridge.coherentNatIso F G).hom.app _ φ = mapSpace.ofHom u := by
  obtain ⟨u, hu⟩ :=
    Canon.mapSpace.ofHom_surjective ((Bridge.coherentNatIso F G).hom.app _ φ)
  exact ⟨u, hu.symm⟩

/-- The strict map of a coherent transformation. -/
def strictMap (φ : (coherentNat F G) _⦋0⦌) : F ⟶ Canon.InjectiveReplacement.obj G :=
  (exists_strictMap φ).choose

/-- The strict map as a vertex of the strict maps. -/
theorem ofHom_strictMap (φ : (coherentNat F G) _⦋0⦌) :
    mapSpace.ofHom (strictMap φ) = (Bridge.coherentNatIso F G).hom.app _ φ :=
  (exists_strictMap φ).choose_spec.symm

/-- Every strict map comes from a coherent transformation. -/
theorem exists_strictMap_eq (u : F ⟶ Canon.InjectiveReplacement.obj G) :
    ∃ φ : (coherentNat F G) _⦋0⦌, strictMap φ = u := by
  refine ⟨(Bridge.coherentNatIso F G).inv.app _ (mapSpace.ofHom u),
    Canon.mapSpace.ofHom_injective ((ofHom_strictMap _).trans ?_)⟩
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (Bridge.coherentNatIso F G).inv_hom_id _) _

/-- The strict map followed by evaluation is the component. -/
theorem strictMap_evalIndex (φ : (coherentNat F G) _⦋0⦌) (d : J) :
    (strictMap φ).app d ≫ HigherFusion.evalIndex G d = coherentNat.component φ d := by
  let ψ := Bridge.coherentEquiv F G Δ[0] φ
  have hu : mapSpace.ofHom (strictMap φ) = ψ := ofHom_strictMap φ
  have e : (strictMap φ).app d =
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ ψ.app d := by
    rw [← hu]
    exact ((congrArg (· ≫ (strictMap φ).app d) (lift_fst _ _)).trans (Category.id_comp _)).symm
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun x => ?_
  rw [e]
  let t₀ : (Δ[0] : SSet.{0}).obj l :=
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : F.obj d ⟶ Δ[0]).app l x
  let z : (F.obj d ⊗ (Δ[0] : SSet.{0})).obj l := (x, t₀)
  change ((Canon.InjectiveReplacement.Family.app (Bridge.prismFamily φ.2 d)
    (ComposableArrows.mk₀ d) (𝟙 d))).app l
    ((SSet.yonedaEquiv.symm z).app l (Canon.mapSpace.idSimplex l), t₀) = _
  have hz : (SSet.yonedaEquiv.symm z).app l (Canon.mapSpace.idSimplex l) = z :=
    (F.obj d ⊗ (Δ[0] : SSet.{0})).map_id_apply l z
  rw [hz]
  refine congrArg (fun y => (φ.1 0 (ComposableArrows.mk₀ d)).app l y) (Prod.ext ?_ rfl)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id d) l) x

/-- Evaluation of a replacement is a weak equivalence. -/
theorem isWeakEquivalence_evalIndex (G : J ⥤ SSet.{0}) (d : J) :
    Canon.IsWeakEquivalence (HigherFusion.evalIndex G d) :=
  (Canon.IsWeakEquivalence.comp_iff_right
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit G d)).1 (by
      rw [HigherFusion.unit_evalIndex]; exact Canon.IsWeakEquivalence.id _)

/-- **The strict map is a levelwise weak equivalence exactly when the components are.** -/
theorem isLevelwiseWeakEquivalence_strictMap_iff (φ : (coherentNat F G) _⦋0⦌) :
    Canon.IsLevelwiseWeakEquivalence (strictMap φ) ↔
      ∀ d, IsWeakEquivalence (coherentNat.component φ d) := by
  refine forall_congr' fun d => ?_
  rw [← Bridge.isWeakEquivalence_iff, ← strictMap_evalIndex,
    Canon.IsWeakEquivalence.comp_iff_left (isWeakEquivalence_evalIndex G d)]

/-- Coherent transformations are in one component exactly when their strict maps are. -/
theorem π₀_mk_eq_iff (φ ψ : (coherentNat F G) _⦋0⦌) :
    SSet.π₀.mk φ = SSet.π₀.mk ψ ↔
      SSet.π₀.mk (mapSpace.ofHom (strictMap φ)) = SSet.π₀.mk (mapSpace.ofHom (strictMap ψ)) := by
  rw [ofHom_strictMap, ofHom_strictMap]
  have hb := (Canon.IsWeakEquivalence.of_isIso
    (Bridge.coherentNatIso F G).hom).bijective_mapπ₀.1.eq_iff (a := SSet.π₀.mk φ)
      (b := SSet.π₀.mk ψ)
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at hb
  exact hb.symm

/-- Restriction in the source composes before the strict map. -/
theorem strictMap_precomp {F' : J ⥤ SSet.{0}} (α : F' ⟶ F) (φ : (coherentNat F G) _⦋0⦌) :
    strictMap ((coherentNat.precomp α G).app (op ⦋0⦌) φ) = α ≫ strictMap φ := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (Bridge.precomp_coherentNatIso α G) (op ⦋0⦌)) φ
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
  refine Canon.mapSpace.ofHom_injective ((ofHom_strictMap _).trans (h.trans ?_))
  rw [← ofHom_strictMap φ, Canon.mapSpace.precomp_ofHom]

/-- Composition in the target composes after the strict map. -/
theorem strictMap_postcomp {G' : J ⥤ SSet.{0}} (β : G ⟶ G') (φ : (coherentNat F G) _⦋0⦌) :
    strictMap ((coherentNat.postcomp F β).app (op ⦋0⦌) φ) =
      strictMap φ ≫ Canon.InjectiveReplacement.map β := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (Bridge.postcomp_coherentNatIso F β) (op ⦋0⦌)) φ
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
  refine Canon.mapSpace.ofHom_injective ((ofHom_strictMap _).trans (h.trans ?_))
  rw [← ofHom_strictMap φ, Canon.mapSpace.postcomp_ofHom]

/-- Restriction along a functor restricts the strict map and the families. -/
theorem strictMap_reindex {I : Type} [SmallCategory I] (Ψ : I ⥤ J)
    (φ : (coherentNat F G) _⦋0⦌) :
    strictMap ((coherentNat.reindex Ψ F G).app (op ⦋0⦌) φ) =
      Functor.whiskerLeft Ψ (strictMap φ) ≫ Canon.InjectiveReplacement.reindex Ψ G := by
  refine Canon.mapSpace.ofHom_injective ((ofHom_strictMap _).trans ?_)
  have e : mapSpace.ofHom
      (Functor.whiskerLeft Ψ (strictMap φ) ≫ Canon.InjectiveReplacement.reindex Ψ G) =
      Functor.whiskerLeft Ψ (Bridge.coherentEquiv F G Δ[0] φ) ≫
        Canon.InjectiveReplacement.reindex Ψ G := by
    rw [show Bridge.coherentEquiv F G Δ[0] φ = mapSpace.ofHom (strictMap φ) from
      (ofHom_strictMap φ).symm]
    exact NatTrans.ext (funext fun i => (Category.assoc _ _ _).symm)
  refine Eq.trans ?_ e.symm
  refine NatTrans.ext (funext fun i => Canon.InjectiveReplacement.hom_ext fun m σ a => ?_)
  refine (Canon.InjectiveReplacement.prism_homEquiv _ σ a).trans ?_
  exact (Canon.InjectiveReplacement.prism_homEquiv (Bridge.prismFamily φ.2 (Ψ.obj i)) (σ ⋙ Ψ)
    (Ψ.map a)).symm

/-- The target inherits arrows acting by weak equivalences along weak equivalent components. -/
theorem isWeakEquivalence_map_target_of_component (φ : (coherentNat F G) _⦋0⦌)
    (hφ : ∀ d, IsWeakEquivalence (coherentNat.component φ d)) {d d' : J} (g : d ⟶ d')
    (h : IsWeakEquivalence (F.map g)) : IsWeakEquivalence (G.map g) := by
  have hc := (isLevelwiseWeakEquivalence_strictMap_iff φ).2 hφ
  have hu := Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit G
  have hR : Canon.IsWeakEquivalence ((Canon.InjectiveReplacement.obj G).map g) := by
    refine (Canon.IsWeakEquivalence.comp_iff_right (hc d)).1 ?_
    rw [← NatTrans.naturality]
    exact ((Bridge.isWeakEquivalence_iff _).2 h).comp (hc d')
  refine (Bridge.isWeakEquivalence_iff _).1
    ((Canon.IsWeakEquivalence.comp_iff_left (hu d')).1 ?_)
  rw [NatTrans.naturality]
  exact (hu d).comp hR

end StatementNotions.RibbonCompletion

end
