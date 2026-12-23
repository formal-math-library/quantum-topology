import Canon.Lemmas.AdditionalLemmas.SegalCompletion.ArrowRows
import Canon.Lemmas.HigherCat.SegalSpaceInvariance
import Canon.Lemmas.HigherCat.Strictification
import Canon.Lemmas.InfinityTwo.CompleteRows
import Canon.Published3.HomotopyCoherent.CobarDiagram

/-!
# Segal spaces have completions

A Segal space is first replaced by one with fibrant restrictions, `Y`. The simplices of a fixed
dimension `a` of its levels form a quasicategory, the row `F a`, and all rows are equivalent to the
first one. For every `k` the cores of the quasicategories of maps `Δ[k] ⟶ F a` form a bisimplicial
set. Its diagonal is equivalent to the level `k` of the classifying diagram of `F 0`, which is a
complete Segal space. The space `Y k` maps to it by constant families, naturally in `Y`. A second
replacement makes the diagonals a complete Segal space.

## Main definitions

* `AdditionalLemmas.SegalCompletion.coreDiagonal`, `AdditionalLemmas.SegalCompletion.toCoreDiagonal`
* `AdditionalLemmas.SegalCompletion.replacement`, `AdditionalLemmas.SegalCompletion.replacementUnit`

## Main results

* `AdditionalLemmas.SegalCompletion.exists_completion`: Segal spaces have functorial completions.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
open HigherCat HigherFusion CobordismProgram.Bisimplicial
open InfinityCat (core coreMap classifyingDiagram classifyingDiagramMap)

namespace AdditionalLemmas.SegalCompletion

/-- The classifying diagram, as a functor. -/
def classifyingFunctor : SSet.{u} ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{u} where
  obj C := classifyingDiagram C
  map φ := classifyingDiagramMap φ
  map_id C := NatTrans.ext (funext fun _ => (congrArg coreMap
    (CategoryTheory.Functor.map_id _ C)).trans (InfinityCat.coreMap_id _))
  map_comp φ ψ := NatTrans.ext (funext fun _ => (congrArg coreMap
    (CategoryTheory.Functor.map_comp _ φ ψ)).trans (InfinityCat.coreMap_comp _ _))

/-- The spaces of simplices of the rows of a simplicial space. -/
def cores : (SimplexCategoryᵒᵖ ⥤ SSet.{u}) ⥤ SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{u} :=
  flipFunctor _ _ _ ⋙ (Functor.whiskeringRight _ _ _).obj classifyingFunctor ⋙ flipFunctor _ _ _

/-- The diagonals of the spaces of simplices of the rows. -/
def coreDiagonal : (SimplexCategoryᵒᵖ ⥤ SSet.{u}) ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{u} :=
  cores ⋙ (Functor.whiskeringRight _ _ _).obj diag

/-- A simplex, as a constant family of simplices. -/
def constantFamily {C : SSet.{u}} {k : SimplexCategoryᵒᵖ} (σ : C.obj k) (a : SimplexCategoryᵒᵖ) :
    ((ihom (SSet.stdSimplex.obj k.unop)).obj C).obj a :=
  ({ app := fun d _ => (SSet.yonedaEquiv.symm σ).app d } :
    (SSet.stdSimplex.obj k.unop).HomObj C (coyoneda.obj (op a)))

/-- The constant families lie in the core. -/
theorem constantFamily_mem_core {C : SSet.{u}} {k : SimplexCategoryᵒᵖ} (σ : C.obj k)
    (a : SimplexCategoryᵒᵖ) : constantFamily σ a ∈ (core _).obj a := fun _ =>
  InfinityCat.isInvertibleEdge_of_edge_eq (f := SSet.Edge.id (constantFamily σ (op ⦋0⦌))) rfl
    (InfinityCat.isInvertibleEdge_id _)

/-- A simplicial space maps to the diagonals, by constant families. -/
def toCoreDiagonal : 𝟭 (SimplexCategoryᵒᵖ ⥤ SSet.{u}) ⟶ coreDiagonal where
  app Y :=
    { app := fun k =>
        { app := fun a => ↾fun σ => ⟨constantFamily (C := Y.flip.obj a) (k := k) σ a,
            constantFamily_mem_core _ a⟩
          naturality := fun _ _ g => ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext
            (InfinityTwo.homValue_ext fun _ _ _ => NatTrans.naturality_apply (Y.map _) g σ) }
      naturality := fun _ _ h => SSet.hom_ext fun a => ConcreteCategory.hom_ext _ _ fun σ =>
        Subtype.ext (InfinityTwo.homValue_ext fun _ f x =>
          ((Y.flip.obj a).map_comp_apply h (SSet.stdSimplex.objEquiv x).op σ).symm.trans
            (InfinityTwo.homValue_pre (SSet.stdSimplex.map h.unop)
              (constantFamily (C := Y.flip.obj a) σ a) f x).symm) }
  naturality _ _ φ := NatTrans.ext (funext fun _ => SSet.hom_ext fun a =>
    ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext (InfinityTwo.homValue_ext fun _ _ x =>
      (ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality
        (SSet.stdSimplex.objEquiv x).op) a) σ).symm))

/-- The replacement of simplicial spaces by ones with fibrant restrictions. -/
noncomputable def replacement :
    (SimplexCategoryᵒᵖ ⥤ SSet.{u}) ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{u} :=
  (Functor.whiskeringRight _ _ _).obj kanReplacement ⋙ Published3.cobarDiagram SimplexCategoryᵒᵖ

/-- The map to the replacement. -/
noncomputable def replacementUnit : 𝟭 (SimplexCategoryᵒᵖ ⥤ SSet.{u}) ⟶ replacement :=
  (Functor.whiskeringRight _ _ _).map kanReplacementUnit ≫ Functor.whiskerLeft
    ((Functor.whiskeringRight _ _ _).obj kanReplacement) (Published3.cobarDiagram.unit _)

section Fibrant

variable (Y : SimplexCategoryᵒᵖ ⥤ SSet.{u})

/-- The map to the replacement is a levelwise weak equivalence. -/
theorem isWeakEquivalence_replacementUnit_app_app (k : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((replacementUnit.app Y).app k) :=
  (isWeakEquivalence_kanReplacementUnit_app (Y.obj k)).comp (cobar.isWeakEquivalence_unit_app _ k)

/-- The replacement has fibrant restrictions. -/
theorem hasFibrantRestrictions_replacement : HasFibrantRestrictions (replacement.obj Y) :=
  hasFibrantRestrictions_coherentRan fun d => kanComplex_kanReplacement_obj (Y.obj d)

end Fibrant

variable {Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}}

/-- The rows of a Segal space with fibrant restrictions are quasicategories. -/
theorem quasicategory_flip_obj (hY : HasFibrantRestrictions Y) (hS : IsSegalSpace Y)
    (a : SimplexCategoryᵒᵖ) : SSet.Quasicategory (Y.flip.obj a) :=
  have := Checks.FunctorSpace.quasicategory_maps hY hS Δ[a.unop.len]
  InfinityCat.quasicategory_of_iso (rowIso Y a.unop.len)

/-- The classifying diagram of the first row maps to the diagonals. -/
def fromClassifyingDiagram (Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}) :
    classifyingDiagram (Y.flip.obj (op ⦋0⦌)) ⟶ coreDiagonal.obj Y :=
  Functor.whiskerLeft (cores.obj Y) toDiag

/-- The map from the classifying diagram to the diagonals is a levelwise weak equivalence. -/
theorem isWeakEquivalence_fromClassifyingDiagram_app (hY : HasFibrantRestrictions Y)
    (hS : IsSegalSpace Y) (k : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((fromClassifyingDiagram Y).app k) := by
  have : ∀ a, SSet.Quasicategory (((flipFunctor _ _ _).obj Y).obj a) :=
    quasicategory_flip_obj hY hS
  exact isWeakEquivalence_toDiag fun n => isWeakEquivalence_of_rlp_monomorphisms
    (InfinityTwo.rlp_coreMap (SSet.trivialFibrations_ihom_map (rlp_flip_map hY n) _))

/-- In degree `0` the degenerate simplices are all simplices of the diagonal. -/
theorem isIso_toDiag_app_app_zero (V : SimplexCategoryᵒᵖ ⥤ SSet.{u}) :
    IsIso ((toDiag.app V).app (op ⦋0⦌)) := by
  have h : (toDiag.app V).app (op ⦋0⦌) = 𝟙 ((V.obj (op ⦋0⦌)).obj (op ⦋0⦌)) :=
    (congrArg (fun g => (V.map g).app (op ⦋0⦌)) ((initialOpOfTerminal
      SimplexCategory.isTerminalZero).hom_ext _ (𝟙 _))).trans
        (NatTrans.congr_app (V.map_id _) _)
  exact h ▸ IsIso.id _

/-- The classifying diagram and the diagonals have the same first row. -/
theorem isIso_firstRowMap_fromClassifyingDiagram (Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}) :
    IsIso (firstRowMap (fromClassifyingDiagram Y)) :=
  have : ∀ k, IsIso ((firstRowMap (fromClassifyingDiagram Y)).app k) := fun k =>
    isIso_toDiag_app_app_zero ((cores.obj Y).obj k)
  NatIso.isIso_of_isIso_app _

/-- A simplicial space and the diagonals have the same first row. -/
theorem isIso_firstRowMap_toCoreDiagonal (Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}) :
    IsIso (firstRowMap (toCoreDiagonal.app Y)) := by
  let F := Y.flip.obj (op ⦋0⦌)
  -- the simplex of a constant family
  let v (k : SimplexCategoryᵒᵖ) (ψ : ((ihom (SSet.stdSimplex.obj k.unop)).obj F).obj (op ⦋0⦌)) :
    F.obj k := InfinityTwo.homValue ψ (SimplexCategory.const k.unop ⦋0⦌ 0).op
      (SSet.stdSimplex.objEquiv.symm (𝟙 _))
  have : ∀ k, IsIso ((firstRowMap (toCoreDiagonal.app Y)).app k) := fun k => by
    refine (isIso_iff_bijective _).2 ⟨fun σ τ h => ?_, fun ψ => ⟨v k ψ.1, Subtype.ext
      (InfinityTwo.homValue_ext fun d f x => ?_)⟩⟩
    · exact (F.map_id_apply _ σ).symm.trans ((congrArg (fun ψ => v k ψ.1) h).trans
        (F.map_id_apply _ τ))
    · exact (InfinityTwo.homValue_naturality ψ.1 (SSet.stdSimplex.objEquiv x).op _ _).symm.trans
        (congrArg₂ (InfinityTwo.homValue ψ.1)
          ((initialOpOfTerminal SimplexCategory.isTerminalZero).hom_ext _ _)
            (SSet.stdSimplex.objEquiv.injective (Category.comp_id (SSet.stdSimplex.objEquiv x))))
  exact NatIso.isIso_of_isIso_app _

/-- The diagonals of a Segal space with fibrant restrictions have a complete replacement, and the
map to it is a weak equivalence on all spaces of arrows. -/
theorem isCompleteSegalSpace_replacement_coreDiagonal (hY : HasFibrantRestrictions Y)
    (hS : IsSegalSpace Y) : IsCompleteSegalSpace (replacement.obj (coreDiagonal.obj Y)) ∧
      ∀ x z, IsWeakEquivalence
        (mapSpace.map (toCoreDiagonal.app Y ≫ replacementUnit.app (coreDiagonal.obj Y)) x z) := by
  have := quasicategory_flip_obj hY hS (op ⦋0⦌)
  let C := classifyingDiagram (Y.flip.obj (op ⦋0⦌))
  have hC : HasFibrantRestrictions C :=
    (InfinityTwo.isBifibrant_mapsTo (C := Y.flip.obj (op ⦋0⦌))).hasFibrantRestrictions
  have hCS : IsCompleteSegalSpace C := InfinityTwo.isCompleteSegalSpace_classifyingDiagram _
  have hZ := hasFibrantRestrictions_replacement (coreDiagonal.obj Y)
  let c := fromClassifyingDiagram Y
  let r := replacementUnit.app (coreDiagonal.obj Y)
  have hc : ∀ m : ℕ, IsWeakEquivalence ((c ≫ r).app (op ⦋m⦌)) := fun m =>
    (isWeakEquivalence_fromClassifyingDiagram_app hY hS _).comp
      (isWeakEquivalence_replacementUnit_app_app _ _)
  have hZS := (isCompleteSegalSpace_iff_of_isWeakEquivalence (c ≫ r) hc (fun _ => hC.kanComplex _)
    fun _ => hZ.kanComplex _).1 hCS
  have := isIso_firstRowMap_fromClassifyingDiagram Y
  have := isIso_firstRowMap_toCoreDiagonal Y
  have h := (forall_isWeakEquivalence_arrowsMap_comp_iff (firstRowMap (toCoreDiagonal.app Y))
    (firstRowMap r)).2 ((forall_isWeakEquivalence_arrowsMap_comp_iff (firstRowMap c)
      (firstRowMap r)).1 fun x z => (isWeakEquivalence_mapSpace_map_iff hC hCS.1 hZ hZS.1
        (c ≫ r) x z).1 (isWeakEquivalence_mapSpace_map _ hc (fun _ => hC.kanComplex _)
          (fun _ => hZ.kanComplex _) x z))
  exact ⟨hZS, fun x z => (isWeakEquivalence_mapSpace_map_iff hY hS hZ hZS.1 _ x z).2 (h x z)⟩

/-- **Segal spaces have functorial completions.** -/
theorem exists_completion :
    ∃ (L : SimplicialObject SSet.{u} ⥤ SimplicialObject SSet.{u}) (η : 𝟭 _ ⟶ L),
      ∀ X, IsSegalSpace X → IsCompleteSegalSpace (L.obj X) ∧
        (∀ x y, IsWeakEquivalence (mapSpace.map (η.app X) x y)) ∧
          Function.Surjective (SSet.mapπ₀ ((η.app X).app (op ⦋0⦌))) := by
  refine ⟨replacement ⋙ coreDiagonal ⋙ replacement, replacementUnit ≫ Functor.whiskerLeft
    replacement (toCoreDiagonal ≫ Functor.whiskerLeft coreDiagonal replacementUnit), fun X hX => ?_⟩
  have hY := hasFibrantRestrictions_replacement X
  have hr := isWeakEquivalence_replacementUnit_app_app X
  have hS := (isSegalSpace_iff_of_isWeakEquivalence (replacementUnit.app X) (fun _ => hr _) hX.1
    fun _ => hY.kanComplex _).1 hX
  obtain ⟨h₁, h₂⟩ := isCompleteSegalSpace_replacement_coreDiagonal hY hS
  refine ⟨h₁, fun x y => ?_, ?_⟩
  · have h := (isWeakEquivalence_mapSpace_map (replacementUnit.app X) (fun _ => hr _) hX.1
      (fun _ => hY.kanComplex _) x y).comp (h₂ _ _)
    rw [mapSpace.map_comp] at h
    exact h
  · intro p
    obtain ⟨q, rfl⟩ := (isWeakEquivalence_replacementUnit_app_app _ _).bijective_mapπ₀.2 p
    obtain ⟨d, rfl⟩ := SSet.π₀.mk_surjective q
    have := isIso_firstRowMap_toCoreDiagonal (replacement.obj X)
    obtain ⟨y, rfl⟩ := ((isIso_iff_bijective ((firstRowMap
      (toCoreDiagonal.app (replacement.obj X))).app (op ⦋0⦌))).1 inferInstance).2 d
    obtain ⟨x, hx⟩ := (hr (op ⦋0⦌)).bijective_mapπ₀.2 (SSet.π₀.mk y)
    refine ⟨x, (SSet.mapπ₀_comp_apply _ _ x).trans ((congrArg _ hx).trans ?_)⟩
    exact SSet.mapπ₀_comp_apply _ _ _

end AdditionalLemmas.SegalCompletion
