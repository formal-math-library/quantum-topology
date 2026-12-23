import Canon.Lemmas.Algebra.Homology.AlternatingCech.MapAugmentation
import Canon.Lemmas.Algebra.Homology.AlternatingCech.QuasiIso
import Canon.Lemmas.ClassicalLanglands.AcyclicComplexes
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.Resolution
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.Sections
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Category
import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.CategoryTheory.Abelian.Exact

/-!
# The Čech resolution of a complex of quasi-coherent modules

For finitely many opens covering `X`, with quasi-compact inclusions of their intersections, the
alternating Čech complex is an endofunctor of unbounded complexes of quasi-coherent modules, and
the augmentation is a quasi-isomorphism.

## Main results

* `Scheme.Modules.quasiIso_of_affineSections`: quasi-isomorphisms may be checked on small affines.
* `Scheme.Modules.cechFunctor`, `Scheme.Modules.cechUnit`, `Scheme.Modules.quasiIso_cechUnit_app`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- A map of complexes of quasi-coherent modules is a quasi-isomorphism if it is one on sections
over the affine opens contained in members of an open cover. -/
theorem quasiIso_of_affineSections {ι : Type*} (U : ι → X.Opens) (hU : ⨆ i, U i = ⊤)
    {K L : CochainComplex (qcProp X).FullSubcategory ℤ} (φ : K ⟶ L)
    (h : ∀ W, IsAffineOpen W → (∃ i, W ≤ U i) →
      QuasiIso (((affineSections W).mapHomologicalComplex (.up ℤ)).map φ)) : QuasiIso φ := by
  rw [CochainComplex.quasiIso_iff_acyclic_mappingCone]
  refine fun n ↦ exact_of_exact_affineSections U hU fun W hW hWU ↦ ?_
  have := h W hW hWU
  have hac : (CochainComplex.mappingCone
      (((affineSections W).mapHomologicalComplex (.up ℤ)).map φ)).Acyclic :=
    (CochainComplex.quasiIso_iff_acyclic_mappingCone _).1 this
  exact (hac n).of_iso
    (CochainComplex.mappingCone.mapHomologicalComplexIso φ (affineSections W)).symm

variable {ι : Type} [LinearOrder ι] (U : ι → X.Opens) [∀ s : Finset ι, QuasiCompact (s.inf U).ι]

/-- The Čech system of a quasi-coherent module, functorially. -/
def qcCechSystem : (qcProp X).FullSubcategory ⥤ Finset ι ⥤ (qcProp X).FullSubcategory where
  obj M := ObjectProperty.lift _ (cechSystem U M.obj) fun s ↦
    isQuasicoherent_extendOpen (s.inf U) M.obj
  map φ :=
    { app := fun s ↦ (qcProp X).homMk ((cechSystemMap U φ.hom).app s)
      naturality := fun _ _ h ↦ InducedCategory.hom_ext ((cechSystemMap U φ.hom).naturality h) }
  map_id M := by
    ext s : 2
    exact InducedCategory.hom_ext <|
      ((restrictFunctor (s.inf U).ι ⋙ pushforward (s.inf U).ι).map_id M.obj :)
  map_comp {M N P} φ ψ := by
    ext s : 2
    exact InducedCategory.hom_ext <|
      ((restrictFunctor (s.inf U).ι ⋙ pushforward (s.inf U).ι).map_comp φ.hom ψ.hom :)

instance (s : Finset ι) : ((qcCechSystem U).flip.obj s).Additive where
  map_add {M N φ ψ} := InducedCategory.hom_ext <| extendOpen_hom_ext fun W x ↦ by
    change extendEquiv _ N.obj W ((extendOpenMap _ (φ.hom + ψ.hom)).app W x) =
      extendEquiv _ N.obj W ((extendOpenMap _ φ.hom + extendOpenMap _ ψ.hom).app W x)
    rw [extendEquiv_extendOpenMap, Hom.add_app, Hom.add_app]
    simp [extendEquiv_extendOpenMap]

/-- The Čech system of a complex. -/
def qcCechComplexSystem : CochainComplex (qcProp X).FullSubcategory ℤ ⥤
    Finset ι ⥤ CochainComplex (qcProp X).FullSubcategory ℤ :=
  Functor.flip
    { obj := fun s ↦ ((qcCechSystem U).flip.obj s).mapHomologicalComplex (.up ℤ)
      map := fun h ↦ NatTrans.mapHomologicalComplex ((qcCechSystem U).flip.map h) (.up ℤ)
      map_id := fun s ↦ by
        rw [CategoryTheory.Functor.map_id, NatTrans.mapHomologicalComplex_id]
      map_comp := fun _ _ ↦ by
        rw [CategoryTheory.Functor.map_comp, NatTrans.mapHomologicalComplex_comp] }

/-- The map from a module to the value of its Čech system at the empty set. -/
def qcCechEmptyUnit : 𝟭 (qcProp X).FullSubcategory ⟶ (qcCechSystem U).flip.obj ∅ where
  app M := (qcProp X).homMk (extendUnit ((∅ : Finset ι).inf U) M.obj)
  naturality M N φ := InducedCategory.hom_ext <| extendOpen_hom_ext fun W x ↦ by
    change extendEquiv _ N.obj W ((extendUnit _ N.obj).app W (φ.hom.app W x)) =
      extendEquiv _ N.obj W ((extendOpenMap _ φ.hom).app W ((extendUnit _ M.obj).app W x))
    rw [extendEquiv_unit, extendEquiv_extendOpenMap, extendEquiv_unit]
    exact res_app φ.hom inf_le_right x

variable [Fintype ι]

/-- **The Čech resolution** of complexes of quasi-coherent modules. -/
def cechFunctor : CochainComplex (qcProp X).FullSubcategory ℤ ⥤ CochainComplex (qcProp
    X).FullSubcategory ℤ :=
  qcCechComplexSystem U ⋙ AlternatingCech.cech ι (qcProp X).FullSubcategory

/-- The augmentation of the Čech resolution. -/
def cechUnit : 𝟭 (CochainComplex (qcProp X).FullSubcategory ℤ) ⟶ cechFunctor U where
  app K := (Functor.mapHomologicalComplexIdIso _ (.up ℤ)).inv.app K ≫
    (NatTrans.mapHomologicalComplex (qcCechEmptyUnit U) (.up ℤ)).app K ≫
      AlternatingCech.augmentation ((qcCechComplexSystem U).obj K)
  naturality K L φ := by
    rw [Category.assoc, Category.assoc]
    erw [AlternatingCech.augmentation_naturality ((qcCechComplexSystem U).map φ)]
    refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
    simp only [HomologicalComplex.comp_f, Functor.id_map, ← Category.assoc]
    congr 1
    simp only [Functor.mapHomologicalComplexIdIso_inv_app_f]
    exact (qcCechEmptyUnit U).naturality (φ.f n)

omit [Fintype ι] in
/-- If `W` lies in `U j`, inserting `j` does not change sections over `W`. -/
lemma isIso_trans_qcCechComplexSystem_sections (K : CochainComplex (qcProp X).FullSubcategory ℤ)
    {W : X.Opens} {j : ι}
    (hj : W ≤ U j) (s : Finset ι) :
    IsIso (FinsetComplex.trans ((qcCechComplexSystem U).obj K ⋙
      (affineSections W).mapHomologicalComplex (.up ℤ)) (Finset.subset_insert j s)) := by
  have (n : ℤ) : IsIso ((FinsetComplex.trans ((qcCechComplexSystem U).obj K ⋙
      (affineSections W).mapHomologicalComplex (.up ℤ)) (Finset.subset_insert j s)).f n) :=
    isIso_trans_cechSectionsSystem U (K.X n).obj hj s
  exact HomologicalComplex.Hom.isIso_of_components _

/-- **The augmentation is a quasi-isomorphism** for a cover. -/
theorem quasiIso_cechUnit_app (hU : ⨆ i, U i = ⊤) (K : CochainComplex (qcProp X).FullSubcategory ℤ)
    :
    QuasiIso ((cechUnit U).app K) := by
  refine quasiIso_of_affineSections U hU _ fun W hW ⟨j, hj⟩ ↦ ?_
  let F := affineSections (X := X) W
  let G := (qcCechComplexSystem U).obj K
  let e : K ⟶ G.obj ∅ := (Functor.mapHomologicalComplexIdIso _ (.up ℤ)).inv.app K ≫
    (NatTrans.mapHomologicalComplex (qcCechEmptyUnit U) (.up ℤ)).app K
  have : IsIso ((F.mapHomologicalComplex (.up ℤ)).map e) := by
    have (n : ℤ) : IsIso (((F.mapHomologicalComplex (.up ℤ)).map e).f n) := by
      have : e.f n = (qcCechEmptyUnit U).app (K.X n) := Category.id_comp _
      rw [Functor.mapHomologicalComplex_map_f, this, ConcreteCategory.isIso_iff_bijective]
      exact bijective_extendUnit_empty U (K.X n).obj W
    exact HomologicalComplex.Hom.isIso_of_components _
  have := fun s ↦ isIso_trans_qcCechComplexSystem_sections U K hj s
  have : QuasiIso (AlternatingCech.augmentation (G ⋙ F.mapHomologicalComplex (.up ℤ))) :=
    (inferInstance : QuasiIso (AlternatingCech.contractionEquiv
      (G ⋙ F.mapHomologicalComplex (.up ℤ)) j).hom)
  have : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map (AlternatingCech.augmentation G)) := by
    rw [← quasiIso_iff_comp_right _
      (AlternatingCech.mapTotalIso F (AlternatingCech.isUpperFamily_nonemptyFamily ι) G).hom,
      AlternatingCech.map_augmentation_mapTotalIso]
    infer_instance
  have h : (cechUnit U).app K = e ≫ AlternatingCech.augmentation G :=
    (Category.assoc _ _ _).symm
  rw [h, Functor.map_comp]
  infer_instance

end AlgebraicGeometry.Scheme.Modules
