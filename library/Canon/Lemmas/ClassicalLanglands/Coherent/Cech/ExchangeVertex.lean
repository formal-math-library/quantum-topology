import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.BaseChange
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.BaseChangeMate
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactAdjunction

/-!
# The base change exchange at a complex

For a cartesian square and `M` a complex of quasi-coherent modules on the source of `f`, the
exchange map of the derived adjunctions along `f` and `f'`, computed on complexes, is the composite
of the unit along `f'`, the Čech resolution, the composition isomorphism of inverse images and the
counit along `f`. It is the base change map followed by the augmentation, hence a
quasi-isomorphism: here `f` is an arbitrary quasi-compact quasi-separated morphism.

## Main results

* `Scheme.Modules.exchange_comp_eq`
* `Scheme.Modules.quasiIso_exchange`, `Scheme.Modules.quasiIso_map_cechFunctor_pullback_cechUnit`
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)

/-- The square isomorphism of inverse images on quasi-coherent modules. -/
def qcPullbackSquareIso (w : g' ≫ f = f' ≫ g) :
    qcPullback g ⋙ qcPullback f' ≅ qcPullback f ⋙ qcPullback g' :=
  NatIso.ofComponents (fun N ↦ (qcProp X').isoMk ((pullbackSquareIso f g f' g' w).app N.obj))
    fun φ ↦ InducedCategory.hom_ext ((pullbackSquareIso f g f' g' w).hom.naturality φ.hom)

/-- The unit on quasi-coherent modules is the unit. -/
lemma qcPullbackPushforwardAdjunction_unit_app_hom [QuasiCompact f] [QuasiSeparated f]
    (N : (qcProp Y).FullSubcategory) :
    ((qcPullbackPushforwardAdjunction f).unit.app N).hom =
      (pullbackPushforwardAdjunction f).unit.app N.obj := by
  have h := (pullbackPushforwardAdjunction f).map_restrictFullyFaithful_unit_app
    (qcProp Y).fullyFaithfulι (qcProp X).fullyFaithfulι (Iso.refl ((qcProp Y).ι ⋙ pullback f))
    (Iso.refl ((qcProp X).ι ⋙ pushforward f)) (L := qcPullback f) (R := qcPushforward f) N
  refine h.trans ?_
  change _ ≫ (pushforward f).map (𝟙 _) ≫ 𝟙 _ = _
  rw [CategoryTheory.Functor.map_id, Category.id_comp]
  exact Category.comp_id _

/-- The counit on quasi-coherent modules is the counit. -/
lemma qcPullbackPushforwardAdjunction_counit_app_hom [QuasiCompact f] [QuasiSeparated f]
    (M : (qcProp X).FullSubcategory) :
    ((qcPullbackPushforwardAdjunction f).counit.app M).hom =
      (pullbackPushforwardAdjunction f).counit.app M.obj := by
  have h := (pullbackPushforwardAdjunction f).map_restrictFullyFaithful_counit_app
    (qcProp Y).fullyFaithfulι (qcProp X).fullyFaithfulι (Iso.refl ((qcProp Y).ι ⋙ pullback f))
    (Iso.refl ((qcProp X).ι ⋙ pushforward f)) (L := qcPullback f) (R := qcPushforward f) M
  refine h.trans ?_
  change 𝟙 _ ≫ (pullback f).map (𝟙 _) ≫ _ = _
  rw [CategoryTheory.Functor.map_id, Category.id_comp]
  exact Category.id_comp _

variable {f g f' g'}

variable [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f'] [QuasiSeparated f']
  {ι : Type} [LinearOrder ι] [Fintype ι] (U : ι → X.Opens)

/-- The mate identity on quasi-coherent modules. -/
lemma qcUnit_comp_squareIso_comp_counit (w : g' ≫ f = f' ≫ g) (M : (qcProp X).FullSubcategory) :
    (qcPullbackPushforwardAdjunction f').unit.app ((qcPullback g).obj ((qcPushforward f).obj M)) ≫
        (qcPushforward f').map
          ((qcPullbackSquareIso f g f' g' w).hom.app ((qcPushforward f).obj M) ≫
            (qcPullback g').map ((qcPullbackPushforwardAdjunction f).counit.app M)) =
      (qcBaseChangeMap f g f' g' w).app M := by
  apply InducedCategory.hom_ext
  have h₁ := qcPullbackPushforwardAdjunction_unit_app_hom f'
    ((qcPullback g).obj ((qcPushforward f).obj M))
  have h₂ := qcPullbackPushforwardAdjunction_counit_app_hom f M
  refine (congrArg₂ (fun a b ↦ a ≫ (pushforward f').map
    ((pullbackSquareIso f g f' g' w).hom.app _ ≫ (pullback g').map b)) h₁ h₂).trans ?_
  rw [Functor.map_comp]
  exact unit_comp_pullbackSquareIso_comp_counit w M.obj

/-- The exchange map at a complex `L` on the source of `f`, computed on complexes: unit, Čech
resolution, square isomorphism and counit. -/
def exchangeAt (w : g' ≫ f = f' ≫ g) [∀ s : Finset ι, QuasiCompact (s.inf fun i ↦ g' ⁻¹ᵁ U i).ι]
    (L : CochainComplex (qcProp X).FullSubcategory ℤ) :
    ((qcPullback g).mapHomologicalComplex (.up ℤ)).obj
        (((qcPushforward f).mapHomologicalComplex (.up ℤ)).obj L) ⟶
      ((qcPushforward f').mapHomologicalComplex (.up ℤ)).obj
        ((cechFunctor fun i ↦ g' ⁻¹ᵁ U i).obj
          (((qcPullback g').mapHomologicalComplex (.up ℤ)).obj L)) :=
  (qcPullbackPushforwardAdjunction f').mapComplexes.unit.app _ ≫
    ((qcPushforward f').mapHomologicalComplex (.up ℤ)).map
      ((cechUnit fun i ↦ g' ⁻¹ᵁ U i).app _) ≫
    ((qcPushforward f').mapHomologicalComplex (.up ℤ)).map
      ((cechFunctor fun i ↦ g' ⁻¹ᵁ U i).map
        ((NatTrans.mapHomologicalComplex (qcPullbackSquareIso f g f' g' w).hom (.up ℤ)).app
            (((qcPushforward f).mapHomologicalComplex (.up ℤ)).obj L) ≫
          ((qcPullback g').mapHomologicalComplex (.up ℤ)).map
            ((qcPullbackPushforwardAdjunction f).mapComplexes.counit.app L)))

/-- **The exchange map is the base change map followed by the augmentation.** -/
theorem exchange_comp_eq (w : g' ≫ f = f' ≫ g)
    [∀ s : Finset ι, QuasiCompact (s.inf fun i ↦ g' ⁻¹ᵁ U i).ι]
    (L : CochainComplex (qcProp X).FullSubcategory ℤ) :
    exchangeAt U w L =
      (NatTrans.mapHomologicalComplex (qcBaseChangeMap f g f' g' w) (.up ℤ)).app L ≫
        ((qcPushforward f').mapHomologicalComplex (.up ℤ)).map
          ((cechUnit fun i ↦ g' ⁻¹ᵁ U i).app
            (((qcPullback g').mapHomologicalComplex (.up ℤ)).obj L)) := by
  have hnat := (cechUnit fun i ↦ g' ⁻¹ᵁ U i).naturality
    ((NatTrans.mapHomologicalComplex (qcPullbackSquareIso f g f' g' w).hom (.up ℤ)).app
        (((qcPushforward f).mapHomologicalComplex (.up ℤ)).obj L) ≫
      ((qcPullback g').mapHomologicalComplex (.up ℤ)).map
        ((qcPullbackPushforwardAdjunction f).mapComplexes.counit.app L))
  rw [exchangeAt, ← Functor.map_comp]
  erw [← hnat]
  rw [Functor.map_comp, ← Category.assoc]
  refine congrArg (· ≫ _) (HomologicalComplex.hom_ext _ _ fun n ↦ ?_)
  exact qcUnit_comp_squareIso_comp_counit w (L.X n)

variable [∀ s : Finset ι, QuasiCompact (s.inf U).ι]
  [∀ s : Finset ι, QuasiCompact (s.inf fun i ↦ g' ⁻¹ᵁ U i).ι]

/-- **The exchange map is a quasi-isomorphism on Čech resolutions**, for every quasi-compact
quasi-separated `f`. -/
theorem quasiIso_exchange (H : IsPullback f' g' g f)
    (hUi : ∀ s : Finset ι, s.Nonempty → IsAffineHom (s.inf U).ι)
    (hUf : ∀ s : Finset ι, s.Nonempty → ∀ W : Y.Opens, IsAffineOpen W →
      IsAffineOpen (s.inf U ⊓ f ⁻¹ᵁ W))
    (K : CochainComplex (qcProp X).FullSubcategory ℤ) :
    QuasiIso (exchangeAt U H.w.symm ((cechFunctor U).obj K)) := by
  have := isIso_qcBaseChangeMap_cechFunctor U H hUi hUf K
  have := quasiIso_map_cechUnit_pullback_cechFunctor (f' := f') (g' := g') U hUi K
  rw [exchange_comp_eq]
  infer_instance

omit [QuasiCompact f] [QuasiSeparated f] in
/-- Along a flat `g'` the target of the exchange map at the Čech resolution is the derived
direct image of the inverse image of the complex itself. -/
theorem quasiIso_map_cechFunctor_pullback_cechUnit [QuasiCompact g'] [QuasiSeparated g'] [Flat g']
    (H : IsPullback f' g' g f) (hU : ⨆ i, U i = ⊤)
    (hUf : ∀ s : Finset ι, s.Nonempty → ∀ W : Y.Opens, IsAffineOpen W →
      IsAffineOpen (s.inf U ⊓ f ⁻¹ᵁ W))
    (K : CochainComplex (qcProp X).FullSubcategory ℤ) :
    QuasiIso (((qcPushforward f').mapHomologicalComplex (.up ℤ)).map
      ((cechFunctor fun i ↦ g' ⁻¹ᵁ U i).map
        (((qcPullback g').mapHomologicalComplex (.up ℤ)).map ((cechUnit U).app K)))) := by
  have := preservesHomology_qcPullback g'
  have := quasiIso_cechUnit_app U hU K
  refine quasiIso_map_cechFunctor_pushforward f' _ (fun s hs W hW ↦ ?_) _
  rw [← preimage_finsetInf]
  exact isAffineOpen_preimage_inf_of_isPullback H _ (hUf s hs) W hW

end AlgebraicGeometry.Scheme.Modules
