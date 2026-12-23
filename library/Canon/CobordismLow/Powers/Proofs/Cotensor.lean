import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Product
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.FunctorSpaces
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.LevelOneComplete

/-!
# Powers of symmetric monoidal complete `n`-fold Segal spaces

For a multi-simplicial space `W`, constant over Segal's category, the exponential `Z^W` of an
injectively fibrant symmetric monoidal complete `n`-fold Segal space `Z` is a complete Segal space
in each direction at every index and its Segal maps are weak equivalences.  It is not globular in
general.

## Main definitions and results

* `CobordismLow.Powers.cotensor`: the exponential.
* `CobordismLow.Powers.isInjectivelyFibrant_cotensor`,
  `isCompleteSegalSpace_direction_cotensor`, `isWeakEquivalence_segalMap_cotensor`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits

namespace CobordismLow.Powers

open Canon Canon.GammaSpace

attribute [local instance] Functor.functorCategoryMonoidalClosed

variable {n : ℕ} (Z : GammaSpace.{0} n)

/-- The power of a diagram on Segal's category and multi-indices by a multi-simplicial space. -/
noncomputable abbrev cotensor (W : MultiSimplicialSpace.{0} n) : GammaSpace.{0} n :=
  diagramExp (constantLevels W) Z

/-- Powers of injectively fibrant diagrams are injectively fibrant. -/
theorem isInjectivelyFibrant_cotensor (hZ : IsInjectivelyFibrant Z)
    (W : MultiSimplicialSpace.{0} n) : IsInjectivelyFibrant (cotensor Z W) :=
  isInjectivelyFibrant_diagramExp _ hZ

/-- Spaces of maps into an exponential are spaces of maps out of the product. -/
noncomputable def homSpacesExpIso (V P : GammaSpace.{0} n) :
    homSpaces P (diagramExp V Z) ≅ homSpaces (V ⊗ P) Z :=
  NatIso.ofComponents
    (fun k => mapSpace.diagramExpIso V (P ⊗ shape k.unop) Z ≪≫
      mapSpace.isoOfIso (α_ V P (shape k.unop)).symm Z)
    fun {k k'} g => by
      change mapSpace.precomp (P ◁ shapeMap g.unop) (diagramExp V Z) ≫ _ ≫ _ =
        (_ ≫ _) ≫ mapSpace.precomp ((V ⊗ P) ◁ shapeMap g.unop) Z
      rw [reassoc_of% mapSpace.diagramExpIso_precomp, Category.assoc]
      refine congrArg (_ ≫ ·) ?_
      change mapSpace.precomp _ Z ≫ mapSpace.precomp _ Z =
        mapSpace.precomp _ Z ≫ mapSpace.precomp _ Z
      rw [← mapSpace.precomp_comp, ← mapSpace.precomp_comp]
      exact congrArg (mapSpace.precomp · Z) (associator_naturality_right _ _ _).symm

/-- A level of a power is a space of maps. -/
noncomputable def cotensorLevelIso (W : MultiSimplicialSpace.{0} n) (m : ℕ) :
    (cotensor Z W).level m ≅ homSpaces (constantLevels W ⊗ freeLevel n m) Z :=
  (homSpacesFreeIso m (cotensor Z W)).symm ≪≫ homSpacesExpIso Z (constantLevels W) _

variable {Z}

/-- In each direction a level of a power is a complete Segal space. -/
theorem isCompleteSegalSpace_direction_cotensor
    (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace) (hZ' : IsInjectivelyFibrant Z)
    (W : MultiSimplicialSpace.{0} n) (m : ℕ) (i : Fin n) (k : MultiSimplex n) :
    (((cotensor Z W).level m).direction i k).IsCompleteSegalSpace :=
  (isCompleteSegalSpace_direction_homSpaces hZ hZ' _ i k).of_levelwise_target
    (MultiSimplicialSpace.isLevelwiseWeakEquivalence_direction
      (fun j => IsWeakEquivalence.of_isIso ((cotensorLevelIso Z W m).hom.app j)) i k)
    fun _ => ((isInjectivelyFibrant_cotensor Z hZ' W).gammaLevel (SegalGamma.mk m)).kanComplex_obj _

variable (Z)

/-- A map out of a product with a corepresentable, read at the identity. -/
noncomputable def evalFree (W : MultiSimplicialSpace.{0} n) (m : ℕ) (l : (MultiSimplex n)ᵒᵖ) :
    mapSpace (constantLevels W ⊗
        mapSpace.corep ((SegalGamma.mk m, l) : SegalGamma × (MultiSimplex n)ᵒᵖ)) Z ⟶
      mapSpace (W ⊗ mapSpace.corep l) (Z.level m) where
  app i := ↾fun φ =>
    { app := fun j =>
        { app := fun q => ↾fun x => (φ.app (SegalGamma.mk m, j)).app q
            ((x.1.1, (𝟙 (SegalGamma.mk m), x.1.2)), x.2)
          naturality := fun q q' a => by
            ext x
            exact NatTrans.naturality_apply (φ.app (SegalGamma.mk m, j)) a
              (((x.1.1, (𝟙 (SegalGamma.mk m), x.1.2)), x.2) :
                ((W.obj j).obj q × ((SegalGamma.mk m, l) ⟶ (SegalGamma.mk m, j))) × _) }
      naturality := fun j j' u => by
        refine SSet.hom_ext fun q => ?_
        ext ⟨⟨w, g⟩, t⟩
        refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
          (φ.naturality (X := (SegalGamma.mk m, j)) (Y := (SegalGamma.mk m, j'))
            (𝟙 (SegalGamma.mk m), u)) q) (((w, (𝟙 (SegalGamma.mk m), g)), t) :
              ((W.obj j).obj q × ((SegalGamma.mk m, l) ⟶ (SegalGamma.mk m, j))) × _))
        exact congrArg ((φ.app (SegalGamma.mk m, j')).app q) (Prod.ext (Prod.ext rfl
          (Prod.ext (Category.id_comp _).symm rfl)) rfl) }
  naturality i i' a := by
    ext φ
    rfl

/-- A map out of a product with a free level, given at the identity. -/
noncomputable def extendFree (W : MultiSimplicialSpace.{0} n) (m : ℕ) (l : (MultiSimplex n)ᵒᵖ) :
    mapSpace (W ⊗ mapSpace.corep l) (Z.level m) ⟶
      mapSpace (constantLevels W ⊗
        mapSpace.corep ((SegalGamma.mk m, l) : SegalGamma × (MultiSimplex n)ᵒᵖ)) Z where
  app i := ↾fun ψ =>
    { app := fun p =>
        { app := fun q => ↾fun x =>
            (Z.map (X := (SegalGamma.mk m, p.2)) (Y := p) (x.1.2.1, 𝟙 p.2)).app q
              ((ψ.app p.2).app q ((x.1.1, x.1.2.2), x.2))
          naturality := fun q q' a => by
            ext x
            refine Eq.trans ?_ (NatTrans.naturality_apply
              (Z.map (X := (SegalGamma.mk m, p.2)) (Y := p) (x.1.2.1, 𝟙 p.2)) a _)
            exact congrArg
              ((Z.map (X := (SegalGamma.mk m, p.2)) (Y := p) (x.1.2.1, 𝟙 p.2)).app q')
              (NatTrans.naturality_apply (ψ.app p.2) a
                (((x.1.1, x.1.2.2), x.2) : ((W.obj p.2).obj q × (l ⟶ p.2)) × _)) }
      naturality := fun p p' u => by
        refine SSet.hom_ext fun q => ?_
        ext ⟨⟨w, f⟩, t⟩
        refine (congrArg ((Z.map (X := (SegalGamma.mk m, p'.2)) (Y := p')
            (f.1 ≫ u.1, 𝟙 p'.2)).app q)
          (ConcreteCategory.congr_hom (NatTrans.congr_app (ψ.naturality u.2) q)
            (((w, f.2), t) : ((W.obj p.2).obj q × (l ⟶ p.2)) × _))).trans ?_
        let x := (ψ.app p.2).app q (((w, f.2), t) : ((W.obj p.2).obj q × (l ⟶ p.2)) × _)
        change (Z.map (X := (SegalGamma.mk m, p'.2)) (Y := p') (f.1 ≫ u.1, 𝟙 p'.2)).app q
            ((Z.map (X := (SegalGamma.mk m, p.2)) (Y := (SegalGamma.mk m, p'.2))
              (𝟙 _, u.2)).app q x) =
          (Z.map u).app q ((Z.map (X := (SegalGamma.mk m, p.2)) (Y := p) (f.1, 𝟙 p.2)).app q x)
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Z.map_comp
            (X := (SegalGamma.mk m, p.2)) (Y := (SegalGamma.mk m, p'.2)) (Z := p')
            (𝟙 (SegalGamma.mk m), u.2) (f.1 ≫ u.1, 𝟙 p'.2)) q) x).symm.trans
          ((congrArg (fun v : ((SegalGamma.mk m, p.2) : SegalGamma × (MultiSimplex n)ᵒᵖ) ⟶ p' =>
              (Z.map v).app q x)
            (Prod.ext ((Category.id_comp _).trans rfl)
              ((Category.comp_id u.2).trans (Category.id_comp u.2).symm))).trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app (Z.map_comp
              (X := (SegalGamma.mk m, p.2)) (Y := p) (Z := p') (f.1, 𝟙 p.2) u) q) x)) }
  naturality i i' a := by
    ext ψ
    rfl

/-- Maps out of a product with a free level are maps into the level. -/
noncomputable def freeMapSpaceIso (W : MultiSimplicialSpace.{0} n) (m : ℕ)
    (l : (MultiSimplex n)ᵒᵖ) :
    mapSpace (constantLevels W ⊗
        mapSpace.corep ((SegalGamma.mk m, l) : SegalGamma × (MultiSimplex n)ᵒᵖ)) Z ≅
      mapSpace (W ⊗ mapSpace.corep l) (Z.level m) where
  hom := evalFree Z W m l
  inv := extendFree Z W m l
  hom_inv_id := by
    ext i φ
    refine NatTrans.ext (funext fun p => SSet.hom_ext fun q => ?_)
    ext ⟨⟨w, f⟩, t⟩
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality
      (X := (SegalGamma.mk m, p.2)) (Y := p) (f.1, 𝟙 p.2)) q)
      (((w, (𝟙 (SegalGamma.mk m), f.2)), t) :
        ((W.obj p.2).obj q × ((SegalGamma.mk m, l) ⟶ (SegalGamma.mk m, p.2))) × _)).symm.trans ?_
    refine congrArg ((φ.app p).app q) (Prod.ext (Prod.ext ?_ ?_) rfl)
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (W.map_id p.2) q) w
    · exact Prod.ext (Category.id_comp _) (Category.comp_id _)
  inv_hom_id := by
    ext i ψ
    refine NatTrans.ext (funext fun j => SSet.hom_ext fun q => ?_)
    ext ⟨⟨w, g⟩, t⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (Z.map_id (SegalGamma.mk m, j)) q) ((ψ.app j).app q ((w, g), t))

/-- The value of a power at an index, as a space of maps into a level. -/
noncomputable def cotensorObjIso (W : MultiSimplicialSpace.{0} n) (m : ℕ)
    (l : (MultiSimplex n)ᵒᵖ) :
    ((cotensor Z W).level m).obj l ≅ mapSpace (W ⊗ mapSpace.corep l) (Z.level m) :=
  (mapSpace.evalCorep
      ((SegalGamma.mk m, l) : SegalGamma × (MultiSimplex n)ᵒᵖ) (cotensor Z W)).symm ≪≫
    mapSpace.diagramExpIso (constantLevels W) _ Z ≪≫ freeMapSpaceIso Z W m l

/-- The identification of the values of a power is natural in finite pointed sets. -/
theorem levelMap_comp_cotensorObjIso (W : MultiSimplicialSpace.{0} n) {m k : ℕ}
    (f : SegalGamma.mk m ⟶ SegalGamma.mk k) (l : (MultiSimplex n)ᵒᵖ) :
    ((cotensor Z W).levelMap f).app l ≫ (cotensorObjIso Z W k l).hom =
      (cotensorObjIso Z W m l).hom ≫ mapSpace.postcomp _ (Z.levelMap f) := by
  let u : ((SegalGamma.mk m, l) : SegalGamma × (MultiSimplex n)ᵒᵖ) ⟶ (SegalGamma.mk k, l) :=
    (f, 𝟙 l)
  have h : ((cotensor Z W).levelMap f).app l = (cotensor Z W).map u := rfl
  have e : (mapSpace.evalCorep _ (cotensor Z W)).hom ≫ (cotensor Z W).map u =
      mapSpace.precomp (mapSpace.corepMap u) (cotensor Z W) ≫
        (mapSpace.evalCorep _ (cotensor Z W)).hom :=
    (mapSpace.precomp_corepMap u _).symm
  have r : mapSpace.precomp (constantLevels W ◁ mapSpace.corepMap u) Z ≫
        (freeMapSpaceIso Z W k l).hom =
      (freeMapSpaceIso Z W m l).hom ≫ mapSpace.postcomp _ (Z.levelMap f) := by
    ext i φ
    refine NatTrans.ext (funext fun j => SSet.hom_ext fun q => ?_)
    ext ⟨⟨w, g⟩, t⟩
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality
      (X := (SegalGamma.mk m, j)) (Y := (SegalGamma.mk k, j)) (f, 𝟙 j)) q)
      (((w, (𝟙 (SegalGamma.mk m), g)), t) :
        ((W.obj j).obj q × ((SegalGamma.mk m, l) ⟶ (SegalGamma.mk m, j))) × _))
    refine congrArg ((φ.app (SegalGamma.mk k, j)).app q) (Prod.ext (Prod.ext ?_ ?_) rfl)
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (W.map_id j) q) w).symm
    · exact Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.id_comp _).trans (Category.comp_id _).symm)
  change (cotensor Z W).map u ≫ (mapSpace.evalCorep _ (cotensor Z W)).inv ≫
      (mapSpace.diagramExpIso _ _ Z).hom ≫ (freeMapSpaceIso Z W k l).hom =
    ((mapSpace.evalCorep _ (cotensor Z W)).inv ≫ (mapSpace.diagramExpIso _ _ Z).hom ≫
      (freeMapSpaceIso Z W m l).hom) ≫ mapSpace.postcomp _ (Z.levelMap f)
  rw [← cancel_epi (mapSpace.evalCorep _ (cotensor Z W)).hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% e, Iso.hom_inv_id_assoc, reassoc_of% mapSpace.diagramExpIso_precomp, r]

variable {Z}

/-- The Segal maps of a power are weak equivalences. -/
theorem isWeakEquivalence_segalMap_cotensor
    (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace) (hZ' : IsInjectivelyFibrant Z)
    (W : MultiSimplicialSpace.{0} n) (m : ℕ) (l : (MultiSimplex n)ᵒᵖ) :
    IsWeakEquivalence ((cotensor Z W).segalMap m l) := by
  let P := W ⊗ mapSpace.corep l
  let S : Z.level m ⟶ ∏ᶜ fun _ : Fin m => Z.level 1 :=
    Pi.lift fun β => Z.levelMap (SegalGamma.proj m β)
  have hS : IsWeakEquivalence (mapSpace.postcomp P S) :=
    mapSpace.isWeakEquivalence_postcomp_of_levelwise
      (isLevelwiseWeakEquivalence_toPower m (hZ.segal m))
      (hZ'.gammaLevel (SegalGamma.mk m))
      (isInjectivelyFibrant_pi fun _ => hZ'.gammaLevel (SegalGamma.mk 1)) P
  let q : Fin m → (((cotensor Z W).level 1).obj l ≅ mapSpace P (Z.level 1)) :=
    fun _ => cotensorObjIso Z W 1 l
  let p : ∀ _ : Fin m, ((cotensor Z W).level 1).obj l ⟶ mapSpace P (Z.level 1) :=
    fun β => (q β).hom
  have e : (cotensor Z W).segalMap m l ≫ Limits.Pi.map p =
      (cotensorObjIso Z W m l).hom ≫ mapSpace.postcomp P S ≫
        mapSpace.toPi P fun _ : Fin m => Z.level 1 := by
    refine Pi.hom_ext _ _ fun β => ?_
    simp only [Category.assoc, Limits.Pi.map_π, Pi.lift_π, Pi.lift_π_assoc, GammaSpace.segalMap,
      mapSpace.toPi, ← mapSpace.postcomp_comp, S]
    exact levelMap_comp_cotensorObjIso Z W (SegalGamma.proj m β) l
  have := mapSpace.isIso_toPi P fun _ : Fin m => Z.level 1
  refine (IsWeakEquivalence.comp_iff_left (@IsWeakEquivalence.of_isIso _ _ (Limits.Pi.map p)
    (Iso.isIso_hom (Limits.Pi.mapIso q)))).1 ?_
  rw [e]
  exact (IsWeakEquivalence.of_isIso _).comp (hS.comp (IsWeakEquivalence.of_isIso _))

end CobordismLow.Powers
