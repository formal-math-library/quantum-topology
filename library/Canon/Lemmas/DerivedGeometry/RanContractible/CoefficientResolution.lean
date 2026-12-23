import Canon.Lemmas.DerivedGeometry.RanContractible.CoefficientHomology
import Canon.Lemmas.DerivedGeometry.RanContractible.CoefficientSpaces

/-!
# Coefficient spaces of the resolutions of ordinary algebras

For a diagram of ordinary algebras flat over a `ℚ`-algebra `k`, the space of maps from a cell of
degree `p` into a complex `W` with coefficients in their resolutions has as homology in degree `n`
the tensor products of the algebras with `H_{n + p}(W)`, naturally; the constants from the ground
ring go to the elements `1 ⊗ h`.

## Main definitions and results

* `DerivedGeometry.RanContractible.coefficientSpaceMap`: functoriality in the family of algebras.
* `DerivedGeometry.RanContractible.resolutionHomologyIso`: the homology.
* `DerivedGeometry.RanContractible.coefficientSpaceHomologyIso_naturality`,
  `DerivedGeometry.RanContractible.resolutionHomologyIso_constants`.
-/

universe u

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology CategoryTheory.SimplicialObject
  TensorProduct

noncomputable section

namespace DerivedGeometry.RanContractible

attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

variable {k : Type u} [CommRing k] {J : Type (u + 1)} [Category.{u} J]

section Homology

variable {V : Type*} [Category* V] [Abelian V]

/-- Maps to the normalised chains form squares when they do on simplices. -/
theorem toMoore_naturality {X Y : SimplicialObject V} (f : X ⟶ Y) {n : ℕ} {T T' : V} (a : T ⟶ T')
    {g : T ⟶ X _⦋n⦌} (hg : (NormalizedMooreComplex.objX X n).Factors g)
    {g' : T' ⟶ Y _⦋n⦌} (hg' : (NormalizedMooreComplex.objX Y n).Factors g')
    (h : a ≫ g' = g ≫ f.app (op ⦋n⦌)) :
    a ≫ toMoore Y g' hg' = toMoore X g hg ≫ (mooreMap f).f n := by
  rw [← cancel_mono (mooreSimplex Y n), Category.assoc, toMoore_simplex, Category.assoc,
    map_mooreSimplex, toMoore_simplex_assoc, h]

/-- Isomorphisms to the homology of a short complex and from there to that of a chain complex. -/
def transHomologyIso {S : ShortComplex V} {C : ChainComplex V ℕ} {n : ℕ} {T : V}
    (r : T ≅ S.homology) (e : S.homology ≅ C.homology n) : T ≅ C.homology n :=
  r ≪≫ e

variable {C D : ChainComplex V ℕ} (φ : C ⟶ D) {n : ℕ} {S S' : ShortComplex V} (c : S ⟶ S')

/-- Maps of short complexes to one degree of a chain complex form squares when their terms do. -/
theorem homToSc'_naturality {f₁ : S.X₁ ⟶ C.X (n + 1)} {f₂ : S.X₂ ⟶ C.X n}
    {h : f₁ ≫ C.d (n + 1) n = S.f ≫ f₂} {h' : f₂ ≫ C.d n ((ComplexShape.down ℕ).next n) = 0}
    {g₁ : S'.X₁ ⟶ D.X (n + 1)} {g₂ : S'.X₂ ⟶ D.X n} {k : g₁ ≫ D.d (n + 1) n = S'.f ≫ g₂}
    {k' : g₂ ≫ D.d n ((ComplexShape.down ℕ).next n) = 0} (h₁ : c.τ₁ ≫ g₁ = f₁ ≫ φ.f (n + 1))
    (h₂ : c.τ₂ ≫ g₂ = f₂ ≫ φ.f n) :
    c ≫ homToSc' g₁ g₂ k k' = homToSc' f₁ f₂ h h' ≫ (HomologicalComplex.shortComplexFunctor' V _
      (n + 1) n ((ComplexShape.down ℕ).next n)).map φ :=
  ShortComplex.hom_ext _ _ h₁ h₂ (comp_zero.trans zero_comp.symm)

/-- The homology of a short complex that maps to one degree of a chain complex is natural. -/
theorem homologyIsoOfSc'_naturality
    {t : S ⟶ C.sc' (n + 1) n ((ComplexShape.down ℕ).next n)} (ht : ShortComplex.QuasiIso t)
    {t' : S' ⟶ D.sc' (n + 1) n ((ComplexShape.down ℕ).next n)} (ht' : ShortComplex.QuasiIso t')
    (h : c ≫ t' = t ≫ (HomologicalComplex.shortComplexFunctor' V _ (n + 1) n
      ((ComplexShape.down ℕ).next n)).map φ) :
    ShortComplex.homologyMap c ≫ (homologyIsoOfSc' t' ht').hom =
      (homologyIsoOfSc' t ht).hom ≫ HomologicalComplex.homologyMap φ n := by
  have e := (HomologicalComplex.natIsoSc' V (ComplexShape.down ℕ) (n + 1) n
    ((ComplexShape.down ℕ).next n) (ChainComplex.prev ℕ n) rfl).inv.naturality φ
  have e' : c ≫ t' ≫
      (D.isoSc' (n + 1) n ((ComplexShape.down ℕ).next n) (ChainComplex.prev ℕ n) rfl).inv =
      (t ≫ (C.isoSc' (n + 1) n ((ComplexShape.down ℕ).next n) (ChainComplex.prev ℕ n) rfl).inv) ≫
        (HomologicalComplex.shortComplexFunctor V (ComplexShape.down ℕ) n).map φ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ((Category.assoc _ _ _).trans
      ((congrArg (t ≫ ·) e).trans (Category.assoc _ _ _).symm)))
  have e'' := congrArg (fun g => ShortComplex.homologyMap g) e'
  simp only [ShortComplex.homologyMap_comp] at e''
  exact e''

end Homology

section Functoriality

variable (W : SemifreeModule (groundAlgebra k).obj) (p : ℤ) {ι ι' : J ⥤ CommDGAlgCat.{u} k}
  (α : ι ⟶ ι')

/-- The map of spaces of maps from a cell given by a map of families of algebras. -/
def coefficientSpaceMap : coefficientSpace W ι p ⟶ coefficientSpace W ι' p where
  app l := Functor.whiskerRight α (formsFunctor l ⋙ cycleFunctor W p)
  naturality _ _ θ := NatTrans.ext (funext fun j => by
    refine ((cycleFunctor W p).map_comp _ _).symm.trans
      (Eq.trans ?_ ((cycleFunctor W p).map_comp _ _))
    exact congrArg (cycleFunctor W p).map ((tensorFormsHom (α.app j)).naturality θ))

/-- The homology of the spaces of maps from a cell is natural in the family of algebras. -/
theorem coefficientSpaceHomologyIso_naturality [Algebra ℚ k] (n : ℕ) :
    ShortComplex.homologyMap (cycleComplexMap W (n + p) α) ≫
        (coefficientSpaceHomologyIso W ι' p n).hom =
      (coefficientSpaceHomologyIso W ι p n).hom ≫
        HomologicalComplex.homologyMap (mooreMap (coefficientSpaceMap W p α)) n :=
  homologyIsoOfSc'_naturality _ _ (quasiIso_toMooreChains W ι p n) (quasiIso_toMooreChains W ι' p n)
    (homToSc'_naturality _ _
      (toMoore_naturality _ _ (capBoundary_factors W ι p n) (capBoundary_factors W ι' p n)
        (NatTrans.ext (funext fun j => ModuleCat.hom_ext (LinearMap.ext fun w => Subtype.ext
          (chainMap_capLinear W p (α.app j) n w).symm))))
      (toMoore_naturality _ _ (fundamentalProduct_factors W ι p n)
        (fundamentalProduct_factors W ι' p n)
        (NatTrans.ext (funext fun j => ModuleCat.hom_ext (LinearMap.ext fun z => Subtype.ext
          (chainMap_fundamentalLinear W p (α.app j) n z).symm)))))

end Functoriality

section Unit

variable (W : SemifreeModule (groundAlgebra k).obj) (m : ℤ) (B : J ⥤ CommAlgCat.{u} k)

/-- The ground ring, as a constant family. -/
abbrev groundFamily : J ⥤ CommDGAlgCat.{u} k :=
  (Functor.const J).obj (groundAlgebra k)

/-- The scalars in a family of algebras. -/
def scalars (ι : J ⥤ CommDGAlgCat.{u} k) : groundFamily ⟶ ι where
  app j := fromGround (ι.obj j)
  naturality _ _ _ := groundAlgebra_hom_ext _ _

/-- The elements `1 ⊗ x`. -/
def unitTensor (F : CommDGAlgCat.{u} k ⥤ ModuleCat.{u} k) :
    groundFamily ⋙ F ⟶ tensorFamily B (F.obj (groundAlgebra k)) where
  app j := ModuleCat.ofHom (TensorProduct.mk k (B.obj j) (F.obj (groundAlgebra k)) 1)
  naturality _ j' f := by
    have e : F.map ((groundFamily (J := J)).map f) = 𝟙 (F.obj (groundAlgebra k)) :=
      (congrArg F.map rfl).trans (F.map_id _)
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    show (1 : B.obj j') ⊗ₜ[k] ((F.map ((groundFamily (J := J)).map f)).hom x) = _
    rw [e]
    exact (congrArg (fun a => a ⊗ₜ[k] x) (map_one (B.map f).hom)).symm

/-- A cycle of the complex, as `1 ⊗ z`. -/
def unitComplex :
    (cycleComplex W m).map ((Functor.whiskeringLeft _ _ (ModuleCat.{u} k)).obj groundFamily) ⟶
      tensorCycleComplex W m B where
  τ₁ := unitTensor B (chainFunctor W (m + 1))
  τ₂ := unitTensor B (cycleFunctor W m)
  τ₃ := 0
  comm₁₂ := NatTrans.ext (funext fun j => ModuleCat.hom_ext (LinearMap.ext fun x =>
    LinearMap.lTensor_tmul _ (groundBoundary W m).hom (1 : B.obj j) x))
  comm₂₃ := comp_zero.trans comp_zero.symm

/-- Maps with one middle component have one map on homology. -/
theorem homologyMap_eq_of_τ₂ {S S' : ShortComplex (J ⥤ ModuleCat.{u} k)} {f g : S ⟶ S'}
    (h : f.τ₂ = g.τ₂) : ShortComplex.homologyMap f = ShortComplex.homologyMap g := by
  rw [← cancel_epi S.homologyπ, ShortComplex.homologyπ_naturality,
    ShortComplex.homologyπ_naturality]
  refine congrArg (· ≫ S'.homologyπ) ?_
  rw [← cancel_mono S'.iCycles, ShortComplex.cyclesMap_i, ShortComplex.cyclesMap_i, h]

/-- Scaling `1 ⊗ z` gives the scalars. -/
theorem unitComplex_scaleComplex :
    (unitComplex W m B ≫ scaleComplex W m B).τ₂ =
      (cycleComplexMap W m (scalars (discreteFamily B))).τ₂ :=
  NatTrans.ext (funext fun j => ModuleCat.hom_ext (LinearMap.ext fun _ => Subtype.ext
    ((scaleChain_tmul (B.obj j) (1 : B.obj j) _).trans
      (one_smul (discreteAlgebra (B.obj j)).obj.carrier _))))

end Unit

section Resolution

variable [Algebra ℚ k]

variable (k) in
/-- The resolutions, as dg algebras. -/
def resolutionDG : Algebras k ⥤ CommDGAlgCat.{u} k where
  obj A := (resolutionObj A).1
  map f := resolutionMap ((CommDGAlgCat.ofAlgebraFunctor k).map f.hom)
  map_id A := by
    exact (congrArg resolutionMap ((CommDGAlgCat.ofAlgebraFunctor k).map_id A.obj)).trans
      (resolutionMap_id (discreteDG A))
  map_comp f g :=
    (congrArg resolutionMap ((CommDGAlgCat.ofAlgebraFunctor k).map_comp f.hom g.hom)).trans
      (resolutionMap_comp _ _)

variable (P : J ⥤ Algebras k) (W : SemifreeModule (groundAlgebra k).obj) (p : ℤ)

/-- The augmentations along a diagram. -/
def augmentationHom :
    P ⋙ resolutionDG k ⟶ discreteFamily (P ⋙ ObjectProperty.ι _) where
  app j := augmentation (P.obj j)
  naturality _ _ f := augmentation_naturality (P.map f)

theorem quasiIso_augmentationHom (m : ℤ) :
    ShortComplex.QuasiIso (cycleComplexMap W m (augmentationHom P)) :=
  quasiIso_cycleComplexMap W m _ (fun j => surjective_augmentation (P.obj j))
    fun j => augmentation_exists_primitive (P.obj j)

variable [∀ j, Module.Flat k (P.obj j).obj]

/-- The homology with coefficients in the resolutions. -/
def resolutionCycleHomologyIso (m : ℤ) :
    tensorFamily (P ⋙ ObjectProperty.ι _) (groundHomology W m) ≅
      ((cycleComplex W m).map
        ((Functor.whiskeringLeft _ _ (ModuleCat.{u} k)).obj (P ⋙ resolutionDG k))).homology :=
  have : ∀ j, Module.Flat k ((P ⋙ ObjectProperty.ι _).obj j) :=
    fun j => inferInstanceAs (Module.Flat k (P.obj j).obj)
  have := quasiIso_augmentationHom P W m
  discreteHomologyIso W m (P ⋙ ObjectProperty.ι _) ≪≫
    (asIso (ShortComplex.homologyMap (cycleComplexMap W m (augmentationHom P)))).symm

/-- **The homology of the coefficient spaces of resolutions.** -/
def resolutionHomologyIso (n : ℕ) :
    tensorFamily (P ⋙ ObjectProperty.ι _) (groundHomology W (n + p)) ≅
      (mooreChains (coefficientSpace W (P ⋙ resolutionDG k) p)).homology n :=
  transHomologyIso (resolutionCycleHomologyIso P W (n + p))
    (coefficientSpaceHomologyIso W (P ⋙ resolutionDG k) p n)

/-- The class of a cycle of the complex, as `1 ⊗ h`. -/
def unitClass (m : ℤ) :
    ((cycleComplex W m).map
        ((Functor.whiskeringLeft _ _ (ModuleCat.{u} k)).obj groundFamily)).homology ⟶
      tensorFamily (P ⋙ ObjectProperty.ι _) (groundHomology W m) :=
  ShortComplex.homologyMap
      (unitComplex W m (P ⋙ ObjectProperty.ι _) ≫ toTensorHomology W m (P ⋙ ObjectProperty.ι _)) ≫
    (trivialComplexHomologyIso _).hom

/-- The scalars go to the elements `1 ⊗ h`. -/
theorem resolutionHomologyIso_constants (n : ℕ) :
    unitClass P W (n + p) ≫ (resolutionHomologyIso P W p n).hom =
      (coefficientSpaceHomologyIso W groundFamily p n).hom ≫
        HomologicalComplex.homologyMap
          (mooreMap (coefficientSpaceMap W p (scalars (P ⋙ resolutionDG k)))) n := by
  have : ∀ j, Module.Flat k ((P ⋙ ObjectProperty.ι _).obj j) :=
    fun j => inferInstanceAs (Module.Flat k (P.obj j).obj)
  have := quasiIso_augmentationHom P W (n + p)
  have := quasiIso_toTensorHomology W (n + p) (P ⋙ ObjectProperty.ι _)
  have := quasiIso_scaleComplex W (n + p) (P ⋙ ObjectProperty.ι _)
  refine Eq.trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (coefficientSpaceHomologyIso W (P ⋙ resolutionDG k) p n).hom) ?_))
    (coefficientSpaceHomologyIso_naturality W p (scalars (P ⋙ resolutionDG k)) n)
  simp only [unitClass, resolutionCycleHomologyIso, discreteHomologyIso, Iso.trans_hom,
    Iso.symm_hom, asIso_inv, asIso_hom, Category.assoc, Iso.hom_inv_id_assoc,
    ShortComplex.homologyMap_comp, IsIso.hom_inv_id_assoc]
  rw [← Category.assoc, IsIso.comp_inv_eq, ← ShortComplex.homologyMap_comp,
    ← ShortComplex.homologyMap_comp]
  refine homologyMap_eq_of_τ₂ ((unitComplex_scaleComplex W (n + p) _).trans ?_)
  exact NatTrans.ext (funext fun j => (congrArg (cycleFunctor W (n + p)).map
    (groundAlgebra_hom_ext (fromGround ((discreteFamily (P ⋙ ObjectProperty.ι _)).obj j))
      (fromGround ((P ⋙ resolutionDG k).obj j) ≫ (augmentationHom P).app j))).trans
        ((cycleFunctor W (n + p)).map_comp _ _))

end Resolution

end DerivedGeometry.RanContractible

end
