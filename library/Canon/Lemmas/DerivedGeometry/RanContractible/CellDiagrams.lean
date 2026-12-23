import Canon.Lemmas.AlgebraicTopology.MooreHomology
import Canon.Lemmas.DerivedGeometry.RanContractible.CoefficientResolution
import Canon.Lemmas.DerivedGeometry.RanContractible.SmallPoints
import Mathlib.Algebra.Category.ModuleCat.Ulift

/-!
# Maps from one cell, as a diagram on the points

For a functor `G` on finitely generated algebras and a complex `W` over the ground field the
spaces of maps from a cell into `W` with coefficients in the resolutions of the algebras of the
points form a simplicial diagram on the small category of points, whose homology is
`(A, s) ↦ A ⊗ H(W)`.  The scalars give a map from the constant diagram at the space over the
ground field.

## Main definitions and results

* `DerivedGeometry.RanContractible.cellDiagram`, `DerivedGeometry.RanContractible.cellGround`.
* `DerivedGeometry.RanContractible.cellConstants`: the scalars.
* `DerivedGeometry.RanContractible.cellHomologyIso`: the homology.
* `DerivedGeometry.RanContractible.cellConstants_homology`: the scalars on homology.
-/

universe u

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology CategoryTheory.SimplicialObject
  TensorProduct

noncomputable section

namespace DerivedGeometry.RanContractible

attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

attribute [local instance 2000] CommRing.toRing

section Homology

variable {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B] (Φ : A ⥤ B) [Φ.Additive]
  [Φ.PreservesHomology] {m : ℕ}

/-- The homology of the normalised chains after an exact functor. -/
def exactHomologyIso {X : SimplicialObject A} {Y : SimplicialObject B} (hY : Y = X ⋙ Φ) {R : A}
    (r : R ≅ (mooreChains X).homology m) {T : B} (t : Φ.obj R ≅ T) :
    (mooreChains Y).homology m ≅ T :=
  (HomologicalComplex.homologyFunctor _ _ m).mapIso ((normalizedMooreComplex _).mapIso (eqToIso hY))
    ≪≫ (mooreHomologyNatIso Φ m).app X ≪≫ Φ.mapIso r.symm ≪≫ t

/-- The homology of the normalised chains of an object isomorphic to one after an exact functor. -/
def homologyIsoOfIso {X : SimplicialObject A} {Z : SimplicialObject B} (e : Z ≅ X ⋙ Φ) {U : A}
    (g : U ≅ (mooreChains X).homology m) : (mooreChains Z).homology m ≅ Φ.obj U :=
  (HomologicalComplex.homologyFunctor _ _ m).mapIso ((normalizedMooreComplex _).mapIso e) ≪≫
    (mooreHomologyNatIso Φ m).app X ≪≫ Φ.mapIso g.symm

/-- A simplicial diagram whose maps over each simplex are identities is constant. -/
def constIso {I : Type*} [Category* I] {X : SimplicialObject A} {Y : SimplicialObject (I ⥤ A)}
    (e : ∀ l i, X.obj l ≅ (Y.obj l).obj i)
    (h : ∀ l {i i' : I} (f : i ⟶ i'), (e l i).hom ≫ (Y.obj l).map f = (e l i').hom)
    (h' : ∀ {l l'} (θ : l ⟶ l') (i : I), X.map θ ≫ (e l' i).hom = (e l i).hom ≫ (Y.map θ).app i) :
    X ⋙ Functor.const I ≅ Y :=
  NatIso.ofComponents (fun l => NatIso.ofComponents (e l) fun f =>
    (Category.id_comp _).trans (h l f).symm) fun θ => NatTrans.ext (funext (h' θ))

/-- Two commutative squares side by side, after a map and before one. -/
theorem comp_squares {C : Type*} [Category C] {X₀ X₁ X₂ X₃ X₄ X₅ Y₃ Y₄ : C} (a : X₀ ⟶ X₁)
    {b : X₁ ⟶ X₂} {c : X₂ ⟶ X₃} {d : X₃ ⟶ X₄} (t : X₄ ⟶ X₅) {c₀ : X₁ ⟶ Y₃} {h : Y₃ ⟶ X₃}
    {d₀ : Y₃ ⟶ Y₄} {e : Y₄ ⟶ X₄} (hn : b ≫ c = c₀ ≫ h) (hk : h ≫ d = d₀ ≫ e) :
    (a ≫ b) ≫ c ≫ d ≫ t = (a ≫ c₀ ≫ d₀) ≫ e ≫ t := by
  simp only [Category.assoc, reassoc_of% hn, reassoc_of% hk]

/-- A map of simplicial objects on the homology of the normalised chains, after an exact functor. -/
theorem homologyMap_exactHomologyIso {X X' : SimplicialObject A} {Y Z : SimplicialObject B}
    (e : Z ≅ X ⋙ Φ) (hY : Y = X' ⋙ Φ) {α : X ⟶ X'} {β : Z ⟶ Y}
    (hβ : β ≫ eqToHom hY = e.hom ≫ Functor.whiskerRight α Φ) {U R : A}
    {g : U ≅ (mooreChains X).homology m} {r : R ≅ (mooreChains X').homology m} {u : U ⟶ R}
    (h : u ≫ r.hom = g.hom ≫ HomologicalComplex.homologyMap (mooreMap α) m) {T : B}
    (t : Φ.obj R ≅ T) :
    HomologicalComplex.homologyMap (mooreMap β) m ≫ (exactHomologyIso Φ hY r t).hom =
      (homologyIsoOfIso Φ e g).hom ≫ Φ.map u ≫ t.hom := by
  have key : HomologicalComplex.homologyMap (mooreMap α) m ≫ r.inv = g.inv ≫ u := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let H := normalizedMooreComplex B ⋙ HomologicalComplex.homologyFunctor B (ComplexShape.down ℕ) m
  have hc : H.map β ≫ H.map (eqToHom hY) = H.map e.hom ≫ H.map (Functor.whiskerRight α Φ) :=
    (H.map_comp _ _).symm.trans ((congrArg H.map hβ).trans (H.map_comp _ _))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hc).trans (comp_squares _ t.hom
    ((mooreHomologyNatIso Φ m).hom.naturality α)
    ((Φ.map_comp _ _).symm.trans ((congrArg Φ.map key).trans (Φ.map_comp _ _)))))

end Homology

variable {k : Type u} [Field k] (G : Algebras k ⥤ Type u)

/-- Diagrams of modules on the points, lifted to the small category of points. -/
abbrev liftPointModules :
    (Points G ⥤ ModuleCat.{u} k) ⥤ (Points G ⥤ ModuleCat.{u + 1} k) :=
  (Functor.whiskeringRight _ _ _).obj (ModuleCat.uliftFunctor.{u + 1, u} k)

instance preservesFiniteLimits_liftPointModules : PreservesFiniteLimits (liftPointModules G) :=
  ⟨fun _ _ _ => inferInstance⟩

instance preservesFiniteColimits_liftPointModules :
    PreservesFiniteColimits (liftPointModules G) :=
  ⟨fun _ _ _ => inferInstance⟩

/-- Diagrams of modules on the points, as diagrams on the small category of points. -/
abbrev smallDiagram : (Points G ⥤ ModuleCat.{u} k) ⥤ (SmallPoints G ⥤ ModuleCat.{u + 1} k) :=
  liftPointModules G ⋙ (toSmall G).functor

/-- A module, lifted to the universe of the small category of points. -/
abbrev liftModule (M : ModuleCat.{u} k) : ModuleCat.{u + 1} k :=
  (ModuleCat.uliftFunctor.{u + 1, u} k).obj M

/-- The algebras of the points. -/
abbrev pointAlgebra : Points G ⥤ Algebras k :=
  CategoryOfElements.π G

/-- Lifting a tensor product is tensoring with the lifted module. -/
def liftTensorIso (M : ModuleCat.{u} k) :
    (smallDiagram G).obj
        (tensorFamily (pointAlgebra G ⋙ ObjectProperty.ι _) M) ≅
      (toSmall G).functor.obj ((sections G).obj (liftModule M)) :=
  (toSmall G).functor.mapIso (NatIso.ofComponents
    (fun a => LinearEquiv.toModuleIso
      ((ULift.moduleEquiv (R := k) (M := a.1.1 ⊗[k] M)).trans
        (TensorProduct.congr (LinearEquiv.refl k a.1.1) ULift.moduleEquiv.symm)))
    fun {a a'} f => ModuleCat.hom_ext (LinearMap.ext fun ⟨t⟩ => by
      induction t using TensorProduct.induction_on with
      | zero => exact (map_zero _).trans (map_zero _).symm
      | add s t hs ht =>
        exact (map_add _ (ULift.up s) (ULift.up t)).trans
          ((congrArg₂ (· + ·) hs ht).trans (map_add _ (ULift.up s) (ULift.up t)).symm)
      | tmul a m => rfl))

/-- A lifted pure tensor. -/
theorem liftTensorIso_tmul (M : ModuleCat.{u} k) (i : SmallPoints G) (a : i.objDown.1.1) (m : M) :
    (liftTensorIso G M).hom.app i (ULift.up (a ⊗ₜ[k] m)) =
      a ⊗ₜ[k] (ULift.up m : liftModule M) :=
  rfl

variable [Algebra ℚ k] (W : SemifreeModule (groundAlgebra k).obj) (p : ℤ)

/-- The resolutions of the algebras of the points. -/
abbrev pointResolution : Points G ⥤ CommDGAlgCat.{u} k :=
  pointAlgebra G ⋙ resolutionDG k

/-- **The maps from a cell of degree `p` into `W`, as a diagram on the points.** -/
def cellDiagram : SimplicialObject (SmallPoints G ⥤ ModuleCat.{u + 1} k) :=
  coefficientSpace W (pointAlgebra G ⋙ resolutionDG k) p ⋙ smallDiagram G

omit [Algebra ℚ k] in
/-- The maps from a cell of degree `p` into `W` over the ground field. -/
def cellGround : SimplicialObject (ModuleCat.{u + 1} k) :=
  tensorForms (groundAlgebra k) ⋙ cycleFunctor W p ⋙ ModuleCat.uliftFunctor.{u + 1, u} k

omit [Algebra ℚ k] in
/-- The maps of the space with scalar coefficients are identities. -/
theorem coefficientSpace_groundFamily_map (l : SimplexCategoryᵒᵖ) {i i' : SmallPoints G}
    (f : i ⟶ i') :
    ((coefficientSpace W (groundFamily (J := Points G)) p ⋙ smallDiagram G).obj l).map f = 𝟙 _ :=
  ((ModuleCat.uliftFunctor.{u + 1, u} k).congr_map (((cycleFunctor W p).congr_map
    ((formsFunctor l).map_id (groundAlgebra k))).trans ((cycleFunctor W p).map_id _))).trans
      ((ModuleCat.uliftFunctor.{u + 1, u} k).map_id _)

omit [Algebra ℚ k] in
/-- The constant diagram at the space over the ground field. -/
def cellGroundIso :
    cellGround W p ⋙ Functor.const (SmallPoints G) ≅
      coefficientSpace W (groundFamily (J := Points G)) p ⋙ smallDiagram G :=
  constIso (fun _ _ => Iso.refl _) (coefficientSpace_groundFamily_map G W p) fun _ _ => rfl

/-- **The scalars**, from the constant diagram at the space over the ground field. -/
def cellConstants : cellGround W p ⋙ Functor.const (SmallPoints G) ⟶ cellDiagram G W p :=
  (cellGroundIso G W p).hom ≫
    Functor.whiskerRight (coefficientSpaceMap W p (scalars (pointAlgebra G ⋙ resolutionDG k)))
      (smallDiagram G)

/-- The homology of the diagram: `(A, s) ↦ A ⊗ H(W)`. -/
def cellHomologyIso (m : ℕ) :
    (mooreChains (cellDiagram G W p)).homology m ≅
      (toSmall G).functor.obj ((sections G).obj (liftModule (groundHomology W (m + p)))) :=
  exactHomologyIso (smallDiagram G) (Y := cellDiagram G W p) rfl
    (resolutionHomologyIso (pointAlgebra G) W p m)
    (liftTensorIso G (groundHomology W (m + p)))

/-- The homology of the constant diagram, as the homology with scalar coefficients. -/
def cellGroundHomologyIso (m : ℕ) :
    (mooreChains (cellGround W p ⋙ Functor.const (SmallPoints G))).homology m ≅
      (smallDiagram G).obj ((cycleComplex W (m + p)).map
        ((Functor.whiskeringLeft _ _ (ModuleCat.{u} k)).obj
          (groundFamily (J := Points G)))).homology :=
  homologyIsoOfIso (smallDiagram G) (cellGroundIso G W p)
    (coefficientSpaceHomologyIso W groundFamily p m)

/-- **The scalars on homology** send a class to `1 ⊗` the class. -/
theorem cellConstants_homology (m : ℕ) :
    HomologicalComplex.homologyMap (mooreMap (cellConstants G W p)) m ≫
        (cellHomologyIso G W p m).hom =
      (cellGroundHomologyIso G W p m).hom ≫
        (smallDiagram G).map (unitClass (pointAlgebra G) W (m + p)) ≫
          (liftTensorIso G (groundHomology W (m + p))).hom :=
  homologyMap_exactHomologyIso (smallDiagram G) (cellGroundIso G W p) (Y := cellDiagram G W p) rfl
    (β := cellConstants G W p) (Category.comp_id _)
    (resolutionHomologyIso_constants (pointAlgebra G) W p m)
    (liftTensorIso G (groundHomology W (m + p)))

end DerivedGeometry.RanContractible

end
