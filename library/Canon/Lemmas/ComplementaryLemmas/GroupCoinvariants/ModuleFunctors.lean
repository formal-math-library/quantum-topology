import Canon.Lemmas.PrTensor.CommAlgebra
import Canon.Lemmas.PrTensor.CompactGenerators
import Canon.PrTensor.DeligneKelly
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

/-!
# Cocontinuous functors out of the modules over an algebra

Let `R` be an algebra over a field `k` and `L` a `k`-linear category with small colimits. A
cocontinuous linear functor `G` from `R`-modules to `L` is the same as an object `X = G R` of `L`
on which `R` acts by `ρ (r s) = ρ r ≫ ρ s`, the images of the right multiplications of `R`:

* `ComplementaryLemmas.ModuleFunctors.natTrans_ext_of_app_ring`: transformations are determined at `R`;
* `ComplementaryLemmas.ModuleFunctors.exists_natTrans_app_ring`: a map `G R ⟶ G' R` that commutes with
  the actions of `R` extends to a transformation;
* `ComplementaryLemmas.ModuleFunctors.exists_functor_of_action`: every object with an action of `R`
  comes from a functor.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite PrTensor

universe u

namespace ComplementaryLemmas.ModuleFunctors

variable {k : Type u} [Field k] {R : Type u} [Ring R] [Algebra k R]

/-- The map `r ↦ r • m` of `R`-modules from the ring to a module. -/
def element {M : ModuleCat.{u} R} (m : M) : ModuleCat.of R R ⟶ M :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton R M m)

/-- A map of modules takes the map at an element to the map at its image. -/
theorem element_comp {M N : ModuleCat.{u} R} (m : M) (φ : M ⟶ N) :
    element m ≫ φ = element (φ.hom m) := by
  ext
  simp [element]

/-- The map at a multiple `r • m` is right multiplication by `r` followed by the map at `m`. -/
theorem element_smul {M : ModuleCat.{u} R} (r : R) (m : M) :
    element (r • m) = element (M := ModuleCat.of R R) r ≫ element m := by
  rw [element_comp]
  simp [element]

/-- The map at a sum is the sum of the maps. -/
theorem element_add {M : ModuleCat.{u} R} (m m' : M) :
    element (m + m') = element m + element m' := by
  ext
  simp [element]

/-- The map at `1` is the identity of the ring. -/
theorem element_one : element (M := ModuleCat.of R R) (1 : R) = 𝟙 _ := by
  ext
  simp [element]

variable {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]

omit [Preadditive L] in
/-- Two transformations out of a functor that preserves small colimits agree as soon as they agree
at the ring. -/
theorem natTrans_ext_of_app_ring {G G' : ModuleCat.{u} R ⥤ L} [PreservesColimitsOfSize.{u, u} G]
    {α β : G ⟶ G'} (h : α.app (ModuleCat.of R R) = β.app (ModuleCat.of R R)) : α = β := by
  ext M
  have hM : (ObjectProperty.ofObj fun _ : PUnit.{u + 1} => ModuleCat.of R R).colimitsClosure
      (fun J : Cat.{u, u} => (J : Type u)) M := by
    rw [PrTensorLemmas.colimitsClosure_ofObj_regular_eq_top]
    trivial
  induction hM with
  | of_mem M hM =>
    obtain ⟨i⟩ := hM
    exact h
  | @of_isoClosure M N e _ ih =>
    rw [← cancel_epi (G.map e.hom), α.naturality, β.naturality, ih]
  | of_colimitPresentation p _ ih =>
    refine (isColimitOfPreserves G p.isColimit).hom_ext fun j => ?_
    have h := ih j =≫ G'.map (p.ι.app j)
    simpa using h

/-! ### Objects with an action of the algebra -/

section Action

variable {X : L} (ρ : R →ₐ[k] (End X)ᵐᵒᵖ)

/-- The maps out of an object with an action of `R` form an `R`-module, by composition. -/
def homFunctor : L ⥤ ModuleCat.{u} R :=
  preadditiveCoyonedaObj X ⋙ ModuleCat.restrictScalars ρ.toRingHom

/-- A map out of an object with an action of `R`, as an element of the module of such maps. -/
def homElement {Y : L} (f : X ⟶ Y) : (homFunctor ρ).obj Y :=
  f

/-- A multiple of a map out of `X` is the action of the scalar followed by the map. -/
theorem smul_homElement {Y : L} (r : R) (f : X ⟶ Y) :
    r • homElement ρ f = homElement ρ ((ρ r).unop ≫ f) :=
  rfl

/-- A map of `L` acts on the maps out of `X` by composition. -/
theorem homFunctor_map_homElement {Y Y' : L} (g : Y ⟶ Y') (f : X ⟶ Y) :
    ((homFunctor ρ).map g).hom (homElement ρ f) = homElement ρ (f ≫ g) :=
  rfl

instance : (homFunctor ρ).Additive := by
  unfold homFunctor
  infer_instance

instance : (homFunctor ρ).Linear k where
  map_smul {Y Y'} f a := by
    ext (g : X ⟶ Y)
    change g ≫ (a • f) = (ρ (algebraMap k R a)).unop ≫ g ≫ f
    rw [ρ.commutes]
    change g ≫ (a • f) = (a • 𝟙 X) ≫ g ≫ f
    rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp]

/-- The maps from the ring to the maps out of `X` are the maps out of `X`. -/
def homFunctorRing :
    (homFunctor ρ ⋙ coyoneda.obj (op (ModuleCat.of R R))).CorepresentableBy X where
  homEquiv {Y} :=
    { toFun := fun f => element (homElement ρ f)
      invFun := fun g => g.hom (1 : R)
      left_inv := fun f => (smul_homElement ρ 1 f).trans (by
        rw [map_one]
        exact Category.id_comp f)
      right_inv := fun g => ModuleCat.hom_ext (LinearMap.ext_ring (by simp [element, homElement])) }
  homEquiv_comp {Y Y'} g f := (element_comp (homElement ρ f) ((homFunctor ρ).map g)).symm

variable [HasColimitsOfSize.{u, u} L]

/-- The functor of maps out of an object with an action of `R` has a left adjoint: it is defined
at the ring, and hence at every module. -/
instance : (homFunctor ρ).IsRightAdjoint := by
  apply Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
  refine top_unique fun M h => ?_
  clear h
  have hM : (ObjectProperty.ofObj fun _ : PUnit.{u + 1} => ModuleCat.of R R).colimitsClosure
      (fun J : Cat.{u, u} => (J : Type u)) M := by
    rw [PrTensorLemmas.colimitsClosure_ofObj_regular_eq_top]
    trivial
  induction hM with
  | of_mem M hM =>
    obtain ⟨i⟩ := hM
    exact (homFunctorRing ρ).isCorepresentable
  | @of_isoClosure M N e _ ih =>
    have : (homFunctor ρ ⋙ coyoneda.obj (op M)).IsCorepresentable := ih
    exact ((homFunctor ρ ⋙ coyoneda.obj (op M)).corepresentableBy.ofIso
      (Functor.isoWhiskerLeft (homFunctor ρ) (coyoneda.mapIso e.symm.op))).isCorepresentable
  | of_colimitPresentation p _ ih =>
    exact Functor.leftAdjointObjIsDefined_of_isColimit p.isColimit ih

/-- The functor `M ↦ X ⊗ M`, left adjoint to the functor of maps out of `X`. -/
def tensorFunctor : ModuleCat.{u} R ⥤ L :=
  (homFunctor ρ).leftAdjoint

/-- Maps out of `X ⊗ M` are the `R`-linear maps from `M` to the maps out of `X`. -/
def tensorAdjunction : tensorFunctor ρ ⊣ homFunctor ρ :=
  Adjunction.ofIsRightAdjoint (homFunctor ρ)

/-- `X ⊗ R` is `X`. -/
def tensorRingIso : (tensorFunctor ρ).obj (ModuleCat.of R R) ≅ X :=
  ((tensorAdjunction ρ).corepresentableBy (ModuleCat.of R R)).uniqueUpToIso (homFunctorRing ρ)

/-- A map out of `X`, read as a map out of `X ⊗ R`, corresponds to the map at it. -/
theorem homEquiv_tensorRingIso {Y : L} (f : X ⟶ Y) :
    (tensorAdjunction ρ).homEquiv (ModuleCat.of R R) Y ((tensorRingIso ρ).hom ≫ f) =
      element (homElement ρ f) := by
  change (tensorAdjunction ρ).homEquiv (ModuleCat.of R R) Y
    (((tensorAdjunction ρ).homEquiv (ModuleCat.of R R) X).symm
      (element (homElement ρ (𝟙 X))) ≫ f) = _
  rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, element_comp,
    homFunctor_map_homElement, Category.id_comp]

/-- The isomorphism of `X ⊗ R` and `X` commutes with the actions of `R`. -/
theorem tensorFunctor_map_element (r : R) :
    (tensorFunctor ρ).map (element (M := ModuleCat.of R R) r) ≫ (tensorRingIso ρ).hom =
      (tensorRingIso ρ).hom ≫ (ρ r).unop := by
  apply ((tensorAdjunction ρ).homEquiv _ _).injective
  have h := homEquiv_tensorRingIso ρ (𝟙 X)
  rw [Category.comp_id] at h
  rw [homEquiv_tensorRingIso, Adjunction.homEquiv_naturality_left, h, ← element_smul,
    smul_homElement, Category.comp_id]

/-- The functor `M ↦ X ⊗ M` is cocontinuous and linear. -/
theorem isCocontinuousLinear_tensorFunctor : IsCocontinuousLinear k (tensorFunctor ρ) := by
  have : (tensorFunctor ρ).Additive := (tensorAdjunction ρ).left_adjoint_additive
  refine ⟨this, ⟨fun {M N} f a => ((tensorAdjunction ρ).homEquiv _ _).injective ?_⟩,
    (tensorAdjunction ρ).leftAdjoint_preservesColimits⟩
  simp [Adjunction.homEquiv_unit]

variable {ρ}

/-- A map `X ⟶ G R` that commutes with the actions of `R` takes an element of a module `M` to a map
`X ⟶ G M`, linearly. -/
def extendLinear {G : ModuleCat.{u} R ⥤ L} [G.Additive] (f : X ⟶ G.obj (ModuleCat.of R R))
    (hf : ∀ r, (ρ r).unop ≫ f = f ≫ G.map (element (M := ModuleCat.of R R) r))
    (M : ModuleCat.{u} R) : M →ₗ[R] (homFunctor ρ).obj (G.obj M) where
  toFun m := homElement ρ (f ≫ G.map (element m))
  map_add' m m' := by
    rw [element_add, G.map_add]
    exact Preadditive.comp_add _ _ _ _ _ _
  map_smul' r m := by
    rw [element_smul, G.map_comp, ← Category.assoc, ← hf, Category.assoc]
    rfl

/-- A map `X ⟶ G R` that commutes with the actions of `R` gives a map `X ⊗ M ⟶ G M`, natural
in `M`. -/
def extend {G : ModuleCat.{u} R ⥤ L} [G.Additive] (f : X ⟶ G.obj (ModuleCat.of R R))
    (hf : ∀ r, (ρ r).unop ≫ f = f ≫ G.map (element (M := ModuleCat.of R R) r)) :
    tensorFunctor ρ ⟶ G where
  app M := ((tensorAdjunction ρ).homEquiv M (G.obj M)).symm
    (ConcreteCategory.ofHom (C := ModuleCat.{u} R) (extendLinear f hf M))
  naturality M N φ := by
    rw [← Adjunction.homEquiv_naturality_left_symm, ← Adjunction.homEquiv_naturality_right_symm]
    congr 1
    ext m
    change f ≫ G.map (element (φ.hom m)) = (f ≫ G.map (element m)) ≫ G.map φ
    rw [← element_comp, G.map_comp, Category.assoc]

/-- At the ring the extension is the given map. -/
theorem extend_app_ring {G : ModuleCat.{u} R ⥤ L} [G.Additive] (f : X ⟶ G.obj (ModuleCat.of R R))
    (hf : ∀ r, (ρ r).unop ≫ f = f ≫ G.map (element (M := ModuleCat.of R R) r)) :
    (extend f hf).app (ModuleCat.of R R) = (tensorRingIso ρ).hom ≫ f := by
  apply ((tensorAdjunction ρ).homEquiv _ _).injective
  rw [homEquiv_tensorRingIso]
  refine (Equiv.apply_symm_apply _ _).trans (ModuleCat.hom_ext (LinearMap.ext_ring ?_))
  change f ≫ G.map (element (1 : R)) = (1 : R) • homElement ρ f
  rw [one_smul, element_one, G.map_id, Category.comp_id]
  rfl

end Action

/-! ### The theorem -/

variable [HasColimitsOfSize.{u, u} L]

/-- Every object with an action of `R` is the value at `R`, with the images of the right
multiplications, of a cocontinuous linear functor. -/
theorem exists_functor_of_action {X : L} (ρ : R →ₐ[k] (End X)ᵐᵒᵖ) :
    ∃ (G : ModuleCat.{u} R ⥤ L) (e : G.obj (ModuleCat.of R R) ≅ X), IsCocontinuousLinear k G ∧
      ∀ r, G.map (element (M := ModuleCat.of R R) r) ≫ e.hom = e.hom ≫ (ρ r).unop :=
  ⟨tensorFunctor ρ, tensorRingIso ρ, isCocontinuousLinear_tensorFunctor ρ,
    tensorFunctor_map_element ρ⟩

/-- The action of `R` on the value at `R` of a linear functor. -/
def valueAction (G : ModuleCat.{u} R ⥤ L) [G.Additive] [G.Linear k] :
    R →ₐ[k] (End (G.obj (ModuleCat.of R R)))ᵐᵒᵖ where
  toFun r := MulOpposite.op (G.map (element (M := ModuleCat.of R R) r))
  map_one' := by
    rw [element_one, G.map_id]
    rfl
  map_mul' r s := by
    change MulOpposite.op (G.map (element (M := ModuleCat.of R R) (r • s))) = _
    rw [element_smul, G.map_comp]
    rfl
  map_zero' := by
    have : element (M := ModuleCat.of R R) (0 : R) = 0 := by
      ext
      simp [element]
    rw [this, G.map_zero]
    rfl
  map_add' r s := by
    rw [element_add, G.map_add]
    rfl
  commutes' a := by
    have h : element (M := ModuleCat.of R R) (algebraMap k R a) =
        (algebraMap k (End (ModuleCat.of R R)) a : ModuleCat.of R R ⟶ ModuleCat.of R R) :=
      ModuleCat.hom_ext <| LinearMap.ext_ring <|
        show (1 : R) * algebraMap k R a = algebraMap k R a * 1 by rw [one_mul, mul_one]
    rw [h]
    exact congrArg MulOpposite.op ((G.map_smul a (𝟙 _)).trans (congrArg (a • ·) (G.map_id _)))

/-- A map between the values at `R` of two cocontinuous linear functors that commutes with the
actions of `R` extends to a transformation. -/
theorem exists_natTrans_app_ring {G G' : ModuleCat.{u} R ⥤ L} (hG : IsCocontinuousLinear k G)
    (hG' : IsCocontinuousLinear k G') (f : G.obj (ModuleCat.of R R) ⟶ G'.obj (ModuleCat.of R R))
    (hf : ∀ r, G.map (element (M := ModuleCat.of R R) r) ≫ f =
      f ≫ G'.map (element (M := ModuleCat.of R R) r)) :
    ∃ α : G ⟶ G', α.app (ModuleCat.of R R) = f := by
  have := hG.1
  have := hG.2.1
  have := hG.2.2
  have := hG'.1
  let ρ := valueAction (k := k) G
  have h₁ : ∀ r, (ρ r).unop ≫ 𝟙 _ = 𝟙 _ ≫ G.map (element (M := ModuleCat.of R R) r) := fun r =>
    (Category.comp_id _).trans (Category.id_comp _).symm
  let γ : tensorFunctor ρ ⟶ G := extend (𝟙 _) h₁
  have hγ : γ.app (ModuleCat.of R R) = (tensorRingIso ρ).hom :=
    (extend_app_ring _ h₁).trans (Category.comp_id _)
  have := (isCocontinuousLinear_tensorFunctor ρ).2.2
  have : IsIso γ := by
    have : ∀ M, IsIso (γ.app M) := fun M =>
      PrTensorLemmas.isIso_app_of_colimitsClosure γ
        (P := ObjectProperty.ofObj fun _ : PUnit.{u + 1} => ModuleCat.of R R)
        (by rintro _ ⟨i⟩; rw [hγ]; infer_instance)
        (by rw [PrTensorLemmas.colimitsClosure_ofObj_regular_eq_top]; trivial)
    exact NatIso.isIso_of_isIso_app γ
  have h₂ : ∀ r, (ρ r).unop ≫ f = f ≫ G'.map (element (M := ModuleCat.of R R) r) := hf
  refine ⟨inv γ ≫ extend f h₂, ?_⟩
  rw [NatTrans.comp_app, NatIso.isIso_inv_app, IsIso.inv_comp_eq, hγ]
  exact extend_app_ring f h₂

end ComplementaryLemmas.ModuleFunctors
