import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.ModelStructure
import Canon.Lemmas.ComplementaryLemmas.EquivariantLSpectrum.Existence
import Canon.Lemmas.ComplementaryLemmas.EquivariantLSpectrum.SmashUnital

/-!
# Equivariant `𝕃`-spectra

Let `U` be a universe of a compact group `G`. The `𝕃`-spectra on `U` are the spectra on which the
linear isometries of `U` act.

Their category has nonequivariant maps as morphisms, on which `G` acts by conjugation.

## Main definitions

* `CoordinateFree.GCategory`, `CoordinateFree.GMonad`: categories on whose morphisms `G` acts, and
  the monads on them.
* `ComplementaryLemmas.GLSpectrum.spectrification`: the spectrification of `𝕃`-prespectra.
* `ComplementaryLemmas.GLSpectrum.free`, `ComplementaryLemmas.GLSpectrum.monad`: the free `𝕃`-spectra and their
  monad `𝕃`.
-/

universe u v

open CategoryTheory Limits HomotopicalAlgebra ContAction ContAction.Based

noncomputable section

namespace ContAction.Based

variable {G : Type} [Group G] [TopologicalSpace G] {C : Type u} [Category.{v} C]
  (tensor : C ⥤ Based G ⥤ C) (ε : tensor.flip.obj (addBasepoint.obj (point G)) ≅ 𝟭 C)
  [∀ X, PreservesColimit (Functor.empty.{0} (Based G)) (tensor.obj X)]

/-- q-cofibrations in `G𝒮` or `G𝓜`: retracts of relative cell complexes on the generating
q-cofibrations `E → CE`, `E ∈ S`; generalized q-cofibrations for `S` the generalized spheres.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.7(iia)-(iib).
Catalogue: ht-def-cofibration-model-category. -/
def qCofibrationsOf (S : ObjectProperty C) : MorphismProperty C :=
  MorphismProperty.retracts fun _ _ f => IsRelativeCellComplex.{0, 0}
    (fun i : {a : Arrow C // generatingQCofibrationsOf tensor ε S a.hom} => i.1.hom) f

/-- q-fibrations: the right lifting property against the generating acyclic q-cofibrations
`CE → CE ∧ I₊`, `E ∈ S`; restricted q-fibrations for `S` the generalized spheres.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.7(iiia)-(iiib).
Catalogue: ht-def-fibration-model-category. -/
def qFibrationsOf (S : ObjectProperty C) : MorphismProperty C :=
  (generatingAcyclicQCofibrationsOf tensor ε S).rlp

end ContAction.Based

namespace CoordinateFree

variable {G : Type} [Group G] [TopologicalSpace G]

variable (G) in
/-- A *`G`-category*: `G` acts on every hom-set, by functors (`g • 𝟙 = 𝟙`, `g • (f ≫ h) =
g • f ≫ g • h`); the `G`-maps are the fixed arrows, and form the `G`-fixed category.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, p. 62, prose.
Catalogue: ht-def-the-categories-mg-and-gm-of-sg-modules. -/
class GCategory (C : Type u) [Category.{v} C] [∀ X Y : C, MulAction G (X ⟶ Y)] : Prop where
  smul_id : ∀ (g : G) (X : C), g • 𝟙 X = 𝟙 X
  smul_comp : ∀ (g : G) {X Y Z : C} (f : X ⟶ Y) (h : Y ⟶ Z), g • (f ≫ h) = (g • f) ≫ (g • h)

/-- A full subcategory of a `G`-category, `G` acting on the underlying arrows.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, p. 62, prose.
Catalogue: ht-def-the-categories-mg-and-gm-of-sg-modules. -/
instance {C : Type u} [Category.{v} C] [∀ X Y : C, MulAction G (X ⟶ Y)] (P : ObjectProperty C)
    (X Y : P.FullSubcategory) : MulAction G (X ⟶ Y) where
  smul g f := ObjectProperty.homMk (g • f.hom)
  one_smul f := InducedCategory.hom_ext (one_smul G f.hom)
  mul_smul g h f := InducedCategory.hom_ext (mul_smul g h f.hom)

/-- A full subcategory of a `G`-category is a `G`-category.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, p. 62, prose.
Catalogue: ht-def-the-categories-mg-and-gm-of-sg-modules. -/
instance {C : Type u} [Category.{v} C] [∀ X Y : C, MulAction G (X ⟶ Y)] [GCategory G C]
    (P : ObjectProperty C) : GCategory G P.FullSubcategory where
  smul_id g X := InducedCategory.hom_ext (GCategory.smul_id g X.obj)
  smul_comp g _ _ _ f h := InducedCategory.hom_ext (GCategory.smul_comp g f.hom h.hom)

/-- The arrows of a full subcategory of a category with spaces of arrows, as subspaces.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, p. 62, prose.
Catalogue: ht-def-the-categories-mg-and-gm-of-sg-modules. -/
instance {C : Type u} [Category.{v} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
    (P : ObjectProperty C) (X Y : P.FullSubcategory) : TopologicalSpace (X ⟶ Y) :=
  TopologicalSpace.induced (fun f : X ⟶ Y => f.hom) inferInstance

/-- In a full subcategory each `g ∈ G` acts continuously on the spaces of arrows.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, p. 62, prose.
Catalogue: ht-def-the-categories-mg-and-gm-of-sg-modules. -/
instance {C : Type u} [Category.{v} C] [∀ X Y : C, MulAction G (X ⟶ Y)]
    [∀ X Y : C, TopologicalSpace (X ⟶ Y)] [∀ X Y : C, ContinuousConstSMul G (X ⟶ Y)]
    (P : ObjectProperty C) (X Y : P.FullSubcategory) : ContinuousConstSMul G (X ⟶ Y) where
  continuous_const_smul g :=
    continuous_induced_rng.2 ((continuous_const_smul g).comp continuous_induced_dom)

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (𝒰 : GUniverse G U)

/-- `𝒫_G`: `G`-prespectra on `U` and their nonequivariant arrows (maps of prespectra).
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §5, prose (p. 68).
Catalogue: ht-con-equivariant-l-prespectra-and-l-spectra-the-categories-p-g-l. -/
def GPrespectrumArrows : Type 1 := GPrespectrum.{0, 0, 0} 𝒰

variable {𝒰}

/-- The underlying `G`-prespectrum of an object of `𝒫_G`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §5, prose (p. 68).
Catalogue: ht-con-equivariant-l-prespectra-and-l-spectra-the-categories-p-g-l. -/
abbrev GPrespectrumArrows.toGPrespectrum (X : GPrespectrumArrows 𝒰) : GPrespectrum.{0, 0, 0} 𝒰 :=
  X

/-- `𝒫_G(X, Y)`: all maps of the underlying prespectra.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §5, prose (p. 68).
Catalogue: ht-con-equivariant-l-prespectra-and-l-spectra-the-categories-p-g-l. -/
instance : Category (GPrespectrumArrows 𝒰) where
  Hom X Y := X.toGPrespectrum.toPrespectrum ⟶ Y.toGPrespectrum.toPrespectrum
  id X := 𝟙 X.toGPrespectrum.toPrespectrum
  comp f g := f ≫ g

/-- `G` acts on `𝒫_G(X, Y)` by conjugation, `g f g⁻¹`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, p. 62, prose.
Catalogue: ht-def-the-categories-mg-and-gm-of-sg-modules. -/
instance (X Y : GPrespectrumArrows 𝒰) : MulAction G (X ⟶ Y) :=
  GPrespectrum.conjMulAction X.toGPrespectrum Y.toGPrespectrum

/-- `𝒫_G(X, Y)` is a space: the topology induced by `f ↦ (f_V)_V` from the product of the
compact-open topologies on the spaces `C(X_V, Y_V)`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, p. 62, prose.
Catalogue: ht-def-the-categories-mg-and-gm-of-sg-modules. -/
instance (X Y : GPrespectrumArrows 𝒰) : TopologicalSpace (X ⟶ Y) :=
  TopologicalSpace.induced (fun f : X ⟶ Y => f.map) inferInstance

/-- Each `g ∈ G` acts continuously on `𝒫_G(X, Y)`: `f_V ↦ g f_V g⁻¹` is a composite with fixed
maps, continuous for the compact-open topology.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, p. 62, prose.
Catalogue: ht-def-the-categories-mg-and-gm-of-sg-modules. -/
instance (X Y : GPrespectrumArrows 𝒰) : ContinuousConstSMul G (X ⟶ Y) where
  continuous_const_smul g := continuous_induced_rng.2 (continuous_pi fun V =>
    ((ContinuousMap.continuous_postcomp ⟨Y.toGPrespectrum.act V g, (Y.continuous_act V).comp
      (continuous_const.prodMk continuous_id)⟩).comp (ContinuousMap.continuous_precomp
        ⟨X.toGPrespectrum.act V g⁻¹, (X.continuous_act V).comp
          (continuous_const.prodMk continuous_id)⟩)).comp
      ((continuous_apply V).comp continuous_induced_dom))

/-- Conjugation is by functors, so `𝒫_G` is a `G`-category.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, p. 62, prose.
Catalogue: ht-def-the-categories-mg-and-gm-of-sg-modules. -/
instance : GCategory G (GPrespectrumArrows 𝒰) where
  smul_id g X := Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext fun x =>
    show X.act V g (X.act V g⁻¹ x) = x by rw [← X.act_mul, mul_inv_cancel, X.act_one])
  smul_comp g X Y Z f h := Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext fun x =>
    show Z.act V g (h.map V (f.map V (X.act V g⁻¹ x))) =
      Z.act V g (h.map V (Y.act V g⁻¹ (Y.act V g (f.map V (X.act V g⁻¹ x))))) by
    rw [← Y.act_mul, inv_mul_cancel, Y.act_one])

variable (𝒰) in
/-- `𝒮_G`: `G`-spectra on `U` and their nonequivariant arrows, a full subcategory of `𝒫_G`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, p. 62, prose.
Catalogue: ht-def-l-spectrum-2. -/
abbrev GSpectrumArrows : Type 1 :=
  ObjectProperty.FullSubcategory fun X : GPrespectrumArrows 𝒰 => GPrespectrum.IsSpectrum X

variable (G) in
/-- A *`G`-monad* on a `G`-category: a monad that is a `G`-functor, with unit and product
`G`-maps (`𝕃` lives on `𝒮_G`, not merely on `G𝒮`).
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, p. 62, prose.
Catalogue: ht-def-l-spectrum-2. -/
structure GMonad (C : Type u) [Category.{v} C] [∀ X Y : C, MulAction G (X ⟶ Y)] where
  toMonad : Monad C
  map_smul : ∀ {X Y : C} (g : G) (f : X ⟶ Y), toMonad.map (g • f) = g • toMonad.map f
  smul_η : ∀ (g : G) (X : C), g • toMonad.η.app X = toMonad.η.app X
  smul_μ : ∀ (g : G) (X : C), g • toMonad.μ.app X = toMonad.μ.app X

variable {C : Type u} [Category.{v} C] [∀ X Y : C, MulAction G (X ⟶ Y)]

/-- An algebra `(E, ξ)` of a `G`-monad whose action `ξ : 𝕃E → E` is a `G`-map: on `𝒮_G` an
*`𝕃`-spectrum*, on `𝒫_G` an *`𝕃`-prespectrum* (`S_G[𝕃]`, `P_G[𝕃]`).
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, p. 62, prose.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §5, prose (p. 68).
Catalogue: ht-def-l-spectrum-2.
Catalogue: ht-con-equivariant-l-prespectra-and-l-spectra-the-categories-p-g-l. -/
structure GMonad.Algebra (𝕃 : GMonad G C) extends 𝕃.toMonad.Algebra where
  smul_a : ∀ g : G, g • a = a

/-- Arrows `f : E → E'` of `𝕃`-(pre)spectra: nonequivariant, `f ∘ ξ = ξ' ∘ 𝕃f`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, p. 62, prose.
Catalogue: ht-def-the-categories-mg-and-gm-of-sg-modules. -/
instance (𝕃 : GMonad G C) : Category 𝕃.Algebra where
  Hom X Y := X.toAlgebra ⟶ Y.toAlgebra
  id X := 𝟙 X.toAlgebra
  comp f g := f ≫ g

/-- `G` acts on the arrows of `𝕃`-algebras by conjugation of the underlying arrows: `g • f` is
again an arrow of algebras, since `𝕃` is a `G`-functor and `ξ, ξ'` are `G`-maps.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, p. 62, prose.
Catalogue: ht-con-equivariant-l-prespectra-and-l-spectra-the-categories-p-g-l. -/
instance [GCategory G C] (𝕃 : GMonad G C) (E E' : 𝕃.Algebra) : MulAction G (E ⟶ E') where
  smul g f := ⟨g • f.f, by
    rw [𝕃.map_smul, ← E'.smul_a g, ← GCategory.smul_comp, f.h, GCategory.smul_comp, E.smul_a]⟩
  one_smul f := Monad.Algebra.Hom.ext (one_smul G f.f)
  mul_smul g h f := Monad.Algebra.Hom.ext (mul_smul g h f.f)

/-- `P_G[𝕃]`, `S_G[𝕃]` (algebras of a `G`-monad on a `G`-category) are `G`-categories.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, p. 62, prose.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §5, prose (p. 68).
Catalogue: ht-con-equivariant-l-prespectra-and-l-spectra-the-categories-p-g-l. -/
instance [GCategory G C] (𝕃 : GMonad G C) : GCategory G 𝕃.Algebra where
  smul_id g E := Monad.Algebra.Hom.ext (GCategory.smul_id g E.A)
  smul_comp g _ _ _ f h := Monad.Algebra.Hom.ext (GCategory.smul_comp g f.f h.f)

/-- The arrows of `𝕃`-algebras, a subspace of the arrows of the underlying objects.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, p. 62, prose.
Catalogue: ht-def-the-categories-mg-and-gm-of-sg-modules. -/
instance [∀ X Y : C, TopologicalSpace (X ⟶ Y)] (𝕃 : GMonad G C) (E E' : 𝕃.Algebra) :
    TopologicalSpace (E ⟶ E') :=
  TopologicalSpace.induced (fun f : E ⟶ E' => f.f) inferInstance

/-- Each `g ∈ G` acts continuously on the arrows of `𝕃`-algebras.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, p. 62, prose.
Catalogue: ht-def-the-categories-mg-and-gm-of-sg-modules. -/
instance [GCategory G C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
    [∀ X Y : C, ContinuousConstSMul G (X ⟶ Y)] (𝕃 : GMonad G C) (E E' : 𝕃.Algebra) :
    ContinuousConstSMul G (E ⟶ E') where
  continuous_const_smul g :=
    continuous_induced_rng.2 ((continuous_const_smul g).comp continuous_induced_dom)

/-- The free algebra `(𝕃X, μ)` of a `G`-monad; `μ` is a `G`-map.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.2(ii).
Catalogue: ht-def-sphere-sg-module-and-generalized-sphere-sg-module. -/
def GMonad.free (𝕃 : GMonad G C) : C ⥤ 𝕃.Algebra where
  obj X := ⟨𝕃.toMonad.free.obj X, fun g => 𝕃.smul_μ g X⟩
  map f := 𝕃.toMonad.free.map f
  map_id X := 𝕃.toMonad.free.map_id X
  map_comp f g := 𝕃.toMonad.free.map_comp f g

end CoordinateFree

namespace ComplementaryLemmas

open CoordinateFree

variable {G : Type} [Group G]

section GFunctor

universe u' v'

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  [∀ X Y : C, MulAction G (X ⟶ Y)] [∀ X Y : D, MulAction G (X ⟶ Y)]

variable (G C) in
/-- The `G`-maps of a `G`-category, the arrows that `G` fixes.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, p. 62, prose.
Catalogue: ht-def-the-categories-mg-and-gm-of-sg-modules. -/
def gMaps : MorphismProperty C := fun _ _ f => ∀ g : G, g • f = f

instance [GCategory G C] : (gMaps G C).IsMultiplicative where
  id_mem X g := GCategory.smul_id g X
  comp_mem f h hf hh g := (GCategory.smul_comp g f h).trans (by rw [hf g, hh g])

variable {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
  (hR : ∀ (g : G) {X Y : D} (f : X ⟶ Y), R.map (g • f) = g • R.map f)
  (hη : ∀ (g : G) (X : C), g • adj.unit.app X = adj.unit.app X)

include hR hη

theorem homEquiv_smul [GCategory G C] (g : G) {X : C} {Y : D} (f : L.obj X ⟶ Y) :
    adj.homEquiv X Y (g • f) = g • adj.homEquiv X Y f := by
  rw [adj.homEquiv_unit, hR, adj.homEquiv_unit, GCategory.smul_comp, hη]

/-- A left adjoint of a `G`-functor is a `G`-functor if the unit consists of `G`-maps. -/
theorem leftAdjoint_map_smul [GCategory G C] (g : G) {X Y : C} (f : X ⟶ Y) :
    L.map (g • f) = g • L.map f := by
  refine (adj.homEquiv _ _).injective ?_
  have h {X Y : C} (f : X ⟶ Y) : adj.homEquiv _ _ (L.map f) = f ≫ adj.unit.app Y := by
    rw [adj.homEquiv_unit]
    exact (adj.unit.naturality f).symm
  rw [homEquiv_smul adj hR hη, h, h, GCategory.smul_comp, hη]

theorem smul_counit [GCategory G C] (g : G) (Y : D) : g • adj.counit.app Y = adj.counit.app Y := by
  refine (adj.homEquiv _ _).injective ?_
  have h : adj.homEquiv _ _ (adj.counit.app Y) = 𝟙 (R.obj Y) := by
    rw [adj.homEquiv_unit, adj.right_triangle_components]
  rw [homEquiv_smul adj hR hη, h, GCategory.smul_id]

/-- The `G`-monad of an adjunction of `G`-functors. -/
def gMonadOfAdjunction [GCategory G C] : GMonad G C where
  toMonad := adj.toMonad
  map_smul g f := (congrArg R.map (leftAdjoint_map_smul adj hR hη g f)).trans (hR g _)
  smul_η := hη
  smul_μ g _ := (hR g _).symm.trans (congrArg R.map (smul_counit adj hR hη g _))

end GFunctor

variable [TopologicalSpace G]
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse G U}

namespace GLPrespectrum

variable (𝒰) in
/-- The underlying `G`-prespectrum of an `𝕃`-prespectrum, as a functor. -/
def forget : GLPrespectrum 𝒰 ⥤ GPrespectrumArrows 𝒰 where
  obj X := X.toGPrespectrum
  map f := f.toHom

instance : (forget 𝒰).Faithful := ⟨fun h => GLPrespectrum.Hom.ext h⟩

/-- `G` acts on the maps of `𝕃`-prespectra by conjugation.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §5, prose (p. 68).
Catalogue: ht-con-equivariant-l-prespectra-and-l-spectra-the-categories-p-g-l. -/
instance (X Y : GLPrespectrum 𝒰) : MulAction G (X ⟶ Y) where
  smul g f := ⟨g • (forget 𝒰).map f, fun {V W} p x => by
    have h (y : Y.space V) : Y.act W g (Y.isom (p.conj 𝒰.act 𝒰.act V.2.2 W.2.2 g⁻¹) y) =
        Y.isom p (Y.act V g y) := by
      rw [← Y.isom_conj, ← ThomPoint.conj_mul, mul_inv_cancel, ThomPoint.conj_one]
    change Y.act W g (f.toHom.map W (X.act W g⁻¹ (X.isom p x))) =
      Y.isom p (Y.act V g (f.toHom.map V (X.act V g⁻¹ x)))
    rw [← X.isom_conj, f.map_isom, h]⟩
  one_smul f := (forget 𝒰).map_injective (one_smul G ((forget 𝒰).map f))
  mul_smul g h f := (forget 𝒰).map_injective (mul_smul g h ((forget 𝒰).map f))

/-- The maps of `𝕃`-prespectra are a subspace of the maps of prespectra. -/
instance (X Y : GLPrespectrum 𝒰) : TopologicalSpace (X ⟶ Y) :=
  .induced (forget 𝒰).map inferInstance

instance (X Y : GLPrespectrum 𝒰) : ContinuousConstSMul G (X ⟶ Y) where
  continuous_const_smul g :=
    continuous_induced_rng.2 ((continuous_const_smul g).comp continuous_induced_dom)

/-- The `𝕃`-prespectra form a `G`-category. -/
instance : GCategory G (GLPrespectrum 𝒰) where
  smul_id g X := (forget 𝒰).map_injective (GCategory.smul_id g ((forget 𝒰).obj X))
  smul_comp g _ _ _ f h :=
    (forget 𝒰).map_injective (GCategory.smul_comp g ((forget 𝒰).map f) ((forget 𝒰).map h))

end GLPrespectrum

namespace GLSpectrum

variable (𝒰) in
/-- The underlying `G`-spectrum of an `𝕃`-spectrum, as a functor. -/
def forget : GLSpectrum 𝒰 ⥤ GSpectrumArrows 𝒰 where
  obj E := ⟨E.obj.toGPrespectrum, E.property⟩
  map f := ObjectProperty.homMk f.hom.toHom

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

section Spectrification

/-- The maps out of the spectrification of `D` are the maps out of `D`. -/
def spectrificationEquiv (D : GLPrespectrum 𝒰) (Z : GLSpectrum 𝒰) :
    ((exists_spectrification D).choose ⟶ Z) ≃ (D ⟶ (ObjectProperty.ι _).obj Z) :=
  .ofBijective (fun φ => (exists_spectrification D).choose_spec.choose ≫ φ.hom)
    ((Function.bijective_iff_existsUnique _).2
      ((exists_spectrification D).choose_spec.choose_spec.2.2 Z))

theorem spectrificationEquiv_comp (D : GLPrespectrum 𝒰) (Z Z' : GLSpectrum 𝒰) (g : Z ⟶ Z') (h) :
    spectrificationEquiv D Z' (h ≫ g) = spectrificationEquiv D Z h ≫ (ObjectProperty.ι _).map g :=
  (Category.assoc _ h.hom g.hom).symm

/-- The spectrification functor `L : 𝒫_G[𝕃] → 𝒮_G[𝕃]`, left adjoint to the inclusion: the maps of
`𝕃`-spectra out of `LD` are the maps out of `D` that commute with the linear isometries.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §5, prose (p. 68).
Catalogue: ht-con-equivariant-l-prespectra-and-l-spectra-the-categories-p-g-l. -/
def spectrification : GLPrespectrum 𝒰 ⥤ GLSpectrum 𝒰 :=
  Adjunction.leftAdjointOfEquiv spectrificationEquiv spectrificationEquiv_comp

/-- Spectrification is left adjoint to the inclusion of the `𝕃`-spectra in the `𝕃`-prespectra. -/
def spectrificationAdjunction : spectrification (𝒰 := 𝒰) ⊣ ObjectProperty.ι _ :=
  Adjunction.adjunctionOfEquivLeft spectrificationEquiv spectrificationEquiv_comp

theorem unit_spectrification (D : GLPrespectrum 𝒰) :
    spectrificationAdjunction.unit.app D = (exists_spectrification D).choose_spec.choose :=
  (Adjunction.adjunctionOfEquivLeft_unit_app spectrificationEquiv spectrificationEquiv_comp D).trans
    (Category.comp_id (exists_spectrification D).choose_spec.choose)

theorem smul_unit_spectrification (g : G) (D : GLPrespectrum 𝒰) :
    g • spectrificationAdjunction.unit.app D = spectrificationAdjunction.unit.app D := by
  rw [unit_spectrification]
  refine GLPrespectrum.Hom.ext (Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext fun x => ?_))
  have h (x : D.space V) : D.act V g (D.act V g⁻¹ x) = x := by
    rw [← D.act_mul, mul_inv_cancel, D.act_one]
  exact ((exists_spectrification D).choose_spec.choose_spec.1 V g _).symm.trans
    (congrArg ((exists_spectrification D).choose_spec.choose.toHom.map V) (h x))

/-- Spectrification is a `G`-functor. -/
theorem spectrification_map_smul (g : G) {D D' : GLPrespectrum 𝒰} (f : D ⟶ D') :
    spectrification.map (g • f) = g • spectrification.map f :=
  leftAdjoint_map_smul spectrificationAdjunction (fun _ _ _ _ => rfl) smul_unit_spectrification g f

end Spectrification

section Free

/-- The maps of `𝕃`-spectra out of the free `𝕃`-spectrum on `E` are the maps of spectra out of
`E`. -/
def freeEquiv (E : GSpectrumArrows 𝒰) (Z : GLSpectrum 𝒰) :
    ((exists_free E.obj.toGPrespectrum).choose ⟶ Z) ≃ (E ⟶ (forget 𝒰).obj Z) :=
  .ofBijective (fun φ => ObjectProperty.homMk
      ((exists_free E.obj.toGPrespectrum).choose_spec.choose ≫ φ.hom.toHom))
    ((Function.bijective_iff_existsUnique _).2 fun f =>
      ((exists_free E.obj.toGPrespectrum).choose_spec.choose_spec.2.2 Z f.hom).imp fun _ h =>
        ⟨InducedCategory.hom_ext h.1, fun φ hφ => h.2 φ (congrArg (fun k => k.hom) hφ)⟩)

theorem freeEquiv_comp (E : GSpectrumArrows 𝒰) (Z Z' : GLSpectrum 𝒰) (g : Z ⟶ Z') (h) :
    freeEquiv E Z' (h ≫ g) = freeEquiv E Z h ≫ (forget 𝒰).map g := rfl

/-- The free `𝕃`-spectrum on a `G`-spectrum.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, p. 62, prose.
Catalogue: ht-def-l-spectrum-2. -/
def free : GSpectrumArrows 𝒰 ⥤ GLSpectrum 𝒰 :=
  Adjunction.leftAdjointOfEquiv freeEquiv freeEquiv_comp

/-- The free functor is left adjoint to the forgetful functor. -/
def freeAdjunction : free ⊣ forget 𝒰 :=
  Adjunction.adjunctionOfEquivLeft freeEquiv freeEquiv_comp

theorem unit_free (E : GSpectrumArrows 𝒰) : (freeAdjunction.unit.app E).hom =
    (exists_free E.obj.toGPrespectrum).choose_spec.choose :=
  congrArg (fun f : E ⟶ (forget 𝒰).obj (free.obj E) => f.hom)
    (Adjunction.adjunctionOfEquivLeft_unit_app freeEquiv freeEquiv_comp E)

theorem smul_unit_free (g : G) (E : GSpectrumArrows 𝒰) :
    g • freeAdjunction.unit.app E = freeAdjunction.unit.app E := by
  refine InducedCategory.hom_ext ?_
  change g • (freeAdjunction.unit.app E).hom = (freeAdjunction.unit.app E).hom
  rw [unit_free]
  refine Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext fun x => ?_)
  let D := E.obj.toGPrespectrum
  have h (x : D.space V) : D.act V g (D.act V g⁻¹ x) = x := by
    rw [← D.act_mul, mul_inv_cancel, D.act_one]
  exact ((exists_free D).choose_spec.choose_spec.1 V g _).symm.trans
    (congrArg ((exists_free D).choose_spec.choose.map V) (h x))

variable (𝒰) in
/-- The `G`-monad `𝕃` on `𝒮_G`: `𝕃E` is the underlying spectrum of the free `𝕃`-spectrum on `E`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, p. 62, prose.
Catalogue: ht-def-l-spectrum-2. -/
def monad : GMonad G (GSpectrumArrows 𝒰) :=
  gMonadOfAdjunction freeAdjunction (fun _ _ _ _ => rfl) smul_unit_free

end Free

end GLSpectrum

open GLSpectrum

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

end ComplementaryLemmas
