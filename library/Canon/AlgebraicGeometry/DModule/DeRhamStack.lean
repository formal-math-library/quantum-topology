import Canon.AlgebraicGeometry.DModule.DirectImage
import Canon.AlgebraicGeometry.DModule.HolonomicComplex
import Canon.AlgebraicGeometry.DModule.InverseImage
import Canon.AlgebraicGeometry.DModule.Kashiwara
import Canon.AlgebraicGeometry.Prestack.DerivedScheme
import Canon.AlgebraicGeometry.Prestack.QuasiCoherent.ModuleCategory
import Canon.ClassicalLanglands.DModule.IntegrableConnection
import Canon.DerivedGeometry.CrystalComparison
import Canon.DerivedGeometry.DeRham
import Canon.DerivedGeometry.PointPrestack
import Canon.InfinityCat.EssentialImage
import Canon.InfinityCat.FullyFaithful
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.RingTheory.LaurentSeries

noncomputable section

universe w v u' v' u

open CategoryTheory Opposite
open scoped TensorProduct

namespace AlgebraicGeometry

namespace AffineScheme

/-- `S ↦ S_red = Spec (Γ(S) ⧸ nil Γ(S))` on affine schemes.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Preface §1.4, unnumbered
(footnote 3).
Catalogue: rt-def-de-rham-prestack. -/
def reduction : AffineScheme.{u} ⥤ AffineScheme.{u} :=
  equivCommRingCat.functor ⋙ CommRingCat.reduction.op ⋙ equivCommRingCat.inverse

/-- The closed immersions `S_red ↪ S`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Preface §1.4, unnumbered
(footnote 3).
Catalogue: rt-def-de-rham-prestack. -/
def fromReduction : reduction ⟶ 𝟭 AffineScheme.{u} :=
  Functor.whiskerLeft equivCommRingCat.functor
    (Functor.whiskerRight (NatTrans.op CommRingCat.toReduction) equivCommRingCat.inverse) ≫
    equivCommRingCat.unitIso.inv

end AffineScheme

namespace Prestack

variable (C : Type u') [Category.{v'} C]

/-- The de Rham prestack `Y_dR(S) := Y(S_red)`, functorial in the prestack `Y`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Preface §1.4, unnumbered
(footnote 3).
Catalogue: rt-def-de-rham-prestack. -/
def deRham : (AffineScheme.{u}ᵒᵖ ⥤ C) ⥤ (AffineScheme.{u}ᵒᵖ ⥤ C) :=
  (Functor.whiskeringLeft _ _ C).obj AffineScheme.reduction.op

/-- The map `p_dR : Y → Y_dR`, restriction `Y(S) → Y(S_red)` along `S_red ↪ S`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Preface §1.4, unnumbered
(footnote 3).
Catalogue: rt-def-de-rham-prestack. -/
def toDeRham : 𝟭 (AffineScheme.{u}ᵒᵖ ⥤ C) ⟶ deRham C :=
  (Functor.whiskeringLeft _ _ C).map (NatTrans.op AffineScheme.fromReduction)

end Prestack

variable {k : Type u} [CommRing k]

/-- `φ^* M ∋ 1 ⊗ m`: the class of `φ ⊗ m` in `D_{Spec B → Spec A} ⊗_{D_A} M`, with `φ : A → B`
itself the order-zero operator along `φ` (`Algebra.diffOpAlongUnit`).
See more: Beilinson–Drinfeld, Quantization of Hitchin’s integrable system and Hecke eigensheaves,
§1.1.5.
Catalogue: rt-def-d-module-stack-2. -/
def DModule.pullbackUnit {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (φ : A →ₐ[k] B) (M : ModuleCat.{u} (Algebra.diffOp k A)) (m : M) :
    (Algebra.inverseImage φ).obj M :=
  (Submodule.Quotient.mk (Algebra.diffOpAlongUnit φ ⊗ₜ[ℤ] m) :
    Algebra.diffOpAlong φ ⊗[ℤ] M ⧸ ModuleCat.balancedRel (D := Algebra.diffOp k A)
      (E := Algebra.diffOp k B) (Algebra.diffOpAlong φ) M)

variable {𝒞 : Type v} [Category.{w} 𝒞] (O : 𝒞ᵒᵖ ⥤ CommAlgCat.{u} k)

/-- A D-module on a smooth stack `Y`, as a Cartesian section over the affine objects `S` of
`Y_sm` (coordinate rings `O(S)`): `D_S`-modules `M_S`, isomorphisms `φ^* M_S ≅ M_{S'}` for
`φ : S' → S`, sending `1 ⊗ m` compatibly with identities and composition.
See more: Beilinson–Drinfeld, Quantization of Hitchin’s integrable system and Hecke eigensheaves,
§1.1.5.
Catalogue: rt-def-d-module-stack-2. -/
structure CartesianDModule where
  /-- The `D_S`-module `M_S`. -/
  obj (c : 𝒞) : ModuleCat.{u} (Algebra.diffOp k (O.obj (op c)))
  /-- The transition `φ^* M_S → M_{S'}`. -/
  transition {c c' : 𝒞} (f : c' ⟶ c) : (Algebra.inverseImage (O.map f.op).hom).obj (obj c) ⟶ obj c'
  isIso_transition {c c' : 𝒞} (f : c' ⟶ c) : IsIso (transition f)
  transition_id (c : 𝒞) (m : obj c) : (transition (𝟙 c)).hom (DModule.pullbackUnit _ _ m) = m
  transition_comp {c c' c'' : 𝒞} (f : c' ⟶ c) (g : c'' ⟶ c') (m : obj c) :
    (transition (g ≫ f)).hom (DModule.pullbackUnit _ _ m) =
      (transition g).hom
        (DModule.pullbackUnit _ _ ((transition f).hom (DModule.pullbackUnit _ _ m)))

namespace CartesianDModule

variable {O}

/-- The restriction `M_S → M_{S'}`, `m ↦ 1 ⊗ m`.
See more: Beilinson–Drinfeld, Quantization of Hitchin’s integrable system and Hecke eigensheaves,
§1.1.5.
Catalogue: rt-def-d-module-stack-2. -/
def restrict (M : CartesianDModule O) {c c' : 𝒞} (f : c' ⟶ c) (m : M.obj c) : M.obj c' :=
  (M.transition f).hom (DModule.pullbackUnit _ _ m)

/-- A morphism of D-modules on `Y`: `D_S`-linear maps commuting with the transitions.
See more: Beilinson–Drinfeld, Quantization of Hitchin’s integrable system and Hecke eigensheaves,
§1.1.5.
Catalogue: rt-def-d-module-stack-2. -/
@[ext]
structure Hom (M N : CartesianDModule O) where
  /-- The component at `S`. -/
  app (c : 𝒞) : M.obj c ⟶ N.obj c
  naturality {c c' : 𝒞} (f : c' ⟶ c) :
    (Algebra.inverseImage (O.map f.op).hom).map (app c) ≫ N.transition f =
      M.transition f ≫ app c'

/-- The category `M^l(Y)` of D-modules on `Y`. -/
instance : Category (CartesianDModule O) where
  Hom := Hom
  id M := ⟨fun _ => 𝟙 _, fun _ => by
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]⟩
  comp f g := ⟨fun c => f.app c ≫ g.app c, fun _ => by
    simp only [CategoryTheory.Functor.map_comp, Category.assoc, g.naturality,
      reassoc_of% f.naturality]⟩
  id_comp f := Hom.ext (funext fun _ => Category.id_comp _)
  comp_id f := Hom.ext (funext fun _ => Category.comp_id _)
  assoc f g h := Hom.ext (funext fun _ => Category.assoc _ _ _)

/-- A coherent D-module on `Y`: every `M_S` is a finitely generated `D_S`-module (sectionwise).
See more: Beilinson–Drinfeld, Quantization of Hitchin’s integrable system and Hecke eigensheaves,
§1.1.5.
Catalogue: rt-def-d-module-stack-2. -/
def IsCoherent (M : CartesianDModule O) : Prop :=
  ∀ c : 𝒞, Module.Finite (Algebra.diffOp k (O.obj (op c))) (M.obj c)

/-- A holonomic D-module on `Y`: it is coherent, and the restriction of `M_S` to every open and
closed part of `S` of pure dimension is holonomic (`Algebra.IsHolonomicDModule`).  The charts `S`
may have components of different dimensions.  The part is `Spec B`, for a quotient `B` of `O(S)` by
an ideal that an idempotent generates.
See more: Beilinson–Drinfeld, Quantization of Hitchin’s integrable system and Hecke eigensheaves,
§1.1.5.
Catalogue: rt-def-d-module-stack-2. -/
def IsHolonomic (M : CartesianDModule O) : Prop :=
  M.IsCoherent ∧ ∀ (c : 𝒞) (B : Type u) [CommRing B] [Algebra k B] (φ : O.obj (op c) →ₐ[k] B)
    (hB : ∀ p ∈ minimalPrimes B, ringKrullDim (B ⧸ p) = ringKrullDim B),
    Function.Surjective φ → (∃ e, IsIdempotentElem e ∧ RingHom.ker φ = Ideal.span {e}) →
      Algebra.IsHolonomicDModule k B hB ((Algebra.inverseImage φ).obj (M.obj c))

/-- The restriction `End(M_S) → End(M_{S'})` of `End_M` along `φ : S' → S`,
`e ↦ T_φ ∘ φ^* e ∘ T_φ⁻¹` (`T_φ : φ^* M_S ≅ M_{S'}` the transition), a ring map.
See more: Beilinson–Drinfeld, Quantization of Hitchin’s integrable system and Hecke eigensheaves,
§1.1.5.
Catalogue: rt-def-d-module-stack-2. -/
def endRestrict (M : CartesianDModule O) {c c' : 𝒞} (f : c' ⟶ c) :
    Module.End (Algebra.diffOp k (O.obj (op c))) (M.obj c) →+*
      Module.End (Algebra.diffOp k (O.obj (op c'))) (M.obj c') :=
  haveI := M.isIso_transition f
  { toFun e := (inv (M.transition f) ≫
      (Algebra.inverseImage (O.map f.op).hom).map (ModuleCat.ofHom e) ≫ M.transition f).hom
    map_one' := by
      simp only [Module.End.one_eq_id, ModuleCat.ofHom_id, CategoryTheory.Functor.map_id,
        Category.id_comp, IsIso.inv_hom_id, ModuleCat.hom_id]
    map_mul' e e' := by
      simp only [Module.End.mul_eq_comp, ModuleCat.ofHom_comp, CategoryTheory.Functor.map_comp,
        ← ModuleCat.hom_comp, Category.assoc, IsIso.hom_inv_id_assoc]
    map_zero' := by
      simp only [ModuleCat.ofHom_zero, CategoryTheory.Functor.map_zero, Limits.zero_comp,
        Limits.comp_zero, ModuleCat.hom_zero]
    map_add' e e' := by
      simp only [ModuleCat.ofHom_add, CategoryTheory.Functor.map_add, Preadditive.add_comp,
        Preadditive.comp_add, ModuleCat.hom_add] }

/-- The sheaf of algebras `End_M` on `Y_sm`, `End_M(S) = End(M_S)`, as a presheaf of rings. It is
a presheaf when every `M_{S'}` is generated over `D_{S'}` by the restrictions `1 ⊗ m` (the
source's case: `D_{S'→S} = O_{S'} ⊗_{O_S} D_S` for smooth charts).
See more: Beilinson–Drinfeld, Quantization of Hitchin’s integrable system and Hecke eigensheaves,
§1.1.5.
Catalogue: rt-def-d-module-stack-2. -/
def endPresheaf (M : CartesianDModule O)
    (hM : ∀ {c c' : 𝒞} (f : c' ⟶ c), Submodule.span (Algebra.diffOp k (O.obj (op c')))
      (Set.range (M.restrict f)) = ⊤) : 𝒞ᵒᵖ ⥤ RingCat.{u} where
  obj c := RingCat.of (Module.End (Algebra.diffOp k (O.obj (op c.unop))) (M.obj c.unop))
  map f := RingCat.ofHom (M.endRestrict f.unop)
  map_id c := by
    have key (e : Module.End _ (M.obj c.unop)) (m : M.obj c.unop) :
        M.endRestrict (𝟙 c.unop) e (M.restrict (𝟙 c.unop) m) = M.restrict (𝟙 c.unop) (e m) := by
      have := M.isIso_transition (𝟙 c.unop)
      simp only [restrict, endRestrict, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        ConcreteCategory.comp_apply]
      erw [IsIso.hom_inv_id_apply]
      rfl
    refine RingCat.hom_ext (RingHom.ext fun e => LinearMap.ext fun x => ?_)
    change M.endRestrict (𝟙 c.unop) e x = e x
    have hx : M.restrict (𝟙 c.unop) x = x := M.transition_id c.unop x
    rw [← hx, key, hx]
    exact M.transition_id c.unop (e x)
  map_comp {a b c} f g := by
    have key {d d' : 𝒞} (h : d' ⟶ d) (e : Module.End _ (M.obj d)) (m : M.obj d) :
        M.endRestrict h e (M.restrict h m) = M.restrict h (e m) := by
      have := M.isIso_transition h
      simp only [restrict, endRestrict, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        ConcreteCategory.comp_apply]
      erw [IsIso.hom_inv_id_apply]
      rfl
    refine RingCat.hom_ext (RingHom.ext fun e => LinearMap.ext_on (hM (g.unop ≫ f.unop)) ?_)
    rintro _ ⟨m, rfl⟩
    change M.endRestrict (g.unop ≫ f.unop) e (M.restrict (g.unop ≫ f.unop) m) =
      M.endRestrict g.unop (M.endRestrict f.unop e) (M.restrict (g.unop ≫ f.unop) m)
    have hc (x : M.obj a.unop) : M.restrict (g.unop ≫ f.unop) x =
        M.restrict g.unop (M.restrict f.unop x) := M.transition_comp f.unop g.unop x
    rw [key, hc, hc, key, key]

end CartesianDModule

end AlgebraicGeometry

namespace CategoryTheory.Pseudofunctor.PresheafLimit

variable {C : Type u'} [Category.{v'} C] {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, w}}
  {Y Y' : Cᵒᵖ ⥤ Type u}

/-- The pullback `φ^! : F(Y') ⥤ F(Y)` along a map of prestacks `φ : Y → Y'`: `M(S, φ y)`.
See more: Gaitsgory, The contractibility of the space of rational maps, §0.4.3, unnumbered.
Catalogue: rt-def-contractible-prestack-locally-constant-d-modules. -/
def pullback (φ : Y ⟶ Y') : F.PresheafLimit Y' ⥤ F.PresheafLimit Y where
  obj M :=
    { obj S y := M.obj S (φ.app (op S) y)
      hom _ _ _ f₁ f₂ _ _ h := M.hom f₁ f₂ (by
        rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, h])
      pullHom_hom _ _ _ _ g f₁ f₂ gf₁ gf₂ hgf₁ hgf₂ _ _ _ _ :=
        M.pullHom_hom g f₁ f₂ gf₁ gf₂ hgf₁ hgf₂ _ _
      hom_self _ _ f _ := M.hom_self f _
      hom_comp _ _ _ _ f₁ f₂ f₃ _ _ _ _ _ := M.hom_comp f₁ f₂ f₃ _ _ }
  map g := { hom S y := g.hom S (φ.app (op S) y), comm _ _ _ f₁ f₂ _ _ _ := g.comm f₁ f₂ _ }
  map_id _ := rfl
  map_comp _ _ := rfl

end CategoryTheory.Pseudofunctor.PresheafLimit

namespace ComplementaryLemmas

section RegularConnection

open AlgebraicGeometry DerivedGeometry
open scoped LaurentSeries PowerSeries

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
  (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (U : X.left.Opens)

attribute [local instance] sectionsAlgebra

/-- The sections on an open set `U` of a sheaf of left `D_X`-modules, as a module over the
functions on `U`. -/
@[implicit_reducible]
def dSectionsModule : Module Γ(X.left, U) (DSections M U) :=
  Module.compHom (R := (differentialOperatorSheaf X).obj.obj (op U)) _ (mulOn X U)

attribute [local instance] dSectionsModule

/-- The derivation `t d/dt` of the field of Laurent series in `t`. -/
def eulerDerivative {K : Type u} [Field K] (f : K⸨X⸩) : K⸨X⸩ :=
  (PowerSeries.X : K⟦X⟧) • LaurentSeries.derivative K f

/-- The connection of a sheaf `M` of left `D_X`-modules is regular along the arc `φ`, a point of
the open set `U` with values in the Laurent series in `t` over a field `K`: the pullback of `M` has
a lattice, finitely generated over the power series, that the operator `θ = t d/dt` of the pulled
back connection maps to itself. -/
def IsRegularOnArc {K : Type u} [Field K] [Algebra k K] (φ : Γ(X.left, U) →ₐ[k] K⸨X⸩) : Prop :=
  letI := φ.toRingHom.toAlgebra
  ∃ (θ : K⸨X⸩ ⊗[Γ(X.left, U)] DSections M U →+ K⸨X⸩ ⊗[Γ(X.left, U)] DSections M U)
    (Λ : Submodule K⟦X⟧ (K⸨X⸩ ⊗[Γ(X.left, U)] DSections M U)),
    (∀ (f : K⸨X⸩) v, θ (f • v) = eulerDerivative f • v + f • θ v) ∧
    (∀ m (r : ℕ) (a : Fin r → Γ(X.left, U)) n, RepresentsDerivative M U m a n →
      θ (1 ⊗ₜ m) = ∑ i, eulerDerivative (φ (a i)) ⊗ₜ n i) ∧
    Λ.FG ∧ Submodule.span K⸨X⸩ (Λ : Set (K⸨X⸩ ⊗[Γ(X.left, U)] DSections M U)) = ⊤ ∧
      ∀ v ∈ Λ, θ v ∈ Λ

/-- A lisse D-module with regular singularities on a smooth scheme `X`: a vector bundle with a flat
connection, regular along every arc in `X`. -/
def IsRegularLisse : Prop :=
  ClassicalLanglands.IsIntegrableConnection M ∧
    ∀ U : X.left.Opens, IsAffineOpen U → ∀ (K : Type u) [Field K] [Algebra k K]
      (φ : Γ(X.left, U) →ₐ[k] K⸨X⸩), IsRegularOnArc M U φ

end RegularConnection

open Simplicial SSet in
/-- The objects of the full subcategory of a stable infinity-category `C` that a class `G` of
objects generates: the smallest class that contains `G`, is closed under colimits of small diagrams
and contains the fibre of each map between two of its objects. -/
def generatedObjects {C : SSet.{u}} (G : Set (C _⦋0⦌)) : Set (C _⦋0⦌) :=
  {x | ∀ P : C _⦋0⦌ → Prop, (∀ g ∈ G, P g) →
    (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ C)
      (c : (SSet.coconeSpace p) _⦋0⦌), SSet.IsColimitCocone c →
        (∀ v : K _⦋0⦌, P (p.app _ v)) → P (SSet.coconeApex c)) →
    (∀ ⦃f x z y : C _⦋0⦌⦄ ⦃a : Edge f z⦄ ⦃b : Edge z y⦄ ⦃i : Edge f x⦄ ⦃g : Edge x y⦄
      ⦃h : Edge f y⦄ (τ₁ : Edge.CompStruct a b h) (τ₂ : Edge.CompStruct i g h),
        IsZeroVertex C z → IsPullbackSquare τ₁ τ₂ → P x → P y → P f) → P x}

end ComplementaryLemmas

namespace AlgebraicGeometry

open DerivedGeometry hiding Prestack
open Simplicial SSet ComplementaryLemmas

/-- D-modules on prestacks over `k` with their pullbacks, the functor `Y ↦ D(Y)`, `f ↦ f^!` with
values in infinity-categories.  It is the library's functor of crystals: the objects of `D(Y)` are
the quasi-coherent sheaves on `Y_dR`, so that `D(Y)` is the limit of the `D(S)` over the affine
schemes `S → Y`, formed in infinity-categories.  Three things are not as in the source.  A prestack
is a functor on all animated `k`-algebras, not only on the finitely generated ordinary ones.
D-modules are left D-modules, for which `f^!` is the pullback of sheaves and `ω_Y` the structure
sheaf of `Y_dR`.  The action of complexes on `D(Y)`, its DG structure, is left out.
See more: Gaitsgory, The contractibility of the space of rational maps, §0.4.2, unnumbered.
Catalogue: rt-def-contractible-prestack-locally-constant-d-modules. -/
def DModuleFormalism (k : Type u) [CommRing k] [Algebra ℚ k] :
    (DerivedGeometry.Prestack k)ᵒᵖ ⥤ SSet.{u + 1} :=
  DerivedGeometry.Prestack.DMod.functor k

namespace DModuleFormalism

section Constant

variable {k : Type u} [CommRing k] [Algebra ℚ k] (Y : DerivedGeometry.Prestack k)

/-- The functor `Vect → D(Y)`, `V ↦ V ⊗ ω_Y`: the pullback of D-modules along `Y → pt`, where
`D(pt) = Vect` and `ω_Y` is the pullback of `k`.
See more: Gaitsgory, The contractibility of the space of rational maps, §0.4.3, formula (0.1).
Catalogue: rt-def-contractible-prestack-locally-constant-d-modules. -/
def constantOn : (DModuleFormalism k).obj (op (DerivedGeometry.Prestack.point k)) ⟶
    (DModuleFormalism k).obj (op Y) :=
  (DModuleFormalism k).map (DerivedGeometry.Prestack.toPoint Y).op

/-- `Y` is homologically contractible: `V ↦ V ⊗ ω_Y` is fully faithful, as a functor of
infinity-categories.
See more: Gaitsgory, The contractibility of the space of rational maps, §0.4.3, formula (0.1).
Catalogue: rt-def-contractible-prestack-locally-constant-d-modules. -/
def IsHomologicallyContractible : Prop :=
  InfinityCat.IsFullyFaithful (constantOn Y)

end Constant

variable {k : Type u} [Field k] [CharZero k]

/-- The Verdier duals of lisse D-modules with regular singularities on an affine scheme `S` of
finite type over `k`, as objects of `D(S)`: the objects whose pullback to every smooth affine scheme
`X` over `S` is a lisse D-module with regular singularities on `X` (`ComplementaryLemmas.IsRegularLisse`).
If `S` is smooth that is asked of the object itself, because D-modules are left D-modules.  A left
`D_X`-module `N` is an object of `D(X)` by a localisation `L` of the complexes of left `D_X`-modules
that respects tensor products (`DerivedGeometry.IsDModuleLocalization`, with `X` as the prestack
`T`); there is one by `DerivedGeometry.crystals_equiv_dModules`, and the condition is asked for
each.
See more: Gaitsgory, The contractibility of the space of rational maps, §0.4.3, unnumbered.
Catalogue: rt-def-contractible-prestack-locally-constant-d-modules. -/
def verdierDualsOfLisse (S : DerivedGeometry.Prestack k) :
    Set ((DModuleFormalism k).obj (op S) _⦋0⦌) :=
  {E | ∀ (X : (smoothSeparatedFiniteType k).FullSubcategory), IsAffine X.obj.left →
    ∀ (T : DerivedGeometry.Prestack k) (f : T ⟶ S)
      (Λ : dModuleFibre X ⟶ DerivedGeometry.Prestack.DModTensor T)
      (L : nerve (CochainComplex (DModule X.obj) ℤ) ⟶ DerivedGeometry.Prestack.DMod T),
      IsDModuleLocalization Λ L →
        ∃ (N : DModule X.obj) (K : CochainComplex (DModule X.obj) ℤ), IsRegularLisse N.obj ∧
          Nonempty (((isQuasicoherentDModule X.obj).ι.mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K ≅
              (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj N.obj) ∧
          Nonempty (hoObj (((DModuleFormalism k).map f.op).app _ E) ≅
            hoObj (L.app _ (ComposableArrows.mk₀ K)))}

/-- The full subcategory of `D(S)` generated by the Verdier duals of lisse D-modules with regular
singularities, given by its objects, for an affine scheme `S` of finite type over `k`.
See more: Gaitsgory, The contractibility of the space of rational maps, §0.4.3, unnumbered.
Catalogue: rt-def-contractible-prestack-locally-constant-d-modules. -/
def locallyConstantAffine (S : DerivedGeometry.Prestack k) :
    Set ((DModuleFormalism k).obj (op S) _⦋0⦌) :=
  generatedObjects.{u} (verdierDualsOfLisse S)

/-- `D(Y)^{loc.const}`: the objects of `D(Y)` whose pullback to every affine scheme `S = Spec A` of
finite type over `k` that maps to `Y` is in the subcategory generated by the Verdier duals of lisse
D-modules with regular singularities.
See more: Gaitsgory, The contractibility of the space of rational maps, §0.4.3, unnumbered.
Catalogue: rt-def-contractible-prestack-locally-constant-d-modules. -/
def locallyConstant (Y : DerivedGeometry.Prestack k) :
    Set ((DModuleFormalism k).obj (op Y) _⦋0⦌) :=
  {M | ∀ (A : Type u) [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    (g : DerivedGeometry.Prestack.Spec (animatedAlgebras.ofAlgebra (k := k) A) ⟶ Y),
      ((DModuleFormalism k).map g.op).app _ M ∈ locallyConstantAffine _}

/-- `Y` is contractible: `V ↦ V ⊗ ω_Y` is an equivalence onto `D(Y)^{loc.const}`, that is, it is
fully faithful with essential image `D(Y)^{loc.const}`.
See more: Gaitsgory, The contractibility of the space of rational maps, §0.4.3, unnumbered.
Catalogue: rt-def-contractible-prestack-locally-constant-d-modules. -/
def IsContractible (Y : DerivedGeometry.Prestack k) : Prop :=
  IsHomologicallyContractible Y ∧
    {M | M ∈ (InfinityCat.essentialImage (constantOn Y)).obj (op ⦋0⦌)} = locallyConstant Y

end DModuleFormalism

end AlgebraicGeometry
