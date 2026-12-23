import Canon.AlgebraicGeometry.Spectral.FormalGroup
import Canon.RingTheory.Coalgebra.Yoneda
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.MvPowerSeries.Basic

universe u

open CategoryTheory Coalgebra WithConv

variable (κ : Type u) [Field κ]

/-- Linear duality `C ↦ C^∨ = Hom_κ(C, κ)` on flat cocommutative coalgebras over a field `κ`. The
product of `λ, μ` is `C → C ⊗ C → κ ⊗ κ ≅ κ`, `c ↦ Σ λ(c₁) μ(c₂)`, with unit the counit; a
coalgebra map `f : D → C` goes to `λ ↦ λ ∘ f`. The values are commutative algebras.
See more: Lurie, Elliptic Cohomology II: Orientations, §1.3, unnumbered, prose, p. 29.
Catalogue: ht-def-coalgebra-algebra-duality-linear-dual. -/
noncomputable def FlatCocommCoalgCat.dual : (FlatCocommCoalgCat.{u, u} κ)ᵒᵖ ⥤ CommAlgCat.{u} κ where
  obj C :=
    letI := C.unop.property.2
    CommAlgCat.of κ (WithConv (C.unop.obj →ₗ[κ] κ))
  map {C D} f :=
    letI := C.unop.property.2
    letI := D.unop.property.2
    CommAlgCat.ofHom <| AlgHom.ofLinearMap
      { toFun := fun φ => toConv (φ.ofConv ∘ₗ f.unop.hom.toCoalgHom.toLinearMap)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (WithConv.ext <| LinearMap.ext fun c => by
        simp only [CoalgHom.toLinearMap_eq_coe, LinearMap.convOne_def, Algebra.linearMap_self,
          LinearMap.id_comp, LinearMap.coe_mk, AddHom.coe_mk, CoalgHomClass.counit_comp])
      (fun φ ψ => WithConv.ext (LinearMap.convMul_comp_coalgHom_distrib φ ψ _))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The topology of pointwise convergence on `C^∨`, induced from the product topology on all
functions `C → κ` with `κ` discrete.
See more: Lurie, Elliptic Cohomology II: Orientations, §1.3, unnumbered, prose, p. 29.
Catalogue: ht-def-coalgebra-algebra-duality-linear-dual. -/
@[instance_reducible]
def Coalgebra.dualTopology (C : Type u) [AddCommGroup C] [Module κ C] :
    TopologicalSpace (WithConv (C →ₗ[κ] κ)) :=
  letI : TopologicalSpace κ := ⊥
  TopologicalSpace.induced (fun f : WithConv (C →ₗ[κ] κ) => ⇑f.ofConv) inferInstance

namespace Ideal

variable {O : Type u} [CommRing O] [Algebra κ O]

/-- The functor of points `Spf(O, m)` on commutative `κ`-algebras: `A` goes to the `κ`-algebra maps
`O → A` which are `m`-adically continuous (`A` discrete), i.e. kill some power `mⁿ`.
See more: Lurie, Elliptic Cohomology II: Orientations, p. 14, prose, approach (c).
Catalogue: ht-def-functor-of-points-3. -/
def formalSpectrum (m : Ideal O) : CommAlgCat.{u} κ ⥤ Type u where
  obj A := {f : O →ₐ[κ] A // ∃ n : ℕ, m ^ n ≤ RingHom.ker f}
  map g := TypeCat.ofHom fun f => ⟨g.hom.comp f.1, f.2.imp fun _ h x hx => by
    simp only [RingHom.mem_ker, AlgHom.coe_comp, Function.comp_apply, RingHom.mem_ker.mp (h hx),
      map_zero]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The `m`-adically continuous dual of `O`: the `κ`-linear maps `O → κ` killing some power `mⁿ`,
as the union of the increasing annihilators of the `mⁿ`.
See more: Lurie, Elliptic Cohomology II: Orientations, p. 14, prose, approach (b).
Catalogue: ht-def-coalgebra-of-distributions. -/
def continuousDual (m : Ideal O) : Submodule κ (Module.Dual κ O) :=
  ⨆ n : ℕ, ((m ^ n).restrictScalars κ).dualAnnihilator

end Ideal

namespace Coalgebra.IsFormalHyperplane

variable {κ} {X : CommAlgCat.{u} κ ⥤ Type u}

/-- The maximal ideal `m` of the ring of functions `O_X ≅ κ[[t₁, …, tₙ]]` of a formal hyperplane
over a field, as the Jacobson radical of `O_X` (the maximal ideal of the local ring `O_X`).
See more: Lurie, Elliptic Cohomology II: Orientations, p. 14, prose, approach (a).
Catalogue: ht-not-ring-of-functions-3. -/
noncomputable def maximalIdeal (h : IsFormalHyperplane κ X) : Ideal h.ringOfFunctions :=
  (⊥ : Ideal h.ringOfFunctions).jacobson

/-- The functor of points `h_X(A) = Hom^cont_κ(O_X, A)` of a formal hyperplane over a field: the
`κ`-algebra maps `O_X → A` killing some power of the maximal ideal `m`.
See more: Lurie, Elliptic Cohomology II: Orientations, p. 14, prose, approach (c).
Catalogue: ht-def-functor-of-points-3. -/
noncomputable abbrev functorOfPoints (h : IsFormalHyperplane κ X) : CommAlgCat.{u} κ ⥤ Type u :=
  Ideal.formalSpectrum κ h.maximalIdeal

/-- The coalgebra of distributions `C(X)` of a formal hyperplane over a field: the `κ`-linear maps
`O_X → κ` killing some power of the maximal ideal `m`.
See more: Lurie, Elliptic Cohomology II: Orientations, p. 14, prose, approach (b).
Catalogue: ht-def-coalgebra-of-distributions. -/
noncomputable abbrev distributions (h : IsFormalHyperplane κ X) :
    Submodule κ (Module.Dual κ h.ringOfFunctions) :=
  Ideal.continuousDual κ h.maximalIdeal

end Coalgebra.IsFormalHyperplane

/-- The formal affine space `Â^n = Spf κ[[t₁, …, tₙ]]` on commutative `κ`-algebras: the maps
`κ[[t₁, …, tₙ]] → A` killing some power of `(t₁, …, tₙ)`, the kernel of the constant coefficient.
See more: Lurie, Elliptic Cohomology II: Orientations, §1, unnumbered, prose, p. 13.
Catalogue: ht-def-formal-group-over-a-field. -/
noncomputable abbrev MvPowerSeries.formalAffineSpace (n : ℕ) : CommAlgCat.{u} κ ⥤ Type u :=
  Ideal.formalSpectrum κ (RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin n) (R := κ)))

namespace AlgebraicGeometry

/-- A (smooth, connected, commutative) *formal group* over a field `κ`: an abelian group object
`G` in formal `κ`-schemes, through its functor of points to abelian groups, whose underlying
formal scheme is isomorphic to a formal affine space `Â^n = Spf κ[[t₁, …, tₙ]]`, some `n ≥ 0`.
See more: Lurie, Elliptic Cohomology II: Orientations, §1, unnumbered, prose, p. 13.
Catalogue: ht-def-formal-group-over-a-field. -/
def IsFormalGroup (G : CommAlgCat.{u} κ ⥤ AddCommGrpCat.{u}) : Prop :=
  ∃ n : ℕ, Nonempty (G ⋙ forget AddCommGrpCat ≅ MvPowerSeries.formalAffineSpace κ n)

/-- The category of formal groups over a field `κ`: the full subcategory of functors to `Ab`
spanned by the formal groups, morphisms the natural transformations (group homomorphisms).
See more: Lurie, Elliptic Cohomology II: Orientations, §1, unnumbered, prose, p. 13.
Catalogue: ht-def-formal-group-over-a-field. -/
abbrev FormalGroupCat : Type (u + 1) :=
  ObjectProperty.FullSubcategory (IsFormalGroup κ)

end AlgebraicGeometry

namespace AdicEInfinityRing

variable {P : Operad.EInfinityPair.{u}}

open ComplementaryLemmas.ModuleFunctor

/-- A *formal group over `Spf R`* for an adic `E∞`-ring `R`, as the compatible family the source
describes: for each point `Spec A → Spf R` (a map `f : R → A` to a connective `E∞`-ring with `π₀f`
continuous for discrete `π₀A`) a formal group `Ĝ_f` over `A`, and for each map `g : A → B` of
points a chosen isomorphism `g^* Ĝ_f ≅ Ĝ_{g ∘ f}` (base change along `g`), which is the evident
one at `g = id` and satisfies the cocycle condition along composable `g`, `h`.
See more: Lurie, Elliptic Cohomology II: Orientations, §2.1, prose, p. 71.
Catalogue: ht-def-formal-group-over-the-formal-spectrum-spf-r. -/
structure FormalGroupOverSpf (R : AdicEInfinityRing P) where
  /-- The formal group `Ĝ_f` over the point `f : R → A` of `Spf R`. -/
  group (A : EInfinityRingSpace P) (f : EInfinityRingSpace.Hom R.ring A)
    (hf : IsLocallyConstant (f.pi0Comp R.pi0)) :
    Under (openComponents A) ⥤ SimplicialObject AddCommGrpCat.{u}
  /-- Each member `Ĝ_f` is a formal group over `A` (`FGroup(A)`, Definition 1.6.1). -/
  isFormalGroup (A : EInfinityRingSpace P) (A₀ : A.Pi0Ring) (f : EInfinityRingSpace.Hom R.ring A)
    (hf : IsLocallyConstant (f.pi0Comp R.pi0)) :
    EInfinityRingSpace.IsFormalGroup A₀ (group A f hf)
  /-- Base change: `Ĝ_f(S) ≅ Ĝ_{g ∘ f}(S)`, `S` an algebra over `B`, an algebra over `A` through `g`. -/
  compat (A B : EInfinityRingSpace P)
    (f : EInfinityRingSpace.Hom R.ring A) (hf : IsLocallyConstant (f.pi0Comp R.pi0))
    (g : EInfinityRingSpace.Hom A B) (hgf : IsLocallyConstant ((g.comp f).pi0Comp R.pi0)) :
    Under.map (openComponentsMap g) ⋙ group A f hf ≅ group B (g.comp f) hgf
  /-- At `g = id` the base change is `Ĝ_f` applied to the identity of `S`. -/
  compat_id (A : EInfinityRingSpace P) (f : EInfinityRingSpace.Hom R.ring A)
    (hf : IsLocallyConstant (f.pi0Comp R.pi0)) (S : Under (openComponents A)) :
    (compat A A f hf (EInfinityRingSpace.Hom.id A) hf).hom.app S =
      (group A f hf).map (Under.homMk (𝟙 S.right))
  /-- The cocycle condition: base change along `h ∘ g` is base change along `g`, then along `h`. -/
  compat_comp (A B C : EInfinityRingSpace P)
    (f : EInfinityRingSpace.Hom R.ring A) (hf : IsLocallyConstant (f.pi0Comp R.pi0))
    (g : EInfinityRingSpace.Hom A B) (hgf : IsLocallyConstant ((g.comp f).pi0Comp R.pi0))
    (h : EInfinityRingSpace.Hom B C)
    (hhgf : IsLocallyConstant ((h.comp (g.comp f)).pi0Comp R.pi0)) (S : Under (openComponents C)) :
    (compat A C f hf (h.comp g) hhgf).hom.app S =
      (compat A B f hf g hgf).hom.app ((Under.map (openComponentsMap h)).obj S) ≫
        (compat B C (g.comp f) hgf h hhgf).hom.app S

end AdicEInfinityRing
