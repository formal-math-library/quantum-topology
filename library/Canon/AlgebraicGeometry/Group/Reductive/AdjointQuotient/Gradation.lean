import Canon.AlgebraicGeometry.GIT.Quotient
import Canon.RepresentationTheory.GeometricLanglands.Satake.Classical
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.DirectSum.Module
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.GradedObject
import Mathlib.CategoryTheory.GradedObject.Braiding
import Mathlib.CategoryTheory.GradedObject.Monoidal
import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Rep.Basic

universe u v w

open CategoryTheory AlgebraicGeometry

namespace Representation

variable {k : Type u} [CommRing k] {G : Type v} [Group G] {V : Type w} [AddCommGroup V]
  [Module k V] (ρ : Representation k G V)

/-- The adjoint quotient map `V → Spec Inv(V)`: `Spec` of the inclusion `Inv(V) ⊂ Sym V*`, where
`Inv(V) = ρ.polynomialFunctionInvariants = symInvariants ρ.dual`. An alias of the Chevalley map
`AlgebraicGeometry.chevalleyMap` of the dual representation `ρ.dual` on `V*`.
See more: beilinson-drinfeld-hitchin, §3.8.11, unnumbered.
Catalogue: rt-def-adjoint-quotient-2. -/
noncomputable abbrev quotientMap :
    Spec (CommRingCat.of (SymmetricAlgebra k (Module.Dual k V))) ⟶
      characteristicVariety (Representation.dual ρ) :=
  chevalleyMap (Representation.dual ρ)

/-- The adjoint quotient `C = Spec (Sym 𝔤*)^G` (for `ρ = Ad`), the target of `quotientMap`. An
alias of the characteristic variety `AlgebraicGeometry.characteristicVariety` of `ρ.dual`.
See more: beilinson-drinfeld-hitchin, p. 55, prose (§2.10.5).
Catalogue: rt-def-chevalley-restriction-theorem-adjoint-quotient. -/
noncomputable abbrev adjointQuotient : Scheme :=
  characteristicVariety (Representation.dual ρ)

/-- The Chevalley restriction `Inv(𝔤) → Sym 𝔥*`, restricting invariant polynomials to `𝔥 ⊂ 𝔤`;
the Chevalley restriction theorem identifies its image with `(Sym 𝔥*)^W`, so `C = W\𝔥`.
See more: beilinson-drinfeld-hitchin, p. 55, prose (§2.10.5).
Catalogue: rt-def-chevalley-restriction-theorem-adjoint-quotient. -/
noncomputable def chevalleyRestriction (𝔥 : Submodule k V) :
    ρ.polynomialFunctionInvariants →ₐ[k] SymmetricAlgebra k (Module.Dual k 𝔥) :=
  (SymmetricAlgebra.lift (SymmetricAlgebra.ι k _ ∘ₗ 𝔥.subtype.dualMap)).comp
    ρ.polynomialFunctionInvariants.val

variable {ι : Type*}

/-- `𝔱°_M ⊂ Spec Sym 𝔱*`: the points where no root `α_i`, `i ∉ J` (not a root of `M`), vanishes.
See more: agkrrv-restricted-variation, §20.4.1, unnumbered.
Catalogue: rt-def-regular-locus-am. -/
def rootRegularLocus (α : ι → Module.Dual k V) (J : Set ι) :
    Set (PrimeSpectrum (SymmetricAlgebra k (Module.Dual k V))) :=
  {x | ∀ i, i ∉ J → SymmetricAlgebra.ι k _ (α i) ∉ x.asIdeal}

/-- The `(G,M)`-regular locus `a°_M ⊂ a_M = Spec (Sym 𝔱*)^{W_M}` (`ρ` the action of `W_M` on `𝔱`):
the image of `𝔱°_M` under the quotient map `𝔱 → 𝔱 // W_M`.
See more: agkrrv-restricted-variation, §20.4.1, unnumbered.
Catalogue: rt-def-regular-locus-am. -/
def leviRegularLocus (α : ι → Module.Dual k V) (J : Set ι) :
    Set (PrimeSpectrum ρ.polynomialFunctionInvariants) :=
  PrimeSpectrum.comap ρ.polynomialFunctionInvariants.val.toRingHom '' rootRegularLocus α J

end Representation

namespace CategoryTheory.GradedObject

variable (k : Type u) [CommRing k] (Λ : Type v)

/-- A `Λ`-graded `k`-module is finitely generated: finitely many nonzero pieces, each finitely
generated (equivalently `⊕_ν M_ν` is a finitely generated `k`-module).
See more: mirkovic-vilonen-geometric-satake, §6, p. 20, prose (end of page).
Catalogue: rt-not-category-x-graded-k-modules-functor-f. -/
def IsFinitelyGenerated : ObjectProperty (GradedObject Λ (ModuleCat.{w} k)) := fun M =>
  {ν | Nontrivial (M ν)}.Finite ∧ ∀ ν, Module.Finite k (M ν)

/-- `Mod_k(Λ)` (`Λ = X_*(T)`): finitely generated `k`-modules with a `Λ`-grading. For `Λ` an
additive monoid it is a monoidal category (`isMonoidal_isFinitelyGenerated`), and for `Λ`
commutative (`k Λ : Type w`) a symmetric monoidal category: `SymmetricCategory` is inferred from
`GradedObject.symmetricCategory` and `ObjectProperty.fullSymmetricSubcategory`, with the braiding
`M_μ ⊗ N_μ' ≅ N_μ' ⊗ M_μ`, `m ⊗ n ↦ n ⊗ m` (no sign) on each summand.
See more: mirkovic-vilonen-geometric-satake, §6, p. 20, prose (end of page).
Catalogue: rt-not-category-x-graded-k-modules-functor-f. -/
abbrev GradedFGModuleCat : Type _ := (IsFinitelyGenerated.{u, v, w} k Λ).FullSubcategory

variable {k Λ} {C : Type*} [Category C]

/-- `F = ⊕_ν F_ν : C ⥤ Mod_k(Λ)`, the family `(F_ν)` assembled into one graded functor.
See more: mirkovic-vilonen-geometric-satake, §6, p. 20, prose (end of page).
Catalogue: rt-not-category-x-graded-k-modules-functor-f. -/
def gradedFunctor (F : Λ → C ⥤ ModuleCat.{w} k)
    (hF : ∀ X, IsFinitelyGenerated k Λ (fun ν => (F ν).obj X)) :
    C ⥤ (IsFinitelyGenerated.{u, v, w} k Λ).FullSubcategory :=
  (IsFinitelyGenerated k Λ).lift (Functor.pi' F) hF

end CategoryTheory.GradedObject

namespace CategoryTheory.GradedObject

open MonoidalCategory

variable (k Λ : Type w) [CommRing k] [AddMonoid Λ] [DecidableEq Λ]

/-- The tensor structure of `Mod_k(Λ)`: finitely generated graded modules are closed under the
convolution product `(M ⊗ N)_ν = ⊕_{μ + μ' = ν} M_μ ⊗_k N_μ'` of `GradedObject Λ (ModuleCat k)`
and contain its unit `k` in degree `0`, so `GradedFGModuleCat k Λ` is monoidal
(`ObjectProperty.fullMonoidalSubcategory`).
See more: mirkovic-vilonen-geometric-satake, §6, p. 20, prose (end of page).
Catalogue: rt-not-category-x-graded-k-modules-functor-f. -/
instance isMonoidal_isFinitelyGenerated : (IsFinitelyGenerated.{w, w, w} k Λ).IsMonoidal where
  prop_unit := by
    have hz (i : Λ) (hi : i ≠ 0) : Subsingleton ((𝟙_ (GradedObject Λ (ModuleCat.{w} k))) i) :=
      ModuleCat.subsingleton_of_isZero (Monoidal.isInitialTensorUnitApply i hi).isZero
    refine ⟨(Set.finite_singleton 0).subset fun i hi => ?_, fun i => ?_⟩
    · by_contra h
      have := hz i h
      exact not_nontrivial _ hi
    · by_cases hi : i = 0
      · subst hi
        exact Module.Finite.equiv (Monoidal.tensorUnit₀ (C := ModuleCat.{w} k)).toLinearEquiv.symm
      · have := hz i hi
        infer_instance
  prop_tensor X Y hX hY := by
    let S := {p : Λ × Λ | Nontrivial (X p.1) ∧ Nontrivial (Y p.2)}
    have hS : S.Finite := (hX.1.prod hY.1).subset fun p hp => hp
    have hspan (ν : Λ) : ⨆ p : {p : Λ × Λ // p ∈ S ∧ p.1 + p.2 = ν},
        LinearMap.range (Monoidal.ιTensorObj X Y p.1.1 p.1.2 ν p.2.2).hom = ⊤ := by
      set N := ⨆ p : {p : Λ × Λ // p ∈ S ∧ p.1 + p.2 = ν},
        LinearMap.range (Monoidal.ιTensorObj X Y p.1.1 p.1.2 ν p.2.2).hom
      have h : ModuleCat.ofHom N.mkQ = 0 := by
        refine Monoidal.tensorObj_ext _ _ fun i j hij => ?_
        ext x
        change N.mkQ (Monoidal.ιTensorObj X Y i j ν hij x) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        by_cases hp : (i, j) ∈ S
        · exact Submodule.mem_iSup_of_mem ⟨(i, j), hp, hij⟩ (LinearMap.mem_range_self _ x)
        · have hx : x = 0 := by
            have hs : Subsingleton (X i) ∨ Subsingleton (Y j) :=
              (not_and_or.mp hp).imp not_nontrivial_iff_subsingleton.mp
                not_nontrivial_iff_subsingleton.mp
            change (x : TensorProduct k (X i) (Y j)) = 0
            induction x using TensorProduct.induction_on with
            | zero => rfl
            | tmul a b =>
              rcases hs with hs | hs
              · rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
              · rw [Subsingleton.elim b 0, TensorProduct.tmul_zero]
            | add a b ha hb => rw [ha, hb, add_zero]
          rw [hx, map_zero]
          exact N.zero_mem
      refine eq_top_iff.mpr fun x _ => ?_
      simpa only [ModuleCat.hom_ofHom, Submodule.mkQ_apply, ModuleCat.hom_zero,
        LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero] using congrArg (fun f => f.hom x) h
    refine ⟨(hS.image fun p => p.1 + p.2).subset fun ν hν => ?_, fun ν => ?_⟩
    · by_contra hne
      have hempty : IsEmpty {p : Λ × Λ // p ∈ S ∧ p.1 + p.2 = ν} :=
        ⟨fun p => hne ⟨p.1, p.2.1, p.2.2⟩⟩
      have htop := hspan ν
      rw [iSup_of_empty] at htop
      have : Subsingleton ((X ⊗ Y) ν) := subsingleton_of_forall_eq 0 fun a =>
        (Submodule.mem_bot k).mp (htop ▸ Submodule.mem_top)
      exact not_nontrivial _ hν
    · have : Finite S := hS.to_subtype
      have : Finite {p : Λ × Λ // p ∈ S ∧ p.1 + p.2 = ν} :=
        Finite.of_injective (β := S) (fun p => ⟨p.1, p.2.1⟩) fun p q h =>
          Subtype.ext (congrArg (fun x : S => (x : Λ × Λ)) h)
      rw [Module.finite_def, ← hspan ν]
      refine Submodule.fg_iSup _ fun p => Module.Finite.iff_fg.mp ?_
      have := hX.2 p.1.1
      have := hY.2 p.1.2
      have : Module.Finite k (X p.1.1 ⊗ Y p.1.2 : ModuleCat.{w} k) :=
        inferInstanceAs (Module.Finite k (TensorProduct k (X p.1.1) (Y p.1.2)))
      infer_instance

end CategoryTheory.GradedObject

namespace Rep

/-- Satake data for `Rep(G^∨)`: a category `R` of finite-dimensional representations of `G^∨`
with its fibre functor `ω : R ⥤ Mod_k` (for instance `FDRep k G^∨` and its forgetful functor), an
equivalence `S : R ≃ P` (`P = P(Gr)`), the graded hypercohomology `H^* : P ⥤ ℤ`-graded modules,
and the fibre identification `ω V ≅ ⊕_i H^i(S V)`, natural in `V`.
See more: ginzburg-perverse-loop-group, §4.1, unnumbered.
Catalogue: rt-def-topological-gradation-representations-g. -/
structure SatakeFiberData {k : Type u} [CommRing k] {R : Type*} [Category R]
    (ω : R ⥤ ModuleCat.{w} k) (P : Type*) [Category P] where
  /-- The Satake functor `Rep(G^∨) → P(Gr)`. -/
  sat : R ⥤ P
  /-- Geometric Satake: `sat` is an equivalence. -/
  isEquivalence : sat.IsEquivalence
  /-- Hypercohomology with its cohomological grading. -/
  hyper : P ⥤ GradedObject ℤ (ModuleCat.{w} k)
  /-- The fibre functor identification `ω V ≅ ⊕_i H^i(S V)`. -/
  fiberIso (V : R) : ω.obj V ≃ₗ[k] DirectSum ℤ fun i => hyper.obj (sat.obj V) i
  /-- Naturality of `fiberIso`. -/
  fiberIso_natural {V W : R} (f : V ⟶ W) (x : ω.obj V) :
    fiberIso W ((ω.map f).hom x) =
      DirectSum.lmap (fun i => (hyper.map (sat.map f) i).hom) (fiberIso V x)

variable {k : Type u} [CommRing k] {R : Type*} [Category R] {ω : R ⥤ ModuleCat.{w} k}
  {P : Type*} [Category P]

/-- The topological gradation `V^top(i) ⊂ ω V`: the part of the underlying space `ω V` of `V`
sent to `H^i(S V)` by the fibre identification, so that `ω V = ⊕_i V^top(i)`.
See more: ginzburg-perverse-loop-group, §4.1, unnumbered.
Catalogue: rt-def-topological-gradation-representations-g. -/
def SatakeFiberData.topologicalGradation (D : SatakeFiberData ω P) (V : R) (i : ℤ) :
    Submodule k (ω.obj V) :=
  (LinearMap.range (DirectSum.lof k ℤ (fun j => D.hyper.obj (D.sat.obj V) j) i)).comap
    (D.fiberIso V).toLinearMap

end Rep
