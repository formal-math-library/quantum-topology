/-
Tests of topologically free modules over an h-adic algebra and their tensor product.
-/
import Canon.Hadic.Module
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Basis.Prod
import Canon.Hadic.Basic.Sanity
import Canon.Lemmas.FormalHom.Coordinates
import Canon.Lemmas.FormalHom.SeriesAdic
import Canon.Lemmas.FormalHom.SeriesBaseChange
import Canon.Lemmas.FormalHom.SeriesCompletedTensor
import Canon.Lemmas.FormalHom.SeriesOfComplete
import Canon.Lemmas.Hadic.ModuleMonoidal
import Canon.Lemmas.QuantumGroup.UhHopf
import Canon.QuantumGroup.UhHopf

/-!
# Tests for `Canon.Hadic.Module`

The modules are tested on three families: the modules `V[[h]]` over `k⟦X⟧` itself, whose
morphisms are all series of linear maps; the regular module of `S[[h]]`, with a series of linear
maps that is not a morphism; and the two modules of rank one over the product `k⟦X⟧ × k⟦X⟧`, on
which the unit constraints of `k`-modules fail to commute with the actions when the counit laws
fail.

The section on the module of formal series reads an object as the module `V[[h]]` over `k⟦X⟧`
with the action of `A` by endomorphisms: this module is topologically free, so separated,
complete and without `h`-torsion, which the module of polynomials is not, and it is the
completion of `k⟦X⟧ ⊗ V`; every topologically
free module over `k⟦X⟧` with an action of `A` is isomorphic to the module of an object, and
over a field so is every separated and complete module without `h`-torsion; the morphisms are
the linear maps that commute with the action.

The tensor product is computed on primitive and on group-like elements and on the generators of
the `h`-adic quantum group.  Its module `(V ⊗ W)[[h]]` is the completed tensor product over
`k⟦X⟧` of the modules `V[[h]]` and `W[[h]]`, on which a pure tensor of `A ⊗̂ A` acts factor by
factor and an element `a` of `A` acts as `Δ a`.  For a bialgebra, the associativity and unit
constraints of `k`-modules commute with the actions.
-/

namespace Hadic.ModuleSanity

open PowerSeries CategoryTheory
open scoped TensorProduct

universe u

/-! ### Modules and their morphisms -/

section Objects

variable {k : Type u} [CommRing k]

/-- The module `V[[h]]` over the algebra `k⟦X⟧` itself, for a free `k`-module `V`. -/
noncomputable def scalarModule (V : Type u) [AddCommGroup V] [Module k V] [Module.Free k V] :
    TopologicallyFreeModule k k⟦X⟧ where
  V := V
  ρ := Algebra.ofId k⟦X⟧ (FormalSeries (Module.End k V))

/-- The regular module of `S[[h]]` for a `k`-algebra `S` that is free as a `k`-module: the
module `S[[h]]` on which a series acts by left multiplication. -/
noncomputable def regular (S : Type u) [Ring S] [Algebra k S] [Module.Free k S] :
    TopologicallyFreeModule k (FormalSeries S) where
  V := S
  ρ := FormalSeries.map (Algebra.lmul k S)

/-- In the regular module the coefficient of `hⁿ` of the action of a series is the left
multiplication by its coefficient of `hⁿ`. -/
theorem coeff_regular_ρ (S : Type u) [Ring S] [Algebra k S] [Module.Free k S]
    (a : FormalSeries S) (n : ℕ) (s : S) :
    coeff n (FormalSeries.toPowerSeries ((regular (k := k) S).ρ a)) s =
      coeff n (FormalSeries.toPowerSeries a) * s := by
  change coeff n (FormalSeries.toPowerSeries (FormalSeries.map (Algebra.lmul k S) a)) s = _
  rw [FormalSeries.toPowerSeries_map, coeff_map]
  rfl

/-- A series of scalars acts on every module as itself: by the series of scalar operators. -/
theorem ρ_algebraMap {A : Type*} [Ring A] [Algebra k⟦X⟧ A] (M : TopologicallyFreeModule k A)
    (r : k⟦X⟧) (n : ℕ) :
    coeff n (FormalSeries.toPowerSeries (M.ρ (algebraMap k⟦X⟧ A r))) =
      algebraMap k (Module.End k M.V) (coeff n r) := by
  rw [AlgHom.commutes, FormalSeries.algebraMap_apply, coeff_map]

/-- The module of constant terms of a topologically free module has no torsion when `k` is a
domain. -/
theorem smul_eq_zero_iff [IsDomain k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
    (M : TopologicallyFreeModule k A) (c : k) (v : M.V) : c • v = 0 ↔ c = 0 ∨ v = 0 :=
  smul_eq_zero

/-- Over the algebra `k⟦X⟧` itself every series of linear maps is a morphism: the morphisms
from `V[[h]]` to `W[[h]]` are all the `k⟦X⟧`-linear maps. -/
theorem intertwines_scalarModule (V W : Type u) [AddCommGroup V] [Module k V] [Module.Free k V]
    [AddCommGroup W] [Module k W] [Module.Free k W] (f : ℕ → (V →ₗ[k] W)) (r : k⟦X⟧) :
    Intertwines f ((scalarModule V).ρ r) ((scalarModule W).ρ r) :=
  intertwines_algebraMap f r

/-- The composite of two morphisms is the Cauchy product of the two series, the second
morphism standing on the left. -/
theorem comp_val {A : Type*} [Ring A] [Algebra k⟦X⟧ A] {M N P : TopologicallyFreeModule k A}
    (f : M ⟶ N) (g : N ⟶ P) (n : ℕ) :
    (f ≫ g).1 n = ∑ p ∈ Finset.antidiagonal n, g.1 p.1 ∘ₗ f.1 p.2 :=
  rfl

/-- The identity morphism is the identity map in degree `0` and zero in higher degrees. -/
theorem id_val {A : Type*} [Ring A] [Algebra k⟦X⟧ A] (M : TopologicallyFreeModule k A) (n : ℕ) :
    (𝟙 M : M ⟶ M).1 n = if n = 0 then LinearMap.id else 0 :=
  rfl

/-- The exchange of the two coordinates of `ℚ × ℚ` is not a morphism of the regular module of
`(ℚ × ℚ)[[h]]`: it does not commute with the multiplication by `(1, 0)`. -/
theorem not_intertwines_swap :
    ¬ ∀ a : FormalSeries (ℚ × ℚ),
      Intertwines (FormalHom.const ((LinearMap.snd ℚ ℚ ℚ).prod (LinearMap.fst ℚ ℚ ℚ)))
        ((regular (k := ℚ) (ℚ × ℚ)).ρ a) ((regular (k := ℚ) (ℚ × ℚ)).ρ a) := by
  intro h
  have h1 := h (FormalSeries.toPowerSeries.symm (C ((1, 0) : ℚ × ℚ)))
  unfold Intertwines at h1
  rw [FormalHom.const_comp, FormalHom.comp_const] at h1
  have h2 := LinearMap.congr_fun (congrFun h1 0) ((1, 0) : ℚ × ℚ)
  simp only [LinearMap.comp_apply, FormalHom.ofSeries_apply] at h2
  erw [coeff_regular_ρ, coeff_regular_ρ] at h2
  simp at h2

end Objects

/-! ### The module of formal series of an object -/

section Series

variable {k : Type u} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- The action of `A` on the module `V[[h]]` of an object by endomorphisms over `k⟦X⟧`: an
element `a` acts by the endomorphism of the series `ρ a` of endomorphisms of `V`. -/
noncomputable def actionHom (M : TopologicallyFreeModule k A) :
    A →ₐ[k⟦X⟧] Module.End k⟦X⟧ (FormalHom.Series M.V) :=
  (FormalHom.Series.endAlgEquiv (k := k) (V := M.V)).toAlgHom.comp M.ρ

/-- The coefficient of `hⁿ` of the image of a series `∑ vⱼ hʲ` under the action of `a` is the
sum of the `(ρ a)ᵢ (vⱼ)` with `i + j = n`. -/
theorem coeff_actionHom (M : TopologicallyFreeModule k A) (a : A) (v : FormalHom.Series M.V)
    (n : ℕ) :
    (actionHom M a v).coeff n = ∑ p ∈ Finset.antidiagonal n,
      PowerSeries.coeff p.1 (FormalSeries.toPowerSeries (M.ρ a)) (v.coeff p.2) :=
  rfl

/-- The series `ρ a` is read off from the action of `a` on the constant series: its coefficient
of `hⁿ` sends a vector `u` of `V` to the coefficient of `hⁿ` of the image of `u`. -/
theorem coeff_ρ_apply (M : TopologicallyFreeModule k A) (a : A) (n : ℕ) (u : M.V) :
    PowerSeries.coeff n (FormalSeries.toPowerSeries (M.ρ a)) u =
      (actionHom M a (FormalHom.Series.mk (Pi.single 0 u))).coeff n := by
  have h := FormalHom.Series.coeff_endEquiv_symm_apply (k := k) (actionHom M a) n u
  rw [← h]
  change _ = PowerSeries.coeff n (FormalHom.Series.endEquiv.symm
    (FormalHom.Series.endEquiv (FormalSeries.toPowerSeries (M.ρ a)))) u
  rw [RingEquiv.symm_apply_apply]

/-- A basis of `V` is a topological basis of the module `V[[h]]` of an object: every formal
series of vectors is in exactly one way a convergent sum of multiples of the constant series of
the basis vectors, with a `0`-convergent family of coefficients. -/
theorem isTopologicalBasis_series {ι : Type*} (M : TopologicallyFreeModule k A)
    (b : Module.Basis ι k M.V) :
    IsTopologicalBasis k fun i =>
      (FormalHom.Series.mk (Pi.single 0 (b i)) : FormalHom.Series M.V) := by
  classical
  have h := (isTopologicalBasis_delta k ι).map_equiv k
    (FormalHom.Series.equivZeroConvergent b).symm
  have e : (fun i => (FormalHom.Series.equivZeroConvergent b).symm (delta k ι i)) =
      fun i => (FormalHom.Series.mk (Pi.single 0 (b i)) : FormalHom.Series M.V) := by
    funext i
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext (FormalHom.Series.coord_single b i).symm
  rwa [e] at h

/-- The module `V[[h]]` of every object is topologically free over `k⟦X⟧`. -/
theorem isTopologicallyFree_series (M : TopologicallyFreeModule k A) :
    IsTopologicallyFree k (FormalHom.Series M.V) :=
  isTopologicallyFree_of_isTopologicalBasis k
    (isTopologicalBasis_series M (Module.Free.chooseBasis k M.V))

/-- The module `V[[h]]` of an object is the `h`-adic completion of `k⟦X⟧ ⊗ V`, the module
`V ⊗ k⟦X⟧` of the source: the linear map over `k⟦X⟧` that sends the image of `r ⊗ v` to `r`
times the constant series `v` is bijective. -/
theorem exists_bijective_moduleCompletion_baseChange_series (M : TopologicallyFreeModule k A) :
    ∃ φ : moduleCompletion k (k⟦X⟧ ⊗[k] M.V) →ₗ[k⟦X⟧] FormalHom.Series M.V,
      Function.Bijective φ ∧ ∀ (r : k⟦X⟧) (v : M.V),
        φ (toModuleCompletion k (k⟦X⟧ ⊗[k] M.V) (r ⊗ₜ[k] v)) =
          r • FormalHom.Series.mk (Pi.single 0 v) :=
  ⟨moduleCompletionLift k (FormalHom.Series.baseChangeLift k M.V),
    FormalHom.Series.moduleCompletionLift_baseChangeLift_bijective k M.V, fun r v => by
      rw [moduleCompletionLift_toModuleCompletion, FormalHom.Series.baseChangeLift_tmul]⟩

/-- The module `V[[h]]` of an object is separated and complete for the `h`-adic topology, and
multiplication by `h` is injective on it. -/
theorem isAdicComplete_series_and_torsionFree (M : TopologicallyFreeModule k A) :
    IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (FormalHom.Series M.V) ∧
      ∀ v : FormalHom.Series M.V, (X : k⟦X⟧) • v = 0 → v = 0 :=
  (isTopologicallyFree_series M).isAdicComplete_and_torsionFree k

/-- Over a domain the module `V[[h]]` of an object has no torsion over `k⟦X⟧`. -/
theorem series_smul_eq_zero_iff [IsDomain k] (M : TopologicallyFreeModule k A) (c : k⟦X⟧)
    (v : FormalHom.Series M.V) : c • v = 0 ↔ c = 0 ∨ v = 0 :=
  smul_eq_zero

/-- A module over `k⟦X⟧` that is isomorphic to the module `V[[h]]` of an object is
topologically free. -/
theorem isTopologicallyFree_of_linearEquiv_series (M : TopologicallyFreeModule k A)
    {N : Type*} [AddCommGroup N] [Module k⟦X⟧ N]
    (e : FormalHom.Series M.V ≃ₗ[k⟦X⟧] N) : IsTopologicallyFree k N := by
  obtain ⟨s, hs⟩ := isTopologicallyFree_series M
  exact isTopologicallyFree_of_isTopologicalBasis k (hs.map_equiv k e)

/-- The free module of countable rank over `k⟦X⟧`, with polynomials in the place of series, is
not complete, so it is not isomorphic to the module `V[[h]]` of any object. -/
theorem isEmpty_linearEquiv_series_finsupp [Nontrivial k] (M : TopologicallyFreeModule k A) :
    IsEmpty (FormalHom.Series M.V ≃ₗ[k⟦X⟧] (ℕ →₀ k⟦X⟧)) :=
  ⟨fun e => not_isTopologicallyFree_finsupp k (isTopologicallyFree_of_linearEquiv_series M e)⟩

/-- The quotient of `k⟦X⟧` by the ideal of `X`, a separated and complete module on which `h`
acts by zero, is not isomorphic to the module `V[[h]]` of any object. -/
theorem isEmpty_linearEquiv_series_quotient [Nontrivial k] (M : TopologicallyFreeModule k A) :
    IsEmpty (FormalHom.Series M.V ≃ₗ[k⟦X⟧] (k⟦X⟧ ⧸ Ideal.span {(X : k⟦X⟧)})) :=
  ⟨fun e => not_isTopologicallyFree_quotient k (isTopologicallyFree_of_linearEquiv_series M e)⟩

/-- An action of `A` on the module `V[[h]]` of a free module `V` by endomorphisms over `k⟦X⟧` is
the action of exactly one object with module of constant terms `V`. -/
theorem existsUnique_actionHom_eq (V : Type u) [AddCommGroup V] [Module k V] [Module.Free k V]
    (Φ : A →ₐ[k⟦X⟧] Module.End k⟦X⟧ (FormalHom.Series V)) :
    ∃! ρ : A →ₐ[k⟦X⟧] FormalSeries (Module.End k V),
      actionHom (⟨V, ρ⟩ : TopologicallyFreeModule k A) = Φ := by
  refine ⟨(FormalHom.Series.endAlgEquiv (k := k) (V := V)).symm.toAlgHom.comp Φ, ?_, ?_⟩
  · refine AlgHom.ext fun a => ?_
    exact (FormalHom.Series.endAlgEquiv (k := k) (V := V)).apply_symm_apply (Φ a)
  · intro ρ hρ
    refine AlgHom.ext fun a => ?_
    rw [← hρ]
    exact ((FormalHom.Series.endAlgEquiv (k := k) (V := V)).symm_apply_apply (ρ a)).symm

/-- Every topologically free module over `k⟦X⟧` on which the algebra `A` acts by endomorphisms
over `k⟦X⟧` is isomorphic, with its action, to the module `V[[h]]` of an object. -/
theorem exists_linearEquiv_series {N : Type u} [AddCommGroup N] [Module k⟦X⟧ N]
    (hN : IsTopologicallyFree k N) (Φ : A →ₐ[k⟦X⟧] Module.End k⟦X⟧ N) :
    ∃ (M : TopologicallyFreeModule k A) (e : FormalHom.Series M.V ≃ₗ[k⟦X⟧] N),
      ∀ (a : A) (v : FormalHom.Series M.V), e (actionHom M a v) = Φ a (e v) := by
  obtain ⟨s, ⟨f⟩⟩ := (isTopologicallyFree_iff_exists_linearEquiv k).1 hN
  let b : Module.Basis s k (s →₀ k) := Finsupp.basisSingleOne
  let e₀ : FormalHom.Series (s →₀ k) ≃ₗ[k⟦X⟧] N :=
    (FormalHom.Series.equivZeroConvergent b).trans f
  let Ψ : Module.End k⟦X⟧ N ≃ₐ[k⟦X⟧] Module.End k⟦X⟧ (FormalHom.Series (s →₀ k)) :=
    e₀.symm.conjAlgEquiv k⟦X⟧
  refine ⟨⟨s →₀ k, (FormalHom.Series.endAlgEquiv (k := k) (V := s →₀ k)).symm.toAlgHom.comp
    (Ψ.toAlgHom.comp Φ)⟩, e₀, fun a v => ?_⟩
  have h : actionHom (⟨s →₀ k, (FormalHom.Series.endAlgEquiv (k := k)
      (V := s →₀ k)).symm.toAlgHom.comp (Ψ.toAlgHom.comp Φ)⟩ : TopologicallyFreeModule k A) a =
      Ψ (Φ a) :=
    (FormalHom.Series.endAlgEquiv (k := k) (V := s →₀ k)).apply_symm_apply (Ψ (Φ a))
  rw [h]
  change e₀ (e₀.symm (Φ a (e₀ v))) = Φ a (e₀ v)
  exact e₀.apply_symm_apply _

/-- The module of formal series over the product of a family of copies of `k` is the product of
the same family of copies of `k⟦X⟧`: a series of families is the family of the series of the
entries. -/
noncomputable def seriesPiEquiv (ι : Type*) :
    FormalHom.Series (ι → k) ≃ₗ[k⟦X⟧] (ι → k⟦X⟧) where
  toFun v := fun i => PowerSeries.mk fun n => v.coeff n i
  invFun w := FormalHom.Series.mk fun n i => PowerSeries.coeff n (w i)
  left_inv v := FormalHom.Series.ext (funext fun n => funext fun i => by
    rw [FormalHom.Series.coeff_mk, PowerSeries.coeff_mk])
  right_inv w := funext fun i => PowerSeries.ext fun n => by
    rw [PowerSeries.coeff_mk, FormalHom.Series.coeff_mk]
  map_add' v w := funext fun i => PowerSeries.ext fun n => by
    rw [Pi.add_apply, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      FormalHom.Series.coeff_add]
    rfl
  map_smul' c v := funext fun i => PowerSeries.ext fun n => by
    rw [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, PowerSeries.coeff_mul,
      PowerSeries.coeff_mk, FormalHom.Series.coeff_smul_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [PowerSeries.coeff_mk]
    rfl

/-- Over a field the product of any family of copies of the power series ring is the module of
an object: the module of formal series over the product of the same family of copies of the
field. -/
theorem exists_linearEquiv_series_pi (K : Type u) [Field K] (ι : Type u) :
    ∃ M : TopologicallyFreeModule K K⟦X⟧,
      Nonempty (FormalHom.Series M.V ≃ₗ[K⟦X⟧] (ι → K⟦X⟧)) :=
  ⟨scalarModule (ι → K), ⟨seriesPiEquiv ι⟩⟩

/-- The module of `0`-convergent families of power series on any index type is the module of
an object: the module of formal series over the free module on the index type. -/
theorem exists_linearEquiv_series_zeroConvergent (ι : Type u) :
    ∃ M : TopologicallyFreeModule k k⟦X⟧,
      Nonempty (FormalHom.Series M.V ≃ₗ[k⟦X⟧] zeroConvergentSubmodule k ι k⟦X⟧) :=
  ⟨scalarModule (ι →₀ k), ⟨FormalHom.Series.equivZeroConvergent Finsupp.basisSingleOne⟩⟩

/-- Over a field, every module over `K⟦X⟧` that is separated and complete for the `h`-adic
topology and on which multiplication by `h` is injective, with an action of the algebra `A` by
endomorphisms over `K⟦X⟧`, is isomorphic, with its action, to the module `V[[h]]` of an
object. -/
theorem exists_linearEquiv_series_of_field {K : Type u} [Field K] {A : Type*} [Ring A]
    [Algebra K⟦X⟧ A] {N : Type u} [AddCommGroup N] [Module K⟦X⟧ N]
    [IsAdicComplete (Ideal.span {(X : K⟦X⟧)}) N] (hX : ∀ v : N, (X : K⟦X⟧) • v = 0 → v = 0)
    (Φ : A →ₐ[K⟦X⟧] Module.End K⟦X⟧ N) :
    ∃ (M : TopologicallyFreeModule K A) (e : FormalHom.Series M.V ≃ₗ[K⟦X⟧] N),
      ∀ (a : A) (v : FormalHom.Series M.V), e (actionHom M a v) = Φ a (e v) := by
  obtain ⟨ι, ⟨f⟩⟩ := FormalHom.Series.exists_linearEquiv_of_field K hX
  exact exists_linearEquiv_series
    (isTopologicallyFree_of_linearEquiv_series (scalarModule (ι →₀ K)) f) Φ

/-- Over a field, a module over `K⟦X⟧` is isomorphic to the module `V[[h]]` of an object exactly
when it is separated and complete for the `h`-adic topology and multiplication by `h` is
injective on it. -/
theorem exists_linearEquiv_series_iff_of_field {K : Type u} [Field K] {N : Type u}
    [AddCommGroup N] [Module K⟦X⟧ N] :
    (∃ M : TopologicallyFreeModule K K⟦X⟧, Nonempty (FormalHom.Series M.V ≃ₗ[K⟦X⟧] N)) ↔
      IsAdicComplete (Ideal.span {(X : K⟦X⟧)}) N ∧ ∀ v : N, (X : K⟦X⟧) • v = 0 → v = 0 := by
  constructor
  · rintro ⟨M, ⟨e⟩⟩
    exact (isTopologicallyFree_of_linearEquiv_series M e).isAdicComplete_and_torsionFree K
  · rintro ⟨hN, hX⟩
    obtain ⟨ι, ⟨f⟩⟩ := FormalHom.Series.exists_linearEquiv_of_field K hX
    exact ⟨scalarModule (ι →₀ K), ⟨f⟩⟩

/-- The linear map over `k⟦X⟧` from `V[[h]]` to `W[[h]]` given by a morphism. -/
noncomputable def homLinearMap {M N : TopologicallyFreeModule k A} (f : M ⟶ N) :
    FormalHom.Series M.V →ₗ[k⟦X⟧] FormalHom.Series N.V :=
  FormalHom.Series.ofHom f.1

theorem homLinearMap_id (M : TopologicallyFreeModule k A) :
    homLinearMap (𝟙 M) = LinearMap.id :=
  FormalHom.Series.ofHom_const_id

theorem homLinearMap_comp {M N P : TopologicallyFreeModule k A} (f : M ⟶ N) (f' : N ⟶ P) :
    homLinearMap (f ≫ f') = homLinearMap f' ∘ₗ homLinearMap f :=
  FormalHom.Series.ofHom_comp f'.1 f.1

theorem homLinearMap_injective {M N : TopologicallyFreeModule k A} :
    Function.Injective (homLinearMap : (M ⟶ N) → _) :=
  fun _ _ h => Subtype.ext (FormalHom.Series.ofHom_injective h)

/-- The linear map of a morphism commutes with the action of every element of `A`. -/
theorem homLinearMap_comp_actionHom {M N : TopologicallyFreeModule k A} (f : M ⟶ N) (a : A) :
    homLinearMap f ∘ₗ actionHom M a = actionHom N a ∘ₗ homLinearMap f := by
  change FormalHom.Series.ofHom f.1 ∘ₗ
      FormalHom.Series.ofHom (FormalHom.ofSeries (FormalSeries.toPowerSeries (M.ρ a))) =
    FormalHom.Series.ofHom (FormalHom.ofSeries (FormalSeries.toPowerSeries (N.ρ a))) ∘ₗ
      FormalHom.Series.ofHom f.1
  rw [← FormalHom.Series.ofHom_comp, ← FormalHom.Series.ofHom_comp]
  exact congrArg FormalHom.Series.ofHom (f.2 a)

/-- The morphisms from `V[[h]]` to `W[[h]]` are exactly the linear maps over `k⟦X⟧` that commute
with the action of `A`. -/
theorem existsUnique_homLinearMap_eq {M N : TopologicallyFreeModule k A}
    (F : FormalHom.Series M.V →ₗ[k⟦X⟧] FormalHom.Series N.V)
    (hF : ∀ a : A, F ∘ₗ actionHom M a = actionHom N a ∘ₗ F) :
    ∃! f : M ⟶ N, homLinearMap f = F := by
  obtain ⟨φ, rfl⟩ := FormalHom.Series.ofHom_surjective F
  refine ⟨⟨φ, fun a => FormalHom.Series.ofHom_injective ?_⟩, rfl, fun f' hf' =>
    homLinearMap_injective hf'⟩
  rw [FormalHom.Series.ofHom_comp, FormalHom.Series.ofHom_comp]
  exact hF a

end Series

/-! ### The tensor product -/

section Tensor

variable {k : Type u} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  (Δ : A →ₐ[k⟦X⟧] completedTensor k A A)

/-- When `Δ a` is the pure tensor `b ⊗̂ c`, the element `a` acts on the tensor product of two
modules by `b` on the first factor and `c` on the second. -/
theorem tensorObj_ρ_of_tmul (M N : TopologicallyFreeModule k A) {a b c : A}
    (h : Δ a = tmul k b c) :
    (TopologicallyFreeModule.tensorObj Δ M N).ρ a =
      FormalSeries.map (Module.End.rTensorAlgHom k M.V N.V) (M.ρ b) *
        FormalSeries.map (Module.End.lTensorAlgHom k N.V M.V) (N.ρ c) := by
  change TopologicallyFreeModule.tensorAction M N (Δ a) = _
  rw [h, TopologicallyFreeModule.tensorAction_tmul]

/-- A primitive element, `Δ a = a ⊗̂ 1 + 1 ⊗̂ a`, acts on a tensor product by the Leibniz
rule. -/
theorem tensorObj_ρ_of_primitive (M N : TopologicallyFreeModule k A) {a : A}
    (h : Δ a = tmul k a 1 + tmul k 1 a) :
    (TopologicallyFreeModule.tensorObj Δ M N).ρ a =
      FormalSeries.map (Module.End.rTensorAlgHom k M.V N.V) (M.ρ a) +
        FormalSeries.map (Module.End.lTensorAlgHom k N.V M.V) (N.ρ a) := by
  change TopologicallyFreeModule.tensorAction M N (Δ a) = _
  rw [h, map_add, TopologicallyFreeModule.tensorAction_tmul,
    TopologicallyFreeModule.tensorAction_tmul, map_one, map_one, map_one, map_one, mul_one,
    one_mul]

/-- A group-like element, `Δ a = a ⊗̂ a`, acts on a tensor product diagonally. -/
theorem tensorObj_ρ_of_groupLike (M N : TopologicallyFreeModule k A) {a : A}
    (h : Δ a = tmul k a a) :
    (TopologicallyFreeModule.tensorObj Δ M N).ρ a =
      FormalSeries.map (Module.End.rTensorAlgHom k M.V N.V) (M.ρ a) *
        FormalSeries.map (Module.End.lTensorAlgHom k N.V M.V) (N.ρ a) :=
  tensorObj_ρ_of_tmul Δ M N h

/-- For the map `a ↦ a ⊗̂ 1` in the place of a coproduct, only the first factor is acted on. -/
theorem tensorObj_inl_ρ (M N : TopologicallyFreeModule k A) (a : A) :
    (TopologicallyFreeModule.tensorObj (inl k A A) M N).ρ a =
      FormalSeries.map (Module.End.rTensorAlgHom k M.V N.V) (M.ρ a) := by
  rw [tensorObj_ρ_of_tmul (inl k A A) M N (show inl k A A a = tmul k a 1 from rfl), map_one,
    map_one, mul_one]

/-- For the map `a ↦ 1 ⊗̂ a` in the place of a coproduct, only the second factor is acted
on. -/
theorem tensorObj_inr_ρ (M N : TopologicallyFreeModule k A) (a : A) :
    (TopologicallyFreeModule.tensorObj (inr k A A) M N).ρ a =
      FormalSeries.map (Module.End.lTensorAlgHom k N.V M.V) (N.ρ a) := by
  rw [tensorObj_ρ_of_tmul (inr k A A) M N (show inr k A A a = tmul k 1 a from rfl), map_one,
    map_one, one_mul]

/-- On a pure tensor of vectors, the coefficient of `hⁿ` of the action of a primitive element
is `aₙ v ⊗ w + v ⊗ aₙ w`. -/
theorem coeff_tensorObj_ρ_of_primitive (M N : TopologicallyFreeModule k A) {a : A}
    (h : Δ a = tmul k a 1 + tmul k 1 a) (n : ℕ) (v : M.V) (w : N.V) :
    coeff n (FormalSeries.toPowerSeries ((TopologicallyFreeModule.tensorObj Δ M N).ρ a))
        (v ⊗ₜ[k] w) =
      coeff n (FormalSeries.toPowerSeries (M.ρ a)) v ⊗ₜ[k] w +
        v ⊗ₜ[k] coeff n (FormalSeries.toPowerSeries (N.ρ a)) w := by
  have h1 := congrArg (fun z : FormalSeries (Module.End k (M.V ⊗[k] N.V)) =>
    (coeff n (FormalSeries.toPowerSeries z)) (v ⊗ₜ[k] w)) (tensorObj_ρ_of_primitive Δ M N h)
  refine h1.trans ?_
  simp only [map_add, FormalSeries.toPowerSeries_map, coeff_map, LinearMap.add_apply]
  rfl

/-- The module `(V ⊗ W)[[h]]` of the tensor product of two objects is the completed tensor
product over `k⟦X⟧` of the modules `V[[h]]` and `W[[h]]`: the linear map that sends the image of
`v ⊗ w` to the tensor product of the formal vectors `v` and `w` is bijective. -/
theorem exists_bijective_moduleCompletedTensor_tensorObj (M N : TopologicallyFreeModule k A) :
    ∃ φ : moduleCompletedTensor k (FormalHom.Series M.V) (FormalHom.Series N.V) →ₗ[k⟦X⟧]
        FormalHom.Series (TopologicallyFreeModule.tensorObj Δ M N).V,
      Function.Bijective φ ∧ ∀ (v : FormalHom.Series M.V) (w : FormalHom.Series N.V),
        φ (toModuleCompletion k (FormalHom.Series M.V ⊗[k⟦X⟧] FormalHom.Series N.V)
          (v ⊗ₜ[k⟦X⟧] w)) = FormalHom.Series.tmul k v w :=
  ⟨FormalHom.Series.completedTensorLift k M.V N.V,
    FormalHom.Series.completedTensorLift_bijective k M.V N.V,
    FormalHom.Series.completedTensorLift_tmul k⟩

/-- The action of `A ⊗̂ A` on `(V ⊗ W)[[h]]`: a pure tensor `b ⊗̂ c` sends the tensor product of
two formal vectors to the tensor product of their images, `(b ⊗ c) · (v ⊗ w) = b v ⊗ c w`. -/
theorem endAlgEquiv_tensorAction_tmul (M N : TopologicallyFreeModule k A) (b c : A)
    (v : FormalHom.Series M.V) (w : FormalHom.Series N.V) :
    FormalHom.Series.endAlgEquiv (TopologicallyFreeModule.tensorAction M N (tmul k b c))
        (FormalHom.Series.tmul k v w) =
      FormalHom.Series.tmul k (actionHom M b v) (actionHom N c w) := by
  have h1 : FormalSeries.toPowerSeries (TopologicallyFreeModule.tensorAction M N (tmul k b c)) =
      PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k M.V N.V)
          (FormalSeries.toPowerSeries (M.ρ b)) *
        PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k N.V M.V)
          (FormalSeries.toPowerSeries (N.ρ c)) :=
    congrArg FormalSeries.toPowerSeries (TopologicallyFreeModule.tensorAction_tmul M N b c)
  exact (congrArg (fun z : PowerSeries (Module.End k (M.V ⊗[k] N.V)) =>
    FormalHom.Series.endEquiv z (FormalHom.Series.tmul k v w)) h1).trans
      (FormalHom.Series.endEquiv_rTensor_mul_lTensor_tmul _ _ v w)

/-- In the tensor product of two objects an element `a` acts on `(V ⊗ W)[[h]]` as `Δ a` does. -/
theorem actionHom_tensorObj_apply (M N : TopologicallyFreeModule k A) (a : A)
    (x : FormalHom.Series (M.V ⊗[k] N.V)) :
    actionHom (TopologicallyFreeModule.tensorObj Δ M N) a x =
      FormalHom.Series.endAlgEquiv (TopologicallyFreeModule.tensorAction M N (Δ a)) x :=
  rfl

/-- When `Δ a` is the pure tensor `b ⊗̂ c`, the element `a` sends the tensor product of two
formal vectors to the tensor product of their images under `b` and under `c`. -/
theorem actionHom_tensorObj_tmul (M N : TopologicallyFreeModule k A) {a b c : A}
    (h : Δ a = tmul k b c) (v : FormalHom.Series M.V) (w : FormalHom.Series N.V) :
    actionHom (TopologicallyFreeModule.tensorObj Δ M N) a (FormalHom.Series.tmul k v w) =
      FormalHom.Series.tmul k (actionHom M b v) (actionHom N c w) := by
  refine (actionHom_tensorObj_apply Δ M N a _).trans ?_
  rw [h, endAlgEquiv_tensorAction_tmul]

/-- A primitive element, `Δ a = a ⊗̂ 1 + 1 ⊗̂ a`, acts on the tensor product of two formal
vectors by the Leibniz rule. -/
theorem actionHom_tensorObj_tmul_of_primitive (M N : TopologicallyFreeModule k A) {a : A}
    (h : Δ a = tmul k a 1 + tmul k 1 a) (v : FormalHom.Series M.V) (w : FormalHom.Series N.V) :
    actionHom (TopologicallyFreeModule.tensorObj Δ M N) a (FormalHom.Series.tmul k v w) =
      FormalHom.Series.tmul k (actionHom M a v) w +
        FormalHom.Series.tmul k v (actionHom N a w) := by
  refine (actionHom_tensorObj_apply Δ M N a _).trans ?_
  rw [h, map_add, map_add, LinearMap.add_apply, endAlgEquiv_tensorAction_tmul,
    endAlgEquiv_tensorAction_tmul, map_one, map_one, Module.End.one_apply, Module.End.one_apply]

end Tensor

/-! ### The unit module and the constraints of `k`-modules -/

section Monoidal

variable {k : Type u} [CommRing k]

/-- Over the algebra `k⟦X⟧` itself every module is acted on by scalar operators. -/
theorem ρ_self (M : TopologicallyFreeModule k k⟦X⟧) (a : k⟦X⟧) :
    M.ρ a = algebraMap k⟦X⟧ (FormalSeries (Module.End k M.V)) a := by
  simpa using M.ρ.commutes a

variable {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- For the map `a ↦ a ⊗̂ 1` in the place of a coproduct, the associativity constraint of
`k`-modules commutes with the actions. -/
theorem intertwines_assoc_inl (M N P : TopologicallyFreeModule k A) (a : A) :
    Intertwines (FormalHom.const (TensorProduct.assoc k M.V N.V P.V).toLinearMap)
      ((TopologicallyFreeModule.tensorObj (inl k A A)
        (TopologicallyFreeModule.tensorObj (inl k A A) M N) P).ρ a)
      ((TopologicallyFreeModule.tensorObj (inl k A A) M
        (TopologicallyFreeModule.tensorObj (inl k A A) N P)).ρ a) := by
  rw [tensorObj_inl_ρ, tensorObj_inl_ρ, tensorObj_inl_ρ]
  have h := FormalHom.assoc_intertwines (FormalSeries.toPowerSeries (M.ρ a))
    (0 : PowerSeries (Module.End k N.V)) (0 : PowerSeries (Module.End k P.V))
  simp only [map_zero, add_zero] at h
  exact h

/-- For the map `a ↦ a ⊗̂ 1` in the place of a coproduct and any counit, the right unit
constraint of `k`-modules commutes with the actions. -/
theorem intertwines_rid_inl (ε : A →ₐ[k⟦X⟧] k⟦X⟧) (M : TopologicallyFreeModule k A) (a : A) :
    Intertwines (FormalHom.const (TensorProduct.rid k M.V).toLinearMap)
      ((TopologicallyFreeModule.tensorObj (inl k A A) M
        (TopologicallyFreeModule.unit ε)).ρ a) (M.ρ a) := by
  rw [tensorObj_inl_ρ]
  have h := FormalHom.rid_intertwines (FormalSeries.toPowerSeries (M.ρ a))
  simp only [map_zero, add_zero] at h
  exact h

/-- The module of rank one over the product `k⟦X⟧ × k⟦X⟧` on which a pair acts by its second
component. -/
noncomputable def sndModule : TopologicallyFreeModule k (k⟦X⟧ × k⟦X⟧) where
  V := k
  ρ := (Algebra.ofId k⟦X⟧ (FormalSeries (Module.End k k))).comp (AlgHom.snd k⟦X⟧ k⟦X⟧ k⟦X⟧)

/-- On the product `k⟦X⟧ × k⟦X⟧`, for the map `a ↦ a ⊗̂ 1` in the place of a coproduct and the
first projection in the place of a counit, the left unit constraint of `k`-modules does not
commute with the actions: it fails on the module on which a pair acts by its second
component. -/
theorem not_intertwines_lid_inl [Nontrivial k] :
    ¬ ∀ (M : TopologicallyFreeModule k (k⟦X⟧ × k⟦X⟧)) (a : k⟦X⟧ × k⟦X⟧),
      Intertwines (FormalHom.const (TensorProduct.lid k M.V).toLinearMap)
        ((TopologicallyFreeModule.tensorObj (inl k (k⟦X⟧ × k⟦X⟧) (k⟦X⟧ × k⟦X⟧))
          (TopologicallyFreeModule.unit (AlgHom.fst k⟦X⟧ k⟦X⟧ k⟦X⟧)) M).ρ a) (M.ρ a) := by
  intro h
  have h1 := h sndModule ((1, 0) : k⟦X⟧ × k⟦X⟧)
  rw [tensorObj_inl_ρ] at h1
  have hu : (TopologicallyFreeModule.unit (AlgHom.fst k⟦X⟧ k⟦X⟧ k⟦X⟧)).ρ
      ((1, 0) : k⟦X⟧ × k⟦X⟧) = 1 := by
    change algebraMap k⟦X⟧ (FormalSeries (Module.End k k)) (1 : k⟦X⟧) = 1
    exact map_one _
  have hs : (sndModule (k := k)).ρ ((1, 0) : k⟦X⟧ × k⟦X⟧) = 0 := by
    change algebraMap k⟦X⟧ (FormalSeries (Module.End k k)) (0 : k⟦X⟧) = 0
    exact map_zero _
  rw [hu, hs, map_one] at h1
  have h1' : FormalHom.comp (FormalHom.const (TensorProduct.lid k k).toLinearMap)
      (FormalHom.ofSeries (1 : PowerSeries (Module.End k (k ⊗[k] k)))) =
    FormalHom.comp (FormalHom.ofSeries (0 : PowerSeries (Module.End k k)))
      (FormalHom.const (TensorProduct.lid k k).toLinearMap) := h1
  rw [FormalHom.ofSeries_one, FormalHom.ofSeries_zero, FormalHom.comp_const_id,
    FormalHom.zero_comp] at h1'
  have h2 := LinearMap.congr_fun (congrFun h1' 0) ((1 : k) ⊗ₜ[k] (1 : k))
  simp at h2

/-- On the product `k⟦X⟧ × k⟦X⟧`, for the map `a ↦ 1 ⊗̂ a` in the place of a coproduct and the
first projection in the place of a counit, the right unit constraint of `k`-modules does not
commute with the actions: it fails on the module on which a pair acts by its second
component. -/
theorem not_intertwines_rid_inr [Nontrivial k] :
    ¬ ∀ (M : TopologicallyFreeModule k (k⟦X⟧ × k⟦X⟧)) (a : k⟦X⟧ × k⟦X⟧),
      Intertwines (FormalHom.const (TensorProduct.rid k M.V).toLinearMap)
        ((TopologicallyFreeModule.tensorObj (inr k (k⟦X⟧ × k⟦X⟧) (k⟦X⟧ × k⟦X⟧)) M
          (TopologicallyFreeModule.unit (AlgHom.fst k⟦X⟧ k⟦X⟧ k⟦X⟧))).ρ a) (M.ρ a) := by
  intro h
  have h1 := h sndModule ((1, 0) : k⟦X⟧ × k⟦X⟧)
  rw [tensorObj_inr_ρ] at h1
  have hu : (TopologicallyFreeModule.unit (AlgHom.fst k⟦X⟧ k⟦X⟧ k⟦X⟧)).ρ
      ((1, 0) : k⟦X⟧ × k⟦X⟧) = 1 := by
    change algebraMap k⟦X⟧ (FormalSeries (Module.End k k)) (1 : k⟦X⟧) = 1
    exact map_one _
  have hs : (sndModule (k := k)).ρ ((1, 0) : k⟦X⟧ × k⟦X⟧) = 0 := by
    change algebraMap k⟦X⟧ (FormalSeries (Module.End k k)) (0 : k⟦X⟧) = 0
    exact map_zero _
  rw [hu, hs, map_one] at h1
  have h1' : FormalHom.comp (FormalHom.const (TensorProduct.rid k k).toLinearMap)
      (FormalHom.ofSeries (1 : PowerSeries (Module.End k (k ⊗[k] k)))) =
    FormalHom.comp (FormalHom.ofSeries (0 : PowerSeries (Module.End k k)))
      (FormalHom.const (TensorProduct.rid k k).toLinearMap) := h1
  rw [FormalHom.ofSeries_one, FormalHom.ofSeries_zero, FormalHom.comp_const_id,
    FormalHom.zero_comp] at h1'
  have h2 := LinearMap.congr_fun (congrFun h1' 0) ((1 : k) ⊗ₜ[k] (1 : k))
  simp at h2

/-- For a bialgebra the associativity constraint of `k`-modules is a morphism between the two
iterated tensor products of three modules: it commutes with the actions. -/
theorem tensorObj_intertwines_assoc {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    {ε : A →ₐ[k⟦X⟧] k⟦X⟧} (h : IsBialgebra k Δ ε) (M N P : TopologicallyFreeModule k A)
    (a : A) :
    Intertwines (FormalHom.const (TensorProduct.assoc k M.V N.V P.V).toLinearMap)
      ((TopologicallyFreeModule.tensorObj Δ (TopologicallyFreeModule.tensorObj Δ M N) P).ρ a)
      ((TopologicallyFreeModule.tensorObj Δ M (TopologicallyFreeModule.tensorObj Δ N P)).ρ a) :=
  h.intertwines_assoc M N P a

/-- For a bialgebra the left unit constraint of `k`-modules is a morphism from the tensor
product of the unit module with a module to that module. -/
theorem tensorObj_unit_intertwines_lid {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    {ε : A →ₐ[k⟦X⟧] k⟦X⟧} (h : IsBialgebra k Δ ε) (M : TopologicallyFreeModule k A) (a : A) :
    Intertwines (FormalHom.const (TensorProduct.lid k M.V).toLinearMap)
      ((TopologicallyFreeModule.tensorObj Δ (TopologicallyFreeModule.unit ε) M).ρ a) (M.ρ a) :=
  h.intertwines_lid M a

/-- For a bialgebra the right unit constraint of `k`-modules is a morphism from the tensor
product of a module with the unit module to that module. -/
theorem tensorObj_unit_intertwines_rid {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    {ε : A →ₐ[k⟦X⟧] k⟦X⟧} (h : IsBialgebra k Δ ε) (M : TopologicallyFreeModule k A) (a : A) :
    Intertwines (FormalHom.const (TensorProduct.rid k M.V).toLinearMap)
      ((TopologicallyFreeModule.tensorObj Δ M (TopologicallyFreeModule.unit ε)).ρ a) (M.ρ a) :=
  h.intertwines_rid M a

end Monoidal

/-! ### Modules of the `h`-adic quantum group -/

section QuantumGroup

variable {k : Type u} [CommRing k] [Algebra ℚ k] {I : Type*} (C : QuantumGroup.CartanDatum I)
  (t : k⟦X⟧)

/-- In a tensor product of modules of `U_h(𝔤)` the Cartan generator `H_i` acts by the Leibniz
rule. -/
theorem tensorObj_comul_ρ_H (M N : TopologicallyFreeModule k (QuantumGroup.UhB k C t)) (i : I) :
    (TopologicallyFreeModule.tensorObj (QuantumGroup.UhB.comul k C t) M N).ρ
        (QuantumGroup.UhB.H k C t i) =
      FormalSeries.map (Module.End.rTensorAlgHom k M.V N.V) (M.ρ (QuantumGroup.UhB.H k C t i)) +
        FormalSeries.map (Module.End.lTensorAlgHom k N.V M.V)
          (N.ρ (QuantumGroup.UhB.H k C t i)) :=
  tensorObj_ρ_of_primitive _ M N (QuantumGroup.UhB.lift_H _ _ _ _ i)

/-- In a tensor product of modules of `U_h(𝔤)` the generator `E_i` acts by
`E_i ⊗ 1 + K_i ⊗ E_i`. -/
theorem tensorObj_comul_ρ_E (M N : TopologicallyFreeModule k (QuantumGroup.UhB k C t)) (i : I) :
    (TopologicallyFreeModule.tensorObj (QuantumGroup.UhB.comul k C t) M N).ρ
        (QuantumGroup.UhB.E k C t i) =
      FormalSeries.map (Module.End.rTensorAlgHom k M.V N.V) (M.ρ (QuantumGroup.UhB.E k C t i)) +
        FormalSeries.map (Module.End.rTensorAlgHom k M.V N.V)
            (M.ρ (QuantumGroup.UhB.K k C t i : QuantumGroup.UhB k C t)) *
          FormalSeries.map (Module.End.lTensorAlgHom k N.V M.V)
            (N.ρ (QuantumGroup.UhB.E k C t i)) := by
  change TopologicallyFreeModule.tensorAction M N
    (QuantumGroup.UhB.comul k C t (QuantumGroup.UhB.E k C t i)) = _
  rw [show QuantumGroup.UhB.comul k C t (QuantumGroup.UhB.E k C t i) =
      tmul k (QuantumGroup.UhB.E k C t i) 1 +
        tmul k (QuantumGroup.UhB.K k C t i : QuantumGroup.UhB k C t) (QuantumGroup.UhB.E k C t i)
      from QuantumGroup.UhB.lift_E _ _ _ _ i,
    map_add, TopologicallyFreeModule.tensorAction_tmul,
    TopologicallyFreeModule.tensorAction_tmul, map_one, map_one, mul_one]

/-- The generators `E_i` act by zero on the unit module of `U_h(𝔤)`, the module `k[[h]]` on
which an element acts by its counit. -/
theorem unit_counit_ρ_E (i : I) :
    (TopologicallyFreeModule.unit (QuantumGroup.UhB.counit k C t)).ρ
      (QuantumGroup.UhB.E k C t i) = 0 := by
  change algebraMap k⟦X⟧ (FormalSeries (Module.End k k))
    (QuantumGroup.UhB.counit k C t (QuantumGroup.UhB.E k C t i)) = 0
  rw [show QuantumGroup.UhB.counit k C t (QuantumGroup.UhB.E k C t i) = 0
    from QuantumGroup.UhB.lift_E _ _ _ _ i, map_zero]

/-- On the modules of `U_h(𝔤)`, with its coproduct, the associativity constraint of
`k`-modules commutes with the actions. -/
theorem tensorObj_comul_intertwines_assoc
    (M N P : TopologicallyFreeModule k (QuantumGroup.UhB k C t)) (a : QuantumGroup.UhB k C t) :
    Intertwines (FormalHom.const (TensorProduct.assoc k M.V N.V P.V).toLinearMap)
      ((TopologicallyFreeModule.tensorObj (QuantumGroup.UhB.comul k C t)
        (TopologicallyFreeModule.tensorObj (QuantumGroup.UhB.comul k C t) M N) P).ρ a)
      ((TopologicallyFreeModule.tensorObj (QuantumGroup.UhB.comul k C t) M
        (TopologicallyFreeModule.tensorObj (QuantumGroup.UhB.comul k C t) N P)).ρ a) :=
  tensorObj_intertwines_assoc (QuantumGroup.UhB.isBialgebra k C t) M N P a

/-- In a tensor product of modules of `U_h(𝔤)` the Cartan generator `H_i` acts on the tensor
product of two formal vectors by the Leibniz rule. -/
theorem actionHom_tensorObj_comul_H (M N : TopologicallyFreeModule k (QuantumGroup.UhB k C t))
    (i : I) (v : FormalHom.Series M.V) (w : FormalHom.Series N.V) :
    actionHom (TopologicallyFreeModule.tensorObj (QuantumGroup.UhB.comul k C t) M N)
        (QuantumGroup.UhB.H k C t i) (FormalHom.Series.tmul k v w) =
      FormalHom.Series.tmul k (actionHom M (QuantumGroup.UhB.H k C t i) v) w +
        FormalHom.Series.tmul k v (actionHom N (QuantumGroup.UhB.H k C t i) w) :=
  actionHom_tensorObj_tmul_of_primitive _ M N (QuantumGroup.UhB.lift_H _ _ _ _ i) v w

end QuantumGroup

end Hadic.ModuleSanity
