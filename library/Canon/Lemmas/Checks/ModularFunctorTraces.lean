/-
Traces of glued morphisms and the number of the integers in a modular functor.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.EmptyUnit
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.DirectSum.Finite

/-!
# Traces in a modular functor

A morphism of a glued surface to itself which is glued from morphisms of the surface with the
labels `(μ, μ̂, l)` acts with the sum of their traces.  An integer acts on the spaces of all
surfaces by the power of one number.

## Main results

* `BordismB.ModularFunctor.trace_map_of_isGluedMorphism`: the trace of a glued morphism.
* `BordismB.ModularFunctor.exists_map_weightHom_eq_zpow_smul`: the number of the integers.
-/

noncomputable section

open CategoryTheory BordismB.MarkedSurface FarTopology.ConformalBlocks
open FarTopology.ConformalBlocks.Comparison
open ModularFunctor (LabelSet)
open scoped DirectSum Manifold ContDiff

namespace BordismB.ModularFunctor

/-- The trace of a map of a direct sum which preserves the summands. -/
theorem trace_eq_finsum_trace {R ι : Type*} [CommRing R] [Finite ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, Module.Free R (M i)]
    [∀ i, Module.Finite R (M i)] (A : (⨁ i, M i) →ₗ[R] ⨁ i, M i) (f : ∀ i, M i →ₗ[R] M i)
    (h : ∀ x i, A x i = f i (x i)) :
    LinearMap.trace R _ A = ∑ᶠ i, LinearMap.trace R _ (f i) := by
  classical
  cases nonempty_fintype ι
  have hA : A = ∑ i, DirectSum.lof R ι M i ∘ₗ f i ∘ₗ DirectSum.component R ι M i := by
    refine LinearMap.ext fun x => DFinsupp.ext fun j => ?_
    rw [h, LinearMap.sum_apply, DFinsupp.finsetSum_apply, Finset.sum_eq_single j]
    · exact (DirectSum.lof_apply R j _).symm
    · exact fun i _ hij => DFinsupp.single_eq_of_ne hij.symm
    · exact fun hj => (hj (Finset.mem_univ j)).elim
  rw [hA, map_sum, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.trace_comp_comm']
  refine congrArg _ (LinearMap.ext fun x => ?_)
  exact congrArg (f i) (DirectSum.lof_apply R i x)

variable {Λ : Type} [LabelSet Λ] [Finite Λ] (V : ModularFunctor Λ)

/-- **The trace of a glued morphism** is the sum of the traces over the labels. -/
theorem trace_map_of_isGluedMorphism {S S' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q c S') (l : S'.points → Λ) (f' : Labeled.mk S' l ⟶ Labeled.mk S' l)
    (f : ∀ μ, Labeled.mk S (G.label l μ) ⟶ Labeled.mk S (G.label l μ))
    (hf : ∀ μ, G.IsGluedMorphism G (f μ).toMorphism f'.toMorphism) :
    LinearMap.trace ℂ _ (V.map f').hom.hom =
      ∑ᶠ μ, LinearMap.trace ℂ _ (V.map (f μ)).hom.hom := by
  rw [← LinearMap.trace_conj' (V.map f').hom.hom (V.glueIso G l)]
  refine trace_eq_finsum_trace _ _ fun x μ => ?_
  refine (V.glueIso_map G G l l f' f hf ((V.glueIso G l).symm x) μ).trans ?_
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- The integers of two identities add up. -/
theorem weightHom_comp_weightHom {Λ : Type} (X : Labeled Λ) (m n : ℤ) :
    weightHom X m ≫ weightHom X n = weightHom X (m + n) := by
  refine hom_ext ⟨_, (idDiffeo X.toMarkedSurface).2.trans (idDiffeo X.toMarkedSurface).2⟩
    (idDiffeo X.toMarkedSurface) rfl rfl (fun _ => rfl) ?_
  rw [weight_comp (weightHom X m) (weightHom X n) (Morphism.push_oneClass _)]
  exact add_comm n m

/-- **The integers** act by the powers of one number. -/
theorem exists_map_weightHom_eq_zpow_smul :
    ∃ a : ℂ, a ≠ 0 ∧
      ∀ (X : Labeled Λ) (n : ℤ) (x : V.obj X), V.map (weightHom X n) x = a ^ n • x := by
  let R : Labeled Λ := Labeled.mk MarkedSurface.empty fun p => (Finset.notMem_empty _ p.2).elim
  have : IsEmpty R.toMarkedSurface.surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  obtain ⟨u, hu, hunit⟩ := exists_unit V R
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' u hu).1 (V.finrank_empty R this)
    (V.map (weightHom R 1) u)
  have h1 : ∀ (X : Labeled Λ) (x : V.obj X), V.map (weightHom X 1) x = a • x :=
    map_weightHom_of_map_unit V hunit hunit (weightHom R 1) ha.symm
  have ha0 : a ≠ 0 := by
    rintro rfl
    refine hu ((bijective_map V (weightHom R 1)).injective ?_)
    exact (ha.symm.trans (zero_smul ℂ u)).trans (map_zero (V.map (weightHom R 1)).hom.hom).symm
  have h0 : ∀ (X : Labeled Λ) (m n : ℤ) (x : V.obj X), V.map (weightHom X (m + n)) x =
      V.map (weightHom X n) (V.map (weightHom X m) x) := fun X m n x => by
    rw [← weightHom_comp_weightHom, map_comp_apply]
  refine ⟨a, ha0, fun X n x => ?_⟩
  induction n using Int.induction_on with
  | zero =>
    rw [zpow_zero, one_smul]
    exact congrArg (fun f => f.hom.hom x) (V.map_id X)
  | succ n ih => rw [h0, ih, h1, smul_smul, zpow_add_one₀ ha0, mul_comm]
  | pred n ih =>
    have h := h0 X (-n - 1) 1 x
    rw [sub_add_cancel, ih, h1] at h
    rw [zpow_sub_one₀ ha0, mul_comm, ← smul_smul, h, smul_smul, inv_mul_cancel₀ ha0, one_smul]

end BordismB.ModularFunctor
