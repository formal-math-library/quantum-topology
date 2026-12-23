import Canon.Lemmas.DerivedGeometry.DGModule.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Logic.Function.Basic

/-!
# Semifree modules given by cells

The rank of a semifree module can be computed from its differential: it is enough that the
generators occurring in differentials form a well-founded relation, since only finitely many
occur in each.  A map of generators that respects degrees and differentials gives a map of
modules.  Coproducts of semifree modules are semifree.

## Main definitions

* `DerivedGeometry.SemifreeModule.ofWellFounded`;
* `DerivedGeometry.SemifreeModule.mapBasis`;
* `DerivedGeometry.SemifreeModule.sigma`: the coproduct, with `sigmaIncl`, `sigmaDesc`.
-/

universe u v

open CategoryTheory

namespace DerivedGeometry.SemifreeModule

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k}

/-- The semifree module on a well-founded differential: the rank of a generator is one more than
the ranks of the generators in its differential. -/
@[simps basis degree differential]
noncomputable def ofWellFounded (ι : Type u) (deg : ι → ℤ) (δ : ι → (ι →₀ A.carrier))
    (hmem : ∀ i j, δ i j ∈ A.deg (deg i - 1 - deg j))
    (wf : WellFounded fun j i => δ i j ≠ 0)
    (hsq : ∀ i, extendD A δ (δ i) = 0) : SemifreeModule A where
  basis := ι
  degree := deg
  rank := wf.fix fun i r => (δ i).support.attach.sup fun j =>
    r j.1 (Finsupp.mem_support_iff.1 j.2) + 1
  differential := δ
  differential_mem := hmem
  rank_lt i j h := by
    let F : ∀ i, (∀ j, δ i j ≠ 0 → ℕ) → ℕ := fun i r => (δ i).support.attach.sup fun j =>
      r j.1 (Finsupp.mem_support_iff.1 j.2) + 1
    show wf.fix F j < wf.fix F i
    rw [wf.fix_eq F i]
    exact Nat.lt_of_succ_le (Finset.le_sup
      (f := fun q : {x // x ∈ (δ i).support} => wf.fix F q.1 + 1)
      (Finset.mem_attach _ ⟨j, Finsupp.mem_support_iff.2 h⟩))
  differential_sq := hsq

variable {M M' M'' : SemifreeModule A}

section MapBasis

variable (h : M.basis → M'.basis) (hdeg : ∀ i, M'.degree (h i) = M.degree i)
  (hδ : ∀ i, M'.differential (h i) = Finsupp.mapDomain h (M.differential i))

theorem extend_gen_comp (x : M.basis →₀ A.carrier) :
    M.extend M'.toDGModule (fun i => (M'.gen (h i)).val) x = Finsupp.mapDomain h x := by
  induction x using Finsupp.induction_linear with
  | zero =>
    rw [map_zero]
    exact Finsupp.mapDomain_zero.symm
  | add x y hx hy =>
    rw [map_add, hx, hy]
    exact Finsupp.mapDomain_add.symm
  | single i a =>
    rw [Finsupp.linearCombination_single, Finsupp.mapDomain_single]
    show a • (Finsupp.single (h i) (1 : A.carrier)) = _
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The map of modules given by a map of generators that respects degrees and differentials. -/
noncomputable def mapBasis : M.toDGModule ⟶ M'.toDGModule :=
  M.lift (fun i => (M'.gen (h i)).val) (fun i => hdeg i ▸ M'.gen_mem (h i))
    (fun i => by rw [M'.d_gen, hδ, extend_gen_comp])

@[simp] theorem mapBasis_apply (x : M.basis →₀ A.carrier) :
    (mapBasis h hdeg hδ).toLinearMap x = Finsupp.mapDomain h x :=
  extend_gen_comp h x

theorem mapBasis_gen (i : M.basis) :
    (mapBasis h hdeg hδ).toLinearMap (M.gen i).val = (M'.gen (h i)).val :=
  M.lift_gen _ _ _ i

end MapBasis

section Sigma

variable {J : Type u} (X : J → SemifreeModule A)

theorem extendD_mapDomain {ι κ : Type u} (h : ι → κ) (δ : ι → (ι →₀ A.carrier))
    (δ' : κ → (κ →₀ A.carrier)) (hδ : ∀ i, δ' (h i) = Finsupp.mapDomain h (δ i))
    (x : ι →₀ A.carrier) :
    extendD A δ' (Finsupp.mapDomain h x) = Finsupp.mapDomain h (extendD A δ x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [Finsupp.mapDomain_add, map_add, hx, hy]
  | single i a =>
    rw [Finsupp.mapDomain_single, extendD_single, extendD_single, Finsupp.mapDomain_add,
      Finsupp.mapDomain_single, hδ, Finsupp.mapDomain_smul]

/-- The differential of a generator of a coproduct. -/
noncomputable abbrev sigmaDifferential (p : Σ j, (X j).basis) :
    (Σ j, (X j).basis) →₀ A.carrier :=
  Finsupp.mapDomain (Sigma.mk p.1) ((X p.1).differential p.2)

/-- The coproduct of a family of semifree modules. -/
noncomputable def sigma : SemifreeModule A where
  basis := Σ j, (X j).basis
  degree p := (X p.1).degree p.2
  rank p := (X p.1).rank p.2
  differential := sigmaDifferential X
  differential_mem := by
    rintro ⟨j, i⟩ ⟨j', i'⟩
    by_cases hj : j = j'
    · subst hj
      rw [sigmaDifferential, Finsupp.mapDomain_apply sigma_mk_injective]
      exact (X j).differential_mem i i'
    · rw [sigmaDifferential, Finsupp.mapDomain_of_notMem_range]
      · exact zero_mem _
      · rintro ⟨a, ha⟩
        exact hj (congrArg Sigma.fst ha)
  rank_lt := by
    rintro ⟨j, i⟩ ⟨j', i'⟩ h
    by_cases hj : j = j'
    · subst hj
      rw [sigmaDifferential, Finsupp.mapDomain_apply sigma_mk_injective] at h
      exact (X j).rank_lt i i' h
    · rw [sigmaDifferential, Finsupp.mapDomain_of_notMem_range] at h
      · exact absurd rfl h
      · rintro ⟨a, ha⟩
        exact hj (congrArg Sigma.fst ha)
  differential_sq := by
    rintro ⟨j, i⟩
    rw [sigmaDifferential, extendD_mapDomain (Sigma.mk j) (X j).differential _ fun i => rfl,
      (X j).differential_sq, Finsupp.mapDomain_zero]

/-- The inclusion of a summand. -/
noncomputable def sigmaIncl (j : J) : (X j).toDGModule ⟶ (sigma X).toDGModule :=
  mapBasis (M := X j) (M' := sigma X) (fun i => (⟨j, i⟩ : Σ j, (X j).basis)) (fun _ => rfl)
    (fun _ => rfl)

/-- The inclusion of a summand sends generators to generators. -/
theorem sigmaIncl_gen (j : J) (i : (X j).basis) :
    (sigmaIncl X j).toLinearMap ((X j).gen i).val =
      ((sigma X).gen (show (sigma X).basis from ⟨j, i⟩)).val :=
  mapBasis_gen (M := X j) (M' := sigma X) _ _ _ i

variable {N : DGModule A}

/-- The map out of a coproduct given on the summands. -/
noncomputable def sigmaDesc (f : ∀ j, (X j).toDGModule ⟶ N) : (sigma X).toDGModule ⟶ N :=
  (sigma X).lift (fun p => (f p.1).toLinearMap ((X p.1).gen p.2).val)
    (fun p => (f p.1).map_mem ((X p.1).gen_mem p.2))
    (fun p => by
      rw [d_apply_gen]
      exact (Finsupp.linearCombination_mapDomain A.carrier
        (v' := fun q : Σ j, (X j).basis => (f q.1).toLinearMap ((X q.1).gen q.2).val)
        (Sigma.mk p.1) _).symm)

theorem sigmaIncl_desc (f : ∀ j, (X j).toDGModule ⟶ N) (j : J) :
    sigmaIncl X j ≫ sigmaDesc X f = f j := by
  refine (X j).hom_ext fun i => ?_
  rw [DGModule.comp_apply, sigmaIncl_gen]
  exact (sigma X).lift_gen _ _ _ _

theorem sigma_hom_ext {f g : (sigma X).toDGModule ⟶ N}
    (h : ∀ j, sigmaIncl X j ≫ f = sigmaIncl X j ≫ g) : f = g := by
  refine (sigma X).hom_ext fun p => ?_
  have := congrArg (fun t => t.toLinearMap ((X p.1).gen p.2).val) (h p.1)
  simp only [DGModule.comp_apply, sigmaIncl_gen] at this
  exact this

end Sigma

end DerivedGeometry.SemifreeModule
