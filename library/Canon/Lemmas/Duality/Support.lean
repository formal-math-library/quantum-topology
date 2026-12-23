/-
Singular cochains that vanish on the simplices of a subset, and small simplices for cochains.
-/
import Canon.Lemmas.AlgebraicTopology.SmallSimplices
import Canon.Lemmas.AlgebraicTopology.CochainCup

/-!
# Cochains with supports

A singular cochain of a space `X` *vanishes on* a subset `S` when it takes the value zero on
every singular simplex whose image lies in `S`.  Relative cohomology, cohomology with compact
supports and the cohomology of an open subset are all described by such conditions on the
cochains of the one space `X`.

## Main definitions

* `AlgebraicTopology.IsVanishingOn φ S`: the cochain `φ` vanishes on the simplices in `S`.
* `AlgebraicTopology.HasCompactSupportIn φ W`: `φ` vanishes on the complement of a compact
  subset of `W`.

The closure properties under sums, multiples, coboundaries, pull-backs and cup products are
proved here; small simplices for such cochains are in `Canon.Lemmas.Duality.SmallCochains`.
-/

open CategoryTheory Simplicial Opposite

universe u v w

noncomputable section

namespace SingularSimplex

variable {X : Type u} [TopologicalSpace X]

/-- The map underlying the pull-back of a singular simplex along a morphism of the simplex
category is the composite with the affine map of standard simplices. -/
theorem toMap_map_op_apply {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (s : stdSimplex ℝ (Fin (m + 1))) :
    toMap ((TopCat.toSSet.obj (TopCat.of X)).map f.op σ) s =
      toMap σ (stdSimplex.map f.toOrderHom s) := by
  conv_lhs => rw [← ofMap_toMap σ]
  rfl

/-- The map underlying a face of a singular simplex. -/
theorem toMap_δ_apply {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌) (i : Fin (n + 2))
    (s : stdSimplex ℝ (Fin (n + 1))) :
    toMap ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) s = toMap σ (stdSimplex.map i.succAbove s) := by
  conv_lhs => rw [← ofMap_toMap σ, δ_ofMap, toMap_ofMap]
  rfl

end SingularSimplex

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

section Vanishing

variable {A : Type v} [AddCommGroup A]

/-- The singular cochain `φ` **vanishes on** the subset `S`: its value is zero on every singular
simplex whose image lies in `S`. -/
def IsVanishingOn {k : ℕ} (φ : singularCochain X A k) (S : Set X) : Prop :=
  ∀ σ, (∀ t, SingularSimplex.toMap σ t ∈ S) → φ σ = 0

variable {k : ℕ} {φ ψ : singularCochain X A k} {S T : Set X}

theorem IsVanishingOn.mono (h : IsVanishingOn φ S) (hTS : T ⊆ S) : IsVanishingOn φ T :=
  fun σ hσ => h σ fun t => hTS (hσ t)

theorem isVanishingOn_zero (k : ℕ) (S : Set X) :
    IsVanishingOn (0 : singularCochain X A k) S := fun _ _ => rfl

theorem IsVanishingOn.add (hφ : IsVanishingOn φ S) (hψ : IsVanishingOn ψ S) :
    IsVanishingOn (φ + ψ) S := fun σ hσ => by
  rw [Pi.add_apply, hφ σ hσ, hψ σ hσ, add_zero]

theorem IsVanishingOn.sub (hφ : IsVanishingOn φ S) (hψ : IsVanishingOn ψ S) :
    IsVanishingOn (φ - ψ) S := fun σ hσ => by
  rw [Pi.sub_apply, hφ σ hσ, hψ σ hσ, sub_zero]

theorem IsVanishingOn.smul {R : Type w} [Monoid R] [DistribMulAction R A] (r : R)
    (hφ : IsVanishingOn φ S) : IsVanishingOn (r • φ) S := fun σ hσ => by
  rw [Pi.smul_apply, hφ σ hσ, smul_zero]

/-- A cochain vanishes on the whole space exactly when it is zero. -/
theorem isVanishingOn_univ_iff : IsVanishingOn φ Set.univ ↔ φ = 0 :=
  ⟨fun h => funext fun σ => h σ fun _ => Set.mem_univ _, fun h => h ▸ isVanishingOn_zero k _⟩

/-- A cochain that vanishes on `S` takes the value zero on the chains carried by `S`. -/
theorem IsVanishingOn.linearCombination_eq_zero (hφ : IsVanishingOn φ S) {c : singularChain X k}
    (hc : c ∈ singularChainsIn X S k) : Finsupp.linearCombination ℤ φ c = 0 := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun σ hσ => by
    rw [hφ σ ((mem_singularChainsIn_iff c).1 hc σ hσ), smul_zero]

/-- The faces of a singular simplex lying in `S` lie in `S`. -/
theorem forall_toMap_δ_mem {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌)
    (i : Fin (n + 2)) (h : ∀ t, SingularSimplex.toMap σ t ∈ S) :
    ∀ t, SingularSimplex.toMap ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) t ∈ S := fun t => by
  rw [SingularSimplex.toMap_δ_apply]
  exact h _

/-- The coboundary of a cochain vanishing on `S` vanishes on `S`. -/
theorem IsVanishingOn.singularCoboundary (R : Type w) [CommRing R] [Module R A]
    (hφ : IsVanishingOn φ S) : IsVanishingOn (singularCoboundary R X A k φ) S := fun σ hσ => by
  rw [singularCoboundary_apply]
  exact Finset.sum_eq_zero fun i _ => by rw [hφ _ (forall_toMap_δ_mem σ i hσ), smul_zero]

/-- The pull-back along a continuous map `f` of a cochain vanishing on `S` vanishes on the
preimage of `S`. -/
theorem IsVanishingOn.singularCochainMap (R : Type w) [CommRing R] [Module R A] {Y : Type u}
    [TopologicalSpace Y] (f : C(Y, X)) (hφ : IsVanishingOn φ S) :
    IsVanishingOn (singularCochainMap R A k f φ) (f ⁻¹' S) := fun _ hσ =>
  hφ _ fun t => hσ t

/-- A cup product vanishes on `S` when its second factor does. -/
theorem IsVanishingOn.cochainCupAux_right {R : Type w} [CommRing R] {B C : Type v}
    [AddCommGroup B] [AddCommGroup C] [Module R A] [Module R B] [Module R C]
    (m : B →ₗ[R] A →ₗ[R] C) (p n : ℕ) (β : singularCochain X B p) (hφ : IsVanishingOn φ S) :
    IsVanishingOn (cochainCupAux m p k n β φ : singularCochain X C n) S := fun σ hσ => by
  rw [cochainCupAux_apply, hφ _ fun t => ?_, map_zero]
  rw [SingularSimplex.toMap_map_op_apply]
  exact hσ _

/-- A cup product vanishes on `S` when its first factor does. -/
theorem IsVanishingOn.cochainCupAux_left {R : Type w} [CommRing R] {B C : Type v}
    [AddCommGroup B] [AddCommGroup C] [Module R A] [Module R B] [Module R C]
    (m : A →ₗ[R] B →ₗ[R] C) (q n : ℕ) (β : singularCochain X B q) (hφ : IsVanishingOn φ S) :
    IsVanishingOn (cochainCupAux m k q n φ β : singularCochain X C n) S := fun σ hσ => by
  rw [cochainCupAux_apply, hφ _ fun t => ?_, map_zero, LinearMap.zero_apply]
  rw [SingularSimplex.toMap_map_op_apply]
  exact hσ _

/-- The singular cochain `φ` **has compact support in** the subset `W`: it vanishes on the
complement of a compact subset of `W`. -/
def HasCompactSupportIn {k : ℕ} (φ : singularCochain X A k) (W : Set X) : Prop :=
  ∃ K : Set X, IsCompact K ∧ K ⊆ W ∧ IsVanishingOn φ Kᶜ

variable {W W' : Set X}

theorem HasCompactSupportIn.mono (h : HasCompactSupportIn φ W) (hW : W ⊆ W') :
    HasCompactSupportIn φ W' := by
  obtain ⟨K, hK, hKW, hφ⟩ := h
  exact ⟨K, hK, hKW.trans hW, hφ⟩

theorem hasCompactSupportIn_zero (k : ℕ) (W : Set X) :
    HasCompactSupportIn (0 : singularCochain X A k) W :=
  ⟨∅, isCompact_empty, Set.empty_subset _, isVanishingOn_zero k _⟩

theorem HasCompactSupportIn.add (hφ : HasCompactSupportIn φ W) (hψ : HasCompactSupportIn ψ W) :
    HasCompactSupportIn (φ + ψ) W := by
  obtain ⟨K, hK, hKW, hφ⟩ := hφ
  obtain ⟨L, hL, hLW, hψ⟩ := hψ
  exact ⟨K ∪ L, hK.union hL, Set.union_subset hKW hLW,
    (hφ.mono (Set.compl_subset_compl.2 Set.subset_union_left)).add
      (hψ.mono (Set.compl_subset_compl.2 Set.subset_union_right))⟩

theorem HasCompactSupportIn.smul {R : Type w} [Monoid R] [DistribMulAction R A] (r : R)
    (hφ : HasCompactSupportIn φ W) : HasCompactSupportIn (r • φ) W := by
  obtain ⟨K, hK, hKW, hφ⟩ := hφ
  exact ⟨K, hK, hKW, hφ.smul r⟩

theorem HasCompactSupportIn.singularCoboundary (R : Type w) [CommRing R] [Module R A]
    (hφ : HasCompactSupportIn φ W) :
    HasCompactSupportIn (singularCoboundary R X A k φ) W := by
  obtain ⟨K, hK, hKW, hφ⟩ := hφ
  exact ⟨K, hK, hKW, hφ.singularCoboundary R⟩

end Vanishing

end AlgebraicTopology
