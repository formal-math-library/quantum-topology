/-
Lemmas only: torsions of coverings computed from based models of their singular chains.
-/
import Canon.Lemmas.CWComplex.PieceModels
import Canon.Lemmas.Covering.PreimageAction

/-!
# Torsions of coverings

Let a commutative group `G` act on a space `F` and let `φ` be a homomorphism from `ℤ[G]` to a
field.  A torsion of `F` along `φ` is, up to sign, the torsion after `φ` of a finite based free
complex over `ℤ[G]` mapped bijectively on homology to the singular chains of `F`.  No cell
structure on `F` or on its quotient is needed, so the notion applies to the open pieces of a
gluing; for a maximal abelian covering of a finite CW complex it gives the Milnor torsion.

## Main results

* `Topology.RelCWComplex.IsModelTorsion.gluePieces`: gluing finitely many disjoint pieces.
* `Topology.CWComplex.IsMilnorTorsion.exists_eq_mul_of_isModelTorsion`: the comparison with the
  Milnor torsion.
-/

open CategoryTheory Limits Set AlgebraicTopology Topology ChainComplex MulAction

universe u

/-- An invariant map restricted to a preimage is a quotient covering map. -/
theorem IsQuotientCoveringMap.preimageSubMulAction {G F X : Type*} [TopologicalSpace F]
    [TopologicalSpace X] [Group G] [MulAction G F] {q : F → X} (hq : IsQuotientCoveringMap q G)
    (hinv : ∀ (g : G) (e : F), q (g • e) = q e) (s : Set X) :
    IsQuotientCoveringMap
      (fun x : MulAction.preimageSubMulAction hinv s => (⟨q x.1, x.2⟩ : s)) G :=
  hq.restrictPreimage s

namespace Topology.RelCWComplex

variable {F G : Type u} [TopologicalSpace F] [CommGroup G] [MulAction G F]
  [ContinuousConstSMul G F] {K : Type u} [Field K] {φ : MonoidAlgebra ℤ G →+* K}

variable (F) (φ) in
/-- The element `τ` is, up to sign, the torsion after `φ` of a finite based free complex mapped
bijectively on homology to the equivariant singular chains of `F`. -/
def IsModelTorsion (τ : K) : Prop :=
  ∃ (P : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ) (N : ℕ → ℕ)
    (b : ∀ n, Module.Basis (Fin (N n)) (MonoidAlgebra ℤ G) (P.X n))
    (g : P ⟶ equivariantSingularComplex ℤ F G) (ε : ℤˣ),
    InjectiveOnHomology g ∧ SurjectiveOnHomology g ∧ (∃ m, ∀ i, m < i → N i = 0) ∧
      τ = ((ε : ℤ) : K) * Torsion.acyclicTorsion (ExtendScalars.complex φ P)
        fun n => ExtendScalars.basis φ (b n)

namespace IsModelTorsion

/-- Signs do not matter. -/
theorem sign_mul {τ : K} (h : IsModelTorsion F φ τ) (δ : ℤˣ) :
    IsModelTorsion F φ (((δ : ℤ) : K) * τ) := by
  obtain ⟨P, N, b, g, ε, hi, hs, hm, rfl⟩ := h
  exact ⟨P, N, b, g, δ * ε, hi, hs, hm, by push_cast [Units.val_mul]; ring⟩

variable {X : Type u} [TopologicalSpace X] {q : F → X}

/-- **Gluing finitely many disjoint pieces** to a set: the torsion of the whole is that of the
set times those of the pieces over those of the intersections. -/
theorem gluePieces (hq : IsQuotientCoveringMap q G) {ι : Type*} [Fintype ι] (A : Set X)
    (B : ι → Set X) (hdisj : Pairwise fun i j => Disjoint (B i) (B j))
    (hcov : ∀ x, x ∈ interior A ∨ ∃ i, x ∈ interior (B i)) {τA : K} {τ σ : ι → K}
    (hA : IsModelTorsion (preimageSubMulAction (fun g e => hq.map_smul g (e := e)) A) φ τA)
    (hB : ∀ i,
      IsModelTorsion (preimageSubMulAction (fun g e => hq.map_smul g (e := e)) (B i)) φ (τ i))
    (hW : ∀ i,
      IsModelTorsion (preimageSubMulAction (fun g e => hq.map_smul g (e := e)) (A ∩ B i)) φ (σ i))
    (hσ : ∀ i, σ i ≠ 0) : IsModelTorsion F φ (τA * (∏ i, τ i) * (∏ i, σ i)⁻¹) := by
  obtain ⟨Q, N₁, b, g₁, ε₁, hi₁, hs₁, ⟨m₁, hm₁⟩, rfl⟩ := hA
  choose R N₂ b' g₂ ε₂ hi₂ hs₂ hm₂' hτ using hB
  choose P N₀ c g₀ ε₀ hi₀ hs₀ hm₀' hσ' using hW
  choose m₂ hm₂ using hm₂'
  choose m₀ hm₀ using hm₀'
  let m := max m₁ (Finset.univ.sup m₂ ⊔ Finset.univ.sup m₀)
  obtain ⟨N, M, U, d, g, hi, hs, hM, hU⟩ := hq.exists_model_of_finset_union A B hdisj hcov
    hi₁ hs₁ hi₂ hs₂ hi₀ hs₀ b b' c m
    (fun j hj => hm₁ j ((le_max_left _ _).trans_lt hj))
    (fun i j hj => hm₂ i j <| ((Finset.le_sup (f := m₂) (Finset.mem_univ i)).trans
      (le_sup_left.trans (le_max_right _ _))).trans_lt hj)
    (fun i j hj => hm₀ i j <| ((Finset.le_sup (f := m₀) (Finset.mem_univ i)).trans
      (le_sup_right.trans (le_max_right _ _))).trans_lt hj)
  obtain ⟨ε, hε⟩ := hU φ fun i h0 => hσ i (by rw [hσ' i, h0, mul_zero])
  refine ⟨U, N, d, g, ε₁ * (∏ i, ε₂ i * ε₀ i) * ε, hi, hs, ⟨M, hM⟩, ?_⟩
  have hu : ∀ u : ℤˣ, ((u : ℤ) : K) * ((u : ℤ) : K) = 1 := fun u => by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hinv : ∀ u : ℤˣ, ((u : ℤ) : K)⁻¹ = ((u : ℤ) : K) :=
    fun u => inv_eq_of_mul_eq_one_right (hu u)
  rw [hε]
  simp only [hτ, hσ', Finset.prod_mul_distrib, mul_inv, ← Finset.prod_inv_distrib, hinv,
    Units.val_mul, Units.coe_prod, Int.cast_mul, Int.cast_prod]
  linear_combination
    (-((ε₁ : ℤ) : K) * Torsion.acyclicTorsion (ExtendScalars.complex φ Q)
        (fun n => ExtendScalars.basis φ (b n)) *
      (∏ i, ((ε₂ i : ℤ) : K)) * (∏ i, ((ε₀ i : ℤ) : K)) *
      (∏ i, Torsion.acyclicTorsion (ExtendScalars.complex φ (R i))
        (fun n => ExtendScalars.basis φ (b' i n))) *
      (∏ i, (Torsion.acyclicTorsion (ExtendScalars.complex φ (P i))
        (fun n => ExtendScalars.basis φ (c i n)))⁻¹)) * hu ε

end IsModelTorsion

end Topology.RelCWComplex

namespace Topology.CWComplex.IsMilnorTorsion

open Topology.RelCWComplex

variable {X : Type u} [TopologicalSpace X] [ConnectedSpace X] [T2Space X]
  [CWComplex (Set.univ : Set X)] [Finite (Set.univ : Set X)]

/-- **The Milnor torsion is the torsion of a maximal abelian covering**, up to a sign and an
element of `H`. -/
theorem exists_eq_mul_of_isModelTorsion
    {E : Type u} [TopologicalSpace E] [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E] [ContinuousConstSMul (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) E]
    {p : C(E, X)} (hp : IsMaximalAbelianCovering p) {τ} (h : IsMilnorTorsion (X := X) τ)
    {τ'} (h' : IsModelTorsion E (milnorHom X) τ') :
    ∃ (ε : ℤˣ) (x : Multiplicative
      ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))),
      τ = ((ε : ℤ) : FractionRing _) * algebraMap _ _ (MonoidAlgebra.of ℤ _ x) * τ' := by
  obtain ⟨P, N, b, g, δ, hi, hs, ⟨m, hm⟩, rfl⟩ := h'
  obtain ⟨ε, x, hx⟩ := exists_eq_mul_of_quasiIso hp h hi hs b m hm
  refine ⟨ε * δ, x, hx.trans ?_⟩
  rcases Int.units_eq_one_or δ with rfl | rfl <;> push_cast [Units.val_mul] <;> ring

end Topology.CWComplex.IsMilnorTorsion
