import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CapDualityIso
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CapPairing

/-!
# Duality by capping with a relative cycle

When capping with a chain `μ` whose boundary lies in `B` is acyclic on the whole space with a twist
`θ`, a cocycle of the inverse twist whose cap product with `μ` is null relative to `B` is a
coboundary, and every relative cycle is homologous relative to `B` to the cap product of a cocycle
with `μ`. This extends the duality for cycles to chains with boundary.

## Main results

* `Canon.EdgeTwist.exists_coboundary_eq_of_twistedCap`, `exists_twistedCap_sub_boundary_mem`
* `Canon.EdgeTwist.exists_coboundary_eq_of_relCap_eq_boundary`, `exists_relCap_sub_eq_boundary`:
  the case of the trivial twist
-/

noncomputable section

open Finsupp Set Filter

namespace Canon.EdgeTwist

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] {n k j : ℕ} {B : Set X}
  (θ : EdgeTwist X R)

/-- The points of a space as points of the whole subset. -/
private def intoUniv (X : Type) [TopologicalSpace X] : C(X, (univ : Set X)) :=
  ⟨fun x ↦ ⟨x, trivial⟩, by fun_prop⟩

/-- The points of the whole subset as points of the space. -/
private abbrev outOfUniv (X : Type) [TopologicalSpace X] : C((univ : Set X), X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- A chain sent to the whole subset and back is itself. -/
private lemma push_outOfUniv_intoUniv (c : TwistedChains X R n) :
    pushTwisted R (outOfUniv X) n (pushTwisted R (intoUniv X) n c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ a => simp only [pushTwisted_single]; rfl

/-- Capping on the whole subset is capping on the space. -/
private lemma cap_restrictChain_univ (h : k + j = n) (φ : SingularSimplex X k → R)
    (c : TwistedChains X R n) :
    (θ.comap (outOfUniv X)).cap h (fun σ ↦ φ ((outOfUniv X).comp σ)) (restrictChain R univ n c) =
      pushTwisted R (intoUniv X) j (θ.cap h φ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ a =>
    rw [show σ = inclSimplex univ ((intoUniv X).comp σ) from rfl, restrictChain_incl,
      ← smul_single_one _ a, ← smul_single_one (inclSimplex univ _) a]
    simp only [map_smul, cap_single, realize_single, one_zsmul, pushTwisted_single]
    rfl

/-- Capping with a cocycle carries a boundary and a chain in `B` to such a sum. -/
lemma exists_cap_boundary_add_sub_mem {N : ℕ} (h : k + j = N) {φ : SingularSimplex X k → R}
    (hφ : θ.inv.coboundary k φ = 0) {w : TwistedChains X R (N + 1)}
    {b : TwistedChains X R N} (hb : b ∈ twistedWithin R B N) :
    ∃ v, θ.cap h φ ((EdgeTwist.trivial X R).boundary N w + b) - θ.boundary j v ∈
      twistedWithin R B j := by
  subst h
  refine ⟨(-1 : R) ^ k • θ.cap (show k + (j + 1) = k + j + 1 by omega) φ w, ?_⟩
  rw [map_smul, boundary_cap, hφ, map_zero, LinearMap.zero_apply, sub_zero, smul_smul,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul, map_add, add_sub_cancel_left]
  exact cap_mem_within _ _ _ hb

/-- Capping a relative cycle and capping a subdivision of it differ by a relative boundary. -/
private lemma exists_cap_sub_subdivisions (h : k + j = n + 1) {φ : SingularSimplex X k → R}
    (hφ : θ.inv.coboundary k φ = 0) {μ : TwistedChains X R (n + 1)}
    (hμ : (EdgeTwist.trivial X R).boundary n μ ∈ twistedWithin R B n) (r : ℕ) :
    ∃ v, θ.cap h φ μ - θ.cap h φ (subdivisions μ r) - θ.boundary j v ∈ twistedWithin R B j := by
  have e := (EdgeTwist.trivial X R).boundary_iterateHomotopy r μ
  rw [← map_sub, subdivisions, ← e]
  refine θ.exists_cap_boundary_add_sub_mem h hφ ?_
  rw [← twistedSmall_const] at hμ ⊢
  exact (EdgeTwist.trivial X R).iterateHomotopy_mem_small r hμ

section Duality

variable [T2Space X] [CompactSpace X] {μ : TwistedChains X R (n + 1)}
  (hμ : (EdgeTwist.trivial X R).boundary n μ ∈ twistedWithin R B n)
  (hac : ((θ.comap (⟨Subtype.val, continuous_subtype_val⟩ : C((univ : Set X), X))).capTheory μ
    isOpen_univ hμ).IsAcyclicOn univ)

include hac in
/-- Injectivity: a cocycle of the inverse twist whose cap product with the relative cycle is null
relative to `B` is a coboundary. -/
theorem exists_coboundary_eq_of_twistedCap (h : k + 1 + j = n + 1)
    {φ : SingularSimplex X (k + 1) → R} (hφ : θ.inv.coboundary (k + 1) φ = 0)
    (hb : ∃ w, θ.cap h φ μ - θ.boundary j w ∈ twistedWithin R B j) :
    ∃ g, θ.inv.coboundary k g = φ := by
  set θ' := θ.comap (outOfUniv X)
  let φ' : SingularSimplex (univ : Set X) (k + 1) → R := fun σ ↦ φ ((outOfUniv X).comp σ)
  have hφ' : φ' ∈ θ'.supportedCocycles (k + 1) :=
    ⟨by rw [compl_univ, locallyZero_empty]; trivial, LinearMap.mem_ker.2
      ((θ.inv.coboundary_comap (outOfUniv X) φ).trans (by rw [hφ]; rfl))⟩
  have hzero : θ'.capCocycle isOpen_univ hμ h ⟨φ', hφ'⟩ = 0 := by
    refine (θ'.capCocycle_spec isOpen_univ hμ h _).unique θ' ?_
    filter_upwards [θ'.capCocycle_spec isOpen_univ hμ h ⟨φ', hφ'⟩] with r ⟨hr, _⟩
    refine ⟨hr, relClass_eq_zero.2 ?_⟩
    obtain ⟨w, hw⟩ := hb
    obtain ⟨v, hv⟩ := θ.exists_cap_sub_subdivisions h hφ hμ r
    refine ⟨pushTwisted R (intoUniv X) (j + 1) (w - v),
      twistedWithin_univ (R := R).ge trivial, ?_⟩
    show θ'.cap h φ' (restrictChain R univ (n + 1) (subdivisions μ r)) - θ'.boundary j _ ∈
      twistedWithin R (Subtype.val ⁻¹' B) j
    have hc : θ.cap h φ (subdivisions μ r) - θ.boundary j (w - v) ∈ twistedWithin R B j := by
      have := sub_mem hw hv
      rw [map_sub]
      convert this using 1
      abel
    have := pushTwisted_mem_within (intoUniv X) (B := Subtype.val ⁻¹' B) (fun _ hx ↦ hx) hc
    rw [map_sub, ← θ.cap_restrictChain_univ h φ] at this
    convert this using 2
    exact (θ'.boundary_pushTwisted (intoUniv X) _).symm
  have h0 : (Submodule.Quotient.mk (⟨φ', hφ'⟩ : θ'.supportedCocycles (k + 1)) :
      θ'.SupportedCohomology (k + 1)) = 0 :=
    (θ'.capHomology_bijective isOpen_univ hμ hac h).1 (hzero.trans (map_zero _).symm)
  obtain ⟨ψ, -, hψ⟩ := (Submodule.Quotient.mk_eq_zero _).1 h0
  exact ⟨fun σ ↦ ψ ((intoUniv X).comp σ),
    (θ'.inv.coboundary_comap (intoUniv X) ψ).trans (funext fun σ ↦ congrFun hψ _)⟩

include hac in
/-- Surjectivity: every relative cycle is homologous relative to `B` to a cap product of the
relative cycle. -/
theorem exists_twistedCap_sub_boundary_mem (h : k + (j + 1) = n + 1)
    {z : TwistedChains X R (j + 1)} (hz : θ.boundary j z ∈ twistedWithin R B j) :
    ∃ φ : SingularSimplex X k → R, θ.inv.coboundary k φ = 0 ∧
      ∃ w, θ.cap h φ μ - z - θ.boundary (j + 1) w ∈ twistedWithin R B (j + 1) := by
  set θ' := θ.comap (outOfUniv X)
  have hz' : θ'.boundary j (pushTwisted R (intoUniv X) (j + 1) z) ∈
      twistedWithin R (Subtype.val ⁻¹' B) j := by
    rw [← θ'.boundary_pushTwisted (intoUniv X) z]
    exact pushTwisted_mem_within (intoUniv X) (fun _ hx ↦ hx) hz
  obtain ⟨q, hq⟩ := (θ'.capHomology_bijective isOpen_univ hμ hac h).2
    (relClass _ _ _ (j + 1) ⟨pushTwisted R (intoUniv X) (j + 1) z,
      twistedWithin_univ (R := R).ge trivial, Submodule.mem_comap.2 hz'⟩)
  obtain ⟨⟨φ', hφ'⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  let φ : SingularSimplex X k → R := fun σ ↦ φ' ((intoUniv X).comp σ)
  have hφ : θ.inv.coboundary k φ = 0 :=
    (θ'.inv.coboundary_comap (intoUniv X) φ').trans
      (funext fun σ ↦ congrFun (LinearMap.mem_ker.1 hφ'.2) _)
  obtain ⟨r, hr, hcl⟩ := (θ'.capCocycle_spec isOpen_univ hμ h ⟨φ', hφ'⟩).exists
  have hq' := hcl.trans hq
  rw [← sub_eq_zero, ← map_sub, relClass_eq_zero] at hq'
  obtain ⟨w, -, hw⟩ := hq'
  replace hw : θ'.cap h φ' (restrictChain R univ (n + 1) (subdivisions μ r)) -
      pushTwisted R (intoUniv X) (j + 1) z - θ'.boundary (j + 1) w ∈
        twistedWithin R (Subtype.val ⁻¹' B) (j + 1) := hw
  have e := pushTwisted_mem_within (outOfUniv X) (B := B) (fun _ hx ↦ hx) hw
  rw [show φ' = fun σ ↦ φ ((outOfUniv X).comp σ) from rfl, θ.cap_restrictChain_univ h φ, map_sub,
    map_sub, push_outOfUniv_intoUniv, push_outOfUniv_intoUniv,
    θ.boundary_pushTwisted (outOfUniv X) w] at e
  obtain ⟨v, hv⟩ := θ.exists_cap_sub_subdivisions h hφ hμ r
  refine ⟨φ, hφ, pushTwisted R (outOfUniv X) (j + 1 + 1) w + v, ?_⟩
  convert add_mem e hv using 1
  rw [map_add]
  abel

end Duality

/-- Capping with an untwisted cocycle carries a boundary and a chain in `B` to such a sum. -/
lemma exists_cap_boundary_sub_mem_within {N : ℕ} (h : k + j = N) {φ : SingularSimplex X k → R}
    (hφ : (EdgeTwist.trivial X R).coboundary k φ = 0) {w : TwistedChains X R (N + 1)}
    {b : TwistedChains X R N} (hb : b ∈ twistedWithin R B N) :
    ∃ v, (EdgeTwist.trivial X R).cap h φ ((EdgeTwist.trivial X R).boundary N w + b) -
      (EdgeTwist.trivial X R).boundary j v ∈ twistedWithin R B j :=
  (EdgeTwist.trivial X R).exists_cap_boundary_add_sub_mem h (by rwa [trivial_inv]) hb

variable [T2Space X] [CompactSpace X] {μ : TwistedChains X R (n + 1)}
  (hμ : (EdgeTwist.trivial X R).boundary n μ ∈ twistedWithin R B n)
  (hac : ((EdgeTwist.trivial (univ : Set X) R).capTheory μ isOpen_univ hμ).IsAcyclicOn univ)
include hac

/-- Injectivity: a cocycle whose cap product with the relative cycle is null relative to `B` is a
coboundary. -/
theorem exists_coboundary_eq_of_relCap_eq_boundary (h : k + 1 + j = n + 1)
    {φ : SingularSimplex X (k + 1) → R} (hφ : (EdgeTwist.trivial X R).coboundary (k + 1) φ = 0)
    (hb : ∃ w, (EdgeTwist.trivial X R).cap h φ μ - (EdgeTwist.trivial X R).boundary j w ∈
      twistedWithin R B j) :
    ∃ g, (EdgeTwist.trivial X R).coboundary k g = φ := by
  rw [← trivial_inv] at hφ ⊢
  exact (EdgeTwist.trivial X R).exists_coboundary_eq_of_twistedCap hμ hac h hφ hb

/-- Surjectivity: every relative cycle is homologous relative to `B` to a cap product of the
relative cycle. -/
theorem exists_relCap_sub_eq_boundary (h : k + (j + 1) = n + 1) {z : TwistedChains X R (j + 1)}
    (hz : (EdgeTwist.trivial X R).boundary j z ∈ twistedWithin R B j) :
    ∃ φ : SingularSimplex X k → R, (EdgeTwist.trivial X R).coboundary k φ = 0 ∧
      ∃ w, (EdgeTwist.trivial X R).cap h φ μ - z - (EdgeTwist.trivial X R).boundary (j + 1) w ∈
        twistedWithin R B (j + 1) := by
  obtain ⟨φ, hφ, hw⟩ := (EdgeTwist.trivial X R).exists_twistedCap_sub_boundary_mem hμ hac h hz
  exact ⟨φ, by rwa [trivial_inv] at hφ, hw⟩

end Canon.EdgeTwist

end
