/-
Quotients of Euler chains and the action of the first homology group on Euler structures.
-/
import Canon.EulerStructure.Combinatorial
import Canon.Lemmas.EulerStructure.CellPath

/-!
# Quotients of Euler chains

For a finite CW complex `X` (a Mathlib CW structure on `Set.univ`):

* the alternating sum over the cells is additive, commutes with additive maps, and the boundary
  of a signed sum of arcs is the signed sum of their end points minus that of their starting
  points;
* an Euler chain exists only if the alternating number of cells vanishes, and on a
  path-connected `X` exactly then; its points are distinct and are determined by its singular
  chain;
* the quotient `ξ / η ∈ H₁(X)` of two Euler chains exists and is unique, it is trivial for
  `ξ = η`, and `η / ξ = (ξ / η)⁻¹`, `ξ / ζ = (ξ / η) (η / ζ)`, written additively;
* two Euler chains represent the same Euler structure exactly when their quotient is trivial;
* the class of a cycle `z` sends `[ξ]` to `[ξ + z]`, whatever cycle represents the class, this
  action of `H₁(X)` on the Euler structures is free and transitive, and `h +ᵥ [η] = [ξ]`
  exactly when `h = ξ / η`.

The proofs rest on the contractibility of the open cells: inside a cell, a closed chain of
paths is a boundary.

## Main results

* `Topology.CWComplex.EulerChain.existsUnique_isQuotient`: the quotient of two Euler chains.
* `Topology.CWComplex.EulerStructure.mk_eq_mk_iff`: when two Euler chains represent the same
  Euler structure.
* `Topology.CWComplex.EulerStructure.vadd_mk_eq_mk_iff`: the action in terms of quotients.
* `Topology.CWComplex.EulerStructure.existsUnique_vadd_eq`: the action is free and transitive.
-/

namespace Topology.CWComplex

universe u

open CategoryTheory AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] [cw : CWComplex (Set.univ : Set X)]
  [fin : Finite (Set.univ : Set X)]

section SignedSum

omit fin in
/-- The alternating sum over the cells, written out. -/
theorem signedCellSum_eq_finsum {M : Type*} [AddCommGroup M]
    (f : (Σ n, cell (Set.univ : Set X) n) → M) :
    signedCellSum f = ∑ᶠ c : Σ n, cell (Set.univ : Set X) n, (-1 : ℤ) ^ c.1 • f c :=
  rfl

omit fin in
/-- The alternating sum of zeros vanishes. -/
theorem signedCellSum_zero {M : Type*} [AddCommGroup M] :
    signedCellSum (fun _ : Σ n, cell (Set.univ : Set X) n => (0 : M)) = 0 := by
  rw [signedCellSum_eq_finsum]
  simp

/-- The alternating sum over the cells is additive. -/
theorem signedCellSum_add {M : Type*} [AddCommGroup M]
    (f g : (Σ n, cell (Set.univ : Set X) n) → M) :
    signedCellSum (fun c => f c + g c) = signedCellSum f + signedCellSum g := by
  have : _root_.Finite (Σ n, cell (Set.univ : Set X) n) := RelCWComplex.finite_cells_of_finite
  rw [signedCellSum_eq_finsum, signedCellSum_eq_finsum, signedCellSum_eq_finsum,
    ← finsum_add_distrib (Set.toFinite _) (Set.toFinite _)]
  simp_rw [zsmul_add]

/-- The alternating sum over the cells commutes with differences. -/
theorem signedCellSum_sub {M : Type*} [AddCommGroup M]
    (f g : (Σ n, cell (Set.univ : Set X) n) → M) :
    signedCellSum (fun c => f c - g c) = signedCellSum f - signedCellSum g := by
  have : _root_.Finite (Σ n, cell (Set.univ : Set X) n) := RelCWComplex.finite_cells_of_finite
  rw [signedCellSum_eq_finsum, signedCellSum_eq_finsum, signedCellSum_eq_finsum,
    ← finsum_sub_distrib (Set.toFinite _) (Set.toFinite _)]
  simp_rw [zsmul_sub]

/-- Additive maps commute with the alternating sum over the cells. -/
theorem map_signedCellSum {M N : Type*} [AddCommGroup M] [AddCommGroup N] (φ : M →+ N)
    (f : (Σ n, cell (Set.univ : Set X) n) → M) :
    φ (signedCellSum f) = signedCellSum fun c => φ (f c) := by
  have : _root_.Finite (Σ n, cell (Set.univ : Set X) n) := RelCWComplex.finite_cells_of_finite
  rw [signedCellSum_eq_finsum, signedCellSum_eq_finsum, φ.map_finsum (Set.toFinite _)]
  simp_rw [map_zsmul]

omit fin in
/-- A signed sum over the cells of boundaries is a boundary. -/
theorem signedCellSum_mem_range_d
    (f : (Σ n, cell (Set.univ : Set X) n) → (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X 1)
    (hf : ∀ c, f c ∈ LinearMap.range ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom) :
    signedCellSum f ∈
      LinearMap.range ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom :=
  finsum_induction _ (zero_mem _) (fun _ _ => add_mem) (fun c => zsmul_mem (hf c) _)

/-- The alternating sum of a constant family is the alternating number of cells times the
constant. -/
theorem signedCellSum_const {M : Type*} [AddCommGroup M] (m : M) :
    signedCellSum (fun _ : Σ n, cell (Set.univ : Set X) n => m) =
      signedCellSum (fun _ : Σ n, cell (Set.univ : Set X) n => (1 : ℤ)) • m := by
  have h := map_signedCellSum (X := X) ((smulAddHom ℤ M).flip m) (fun _ => (1 : ℤ))
  simp only [AddMonoidHom.flip_apply, smulAddHom_apply, one_smul] at h
  exact h.symm

/-- The boundary of a signed sum of arcs is the signed sum of their end points minus the signed
sum of their starting points. -/
theorem d_signedCellSum_simplexChain {Y : Type u} [TopologicalSpace Y]
    (τ : (Σ n, cell (Set.univ : Set X) n) → C(stdSimplex ℝ (Fin 2), Y)) :
    ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of Y)).d 1 0).hom
        (signedCellSum fun c => simplexChain (τ c)) =
      signedCellSum (fun c => simplexChain
        (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (τ c (stdSimplex.vertex 1)))) -
      signedCellSum (fun c => simplexChain
        (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (τ c (stdSimplex.vertex 0)))) := by
  have e1 := map_signedCellSum (X := X)
    ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of Y)).d 1 0).hom.toAddMonoidHom
    (fun c => simplexChain (τ c))
  refine e1.trans ?_
  rw [← signedCellSum_sub]
  congr 1
  funext c
  exact d_simplexChain_one (τ c)

end SignedSum

section Chains

/-- If a finite CW complex carries an Euler chain, then the alternating number of its cells,
its Euler characteristic, vanishes. -/
theorem EulerChain.signedCellSum_one (ξ : EulerChain X) :
    signedCellSum (fun _ : Σ n, cell (Set.univ : Set X) n => (1 : ℤ)) = 0 := by
  obtain ⟨φ, h1, h2⟩ := exists_augmentation (X := X)
  have h := h2 ξ.chain
  rw [ξ.d_chain, ← AddMonoidHom.coe_coe, map_signedCellSum] at h
  rw [← h]
  congr 1
  funext c
  exact (h1 _).symm

/-- The points of an Euler chain in distinct cells are distinct. -/
theorem EulerChain.point_injective (ξ : EulerChain X) : Function.Injective ξ.point := by
  intro c c' h
  by_contra hne
  have hd := RelCWComplex.disjoint_openCell_of_ne (C := (Set.univ : Set X)) hne
  exact Set.disjoint_left.1 hd (ξ.point_mem c) (h ▸ ξ.point_mem c')

/-- **An Euler chain is determined by its singular 1-chain**: the points are read off from the
boundary of the chain, each open cell containing exactly one of them. -/
theorem EulerChain.eq_of_chain_eq {ξ η : EulerChain X} (h : ξ.chain = η.chain) : ξ = η := by
  classical
  have hp : ξ.point = η.point := by
    funext c
    by_contra hne
    obtain ⟨Φ, hΦ⟩ := exists_linearMap_simplexChain (X := X) (n := 0)
      (fun ρ => if ρ (stdSimplex.vertex 0) = η.point c then 1 else 0)
    have hΦc : ∀ x : X, Φ (simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 1)) x)) =
        if x = η.point c then 1 else 0 := fun x => by
      rw [hΦ]
      rfl
    have hd : signedCellSum (fun c' => simplexChain
        (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (ξ.point c'))) =
        signedCellSum (fun c' => simplexChain
          (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (η.point c'))) := by
      rw [← ξ.d_chain, ← η.d_chain, h]
    have e := congrArg Φ hd
    rw [← AddMonoidHom.coe_coe, map_signedCellSum, map_signedCellSum] at e
    simp only [AddMonoidHom.coe_coe, hΦc] at e
    -- no point of `ξ` is the point of `η` in the cell `c`
    have h1 : ∀ c', ξ.point c' ≠ η.point c := by
      intro c' hc'
      by_cases hcc : c' = c
      · exact hne (hcc ▸ hc')
      · have hdj := RelCWComplex.disjoint_openCell_of_ne (C := (Set.univ : Set X)) hcc
        exact Set.disjoint_left.1 hdj (ξ.point_mem c') (hc' ▸ η.point_mem c)
    have e1 : signedCellSum (fun c' => if ξ.point c' = η.point c then (1 : ℤ) else 0) = 0 := by
      simp only [if_neg (h1 _)]
      exact signedCellSum_zero
    have e2 : signedCellSum (fun c' => if η.point c' = η.point c then (1 : ℤ) else 0) =
        (-1) ^ c.1 := by
      rw [signedCellSum_eq_finsum, finsum_eq_single _ c]
      · simp
      · intro c' hc'
        rw [if_neg fun hh => hc' (η.point_injective hh), smul_zero]
    rw [e1, e2] at e
    have := congrArg Int.natAbs e
    simp at this
  obtain ⟨a, p, hm, hd⟩ := ξ
  obtain ⟨a', p', hm', hd'⟩ := η
  obtain rfl : a = a' := h
  obtain rfl : p = p' := hp
  rfl

/-- A path-connected finite CW complex carries an Euler chain exactly when the alternating
number of its cells, its Euler characteristic, vanishes: the chain is a spider of arcs from one
point to the centres of the cells. -/
theorem nonempty_eulerChain_iff [PathConnectedSpace X] :
    Nonempty (EulerChain X) ↔
      signedCellSum (fun _ : Σ n, cell (Set.univ : Set X) n => (1 : ℤ)) = 0 := by
  refine ⟨fun ⟨ξ⟩ => ξ.signedCellSum_one, fun hχ => ?_⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have hU : PathConnectedSpace (Set.univ : Set X) :=
    isPathConnected_iff_pathConnectedSpace.1 (pathConnectedSpace_iff_univ.1 inferInstance)
  choose σ _ hσ0 hσ1 using fun c : Σ n, cell (Set.univ : Set X) n =>
    exists_simplex_joining (Set.univ : Set X) (Set.mem_univ x)
      (Set.mem_univ (map (C := (Set.univ : Set X)) c.1 c.2 0))
  refine ⟨{ chain := signedCellSum fun c => simplexChain (σ c)
            point := fun c => map (C := (Set.univ : Set X)) c.1 c.2 0
            point_mem := fun c => ⟨0, Metric.mem_ball_self one_pos, rfl⟩
            d_chain := ?_ }⟩
  rw [d_signedCellSum_simplexChain]
  have h0 : (fun c : Σ n, cell (Set.univ : Set X) n => simplexChain
      (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (σ c (stdSimplex.vertex 0)))) =
      fun _ => simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 1)) x) := by
    funext c
    rw [hσ0]
  rw [h0, signedCellSum_const, hχ, zero_smul, sub_zero]
  congr 1
  funext c
  rw [hσ1]

/-- The chain `ξ - η + ∑ c, (-1) ^ dim c • γ c` built from two Euler chains and paths joining
their points has vanishing boundary. -/
theorem EulerChain.d_sub_add_signedCellSum (ξ η : EulerChain X)
    (γ : (Σ n, cell (Set.univ : Set X) n) → C(stdSimplex ℝ (Fin 2), X))
    (h0 : ∀ c, γ c (stdSimplex.vertex 0) = ξ.point c)
    (h1 : ∀ c, γ c (stdSimplex.vertex 1) = η.point c) :
    ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 1 0).hom
        (ξ.chain - η.chain + signedCellSum fun c => simplexChain (γ c)) = 0 := by
  rw [map_add, map_sub, ξ.d_chain, η.d_chain, ← AddMonoidHom.coe_coe, map_signedCellSum,
    ← signedCellSum_sub, ← signedCellSum_add]
  have h : ∀ c : Σ n, cell (Set.univ : Set X) n,
      simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (ξ.point c)) -
        simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (η.point c)) +
        ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 1 0).hom
            (simplexChain (γ c)) = 0 := by
    intro c
    rw [d_simplexChain_one, h0, h1]
    abel
  exact (congrArg signedCellSum (funext h)).trans signedCellSum_zero

/-- Any two Euler chains have a quotient. -/
theorem EulerChain.exists_isQuotient (ξ η : EulerChain X) : ∃ h, ξ.IsQuotient η h := by
  have hex : ∀ c : Σ n, cell (Set.univ : Set X) n, ∃ γ : C(stdSimplex ℝ (Fin 2), X),
      Set.range γ ⊆ openCell c.1 c.2 ∧ γ (stdSimplex.vertex 0) = ξ.point c ∧
        γ (stdSimplex.vertex 1) = η.point c := by
    intro c
    have := RelCWComplex.contractibleSpace_openCell (C := (Set.univ : Set X)) c.1 c.2
    exact exists_simplex_joining _ (ξ.point_mem c) (η.point_mem c)
  choose γ hr h0 h1 using hex
  obtain ⟨z, hz⟩ := Torsion.exists_cycle_of_d_eq_zero _ 0 _
    (ξ.d_sub_add_signedCellSum η γ h0 h1)
  exact ⟨_, γ, hr, h0, h1, z, hz, rfl⟩

/-- The quotient of two Euler chains is unique: it does not depend on the paths chosen inside
the cells. -/
theorem EulerChain.IsQuotient.unique {ξ η : EulerChain X}
    {h h' : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)}
    (hq : ξ.IsQuotient η h) (hq' : ξ.IsQuotient η h') : h = h' := by
  obtain ⟨γ, r, s0, s1, z, hz, rfl⟩ := hq
  obtain ⟨γ', r', s0', s1', z', hz', rfl⟩ := hq'
  have key : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles 1).hom (z - z') ∈
      LinearMap.range ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom := by
    rw [map_sub, hz, hz', add_sub_add_left_eq_sub, ← signedCellSum_sub]
    apply signedCellSum_mem_range_d
    intro c
    have := RelCWComplex.contractibleSpace_openCell (C := (Set.univ : Set X)) c.1 c.2
    exact exists_d_eq_simplexChain_sub _ (γ c) (γ' c) (r c) (r' c) (by rw [s0, s0'])
      (by rw [s1, s1'])
  have h0 := (Torsion.homologyπ_eq_zero_iff _ 1 (z - z')).2 key
  rw [map_sub, sub_eq_zero] at h0
  exact h0

/-- The quotient of an Euler chain by itself is trivial. -/
theorem EulerChain.isQuotient_self (ξ : EulerChain X) : ξ.IsQuotient ξ 0 := by
  have h0 : ∀ c, (ContinuousMap.const (stdSimplex ℝ (Fin 2)) (ξ.point c))
      (stdSimplex.vertex 0) = ξ.point c := fun c => rfl
  have h1 : ∀ c, (ContinuousMap.const (stdSimplex ℝ (Fin 2)) (ξ.point c))
      (stdSimplex.vertex 1) = ξ.point c := fun c => rfl
  obtain ⟨z, hz⟩ := Torsion.exists_cycle_of_d_eq_zero _ 0 _
    (ξ.d_sub_add_signedCellSum ξ _ h0 h1)
  refine ⟨_, ?_, h0, h1, z, hz, ?_⟩
  · rintro c _ ⟨s, rfl⟩
    exact ξ.point_mem c
  · refine (Torsion.homologyπ_eq_zero_iff _ 1 z).2 ?_
    rw [hz, sub_self, zero_add]
    apply signedCellSum_mem_range_d
    intro c
    exact ⟨_, (simplexChain_const_one _).symm⟩

/-- Exchanging two Euler chains changes their quotient into its opposite. -/
theorem EulerChain.IsQuotient.symm {ξ η : EulerChain X}
    {h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)}
    (hq : ξ.IsQuotient η h) : η.IsQuotient ξ (-h) := by
  obtain ⟨h', hq'⟩ := η.exists_isQuotient ξ
  have hh : h' = -h := by
    obtain ⟨γ, r, s0, s1, z, hz, rfl⟩ := hq
    obtain ⟨γ', r', s0', s1', z', hz', rfl⟩ := hq'
    have key : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles 1).hom (z + z') ∈
        LinearMap.range ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom := by
      have e : ξ.chain - η.chain + (signedCellSum fun c => simplexChain (γ c)) +
          (η.chain - ξ.chain + signedCellSum fun c => simplexChain (γ' c)) =
          (signedCellSum fun c => simplexChain (γ c)) +
            signedCellSum fun c => simplexChain (γ' c) := by
        abel
      rw [map_add, hz, hz', e, ← signedCellSum_add]
      apply signedCellSum_mem_range_d
      intro c
      have := RelCWComplex.contractibleSpace_openCell (C := (Set.univ : Set X)) c.1 c.2
      exact exists_d_eq_simplexChain_add _ (γ c) (γ' c) (r c) (r' c) (by rw [s1, s0'])
        (by rw [s1', s0])
    have h0 := (Torsion.homologyπ_eq_zero_iff _ 1 (z + z')).2 key
    rw [map_add] at h0
    exact eq_neg_of_add_eq_zero_right h0
  rw [← hh]
  exact hq'

/-- The quotients of Euler chains compose: `ξ / ζ = (ξ / η) (η / ζ)`, written additively. -/
theorem EulerChain.IsQuotient.trans {ξ η ζ : EulerChain X}
    {h h' : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)}
    (hq : ξ.IsQuotient η h) (hq' : η.IsQuotient ζ h') : ξ.IsQuotient ζ (h + h') := by
  obtain ⟨h'', hq''⟩ := ξ.exists_isQuotient ζ
  have hh : h'' = h + h' := by
    obtain ⟨γ, r, s0, s1, z, hz, rfl⟩ := hq
    obtain ⟨γ', r', s0', s1', z', hz', rfl⟩ := hq'
    obtain ⟨γ'', r'', s0'', s1'', z'', hz'', rfl⟩ := hq''
    have key : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles 1).hom (z + z' - z'') ∈
        LinearMap.range ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom := by
      have e : ξ.chain - η.chain + (signedCellSum fun c => simplexChain (γ c)) +
          (η.chain - ζ.chain + signedCellSum fun c => simplexChain (γ' c)) -
          (ξ.chain - ζ.chain + signedCellSum fun c => simplexChain (γ'' c)) =
          (signedCellSum fun c => simplexChain (γ c)) +
            (signedCellSum fun c => simplexChain (γ' c)) -
            signedCellSum fun c => simplexChain (γ'' c) := by
        abel
      rw [map_sub, map_add, hz, hz', hz'', e, ← signedCellSum_add, ← signedCellSum_sub]
      apply signedCellSum_mem_range_d
      intro c
      have := RelCWComplex.contractibleSpace_openCell (C := (Set.univ : Set X)) c.1 c.2
      exact exists_d_eq_simplexChain_triangle _ (γ c) (γ' c) (γ'' c) (r c) (r' c) (r'' c)
        (by rw [s1, s0']) (by rw [s0, s0'']) (by rw [s1', s1''])
    have h0 := (Torsion.homologyπ_eq_zero_iff _ 1 (z + z' - z'')).2 key
    rw [map_sub, map_add, sub_eq_zero] at h0
    exact h0.symm
  rw [← hh]
  exact hq''

/-- Two Euler chains have exactly one quotient. -/
theorem EulerChain.existsUnique_isQuotient (ξ η : EulerChain X) : ∃! h, ξ.IsQuotient η h := by
  obtain ⟨h, hq⟩ := ξ.exists_isQuotient η
  exact ⟨h, hq, fun h' hq' => hq'.unique hq⟩

end Chains

section Structures

/-- Two Euler chains represent the same Euler structure exactly when their quotient is
trivial. -/
theorem EulerStructure.mk_eq_mk_iff (ξ η : EulerChain X) :
    EulerStructure.mk ξ = EulerStructure.mk η ↔ ξ.IsQuotient η 0 := by
  have heq : Equivalence (fun ξ η : EulerChain X => ξ.IsQuotient η 0) :=
    ⟨fun ξ => ξ.isQuotient_self, fun h => by simpa using h.symm,
      fun h h' => by simpa using h.trans h'⟩
  exact Quot.eq.trans heq.eqvGen_iff

/-- Every Euler structure is represented by an Euler chain. -/
theorem EulerStructure.exists_mk_eq (e : EulerStructure X) : ∃ ξ, EulerStructure.mk ξ = e :=
  Quot.exists_rep e

/-- The set of Euler structures of a path-connected finite CW complex is non-void exactly when
the alternating number of its cells, its Euler characteristic, vanishes. -/
theorem nonempty_eulerStructure_iff [PathConnectedSpace X] :
    Nonempty (EulerStructure X) ↔
      signedCellSum (fun _ : Σ n, cell (Set.univ : Set X) n => (1 : ℤ)) = 0 :=
  ⟨fun ⟨e⟩ => (nonempty_eulerChain_iff (X := X)).1 (let ⟨ξ, _⟩ := e.exists_mk_eq; ⟨ξ⟩),
    fun h => let ⟨ξ⟩ := (nonempty_eulerChain_iff (X := X)).2 h; ⟨EulerStructure.mk ξ⟩⟩

/-- Adding a cycle `z` of class `h'` to the first of two Euler chains adds `h'` to their
quotient. -/
theorem EulerChain.IsQuotient.addCycle_left {ξ η : EulerChain X}
    {h h' : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)}
    (hq : ξ.IsQuotient η h)
    (z : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles 1)
    (hz : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 1).hom z = h') :
    (ξ.addCycle z).IsQuotient η (h' + h) := by
  obtain ⟨γ, r, s0, s1, w, hw, rfl⟩ := hq
  subst hz
  refine ⟨γ, r, s0, s1, z + w, ?_, map_add _ _ _⟩
  rw [map_add, hw]
  show _ = ξ.chain + _ - η.chain + _
  abel

/-- The quotient of `ξ + z` by `ξ` is the class of the cycle `z`. -/
theorem EulerChain.isQuotient_addCycle (ξ : EulerChain X)
    {h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)}
    (z : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles 1)
    (hz : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 1).hom z = h) :
    (ξ.addCycle z).IsQuotient ξ h := by
  simpa using ξ.isQuotient_self.addCycle_left z hz

/-- The action of `H₁(X)` on Euler structures does not depend on the cycle chosen to represent
a homology class: the class `h` of a cycle `z` sends `[ξ]` to `[ξ + z]`. -/
theorem EulerStructure.vadd_mk (ξ : EulerChain X)
    {h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)}
    (z : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles 1)
    (hz : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 1).hom z = h) :
    h +ᵥ EulerStructure.mk ξ = EulerStructure.mk (ξ.addCycle z) := by
  have hs := EulerStructure.homologyπ_cycleOfClass h
  show EulerStructure.mk (ξ.addCycle (EulerStructure.cycleOfClass h)) = _
  rw [EulerStructure.mk_eq_mk_iff]
  simpa using (ξ.isQuotient_addCycle _ hs).trans (ξ.isQuotient_addCycle z hz).symm

/-- The class `h` sends `[η]` to `[ξ]` exactly when `h` is the quotient of `ξ` by `η`. -/
theorem EulerStructure.vadd_mk_eq_mk_iff (ξ η : EulerChain X)
    (h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) :
    h +ᵥ EulerStructure.mk η = EulerStructure.mk ξ ↔ ξ.IsQuotient η h := by
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective _).mp
    (inferInstance : Epi ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 1)) h
  rw [EulerStructure.vadd_mk η z hz, EulerStructure.mk_eq_mk_iff]
  constructor
  · intro hq
    simpa using hq.symm.trans (η.isQuotient_addCycle z hz)
  · intro hq
    simpa using (η.isQuotient_addCycle z hz).trans hq.symm

/-- The action of `H₁(X)` on Euler structures is free. -/
theorem EulerStructure.eq_zero_of_vadd_eq
    {h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)} {e : EulerStructure X}
    (he : h +ᵥ e = e) : h = 0 := by
  obtain ⟨ξ, rfl⟩ := e.exists_mk_eq
  rw [EulerStructure.vadd_mk_eq_mk_iff] at he
  exact he.unique ξ.isQuotient_self

/-- The action of `H₁(X)` on Euler structures is transitive. -/
theorem EulerStructure.exists_vadd_eq (e e' : EulerStructure X) :
    ∃ h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X), h +ᵥ e = e' := by
  obtain ⟨ξ, rfl⟩ := e.exists_mk_eq
  obtain ⟨η, rfl⟩ := e'.exists_mk_eq
  obtain ⟨h, hq⟩ := η.exists_isQuotient ξ
  exact ⟨h, (EulerStructure.vadd_mk_eq_mk_iff η ξ h).2 hq⟩


/-- The action of `H₁(X)` on the Euler structures of `X` is free and transitive: any Euler
structure is carried to any other by exactly one class. -/
theorem EulerStructure.existsUnique_vadd_eq (e e' : EulerStructure X) :
    ∃! h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X), h +ᵥ e = e' := by
  obtain ⟨h, rfl⟩ := EulerStructure.exists_vadd_eq e e'
  refine ⟨h, rfl, fun h' hh' => ?_⟩
  have h0 : (h' - h) +ᵥ (h +ᵥ e) = h +ᵥ e := by
    rw [← add_vadd, sub_add_cancel, hh']
  exact sub_eq_zero.mp (EulerStructure.eq_zero_of_vadd_eq h0)

end Structures

end Topology.CWComplex
