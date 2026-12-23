/-
The Euler structure of a fundamental family of cells, and the existence of values of the torsion.
-/
import Canon.EulerStructure.Torsion
import Canon.Lemmas.CWComplex.CellularComparison
import Canon.Lemmas.Covering.MaximalAbelianBasic
import Canon.Lemmas.EulerStructure.CircleValue
import Canon.Lemmas.EulerStructure.FundamentalFamilyLift
import Canon.Lemmas.EulerStructure.SubdivisionImage
import Canon.Lemmas.HomologyOrientation.Positive

/-!
# The Euler structure of a fundamental family of cells

* In a path-connected total space over a finite CW complex whose alternating number of cells
  vanishes, every fundamental family of cells gives rise to an Euler structure.
* In a contractible total space, and in a maximal abelian covering, the Euler structure of a
  fundamental family is unique.
* A space carrying a value of the torsion is path connected.
* In every covering of a finite CW complex by an action of `H₁(X)`, the torsion of an Euler
  structure of a fundamental family of cells and of a homology orientation determined by a
  graded basis has a value: the cells give bases of the chain complexes, and the basis of the
  singular homology corresponds to a basis of the cellular homology.

## Main results

* `Topology.CWComplex.IsEulerTorsion.exists_isFamilyOf`: the Euler structure of a family.
* `Topology.CWComplex.IsEulerTorsion.IsFamilyOf.unique_of_isMaximalAbelianCovering`: it is
  unique in a maximal abelian covering.
* `Topology.CWComplex.IsEulerTorsion.exists_ofCovering`: the torsion has a value.
-/

namespace Topology.CWComplex.FundamentalFamily

universe u v w

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [CWComplex (Set.univ : Set X)] {p : E → X} {G : Type w} [Group G] [MulAction G E]
  {F : Type v} [Field F]

/-- For every fundamental family of cells, orientations and order of the cells there is a
torsion: the vectors `1 ⊗ (± ẽ)` of the cells of the family form a basis of `F ⊗_φ C_*(E)` in
every degree. -/
theorem exists_isTorsion (f : FundamentalFamily p) (hp : IsQuotientCoveringMap p G)
    (φ : MonoidAlgebra ℤ G →+* F) (o : ∀ n, cell (Set.univ : Set X) n → ℤˣ) {k : ℕ → ℕ}
    (ord : ∀ n, Fin (k n) ≃ cell (Set.univ : Set X) n) : ∃ t, f.IsTorsion hp φ o ord t := by
  have := hp.toContinuousConstSMul
  obtain ⟨c, hc⟩ := RelCWComplex.exists_basis_extendScalars hp φ f o ord
  exact ⟨_, c, hc, rfl⟩

end Topology.CWComplex.FundamentalFamily

namespace Topology.CWComplex.IsEulerTorsion

universe u v

open CategoryTheory AlgebraicTopology

section Family

variable {X : Type u} [TopologicalSpace X] [T2Space X] [cw : CWComplex (Set.univ : Set X)]
  [fin : Finite (Set.univ : Set X)] {E : Type u} [TopologicalSpace E] {p : C(E, X)}

omit [T2Space X] fin in
/-- The alternating sum of the indicator of one cell is its sign. -/
theorem signedCellSum_ite (c₀ : Σ n, cell (Set.univ : Set X) n)
    [DecidableEq (Σ n, cell (Set.univ : Set X) n)] :
    signedCellSum (fun c : Σ n, cell (Set.univ : Set X) n => if c = c₀ then (1 : ℤ) else 0) =
      (-1) ^ c₀.1 := by
  rw [signedCellSum_eq_finsum, finsum_eq_single _ c₀ (fun c hc => by simp [hc])]
  simp

omit [T2Space X] in
/-- The points of an Euler chain that is the signed sum of arcs from one point to points of the
open cells are the end points of the arcs. -/
theorem point_eq_of_chain_eq (ξ : EulerChain X) (y : X)
    (τ : (Σ n, cell (Set.univ : Set X) n) → C(stdSimplex ℝ (Fin 2), X))
    (h0 : ∀ c, τ c (stdSimplex.vertex 0) = y)
    (h1 : ∀ c, τ c (stdSimplex.vertex 1) ∈ openCell c.1 c.2)
    (hξ : ξ.chain = signedCellSum fun c => simplexChain (τ c))
    (c₀ : Σ n, cell (Set.univ : Set X) n) : ξ.point c₀ = τ c₀ (stdSimplex.vertex 1) := by
  classical
  by_contra hne
  obtain ⟨φ, hφ⟩ := exists_linearMap_simplexChain (X := X) (n := 0)
    (fun ρ => if ρ (stdSimplex.vertex 0) = τ c₀ (stdSimplex.vertex 1) then 1 else 0)
  have key : signedCellSum (fun c : Σ n, cell (Set.univ : Set X) n =>
      φ (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 1 0).hom (simplexChain (τ c)))) =
      signedCellSum (fun c : Σ n, cell (Set.univ : Set X) n =>
        φ (simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (ξ.point c)))) := by
    have hd := ξ.d_chain
    rw [hξ] at hd
    have e1 := map_signedCellSum (X := X) (φ.toAddMonoidHom.comp
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 1 0).hom.toAddMonoidHom)
      (fun c => simplexChain (τ c))
    have e2 := map_signedCellSum (X := X) φ.toAddMonoidHom
      (fun c => simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (ξ.point c)))
    exact e1.symm.trans ((congrArg φ hd).trans e2)
  have hL : (fun c : Σ n, cell (Set.univ : Set X) n =>
      φ (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 1 0).hom (simplexChain (τ c)))) =
      fun c => (if c = c₀ then (1 : ℤ) else 0) -
        (if y = τ c₀ (stdSimplex.vertex 1) then 1 else 0) := by
    funext c
    rw [d_simplexChain_one, map_sub, hφ, hφ]
    have e1 : (if (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (τ c (stdSimplex.vertex 1)))
        (stdSimplex.vertex 0) = τ c₀ (stdSimplex.vertex 1) then (1 : ℤ) else 0) =
        if c = c₀ then 1 else 0 := by
      by_cases hc : c = c₀
      · rw [if_pos hc, if_pos (by rw [hc]; rfl)]
      · rw [if_neg hc, if_neg]
        intro heq
        have hd := RelCWComplex.disjoint_openCell_of_ne (C := (Set.univ : Set X)) hc
        have heq' : τ c (stdSimplex.vertex 1) = τ c₀ (stdSimplex.vertex 1) := heq
        exact Set.disjoint_left.1 hd (h1 c) (heq' ▸ h1 c₀)
    have e2 : (if (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (τ c (stdSimplex.vertex 0)))
        (stdSimplex.vertex 0) = τ c₀ (stdSimplex.vertex 1) then (1 : ℤ) else 0) =
        if y = τ c₀ (stdSimplex.vertex 1) then 1 else 0 :=
      if_congr (by show τ c (stdSimplex.vertex 0) = _ ↔ _; rw [h0]) rfl rfl
    rw [e1, e2]
  have hR : (fun c : Σ n, cell (Set.univ : Set X) n =>
      φ (simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (ξ.point c)))) =
      fun _ => (0 : ℤ) := by
    funext c
    rw [hφ, if_neg]
    intro heq
    have heq' : ξ.point c = τ c₀ (stdSimplex.vertex 1) := heq
    by_cases hc : c = c₀
    · exact hne (hc ▸ heq')
    · have hd := RelCWComplex.disjoint_openCell_of_ne (C := (Set.univ : Set X)) hc
      exact Set.disjoint_left.1 hd (ξ.point_mem c) (heq' ▸ h1 c₀)
  rw [hL, hR, signedCellSum_zero, signedCellSum_sub, signedCellSum_ite, signedCellSum_const,
    ξ.signedCellSum_one, zero_smul, sub_zero] at key
  exact pow_ne_zero _ (by norm_num) key

omit [T2Space X] in
/-- In a path-connected total space over a finite CW complex whose alternating number of cells
vanishes, every fundamental family of cells gives rise to an Euler structure. -/
theorem exists_isFamilyOf [PathConnectedSpace E]
    (hχ : signedCellSum (fun _ : Σ n, cell (Set.univ : Set X) n => (1 : ℤ)) = 0)
    (f : FundamentalFamily p) : ∃ e, IsEulerTorsion.IsFamilyOf f e := by
  obtain ⟨x⟩ := (inferInstance : Nonempty E)
  have hU : PathConnectedSpace (Set.univ : Set E) :=
    isPathConnected_iff_pathConnectedSpace.1 (pathConnectedSpace_iff_univ.1 inferInstance)
  have hc : ∀ n : ℕ, (0 : Fin n → ℝ) ∈ Metric.closedBall (0 : Fin n → ℝ) 1 := fun n =>
    Metric.mem_closedBall_self zero_le_one
  choose σ _ hσ0 hσ1 using fun c : Σ n, cell (Set.univ : Set X) n =>
    exists_simplex_joining (Set.univ : Set E) (Set.mem_univ x)
      (Set.mem_univ (f.lift c.1 c.2 ⟨0, hc c.1⟩))
  let ξ : EulerChain X :=
    { chain := signedCellSum fun c => simplexChain (p.comp (σ c))
      point := fun c => p (f.lift c.1 c.2 ⟨0, hc c.1⟩)
      point_mem := fun c => by
        rw [f.apply_lift]
        exact ⟨0, Metric.mem_ball_self one_pos, rfl⟩
      d_chain := by
        rw [d_signedCellSum_simplexChain]
        have h0 : (fun c : Σ n, cell (Set.univ : Set X) n => simplexChain
            (ContinuousMap.const (stdSimplex ℝ (Fin 1))
              ((p.comp (σ c)) (stdSimplex.vertex 0)))) =
            fun _ => simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (p x)) := by
          funext c
          rw [ContinuousMap.comp_apply, hσ0]
        rw [h0, signedCellSum_const, hχ, zero_smul, sub_zero]
        congr 1
        funext c
        rw [ContinuousMap.comp_apply, hσ1] }
  exact ⟨EulerStructure.mk ξ, x, σ, ξ, hσ0,
    fun c => ⟨⟨0, hc c.1⟩, Metric.mem_ball_self one_pos, (hσ1 c).symm⟩, rfl, rfl⟩

omit [T2Space X] in
/-- If the projection sends every singular 1-chain of the total space with vanishing boundary to
a boundary of the base, then a fundamental family of cells gives rise to at most one Euler
structure: the Euler structure does not depend on the spider. -/
theorem IsFamilyOf.unique_of_forall_exists_d_eq {f : FundamentalFamily p}
    (hmap : ∀ c : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of E)).X 1,
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of E)).d 1 0).hom c = 0 →
      ∃ w, ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom w =
          ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom p)).f 1).hom c)
    {e e' : EulerStructure X} (h : IsEulerTorsion.IsFamilyOf f e)
    (h' : IsEulerTorsion.IsFamilyOf f e') : e = e' := by
  obtain ⟨x, σ, ξ, hx, hσ, hξ, rfl⟩ := h
  obtain ⟨x', σ', ξ', hx', hσ', hξ', rfl⟩ := h'
  rw [EulerStructure.mk_eq_mk_iff]
  have hξs : ξ.chain = signedCellSum fun c => simplexChain (p.comp (σ c)) := hξ
  have hξs' : ξ'.chain = signedCellSum fun c => simplexChain (p.comp (σ' c)) := hξ'
  have hmem : ∀ (c : Σ n, cell (Set.univ : Set X) n) (y : E),
      y ∈ f.lift c.1 c.2 '' {v | (v : Fin c.1 → ℝ) ∈ Metric.ball 0 1} →
      p y ∈ openCell c.1 c.2 := by
    rintro c _ ⟨v, hv, rfl⟩
    rw [f.apply_lift]
    exact ⟨v, hv, rfl⟩
  have hpt : ∀ c, ξ.point c = p (σ c (stdSimplex.vertex 1)) := fun c =>
    point_eq_of_chain_eq ξ (p x) (fun c => p.comp (σ c))
      (fun c => by rw [ContinuousMap.comp_apply, hx]) (fun c => hmem c _ (hσ c)) hξs c
  have hpt' : ∀ c, ξ'.point c = p (σ' c (stdSimplex.vertex 1)) := fun c =>
    point_eq_of_chain_eq ξ' (p x') (fun c => p.comp (σ' c))
      (fun c => by rw [ContinuousMap.comp_apply, hx']) (fun c => hmem c _ (hσ' c)) hξs' c
  -- arcs inside the cells of the family joining the end points of the two spiders
  have hU : ∀ c : Σ n, cell (Set.univ : Set X) n, PathConnectedSpace
      (f.lift c.1 c.2 '' {v | (v : Fin c.1 → ℝ) ∈ Metric.ball 0 1}) := by
    intro c
    refine isPathConnected_iff_pathConnectedSpace.1
      (IsPathConnected.image ?_ (f.lift c.1 c.2).continuous)
    exact ((convex_ball (0 : Fin c.1 → ℝ) 1).isPathConnected
      ⟨0, Metric.mem_ball_self one_pos⟩).preimage_coe Metric.ball_subset_closedBall
  choose δ hδr hδ0 hδ1 using fun c : Σ n, cell (Set.univ : Set X) n =>
    @exists_simplex_joining E _ _ (hU c) _ _ (hσ c) (hσ' c)
  have h0 : ∀ c, (p.comp (δ c)) (stdSimplex.vertex 0) = ξ.point c := fun c => by
    rw [ContinuousMap.comp_apply, hδ0, hpt]
  have h1 : ∀ c, (p.comp (δ c)) (stdSimplex.vertex 1) = ξ'.point c := fun c => by
    rw [ContinuousMap.comp_apply, hδ1, hpt']
  refine ⟨fun c => p.comp (δ c), ?_, h0, h1, ?_⟩
  · rintro c _ ⟨s, rfl⟩
    exact hmem c _ (hδr c ⟨s, rfl⟩)
  -- the chain upstairs is a cycle of a contractible space
  have hS : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of E)).d 1 0).hom
        ((signedCellSum fun c : Σ n, cell (Set.univ : Set X) n => simplexChain (σ c)) -
          (signedCellSum fun c : Σ n, cell (Set.univ : Set X) n => simplexChain (σ' c)) +
          signedCellSum fun c : Σ n, cell (Set.univ : Set X) n => simplexChain (δ c)) = 0 := by
    rw [map_add, map_sub, d_signedCellSum_simplexChain, d_signedCellSum_simplexChain,
      d_signedCellSum_simplexChain]
    simp only [hx, hx', hδ0, hδ1]
    have hc : ∀ m : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of E)).X 0,
        signedCellSum (fun _ : Σ n, cell (Set.univ : Set X) n => m) = 0 := fun m => by
      rw [signedCellSum_const m, ξ.signedCellSum_one, zero_smul]
    rw [hc, hc]
    abel
  obtain ⟨w, hw⟩ := hmap _ hS
  obtain ⟨z, hz⟩ := Torsion.exists_cycle_of_d_eq_zero _ 0 _
    (EulerChain.d_sub_add_signedCellSum ξ ξ' (fun c => p.comp (δ c)) h0 h1)
  refine ⟨z, hz, (Torsion.homologyπ_eq_zero_iff _ 1 z).2 ⟨w, ?_⟩⟩
  rw [hz, hw, map_add, map_sub, hξs, hξs']
  have e : ∀ τ : (Σ n, cell (Set.univ : Set X) n) → C(stdSimplex ℝ (Fin 2), E),
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom p)).f 1).hom
          (signedCellSum fun c => simplexChain (τ c)) =
        signedCellSum fun c => simplexChain (p.comp (τ c)) := by
    intro τ
    have e1 := map_signedCellSum (X := X)
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom p)).f 1).hom.toAddMonoidHom
      (fun c => simplexChain (τ c))
    refine e1.trans ?_
    congr 1
    funext c
    exact map_simplexChain p (τ c)
  rw [e, e, e]

omit [T2Space X] in
/-- In a contractible total space, a fundamental family of cells gives rise to at most one
Euler structure: the Euler structure does not depend on the spider. -/
theorem IsFamilyOf.unique [ContractibleSpace E] {f : FundamentalFamily p}
    {e e' : EulerStructure X} (h : IsEulerTorsion.IsFamilyOf f e)
    (h' : IsEulerTorsion.IsFamilyOf f e') : e = e' :=
  IsFamilyOf.unique_of_forall_exists_d_eq (exists_d_eq_map_of_contractibleSpace p) h h'

omit [T2Space X] in
/-- **A fundamental family of cells of a maximal abelian covering gives rise to exactly one
Euler structure**: the projection of a spider to `X` does not depend on the spider, since the
closed chains of the covering project to boundaries. -/
theorem IsFamilyOf.unique_of_isMaximalAbelianCovering
    [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E]
    (hp : IsMaximalAbelianCovering p) {f : FundamentalFamily p}
    {e e' : EulerStructure X} (h : IsEulerTorsion.IsFamilyOf f e)
    (h' : IsEulerTorsion.IsFamilyOf f e') : e = e' :=
  IsFamilyOf.unique_of_forall_exists_d_eq hp.exists_d_eq_map h h'

omit [T2Space X] in
/-- **Every fundamental family of cells of a maximal abelian covering gives rise to exactly one
Euler structure**, when the alternating number of cells of the finite CW complex vanishes. -/
theorem existsUnique_isFamilyOf_of_isMaximalAbelianCovering
    [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E]
    (hp : IsMaximalAbelianCovering p)
    (hχ : signedCellSum (fun _ : Σ n, cell (Set.univ : Set X) n => (1 : ℤ)) = 0)
    (f : FundamentalFamily p) : ∃! e, IsEulerTorsion.IsFamilyOf f e := by
  have := hp.2.1
  obtain ⟨e, he⟩ := exists_isFamilyOf hχ f
  exact ⟨e, he, fun e' he' => IsFamilyOf.unique_of_isMaximalAbelianCovering hp he' he⟩

omit [T2Space X] in
/-- Two Euler chains that represent Euler structures of one fundamental family of cells of a
contractible total space have trivial quotient. -/
theorem IsFamilyOf.isQuotient [ContractibleSpace E] {f : FundamentalFamily p}
    {ξ ξ' : EulerChain X} (h : IsEulerTorsion.IsFamilyOf f (EulerStructure.mk ξ))
    (h' : IsEulerTorsion.IsFamilyOf f (EulerStructure.mk ξ')) : ξ.IsQuotient ξ' 0 :=
  (EulerStructure.mk_eq_mk_iff ξ ξ').1 (h.unique h')

end Family

section Value

variable {X : Type u} [TopologicalSpace X] [T2Space X] [cw : CWComplex (Set.univ : Set X)]
  [fin : Finite (Set.univ : Set X)] {F : Type v} [Field F]

/-- A finite CW complex that carries a value of the torsion is path connected. -/
theorem pathConnectedSpace
    {φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) →+* F}
    {e : EulerStructure X} {ω : HomologyOrientation X} {t : F}
    (h : IsEulerTorsion φ e ω t) : PathConnectedSpace X := by
  obtain ⟨E, _, _, p, hp, -⟩ := h
  have := hp.2.1
  exact hp.1.surjective.pathConnectedSpace p.continuous

/-- For every quotient covering of a finite CW complex `X` by an action of `H₁(X)`, every
fundamental family of cells with an Euler structure `e`, and every homology orientation `ω`
determined by a graded basis, the torsion computed in the covering has a value: the oriented
and ordered cells give bases of both chain complexes, and the graded basis of the singular
homology corresponds to a basis of the cellular homology. -/
theorem exists_ofCovering {E : Type u} [TopologicalSpace E]
    [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E]
    (p : C(E, X))
    (hp : IsAddQuotientCoveringMap p (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))
    (φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) →+* F)
    {f : FundamentalFamily p} {e : EulerStructure X} (hf : IsEulerTorsion.IsFamilyOf f e)
    {ω : HomologyOrientation X} {k : ℕ → ℕ}
    {hS : ∀ n, Module.Basis (Fin (k n)) ℝ (((singularHomologyFunctor (ModuleCat.{u} ℝ) n).obj
      (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X))}
    (hω : ω.IsPositive hS) : ∃ t, IsEulerTorsion.OfCovering p hp φ e ω t := by
  have hcell : ∀ n, _root_.Finite (cell (Set.univ : Set X) n) := fun n =>
    RelCWComplex.FiniteType.finite_cell n
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1
    (RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := (Set.univ : Set X)) (D := ∅))
  obtain ⟨t₀, ht₀⟩ := f.exists_isTorsion hp.toMultiplicative φ
    (fun _ _ => 1) (fun n => (Finite.equivFin (cell (Set.univ : Set X) n)).symm)
  choose b hb using fun n =>
    RelCWComplex.exists_basis_cellularChainComplex_id ℝ (Set.univ : Set X) n
  choose hR hhR using fun n =>
    RelCWComplex.exists_basis_isCellularRepresentative_id ℝ n (hS n)
  refine ⟨_, f, _, fun n => (Finite.equivFin (cell (Set.univ : Set X) n)).symm, fun _ _ => 1,
    fun n => (b n).reindex (Finite.equivFin (cell (Set.univ : Set X) n)), k, hR, hS, m, t₀, hf,
    ht₀, ?_, hhR, hω, ?_, rfl⟩
  · intro n j
    rw [Module.Basis.reindex_apply, hb n _ (p.comp (f.lift n _)) (fun x => f.apply_lift n _ x)]
    simp
  · intro n hn
    rw [Finset.mem_Iic]
    by_contra hmn
    have h1 := hm n (not_le.1 hmn).le
    exact hn (Nat.card_eq_zero.2 (Or.inl h1))

end Value

end Topology.CWComplex.IsEulerTorsion
