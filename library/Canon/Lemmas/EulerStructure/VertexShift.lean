/-
Moving the lifted vertex of a fundamental family of cells.
-/
import Canon.AlgebraicTopology.ReidemeisterTorsion
import Canon.Lemmas.CWComplex.TorsionChoices
import Canon.Lemmas.EulerStructure.CellPath
import Canon.Lemmas.SingularHomology.PathChain

/-!
# Moving the lifted vertex of a fundamental family of cells

The torsion of an Euler structure is multiplied by `φ(h)` when the Euler structure is moved by a
class `h` of `H₁(X)`.  The proof translates the lift of one vertex of `X` in a fundamental family
of cells by `h`; this file collects its three ingredients, none of which mentions Euler
structures.

## Main results

* `AlgebraicTopology.exists_d_eq_simplexChain_trans`: a singular 1-simplex followed by a path is
  homologous to the sum of the two.
* `Topology.CWComplex.nonempty_cell_zero`: a non-empty CW complex has a vertex.
* `Topology.CWComplex.FundamentalFamily.IsTorsion.of_smul_cell`: translating the lifted cell of
  dimension `n` by `g` multiplies the torsion of `F ⊗_φ C_*(E)` by `φ(g) ^ ((-1) ^ n)`; for a
  vertex, by `φ(g)` (`of_smul_vertex`).
-/

universe u v w

open CategoryTheory Set Metric

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

/-- **Prolonging a path.** For a singular 1-simplex `σ` of `X` and a path `ρ` from its end point
to a point `c`, there are singular 1-simplices `β` from the end point of `σ` to `c` and `γ` from
the starting point of `σ` to `c` (the path `ρ`, and `σ` followed by `ρ`) such that the chain
`σ + β - γ` is a boundary. -/
theorem exists_d_eq_simplexChain_trans (σ : C(stdSimplex ℝ (Fin 2), X)) {c : X}
    (ρ : Path (σ (stdSimplex.vertex 1)) c) :
    ∃ (β γ : C(stdSimplex ℝ (Fin 2), X))
      (w : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X 2),
      β (stdSimplex.vertex 0) = σ (stdSimplex.vertex 1) ∧ β (stdSimplex.vertex 1) = c ∧
      γ (stdSimplex.vertex 0) = σ (stdSimplex.vertex 0) ∧ γ (stdSimplex.vertex 1) = c ∧
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom w =
          simplexChain σ + simplexChain β - simplexChain γ := by
  have e0 : stdSimplexHomeomorphUnitInterval (stdSimplex.vertex (S := ℝ) (0 : Fin 2)) = 0 := by
    rw [← Hurewicz.homeo_symm_zero, Homeomorph.apply_symm_apply]
  have e1 : stdSimplexHomeomorphUnitInterval (stdSimplex.vertex (S := ℝ) (1 : Fin 2)) = 1 := by
    rw [← Hurewicz.homeo_symm_one, Homeomorph.apply_symm_apply]
  -- the path of `σ`
  let α : Path (σ (stdSimplex.vertex 0)) (σ (stdSimplex.vertex 1)) :=
    { toFun := fun t => σ (stdSimplexHomeomorphUnitInterval.symm t)
      continuous_toFun := by fun_prop
      source' := by rw [Hurewicz.homeo_symm_zero]
      target' := by rw [Hurewicz.homeo_symm_one] }
  let h : C(stdSimplex ℝ (Fin 2), unitInterval) :=
    ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩
  have hα : α.toContinuousMap.comp h = σ := by
    ext s
    show σ (stdSimplexHomeomorphUnitInterval.symm (stdSimplexHomeomorphUnitInterval s)) = σ s
    rw [Homeomorph.symm_apply_apply]
  have hinj : ∀ f g : C(stdSimplex ℝ (Fin 2), X),
      Hurewicz.mapSimplex 1 f = Hurewicz.mapSimplex 1 g → f = g := fun f g hfg =>
    ((TopCat.of X).toSSetObjEquiv _).symm.injective hfg
  have h2 : (Hurewicz.transTriangle α ρ).comp (stdFace 2) = σ :=
    (hinj ((Hurewicz.transTriangle α ρ).comp (stdFace 2)) (α.toContinuousMap.comp h)
      (Hurewicz.δ_two_transTriangle α ρ)).trans hα
  have h0 : (Hurewicz.transTriangle α ρ).comp (stdFace 0) = ρ.toContinuousMap.comp h :=
    hinj ((Hurewicz.transTriangle α ρ).comp (stdFace 0)) (ρ.toContinuousMap.comp h)
      (Hurewicz.δ_zero_transTriangle α ρ)
  have h1 : (Hurewicz.transTriangle α ρ).comp (stdFace 1) =
      (α.trans ρ).toContinuousMap.comp h :=
    hinj ((Hurewicz.transTriangle α ρ).comp (stdFace 1)) ((α.trans ρ).toContinuousMap.comp h)
      (Hurewicz.δ_one_transTriangle α ρ)
  refine ⟨ρ.toContinuousMap.comp h, (α.trans ρ).toContinuousMap.comp h,
    simplexChain (Hurewicz.transTriangle α ρ), ?_, ?_, ?_, ?_, ?_⟩
  · show ρ (stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 0)) = _
    rw [e0, ρ.source]
  · show ρ (stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 1)) = _
    rw [e1, ρ.target]
  · show (α.trans ρ) (stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 0)) = _
    rw [e0, (α.trans ρ).source]
  · show (α.trans ρ) (stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 1)) = _
    rw [e1, (α.trans ρ).target]
  · rw [d_simplexChain, Fin.sum_univ_three, h0, h1, h2]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, Fin.val_two,
      even_two, Even.neg_pow, one_pow]
    abel

end AlgebraicTopology

namespace Topology.CWComplex

section Vertex

variable {X : Type*} [TopologicalSpace X] [CWComplex (Set.univ : Set X)]

/-- A non-empty CW complex has a vertex: a cell of the least dimension has empty boundary. -/
theorem nonempty_cell_zero [Nonempty X] : Nonempty (cell (Set.univ : Set X) 0) := by
  classical
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have hx : x ∈ ⋃ (n : ℕ) (j : cell (Set.univ : Set X) n), openCell n j := by
    rw [CWComplex.iUnion_openCell_eq_complex]
    exact mem_univ x
  obtain ⟨n₀, hn₀⟩ := mem_iUnion.1 hx
  obtain ⟨j₀, -⟩ := mem_iUnion.1 hn₀
  have hex : ∃ n, Nonempty (cell (Set.univ : Set X) n) := ⟨n₀, ⟨j₀⟩⟩
  have hmin : ∀ m, m < Nat.find hex → ¬ Nonempty (cell (Set.univ : Set X) m) :=
    fun m hm => Nat.find_min hex hm
  obtain ⟨j⟩ := Nat.find_spec hex
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · exact h0 ▸ ⟨j⟩
  · exfalso
    obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_closedCell (C := (Set.univ : Set X))
      (Nat.find hex) j
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hs : (sphere (0 : Fin (Nat.find hex) → ℝ) 1).Nonempty := by
      rw [hk]
      exact (NormedSpace.sphere_nonempty (E := Fin (k + 1) → ℝ)).2 zero_le_one
    obtain ⟨v, hv⟩ := hs
    have hmem := hI (mem_image_of_mem _ hv)
    obtain ⟨m, hm⟩ := mem_iUnion.1 hmem
    obtain ⟨hm', hm''⟩ := mem_iUnion.1 hm
    obtain ⟨i, -⟩ := mem_iUnion.1 hm''
    exact hmin m hm' ⟨i⟩

end Vertex

section Torsion

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [CWComplex (Set.univ : Set X)] {p : E → X} {G : Type w} [Group G] [MulAction G E]
  {F : Type v} [Field F]

open Classical in
/-- **Translating one lifted cell.** Let `f` be a fundamental family of cells of a covering
`p : E → X` with group `G` of deck transformations, and let `f'` be the family obtained from
`f` by translating the lift of one cell `i₀` of `X`, of dimension `n₀`, by an element `g` of
`G`. If `X` has no cells of dimension above `m` and `t` is the torsion of `F ⊗_φ C_*(E)` based
by `f`, then `φ(g) ^ ((-1) ^ n₀) t` is the torsion based by `f'`, with the same orientations and
order of the cells. -/
theorem FundamentalFamily.IsTorsion.of_smul_cell {hp : IsQuotientCoveringMap p G}
    {φ : MonoidAlgebra ℤ G →+* F} {f f' : FundamentalFamily p}
    {o : ∀ n, cell (Set.univ : Set X) n → ℤˣ} {k : ℕ → ℕ}
    {ord : ∀ n, Fin (k n) ≃ cell (Set.univ : Set X) n} {t : F}
    (h : f.IsTorsion hp φ o ord t) (m : ℕ) (hm : ∀ i, m < i → k i = 0)
    (n₀ : ℕ) (i₀ : cell (Set.univ : Set X) n₀) (g : G)
    (hf0 : haveI := hp.toContinuousConstSMul
      f'.lift n₀ i₀ = (RelCWComplex.smulMap G g).comp (f.lift n₀ i₀))
    (hf : ∀ n i, (⟨n, i⟩ : Σ n, cell (Set.univ : Set X) n) ≠ ⟨n₀, i₀⟩ →
      f'.lift n i = f.lift n i) :
    f'.IsTorsion hp φ o ord (φ (MonoidAlgebra.of ℤ G g) ^ ((-1 : ℤ) ^ n₀) * t) := by
  have := hp.toContinuousConstSMul
  obtain ⟨c, hc, rfl⟩ := h
  let u : Fˣ := MonoidHom.toHomUnits (φ.toMonoidHom.comp (MonoidAlgebra.of ℤ G)) g
  have hu : (u : F) = φ (MonoidAlgebra.of ℤ G g) := rfl
  let W : ∀ n, Fin (k n) → Fˣ := fun n j =>
    if (⟨n, ord n j⟩ : Σ n, cell (Set.univ : Set X) n) = ⟨n₀, i₀⟩ then u else 1
  have hc' : ∀ n j, (c n).unitsSMul (W n) j = f'.twistedCellClass hp φ o n (ord n j) := by
    intro n j
    rw [Module.Basis.unitsSMul_apply, Units.smul_def, hc]
    by_cases h : (⟨n, ord n j⟩ : Σ n, cell (Set.univ : Set X) n) = ⟨n₀, i₀⟩
    · have e2 : W n j = u := if_pos h
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h
      obtain rfl := eq_of_heq h2
      unfold FundamentalFamily.twistedCellClass
      rw [e2, hu, hf0, ← RelCWComplex.of_smul_equivariantCellClass]
      have e4 := ExtendScalars.mk_units_smul_smul φ (o n (ord n j)) (o n (ord n j))
        (MonoidAlgebra.of ℤ G g)
        (RelCWComplex.equivariantCellClass ℤ (univ : Set X) G (fun g _ => hp.map_smul g) n
          (f.lift n (ord n j)))
      rw [Int.units_mul_self, Units.val_one, Int.cast_one, one_mul] at e4
      exact e4.symm
    · have e2 : W n j = 1 := if_neg h
      rw [e2, Units.val_one, one_smul]
      unfold FundamentalFamily.twistedCellClass
      rw [hf n _ h]
  refine ⟨fun n => (c n).unitsSMul (W n), hc', ?_⟩
  have hdet : ∀ n, ((c n).unitsSMul (W n)).det (c n) = (((∏ j, W n j)⁻¹ : Fˣ) : F) := by
    intro n
    rw [Module.Basis.det_unitsSMul, AlternatingMap.smul_apply, Module.Basis.det_self,
      smul_eq_mul, mul_one]
  have hW0 : ∏ j, W n₀ j = u := by
    have h1 : ∀ j, W n₀ j = if j = (ord n₀).symm i₀ then u else 1 := by
      intro j
      have h2 : ((⟨n₀, ord n₀ j⟩ : Σ n, cell (univ : Set X) n) = ⟨n₀, i₀⟩) ↔
          j = (ord n₀).symm i₀ := by
        rw [Sigma.mk.inj_iff, heq_iff_eq, (ord n₀).eq_symm_apply]
        exact and_iff_right rfl
      exact if_congr h2 rfl rfl
    rw [Finset.prod_congr rfl fun j _ => h1 j, Finset.prod_ite_eq' Finset.univ]
    exact if_pos (Finset.mem_univ _)
  have hWn : ∀ n, n ≠ n₀ → ∏ j, W n j = 1 := by
    intro n hn
    refine Finset.prod_eq_one fun j _ => if_neg fun h => hn ?_
    exact congrArg Sigma.fst h
  rw [Torsion.acyclicTorsion_chain_basis_change c (fun n => (c n).unitsSMul (W n)) m hm,
    Finset.prod_eq_single n₀, hdet, hW0, ← hu]
  · rw [pow_succ, mul_neg_one, zpow_neg, Units.val_inv_eq_inv_val, inv_zpow, inv_inv]
  · intro i _ hi
    rw [hdet, hWn i hi, inv_one, Units.val_one, one_zpow]
  · intro h0
    exfalso
    have hk : k n₀ = 0 :=
      hm n₀ (not_le.1 fun hle => h0 (Finset.mem_range.2 (Nat.lt_succ_of_le hle)))
    exact (hk ▸ (ord n₀).symm i₀).elim0

/-- **Translating the lifted vertex.** Translating the lift of one vertex `i₀` of `X` in a
fundamental family of cells by an element `g` of the group multiplies the torsion of
`F ⊗_φ C_*(E)` by `φ(g)`. -/
theorem FundamentalFamily.IsTorsion.of_smul_vertex {hp : IsQuotientCoveringMap p G}
    {φ : MonoidAlgebra ℤ G →+* F} {f f' : FundamentalFamily p}
    {o : ∀ n, cell (Set.univ : Set X) n → ℤˣ} {k : ℕ → ℕ}
    {ord : ∀ n, Fin (k n) ≃ cell (Set.univ : Set X) n} {t : F}
    (h : f.IsTorsion hp φ o ord t) (m : ℕ) (hm : ∀ i, m < i → k i = 0)
    (i₀ : cell (Set.univ : Set X) 0) (g : G)
    (hf0 : haveI := hp.toContinuousConstSMul
      f'.lift 0 i₀ = (RelCWComplex.smulMap G g).comp (f.lift 0 i₀))
    (hf : ∀ n i, (⟨n, i⟩ : Σ n, cell (Set.univ : Set X) n) ≠ ⟨0, i₀⟩ →
      f'.lift n i = f.lift n i) :
    f'.IsTorsion hp φ o ord (φ (MonoidAlgebra.of ℤ G g) * t) := by
  have h1 := h.of_smul_cell m hm 0 i₀ g hf0 hf
  rwa [pow_zero, zpow_one] at h1

end Torsion

end Topology.CWComplex
