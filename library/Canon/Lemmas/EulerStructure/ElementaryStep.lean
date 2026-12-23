/-
The torsion of a fundamental family under an elementary subdivision of the cell structure.
-/
import Canon.Lemmas.EulerStructure.FamilyCoordinates
import Canon.Lemmas.Torsion.IntegralTransfer
import Canon.Lemmas.CWComplex.CellularCoefficientChange
import Canon.Lemmas.CWComplex.FilteredQuasiIso

/-!
# The torsion under an elementary subdivision

Let `E` be a regular covering, with group `G`, of two finite CW complexes `X` and `Y`, compatibly
with a map `q : X → Y` that carries skeleta into skeleta and is bijective on integral homology.
The case in view is `X = Y` with two cell structures, the second a subdivision of the first in
which only cells of one dimension `k` are subdivided, and `q` the identity.

Suppose that fundamental families `f` and `f'` of lifted cells are given such that, outside the
dimension `k`, every cell of `f` is a cell of `f'`, and every other cell of `f'` has dimension
at most `k` and lies in one cell of dimension `k` of `f`, its interior in the interior.  Then the
cells of `Y` can be oriented and numbered so that the product of the torsion of the twisted
complex with the sign of the sign-refined torsion of the real cellular complex is the same for
`Y` as for `X`, when the bases of the real homology correspond under `q`.

## Main result

* `Topology.CWComplex.FundamentalFamily.IsTorsion.exists_of_elementary`: the statement above.

The proof applies the algebraic comparison
`Torsion.coe_sign_signRefinedTorsion_mul_acyclicTorsion_eq_of_integral` to the three chain
maps induced by the identity of `E` and by `q`: of the twisted complexes, of the real cellular
complexes and of the integral cellular complexes.  The integral one is a quasi-isomorphism, so
the complex of `Y` is an expansion of the complex of `X`; the coefficients that enter the
comparison are integers because the cells in question are met by one translate only.
-/

open CategoryTheory AlgebraicTopology Set Metric

universe u v w

namespace Topology.CWComplex

variable {E X Y : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [TopologicalSpace Y] [T2Space Y] [cwX : CWComplex (univ : Set X)]
  [cwY : CWComplex (univ : Set Y)] [finX : Finite (univ : Set X)] [finY : Finite (univ : Set Y)]
  {G : Type w} [Group G] [MulAction G E] {p : C(E, X)} {p' : C(E, Y)} {F : Type v} [Field F]

/-- **The torsion of a fundamental family under an elementary subdivision.** Let `E` cover two
finite CW complexes `X` and `Y` regularly with the same group `G`, compatibly with a map
`q : X → Y` that carries skeleta into skeleta and is bijective on integral homology.  Let `f` and
`f'` be fundamental families of lifted cells of `X` and of `Y`, and `k` a dimension, such that

* outside the dimension `k`, the cells of `f` are cells of `f'`, under injections `u` of the sets
  of cells;
* every other cell of `f'` has dimension at most `k` and lies in a cell of dimension `k` of `f`,
  its interior in the interior of that cell.

Given orientations `ε` and numberings `ord` of the cells of `X`, with the based real cellular
complex `cR` they define, a basis `hR` of the real homology, and the torsion `t₀` of the twisted
complex based by the family, there are orientations and numberings of the cells of `Y`, with
based real cellular complex `cR'` and with the basis `hR'` of the real homology that is the
image of `hR`, such that the torsion `t₀'` of the twisted complex of `Y` satisfies
`sign τ(cR', hR') · t₀' = sign τ(cR, hR) · t₀`. -/
theorem FundamentalFamily.IsTorsion.exists_of_elementary
    (hp : IsQuotientCoveringMap p G) (hp' : IsQuotientCoveringMap p' G)
    (φ : MonoidAlgebra ℤ G →+* F) (q : C(X, Y)) (hq : ∀ e, p' e = q (p e))
    (hsk : ∀ n : ℕ, MapsTo q (RelCWComplex.skeletonLT (univ : Set X) n)
      (RelCWComplex.skeletonLT (univ : Set Y) n))
    (hqH : ∀ n, Function.Bijective
      (HomologicalComplex.homologyMap (singularChainMap ℤ q) n).hom)
    (f : FundamentalFamily p) (f' : FundamentalFamily p') (k : ℕ)
    (u : ∀ n, n ≠ k → cell (univ : Set X) n → cell (univ : Set Y) n)
    (hu : ∀ n hn, Function.Injective (u n hn))
    (hfu : ∀ n hn i, f'.lift n (u n hn i) = f.lift n i)
    (hnew : ∀ n (j : cell (univ : Set Y) n), (∃ (hn : n ≠ k) (i : cell (univ : Set X) n),
        j = u n hn i) ∨
      (n ≤ k ∧ ∃ i : cell (univ : Set X) k, range (f'.lift n j) ⊆ range (f.lift k i) ∧
        f'.lift n j '' {v | ‖(v : Fin n → ℝ)‖ < 1} ⊆ f.lift k i '' {v | ‖(v : Fin k → ℝ)‖ < 1}))
    {N : ℕ → ℕ} (ord : ∀ n, Fin (N n) ≃ cell (univ : Set X) n)
    (ε : ∀ n, cell (univ : Set X) n → ℤˣ)
    (cR : ∀ n, Module.Basis (Fin (N n)) ℝ
      ((RelCWComplex.cellularChainComplexB ℝ (id : X → X) (univ : Set X)).X n))
    (hcR : ∀ n j, cR n j = (((ε n (ord n j) : ℤˣ) : ℤ) : ℝ) •
      RelCWComplex.cellClass ℝ (id : X → X) (univ : Set X) n (p.comp (f.lift n (ord n j))))
    {K : ℕ → ℕ} (hR : ∀ n, Module.Basis (Fin (K n)) ℝ
      ((RelCWComplex.cellularChainComplexB ℝ (id : X → X) (univ : Set X)).homology n))
    (m : ℕ) (hm : ∀ n, N n ≠ 0 → n ∈ Finset.Iic m) (t₀ : F)
    (ht : f.IsTorsion hp φ ε ord t₀) :
    ∃ (N' : ℕ → ℕ) (ord' : ∀ n, Fin (N' n) ≃ cell (univ : Set Y) n)
      (ε' : ∀ n, cell (univ : Set Y) n → ℤˣ)
      (cR' : ∀ n, Module.Basis (Fin (N' n)) ℝ
        ((RelCWComplex.cellularChainComplexB ℝ (id : Y → Y) (univ : Set Y)).X n))
      (hR' : ∀ n, Module.Basis (Fin (K n)) ℝ
        ((RelCWComplex.cellularChainComplexB ℝ (id : Y → Y) (univ : Set Y)).homology n))
      (t₀' : F),
      f'.IsTorsion hp' φ ε' ord' t₀' ∧
      (∀ n j, cR' n j = (((ε' n (ord' n j) : ℤˣ) : ℤ) : ℝ) •
        RelCWComplex.cellClass ℝ (id : Y → Y) (univ : Set Y) n
          (p'.comp (f'.lift n (ord' n j)))) ∧
      (∀ n j, hR' n j = (HomologicalComplex.homologyMap
        (RelCWComplex.filteredChainComplexMap ℝ (id : X → X) (id : Y → Y) (univ : Set X)
          (univ : Set Y) q hsk) n).hom (hR n j)) ∧
      (∀ n, N' n ≠ 0 → n ∈ Finset.Iic m) ∧
      ((SignType.sign (Torsion.signRefinedTorsion m _ cR' hR') : SignType) : F) * t₀' =
        ((SignType.sign (Torsion.signRefinedTorsion m _ cR hR) : SignType) : F) * t₀ := by
  classical
  have := hp.toContinuousConstSMul
  obtain ⟨c, hc, rfl⟩ := ht
  have hθ : ∀ n, MapsTo (ContinuousMap.id E) (RelCWComplex.liftedSkeletonLT p (univ : Set X) n)
      (RelCWComplex.liftedSkeletonLT p' (univ : Set Y) n) := fun n e he => by
    change p' e ∈ (RelCWComplex.skeletonLT (univ : Set Y) (n : ℕ∞) : Set Y)
    rw [hq]
    exact hsk n he
  have hcellY : ∀ n, _root_.Finite (cell (univ : Set Y) n) := fun n =>
    RelCWComplex.FiniteType.finite_cell n
  -- the signs of the cells of `Y`
  let ε' : ∀ n, cell (univ : Set Y) n → ℤˣ := fun n j =>
    if h : ∃ (hn : n ≠ k) (i : cell (univ : Set X) n), j = u n hn i then
      ε n h.choose_spec.choose else 1
  have hε' : ∀ n (hn : n ≠ k) i, ε' n (u n hn i) = ε n i := by
    intro n hn i
    have h : ∃ (hn' : n ≠ k) (i' : cell (univ : Set X) n), u n hn i = u n hn' i' := ⟨hn, i, rfl⟩
    simp only [ε', dif_pos h]
    exact congrArg (ε n) (hu n hn h.choose_spec.choose_spec).symm
  -- the integral bases
  have hdXex : ∀ n, ∃ d : Module.Basis (Fin (N n)) ℤ
      ((RelCWComplex.cellularChainComplexB ℤ (id : X → X) (univ : Set X)).X n),
      ∀ l, d l = ε n (ord n l) • RelCWComplex.cellClass ℤ (id : X → X) (univ : Set X) n
        (p.comp (f.lift n (ord n l))) := fun n => by
    obtain ⟨d, hd⟩ := f.exists_basis_cellClass_comp ℤ ε n (ord n)
    exact ⟨d, fun l => by rw [hd l, Int.cast_smul_eq_zsmul, Units.smul_def]⟩
  choose dX hdX using hdXex
  have hd0ex : ∀ n, ∃ d : Module.Basis (cell (univ : Set Y) n) ℤ
      ((RelCWComplex.cellularChainComplexB ℤ (id : Y → Y) (univ : Set Y)).X n),
      ∀ j, d j = ε' n j • RelCWComplex.cellClass ℤ (id : Y → Y) (univ : Set Y) n
        (p'.comp (f'.lift n j)) := fun n => by
    obtain ⟨d, hd⟩ := f'.exists_basis_cellClass_comp ℤ ε' n (Equiv.refl _)
    exact ⟨d, fun l => by rw [hd l, Int.cast_smul_eq_zsmul, Units.smul_def]; rfl⟩
  choose d0 hd0 using hd0ex
  -- the chain map of the base and the images of the old cells
  have hκold : ∀ n (hn : n ≠ k) (i : cell (univ : Set X) n),
      ((RelCWComplex.filteredChainComplexMap ℤ (id : X → X) (id : Y → Y) (univ : Set X)
        (univ : Set Y) q hsk).f n).hom
          (ε n i • RelCWComplex.cellClass ℤ (id : X → X) (univ : Set X) n (p.comp (f.lift n i))) =
        ε' n (u n hn i) • RelCWComplex.cellClass ℤ (id : Y → Y) (univ : Set Y) n
          (p'.comp (f'.lift n (u n hn i))) := by
    intro n hn i
    rw [hε' n hn i, hfu n hn i, Units.smul_def, Units.smul_def, map_zsmul]
    exact congrArg (fun t => ((ε n i : ℤˣ) : ℤ) • t)
      (f.filteredChainMap_cellClass_comp ℤ q hq hsk n i)
  -- the integral splitting
  obtain ⟨σ, s, hσ0, hσk, hBex⟩ := Torsion.exists_integral_expansion
    (RelCWComplex.filteredChainComplexMap ℤ (id : X → X) (id : Y → Y) (univ : Set X)
      (univ : Set Y) q hsk) dX d0
    (RelCWComplex.bijective_homologyMap_filteredChainComplexMap_id_id ℤ q hsk hqH) k
    (fun i hi j => u i hi (ord i j)) (fun i hi => (hu i hi).comp (ord i).injective)
    (fun i hi j => by rw [hdX, hd0]; exact hκold i hi (ord i j))
    (fun i hi hki j => by
      rcases hnew i j with ⟨hn, c, rfl⟩ | ⟨hle, -⟩
      · exact ⟨(ord i).symm c, by simp⟩
      · omega)
  choose B hB using hBex
  -- the numbering of the cells of `Y`: the old cells first
  have hordex : ∀ i, ∃ e : Fin (N i + (σ (i + 1) + σ i)) ≃ cell (univ : Set Y) i,
      ∀ (hi : i ≠ k) (j : Fin (N i)), e (Fin.castAdd _ j) = u i hi (ord i j) := by
    intro i
    by_cases hi : i = k
    · exact ⟨(B i).indexEquiv (d0 i), fun h => absurd hi h⟩
    · obtain ⟨e, he⟩ := Torsion.exists_equiv_castAdd (fun j => u i hi (ord i j))
        ((hu i hi).comp (ord i).injective) ((B i).indexEquiv (d0 i))
      exact ⟨e, fun _ j => he j⟩
  choose ord' hord' using hordex
  -- the bases of the three complexes of `Y`
  obtain ⟨c', hc'⟩ := RelCWComplex.exists_basis_extendScalars hp' φ f' ε' ord'
  have hc'tw : ∀ n j, c' n j = f'.twistedCellClass hp' φ ε' n (ord' n j) := hc'
  have hdYex : ∀ n, ∃ d : Module.Basis (Fin (N n + (σ (n + 1) + σ n))) ℤ
      ((RelCWComplex.cellularChainComplexB ℤ (id : Y → Y) (univ : Set Y)).X n),
      ∀ l, d l = ε' n (ord' n l) • RelCWComplex.cellClass ℤ (id : Y → Y) (univ : Set Y) n
        (p'.comp (f'.lift n (ord' n l))) := fun n => by
    obtain ⟨d, hd⟩ := f'.exists_basis_cellClass_comp ℤ ε' n (ord' n)
    exact ⟨d, fun l => by rw [hd l, Int.cast_smul_eq_zsmul, Units.smul_def]⟩
  choose dY hdY using hdYex
  have hcRex : ∀ n, ∃ d : Module.Basis (Fin (N n + (σ (n + 1) + σ n))) ℝ
      ((RelCWComplex.cellularChainComplexB ℝ (id : Y → Y) (univ : Set Y)).X n),
      ∀ l, d l = (((ε' n (ord' n l) : ℤˣ) : ℤ) : ℝ) •
        RelCWComplex.cellClass ℝ (id : Y → Y) (univ : Set Y) n
          (p'.comp (f'.lift n (ord' n l))) := fun n =>
    f'.exists_basis_cellClass_comp ℝ ε' n (ord' n)
  choose cR' hcR' using hcRex
  have hBunit : ∀ i, IsUnit ((dY i).det (Fin.append
      (fun j => ((RelCWComplex.filteredChainComplexMap ℤ (id : X → X) (id : Y → Y) (univ : Set X)
        (univ : Set Y) q hsk).f i).hom (dX i j))
      (Fin.append (fun j => ((RelCWComplex.cellularChainComplexB ℤ (id : Y → Y)
        (univ : Set Y)).d (i + 1) i).hom (s (i + 1) j)) (s i)))) := fun i => by
    rw [← hB i]
    exact (dY i).isUnit_det (B i)
  -- the change of coefficients
  let ccX : ∀ i, (RelCWComplex.cellularChainComplexB ℤ (id : X → X) (univ : Set X)).X i →+
      (RelCWComplex.cellularChainComplexB ℝ (id : X → X) (univ : Set X)).X i := fun i =>
    relativeHomology.changeCoeff (Int.castRingHom ℝ)
      (RelCWComplex.liftedSkeletonLT (id : X → X) (univ : Set X) (i + 1))
      (RelCWComplex.liftedSkeletonLT (id : X → X) (univ : Set X) i)
      (RelCWComplex.liftedSkeletonLT_subset_succ (id : X → X) (univ : Set X) i) i
  let ccY : ∀ i, (RelCWComplex.cellularChainComplexB ℤ (id : Y → Y) (univ : Set Y)).X i →+
      (RelCWComplex.cellularChainComplexB ℝ (id : Y → Y) (univ : Set Y)).X i := fun i =>
    relativeHomology.changeCoeff (Int.castRingHom ℝ)
      (RelCWComplex.liftedSkeletonLT (id : Y → Y) (univ : Set Y) (i + 1))
      (RelCWComplex.liftedSkeletonLT (id : Y → Y) (univ : Set Y) i)
      (RelCWComplex.liftedSkeletonLT_subset_succ (id : Y → Y) (univ : Set Y) i) i
  have hccX : ∀ i j, ccX i (dX i j) = cR i j := by
    intro i j
    rw [hdX, hcR, Units.smul_def, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
    exact congrArg (fun t => ((((ε i (ord i j) : ℤˣ) : ℤ) : ℝ)) • t)
      (RelCWComplex.changeCoeff_cellClass (Int.castRingHom ℝ) (id : X → X) (univ : Set X) i
        Int.cast_injective _)
  have hccY : ∀ i l, ccY i (dY i l) = cR' i l := by
    intro i l
    rw [hdY, hcR', Units.smul_def, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
    exact congrArg (fun t => ((((ε' i (ord' i l) : ℤˣ) : ℤ) : ℝ)) • t)
      (RelCWComplex.changeCoeff_cellClass (Int.castRingHom ℝ) (id : Y → Y) (univ : Set Y) i
        Int.cast_injective _)
  have hccκ : ∀ i x, ccY i (((RelCWComplex.filteredChainComplexMap ℤ (id : X → X) (id : Y → Y)
      (univ : Set X) (univ : Set Y) q hsk).f i).hom x) =
      ((RelCWComplex.filteredChainComplexMap ℝ (id : X → X) (id : Y → Y) (univ : Set X)
        (univ : Set Y) q hsk).f i).hom (ccX i x) := fun i x =>
    RelCWComplex.changeCoeff_filteredChainMap (Int.castRingHom ℝ) (id : X → X) (id : Y → Y)
      (univ : Set X) (univ : Set Y) i q hsk x
  have hccd : ∀ i x, ccY i (((RelCWComplex.cellularChainComplexB ℤ (id : Y → Y)
      (univ : Set Y)).d (i + 1) i).hom x) =
      ((RelCWComplex.cellularChainComplexB ℝ (id : Y → Y) (univ : Set Y)).d (i + 1) i).hom
        (ccY (i + 1) x) := fun i x => by
    rw [RelCWComplex.cellularChainComplex_dB, RelCWComplex.cellularChainComplex_dB]
    exact RelCWComplex.changeCoeff_cellularDifferential (Int.castRingHom ℝ) (id : Y → Y)
      (univ : Set Y) i x
  -- the cells of `X` in the complexes of `Y`
  have hι : ∀ i, i ≠ k → ∀ j, ((twistedFilteredMap hp hp' φ hθ).f i).hom (c i j) =
      c' i (Fin.castAdd _ j) := by
    intro i hi j
    rw [hc i j, hc'tw]
    exact FundamentalFamily.twistedFilteredMap_twistedCellClass hp hp' φ hθ f f' ε ε' i
      (ord i j) (ord' i (Fin.castAdd _ j)) (by rw [hord' i hi j]; exact hfu i hi _)
      (by rw [hord' i hi j]; exact hε' i hi _)
  have hκ : ∀ i, i ≠ k → ∀ j, ((RelCWComplex.filteredChainComplexMap ℤ (id : X → X)
      (id : Y → Y) (univ : Set X) (univ : Set Y) q hsk).f i).hom (dX i j) =
      dY i (Fin.castAdd _ j) := by
    intro i hi j
    rw [hdX, hdY, hord' i hi j]
    exact hκold i hi (ord i j)
  -- the cells of `Y` that are not cells of `X` lie in one cell of dimension `k` of `X`
  have hnewcell : ∀ i (r : Fin (σ (i + 1) + σ i)), i ≠ k → i ≤ k ∧ ∃ a : cell (univ : Set X) k,
      range (f'.lift i (ord' i (Fin.natAdd (N i) r))) ⊆ range (f.lift k a) ∧
      f'.lift i (ord' i (Fin.natAdd (N i) r)) '' {v | ‖(v : Fin i → ℝ)‖ < 1} ⊆
        f.lift k a '' {v | ‖(v : Fin k → ℝ)‖ < 1} := by
    intro i r hi
    rcases hnew i (ord' i (Fin.natAdd (N i) r)) with ⟨hn, a, ha⟩ | h
    · exfalso
      have h1 : ord' i (Fin.natAdd (N i) r) = ord' i (Fin.castAdd _ ((ord i).symm a)) := by
        rw [hord' i hn, Equiv.apply_symm_apply]
        exact ha
      have h2 := congrArg Fin.val ((ord' i).injective h1)
      have h3 := ((ord i).symm a).isLt
      simp only [Fin.val_natAdd, Fin.val_castAdd] at h2
      omega
    · exact h
  have hrow : ∀ i, i ≠ k → ∀ (l₀ : Fin (N (i + 1) + (σ (i + 1 + 1) + σ (i + 1))))
      (r : Fin (σ (i + 1) + σ i)),
      (c' i).repr (((twistedCellularChainComplex hp' φ).d (i + 1) i).hom (c' (i + 1) l₀))
          (Fin.natAdd (N i) r) =
        (((dY i).repr (((RelCWComplex.cellularChainComplexB ℤ (id : Y → Y) (univ : Set Y)).d
          (i + 1) i).hom (dY (i + 1) l₀)) (Fin.natAdd (N i) r) : ℤ) : F) := by
    intro i hi l₀ r
    obtain ⟨hik, a, -, ha⟩ := hnewcell i r hi
    refine FundamentalFamily.repr_d_twistedCellClass hp' φ f' ε' i (ord' (i + 1)) (ord' i)
      (c' (i + 1)) (hc'tw (i + 1)) (c' i) (hc'tw i) (dY (i + 1)) (hdY (i + 1)) (dY i) (hdY i)
      l₀ (Fin.natAdd (N i) r) ?_
    rintro g hg v hv ⟨x, hx, hgx⟩
    obtain ⟨w, hw, hwv⟩ := ha ⟨v, hv, rfl⟩
    rw [← hwv] at hgx
    rcases hnew (i + 1) (ord' (i + 1) l₀) with ⟨hn, a₁, ha₁⟩ | ⟨-, a₁, ha₁, -⟩
    · rw [ha₁, hfu (i + 1) hn a₁] at hgx
      have h1 : g • f.lift k a w ∈ RelCWComplex.liftedSkeletonLT p (univ : Set X) k := by
        rw [← hgx]
        exact Set.preimage_mono (RelCWComplex.skeletonLT_mono (by exact_mod_cast (by omega)))
          (f.lift_mem_liftedSkeletonLT_of_norm_eq_one (i + 1) a₁ x hx)
      exact FundamentalFamily.smul_lift_notMem_liftedSkeletonLT hp f a g hw h1
    · obtain ⟨w', hw'⟩ := ha₁ ⟨x, rfl⟩
      rw [← hw'] at hgx
      exact hg (FundamentalFamily.eq_one_of_smul_lift_eq hp f hw hgx.symm)
  have hk : ∀ j l, (c' k).repr (((twistedFilteredMap hp hp' φ hθ).f k).hom (c k j)) l =
      (((dY k).repr (((RelCWComplex.filteredChainComplexMap ℤ (id : X → X) (id : Y → Y)
        (univ : Set X) (univ : Set Y) q hsk).f k).hom (dX k j)) l : ℤ) : F) := by
    intro j l
    rw [hc k j, hdX k j]
    refine FundamentalFamily.repr_twistedFilteredMap_twistedCellClass hp hp' φ q hq hsk hθ f f'
      ε ε' k (ord k j) (ord' k) (c' k) (hc'tw k) (dY k) (hdY k) l ?_
    rintro g hg v hv ⟨w', hw'⟩
    rcases hnew k (ord' k l) with ⟨hn, -⟩ | ⟨-, a, -, ha⟩
    · exact hn rfl
    · obtain ⟨w, hw, hwv⟩ := ha ⟨v, hv, rfl⟩
      rw [← hwv] at hw'
      exact hg (FundamentalFamily.eq_one_of_smul_lift_eq hp f hw hw'.symm)
  -- the dimensions
  have hdim' : ∀ n, N n + (σ (n + 1) + σ n) ≠ 0 → n ∈ Finset.Iic m := by
    intro n hn
    have hN : ∀ i, cell (univ : Set X) i → N i ≠ 0 := fun i a h0 =>
      (Fin.cast h0 ((ord i).symm a)).elim0
    rcases hnew n (ord' n ⟨0, Nat.pos_of_ne_zero hn⟩) with ⟨-, a, -⟩ | ⟨hnk, a, -⟩
    · exact hm n (hN n a)
    · exact Finset.mem_Iic.2 (hnk.trans (Finset.mem_Iic.1 (hm k (hN k a))))
  have hm' : ∀ i, m < i → N i + (σ (i + 1) + σ i) = 0 := fun i hi => by
    by_contra h0
    exact absurd (Finset.mem_Iic.1 (hdim' i h0)) (not_le.2 hi)
  -- the homology bases and the comparison of the torsions
  obtain ⟨hR', hhR'⟩ := Torsion.exists_basis_homologyMap_of_integral
    (RelCWComplex.filteredChainComplexMap ℝ (id : X → X) (id : Y → Y) (univ : Set X)
      (univ : Set Y) q hsk)
    (RelCWComplex.filteredChainComplexMap ℤ (id : X → X) (id : Y → Y) (univ : Set X)
      (univ : Set Y) q hsk) cR cR' dX dY s hσ0 hBunit ccX ccY hccX hccY hccκ hccd hR
  refine ⟨fun n => N n + (σ (n + 1) + σ n), ord', ε', cR', hR', _, ⟨c', hc'tw, rfl⟩, hcR', hhR',
    hdim', ?_⟩
  exact Torsion.coe_sign_signRefinedTorsion_mul_acyclicTorsion_eq_of_integral
    (twistedFilteredMap hp hp' φ hθ)
    (RelCWComplex.filteredChainComplexMap ℝ (id : X → X) (id : Y → Y) (univ : Set X)
      (univ : Set Y) q hsk)
    (RelCWComplex.filteredChainComplexMap ℤ (id : X → X) (id : Y → Y) (univ : Set X)
      (univ : Set Y) q hsk) c c' cR cR' dX dY s hσ0 k (hσk (k + 1) (Nat.lt_succ_self k))
    hBunit ccX ccY hccX hccY hccκ hccd hι hκ hrow hk hR hR' hhR' m hm'

end Topology.CWComplex
