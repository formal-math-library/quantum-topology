/-
The torsion of the twisted cellular chains of a covering and the choice of the lifted cells.
-/
import Canon.Lemmas.CWComplex.CellularBasis
import Canon.Lemmas.Torsion.TwoTerm

/-!
# The torsion of a covering and the choice of the cells

Let `p : E → X` be a covering of a CW complex with group `G` of deck transformations and
`φ : ℤ[G] → F` a ring homomorphism to a field.  The complex `F ⊗_φ C_*(E)` has the bases
`1 ⊗ (± ẽ)` given by a fundamental family of lifted cells, by orientations and by an order of
the cells.  Two lifts of one cell differ by a deck transformation `g`, which multiplies the basis
vector by `φ(g)`; hence another choice of the lifts, the orientations and the order changes each
basis by a permutation and by factors `± φ(g)`, and the torsion by a factor of the same form.

## Main results

* `Module.Basis.det_of_apply_eq_units_smul_perm`: the determinant of a basis with respect to a
  permuted and rescaled copy of it.
* `Torsion.exists_acyclicTorsion_eq_mul`: the torsion under a change of the chain bases by
  permutations and factors in a subgroup `S` of the units changes by a factor in `S`.
* `Topology.RelCWComplex.exists_lift_eq_smulMap_comp`: two lifts of a cell differ by a deck
  transformation.
* `Topology.RelCWComplex.exists_acyclicTorsion_extendScalars_eq_mul`: the torsions for two
  choices of lifted cells, orientations and orders differ by a factor `± φ(g)`.
* `Topology.RelCWComplex.exists_basis_acyclicTorsion_extendScalars_eq_mul`: when `X` has a
  vertex, every factor `± φ(g)` is the effect of another choice of the lifted cells and the
  orientations.
-/

open CategoryTheory Limits Set Metric AlgebraicTopology

universe u v

namespace Module.Basis

variable {ι R M : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [AddCommGroup M] [Module R M]

/-- If the vectors of a basis `b'` are the vectors of a basis `b`, permuted by `σ` and multiplied
by units `u j`, then the determinant of `b` with respect to `b'` is the product of the inverses
of the units, times the sign of the inverse permutation. -/
theorem det_of_apply_eq_units_smul_perm (b b' : Module.Basis ι R M) (σ : Equiv.Perm ι)
    (u : ι → Rˣ) (h : ∀ j, b' j = u j • b (σ j)) :
    b'.det b = ((∏ j, u j)⁻¹ : Rˣ) * (((Equiv.Perm.sign σ.symm : ℤˣ) : ℤ) : R) := by
  have hb : b' = (b.reindex σ.symm).unitsSMul u := by
    refine Module.Basis.eq_of_apply_eq fun j => ?_
    rw [h, Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, Equiv.symm_symm]
  rw [hb, Module.Basis.det_unitsSMul, AlternatingMap.smul_apply, Module.Basis.det_reindex]
  have h1 : b.det (b ∘ σ.symm) = Equiv.Perm.sign σ.symm • b.det b :=
    AlternatingMap.map_perm b.det b σ.symm
  rw [h1, Module.Basis.det_self, Units.smul_def, smul_eq_mul, zsmul_eq_mul, mul_one]

end Module.Basis

namespace ExtendScalars

variable {S : Type*} [Ring S] {F : Type*} [CommRing F] (φ : S →+* F)
variable {M : Type*} [AddCommGroup M] [Module S M]

/-- In `F ⊗_φ M`, for signs `a`, `a'` and a scalar `s`: the vector `1 ⊗ (a' (s x))` is the
multiple of `1 ⊗ (a x)` by `a' a φ(s)`. -/
theorem mk_units_smul_smul (a a' : ℤˣ) (s : S) (x : M) :
    mk φ (a' • s • x) = ((((a' * a : ℤˣ) : ℤ) : F) * φ s) • mk φ (a • x) := by
  have h1 : ((a : ℤ) : F) * ((a : ℤ) : F) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  rw [Units.smul_def, Units.smul_def, map_zsmul, map_zsmul, mk_smul, ← Int.cast_smul_eq_zsmul F,
    ← Int.cast_smul_eq_zsmul F, smul_smul, smul_smul, Units.val_mul, Int.cast_mul]
  congr 1
  rw [mul_comm (((a' : ℤ) : F) * ((a : ℤ) : F)), mul_assoc, mul_assoc, h1, mul_one, mul_comm]

end ExtendScalars

namespace Torsion

variable {F : Type u} [Field F] {C : ChainComplex (ModuleCat.{v} F) ℕ} {n : ℕ → ℕ}

/-- **The torsion under a monomial change of the chain bases.**  Let `S` be a subgroup of the
units of `F` that contains `-1`.  If in every degree the vectors of the bases `c'` are the
vectors of the bases `c`, permuted and multiplied by elements of `S`, then the torsions of a
complex that vanishes above degree `m` for the two families of bases differ by a factor in
`S`. -/
theorem exists_acyclicTorsion_eq_mul (c c' : ∀ i, Module.Basis (Fin (n i)) F (C.X i)) (m : ℕ)
    (hm : ∀ i, m < i → n i = 0) (S : Subgroup Fˣ) (hS : (-1 : Fˣ) ∈ S)
    (h : ∀ i, ∃ (σ : Equiv.Perm (Fin (n i))) (u : Fin (n i) → Fˣ),
      (∀ j, u j ∈ S) ∧ ∀ j, c' i j = u j • c i (σ j)) :
    ∃ s ∈ S, acyclicTorsion C c' = (s : F) * acyclicTorsion C c := by
  have hdet : ∀ i, ∃ s ∈ S, (c' i).det (c i) = (s : F) := by
    intro i
    obtain ⟨σ, u, hu, hcu⟩ := h i
    refine ⟨(∏ j, u j)⁻¹ * Units.map (Int.castRingHom F : ℤ →* F) (Equiv.Perm.sign σ.symm),
      S.mul_mem (S.inv_mem (S.prod_mem fun j _ => hu j)) ?_, ?_⟩
    · rcases Int.units_eq_one_or (Equiv.Perm.sign σ.symm) with h1 | h1
      · rw [h1, map_one]
        exact S.one_mem
      · rw [h1]
        have h2 : Units.map (Int.castRingHom F : ℤ →* F) (-1) = -1 := by
          ext
          simp
        rw [h2]
        exact hS
    · rw [Module.Basis.det_of_apply_eq_units_smul_perm (c i) (c' i) σ u hcu, Units.val_mul]
      rfl
  choose s hs hdet' using hdet
  refine ⟨∏ i ∈ Finset.range (m + 1), s i ^ ((-1 : ℤ) ^ (i + 1)),
    S.prod_mem fun i _ => S.zpow_mem (hs i) _, ?_⟩
  rw [acyclicTorsion_chain_basis_change c c' m hm, Units.coe_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hdet', Units.val_zpow_eq_zpow_val]

end Torsion

namespace Topology.RelCWComplex

section Covering

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [CWComplex (univ : Set X)] {p : E → X} {G : Type*} [Group G] [MulAction G E]
  [ContinuousConstSMul G E]

omit [T2Space X] in
/-- The lifts of a cell in two fundamental families of a covering with group `G` of deck
transformations differ by a deck transformation. -/
theorem exists_lift_eq_smulMap_comp (hp : IsQuotientCoveringMap p G)
    (f f' : Topology.CWComplex.FundamentalFamily p) (n : ℕ) (i : cell (univ : Set X) n) :
    ∃ g : G, f'.lift n i = (smulMap G g).comp (f.lift n i) := by
  have h0 : p (f'.lift n i ⟨0, mem_closedBall_self zero_le_one⟩) =
      p (f.lift n i ⟨0, mem_closedBall_self zero_le_one⟩) := by
    rw [f'.apply_lift, f.apply_lift]
  obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 h0
  refine ⟨g, ?_⟩
  have : PreconnectedSpace (closedBall (0 : Fin n → ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall 0 1).isPreconnected
  refine DFunLike.coe_injective (hp.isCoveringMap.eq_of_comp_eq (f'.lift n i).continuous
    ((smulMap G g).comp (f.lift n i)).continuous ?_ ⟨0, mem_closedBall_self zero_le_one⟩
    hg.symm)
  funext v
  change p (f'.lift n i v) = p (g • f.lift n i v)
  rw [hp.map_smul, f'.apply_lift, f.apply_lift]

/-- **The torsion of the twisted cellular chains depends on the lifted cells, their
orientations and their order only up to a sign and a factor `φ(g)`.**  Let `p : E → X` be a
covering of a CW complex with group `G` of deck transformations, `φ : ℤ[G] → F` a ring
homomorphism to a field, and suppose that `X` has no cells of dimension above `m`.  The torsions
of the complex `F ⊗_φ C_*(E)` with the bases `1 ⊗ (± ẽ)` given by two fundamental families of
lifted cells, with any orientations and numberings, differ by a factor `± φ(g)` with `g` in
`G`. -/
theorem exists_acyclicTorsion_extendScalars_eq_mul {F : Type*} [Field F]
    (hp : IsQuotientCoveringMap p G) (φ : MonoidAlgebra ℤ G →+* F)
    (f f' : Topology.CWComplex.FundamentalFamily p) (o o' : ∀ n, cell (univ : Set X) n → ℤˣ)
    {k : ℕ → ℕ} (ord ord' : ∀ n, Fin (k n) ≃ cell (univ : Set X) n)
    (c c' : ∀ n, Module.Basis (Fin (k n)) F
      ((ExtendScalars.complex φ (equivariantCellularComplex ℤ (univ : Set X) G
        fun g _ => hp.map_smul g)).X n))
    (hc : ∀ n j, c n j = ExtendScalars.mk φ (o n (ord n j) •
      equivariantCellClass ℤ (univ : Set X) G (fun g _ => hp.map_smul g) n
        (f.lift n (ord n j))))
    (hc' : ∀ n j, c' n j = ExtendScalars.mk φ (o' n (ord' n j) •
      equivariantCellClass ℤ (univ : Set X) G (fun g _ => hp.map_smul g) n
        (f'.lift n (ord' n j))))
    (m : ℕ) (hm : ∀ i, m < i → k i = 0) :
    ∃ (ε : ℤˣ) (g : G), Torsion.acyclicTorsion _ c' =
      ((ε : ℤ) : F) * φ (MonoidAlgebra.of ℤ G g) * Torsion.acyclicTorsion _ c := by
  let ψ : ℤˣ × G →* Fˣ := (Units.map (Int.castRingHom F : ℤ →* F)).coprod
    (MonoidHom.toHomUnits (φ.toMonoidHom.comp (MonoidAlgebra.of ℤ G)))
  have hψ : ∀ (ε : ℤˣ) (g : G),
      ((ψ (ε, g) : Fˣ) : F) = ((ε : ℤ) : F) * φ (MonoidAlgebra.of ℤ G g) := fun _ _ => rfl
  have hneg : (-1 : Fˣ) ∈ ψ.range := by
    refine ⟨(-1, 1), ?_⟩
    ext
    rw [hψ, map_one (MonoidAlgebra.of ℤ G), map_one φ]
    simp
  obtain ⟨s, ⟨⟨ε, g⟩, rfl⟩, hs⟩ := Torsion.exists_acyclicTorsion_eq_mul c c' m hm ψ.range hneg
    (fun n => by
      choose g hg using fun i => exists_lift_eq_smulMap_comp hp f f' n i
      refine ⟨(ord' n).trans (ord n).symm,
        fun j => ψ (o' n (ord' n j) * o n (ord' n j), g (ord' n j)), fun j => ⟨_, rfl⟩,
        fun j => ?_⟩
      have h1 : c n (((ord' n).trans (ord n).symm) j) = ExtendScalars.mk φ (o n (ord' n j) •
          equivariantCellClass ℤ (univ : Set X) G (fun g _ => hp.map_smul g) n
            (f.lift n (ord' n j))) := by
        rw [hc, Equiv.trans_apply, Equiv.apply_symm_apply]
      have h2 : equivariantCellClass ℤ (univ : Set X) G (fun g _ => hp.map_smul g) n
          (f'.lift n (ord' n j)) = MonoidAlgebra.of ℤ G (g (ord' n j)) •
            equivariantCellClass ℤ (univ : Set X) G (fun g _ => hp.map_smul g) n
              (f.lift n (ord' n j)) := by
        rw [hg]
        exact (of_smul_equivariantCellClass ℤ (univ : Set X) G (fun g _ => hp.map_smul g) n
          (g (ord' n j)) (f.lift n (ord' n j))).symm
      have h3 := ExtendScalars.mk_units_smul_smul φ (o n (ord' n j)) (o' n (ord' n j))
        (MonoidAlgebra.of ℤ G (g (ord' n j)))
        (equivariantCellClass ℤ (univ : Set X) G (fun g _ => hp.map_smul g) n
          (f.lift n (ord' n j)))
      rw [← h2] at h3
      exact (hc' n j).trans (h3.trans (congrArg (fun y => ψ (o' n (ord' n j) * o n (ord' n j),
        g (ord' n j)) • y) h1.symm)))
  exact ⟨ε, g, hs.trans (by rw [hψ])⟩

open Classical in
/-- **Every factor `± φ(g)` is the effect of a choice of the cells.**  Let `p : E → X` be a
covering of a CW complex with group `G` of deck transformations, `φ : ℤ[G] → F` a ring
homomorphism to a field, and suppose that `X` has no cells of dimension above `m` and has a
vertex `i₀`.  If the vectors `1 ⊗ (± ẽ)` of a fundamental family of lifted cells, with
orientations `o` and a numbering of the cells, form bases `c` of `F ⊗_φ C_*(E)`, then for every
sign `ε` and every `g` in `G` another fundamental family and other orientations, with the same
numbering, give bases whose torsion is `ε φ(g)` times the torsion of `c`: translate the lifted
vertex over `i₀` by `g`, and multiply its orientation by `ε`. -/
theorem exists_basis_acyclicTorsion_extendScalars_eq_mul {F : Type*} [Field F]
    (hp : IsQuotientCoveringMap p G) (φ : MonoidAlgebra ℤ G →+* F)
    (f : Topology.CWComplex.FundamentalFamily p) (o : ∀ n, cell (univ : Set X) n → ℤˣ)
    {k : ℕ → ℕ} (ord : ∀ n, Fin (k n) ≃ cell (univ : Set X) n)
    (c : ∀ n, Module.Basis (Fin (k n)) F
      ((ExtendScalars.complex φ (equivariantCellularComplex ℤ (univ : Set X) G
        fun g _ => hp.map_smul g)).X n))
    (hc : ∀ n j, c n j = ExtendScalars.mk φ (o n (ord n j) •
      equivariantCellClass ℤ (univ : Set X) G (fun g _ => hp.map_smul g) n
        (f.lift n (ord n j))))
    (m : ℕ) (hm : ∀ i, m < i → k i = 0) (i₀ : cell (univ : Set X) 0) (ε : ℤˣ) (g : G) :
    ∃ (f' : Topology.CWComplex.FundamentalFamily p) (o' : ∀ n, cell (univ : Set X) n → ℤˣ)
      (c' : ∀ n, Module.Basis (Fin (k n)) F
        ((ExtendScalars.complex φ (equivariantCellularComplex ℤ (univ : Set X) G
          fun g _ => hp.map_smul g)).X n)),
      (∀ n j, c' n j = ExtendScalars.mk φ (o' n (ord n j) •
        equivariantCellClass ℤ (univ : Set X) G (fun g _ => hp.map_smul g) n
          (f'.lift n (ord n j)))) ∧
      Torsion.acyclicTorsion _ c' =
        ((ε : ℤ) : F) * φ (MonoidAlgebra.of ℤ G g) * Torsion.acyclicTorsion _ c := by
  let u : Fˣ := Units.map (Int.castRingHom F : ℤ →* F) ε *
    MonoidHom.toHomUnits (φ.toMonoidHom.comp (MonoidAlgebra.of ℤ G)) g
  have hu : (u : F) = ((ε : ℤ) : F) * φ (MonoidAlgebra.of ℤ G g) := rfl
  let f' : Topology.CWComplex.FundamentalFamily p := .mk f.isCoveringMap
    (fun n i => if (⟨n, i⟩ : Σ n, cell (univ : Set X) n) = ⟨0, i₀⟩ then
      (smulMap G g).comp (f.lift n i) else f.lift n i)
    (fun n i v => by
      split_ifs
      · exact (hp.map_smul g).trans (f.apply_lift n i v)
      · exact f.apply_lift n i v)
  let o' : ∀ n, cell (univ : Set X) n → ℤˣ := fun n i =>
    if (⟨n, i⟩ : Σ n, cell (univ : Set X) n) = ⟨0, i₀⟩ then ε * o n i else o n i
  let W : ∀ n, Fin (k n) → Fˣ := fun n j =>
    if (⟨n, ord n j⟩ : Σ n, cell (univ : Set X) n) = ⟨0, i₀⟩ then u else 1
  have hc' : ∀ n j, (c n).unitsSMul (W n) j = ExtendScalars.mk φ (o' n (ord n j) •
      equivariantCellClass ℤ (univ : Set X) G (fun g _ => hp.map_smul g) n
        (f'.lift n (ord n j))) := by
    intro n j
    rw [Module.Basis.unitsSMul_apply, Units.smul_def]
    by_cases h : (⟨n, ord n j⟩ : Σ n, cell (univ : Set X) n) = ⟨0, i₀⟩
    · have e1 : f'.lift n (ord n j) = (smulMap G g).comp (f.lift n (ord n j)) := if_pos h
      have e2 : W n j = u := if_pos h
      have e3 : o' n (ord n j) = ε * o n (ord n j) := if_pos h
      rw [e1, e2, e3, hu, ← of_smul_equivariantCellClass]
      have e4 := ExtendScalars.mk_units_smul_smul φ (o n (ord n j)) (ε * o n (ord n j))
        (MonoidAlgebra.of ℤ G g)
        (equivariantCellClass ℤ (univ : Set X) G (fun g _ => hp.map_smul g) n
          (f.lift n (ord n j)))
      rw [mul_assoc, Int.units_mul_self, mul_one] at e4
      exact (congrArg (fun y => (((ε : ℤ) : F) * φ (MonoidAlgebra.of ℤ G g)) • y)
        (hc n j)).trans e4.symm
    · have e1 : f'.lift n (ord n j) = f.lift n (ord n j) := if_neg h
      have e2 : W n j = 1 := if_neg h
      have e3 : o' n (ord n j) = o n (ord n j) := if_neg h
      rw [e1, e2, e3, Units.val_one, one_smul]
      exact hc n j
  refine ⟨f', o', fun n => (c n).unitsSMul (W n), hc', ?_⟩
  have hdet : ∀ n, ((c n).unitsSMul (W n)).det (c n) = (((∏ j, W n j)⁻¹ : Fˣ) : F) := by
    intro n
    rw [Module.Basis.det_unitsSMul, AlternatingMap.smul_apply, Module.Basis.det_self,
      smul_eq_mul, mul_one]
  have hW0 : ∏ j, W 0 j = u := by
    have h1 : ∀ j, W 0 j = if j = (ord 0).symm i₀ then u else 1 := by
      intro j
      have h2 : ((⟨0, ord 0 j⟩ : Σ n, cell (univ : Set X) n) = ⟨0, i₀⟩) ↔
          j = (ord 0).symm i₀ := by
        rw [Sigma.mk.inj_iff, heq_iff_eq, (ord 0).eq_symm_apply]
        exact and_iff_right rfl
      exact if_congr h2 rfl rfl
    rw [Finset.prod_congr rfl fun j _ => h1 j, Finset.prod_ite_eq' Finset.univ]
    exact if_pos (Finset.mem_univ _)
  have hWn : ∀ n, n ≠ 0 → ∏ j, W n j = 1 := by
    intro n hn
    refine Finset.prod_eq_one fun j _ => if_neg fun h => hn ?_
    exact congrArg Sigma.fst h
  rw [Torsion.acyclicTorsion_chain_basis_change c (fun n => (c n).unitsSMul (W n)) m hm,
    Finset.prod_eq_single 0, hdet, hW0, ← hu]
  · rw [zero_add, pow_one, zpow_neg, zpow_one, Units.val_inv_eq_inv_val, inv_inv]
  · intro i _ hi
    rw [hdet, hWn i hi, inv_one, Units.val_one, one_zpow]
  · intro h0
    exact (h0 (Finset.mem_range.2 (Nat.succ_pos m))).elim

end Covering

end Topology.RelCWComplex
