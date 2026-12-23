import Canon.Lemmas.SingularHomology.CellAttachment
import Canon.Lemmas.CWComplex.LiftedSkeleton
import Canon.Lemmas.CWComplex.CellularChain
import Canon.Lemmas.Algebra.ExtendScalars

/-!
# The cells of a CW complex form a basis of its cellular chains

For a CW complex `C` (relative to `D`) in a Hausdorff space, the relative singular homology of
the pair of consecutive skeleta `(X^n, X^(n-1))` vanishes in degrees other than `n`, and in
degree `n` it is free with a basis formed by the classes of the `n`-cells
(`Topology.RelCWComplex.relativeHomology_skeletonLT_succ`).  The same holds for the preimages of
the skeleta in a covering space with a group `G` of deck transformations acting transitively on
the fibres, with the basis formed by the translates `g • lift n i` of the lifted cells of a
fundamental family (`Topology.RelCWComplex.relativeHomology_liftedSkeletonLT_succ`).  In terms of
the cellular chain complex: its `n`-th module is free on the `n`-cells
(`Topology.RelCWComplex.exists_basis_cellularChainComplex_id`), and for a covering it is free on
the translates of the lifted cells (`Topology.RelCWComplex.exists_basis_cellularChainComplex`).

Both are instances of the computation of the relative homology of a space obtained by attaching
cells, `AlgebraicTopology.relativeHomology.cellAttachment_of_expansion`.

Over the group ring `R[G]` the cellular chains of the covering space are free on the lifted
cells of a fundamental family, one for each cell of the base
(`Topology.RelCWComplex.exists_basis_equivariantCellularComplex`; the algebra is
`Representation.exists_basis_asModule`), and so the vectors `1 ⊗ (± ẽ)` form bases of the
complex `F ⊗_φ C_*(E)` for every ring homomorphism `φ : ℤ[G] → F` to a field
(`Topology.RelCWComplex.exists_basis_extendScalars`).
-/

open CategoryTheory Limits Set Metric AlgebraicTopology

universe u v

namespace Representation

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V)

/-- A representation of `G` on a module with a basis indexed by `ι × G`, whose vector of index
`(i, g)` is the translate by `g` of a vector `v i`, is free as a module over the group algebra,
with the basis formed by the vectors `v i`. -/
theorem exists_basis_asModule {ι : Type*} (b : Module.Basis (ι × G) k V) (v : ι → V)
    (h : ∀ i g, b (i, g) = ρ g (v i)) :
    ∃ B : Module.Basis ι (MonoidAlgebra k G) ρ.asModule,
      ∀ i, B i = ρ.asModuleEquiv.symm (v i) := by
  classical
  let Φ : (ι →₀ MonoidAlgebra k G) →ₗ[MonoidAlgebra k G] ρ.asModule :=
    Finsupp.linearCombination (MonoidAlgebra k G) fun i => ρ.asModuleEquiv.symm (v i)
  let Θ : V →ₗ[k] (ι →₀ MonoidAlgebra k G) :=
    b.constr k fun x => Finsupp.single x.1 (MonoidAlgebra.single x.2 (1 : k))
  have hΦ : ∀ (i : ι) (g : G) (r : k),
      Φ (Finsupp.single i (MonoidAlgebra.single g r)) = ρ.asModuleEquiv.symm (r • b (i, g)) := by
    intro i g r
    change Finsupp.linearCombination (MonoidAlgebra k G)
      (fun i => ρ.asModuleEquiv.symm (v i)) (Finsupp.single i (MonoidAlgebra.single g r)) = _
    rw [Finsupp.linearCombination_single, single_smul, LinearEquiv.apply_symm_apply, h]
    rfl
  have hΘ : ∀ (i : ι) (g : G) (r : k),
      Θ (r • b (i, g)) = Finsupp.single i (MonoidAlgebra.single g r) := by
    intro i g r
    change b.constr k (fun x : ι × G => Finsupp.single x.1 (MonoidAlgebra.single x.2 (1 : k)))
      (r • b (i, g)) = _
    rw [map_smul, Module.Basis.constr_basis, Finsupp.smul_single, MonoidAlgebra.smul_single,
      smul_eq_mul, mul_one]
  have h1 : ∀ x : ι →₀ MonoidAlgebra k G, Θ (ρ.asModuleEquiv (Φ x)) = x := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | single i s =>
      induction s using MonoidAlgebra.induction_linear with
      | zero => rw [Finsupp.single_zero, map_zero, map_zero, map_zero]
      | add x y hx hy => rw [Finsupp.single_add, map_add, map_add, map_add, hx, hy]
      | single g r => rw [hΦ, LinearEquiv.apply_symm_apply, hΘ]
  have h2 : ∀ y : V, ρ.asModuleEquiv (Φ (Θ y)) = y := by
    intro y
    have h3 : (ρ.asModuleEquiv.toLinearMap ∘ₗ (Φ.restrictScalars k) ∘ₗ Θ) = LinearMap.id := by
      refine b.ext fun x => ?_
      obtain ⟨i, g⟩ := x
      have h4 := hΘ i g 1
      rw [one_smul] at h4
      change ρ.asModuleEquiv (Φ (Θ (b (i, g)))) = b (i, g)
      rw [h4, hΦ, LinearEquiv.apply_symm_apply, one_smul]
    exact congrArg (fun f => f y) h3
  have hbij : Function.Bijective Φ := by
    refine ⟨fun x y hxy => ?_, fun y => ⟨Θ (ρ.asModuleEquiv y), ?_⟩⟩
    · rw [← h1 x, ← h1 y, hxy]
    · exact ρ.asModuleEquiv.injective (h2 _)
  refine ⟨Module.Basis.ofRepr (LinearEquiv.ofBijective Φ hbij).symm, fun i => ?_⟩
  rw [Module.Basis.coe_ofRepr]
  change Finsupp.linearCombination (MonoidAlgebra k G)
    (fun i => ρ.asModuleEquiv.symm (v i)) (Finsupp.single i 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

end Representation

namespace Topology.RelCWComplex

variable (R : Type v) [CommRing R]

section Skeleton

variable {X : Type u} [TopologicalSpace X] [T2Space X] (C : Set X) {D : Set X} [RelCWComplex C D]

/-- **The relative homology of consecutive skeleta of a CW complex.**  For a CW complex `C`, the
relative singular homology of the skeleton of the cells of dimension at most `n` modulo the
skeleton of the cells of dimension less than `n` vanishes in degrees other than `n`, and in
degree `n` it is a free module with a basis indexed by the `n`-cells: the basis vector of a cell
is the class of its characteristic map, composed with the radial parametrisation of the closed
ball by the standard simplex. -/
theorem relativeHomology_skeletonLT_succ (n : ℕ) :
    (∀ k, k ≠ n → IsZero (relativeHomology R (skeletonLT C (n + 1) : Set X)
        (skeletonLT C n : Set X) (skeletonLT_mono (by exact_mod_cast Nat.le_succ n)) k)) ∧
      ∃ b : Module.Basis (cell C n) R (relativeHomology R (skeletonLT C (n + 1) : Set X)
          (skeletonLT C n : Set X) (skeletonLT_mono (by exact_mod_cast Nat.le_succ n)) n),
        ∀ (i : cell C n) (χ : C(closedBall (0 : Fin n → ℝ) 1, X)), (∀ x, χ x = map n i x) →
          b i = relativeHomology.ofSimplex R (skeletonLT C (n + 1) : Set X)
            (skeletonLT C n : Set X) (skeletonLT_mono (by exact_mod_cast Nat.le_succ n)) n
            (χ.comp (stdSimplex.toClosedBall n)) := by
  obtain ⟨Ψ, hΨ, hB, hcov, hopen, hclosed, hΓ⟩ := exists_cellAttachment (C := C) n
  obtain ⟨hz, b, hb⟩ := relativeHomology.cellAttachment_of_expansion R
    (skeletonLT_mono (by exact_mod_cast Nat.le_succ n) :
      (skeletonLT C n : Set X) ⊆ skeletonLT C (n + 1)) n Ψ hB
    (fun i x hx => by
      rw [hΨ]
      exact (map_mem_skeletonLT_iff i x.2).2 (mem_sphere_zero_iff_norm.2 hx))
    (fun i x hx hmem => by
      rw [hΨ] at hmem
      have h1 := mem_sphere_zero_iff_norm.1 ((map_mem_skeletonLT_iff i x.2).1 hmem)
      exact absurd h1 hx.ne)
    (fun i j x y hx hy hxy => by
      have h1 : map n i x = map n j y := by rw [← hΨ, ← hΨ, hxy]
      obtain ⟨hij, hxy'⟩ := eq_of_map_eq_map (mem_ball_zero_iff.2 hx) (mem_ball_zero_iff.2 hy) h1
      exact ⟨hij, Subtype.ext hxy'⟩)
    hcov hopen hclosed
    (fun γ hγ0 hγs => by
      obtain ⟨Γ, hΓB, hΓΨ⟩ := hΓ γ hγs
      refine ⟨Γ, fun y => ?_, hΓB, hΓΨ⟩
      by_cases hy : (y : X) ∈ (skeletonLT C n : Set X)
      · exact hΓB y 0 hy
      · obtain ⟨i, x, rfl⟩ := hcov y hy
        rw [hΓΨ, hγ0])
  refine ⟨hz, b, fun i χ hχ => ?_⟩
  rw [hb i]
  congr 1
  ext z
  exact (hΨ i _).trans (hχ _).symm

/-- **The cells of a CW complex form a basis of its cellular chains.**  The module of cellular
`n`-chains of a CW complex `C` is free, with a basis indexed by the `n`-cells: the basis vector
of a cell is the cellular chain `cellClass` of its characteristic map. -/
theorem exists_basis_cellularChainComplex_id (n : ℕ) :
    ∃ b : Module.Basis (cell C n) R ((cellularChainComplexB R (id : X → X) C).X n),
      ∀ (i : cell C n) (χ : C(closedBall (0 : Fin n → ℝ) 1, X)), (∀ x, χ x = map n i x) →
        b i = cellClass R (id : X → X) C n χ :=
  (relativeHomology_skeletonLT_succ R C n).2

end Skeleton

section Covering

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [CWComplex (univ : Set X)] {p : E → X} {G : Type*} [Group G] [MulAction G E]
  [ContinuousConstSMul G E]

/-- **The relative homology of consecutive lifted skeleta of a covering.**  Let `p : E → X` be a
covering of a CW complex whose group `G` of deck transformations acts transitively on the fibres,
and let `f` be a fundamental family of lifted cells.  The relative singular homology of the
preimage of the skeleton of the cells of dimension at most `n` modulo the preimage of the
skeleton of the cells of dimension less than `n` vanishes in degrees other than `n`, and in
degree `n` it is free over the coefficient ring with a basis indexed by the pairs of an `n`-cell
`i` and a group element `g`: the basis vector is the class of the translate by `g` of the lifted
characteristic map `f.lift n i`. -/
theorem relativeHomology_liftedSkeletonLT_succ (hp : IsQuotientCoveringMap p G)
    (f : Topology.CWComplex.FundamentalFamily p) (n : ℕ) :
    (∀ k, k ≠ n → IsZero (relativeHomology R (liftedSkeletonLT p (univ : Set X) (n + 1))
        (liftedSkeletonLT p (univ : Set X) n) (liftedSkeletonLT_subset_succ p univ n) k)) ∧
      ∃ b : Module.Basis (cell (univ : Set X) n × G) R
          (relativeHomology R (liftedSkeletonLT p (univ : Set X) (n + 1))
            (liftedSkeletonLT p (univ : Set X) n) (liftedSkeletonLT_subset_succ p univ n) n),
        ∀ (i : cell (univ : Set X) n) (g : G),
          b (i, g) = relativeHomology.ofSimplex R (liftedSkeletonLT p (univ : Set X) (n + 1))
            (liftedSkeletonLT p (univ : Set X) n) (liftedSkeletonLT_subset_succ p univ n) n
            (((smulMap G g).comp (f.lift n i)).comp (stdSimplex.toClosedBall n)) := by
  obtain ⟨Ψ, hΨ, hB, hcov, hinj, hopen, hclosed, hΓ⟩ := exists_cellAttachment_lifted hp f n
  have hpΨ : ∀ (j : cell (univ : Set X) n × G) (x : closedBall (0 : Fin n → ℝ) 1),
      p (Ψ j x : E) = map n j.1 x := by
    rintro ⟨i, g⟩ x
    rw [hΨ, hp.map_smul, f.apply_lift]
  obtain ⟨hz, b, hb⟩ := relativeHomology.cellAttachment_of_expansion R
    (liftedSkeletonLT_subset_succ p (univ : Set X) n) n Ψ hB
    (fun j x hx => by
      change p (Ψ j x : E) ∈ (skeletonLT (univ : Set X) n : Set X)
      rw [hpΨ]
      exact (map_mem_skeletonLT_iff j.1 x.2).2 (mem_sphere_zero_iff_norm.2 hx))
    (fun j x hx hmem => by
      have hmem' : p (Ψ j x : E) ∈ (skeletonLT (univ : Set X) n : Set X) := hmem
      rw [hpΨ] at hmem'
      have h1 := mem_sphere_zero_iff_norm.1 ((map_mem_skeletonLT_iff j.1 x.2).1 hmem')
      exact absurd h1 hx.ne)
    hinj hcov hopen hclosed hΓ
  refine ⟨hz, b, fun i g => ?_⟩
  rw [hb (i, g)]
  congr 1
  ext z
  exact hΨ i g _

/-- **The lifted cells form a basis of the cellular chains of a covering.**  Let `p : E → X` be a
covering of a CW complex whose group `G` of deck transformations acts transitively on the fibres,
and let `f` be a fundamental family of lifted cells.  The module of cellular `n`-chains of `E` is
free over the coefficient ring, with a basis indexed by the pairs of an `n`-cell `i` and a group
element `g`: the basis vector is the cellular chain of the translate by `g` of the lifted cell
`f.lift n i`. -/
theorem exists_basis_cellularChainComplex (hp : IsQuotientCoveringMap p G)
    (f : Topology.CWComplex.FundamentalFamily p) (n : ℕ) :
    ∃ b : Module.Basis (cell (univ : Set X) n × G) R
        ((cellularChainComplexB R p (univ : Set X)).X n),
      ∀ (i : cell (univ : Set X) n) (g : G),
        b (i, g) = cellClass R p (univ : Set X) n ((smulMap G g).comp (f.lift n i)) :=
  (relativeHomology_liftedSkeletonLT_succ R hp f n).2

/-- **The lifted cells form a basis of the cellular chains of a covering over the group ring.**
Let `p : E → X` be a covering of a CW complex whose group `G` of deck transformations acts
transitively on the fibres, and let `f` be a fundamental family of lifted cells.  The module of
cellular `n`-chains of `E` is free over the group algebra `R[G]`, with a basis indexed by the
`n`-cells of `X`: the basis vector of a cell is the cellular chain of its lift in the family. -/
theorem exists_basis_equivariantCellularComplex (hp : IsQuotientCoveringMap p G)
    (f : Topology.CWComplex.FundamentalFamily p) (n : ℕ) :
    ∃ b : Module.Basis (cell (univ : Set X) n) (MonoidAlgebra R G)
        ((equivariantCellularComplex R (univ : Set X) G fun g _ => hp.map_smul g).X n),
      ∀ i, b i = equivariantCellClass R (univ : Set X) G (fun g _ => hp.map_smul g) n
        (f.lift n i) := by
  obtain ⟨b, hb⟩ := exists_basis_cellularChainComplex R hp f n
  exact Representation.exists_basis_asModule
    (deckRepresentation R (univ : Set X) G (fun g _ => hp.map_smul g) n) b
    (fun i => cellClass R p (univ : Set X) n (f.lift n i))
    (fun i g => (hb i g).trans
      (deckRepresentation_cellClass R (univ : Set X) G (fun g _ => hp.map_smul g) n g
        (f.lift n i)).symm)

/-- **The lifted cells form a basis of the twisted cellular chains.**  Let `p : E → X` be a
covering of a CW complex whose group `G` of deck transformations acts transitively on the fibres,
`φ : ℤ[G] → F` a ring homomorphism to a field, and `f` a fundamental family of lifted cells.
With any orientations `o` and any numberings `ord` of the cells, the vectors `1 ⊗ (± ẽ)`, for
the cells `ẽ` of the family, form a basis of `F ⊗_φ C_*(E)` in every degree. -/
theorem exists_basis_extendScalars {F : Type*} [Field F] (hp : IsQuotientCoveringMap p G)
    (φ : MonoidAlgebra ℤ G →+* F) (f : Topology.CWComplex.FundamentalFamily p)
    (o : ∀ n, cell (univ : Set X) n → ℤˣ) {k : ℕ → ℕ}
    (ord : ∀ n, Fin (k n) ≃ cell (univ : Set X) n) :
    ∃ c : ∀ n, Module.Basis (Fin (k n)) F
        ((ExtendScalars.complex φ (equivariantCellularComplex ℤ (univ : Set X) G
          fun g _ => hp.map_smul g)).X n),
      ∀ n j, c n j = ExtendScalars.mk φ (o n (ord n j) •
        equivariantCellClass ℤ (univ : Set X) G (fun g _ => hp.map_smul g) n
          (f.lift n (ord n j))) := by
  choose B hB using fun n => exists_basis_equivariantCellularComplex ℤ hp f n
  have hu : ∀ n (j : Fin (k n)), IsUnit (((o n (ord n j) : ℤ) : F)) := fun n j =>
    (o n (ord n j)).isUnit.map (Int.castRingHom F)
  have key : ∀ n (j : Fin (k n)),
      ((ExtendScalars.basis φ (B n)).reindex (ord n).symm).isUnitSMul (hu n) j =
        ExtendScalars.mk φ (o n (ord n j) •
          equivariantCellClass ℤ (univ : Set X) G (fun g _ => hp.map_smul g) n
            (f.lift n (ord n j))) := by
    intro n j
    rw [Module.Basis.isUnitSMul_apply, Module.Basis.reindex_apply, Equiv.symm_symm,
      ExtendScalars.basis_apply, hB, Units.smul_def, map_zsmul, Int.cast_smul_eq_zsmul]
  exact ⟨fun n => ((ExtendScalars.basis φ (B n)).reindex (ord n).symm).isUnitSMul (hu n), key⟩

end Covering

end Topology.RelCWComplex
