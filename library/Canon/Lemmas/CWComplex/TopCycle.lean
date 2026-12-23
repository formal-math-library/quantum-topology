import Canon.Lemmas.CWComplex.CellularComparison
import Canon.Lemmas.EulerStructure.FamilyCoordinates

/-!
# Cellular cycles of top degree in a covering of a CW complex

Let `p : E → X` be a regular covering of a CW complex without cells of dimension greater than
`m + 1`.  A cellular `(m + 1)`-cycle of `E` with coefficients in `R` comes from a unique class of
`H_{m+1}(E; R)`.  Restricting this class to the local homology of `E` at the centre of a lifted
`(m + 1)`-cell only sees the coefficient of the cycle at this cell, because the other cells miss
the centre.  Therefore:

* if the classes of `H_{m+1}(E; R)` are detected in the local homology at that centre, a cycle
  whose coefficient at the cell vanishes is zero;
* if `H_{m+1}(E; R) = 0`, every cellular `(m + 1)`-cycle is zero.

## Main results

* `AlgebraicTopology.relativeHomology.ofSimplex_eq_zero_of_forall_mem`: the class modulo `B`
  of a singular simplex in `B` is zero.
* `Topology.RelCWComplex.exists_fromAbsolute_eq_of_d_eq_zero`: a cellular cycle comes from the
  homology of the preimage of the next skeleton.
* `Topology.RelCWComplex.smul_lift_ne_smul_lift_zero`: the centre of a lifted cell lies on no
  other translate of a lifted cell of the same dimension.
* `Topology.RelCWComplex.eq_zero_of_repr_eq_zero_of_detection`,
  `Topology.RelCWComplex.eq_zero_of_subsingleton_homology`: the two statements above.
-/

open CategoryTheory Limits Set Metric AlgebraicTopology

universe u v

namespace AlgebraicTopology

variable (R : Type v) [CommRing R] {Y : Type u} [TopologicalSpace Y]

/-- The class in `H_n(A, B)` of a singular simplex with image in `B` is zero. -/
theorem relativeHomology.ofSimplex_eq_zero_of_forall_mem {A B : Set Y} (h : B ⊆ A) (n : ℕ)
    (s : C(stdSimplex ℝ (Fin (n + 1)), Y)) (hs : ∀ x, s x ∈ B) :
    relativeHomology.ofSimplex R A B h n s = 0 := by
  rw [relativeHomology.ofSimplex_of_mem R A B h n s (fun x => h (hs x)),
    ← inclusionChainMap_ofSimplex R A B h n s hs, toRelativeChainComplex_inclusionChainMap_apply]
  exact cycleClass_zero R n

omit [TopologicalSpace Y] in
/-- The identity maps a set into the complement of a point outside it. -/
theorem mapsTo_id_compl_singleton {B : Set Y} {c : Y} (hc : c ∉ B) :
    MapsTo (fun y : Y => y) B ({c}ᶜ : Set Y) :=
  fun _ hb hbc => hc (mem_singleton_iff.1 hbc ▸ hb)

/-- Let `A` be all of the space and `c` a point outside `B ⊆ A`.  If the classes of the
homology of the space in degree `n` are detected in the local homology at `c`, then a class of
`H_n(A)` whose image in `H_n(A, B)` restricts to zero at `c` is zero. -/
theorem relativeHomology.eq_zero_of_map_fromAbsolute_eq_zero {A B : Set Y} (h : B ⊆ A)
    (hA : A = univ) (c : Y) (hc : c ∉ B) (n : ℕ)
    (hdet : ∀ ζ : (singularChainComplexB R (univ : Set Y)).homology n,
      (relativeHomology.fromAbsolute R (univ : Set Y) {c}ᶜ (subset_univ _) n).hom ζ = 0 → ζ = 0)
    (y : (singularChainComplexB R A).homology n)
    (hy : (relativeHomology.map R (ContinuousMap.id Y) h (subset_univ ({c}ᶜ : Set Y))
      (mapsTo_univ _ _) (mapsTo_id_compl_singleton hc) n).hom
        ((relativeHomology.fromAbsolute R A B h n).hom y) = 0) : y = 0 := by
  subst hA
  refine hdet y ?_
  have h1 := congrArg (fun φ => φ.hom y) (relativeHomology.fromAbsolute_naturality R
    (ContinuousMap.id Y) h (subset_univ ({c}ᶜ : Set Y)) (mapsTo_univ _ _)
    (mapsTo_id_compl_singleton hc) n)
  rw [restrictPair_id, singularChainMap_id, HomologicalComplex.homologyMap_id] at h1
  exact h1.symm.trans hy

end AlgebraicTopology

namespace Topology.RelCWComplex

variable (R : Type v) [CommRing R] {E X : Type u} [TopologicalSpace E] [TopologicalSpace X]
  [T2Space X] [CWComplex (univ : Set X)] {p : E → X}

/-- **Cellular cycles come from the homology of the next skeleton.**  If the relative homology
of consecutive lifted skeleta is concentrated in the degree of the cells, a cellular
`(m + 1)`-chain with vanishing cellular boundary is the image of a class of the homology of the
preimage of the skeleton of the cells of dimension at most `m + 1`. -/
theorem exists_fromAbsolute_eq_of_d_eq_zero
    (hrel : ∀ n k, k ≠ n → IsZero (relativeHomology R (liftedSkeletonLT p (univ : Set X) (n + 1))
      (liftedSkeletonLT p (univ : Set X) n) (liftedSkeletonLT_subset_succ p univ n) k))
    (m : ℕ) (z : (cellularChainComplexB R p (univ : Set X)).X (m + 1))
    (hz : ((cellularChainComplexB R p (univ : Set X)).d (m + 1) m).hom z = 0) :
    ∃ y : (singularChainComplexB R (liftedSkeletonLT p (univ : Set X) (m + 2))).homology (m + 1),
      (relativeHomology.fromAbsolute R (liftedSkeletonLT p (univ : Set X) (m + 2))
        (liftedSkeletonLT p (univ : Set X) (m + 1)) (liftedSkeletonLT_subset_succ p univ (m + 1))
        (m + 1)).hom y = z := by
  have hd : (cellularChainComplexB R p (univ : Set X)).d (m + 1) m =
      cellularDifferential R p (univ : Set X) m := cellularChainComplex_dB R p univ m
  have h1 : (relativeHomology.fromAbsolute R (liftedSkeletonLT p (univ : Set X) (m + 1))
      (liftedSkeletonLT p (univ : Set X) m) (liftedSkeletonLT_subset_succ p univ m) m).hom
      ((relativeHomology.boundary R (liftedSkeletonLT p (univ : Set X) (m + 2))
        (liftedSkeletonLT p (univ : Set X) (m + 1)) (liftedSkeletonLT_subset_succ p univ (m + 1))
        m).hom z) = 0 := (congrArg (fun φ => φ.hom z) hd).symm.trans hz
  have := subsingleton_homology_liftedSkeletonLT R hrel m m le_rfl
  obtain ⟨y₀, hy₀⟩ := (relativeHomology.fromAbsolute_eq_zero_iff R _ _
    (liftedSkeletonLT_subset_succ p univ m) m _).1 h1
  have h2 : (relativeHomology.boundary R (liftedSkeletonLT p (univ : Set X) (m + 2))
      (liftedSkeletonLT p (univ : Set X) (m + 1)) (liftedSkeletonLT_subset_succ p univ (m + 1))
      m).hom z = 0 := by
    rw [← hy₀, Subsingleton.elim y₀ 0, map_zero]
  exact (relativeHomology.boundary_eq_zero_iff R _ _ _ m z).1 h2

variable {G : Type*} [Group G] [MulAction G E] [ContinuousConstSMul G E]

omit [ContinuousConstSMul G E] in
/-- The centre of a lifted cell of a covering lies on no other translate of a lifted cell of
the same dimension. -/
theorem smul_lift_ne_smul_lift_zero (hp : IsQuotientCoveringMap p G)
    (f : Topology.CWComplex.FundamentalFamily p) (n : ℕ) {i i₀ : cell (univ : Set X) n}
    {g g₀ : G} (hne : (i, g) ≠ (i₀, g₀)) (v : closedBall (0 : Fin n → ℝ) 1) :
    g • f.lift n i v ≠ g₀ • f.lift n i₀ ⟨0, mem_closedBall_self zero_le_one⟩ := by
  intro heq
  obtain ⟨Ψ, hΨ, -, -, hinj, -⟩ := exists_cellAttachment_lifted hp f n
  have h0 : ‖((⟨0, mem_closedBall_self zero_le_one⟩ : closedBall (0 : Fin n → ℝ) 1) :
      Fin n → ℝ)‖ < 1 := by
    rw [norm_zero]
    exact one_pos
  by_cases hv : ‖(v : Fin n → ℝ)‖ < 1
  · exact hne (hinj (i, g) (i₀, g₀) v _ hv h0
      (Subtype.ext ((hΨ i g v).trans (heq.trans (hΨ i₀ g₀ _).symm)))).1
  · have hv1 : ‖(v : Fin n → ℝ)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.1 v.2) (not_lt.1 hv)
    have h1 : p (g • f.lift n i v) ∈ (skeletonLT (univ : Set X) n : Set X) := by
      rw [hp.map_smul, f.apply_lift]
      exact (map_mem_skeletonLT_iff i v.2).2 (mem_sphere_zero_iff_norm.2 hv1)
    rw [heq, hp.map_smul, f.apply_lift] at h1
    have h2 := mem_sphere_zero_iff_norm.1
      ((map_mem_skeletonLT_iff i₀ (mem_closedBall_self zero_le_one)).1 h1)
    rw [norm_zero] at h2
    exact zero_ne_one h2

/-- **A cellular cycle of top degree is determined by one coefficient.**  Let `p : E → X` be a
covering of a CW complex without cells of dimension greater than `m + 1`, whose group `G` of
deck transformations acts transitively on the fibres, and let `b` be the basis of the cellular
`(m + 1)`-chains of `E` with coefficients in `R` formed by the translates of the cells of a
fundamental family.  Suppose that a class of `H_{m+1}(E; R)` vanishes as soon as its image in
the local homology at the centre of the cell `g₀ • f.lift (m + 1) i₀` does.  Then a cellular
`(m + 1)`-cycle whose coefficient at this cell is zero vanishes. -/
theorem eq_zero_of_repr_eq_zero_of_detection (hp : IsQuotientCoveringMap p G)
    (f : Topology.CWComplex.FundamentalFamily p) (m : ℕ)
    (htop : ∀ k, m + 2 ≤ k → IsEmpty (cell (univ : Set X) k))
    (b : Module.Basis (cell (univ : Set X) (m + 1) × G) R
      ((cellularChainComplexB R p (univ : Set X)).X (m + 1)))
    (hb : ∀ i g, b (i, g) =
      cellClass R p (univ : Set X) (m + 1) ((smulMap G g).comp (f.lift (m + 1) i)))
    (i₀ : cell (univ : Set X) (m + 1)) (g₀ : G)
    (hdet : ∀ ζ : (singularChainComplexB R (univ : Set E)).homology (m + 1),
      (relativeHomology.fromAbsolute R (univ : Set E)
        {g₀ • f.lift (m + 1) i₀ ⟨0, mem_closedBall_self zero_le_one⟩}ᶜ (subset_univ _)
        (m + 1)).hom ζ = 0 → ζ = 0)
    (z : (cellularChainComplexB R p (univ : Set X)).X (m + 1))
    (hz : ((cellularChainComplexB R p (univ : Set X)).d (m + 1) m).hom z = 0)
    (h0 : b.repr z (i₀, g₀) = 0) : z = 0 := by
  have hrel : ∀ n k, k ≠ n → IsZero (relativeHomology R (liftedSkeletonLT p (univ : Set X) (n + 1))
      (liftedSkeletonLT p (univ : Set X) n) (liftedSkeletonLT_subset_succ p univ n) k) :=
    fun n k hk => (relativeHomology_liftedSkeletonLT_succ R hp f n).1 k hk
  obtain ⟨y, rfl⟩ := exists_fromAbsolute_eq_of_d_eq_zero R hrel m z hz
  have hA : liftedSkeletonLT p (univ : Set X) (m + 2) = univ := by
    unfold liftedSkeletonLT
    rw [CWComplex.skeletonLT_eq_of_isEmpty_cell (univ : Set X) (m + 2) htop, preimage_univ]
  -- the centre of the cell lies outside the preimage of the lower skeleton
  have hc : g₀ • f.lift (m + 1) i₀ ⟨0, mem_closedBall_self zero_le_one⟩ ∉
      liftedSkeletonLT p (univ : Set X) (m + 1) := by
    intro hmem
    have h1 : p (g₀ • f.lift (m + 1) i₀ ⟨0, mem_closedBall_self zero_le_one⟩) ∈
        (skeletonLT (univ : Set X) ((m + 1 : ℕ) : ℕ∞) : Set X) := hmem
    rw [hp.map_smul, f.apply_lift] at h1
    have h2 := mem_sphere_zero_iff_norm.1
      ((map_mem_skeletonLT_iff i₀ (mem_closedBall_self zero_le_one)).1 h1)
    rw [norm_zero] at h2
    exact zero_ne_one h2
  -- restriction to the local homology at the centre
  obtain ⟨loc, hloc⟩ : ∃ loc : relativeHomology R (liftedSkeletonLT p (univ : Set X) (m + 2))
      (liftedSkeletonLT p (univ : Set X) (m + 1)) (liftedSkeletonLT_subset_succ p univ (m + 1))
      (m + 1) ⟶ relativeHomology R (univ : Set E)
        {g₀ • f.lift (m + 1) i₀ ⟨0, mem_closedBall_self zero_le_one⟩}ᶜ (subset_univ _) (m + 1),
      loc = relativeHomology.map R (ContinuousMap.id E)
        (liftedSkeletonLT_subset_succ p univ (m + 1)) (subset_univ _) (mapsTo_univ _ _)
        (mapsTo_id_compl_singleton hc) (m + 1) := ⟨_, rfl⟩
  -- it kills the other cells
  have hother : ∀ i g, (i, g) ≠ (i₀, g₀) → loc.hom (b (i, g)) = 0 := by
    intro i g hne
    have hs : ∀ x, (((smulMap G g).comp (f.lift (m + 1) i)).comp
        (stdSimplex.toClosedBall (m + 1))) x ∈ liftedSkeletonLT p (univ : Set X) (m + 2) :=
      fun x => hA ▸ mem_univ _
    have hcyc := isCycle_toRelativeChainComplex_ofSimplex_of_boundary R
      (liftedSkeletonLT_subset_succ p (univ : Set X) (m + 1)) (m + 1) _ hs
      (fun x hx => by
        change p (g • f.lift (m + 1) i (stdSimplex.toClosedBall (m + 1) x)) ∈
          (skeletonLT (univ : Set X) ((m + 1 : ℕ) : ℕ∞) : Set X)
        rw [hp.map_smul, f.apply_lift]
        exact (map_mem_skeletonLT_iff i (stdSimplex.toClosedBall (m + 1) x).2).2
          (mem_sphere_zero_iff_norm.2
            ((stdSimplex.norm_toClosedBall_eq_one_iff (m + 1) x).2 hx)))
    have e2 := relativeHomology.map_ofSimplex R
      (liftedSkeletonLT_subset_succ p (univ : Set X) (m + 1)) (m + 1) (ContinuousMap.id E)
      (subset_univ ({g₀ • f.lift (m + 1) i₀ ⟨0, mem_closedBall_self zero_le_one⟩}ᶜ : Set E))
      (mapsTo_univ _ _) (mapsTo_id_compl_singleton hc) _ hs hcyc
    rw [hb, hloc]
    refine e2.trans (relativeHomology.ofSimplex_eq_zero_of_forall_mem R _ _ _ fun x => ?_)
    exact smul_lift_ne_smul_lift_zero hp f (m + 1) hne _
  -- so it only sees the coefficient at the cell
  have hT : loc.hom = (LinearMap.toSpanSingleton R _ (loc.hom (b (i₀, g₀)))) ∘ₗ
      (Finsupp.lapply (i₀, g₀)) ∘ₗ b.repr.toLinearMap := by
    refine b.ext fun x => ?_
    obtain ⟨i, g⟩ := x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, b.repr_self,
      Finsupp.lapply_apply, LinearMap.toSpanSingleton_apply]
    by_cases hx0 : (i, g) = (i₀, g₀)
    · rw [hx0, Finsupp.single_eq_same, one_smul]
      rfl
    · rw [Finsupp.single_eq_of_ne' hx0, zero_smul]
      exact hother i g hx0
  have hlocz : loc.hom ((relativeHomology.fromAbsolute R
      (liftedSkeletonLT p (univ : Set X) (m + 2)) (liftedSkeletonLT p (univ : Set X) (m + 1))
      (liftedSkeletonLT_subset_succ p univ (m + 1)) (m + 1)).hom y) = 0 := by
    refine (LinearMap.congr_fun hT _).trans ?_
    change b.repr _ (i₀, g₀) • loc.hom (b (i₀, g₀)) = 0
    rw [h0, zero_smul]
  subst hloc
  have hy : y = 0 := relativeHomology.eq_zero_of_map_fromAbsolute_eq_zero R _ hA _ hc (m + 1)
    hdet y hlocz
  rw [hy, map_zero]
  rfl

/-- **Cellular cycles of top degree vanish with the homology.**  Let `p : E → X` be a covering
of a CW complex without cells of dimension greater than `m + 1`, whose group of deck
transformations acts transitively on the fibres.  If `H_{m+1}(E; R) = 0`, every cellular
`(m + 1)`-cycle of `E` with coefficients in `R` is zero. -/
theorem eq_zero_of_subsingleton_homology (hp : IsQuotientCoveringMap p G)
    (f : Topology.CWComplex.FundamentalFamily p) (m : ℕ)
    (htop : ∀ k, m + 2 ≤ k → IsEmpty (cell (univ : Set X) k))
    (hsub : Subsingleton ((singularChainComplexB R (univ : Set E)).homology (m + 1)))
    (z : (cellularChainComplexB R p (univ : Set X)).X (m + 1))
    (hz : ((cellularChainComplexB R p (univ : Set X)).d (m + 1) m).hom z = 0) : z = 0 := by
  have hrel : ∀ n k, k ≠ n → IsZero (relativeHomology R (liftedSkeletonLT p (univ : Set X) (n + 1))
      (liftedSkeletonLT p (univ : Set X) n) (liftedSkeletonLT_subset_succ p univ n) k) :=
    fun n k hk => (relativeHomology_liftedSkeletonLT_succ R hp f n).1 k hk
  obtain ⟨y, rfl⟩ := exists_fromAbsolute_eq_of_d_eq_zero R hrel m z hz
  have hA : liftedSkeletonLT p (univ : Set X) (m + 2) = univ := by
    unfold liftedSkeletonLT
    rw [CWComplex.skeletonLT_eq_of_isEmpty_cell (univ : Set X) (m + 2) htop, preimage_univ]
  have key : ∀ (A : Set E) (_ : A = univ) (y : (singularChainComplexB R A).homology (m + 1)),
      y = 0 := by
    intro A hA' y
    subst hA'
    exact Subsingleton.elim _ _
  rw [key _ hA y, map_zero]
  rfl

end Topology.RelCWComplex
