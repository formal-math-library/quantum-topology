import Canon.Lemmas.CWComplex.CellularBasis
import Canon.Lemmas.CWComplex.CellularComparison
import Canon.Lemmas.CWComplex.CircleChain
import Canon.Lemmas.CWComplex.FilteredMap

/-!
# Integral cellular cycles of the base of a covering

Let `p : E → X` be a covering of a finite-dimensional CW complex with a group `G` of deck
transformations acting transitively on the fibres, and let `C_*(E)` be the cellular chain
complex of `E` over the group ring `ℤ[G]`, based by a fundamental family of cells.  The
projection `p` induces additive maps from `C_*(E)` to the cellular chains of `X` which commute
with the differentials, send the lifted cells to the cells of `X` and turn the action of a group
ring element into the multiplication by its augmentation.  Hence the matrices of the cellular
differentials of `X` are the augmentations of the matrices of the differentials of `C_*(E)`.

Since cellular homology is singular homology, a non-zero singular homology class of `X` in
degree `n + 1` gives a non-zero integral vector which is killed by the augmented matrix of the
differential `C_(n+1)(E) → C_n(E)`.

## Main results

* `Topology.CWComplex.coveringProjectionChainAddHom`: the map induced by `p` on cellular chains.
* `Topology.CWComplex.exists_ne_zero_forall_sum_mul_eq_zero_of_nontrivial_homology`: the
  integral kernel vector.
-/

open CategoryTheory Limits Set Metric AlgebraicTopology

universe u w

/-- The algebra homomorphism from an integral monoid ring which sends the elements of the monoid
to `1` is the augmentation followed by the homomorphism from the integers. -/
theorem GroupRing.lift_one_apply_eq_intCast {G A : Type*} [Monoid G] [Ring A] {_ : Algebra ℤ A}
    (ε : MonoidAlgebra ℤ G →+* ℤ) (hε : ∀ g, ε (MonoidAlgebra.of ℤ G g) = 1)
    (r : MonoidAlgebra ℤ G) : MonoidAlgebra.lift ℤ A G 1 r = ((ε r : ℤ) : A) := by
  have h : (MonoidAlgebra.lift ℤ A G 1 : MonoidAlgebra ℤ G →+* A) = (Int.castRingHom A).comp ε :=
    MonoidAlgebra.ringHom_ext
      (fun r => RingHom.congr_fun (RingHom.ext_int
        ((MonoidAlgebra.lift ℤ A G 1 : MonoidAlgebra ℤ G →+* A).comp
          MonoidAlgebra.singleOneRingHom)
        (((Int.castRingHom A).comp ε).comp MonoidAlgebra.singleOneRingHom)) r)
      (fun g => by
        have h2 := hε g
        rw [MonoidAlgebra.of_apply] at h2
        simp [h2, Algebra.smul_def])
  exact RingHom.congr_fun h r

namespace Topology.CWComplex

open RelCWComplex

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [CWComplex (univ : Set X)] {p : C(E, X)} {G : Type w} [Group G] [MulAction G E]
  [ContinuousConstSMul G E]

/-- The additive map from the cellular chains of the total space of a covering `p : E → X`,
a module over the group ring, to the cellular chains of `X`, induced by the projection. -/
noncomputable def coveringProjectionChainAddHom (hp : IsQuotientCoveringMap p G) (n : ℕ) :
    (coveringCellularChainComplex hp).X n →+
      (cellularChainComplexB ℤ (id : X → X) (univ : Set X)).X n :=
  (filteredChainMap ℤ p (id : X → X) (univ : Set X) (univ : Set X) p (fun _ _ he => he)
    n).hom.toAddMonoidHom

omit [ContinuousConstSMul G E] in
/-- The maps induced by the projection commute with the cellular differentials. -/
theorem coveringProjectionChainAddHom_d (hp : IsQuotientCoveringMap p G) (n : ℕ)
    (x : (coveringCellularChainComplex hp).X (n + 1)) :
    coveringProjectionChainAddHom hp n (((coveringCellularChainComplex hp).d (n + 1) n).hom x) =
      ((cellularChainComplexB ℤ (id : X → X) (univ : Set X)).d (n + 1) n).hom
        (coveringProjectionChainAddHom hp (n + 1) x) := by
  have := hp.toContinuousConstSMul
  refine (congrArg (coveringProjectionChainAddHom hp n)
    (equivariantCellularComplex_d_hom_apply ℤ (univ : Set X) G
      (fun g _ => hp.map_smul g) n x)).trans ?_
  rw [cellularChainComplex_dB]
  exact congrArg (fun φ => φ.hom x)
    (cellularDifferential_filteredChainMap ℤ p (id : X → X) (univ : Set X) (univ : Set X) p
      (fun _ _ he => he) n)

/-- The map induced by the projection sends the chain of a lifted cell of a fundamental family
to the chain of the cell of `X` below it. -/
theorem coveringProjectionChainAddHom_equivariantCellClass (hp : IsQuotientCoveringMap p G)
    (f : FundamentalFamily p) (n : ℕ) (i : cell (univ : Set X) n) :
    coveringProjectionChainAddHom hp n
        (equivariantCellClass ℤ (univ : Set X) G (fun g _ => hp.map_smul g) n (f.lift n i)) =
      cellClass ℤ (id : X → X) (univ : Set X) n (p.comp (f.lift n i)) := by
  have hmem : ∀ x, f.lift n i x ∈ liftedSkeletonLT p (univ : Set X) (n + 1) := by
    intro x
    change p (f.lift n i x) ∈ (skeletonLT (univ : Set X) ((n + 1 : ℕ) : ℕ∞) : Set X)
    rw [f.apply_lift, Nat.cast_add_one]
    exact closedCell_subset_skeletonLT n i ⟨x, x.2, rfl⟩
  have hsph : ∀ x : closedBall (0 : Fin n → ℝ) 1, ‖(x : Fin n → ℝ)‖ = 1 →
      f.lift n i x ∈ liftedSkeletonLT p (univ : Set X) n := by
    intro x hx
    change p (f.lift n i x) ∈ (skeletonLT (univ : Set X) (n : ℕ∞) : Set X)
    rw [f.apply_lift]
    exact (map_mem_skeletonLT_iff i x.2).2 (mem_sphere_zero_iff_norm.2 hx)
  exact filteredChainMap_cellClass ℤ p (id : X → X) (univ : Set X) (univ : Set X) p
    (fun _ _ he => he) n (f.lift n i) hmem hsph

/-- The map induced by the projection turns the action of an element of the group ring into
the multiplication by its augmentation. -/
theorem coveringProjectionChainAddHom_smul (hp : IsQuotientCoveringMap p G)
    (ε : MonoidAlgebra ℤ G →+* ℤ) (hε : ∀ g, ε (MonoidAlgebra.of ℤ G g) = 1) (n : ℕ)
    (r : MonoidAlgebra ℤ G) (x : (coveringCellularChainComplex hp).X n) :
    coveringProjectionChainAddHom hp n (r • x) = ε r • coveringProjectionChainAddHom hp n x := by
  have hw : ∀ g : G,
      (filteredChainMap ℤ p (id : X → X) (univ : Set X) (univ : Set X) p (fun _ _ he => he)
        n).hom.comp (deckRepresentation ℤ (univ : Set X) G (fun g _ => hp.map_smul g) n g) =
      ((1 : G →* Module.End ℤ (cellularChainGroup ℤ (id : X → X) (univ : Set X) n)) g).comp
        (filteredChainMap ℤ p (id : X → X) (univ : Set X) (univ : Set X) p (fun _ _ he => he)
          n).hom := by
    intro g
    have h1 : p.comp (smulMap G g) = p := ContinuousMap.ext fun e => hp.map_smul g
    exact congrArg ModuleCat.Hom.hom
      ((relativeHomology.map_comp ℤ (smulMap G g) p _ _ _ _ _ _ _ n).symm.trans
        (relativeHomology.map_congr ℤ h1 _ _ _ _ _ _ n))
  have h2 := Rep.to_Module_monoidAlgebra_map_aux _ _
    (deckRepresentation ℤ (univ : Set X) G (fun g _ => hp.map_smul g) n)
    (1 : G →* Module.End ℤ (cellularChainGroup ℤ (id : X → X) (univ : Set X) n))
    (filteredChainMap ℤ p (id : X → X) (univ : Set X) (univ : Set X) p (fun _ _ he => he)
      n).hom hw r x
  exact h2.trans (Eq.trans (congrArg (fun T : Module.End ℤ (cellularChainGroup ℤ (id : X → X)
    (univ : Set X) n) => T _) (GroupRing.lift_one_apply_eq_intCast ε hε r))
    (Module.End.intCast_apply _ _))

variable [RelCWComplex.FiniteDimensional (univ : Set X)]

/-- **An integral kernel vector from a homology class.**  Let `p : E → X` be a covering of a
finite-dimensional CW complex with group `G`, let `b` be bases of the cellular chain complex of
`E` over `ℤ[G]` made of the lifted cells of a fundamental family, and let `ε` be the
augmentation of the group ring.  If the singular homology of `X` in degree `n + 1` with integer
coefficients is not zero, then the matrix of the augmentations of the coefficients of the
differential `C_(n+1)(E) → C_n(E)` kills a non-zero integral vector. -/
theorem exists_ne_zero_forall_sum_mul_eq_zero_of_nontrivial_homology
    (hp : IsQuotientCoveringMap p G) (f : FundamentalFamily p) (n : ℕ)
    [Fintype (cell (univ : Set X) (n + 1))]
    (b : ∀ k, Module.Basis (cell (univ : Set X) k) (MonoidAlgebra ℤ G)
      ((coveringCellularChainComplex hp).X k))
    (hb : ∀ k i, b k i = equivariantCellClass ℤ (univ : Set X) G (fun g _ => hp.map_smul g) k
      (f.lift k i))
    (ε : MonoidAlgebra ℤ G →+* ℤ) (hε : ∀ g, ε (MonoidAlgebra.of ℤ G g) = 1)
    (hH : Nontrivial ((singularChainComplexB ℤ X).homology (n + 1))) :
    ∃ w : cell (univ : Set X) (n + 1) → ℤ, w ≠ 0 ∧ ∀ j : cell (univ : Set X) n,
      ∑ i, ε ((b n).repr (((coveringCellularChainComplex hp).d (n + 1) n).hom (b (n + 1) i)) j) *
        w i = 0 := by
  -- bases of the cellular chains of `X` and the images of the bases of `C_*(E)`
  choose c hc using fun k => exists_basis_cellularChainComplex_id ℤ (univ : Set X) k
  have hPb : ∀ k i, coveringProjectionChainAddHom hp k (b k i) = c k i := by
    intro k i
    rw [hb, coveringProjectionChainAddHom_equivariantCellClass hp f k i]
    exact (hc k i (p.comp (f.lift k i)) fun x => f.apply_lift k i x).symm
  -- the coordinates of the image of a chain are the augmentations of its coordinates
  have hrepr : ∀ (k : ℕ) (y : (coveringCellularChainComplex hp).X k) (j : cell (univ : Set X) k),
      (c k).repr (coveringProjectionChainAddHom hp k y) j = ε ((b k).repr y j) := by
    intro k y j
    have hy : y ∈ Submodule.span (MonoidAlgebra ℤ G) (Set.range (b k)) := by
      rw [(b k).span_eq]
      exact Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      rw [hPb, Module.Basis.repr_self, Module.Basis.repr_self]
      by_cases hij : i = j
      · subst hij
        simp
      · simp [Finsupp.single_eq_of_ne' hij]
    | zero => simp
    | add y z _ _ hy hz => simp [hy, hz]
    | smul a y _ hy =>
      rw [coveringProjectionChainAddHom_smul hp ε hε, map_zsmul, LinearEquiv.map_smul,
        Finsupp.smul_apply, Finsupp.smul_apply, hy, smul_eq_mul, smul_eq_mul, map_mul]
  -- a non-zero cellular cycle of `X`
  obtain ⟨e, -⟩ := exists_linearEquiv_isCellularRepresentative_id ℤ (X := X) (n + 1)
  obtain ⟨a, ha⟩ : ∃ a : (cellularChainComplexB ℤ (id : X → X) (univ : Set X)).homology (n + 1),
      a ≠ 0 := by
    obtain ⟨ξ, hξ⟩ := exists_ne (0 : (singularChainComplexB ℤ X).homology (n + 1))
    exact ⟨e.symm ξ, fun h0 => hξ (by simpa using congrArg e h0)⟩
  obtain ⟨z, hz, rfl⟩ := exists_cycleClass ℤ (n + 1) a
  have hz0 : z ≠ 0 := fun h0 => ha (by rw [h0]; exact cycleClass_zero ℤ (n + 1))
  have hdz := (isCycle_succ_iff ℤ n z).1 hz
  refine ⟨fun i => (c (n + 1)).repr z i, fun h0 => hz0 ?_, fun j => ?_⟩
  · refine (c (n + 1)).repr.injective (Finsupp.ext fun i => ?_)
    rw [map_zero]
    exact congrFun h0 i
  · -- the coordinate at `j` of the boundary of `z`
    have h1 := ((c (n + 1)).sum_repr z).symm
    have h2 : ∀ i, (c n).repr (((cellularChainComplexB ℤ (id : X → X) (univ : Set X)).d
        (n + 1) n).hom (c (n + 1) i)) j =
        ε ((b n).repr (((coveringCellularChainComplex hp).d (n + 1) n).hom (b (n + 1) i)) j) := by
      intro i
      rw [← hPb (n + 1) i, ← coveringProjectionChainAddHom_d, hrepr]
    have h3 := congrArg (fun y => (c n).repr y j) hdz
    simp only [map_zero, Finsupp.zero_apply] at h3
    rw [h1, map_sum, map_sum, Finsupp.finsetSum_apply] at h3
    rw [← h3]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.map_smul, LinearEquiv.map_smul, Finsupp.smul_apply, h2, smul_eq_mul, mul_comm]

end Topology.CWComplex
