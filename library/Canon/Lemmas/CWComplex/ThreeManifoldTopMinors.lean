/-
The maximal minors of the top differential of the cellular chain complex of a covering of a
compact manifold with boundary.
-/
import Canon.Lemmas.CWComplex.CoveringCoefficients
import Canon.Lemmas.CWComplex.ThreeManifoldDim
import Canon.Lemmas.CWComplex.ThreeManifoldFundamental
import Canon.Lemmas.CWComplex.TopCycleMatrix
import Canon.Lemmas.Covering.FiniteCoveringManifold
import Canon.Lemmas.Covering.QuotientByKernel
import Canon.Lemmas.GroupRing.FittingFiniteIndex
import Canon.Lemmas.SingularHomology.Detection
import Canon.Lemmas.Torsion.BasisMatrix

/-!
# The maximal minors of the top differential of a covering of a compact manifold

Let `X` be a compact Hausdorff space modelled on the closed half space of `ℝ^(m+1)`, with a CW
structure, and `p : E → X` a regular covering with a finitely generated commutative group `G`
and `E` path connected.  Let `∂` be the matrix over `ℤ[G]` of the top differential
`C_(m+1)(E) → C_m(E)` of the cellular chain complex of `E`, in the bases of the cells of a
fundamental family.  It has as many columns as `X` has cells of dimension `m + 1`, and its
maximal minors are the determinants of the square matrices made of that many rows.

* `Topology.CWComplex.eq_zero_of_forall_sum_mul_eq_zero_of_finiteIndex`: for a subgroup `K` of
  finite index of `G` and a commutative ring `R`, a vector over `R[G/K]` killed by the image of
  `∂` is zero as soon as one coefficient of one of its entries is zero, and is always zero when
  `X` has a boundary point.  Indeed such a vector is a cellular cycle of top degree of the
  finite covering `E/K` of `X`, which is a compact connected manifold with boundary.
* `Topology.CWComplex.eq_zero_of_forall_sum_basisMatrix_mul_eq_zero_of_finiteIndex`: the same
  for the matrix `Torsion.basisMatrix` in bases made of the cells of the family in a given
  order.
* `Topology.CWComplex.of_sub_one_mem_span_range_det_basisMatrix_top`: if `H_(m+1)(X; ℤ) ≠ 0`,
  the ideal of the maximal minors of `∂` contains `g - 1` for every `g` in `G`.
* `Topology.CWComplex.one_mem_span_range_det_basisMatrix_top`: if `X` has a boundary point, the
  maximal minors of `∂` generate the unit ideal.
-/

open CategoryTheory AlgebraicTopology Set Metric

open scoped Manifold

universe u v w

namespace Topology.CWComplex

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [CWComplex (univ : Set X)] {p : C(E, X)} {G : Type w} [CommGroup G] [MulAction G E]
  [ContinuousConstSMul G E]

/-- **Vectors killed by the top differential of a finite quotient covering.**  Let `X` be a
compact Hausdorff space modelled on the closed half space of `ℝ^(m+1)`, with a CW structure,
`p : E → X` a regular covering with commutative group `G` and `E` path connected, and `∂` the
matrix over `ℤ[G]` of the differential `C_(m+1)(E) → C_m(E)` in the bases of the cells of a
fundamental family.  Let `K` be a subgroup of finite index of `G`, `R` a commutative ring, and
`v` a vector over `R[G/K]` which is killed by the image of `∂` under the ring homomorphism
`ℤ[G] → R[G/K]`.  If the coefficient of one entry of `v` at one element of `G/K` is zero, then
`v = 0`; and if the boundary of `X` is not empty, then `v = 0`. -/
theorem eq_zero_of_forall_sum_mul_eq_zero_of_finiteIndex [PathConnectedSpace E]
    (hp : IsQuotientCoveringMap p G) (f : FundamentalFamily p) (m : ℕ)
    [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [Fintype (cell (univ : Set X) (m + 1))]
    (b₁ : Module.Basis (cell (univ : Set X) (m + 1)) (MonoidAlgebra ℤ G)
      ((coveringCellularChainComplex hp).X (m + 1)))
    (hb₁ : ∀ i, b₁ i = RelCWComplex.equivariantCellClass ℤ (univ : Set X) G
      (fun g _ => hp.map_smul g) (m + 1) (f.lift (m + 1) i))
    (b₀ : Module.Basis (cell (univ : Set X) m) (MonoidAlgebra ℤ G)
      ((coveringCellularChainComplex hp).X m))
    (hb₀ : ∀ i, b₀ i = RelCWComplex.equivariantCellClass ℤ (univ : Set X) G
      (fun g _ => hp.map_smul g) m (f.lift m i))
    (K : Subgroup G) [K.FiniteIndex] (R : Type v) [CommRing R]
    (v : cell (univ : Set X) (m + 1) → MonoidAlgebra R (G ⧸ K))
    (hv : ∀ j, ∑ i, MonoidAlgebra.mapRingHom (G ⧸ K) (Int.castRingHom R)
      (MonoidAlgebra.mapDomainRingHom ℤ (QuotientGroup.mk' K)
        (b₀.repr (((coveringCellularChainComplex hp).d (m + 1) m).hom (b₁ i)) j)) * v i = 0) :
    (∀ (i₀ : cell (univ : Set X) (m + 1)) (g₀ : G ⧸ K), (v i₀).coeff g₀ = 0 → v = 0) ∧
      (((𝓡∂ (m + 1)).boundary X).Nonempty → v = 0) := by
  -- the finite covering `E/K → X` with group `G/K`
  obtain ⟨Y, tY, aY, r, q, hq, hqr, hr, hrsurj⟩ :=
    hp.exists_quotient_of_surjective (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K)
  have := hq.toContinuousConstSMul
  have : _root_.Finite (G ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
  have : T2Space Y := hq.isCoveringMap.t2Space
  have : CompactSpace Y := hq.compactSpace_of_finite
  have : PathConnectedSpace Y := hrsurj.pathConnectedSpace r.continuous
  let q' : C(Y, X) := ⟨q, hq.continuous⟩
  have hq' : IsQuotientCoveringMap q' (G ⧸ K) := hq
  -- the images of the cells of the family, and the bases they give
  let f' : FundamentalFamily q' :=
    .mk hq.isCoveringMap (fun n i => r.comp (f.lift n i)) fun n i x => by
      rw [ContinuousMap.comp_apply]
      exact (hqr _).trans (f.apply_lift n i x)
  obtain ⟨b₁', hb₁'⟩ :=
    RelCWComplex.exists_basis_equivariantCellularComplex R hq' f' (m + 1)
  obtain ⟨b₀', hb₀'⟩ := RelCWComplex.exists_basis_equivariantCellularComplex R hq' f' m
  have hmat := repr_d_eq_map_repr_d R hp hq' (QuotientGroup.mk' K) r hqr hr f f'
    (fun _ _ _ => rfl) m b₁ hb₁ b₀ hb₀ b₁' hb₁' b₀' hb₀'
  have hv' : ∀ j, ∑ i, v i * b₀'.repr
      (((RelCWComplex.equivariantCellularComplex R (univ : Set X) (G ⧸ K)
        fun g _ => hq'.map_smul g).d (m + 1) m).hom (b₁' i)) j = 0 := by
    intro j
    rw [← hv j]
    exact Finset.sum_congr rfl fun i _ => by rw [hmat i j, mul_comm]
  -- `E/K` is a compact connected manifold with boundary, without cells above the dimension
  have htop : ∀ k, m + 2 ≤ k → IsEmpty (cell (univ : Set X) k) := fun k hk =>
    isEmpty_cell_of_lt_of_chartedSpace_halfSpace k hk
  have hY : ∀ y : Y, ∃ (U : Set Y) (φ : U → EuclideanHalfSpace (m + 1)),
      IsOpen U ∧ y ∈ U ∧ Topology.IsOpenEmbedding φ := fun y => by
    obtain ⟨U, hU, hyU, hemb⟩ :=
      hq.isCoveringMap.exists_isOpenEmbedding_chartAt (EuclideanHalfSpace (m + 1)) y
    exact ⟨U, _, hU, hyU, hemb⟩
  refine ⟨fun i₀ g₀ h0 => ?_, fun hbd => ?_⟩
  · exact RelCWComplex.eq_zero_of_coeff_eq_zero_of_detection R hq' f' m htop b₁' b₀' hb₁' i₀ g₀
      (fun ζ hζ => eq_zero_of_fromAbsolute_compl_singleton_eq_zero R hY _ ζ hζ) v hv' h0
  · exact RelCWComplex.eq_zero_of_sum_mul_eq_zero_of_subsingleton R hq' f' m htop b₁' b₀'
      (subsingleton_homology_univ_of_boundary_point R hY
        (hq.isCoveringMap.exists_isOpenEmbedding_halfSpace_boundary hq.surjective hbd)) v hv'

variable {N : ℕ → ℕ}

/-- The same statement for the matrix `∂` of the differential `C_(m+1)(E) → C_m(E)` in bases
made of the cells of a fundamental family in a given order: a vector over `R[G/K]` killed by
the image of `∂` is zero if one coefficient of one of its entries is zero, or if the boundary
of `X` is not empty. -/
theorem eq_zero_of_forall_sum_basisMatrix_mul_eq_zero_of_finiteIndex [PathConnectedSpace E]
    (hp : IsQuotientCoveringMap p G) (f : FundamentalFamily p)
    (ord : ∀ n, Fin (N n) ≃ cell (univ : Set X) n)
    (b : ∀ n, Module.Basis (Fin (N n)) (MonoidAlgebra ℤ G)
      ((coveringCellularChainComplex hp).X n))
    (hb : ∀ n j, b n j = RelCWComplex.equivariantCellClass ℤ (univ : Set X) G
      (fun g _ => hp.map_smul g) n (f.lift n (ord n j)))
    (m : ℕ) [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
    (K : Subgroup G) [K.FiniteIndex] (R : Type v) [CommRing R]
    (v : Fin (N (m + 1)) → MonoidAlgebra R (G ⧸ K))
    (hv : ∀ j, ∑ i, MonoidAlgebra.mapRingHom (G ⧸ K) (Int.castRingHom R)
      (MonoidAlgebra.mapDomainRingHom ℤ (QuotientGroup.mk' K)
        (Torsion.basisMatrix (coveringCellularChainComplex hp) b m j i)) * v i = 0) :
    (∀ (i₀ : Fin (N (m + 1))) (g₀ : G ⧸ K), (v i₀).coeff g₀ = 0 → v = 0) ∧
      (((𝓡∂ (m + 1)).boundary X).Nonempty → v = 0) := by
  let _ : Fintype (cell (univ : Set X) (m + 1)) := Fintype.ofEquiv _ (ord (m + 1))
  have hbc : ∀ k i, (b k).reindex (ord k) i = RelCWComplex.equivariantCellClass ℤ (univ : Set X)
      G (fun g _ => hp.map_smul g) k (f.lift k i) := fun k i => by
    rw [Module.Basis.reindex_apply, hb, Equiv.apply_symm_apply]
  have key := eq_zero_of_forall_sum_mul_eq_zero_of_finiteIndex hp f m
    ((b (m + 1)).reindex (ord (m + 1))) (hbc (m + 1)) ((b m).reindex (ord m)) (hbc m) K R
    (v ∘ (ord (m + 1)).symm) (fun j => by
      rw [← hv ((ord m).symm j), ← Equiv.sum_comp (ord (m + 1))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Module.Basis.repr_reindex_apply, Module.Basis.reindex_apply, Function.comp_apply,
        Equiv.symm_apply_apply, Torsion.basisMatrix, LinearMap.toMatrix_apply])
  have hback : v ∘ (ord (m + 1)).symm = 0 → v = 0 := fun h => by
    funext i
    have h1 := congrFun h (ord (m + 1) i)
    rwa [Function.comp_apply, Equiv.symm_apply_apply] at h1
  refine ⟨fun i₀ g₀ h0 => hback (key.1 (ord (m + 1) i₀) g₀ ?_), fun hbd => hback (key.2 hbd)⟩
  rwa [Function.comp_apply, Equiv.symm_apply_apply]

variable [Group.FG G]

/-- **The augmentation ideal lies in the ideal of maximal minors of the top differential.**
Let `X` be a compact Hausdorff space modelled on the closed half space of `ℝ^(m+1)`, with a CW
structure, whose integral homology in degree `m + 1` is not zero: a closed orientable manifold,
for instance.  Let `p : E → X` be a regular covering with a finitely generated commutative
group `G` and `E` path connected, and `∂` the matrix over `ℤ[G]` of the differential
`C_(m+1)(E) → C_m(E)` in bases made of the cells of a fundamental family.  Then for every `g`
in `G` the element `g - 1` of the group ring lies in the ideal generated by the maximal minors
of `∂`: the determinants of the square matrices made of as many rows of `∂` as `∂` has
columns. -/
theorem of_sub_one_mem_span_range_det_basisMatrix_top [PathConnectedSpace E]
    (hp : IsQuotientCoveringMap p G) (f : FundamentalFamily p)
    (ord : ∀ n, Fin (N n) ≃ cell (univ : Set X) n)
    (b : ∀ n, Module.Basis (Fin (N n)) (MonoidAlgebra ℤ G)
      ((coveringCellularChainComplex hp).X n))
    (hb : ∀ n j, b n j = RelCWComplex.equivariantCellClass ℤ (univ : Set X) G
      (fun g _ => hp.map_smul g) n (f.lift n (ord n j)))
    (m : ℕ) [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
    (hH : Nontrivial ((singularChainComplexB ℤ X).homology (m + 1))) (g : G) :
    MonoidAlgebra.of ℤ G g - 1 ∈ Ideal.span (Set.range fun s : Fin (N (m + 1)) → Fin (N m) =>
      ((Torsion.basisMatrix (coveringCellularChainComplex hp) b m).submatrix s id).det) := by
  classical
  have : RelCWComplex.FiniteDimensional (univ : Set X) :=
    ⟨Filter.eventually_atTop.2 ⟨m + 2, fun n hn =>
      isEmpty_cell_of_lt_of_chartedSpace_halfSpace n hn⟩⟩
  let _ : Fintype (cell (univ : Set X) (m + 1)) := Fintype.ofEquiv _ (ord (m + 1))
  have hbc : ∀ k i, (b k).reindex (ord k) i = RelCWComplex.equivariantCellClass ℤ (univ : Set X)
      G (fun g _ => hp.map_smul g) k (f.lift k i) := fun k i => by
    rw [Module.Basis.reindex_apply, hb, Equiv.apply_symm_apply]
  -- the augmentation, and an integral vector killed by the augmented matrix
  let ε : MonoidAlgebra ℤ G →+* ℤ := (MonoidAlgebra.lift ℤ ℤ G 1 : MonoidAlgebra ℤ G →ₐ[ℤ] ℤ)
  have hε : ∀ g, ε (MonoidAlgebra.of ℤ G g) = 1 := fun g => by simp [ε]
  obtain ⟨w, hw, hw'⟩ := exists_ne_zero_forall_sum_mul_eq_zero_of_nontrivial_homology hp f m
    (fun k => (b k).reindex (ord k)) hbc ε hε hH
  obtain ⟨c₀, -⟩ : ∃ c, w c ≠ 0 := by
    by_contra h
    exact hw (funext fun c => not_not.1 fun hc => h ⟨c, hc⟩)
  refine GroupRing.of_sub_one_mem_span_range_det_submatrix _ ((ord (m + 1)).symm c₀)
    (fun K hK q _ v hv hv0 =>
      (eq_zero_of_forall_sum_basisMatrix_mul_eq_zero_of_finiteIndex hp f ord b hb m K (ZMod q) v
        hv).1 _ 1 hv0)
    ε hε (w ∘ ord (m + 1)) (fun h => hw ?_) (fun j => ?_) g
  · funext c
    have h1 := congrFun h ((ord (m + 1)).symm c)
    rwa [Function.comp_apply, Equiv.apply_symm_apply] at h1
  · rw [← hw' (ord m j), ← Equiv.sum_comp (ord (m + 1))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Module.Basis.repr_reindex_apply, Module.Basis.reindex_apply, Function.comp_apply,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, Torsion.basisMatrix,
      LinearMap.toMatrix_apply]

/-- **The maximal minors of the top differential generate the unit ideal when there is a
boundary.**  Let `X` be a compact Hausdorff space modelled on the closed half space of
`ℝ^(m+1)`, with a CW structure, whose boundary is not empty.  Let `p : E → X` be a regular
covering with a finitely generated commutative group `G` and `E` path connected, and `∂` the
matrix over `ℤ[G]` of the differential `C_(m+1)(E) → C_m(E)` in bases made of the cells of a
fundamental family.  Then the maximal minors of `∂`, the determinants of the square matrices
made of as many rows of `∂` as `∂` has columns, generate the unit ideal of `ℤ[G]`. -/
theorem one_mem_span_range_det_basisMatrix_top [PathConnectedSpace E]
    (hp : IsQuotientCoveringMap p G) (f : FundamentalFamily p)
    (ord : ∀ n, Fin (N n) ≃ cell (univ : Set X) n)
    (b : ∀ n, Module.Basis (Fin (N n)) (MonoidAlgebra ℤ G)
      ((coveringCellularChainComplex hp).X n))
    (hb : ∀ n j, b n j = RelCWComplex.equivariantCellClass ℤ (univ : Set X) G
      (fun g _ => hp.map_smul g) n (f.lift n (ord n j)))
    (m : ℕ) [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
    (hbd : ((𝓡∂ (m + 1)).boundary X).Nonempty) :
    (1 : MonoidAlgebra ℤ G) ∈ Ideal.span (Set.range fun s : Fin (N (m + 1)) → Fin (N m) =>
      ((Torsion.basisMatrix (coveringCellularChainComplex hp) b m).submatrix s id).det) := by
  classical
  exact GroupRing.one_mem_span_range_det_submatrix _ fun K hK q _ v hv =>
    (eq_zero_of_forall_sum_basisMatrix_mul_eq_zero_of_finiteIndex hp f ord b hb m K (ZMod q) v
      hv).2 hbd

end Topology.CWComplex
