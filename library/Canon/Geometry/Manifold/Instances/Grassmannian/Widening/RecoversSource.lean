import Canon.Geometry.Manifold.Instances.Grassmannian.Sanity


open Bundle Module Set Topology Manifold
open scoped LinearAlgebra.Projectivization ContDiff InnerProductSpace
noncomputable section
namespace OrientedGrassmannian

theorem topology_eq_coinduced_euclidean (n k : ℕ) :
    (inferInstance : TopologicalSpace (OrientedGrassmannian (EuclideanSpace ℝ (Fin (n + k))) n)) =
      TopologicalSpace.coinduced (Quot.mk _) inferInstance :=
  rfl

theorem mk_eq_mk_iff_euclidean (n k : ℕ)
    (v w : StiefelManifold ℝ (EuclideanSpace ℝ (Fin (n + k))) n) :
    (Quot.mk _ v : OrientedGrassmannian (EuclideanSpace ℝ (Fin (n + k))) n) = Quot.mk _ w ↔
      StiefelManifold.span v = StiefelManifold.span w ∧
        ∃ g : Matrix (Fin n) (Fin n) ℝ, 0 < g.det ∧ ∀ j, w.1 j = ∑ i, g i j • v.1 i := by
  have comp : ∀ (g h : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → EuclideanSpace ℝ (Fin (n + k)))
      (l : Fin n), ∑ j, h j l • ∑ i, g i j • u i = ∑ i, (g * h) i l • u i := by
    intro g h u l
    simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  refine Quot.eq.trans (Equivalence.eqvGen_iff ⟨fun v => ⟨rfl, 1, ?_, fun j => ?_⟩,
    fun {v w} ⟨hs, g, hg, hw⟩ => ⟨hs.symm, g⁻¹, ?_, fun j => ?_⟩,
    fun {v w u} ⟨hs, g, hg, hw⟩ ⟨hs', h, hh, hu⟩ => ⟨hs.trans hs', g * h, ?_, fun j => ?_⟩⟩)
  · simp only [Matrix.det_one, zero_lt_one]
  · simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_pos.2 hg
  · have hw' : w.1 = fun j => ∑ i, g i j • v.1 i := funext hw
    rw [hw', comp, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hg.ne')]
    simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  · rw [Matrix.det_mul]
    exact mul_pos hg hh
  · have hw' : w.1 = fun j => ∑ i, g i j • v.1 i := funext hw
    rw [hu j, hw', comp]

theorem exists_two_points_over (n k : ℕ)
    (X : Grassmannian ℝ (EuclideanSpace ℝ (Fin (n + 1 + k))) (n + 1)) :
    ∃ x y : OrientedGrassmannian (EuclideanSpace ℝ (Fin (n + 1 + k))) (n + 1), x ≠ y ∧
      ∀ z, OrientedGrassmannian.proj z = X ↔ z = x ∨ z = y := by
  have uniq : ∀ (a : StiefelManifold ℝ (EuclideanSpace ℝ (Fin (n + 1 + k))) (n + 1))
      (g h : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
      (∀ j, ∑ i, g i j • a.1 i = ∑ i, h i j • a.1 i) → g = h := by
    intro a g h hgh
    ext i j
    have h0 : ∑ i, (g i j - h i j) • a.1 i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, hgh j, sub_self]
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 a.2 _ h0 i)
  have comp : ∀ (g h : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
      (u : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1 + k))) (l : Fin (n + 1)),
      ∑ j, h j l • ∑ i, g i j • u i = ∑ i, (g * h) i l • u i := by
    intro g h u l
    simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  have one_comb : ∀ (u : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1 + k))) (j : Fin (n + 1)),
      ∑ i, (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j • u i = u j := by
    intro u j
    simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  have hfin : finrank ℝ X.1 = n + 1 := Module.finrank_eq_of_rank_eq X.2
  let b := Module.finBasisOfFinrankEq ℝ X.1 hfin
  let v : StiefelManifold ℝ (EuclideanSpace ℝ (Fin (n + 1 + k))) (n + 1) :=
    ⟨fun i => (b i : EuclideanSpace ℝ (Fin (n + 1 + k))),
      b.linearIndependent.map' X.1.subtype X.1.ker_subtype⟩
  have hvX : StiefelManifold.span v = X := by
    apply Subtype.ext
    change Submodule.span ℝ (range (X.1.subtype ∘ b)) = X.1
    rw [range_comp, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
  let u : Fin (n + 1) → ℝˣ := fun i => if i = 0 then -1 else 1
  have uu : ∀ i, (u i : ℝ) * u i = 1 := by
    intro i
    by_cases hi : i = 0 <;> simp [u, hi]
  have hprod : ∏ i, (u i : ℝ) = -1 := by
    rw [Fin.prod_univ_succ]
    simp [u, Fin.succ_ne_zero]
  let v' : StiefelManifold ℝ (EuclideanSpace ℝ (Fin (n + 1 + k))) (n + 1) :=
    ⟨fun i => (u i : ℝ) • v.1 i, v.2.units_smul u⟩
  have hv'v : ∀ j, v'.1 j = ∑ i, (Matrix.diagonal fun i => (u i : ℝ)) i j • v.1 i := by
    intro j
    simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    rfl
  have hvv' : ∀ j, v.1 j = ∑ i, (Matrix.diagonal fun i => (u i : ℝ)) i j • v'.1 i := by
    intro j
    simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    change v.1 j = (u j : ℝ) • (u j : ℝ) • v.1 j
    rw [smul_smul, uu, one_smul]
  have hspan' : StiefelManifold.span v' = StiefelManifold.span v := by
    apply Subtype.ext
    apply le_antisymm
    · refine Submodule.span_le.2 (range_subset_iff.2 fun j => ?_)
      rw [hv'v j]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
    · refine Submodule.span_le.2 (range_subset_iff.2 fun j => ?_)
      rw [hvv' j]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  refine ⟨Quot.mk _ v, Quot.mk _ v', ?_, ?_⟩
  ·
    intro h
    obtain ⟨-, g, hg, hw⟩ := (mk_eq_mk_iff_euclidean (n + 1) k v v').1 h
    have hgd : g = Matrix.diagonal fun i => (u i : ℝ) :=
      uniq v _ _ fun j => ((hw j).symm.trans (hv'v j))
    rw [hgd, Matrix.det_diagonal, hprod] at hg
    norm_num at hg
  · rintro ⟨w⟩
    constructor
    · intro hw
      change StiefelManifold.span w = X at hw
      have hs : StiefelManifold.span v = StiefelManifold.span w := hvX.trans hw.symm
      have mem : ∀ (a c : StiefelManifold ℝ (EuclideanSpace ℝ (Fin (n + 1 + k))) (n + 1)),
          StiefelManifold.span a = StiefelManifold.span c →
          ∃ g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, ∀ j, c.1 j = ∑ i, g i j • a.1 i := by
        intro a c hac
        have hmem : ∀ j, c.1 j ∈ Submodule.span ℝ (range a.1) := by
          intro j
          rw [show Submodule.span ℝ (range a.1) = Submodule.span ℝ (range c.1) from
            congrArg Subtype.val hac]
          exact Submodule.subset_span (mem_range_self j)
        refine ⟨fun i j => (Basis.span a.2).repr ⟨c.1 j, hmem j⟩ i, fun j => ?_⟩
        have := congrArg Subtype.val ((Basis.span a.2).sum_repr ⟨c.1 j, hmem j⟩)
        simp only [Submodule.coe_sum, Submodule.coe_smul, Basis.span_apply] at this
        exact this.symm
      obtain ⟨g, hg⟩ := mem v w hs
      obtain ⟨h, hh⟩ := mem w v hs.symm
      have hgh : g * h = 1 := by
        refine uniq v _ _ fun j => ?_
        rw [one_comb, ← comp]
        simp only [← hg]
        exact (hh j).symm
      have hdet : g.det * h.det = 1 := by rw [← Matrix.det_mul, hgh, Matrix.det_one]
      rcases lt_or_gt_of_ne (left_ne_zero_of_mul_eq_one hdet) with hneg | hpos
      · right
        refine ((mk_eq_mk_iff_euclidean (n + 1) k v' w).2 ⟨hspan'.trans hs,
          Matrix.of fun i j => (u i : ℝ) * g i j, ?_, fun j => ?_⟩).symm
        · rw [Matrix.det_mul_column, hprod]
          linarith
        · rw [hg j]
          refine Finset.sum_congr rfl fun i _ => ?_
          change g i j • v.1 i = ((u i : ℝ) * g i j) • (u i : ℝ) • v.1 i
          rw [smul_smul, mul_comm, ← mul_assoc, uu, one_mul]
      · left
        exact ((mk_eq_mk_iff_euclidean (n + 1) k v w).2 ⟨hs, g, hpos, hg⟩).symm
    · rintro (h | h)
      · rw [h]
        exact hvX
      · rw [h]
        exact hspan'.trans hvX

theorem continuous_proj_euclidean (n k : ℕ) :
    Continuous (OrientedGrassmannian.proj :
      OrientedGrassmannian (EuclideanSpace ℝ (Fin (n + k))) n →
        Grassmannian ℝ (EuclideanSpace ℝ (Fin (n + k))) n) :=
  continuous_quot_lift _ continuous_coinduced_rng

end OrientedGrassmannian
end
