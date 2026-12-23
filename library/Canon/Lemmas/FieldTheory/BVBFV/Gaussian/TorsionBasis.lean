/-
The determinant of the Gaussian integral as a change of basis.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Bases

/-!
# The torsion basis of the fibre

For a differential `D` with `b (D x, y) = Q (x, y)` and a basis `e` of a nondegenerate Lagrangian
the vectors `Φ u`, `e` and `D e` form a basis: the one of the torsion of the acyclic complex in
the fibre.  Its change from an adapted basis is the matrix `q` of `Q` in the degrees of the dual
family, so the half-density carries exactly the determinant of the Gaussian integral.

## Main results

* `BVBFV.IsAdapted.exists_opposite_degree`
* `BVBFV.IsAdapted.exists_torsionBasis`
-/

open Module Matrix

noncomputable section

namespace BVBFV

variable {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  {V₀ : ℤ → Type} [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)]
  {b Q : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {Φ : ∀ g, V₀ g →ₗ[ℝ] V g}
  {L : ∀ g, Submodule ℝ (V g)} {m : ℕ} {u : GradedBasis V₀} {e f : Fin m → Σ g, V g}
  {v : GradedBasis V}

/-- An invertible matrix pairing only opposite degrees pairs the coordinates off by opposite
degrees. -/
theorem exists_opposite_degree (deg : Fin m → ℤ) {q : Matrix (Fin m) (Fin m) ℝ}
    (hdet : q.det ≠ 0) (hq : ∀ r s, q r s ≠ 0 → deg r + deg s = 0) :
    ∃ σ : Fin m ≃ Fin m, ∀ r, deg (σ r) = -deg r := by
  have h1 : q * q⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet.isUnit
  have h2 : q⁻¹ * q = 1 := Matrix.nonsing_inv_mul _ hdet.isUnit
  have hcard : ∀ k : ℤ, Fintype.card {r // -deg r = k} = Fintype.card {t // deg t = k} := by
    intro k
    refine Nat.cast_injective (R := ℝ) ?_
    calc (Fintype.card {r // -deg r = k} : ℝ)
        = ∑ r, if -deg r = k then (q * q⁻¹) r r else 0 := by
          simp [h1, Fintype.card_subtype, Finset.sum_boole]
      _ = ∑ r, ∑ t, if -deg r = k then q r t * q⁻¹ t r else 0 := by
          simp only [Matrix.mul_apply, Finset.sum_ite_irrel, Finset.sum_const_zero]
      _ = ∑ t, ∑ r, if deg t = k then q⁻¹ t r * q r t else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => ?_
          by_cases ha : q r t = 0
          · simp [ha]
          · rw [show -deg r = deg t by have := hq r t ha; omega, mul_comm]
      _ = ∑ t, if deg t = k then (q⁻¹ * q) t t else 0 := by
          simp only [Matrix.mul_apply, Finset.sum_ite_irrel, Finset.sum_const_zero]
      _ = (Fintype.card {t // deg t = k} : ℝ) := by
          simp [h2, Fintype.card_subtype, Finset.sum_boole]
  exact ⟨Equiv.ofFiberEquiv fun k => Fintype.equivOfCardEq (hcard k),
    fun r => Equiv.ofFiberEquiv_map (f := fun r => -deg r) (g := deg)
      (fun k => Fintype.equivOfCardEq (hcard k)) r⟩

namespace IsAdapted

variable {D : ∀ g k, V g →ₗ[ℝ] V k} (hdeg : ∀ g h, g + h ≠ -1 → b g h = 0)
  (hsymm : ∀ g h x y, b g h x y = b h g y x)
  (hiso : ∀ g h, ∀ x ∈ L g, ∀ y ∈ L h, b g h x y = 0)
  (horth : ∀ g, ∀ x ∈ L g, ∀ h z, b g h x (Φ h z) = 0)
  (hfin : {g | Nontrivial (V g)}.Finite) (hΦ : ∀ g, Function.Injective (Φ g))
  (hD : ∀ g h x y, b (g - 1) h (D g (g - 1) x) y = Q g h x y)
  (hQ : ∀ g h x y, Q g h x y ≠ 0 → g + h = 0)
  (hdet : (Matrix.of fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2).det ≠ 0)

include hdeg hsymm hiso horth hfin hΦ hD hQ hdet in
/-- **The torsion basis**: `Φ u`, `e` and `D e` form a basis, and the factor of a half-density
from an adapted basis to it is the determinant of the Gaussian integral. -/
theorem exists_torsionBasis (h : IsAdapted b Φ L u e f v) :
    ∃ w : GradedBasis V,
      (∀ k x, x ∈ Set.range (w k) ↔ (∃ i, x = Φ k (u k i)) ∨ (∃ r, e r = ⟨k, x⟩) ∨
        ∃ r, (⟨(e r).1 - 1, D (e r).1 ((e r).1 - 1) (e r).2⟩ : Σ g, V g) = ⟨k, x⟩) ∧
      |berezinian v w| ^ (1 / 2 : ℝ) =
        Real.sqrt |((Matrix.of fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2).submatrix
          (fun r : {r // Odd (e r).1} => r.1) (fun r : {r // Odd (e r).1} => r.1)).det| /
        Real.sqrt |((Matrix.of fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2).submatrix
          (fun r : {r // Even (e r).1} => r.1) (fun r : {r // Even (e r).1} => r.1)).det| := by
  classical
  set q : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2
    with hqdef
  set deg : Fin m → ℤ := fun r => (e r).1
  have hq : ∀ r s, q r s ≠ 0 → deg r + deg s = 0 := fun r s hne => hQ _ _ _ _ hne
  obtain ⟨σ, hσ⟩ := exists_opposite_degree deg hdet hq
  set P : Matrix (Fin m) (Fin m) ℝ := q.submatrix σ id with hPdef
  have hP : ∀ r t, P r t ≠ 0 → deg r = deg t := fun r t hne => by
    have := hq _ _ hne
    have := hσ r
    simp only [id_eq] at *
    omega
  set f' : Fin m → Σ g, V g :=
    fun r => ⟨(e (σ r)).1 - 1, D (e (σ r)).1 ((e (σ r)).1 - 1) (e (σ r)).2⟩
  have hf' : ∀ r, (f' r).1 = (f r).1 := fun r => by
    rw [h.degree_dual hdeg]
    show deg (σ r) - 1 = -1 - deg r
    rw [hσ]; ring
  set blk : ℤ → ℝ := fun j => (P.toSquareBlock deg j).det with hblk
  have hblk0 : ∀ j, blk j ≠ 0 := fun j => by
    have htri : P.BlockTriangular deg := fun i i' hii => by
      by_contra hne
      exact (ne_of_gt hii) (hP _ _ hne)
    have hPdet : P.det ≠ 0 := by
      rw [hPdef, ← abs_ne_zero]
      show |(q.submatrix σ (Equiv.refl (Fin m))).det| ≠ 0
      rw [Matrix.abs_det_submatrix_equiv_equiv]
      exact abs_ne_zero.2 hdet
    rw [htri.det, Finset.prod_ne_zero_iff] at hPdet
    by_cases hj : j ∈ Finset.univ.image deg
    · exact hPdet j hj
    · have : IsEmpty {r // deg r = j} :=
        ⟨fun r => hj (Finset.mem_image.2 ⟨r.1, Finset.mem_univ _, r.2⟩)⟩
      simp [hblk, Matrix.det_isEmpty]
  -- one degree
  have key : ∀ k, ∃ wk : Basis (Fin (finrank ℝ (V k))) ℝ (V k),
      Set.range wk = Set.range (adaptedFamily Φ u e f' k) ∧
      |(v k).det wk| = |blk (-1 - k)| := by
    intro k
    obtain ⟨π, hπ⟩ := h.exists_reindex hsymm hiso horth hΦ k
    let τf : {r // (f r).1 = k} ≃ {r // (f' r).1 = k} :=
      Equiv.subtypeEquivRight fun r => by rw [hf']
    let τ := (Equiv.refl (Fin (finrank ℝ (V₀ k)))).sumCongr
      ((Equiv.refl {r // (e r).1 = k}).sumCongr τf)
    set bk := (v k).reindex π with hbk
    set F := adaptedFamily Φ u e f' k ∘ τ with hF
    have hcoord : ∀ (t : {r // (f r).1 = k}) (x : V k),
        bk.repr x (Sum.inr (Sum.inr t)) = b (e t.1).1 k (e t.1).2 x := fun t x => by
      have hlin : bk.coord (Sum.inr (Sum.inr t)) = b (e t.1).1 k (e t.1).2 := bk.ext fun j => by
        rw [Basis.coord_apply, Basis.repr_self, hπ j,
          h.pairing_adaptedFamily hsymm hiso horth]
        rcases j with i | r | r <;> simp [Finsupp.single_apply, Subtype.ext_iff, eq_comm]
      exact LinearMap.congr_fun hlin x
    have h1 : ∀ j, F (Sum.inl j) = bk (Sum.inl j) := fun j => (hπ (Sum.inl j)).symm
    have h2 : ∀ r, F (Sum.inr (Sum.inl r)) = bk (Sum.inr (Sum.inl r)) := fun r =>
      (hπ (Sum.inr (Sum.inl r))).symm
    have hM : bk.toMatrix F = Matrix.fromBlocks 1
        (Matrix.of fun i c => bk.toMatrix F (Sum.inl i) (Sum.inr c)) 0
        (Matrix.fromBlocks 1
          (Matrix.of fun t c => bk.toMatrix F (Sum.inr (Sum.inl t)) (Sum.inr (Sum.inr c))) 0
          (Matrix.of fun t r : {r // (f r).1 = k} => q (σ r.1) t.1)) := by
      ext i j
      rcases i with i | i | i <;> rcases j with j | j | j <;>
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
          Matrix.zero_apply] <;>
        first
          | rfl
          | (rw [Basis.toMatrix_apply]
             first
              | (rw [h1, Basis.repr_self]; simp [Finsupp.single_apply, Matrix.one_apply, eq_comm])
              | (rw [h2, Basis.repr_self]; simp [Finsupp.single_apply, Matrix.one_apply, eq_comm])
              | (rw [hcoord]
                 show b (e i.1).1 k (e i.1).2 (componentMap k (f' j.1).1 (f' j.1).2) = _
                 rw [hsymm, pairing_componentMap (f' j.1) (τf j).2]
                 exact hD _ _ _ _))
    have hdetM : (bk.toMatrix F).det = blk (-1 - k) := by
      rw [hM, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
        Matrix.det_one, one_mul, one_mul, ← Matrix.det_transpose]
      exact Matrix.det_submatrix_equiv_self (Equiv.subtypeEquivRight fun r => by
          rw [h.degree_dual hdeg]
          show -1 - (e r).1 = k ↔ (e r).1 = -1 - k
          omega :
        {r // (f r).1 = k} ≃ {r // deg r = -1 - k}) (P.toSquareBlock deg (-1 - k))
    have hbasis := bk.is_basis_iff_det.2
      (by rw [Basis.det_apply, hdetM]; exact (hblk0 _).isUnit)
    refine ⟨(Basis.mk hbasis.1 hbasis.2.ge).reindex π.symm, ?_, ?_⟩
    · rw [Basis.range_reindex, Basis.coe_mk, hF, EquivLike.range_comp]
    · rw [abs_det_block bk (v k) π π rfl, ← hdetM]
      congr 3
      funext j
      rw [Basis.reindex_apply, Basis.reindex_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
        Basis.coe_mk]
  choose w hwr hwd using key
  refine ⟨w, fun k x => ?_, ?_⟩
  · rw [hwr, mem_range_adaptedFamily]
    refine or_congr_right (or_congr_right ⟨fun ⟨r, hr⟩ => ⟨σ r, hr⟩, fun ⟨r, hr⟩ => ?_⟩)
    refine ⟨σ.symm r, ?_⟩
    show (⟨(e (σ (σ.symm r))).1 - 1, _⟩ : Σ g, V g) = _
    rw [σ.apply_symm_apply]
    exact hr
  set T : Finset ℤ := Finset.univ.image deg
  set S : Finset ℤ := hfin.toFinset ∪ T.image fun j => -1 - j
  have hout : berezinian v w = ∏ k ∈ S, (v k).det (w k) ^ ((k.negOnePow : ℤˣ) : ℤ) := by
    refine finprod_eq_prod_of_mulSupport_subset _ fun k hk => ?_
    by_contra hkS
    refine hk ?_
    have : Subsingleton (V k) := not_nontrivial_iff_subsingleton.1 fun hn => hkS
      (Finset.mem_union_left _ (hfin.mem_toFinset.2 hn))
    have : IsEmpty (Fin (finrank ℝ (V k))) := by
      rw [finrank_zero_of_subsingleton]; infer_instance
    show (v k).det (w k) ^ _ = 1
    rw [Basis.det_apply, Matrix.det_isEmpty, one_zpow]
  have hmem : ∀ r, deg r ∈ T := fun r => Finset.mem_image.2 ⟨r, Finset.mem_univ _, rfl⟩
  have habs : |berezinian v w| = ∏ j ∈ T, |blk j| ^ (-((j.negOnePow : ℤˣ) : ℤ)) := by
    rw [hout, Finset.abs_prod]
    simp only [abs_zpow, hwd]
    rw [← Finset.prod_subset (Finset.subset_union_right) fun k _ hk => ?_,
      Finset.prod_image fun a _ c _ hac => by linarith]
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [show -1 - (-1 - j) = j by ring]
      simp [Int.negOnePow_sub]
    · have : IsEmpty {r // deg r = -1 - k} :=
        ⟨fun r => hk (Finset.mem_image.2 ⟨deg r.1, hmem _, by rw [r.2]; ring⟩)⟩
      simp [hblk, Matrix.det_isEmpty]
  have hblock : ∀ p : ℤ → Prop, ∀ [DecidablePred p], (∀ k, p (-k) ↔ p k) →
      |(q.submatrix (fun r : {r // p (deg r)} => r.1) (fun r : {r // p (deg r)} => r.1)).det| =
        ∏ j ∈ T.filter p, |blk j| := fun p _ hp => by
    rw [← Finset.abs_prod, ← det_submatrix_degree deg p hP hmem]
    let σp : {r // p (deg r)} ≃ {r // p (deg r)} :=
      σ.subtypeEquiv fun r => by rw [hσ, hp]
    exact (Matrix.abs_det_submatrix_equiv_equiv σp (Equiv.refl _) _).symm
  rw [habs, hblock Even fun k => even_neg, hblock Odd fun k => odd_neg, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_div (Finset.prod_nonneg fun j _ => abs_nonneg _)]
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not T Even, div_eq_mul_inv, ← Finset.prod_inv_distrib,
    mul_comm]
  congr 1
  · refine Finset.prod_congr (Finset.filter_congr fun k _ => Int.not_even_iff_odd) fun k hk => ?_
    rw [Int.negOnePow_odd _ (Finset.mem_filter.1 hk).2]
    simp
  · exact Finset.prod_congr rfl fun k hk => by
      rw [Int.negOnePow_even _ (Finset.mem_filter.1 hk).2]
      simp

end IsAdapted

end BVBFV
