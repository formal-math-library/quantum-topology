/-
Triangulations of products with the interval.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.IsoOrientation
import Canon.Lemmas.DefectTQFT.SmoothBord.OpenSimplex
import Canon.Lemmas.OrientedStratified.ProductCoordinates

/-!
# Triangulations of products with the interval

A complex that is the product of a labelled complex `M` with the interval triangulates the cylinder
on every stratified manifold with labels that `M` triangulates.

## Main results

* `DefectTQFT.StratifiedComplex.IsProduct.exists_affine`: coordinates in top simplices.
* `DefectTQFT.StratifiedComplex.IsProduct.exists_isLabelledTriangulation`
-/

open SignedModel OrientedStratified
open scoped Matrix

universe u v

namespace DefectTQFT.StratifiedComplex.IsProduct

variable {n c j : ℕ} {L : Fin (n + 1) → Type v} {M : StratifiedComplex L (c + 1)}
  {W : StratifiedComplex L c} {i o : ℕ → ℕ} {g : ℕ → (ℕ → ℝ) × ℝ} {a b : ℝ}

theorem vertex_fst_mem (h : IsProduct M W i o g a b) {p : ℕ} (hp : p ∈ W.vertices) :
    (g p).1 ∈ M.points := by
  let x : W.Space := ⟨Pi.single p 1, mem_points_of_mem_faces (s := {p}) hp
    (fun v => by by_cases hv : v = p <;> simp [hv])
    (fun v hv => Pi.single_eq_of_ne (Finset.notMem_singleton.1 hv) _) (by simp)⟩
  have hx : evalAt W g x = g p := by
    rw [evalAt, Finset.sum_eq_single_of_mem p (mem_vertexFinset.2 hp) fun q _ hq => by
      simp [x, Pi.single_eq_of_ne hq]]
    simp [x]
  exact hx ▸ (h.range_eq.subset (Set.mem_range_self x)).1

/-- The points inside a top simplex of a product lie over those inside a top simplex `u` of `M`, and
the coordinates of their projection and their height determine their coordinates by an affine map
whose determinant has the sign that the orientations ask for. -/
theorem exists_affine (h : IsProduct M W i o g a b) {s : Finset ℕ} (hs : s.card = j + 1 + 1)
    (hT : W.IsTop s) : ∃ (u : Finset ℕ) (hu : u.card = j + 1), M.IsTop u ∧
      ∃ A : (Fin (j + 1) → ℝ) → Fin (j + 1) → ℝ,
        (∀ v, HasLocalDegree (M.orient u * W.orient s) A v) ∧
        ∀ x : W.Space, W.support x.1 = s → M.support (evalAt W g x).1 = u ∧
          simplexCoords hs x.1 =
            A (snocEquiv j (simplexCoords hu (evalAt W g x).1, (evalAt W g x).2)) := by
  obtain ⟨u, hu, hgu, hpos⟩ := h.frame_pos s (j + 1) hs hT
  have hdet : (productFrame g s hs u hu).det ≠ 0 := fun h0 => by simp [h0] at hpos
  have huT := h.isTop_of_frame hs hT hu hgu hdet
  have hsF := hT.mem_faces
  set P := productFrame g s hs u hu
  have hPl (r l) : P r l.castSucc = (g (s.orderEmbOfFin hs r)).1 (u.orderEmbOfFin hu l) := by
    simp [P, productFrame]
  have hPh (r) : P r (Fin.last _) = (g (s.orderEmbOfFin hs r)).2 := by simp [P, productFrame]
  have hgM (r) : (g (s.orderEmbOfFin hs r)).1 ∈ M.points :=
    h.vertex_fst_mem (mem_vertices_of_mem hsF (Finset.orderEmbOfFin_mem s hs r))
  have hrow (r) : ∑ l, P r (Fin.castSucc l) = 1 := by
    rw [← sum_eq_one M ⟨_, hgM r⟩ (subset_vertexFinset huT.mem_faces) (s := u) fun v hv =>
      by_contra fun h' => (mem_support.1 hv).2 (hgu _ (Finset.orderEmbOfFin_mem s hs r) v h'),
      ← Finset.sum_orderEmbOfFin hu]
    exact Finset.sum_congr rfl fun l _ => hPl r l
  let Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ := Matrix.of fun a b => P a.succ b.succ - P 0 b.succ
  have hPQ : P.det = Q.det := by
    have h1 (r) : ∑ l, P.updateCol 0 (fun k => P k 0 + (-1 : ℝ) • P k (Fin.last _)) r l = 1 := by
      have h2 := hrow r
      rw [Fin.sum_univ_succ] at h2
      rw [Fin.sum_univ_succ, Matrix.updateCol_self, Finset.sum_congr rfl fun l _ =>
        Matrix.updateCol_ne (Fin.succ_ne_zero l), Fin.sum_univ_castSucc]
      simp only [Fin.succ_last, Fin.succ_castSucc, Fin.castSucc_zero, smul_eq_mul] at h2 ⊢
      linarith
    rw [← P.det_updateCol_add_smul_self (Fin.last_pos.ne : (0 : Fin (j + 2)) ≠ Fin.last _) (-1),
      det_eq_det_sub h1]
    congr 1
  have hQ : Q.det ≠ 0 := hPQ ▸ hdet
  have hσ : 0 < sign (M.orient u * W.orient s) * Qᵀ⁻¹.det := by
    rw [Matrix.det_nonsing_inv, Matrix.det_transpose, Ring.inverse_eq_inv',
      SignedModel.sign_mul]
    rw [hPQ] at hpos
    have := div_pos hpos (mul_self_pos.2 hQ)
    rwa [mul_div_assoc, div_mul_cancel_right₀ hQ] at this
  refine ⟨u, hu, huT, _, hasLocalDegree_affine hσ (-(Qᵀ⁻¹.mulVec fun b => P 0 b.succ)),
    fun x hx => ?_⟩
  have hx1 := (Finset.sum_orderEmbOfFin hs x.1).trans
    (sum_eq_one W x (subset_vertexFinset hsF) hx.le)
  have hev := (evalAt_eq_sum W g x (subset_vertexFinset hsF) hx.le).trans
    (Finset.sum_orderEmbOfFin hs fun p => x.1 p • g p).symm
  have hval (l) : (evalAt W g x).1 (u.orderEmbOfFin hu l) =
      ∑ r, x.1 (s.orderEmbOfFin hs r) * P r l.castSucc := by
    simp only [hPl, hev, Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
  constructor
  · ext v
    rw [← ne_zero_iff_mem_support ⟨_, (h.range_eq.subset (Set.mem_range_self x)).1⟩]
    refine ⟨fun hv => by_contra fun hvu => hv ?_, fun hv h0 => ?_⟩
    · show (evalAt W g x).1 v = 0
      rw [hev, Prod.fst_sum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun r _ => mul_eq_zero_of_right _
        (hgu _ (Finset.orderEmbOfFin_mem s hs r) v hvu)
    · obtain ⟨l, rfl⟩ := (Finset.range_orderEmbOfFin u hu).ge hv
      refine hdet (Matrix.det_eq_zero_of_column_eq_zero l.castSucc fun r => ?_)
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => mul_nonneg (x.2.1 _)
        ((hPl r l).symm ▸ (hgM r).1 _)).1 ((hval l).symm.trans h0) r (Finset.mem_univ r)
      exact (mul_eq_zero.1 h1).resolve_left ((ne_zero_iff_mem_support x _).2
        (hx.symm ▸ Finset.orderEmbOfFin_mem s hs r))
  · have h1 : snocEquiv j (simplexCoords hu (evalAt W g x).1, (evalAt W g x).2) =
        Qᵀ.mulVec (simplexCoords hs x.1) + fun b => P 0 b.succ := by
      have h2 (b : Fin (j + 1)) : snocEquiv j (simplexCoords hu (evalAt W g x).1,
          (evalAt W g x).2) b = ∑ r, x.1 (s.orderEmbOfFin hs r) * P r b.succ := by
        rw [snocEquiv_apply]
        refine Fin.lastCases ?_ (fun l => ?_) b
        · simp only [Fin.snoc_last, Fin.succ_last, hPh, hev, Prod.snd_sum, Prod.smul_snd,
            smul_eq_mul]
        · rw [Fin.snoc_castSucc, Fin.succ_castSucc]
          exact hval l.succ
      ext b
      rw [Fin.sum_univ_succ] at hx1
      rw [h2, Fin.sum_univ_succ, eq_sub_of_add_eq hx1]
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Q, sub_mul, Finset.sum_sub_distrib, simplexCoords, ← Finset.mul_sum, mul_comm (x.1 _)]
      ring
    rw [h1, Matrix.mulVec_add, add_assoc, add_neg_cancel, add_zero, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (by simpa using hQ), Matrix.one_mulVec]

/-- The realisation of a product of `M` with an interval is the product of the spaces. -/
noncomputable def toHomeomorph (h : IsProduct M W i o g a b) :
    W.Space ≃ₜ M.Space × Set.Icc a b :=
  have hE (x : W.Space) : evalAt W g x ∈ M.points ×ˢ Set.Icc a b :=
    h.range_eq.subset (Set.mem_range_self x)
  have hc : Continuous (evalAt W g) := continuous_finsetSum _ fun v _ =>
    ((continuous_apply v).comp continuous_subtype_val).smul continuous_const
  let E (x : W.Space) : M.Space × Set.Icc a b := (⟨_, (hE x).1⟩, ⟨_, (hE x).2⟩)
  have hEb : Function.Bijective E := by
    refine ⟨fun x y hxy => h.injective (Prod.ext ?_ ?_), fun y => ?_⟩
    · exact congrArg (fun z => z.1.1) hxy
    · exact congrArg (fun z => (z.2 : ℝ)) hxy
    · obtain ⟨x, hx⟩ := h.range_eq.symm.subset (Set.mk_mem_prod y.1.2 y.2.2)
      exact ⟨x, Prod.ext (Subtype.ext (congrArg Prod.fst hx)) (Subtype.ext (congrArg Prod.snd hx))⟩
  (((continuous_fst.comp hc).subtype_mk _).prodMk
    ((continuous_snd.comp hc).subtype_mk _)).homeoOfEquivCompactToT2 (f := .ofBijective E hEb)

theorem evalAt_toHomeomorph_symm (h : IsProduct M W i o g a b) (y : M.Space × Set.Icc a b) :
    evalAt W g (h.toHomeomorph.symm y) = (y.1.1, (y.2 : ℝ)) :=
  congrArg (fun z : M.Space × Set.Icc a b => (z.1.1, (z.2 : ℝ))) (h.toHomeomorph.apply_symm_apply y)

/-- A product of a complex `M` with the interval triangulates the cylinder on a manifold that `M`
triangulates, the ends corresponding. -/
theorem exists_isLabelledTriangulation (h : IsProduct M W i o g 0 1) {d : ℕ} {X : Mfd.{u} d}
    {k : X.carrier → Σ i, L i} {a : M.Space ≃ₜ X.carrier}
    (ha : M.IsLabelledTriangulation X.strat k a) : ∃ φ : W.Space ≃ₜ X.carrier × unitInterval,
      W.IsLabelledTriangulation (Cylinder.strat X) (fun p => k p.1) φ ∧
        (∀ x, (φ.symm (a x, 0)).1 = markPoint i M.vertexFinset x.1) ∧
          ∀ x, (φ.symm (a x, 1)).1 = markPoint o M.vertexFinset x.1 := by
  have hE (x : W.Space) : evalAt W g x ∈ M.points ×ˢ Set.Icc 0 1 :=
    h.range_eq.subset (Set.mem_range_self x)
  let φ : W.Space ≃ₜ X.carrier × unitInterval := h.toHomeomorph.trans (a.prodCongr (.refl _))
  have hφ (y : X.carrier × unitInterval) :
      evalAt W g (φ.symm y) = ((a.symm y.1).1, (y.2 : ℝ)) := h.evalAt_toHomeomorph_symm _
  have hlab (x : W.Space) : W.labelAt x = M.labelAt ⟨(evalAt W g x).1, (hE x).1⟩ :=
    h.labelAt_eq x _ rfl
  refine ⟨φ, ⟨fun x => (hlab x).trans (ha.labelAt_eq _), fun {j s} hs hT x hx => ?_⟩,
    fun x => ?_, fun x => ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ l, j = l + 1 := by
      obtain ⟨u, hu, hgu, hpos⟩ := h.frame_pos s j hs hT
      refine Nat.exists_eq_succ_of_ne_zero fun hj => ?_
      have := (nonempty_of_mem_faces (h.isTop_of_frame hs hT hu hgu fun h0 => by
        simp [h0] at hpos).mem_faces).card_pos
      omega
    obtain ⟨u, hu, huT, A, hA, hAs⟩ := h.exists_affine hs hT
    have hxu := (hAs x hx).1
    have h1 := ha.hasTopCoordinates hu huT (x := ⟨(evalAt W g x).1, (hE x).1⟩) hxu
    have hlt : (evalAt W g x).2 < 1 := by
      refine (hE x).2.2.lt_of_ne fun h1 => ?_
      have h2 : s ⊆ u.image o := fun v hv => by
        have h3 := (ne_zero_iff_mem_support x v).2 (hx.symm ▸ hv)
        rw [apply_of_snd_eq h.right_apply h.exists_right h.right_side x h1] at h3
        obtain ⟨w, hw, hw'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h3
        exact Finset.mem_image.2 ⟨w, hxu ▸ (ne_zero_iff_mem_support ⟨_, (hE x).1⟩ w).1 hw',
          (Finset.mem_filter.1 hw).2⟩
      have := (Finset.card_le_card h2).trans Finset.card_image_le
      omega
    have h2 := (h1.cylinder (s := ⟨(evalAt W g x).2, (hE x).2⟩) hlt).change (hA _)
      (q' := fun y => simplexCoords hs (φ.symm y).1) ?_
    · rwa [← mul_assoc, Int.units_mul_self, one_mul] at h2
    · have hlu (y : W.Space) (hy : M.support (evalAt W g y).1 = u) :
          W.label (W.support y.1) = M.label u := (hlab y).trans (congrArg M.label hy)
      filter_upwards [continuous_fst.continuousAt.eventually (ha.eventually_support_eq hu huT hxu),
        φ.symm.continuous.continuousAt.eventually (eventually_support_subset (φ.symm (φ x)))]
        with y h3 h4 hy
      rw [φ.symm_apply_apply, hx] at h4
      obtain ⟨i, hi, hyi⟩ := (Cylinder.mem_stratum_iff X _ y).1 hy
      obtain rfl : j = i := by omega
      obtain ⟨l, hl, hlc⟩ := hT
      have h5 := W.card_le ((hlu (φ.symm y) (by rw [hφ]; exact h3 hyi)).trans
        ((hlu x hxu).symm.trans (hx ▸ hl)))
      rw [(hAs _ (Finset.eq_of_subset_of_card_le h4 (by omega)).symm).2, hφ]
  · funext p
    rw [apply_of_snd_eq h.left_apply h.exists_left h.left_side _ (by rw [hφ]; rfl), hφ,
      a.symm_apply_apply]
    rfl
  · funext p
    rw [apply_of_snd_eq h.right_apply h.exists_right h.right_side _ (by rw [hφ]; rfl), hφ,
      a.symm_apply_apply]
    rfl

end DefectTQFT.StratifiedComplex.IsProduct
