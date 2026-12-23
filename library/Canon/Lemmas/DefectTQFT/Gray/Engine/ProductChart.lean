/-
Charts of cylinders in shells.
-/
import Canon.Lemmas.DefectTQFT.Gray.Engine.Chart
import Canon.Lemmas.DefectTQFT.Bord.Product
import Canon.Lemmas.DefectTQFT.Gray.PLPush

/-!
# Charts of products with an interval

A complex with a chart in a drawing and a piecewise affine embedding of the product of that
drawing with an interval give a chart of the product complex in the image. The orientation of the
product puts the interval last, so the only condition on the embedding is its behaviour on
vertical prisms.

## Main results

* `DefectTQFT.StratifiedComplex.SpaceChart.exists_product`.
-/

open Set Topology Filter Matrix

noncomputable section

universe u v

namespace DefectTQFT

/-- Rows close to one point of positive coordinates are means with positive weights of any
independent rows having that point as barycentre. -/
theorem exists_prism_weights {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (hA : A.det ≠ 0)
    (hrow : ∀ i, ∑ j : Fin k, A i j.castSucc = 1) (Z : ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (hZ : Continuous Z) (hZrow : ∀ ε i, ∑ j : Fin k, Z ε i j.castSucc = 1)
    (hZ0 : ∀ i, Z 0 i = ∑ l, ((k : ℝ) + 1)⁻¹ • A l) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ W : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ,
      (∀ i, ∑ j, W i j = 1) ∧ (∀ i j, 0 < W i j) ∧ W * A = Z ε := by
  have hinv : IsUnit A.det := Ne.isUnit hA
  set W : ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := fun ε => Z ε * A⁻¹ with hW
  have hWA : ∀ ε, W ε * A = Z ε := fun ε => by
    rw [hW, Matrix.mul_assoc, Matrix.nonsing_inv_mul A hinv, Matrix.mul_one]
  have hsum : ∀ ε i, ∑ j, W ε i j = 1 := fun ε i => by
    have h := hZrow ε i
    rw [← hWA ε] at h
    simp only [Matrix.mul_apply] at h
    rw [Finset.sum_comm] at h
    simpa [← Finset.mul_sum, hrow] using h
  have h0 : ∀ i j, W 0 i j = ((k : ℝ) + 1)⁻¹ := fun i j => by
    have : Z 0 = (Matrix.of fun _ _ : Fin (k + 1) => ((k : ℝ) + 1)⁻¹) * A := by
      ext i j
      simp [hZ0, Matrix.mul_apply, Finset.sum_apply]
    simp only [hW, this, Matrix.mul_assoc, Matrix.mul_nonsing_inv A hinv, Matrix.mul_one,
      Matrix.of_apply]
  have hc : Continuous W := (hZ.matrix_mul continuous_const)
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i j, 0 < W ε i j := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    exact ((continuous_apply j).comp
        ((continuous_apply i).comp hc)).continuousAt.eventually_const_lt
      (by show (0 : ℝ) < W 0 i j; rw [h0]; positivity)
  obtain ⟨ε, ⟨hε, hε1⟩, hεpos⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)))
    (hev.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨ε, hε, hε1, W ε, hsum ε, hεpos, hWA ε⟩

/-- The determinant of the coordinates of a prism is its height times that of its base. -/
theorem det_prism {k : ℕ} (Y : Fin (k + 1) → Fin (k + 1) → ℝ) (t t' : ℝ) :
    (Matrix.of (Fin.snoc (fun l => Fin.snoc (Y l) t) (Fin.snoc (Y 0) t') :
      Fin (k + 2) → Fin (k + 2) → ℝ)).det = (t' - t) * (Matrix.of Y).det := by
  set A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ :=
    Matrix.of (Fin.snoc (fun l => Fin.snoc (Y l) t) (Fin.snoc (Y 0) t'))
  rw [← det_updateRow_add_smul_self A (i := Fin.last (k + 1)) (j := (0 : Fin (k + 1)).castSucc)
    (Fin.castSucc_lt_last _).ne' (-1)]
  have hlast : ∀ j : Fin (k + 2), A.updateRow (Fin.last (k + 1))
      (A (Fin.last (k + 1)) + (-1 : ℝ) • A (0 : Fin (k + 1)).castSucc) (Fin.last (k + 1)) j =
      (Fin.snoc (0 : Fin (k + 1) → ℝ) (t' - t) : Fin (k + 2) → ℝ) j := fun j => by
    cases j using Fin.lastCases <;> simp [A, -Fin.reduceLast, sub_eq_add_neg]
  rw [det_succ_row _ (Fin.last (k + 1)), Fin.sum_univ_castSucc]
  simp only [hlast, Fin.snoc_castSucc, Fin.snoc_last, Pi.zero_apply, mul_zero, zero_mul,
    Finset.sum_const_zero, zero_add, Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow,
    one_mul]
  congr 2
  ext i j
  simp [A, Fin.succAbove_last, (Fin.castSucc_lt_last i).ne]

/-- A simplex shrunk towards a point of barycentric sum one has positive volume. -/
theorem det_shrunk {k : ℕ} (c : Fin (k + 1) → ℝ) (hc : ∑ j, c j = 1) (ε : ℝ) :
    (Matrix.of fun l j : Fin (k + 1) => (1 - ε) * c j + ε * if j = l then 1 else 0).det =
      ε ^ k := by
  rw [det_eq_det_differences _ fun i => by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hc]]
  rw [show (Matrix.of fun i j : Fin k => _ - _) = ε • (1 : Matrix (Fin k) (Fin k) ℝ) from ?_,
    det_smul, det_one]
  · simp
  · ext i j
    simp [Matrix.one_apply, eq_comm, Fin.succ_ne_zero]

namespace StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {ι κ : Type*} {M : StratifiedComplex L (c + 1)}
  {W : StratifiedComplex L c} {i o : ℕ → ℕ} {g : ℕ → (ℕ → ℝ) × ℝ} {a b : ℝ}

/-- Inside any tuple spanning a top simplex of a product lies a small prism over a tuple spanning
a top simplex of the base. -/
theorem exists_prism (h : IsProduct M W i o g a b) {s : Finset ℕ} {σ : Σ i, L i} {k : ℕ}
    (hs : s.card = k + 2) (hsT : W.IsTop s) (hσ : W.label s = some σ) (q : Fin (k + 2) → W.Space)
    (hqs : ∀ l, W.support (q l).1 = s) (hq0 : frameDet s hs (fun l => (q l).1) ≠ 0) :
    ∃ (u : Finset ℕ) (hu : u.card = k + 1) (z : Fin (k + 2) → W.Space)
      (y : Fin (k + 1) → M.Space) (t t' : ℝ) (V : Fin (k + 2) → Fin (k + 2) → ℝ),
      (∀ l, ∑ m, V l m = 1) ∧ (∀ l m, 0 < V l m) ∧ (∀ l, (z l).1 = ∑ m, V l m • (q m).1) ∧
      M.IsTop u ∧ M.label u = some σ ∧ (∀ l, M.support (y l).1 = u) ∧
      (∀ l, evalAt W g (z l.castSucc) = ((y l).1, t)) ∧
      evalAt W g (z (Fin.last _)) = ((y 0).1, t') ∧ t < t' ∧
      frameDet u hu (fun l => (y l).1) ≠ 0 ∧
      0 < ((M.orient u : ℤ) : ℝ) * frameDet u hu (fun l => (y l).1) *
        (((W.orient s : ℤ) : ℝ) * frameDet s hs (fun l => (z l).1)) := by
  classical
  have hsF : s ∈ W.faces := mem_faces.2 (by rw [hσ]; rfl)
  obtain ⟨u, hu, hgu, hframe⟩ := h.frame_pos s (k + 1) hs hsT
  let co : W.Space → Fin (k + 2) → ℝ := fun x =>
    Fin.snoc (fun j => (evalAt W g x).1 (u.orderEmbOfFin hu j)) (evalAt W g x).2
  have hev : ∀ x : W.Space, W.support x.1 ⊆ s →
      evalAt W g x = ∑ j, x.1 (s.orderEmbOfFin hs j) • g (s.orderEmbOfFin hs j) := fun x hx => by
    rw [evalAt_eq_sum W g x (subset_vertexFinset hsF) hx]
    conv_lhs => rw [← Finset.map_orderEmbOfFin_univ s hs, Finset.sum_map]
    rfl
  have hco : ∀ x : Fin (k + 2) → W.Space, (∀ l, W.support (x l).1 ⊆ s) →
      (Matrix.of fun l => co (x l)).det =
        frameDet s hs (fun l => (x l).1) * (productFrame g s hs u hu).det := fun x hx => by
    simp only [frameDet, ← Matrix.det_mul]
    congr 1
    ext l j
    simp only [co, Matrix.of_apply, Matrix.mul_apply, productFrame, hev _ (hx l)]
    cases j using Fin.lastCases with
    | last => simp [Prod.snd_sum]
    | cast j => simp [Prod.fst_sum, Finset.sum_apply]
  have hfst0 : ∀ x : W.Space, W.support x.1 ⊆ s → ∀ v ∉ u, (evalAt W g x).1 v = 0 :=
    fun x hx v hv => by
      rw [hev x hx, Prod.fst_sum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun j _ => by
        simp [hgu _ (Finset.orderEmbOfFin_mem s hs j) v hv]
  have hmem : ∀ x : W.Space, (evalAt W g x).1 ∈ M.points := fun x => by
    have : evalAt W g x ∈ range (evalAt W g) := mem_range_self x
    rw [h.range_eq] at this
    exact this.1
  let π : W.Space → M.Space := fun x => ⟨_, hmem x⟩
  have hone : ∀ x : W.Space, W.support x.1 ⊆ s →
      ∑ j : Fin (k + 1), (evalAt W g x).1 (u.orderEmbOfFin hu j) = 1 := fun x hx => by
    refine Eq.trans ?_ (hmem x).2.2.2
    refine Eq.trans (Eq.trans (Finset.sum_map Finset.univ (u.orderEmbOfFin hu).toEmbedding
      fun v => (evalAt W g x).1 v).symm (by rw [Finset.map_orderEmbOfFin_univ])) ?_
    exact (Finset.sum_subset Finset.subset_union_left fun v _ hv => hfst0 x hx v hv).trans
      (Finset.sum_subset (Finset.subset_union_right (s₁ := u)) fun v _ hv =>
        (hmem x).2.1 v hv).symm
  set A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ := Matrix.of fun l => co (q l)
  have hArow : ∀ l, ∑ j : Fin (k + 1), A l j.castSucc = 1 := fun l => by
    simp only [A, co, Matrix.of_apply, Fin.snoc_castSucc]
    exact hone (q l) (hqs l).le
  have hPF : (productFrame g s hs u hu).det ≠ 0 := fun hd => by simp [hd] at hframe
  have hA : A.det ≠ 0 := by
    rw [hco q fun l => (hqs l).le]
    exact mul_ne_zero hq0 hPF
  set ctr : Fin (k + 2) → ℝ := ∑ l, (((k + 1 : ℕ) : ℝ) + 1)⁻¹ • A l with hctrdef
  have hctr : ∑ j : Fin (k + 1), ctr j.castSucc = 1 := by
    simp only [ctr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hArow, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp; field_simp; ring
  have hAnn : ∀ l (j : Fin (k + 1)), 0 ≤ A l j.castSucc := fun l j => by
    simp only [A, co, Matrix.of_apply, Fin.snoc_castSucc]
    exact (hmem _).1 _
  have hcpos : ∀ j : Fin (k + 1), 0 < ctr j.castSucc := fun j => by
    simp only [ctr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun m _ => mul_nonneg (by positivity) (hAnn m j))
      fun hz => hA (Matrix.det_eq_zero_of_column_eq_zero j.castSucc fun m => ?_)
    have := (Finset.sum_eq_zero_iff_of_nonneg
      (fun m _ => mul_nonneg (by positivity) (hAnn m j))).1 hz.symm m (Finset.mem_univ m)
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  let base : ℝ → Fin (k + 1) → Fin (k + 1) → ℝ :=
    fun ε l j => (1 - ε) * ctr j.castSucc + ε * if j = l then 1 else 0
  let Z : ℝ → Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ := fun ε => Matrix.of
    (Fin.snoc (fun l => Fin.snoc (base ε l) (ctr (Fin.last _) - ε))
      (Fin.snoc (base ε 0) (ctr (Fin.last _) + ε)))
  obtain ⟨ε, hε, hε1, V, hV1, hV0, hVA⟩ := exists_prism_weights A hA hArow Z
    (continuous_pi fun l => continuous_pi fun j => by
      cases l using Fin.lastCases <;> cases j using Fin.lastCases <;>
        simp [Z, base, -Fin.reduceLast, -mul_ite] <;> fun_prop)
    (fun ε l => by
      cases l using Fin.lastCases <;>
        simp [Z, base, Finset.sum_add_distrib, ← Finset.mul_sum, hctr, -Fin.reduceLast])
    (fun l => by
      funext j
      cases l using Fin.lastCases <;> cases j using Fin.lastCases <;>
        simp [Z, base, ctr, -Fin.reduceLast])
  have hVc : ∀ l, W.support (q l).1 ⊆ s := fun l => (hqs l).le
  have hzmem : ∀ l, (∑ m, V l m • (q m).1) ∈ W.points := fun l =>
    mem_points_of_mem_faces hsF
      (fun v => by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_nonneg fun m _ => mul_nonneg (hV0 l m).le ((q m).2.1 v))
      (fun v hv => by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_eq_zero fun m _ => by simp [eq_zero_of_support_subset _ (hVc m) hv])
      (by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        exact (Finset.sum_congr rfl fun m _ => by
          rw [← Finset.mul_sum, sum_eq_one W (q m) (subset_vertexFinset hsF) (hVc m),
            mul_one]).trans (hV1 l))
  let z : Fin (k + 2) → W.Space := fun l => ⟨_, hzmem l⟩
  have hzs : ∀ l, W.support (z l).1 = s :=
    fun l => support_eq_of_pos hVc hq0 (hV0 l) rfl
  have hzco : ∀ l, co (z l) = Z ε l := fun l => by
    rw [← hVA]
    funext j
    simp only [Matrix.mul_apply, A, co, Matrix.of_apply]
    rw [hev _ (hzs l).le]
    simp only [fun m => hev _ (hVc m)]
    cases j using Fin.lastCases <;>
      simp [z, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul,
        mul_assoc, -Fin.reduceLast] <;>
      rw [Finset.sum_comm]
  let y : Fin (k + 1) → M.Space := fun l => π (z l.castSucc)
  have hπz : ∀ (l : Fin (k + 2)) (j : Fin (k + 1)),
      (evalAt W g (z l)).1 (u.orderEmbOfFin hu j) = Z ε l j.castSucc := fun l j => by
    have h1 := congrFun (hzco l) j.castSucc
    simpa [co] using h1
  have hτz : ∀ l, (evalAt W g (z l)).2 = Z ε l (Fin.last _) := fun l => by
    have h1 := congrFun (hzco l) (Fin.last _)
    simpa [co, -Fin.reduceLast] using h1
  have hyu : ∀ l, M.support (y l).1 = u := fun l => by
    ext v
    rw [← ne_zero_iff_mem_support]
    refine ⟨fun hne => by_contra fun hv => hne (hfst0 _ (hzs _).le v hv), fun hv => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, u.orderEmbOfFin hu j = v :=
      Set.mem_range.1 (by rw [Finset.range_orderEmbOfFin]; exact hv)
    rw [show (y l).1 = (evalAt W g (z l.castSucc)).1 from rfl, hπz]
    simp only [Z, base, Matrix.of_apply, Fin.snoc_castSucc]
    have h1 : 0 ≤ ε * if j = l then (1 : ℝ) else 0 := by positivity
    nlinarith [hcpos j]
  have hlast : evalAt W g (z (Fin.last _)) = ((y 0).1, ctr (Fin.last _) + ε) := by
    refine Prod.ext (funext fun v => ?_) (by rw [hτz]; simp [Z, -Fin.reduceLast])
    by_cases hv : v ∈ u
    · obtain ⟨j, rfl⟩ : ∃ j, u.orderEmbOfFin hu j = v :=
        Set.mem_range.1 (by rw [Finset.range_orderEmbOfFin]; exact hv)
      show _ = (evalAt W g (z (Fin.castSucc 0))).1 _
      rw [hπz, hπz]
      simp [Z, -Fin.reduceLast, -Fin.castSucc_zero]
    · exact (hfst0 _ (hzs _).le v hv).trans (hfst0 _ (hzs _).le v hv).symm
  have hfdy : frameDet u hu (fun l => (y l).1) = ε ^ k := by
    rw [← det_shrunk (fun j => ctr j.castSucc) hctr ε]
    refine congrArg Matrix.det (Matrix.ext fun l j => ?_)
    show (evalAt W g (z l.castSucc)).1 _ = _
    rw [hπz]
    simp [Z, base]
  have hfdz : frameDet s hs (fun l => (z l).1) * (productFrame g s hs u hu).det =
      (2 * ε) * ε ^ k := by
    rw [← hco z fun l => (hzs l).le, ← hfdy]
    simp only [hzco]
    rw [show (Matrix.of fun l => Z ε l) = Z ε from rfl, show Z ε = Matrix.of _ from rfl,
      det_prism]
    congr 1
    · ring
    · refine congrArg Matrix.det (Matrix.ext fun l j => ?_)
      show base ε l j = (evalAt W g (z l.castSucc)).1 _
      rw [hπz]
      simp [Z]
  have hσu : M.label u = some σ := by
    have h1 := h.labelAt_eq (z (Fin.castSucc 0)) (y 0) rfl
    simp only [labelAt, hzs, hσ, hyu] at h1
    exact h1.symm
  obtain ⟨σ', hσ', hσc⟩ := id hsT
  obtain rfl : σ' = σ := Option.some_inj.1 (hσ'.symm.trans hσ)
  refine ⟨u, hu, z, y, ctr (Fin.last _) - ε, ctr (Fin.last _) + ε, V, hV1, hV0, fun l => rfl,
    ⟨σ', hσu, by omega⟩, hσu, hyu,
    fun l => Prod.ext rfl (by rw [hτz]; simp [Z, -Fin.reduceLast]), hlast, by linarith, ?_, ?_⟩
  · rw [hfdy]; positivity
  · rw [hfdy]
    have hz0 : frameDet s hs (fun l => (z l).1) ≠ 0 := fun hz => by
      rw [hz, zero_mul] at hfdz
      have : (0 : ℝ) < 2 * ε * ε ^ k := by positivity
      exact this.ne hfdz
    have hsq : 0 < frameDet s hs (fun l => (z l).1) * frameDet s hs (fun l => (z l).1) :=
      mul_self_pos.2 hz0
    refine pos_of_mul_pos_right (a := 2 * ε) ?_ (by positivity)
    calc (0 : ℝ) < _ := mul_pos hframe hsq
      _ = ((M.orient u : ℤ) : ℝ) * ((W.orient s : ℤ) : ℝ) * frameDet s hs (fun l => (z l).1) *
          (frameDet s hs (fun l => (z l).1) * (productFrame g s hs u hu).det) := by ring
      _ = _ := by rw [hfdz]; ring

namespace SpaceChart

variable [Fintype ι] [Fintype κ] {Y : Set (ι → ℝ)} {labY : (ι → ℝ) → Option (Σ i, L i)}
  {volY : ∀ k, (Fin k → ι → ℝ) → ℝ} {lab : (κ → ℝ) → Option (Σ i, L i)}
  {vol : ∀ k, (Fin k → κ → ℝ) → ℝ}

/-- The product with an interval of a charted complex is charted in the image of an embedding of
the product of the drawing with the interval. -/
theorem exists_product (h : IsProduct M W i o g a b) (C : SpaceChart M Y labY volY)
    (G : (ι → ℝ) × ℝ → κ → ℝ) (G' : (κ → ℝ) → (ι → ℝ) × ℝ) (hG : IsPiecewiseAffine G)
    (hG' : IsPiecewiseAffine G') (hinv : ∀ z ∈ Y ×ˢ Icc a b, G' (G z) = z)
    (hlab : ∀ z ∈ Y ×ˢ Icc a b, lab (G z) = labY z.1)
    (hvol : IsVolume (G '' (Y ×ˢ Icc a b)) lab vol)
    (hpos : ∀ (σ : Σ i, L i) (k : ℕ) (y : Fin (k + 1) → ι → ℝ) (t t' : ℝ), a ≤ t → t < t' →
      t' ≤ b →
      (∀ w ∈ stdSimplex ℝ (Fin (k + 1)), (∀ l, 0 < w l) →
        ∑ l, w l • y l ∈ Y ∧ labY (∑ l, w l • y l) = some σ) →
      (∀ w ∈ stdSimplex ℝ (Fin (k + 2)),
        G (∑ l, w l • (Fin.snoc (fun l => (y l, t)) (y 0, t') : Fin (k + 2) → (ι → ℝ) × ℝ) l) =
          ∑ l, w l • G ((Fin.snoc (fun l => (y l, t)) (y 0, t') :
            Fin (k + 2) → (ι → ℝ) × ℝ) l)) →
      volY (k + 1) y ≠ 0 →
      0 < volY (k + 1) y * vol (k + 2) fun l =>
        G ((Fin.snoc (fun l => (y l, t)) (y 0, t') : Fin (k + 2) → (ι → ℝ) × ℝ) l)) :
    ∃ C' : SpaceChart W (G '' (Y ×ˢ Icc a b)) lab vol, ∀ (x : W.Space) (y : M.Space),
      y.1 = (evalAt W g x).1 →
        (C'.toHomeomorph x).1 = G ((C.toHomeomorph y).1, (evalAt W g x).2) := by
  classical
  have hmem : ∀ x : W.Space, evalAt W g x ∈ M.points ×ˢ Icc a b := fun x =>
    h.range_eq ▸ mem_range_self x
  let π : W.Space → M.Space := fun x => ⟨_, (hmem x).1⟩
  let τ : W.Space → ℝ := fun x => (evalAt W g x).2
  let E : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) × ℝ :=
    ∑ v ∈ W.vertexFinset, (LinearMap.proj v).smulRight (g v)
  have hE : ∀ x : W.Space, evalAt W g x = E x.1 := fun x => by
    simp [E, evalAt, LinearMap.sum_apply]
  have hEc : Continuous fun x : W.Space => evalAt W g x := by
    simp only [evalAt]
    exact continuous_finsetSum _ fun v _ =>
      ((continuous_apply v).comp continuous_subtype_val).smul continuous_const
  have hπc : Continuous π := (continuous_fst.comp hEc).subtype_mk _
  have hτc : Continuous τ := continuous_snd.comp hEc
  have hpair : Continuous fun x => ((C.toHomeomorph (π x)).1, τ x) :=
    (C.continuous_val.comp hπc).prodMk hτc
  have hmY : ∀ x, ((C.toHomeomorph (π x)).1, τ x) ∈ Y ×ˢ Icc a b :=
    fun x => ⟨(C.toHomeomorph (π x)).2, (hmem x).2⟩
  let F : W.Space → G '' (Y ×ˢ Icc a b) := fun x => ⟨_, mem_image_of_mem G (hmY x)⟩
  have hFinj : Function.Injective F := fun x x' hx => by
    have h1 := congrArg (fun z => G' z.1) hx
    simp only [F] at h1
    rw [hinv _ (hmY x), hinv _ (hmY x'), Prod.mk.injEq] at h1
    exact h.injective (Prod.ext
      (congrArg Subtype.val (C.toHomeomorph.injective (Subtype.ext h1.1))) h1.2)
  have hFsurj : Function.Surjective F := by
    rintro ⟨_, ⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
    obtain ⟨x, hx⟩ : ((C.toHomeomorph.symm ⟨y, hy⟩).1, t) ∈ range (evalAt W g) :=
      h.range_eq.symm ▸ ⟨(C.toHomeomorph.symm ⟨y, hy⟩).2, ht⟩
    refine ⟨x, Subtype.ext ?_⟩
    simp only [F]
    rw [show π x = C.toHomeomorph.symm ⟨y, hy⟩ from Subtype.ext (congrArg Prod.fst hx),
      Homeomorph.apply_symm_apply, show τ x = t from congrArg Prod.snd hx]
  let f : W.Space ≃ₜ G '' (Y ×ˢ Icc a b) :=
    ((hG.continuous.comp hpair).subtype_mk _ : Continuous F).homeoOfEquivCompactToT2
      (f := Equiv.ofBijective F ⟨hFinj, hFsurj⟩)
  have hf : ∀ x, (f x).1 = G ((C.toHomeomorph (π x)).1, τ x) := fun x => rfl
  have selπ : ∀ x, PL.IsAffineSelectionAt Subtype.val (fun x => (π x).1) x := fun x =>
    PL.isAffineSelectionAt_of_eventually_eq_affine ((LinearMap.fst ℝ _ _).comp E).toAffineMap
      (Eventually.of_forall fun x => congrArg Prod.fst (hE x))
  have selh : ∀ x, PL.IsAffineSelectionAt Subtype.val (fun x => (C.toHomeomorph (π x)).1) x :=
    fun x => (C.isPL (π x)).comp (selπ x) hπc.continuousAt
  have selτ : ∀ x, PL.IsAffineSelectionAt Subtype.val τ x := fun x =>
    PL.isAffineSelectionAt_of_eventually_eq_affine ((LinearMap.snd ℝ _ _).comp E).toAffineMap
      (Eventually.of_forall fun x => congrArg Prod.snd (hE x))
  refine ⟨{ toHomeomorph := f
            isPL := fun x => (hG.isAffineSelectionAt _).comp
              (isAffineSelectionAt_prodMk (selh x) (selτ x)) hpair.continuousAt
            isPL_symm := fun v => ?_
            labelAt_eq := fun x => by
              rw [h.labelAt_eq x (π x) rfl, C.labelAt_eq, hf,
                hlab _ (hmY x)]
            pos := ?_ },
    fun x y hy => by
      show (f x).1 = _
      rw [hf, show π x = y from Subtype.ext hy.symm]⟩
  · -- the inverse selects among the affine inverses of the embedding on each simplex
    choose A hA using fun s : Finset ℕ => fun hs : s ∈ W.faces =>
      exists_affine_inverse h.injective hs
    let θ : G '' (Y ×ˢ Icc a b) → Y := fun z => C.toHomeomorph (π (f.symm z))
    have hθ : ∀ z, ((θ z).1, τ (f.symm z)) = G' z.1 := fun z => by
      conv_rhs => rw [← f.apply_symm_apply z, hf]
      rw [hinv _ (hmY _)]
    have sel0 : PL.IsAffineSelectionAt Subtype.val (fun z => ((θ z).1, τ (f.symm z))) v :=
      ((hG'.isAffineSelectionAt v.1).comp (f' := Subtype.val)
        (PL.isAffineSelectionAt_of_eventually_eq_affine (AffineMap.id ℝ _)
          (Eventually.of_forall fun _ => rfl))
        continuous_subtype_val.continuousAt).congr_of_eventuallyEq (Eventually.of_forall hθ)
    have hθc : Continuous θ := C.toHomeomorph.continuous.comp (hπc.comp f.symm.continuous)
    have selfst : ∀ {α β : Type _} [AddCommGroup α] [Module ℝ α] [AddCommGroup β] [Module ℝ β]
        {f₁ : G '' (Y ×ˢ Icc a b) → α} {f₂ : G '' (Y ×ˢ Icc a b) → β},
        PL.IsAffineSelectionAt Subtype.val (fun z => (f₁ z, f₂ z)) v →
        PL.IsAffineSelectionAt Subtype.val f₁ v ∧ PL.IsAffineSelectionAt Subtype.val f₂ v := by
      intro α β _ _ _ _ f₁ f₂ ⟨U, hU, S, hS⟩
      refine ⟨⟨U, hU, S.image fun s => AffineMap.fst.comp s, fun z hz => ?_⟩,
        U, hU, S.image fun s => AffineMap.snd.comp s, fun z hz => ?_⟩ <;>
      · obtain ⟨s, hs, e⟩ := hS z hz
        exact ⟨_, Finset.mem_image_of_mem _ hs, by simp [← e]⟩
    have selM : PL.IsAffineSelectionAt Subtype.val (fun z => (π (f.symm z)).1) v :=
      ((C.isPL_symm (θ v)).comp (selfst sel0).1 hθc.continuousAt).congr_of_eventuallyEq
        (Eventually.of_forall fun z => congrArg Subtype.val
          (C.toHomeomorph.symm_apply_apply (π (f.symm z))).symm)
    have selE : PL.IsAffineSelectionAt Subtype.val (fun z => evalAt W g (f.symm z)) v :=
      isAffineSelectionAt_prodMk selM (selfst sel0).2
    obtain ⟨U, hU, S, hS⟩ := selE
    refine ⟨U, hU, (W.finite_faces.toFinset.attach.product S).image
      fun p => (A p.1.1 (W.finite_faces.mem_toFinset.1 p.1.2)).comp p.2, fun z hz => ?_⟩
    obtain ⟨s, hs, e⟩ := hS z hz
    have hsupp : W.support (f.symm z).1 ∈ W.finite_faces.toFinset :=
      W.finite_faces.mem_toFinset.2 (f.symm z).2.2.2.1
    refine ⟨_, Finset.mem_image_of_mem _
      (Finset.mk_mem_product (Finset.mem_attach _ ⟨_, hsupp⟩) hs), ?_⟩
    simp only [AffineMap.comp_apply, ← e]
    exact (hA _ _ _ subset_rfl).symm
  intro s σ k hs p hsT hσ hps hp h0
  have hsF : s ∈ W.faces := mem_faces.2 (by rw [hσ]; rfl)
  obtain ⟨σ', hσ', hσc⟩ := id hsT
  obtain rfl : σ' = σ := Option.some_inj.1 (hσ'.symm.trans hσ)
  rcases k with _ | _ | k
  · exact absurd (Finset.card_eq_zero.1 hs) (nonempty_of_mem_faces hsF).ne_empty
  · -- a product has no top simplices of dimension zero
    obtain ⟨u, hu, hgu, -⟩ := h.frame_pos s 0 hs hsT
    have h1 : ∀ v, (π (p 0)).1 v = 0 := fun v => by
      show (evalAt W g (p 0)).1 v = 0
      rw [evalAt_eq_sum W g (p 0) (subset_vertexFinset hsF) (hps 0).le, Prod.fst_sum,
        Finset.sum_apply]
      exact Finset.sum_eq_zero fun w hw => by
        simp [hgu w hw v (by rw [Finset.card_eq_zero.1 hu]; simp)]
    have h2 := (π (p 0)).2.2.2.2
    simp [h1] at h2
  choose φ hφ hφg using hp
  obtain ⟨r, hD, hr0, hra⟩ :=
    exists_subtuple selh (C.continuous_val.comp hπc) (Nat.succ_pos _) p φ hφ
  set q : Fin (k + 2) → W.Space := fun l => φ _ (r l).2
  have hqs : ∀ l, W.support (q l).1 = s := fun l =>
    support_eq_of_pos (fun a => (hps a).le) h0 (hr0 l) (hφ _ (r l).2)
  have hq0 : frameDet s hs (fun l => (q l).1) ≠ 0 := by
    simp only [q, hφ]
    rw [frameDet_sum_smul s hs]
    exact mul_ne_zero hD h0
  obtain ⟨u, hu, z, y, t, t', V, hV1, hV0, hzq, huT, hσu, hyu, hzy, hzlast, htt, hy0, hsign⟩ :=
    exists_prism h hs hsT hσ q hqs hq0
  have hτz : ∀ l : Fin (k + 1), τ (z l.castSucc) = t := fun l => congrArg Prod.snd (hzy l)
  have hπz : ∀ l : Fin (k + 1), π (z l.castSucc) = y l :=
    fun l => Subtype.ext (congrArg Prod.fst (hzy l))
  have hπlast : π (z (Fin.last _)) = y 0 := Subtype.ext (congrArg Prod.fst hzlast)
  have hτlast : τ (z (Fin.last _)) = t' := congrArg Prod.snd hzlast
  set R : Fin (k + 2) → Fin (k + 2) → ℝ := fun l => ∑ m, V l m • (r m).1
  have hR : ∀ l, R l ∈ stdSimplex ℝ (Fin (k + 2)) := fun l =>
    (convex_stdSimplex ℝ _).sum_mem (fun m _ => (hV0 l m).le) (hV1 l) fun m _ => (r m).2
  have hR0 : ∀ l m, 0 < R l m := fun l m => by
    simp only [R, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_pos (fun j _ => mul_pos (hV0 l j) (hr0 j m)) Finset.univ_nonempty
  have hzp : ∀ l, (z l).1 = ∑ m, R l m • (p m).1 := fun l => by
    rw [hzq]
    simp only [q, hφ, R]
    exact sum_smul_sum (V l) (fun m => (r m).1) fun m => (p m).1
  have hzh : ∀ w ∈ stdSimplex ℝ (Fin (k + 2)), ∃ x : W.Space, x.1 = ∑ l, w l • (z l).1 ∧
      (C.toHomeomorph (π x)).1 = ∑ l, w l • (C.toHomeomorph (π (z l))).1 ∧
      (f x).1 = ∑ l, w l • (f (z l)).1 := by
    intro w hw
    have hw' : (∑ l, w l • V l) ∈ stdSimplex ℝ (Fin (k + 2)) :=
      (convex_stdSimplex ℝ _).sum_mem (fun l _ => hw.1 l) hw.2 fun l _ =>
        ⟨fun m => (hV0 l m).le, hV1 l⟩
    obtain ⟨x, hx1, hx2⟩ := hra _ hw'
    have hzh' : ∀ l, (C.toHomeomorph (π (z l))).1 =
        ∑ m, V l m • (C.toHomeomorph (π (q m))).1 := fun l => by
      obtain ⟨x', hx1', hx2'⟩ := hra (V l) ⟨fun m => (hV0 l m).le, hV1 l⟩
      rw [show z l = x' from Subtype.ext ((hzq l).trans hx1'.symm)]
      exact hx2'
    have hxz : x.1 = ∑ l, w l • (z l).1 := by
      rw [hx1]
      simp only [hzq]
      exact (sum_smul_sum w V fun m => (q m).1).symm
    have hw'' : (∑ l, w l • R l) ∈ stdSimplex ℝ (Fin (k + 2)) :=
      (convex_stdSimplex ℝ _).sum_mem (fun l _ => hw.1 l) hw.2 fun l _ => hR l
    refine ⟨x, hxz, ?_, ?_⟩
    · rw [show (C.toHomeomorph (π x)).1 = _ from hx2]
      simp only [hzh']
      exact (sum_smul_sum w V fun m => (C.toHomeomorph (π (q m))).1).symm
    · rw [show x = φ _ hw'' from Subtype.ext (by
        rw [hxz, hφ]
        simp only [hzp]
        exact sum_smul_sum w R fun m => (p m).1)]
      rw [show (f (φ _ hw'')).1 = _ from hφg _ hw'']
      simp only [show ∀ l, (f (z l)).1 = ∑ m, R l m • (f (p m)).1 from fun l => by
        rw [show z l = φ _ (hR l) from Subtype.ext ((hzp l).trans (hφ _ (hR l)).symm)]
        exact hφg _ (hR l)]
      exact (sum_smul_sum w R fun m => (f (p m)).1).symm
  have hτaff : ∀ (x : W.Space) (w : Fin (k + 2) → ℝ), x.1 = ∑ l, w l • (z l).1 →
      τ x = ∑ l, w l * τ (z l) := fun x w hx => by
    simp only [τ, hE, hx, map_sum, map_smul, Prod.snd_sum, Prod.smul_snd, smul_eq_mul]
  have hsnoc : ∀ w ∈ stdSimplex ℝ (Fin (k + 1)),
      (Fin.snoc w 0 : Fin (k + 2) → ℝ) ∈ stdSimplex ℝ (Fin (k + 2)) := fun w hw =>
    ⟨Fin.lastCases (by simp [-Fin.reduceLast]) fun l => by simpa using hw.1 l,
      by rw [Fin.sum_univ_castSucc]; simpa [-Fin.reduceLast] using hw.2⟩
  have hybase : ∀ w ∈ stdSimplex ℝ (Fin (k + 1)), ∃ x : M.Space, x.1 = ∑ l, w l • (y l).1 ∧
      (C.toHomeomorph x).1 = ∑ l, w l • (C.toHomeomorph (y l)).1 := fun w hw => by
    obtain ⟨x, hx1, hx2, -⟩ := hzh _ (hsnoc w hw)
    refine ⟨π x, ?_, ?_⟩
    · show (evalAt W g x).1 = _
      simp only [hE, hx1, map_sum, map_smul, Prod.fst_sum, Prod.smul_fst]
      rw [Fin.sum_univ_castSucc]
      simp only [← hE, hzy, Fin.snoc_castSucc, Fin.snoc_last, zero_smul, add_zero]
    · rw [hx2, Fin.sum_univ_castSucc]
      simp only [hπz, Fin.snoc_castSucc, Fin.snoc_last, zero_smul, add_zero]
  have hfz : (fun l => (f (z l)).1) = fun l => G ((Fin.snoc
      (fun l => ((C.toHomeomorph (y l)).1, t)) ((C.toHomeomorph (y 0)).1, t') :
        Fin (k + 2) → (ι → ℝ) × ℝ) l) := funext fun l => by
    cases l using Fin.lastCases <;> simp [hf, hπz, hτz, hπlast, hτlast, -Fin.reduceLast]
  have h1 := C.pos u σ' (k + 1) hu y huT hσu hyu hybase hy0
  have hne : volY (k + 1) (fun l => (C.toHomeomorph (y l)).1) ≠ 0 :=
    fun hv => by rw [hv, mul_zero] at h1; exact h1.false
  have h2 := hpos σ' k (fun l => (C.toHomeomorph (y l)).1) t t'
    ((hτz 0) ▸ (hmem _).2.1) htt (hτlast ▸ (hmem _).2.2)
    (fun w hw hw0 => by
      obtain ⟨x, hx1, hx2⟩ := hybase w hw
      rw [← hx2]
      refine ⟨(C.toHomeomorph x).2, ?_⟩
      rw [← C.labelAt_eq, labelAt, support_eq_of_pos (fun l => (hyu l).le) hy0 hw0 hx1, hσu])
    (fun w hw => by
      obtain ⟨x, hx1, hx2, hx3⟩ := hzh w hw
      have hpair : ∀ l, ((C.toHomeomorph (π (z l))).1, τ (z l)) = (Fin.snoc
          (fun l => ((C.toHomeomorph (y l)).1, t)) ((C.toHomeomorph (y 0)).1, t') :
            Fin (k + 2) → (ι → ℝ) × ℝ) l := fun l => by
        cases l using Fin.lastCases <;> simp [hπz, hτz, hπlast, hτlast, -Fin.reduceLast]
      simp only [← hpair]
      refine (congrArg G ?_).trans hx3
      refine Prod.ext ?_ ?_ <;> simp [Prod.fst_sum, Prod.snd_sum, hx2, hτaff x w hx1])
    hne
  rw [← hfz] at h2
  have hzz : (fun l => (f (z l)).1) = fun l => ∑ m, R l m • (f (p m)).1 := funext fun l => by
    rw [show z l = φ _ (hR l) from Subtype.ext ((hzp l).trans (hφ _ (hR l)).symm)]
    exact hφg _ (hR l)
  have h3 := hvol σ' (k + 2) (fun m => (f (p m)).1) (Matrix.of R)
    (fun w hw hw0 => by
      rw [show ∑ m, w m • (f (p m)).1 = (f (φ _ hw)).1 from (hφg _ hw).symm]
      refine ⟨(f (φ _ hw)).2, ?_⟩
      rw [hf, hlab _ (hmY _), ← C.labelAt_eq, ← h.labelAt_eq (φ _ hw) _ rfl, labelAt,
        support_eq_of_pos (fun a => (hps a).le) h0 hw0 (hφ _ hw), hσ])
    (fun l => (hR l).2) hR0
  simp only [Matrix.of_apply] at h3
  rw [← hzz] at h3
  rw [h3] at h2
  have hdz : frameDet s hs (fun l => (z l).1) =
      (Matrix.of R).det * frameDet s hs (fun l => (p l).1) := by
    simp only [hzp]
    exact frameDet_sum_smul s hs _ _
  rw [hdz] at hsign
  have h12 := mul_pos (mul_pos h1 h2) hsign
  refine pos_of_mul_pos_right (a := ((Matrix.of R).det * (((M.orient u : ℤ) : ℝ) *
    frameDet u hu fun l => (y l).1) * volY (k + 1) fun l => (C.toHomeomorph (y l)).1) ^ 2) ?_
    (sq_nonneg _)
  calc (0 : ℝ) < _ := h12
    _ = _ := by ring

end SpaceChart

end StratifiedComplex

end DefectTQFT

end
