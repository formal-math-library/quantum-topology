/-
Embeddings of the ball on a decorated sphere are linear close to the apex.
-/
import Canon.Lemmas.DefectTQFT.Bord.ConeSpace

/-!
# Germs of embeddings of balls

Close to the apex a piecewise linear embedding of the cone on a complex is linear on the cones on
the simplices of a subdivision.  If it keeps oriented strata, it is there the cone of a second
linear chart, up to positive factors at the vertices.

## Main results

* `StratifiedComplex.exists_eq_smul`: piecewise linear maps are linear on short rays.
* `StratifiedComplex.exists_germ`
-/

open Set Topology Filter

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u}

/-- A continuous selection of affine maps is linear on the simplices of a subdivision. -/
theorem exists_linearChart_of_selection (S : StratifiedComplex L c) {f : S.Space → ℕ → ℝ}
    (hf : Continuous f) {F : Finset ℕ} (hF : ∀ z, ∀ k ∉ F, f z k = 0)
    {A : Finset ((ℕ → ℝ) →ᵃ[ℝ] ℕ → ℝ)} (hA : ∀ z, ∃ a ∈ A, f z = a z.1) :
    ∃ (K : StratifiedComplex L c) (g G : ℕ → ℕ → ℝ) (C : K.Space ≃ₜ S.Space),
      IsLinearChart K S g C ∧ ∀ y, f (C y) = evalAt K G y := by
  classical
  obtain ⟨K, g, C, hC, hl, -, hp, ht⟩ := exists_linear_subdivision S f hf F hF A hA
  refine ⟨K, g, fun i => if hi : g i ∈ S.points then f ⟨g i, hi⟩ else 0, C,
    ⟨hC, hl, fun s t k hs ht' hsT htT h _ => ?_⟩, fun y => ?_⟩
  · obtain ⟨V, hV, -, -, hV', h'⟩ := ht s k hs hsT
    obtain rfl : V = t := Finset.eq_of_subset_of_card_le (fun l hl => by
      obtain ⟨j, hj⟩ := hV' l hl
      exact not_not.1 fun hlt => hj (h j l hlt)) (ht'.trans hV.symm).le
    exact h'
  · rw [evalAt_eq_sum K _ y (subset_vertexFinset y.2.2.2.1) subset_rfl]
    refine hp _ y.2.2.2.1 y subset_rfl _ fun i _ z hz => ?_
    rw [dif_pos (hz ▸ z.2 : g i ∈ S.points)]
    exact congrArg f (Subtype.ext hz)

/-- The non-negative functions on a simplex belong to the cone. -/
theorem mem_cone_of_mem_faces {S : StratifiedComplex L c} {J : Set ℝ} {s : Finset ℕ}
    (hs : s ∈ S.faces) {z : ℕ → ℝ} (h0 : ∀ v, 0 ≤ z v) (hz : ∀ v ∉ s, z v = 0)
    (hJ : ∑ v ∈ s, z v ∈ J) : z ∈ S.cone J := by
  have hσ := Finset.sum_nonneg fun v (_ : v ∈ s) => h0 v
  obtain h | h := hσ.eq_or_lt
  · obtain ⟨x, -⟩ := exists_support_eq hs
    refine ⟨x, _, hJ, hσ, ?_⟩
    rw [← h, zero_smul]
    funext v
    by_cases hv : v ∈ s
    · exact ((Finset.sum_eq_zero_iff_of_nonneg fun v _ => h0 v).1 h.symm v hv).symm
    · exact (hz v hv).symm
  · refine ⟨⟨(∑ v ∈ s, z v)⁻¹ • z, mem_points_of_mem_faces hs
      (fun v => mul_nonneg (inv_pos.2 h).le (h0 v)) (fun v hv => ?_) ?_⟩, _, hJ, hσ,
      smul_inv_smul₀ h.ne' z⟩
    · rw [Pi.smul_apply, hz v hv, smul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ h.ne']

variable {K S : StratifiedComplex L (c + 1)} {J : Set ℝ} {R ρ : ℝ}

/-- Affine maps are continuous in the coordinates. -/
theorem _root_.DefectTQFT.Coordinates.continuous_affine {X : Type*} [TopologicalSpace X]
    (D : Coordinates L c X) (a : (ℕ → ℝ) →ᵃ[ℝ] ℕ → ℝ) : Continuous fun x => a (D.val x) := by
  have h : (fun x => a (D.val x)) =
      fun x => ∑ k ∈ D.vertices, D.val x k • a.linear (Pi.single k 1) + a 0 := funext fun x => by
    have : D.val x = ∑ k ∈ D.vertices, D.val x k • (Pi.single k 1 : ℕ → ℝ) := funext fun v => by
      by_cases hv : v ∈ D.vertices
      · simp [Finset.sum_apply, Pi.single_apply, hv]
      · simp [Finset.sum_apply, Pi.single_apply, hv, D.val_eq_zero x v hv]
    conv_lhs => rw [this, congrFun a.decomp _]
    simp [map_sum, map_smul]
  rw [h]
  exact (continuous_finsetSum _ fun k _ => ((continuous_apply k).comp
    D.isEmbedding.continuous).smul continuous_const).add continuous_const

/-- A piecewise linear map of cones that fixes the apex is linear on short rays. -/
theorem exists_eq_smul (hR : 0 < R) {f : S.cone (Iio R) → K.cone J} (hf : Continuous f)
    (hP : ∀ y, PL.IsAffineSelectionAt (S.coneCoordinates _).val ((K.coneCoordinates J).val ∘ f) y)
    (h0 : ∀ y, y.1 = 0 → (f y).1 = 0) :
    ∃ (ρ : ℝ) (F : S.Space → ℕ → ℝ) (B : Finset ((ℕ → ℝ) →ₗ[ℝ] ℕ → ℝ)), 0 < ρ ∧ ρ < R ∧
      (∀ x, ∃ b ∈ B, F x = b x.1) ∧
      ∀ (x : S.Space) (t : ℝ), 0 ≤ t → t ≤ ρ → ∀ y, y.1 = t • x.1 → (f y).1 = t • F x := by
  classical
  obtain hS | ⟨⟨x₀⟩⟩ := isEmpty_or_nonempty S.Space
  · exact ⟨R / 2, hS.elim, ∅, half_pos hR, half_lt_self hR, fun x => hS.elim x, fun x => hS.elim x⟩
  let p : S.cone (Iio R) := ⟨0, x₀, 0, hR, le_rfl, zero_smul _ _⟩
  obtain ⟨U, hU, A, hA⟩ := hP p
  let B := (A.filter fun a => a (Pi.single S.nextVertex 1) = Pi.single K.nextVertex 1).image
    fun a => a.linear
  have h1 : ∀ᶠ y in 𝓝 p, ∃ b ∈ B, (f y).1 = b y.1 := by
    have h : ∀ᶠ y in 𝓝 p, ∀ a ∈ A, a (Pi.single S.nextVertex 1) ≠ Pi.single K.nextVertex 1 →
        a ((S.coneCoordinates _).val y) ≠ (K.coneCoordinates J).val (f y) := by
      refine (eventually_all_finset A).2 fun a _ => ?_
      by_cases ha : a (Pi.single S.nextVertex 1) = Pi.single K.nextVertex 1
      · exact .of_forall fun y hy => absurd ha hy
      refine (((((S.coneCoordinates _).continuous_affine a).sub
        ((K.coneCoordinates J).isEmbedding.continuous.comp hf)).continuousAt (x := p)).eventually_ne
        (sub_ne_zero.2 ?_)).mono fun y hy _ => sub_ne_zero.1 hy
      simpa [val_coneCoordinates, h0 p rfl, p] using ha
    filter_upwards [hU, h] with y hy hy'
    obtain ⟨a, ha, hay⟩ := hA y hy
    have ha' : a (Pi.single S.nextVertex 1) = Pi.single K.nextVertex 1 :=
      by_contra fun h => hy' a ha h hay.symm
    refine ⟨a.linear, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨ha, ha'⟩), ?_⟩
    rw [Function.comp_apply, val_coneCoordinates, val_coneCoordinates] at hay
    exact add_right_cancel (hay.trans ((a.map_vadd _ _).trans (congrArg (_ + ·) ha')))
  have h2 : ∀ᶠ z in 𝓝 (0 : ℕ → ℝ), ∀ y : S.cone (Iio R), y.1 = z → ∃ b ∈ B, (f y).1 = b y.1 := by
    rw [show 𝓝 p = comap Subtype.val (𝓝 0) from nhds_subtype_eq_comap, eventually_comap] at h1
    exact h1
  have h3 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ (univ : Set S.Space), ∀ y : S.cone (Iio R), y.1 = t • x.1 →
      ∃ b ∈ B, (f y).1 = b y.1 := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
    have : Tendsto (fun z : ℝ × S.Space => z.1 • z.2.1) (𝓝 (0, x)) (𝓝 ((0 : ℝ) • x.1)) :=
      (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).tendsto (0, x)
    rw [zero_smul] at this
    exact this.eventually h2
  obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff.1 h3
  obtain ⟨ρ, hρ, hρ'⟩ := exists_between (lt_min hδ hR)
  have hρR := hρ'.trans_le (min_le_right _ _)
  let q (x : S.Space) (t : Ioc 0 ρ) : S.cone (Iio R) :=
    ⟨t.1 • x.1, x, t, t.2.2.trans_lt hρR, t.2.1.le, rfl⟩
  have h5 (x : S.Space) (t : Ioc 0 ρ) : ∃ b ∈ B, (f (q x t)).1 = b (t.1 • x.1) :=
    h4 (by
      rw [dist_zero_right, Real.norm_of_nonneg t.2.1.le]
      exact t.2.2.trans_lt (hρ'.trans_le (min_le_left _ _))) x trivial _ rfl
  have hρ1 : ρ ∈ Ioc 0 ρ := ⟨hρ, le_rfl⟩
  let F (x : S.Space) : ℕ → ℝ := ρ⁻¹ • (f (q x ⟨ρ, hρ1⟩)).1
  refine ⟨ρ, F, B, hρ, hρR, fun x => ?_, fun x t h0t ht y hy => ?_⟩
  · obtain ⟨b, hb, h⟩ := h5 x ⟨ρ, hρ1⟩
    exact ⟨b, hb, by simp only [F, h, map_smul, inv_smul_smul₀ hρ.ne']⟩
  obtain rfl | h0t := h0t.eq_or_lt
  · rw [h0 y (by rw [hy, zero_smul]), zero_smul]
  have : PreconnectedSpace (Ioc 0 ρ) := Subtype.preconnectedSpace isPreconnected_Ioc
  have hφ : Continuous fun s : Ioc 0 ρ => s.1⁻¹ • (f (q x s)).1 :=
    (continuous_subtype_val.inv₀ fun s => s.2.1.ne').smul (continuous_subtype_val.comp
      (hf.comp ((continuous_subtype_val.smul continuous_const).subtype_mk _)))
  have hm : MapsTo (fun s : Ioc 0 ρ => s.1⁻¹ • (f (q x s)).1) univ
      ((fun b : (ℕ → ℝ) →ₗ[ℝ] ℕ → ℝ => b x.1) '' B) := fun s _ => by
    obtain ⟨b, hb, h⟩ := h5 x s
    exact ⟨b, hb, by simp only [h, map_smul, inv_smul_smul₀ s.2.1.ne']⟩
  have h6 := isPreconnected_univ.constant_of_mapsTo (B.finite_toSet.image _).isDiscrete
    hφ.continuousOn hm (mem_univ ⟨t, h0t, ht⟩) (mem_univ ⟨ρ, hρ1⟩)
  rw [show F x = _ from h6.symm, smul_inv_smul₀ h0t.ne', show y = q x ⟨t, h0t, ht⟩ from
    Subtype.ext hy]

/-- A map of cones that keeps the strata and is linear close to the apex keeps the orientations of
top simplices. -/
theorem orient_mul_pos_of_linear (hρ : 0 < ρ) (hρR : ρ < R) {f : K.cone (Iio R) → S.cone J}
    (hk : ∀ y, (K.coneCoordinates _).KeepsAt (S.coneCoordinates _) f y) {G : ℕ → ℕ → ℝ}
    (hG : ∀ y, y.1 ∈ K.cone (Iic ρ) → (f y).1 = ∑ v ∈ K.vertexFinset, y.1 v • G v)
    {s t : Finset ℕ} {k : ℕ} (hs : s.card = k) (ht : t.card = k) (hsT : K.IsTop s)
    (htT : S.IsTop t) (hsupp : ∀ j, ∀ l ∉ t, G (s.orderEmbOfFin hs j) l = 0)
    (h0 : frameDet t ht (fun j => G (s.orderEmbOfFin hs j)) ≠ 0) :
    0 < ((K.orient s : ℤ) : ℝ) * ((S.orient t : ℤ) : ℝ) *
      frameDet t ht fun j => G (s.orderEmbOfFin hs j) := by
  let A : (ℕ → ℝ) →ₗ[ℝ] ℕ → ℝ :=
    ∑ v ∈ K.vertexFinset, (LinearMap.proj v : (ℕ → ℝ) →ₗ[ℝ] ℝ).smulRight (G v)
  have hA (y : ℕ → ℝ) : A y = ∑ v ∈ K.vertexFinset, y v • G v := by simp [A, LinearMap.sum_apply]
  have hsf := hsT.mem_faces
  let P : Fin (k + 1) → ℕ → ℝ := Fin.snoc (fun j => ρ • Pi.single (s.orderEmbOfFin hs j) 1) 0
  have hPj (j : Fin k) : P j.castSucc = ρ • Pi.single (s.orderEmbOfFin hs j) 1 :=
    Fin.snoc_castSucc ..
  have hPl : P (Fin.last k) = 0 := Fin.snoc_last ..
  -- the hull of the frame
  have hPs (a) : ∀ v ∉ s, P a v = 0 := fun v hv => by
    refine Fin.lastCases (by simp [hPl]) (fun j => ?_) a
    have : v ≠ s.orderEmbOfFin hs j := fun h => hv (h ▸ Finset.orderEmbOfFin_mem s hs j)
    rw [hPj, Pi.smul_apply, Pi.single_eq_of_ne this, smul_zero]
  have hP (a) : (∀ v, 0 ≤ P a v) ∧ ∑ v ∈ s, P a v ≤ ρ := by
    refine Fin.lastCases (by simp [hPl, hρ.le]) (fun j => ⟨fun v => ?_, ?_⟩) a
    · rw [hPj]
      exact mul_nonneg hρ.le (by rw [Pi.single_apply]; split_ifs <;> simp)
    · simp [hPj, Pi.single_apply]
  have hmem {w : Fin (k + 1) → ℝ} (hw : w ∈ stdSimplex ℝ (Fin (k + 1))) :
      ∑ a, w a • P a ∈ K.cone (Iic ρ) := by
    refine mem_cone_of_mem_faces hsf (fun v => ?_) (fun v hv => ?_) ?_
    · rw [Finset.sum_apply]
      exact Finset.sum_nonneg fun a _ => mul_nonneg (hw.1 a) ((hP a).1 v)
    · rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun a _ => by rw [Pi.smul_apply, hPs a v hv, smul_zero]
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm, mem_Iic]
      simp only [← Finset.mul_sum]
      exact (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hP a).2 (hw.1 a)).trans_eq
        (by rw [← Finset.sum_mul, hw.2, one_mul])
  have hR {y : ℕ → ℝ} (hy : y ∈ K.cone (Iic ρ)) : y ∈ K.cone (Iio R) :=
    let ⟨x, t, h, h'⟩ := hy; ⟨x, t, h.trans_lt hρR, h'⟩
  have hPm (a : Fin (k + 1)) : P a ∈ K.cone (Iic ρ) := by
    simpa [Pi.single_apply, ite_smul] using hmem (single_mem_stdSimplex ℝ a)
  let p (a : Fin (k + 1)) : K.cone (Iio R) := ⟨P a, hR (hPm a)⟩
  have hf (a) : (f (p a)).1 = A (P a) := (hG _ (hPm a)).trans (hA _).symm
  have hAj (j : Fin k) : A (P j.castSucc) = ρ • G (s.orderEmbOfFin hs j) := by
    rw [hPj, map_smul, hA]
    congr 1
    exact (Finset.sum_eq_single_of_mem _ (subset_vertexFinset hsf (Finset.orderEmbOfFin_mem s hs j))
      fun v _ hv => by rw [Pi.single_eq_of_ne hv, zero_smul]).trans (by simp)
  have hlt {T : StratifiedComplex L (c + 1)} {t : Finset ℕ} (ht : T.IsTop t) :
      ∀ w ∈ t, w < T.nextVertex := fun w hw => lt_nextVertex (subset_vertexFinset ht.mem_faces hw)
  have hcard {T : StratifiedComplex L (c + 1)} {t : Finset ℕ} (ht : T.IsTop t) (h : t.card = k) :
      (insert T.nextVertex t).card = k + 1 := by
    rw [Finset.card_insert_of_notMem fun h => (hlt ht _ h).false, h]
  have hdet {T : StratifiedComplex L (c + 1)} {t : Finset ℕ} (hT : T.IsTop t) (ht : t.card = k)
      {J : Set ℝ} {q : Fin (k + 1) → T.cone J} {g : Fin k → ℕ → ℝ}
      (hq : ∀ j, (q j.castSucc).1 = ρ • g j) (hl : (q (Fin.last k)).1 = 0) :
      frameDet _ (hcard hT ht) (fun a => (T.coneCoordinates _).val (q a)) =
        ρ ^ k * frameDet t ht g := by
    rw [frameDet_insert_of_single ht (hlt hT)]
    · have h := Matrix.det_smul (Matrix.of fun i j => g i (t.orderEmbOfFin ht j)) ρ
      rw [Fintype.card_fin] at h
      rw [frameDet, frameDet, ← h]
      congr 1
      ext i j
      simp [val_coneCoordinates, hq, (hlt hT _ (Finset.orderEmbOfFin_mem t ht j)).ne]
    · intro l hl'
      simp [val_coneCoordinates, hl, (hlt hT l hl').ne]
    · simp [val_coneCoordinates, hl]
  have hD : frameDet _ (hcard hsT hs) (fun a => (K.coneCoordinates _).val (p a)) = ρ ^ k := by
    rw [hdet hsT hs hPj hPl, frameDet]
    refine (congrArg _ ((congrArg Matrix.det ?_).trans Matrix.det_one)).trans (mul_one _)
    ext i j
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  have hE : frameDet _ (hcard htT ht) (fun a => (S.coneCoordinates _).val (f (p a))) =
      ρ ^ k * frameDet t ht fun j => G (s.orderEmbOfFin hs j) :=
    hdet htT ht (fun j => (hf _).trans (hAj j)) ((hf _).trans (by rw [hPl, map_zero]))
  have herase {T : StratifiedComplex L (c + 1)} {t : Finset ℕ} (hT : T.IsTop t) :
      (insert T.nextVertex t).erase T.nextVertex = t :=
    Finset.erase_insert fun h => (hlt hT _ h).false
  have key := Coordinates.vol_pos_of_keepsAt hk k.succ_pos (hcard hsT hs) (hcard htT ht) (p := p)
    (fun w hw => ?_) (fun a v hv => ?_) (fun a v hv => ?_) (fun x hx => ?_)
    (Coordinates.vol_ne_zero_iff.2 (hD.trans_ne (pow_pos hρ k).ne'))
    (Coordinates.vol_ne_zero_iff.2 (hE.trans_ne (mul_ne_zero (pow_pos hρ k).ne' h0)))
  · rw [Coordinates.vol, Coordinates.vol, hD] at key
    change 0 < (((-K.orient ((insert K.nextVertex s).erase K.nextVertex) : ℤˣ) : ℤ) : ℝ) * ρ ^ k *
      ((((-S.orient ((insert S.nextVertex t).erase S.nextVertex) : ℤˣ) : ℤ) : ℝ) *
        frameDet _ (hcard htT ht) fun a => (S.coneCoordinates _).val (f (p a))) at key
    rw [hE, herase hsT, herase htT] at key
    push_cast at key
    exact pos_of_mul_pos_right (a := (ρ ^ k) ^ 2) (lt_of_lt_of_eq key (by ring)) (sq_nonneg _)
  · refine ⟨⟨_, hR (hmem hw)⟩, ?_, ?_⟩
    · simp only [val_coneCoordinates, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw.2,
        one_smul, p]
    · simp only [val_coneCoordinates, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw.2,
        one_smul, hf]
      rw [hG _ (hmem hw), ← hA, map_sum]
      simp only [map_smul]
  · rw [Finset.mem_insert, not_or] at hv
    simp [val_coneCoordinates, p, hPs a v hv.2, hv.1]
  · rw [Finset.mem_insert, not_or] at hv
    rw [val_coneCoordinates, Pi.add_apply, Pi.single_eq_of_ne hv.1, add_zero, hf]
    refine Fin.lastCases (by simp [hPl]) (fun j => ?_) a
    rw [hAj, Pi.smul_apply, hsupp j v hv.2, smul_zero]
  · have h := congrArg (Finset.erase · K.nextVertex) (eq_insert_of_coneCoordinates hx)
    rw [herase hsT, Finset.erase_insert fun h => K.nextVertex_notMem (mem_support.1 h).1] at h
    obtain ⟨σ, hσ, hc⟩ := hsT
    exact ⟨σ, (congrArg K.label h.symm).trans hσ, by omega⟩

/-- Close to the apex an open embedding of cones that keeps the strata and is linear there is the
cone of a linear chart, up to positive factors at the vertices. -/
theorem exists_linearChart_of_linear [Nonempty K.Space] (hρ : 0 < ρ) (hρR : ρ < R)
    {f : K.cone (Iio R) → S.cone (Iic 1)} (hf : IsOpenEmbedding f)
    (hk : ∀ y, (K.coneCoordinates _).KeepsAt (S.coneCoordinates _) f y) {G : ℕ → ℕ → ℝ}
    (hG : ∀ y, y.1 ∈ K.cone (Iic ρ) → (f y).1 = ∑ v ∈ K.vertexFinset, y.1 v • G v) :
    ∃ (m : ℕ → ℝ) (u : ℕ → ℕ → ℝ) (C : K.Space ≃ₜ S.Space), (∀ v, 0 < m v) ∧
      IsLinearChart K S u C ∧ ∀ v ∈ K.vertexFinset, G v = m v • u v := by
  classical
  let A : (ℕ → ℝ) →ₗ[ℝ] ℕ → ℝ :=
    ∑ v ∈ K.vertexFinset, (LinearMap.proj v : (ℕ → ℝ) →ₗ[ℝ] ℝ).smulRight (G v)
  have hA (y : ℕ → ℝ) : A y = ∑ v ∈ K.vertexFinset, y v • G v := by simp [A, LinearMap.sum_apply]
  -- close to the apex the map is linear
  have hfA {z : ℕ → ℝ} (hz : z ∈ K.cone univ) {t : ℝ} (ht : 0 ≤ t)
      (hz' : t * ∑ v ∈ K.vertexFinset, z v ≤ ρ) : ∃ p, p.1 = t • z ∧ (f p).1 = t • A z := by
    obtain ⟨x, s, -, h0, rfl⟩ := hz
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, x.2.2.2.2, mul_one] at hz'
    refine ⟨⟨t • s • x.1, x, t * s, hz'.trans_lt hρR, mul_nonneg ht h0, mul_smul t s x.1⟩, rfl, ?_⟩
    rw [hG _ ⟨x, t * s, hz', mul_nonneg ht h0, mul_smul t s x.1⟩, ← hA, map_smul]
  have hpos {z : ℕ → ℝ} (hz : z ∈ K.cone univ) : 0 ≤ ∑ v ∈ K.vertexFinset, z v :=
    Finset.sum_nonneg fun v _ => nonneg_of_mem_cone hz v
  have hsmall {z : ℕ → ℝ} (hz : z ∈ K.cone univ) {b : ℝ} (hb : ∑ v ∈ K.vertexFinset, z v ≤ b) :
      ∃ p, p.1 = (ρ / (b + 1)) • z ∧ (f p).1 = (ρ / (b + 1)) • A z := by
    have := hpos hz
    refine hfA hz (div_nonneg hρ.le (by linarith)) ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    exact mul_le_mul_of_nonneg_left (by linarith) hρ.le
  have hinj : InjOn A (K.cone univ) := fun z hz z' hz' h => by
    have h0 := hpos hz
    have h0' := hpos hz'
    obtain ⟨p, hp, hfp⟩ := hsmall hz (le_add_of_nonneg_right h0')
    obtain ⟨p', hp', hfp'⟩ := hsmall hz' (le_add_of_nonneg_left h0)
    have : p = p' := hf.injective (Subtype.ext (by rw [hfp, hfp', h]))
    exact smul_right_injective _ (by positivity) (hp.symm.trans ((congrArg _ this).trans hp'))
  have hsmul {T : StratifiedComplex L (c + 1)} {J : Set ℝ} {y : ℕ → ℝ} (hy : y ∈ T.cone J) {t : ℝ}
      (ht : 0 ≤ t) : t • y ∈ T.cone univ := by
    obtain ⟨x, s, -, h0, rfl⟩ := hy
    exact ⟨x, t * s, trivial, mul_nonneg ht h0, mul_smul t s x.1⟩
  have hsurj (x : S.Space) : ∃ z ∈ K.cone univ, A z = x.1 := by
    obtain ⟨x₀⟩ := ‹Nonempty K.Space›
    let p₀ : K.cone (Iio R) := ⟨0, x₀, 0, hρ.trans hρR, le_rfl, zero_smul _ _⟩
    have hp₀ : (f p₀).1 = 0 := (hG p₀ ⟨x₀, 0, hρ.le, le_rfl, zero_smul _ _⟩).trans (by simp [p₀])
    have hO : f '' {p | ∑ v ∈ K.vertexFinset, p.1 v < ρ} ∈ 𝓝 (f p₀) :=
      (hf.isOpenMap _ (isOpen_lt (continuous_finsetSum _ fun v _ =>
        (continuous_apply v).comp continuous_subtype_val) continuous_const)).mem_nhds
          (mem_image_of_mem f (by simpa [p₀] using hρ))
    rw [nhds_subtype_eq_comap, hp₀] at hO
    have hx : Tendsto (fun δ : ℝ => δ • x.1) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun δ : ℝ => δ • x.1) (𝓝 0) (𝓝 ((0 : ℝ) • x.1)) :=
        (continuous_id.smul continuous_const).tendsto 0
      rw [zero_smul] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨δ, hδ, h0, h1⟩ := ((hx.eventually (eventually_comap.1 hO)).and
      ((eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (Iic_mem_nhds one_pos))))).exists
    obtain ⟨p, hp, hpx⟩ := hδ ⟨δ • x.1, x, δ, h1, le_of_lt h0, rfl⟩ rfl
    have h0 : 0 < δ := h0
    refine ⟨δ⁻¹ • p.1, hsmul p.2 (inv_pos.2 h0).le, ?_⟩
    rw [map_smul, hA, ← hG p ((mem_cone_iff p.2).2 (mem_Iic.2 (le_of_lt hp))), hpx,
      inv_smul_smul₀ h0.ne']
  have hmem {z : ℕ → ℝ} (hz : z ∈ K.cone univ) : A z ∈ S.cone univ ∧
      S.label (S.support (A z)) = K.label (K.support z) := by
    have h0 := hpos hz
    obtain ⟨p, hp, hfp⟩ := hsmall hz le_rfl
    have ht : 0 < ρ / (∑ v ∈ K.vertexFinset, z v + 1) := by positivity
    constructor
    · rw [← inv_smul_smul₀ ht.ne' (A z), ← hfp]
      exact hsmul (f p).2 (inv_pos.2 ht).le
    · have h := (hk p).label_eq.self_of_nhds
      change S.label (S.support (f p).1) = K.label (K.support p.1) at h
      have hs (T : StratifiedComplex L (c + 1)) (y : ℕ → ℝ) :
          T.support ((ρ / (∑ v ∈ K.vertexFinset, z v + 1)) • y) = T.support y :=
        Finset.filter_congr fun v _ => by simp [ht.ne']
      rwa [hp, hfp, hs, hs] at h
  have hK (y : K.Space) : y.1 ∈ K.cone univ := ⟨y, 1, trivial, zero_le_one, one_smul _ _⟩
  let σ (v : ℕ) : ℝ := ∑ l ∈ S.vertexFinset, G v l
  let m (v : ℕ) : ℝ := if v ∈ K.vertexFinset then σ v else 1
  have hm (v : ℕ) : 0 < m v := by
    by_cases hv : v ∈ K.vertexFinset
    · let e : K.Space := ⟨_, single_mem_points (mem_vertexFinset.1 hv)⟩
      have he : A (Pi.single v 1) = G v := by
        rw [hA, Finset.sum_eq_single_of_mem v hv fun w _ hw => by
          rw [Pi.single_eq_of_ne hw, zero_smul], Pi.single_eq_same, one_smul]
      obtain ⟨x, t, -, h0, h⟩ := (hmem (hK e)).1
      have hσ : σ v = t := by
        simp only [σ, ← he, show A (Pi.single v 1) = t • x.1 from h.symm, Pi.smul_apply,
          smul_eq_mul, ← Finset.mul_sum, x.2.2.2.2, mul_one]
      rw [show m v = t from (if_pos hv).trans hσ]
      refine h0.lt_of_ne' fun h1 => ?_
      have := hinj (hK e) ⟨e, 0, trivial, le_rfl, rfl⟩ (by rw [← h, h1, map_smul]; simp)
      simpa [e] using congrFun this v
    · simp [m, hv]
  let z (y : ℕ → ℝ) : ℕ → ℝ := fun v => (m v)⁻¹ * y v
  have hz {y : ℕ → ℝ} (hy : y ∈ K.cone univ) : z y ∈ K.cone univ :=
    mem_cone_of_ne_zero_iff hy (fun v => mul_nonneg (inv_pos.2 (hm v)).le (nonneg_of_mem_cone hy v))
      (fun v => by simp [z, (hm v).ne']) trivial
  have hzs (w : ℕ → ℝ) : ∑ l ∈ S.vertexFinset, A (z w) l = ∑ v ∈ K.vertexFinset, w v := by
    simp only [hA, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [← Finset.mul_sum, show ∑ l ∈ S.vertexFinset, G v l = m v by simp [m, σ, hv], mul_right_comm,
      inv_mul_cancel₀ (hm v).ne', one_mul]
  have hpt {T : StratifiedComplex L (c + 1)} {y : ℕ → ℝ} (hy : y ∈ T.cone univ)
      (h : ∑ v ∈ T.vertexFinset, y v = 1) : y ∈ T.points := by
    obtain ⟨x, t, -, -, rfl⟩ := hy
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, x.2.2.2.2, mul_one] at h
    rw [h, one_smul]
    exact x.2
  let C (y : K.Space) : S.Space :=
    ⟨A (z y.1), hpt (hmem (hz (hK y))).1 ((hzs y.1).trans y.2.2.2.2)⟩
  have hCe (y : K.Space) : (C y).1 = evalAt K (fun v => (m v)⁻¹ • G v) y :=
    (hA _).trans (Finset.sum_congr rfl fun v _ => by rw [smul_smul, mul_comm])
  have hC : Continuous C := IsInducing.subtypeVal.continuous_iff.2 <| by
    rw [show Subtype.val ∘ C = _ from funext hCe]
    exact continuous_finsetSum _ fun v _ => ((continuous_apply v).comp
      continuous_subtype_val).smul continuous_const
  have hCb : Function.Bijective C := by
    refine ⟨fun y y' h => ?_, fun x => ?_⟩
    · have := hinj (hz (hK y)) (hz (hK y')) (congrArg Subtype.val h)
      exact Subtype.ext (funext fun v =>
        mul_left_cancel₀ (inv_pos.2 (hm v)).ne' (congrFun this v))
    · obtain ⟨w, hw, hwx⟩ := hsurj x
      have hzw : z (fun v => m v * w v) = w := funext fun v => inv_mul_cancel_left₀ (hm v).ne' _
      refine ⟨⟨fun v => m v * w v, hpt (mem_cone_of_ne_zero_iff hw (fun v => mul_nonneg (hm v).le
        (nonneg_of_mem_cone hw v)) (fun v => by simp [(hm v).ne']) trivial) ?_⟩,
        Subtype.ext (by simp only [C, hzw, hwx])⟩
      rw [← hzs, hzw, hwx, x.2.2.2.2]
  refine ⟨m, fun v => (m v)⁻¹ • G v, hC.homeoOfEquivCompactToT2 (f := Equiv.ofBijective C hCb), hm,
    ⟨hCe, fun y => ?_, fun s t k hs ht hsT htT h h0 => ?_⟩,
    fun v _ => (smul_inv_smul₀ (hm v).ne' _).symm⟩
  · exact (hmem (hz (hK y))).2.trans (congrArg K.label
      (Finset.filter_congr fun v _ => by simp [z, (hm v).ne']))
  · have hd : frameDet t ht (fun j => (m (s.orderEmbOfFin hs j))⁻¹ • G (s.orderEmbOfFin hs j)) =
        (∏ j, (m (s.orderEmbOfFin hs j))⁻¹) * frameDet t ht fun j => G (s.orderEmbOfFin hs j) :=
      Matrix.det_mul_column _ _
    rw [hd] at h0 ⊢
    have := orient_mul_pos_of_linear hρ hρR hk hG hs ht hsT htT (fun j l hl =>
      (smul_eq_zero.1 (h j l hl)).resolve_left (inv_pos.2 (hm _)).ne') (right_ne_zero_of_mul h0)
    have h' := mul_pos (Finset.prod_pos fun j (_ : j ∈ Finset.univ) =>
      inv_pos.2 (hm (s.orderEmbOfFin hs j))) this
    exact lt_of_lt_of_eq h' (by ring)

/-- **Germs of embeddings.**  Close to the apex an open embedding of the ball that keeps the strata
takes the cone of one linear chart, with positive factors at the vertices, to that of another. -/
theorem exists_germ [Nonempty S.Space] {ε : ℝ} (hε : 0 < ε)
    {f : S.cone (Iio (1 + ε)) → S.cone (Iic 1)} (hf : IsOpenEmbedding f)
    (hk : ∀ y, (S.coneCoordinates _).KeepsAt (S.coneCoordinates _) f y) :
    ∃ (K : StratifiedComplex L (c + 1)) (g u : ℕ → ℕ → ℝ) (C C' : K.Space ≃ₜ S.Space)
      (r : ℕ → ℝ) (r₀ : ℝ), IsLinearChart K S g C ∧ IsLinearChart K S u C' ∧ (∀ v, 0 < r v) ∧
      (∀ v, r v ≤ 1) ∧ 0 < r₀ ∧ r₀ < 1 ∧ ∀ (y : K.cone (Iic 1)) (z : S.cone (Iio (1 + ε))),
        z.1 = ∑ v ∈ K.vertexFinset, (r v * y.1 v) • g v →
          (f z).1 = r₀ • ∑ v ∈ K.vertexFinset, y.1 v • u v := by
  classical
  have h0 (y : S.cone (Iio (1 + ε))) (hy : y.1 = 0) : (f y).1 = 0 := by
    have h := (hk y).label_eq.self_of_nhds
    change S.label (S.support (f y).1) = S.label (S.support y.1) at h
    obtain ⟨x, t, -, ht, hx⟩ := (f y).2
    obtain rfl | ht := ht.eq_or_lt
    · rw [← hx, zero_smul]
    rw [← hx, show S.support (t • x.1) = S.support x.1 from
      Finset.filter_congr fun v _ => by simp [ht.ne'], hy,
      show S.support (0 : ℕ → ℝ) = ∅ by simp [support], S.label_empty] at h
    have := mem_faces.1 x.2.2.2.1
    rw [h] at this
    exact absurd this (by simp)
  have hR : 0 < 1 + ε := by linarith
  obtain ⟨ρ, F, B, hρ, hρR, hF, hray⟩ :=
    exists_eq_smul hR hf.continuous (fun y => (hk y).isPL) h0
  let q (x : S.Space) : S.cone (Iio (1 + ε)) := ⟨ρ • x.1, x, ρ, hρR, hρ.le, rfl⟩
  have hq (x : S.Space) : F x = ρ⁻¹ • (f (q x)).1 := by
    rw [hray x ρ hρ.le le_rfl (q x) rfl, inv_smul_smul₀ hρ.ne']
  obtain ⟨K, g, G, C, H, hG⟩ := exists_linearChart_of_selection S (f := F) (F := S.vertexFinset)
    (A := B.image LinearMap.toAffineMap) (by
      rw [show F = _ from funext hq]
      exact (continuous_subtype_val.comp (hf.continuous.comp
        ((continuous_subtype_val.const_smul ρ).subtype_mk _))).const_smul ρ⁻¹)
    (fun x v hv => by rw [hq, Pi.smul_apply, eq_zero_of_mem_cone (f (q x)).2 hv, smul_zero])
    fun x => let ⟨b, hb, h⟩ := hF x; ⟨_, Finset.mem_image_of_mem _ hb, h⟩
  obtain ⟨a, ha, ha'⟩ := exists_coneChart H (Iio (1 + ε))
  have : Nonempty K.Space := ‹Nonempty S.Space›.map C.symm
  have hG' (y : K.cone (Iio (1 + ε))) (hy : y.1 ∈ K.cone (Iic ρ)) :
      ((f ∘ a) y).1 = ∑ v ∈ K.vertexFinset, y.1 v • G v := by
    obtain ⟨x, t, ht, h0, hx⟩ := hy
    have hs (g : ℕ → ℕ → ℝ) : ∑ v ∈ K.vertexFinset, y.1 v • g v = t • evalAt K g x := by
      simp only [← hx, evalAt, Finset.smul_sum, Pi.smul_apply, smul_eq_mul, mul_smul]
    rw [hs, ← hG, ← hray (C x) t h0 ht (a y) (by rw [ha, hs, H.eval]), Function.comp_apply]
  obtain ⟨m, u, C', hm, H', hu⟩ := exists_linearChart_of_linear hρ hρR (hf.comp a.isOpenEmbedding)
    (fun y => (hk _).comp (ha'.keepsAt y)) hG'
  -- small factors
  have hm' : 0 ≤ ∑ v ∈ K.vertexFinset, (m v)⁻¹ :=
    Finset.sum_nonneg fun v _ => (inv_pos.2 (hm v)).le
  obtain ⟨r₀, h₀, h₁⟩ := exists_between
    (div_pos (lt_min hρ one_pos) (add_pos_of_nonneg_of_pos hm' one_pos))
  rw [lt_div_iff₀ (by linarith)] at h₁
  have hr {v : ℕ} (hv : v ∈ K.vertexFinset) : r₀ * (m v)⁻¹ ≤ min ρ 1 := by
    have := Finset.single_le_sum (fun v _ => (inv_pos.2 (hm v)).le) hv
    nlinarith
  let r (v : ℕ) : ℝ := if v ∈ K.vertexFinset then r₀ * (m v)⁻¹ else 1
  have hr0 (v : ℕ) : 0 < r v := by
    by_cases hv : v ∈ K.vertexFinset
    · simpa [r, hv] using mul_pos h₀ (inv_pos.2 (hm v))
    · simp [r, hv]
  refine ⟨K, g, u, C, C', r, r₀, H, H', hr0, fun v => ?_, h₀, ?_, fun y z hz => ?_⟩
  · by_cases hv : v ∈ K.vertexFinset
    · simpa [r, hv] using (hr hv).trans (min_le_right _ _)
    · simp [r, hv]
  · have := min_le_right ρ 1
    nlinarith
  have hw : (fun v => r v * y.1 v) ∈ K.cone (Iic ρ) := by
    refine mem_cone_of_ne_zero_iff y.2 (fun v => mul_nonneg (hr0 v).le (nonneg_of_mem_cone y.2 v))
      (fun v => by simp [(hr0 v).ne']) (le_trans (Finset.sum_le_sum fun v hv => ?_)
        ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_of_le_one_right hρ.le
          ((mem_cone_iff y.2).1 y.2))))
    exact mul_le_mul_of_nonneg_right (by simpa [r, hv] using (hr hv).trans (min_le_left _ _))
      (nonneg_of_mem_cone y.2 v)
  have hw' : (fun v => r v * y.1 v) ∈ K.cone (Iio (1 + ε)) :=
    let ⟨x, t, h, h'⟩ := hw; ⟨x, t, h.trans_lt hρR, h'⟩
  rw [show z = a ⟨_, hw'⟩ from Subtype.ext (by rw [hz, ha])]
  refine (hG' ⟨_, hw'⟩ hw).trans ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [hu v hv, smul_smul, smul_smul]
  congr 1
  have := (hm v).ne'
  simp only [r, hv, if_true]
  field_simp

end DefectTQFT.StratifiedComplex
