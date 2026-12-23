/-
Coordinates on the product of a labelled complex with an interval.
-/
import Canon.Lemmas.DefectTQFT.Bord.Coordinates
import Canon.Lemmas.DefectTQFT.Bord.Union

/-!
# Coordinates of a product with an interval

The product of a labelled complex with an interval has the barycentric coordinates of the complex
and the height, which is put after all of them.  So a stratum of the product is oriented by the
stratum of the complex followed by the direction of the interval.

## Main definitions and results

* `DefectTQFT.StratifiedComplex.prodDet`: determinants in such a product.
* `DefectTQFT.StratifiedComplex.prodCoordinates`: its coordinates.
* `DefectTQFT.StratifiedComplex.keepsAt_prodMap`: monotone changes of the height keep the strata.
-/

open Set Topology Filter

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u}

/-- A number larger than all vertices. -/
def nextVertex (M : StratifiedComplex L c) : ℕ := M.vertexFinset.sup id + 1

theorem lt_nextVertex {M : StratifiedComplex L c} {v : ℕ} (hv : v ∈ M.vertexFinset) :
    v < M.nextVertex :=
  Nat.lt_succ_of_le (Finset.le_sup (f := id) hv)

theorem nextVertex_notMem (M : StratifiedComplex L c) : M.nextVertex ∉ M.vertexFinset :=
  fun h => (lt_nextVertex h).false

/-- The determinant of the coordinates of `k + 1` points of a product with a line: those with
respect to the `k` vertices of `u`, listed increasingly, and then the height. -/
def prodDet {k : ℕ} (u : Finset ℕ) (hu : u.card = k) (q : Fin (k + 1) → (ℕ → ℝ) × ℝ) : ℝ :=
  (Matrix.of fun a b =>
    (Fin.snoc (fun l => (q a).1 (u.orderEmbOfFin hu l)) (q a).2 : Fin (k + 1) → ℝ) b).det

/-- A last element is listed last. -/
theorem orderEmbOfFin_insert {k : ℕ} {u : Finset ℕ} (hu : u.card = k) {v : ℕ}
    (hv : ∀ w ∈ u, w < v) (hs : (insert v u).card = k + 1) :
    ⇑((insert v u).orderEmbOfFin hs) =
      (Fin.snoc (fun l => u.orderEmbOfFin hu l) v : Fin (k + 1) → ℕ) := by
  refine (Finset.orderEmbOfFin_unique hs (fun b => ?_) fun a b hab => ?_).symm
  · refine Fin.lastCases ?_ (fun l => ?_) b <;> simp
  · obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 (hab.trans_le (Fin.le_last b)).ne
    revert hab
    refine Fin.lastCases (fun _ => ?_) (fun b hab => ?_) b
    · simpa using hv _ (Finset.orderEmbOfFin_mem u hu a)
    · simpa using hab

/-- The height as a further coordinate after all others. -/
theorem frameDet_insert {k : ℕ} {u : Finset ℕ} (hu : u.card = k) {v : ℕ} (hv : ∀ w ∈ u, w < v)
    (hs : (insert v u).card = k + 1) (q : Fin (k + 1) → (ℕ → ℝ) × ℝ) :
    frameDet (insert v u) hs (fun a => Function.update (q a).1 v (q a).2) = prodDet u hu q := by
  rw [frameDet, prodDet, orderEmbOfFin_insert hu hv]
  congr 1
  ext a b
  simp only [Matrix.of_apply]
  refine Fin.lastCases ?_ (fun l => ?_) b
  · simp
  · simp [Function.update_of_ne (hv _ (Finset.orderEmbOfFin_mem u hu l)).ne]

/-- An affine change of the heights multiplies the determinant by the slope. -/
theorem prodDet_of_height {k : ℕ} {u : Finset ℕ} (hu : u.card = k) {y : Fin (k + 1) → ℕ → ℝ}
    (hy : ∀ a, ∑ v ∈ u, y a v = 1) {t t' : Fin (k + 1) → ℝ} {α β : ℝ}
    (h : ∀ a, t' a = α * t a + β) :
    prodDet u hu (fun a => (y a, t' a)) = α * prodDet u hu fun a => (y a, t a) := by
  have hsum (a) : ∑ l, y a (u.orderEmbOfFin hu l) = 1 := by
    rw [← hy a]
    conv_rhs => rw [← Finset.map_orderEmbOfFin_univ u hu, Finset.sum_map]
    rfl
  have h1 := Matrix.det_updateCol_sum (Matrix.of fun a b =>
    (Fin.snoc (fun l => y a (u.orderEmbOfFin hu l)) (t a) : Fin (k + 1) → ℝ) b) (Fin.last k)
    (Fin.snoc (fun _ => β) α : Fin (k + 1) → ℝ)
  rw [Fin.snoc_last, smul_eq_mul] at h1
  rw [prodDet, prodDet, ← h1]
  congr 1
  ext a b
  refine Fin.lastCases ?_ (fun l => ?_) b
  · simp [Fin.sum_univ_castSucc, ← Finset.mul_sum, hsum, h]
    ring
  · simp [(Fin.castSucc_lt_last l).ne]

variable {T : Type*} [TopologicalSpace T]

/-- The coordinates of the product of a labelled complex with a space whose points have a height.
The strata are oriented by those of the complex, followed by the height, times `κ`. -/
def prodCoordinates (M : StratifiedComplex L (c + 1)) {h : T → ℝ} (hh : IsEmbedding h)
    (h0 : ∀ t, 0 ≤ h t) (κ : ℤˣ) : Coordinates L c (M.Space × T) where
  val q := Function.update q.1.1 M.nextVertex (h q.2)
  isEmbedding := by
    have hf : Continuous fun q : M.Space × T => Function.update q.1.1 M.nextVertex (h q.2) :=
      (continuous_subtype_val.comp continuous_fst).update _ (hh.continuous.comp continuous_snd)
    have hg : Continuous fun w : ℕ → ℝ => (Function.update w M.nextVertex 0, w M.nextVertex) :=
      (continuous_id.update _ continuous_const).prodMk (continuous_apply _)
    refine .of_comp hf hg ?_
    convert IsEmbedding.subtypeVal.prodMap hh using 1
    funext q
    refine Prod.ext (funext fun v => ?_) (by simp)
    by_cases hv : v = M.nextVertex
    · simp [hv, q.1.2.2.1 _ M.nextVertex_notMem]
    · simp [hv]
  nonneg q v := by
    by_cases hv : v = M.nextVertex
    · simp [hv, h0]
    · simpa [hv] using q.1.2.1 v
  vertices := insert M.nextVertex M.vertexFinset
  val_eq_zero q v hv := by
    rw [Finset.mem_insert, not_or] at hv
    rw [Function.update_of_ne hv.1, q.1.2.2.1 v hv.2]
  weight := ∑ v ∈ M.vertexFinset, LinearMap.proj v
  weight_val q := by
    rw [← q.1.2.2.2.2, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun v hv => Function.update_of_ne (lt_nextVertex hv).ne _ _
  label q := M.labelAt q.1
  card_le q s σ hσ hs := by
    have h1 := M.card_le (s := M.support q.1.1) hσ
    have h2 : s ⊆ insert M.nextVertex (M.support q.1.1) := fun v hv => by
      by_cases hv' : v = M.nextVertex
      · exact hv' ▸ Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem ((ne_zero_iff_mem_support q.1 v).1 (by
          simpa [hv'] using hs v hv))
    have h3 := (Finset.card_le_card h2).trans (Finset.card_insert_le _ _)
    omega
  orient s := κ * M.orient (s.erase M.nextVertex)

section

variable {M : StratifiedComplex L (c + 1)} {h : T → ℝ} {hh : IsEmbedding h} {h0 : ∀ t, 0 ≤ h t}
  {κ : ℤˣ}

theorem val_prodCoordinates (q : M.Space × T) : (M.prodCoordinates hh h0 κ).val q =
    Function.update q.1.1 M.nextVertex (h q.2) :=
  rfl

/-- The coordinates of a product are affine functions of those of the complex and of a height that
is related affinely to the given one. -/
theorem exists_affine_prodCoordinates (M : StratifiedComplex L (c + 1)) (α β : ℝ) :
    ∃ a : (ℕ → ℝ) × ℝ →ᵃ[ℝ] (ℕ → ℝ), ∀ (y : M.Space) (t : ℝ),
      a (y.1, t) = Function.update y.1 M.nextVertex (α * t + β) := by
  refine ⟨(LinearMap.fst ℝ (ℕ → ℝ) ℝ + α • (LinearMap.snd ℝ (ℕ → ℝ) ℝ).smulRight
    (Pi.single M.nextVertex (1 : ℝ))).toAffineMap +
      AffineMap.const ℝ ((ℕ → ℝ) × ℝ) (Pi.single M.nextVertex β : ℕ → ℝ),
    fun y t => funext fun v => ?_⟩
  by_cases hv : v = M.nextVertex
  · simp [hv, y.2.2.1 _ M.nextVertex_notMem]
  · simp [hv]

/-- The coordinates of the complex and a height that is related affinely to the given one are affine
functions of the coordinates of the product. -/
theorem exists_affine_prodCoordinates_symm (M : StratifiedComplex L (c + 1)) (α β : ℝ) :
    ∃ a : (ℕ → ℝ) →ᵃ[ℝ] (ℕ → ℝ) × ℝ, ∀ (y : M.Space) (t : ℝ),
      a (Function.update y.1 M.nextVertex t) = (y.1, α * t + β) := by
  refine ⟨((LinearMap.id - (LinearMap.proj M.nextVertex : (ℕ → ℝ) →ₗ[ℝ] ℝ).smulRight
    (Pi.single M.nextVertex (1 : ℝ))).prod (α • LinearMap.proj M.nextVertex)).toAffineMap +
      AffineMap.const ℝ (ℕ → ℝ) ((0 : ℕ → ℝ), β), fun y t => Prod.ext (funext fun v => ?_) ?_⟩
  · by_cases hv : v = M.nextVertex
    · simp [hv, y.2.2.1 _ M.nextVertex_notMem]
    · simp [hv]
  · simp

/-- The signed volume in a product. -/
theorem vol_prodCoordinates {k : ℕ} {u : Finset ℕ} (hu : u.card = k) (huM : u ⊆ M.vertexFinset)
    (hs : (insert M.nextVertex u).card = k + 1) (q : Fin (k + 1) → M.Space × T) :
    (M.prodCoordinates hh h0 κ).vol (insert M.nextVertex u) hs q =
      ((κ : ℤ) : ℝ) * ((M.orient u : ℤ) : ℝ) * prodDet u hu fun a => ((q a).1.1, h (q a).2) := by
  rw [← frameDet_insert hu (fun w hw => lt_nextVertex (huM hw)) hs, Coordinates.vol]
  simp only [prodCoordinates, Finset.erase_insert fun hN => M.nextVertex_notMem (huM hN)]
  push_cast
  rfl

/-- A simplex of the product of full dimension is the product of a top simplex with the
interval. -/
theorem eq_insert_of_prodCoordinates {q : M.Space × T} {s : Finset ℕ}
    (hq : ∀ v, (M.prodCoordinates hh h0 κ).val q v ≠ 0 ↔ v ∈ s) {σ : Σ i, L i}
    (hσ : M.labelAt q.1 = some σ) (hc : s.card + c = σ.1 + 1) :
    s = insert M.nextVertex (M.support q.1.1) ∧ M.IsTop (M.support q.1.1) := by
  have h1 := M.card_le (s := M.support q.1.1) hσ
  have hN : M.nextVertex ∉ M.support q.1.1 := fun h =>
    M.nextVertex_notMem (Finset.filter_subset _ _ h)
  have hs : s ⊆ insert M.nextVertex (M.support q.1.1) := fun v hv => by
    by_cases hv' : v = M.nextVertex
    · exact hv' ▸ Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem ((ne_zero_iff_mem_support q.1 v).1 (by
        simpa [val_prodCoordinates, hv'] using (hq v).2 hv))
  have h2 := Finset.card_le_card hs
  rw [Finset.card_insert_of_notMem hN] at h2
  exact ⟨Finset.eq_of_subset_of_card_le hs (by rw [Finset.card_insert_of_notMem hN]; omega),
    σ, hσ, by omega⟩

theorem support_subset_of_prodCoordinates {q : M.Space × T} {u : Finset ℕ}
    (hq : ∀ v, (M.prodCoordinates hh h0 κ).val q v ≠ 0 ↔ v ∈ insert M.nextVertex u) :
    M.support q.1.1 ⊆ u := fun v hv => by
  have hvN : v ≠ M.nextVertex := fun h => M.nextVertex_notMem (h ▸ Finset.filter_subset _ _ hv)
  refine (Finset.mem_insert.1 ((hq v).1 ?_)).resolve_left hvN
  rw [val_prodCoordinates, Function.update_of_ne hvN]
  exact (ne_zero_iff_mem_support _ v).2 hv

/-- A frame in a product lies over a top simplex of the complex. -/
theorem exists_of_isFrame {Y : Type*} [TopologicalSpace Y] {E : Coordinates L c Y}
    {f : M.Space × T → Y} {U : Set (M.Space × T)} {k : ℕ} {s t : Finset ℕ}
    {p : Fin k → M.Space × T} (hk : 0 < k) (hs : s.card = k)
    (hp : (M.prodCoordinates hh h0 κ).IsFrame E f U s t p) :
    ∃ (u : Finset ℕ) (m : ℕ), u.card = m ∧ k = m + 1 ∧ s = insert M.nextVertex u ∧ M.IsTop u ∧
      u ⊆ M.vertexFinset ∧ ∀ a, M.support (p a).1.1 ⊆ u := by
  obtain ⟨-, hps, -, σ, hσ, hσc⟩ := hp.vertex ⟨0, hk⟩
  obtain ⟨rfl, hu⟩ := eq_insert_of_prodCoordinates hps hσ (by omega)
  have huM := subset_vertexFinset hu.mem_faces
  exact ⟨_, k - 1, by
    have := Finset.card_insert_of_notMem fun h => M.nextVertex_notMem (huM h)
    omega, by omega, rfl, hu, huM, fun a => support_subset_of_prodCoordinates (hp.vertex a).2.1⟩

/-- A continuous monotone change of the height that is a selection of finitely many affine functions
keeps the strata of a product. -/
theorem keepsAt_prodMap {φ : T → T} (hφ : Continuous φ)
    (hmono : ∀ t t', h t ≤ h t' → h (φ t) ≤ h (φ t')) (A : Finset (ℝ × ℝ))
    (hA : ∀ t, ∃ a ∈ A, h (φ t) = a.1 * h t + a.2) (q : M.Space × T) :
    (M.prodCoordinates hh h0 κ).KeepsAt (M.prodCoordinates hh h0 κ) (Prod.map id φ) q := by
  classical
  let N := M.nextVertex
  let aff (a : ℝ × ℝ) : (ℕ → ℝ) →ᵃ[ℝ] (ℕ → ℝ) :=
    (LinearMap.id + (a.1 - 1) • (LinearMap.proj N : (ℕ → ℝ) →ₗ[ℝ] ℝ).smulRight
      (Pi.single N (1 : ℝ))).toAffineMap + AffineMap.const ℝ (ℕ → ℝ) (Pi.single N a.2 : ℕ → ℝ)
  refine ⟨.of_forall fun y => (continuous_id.prodMap hφ).continuousAt,
    ⟨univ, univ_mem, A.image aff, fun y _ => ?_⟩, .of_forall fun y => rfl, univ, univ_mem,
    fun k s t hs ht p hk hp hv hv' => ?_⟩
  · obtain ⟨a, ha, hay⟩ := hA y.2
    refine ⟨aff a, Finset.mem_image_of_mem _ ha, funext fun v => ?_⟩
    by_cases hv : v = N
    · subst hv
      simp [val_prodCoordinates, aff, N, hay]
      ring
    · simp [val_prodCoordinates, aff, N, hv]
  set D := M.prodCoordinates hh h0 κ
  obtain ⟨-, hps, hpt, σ, hσ, hσc⟩ := hp.vertex ⟨0, hk⟩
  obtain rfl : s = t := (eq_insert_of_prodCoordinates hps hσ (by omega)).1.trans
    (eq_insert_of_prodCoordinates hpt hσ (by omega)).1.symm
  have hslope : ∃ α : ℝ, 0 ≤ α ∧ ∃ β, ∀ a, h (φ (p a).2) = α * h (p a).2 + β := by
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    obtain ⟨a₀, h₀⟩ := Finite.exists_min fun a => h (p a).2
    obtain ⟨a₁, h₁⟩ := Finite.exists_max fun a => h (p a).2
    rcases (h₀ a₁).eq_or_lt with he | hlt
    · refine ⟨0, le_rfl, h (φ (p a₀).2), fun a => ?_⟩
      rw [hh.injective (((h₁ a).trans he.ge).antisymm (h₀ a))]
      ring
    have hd := sub_pos.2 hlt
    refine ⟨(h (φ (p a₁).2) - h (φ (p a₀).2)) / (h (p a₁).2 - h (p a₀).2),
      div_nonneg (sub_nonneg.2 (hmono _ _ hlt.le)) hd.le, h (φ (p a₀).2) -
        (h (φ (p a₁).2) - h (φ (p a₀).2)) / (h (p a₁).2 - h (p a₀).2) * h (p a₀).2, fun a => ?_⟩
    set l := (h (p a).2 - h (p a₀).2) / (h (p a₁).2 - h (p a₀).2)
    have hl0 : 0 ≤ l := div_nonneg (sub_nonneg.2 (h₀ a)) hd.le
    have hl1 : l ≤ 1 := (div_le_one hd).2 (by linarith [h₁ a])
    obtain ⟨x, -, hx, hfx, -⟩ := hp _ (convex_stdSimplex ℝ (Fin k) (single_mem_stdSimplex ℝ a₀)
      (single_mem_stdSimplex ℝ a₁) (sub_nonneg.2 hl1) hl0 (sub_add_cancel _ _))
    have key (z : Fin k → ℕ → ℝ) (v : ℕ) :
        (∑ b, ((1 - l) • (Pi.single a₀ 1 : Fin k → ℝ) + l • (Pi.single a₁ 1 : Fin k → ℝ)) b •
          z b) v = (1 - l) * z a₀ v + l * z a₁ v := by
      simp [Finset.sum_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply]
    have h2 := congrFun hx N
    have h3 := congrFun hfx N
    rw [key] at h2 h3
    simp only [D, val_prodCoordinates, Function.update_self, Prod.map_snd, N] at h2 h3
    have hl : l * (h (p a₁).2 - h (p a₀).2) = h (p a).2 - h (p a₀).2 := div_mul_cancel₀ _ hd.ne'
    rw [hh.injective (a₁ := x.2) (a₂ := (p a).2) (by linarith)] at h3
    rw [h3]
    field_simp
    linear_combination (h (φ (p a₁).2) - h (φ (p a₀).2)) * hl
  obtain ⟨α, hα, β, hαβ⟩ := hslope
  obtain ⟨u, k, huk, rfl, rfl, -, huM, hpu⟩ := exists_of_isFrame hk hs hp
  have hvol : D.vol _ ht (Prod.map id φ ∘ p) = α * D.vol _ hs p := by
    rw [vol_prodCoordinates huk huM, vol_prodCoordinates huk huM, mul_left_comm α]
    exact congrArg _ (prodDet_of_height huk (fun a => sum_eq_one M (p a).1 huM (hpu a)) hαβ)
  rw [hvol] at hv' ⊢
  have h1 : 0 < α := hα.lt_of_ne' (left_ne_zero_of_mul hv')
  nlinarith [mul_self_pos.2 hv]

end

end DefectTQFT.StratifiedComplex

end
