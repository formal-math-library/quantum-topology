/-
The pattern of a region on the page.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.Height

/-!
# The pattern of a region on the page

Where a region stands in the row and how long the row is does not change which of its points are
one point of the page, so a decomposition of the disc with holes fits together as the triangles
of the region in every book.

## Main results

* `FieldTheoryResults.Orbifold.tri_zero_eq_iff`: the points of the first triangles of a region.
* `FieldTheoryResults.Orbifold.IsRegionPattern.eq_iff_tri`: the decomposition in a book.
-/

open Set Function
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
  (Index number row rowStage rowTable rowTable_number rowClockwise bookSchedule bookFlips bookWord
    slots anticlockwise anticlockwise_rowTable after turnover gapLeft gapRight)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n g a : ℕ}

/-- The vertices of the shortest row with `g` slots inside, moved to the slot `a`. -/
def regionShift (ha : 1 ≤ a) (hn : a + g < n) : Vertex (g + 2) → Vertex n
  | .leftEnd k => .leftEnd ⟨k + (a - 1), by omega⟩
  | .rightEnd k => .rightEnd ⟨k + (a - 1), by omega⟩
  | .top => .top
  | .bottom => .bottom
  | .leftUp => .leftUp
  | .leftDown => .leftDown
  | .rightUp => .rightUp
  | .rightDown => .rightDown

/-- The moved vertices are distinct. -/
theorem regionShift_injective (ha : 1 ≤ a) (hn : a + g < n) : Injective (regionShift ha hn) := by
  intro u v e
  cases u <;> cases v <;> simp [regionShift, Fin.ext_iff] at e ⊢ <;> omega

/-- The corners of a region are those of the shortest row, moved. -/
theorem rowTable_regionTri (h : a + g ≤ n) (h₀ : 1 + g ≤ g + 2) (ha : 1 ≤ a) (hn : a + g < n)
    (x : RegionIndex g) : (rowTable n (regionTri h x)).1 =
      regionShift ha hn ∘ (rowTable (g + 2) (regionTri h₀ x)).1 := by
  rcases x with ⟨k, b⟩ | ⟨k, b⟩ <;> simp only [regionTri, rowTable_number] <;> funext l <;>
    simp only [comp_apply, rowClockwise]
  · cases b <;> generalize turnover _ l = m <;> fin_cases m <;>
      simp [row, regionShift, Fin.ext_iff] <;> omega
  · have hL : ∀ {N : ℕ} (j : ℕ) (hj : j < N + 1) (h0 : j ≠ 0),
        gapLeft (n := N) ⟨j, hj⟩ = .rightEnd ⟨j - 1, by omega⟩ := fun j hj h0 => by
      rw [gapLeft, dif_neg (fun e => h0 (congrArg Fin.val e))]
      rfl
    have hR : ∀ {N : ℕ} (j : ℕ) (hj : j < N + 1) (h1 : j < N),
        gapRight (n := N) ⟨j, hj⟩ = .leftEnd ⟨j, h1⟩ := fun j hj h1 => by
      rw [gapRight, dif_neg (fun e => h1.ne (congrArg Fin.val e))]
      rfl
    cases b <;> generalize turnover _ l = m <;> fin_cases m <;>
      simp [row, hL _ _ (show a + (k : ℕ) ≠ 0 by omega), hR _ _ (show a + (k : ℕ) < n by omega),
        hL _ _ (show 1 + (k : ℕ) ≠ 0 by omega), hR _ _ (show 1 + (k : ℕ) < g + 2 by omega),
        regionShift, Fin.ext_iff] <;> omega

/-- Weights in the turned order are those in the given order. -/
theorem weight_turnover {N : ℕ} (T : Fin N → Stages.Ordered (Vertex n)) (i : Fin N)
    (q : stdSimplex ℝ (Fin 3)) :
    weight (fun i => anticlockwise (T i)) i (stdSimplex.map (turnover (T i).2) q) =
      weight (fun i => (T i).1) i q := by
  funext v
  have hw : ∀ l, (stdSimplex.map (turnover (T i).2) q : stdSimplex ℝ (Fin 3))
      (turnover (T i).2 l) = q l := fun l => by
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    simp [Finset.sum_filter, (turnover (T i).2).injective.eq_iff]
  unfold weight
  rw [← Equiv.sum_comp (turnover (T i).2)]
  exact Finset.sum_congr rfl fun l _ => by simp only [hw, Stages.anticlockwise_turnover]

/-- The weights of the row in the given order. -/
abbrev rowPointWeight (i : Fin (4 * (n + 1))) (q : stdSimplex ℝ (Fin 3)) : Vertex n → ℝ :=
  weight (fun i => (rowTable n i).1) i q

/-- One straight point has one family of weights. -/
theorem rowPoint_eq_iff (w : List (Fin (n - 1) × Bool)) {i i' : Fin (4 * (n + 1))}
    {q q' : stdSimplex ℝ (Fin 3)} :
    rowPoint i q = rowPoint i' q' ↔ rowPointWeight i q = rowPointWeight i' q' := by
  refine ⟨fun e => ?_, fun e => point_eq_of_weight_eq _ e⟩
  rw [rowPoint_eq_stage w, rowPoint_eq_stage w] at e
  have h := (triangulates_first w).isPositive.weight_eq e
  have ht := fun i q => weight_turnover (after (rowTable n) ((bookFlips w).take 0)) i q
  rw [ht, ht] at h
  exact h

/-- **Which straight points of a region agree does not depend on the row.** -/
theorem regionPoint_eq_iff (h : a + g ≤ n) (h₀ : 1 + g ≤ g + 2) (ha : 1 ≤ a) (hn : a + g < n)
    {x x' : RegionIndex g} {q q' : stdSimplex ℝ (Fin 3)} :
    regionPoint h x q = regionPoint h x' q' ↔ regionPoint h₀ x q = regionPoint h₀ x' q' := by
  set φ := regionShift ha hn
  have hw : ∀ x q u, rowPointWeight (regionTri h x) q (φ u) = rowPointWeight (regionTri h₀ x) q u :=
    fun x q u => by
      simp only [rowPointWeight, weight, rowTable_regionTri h h₀ ha hn, comp_apply,
        (regionShift_injective ha hn).eq_iff, φ]
  have hz : ∀ x q v, v ∉ range φ → rowPointWeight (regionTri h x) q v = 0 := fun x q v hv =>
    Finset.sum_eq_zero fun l _ => if_neg fun (e : (rowTable n _).1 l = v) => hv
      ⟨_, by rwa [rowTable_regionTri h h₀ ha hn] at e⟩
  rw [regionPoint_eq_rowPoint, regionPoint_eq_rowPoint, regionPoint_eq_rowPoint,
    regionPoint_eq_rowPoint, rowPoint_eq_iff [], rowPoint_eq_iff []]
  refine ⟨fun e => funext fun u => ?_, fun e => funext fun v => ?_⟩
  · rw [← hw, ← hw, e]
  · by_cases hv : v ∈ range φ
    · obtain ⟨u, rfl⟩ := hv
      rw [hw, hw, e]
    · rw [hz _ _ _ hv, hz _ _ _ hv]

/-- A triangle with both ends of a slit among its corners is at that slit. -/
theorem eq_inl_of_corners {x : Index n} {K : Fin n} {l m : Fin 3}
    (hl : row x l = .leftEnd K) (hm : row x m = .rightEnd K) : ∃ b, x = .inl (K, b) := by
  rcases x with ⟨k, b⟩ | ⟨k, b⟩ | b
  · refine ⟨b, ?_⟩
    cases b <;> fin_cases l <;> simp_all [row]
  · exfalso
    have hLl : gapLeft k ≠ .leftEnd K := by rw [gapLeft]; split_ifs <;> simp
    have hRr : gapRight k ≠ .rightEnd K := by rw [gapRight]; split_ifs <;> simp
    have hRl : gapRight k = .leftEnd K → (k : ℕ) = K := by
      rw [gapRight]
      split_ifs <;> intro e <;> simp at e
      simp [← e]
    have hLr : gapLeft k = .rightEnd K → (k : ℕ) = K + 1 := by
      rw [gapLeft]
      split_ifs with h0 <;> intro e <;> simp at e
      simp [← e, Fin.val_pred, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (Fin.val_ne_of_ne h0))]
    have h₁ : gapRight k = .leftEnd K := by
      cases b <;> fin_cases l <;> simp [row] at hl <;> first | exact hl | exact absurd hl hLl
    have h₂ : gapLeft k = .rightEnd K := by
      cases b <;> fin_cases m <;> simp [row] at hm <;> first | exact hm | exact absurd hm hRr
    have := (hRl h₁).symm.trans (hLr h₂)
    omega
  · cases b <;> fin_cases l <;> simp [row] at hl

/-- The upper triangle at a slit has it as an edge with itself above, the lower one not. -/
theorem side_rowStage (k : Fin n) (b : Bool) :
    side (rowStage n) (number n (.inl (k, b))) k = b := by
  have e : rowStage n (number n (.inl (k, b))) = row (.inl (k, b)) := by
    unfold rowStage
    rw [Equiv.symm_apply_apply]
  simp only [side, e]
  cases b <;> simp [row, Fin.exists_fin_succ]

/-- A weight one leaves no others. -/
theorem eq_zero_of_eq_one {q : stdSimplex ℝ (Fin 3)} {l j : Fin 3} (h : q l = 1) (hj : j ≠ l) :
    q j = 0 := by
  have hs := stdSimplex.sum_eq_one q
  have h₀ := stdSimplex.zero_le q
  rw [Fin.sum_univ_three] at hs
  fin_cases l <;> fin_cases j <;> simp at h hj ⊢ <;> linarith [h₀ 0, h₀ 1, h₀ 2]

variable (w : List (Fin (n - 1) × Bool))

/-- **One point of the page**: one straight point, and on a slit one side of it. -/
theorem tri_zero_eq_iff (h : a + g ≤ n) {x x' : RegionIndex g} {q q' : stdSimplex ℝ (Fin 3)} :
    (bookSchedule w).tri 0 (regionTri h x) q = (bookSchedule w).tri 0 (regionTri h x') q' ↔
      IsOnePagePoint h x x' q q' := by
  classical
  set hr := bookSchedule w
  set σ := fun i => turnover (rowTable n i).2
  set i := regionTri h x
  set i' := regionTri h x'
  set p := stdSimplex.map (σ i) q with hp
  set p' := stdSimplex.map (σ i') q' with hp'
  have hq : ∀ j, p (σ i j) = q j := fun j => by
    rw [hp, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    simp [Finset.sum_filter, (σ i).injective.eq_iff]
  have key : hr.tri 0 i q = hr.tri 0 i' q' ↔ weight (rowStage n) i p = weight (rowStage n) i' p' ∧
      ∀ K, OnSlit (rowStage n) i p K → side (rowStage n) i K = side (rowStage n) i' K := by
    rw [← ((hr.isFixedIsotopy_motion 0).bijective 1).1.eq_iff]
    show hr.motion 0 (1, _) = hr.motion 0 (1, _) ↔ _
    rw [hr.motion_tri (Nat.zero_le _), hr.motion_tri (Nat.zero_le _), stage_eq_iff]
    simp only [List.take_zero, Stages.after, List.foldl_nil, anticlockwise_rowTable]
    exact Iff.rfl
  have hwt : ∀ i q, weight (rowStage n) i (stdSimplex.map (σ i) q) = rowPointWeight i q :=
    fun i q => by
    rw [rowPointWeight, ← weight_turnover]
    simp only [anticlockwise_rowTable, σ]
  rw [key, IsOnePagePoint, regionPoint_eq_rowPoint, regionPoint_eq_rowPoint, rowPoint_eq_iff w,
    hp, hp', hwt, hwt]
  refine and_congr_right fun hwq => ?_
  rw [← hwt, ← hwt, ← hp, ← hp'] at hwq
  have hrow : ∀ (k : Fin g) b j, rowStage n (regionTri h (.inl (k, b))) j =
      row (n := n) (.inl (⟨a + k, by omega⟩, b)) j := fun k b j => by simp [regionTri, rowStage]
  refine ⟨fun hs k b hx hx' => ?_, fun hv K hK => ?_⟩
  · subst hx hx'
    by_contra hne
    set K : Fin n := ⟨a + k, by omega⟩
    have hne' : ∀ j, p j ≠ 1 := fun j hj => hne ⟨(σ i).symm j, by
      rw [← hq, Equiv.apply_symm_apply, hj]⟩
    have h0 : weight (rowStage n) i p (if b then .top else .bottom) = 0 := by
      rw [hwq]
      refine Finset.sum_eq_zero fun j _ => if_neg fun e => ?_
      simp only [i', hrow] at e
      cases b <;> fin_cases j <;> simp [row] at e
    rw [← hp] at hs
    clear_value p p'
    have hsum := stdSimplex.sum_eq_one p
    rw [Fin.sum_univ_three] at hsum
    simp only [weight, Fin.sum_univ_three, i, hrow] at h0
    have hs' := hs K
    simp only [OnSlit, OnEdge, weight, Fin.sum_univ_three, i, i', hrow] at hs'
    cases b <;> simp [row, K] at h0 hs' <;>
    · simp only [regionTri, side_rowStage] at hs'
      refine Bool.noConfusion (hs' (by linarith) (fun e => ?_) (fun e => ?_))
      all_goals first
        | exact hne' 0 (by linarith)
        | exact hne' 1 (by linarith)
        | exact hne' 2 (by linarith)
  · have hcor : ∀ {x : RegionIndex g} {r : stdSimplex ℝ (Fin 3)},
        weight (rowStage n) (regionTri h x) r (.leftEnd K) ≠ 0 →
        weight (rowStage n) (regionTri h x) r (.rightEnd K) ≠ 0 →
        ∃ k b, x = .inl (k, b) ∧ (K : ℕ) = a + k := fun {x r} h₁ h₂ => by
      obtain ⟨l, hl, -⟩ := exists_corner h₁
      obtain ⟨m, hm, -⟩ := exists_corner h₂
      obtain ⟨b, e⟩ := eq_inl_of_corners hl hm
      rcases x with ⟨k, c⟩ | ⟨k, c⟩ <;> simp [regionTri, Prod.ext_iff, Fin.ext_iff] at e
      exact ⟨k, c, rfl, e.1.symm⟩
    obtain ⟨k, b, rfl, hk⟩ := hcor hK.2.1 hK.2.2
    obtain ⟨k', b', rfl, hk'⟩ := hcor (hwq ▸ hK.2.1) (hwq ▸ hK.2.2)
    obtain rfl : k = k' := Fin.ext (by omega)
    rcases eq_or_ne b b' with rfl | hb
    · rfl
    · obtain rfl : b' = !b := by cases b <;> cases b' <;> simp_all
      exfalso
      obtain ⟨c, hc⟩ := hv k b rfl rfl
      rw [← hq] at hc
      obtain ⟨l, hl, hl'⟩ := exists_corner hK.2.1
      obtain ⟨m, hm, hm'⟩ := exists_corner hK.2.2
      have hlc : l = σ i c := by_contra fun e => hl' (eq_zero_of_eq_one hc e)
      have hmc : m = σ i c := by_contra fun e => hm' (eq_zero_of_eq_one hc e)
      rw [hlc.trans hmc.symm] at hl
      simp [hl] at hm

/-- **A decomposition fits together as the region in every book.** -/
theorem IsRegionPattern.eq_iff_tri {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
    (hδ : IsRegionPattern g δ) (h : a + g ≤ n) (ha : 1 ≤ a) (hn : a + g < n) {x x' : RegionIndex g}
    {q q' : stdSimplex ℝ (Fin 3)} : δ x q = δ x' q' ↔
      (bookSchedule w).tri 0 (regionTri h x) q = (bookSchedule w).tri 0 (regionTri h x') q' := by
  rw [hδ.glue (by omega), tri_zero_eq_iff w h, IsOnePagePoint, IsOnePagePoint,
    regionPoint_eq_iff h (by omega) ha hn]

end FieldTheoryResults.Orbifold

end
