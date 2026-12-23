/-
The labels of the classes of the auxiliary quadruple and the sectors of its first pair.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxLabels

/-!
# Labels of discs and triangles

The domains of triangles of the auxiliary quadruple have their labels on lines: `l = 0` without
the auxiliary family, `k = 0` without the middle one, `k = l` without the longitude, and without
the meridian `k + l` is `0` or `1` by the crossing of the auxiliary and the middle curve on the
torus at the first corner.  The domains of discs have label zero, and none joins the two crossings.

## Main definitions

* `FloerAnalysis.Surgery.TriangleFrame.lowCrossing`: the crossing where the sum is zero.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.label_of_triangle_upper`, `label_of_triangle_meridian`,
  `label_of_triangle_middle`, `label_of_triangle_longitude`: the four triples.
* `FloerAnalysis.Surgery.TriangleFrame.label_of_disc`: the six pairs.
-/

open Set Filter Topology Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Surgery

section Window

variable {ε : ℝ}

/-- Full periods of the first coordinate are full turns. -/
theorem auxAngle_add_intCast (u : ℝ) (m : ℤ) :
    auxAngle ε (u + m) = auxAngle ε u + m * (2 * π) := by
  rw [auxAngle, auxAngle, squeeze_add_intCast]
  ring

/-- The angles increase with the first coordinate. -/
theorem strictMono_auxAngle (hε : 0 < ε) (hε' : ε ≤ 1) : StrictMono (auxAngle ε) := fun _ _ h =>
  mul_lt_mul_of_pos_left (strictMono_squeeze (by norm_num) (by norm_num) hε hε' h) Real.two_pi_pos

/-- The values of the window. -/
theorem auxWindow_auxAngle (hε : 0 < ε) (hε' : ε ≤ 1) {u : ℝ} (m : ℤ) :
    (u - m ∈ Ico (3 / 20 : ℝ) (1 / 2) → auxWindow ε (auxAngle ε u) = 1) ∧
      (u - m ∈ Ico (1 / 2 : ℝ) (23 / 20) → auxWindow ε (auxAngle ε u) = 0) := by
  have hmono := strictMono_auxAngle hε hε'
  have hlast : auxAngle ε (3 / 20) + 2 * π = auxAngle ε (23 / 20) := by
    rw [show (23 / 20 : ℝ) = 3 / 20 + ((1 : ℤ) : ℝ) by norm_num, auxAngle_add_intCast]
    simp
  have he : auxWindow ε (auxAngle ε u) = auxWindow ε (auxAngle ε (u - m)) := by
    rw [auxWindow, auxWindow, ← HS.windowCount_add_int_mul _ _ (auxAngle ε (u - m)) m,
      ← auxAngle_add_intCast, sub_add_cancel]
  constructor <;> intro h <;> rw [he, auxWindow]
  · exact HS.windowCount_eq_one (hlast ▸ hmono (by norm_num))
      ⟨hmono.monotone h.1, hmono h.2⟩
  · exact HS.windowCount_eq_zero (hmono.monotone (by norm_num))
      ⟨hmono.monotone h.1, hlast ▸ hmono h.2⟩

end Window

/-- A point of a tuple on the torus of a family is on the family. -/
theorem mem_circleSet_of_mem_points {S : Type*} [TopologicalSpace S] {d : ℕ}
    {c : Fin d → Circle → S} {x : SymmetricProductSpace S d}
    (hx : x ∈ HeegaardFloer.torus (range ∘ c)) {p : S}
    (hp : p ∈ SymmetricProductSpace.points x) : p ∈ circleSet c := by
  obtain ⟨q, hq, rfl⟩ := hx
  obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hp
  exact mem_iUnion.2 ⟨k, hq k⟩

namespace TriangleFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)
  {ε : ℝ}

/-- The crossing of the auxiliary and the middle curve on the torus inside the window. -/
def lowCrossing (ε : ℝ) : S :=
  F.squeezedTorus ε (13 / 40, -(1 / 40))

/-- The window at a point of the auxiliary circle that is on one of the three upper families. -/
theorem auxWindow_of_mem (hε : 0 < ε) (hε' : ε ≤ 1) (hε2 : ε < 1 / 2) (hr : ε ≤ F.radius) {s : ℝ}
    {j : Fin 4}
    (h : F.auxSystem hε hε' (Fin.last t) (Circle.exp s) ∈ circleSet (F.auxFamilies hε hε' j)) :
    (j = 1 → auxWindow ε s = 0) ∧ (j = 3 → auxWindow ε s = 1) ∧
      (j = 2 → (F.auxSystem hε hε' (Fin.last t) (Circle.exp s) = F.lowCrossing ε →
          auxWindow ε s = 1) ∧
        (F.auxSystem hε hε' (Fin.last t) (Circle.exp s) ≠ F.lowCrossing ε →
          auxWindow ε s = 0)) := by
  obtain ⟨u, rfl⟩ : ∃ u, auxAngle ε u = s := ⟨(squeezeHomeo (η := 1 / 8) (by norm_num) (by norm_num)
    hε hε').symm (s / (2 * π)), by
      rw [auxAngle, ← squeezeHomeo_apply (η := 1 / 8) (by norm_num) (by norm_num) hε hε',
        Homeomorph.apply_symm_apply, mul_div_cancel₀ _ Real.two_pi_pos.ne']⟩
  rw [F.auxSystem_last_auxAngle hε hε' u] at h ⊢
  have hx : squeezePair ε (u, u - 7 / 20) ∈ cross F.radius :=
    squeezePair_mem_cross hε (by linarith) (mem_bands_of_sub_eq (m := 0) (by simp))
  obtain ⟨m, hm⟩ := (F.squeezedTorus_mem_auxFamilies_iff hε hε' hε2 hr hx j).1 h
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    simp [auxAlong, auxAcross, auxOffset] at hm
    exact (auxWindow_auxAngle hε hε' (m - 1)).2 (by rw [hm]; push_cast; constructor <;> linarith)
  · rintro rfl
    simp [auxAlong, auxAcross, auxOffset] at hm
    refine (auxWindow_auxAngle hε hε' m).1 ?_
    constructor <;> linarith
  · rintro rfl
    simp [auxAlong, auxAcross, auxOffset] at hm
    obtain ⟨n, rfl | rfl⟩ := Int.even_or_odd' m
    · push_cast at hm
      have hu : u = 13 / 40 + n := by linarith
      refine ⟨fun _ => (auxWindow_auxAngle hε hε' n).1 (by rw [hu]; constructor <;> linarith),
        fun hne => absurd ?_ hne⟩
      rw [hu, lowCrossing, ← F.squeezedTorus_periodic (ε := ε) (13 / 40, -(1 / 40)) n n]
      congr 2
      ring
    · push_cast at hm
      have hu : u = 33 / 40 + n := by linarith
      refine ⟨fun e => ?_, fun _ =>
        (auxWindow_auxAngle hε hε' n).2 (by rw [hu]; constructor <;> linarith)⟩
      obtain ⟨⟨k, hk⟩, -⟩ := F.squeezedTorus_injective hε hε' hx
        (squeezePair_mem_cross hε (by linarith) (Or.inl ⟨0, by norm_num [abs_lt]⟩)) e
      simp only [hu] at hk
      have h1 : ((k - n : ℤ) : ℝ) = 1 / 2 := by push_cast; linarith
      have h2 : ((2 * (k - n) : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; push_cast at h1; linarith
      have h3 : 2 * (k - n) = 1 := by exact_mod_cast h2
      omega

variable {x y v : SymmetricProductSpace S (t + 1)} {f : S → ℤ}

/-- The union of three of the four families avoids the remaining one. -/
theorem union_subset_biUnion (hε : 0 < ε) (hε' : ε ≤ 1) {a b c : Fin 4} {A : Set (Fin 4)}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) :
    circleSet (F.auxFamilies hε hε' a) ∪ circleSet (F.auxFamilies hε hε' b) ∪
        circleSet (F.auxFamilies hε hε' c) ⊆
      ⋃ i ∈ A, circleSet (F.auxFamilies hε hε' i) :=
  union_subset (union_subset (subset_biUnion_of_mem (u := fun i => circleSet (F.auxFamilies hε hε' i)) ha)
    (subset_biUnion_of_mem (u := fun i => circleSet (F.auxFamilies hε hε' i)) hb))
    (subset_biUnion_of_mem (u := fun i => circleSet (F.auxFamilies hε hε' i)) hc)

/-- **Meridian, middle family and longitude.** -/
theorem label_of_triangle_upper (hε : 0 < ε) (hε' : ε ≤ 1) (hε2 : ε < 1 / 2) (hr : ε ≤ F.radius)
    (h : HS.IsTriangleDomain (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 2)
      (F.auxFamilies hε hε' 3) x y v f) : (F.label ε f).2 = 0 :=
  F.label_snd_eq_zero (Plus.constant_of_isTriangleDomain h) hε hε' hε2 hr
    (F.union_subset_biUnion hε hε' (by simp) (by simp) (by simp))

/-- **The triple without the middle family.** -/
theorem label_of_triangle_middle (hε : 0 < ε) (hε' : ε ≤ 1) (hε2 : ε < 1 / 2) (hr : ε ≤ F.radius)
    (h : HS.IsTriangleDomain (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1)
      (F.auxFamilies hε hε' 3) x y v f) : (F.label ε f).1 = 0 :=
  F.label_fst_eq_zero (Plus.constant_of_isTriangleDomain h) hε hε' hε2 hr
    (F.union_subset_biUnion hε hε' (by simp) (by simp) (by simp))

/-- **The triple without the longitude.** -/
theorem label_of_triangle_longitude (hε : 0 < ε) (hε' : ε ≤ 1) (hε2 : ε < 1 / 2)
    (hr : ε ≤ F.radius)
    (h : HS.IsTriangleDomain (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1)
      (F.auxFamilies hε hε' 2) x y v f) : (F.label ε f).1 = (F.label ε f).2 :=
  F.label_fst_eq_snd (Plus.constant_of_isTriangleDomain h) hε hε' hε2 hr
    (F.union_subset_biUnion hε hε' (by simp) (by simp) (by simp))

variable [RiemannSurface S]

/-- The window at the angles of a corner on the auxiliary family and another one. -/
theorem auxWindow_corner (hε : 0 < ε) (hε' : ε ≤ 1) (hε4 : ε < 1 / 4) (hr : ε ≤ F.radius)
    {x : SymmetricProductSpace S (t + 1)} {s s' : Fin (t + 1) → ℝ} {j : Fin 4}
    (hs : SymmetricProductSpace.mk (fun k => F.auxFamilies hε hε' 0 k (Circle.exp (s k))) = x)
    (hs' : SymmetricProductSpace.mk (fun k => F.auxFamilies hε hε' j k (Circle.exp (s' k))) = x) :
    (j = 1 → auxWindow ε (s (Fin.last t)) = 0) ∧ (j = 3 → auxWindow ε (s (Fin.last t)) = 1) ∧
      (j = 2 → (F.lowCrossing ε ∈ SymmetricProductSpace.points x →
          auxWindow ε (s (Fin.last t)) = 1) ∧
        (F.lowCrossing ε ∉ SymmetricProductSpace.points x →
          auxWindow ε (s (Fin.last t)) = 0)) := by
  have hlast : F.auxSystem hε hε' (Fin.last t) (Circle.exp (s (Fin.last t))) ∈
      SymmetricProductSpace.points x := hs ▸ SymmetricProductSpace.mem_points_mk.2 ⟨_, rfl⟩
  obtain ⟨h1, h3, h2⟩ := F.auxWindow_of_mem hε hε' (by linarith) hr (s := s (Fin.last t))
    (mem_circleSet_of_mem_points ⟨_, fun k => mem_range_self _, hs'⟩ hlast)
  refine ⟨h1, h3, fun hj => ?_⟩
  obtain ⟨hlow, hhigh⟩ := h2 hj
  refine ⟨fun hx => hlow ?_, fun hx => hhigh fun e => hx (e ▸ hlast)⟩
  rw [← hs, SymmetricProductSpace.mem_points_mk] at hx
  obtain ⟨k, hk⟩ := hx
  have hd := F.isCurveFamily_auxFamilies hε hε' (by linarith) hr 0
  have hoct : ((13 / 40 : ℝ), (-(1 / 40) : ℝ)) ∈ octagon := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> constructor <;> norm_num
  have hmem : F.lowCrossing ε ∈ range (F.auxFamilies hε hε' 0 (Fin.last t)) :=
    (F.squeezedTorus_mem_last_iff hε hε' hε4 hr hoct 0).1.2
      (by norm_num [auxAlong, auxAcross, auxOffset])
  obtain rfl : k = Fin.last t := by_contra fun hne =>
    disjoint_left.1 (hd.disjoint hne) ⟨_, hk⟩ hmem
  exact hk

/-- **The triple without the meridian**: the sum is decided by the sector of the first corner. -/
theorem label_of_triangle_meridian (hε : 0 < ε) (hε' : ε ≤ 1) (hε4 : ε < 1 / 4)
    (hr : ε ≤ F.radius)
    (h : HS.IsTriangleDomain (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 2)
      (F.auxFamilies hε hε' 3) x y v f) :
    (F.lowCrossing ε ∈ SymmetricProductSpace.points x →
        (F.label ε f).1 + (F.label ε f).2 = 0) ∧
      (F.lowCrossing ε ∉ SymmetricProductSpace.points x →
        (F.label ε f).1 + (F.label ε f).2 = 1) := by
  obtain ⟨s, r, hs, hr', hjump⟩ := h.lower
  obtain ⟨_, sx, -, hsx, -⟩ := h.upper
  obtain ⟨rv, _, hrv, -⟩ := h.third
  have hclosed : ∀ i, IsClosed (circleSet (F.auxFamilies hε hε' i)) := fun i =>
    isClosed_iUnion_of_finite fun k => (isCompact_range
      ((F.isCurveFamily_auxFamilies hε hε' (by linarith) hr i).continuous k)).isClosed
  have hsum := F.label_fst_add_snd (Plus.constant_of_isTriangleDomain h) hε hε' (by linarith) hr
    (((hclosed 0).union (hclosed 2)).union (hclosed 3))
    (F.union_subset_biUnion hε hε' (by simp) (by simp) (by simp))
    (s := s (Fin.last t)) (r := r (Fin.last t)) fun θ hθ => hjump (Fin.last t) θ fun hm => hθ
      (union_subset (subset_biUnion_of_mem (u := fun i => circleSet (F.auxFamilies hε hε' i))
          (show (2 : Fin 4) ∈ ({0, 1}ᶜ : Set (Fin 4)) by simp))
        (subset_biUnion_of_mem (u := fun i => circleSet (F.auxFamilies hε hε' i))
          (show (3 : Fin 4) ∈ ({0, 1}ᶜ : Set (Fin 4)) by simp)) hm)
  have hv := (F.auxWindow_corner hε hε' hε4 hr hr' hrv).2.1 rfl
  obtain ⟨hlow, hhigh⟩ := (F.auxWindow_corner hε hε' hε4 hr hs hsx).2.2 rfl
  rw [hv] at hsum
  exact ⟨fun hx => by rw [hlow hx] at hsum; exact hsum,
    fun hx => by rw [hhigh hx] at hsum; exact hsum⟩

/-- **Discs of the six pairs** have label zero and keep the sector of the first pair. -/
theorem label_of_disc (hε : 0 < ε) (hε' : ε ≤ 1) (hε4 : ε < 1 / 4) (hr : ε ≤ F.radius)
    {i j : Fin 4} (hij : i < j)
    (hf : ∀ u ∈ (circleSet (F.auxFamilies hε hε' i) ∪ circleSet (F.auxFamilies hε hε' j))ᶜ,
      ∀ u' ∈ connectedComponentIn
        (circleSet (F.auxFamilies hε hε' i) ∪ circleSet (F.auxFamilies hε hε' j))ᶜ u, f u' = f u)
    (hlower : HS.HasEdgeJumps f (F.auxFamilies hε hε' i) (circleSet (F.auxFamilies hε hε' j)) x y)
    (hupper : HS.HasEdgeJumps f (F.auxFamilies hε hε' j) (circleSet (F.auxFamilies hε hε' i)) y x) :
    F.label ε f = 0 ∧ (i = 0 → j = 2 → (F.lowCrossing ε ∈ SymmetricProductSpace.points x ↔
      F.lowCrossing ε ∈ SymmetricProductSpace.points y)) := by
  have hε2 : ε < 1 / 2 := by linarith
  have hC : ∀ A : Set (Fin 4), i ∈ A → j ∈ A →
      circleSet (F.auxFamilies hε hε' i) ∪ circleSet (F.auxFamilies hε hε' j) ⊆
        ⋃ a ∈ A, circleSet (F.auxFamilies hε hε' a) := fun A hi hj =>
    union_subset (subset_biUnion_of_mem (u := fun i => circleSet (F.auxFamilies hε hε' i)) hi)
      (subset_biUnion_of_mem (u := fun i => circleSet (F.auxFamilies hε hε' i)) hj)
  have hclosed : IsClosed (circleSet (F.auxFamilies hε hε' i) ∪
      circleSet (F.auxFamilies hε hε' j)) := by
    refine IsClosed.union ?_ ?_ <;> exact isClosed_iUnion_of_finite fun k => (isCompact_range
      ((F.isCurveFamily_auxFamilies hε hε' hε2 hr _).continuous k)).isClosed
  obtain ⟨s, r, hs, hr', hjump⟩ := hlower
  obtain ⟨sy, sx, hsy, hsx, -⟩ := hupper
  have hadd : i = 0 → j ≠ 1 → (F.label ε f).1 + (F.label ε f).2 =
      auxWindow ε (r (Fin.last t)) - auxWindow ε (s (Fin.last t)) := by
    rintro rfl hj
    refine F.label_fst_add_snd hf hε hε' hε2 hr hclosed (hC _ (by simp) hj) fun θ hθ =>
      hjump (Fin.last t) θ fun hm => hθ (mem_iUnion₂.2 ⟨j, ?_, hm⟩)
    simp [hj, hij.ne']
  have e : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) ∨
      (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by
    fin_cases i <;> fin_cases j <;> simp_all
  rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h1 := F.label_fst_eq_zero hf hε hε' hε2 hr (hC _ (by simp) (by simp))
    have h2 := F.label_fst_eq_snd hf hε hε' hε2 hr (hC _ (by simp) (by simp))
    exact ⟨Prod.ext h1 (h2 ▸ h1), by simp⟩
  · have h2 := F.label_fst_eq_snd hf hε hε' hε2 hr (hC _ (by simp) (by simp))
    have h3 := hadd rfl (by simp)
    obtain ⟨xl, xh⟩ := (F.auxWindow_corner hε hε' hε4 hr hs hsx).2.2 rfl
    obtain ⟨yl, yh⟩ := (F.auxWindow_corner hε hε' hε4 hr hr' hsy).2.2 rfl
    by_cases hx : F.lowCrossing ε ∈ SymmetricProductSpace.points x <;>
      by_cases hy : F.lowCrossing ε ∈ SymmetricProductSpace.points y
    · rw [xl hx, yl hy] at h3
      exact ⟨Prod.ext (by simp only [Prod.fst_zero]; omega) (by simp only [Prod.snd_zero]; omega),
        fun _ _ => iff_of_true hx hy⟩
    · rw [xl hx, yh hy] at h3
      omega
    · rw [xh hx, yl hy] at h3
      omega
    · rw [xh hx, yh hy] at h3
      exact ⟨Prod.ext (by simp only [Prod.fst_zero]; omega) (by simp only [Prod.snd_zero]; omega),
        fun _ _ => iff_of_false hx hy⟩
  · have h1 := F.label_fst_eq_zero hf hε hε' hε2 hr (hC _ (by simp) (by simp))
    have h3 := hadd rfl (by simp)
    rw [(F.auxWindow_corner hε hε' hε4 hr hs hsx).2.1 rfl,
      (F.auxWindow_corner hε hε' hε4 hr hr' hsy).2.1 rfl, h1, zero_add, sub_self] at h3
    exact ⟨Prod.ext h1 h3, by simp⟩
  · have h1 := F.label_snd_eq_zero hf hε hε' hε2 hr (hC _ (by simp) (by simp))
    have h2 := F.label_fst_eq_snd hf hε hε' hε2 hr (hC _ (by simp) (by simp))
    exact ⟨Prod.ext (h2.trans h1) h1, by simp⟩
  · exact ⟨Prod.ext (F.label_fst_eq_zero hf hε hε' hε2 hr (hC _ (by simp) (by simp)))
      (F.label_snd_eq_zero hf hε hε' hε2 hr (hC _ (by simp) (by simp))), by simp⟩
  · exact ⟨Prod.ext (F.label_fst_eq_zero_of_longitude hf hε hε' hε2 hr (hC _ (by simp) (by simp)))
      (F.label_snd_eq_zero hf hε hε' hε2 hr (hC _ (by simp) (by simp))), by simp⟩

end TriangleFrame

end FloerAnalysis.Surgery

end
