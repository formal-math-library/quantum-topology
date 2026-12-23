import Canon.Lemmas.BordismPresentation.StringNet.Cells.Cone
import Canon.Lemmas.BordismPresentation.StringNet.Chain.ConeMap
import Canon.Lemmas.BordismPresentation.StringNet.Chain.Subdivide
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.StarDisc

/-!
# A change of the rim of the square

Four times on the rim become the corners of the square by a piecewise affine map of the plane
that keeps the square and its inside. It is the cone over the change of times, linear on the
quarters; on the triangles over the bottom and the top it is the cone of two given stretches.
-/

namespace BordismPresentation.StringNets

open Set BordismPresentation.StringNet

/-- The rim on each quarter of the times. -/
theorem rim_quarter (m : Fin 4) {x : ℝ} (hx : x ∈ Icc ((m.1 : ℝ) / 4) (((m.1 : ℝ) + 1) / 4)) :
    rim x = (![⟨4 * x, 0⟩, ⟨1, 4 * x - 1⟩, ⟨3 - 4 * x, 1⟩, ⟨0, 4 - 4 * x⟩] : Fin 4 → ℂ) m := by
  fin_cases m <;> norm_num at hx ⊢ <;> simp only [rim] <;> split_ifs <;>
    apply Complex.ext <;> simp <;> linarith [hx.1, hx.2]

/-- The distances from the lines of the four sides of the square. -/
def quarterHeight (m : Fin 4) (z : ℂ) : ℝ :=
  ![z.im, 1 - z.re, 1 - z.im, z.re] m

theorem quarterHeight_nonneg (m : Fin 4) {z : ℂ} (hz : z ∈ unitSquare) :
    0 ≤ quarterHeight m z := by
  obtain ⟨⟨a, b⟩, c, d⟩ := hz
  fin_cases m <;> simp [quarterHeight] <;> linarith

theorem quarterHeight_pos (m : Fin 4) {z : ℂ} (hz : z ∈ openUnitSquare) :
    0 < quarterHeight m z := by
  obtain ⟨⟨a, b⟩, c, d⟩ := hz
  fin_cases m <;> simp [quarterHeight] <;> linarith

/-- Points of the rim in its order, the four corners among them, are the corners of the square
seen as a polygon. -/
theorem isPolygon_of_rim {ι : Type*} {s : Set ι} {next : ι → ι} {pos : ι → ℂ} (hs : s.Finite)
    (hmaps : MapsTo next s s) (hnext : InjOn next s) (hpos : InjOn pos s)
    (hside : ∀ i ∈ s, ∃ (m : Fin 4) (a b : ℝ), (m.1 : ℝ) / 4 ≤ a ∧ a < b ∧
      b ≤ ((m.1 : ℝ) + 1) / 4 ∧ pos i = rim a ∧ pos (next i) = rim b)
    (hcorner : ∀ m : Fin 4, ∃ i ∈ s, pos i = rim ((m.1 : ℝ) / 4)) :
    IsPolygon s next pos ∧ polygon s next pos = unitSquare ∧
      openPolygon s next pos = openUnitSquare := by
  have hm4 : ∀ m : Fin 4, (m.1 : ℝ) + 1 ≤ 4 := fun m => by exact_mod_cast m.2
  have hH : ∀ i ∈ s, ∃ (m : Fin 4) (c a : ℝ), 0 < c ∧ (m.1 : ℝ) / 4 ≤ a ∧
      a < ((m.1 : ℝ) + 1) / 4 ∧ pos i = rim a ∧
      ∀ z, sideHeight next pos i z = c * quarterHeight m z := fun i hi => by
    obtain ⟨m, a, b, ha, hab, hb, ea, eb⟩ := hside i hi
    refine ⟨m, 4 * (b - a), a, by linarith, ha, hab.trans_le hb, ea, fun z => ?_⟩
    rw [sideHeight, ea, eb, rim_quarter m ⟨ha, hab.le.trans hb⟩,
      rim_quarter m ⟨ha.trans hab.le, hb⟩]
    fin_cases m <;> simp [cross, quarterHeight] <;> first | ring1 | (left; ring)
  have hsq : ∀ i ∈ s, pos i ∈ unitSquare := fun i hi => by
    obtain ⟨m, c, a, -, ha, ha', e, -⟩ := hH i hi
    rw [e]
    have := hm4 m
    have : (0 : ℝ) ≤ (m.1 : ℝ) := Nat.cast_nonneg _
    exact (rim_mem ⟨by linarith, by linarith⟩).1
  -- each line of the square has a side
  have hline : ∀ m, ∃ i ∈ s, ∃ c > (0 : ℝ), ∀ z,
      sideHeight next pos i z = c * quarterHeight m z := fun m => by
    obtain ⟨i, hi, e⟩ := hcorner m
    obtain ⟨n, c, a, hc, ha, ha', ea, hh⟩ := hH i hi
    refine ⟨i, hi, c, hc, ?_⟩
    have hn0 : (0 : ℝ) ≤ (n.1 : ℝ) := Nat.cast_nonneg _
    have hm0 : (0 : ℝ) ≤ (m.1 : ℝ) := Nat.cast_nonneg _
    have e1 : (m.1 : ℝ) / 4 = a := rim_injOn ⟨by linarith, by linarith [hm4 m]⟩
      ⟨by linarith, by linarith [hm4 n]⟩ (e.symm.trans ea)
    have h1 : (n.1 : ℝ) ≤ m.1 := by linarith
    have h2 : (m.1 : ℝ) < n.1 + 1 := by linarith
    obtain rfl : n = m := Fin.ext (Nat.le_antisymm (by exact_mod_cast h1)
      (Nat.lt_succ_iff.1 (by exact_mod_cast h2)))
    exact hh
  refine ⟨⟨hs, (hcorner 0).imp fun i hi => hi.1, hmaps, hnext, hpos, fun i hi j hj => ?_,
    fun i hi => ?_⟩, ?_, ?_⟩
  · obtain ⟨m, c, a, hc, -, -, -, hh⟩ := hH i hi
    rw [hh]
    exact mul_nonneg hc.le (quarterHeight_nonneg m (hsq j hj))
  · obtain ⟨m, c, a, hc, -, -, -, hh⟩ := hH i hi
    obtain ⟨j, hj, e⟩ := hcorner (![2, 0, 0, 2] m)
    refine ⟨j, hj, ?_⟩
    rw [hh, e]
    exact mul_pos hc (by fin_cases m <;> norm_num [quarterHeight, rim])
  · ext z
    refine ⟨fun hz => ?_, fun hz i hi => ?_⟩
    · have h : ∀ m, 0 ≤ quarterHeight m z := fun m => by
        obtain ⟨i, hi, c, hc, hh⟩ := hline m
        exact nonneg_of_mul_nonneg_right (hh z ▸ hz i hi) hc
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
      simp [quarterHeight] at h0 h1 h2 h3
      exact ⟨⟨h3, h1⟩, h0, h2⟩
    · obtain ⟨m, c, a, hc, -, -, -, hh⟩ := hH i hi
      rw [hh]
      exact mul_nonneg hc.le (quarterHeight_nonneg m hz)
  · ext z
    refine ⟨fun hz => ?_, fun hz i hi => ?_⟩
    · have h : ∀ m, 0 < quarterHeight m z := fun m => by
        obtain ⟨i, hi, c, hc, hh⟩ := hline m
        exact pos_of_mul_pos_right (hh z ▸ hz i hi) hc.le
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
      simp [quarterHeight] at h0 h1 h2 h3
      exact ⟨⟨h3, h1⟩, h0, h2⟩
    · obtain ⟨m, c, a, hc, -, -, -, hh⟩ := hH i hi
      rw [hh]
      exact mul_pos hc (quarterHeight_pos m hz)

/-- The rim is straight on each quarter. -/
theorem rim_lineMap (m : Fin 4) {a b w : ℝ} (ha : a ∈ Icc ((m.1 : ℝ) / 4) (((m.1 : ℝ) + 1) / 4))
    (hb : b ∈ Icc ((m.1 : ℝ) / 4) (((m.1 : ℝ) + 1) / 4)) (hw : w ∈ Icc (0 : ℝ) 1) :
    rim (AffineMap.lineMap a b w) = AffineMap.lineMap (rim a) (rim b) w := by
  rw [rim_quarter m ha, rim_quarter m hb,
    rim_quarter m ((convex_Icc _ _).lineMap_mem ha hb hw)]
  fin_cases m <;> apply Complex.ext <;> simp [AffineMap.lineMap_apply_module] <;> ring

/-- The quarter of a time before `1`. -/
theorem exists_quarter {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    ∃ m : Fin 4, x ∈ Ico ((m.1 : ℝ) / 4) (((m.1 : ℝ) + 1) / 4) := by
  obtain ⟨m, u, hu, rfl⟩ := exists_part_time (q := 4) (by norm_num) hx
  exact ⟨m, by push_cast; linarith [hu.1], by push_cast; linarith [hu.2]⟩

/-- **A change of the rim extends to the square** along the rays from the centre. The marks `T` on
the rim contain the corners and the times that go to corners, and the loop `γ` on the rim is
straight between marks. -/
theorem exists_squareChange {γ : ℝ → ℂ} {T : Set ℝ} (hT : T.Finite) (hTI : T ⊆ Ico 0 1)
    (hcorner : ∀ m : Fin 4, (m.1 : ℝ) / 4 ∈ T) (hγ : InjOn γ T) (hγ1 : γ 1 = γ 0)
    (hcorner' : ∀ m : Fin 4, ∃ x ∈ T, γ x = rim ((m.1 : ℝ) / 4))
    (hstep : ∀ x ∈ T, ∀ u, x < u → u ≤ 1 → (∀ y ∈ T, x < y → u ≤ y) →
      (∃ (n : Fin 4) (a b : ℝ), (n.1 : ℝ) / 4 ≤ a ∧ a < b ∧ b ≤ ((n.1 : ℝ) + 1) / 4 ∧
        γ x = rim a ∧ γ u = rim b) ∧
      ∀ w ∈ Icc (0 : ℝ) 1, γ (AffineMap.lineMap x u w) = AffineMap.lineMap (γ x) (γ u) w) :
    ∃ κ : ℂ → ℂ, Continuous κ ∧ Function.Injective κ ∧ κ '' unitSquare = unitSquare ∧
      κ '' openUnitSquare = openUnitSquare ∧
      (∀ z, PL.IsSignedAffineSelectionAt 1 (id : ℂ → ℂ) κ z) ∧
      (∃ A : Finset (ℂ →ᵃ[ℝ] ℂ), ∀ z, ∃ a ∈ A, κ z = a z) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ l : ℝ, 0 ≤ l → κ (squareCentre + l • (rim x - squareCentre)) =
        squareCentre + l • (γ x - squareCentre) := by
  classical
  have hTstep : ∀ x ∈ T, ∃ u ∈ Ioc x 1, (u ∈ T ∨ u = 1) ∧ ∀ y ∈ T, x < y → u ≤ y := by
    intro x hx
    by_cases h : {y | y ∈ T ∧ x < y}.Nonempty
    · obtain ⟨u, hu, hmin⟩ := Set.exists_min_image _ id (hT.subset fun y hy => hy.1) h
      exact ⟨u, ⟨hu.2, (hTI hu.1).2.le⟩, .inl hu.1, fun y hy hxy => hmin y ⟨hy, hxy⟩⟩
    · exact ⟨1, ⟨(hTI hx).2, le_rfl⟩, .inr rfl, fun y hy hxy => absurd ⟨y, hy, hxy⟩ h⟩
  choose! u hu hu' humin using hTstep
  let next : ℝ → ℝ := fun x => if u x = 1 then 0 else u x
  have hrim1 : rim 1 = rim 0 := by norm_num [rim]
  have hrimnext : ∀ x, rim (next x) = rim (u x) := fun x => by
    simp only [next]; split_ifs with h
    · rw [h, hrim1]
    · rfl
  have hγnext : ∀ x, γ (next x) = γ (u x) := fun x => by
    simp only [next]; split_ifs with h
    · rw [h, hγ1]
    · rfl
  have hmaps : MapsTo next T T := fun x hx => by
    simp only [next]; split_ifs with h
    · simpa using hcorner 0
    · exact (hu' x hx).resolve_right h
  have hinjnext : InjOn next T := by
    have key : ∀ x ∈ T, ∀ y ∈ T, x < y → next x ≠ next y := by
      intro x hx y hy hxy
      have h1 := humin x hx y hy hxy
      have h2 := (hu y hy).1
      have h3 := (hTI hy).2
      have h4 := (hu x hx).1
      have h5 := (hTI hx).1
      simp only [next]
      rw [if_neg (by linarith)]
      split_ifs <;> linarith
    intro x hx y hy e
    rcases lt_trichotomy x y with h | h | h
    · exact absurd e (key x hx y hy h)
    · exact h
    · exact absurd e.symm (key y hy x hx h)
  -- between marks the rim stays in one quarter
  have hquarter : ∀ x ∈ T, ∃ m : Fin 4, (m.1 : ℝ) / 4 ≤ x ∧ u x ≤ ((m.1 : ℝ) + 1) / 4 := by
    intro x hx
    obtain ⟨m, hm⟩ := exists_quarter (hTI hx)
    refine ⟨m, hm.1, ?_⟩
    by_cases h : m.1 + 1 < 4
    · refine humin x hx _ ?_ hm.2
      simpa using hcorner ⟨m.1 + 1, h⟩
    · have : (m.1 : ℝ) + 1 = 4 := by exact_mod_cast (show m.1 + 1 = 4 by omega)
      rw [this]; linarith [(hu x hx).2]
  have hline := fun x hx => hstep x hx (u x) (hu x hx).1 (hu x hx).2 (humin x hx)
  obtain ⟨hP, hPc, hPo⟩ := isPolygon_of_rim (pos := rim) hT hmaps hinjnext (rim_injOn.mono hTI)
    (fun x hx => by
      obtain ⟨m, h1, h2⟩ := hquarter x hx
      exact ⟨m, x, u x, h1, (hu x hx).1, h2, rfl, hrimnext x⟩)
    fun m => ⟨_, hcorner m, rfl⟩
  obtain ⟨hQ, hQc, hQo⟩ := isPolygon_of_rim (pos := γ) hT hmaps hinjnext hγ
    (fun x hx => by
      obtain ⟨n, a, b, h1, h2, h3, h4, h5⟩ := (hline x hx).1
      exact ⟨n, a, b, h1, h2, h3, h4, by rw [hγnext, h5]⟩) hcorner'
  have hcen : squareCentre ∈ openUnitSquare := by constructor <;> constructor <;> norm_num
  have hc : squareCentre ∈ openPolygon T next rim := hPo ▸ hcen
  have hc' : squareCentre ∈ openPolygon T next γ := hQo ▸ hcen
  set κ := coneMap T next rim squareCentre γ squareCentre
  have hinv : ∀ z, coneMap T next γ squareCentre rim squareCentre (κ z) = z :=
    hP.coneMap_coneMap hc hc' hQ
  have hinv' := hQ.coneMap_coneMap hc' hc hP
  have hiff := fun z => hP.coneMap_mem_iff hc hc' hQ z
  rw [hPc, hPo, hQc, hQo] at hiff
  have himage : ∀ A, (∀ z, κ z ∈ A ↔ z ∈ A) → κ '' A = A := fun A hA => by
    ext w
    refine ⟨?_, fun hw => ⟨_, (hA _).1 ((congrArg (· ∈ A) (hinv' w)).mpr hw), hinv' w⟩⟩
    rintro ⟨z, hz, rfl⟩
    exact (hA z).2 hz
  have hray : ∀ x ∈ Ico (0 : ℝ) 1, ∀ l : ℝ, 0 ≤ l →
      κ (squareCentre + l • (rim x - squareCentre)) =
        squareCentre + l • (γ x - squareCentre) := by
    intro x hx l hl
    obtain ⟨x₀, hx₀, hmax⟩ := Set.exists_max_image {y | y ∈ T ∧ y ≤ x} id
      (hT.subset fun y hy => hy.1) ⟨0, by simpa using hcorner 0, hx.1⟩
    obtain ⟨m, h1, h3⟩ := hquarter x₀ hx₀.1
    have h2 := (hu x₀ hx₀.1).1
    have hxu : x ≤ u x₀ := by
      rcases hu' x₀ hx₀.1 with h | h
      · exact le_of_not_gt fun hlt => (hmax _ ⟨h, hlt.le⟩).not_gt h2
      · exact h ▸ hx.2.le
    set w := (x - x₀) / (u x₀ - x₀) with hw
    have hw01 : w ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 hx₀.2) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    have ex : x = AffineMap.lineMap x₀ (u x₀) w := by
      rw [hw, AffineMap.lineMap_apply_ring']
      field_simp [(sub_pos.2 h2).ne']
      ring
    have e1 : rim x = AffineMap.lineMap (rim x₀) (rim (next x₀)) w := by
      rw [ex, rim_lineMap m ⟨h1, h2.le.trans h3⟩ ⟨h1.trans h2.le, h3⟩ hw01, hrimnext]
    have e2 : γ x = AffineMap.lineMap (γ x₀) (γ (next x₀)) w := by
      rw [ex, (hline x₀ hx₀.1).2 w hw01, hγnext]
    have e : ∀ P Q : ℂ, squareCentre + l • (AffineMap.lineMap P Q w - squareCentre) =
        squareCentre + (l * (1 - w)) • (P - squareCentre) + (l * w) • (Q - squareCentre) :=
      fun P Q => by rw [AffineMap.lineMap_apply_module]; module
    rw [e1, e2, e, e]
    exact hP.coneMap_combination hc hx₀.1 (mul_nonneg hl (by linarith [hw01.2]))
      (mul_nonneg hl hw01.1)
  refine ⟨κ, hP.continuous_coneMap hc, Function.LeftInverse.injective hinv,
    himage _ fun z => (hiff z).1, himage _ fun z => (hiff z).2,
    hP.isSignedAffineSelectionAt_coneMap hc hc', ?_, fun x hx l hl => ?_⟩
  · exact ⟨hT.toFinset.image _, fun z => by
      obtain ⟨i, hi, e⟩ := hP.exists_coneMap_eq hc z
      exact ⟨_, Finset.mem_image.2 ⟨i, hT.mem_toFinset.2 hi, rfl⟩, e⟩⟩
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · rw [hrim1, hγ1]
      exact hray 0 ⟨le_rfl, one_pos⟩ l hl
    · exact hray x ⟨hx.1, hx1⟩ l hl

/-- The times of the rim that go to `s`, `e`, `s'`, `e'` at the corners, linear on the quarters. -/
noncomputable def quarterTime (s e s' e' x : ℝ) : ℝ :=
  s + (e - s) * max 0 (min 1 (4 * x)) + (s' - e) * max 0 (min 1 (4 * x - 1)) +
    (e' - s') * max 0 (min 1 (4 * x - 2)) + (1 + s - e') * max 0 (min 1 (4 * x - 3))

/-- The times on a quarter. -/
theorem quarterTime_eq (s e s' e' : ℝ) (m : Fin 4) {x : ℝ}
    (hx : x ∈ Icc ((m.1 : ℝ) / 4) (((m.1 : ℝ) + 1) / 4)) :
    quarterTime s e s' e' x =
      ![s, e, s', e'] m + (![e, s', e', 1 + s] m - ![s, e, s', e'] m) * (4 * x - m.1) := by
  have hlo : ∀ y : ℝ, y ≤ 0 → max 0 (min 1 y) = 0 := fun y hy =>
    max_eq_left ((min_le_right _ _).trans hy)
  have hhi : ∀ y : ℝ, 1 ≤ y → max 0 (min 1 y) = 1 := fun y hy => by simp [hy]
  have hmid : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → max 0 (min 1 y) = y := fun y hy hy' => by simp [hy, hy']
  obtain ⟨h1, h2⟩ := hx
  fin_cases m <;> norm_num at h1 h2 <;> simp [quarterTime]
  · rw [hmid _ (by linarith) (by linarith), hlo _ (by linarith), hlo _ (by linarith),
      hlo _ (by linarith)]; ring
  · rw [hhi _ (by linarith), hmid _ (by linarith) (by linarith), hlo _ (by linarith),
      hlo _ (by linarith)]; ring
  · rw [hhi _ (by linarith), hhi _ (by linarith), hmid _ (by linarith) (by linarith),
      hlo _ (by linarith)]; ring
  · rw [hhi _ (by linarith), hhi _ (by linarith), hhi _ (by linarith),
      hmid _ (by linarith) (by linarith)]; ring

theorem strictMonoOn_quarterTime {s e s' e' : ℝ} (h1 : s < e) (h2 : e < s') (h3 : s' < e')
    (h4 : e' < 1 + s) : StrictMonoOn (quarterTime s e s' e') (Icc 0 1) := by
  intro x hx y hy hxy
  have hsum : ∀ z ∈ Icc (0 : ℝ) 1, max 0 (min 1 (4 * z)) + max 0 (min 1 (4 * z - 1)) +
      max 0 (min 1 (4 * z - 2)) + max 0 (min 1 (4 * z - 3)) = 4 * z := by
    intro z hz
    rcases eq_or_lt_of_le hz.2 with rfl | hz1
    · norm_num
    obtain ⟨m, hm⟩ := exists_quarter ⟨hz.1, hz1⟩
    have := quarterTime_eq 0 (1 / 4) (2 / 4) (3 / 4) m (Ico_subset_Icc_self hm)
    fin_cases m <;> norm_num [quarterTime] at this <;> linarith
  have hm : ∀ k : ℝ, max 0 (min 1 (4 * x - k)) ≤ max 0 (min 1 (4 * y - k)) := fun k => by
    gcongr
  have h0 := hm 0
  rw [sub_zero, sub_zero] at h0
  obtain ⟨δ, hδ, hs⟩ : ∃ δ > (0 : ℝ), δ ≤ e - s ∧ δ ≤ s' - e ∧ δ ≤ e' - s' ∧ δ ≤ 1 + s - e' :=
    ⟨min (min (e - s) (s' - e)) (min (e' - s') (1 + s - e')),
      lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have ex := hsum x hx
  have ey := hsum y hy
  have key : δ * (4 * (y - x)) ≤ quarterTime s e s' e' y - quarterTime s e s' e' x := by
    rw [mul_sub, ← ex, ← ey]
    simp only [quarterTime]
    nlinarith [mul_nonneg (sub_nonneg.2 hs.1) (sub_nonneg.2 h0),
      mul_nonneg (sub_nonneg.2 hs.2.1) (sub_nonneg.2 (hm 1)),
      mul_nonneg (sub_nonneg.2 hs.2.2.1) (sub_nonneg.2 (hm 2)),
      mul_nonneg (sub_nonneg.2 hs.2.2.2) (sub_nonneg.2 (hm 3))]
  nlinarith [mul_pos hδ (sub_pos.2 hxy)]

/-- A map of the plane that keeps the square, carries the corners to four times on the rim and
is the cone of two stretches on the triangles over the bottom and the top. -/
theorem exists_rimChange {s e s' e' : ℝ} (hs : 0 < s) (hse : s < e) (hes : e < s')
    (hse' : s' < e') (he' : e' < 1) :
    ∃ κ : ℂ → ℂ, Continuous κ ∧ Function.Injective κ ∧ κ '' unitSquare = unitSquare ∧
      κ '' openUnitSquare = openUnitSquare ∧
      (∀ z, PL.IsSignedAffineSelectionAt 1 (id : ℂ → ℂ) κ z) ∧
      (∀ z ∈ coneTriangle, κ z = rimCone squareCentre s e z) ∧
      (∀ z, 1 + Complex.I - z ∈ coneTriangle →
        κ z = rimCone squareCentre s' e' (1 + Complex.I - z)) ∧
      ∃ θ : ℝ → ℝ, StrictMonoOn θ (Icc 0 1) ∧ θ 0 = s ∧ θ 1 = s + 1 ∧ θ (1 / 4) = e ∧
        θ (1 / 2) = s' ∧ θ (3 / 4) = e' ∧
        ∀ t ∈ Icc (0 : ℝ) 1, κ (rim t) = rim (if θ t < 1 then θ t else θ t - 1) := by
  classical
  set g := quarterTime s e s' e' with hg
  let G : ℝ → ℝ := fun x => if g x < 1 then g x else g x - 1
  have hmono : StrictMonoOn g (Icc 0 1) := strictMonoOn_quarterTime hse hes hse' (by linarith)
  have hg0 : g 0 = s := by simp [hg, quarterTime]
  have hg1 : g 1 = 1 + s := by norm_num [hg, quarterTime]
  have hcont : Continuous g := by rw [hg]; unfold quarterTime; fun_prop
  have hmem : ∀ x ∈ Icc (0 : ℝ) 1, g x ∈ Icc s (1 + s) := fun x hx =>
    ⟨hg0 ▸ hmono.monotoneOn (left_mem_Icc.2 zero_le_one) hx hx.1,
      hg1 ▸ hmono.monotoneOn hx (right_mem_Icc.2 zero_le_one) hx.2⟩
  have hGmem : ∀ x ∈ Icc (0 : ℝ) 1, G x ∈ Ico (0 : ℝ) 1 := fun x hx => by
    obtain ⟨h1, h2⟩ := hmem x hx
    simp only [G]; split_ifs <;> constructor <;> linarith
  have hG1 : G 1 = G 0 := by
    simp only [G, hg0, hg1, if_pos (show s < 1 by linarith)]
    rw [if_neg (by linarith)]; ring
  -- the times of the marks: the corners, and what becomes a corner
  let T : Set ℝ := {x | x ∈ Ico (0 : ℝ) 1 ∧
    ((∃ m : Fin 4, x = (m.1 : ℝ) / 4) ∨ ∃ m : Fin 8, g x = (m.1 : ℝ) / 4)}
  have hTfin : T.Finite := by
    have hfin : (Ico (0 : ℝ) 1 ∩ g ⁻¹' range fun m : Fin 8 => (m.1 : ℝ) / 4).Finite :=
      Set.Finite.of_finite_image (f := g) ((finite_range _).subset (by
        rintro _ ⟨x, hx, rfl⟩; exact hx.2))
        (hmono.injOn.mono (inter_subset_left.trans Ico_subset_Icc_self))
    refine ((finite_range fun m : Fin 4 => (m.1 : ℝ) / 4).union hfin).subset ?_
    rintro x ⟨hx, ⟨m, hm⟩ | ⟨m, hm⟩⟩
    · exact .inl ⟨m, hm.symm⟩
    · exact .inr ⟨hx, m, hm.symm⟩
  have hTcorner : ∀ m : Fin 4, (m.1 : ℝ) / 4 ∈ T := fun m => by
    have h : (m.1 : ℝ) + 1 ≤ 4 := by exact_mod_cast m.2
    exact ⟨⟨by positivity, by linarith⟩, .inl ⟨m, rfl⟩⟩
  have hrim1 : rim 1 = rim 0 := by norm_num [rim]
  -- between marks the new times stay in one quarter and are linear
  have hstep : ∀ x ∈ T, ∀ u, x < u → u ≤ 1 → (∀ y ∈ T, x < y → u ≤ y) → ∃ (n : Fin 4) (a b : ℝ),
      (n.1 : ℝ) / 4 ≤ a ∧ a < b ∧ b ≤ ((n.1 : ℝ) + 1) / 4 ∧ G x = a ∧ rim (G u) = rim b ∧
      ∀ w ∈ Icc (0 : ℝ) 1, rim (G (AffineMap.lineMap x u w)) =
        rim (AffineMap.lineMap a b w) := by
    intro x hx u hxu hu1 humin
    have hxI : x ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hx.1
    have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hxI.1.trans hxu.le, hu1⟩
    obtain ⟨m, hm⟩ := exists_quarter hx.1
    have hum : u ≤ ((m.1 : ℝ) + 1) / 4 := by
      by_cases h : m.1 + 1 < 4
      · refine humin _ ?_ hm.2
        simpa using hTcorner ⟨m.1 + 1, h⟩
      · have : (m.1 : ℝ) + 1 = 4 := by exact_mod_cast (show m.1 + 1 = 4 by omega)
        rw [this]; linarith
    have hgx := hmem x hxI
    have hgu := hmem _ huI
    obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, (k : ℝ) ≤ 4 * g x ∧ 4 * g x < k + 1 :=
      ⟨_, Nat.floor_le (by linarith [hgx.1]), Nat.lt_floor_add_one _⟩
    have hk : k < 8 := by
      have : (k : ℝ) < 8 := by linarith [hmono hxI huI hxu, hgu.2]
      exact_mod_cast this
    -- no mark in between becomes a corner
    have hgk : g u ≤ ((k : ℝ) + 1) / 4 := by
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨y, hy, hgy⟩ : ((k : ℝ) + 1) / 4 ∈ g '' Ioo x u :=
        intermediate_value_Ioo hxu.le hcont.continuousOn ⟨by linarith, hlt⟩
      have hk8 : k + 1 < 8 := by
        have : (k : ℝ) + 1 < 8 := by linarith [hgu.2]
        exact_mod_cast this
      have := humin y ⟨⟨hxI.1.trans hy.1.le, hy.2.trans_le hu1⟩,
        .inr ⟨⟨k + 1, hk8⟩, by rw [hgy]; push_cast; ring⟩⟩ hy.1
      linarith [hy.2]
    have hlin : ∀ w ∈ Icc (0 : ℝ) 1, g (AffineMap.lineMap x u w) =
        AffineMap.lineMap (g x) (g u) w := fun w hw => by
      have hxm : x ∈ Icc ((m.1 : ℝ) / 4) (((m.1 : ℝ) + 1) / 4) := Ico_subset_Icc_self hm
      have hum' : u ∈ Icc ((m.1 : ℝ) / 4) (((m.1 : ℝ) + 1) / 4) := ⟨hm.1.trans hxu.le, hum⟩
      rw [hg, quarterTime_eq _ _ _ _ m hxm, quarterTime_eq _ _ _ _ m hum',
        quarterTime_eq _ _ _ _ m ((convex_Icc _ _).lineMap_mem hxm hum' hw)]
      simp [AffineMap.lineMap_apply_module]; ring
    have hab := hmono hxI huI hxu
    have hbetween : ∀ w ∈ Icc (0 : ℝ) 1, AffineMap.lineMap (g x) (g u) w ∈
        Icc (g x) (g u) := fun w hw =>
      (convex_Icc _ _).lineMap_mem (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hw
    by_cases hk4 : k < 4
    · have hk4' : (k : ℝ) + 1 ≤ 4 := by exact_mod_cast hk4
      have hper : ∀ v, g v ≤ ((k : ℝ) + 1) / 4 → rim (G v) = rim (g v) := fun v hv => by
        simp only [G]; split_ifs with h
        · rfl
        · have : g v = 1 := by linarith
          rw [this, sub_self, hrim1]
      refine ⟨⟨k, hk4⟩, g x, g u, by simp; linarith, hab, hgk, ?_, hper _ hgk, fun w hw => ?_⟩
      · simp only [G]; rw [if_pos (by linarith)]
      · rw [hper _ (by rw [hlin w hw]; exact (hbetween w hw).2.trans hgk), hlin w hw]
    · have hk4' : (4 : ℝ) ≤ k := by exact_mod_cast (not_lt.1 hk4)
      have hkc : ((k - 4 : ℕ) : ℝ) = (k : ℝ) - 4 := by
        rw [Nat.cast_sub (not_lt.1 hk4)]; norm_num
      have hper : ∀ v, g x ≤ g v → G v = g v - 1 := fun v hv => by
        simp only [G]; rw [if_neg (by linarith)]
      refine ⟨⟨k - 4, by omega⟩, g x - 1, g u - 1,
        by simp only [hkc]; linarith, by linarith, by simp only [hkc]; linarith, hper _ le_rfl,
        by rw [hper _ hab.le], fun w hw => ?_⟩
      rw [hper _ (by rw [hlin w hw]; exact (hbetween w hw).1), hlin w hw]
      congr 1
      simp [AffineMap.lineMap_apply_module]; ring
  have hinjG : InjOn G (Ico 0 1) := fun x hx y hy h => by
    have hx1 := hmono (Ico_subset_Icc_self hx) (right_mem_Icc.2 zero_le_one) hx.2
    have hy1 := hmono (Ico_subset_Icc_self hy) (right_mem_Icc.2 zero_le_one) hy.2
    have hx0 := (hmem x (Ico_subset_Icc_self hx)).1
    have hy0 := (hmem y (Ico_subset_Icc_self hy)).1
    refine hmono.injOn (Ico_subset_Icc_self hx) (Ico_subset_Icc_self hy) ?_
    simp only [G] at h
    split_ifs at h <;> linarith
  obtain ⟨κ, hκc, hκi, hκ1, hκ2, hκs, -, hray⟩ := exists_squareChange (γ := fun x => rim (G x))
    hTfin (fun x hx => hx.1) hTcorner
    (fun x hx y hy h => hinjG hx.1 hy.1 (rim_injOn (hGmem x (Ico_subset_Icc_self hx.1))
      (hGmem y (Ico_subset_Icc_self hy.1)) h)) (congrArg rim hG1)
    (fun m => by
      have hm : (m.1 : ℝ) + 1 ≤ 4 := by exact_mod_cast m.2
      have hm0 : (0 : ℝ) ≤ (m.1 : ℝ) := Nat.cast_nonneg _
      by_cases hms : s ≤ (m.1 : ℝ) / 4
      · obtain ⟨x, hx, hgx⟩ : (m.1 : ℝ) / 4 ∈ g '' Ico 0 1 :=
          intermediate_value_Ico zero_le_one hcont.continuousOn
            ⟨by rw [hg0]; exact hms, by rw [hg1]; linarith⟩
        refine ⟨x, ⟨hx, .inr ⟨⟨m.1, by omega⟩, hgx⟩⟩, ?_⟩
        simp only [G]; rw [if_pos (by linarith), hgx]
      · obtain ⟨x, hx, hgx⟩ : 1 + (m.1 : ℝ) / 4 ∈ g '' Ico 0 1 :=
          intermediate_value_Ico zero_le_one hcont.continuousOn
            ⟨by rw [hg0]; linarith, by rw [hg1]; linarith⟩
        refine ⟨x, ⟨hx, .inr ⟨⟨m.1 + 4, by omega⟩, by rw [hgx]; push_cast; ring⟩⟩, ?_⟩
        simp only [G]; rw [if_neg (by linarith), hgx, add_sub_cancel_left])
    fun x hx u hxu hu1 humin => by
      obtain ⟨n, a, b, h1, h2, h3, h4, h5, h6⟩ := hstep x hx u hxu hu1 humin
      exact ⟨⟨n, a, b, h1, h2, h3, by rw [h4], h5⟩, fun w hw => by
        rw [h6 w hw, rim_lineMap n ⟨h1, h2.le.trans h3⟩ ⟨h1.trans h2.le, h3⟩ hw, h4, h5]⟩
  refine ⟨κ, hκc, hκi, hκ1, hκ2, hκs, fun z hz => ?_, fun z hz => ?_, g, hmono, hg0,
    hg1.trans (add_comm 1 s), by norm_num [hg, quarterTime], by norm_num [hg, quarterTime],
    by norm_num [hg, quarterTime], fun x hx => by simpa using hray x hx 1 zero_le_one⟩
  · obtain ⟨ht0, ht1⟩ := coneTime_mem hz
    set x := coneTime z / 4 with hx
    have hgx : g x = s + (e - s) * coneTime z := by
      rw [hg, quarterTime_eq _ _ _ _ 0 ⟨by simp; linarith, by simp; linarith⟩]
      simp [hx]; left; ring
    have hl : 0 < 1 - 2 * z.im := by linarith [hz.2.1, hz.2.2]
    have ez : squareCentre + (1 - 2 * z.im) • (rim x - squareCentre) = z := by
      rw [rim_quarter 0 ⟨by simp; linarith, by simp; linarith⟩]
      apply Complex.ext <;> simp [hx, coneTime] <;> field_simp <;> ring
    have hG : G x = s + (e - s) * coneTime z := by
      simp only [G, hgx]; rw [if_pos]
      nlinarith
    conv_lhs => rw [← ez]
    rw [hray x ⟨by linarith, by linarith⟩ _ hl.le, hG, rimCone]
  · set w := 1 + Complex.I - z with hw
    obtain ⟨ht0, ht1⟩ := coneTime_mem hz
    set x := 1 / 2 + coneTime w / 4 with hx
    have hgx : g x = s' + (e' - s') * coneTime w := by
      rw [hg, quarterTime_eq _ _ _ _ 2 ⟨by norm_num; linarith, by norm_num; linarith⟩]
      simp [hx]; left; ring
    have hl : 0 < 1 - 2 * w.im := by linarith [hz.2.1, hz.2.2]
    have ez : squareCentre + (1 - 2 * w.im) • (rim x - squareCentre) = z := by
      rw [rim_quarter 2 ⟨by norm_num; linarith, by norm_num; linarith⟩]
      have hzr : z.re = 1 - w.re := by simp [hw]
      have hzi : z.im = 1 - w.im := by simp [hw]
      apply Complex.ext <;> simp [hx, coneTime, hzr, hzi] <;> field_simp <;> ring
    have hG : G x = s' + (e' - s') * coneTime w := by
      simp only [G, hgx]; rw [if_pos]
      nlinarith
    conv_lhs => rw [← ez]
    rw [hray x ⟨by linarith, by linarith⟩ _ hl.le, hG, rimCone]

end BordismPresentation.StringNets
