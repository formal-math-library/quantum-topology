/-
Rectangles in a space with four subsets, and their classes.
-/
import Canon.Lemmas.FloerAnalysis.TRI.SideMaps

/-!
# Classes of rectangles

A rectangle is a map of the disc with the vertices `-i` and `i` and two vertices on the left side
of the circle, at the heights `l < m`, and edges in four subsets.  Maps of the disc that keep the
sides and carry two such heights to two others transport rectangles, all of them to homotopic
ones.  So the class of a rectangle is a class for the standard heights `∓1/2`, and it stays the
same along any continuous family with moving heights, in particular when the modulus moves.

## Main results

* `FloerAnalysis.RectangleClass`, `FloerAnalysis.rectangleClassAt`: the classes.
* `FloerAnalysis.rectangleClassAt_comp`: coordinates do not matter.
* `FloerAnalysis.rectangleClassAt_eq_of_family`: the class along a moving family.
* `FloerAnalysis.hasDiscWinding_rectangle_iff`: windings depend on the class only.
-/

noncomputable section

open Complex Metric Set HeegaardFloer
open scoped unitInterval

namespace FloerAnalysis

variable {X : Type*} [TopologicalSpace X] {Ta Tb Tc Td : Set X} {x y z v : X} {l m l' m' : ℝ}

/-- The set into which a rectangle with left vertices at the heights `l` and `m` sends the point
`ζ` of the circle. -/
def rectangleBoundary (l m : ℝ) (Ta Tb Tc Td : Set X) (x y z v : X)
    (ζ : closedBall (0 : ℂ) 1) : Set X :=
  {P | ((ζ : ℂ) = -Complex.I → P = x) ∧ ((ζ : ℂ).re ≤ 0 → (ζ : ℂ).im = l → P = y) ∧
    ((ζ : ℂ).re ≤ 0 → (ζ : ℂ).im = m → P = z) ∧ ((ζ : ℂ) = Complex.I → P = v) ∧
    (0 ≤ (ζ : ℂ).re → P ∈ Ta) ∧ ((ζ : ℂ).re ≤ 0 → (ζ : ℂ).im ≤ l → P ∈ Tb) ∧
    ((ζ : ℂ).re ≤ 0 → l ≤ (ζ : ℂ).im → (ζ : ℂ).im ≤ m → P ∈ Tc) ∧
    ((ζ : ℂ).re ≤ 0 → m ≤ (ζ : ℂ).im → P ∈ Td)}

/-- The homotopy classes of rectangles at the standard heights `-1/2` and `1/2`. -/
def RectangleClass (Ta Tb Tc Td : Set X) (x y z v : X) : Type _ :=
  Quot fun u u' : {u : C(closedBall (0 : ℂ) 1, X) //
      BoundaryIn (rectangleBoundary (-1 / 2) (1 / 2) Ta Tb Tc Td x y z v) u} =>
    ContinuousMap.HomotopicWith u.1 u'.1
      (BoundaryIn (rectangleBoundary (-1 / 2) (1 / 2) Ta Tb Tc Td x y z v))

/-- The map `p` keeps the sides and carries the left arcs cut at the heights `l` and `m` into
those cut at `l'` and `m'`. -/
structure IsRectangleMap (l m l' m' : ℝ)
    (p : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)) : Prop where
  keepsSides : KeepsSides p
  le : l ≤ m
  lower : ∀ ζ : closedBall (0 : ℂ) 1, ‖(ζ : ℂ)‖ = 1 → (ζ : ℂ).re ≤ 0 → (ζ : ℂ).im ≤ l →
    (p ζ : ℂ).im ≤ l'
  middle : ∀ ζ : closedBall (0 : ℂ) 1, ‖(ζ : ℂ)‖ = 1 → (ζ : ℂ).re ≤ 0 → l ≤ (ζ : ℂ).im →
    (ζ : ℂ).im ≤ m → l' ≤ (p ζ : ℂ).im ∧ (p ζ : ℂ).im ≤ m'
  upper : ∀ ζ : closedBall (0 : ℂ) 1, ‖(ζ : ℂ)‖ = 1 → (ζ : ℂ).re ≤ 0 → m ≤ (ζ : ℂ).im →
    m' ≤ (p ζ : ℂ).im

/-- Rectangle maps compose. -/
theorem IsRectangleMap.comp {l'' m'' : ℝ}
    {p p' : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)}
    (hp : IsRectangleMap l' m' l'' m'' p) (hp' : IsRectangleMap l m l' m' p') :
    IsRectangleMap l m l'' m'' (p.comp p') := by
  refine ⟨hp.keepsSides.comp hp'.keepsSides, hp'.le, fun ζ hn hr hi => ?_,
    fun ζ hn hr h1 h2 => ?_, fun ζ hn hr hi => ?_⟩ <;>
    obtain ⟨g1, -, g3, -, -⟩ := hp'.keepsSides ζ hn
  · exact hp.lower _ g1 (g3 hr) (hp'.lower ζ hn hr hi)
  · obtain ⟨e1, e2⟩ := hp'.middle ζ hn hr h1 h2
    exact hp.middle _ g1 (g3 hr) e1 e2
  · exact hp.upper _ g1 (g3 hr) (hp'.upper ζ hn hr hi)

/-- A rectangle read through a rectangle map is a rectangle. -/
theorem IsRectangleMap.boundaryIn_comp
    {p : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)} (hp : IsRectangleMap l m l' m' p)
    {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : BoundaryIn (rectangleBoundary l' m' Ta Tb Tc Td x y z v) u) :
    BoundaryIn (rectangleBoundary l m Ta Tb Tc Td x y z v) (u.comp p) := fun ζ hn => by
  obtain ⟨g1, g2, g3, g4, g5⟩ := hp.keepsSides ζ hn
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hu (p ζ) g1
  exact ⟨fun e => h1 (g5 e),
    fun hr e => h2 (g3 hr) (le_antisymm (hp.lower ζ hn hr e.le)
      (hp.middle ζ hn hr e.ge (e.trans_le hp.le)).1),
    fun hr e => h3 (g3 hr) (le_antisymm (hp.middle ζ hn hr (hp.le.trans e.ge) e.le).2
      (hp.upper ζ hn hr e.ge)),
    fun e => h4 (g4 e), fun hr => h5 (g2 hr), fun hr hi => h6 (g3 hr) (hp.lower ζ hn hr hi),
    fun hr hl hu' => h7 (g3 hr) (hp.middle ζ hn hr hl hu').1 (hp.middle ζ hn hr hl hu').2,
    fun hr hi => h8 (g3 hr) (hp.upper ζ hn hr hi)⟩

/-- Two rectangle maps from the same heights are joined by rectangle maps to the interpolated
heights. -/
theorem IsRectangleMap.exists_interpolation {l'' m'' : ℝ}
    {p p' : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)}
    (hp : IsRectangleMap l m l' m' p) (hp' : IsRectangleMap l m l'' m'' p') :
    ∃ F : C(I × closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1),
      (∀ ζ, F (0, ζ) = p ζ) ∧ (∀ ζ, F (1, ζ) = p' ζ) ∧
        ∀ s : I, IsRectangleMap l m ((1 - (s : ℝ)) * l' + s * l'') ((1 - (s : ℝ)) * m' + s * m'')
          ⟨fun ζ => F (s, ζ), by fun_prop⟩ := by
  obtain ⟨F, h0, h1, hF, him⟩ := exists_sideInterpolation hp.keepsSides hp'.keepsSides
  have hs : ∀ s : I, (0 : ℝ) ≤ s ∧ (0 : ℝ) ≤ 1 - s := fun s =>
    ⟨s.2.1, sub_nonneg.2 s.2.2⟩
  refine ⟨F, h0, h1, fun s => ⟨hF s, hp.le, fun ζ hn hr hi => ?_, fun ζ hn hr hl hu => ?_,
    fun ζ hn hr hi => ?_⟩⟩ <;> simp only [ContinuousMap.coe_mk, him s ζ hn]
  · exact add_le_add (mul_le_mul_of_nonneg_left (hp.lower ζ hn hr hi) (hs s).2)
      (mul_le_mul_of_nonneg_left (hp'.lower ζ hn hr hi) (hs s).1)
  · obtain ⟨e1, e2⟩ := hp.middle ζ hn hr hl hu
    obtain ⟨f1, f2⟩ := hp'.middle ζ hn hr hl hu
    exact ⟨add_le_add (mul_le_mul_of_nonneg_left e1 (hs s).2)
      (mul_le_mul_of_nonneg_left f1 (hs s).1),
      add_le_add (mul_le_mul_of_nonneg_left e2 (hs s).2)
      (mul_le_mul_of_nonneg_left f2 (hs s).1)⟩
  · exact add_le_add (mul_le_mul_of_nonneg_left (hp.upper ζ hn hr hi) (hs s).2)
      (mul_le_mul_of_nonneg_left (hp'.upper ζ hn hr hi) (hs s).1)

/-- A part of a segment scaled to a segment of length `c` stays in it. -/
theorem div_mul_mem_Icc {c e t : ℝ} (hc : 0 ≤ c) (he : 0 < e) (ht : t ∈ Icc 0 e) :
    c / e * t ∈ Icc 0 c :=
  ⟨mul_nonneg (div_nonneg hc he.le) ht.1,
    (mul_le_mul_of_nonneg_left ht.2 (div_nonneg hc he.le)).trans_eq (div_mul_cancel₀ c he.ne')⟩

/-- The piecewise linear change of heights that carries `l`, `m` to `l'`, `m'`. -/
def rectangleHeight (l m l' m' t : ℝ) : ℝ :=
  -1 + (l' + 1) / (l + 1) * (min t l + 1) + (m' - l') / (m - l) * (max l (min t m) - l) +
    (1 - m') / (1 - m) * (max t m - m)

/-- Between the heights `l s`, `m s` and `l' s`, `m' s` there is a continuous family of rectangle
maps. -/
theorem exists_rectangleMapFamily (l m l' m' : C(I, ℝ))
    (h : ∀ s, -1 < l s ∧ l s < m s ∧ m s < 1) (h' : ∀ s, -1 < l' s ∧ l' s < m' s ∧ m' s < 1) :
    ∃ F : C(I × closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1),
      ∀ s, IsRectangleMap (l s) (m s) (l' s) (m' s) ⟨fun ζ => F (s, ζ), by fun_prop⟩ := by
  have hA : ∀ s, 0 < l s + 1 := fun s => by linarith [(h s).1]
  have hB : ∀ s, 0 < m s - l s := fun s => sub_pos.2 (h s).2.1
  have hC : ∀ s, 0 < 1 - m s := fun s => sub_pos.2 (h s).2.2
  set φ : I → ℝ → ℝ := fun s t => rectangleHeight (l s) (m s) (l' s) (m' s) t with hφ
  have key : ∀ s, ∀ t ∈ Icc (-1 : ℝ) 1,
      φ s t ∈ Icc (-1 : ℝ) 1 ∧ (t ≤ l s → φ s t ≤ l' s) ∧
      (l s ≤ t → t ≤ m s → l' s ≤ φ s t ∧ φ s t ≤ m' s) ∧ (m s ≤ t → m' s ≤ φ s t) := by
    intro s t ht
    obtain ⟨h1, h2, h3⟩ := h s
    obtain ⟨h1', h2', h3'⟩ := h' s
    have a := div_mul_mem_Icc (c := l' s + 1) (by linarith) (hA s) (t := min t (l s) + 1)
      ⟨by linarith [le_min ht.1 h1.le], by linarith [min_le_right t (l s)]⟩
    have b := div_mul_mem_Icc (c := m' s - l' s) (by linarith) (hB s)
      (t := max (l s) (min t (m s)) - l s)
      ⟨by linarith [le_max_left (l s) (min t (m s))],
        by linarith [max_le h2.le (min_le_right t (m s))]⟩
    have c := div_mul_mem_Icc (c := 1 - m' s) (by linarith) (hC s) (t := max t (m s) - m s)
      ⟨by linarith [le_max_right t (m s)], by linarith [max_le ht.2 h3.le]⟩
    simp only [hφ, rectangleHeight, mem_Icc] at *
    refine ⟨⟨by linarith, by linarith⟩, fun hl => ?_, fun hl hu => ?_, fun hu => ?_⟩
    · have eb : max (l s) (min t (m s)) - l s = 0 := by
        rw [min_eq_left (hl.trans h2.le), max_eq_left hl, sub_self]
      have ec : max t (m s) - m s = 0 := by rw [max_eq_right (hl.trans h2.le), sub_self]
      rw [eb, ec, mul_zero, mul_zero]
      linarith
    · have ea : (l' s + 1) / (l s + 1) * (min t (l s) + 1) = l' s + 1 := by
        rw [min_eq_right hl, div_mul_cancel₀ _ (hA s).ne']
      have ec : max t (m s) - m s = 0 := by rw [max_eq_right hu, sub_self]
      rw [ea, ec, mul_zero]
      constructor <;> linarith
    · have ea : (l' s + 1) / (l s + 1) * (min t (l s) + 1) = l' s + 1 := by
        rw [min_eq_right (h2.le.trans hu), div_mul_cancel₀ _ (hA s).ne']
      have eb : (m' s - l' s) / (m s - l s) * (max (l s) (min t (m s)) - l s) = m' s - l' s := by
        rw [min_eq_right hu, max_eq_right h2.le, div_mul_cancel₀ _ (hB s).ne']
      rw [ea, eb]
      linarith
  have hφc : Continuous fun a : I × ℝ => φ a.1 a.2 := by
    simp only [hφ, rectangleHeight]
    have hd : ∀ (f g : C(I, ℝ)), (∀ s, g s ≠ 0) →
        Continuous fun a : I × ℝ => f a.1 / g a.1 := fun f g hg =>
      ((f.continuous.div g.continuous hg)).comp continuous_fst
    have hA' := hd (l' + 1) (l + 1) fun s => (hA s).ne'
    have hB' := hd (m' - l') (m - l) fun s => (hB s).ne'
    have hC' := hd (1 - m') (1 - m) fun s => (hC s).ne'
    simp only [ContinuousMap.coe_add, ContinuousMap.coe_sub, ContinuousMap.coe_one, Pi.add_apply,
      Pi.sub_apply, Pi.one_apply] at hA' hB' hC'
    fun_prop
  obtain ⟨F, hF, hFim, -⟩ := exists_sideFamily
    ⟨fun a => φ a.1 (a.2 : ℂ).im,
      hφc.comp (continuous_fst.prodMk (continuous_im.comp (continuous_subtype_val.comp
        continuous_snd)))⟩
    (fun a => (key a.1 _
      (abs_le.1 ((abs_im_le_norm _).trans_eq (mem_sphere_zero_iff_norm.1 a.2.2)))).1)
    (fun s w hw => by
      obtain ⟨h1, h2, h3⟩ := h s
      change φ s (w : ℂ).im = 1
      rw [hw, I_im]
      simp only [hφ, rectangleHeight]
      rw [min_eq_right (h2.le.trans h3.le), min_eq_right h3.le, max_eq_right h2.le,
        max_eq_left h3.le, div_mul_cancel₀ _ (hA s).ne', div_mul_cancel₀ _ (hB s).ne',
        div_mul_cancel₀ _ (hC s).ne']
      ring)
    (fun s w hw => by
      obtain ⟨h1, h2, h3⟩ := h s
      change φ s (w : ℂ).im = -1
      rw [hw, neg_im, I_im]
      simp only [hφ, rectangleHeight]
      rw [min_eq_left h1.le, min_eq_left (h1.le.trans h2.le), max_eq_left h1.le,
        max_eq_right (h1.le.trans h2.le)]
      ring)
    ⟨fun _ => 0, continuous_const⟩
  refine ⟨F, fun s => ⟨hF s, (h s).2.1.le, fun ζ hn hr hi => ?_, fun ζ hn hr hl hu => ?_,
    fun ζ hn hr hi => ?_⟩⟩ <;> simp only [ContinuousMap.coe_mk, hFim s ζ hn] <;>
    have hb := abs_le.1 ((abs_im_le_norm (ζ : ℂ)).trans_eq hn)
  · exact (key s _ hb).2.1 hi
  · exact (key s _ hb).2.2.1 hl hu
  · exact (key s _ hb).2.2.2 hi

/-- Rectangle maps exist between any two pairs of heights. -/
theorem exists_isRectangleMap (h : -1 < l ∧ l < m ∧ m < 1) (h' : -1 < l' ∧ l' < m' ∧ m' < 1) :
    ∃ p, IsRectangleMap l m l' m' p := by
  obtain ⟨F, hF⟩ := exists_rectangleMapFamily (.const I l) (.const I m) (.const I l') (.const I m')
    (fun _ => h) fun _ => h'
  exact ⟨_, hF 0⟩

/-- The standard heights. -/
theorem standardHeights : -1 < (-1 / 2 : ℝ) ∧ (-1 / 2 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by
  norm_num

/-- The class of a rectangle with left vertices at the heights `l` and `m`. -/
def rectangleClassAt (h : -1 < l ∧ l < m ∧ m < 1) (u : C(closedBall (0 : ℂ) 1, X))
    (hu : BoundaryIn (rectangleBoundary l m Ta Tb Tc Td x y z v) u) :
    RectangleClass Ta Tb Tc Td x y z v :=
  Quot.mk _ ⟨u.comp (exists_isRectangleMap standardHeights h).choose,
    (exists_isRectangleMap standardHeights h).choose_spec.boundaryIn_comp hu⟩

/-- The class is read with any rectangle map. -/
theorem rectangleClassAt_eq (h : -1 < l ∧ l < m ∧ m < 1) {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : BoundaryIn (rectangleBoundary l m Ta Tb Tc Td x y z v) u)
    {p : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)}
    (hp : IsRectangleMap (-1 / 2) (1 / 2) l m p) :
    rectangleClassAt h u hu = Quot.mk _ ⟨u.comp p, hp.boundaryIn_comp hu⟩ := by
  set q := (exists_isRectangleMap standardHeights h).choose
  obtain ⟨F, h0, h1, hF⟩ :=
    (exists_isRectangleMap standardHeights h).choose_spec.exists_interpolation hp
  refine Quot.sound ⟨{ toFun := fun a => u (F a), map_zero_left := fun ζ => by simp [h0],
                       map_one_left := fun ζ => by simp [h1], prop' := fun s => ?_ }⟩
  have hs := (hF s).boundaryIn_comp (Ta := Ta) (Tb := Tb) (Tc := Tc) (Td := Td) (x := x) (y := y)
    (z := z) (v := v) (u := u)
  rw [show (1 - (s : ℝ)) * l + s * l = l by ring, show (1 - (s : ℝ)) * m + s * m = m by ring] at hs
  exact hs hu

/-- A change of coordinates by a rectangle map keeps the class. -/
theorem rectangleClassAt_comp (h : -1 < l ∧ l < m ∧ m < 1) (h' : -1 < l' ∧ l' < m' ∧ m' < 1)
    {p : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)} (hp : IsRectangleMap l m l' m' p)
    {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : BoundaryIn (rectangleBoundary l' m' Ta Tb Tc Td x y z v) u) :
    rectangleClassAt h (u.comp p) (hp.boundaryIn_comp hu) = rectangleClassAt h' u hu := by
  rw [rectangleClassAt_eq h' hu (hp.comp (exists_isRectangleMap standardHeights h).choose_spec)]
  rfl

/-- At the standard heights the class is the class. -/
theorem rectangleClassAt_standard {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : BoundaryIn (rectangleBoundary (-1 / 2) (1 / 2) Ta Tb Tc Td x y z v) u) :
    rectangleClassAt standardHeights u hu = Quot.mk _ ⟨u, hu⟩ :=
  rectangleClassAt_eq standardHeights hu
    ⟨keepsSides_id, standardHeights.2.1.le, fun _ _ _ h => h, fun _ _ _ h h' => ⟨h, h'⟩,
      fun _ _ _ h => h⟩

/-- Homotopic rectangles at fixed heights have one class. -/
theorem rectangleClassAt_eq_of_homotopicWith (h : -1 < l ∧ l < m ∧ m < 1)
    {u u' : C(closedBall (0 : ℂ) 1, X)}
    (hu : BoundaryIn (rectangleBoundary l m Ta Tb Tc Td x y z v) u)
    (hu' : BoundaryIn (rectangleBoundary l m Ta Tb Tc Td x y z v) u')
    (H : ContinuousMap.HomotopicWith u u'
      (BoundaryIn (rectangleBoundary l m Ta Tb Tc Td x y z v))) :
    rectangleClassAt h u hu = rectangleClassAt h u' hu' := by
  obtain ⟨H⟩ := H
  set p := (exists_isRectangleMap standardHeights h).choose
  exact Quot.sound ⟨{ toFun := fun a => H (a.1, p a.2)
                      map_zero_left := fun ζ => H.apply_zero _
                      map_one_left := fun ζ => H.apply_one _
                      prop' := fun s => (exists_isRectangleMap standardHeights h).choose_spec
                        |>.boundaryIn_comp (H.prop' s) }⟩

/-- The class does not change along a continuous family of rectangles with moving heights. -/
theorem rectangleClassAt_eq_of_family (L M : C(I, ℝ)) (h : ∀ s, -1 < L s ∧ L s < M s ∧ M s < 1)
    (U : C(I × closedBall (0 : ℂ) 1, X))
    (hU : ∀ s, BoundaryIn (rectangleBoundary (L s) (M s) Ta Tb Tc Td x y z v)
      ⟨fun ζ => U (s, ζ), by fun_prop⟩) :
    rectangleClassAt (h 0) _ (hU 0) = rectangleClassAt (h 1) _ (hU 1) := by
  obtain ⟨F, hF⟩ := exists_rectangleMapFamily (.const I (-1 / 2)) (.const I (1 / 2)) L M
    (fun _ => standardHeights) h
  simp only [ContinuousMap.const_apply] at hF
  rw [rectangleClassAt_eq (h 0) (hU 0) (hF 0), rectangleClassAt_eq (h 1) (hU 1) (hF 1)]
  exact Quot.sound ⟨{ toFun := fun a => U (a.1, F a), map_zero_left := fun _ => rfl,
                      map_one_left := fun _ => rfl,
                      prop' := fun s => (hF s).boundaryIn_comp (hU s) }⟩

/-! ### Windings -/

section Winding

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {q : (Fin d → S) → X}
  {w : S} {n : ℤ} {u u' : C(closedBall (0 : ℂ) 1, X)} {B : closedBall (0 : ℂ) 1 → Set X}

/-- A section along a map gives one along its composite with a deformation of the disc. -/
theorem HasDiscWinding.comp_deformation (h : HasDiscWinding q w (diskExtension u) n)
    {p : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)} (hp : IsCircleDeformation p) :
    HasDiscWinding q w (diskExtension (u.comp p)) n := by
  obtain ⟨G, hG, hl, hw⟩ := h
  refine ⟨fun ζ => G (discSelfExtension p ζ), ?_, fun ζ hζ P hP => ?_,
    hasWinding_comp_deformation (((continuous_apply 0).comp_continuousOn hG).mono
      sphere_subset_closedBall) hw hp⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    rw [show (closedBall (0 : ℂ) 1).domRestrict (fun ζ => G (discSelfExtension p ζ)) =
      fun ζ : closedBall (0 : ℂ) 1 => G (p ζ) from funext fun ζ => by
        simp [discSelfExtension, mem_closedBall_zero_iff.1 ζ.2]]
    exact hG.comp_continuous (continuous_subtype_val.comp p.continuous) fun ζ => (p ζ).2
  · have e : discSelfExtension p ζ = (p ⟨ζ, hζ⟩ : ℂ) := dif_pos hζ
    change ∃ a : ℂ, a ≠ 0 ∧ G (discSelfExtension p ζ) = _
    rw [e]
    refine hl _ (p ⟨ζ, hζ⟩).2 P (hP.trans ?_)
    rw [Pinch.diskExtension_coe u, Pinch.diskExtension_coe (u.comp p) ⟨ζ, hζ⟩]
    rfl

/-- Maps that are homotopic with a boundary condition off the divisor wind alike about it. -/
theorem hasDiscWinding_of_boundaryIn_homotopicWith [T2Space S] (hq : Topology.IsQuotientMap q)
    (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ π : Equiv.Perm (Fin d), p' = p ∘ π)
    (hoff : ∀ ζ : closedBall (0 : ℂ) 1, ‖(ζ : ℂ)‖ = 1 → ∀ P, q P ∈ B ζ → ∀ k, P k ≠ w)
    (H : ContinuousMap.HomotopicWith u u' (BoundaryIn B))
    (hn : HasDiscWinding q w (diskExtension u) n) :
    HasDiscWinding q w (diskExtension u') n := by
  obtain ⟨H⟩ := H
  set F : ℝ × ℂ → X :=
    fun a => diskExtension (H.toHomotopy.curry (projIcc 0 1 zero_le_one a.1)) a.2 with hF
  have hval : ∀ (s : ℝ) (ζ : ℂ) (hζ : ζ ∈ closedBall (0 : ℂ) 1),
      F (s, ζ) = H (projIcc 0 1 zero_le_one s, ⟨ζ, hζ⟩) := fun s ζ hζ =>
    Pinch.diskExtension_coe _ ⟨ζ, hζ⟩
  have hFc : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    rw [show (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1).domRestrict F =
      fun a => H (projIcc 0 1 zero_le_one a.1.1, ⟨a.1.2, a.2.2⟩) from
      funext fun a => hval a.1.1 a.1.2 a.2.2]
    exact H.continuous.comp ((continuous_projIcc.comp (continuous_fst.comp
      continuous_subtype_val)).prodMk
        (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _))
  refine (HasDiscWinding.of_homotopy hq hfib hFc (fun s _ ζ hζ P hP => ?_)
    (hn.congr fun ζ hζ => ?_)).congr fun ζ hζ => ?_
  · refine hoff ⟨ζ, sphere_subset_closedBall hζ⟩ (mem_sphere_zero_iff_norm.1 hζ) P ?_
    rw [hP, hval s ζ (sphere_subset_closedBall hζ)]
    exact H.prop _ _ (mem_sphere_zero_iff_norm.1 hζ)
  · rw [hval 0 ζ hζ, projIcc_left, Pinch.diskExtension_coe u ⟨ζ, hζ⟩]
    exact (H.apply_zero _).symm
  · rw [hval 1 ζ hζ, projIcc_right, Pinch.diskExtension_coe u' ⟨ζ, hζ⟩]
    exact H.apply_one _

/-- At a point whose divisor misses the four subsets, any two rectangles of one class, at any
heights, wind alike about it. -/
theorem hasDiscWinding_rectangle_iff [T2Space S] (hq : Topology.IsQuotientMap q)
    (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ π : Equiv.Perm (Fin d), p' = p ∘ π)
    (hoff : ∀ P, q P ∈ Ta ∪ Tb ∪ Tc ∪ Td → ∀ k, P k ≠ w)
    (h : -1 < l ∧ l < m ∧ m < 1) (h' : -1 < l' ∧ l' < m' ∧ m' < 1)
    (hu : BoundaryIn (rectangleBoundary l m Ta Tb Tc Td x y z v) u)
    (hu' : BoundaryIn (rectangleBoundary l' m' Ta Tb Tc Td x y z v) u')
    (he : rectangleClassAt h u hu = rectangleClassAt h' u' hu') :
    HasDiscWinding q w (diskExtension u) n ↔ HasDiscWinding q w (diskExtension u') n := by
  have hoffB : ∀ (a b : ℝ) (ζ : closedBall (0 : ℂ) 1), ‖(ζ : ℂ)‖ = 1 → ∀ P,
      q P ∈ rectangleBoundary a b Ta Tb Tc Td x y z v ζ → ∀ k, P k ≠ w := fun a b ζ _ P hP => by
    obtain ⟨-, -, -, -, h5, h6, h7, h8⟩ := hP
    refine hoff P ?_
    rcases le_total 0 (ζ : ℂ).re with hr | hr
    · exact Or.inl (Or.inl (Or.inl (h5 hr)))
    · rcases le_total (ζ : ℂ).im a with ha | ha
      · exact Or.inl (Or.inl (Or.inr (h6 hr ha)))
      · rcases le_total (ζ : ℂ).im b with hb | hb
        · exact Or.inl (Or.inr (h7 hr ha hb))
        · exact Or.inr (h8 hr hb)
  have hread : ∀ {a b : ℝ} {f : C(closedBall (0 : ℂ) 1, X)} (hab : -1 < a ∧ a < b ∧ b < 1),
      BoundaryIn (rectangleBoundary a b Ta Tb Tc Td x y z v) f →
      (HasDiscWinding q w (diskExtension f) n ↔ HasDiscWinding q w
        (diskExtension (f.comp (exists_isRectangleMap standardHeights hab).choose)) n) := by
    intro a b f hab hf
    have hp := (exists_isRectangleMap standardHeights hab).choose_spec
    set p := (exists_isRectangleMap standardHeights hab).choose
    refine ⟨fun hn => hn.comp_deformation hp.keepsSides.isCircleDeformation, fun hn => ?_⟩
    obtain ⟨k, hk⟩ := exists_hasDiscWinding (w := w) hq hfib
      (MultiplicityUnique.continuousOn_diskExtension f) fun ζ hζ P hP => by
        rw [Pinch.diskExtension_coe f ⟨ζ, sphere_subset_closedBall hζ⟩] at hP
        exact hoffB a b ⟨ζ, sphere_subset_closedBall hζ⟩ (mem_sphere_zero_iff_norm.1 hζ) P
          (hP ▸ hf _ (mem_sphere_zero_iff_norm.1 hζ))
    rwa [hn.unique hq.surjective (hk.comp_deformation hp.keepsSides.isCircleDeformation)]
  have hrel := Quot.eqvGen_exact he
  have heq : Equivalence fun a b : {f : C(closedBall (0 : ℂ) 1, X) //
      BoundaryIn (rectangleBoundary (-1 / 2) (1 / 2) Ta Tb Tc Td x y z v) f} =>
        ContinuousMap.HomotopicWith a.1 b.1
          (BoundaryIn (rectangleBoundary (-1 / 2) (1 / 2) Ta Tb Tc Td x y z v)) :=
    ⟨fun a => ContinuousMap.HomotopicWith.refl _ a.2, fun h => h.symm, fun h h' => h.trans h'⟩
  have H := heq.eqvGen_iff.1 hrel
  rw [hread h hu, hread h' hu']
  exact ⟨hasDiscWinding_of_boundaryIn_homotopicWith hq hfib (hoffB _ _) H,
    hasDiscWinding_of_boundaryIn_homotopicWith hq hfib (hoffB _ _) H.symm⟩

end Winding

end FloerAnalysis
