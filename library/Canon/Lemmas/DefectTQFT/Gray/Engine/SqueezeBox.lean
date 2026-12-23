/-
Holes that only squeeze the margins.
-/
import Canon.Lemmas.DefectTQFT.Gray.Engine.Fill
import Canon.Lemmas.DefectTQFT.Gray.Drawing.FlatMargins

/-!
# Squeezed boxes

A squeezed box puts the unit cube onto a box that has full width and depth up to the margins: the
first two coordinates are kept on `[η, 1 - η]` and contracted by a factor outside, the height goes
affinely onto an interval. The composite of two squeezed boxes is a squeezed box, and pictures
that do not see margins do not see the squeezing.

## Main definitions and results

* `DefectTQFT.marginSqueeze`, `DefectTQFT.squeezeBox`, `DefectTQFT.piercedCube`.
* `DefectTQFT.squeezeBox_squeezeBox`, `DefectTQFT.exists_squeezeBox`.
* `DefectTQFT.isClosed_piercedCube`, `DefectTQFT.isOpen_openBox`,
  `DefectTQFT.notMem_openBox_of_depth`.
* `DefectTQFT.piercedCube_fill`: filling squeezed boxes in a pierced cube.
-/

open Set

noncomputable section

namespace DefectTQFT

/-- The coordinate contracted by the factor `k` towards `[η, 1 - η]`. -/
def marginSqueeze (η k x : ℝ) : ℝ := marginClamp η x + k * (x - marginClamp η x)

/-- The cube squeezed into the box over the heights `[a, b]`. -/
def squeezeBox (η k a b : ℝ) (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![marginSqueeze η k (q 0), marginSqueeze η k (q 1), a + (b - a) * q 2]

/-- The open squeezed box. -/
def openBox (η k a b : ℝ) : Set (Fin 3 → ℝ) :=
  squeezeBox η k a b '' {q | ∀ i, q i ∈ Ioo (0 : ℝ) 1}

/-- The unit cube less the holes `U`. -/
def piercedCube (U : Set (Fin 3 → ℝ)) : Set (Fin 3 → ℝ) :=
  {q | ∀ i, q i ∈ Icc (0 : ℝ) 1} \ U

variable {η k k' a b a' b' : ℝ}

/-- Squeezing is not seen through the margin. -/
theorem marginClamp_marginSqueeze (hη : η ≤ 1 / 2) (hk : 0 < k) (x : ℝ) :
    marginClamp η (marginSqueeze η k x) = marginClamp η x := by
  simp only [marginSqueeze, marginClamp]
  rcases le_total x η with h | h
  · rw [max_eq_left ((min_le_right _ _).trans h), max_eq_left ((min_le_right _ _).trans ?_)]
    nlinarith
  rcases le_total (1 - η) x with h' | h'
  · rw [min_eq_left h', max_eq_right (show η ≤ 1 - η by linarith)]
    rw [min_eq_left (by nlinarith), max_eq_right (by linarith)]
  · rw [min_eq_right h', max_eq_right h]
    simp [min_eq_right h', max_eq_right h]

/-- Squeezing twice is squeezing by the product. -/
theorem marginSqueeze_marginSqueeze (hη : η ≤ 1 / 2) (hk' : 0 < k') (x : ℝ) :
    marginSqueeze η k (marginSqueeze η k' x) = marginSqueeze η (k * k') x := by
  conv_lhs => rw [marginSqueeze, marginClamp_marginSqueeze hη hk']
  simp only [marginSqueeze]
  ring

/-- The middle is not squeezed. -/
theorem marginSqueeze_of_mem {x : ℝ} (hx : x ∈ Icc η (1 - η)) : marginSqueeze η k x = x := by
  simp [marginSqueeze, marginClamp, min_eq_right hx.2, max_eq_right hx.1]

/-- Squeezing increases. -/
theorem strictMono_marginSqueeze (hk : 0 < k) : StrictMono (marginSqueeze η k) := by
  intro x y h
  have h₁ : marginClamp η x ≤ marginClamp η y := max_le_max le_rfl (min_le_min le_rfl h.le)
  have h₂ : marginClamp η y - marginClamp η x ≤ y - x := by simp only [marginClamp]; grind
  simp only [marginSqueeze]
  rcases le_or_gt k 1 with hk1 | hk1
  · nlinarith
  · nlinarith

/-- The lower end after squeezing. -/
theorem marginSqueeze_zero (hη₀ : 0 ≤ η) (hη : η ≤ 1 / 2) :
    marginSqueeze η k 0 = η * (1 - k) := by
  rw [marginSqueeze, marginClamp, min_eq_right (by linarith), max_eq_left hη₀]
  ring

/-- The upper end after squeezing. -/
theorem marginSqueeze_one (hη₀ : 0 ≤ η) (hη : η ≤ 1 / 2) :
    marginSqueeze η k 1 = 1 - η * (1 - k) := by
  rw [marginSqueeze, marginClamp, min_eq_left (by linarith), max_eq_right (by linarith)]
  ring

/-- Squeezing is piecewise affine. -/
theorem isPiecewiseAffine_marginSqueeze (η k : ℝ) : IsPiecewiseAffine (marginSqueeze η k) := by
  have hc : IsPiecewiseAffine (marginClamp η) := (IsPiecewiseAffine.const η).max
    ((IsPiecewiseAffine.const (1 - η)).min IsPiecewiseAffine.id)
  exact hc.add ((IsPiecewiseAffine.id.sub hc).const_mul k)

/-- Squeezing is onto. -/
theorem surjective_marginSqueeze (hη : η ≤ 1 / 2) (hk : 0 < k) :
    Function.Surjective (marginSqueeze η k) := fun y =>
  ⟨marginSqueeze η k⁻¹ y, by
    rw [marginSqueeze_marginSqueeze hη (inv_pos.2 hk), mul_inv_cancel₀ hk.ne']
    simp [marginSqueeze]⟩

theorem squeezeBox_apply_zero (q : Fin 3 → ℝ) :
    squeezeBox η k a b q 0 = marginSqueeze η k (q 0) := rfl

theorem squeezeBox_apply_one (q : Fin 3 → ℝ) :
    squeezeBox η k a b q 1 = marginSqueeze η k (q 1) := rfl

theorem squeezeBox_apply_two (q : Fin 3 → ℝ) : squeezeBox η k a b q 2 = a + (b - a) * q 2 := rfl

/-- A squeezed box in a squeezed box is one. -/
theorem squeezeBox_squeezeBox (hη : η ≤ 1 / 2) (hk' : 0 < k') (q : Fin 3 → ℝ) :
    squeezeBox η k a b (squeezeBox η k' a' b' q) =
      squeezeBox η (k * k') (a + (b - a) * a') (a + (b - a) * b') q := by
  funext i
  fin_cases i <;> simp [squeezeBox, marginSqueeze_marginSqueeze hη hk']
  ring

/-- Squeezing into a box is an axis box. -/
theorem exists_squeezeBox (hη : η ≤ 1 / 2) (hk : 0 < k) (hab : a < b) :
    ∃ H : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsAxisBox H ∧ ∀ q, H q = squeezeBox η k a b q := by
  set g : Fin 3 → ℝ → ℝ :=
    ![marginSqueeze η k, marginSqueeze η k, fun x => a + (b - a) * x] with hg
  have hm : ∀ i, StrictMono (g i) := fun i => by
    fin_cases i <;> simp [hg]
    exacts [strictMono_marginSqueeze hk, strictMono_marginSqueeze hk, fun x y h => by
      simp only; nlinarith]
  obtain ⟨H, h, h', hH⟩ := exists_axisMap (g := g) (fun i => by
    fin_cases i <;> simp [hg]
    exacts [isPiecewiseAffine_marginSqueeze η k, isPiecewiseAffine_marginSqueeze η k,
      (IsPiecewiseAffine.const a).add (IsPiecewiseAffine.id.const_mul (b - a))]) hm fun i => by
    fin_cases i <;> simp [hg]
    exacts [surjective_marginSqueeze hη hk, surjective_marginSqueeze hη hk,
      fun y => ⟨(y - a) / (b - a), by
        have := (sub_pos.2 hab).ne'
        field_simp
        ring⟩]
  exact ⟨H, ⟨h, h', g, hm, hH⟩, fun q => funext fun i => by
    rw [hH]; fin_cases i <;> rfl⟩

/-- The squeezed cube lies over the heights `[a, b]` and keeps off the sides. -/
theorem squeezeBox_mem (hη₀ : 0 ≤ η) (hη : η ≤ 1 / 2) (hk : 0 < k) (hab : a ≤ b)
    {q : Fin 3 → ℝ} (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1) :
    (∀ i, i ≠ 2 → squeezeBox η k a b q i ∈ Icc (η * (1 - k)) (1 - η * (1 - k))) ∧
      squeezeBox η k a b q 2 ∈ Icc a b := by
  have hm := (strictMono_marginSqueeze (η := η) hk).monotone
  refine ⟨fun i hi => ?_, ?_, ?_⟩
  · rw [← marginSqueeze_one (k := k) hη₀ hη, ← marginSqueeze_zero (k := k) hη₀ hη]
    fin_cases i
    exacts [⟨hm (hq 0).1, hm (hq 0).2⟩, ⟨hm (hq 1).1, hm (hq 1).2⟩, absurd rfl hi]
  · rw [squeezeBox_apply_two]; nlinarith [(hq 2).1]
  · rw [squeezeBox_apply_two]; nlinarith [(hq 2).2]

/-- The squeezed cube lies inside, at least as deep as its three margins. -/
theorem squeezeBox_deep (hη₀ : 0 ≤ η) (hη : η ≤ 1 / 2) (hk : 0 < k) (hk₁ : k ≤ 1)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) {q : Fin 3 → ℝ} (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1)
    {d : ℝ} (h₀ : d ≤ η * (1 - k)) (h₁ : d ≤ a) (h₂ : d ≤ 1 - b) :
    (∀ i, squeezeBox η k a b q i ∈ Icc (0 : ℝ) 1) ∧ d ≤ cubeDepth (squeezeBox η k a b q) := by
  obtain ⟨hs, h2⟩ := squeezeBox_mem hη₀ hη hk hab hq
  have he : 0 ≤ η * (1 - k) := mul_nonneg hη₀ (by linarith)
  refine ⟨fun i => ?_, le_cubeDepth fun i => ?_⟩ <;> obtain rfl | hi := eq_or_ne i 2
  · exact ⟨ha.trans h2.1, h2.2.trans hb⟩
  · exact ⟨he.trans (hs i hi).1, (hs i hi).2.trans (by linarith)⟩
  · exact le_min (h₁.trans h2.1) (by linarith [h2.2])
  · exact le_min (h₀.trans (hs i hi).1) (by linarith [(hs i hi).2])

/-- A point of the closed box outside the open one comes from the boundary. -/
theorem mem_cubeBoundary_of_squeezeBox {U : Set (Fin 3 → ℝ)} (hU : openBox η k a b ⊆ U)
    {q : Fin 3 → ℝ} (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1) (h : squeezeBox η k a b q ∈ piercedCube U) :
    q ∈ cubeBoundary := by
  refine ⟨hq, ?_⟩
  by_contra hn
  simp only [not_exists, not_or] at hn
  exact h.2 (hU ⟨q, fun i => ⟨(hq i).1.lt_of_ne' (hn i).1, (hq i).2.lt_of_ne (hn i).2⟩, rfl⟩)

/-- Outside an open squeezed box at one of its heights, a point is in a margin of the sides. -/
theorem margin_of_notMem_openBox (hη₀ : 0 ≤ η)
    {q : Fin 3 → ℝ} (hz : q 2 ∈ Ioo a b) (h : q ∉ openBox η k a b) :
    q 0 ≤ η ∨ 1 - η ≤ q 0 ∨ q 1 ≤ η ∨ 1 - η ≤ q 1 := by
  by_contra hn
  simp only [not_or, not_le] at hn
  have hab : 0 < b - a := sub_pos.2 (hz.1.trans hz.2)
  refine h ⟨![q 0, q 1, (q 2 - a) / (b - a)], fun i => ?_, ?_⟩
  · fin_cases i <;> simp
    exacts [⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨div_pos (sub_pos.2 hz.1) hab, (div_lt_one hab).2 (by linarith [hz.2])⟩]
  · funext i
    fin_cases i <;> simp [squeezeBox]
    exacts [marginSqueeze_of_mem ⟨hn.1.le, hn.2.1.le⟩, marginSqueeze_of_mem ⟨hn.2.2.1.le,
      hn.2.2.2.le⟩, by field_simp; ring]

/-- The empty set of holes leaves the closed cube. -/
theorem piercedCube_empty : piercedCube ∅ = {q | ∀ i, q i ∈ Icc (0 : ℝ) 1} :=
  Set.sdiff_empty

/-- The pierced cube is closed when the holes are open. -/
theorem isClosed_piercedCube {U : Set (Fin 3 → ℝ)} (hU : IsOpen U) :
    IsClosed (piercedCube U) := by
  have hc : IsClosed {q : Fin 3 → ℝ | ∀ i, q i ∈ Icc (0 : ℝ) 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i)
  exact hc.inter hU.isClosed_compl

/-- Squeezed open boxes are open. -/
theorem isOpen_openBox {η k a b : ℝ} (hη : η ≤ 1 / 2) (hk : 0 < k) (hab : a < b) :
    IsOpen (openBox η k a b) := by
  obtain ⟨H, -, hH⟩ := exists_squeezeBox hη hk hab
  rw [openBox, ← funext hH]
  refine H.isOpenMap _ ?_
  simpa [Set.pi] using isOpen_set_pi (s := fun _ : Fin 3 => Ioo (0 : ℝ) 1) finite_univ
    fun _ _ => isOpen_Ioo

/-- A point no deeper than the margins is outside an open squeezed box. -/
theorem notMem_openBox_of_depth {η k a b d : ℝ} (hη₀ : 0 ≤ η) (hη : η ≤ 1 / 2) (hk : 0 < k)
    (hab : a < b) (h₀ : d ≤ η * (1 - k)) (h₁ : d ≤ a) (h₂ : d ≤ 1 - b) {q : Fin 3 → ℝ}
    (hq : cubeDepth q ≤ d) : q ∉ openBox η k a b := by
  rintro ⟨u, hu, rfl⟩
  have hm := strictMono_marginSqueeze (η := η) hk
  have hside : ∀ {v : ℝ}, v ∈ Ioo (0 : ℝ) 1 → d < endDist (marginSqueeze η k v) := by
    intro v hv
    have h0 := hm hv.1
    have h1 := hm hv.2
    rw [marginSqueeze_zero hη₀ hη] at h0
    rw [marginSqueeze_one hη₀ hη] at h1
    exact lt_min (by linarith) (by linarith)
  refine hq.not_gt (lt_min (lt_min (hside (hu 0)) (hside (hu 1))) (lt_min ?_ ?_)) <;>
    rw [squeezeBox_apply_two] <;> nlinarith [(hu 2).1, (hu 2).2]

/-- Two squeezed pierced cubes put into the holes of a pierced cube leave the pierced cube with
the squeezed holes. -/
theorem piercedCube_fill {H₁ H₂ : (Fin 3 → ℝ) → Fin 3 → ℝ} (i₁ : Function.Injective H₁)
    (i₂ : Function.Injective H₂) (m₁ : MapsTo H₁ {q | ∀ i, q i ∈ Icc (0 : ℝ) 1}
      {q | ∀ i, q i ∈ Icc (0 : ℝ) 1})
    (m₂ : MapsTo H₂ {q | ∀ i, q i ∈ Icc (0 : ℝ) 1} {q | ∀ i, q i ∈ Icc (0 : ℝ) 1})
    (d : ∀ p q : Fin 3 → ℝ, (∀ i, p i ∈ Icc (0 : ℝ) 1) → (∀ i, q i ∈ Icc (0 : ℝ) 1) →
      H₁ p ≠ H₂ q)
    {Z₁ Z₂ : Set (Fin 3 → ℝ)} (hZ₁ : Z₁ ⊆ {q | ∀ i, q i ∈ Ioo (0 : ℝ) 1})
    (hZ₂ : Z₂ ⊆ {q | ∀ i, q i ∈ Ioo (0 : ℝ) 1}) :
    piercedCube (H₁ '' {q | ∀ i, q i ∈ Ioo (0 : ℝ) 1} ∪ H₂ '' {q | ∀ i, q i ∈ Ioo (0 : ℝ) 1}) ∪
        H₁ '' piercedCube Z₁ ∪ H₂ '' piercedCube Z₂ =
      piercedCube (H₁ '' Z₁ ∪ H₂ '' Z₂) := by
  have oc : ∀ {q : Fin 3 → ℝ}, (∀ i, q i ∈ Ioo (0 : ℝ) 1) → ∀ i, q i ∈ Icc (0 : ℝ) 1 :=
    fun h i => ⟨(h i).1.le, (h i).2.le⟩
  ext r
  constructor
  · rintro ((hr | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩)
    · exact ⟨hr.1, fun h => hr.2 (h.imp (fun h' => image_mono hZ₁ h') fun h' => image_mono hZ₂ h')⟩
    · refine ⟨m₁ hq.1, ?_⟩
      rintro (⟨z, hz, e⟩ | ⟨z, hz, e⟩)
      exacts [hq.2 (i₁ e ▸ hz), d q z hq.1 (oc (hZ₂ hz)) e.symm]
    · refine ⟨m₂ hq.1, ?_⟩
      rintro (⟨z, hz, e⟩ | ⟨z, hz, e⟩)
      exacts [d z q (oc (hZ₁ hz)) hq.1 e, hq.2 (i₂ e ▸ hz)]
  · rintro ⟨hr, hn⟩
    by_cases h : r ∈ H₁ '' {q | ∀ i, q i ∈ Ioo (0 : ℝ) 1}
    · obtain ⟨q, hq, rfl⟩ := h
      exact .inl (.inr ⟨q, ⟨oc hq, fun hz => hn (.inl ⟨q, hz, rfl⟩)⟩, rfl⟩)
    by_cases h' : r ∈ H₂ '' {q | ∀ i, q i ∈ Ioo (0 : ℝ) 1}
    · obtain ⟨q, hq, rfl⟩ := h'
      exact .inr ⟨q, ⟨oc hq, fun hz => hn (.inr ⟨q, hz, rfl⟩)⟩, rfl⟩
    exact .inl (.inl ⟨hr, fun hh => hh.elim h h'⟩)

end DefectTQFT

end
