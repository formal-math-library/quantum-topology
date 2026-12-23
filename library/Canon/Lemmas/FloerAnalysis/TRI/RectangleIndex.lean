/-
The index of classes of rectangles.
-/
import Canon.Geometry.Manifold.SymmetricProduct
import Canon.Lemmas.FloerAnalysis.TRI.IndexSplice
import Canon.Lemmas.FloerAnalysis.TRI.RectangleClass
import Canon.Lemmas.FloerAnalysis.TRI.ShiftArcs
import Canon.Lemmas.SymmetricProduct.ContinuouslyDifferentiable

/-!
# The index of a rectangle

A rectangle with left vertices at two heights is a polygon with four edges, with twice the corner
angle at the outgoing vertex and minus twice those at the three incoming ones.  A change of
coordinates by a rectangle map keeps the index, so a class of rectangles has one index, read from
a representative at any heights.

## Main results

* `FloerAnalysis.Polygon.HasPolygonIndex.comp`: the index after a change of coordinates.
* `FloerAnalysis.Polygon.HasRectangleIndex`: the index of a rectangle at given heights.
* `FloerAnalysis.Polygon.IsRectangleClassIndex`: the index of a class.
* `FloerAnalysis.Polygon.existsUnique_isRectangleClassIndex`,
  `FloerAnalysis.Polygon.isRectangleClassIndex_rectangleClassAt`.
-/

noncomputable section

namespace FloerAnalysis.Polygon

open HeegaardFloer HeegaardFloer.ClassMaslov
open Complex Metric Set Filter
open HeegaardFloer.CurveFamily
open scoped Manifold Topology Real ContDiff

section Coordinates

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] {q : (Fin d → S) → X}

/-- A map of the disc that carries every edge into an edge of the same number, ends to ends,
keeps the index. -/
theorem HasPolygonIndex.comp {n : ℕ} {t t' : ℕ → ℝ} {c : ℕ → Fin d → Circle → S} {θ : ℕ → ℝ}
    {u : C(closedBall (0 : ℂ) 1, X)} {μ : ℤ} (h : HasPolygonIndex q n t' c θ u μ)
    (p : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)) (ht : ∀ i < n, t i ≤ t (i + 1))
    (hlen : ∀ i < n, t' i ≤ t' (i + 1) ∧ t' (i + 1) < t' i + 2 * π)
    (hmem : ∀ i < n, ∀ s ∈ Icc (t i) (t (i + 1)), ∀ z : closedBall (0 : ℂ) 1,
      (z : ℂ) = Complex.exp (s * I) →
      ∃ r ∈ Icc (t' i) (t' (i + 1)), (p z : ℂ) = Complex.exp (r * I))
    (h₀ : ∀ i < n, ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = Complex.exp (t i * I) →
      (p z : ℂ) = Complex.exp (t' i * I))
    (h₁ : ∀ i < n, ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = Complex.exp (t (i + 1) * I) →
      (p z : ℂ) = Complex.exp (t' (i + 1) * I)) :
    HasPolygonIndex q n t c θ (u.comp p) μ := by
  obtain ⟨Ψ, δ, hΨ, hδ, hμ⟩ := h
  have hext : ∀ z : closedBall (0 : ℂ) 1, discSelfExtension p z = (p z : ℂ) := fun z => by
    simp [discSelfExtension, z.2]
  have hmem' : ∀ s : ℝ, Complex.exp (s * I) ∈ closedBall (0 : ℂ) 1 := fun s =>
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I _).le
  have hpc : ContinuousOn (discSelfExtension p) (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp p.continuous).congr fun z => (hext z).symm
  have hcomp : ∀ z ∈ closedBall (0 : ℂ) 1,
      diskExtension (u.comp p) z = diskExtension u (discSelfExtension p z) := fun z hz => by
    rw [show z = ((⟨z, hz⟩ : closedBall (0 : ℂ) 1) : ℂ) from rfl, hext,
      Pinch.diskExtension_coe, Pinch.diskExtension_coe]
    rfl
  refine ⟨Ψ ∘ discSelfExtension p, δ, isTrivialization_iff_isFrameOn.2
    ((isTrivialization_iff_isFrameOn.1 hΨ).pullback hpc (fun z hz => by
      rw [show z = ((⟨z, hz⟩ : closedBall (0 : ℂ) 1) : ℂ) from rfl, hext]
      exact (p _).2) hcomp), fun i hi => ?_, hμ⟩
  obtain ⟨φ, hφc, hφm, e₀, e₁, he⟩ := exists_argument_in
    (g := fun s => discSelfExtension p (Complex.exp (s * I))) (hlen i hi).1 (hlen i hi).2 (ht i hi)
    (hpc.comp (by fun_prop) fun s _ => hmem' s)
    (fun s hs => by
      obtain ⟨r, hr, e⟩ := hmem i hi s hs ⟨_, hmem' s⟩ rfl
      exact ⟨r, hr, e.symm.trans (hext ⟨_, hmem' s⟩).symm⟩)
    ((hext ⟨_, hmem' _⟩).trans (h₀ i hi _ rfl)) ((hext ⟨_, hmem' _⟩).trans (h₁ i hi _ rfl))
  refine ((hδ i hi).reparam hφc hφm e₀ e₁).congr (fun s hs => ?_) (fun s hs => ?_)
  · simp only [Function.comp_apply]
    rw [hcomp _ (hmem' s), he s hs]
  · simp only [Function.comp_apply]
    rw [he s hs]

end Coordinates

/-- The angles of the vertices of a rectangle with left vertices at the heights `l` and `m`,
counterclockwise from `-i` back to it. -/
def rectangleTimes (l m : ℝ) : ℕ → ℝ
  | 0 => -(π / 2)
  | 1 => π / 2
  | 2 => π - Real.arcsin m
  | 3 => π - Real.arcsin l
  | _ => 3 * π / 2

/-- The families of the edges of a rectangle, counterclockwise from the vertex `-i`. -/
def rectangleFamilies {α : Type*} (a b c e : α) : ℕ → α
  | 0 => a
  | 1 => e
  | 2 => c
  | 3 => b
  | _ => a

/-- The vertices of a rectangle, counterclockwise from `-i` back to it. -/
def rectangleVerticesOf {α : Type*} (x y z v : α) : ℕ → α
  | 0 => x
  | 1 => v
  | 2 => z
  | 3 => y
  | _ => x

/-- The turns at the vertices after the four edges, from the corner angles. -/
def rectangleAngles (Θx Θy Θz Θv : ℝ) : ℕ → ℝ
  | 0 => 2 * Θv
  | 1 => -(2 * Θz)
  | 2 => -(2 * Θy)
  | _ => -(2 * Θx)

theorem rectangleTimes_le {l m : ℝ} (h : l ≤ m) :
    ∀ i < 4, rectangleTimes l m i ≤ rectangleTimes l m (i + 1)
  | 0, _ => by simp only [rectangleTimes]; linarith [Real.pi_pos]
  | 1, _ => by simp only [rectangleTimes]; linarith [Real.arcsin_le_pi_div_two m, Real.pi_pos]
  | 2, _ => by simp only [rectangleTimes]; linarith [Real.monotone_arcsin h]
  | 3, _ => by simp only [rectangleTimes]; linarith [Real.neg_pi_div_two_le_arcsin l]
  | n + 4, h => by omega

theorem rectangleTimes_four (l m : ℝ) : rectangleTimes l m 4 = rectangleTimes l m 0 + 2 * π := by
  simp only [rectangleTimes]
  ring

theorem rectangleTimes_lengths {l m : ℝ} (h : l ≤ m) : ∀ i < 4,
    rectangleTimes l m i ≤ rectangleTimes l m (i + 1) ∧
      rectangleTimes l m (i + 1) < rectangleTimes l m i + 2 * π := fun i hi =>
  ⟨rectangleTimes_le h i hi, by
    have hπ := Real.pi_pos
    have a := Real.neg_pi_div_two_le_arcsin l
    have b := Real.arcsin_le_pi_div_two l
    have a' := Real.neg_pi_div_two_le_arcsin m
    have b' := Real.arcsin_le_pi_div_two m
    match i, hi with
    | 0, _ => simp only [rectangleTimes]; linarith
    | 1, _ => simp only [rectangleTimes]; linarith
    | 2, _ => simp only [rectangleTimes]; linarith
    | 3, _ => simp only [rectangleTimes]; linarith⟩

/-- The angle of a point of the left half of the circle from its height. -/
theorem eq_exp_pi_sub_arcsin {z : ℂ} (hn : ‖z‖ = 1) (hr : z.re ≤ 0) :
    z = Complex.exp (((π - Real.arcsin z.im : ℝ) : ℂ) * I) := by
  obtain ⟨r, hr', he⟩ := exists_angle_left hn hr
  have : Real.arcsin z.im = π - r := by
    rw [he, exp_ofReal_mul_I_im, ← Real.sin_pi_sub]
    exact Real.arcsin_sin (by linarith [hr'.2]) (by linarith [hr'.1])
  rw [this, sub_sub_cancel]
  exact he

/-- The angle of a point of the right half of the circle from its height. -/
theorem eq_exp_arcsin {z : ℂ} (hn : ‖z‖ = 1) (hr : 0 ≤ z.re) :
    z = Complex.exp ((Real.arcsin z.im : ℂ) * I) := by
  obtain ⟨r, hr', he⟩ := exists_angle_right hn hr
  have : Real.arcsin z.im = r := by
    rw [he, exp_ofReal_mul_I_im]
    exact Real.arcsin_sin hr'.1 hr'.2
  rw [this]
  exact he

/-- The height of an angle on the left. -/
theorem sin_of_mem_left {s : ℝ} (hs : s ∈ Icc (π / 2) (3 * π / 2)) :
    s = π - Real.arcsin (Real.sin s) ∧ (Complex.exp ((s : ℂ) * I)).re ≤ 0 := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sin_pi_sub, Real.arcsin_sin (by linarith [hs.2]) (by linarith [hs.1])]
    ring
  · rw [exp_ofReal_mul_I_re]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le hs.1 (by linarith [hs.2])

/-- The sine of an angle between two left vertices lies between their heights. -/
theorem sin_mem_of_mem_left {s l m : ℝ} (hl : l ∈ Icc (-1 : ℝ) 1) (hm : m ∈ Icc (-1 : ℝ) 1)
    (hs : s ∈ Icc (π - Real.arcsin m) (π - Real.arcsin l)) : Real.sin s ∈ Icc l m := by
  have a := Real.neg_pi_div_two_le_arcsin l
  have b := Real.arcsin_le_pi_div_two m
  rw [← Real.sin_pi_sub]
  constructor
  · rw [← Real.sin_arcsin hl.1 hl.2]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two a (by linarith [hs.1]) (by linarith [hs.2])
  · rw [← Real.sin_arcsin hm.1 hm.2]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hs.2]) b (by linarith [hs.1])

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {q : (Fin d → S) → X}
  {a b c e : Fin d → Circle → S} {x y z v : X} {l m l' m' : ℝ}
  {u : C(closedBall (0 : ℂ) 1, X)}

omit [TopologicalSpace S] [ChartedSpace ℂ S] [ChartedSpace (Fin d → ℂ) X] in
/-- A rectangle is a polygon with four edges. -/
theorem isPolygonMap_of_boundaryIn (h : -1 < l ∧ l < m ∧ m < 1)
    (hu : BoundaryIn (rectangleBoundary l m (torus.model q fun k => range (a k))
      (torus.model q fun k => range (b k)) (torus.model q fun k => range (c k))
      (torus.model q fun k => range (e k)) x y z v) u) :
    IsPolygonMap q 4 (rectangleTimes l m) (rectangleFamilies a b c e) (rectangleVerticesOf x y z v)
      u := by
  have hmem : ∀ s : ℝ, Complex.exp (s * I) ∈ closedBall (0 : ℂ) 1 := fun s =>
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I _).le
  have heq : ∀ s : ℝ, diskExtension u (Complex.exp (s * I)) = u ⟨_, hmem s⟩ := fun s =>
    dif_pos (hmem s)
  have hn : ∀ s : ℝ, ‖((⟨_, hmem s⟩ : closedBall (0 : ℂ) 1) : ℂ)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I
  obtain ⟨h1, h2, h3⟩ := h
  have hl : l ∈ Icc (-1 : ℝ) 1 := ⟨h1.le, by linarith⟩
  have hm : m ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, h3.le⟩
  have eI : Complex.exp (((π / 2 : ℝ) : ℂ) * I) = I := by apply Complex.ext <;> simp
  have eN : Complex.exp (((-(π / 2) : ℝ) : ℂ) * I) = -I := by
    apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im]
  have eN' : Complex.exp (((3 * π / 2 : ℝ) : ℂ) * I) = -I := by
    rw [show (3 * π / 2 : ℝ) = -(π / 2) + 2 * π by ring, exp_add_two_pi, eN]
  have himv : ∀ t ∈ Icc (-1 : ℝ) 1, Real.sin (π - Real.arcsin t) = t := fun t ht => by
    rw [Real.sin_pi_sub, Real.sin_arcsin ht.1 ht.2]
  have hrev : ∀ t : ℝ, (Complex.exp (((π - Real.arcsin t : ℝ) : ℂ) * I)).re ≤ 0 := fun t =>
    (sin_of_mem_left ⟨by linarith [Real.arcsin_le_pi_div_two t],
      by linarith [Real.neg_pi_div_two_le_arcsin t]⟩).2
  refine ⟨fun i hi => ?_, fun i hi s hs => ?_⟩
  · rw [heq]
    obtain ⟨v1, v2, v3, v4, -⟩ := hu _ (hn (rectangleTimes l m i))
    match i, hi with
    | 0, _ => exact v1 eN
    | 1, _ => exact v4 eI
    | 2, _ => exact v3 (hrev m) ((exp_ofReal_mul_I_im _).trans (himv m hm))
    | 3, _ => exact v2 (hrev l) ((exp_ofReal_mul_I_im _).trans (himv l hl))
    | 4, _ => exact v1 eN'
  · rw [heq]
    obtain ⟨-, -, -, -, ea, eb, ec, ee⟩ := hu _ (hn s)
    simp only [exp_ofReal_mul_I_im, exp_ofReal_mul_I_re] at ea eb ec ee
    have a1 := Real.neg_pi_div_two_le_arcsin l
    have a2 := Real.arcsin_le_pi_div_two m
    have a3 := Real.monotone_arcsin h2.le
    match i, hi with
    | 0, _ => exact ea (Real.cos_nonneg_of_mem_Icc hs)
    | 1, _ =>
      simp only [rectangleTimes, mem_Icc] at hs
      refine ee (Real.cos_nonpos_of_pi_div_two_le_of_le hs.1 (by linarith [hs.2])) ?_
      have := sin_mem_of_mem_left (s := s) hm ⟨by norm_num, le_rfl⟩
        ⟨by rw [Real.arcsin_one]; linarith [hs.1], hs.2⟩
      exact this.1
    | 2, _ =>
      simp only [rectangleTimes, mem_Icc] at hs
      have := sin_mem_of_mem_left (s := s) hl hm hs
      exact ec (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hs.1]) (by linarith [hs.2]))
        this.1 this.2
    | 3, _ =>
      simp only [rectangleTimes, mem_Icc] at hs
      refine eb (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hs.1])
        (by linarith [hs.2])) ?_
      have := sin_mem_of_mem_left (s := s) ⟨le_rfl, by norm_num⟩ hl
        ⟨hs.1, by rw [Real.arcsin_neg_one]; linarith [hs.2]⟩
      exact this.2

/-- The integer `μ` is the index of the rectangle `u` with left vertices at the heights `l`, `m`. -/
def HasRectangleIndex (q : (Fin d → S) → X) (a b c e : Fin d → Circle → S) (x y z v : X)
    (l m : ℝ) (u : C(closedBall (0 : ℂ) 1, X)) (μ : ℤ) : Prop :=
  ∃ Θx Θy Θz Θv : ℝ, IsCornerAngle q (fun k => range (a k)) (fun k => range (b k)) x Θx ∧
    IsCornerAngle q (fun k => range (b k)) (fun k => range (c k)) y Θy ∧
    IsCornerAngle q (fun k => range (c k)) (fun k => range (e k)) z Θz ∧
    IsCornerAngle q (fun k => range (a k)) (fun k => range (e k)) v Θv ∧
    HasPolygonIndex q 4 (rectangleTimes l m) (rectangleFamilies a b c e)
      (rectangleAngles Θx Θy Θz Θv) u μ

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X]

/-- A rectangle map keeps the index. -/
theorem HasRectangleIndex.comp {μ : ℤ} (h : HasRectangleIndex q a b c e x y z v l' m' u μ)
    {p : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)} (hp : IsRectangleMap l m l' m' p)
    (hlm : -1 < l ∧ l < m ∧ m < 1) (hlm' : -1 < l' ∧ l' < m' ∧ m' < 1) :
    HasRectangleIndex q a b c e x y z v l m (u.comp p) μ := by
  obtain ⟨Θx, Θy, Θz, Θv, k1, k2, k3, k4, hP⟩ := h
  refine ⟨Θx, Θy, Θz, Θv, k1, k2, k3, k4, ?_⟩
  have hπ := Real.pi_pos
  have hl : l ∈ Icc (-1 : ℝ) 1 := ⟨hlm.1.le, by linarith [hlm.2.1, hlm.2.2]⟩
  have hm : m ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hlm.1, hlm.2.1], hlm.2.2.le⟩
  have eI : Complex.exp (((π / 2 : ℝ) : ℂ) * I) = I := by apply Complex.ext <;> simp
  have eN : Complex.exp (((-(π / 2) : ℝ) : ℂ) * I) = -I := by
    apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im]
  have eN' : Complex.exp (((3 * π / 2 : ℝ) : ℂ) * I) = -I := by
    rw [show (3 * π / 2 : ℝ) = -(π / 2) + 2 * π by ring, exp_add_two_pi, eN]
  have hside : ∀ (w : closedBall (0 : ℂ) 1) (s : ℝ), (w : ℂ) = Complex.exp (s * I) →
      ‖(w : ℂ)‖ = 1 := fun w s hw => by rw [hw, norm_exp_ofReal_mul_I]
  -- the images of the vertices
  have hv : ∀ i ≤ 4, ∀ w : closedBall (0 : ℂ) 1,
      (w : ℂ) = Complex.exp (rectangleTimes l m i * I) →
      (p w : ℂ) = Complex.exp (rectangleTimes l' m' i * I) := fun i hi w hw => by
    obtain ⟨g1, -, g3, g4, g5⟩ := hp.keepsSides w (hside w _ hw)
    have hleft : ∀ t t' : ℝ, t ∈ Icc (-1 : ℝ) 1 →
        (w : ℂ) = Complex.exp (((π - Real.arcsin t : ℝ) : ℂ) * I) →
        ((w : ℂ).re ≤ 0 → (w : ℂ).im = t → (p w : ℂ).im = t') →
        (p w : ℂ) = Complex.exp (((π - Real.arcsin t' : ℝ) : ℂ) * I) := fun t t' ht hw' him => by
      have hr : (w : ℂ).re ≤ 0 := by
        rw [hw']
        exact (sin_of_mem_left ⟨by linarith [Real.arcsin_le_pi_div_two t],
          by linarith [Real.neg_pi_div_two_le_arcsin t]⟩).2
      have hi' : (w : ℂ).im = t := by
        rw [hw', exp_ofReal_mul_I_im, Real.sin_pi_sub, Real.sin_arcsin ht.1 ht.2]
      conv_lhs => rw [eq_exp_pi_sub_arcsin g1 (g3 hr), him hr hi']
    match i, hi with
    | 0, _ => exact (g5 (hw.trans eN)).trans eN.symm
    | 1, _ => exact (g4 (hw.trans eI)).trans eI.symm
    | 2, _ =>
      exact hleft m m' hm hw fun hr hi' => le_antisymm
        (hp.middle w (hside w _ hw) hr (by linarith [hlm.2.1]) hi'.le).2
        (hp.upper w (hside w _ hw) hr hi'.ge)
    | 3, _ =>
      exact hleft l l' hl hw fun hr hi' => le_antisymm (hp.lower w (hside w _ hw) hr hi'.le)
        (hp.middle w (hside w _ hw) hr hi'.ge (by linarith [hlm.2.1])).1
    | 4, _ => exact (g5 (hw.trans eN')).trans eN'.symm
  refine hP.comp p (rectangleTimes_le hlm.2.1.le) (rectangleTimes_lengths hlm'.2.1.le)
    (fun i hi s hs w hw => ?_) (fun i hi => hv i hi.le) (fun i hi => hv (i + 1) hi)
  obtain ⟨g1, g2, g3, -, -⟩ := hp.keepsSides w (hside w _ hw)
  obtain ⟨f1, f2⟩ := abs_le.1 ((abs_im_le_norm (p w : ℂ)).trans g1.le)
  have hmono : ∀ {t t' : ℝ}, t ≤ t' → π - Real.arcsin t' ≤ π - Real.arcsin t := fun h => by
    linarith [Real.monotone_arcsin h]
  have hre : (w : ℂ).re = Real.cos s := by rw [hw, exp_ofReal_mul_I_re]
  have him : (w : ℂ).im = Real.sin s := by rw [hw, exp_ofReal_mul_I_im]
  have a1 := Real.neg_pi_div_two_le_arcsin l
  have a2 := Real.arcsin_le_pi_div_two m
  have a3 := Real.monotone_arcsin hlm.2.1.le
  match i, hi with
  | 0, _ =>
    refine ⟨_, ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩,
      eq_exp_arcsin g1 (g2 ?_)⟩
    rw [hre]
    exact Real.cos_nonneg_of_mem_Icc hs
  | 1, _ =>
    simp only [rectangleTimes, mem_Icc] at hs ⊢
    have hr : (w : ℂ).re ≤ 0 :=
      hre ▸ Real.cos_nonpos_of_pi_div_two_le_of_le hs.1 (by linarith [hs.2])
    have hs' := sin_mem_of_mem_left (s := s) hm ⟨by norm_num, le_rfl⟩
      ⟨by rw [Real.arcsin_one]; linarith [hs.1], hs.2⟩
    exact ⟨_, ⟨by linarith [Real.arcsin_le_pi_div_two (p w : ℂ).im],
      hmono (hp.upper w (hside w _ hw) hr (him ▸ hs'.1))⟩, eq_exp_pi_sub_arcsin g1 (g3 hr)⟩
  | 2, _ =>
    simp only [rectangleTimes, mem_Icc] at hs ⊢
    have hr : (w : ℂ).re ≤ 0 :=
      hre ▸ Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hs.1]) (by linarith [hs.2])
    obtain ⟨e1, e2⟩ := sin_mem_of_mem_left (s := s) hl hm hs
    obtain ⟨k1, k2⟩ := hp.middle w (hside w _ hw) hr (him ▸ e1) (him ▸ e2)
    exact ⟨_, ⟨hmono k2, hmono k1⟩, eq_exp_pi_sub_arcsin g1 (g3 hr)⟩
  | 3, _ =>
    simp only [rectangleTimes, mem_Icc] at hs ⊢
    have hr : (w : ℂ).re ≤ 0 :=
      hre ▸ Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hs.1]) (by linarith [hs.2])
    have hs' := sin_mem_of_mem_left (s := s) ⟨le_rfl, by norm_num⟩ hl
      ⟨hs.1, by rw [Real.arcsin_neg_one]; linarith [hs.2]⟩
    exact ⟨_, ⟨hmono (hp.lower w (hside w _ hw) hr (him ▸ hs'.2)),
      by linarith [Real.neg_pi_div_two_le_arcsin (p w : ℂ).im]⟩, eq_exp_pi_sub_arcsin g1 (g3 hr)⟩

variable [RiemannSurface S] [T2Space X]
  (hq : ContMDiff (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) 1 q)
  (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
  (hbij : ∀ p : Fin d → S, Function.Injective p →
    Function.Bijective (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) q p))

include hq hfib hbij in
/-- Homotopic rectangles have exactly one index, the same for both. -/
theorem exists_rectangleIndex_family (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (he : IsCurveFamily e) (hab : Crosses a b) (hbc : Crosses b c)
    (hce : Crosses c e) (hae : Crosses a e) (h : -1 < l ∧ l < m ∧ m < 1)
    {u' : C(closedBall (0 : ℂ) 1, X)}
    (huu : ContinuousMap.HomotopicWith u u'
      (BoundaryIn (rectangleBoundary l m (torus.model q fun k => range (a k))
        (torus.model q fun k => range (b k)) (torus.model q fun k => range (c k))
        (torus.model q fun k => range (e k)) x y z v))) :
    ∃ μ : ℤ, HasRectangleIndex q a b c e x y z v l m u μ ∧
      HasRectangleIndex q a b c e x y z v l m u' μ ∧
      ∀ μ', HasRectangleIndex q a b c e x y z v l m u' μ' → μ' = μ := by
  obtain ⟨H⟩ := huu
  have hu : IsPolygonMap q 4 (rectangleTimes l m) (rectangleFamilies a b c e)
      (rectangleVerticesOf x y z v) u := by
    have := isPolygonMap_of_boundaryIn h (H.prop 0)
    rwa [show H.toHomotopy.curry 0 = u from ContinuousMap.ext fun w => H.apply_zero w] at this
  obtain ⟨hvert, hedge⟩ := hu
  have hle := rectangleTimes_le h.2.1.le
  have hl : ∀ i < 4, rectangleVerticesOf x y z v i ∈
      torus.model q fun k => range (rectangleFamilies a b c e i k) := fun i hi =>
    hvert i hi.le ▸ hedge i hi _ (left_mem_Icc.2 (hle i hi))
  have hr : ∀ i < 4, rectangleVerticesOf x y z v (i + 1) ∈
      torus.model q fun k => range (rectangleFamilies a b c e i k) := fun i hi =>
    hvert (i + 1) hi ▸ hedge i hi _ (right_mem_Icc.2 (hle i hi))
  obtain ⟨Θx, kx, -, hx⟩ := exists_cornerAngle_turn hq hfib ha hb (hl 0 (by omega))
    (hr 3 (by omega))
  obtain ⟨Θy, ky, -, hy⟩ := exists_cornerAngle_turn hq hfib hb hc (hl 3 (by omega))
    (hr 2 (by omega))
  obtain ⟨Θz, kz, -, hz⟩ := exists_cornerAngle_turn hq hfib hc he (hl 2 (by omega))
    (hr 1 (by omega))
  obtain ⟨Θv, kv, hv, -⟩ := exists_cornerAngle_turn hq hfib ha he (hr 0 (by omega))
    (hl 1 (by omega))
  have hfam (i : ℕ) : IsCurveFamily (rectangleFamilies a b c e i) := by
    rcases i with _ | _ | _ | _ | i <;> simpa only [rectangleFamilies]
  have hθ : ∀ i < 4, IsCornerTurn q (rectangleFamilies a b c e i)
      (rectangleFamilies a b c e (i + 1)) (rectangleVerticesOf x y z v (i + 1))
      (rectangleAngles Θx Θy Θz Θv i) := fun i hi => by
    match i, hi with
    | 0, _ => simp only [rectangleAngles]; exact hv
    | 1, _ => exact hz
    | 2, _ => exact hy
    | 3, _ => exact hx
  obtain ⟨μ, hμ, hμ'⟩ := exists_polygonIndex_family hq hfib hbij hle (rectangleTimes_four l m)
    (fun i _ => hfam i) rfl hθ ⟨⟨H.toHomotopy, fun s => isPolygonMap_of_boundaryIn h (H.prop s)⟩⟩
  refine ⟨μ, ⟨Θx, Θy, Θz, Θv, kx, ky, kz, kv, hμ⟩, ⟨Θx, Θy, Θz, Θv, kx, ky, kz, kv, hμ'⟩, ?_⟩
  rintro μ'' ⟨Θx', Θy', Θz', Θv', kx', ky', kz', kv', hμ''⟩
  have hf : ∀ p p' : Fin d → S, q p = q p' → ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ :=
    fun p p' => (hfib p p').1
  obtain ⟨t1, t2, t3⟩ := tangentLines ha hb hab
  obtain ⟨t1', t2', t3'⟩ := tangentLines hb hc hbc
  obtain ⟨t1'', t2'', t3''⟩ := tangentLines hc he hce
  obtain ⟨t1''', t2''', t3'''⟩ := tangentLines ha he hae
  obtain rfl := MaslovUnique.isCornerAngle_unique hf ha.disjoint t1 t2 t3 kx kx'
  obtain rfl := MaslovUnique.isCornerAngle_unique hf hb.disjoint t1' t2' t3' ky ky'
  obtain rfl := MaslovUnique.isCornerAngle_unique hf hc.disjoint t1'' t2'' t3'' kz kz'
  obtain rfl := MaslovUnique.isCornerAngle_unique hf ha.disjoint t1''' t2''' t3''' kv kv'
  exact hμ''.unique hq hfib hle (rectangleTimes_four l m) (fun i _ => hfam i) hμ'

section Classes

variable {x y z v : SymmetricProductSpace S d}

/-- The integer `μ` is the index of a class of rectangles: a representative has it. -/
def IsRectangleClassIndex [Nonempty S] (a b c e : Fin d → Circle → S)
    (ψ : RectangleClass (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) (torus fun k => range (e k)) x y z v) (μ : ℤ) : Prop :=
  ∃ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
    (h : BoundaryIn (rectangleBoundary (-1 / 2) (1 / 2) (torus fun k => range (a k))
      (torus fun k => range (b k)) (torus fun k => range (c k)) (torus fun k => range (e k))
      x y z v) u),
    Quot.mk _ ⟨u, h⟩ = ψ ∧
      HasRectangleIndex SymmetricProductSpace.mk a b c e x y z v (-1 / 2) (1 / 2) u μ

/-- For four families of curves that cross as they meet at the vertices, every class of rectangles
has exactly one index. -/
theorem existsUnique_isRectangleClassIndex [Nonempty S] (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hc : IsCurveFamily c) (he : IsCurveFamily e) (hab : Crosses a b)
    (hbc : Crosses b c) (hce : Crosses c e) (hae : Crosses a e)
    (ψ : RectangleClass (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) (torus fun k => range (e k)) x y z v) :
    ∃! μ, IsRectangleClassIndex a b c e ψ μ := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  set B : closedBall (0 : ℂ) 1 → Set (SymmetricProductSpace S d) :=
    rectangleBoundary (-1 / 2) (1 / 2) (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) (torus fun k => range (e k)) x y z v with hB
  have fam := fun {u u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
      (huu : ContinuousMap.HomotopicWith u u' (BoundaryIn B)) =>
    exists_rectangleIndex_family SymmetricProductSpace.contMDiff_mk
      SymmetricProductSpace.mk_eq_mk_iff (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp)
      ha hb hc he hab hbc hce hae standardHeights huu
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep ψ
  obtain ⟨μ, hμ, -, huniq⟩ := fam (ContinuousMap.HomotopicWith.refl u hu)
  refine ⟨μ, ⟨u, hu, rfl, hμ⟩, ?_⟩
  rintro μ' ⟨u', hu', heq, hμ'⟩
  refine huniq μ' ?_
  set P : {w // BoundaryIn B w} → Prop := fun w =>
    HasRectangleIndex SymmetricProductSpace.mk a b c e x y z v (-1 / 2) (1 / 2) w.1 μ' with hP
  have hresp : ∀ w w' : {w // BoundaryIn B w},
      ContinuousMap.HomotopicWith w.1 w'.1 (BoundaryIn B) → P w = P w' := fun w w' hww =>
    propext ⟨fun hw => by
      obtain ⟨ν, h1, h2, -⟩ := fam hww
      obtain ⟨ν', -, -, u1⟩ := fam (ContinuousMap.HomotopicWith.refl w.1 w.2)
      show HasRectangleIndex _ _ _ _ _ _ _ _ _ _ _ w'.1 μ'
      rw [show μ' = ν from (u1 μ' hw).trans (u1 ν h1).symm]
      exact h2,
    fun hw => by
      obtain ⟨ν, h1, -, u2⟩ := fam hww
      show HasRectangleIndex _ _ _ _ _ _ _ _ _ _ _ w.1 μ'
      rw [u2 μ' hw]
      exact h1⟩
  have := congrArg (Quot.lift P hresp) heq
  simp only [hP] at this
  exact this ▸ hμ'

/-- The index of the class of a rectangle at any heights is the index of the rectangle. -/
theorem isRectangleClassIndex_rectangleClassAt [Nonempty S] (h : -1 < l ∧ l < m ∧ m < 1)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : BoundaryIn (rectangleBoundary l m (torus fun k => range (a k))
      (torus fun k => range (b k)) (torus fun k => range (c k)) (torus fun k => range (e k))
      x y z v) u) {μ : ℤ}
    (hμ : HasRectangleIndex SymmetricProductSpace.mk a b c e x y z v l m u μ) :
    IsRectangleClassIndex a b c e (rectangleClassAt h u hu) μ := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  have hp := (exists_isRectangleMap standardHeights h).choose_spec
  exact ⟨_, hp.boundaryIn_comp hu, rfl, hμ.comp hp standardHeights h⟩

end Classes

end FloerAnalysis.Polygon
