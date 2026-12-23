/-
Two triangles that agree on an edge make up a disk with two edges.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Basic
import Canon.Lemmas.FloerAnalysis.HS.EdgeStraightening
import Canon.Lemmas.FloerAnalysis.TRI.DiscIndex
import Canon.Lemmas.FloerAnalysis.TRI.TriangleIndex

/-!
# Gluing two triangles along an edge

Two Whitney triangles that agree on the edge from `-1` to `-i` make up a Whitney disk on the two
other families, the first triangle in the upper half and the mirror image of the second in the
lower half.  Its index and its windings are the differences of those of the triangles.  Reflecting
a triangle interchanges its second and third edges and changes the signs of index and windings.

## Main results

* `FloerAnalysis.HS.isWhitneyDisk_glueAlongEdge`: the disk.
* `FloerAnalysis.HS.hasPolygonIndex_glueAlongEdge`, `FloerAnalysis.HS.hasWindingAt_glueAlongEdge`:
  index and windings of the disk.
* `FloerAnalysis.HS.hasPolygonIndex_comp_conjDisk`,
  `FloerAnalysis.HS.hasWindingAt_comp_conjDisk`: index and windings of the reflected triangle.
-/

noncomputable section

open Complex Metric Set HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.ClassMaslov
open scoped Manifold Topology Real ComplexConjugate

namespace FloerAnalysis.HS

variable {X : Type*} [TopologicalSpace X]

/-- Exponentials of imaginary numbers are in the disk. -/
theorem exp_mem_disk (s : ℝ) : Complex.exp (s * I) ∈ closedBall (0 : ℂ) 1 :=
  mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I s).le

/-- The conjugate of an exponential of an imaginary number. -/
theorem conj_exp_mul_I (s : ℝ) : conj (Complex.exp (s * I)) = Complex.exp ((-s : ℝ) * I) := by
  rw [← Complex.exp_conj]
  simp

/-- The same after a full turn. -/
theorem conj_exp_mul_I' (s : ℝ) :
    conj (Complex.exp (s * I)) = Complex.exp ((2 * π - s : ℝ) * I) := by
  rw [conj_exp_mul_I, show ((2 * π - s : ℝ) : ℂ) * I = ((-s : ℝ) : ℂ) * I + 2 * π * I by
    push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Two maps of the disk that agree on the edge from `-1` to `-i`, one in each half. -/
def glueAlongEdge (up down : C(closedBall (0 : ℂ) 1, X))
    (h : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 → (z : ℂ).im ≤ 0 →
      up z = down z) : C(closedBall (0 : ℂ) 1, X) where
  toFun z := if 0 ≤ (z : ℂ).im then diskExtension up (foldBack z)
    else diskExtension down (foldBack z)
  continuous_toFun := by
    have hk : ∀ z : closedBall (0 : ℂ) 1, foldBack z ∈ closedBall (0 : ℂ) 1 := fun z =>
      mem_closedBall_zero_iff.2 (norm_foldBack (mem_closedBall_zero_iff.1 z.2))
    have hc : Continuous fun z : closedBall (0 : ℂ) 1 => foldBack z :=
      continuousOn_iff_continuous_domRestrict.1 continuousOn_foldBack
    refine continuous_if_le continuous_const (by fun_prop)
      ((MultiplicityUnique.continuousOn_diskExtension up).comp_continuous hc hk).continuousOn
      ((MultiplicityUnique.continuousOn_diskExtension down).comp_continuous hc hk).continuousOn
      fun z hz => ?_
    obtain ⟨h1, h2, h3⟩ := foldBack_diameter (mem_closedBall_zero_iff.1 z.2) hz.symm
    simp only [diskExtension, dif_pos (hk z)]
    exact h ⟨_, hk z⟩ h1 h2 h3

variable {up down : C(closedBall (0 : ℂ) 1, X)}
  {h : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 → (z : ℂ).im ≤ 0 →
    up z = down z}

/-- The upper half is the first map. -/
theorem glueAlongEdge_straightenEdge {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    diskExtension (glueAlongEdge up down h) (straightenEdge z) = diskExtension up z := by
  have hn := mem_closedBall_zero_iff.1 hz
  obtain ⟨h1, h2⟩ := straightenEdge_mem hn
  rw [diskExtension, dif_pos (mem_closedBall_zero_iff.2 h1)]
  simp only [glueAlongEdge, ContinuousMap.coe_mk, if_pos h2, foldBack_straightenEdge hn]

/-- The lower half is the reflection of the second map. -/
theorem glueAlongEdge_conj_straightenEdge {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    diskExtension (glueAlongEdge up down h) (conj (straightenEdge z)) = diskExtension down z := by
  have hn := mem_closedBall_zero_iff.1 hz
  obtain ⟨h1, h2⟩ := straightenEdge_mem hn
  rw [diskExtension, dif_pos (mem_closedBall_zero_iff.2 (by simpa using h1))]
  simp only [glueAlongEdge, ContinuousMap.coe_mk, foldBack_conj, foldBack_straightenEdge hn,
    conj_im]
  rcases h2.eq_or_lt with h3 | h3
  · obtain ⟨e1, e2, e3⟩ := foldBack_diameter h1 h3.symm
    rw [foldBack_straightenEdge hn] at e1 e2 e3
    rw [if_pos (neg_nonneg.2 h3.ge), diskExtension, diskExtension, dif_pos hz, dif_pos hz]
    exact h ⟨z, hz⟩ e1 e2 e3
  · rw [if_neg (by linarith)]

variable {Ta Tb Tc : Set X} {x y v v' : X}

/-- Two triangles that agree on their second edge make up a disk on the two other edges. -/
theorem isWhitneyDisk_glueAlongEdge (hup : IsWhitneyTriangle Ta Tb Tc x y v' up)
    (hdown : IsWhitneyTriangle Ta Tb Tc x y v down) :
    IsWhitneyDisk Ta Tc v v' (glueAlongEdge up down h) := by
  obtain ⟨-, -, hv', hua, -, huc⟩ := hup
  obtain ⟨-, -, hv, hda, -, hdc⟩ := hdown
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz hr => ?_, fun z hz hr => ?_⟩
  · simp only [glueAlongEdge, ContinuousMap.coe_mk, hz, foldBack_neg_I, neg_im, I_im,
      if_neg (show ¬(0 : ℝ) ≤ -1 by norm_num)]
    rw [diskExtension, dif_pos (by simp)]
    exact hv _ rfl
  · simp only [glueAlongEdge, ContinuousMap.coe_mk, hz, foldBack_I, I_im,
      if_pos (zero_le_one (α := ℝ))]
    rw [diskExtension, dif_pos (by simp)]
    exact hv' _ rfl
  · obtain ⟨h1, h2, -⟩ := foldBack_circle hz
    simp only [glueAlongEdge, ContinuousMap.coe_mk, diskExtension,
      dif_pos (mem_closedBall_zero_iff.2 h1.le)]
    split_ifs
    · exact hua _ h1 (h2 hr)
    · exact hda _ h1 (h2 hr)
  · obtain ⟨h1, -, h2⟩ := foldBack_circle hz
    simp only [glueAlongEdge, ContinuousMap.coe_mk, diskExtension,
      dif_pos (mem_closedBall_zero_iff.2 h1.le)]
    split_ifs
    · exact huc _ h1 (h2 hr).1 (h2 hr).2
    · exact hdc _ h1 (h2 hr).1 (h2 hr).2

/-- Reflecting a triangle interchanges its second and third edges. -/
theorem isWhitneyTriangle_comp_conjDisk {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyTriangle Ta Tb Tc x y v u) :
    IsWhitneyTriangle Ta Tc Tb v y x (u.comp conjDisk) := by
  obtain ⟨hx, hy, hv, ha, hb, hc⟩ := hu
  refine ⟨fun z hz => hv _ ?_, fun z hz => hy _ ?_, fun z hz => hx _ ?_,
    fun z hn hr => ha _ ?_ ?_, fun z hn hr hi => hc _ ?_ ?_ ?_,
    fun z hn hr hi => hb _ ?_ ?_ ?_⟩ <;>
  simp [coe_conjDisk, *]

/-- The reflected map at a point. -/
theorem diskExtension_comp_conjDisk {u : C(closedBall (0 : ℂ) 1, X)} {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    diskExtension (u.comp conjDisk) z = diskExtension u (conj z) := by
  rw [diskExtension, dif_pos hz, diskExtension,
    dif_pos (mem_closedBall_zero_iff.2 (by simpa using hz))]
  rfl

section Index

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  [ChartedSpace (Fin d → ℂ) X] {q : (Fin d → S) → X}

/-- A turn is negated by a reparametrisation that exchanges the ends. -/
theorem hasEdgeTurn_reparam_reverse {c : Fin d → Circle → S} {P : ℝ → X}
    {Φ : ℝ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {t₀ t₁ δ : ℝ}
    (h : Polygon.HasEdgeTurn q c P Φ t₀ t₁ δ) {s₀ s₁ : ℝ} {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc s₀ s₁)) (hmaps : MapsTo φ (Icc s₀ s₁) (Icc t₀ t₁))
    (h₀ : φ s₀ = t₁) (h₁ : φ s₁ = t₀) :
    Polygon.HasEdgeTurn q c (P ∘ φ) (Φ ∘ φ) s₀ s₁ (-δ) := by
  obtain ⟨σ, ϑ, hc, hδ, hσ⟩ := h
  exact ⟨σ ∘ φ, ϑ ∘ φ, hc.comp hφ hmaps, by simp [h₀, h₁, hδ], fun t ht => hσ _ (hmaps ht)⟩

/-- The angle on the half circle of the image of a point of the boundary under the straightening. -/
def edgeAngle (s : ℝ) : ℝ := Real.arccos (straightenEdge (Complex.exp (s * I))).re

/-- The angle depends continuously on the point. -/
theorem continuous_edgeAngle : Continuous edgeAngle :=
  Real.continuous_arccos.comp (Complex.continuous_re.comp
    (continuousOn_straightenEdge.comp_continuous (by fun_prop) exp_mem_disk))

/-- Off the straightened edge the image of a boundary point is the exponential of its angle. -/
theorem exp_edgeAngle {s : ℝ} (h : 0 ≤ Real.cos s ∨ 0 ≤ Real.sin s) :
    Complex.exp (edgeAngle s * I) = straightenEdge (Complex.exp (s * I)) := by
  have hn := Complex.norm_exp_ofReal_mul_I s
  obtain ⟨-, h1⟩ := straightenEdge_of_upper hn
    (by rwa [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im])
  have h2 := (straightenEdge_mem hn.le).2
  have h3 := abs_le.1 ((Complex.abs_re_le_norm _).trans_eq h1)
  refine Complex.ext ?_ ?_
  · rw [Complex.exp_ofReal_mul_I_re, edgeAngle, Real.cos_arccos h3.1 h3.2]
  · rw [Complex.exp_ofReal_mul_I_im, edgeAngle, Real.sin_arccos, ← abs_of_nonneg h2,
      abs_im_eq_height h1, height]

/-- The angles of the right edge fill the first quarter. -/
theorem edgeAngle_mem_of_cos_nonneg {s : ℝ} (h : 0 ≤ Real.cos s) :
    edgeAngle s ∈ Icc 0 (π / 2) :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.2 (straightenEdge_re_nonneg
    (Complex.norm_exp_ofReal_mul_I s) (by rwa [Complex.exp_ofReal_mul_I_re]))⟩

/-- The angles of the edge from `i` to `-1` fill the second quarter. -/
theorem edgeAngle_mem_of_cos_nonpos {s : ℝ} (h : Real.cos s ≤ 0) (h' : 0 ≤ Real.sin s) :
    edgeAngle s ∈ Icc (π / 2) π := by
  refine ⟨not_lt.1 fun hlt => ?_, Real.arccos_le_pi _⟩
  exact absurd (straightenEdge_re_nonpos (Complex.norm_exp_ofReal_mul_I s)
    (by rwa [Complex.exp_ofReal_mul_I_re]) (by rwa [Complex.exp_ofReal_mul_I_im]))
    (not_le.2 (Real.arccos_lt_pi_div_two.1 hlt))

/-- The angles of the vertices. -/
theorem edgeAngle_vertices :
    edgeAngle (-(π / 2)) = 0 ∧ edgeAngle (π / 2) = π / 2 ∧ edgeAngle π = π := by
  refine ⟨?_, ?_, ?_⟩
  · rw [edgeAngle, ModelDisk.exp_neg_pi_div_two_mul_I, straightenEdge_neg_I]
    simp
  · rw [edgeAngle, ModelDisk.exp_pi_div_two_mul_I', straightenEdge_I]
    simp
  · rw [edgeAngle, Complex.exp_pi_mul_I, straightenEdge_neg_one]
    simp

/-- The angles of the edge from `i` to `-1`. -/
theorem cos_sin_of_mem_second {s : ℝ} (hs : s ∈ Icc (π / 2) π) :
    Real.cos s ≤ 0 ∧ 0 ≤ Real.sin s :=
  ⟨Real.cos_nonpos_of_pi_div_two_le_of_le hs.1 (by linarith [hs.2, Real.pi_pos]),
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hs.1, Real.pi_pos]) hs.2⟩

/-- The straightened edge is fixed by conjugation. -/
theorem conj_straightenEdge_exp {s : ℝ} (hs : s ∈ Icc π (3 * π / 2)) :
    conj (straightenEdge (Complex.exp (s * I))) = straightenEdge (Complex.exp (s * I)) := by
  refine Complex.conj_eq_iff_im.2 (straightenEdge_im_eq_zero (Complex.norm_exp_ofReal_mul_I s)
    ?_ ?_)
  · rw [Complex.exp_ofReal_mul_I_re]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hs.1, Real.pi_pos])
      (by linarith [hs.2])
  · rw [Complex.exp_ofReal_mul_I_im, ← Real.sin_sub_two_pi]
    exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hs.2, Real.pi_pos])
      (by linarith [hs.1, Real.pi_pos])

variable [RiemannSurface S] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [T2Space X]
  (hq : ContMDiff (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) 1 q)
  (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
  (hbij : ∀ p : Fin d → S, Function.Injective p →
    Function.Bijective (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) q p))
  {a b c : Fin d → Circle → S}

include hq hfib hbij in
/-- The index of the glued disk is the difference of those of the triangles, when the sums of
the angles differ as well. -/
theorem hasPolygonIndex_glueAlongEdge (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hc : CurveFamily.IsCurveFamily c)
    (hup : IsWhitneyTriangle (torus.model q fun k => range (a k))
      (torus.model q fun k => range (b k)) (torus.model q fun k => range (c k)) x y v' up)
    (hdown : IsWhitneyTriangle (torus.model q fun k => range (a k))
      (torus.model q fun k => range (b k)) (torus.model q fun k => range (c k)) x y v down)
    {θu θd θw : ℕ → ℝ}
    (hθ : θu 0 + θu 1 + θu 2 - (θd 0 + θd 1 + θd 2) = θw 0 + θw 1) {μu μd : ℤ}
    (hu : Polygon.HasPolygonIndex q 3 Polygon.triangleTimes (Polygon.triangleFamilies a b c) θu
      up μu)
    (hd : Polygon.HasPolygonIndex q 3 Polygon.triangleTimes (Polygon.triangleFamilies a b c) θd
      down μd) :
    Polygon.HasPolygonIndex q 2 Polygon.bigonTimes (Polygon.bigonFamilies a c) θw
      (glueAlongEdge up down h) (μu - μd) := by
  set w := glueAlongEdge up down h with hw
  obtain ⟨-, hedge⟩ := Polygon.isPolygonMap_of_isWhitneyDisk
    (isWhitneyDisk_glueAlongEdge (h := h) hup hdown)
  obtain ⟨Ψ, hΨ⟩ := TrivializationFamily.exists_frame (d := d) (isCompact_closedBall (0 : ℂ) 1)
    (fun z hz t ht => (convex_closedBall (0 : ℂ) 1).smul_mem_of_zero_mem
      (mem_closedBall_self zero_le_one) hz ht) (MultiplicityUnique.continuousOn_diskExtension w)
  have hΨ' : IsTrivialization w Ψ := Polygon.isTrivialization_iff_isFrameOn.2 hΨ
  have hmaps : MapsTo straightenEdge (closedBall (0 : ℂ) 1) (closedBall 0 1) := fun z hz =>
    mem_closedBall_zero_iff.2 (straightenEdge_mem (mem_closedBall_zero_iff.1 hz)).1
  have hΨu : IsTrivialization up (Ψ ∘ straightenEdge) :=
    Polygon.isTrivialization_iff_isFrameOn.2 (Polygon.IsFrameOn.pullback
      (f := diskExtension w) (p := straightenEdge) hΨ continuousOn_straightenEdge hmaps
      fun z hz => (glueAlongEdge_straightenEdge hz).symm)
  have hΨd : IsTrivialization down (Ψ ∘ fun z => conj (straightenEdge z)) :=
    Polygon.isTrivialization_iff_isFrameOn.2 (Polygon.IsFrameOn.pullback
      (f := diskExtension w) (p := fun z => conj (straightenEdge z)) hΨ
      (Complex.continuous_conj.comp_continuousOn continuousOn_straightenEdge)
      (fun z hz => mem_closedBall_zero_iff.2 (by simpa using hmaps hz))
      fun z hz => (glueAlongEdge_conj_straightenEdge hz).symm)
  have hπ := Real.pi_pos
  have hea := hedge 0 (by omega)
  have hec := hedge 1 (by omega)
  simp only [Polygon.bigonTimes, Polygon.bigonFamilies, Nat.reduceAdd] at hea hec
  obtain ⟨A₀, hA₀⟩ := Polygon.exists_edgeTurn hq hfib hbij ha hΨ' (t₀ := -(π / 2)) (t₁ := 0)
    fun s hs => hea s ⟨hs.1, by linarith [hs.2]⟩
  obtain ⟨A₁, hA₁⟩ := Polygon.exists_edgeTurn hq hfib hbij ha hΨ' (t₀ := 0) (t₁ := π / 2)
    fun s hs => hea s ⟨by linarith [hs.1], hs.2⟩
  obtain ⟨C₁, hC₁⟩ := Polygon.exists_edgeTurn hq hfib hbij hc hΨ' (t₀ := π / 2) (t₁ := π)
    fun s hs => hec s ⟨hs.1, by linarith [hs.2]⟩
  obtain ⟨C₀, hC₀⟩ := Polygon.exists_edgeTurn hq hfib hbij hc hΨ' (t₀ := π) (t₁ := 3 * π / 2)
    fun s hs => hec s ⟨by linarith [hs.1], hs.2⟩
  obtain ⟨-, huedge⟩ := Polygon.isPolygonMap_of_isWhitneyTriangle hup
  obtain ⟨B, hB⟩ := Polygon.exists_edgeTurn hq hfib hbij hb hΨu (t₀ := π) (t₁ := 3 * π / 2)
    (huedge 2 (by omega))
  obtain ⟨e0, e1, e2⟩ := edgeAngle_vertices
  have hφ := continuous_edgeAngle
  have hsecond : ∀ s ∈ Icc (π / 2) π, edgeAngle s ∈ Icc (π / 2) π ∧
      Complex.exp (edgeAngle s * I) = straightenEdge (Complex.exp (s * I)) := fun s hs =>
    ⟨edgeAngle_mem_of_cos_nonpos (cos_sin_of_mem_second hs).1 (cos_sin_of_mem_second hs).2,
      exp_edgeAngle (Or.inr (cos_sin_of_mem_second hs).2)⟩
  have hfirst : ∀ s ∈ Icc (-(π / 2)) (π / 2), edgeAngle s ∈ Icc 0 (π / 2) ∧
      Complex.exp (edgeAngle s * I) = straightenEdge (Complex.exp (s * I)) := fun s hs =>
    ⟨edgeAngle_mem_of_cos_nonneg (Real.cos_nonneg_of_mem_Icc hs),
      exp_edgeAngle (Or.inl (Real.cos_nonneg_of_mem_Icc hs))⟩
  -- the turns of the two triangles in the pulled back frames
  set δu : ℕ → ℝ := fun i => if i = 0 then A₁ else if i = 1 then C₁ else B with hδu
  set δd : ℕ → ℝ := fun i => if i = 0 then -A₀ else if i = 1 then -C₀ else B with hδd
  have htu : ∀ i < 3, Polygon.HasEdgeTurn q (Polygon.triangleFamilies a b c i)
      (fun s => diskExtension up (Complex.exp (s * I)))
      (fun s => (Ψ ∘ straightenEdge) (Complex.exp (s * I)))
      (Polygon.triangleTimes i) (Polygon.triangleTimes (i + 1)) (δu i) := by
    intro i hi
    match i, hi with
    | 0, _ =>
      refine (hA₁.reparam hφ.continuousOn (fun s hs => (hfirst s hs).1) e0 e1).congr
        (fun s hs => ?_) fun s hs => ?_
      · simp only [Function.comp_apply, (hfirst s hs).2]
        exact (glueAlongEdge_straightenEdge (exp_mem_disk s)).symm
      · simp only [Function.comp_apply, (hfirst s hs).2]
    | 1, _ =>
      refine (hC₁.reparam hφ.continuousOn (fun s hs => (hsecond s hs).1) e1 e2).congr
        (fun s hs => ?_) fun s hs => ?_
      · simp only [Function.comp_apply, (hsecond s hs).2]
        exact (glueAlongEdge_straightenEdge (exp_mem_disk s)).symm
      · simp only [Function.comp_apply, (hsecond s hs).2]
    | 2, _ => exact hB
  have htd : ∀ i < 3, Polygon.HasEdgeTurn q (Polygon.triangleFamilies a b c i)
      (fun s => diskExtension down (Complex.exp (s * I)))
      (fun s => (Ψ ∘ fun z => conj (straightenEdge z)) (Complex.exp (s * I)))
      (Polygon.triangleTimes i) (Polygon.triangleTimes (i + 1)) (δd i) := by
    intro i hi
    match i, hi with
    | 0, _ =>
      refine (hasEdgeTurn_reparam_reverse hA₀ (φ := fun s => -edgeAngle s) hφ.neg.continuousOn
        (fun s hs => ⟨by linarith [(hfirst s hs).1.2], by linarith [(hfirst s hs).1.1]⟩)
        (by simp [Polygon.triangleTimes, e0]) (by simp [Polygon.triangleTimes, e1])).congr
        (fun s hs => ?_) fun s hs => ?_
      · simp only [Function.comp_apply, ← conj_exp_mul_I, (hfirst s hs).2]
        exact (glueAlongEdge_conj_straightenEdge (exp_mem_disk s)).symm
      · simp only [Function.comp_apply, ← conj_exp_mul_I, (hfirst s hs).2]
    | 1, _ =>
      refine (hasEdgeTurn_reparam_reverse hC₀ (φ := fun s => 2 * π - edgeAngle s)
        (by fun_prop)
        (fun s hs => ⟨by linarith [(hsecond s hs).1.2], by linarith [(hsecond s hs).1.1]⟩)
        (by simp only [Polygon.triangleTimes, e1]; ring)
        (by simp only [Polygon.triangleTimes, e2]; ring)).congr (fun s hs => ?_) fun s hs => ?_
      · simp only [Function.comp_apply, ← conj_exp_mul_I', (hsecond s hs).2]
        exact (glueAlongEdge_conj_straightenEdge (exp_mem_disk s)).symm
      · simp only [Function.comp_apply, ← conj_exp_mul_I', (hsecond s hs).2]
    | 2, _ =>
      refine hB.congr (fun s hs => ?_) fun s hs => ?_
      · have hs' := conj_straightenEdge_exp hs
        beta_reduce
        rw [← glueAlongEdge_straightenEdge (h := h) (exp_mem_disk s),
          ← glueAlongEdge_conj_straightenEdge (h := h) (exp_mem_disk s), hs']
      · simp only [Function.comp_apply, conj_straightenEdge_exp hs]
  have hfam : ∀ i < 3, CurveFamily.IsCurveFamily (Polygon.triangleFamilies a b c i) := by
    intro i hi
    match i, hi with
    | 0, _ => exact ha
    | 1, _ => exact hc
    | 2, _ => exact hb
  have eu := hu.sum_turns_eq hq hfib Polygon.triangleTimes_le Polygon.triangleTimes_three hfam
    hΨu htu
  have ed := hd.sum_turns_eq hq hfib Polygon.triangleTimes_le Polygon.triangleTimes_three hfam
    hΨd htd
  refine ⟨Ψ, fun i => if i = 0 then A₀ + A₁ else C₁ + C₀, hΨ', fun i hi => ?_, ?_⟩
  · match i, hi with
    | 0, _ =>
      exact hA₀.trans hA₁ (by linarith : -(π / 2) ≤ (0 : ℝ))
        (by simp only [Polygon.bigonTimes, Nat.reduceAdd]; linarith)
        (isClosedEmbedding_torus hq hfib ha).injective
    | 1, _ =>
      exact hC₁.trans hC₀ (by linarith : π / 2 ≤ π)
        (by simp only [Polygon.bigonTimes, Nat.reduceAdd]; linarith)
        (isClosedEmbedding_torus hq hfib hc).injective
  · simp [hδu, hδd, Finset.sum_range_succ] at eu ed ⊢
    linarith

omit [RiemannSurface S] [T2Space X] in
/-- The index of a reflected triangle is the opposite one, for opposite angles. -/
theorem hasPolygonIndex_comp_conjDisk
    {u : C(closedBall (0 : ℂ) 1, X)} {θ θ' : ℕ → ℝ}
    (hθ : θ' 0 + θ' 1 + θ' 2 = -(θ 0 + θ 1 + θ 2)) {μ : ℤ}
    (hu : Polygon.HasPolygonIndex q 3 Polygon.triangleTimes (Polygon.triangleFamilies a b c) θ
      u μ) :
    Polygon.HasPolygonIndex q 3 Polygon.triangleTimes (Polygon.triangleFamilies a c b) θ'
      (u.comp conjDisk) (-μ) := by
  obtain ⟨Ψ, δ, hΨ, hδ, hμ⟩ := hu
  have hπ := Real.pi_pos
  refine ⟨Ψ ∘ conj, fun i => if i = 0 then -δ 0 else if i = 1 then -δ 2 else -δ 1,
    Polygon.isTrivialization_iff_isFrameOn.2 ((Polygon.isTrivialization_iff_isFrameOn.1
      hΨ).pullback Complex.continuous_conj.continuousOn
      (fun z hz => mem_closedBall_zero_iff.2 (by simpa using hz))
      fun z hz => diskExtension_comp_conjDisk hz), fun i hi => ?_, ?_⟩
  · match i, hi with
    | 0, _ =>
      refine (hasEdgeTurn_reparam_reverse (hδ 0 (by omega)) (φ := fun s => -s) (by fun_prop)
        (fun s hs => ?_) (by simp [Polygon.triangleTimes]) (by simp [Polygon.triangleTimes])).congr
        (fun s _ => ?_) fun s _ => ?_
      · simp only [Polygon.triangleTimes, mem_Icc] at hs ⊢
        constructor <;> linarith
      · simp only [Function.comp_apply, ← conj_exp_mul_I,
          diskExtension_comp_conjDisk (exp_mem_disk s)]
      · simp only [Function.comp_apply, ← conj_exp_mul_I]
    | 1, _ =>
      refine (hasEdgeTurn_reparam_reverse (hδ 2 (by omega)) (φ := fun s => 2 * π - s)
        (by fun_prop) (fun s hs => ?_) (by simp [Polygon.triangleTimes]; ring)
        (by simp [Polygon.triangleTimes]; ring)).congr (fun s _ => ?_) fun s _ => ?_
      · simp only [Polygon.triangleTimes, mem_Icc] at hs ⊢
        constructor <;> linarith
      · simp only [Function.comp_apply, ← conj_exp_mul_I',
          diskExtension_comp_conjDisk (exp_mem_disk s)]
      · simp only [Function.comp_apply, ← conj_exp_mul_I']
    | 2, _ =>
      refine (hasEdgeTurn_reparam_reverse (hδ 1 (by omega)) (φ := fun s => 2 * π - s)
        (by fun_prop) (fun s hs => ?_) (by simp [Polygon.triangleTimes]; ring)
        (by simp [Polygon.triangleTimes]; ring)).congr (fun s _ => ?_) fun s _ => ?_
      · simp only [Polygon.triangleTimes, mem_Icc] at hs ⊢
        constructor <;> linarith
      · simp only [Function.comp_apply, ← conj_exp_mul_I',
          diskExtension_comp_conjDisk (exp_mem_disk s)]
      · simp only [Function.comp_apply, ← conj_exp_mul_I']
  · simp [Finset.sum_range_succ] at hμ ⊢
    linarith

end Index

section Winding

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {p : S}

/-- A section along a disk winds, after a map of the disk into itself, as the composed disk
does. -/
theorem hasWinding_section_comp {u w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    {G : ℂ → Fin (d + 1) → ℂ} (hG : ContinuousOn G (closedBall 0 1))
    (hGl : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ P, SymmetricProductSpace.mk P = diskExtension w z →
      ∃ e : ℂ, e ≠ 0 ∧ G z = e • DivisorLift.coordVec p P)
    {g : ℂ → ℂ} (hg : ContinuousOn g (closedBall 0 1))
    (hmaps : MapsTo g (closedBall (0 : ℂ) 1) (closedBall 0 1))
    (he : ∀ z ∈ closedBall (0 : ℂ) 1, diskExtension w (g z) = diskExtension u z) {n : ℤ}
    (hn : HasWindingAt p u n) : HasWinding (fun z => G (g z) 0) n := by
  have hc : ContinuousOn (fun z => G (g z)) (closedBall 0 1) := hG.comp hg hmaps
  have hl : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ P, SymmetricProductSpace.mk P = diskExtension u z →
      ∃ e : ℂ, e ≠ 0 ∧ G (g z) = e • DivisorLift.coordVec p P := fun z hz P hP =>
    hGl _ (hmaps hz) P (hP.trans (he z hz).symm)
  obtain ⟨G', hG'c, hG'l, hG'w⟩ := hn
  have hne : ∀ z : ℂ, ‖z‖ = 1 → G (g z) 0 ≠ 0 := fun z hz h0 => by
    have hzb : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    refine hG'w.ne_zero hz ((DivisorLift.apply_zero_eq_zero_iff p
      SymmetricProductSpace.isQuotientMap_mk.surjective (hG'l z hzb)).2 ?_)
    exact (DivisorLift.apply_zero_eq_zero_iff p SymmetricProductSpace.isQuotientMap_mk.surjective
      (hl z hzb)).1 h0
  obtain ⟨m, hm⟩ := exists_hasWinding (g := fun z => G (g z) 0)
    (((continuous_apply 0).comp_continuousOn hc).mono sphere_subset_closedBall) hne
  have : HasWindingAt p u m := ⟨fun z => G (g z), hc, hl, hm⟩
  obtain rfl := this.unique ⟨G', hG'c, hG'l, hG'w⟩
  exact hm

/-- On an interval two lifts of one argument, one of them reparametrised, increase alike. -/
theorem increase_eq_of_reparam {g f : ℂ → ℂ} {ϑ ϑ' φ : ℝ → ℝ} {t₀ t₁ : ℝ} {A : Set ℝ}
    (ht : t₀ ≤ t₁)
    (hϑ : ContinuousOn ϑ (Icc t₀ t₁)) (hϑ' : ContinuousOn ϑ' A) (hφ : Continuous φ)
    (hmaps : MapsTo φ (Icc t₀ t₁) A)
    (h : ∀ t ∈ Icc t₀ t₁, Complex.exp (ϑ t * I) =
      g (Complex.exp (t * I)) / ‖g (Complex.exp (t * I))‖)
    (h' : ∀ t ∈ A, Complex.exp (ϑ' t * I) = f (Complex.exp (t * I)) / ‖f (Complex.exp (t * I))‖)
    (he : ∀ t ∈ Icc t₀ t₁, g (Complex.exp (t * I)) = f (Complex.exp (φ t * I))) :
    ϑ t₁ - ϑ t₀ = ϑ' (φ t₁) - ϑ' (φ t₀) :=
  sub_eq_sub_of_exp_eq (ϑ' := ϑ' ∘ φ) ht hϑ (hϑ'.comp hφ.continuousOn hmaps) fun t htm => by
    rw [h t htm, Function.comp_apply, h' _ (hmaps htm), he t htm]

/-- The winding of the glued disk is the difference of those of the two maps. -/
theorem hasWindingAt_glueAlongEdge
    {up down : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    {h : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 → (z : ℂ).im ≤ 0 →
      up z = down z} {n nu nd : ℤ}
    (hn : HasWindingAt p (glueAlongEdge up down h) n) (hu : HasWindingAt p up nu)
    (hd : HasWindingAt p down nd) : n = nu - nd := by
  obtain ⟨G, hG, hGl, hw⟩ := hn
  have hmaps : MapsTo straightenEdge (closedBall (0 : ℂ) 1) (closedBall 0 1) := fun z hz =>
    mem_closedBall_zero_iff.2 (straightenEdge_mem (mem_closedBall_zero_iff.1 hz)).1
  have hu' := hasWinding_section_comp hG hGl continuousOn_straightenEdge hmaps
    (fun z hz => glueAlongEdge_straightenEdge hz) hu
  have hd' := hasWinding_section_comp hG hGl
    (Complex.continuous_conj.comp_continuousOn continuousOn_straightenEdge)
    (fun z hz => mem_closedBall_zero_iff.2 (by simpa using hmaps hz))
    (fun z hz => glueAlongEdge_conj_straightenEdge hz) hd
  obtain ⟨ϑ₁, ϑ₂, c₁, c₂, h₁, h₂, e⟩ := hw
  obtain ⟨u₁, u₂, cu₁, cu₂, hu₁, hu₂, eu⟩ := hu'
  obtain ⟨d₁, d₂, cd₁, cd₂, hd₁, hd₂, ed⟩ := hd'
  obtain ⟨e0, e1, e2⟩ := edgeAngle_vertices
  have hπ := Real.pi_pos
  have hφ := continuous_edgeAngle
  have hfirst : ∀ s ∈ Icc (-(π / 2)) (π / 2), edgeAngle s ∈ Icc 0 (π / 2) ∧
      Complex.exp (edgeAngle s * I) = straightenEdge (Complex.exp (s * I)) := fun s hs =>
    ⟨edgeAngle_mem_of_cos_nonneg (Real.cos_nonneg_of_mem_Icc hs),
      exp_edgeAngle (Or.inl (Real.cos_nonneg_of_mem_Icc hs))⟩
  have hsecond : ∀ s ∈ Icc (π / 2) π, edgeAngle s ∈ Icc (π / 2) π ∧
      Complex.exp (edgeAngle s * I) = straightenEdge (Complex.exp (s * I)) := fun s hs =>
    ⟨edgeAngle_mem_of_cos_nonpos (cos_sin_of_mem_second hs).1 (cos_sin_of_mem_second hs).2,
      exp_edgeAngle (Or.inr (cos_sin_of_mem_second hs).2)⟩
  have k₁ := increase_eq_of_reparam (g := fun z => G (straightenEdge z) 0)
    (f := fun z => G z 0) (φ := edgeAngle) (by linarith) cu₁ c₁
    hφ (fun s hs => ⟨by linarith [(hfirst s hs).1.1], (hfirst s hs).1.2⟩) hu₁ h₁
    fun s hs => by simp only [(hfirst s hs).2]
  have l₁ := increase_eq_of_reparam (g := fun z => G (conj (straightenEdge z)) 0)
    (f := fun z => G z 0) (φ := fun s => -edgeAngle s)
    (by linarith) cd₁ c₁ hφ.neg
    (fun s hs => ⟨by linarith [(hfirst s hs).1.2], by linarith [(hfirst s hs).1.1]⟩) hd₁ h₁
    fun s hs => by simp only [← conj_exp_mul_I, (hfirst s hs).2]
  have hsub : Icc (π / 2) π ⊆ Icc (π / 2) (3 * π / 2) := Icc_subset_Icc le_rfl (by linarith)
  have hsub' : Icc π (3 * π / 2) ⊆ Icc (π / 2) (3 * π / 2) := Icc_subset_Icc (by linarith) le_rfl
  have k₂ := increase_eq_of_reparam (g := fun z => G (straightenEdge z) 0)
    (f := fun z => G z 0) (φ := edgeAngle) (by linarith)
    (cu₂.mono hsub) c₂ hφ (fun s hs => hsub (hsecond s hs).1) (fun s hs => hu₂ s (hsub hs)) h₂
    fun s hs => by simp only [(hsecond s hs).2]
  have l₂ := increase_eq_of_reparam (g := fun z => G (conj (straightenEdge z)) 0)
    (f := fun z => G z 0) (φ := fun s => 2 * π - edgeAngle s)
    (by linarith) (cd₂.mono hsub) c₂ (by fun_prop)
    (fun s hs => ⟨by linarith [(hsecond s hs).1.2], by linarith [(hsecond s hs).1.1]⟩)
    (fun s hs => hd₂ s (hsub hs)) h₂
    fun s hs => by simp only [← conj_exp_mul_I', (hsecond s hs).2]
  have m₂ := sub_eq_sub_of_exp_eq (a := π) (b := 3 * π / 2) (by linarith) (cu₂.mono hsub')
    (cd₂.mono hsub') fun s hs => by
      rw [hu₂ s (hsub' hs), hd₂ s (hsub' hs)]
      simp only [Function.comp_apply, conj_straightenEdge_exp hs]
  rw [e0, e1] at k₁
  rw [e1, e2] at k₂
  simp only [e0, e1, neg_zero] at l₁
  simp only [e1, e2, show 2 * π - π / 2 = 3 * π / 2 by ring, show 2 * π - π = π by ring] at l₂
  have key : (2 * π) * (n : ℝ) = (2 * π) * ((nu : ℝ) - nd) := by linarith
  exact_mod_cast mul_left_cancel₀ (by positivity) key

/-- Reflection negates the winding. -/
theorem hasWindingAt_comp_conjDisk {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    {n : ℤ} (hn : HasWindingAt p u n) : HasWindingAt p (u.comp conjDisk) (-n) := by
  obtain ⟨G, hG, hGl, ϑ₁, ϑ₂, c₁, c₂, h₁, h₂, e⟩ := hn
  have hmaps : MapsTo (fun z : ℂ => conj z) (closedBall 0 1) (closedBall 0 1) := fun z hz =>
    mem_closedBall_zero_iff.2 (by simpa using hz)
  refine ⟨G ∘ conj, hG.comp Complex.continuous_conj.continuousOn hmaps, fun z hz P hP =>
    hGl _ (hmaps hz) P (hP.trans (diskExtension_comp_conjDisk hz)),
    fun t => ϑ₁ (-t), fun t => ϑ₂ (2 * π - t), c₁.comp (by fun_prop) fun t ht => ?_,
    c₂.comp (by fun_prop) fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · rw [h₁ (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩]
    simp only [Function.comp_apply, ← conj_exp_mul_I]
  · rw [h₂ (2 * π - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩]
    simp only [Function.comp_apply, ← conj_exp_mul_I']
  · push_cast
    simp only [neg_neg, show 2 * π - 3 * π / 2 = π / 2 by ring,
      show 2 * π - π / 2 = 3 * π / 2 by ring]
    linarith

end Winding

end FloerAnalysis.HS
