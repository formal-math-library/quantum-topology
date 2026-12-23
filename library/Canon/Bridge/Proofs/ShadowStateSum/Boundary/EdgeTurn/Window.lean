import Canon.Bridge.Proofs.ShadowStateSum.Boundary.EdgeMatch.Flip
import Canon.Lemmas.Jordan.Arc
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.SphereData
import Canon.Other.Proofs.Lemmas.Manifold.OrientationAt.Sides

/-!
# A window at the bottom of a cone

At the point of the bottom of a cone where the reflection of the slots fixes the imaginary axis, a
small box meets no tube, no other cone, and the cone in its upper half only.  So a picture is, in
this box, a chart of a half neighbourhood of the face.

## Main definitions

* `Canon.CraneYetter.windowPoint`, `Canon.CraneYetter.window`: the point and the box;
* `Canon.CraneYetter.flipAcross`: the reflection of the slots, continued across the bottom.

## Main results

* `Canon.CraneYetter.UsedPicture.exists_windowPoint`, `exists_below`;
* `Canon.CraneYetter.isTopologicallyOrientationPreservingAt_flipAcross`: continued across and
  mirrored, the reflection reverses the orientation of space.
-/

open Set Function Filter Topology
open scoped Manifold ComplexConjugate

noncomputable section

namespace Canon.CraneYetter

open SphereThree

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The height of the bottom of a cone. -/
def bottomHeight : ℝ := 24 - 1 / 16

/-- The point of the bottom on the imaginary axis that the reflection fixes. -/
def windowPoint (k : Fin 5) : E :=
  fingerPoint k (⟨0, Real.sqrt orthoSq⟩, -1)

/-- A box about the point of the bottom. -/
def window (k : Fin 5) : Set E :=
  {p | |p 0 - 16 * (k : ℕ)| < 1 / 500 ∧ |p 1 - bottomHeight| < 1 / 500 ∧
    |p 2 - 3 / 40 * Real.sqrt orthoSq| < 1 / 500}

theorem sqrt_orthoSq_bounds : 29 / 90 < Real.sqrt orthoSq ∧ Real.sqrt orthoSq < 1 / 3 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num [orthoSq]),
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num [orthoSq])⟩

theorem windowPoint_mem (k : Fin 5) : windowPoint k ∈ window k := by
  simp [window, windowPoint, fingerPoint, bottomHeight]
  norm_num

theorem isOpen_window (k : Fin 5) : IsOpen (window k) := by
  have h : ∀ (i : Fin 3) (a : ℝ), IsOpen {p : E | |p i - a| < 1 / 500} := fun i a =>
    isOpen_lt (by fun_prop) continuous_const
  exact (h 0 _).inter ((h 1 _).inter (h 2 _))

theorem convex_window (k : Fin 5) : Convex ℝ (window k) := by
  have h : ∀ (i : Fin 3) (a : ℝ), Convex ℝ {p : E | |p i - a| < 1 / 500} := fun i a => by
    have e : {p : E | |p i - a| < 1 / 500} =
        (EuclideanSpace.proj i : E →L[ℝ] ℝ) ⁻¹' Ioo (a - 1 / 500) (a + 1 / 500) := by
      ext p
      simp only [mem_ofPred_eq, mem_preimage, mem_Ioo, PiLp.proj_apply]
      rw [abs_lt]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [e]
    exact (convex_Ioo _ _).linear_preimage (EuclideanSpace.proj i : E →L[ℝ] ℝ).toLinearMap
  exact (h 0 _).inter ((h 1 _).inter (h 2 _))

/-- A point of a cone in the box is in the cone of the box. -/
theorem eq_of_fingerPoint_mem_window {k l : Fin 5} {x : ℂ × ℝ}
    (hx : x ∈ openConeModel false ∪ coneBoundaryModel false) (h : fingerPoint l x ∈ window k) :
    l = k := by
  obtain ⟨h1, -, -⟩ := h
  obtain ⟨h3, -⟩ := coneModel_bounds hx
  have := (Complex.abs_re_le_norm x.1).trans h3
  refine finger_unique (x := fingerPoint l x 0) ?_ (h1.le.trans (by norm_num))
  simp [fingerPoint, abs_mul]
  linarith

/-- The coordinates of a point of the box at its finger. -/
theorem exists_fingerPoint_eq {k : Fin 5} {p : E} (hp : p ∈ window k) :
    ∃ x : ℂ × ℝ, fingerPoint k x = p ∧ |x.1.re| < 2 / 75 ∧ 22 / 75 < x.1.im ∧ x.1.im < 27 / 75 ∧
      |x.2 + 1| < 4 / 125 ∧ 2 * orthoSq ≤ ‖x.1‖ ∧ ‖x.1‖ < 2 / 5 := by
  obtain ⟨h1, h2, h3⟩ := hp
  obtain ⟨hs1, hs2⟩ := sqrt_orthoSq_bounds
  let z : ℂ := ⟨40 / 3 * (p 0 - 16 * (k : ℕ)), 40 / 3 * p 2⟩
  have hre : |z.re| < 2 / 75 := by
    simp only [z, abs_mul]; norm_num at *; linarith
  obtain ⟨h3a, h3b⟩ := abs_lt.1 h3
  have him : 22 / 75 < z.im ∧ z.im < 27 / 75 := by
    simp only [z]; constructor <;> linarith
  refine ⟨(z, 16 * (p 1 - 24)), ?_, hre, him.1, him.2, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [fingerPoint, z] <;> ring
  · rw [show (16 * (p 1 - 24) + 1 : ℝ) = 16 * (p 1 - bottomHeight) by rw [bottomHeight]; ring,
      abs_mul]
    norm_num; linarith
  · refine le_trans ?_ (Complex.abs_im_le_norm z)
    rw [abs_of_pos (by linarith), orthoSq]
    linarith
  · refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im z) ?_
    rw [abs_of_pos (show 0 < z.im by linarith)]
    linarith

/-- In the box the cone is the part above its bottom. -/
theorem mem_cone_of_mem_window {k : Fin 5} {x : ℂ × ℝ} (h : fingerPoint k x ∈ window k) :
    (bottomHeight < fingerPoint k x 1 → x ∈ openConeModel false) ∧
      (fingerPoint k x 1 = bottomHeight → x.2 = -1 ∧ x ∈ coneBoundaryModel false) ∧
      (x ∈ coneBoundaryModel false → fingerPoint k x 1 = bottomHeight) := by
  obtain ⟨x', e, -, -, -, hy, -, hn⟩ := exists_fingerPoint_eq h
  obtain rfl := fingerPoint_injective k e
  obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
  simp only [fingerPoint, bottomHeight, Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.toLp_apply]
  refine ⟨fun h1 => ?_, fun h1 => ?_, fun hx => ?_⟩
  · simp only [openConeModel, sideSign, cond_false, mem_ofPred_eq]
    constructor <;> linarith
  · have e2 : x'.2 = -1 := by linarith
    refine ⟨e2, ?_⟩
    obtain ⟨z, y⟩ := x'
    subst e2
    exact mem_cone_bottom.2 (by linarith)
  · rcases (mem_cone_cases hx).2 with e2 | e2 <;> linarith

/-- No tube meets the box, nor its closure. -/
theorem ribbonTube_notMem_window (B : BlockArcs) (j : Fin 10) {p : ℝ × ℂ} (hp : ‖p.2‖ ≤ 1)
    (k : Fin 5) : ribbonTube (B.arc j) p ∉ window k := by
  rintro ⟨-, h2, h3⟩
  obtain ⟨h2a, -⟩ := abs_lt.1 h2
  obtain ⟨h3a, -⟩ := abs_lt.1 h3
  rw [bottomHeight] at h2a
  obtain ⟨e, he⟩ := exists_uprightParam B j (p := p)
    (((Complex.abs_re_le_norm p.2).trans hp).trans (by norm_num)) (by linarith)
  have hup := ribbonTube_upright B j e (y := ribbonTube (B.arc j) p 1) (by linarith) p.2
  rw [← he] at hup
  have hz := congrArg (fun q : E => q 2) hup
  simp only [strandShift, tubeRadius] at hz
  simp at hz
  have := (strandPlace_circle (B.endAt j e).2).1
  have := (abs_le.1 ((Complex.abs_im_le_norm p.2).trans hp)).2
  linarith [sqrt_orthoSq_bounds.1]

variable {B : BlockArcs} {K : Set (Fin 5)} {J : Set (Fin 10)} {X : Type*} [TopologicalSpace X]
  {A : Set X} {face : Fin 5 → Set X} {coord : Fin 5 → X → ℂ × ℝ} {rim : Fin 10 → Set X}
  {angle : Fin 10 → X → Circle} {k : Fin 5}

/-- A point of the box below the bottom, or on it, is in a picture. -/
theorem UsedPicture.mem_image_of_mem_window (P : UsedPicture B K J A face coord rim angle)
    {p : E} (hp : p ∈ window k) (h : p 1 ≤ bottomHeight) :
    toSphereThree p ∈ P.picture '' A := by
  rw [P.image_picture]
  rintro ⟨q, hq, e⟩
  obtain rfl := toSphereThree_injective e
  rcases hq with hq | ⟨-, j, -, w, hw, rfl⟩
  · obtain ⟨l, -, x, hx, rfl⟩ := mem_iUnion₂.1 hq
    obtain rfl := eq_of_fingerPoint_mem_window (.inl hx) hp
    simp only [openConeModel, sideSign, cond_false, mem_ofPred_eq] at hx
    simp [fingerPoint, bottomHeight] at h
    linarith [hx.2]
  · exact ribbonTube_notMem_window B j hw.le k hp

/-- In the box a picture is below the bottom. -/
theorem UsedPicture.apply_le_bottomHeight (P : UsedPicture B K J A face coord rim angle)
    (hk : k ∈ K) {y : X} (hy : y ∈ A) {p : E} (hp : p ∈ window k)
    (he : P.picture y = toSphereThree p) : p 1 ≤ bottomHeight := by
  by_contra h
  have h1 : P.picture y ∈ P.picture '' A := mem_image_of_mem _ hy
  rw [P.image_picture] at h1
  obtain ⟨x, hx, -⟩ := exists_fingerPoint_eq hp
  exact h1 ⟨p, .inl (mem_iUnion₂.2 ⟨k, hk, x,
    (mem_cone_of_mem_window (hx.symm ▸ hp)).1 (hx.symm ▸ not_le.1 h), hx⟩), he.symm⟩

/-- On a face in the box a picture is at the bottom, in the coordinates of the face. -/
theorem UsedPicture.of_mem_face (P : UsedPicture B K J A face coord rim angle) (hk : k ∈ K)
    {l : Fin 5} (hl : l ∈ K) {y : X} (hy : y ∈ A ∩ face l) {p : E} (hp : p ∈ window k)
    (he : P.picture y = toSphereThree p) :
    l = k ∧ fingerPoint k (coord k y) = p ∧ p 1 = bottomHeight ∧ (coord k y).2 = -1 ∧
      2 * orthoSq ≤ ‖(coord k y).1‖ := by
  have h1 := (P.mem_face_iff l hl y hy.1).1 hy.2
  rw [he, toSphereThree_injective.mem_set_image] at h1
  obtain ⟨x, hx, rfl⟩ := h1
  obtain rfl := eq_of_fingerPoint_mem_window (.inr hx) hp
  have h2 := P.picture_face l hk y hy
  rw [he] at h2
  obtain rfl := fingerPoint_injective l (toSphereThree_injective h2)
  have h3 := (mem_cone_of_mem_window hp).2.2 hx
  obtain ⟨x', e, -, -, -, -, hn, -⟩ := exists_fingerPoint_eq hp
  exact ⟨rfl, rfl, h3, ((mem_cone_of_mem_window hp).2.1 h3).1, fingerPoint_injective l e ▸ hn⟩

/-- A point at the bottom in the box is on the face. -/
theorem UsedPicture.mem_face_of_bottom (P : UsedPicture B K J A face coord rim angle)
    (hk : k ∈ K) {y : X} (hy : y ∈ A) {p : E} (hp : p ∈ window k)
    (he : P.picture y = toSphereThree p) (h : p 1 = bottomHeight) : y ∈ face k := by
  rw [P.mem_face_iff k hk y hy, he, toSphereThree_injective.mem_set_image]
  obtain ⟨x, rfl, -⟩ := exists_fingerPoint_eq hp
  exact mem_image_of_mem _ ((mem_cone_of_mem_window hp).2.1 h).2

/-- The point of the face over the middle of the box. -/
theorem UsedPicture.exists_windowPoint (P : UsedPicture B K J A face coord rim angle)
    (hk : k ∈ K) : ∃ y ∈ A ∩ face k, coord k y = (⟨0, Real.sqrt orthoSq⟩, -1) ∧
      P.picture y = toSphereThree (windowPoint k) ∧ ∀ j ∈ J, y ∉ rim j := by
  have hh : windowPoint k 1 = bottomHeight := by
    norm_num [windowPoint, fingerPoint, bottomHeight]
  obtain ⟨y, hy, e⟩ := P.mem_image_of_mem_window (windowPoint_mem k) hh.le
  have hf := P.mem_face_of_bottom hk hy (windowPoint_mem k) e hh
  refine ⟨y, ⟨hy, hf⟩, fingerPoint_injective k
    (P.of_mem_face hk hk ⟨hy, hf⟩ (windowPoint_mem k) e).2.1, e, fun j hj hr => ?_⟩
  obtain ⟨w, hw, -, hwe⟩ := (P.mem_rim_iff j hj y hy).1 hr
  exact ribbonTube_notMem_window B j hw.le k
    (toSphereThree_injective (e.symm.trans hwe) ▸ windowPoint_mem k)

/-- Every neighbourhood of the point over the middle of the box has points strictly below. -/
theorem UsedPicture.exists_below [T2Space X] (P : UsedPicture B K J A face coord rim angle)
    (hA : IsCompact A) {y₀ : X} (hy₀ : y₀ ∈ A)
    (he : P.picture y₀ = toSphereThree (windowPoint k)) {U : Set X} (hU : U ∈ 𝓝 y₀) :
    ∃ y ∈ A ∩ U, ∃ p ∈ window k, P.picture y = toSphereThree p ∧ p 1 < bottomHeight := by
  have : Nonempty X := ⟨y₀⟩
  let low : ℝ → E := fun s => windowPoint k + s • !₂[0, -1, 0]
  have hlow : Continuous low := by fun_prop
  have hlow0 : low 0 = windowPoint k := by simp [low]
  have hmem : ∀ᶠ s in 𝓝[>] (0 : ℝ), low s ∈ window k ∧ low s 1 < bottomHeight := by
    refine ((hlow.continuousAt.eventually_mem ?_).filter_mono nhdsWithin_le_nhds).and ?_
    · rw [hlow0]; exact (isOpen_window k).mem_nhds (windowPoint_mem k)
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      simp [low, windowPoint, fingerPoint, bottomHeight]
      linarith
  have hinv : ContinuousOn (invFunOn P.picture A) (P.picture '' A) :=
    Jordan.continuousOn_invFunOn hA P.continuousOn_picture P.injOn_picture
  have h0 : invFunOn P.picture A (toSphereThree (low 0)) = y₀ := by
    rw [hlow0, ← he]
    exact P.injOn_picture.leftInvOn_invFunOn hy₀
  have hlim : Tendsto (fun s => invFunOn P.picture A (toSphereThree (low s))) (𝓝[>] 0)
      (𝓝 y₀) := by
    rw [← h0]
    refine (hinv.continuousWithinAt ⟨y₀, hy₀, by rw [hlow0, he]⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨((continuous_toSphereThree.comp hlow).tendsto 0).mono_left
        nhdsWithin_le_nhds, hmem.mono fun s hs => P.mem_image_of_mem_window hs.1 hs.2.le⟩)
  obtain ⟨s, hs, hsU⟩ := (hmem.and (hlim.eventually hU)).exists
  have him := P.mem_image_of_mem_window hs.1 hs.2.le
  exact ⟨_, ⟨invFunOn_mem him, hsU⟩, low s, hs.1, invFunOn_eq him, hs.2⟩

/-! ### The reflection continued across the bottom -/

/-- The reflection of the slots continued across the bottom of the cone at `k`, read from the
mirrored coordinates at the finger `l`. -/
def flipAcross (k l : Fin 5) (p : E) : E :=
  !₂[16 * (k : ℕ) + 3 / 40 * (orthoSq * -(40 / 3 * (p 0 - 16 * (l : ℕ))) /
      ((40 / 3 * (p 0 - 16 * (l : ℕ))) ^ 2 + (40 / 3 * p 2) ^ 2)),
    2 * bottomHeight - p 1,
    3 / 40 * (orthoSq * (40 / 3 * p 2) /
      ((40 / 3 * (p 0 - 16 * (l : ℕ))) ^ 2 + (40 / 3 * p 2) ^ 2))]

theorem flipAcross_apply_one (k l : Fin 5) (p : E) :
    flipAcross k l p 1 = 2 * bottomHeight - p 1 := by
  simp [flipAcross]

/-- On the bottom the continued reflection undoes the reflection and the mirror. -/
theorem flipAcross_fingerPoint (k l : Fin 5) {x : ℂ × ℝ} (hb : x.2 = -1)
    (hn : 2 * orthoSq ≤ ‖x.1‖) :
    flipAcross k l (fingerPoint l (fingerMirror (coneFlip x))) = fingerPoint k x := by
  obtain ⟨⟨a, b⟩, y⟩ := x
  dsimp only at hb hn
  subst hb
  have hq : orthoSq ≠ 0 := by norm_num [orthoSq]
  have h0 : a * a + b * b ≠ 0 := fun h => by
    rw [Complex.norm_def, Complex.normSq_mk, h, Real.sqrt_zero] at hn
    norm_num [orthoSq] at hn
  rw [coneFlip, if_pos rfl, if_pos hn]
  ext i
  fin_cases i <;>
    simp [flipAcross, fingerPoint, fingerMirror, bottomHeight, Complex.div_re, Complex.div_im,
      Complex.normSq_mk] <;>
    (have h1 : a ^ 2 + b ^ 2 ≠ 0 := by simpa [sq] using h0) <;>
    field_simp <;> ring

theorem injOn_flipAcross (k l : Fin 5) : InjOn (flipAcross k l) (window l) := by
  intro p hp p' hp' h
  have h0 := congrArg (fun q : E => q 0) h
  have h1 := congrArg (fun q : E => q 1) h
  have h2 := congrArg (fun q : E => q 2) h
  have pos : ∀ q ∈ window l, 0 < 40 / 3 * q 2 := fun q hq => by
    linarith [(abs_lt.1 hq.2.2).1, sqrt_orthoSq_bounds.1]
  have hq : orthoSq ≠ 0 := by norm_num [orthoSq]
  simp [flipAcross] at h0 h1 h2
  set a := 40 / 3 * (p 0 - 16 * (l : ℕ))
  set b := 40 / 3 * p 2
  set a' := 40 / 3 * (p' 0 - 16 * (l : ℕ))
  set b' := 40 / 3 * p' 2
  have hb : 0 < b := pos p hp
  have hb' : 0 < b' := pos p' hp'
  have hn : 0 < a ^ 2 + b ^ 2 := by positivity
  have hn' : 0 < a' ^ 2 + b' ^ 2 := by positivity
  rw [div_eq_div_iff hn.ne' hn'.ne'] at h0 h2
  have e0 : a * (a' ^ 2 + b' ^ 2) = a' * (a ^ 2 + b ^ 2) := mul_left_cancel₀ hq (by linarith)
  have e2 : b * (a' ^ 2 + b' ^ 2) = b' * (a ^ 2 + b ^ 2) := mul_left_cancel₀ hq (by linarith)
  have hnn : (a ^ 2 + b ^ 2) * (a' ^ 2 + b' ^ 2) *
      ((a' ^ 2 + b' ^ 2) - (a ^ 2 + b ^ 2)) = 0 := by
    linear_combination (a * (a' ^ 2 + b' ^ 2) + a' * (a ^ 2 + b ^ 2)) * e0 +
      (b * (a' ^ 2 + b' ^ 2) + b' * (a ^ 2 + b ^ 2)) * e2
  have e := sub_eq_zero.1 ((mul_eq_zero.1 hnn).resolve_left (by positivity))
  rw [e] at e0 e2
  have ea := mul_right_cancel₀ hn.ne' e0
  have eb := mul_right_cancel₀ hn.ne' e2
  simp only [a, a', b, b'] at ea eb
  ext i
  fin_cases i <;> simp <;> linarith

theorem continuousOn_flipAcross (k l : Fin 5) : ContinuousOn (flipAcross k l) (window l) := by
  have hn : ∀ p ∈ window l,
      (40 / 3 * (p 0 - 16 * (l : ℕ))) ^ 2 + (40 / 3 * p 2) ^ 2 ≠ 0 := fun p hp => by
    have : 0 < 40 / 3 * p 2 := by linarith [(abs_lt.1 hp.2.2).1, sqrt_orthoSq_bounds.1]
    positivity
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
  fin_cases i <;> simp <;> fun_prop (disch := exact hn)

/-- The derivative at the middle of the box is minus the identity. -/
theorem hasFDerivAt_flipAcross (k l : Fin 5) :
    HasFDerivAt (flipAcross k l) (-ContinuousLinearMap.id ℝ E) (windowPoint l) := by
  let a : E → ℝ := fun p => 40 / 3 * (p 0 - 16 * (l : ℕ))
  let b : E → ℝ := fun p => 40 / 3 * p 2
  have hproj : ∀ i : Fin 3, HasFDerivAt (fun p : E => p i) (EuclideanSpace.proj i : E →L[ℝ] ℝ)
      (windowPoint l) := fun i => (EuclideanSpace.proj i : E →L[ℝ] ℝ).hasFDerivAt
  have ha := ((hproj 0).sub_const (16 * ((l : ℕ) : ℝ))).const_mul (40 / 3)
  have hb := (hproj 2).const_mul (40 / 3)
  have hs : (Real.sqrt orthoSq) ^ 2 = orthoSq := Real.sq_sqrt (by norm_num [orthoSq])
  have a0 : a (windowPoint l) = 0 := by simp [a, windowPoint, fingerPoint]
  have b0 : b (windowPoint l) = Real.sqrt orthoSq := by
    simp [b, windowPoint, fingerPoint]
    ring
  have hn := (ha.pow 2).add (hb.pow 2)
  have hq : orthoSq ≠ 0 := by norm_num [orthoSq]
  have hn0 : a (windowPoint l) ^ 2 + b (windowPoint l) ^ 2 ≠ 0 := by
    rw [a0, b0, hs]; simpa
  have hi := (hasDerivAt_inv hn0).comp_hasFDerivAt (windowPoint l) hn
  have h0 := (((ha.neg.const_mul orthoSq).mul hi).const_mul (3 / 40)).const_add
    (16 * ((k : ℕ) : ℝ))
  have h2 := ((hb.const_mul orthoSq).mul hi).const_mul (3 / 40)
  have h1 := (hproj 1).const_sub (2 * bottomHeight)
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i
  · refine HasFDerivAt.congr_fderiv (h0.congr_of_eventuallyEq (Eventually.of_forall fun p => by
      simp [flipAcross, div_eq_mul_inv])) ?_
    ext v
    simp [a, b] at a0 b0 ⊢
    simp [a0, b0]
    field_simp
    rw [hs, mul_div_cancel_left₀ _ hq]
  · refine HasFDerivAt.congr_fderiv (h1.congr_of_eventuallyEq (Eventually.of_forall fun p => by
      simp [flipAcross, div_eq_mul_inv])) ?_
    ext v
    simp
  · refine HasFDerivAt.congr_fderiv (h2.congr_of_eventuallyEq (Eventually.of_forall fun p => by
      simp [flipAcross, div_eq_mul_inv])) ?_
    ext v
    simp [a, b] at a0 b0 ⊢
    simp [a0, b0]
    field_simp
    simp only [hs]
    field_simp
    ring

/-- **Continued across and mirrored, the reflection reverses the orientation of space.** -/
theorem isTopologicallyOrientationPreservingAt_flipAcross (k l : Fin 5) :
    IsTopologicallyOrientationPreservingAt (standardOrientation 3) (-standardOrientation 3)
      (flipAcross k l) (windowPoint l) := by
  have hd := hasFDerivAt_flipAcross k l
  refine Canon.isTopologicallyOrientationPreservingAt_of_preservesOrientation (isOpen_window l)
    (windowPoint_mem l) (continuousOn_flipAcross k l) (injOn_flipAcross k l)
    hd.differentiableAt.mdifferentiableAt ?_
  rw [show differential (𝓡 3) (𝓡 3) (flipAcross k l) (windowPoint l) =
    -ContinuousLinearMap.id ℝ E from mfderiv_eq_fderiv.trans hd.fderiv]
  have hdet : LinearMap.det (-ContinuousLinearMap.id ℝ E).toLinearMap < 0 := by
    rw [ContinuousLinearMap.toLinearMap_neg, ContinuousLinearMap.coe_id, ← neg_one_smul ℝ,
      LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]
    norm_num
  refine (preservesOrientation_or_neg ?_ _ _).resolve_left fun h => ?_
  · exact (Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2 hdet.ne.isUnit)
  · exact hdet.not_gt ((preservesOrientation_self_iff_det_pos _ _).1 h)

end Canon.CraneYetter

end
