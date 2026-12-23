/-
The double of a planar handlebody without the belt circles is the sphere without `g` circles.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleModel.Basic
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleModel.Holes

/-!
# From the double of a handlebody to the sphere

The double of the rounded handlebody of genus `g` is the set of pairs `(z, w)` of complex numbers
with the squared length of `w` equal to the profile at `z`.  Squeezing the holes and rescaling
carries the pairs over a point outside the closed holes onto the sphere without the `g` circles
`uCoord = sphereCentre g i`.

## Main definitions

* `Canon.DoubleModel.modelSet`, `Canon.DoubleModel.toSphere`, `Canon.DoubleModel.ofSphere`;
* `Canon.DoubleModel.sphereCentre`, `Canon.DoubleModel.tubeWidth`.

## Main results

* `Canon.DoubleModel.ofSphere_toSphere`, `Canon.DoubleModel.toSphere_ofSphere`;
* `Canon.DoubleModel.contMDiffAt_ofSphere`.
-/

noncomputable section

open Set Filter Complex
open scoped ContDiff Topology Manifold

namespace Canon.DoubleModel

open HandlebodyProfile (edge)

variable {g : ℕ}

/-- The double of the planar handlebody. -/
def modelSet (g : ℕ) : Set (ℂ × ℂ) := {p | planeProfile g p.1 = normSq p.2}

/-- The points of the double off the belt circles. -/
def offBelts (g : ℕ) : Set (ℂ × ℂ) := {p ∈ modelSet g | ∀ i, 0 < holeGap g i p.1}

/-- A point of the double lies over the disc of the handlebody. -/
theorem normSq_le_of_mem {p : ℂ × ℂ} (h : p ∈ modelSet g) :
    normSq p.1 ≤ discRadius g ^ 2 :=
  (le_of_planeProfile_nonneg (show 0 ≤ planeProfile g p.1 by
    rw [show planeProfile g p.1 = normSq p.2 from h]; exact normSq_nonneg _)).1

/-- The centre of a circle of the sphere. -/
def sphereCentre (g : ℕ) (i : Fin g) : ℝ := holeCentre g i / √(discRadius g ^ 2 + 1)

/-- The factor by which a middle point of the disc is shrunk. -/
theorem sqrt_scale_pos (g : ℕ) : 0 < √(discRadius g ^ 2 + 1) :=
  Real.sqrt_pos.2 (by positivity)

/-- The centre of a hole is at distance at least `2` inside the outer circle. -/
theorem holeCentre_add_one_le (i : Fin g) : holeCentre g i + 2 ≤ discRadius g := by
  have h : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.2
  simp only [holeCentre, discRadius]
  linarith

/-- The centres of the holes are positive reals. -/
theorem holeCentre_pos (i : Fin g) : 0 < holeCentre g i := by
  unfold holeCentre
  positivity

/-- The centres of the circles of the sphere are positive reals. -/
theorem sphereCentre_pos (i : Fin g) : 0 < sphereCentre g i :=
  div_pos (holeCentre_pos i) (sqrt_scale_pos g)

/-- The centres of the circles of the sphere increase with the index. -/
theorem sphereCentre_strictMono (g : ℕ) : StrictMono (sphereCentre g) := fun i j h => by
  refine div_lt_div_of_pos_right ?_ (sqrt_scale_pos g)
  have : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast h
  simp only [holeCentre]
  linarith

/-! ### The squared radius with a given share -/

/-- A neighbourhood of the interval up to the outer circle on which the share increases. -/
def shareBound (g : ℕ) : ℝ :=
  discRadius g ^ 2 + (exists_strictMonoOn_sphereShare (two_le_discRadius g)).choose

/-- The share increases with positive derivative below a bound beyond the outer circle. -/
theorem shareBound_spec (g : ℕ) :
    discRadius g ^ 2 < shareBound g ∧
      StrictMonoOn (sphereShare (discRadius g)) (Iio (shareBound g)) ∧
      ∀ e < shareBound g, 0 < deriv (sphereShare (discRadius g)) e := by
  obtain ⟨h, h1, h2⟩ := (exists_strictMonoOn_sphereShare (two_le_discRadius g)).choose_spec
  exact ⟨lt_add_of_pos_right _ h, h1, h2⟩

/-- The squared radius with a given share. -/
def shareInv (g : ℕ) (t : ℝ) : ℝ :=
  Function.invFunOn (sphereShare (discRadius g)) (Iio (shareBound g)) t

/-- Up to the outer circle the share is at most `1`. -/
theorem sphereShare_le_one {e : ℝ} (h : e ≤ discRadius g ^ 2) :
    sphereShare (discRadius g) e ≤ 1 := by
  obtain ⟨hb, hm, -⟩ := shareBound_spec g
  rw [← sphereShare_outer (two_le_discRadius g)]
  exact hm.monotoneOn (mem_Iio.2 (h.trans_lt hb)) hb h

/-- Inside the outer circle the share is below `1`. -/
theorem sphereShare_lt_one {e : ℝ} (h : e < discRadius g ^ 2) :
    sphereShare (discRadius g) e < 1 := by
  obtain ⟨hb, hm, -⟩ := shareBound_spec g
  rw [← sphereShare_outer (two_le_discRadius g)]
  exact hm (mem_Iio.2 (h.trans hb)) hb h

/-- Up to the outer circle `shareInv` undoes the share. -/
theorem shareInv_sphereShare {e : ℝ} (h : e ≤ discRadius g ^ 2) :
    shareInv g (sphereShare (discRadius g) e) = e := by
  obtain ⟨hb, hm, -⟩ := shareBound_spec g
  exact hm.injOn.leftInvOn_invFunOn (mem_Iio.2 (h.trans_lt hb))

/-- Every number between `0` and `1` is a share of a squared radius up to the outer circle. -/
theorem exists_sphereShare_eq {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∃ e, 0 ≤ e ∧ e ≤ discRadius g ^ 2 ∧ sphereShare (discRadius g) e = t := by
  have hR := two_le_discRadius g
  obtain ⟨e, he, het⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ discRadius g ^ 2 by positivity)
    (fun e _ => (contDiffAt_sphereShare hR e).continuousAt.continuousWithinAt)
    (show t ∈ Icc (sphereShare (discRadius g) 0) (sphereShare (discRadius g) (discRadius g ^ 2)) by
      rw [sphereShare_outer hR, sphereShare, zero_mul]
      exact ⟨h0, h1⟩)
  exact ⟨e, he.1, he.2, het⟩

/-- On `[0, 1]` the inverse of the share has values up to the outer circle with the given share. -/
theorem shareInv_spec {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0 ≤ shareInv g t ∧ shareInv g t ≤ discRadius g ^ 2 ∧
      sphereShare (discRadius g) (shareInv g t) = t := by
  obtain ⟨e, he0, he1, rfl⟩ := exists_sphereShare_eq (g := g) h0 h1
  rw [shareInv_sphereShare he1]
  exact ⟨he0, he1, rfl⟩

/-- The inverse of the share is smooth on `[0, 1]`. -/
theorem contDiffAt_shareInv {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ContDiffAt ℝ ∞ (shareInv g) t := by
  obtain ⟨hb, hm, hd⟩ := shareBound_spec g
  obtain ⟨-, he, heq⟩ := shareInv_spec (g := g) h0 h1
  have := contDiffAt_invFunOn isOpen_Iio
    (fun e _ => (contDiffAt_sphereShare (two_le_discRadius g) e).contDiffWithinAt)
    hm.injOn (mem_Iio.2 (he.trans_lt hb)) (hd _ (he.trans_lt hb))
  rwa [heq] at this

/-! ### The length of the fibre -/

/-- The factor of the fibre coordinate over a point of the plane. -/
def fibreFactor (g : ℕ) (z : ℂ) : ℝ :=
  if discRadius g ^ 2 - 1 / 4 < normSq z then
    1 / √(normSq z + edgeFun (discRadius g ^ 2 - normSq z))
  else √((1 - sphereShare (discRadius g) (normSq (squeezeHoles g z))) / planeProfile g z)

/-- Squeezing the holes fixes points near the outer circle. -/
theorem squeezeHoles_of_outer {z : ℂ} (h : discRadius g ^ 2 - 1 / 2 < normSq z) :
    squeezeHoles g z = z :=
  squeezeHoles_of_far fun i => by linarith [holeGap_half_le_of_outer h i]

/-- Squeezing keeps the inner disc, short of the outer band, in itself. -/
theorem normSq_squeezeHoles_le {z : ℂ} (hz : ∀ i, 0 < holeGap g i z)
    (h : normSq z ≤ discRadius g ^ 2 - 1 / 2) :
    normSq (squeezeHoles g z) ≤ discRadius g ^ 2 - 1 / 2 := by
  by_cases hj : ∃ j, holeGap g j z < 1 / 2
  · obtain ⟨j, hj⟩ := hj
    exact normSq_le_of_holeGap (holeGap_squeezeHoles_lt (hz j).le hj)
  · push Not at hj
    rwa [squeezeHoles_of_far fun j => by linarith [hj j]]

/-- Squeezing keeps the open disc in itself. -/
theorem normSq_squeezeHoles_lt {z : ℂ} (hz : ∀ i, 0 < holeGap g i z)
    (h : normSq z < discRadius g ^ 2) :
    normSq (squeezeHoles g z) < discRadius g ^ 2 := by
  rcases lt_or_ge (discRadius g ^ 2 - 1 / 2) (normSq z) with h' | h'
  · rwa [squeezeHoles_of_outer h']
  · linarith [normSq_squeezeHoles_le hz h']

/-- Squeezing keeps the closed disc in itself. -/
theorem normSq_squeezeHoles_le_sq {z : ℂ} (hz : ∀ i, 0 < holeGap g i z)
    (h : normSq z ≤ discRadius g ^ 2) :
    normSq (squeezeHoles g z) ≤ discRadius g ^ 2 := by
  rcases h.lt_or_eq with h' | h'
  · exact (normSq_squeezeHoles_lt hz h').le
  · rw [squeezeHoles_of_outer (by linarith), h']

/-- Points near the outer circle have squared length at least `1`. -/
theorem one_le_normSq_of_outer {z : ℂ} (h : discRadius g ^ 2 - 1 / 2 < normSq z) :
    1 ≤ normSq z := by
  nlinarith [two_le_discRadius g]

/-- Inside, the fibre factor is given by the second formula everywhere. -/
theorem fibreFactor_of_pos {z : ℂ} (hz : 0 < planeProfile g z) :
    fibreFactor g z =
      √((1 - sphereShare (discRadius g) (normSq (squeezeHoles g z))) / planeProfile g z) := by
  rw [fibreFactor]
  split_ifs with h
  · obtain ⟨hlt, -⟩ := planeProfile_pos_iff.1 hz
    have hp := planeProfile_of_outer (g := g) (z := z) (by linarith)
    have hs : 0 < normSq z + edgeFun (discRadius g ^ 2 - normSq z) :=
      add_edgeFun_pos (one_le_normSq_of_outer (g := g) (by linarith))
    rw [squeezeHoles_of_outer (by linarith), hp, sphereShare, shareRatio_of_ge h.le]
    have he : edgeFun (discRadius g ^ 2 - normSq z) ≠ 0 := (edgeFun_pos (by linarith)).ne'
    rw [show (1 - normSq z * (1 / (normSq z + edgeFun (discRadius g ^ 2 - normSq z)))) /
        edgeFun (discRadius g ^ 2 - normSq z) =
        (normSq z + edgeFun (discRadius g ^ 2 - normSq z))⁻¹ by field_simp; ring,
      Real.sqrt_inv, one_div]
  · rfl

/-- The fibre factor is positive outside the closed holes. -/
theorem fibreFactor_pos {z : ℂ} (hz : ∀ i, 0 < holeGap g i z) : 0 < fibreFactor g z := by
  rw [fibreFactor]
  split_ifs with h'
  · exact one_div_pos.2 (Real.sqrt_pos.2 (add_edgeFun_pos
      (one_le_normSq_of_outer (g := g) (by linarith))))
  · have hlt : normSq z < discRadius g ^ 2 := by linarith [not_lt.1 h']
    exact Real.sqrt_pos.2 (div_pos (sub_pos.2 (sphereShare_lt_one (normSq_squeezeHoles_lt hz hlt)))
      (planeProfile_pos_iff.2 ⟨hlt, hz⟩))

/-- The profile of the handlebody is smooth. -/
theorem contDiff_planeProfile (g : ℕ) : ContDiff ℝ ∞ (planeProfile g) := by
  refine (HandlebodyProfile.contDiff_profile g).comp (contDiff_euclidean.2 fun i => ?_)
  fin_cases i
  · exact reCLM.contDiff
  · exact imCLM.contDiff
  · exact contDiff_const

/-- The squared length of a complex number is smooth. -/
theorem contDiff_normSq : ContDiff ℝ ∞ (normSq : ℂ → ℝ) := by
  have e : (normSq : ℂ → ℝ) = fun z : ℂ => ‖z‖ ^ 2 := funext fun z => normSq_eq_norm_sq z
  rw [e]
  exact contDiff_norm_sq ℝ

/-- The fibre factor is smooth outside the closed holes. -/
theorem contDiffAt_fibreFactor {z : ℂ} (hz : ∀ i, 0 < holeGap g i z) :
    ContDiffAt ℝ ∞ (fibreFactor g) z := by
  rcases lt_or_ge (discRadius g ^ 2 - 1 / 4) (normSq z) with h' | h'
  · have hs : 0 < normSq z + edgeFun (discRadius g ^ 2 - normSq z) :=
      add_edgeFun_pos (one_le_normSq_of_outer (g := g) (by linarith))
    have hd : ContDiffAt ℝ ∞
        (fun z : ℂ => 1 / √(normSq z + edgeFun (discRadius g ^ 2 - normSq z))) z :=
      contDiffAt_const.div ((contDiff_normSq.contDiffAt.add (contDiff_edgeFun.contDiffAt.comp z
        (contDiffAt_const.sub contDiff_normSq.contDiffAt))).sqrt hs.ne') (Real.sqrt_pos.2 hs).ne'
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_normSq).mem_nhds h'] with y hy
    exact if_pos hy
  · have hlt : normSq z < discRadius g ^ 2 := by linarith
    have hpos := planeProfile_pos_iff.2 ⟨hlt, hz⟩
    have h1 : 0 < 1 - sphereShare (discRadius g) (normSq (squeezeHoles g z)) :=
      sub_pos.2 (sphereShare_lt_one (normSq_squeezeHoles_lt hz hlt))
    have hd : ContDiffAt ℝ ∞ (fun z : ℂ =>
        √((1 - sphereShare (discRadius g) (normSq (squeezeHoles g z))) / planeProfile g z)) z :=
      ((contDiffAt_const.sub ((contDiffAt_sphereShare (two_le_discRadius g) _).comp z
        (contDiff_normSq.contDiffAt.comp z (contDiffAt_squeezeHoles hz)))).div
          (contDiff_planeProfile g).contDiffAt hpos.ne').sqrt (div_pos h1 hpos).ne'
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const (contDiff_planeProfile g).continuous).mem_nhds hpos]
      with y hy
    exact fibreFactor_of_pos hy

/-- The fibre factor carries the profile onto the rest of the unit. -/
theorem fibreFactor_sq_mul {z : ℂ} (hz : ∀ i, 0 < holeGap g i z)
    (h : normSq z ≤ discRadius g ^ 2) :
    fibreFactor g z ^ 2 * planeProfile g z =
      1 - sphereShare (discRadius g) (normSq (squeezeHoles g z)) := by
  rcases h.lt_or_eq with h' | h'
  · have hp := planeProfile_pos_iff.2 ⟨h', hz⟩
    rw [fibreFactor_of_pos hp, Real.sq_sqrt, div_mul_cancel₀ _ hp.ne']
    exact div_nonneg (sub_nonneg.2 (sphereShare_le_one (normSq_squeezeHoles_le_sq hz h))) hp.le
  · rw [planeProfile_of_outer (by linarith), squeezeHoles_of_outer (by linarith), h', sub_self,
      edgeFun_zero, mul_zero, sphereShare_outer (two_le_discRadius g), sub_self]

/-! ### The two maps -/

/-- The pair of coordinates of the image in the sphere of a point of the double. -/
def spherePair (g : ℕ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (√(shareRatio (discRadius g) (normSq (squeezeHoles g p.1))) • squeezeHoles g p.1,
    fibreFactor g p.1 • p.2)

/-- From the double to the sphere. -/
def toSphere (g : ℕ) (p : ℂ × ℂ) : SphereThree := ofModel (spherePair g p)

/-- The squeezed point of the plane over a point of the sphere. -/
def planePoint (g : ℕ) (u : ℂ) : ℂ :=
  (√(shareRatio (discRadius g) (shareInv g (normSq u))))⁻¹ • u

/-- From the sphere to the double. -/
def ofSphere (g : ℕ) (q : SphereThree) : ℂ × ℂ :=
  (unsqueezeHoles g (planePoint g (uCoord q)),
    (fibreFactor g (unsqueezeHoles g (planePoint g (uCoord q))))⁻¹ • fibreCoord q)

/-- Scaling by a real `a` scales the squared length by `a ^ 2`. -/
theorem normSq_smul (a : ℝ) (z : ℂ) : normSq (a • z) = a ^ 2 * normSq z := by
  rw [real_smul, normSq_mul, normSq_ofReal, sq]

/-- The squared length of the plane coordinate of the image is the share. -/
theorem normSq_spherePair_fst (z w : ℂ) :
    normSq (spherePair g (z, w)).1 =
      sphereShare (discRadius g) (normSq (squeezeHoles g z)) := by
  rw [spherePair, normSq_smul, Real.sq_sqrt (shareRatio_pos (two_le_discRadius g) _).le,
    sphereShare, mul_comm]

/-- The image of a point off the belts has total squared length `1`. -/
theorem normSq_spherePair {p : ℂ × ℂ} (hp : p ∈ offBelts g) :
    normSq (spherePair g p).1 + normSq (spherePair g p).2 = 1 := by
  obtain ⟨hm, hz⟩ := hp
  rw [show p = (p.1, p.2) from rfl, normSq_spherePair_fst, spherePair, normSq_smul,
    ← show planeProfile g p.1 = normSq p.2 from hm,
    fibreFactor_sq_mul hz (normSq_le_of_mem hm)]
  ring

/-- Away from the centre of a circle the squeezed point misses the centre of its hole. -/
theorem planePoint_ne_centre {u : ℂ} (h1 : normSq u ≤ 1) {i : Fin g}
    (hu : u ≠ sphereCentre g i) : planePoint g u ≠ holeCentre g i := by
  intro e
  obtain ⟨h0, hle, heq⟩ := shareInv_spec (g := g) (normSq_nonneg u) h1
  set s := shareInv g (normSq u)
  have hA := shareRatio_pos (two_le_discRadius g) s
  have hs : normSq (planePoint g u) = s := by
    rw [planePoint, normSq_smul, inv_pow, Real.sq_sqrt hA.le]
    conv_lhs => rw [← heq]
    rw [sphereShare]
    field_simp
  have hlo : s ≤ discRadius g ^ 2 - 1 / 2 := by
    rw [← hs, e, normSq_ofReal]
    nlinarith [holeCentre_add_one_le i, holeCentre_pos i]
  refine hu ?_
  rw [planePoint] at e
  have hu' : u = √(shareRatio (discRadius g) s) • (holeCentre g i : ℂ) := by
    rw [← e, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 hA).ne', one_smul]
  rw [hu', shareRatio_of_le hlo, one_div, Real.sqrt_inv, sphereCentre, real_smul, ← ofReal_mul,
    inv_mul_eq_div]

/-- The squeezed point has squared radius the inverse share. -/
theorem normSq_planePoint {u : ℂ} (h1 : normSq u ≤ 1) :
    normSq (planePoint g u) = shareInv g (normSq u) := by
  obtain ⟨-, -, heq⟩ := shareInv_spec (g := g) (normSq_nonneg u) h1
  have hA := shareRatio_pos (two_le_discRadius g) (shareInv g (normSq u))
  rw [planePoint, normSq_smul, inv_pow, Real.sq_sqrt hA.le]
  conv_lhs => arg 2; rw [← heq]
  rw [sphereShare]
  field_simp

/-- The points of the sphere off the `g` circles. -/
def offCircles (g : ℕ) : Set SphereThree := {q | ∀ i, uCoord q ≠ sphereCentre g i}

/-- The plane coordinate of a point of the sphere has length at most `1`. -/
theorem normSq_uCoord_le (q : SphereThree) : normSq (uCoord q) ≤ 1 := by
  linarith [normSq_coords q, normSq_nonneg (fibreCoord q)]

/-- The plane coordinate over a point off the circles lies in the disc outside the closed holes and
squeezes to its plane point. -/
theorem ofSphere_fst_spec {q : SphereThree} (hq : q ∈ offCircles g) :
    (∀ i, 0 < holeGap g i (ofSphere g q).1) ∧
      squeezeHoles g (ofSphere g q).1 = planePoint g (uCoord q) ∧
      normSq (ofSphere g q).1 ≤ discRadius g ^ 2 := by
  have hne : ∀ i, planePoint g (uCoord q) ≠ holeCentre g i := fun i =>
    planePoint_ne_centre (normSq_uCoord_le q) (hq i)
  refine ⟨holeGap_unsqueezeHoles_pos hne, squeezeHoles_unsqueezeHoles hne, ?_⟩
  show normSq (unsqueezeHoles g _) ≤ _
  by_cases hj : ∃ j, holeGap g j (planePoint g (uCoord q)) < 1 / 2
  · obtain ⟨j, hj⟩ := hj
    obtain ⟨e, hlt⟩ := holeGap_unsqueezeHoles hj (hne j)
    linarith [normSq_le_of_holeGap (e.trans_lt hlt)]
  · push Not at hj
    rw [unsqueezeHoles_of_far fun j => by linarith [hj j],
      normSq_planePoint (normSq_uCoord_le q)]
    exact (shareInv_spec (normSq_nonneg _) (normSq_uCoord_le q)).2.1

/-- The map from the sphere sends points off the circles to points off the belts. -/
theorem ofSphere_mem {q : SphereThree} (hq : q ∈ offCircles g) : ofSphere g q ∈ offBelts g := by
  obtain ⟨hz, hs, hle⟩ := ofSphere_fst_spec hq
  refine ⟨?_, hz⟩
  show planeProfile g (ofSphere g q).1 = normSq ((fibreFactor g (ofSphere g q).1)⁻¹ • fibreCoord q)
  have hΓ := fibreFactor_pos hz
  have key := fibreFactor_sq_mul hz hle
  rw [hs, normSq_planePoint (normSq_uCoord_le q),
    (shareInv_spec (normSq_nonneg _) (normSq_uCoord_le q)).2.2] at key
  rw [normSq_smul, show normSq (fibreCoord q) = 1 - normSq (uCoord q) by
    linarith [normSq_coords q], ← key]
  field_simp

/-- The map to the sphere sends points off the belts to points off the circles. -/
theorem toSphere_mem {p : ℂ × ℂ} (hp : p ∈ offBelts g) : toSphere g p ∈ offCircles g := by
  intro i e
  rw [toSphere, uCoord_ofModel (normSq_spherePair hp)] at e
  obtain ⟨hm, hz⟩ := hp
  have hle := normSq_squeezeHoles_le_sq hz (normSq_le_of_mem hm)
  have hc : normSq (holeCentre g i : ℂ) ≤ discRadius g ^ 2 - 1 / 2 := by
    rw [normSq_ofReal]
    nlinarith [holeCentre_add_one_le i, holeCentre_pos i]
  have hA := shareRatio_pos (two_le_discRadius g) (normSq (squeezeHoles g p.1))
  have h1 : sphereShare (discRadius g) (normSq (squeezeHoles g p.1)) =
      sphereShare (discRadius g) (normSq (holeCentre g i : ℂ)) := by
    rw [← normSq_spherePair_fst p.1 p.2, e, sphereShare, shareRatio_of_le hc, sphereCentre,
      normSq_ofReal, normSq_ofReal, div_mul_div_comm, Real.mul_self_sqrt (by positivity)]
    ring
  obtain ⟨hb, hm', -⟩ := shareBound_spec g
  have h2 := hm'.injOn (mem_Iio.2 (hle.trans_lt hb)) (mem_Iio.2 (by linarith)) h1
  refine squeezeHoles_ne_centre hz i ?_
  simp only [spherePair] at e
  rw [h2, shareRatio_of_le hc, one_div, Real.sqrt_inv] at e
  calc squeezeHoles g p.1
      = √(discRadius g ^ 2 + 1) • ((√(discRadius g ^ 2 + 1))⁻¹ • squeezeHoles g p.1) := by
        rw [smul_smul, mul_inv_cancel₀ (sqrt_scale_pos g).ne', one_smul]
    _ = holeCentre g i := by
        rw [e, sphereCentre, real_smul, ← ofReal_mul, mul_div_cancel₀ _ (sqrt_scale_pos g).ne']

/-- Off the belts `ofSphere` is left inverse to `toSphere`. -/
theorem ofSphere_toSphere {p : ℂ × ℂ} (hp : p ∈ offBelts g) :
    ofSphere g (toSphere g p) = p := by
  have hu := normSq_spherePair hp
  obtain ⟨hm, hz⟩ := hp
  have hle := normSq_le_of_mem hm
  have hw : planePoint g (spherePair g p).1 = squeezeHoles g p.1 := by
    have hA := shareRatio_pos (two_le_discRadius g) (normSq (squeezeHoles g p.1))
    rw [planePoint, normSq_spherePair_fst p.1 p.2,
      shareInv_sphereShare (normSq_squeezeHoles_le_sq hz hle), spherePair, smul_smul,
      inv_mul_cancel₀ (Real.sqrt_pos.2 hA).ne', one_smul]
  rw [ofSphere, toSphere, uCoord_ofModel hu, fibreCoord_ofModel hu, hw,
    unsqueezeHoles_squeezeHoles hz, spherePair, smul_smul,
    inv_mul_cancel₀ (fibreFactor_pos hz).ne', one_smul]

/-- Off the circles `toSphere` is left inverse to `ofSphere`. -/
theorem toSphere_ofSphere {q : SphereThree} (hq : q ∈ offCircles g) :
    toSphere g (ofSphere g q) = q := by
  obtain ⟨hz, hs, hle⟩ := ofSphere_fst_spec hq
  have e : spherePair g (ofSphere g q) = (uCoord q, fibreCoord q) := by
    refine Prod.ext ?_ ?_
    · show √(shareRatio _ (normSq (squeezeHoles g (ofSphere g q).1))) •
        squeezeHoles g (ofSphere g q).1 = uCoord q
      rw [hs, normSq_planePoint (normSq_uCoord_le q), planePoint, smul_smul,
        mul_inv_cancel₀ (Real.sqrt_pos.2 (shareRatio_pos (two_le_discRadius g) _)).ne', one_smul]
    · show fibreFactor g (ofSphere g q).1 •
        ((fibreFactor g (ofSphere g q).1)⁻¹ • fibreCoord q) = fibreCoord q
      rw [smul_smul, mul_inv_cancel₀ (fibreFactor_pos hz).ne', one_smul]
  rw [toSphere, e, ofModel_coords]

/-- The complement of the circles is open. -/
theorem isOpen_offCircles (g : ℕ) : IsOpen (offCircles g) := by
  rw [offCircles, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_ne_fun continuous_uCoord continuous_const

/-- The map from the sphere is smooth off the circles. -/
theorem contMDiffAt_ofSphere {q : SphereThree} (hq : q ∈ offCircles g) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ∞ (ofSphere g) q := by
  obtain ⟨hz, -, hle⟩ := ofSphere_fst_spec hq
  have hR := two_le_discRadius g
  have hu1 := normSq_uCoord_le q
  have hplane : ContDiffAt ℝ ∞ (planePoint g) (uCoord q) :=
    ((((contDiffAt_shareRatio hR _).comp _ ((contDiffAt_shareInv (normSq_nonneg _) hu1).comp _
      contDiff_normSq.contDiffAt)).sqrt (shareRatio_pos hR _).ne').inv
        (Real.sqrt_pos.2 (shareRatio_pos hR _)).ne').smul contDiffAt_id
  have hfst : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => unsqueezeHoles g (planePoint g p.1))
      (uCoord q, fibreCoord q) :=
    ((contDiffAt_unsqueezeHoles fun i => planePoint_ne_centre hu1 (hq i)).comp _ hplane).comp
      (uCoord q, fibreCoord q) contDiffAt_fst
  have hΓ : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ =>
      (fibreFactor g (unsqueezeHoles g (planePoint g p.1)))⁻¹) (uCoord q, fibreCoord q) :=
    ((ContDiffAt.comp (g := fibreFactor g)
      (f := fun p : ℂ × ℂ => unsqueezeHoles g (planePoint g p.1))
      (uCoord q, fibreCoord q) (contDiffAt_fibreFactor hz) hfst :
      ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => fibreFactor g (unsqueezeHoles g (planePoint g p.1))) _)).inv
      (fibreFactor_pos hz).ne'
  exact (hfst.prodMk (hΓ.smul contDiffAt_snd)).contMDiffAt.comp q
    ((contMDiff_uCoord q).prodMk_space (contMDiff_fibreCoord q))

/-! ### The two sides -/

/-- The map from the sphere sends exactly the upper half to positive imaginary fibre coordinates. -/
theorem ofSphere_snd_im_pos_iff {q : SphereThree} (hq : q ∈ offCircles g) :
    0 < (ofSphere g q).2.im ↔ q ∈ upperHalf := by
  obtain ⟨hz, -, hle⟩ := ofSphere_fst_spec hq
  have h : 0 < (fibreFactor g (unsqueezeHoles g (planePoint g (uCoord q))))⁻¹ :=
    inv_pos.2 (fibreFactor_pos hz)
  rw [mem_upperHalf, ofSphere, smul_im, smul_eq_mul, mul_pos_iff_of_pos_left h]

/-- Mirroring the sphere conjugates the fibre coordinate. -/
theorem ofSphere_mirror (q : SphereThree) :
    ofSphere g (mirror q) = ((ofSphere g q).1, (starRingEnd ℂ) (ofSphere g q).2) := by
  simp only [ofSphere, uCoord_mirror, fibreCoord_mirror, real_smul, map_mul, conj_ofReal]

end Canon.DoubleModel

end
