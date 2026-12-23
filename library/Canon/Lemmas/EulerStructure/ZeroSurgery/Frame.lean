/-
The two halves of the meridian sphere in a surgery along the great circle framed by zero.
-/
import Canon.Lemmas.EulerStructure.ChargeDetermined
import Canon.Lemmas.EulerStructure.TubeTransport
import Canon.Lemmas.EulerStructure.ZeroSurgeryCharge

/-!
# Reading fields on the meridian sphere of the surgery framed by zero

In the surgery along the great circle framed by `0` a meridian disc of the new solid torus and
the disc that spans the old circle make up a sphere.  On the second disc a field is read in the
quaternion frame of the 3-sphere, on the first in the coordinates of the tube turned by a family
of isomorphisms `P` which is the change of frames from the circle `|w| = 1` on.

## Main results

* `Manifold3.ZeroSurgery.range_eq_complement`: the image of the exterior.
* `Manifold3.ZeroSurgery.frameChange`: the isomorphisms `P`.
* `Manifold3.ZeroSurgery.outerReading_rim`: the two readings agree on the common circle.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter PoleDegree ComplexConjugate

noncomputable section

namespace Manifold3.ZeroSurgery

open Knot.SphereTube ChargeDetermined UnknotCharge

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {K : Knot.Link (𝓡 3) M 1} {T' : Knot.Tube K}

/-- The tube `T'` is the new solid torus: its core runs as the meridian of the great circle and
its parallel along the old circle. -/
def IsNewTube (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (T' : Knot.Tube K) : Prop :=
  ∀ t a θ : ℝ, T' 0 (t, Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I)) =
    φ (tube 0 0 (-θ, Complex.exp ((a : ℂ) + (t : ℂ) * Complex.I)))

variable (hφ : IsSurgeryMap (Manifold.sphereOrientation 3) (tube 0) 0 1 o φ)

include hφ in
/-- The map of the surgery is smooth off the great circle. -/
theorem contMDiffAt {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : y ∈ greatCircle.complement) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ y := by
  obtain ⟨-, -, h, r, s, -, hes, -⟩ := hφ
  exact Manifold.contMDiffAt_of_eq_on_opens hes (fun _ => rfl) ⟨y, hy⟩

include hφ in
/-- Its differentials are bijective off the great circle. -/
theorem bijective_mfderiv {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : y ∈ greatCircle.complement) : Function.Bijective (mfderiv (𝓡 3) (𝓡 3) φ y) := by
  obtain ⟨-, -, h, r, s, -, -, ⟨oU, -, heo⟩, -⟩ := id hφ
  have h1 := SurgeryData.bijective_mfderiv_of_preservesAt (heo ⟨y, hy⟩)
  have hc := mfderiv_comp (⟨y, hy⟩ : greatCircle.complement)
    ((contMDiffAt hφ hy).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero :
      MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : greatCircle.complement → _) ⟨y, hy⟩)
  rw [Manifold.mfderiv_opens_subtype_val] at hc
  rw [show (fun z : greatCircle.complement => φ z) = φ ∘ Subtype.val from rfl, hc] at h1
  exact h1

include hφ in
/-- The complement of the great circle is mapped openly onto the complement of the new core. -/
theorem range_eq_complement [T2Space M] (hT' : IsNewTube φ T') :
    range (fun y : greatCircle.complement => φ y) = (K.complement : Set M) := by
  obtain ⟨K', T, hT, hr⟩ := exists_directedTube_zero hφ
  have heq : ∀ p : ℝ × ℂ, p.2 ≠ 0 → T' 0 p = T 0 p := fun p hp => by
    obtain ⟨a, θ, h⟩ := SurgeryData.exists_exp_eq hp
    rw [show p = (p.1, Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I)) from Prod.ext rfl h.symm,
      hT', hT]
  have hcore : ∀ t, K 0 t = K' 0 t := fun t => by
    have hc : ∀ {L : Knot.Link (𝓡 3) M 1} (U : Knot.Tube L),
        Continuous fun r : ℝ => U 0 (t, (r : ℂ)) := fun U =>
      (U.continuous 0).comp (continuous_const.prodMk Complex.continuous_ofReal)
    have h : EqOn (fun r : ℝ => T' 0 (t, (r : ℂ))) (fun r : ℝ => T 0 (t, (r : ℂ))) {0}ᶜ :=
      fun r hr => heq _ (Complex.ofReal_ne_zero.2 hr)
    have h0 := congrFun ((hc T').ext_on (dense_compl_singleton 0) (hc T) h) 0
    simpa [T.core, T'.core] using h0
  rw [hr]
  ext x
  simp only [SetLike.mem_coe, Knot.Link.mem_complement]
  constructor <;> intro h i t <;> obtain rfl := Subsingleton.elim i 0
  · rw [hcore]
    exact h 0 t
  · rw [← hcore]
    exact h 0 t

/-- A field carried back to the 3-sphere by the differential of the map of the surgery. -/
def pullBack (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
    (G : ∀ x : M, TangentSpace (𝓡 3) x) (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    TangentSpace (𝓡 3) y :=
  (mfderiv (𝓡 3) (𝓡 3) φ y).inverse (G (φ y))

/-- The differential at a point off the great circle as a linear equivalence. -/
def diffEquiv {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : Function.Bijective (mfderiv (𝓡 3) (𝓡 3) φ y)) :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) φ y
  (LinearEquiv.ofBijective D.toLinearMap h).toContinuousLinearEquiv

variable {G : ∀ x : M, TangentSpace (𝓡 3) x} {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The pull back through the equivalence. -/
theorem pullBack_eq (h : Function.Bijective (mfderiv (𝓡 3) (𝓡 3) φ y)) :
    (pullBack φ G y : EuclideanSpace ℝ (Fin 3)) = (diffEquiv h).symm (G (φ y)) := by
  show ((diffEquiv h : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))).inverse _ = _
  rw [ContinuousLinearMap.inverse_equiv]
  rfl

omit [IsManifold (𝓡 3) ∞ M] in
/-- The pull back is the only vector with the given image. -/
theorem pullBack_of_eq (h : Function.Bijective (mfderiv (𝓡 3) (𝓡 3) φ y))
    {u : TangentSpace (𝓡 3) y} (hu : G (φ y) = mfderiv (𝓡 3) (𝓡 3) φ y u) :
    pullBack φ G y = u :=
  (pullBack_eq h).trans (by rw [hu]; exact (diffEquiv h).symm_apply_apply u)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The pull back vanishes exactly where the field does. -/
theorem pullBack_eq_zero_iff (h : Function.Bijective (mfderiv (𝓡 3) (𝓡 3) φ y)) :
    pullBack φ G y = 0 ↔ G (φ y) = 0 := by
  constructor <;> intro h0
  · exact (diffEquiv h).symm.map_eq_zero_iff.1 ((pullBack_eq h).symm.trans h0)
  · exact (pullBack_eq h).trans ((diffEquiv h).symm.map_eq_zero_iff.2 h0)

include hφ in
/-- The pull back of a continuous family along a map into the complement is continuous. -/
theorem continuousOn_fieldCoord_pullBack {X : Type*} [TopologicalSpace X] {S : Set X}
    {γ : X → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {F : X → ∀ x : M, TangentSpace (𝓡 3) x}
    (hγ : ContinuousOn γ S) (hγm : MapsTo γ S (greatCircle.complement : Set _))
    (hF : ContinuousOn (fun a => (⟨φ (γ a), F a (φ (γ a))⟩ : TangentBundle (𝓡 3) M)) S) :
    ContinuousOn (fun a => fieldCoord (γ a) (pullBack φ (F a) (γ a))) S := by
  refine continuousOn_fieldCoord_comp (F := fun a => pullBack φ (F a)) hγ ?_
  exact Manifold.continuousOn_inverse_mfderiv (I := 𝓡 3) (I' := 𝓡 3) (f := φ) (γ := γ)
    (σ := fun a => F a (φ (γ a))) (fun a ha => (contMDiffAt hφ (hγm ha)).of_le (by simp))
    (fun a ha => Manifold.isInvertible_mfderiv_of_bijective (bijective_mfderiv hφ (hγm ha))) hγ hF

/-! ### The change of frames -/

/-- The map `P w` of `ℝ × ℂ`: the identity at the centre and, for `|w| ≥ 1`, `1 + |w|²` times the
change from the coordinates of the new solid torus to the quaternion frame. -/
def frameChange (w : ℂ) (v : ℝ × ℂ) : ℝ × ℂ :=
  ((1 - min ‖w‖ 1 ^ 2 - ‖w‖ ^ 2) * v.1 - min ‖w‖ 1 / max 1 ‖w‖ ^ 2 * (conj w * v.2).im,
    v.2 + Complex.I * w *
      ((min ‖w‖ 1 * v.1 - 2 / max 1 ‖w‖ ^ 2 * (conj w * v.2).im : ℝ) : ℂ))

/-- The change of frames is continuous in both variables. -/
theorem continuous_frameChange : Continuous fun p : ℂ × ℝ × ℂ => frameChange p.1 p.2 := by
  have hm : ∀ p : ℂ × ℝ × ℂ, max 1 ‖p.1‖ ^ 2 ≠ 0 := fun p =>
    (pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) 2).ne'
  unfold frameChange
  have hi : Continuous fun p : ℂ × ℝ × ℂ => (conj p.1 * p.2.2).im :=
    Complex.continuous_im.comp
      ((Complex.continuous_conj.comp continuous_fst).mul (continuous_snd.comp continuous_snd))
  refine Continuous.prodMk ?_ ?_
  · exact ((by fun_prop : Continuous fun p : ℂ × ℝ × ℂ =>
      (1 - min ‖p.1‖ 1 ^ 2 - ‖p.1‖ ^ 2) * p.2.1)).sub
      (((by fun_prop : Continuous fun p : ℂ × ℝ × ℂ => min ‖p.1‖ 1).div (by fun_prop) hm).mul hi)
  · exact (continuous_snd.comp continuous_snd).add
      ((continuous_const.mul continuous_fst).mul (Complex.continuous_ofReal.comp
        (((by fun_prop : Continuous fun p : ℂ × ℝ × ℂ => min ‖p.1‖ 1 * p.2.1)).sub
          ((continuous_const.div (by fun_prop) hm).mul hi))))

/-- At the centre it is the identity. -/
theorem frameChange_zero (v : ℝ × ℂ) : frameChange 0 v = v := by simp [frameChange]

/-- It is odd. -/
theorem frameChange_neg (w : ℂ) (v : ℝ × ℂ) : frameChange w (-v) = -frameChange w v := by
  refine Prod.ext ?_ ?_ <;> simp [frameChange] <;> ring

/-- It has no kernel. -/
theorem frameChange_ne_zero {w : ℂ} {v : ℝ × ℂ} (hv : v ≠ 0) : frameChange w v ≠ 0 := by
  intro h
  obtain ⟨α, β⟩ := v
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [frameChange, Prod.fst_zero, Prod.snd_zero] at h1 h2
  set r := ‖w‖ with hr
  set b := (conj w * β).im with hb
  set e := min r 1 * α - 2 / max 1 r ^ 2 * b with he
  have hβ : β = -(Complex.I * w * (e : ℂ)) := by linear_combination h2
  have hb' : b = -(r ^ 2 * e) := by
    rw [hb, hβ, hr, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
    ring
  have hαe : α = 0 ∧ e = 0 := by
    rcases le_total r 1 with hle | hge
    · rw [min_eq_left hle, max_eq_left hle] at h1
      rw [min_eq_left hle, max_eq_left hle] at he
      rw [hb'] at h1 he
      have hA : e * (1 - 2 * r ^ 2) = r * α := by linear_combination he
      have hB : (1 - 2 * r ^ 2) * α = -(r ^ 3 * e) := by linear_combination h1
      have hdet : 0 < (1 - 2 * r ^ 2) ^ 2 + r ^ 4 := by
        rcases eq_or_ne r 0 with h0 | h0
        · rw [h0]; norm_num
        · positivity
      refine ⟨?_, ?_⟩
      · refine (mul_eq_zero.1 (?_ : α * ((1 - 2 * r ^ 2) ^ 2 + r ^ 4) = 0)).resolve_right hdet.ne'
        linear_combination (1 - 2 * r ^ 2) * hB - r ^ 3 * hA
      · refine (mul_eq_zero.1 (?_ : e * ((1 - 2 * r ^ 2) ^ 2 + r ^ 4) = 0)).resolve_right hdet.ne'
        linear_combination (1 - 2 * r ^ 2) * hA + r * hB
    · have hr0 : r ≠ 0 := by linarith
      rw [min_eq_right hge, max_eq_right hge] at h1 he
      rw [hb'] at h1 he
      field_simp at h1 he
      have he' : e = -α := by nlinarith [he]
      rw [he'] at h1 ⊢
      have hα : α = 0 := by
        refine (mul_eq_zero.1 (?_ : α * (1 + r ^ 2) = 0)).resolve_right (by positivity)
        nlinarith [h1]
      exact ⟨hα, by rw [hα, neg_zero]⟩
  exact hv (Prod.ext hαe.1 (by rw [hβ, hαe.2]; simp))

/-- The change of frames fixes the vectors along a radius. -/
theorem frameChange_radial (μ c : ℝ) (w : ℂ) :
    frameChange ((μ : ℂ) * w) (0, (c : ℂ) * w) = (0, (c : ℂ) * w) := by
  have h : (conj ((μ : ℂ) * w) * ((c : ℂ) * w)).im = 0 := by
    simp
    ring
  simp only [frameChange, h]
  simp

/-! ### The readings -/

/-- The radius in the exterior disc of the circle of radius `ρ` of the meridian disc. -/
def outerScale (ρ : ℝ) : ℝ := Real.sqrt (2 / (1 + ρ ^ 2))

/-- The field on the disc of radius `ρ` of the new solid torus. -/
def innerReading (T' : Knot.Tube K) (G : ∀ x : M, TangentSpace (𝓡 3) x) (ρ : ℝ) (ζ : ℂ) : ℝ × ℂ :=
  frameChange ((ρ : ℂ) * ζ) (T'.coords 0 G (0, (ρ : ℂ) * ζ))

/-- The field on the rest of the sphere, in the quaternion frame. -/
def outerReading (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
    (G : ∀ x : M, TangentSpace (𝓡 3) x) (ρ : ℝ) (ζ : ℂ) : ℝ × ℂ :=
  (1 + ρ ^ 2) • exteriorDisc (pullBack φ G) ((outerScale ρ : ℂ) * conj ζ)

/-- The radius of a circle beyond the unit one. -/
theorem outerScale_mem {ρ : ℝ} (h : 1 ≤ ρ) : outerScale ρ ∈ Icc (0 : ℝ) 1 := by
  refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.2 ?_⟩
  rw [div_le_one (by positivity)]
  nlinarith

/-- The point of the exterior disc at the angle `θ` and the radius of `ρ`. -/
theorem exteriorPoint_outerScale {ρ : ℝ} (h : 1 ≤ ρ) (θ : ℝ) :
    exteriorPoint (1, (outerScale ρ : ℂ) * conj (rim θ)) = tube 0 0 (-θ, (ρ : ℂ)) := by
  have hc : collarRadius (2 * ρ - 2) = outerScale ρ := by
    rw [collarRadius, outerScale, show 1 + (2 * ρ - 2) / 2 = ρ by ring]
  have hr : conj (rim θ) = rim (-θ) := by
    rw [rim, rim, ← Complex.exp_conj]
    simp
  rw [hr, ← hc, ← Circle.exp_zero, ← collar_eq_exteriorPoint _ _ (by linarith : 0 ≤ 2 * ρ - 2)]
  simp [IsChargeStructure.collar, show 1 + (2 * ρ - 2) / 2 = ρ by ring]

include hφ in
/-- The field carried back to the tube of the great circle, in the coordinates `c` which the field
has in the new solid torus. -/
theorem pullBack_tube (hT' : IsNewTube φ T') {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) {c : ℝ × ℂ} {a τ : ℝ}
    (hc : c = T'.coords 0 G (0, (ρ : ℂ) * rim θ))
    (hc2 : c.2 = (ρ : ℂ) * rim θ * ((a : ℂ) + (τ : ℂ) * Complex.I)) :
    pullBack φ G (tube 0 0 (-θ, (ρ : ℂ))) =
      torusField (fun _ => -τ) (fun _ => a) (fun _ => c.1) (tube 0 0 (-θ, (ρ : ℂ))) := by
  set E : ℂ := (ρ : ℂ) * rim θ with hE
  have hαβ := T'.mfderiv_coords 0 (u := G) ((0 : ℝ), E)
  rw [← hc] at hαβ
  have hy : tube 0 0 (-θ, (ρ : ℂ)) ∈ greatCircle.complement :=
    (tube 0).mem_complement 0 _ (Complex.ofReal_ne_zero.2 hρ.ne')
  have hexp : ∀ x b : ℝ, Complex.exp (((Real.log ρ + x : ℝ) : ℂ) + (b : ℂ) * Complex.I) =
      (ρ : ℂ) * Complex.exp ((x : ℂ) + (b : ℂ) * Complex.I) := fun x b => by
    rw [Complex.ofReal_add, add_assoc, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ]
  set γ : ℝ → ℝ × ℂ := fun s =>
    (s * c.1, E * Complex.exp ((s : ℂ) * ((a : ℂ) + (τ : ℂ) * Complex.I)))
  set γ' : ℝ → ℝ × ℂ := fun s =>
    (-θ - s * τ, (ρ : ℂ) * Complex.exp ((s : ℂ) * ((a : ℂ) + (c.1 : ℂ) * Complex.I)))
  have hid : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have hγ : HasDerivAt γ (c.1, c.2) 0 := by
    refine HasDerivAt.prodMk (by simpa using (hasDerivAt_id (0 : ℝ)).mul_const c.1) ?_
    rw [hc2]
    simpa using ((hid.mul_const ((a : ℂ) + (τ : ℂ) * Complex.I)).cexp).const_mul E
  have hγ' : HasDerivAt γ' (-τ, (ρ : ℂ) * ((a : ℂ) + (c.1 : ℂ) * Complex.I)) 0 := by
    refine HasDerivAt.prodMk (by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const τ).const_sub (-θ)) ?_
    simpa using ((hid.mul_const ((a : ℂ) + (c.1 : ℂ) * Complex.I)).cexp).const_mul (ρ : ℂ)
  have hcurve : T' 0 ∘ γ = (φ ∘ tube 0 0) ∘ γ' := by
    funext s
    have h1 := hT' (s * c.1) (Real.log ρ + s * a) (θ + s * τ)
    rw [hexp, hexp] at h1
    simp only [Function.comp_apply, γ, γ']
    refine Eq.trans ?_ (h1.trans ?_)
    · congr 2
      rw [hE, rim, mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · congr 2
      refine Prod.ext (by dsimp only; ring) ?_
      dsimp only
      congr 2
      push_cast
      ring
  have hd := (contMDiffAt hφ hy).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hTd := ((tube 0).contMDiff_self 0).mdifferentiableAt
    (x := ((-θ, (ρ : ℂ)) : ℝ × ℂ)) (by simp)
  have h0 : γ 0 = ((0 : ℝ), E) := by simp [γ]
  have h0' : γ' 0 = (-θ, (ρ : ℂ)) := by simp [γ']
  have k1 : ∀ p : ℝ × ℂ, γ 0 = p → @Eq (EuclideanSpace ℝ (Fin 3))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (T' 0 ∘ γ) 0 1) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T' 0) p c) := by
    rintro _ rfl
    exact mfderiv_comp_curve ((T'.contMDiff_self 0).mdifferentiableAt (by simp)) hγ
  have k2 : ∀ p : ℝ × ℂ, γ' 0 = p → MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (φ ∘ tube 0 0) p →
      @Eq (EuclideanSpace ℝ (Fin 3)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ((φ ∘ tube 0 0) ∘ γ') 0 1)
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (φ ∘ tube 0 0) p
          (-τ, (ρ : ℂ) * ((a : ℂ) + (c.1 : ℂ) * Complex.I))) := by
    rintro _ rfl hp
    exact mfderiv_comp_curve hp hγ'
  have k3 := ((k1 _ h0).symm.trans (by rw [hcurve])).trans (k2 _ h0' (hd.comp _ hTd))
  rw [mfderiv_comp (I := 𝓘(ℝ, ℝ × ℂ)) _ hd hTd] at k3
  refine pullBack_of_eq (bijective_mfderiv hφ hy) ?_
  have hpt : φ (tube 0 0 (-θ, (ρ : ℂ))) = T' 0 (0, E) := by
    have h1 := congrFun hcurve 0
    rw [Function.comp_apply, Function.comp_apply, h0, h0'] at h1
    exact h1.symm
  have hG : ∀ x, φ (tube 0 0 (-θ, (ρ : ℂ))) = x →
      @Eq (EuclideanSpace ℝ (Fin 3)) (G (φ (tube 0 0 (-θ, (ρ : ℂ))))) (G x) := by
    rintro _ rfl
    rfl
  refine (hG _ hpt).trans (hαβ.symm.trans ?_)
  rw [torusField_tube, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  refine k3.trans ?_
  simp [mul_comm]
  rfl

include hφ in
/-- **The readings agree on the common circle.** -/
theorem outerReading_rim (hT' : IsNewTube φ T') {ρ : ℝ} (h : 1 ≤ ρ) (θ : ℝ) :
    outerReading φ G ρ (rim θ) = innerReading T' G ρ (rim θ) := by
  have hρ : 0 < ρ := by linarith
  set E : ℂ := (ρ : ℂ) * rim θ with hE
  have hE0 : E ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne')
    (norm_ne_zero_iff.1 (by rw [norm_rim]; exact one_ne_zero))
  have hnE : ‖E‖ = ρ := by
    rw [hE, norm_mul, norm_rim, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  set c := T'.coords 0 G (0, E) with hc
  set a := (c.2 / E).re
  set τ := (c.2 / E).im
  have hc2 : c.2 = E * ((a : ℂ) + (τ : ℂ) * Complex.I) := by
    rw [Complex.re_add_im, mul_div_cancel₀ _ hE0]
  have hpb := pullBack_tube hφ hT' hρ θ hc hc2
  unfold outerReading exteriorDisc innerReading
  rw [exteriorPoint_outerScale h, hpb, fieldCoord_torusField, ← hE, ← hc, sndSq_tube]
  have hn : ‖((-θ, (ρ : ℂ)) : ℝ × ℂ).2‖ = ρ := by
    simp [Complex.norm_real, abs_of_pos hρ]
  rw [hn]
  have hw : wCoord ((tube 0 0 (-θ, (ρ : ℂ)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) * conj (zCoord ((tube 0 0 (-θ, (ρ : ℂ)) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))) =
      E * (((1 + ρ ^ 2)⁻¹ : ℝ) : ℂ) := by
    have hR : rho (-θ, (ρ : ℂ)) = Real.sqrt (1 + ρ ^ 2) := by
      simp [rho, Complex.norm_real]
    show wCoord (tubeFun 0 _) * conj (zCoord (tubeFun 0 _)) = _
    rw [wCoord_tubeFun, zCoord_tubeFun, hR, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    have hsq : ((Real.sqrt (1 + ρ ^ 2))⁻¹ : ℝ) * (Real.sqrt (1 + ρ ^ 2))⁻¹ = (1 + ρ ^ 2)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    rw [hE, rim, ← hsq]
    simp [twist]
    ring
  rw [hw]
  have him : (conj E * c.2).im = ρ ^ 2 * τ := by
    rw [hc2, ← mul_assoc, Complex.conj_mul', hnE]
    simp [pow_two]
  have hmin : min ‖E‖ 1 = 1 := by rw [hnE, min_eq_right h]
  have hmax : max 1 ‖E‖ = ρ := by rw [hnE, max_eq_right h]
  have hpos : (1 + ρ ^ 2 : ℝ) ≠ 0 := by positivity
  have hposC : (1 + (ρ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hpos
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  simp only [frameChange, hmin, hmax, him, Prod.smul_mk, smul_eq_mul, Complex.real_smul]
  refine Prod.ext ?_ ?_ <;> dsimp only
  · rw [hnE]
    field_simp
    ring
  · rw [hc2]
    push_cast
    field_simp
    ring

include hφ in
/-- The readings are continuous in the radius and the point. -/
theorem continuousOn_outerReading {F : ℝ → ∀ x : M, TangentSpace (𝓡 3) x} {A : Set (ℝ × ℂ)}
    {ρ : ℝ × ℂ → ℝ} (hρ : ContinuousOn ρ A)
    (hF : ContinuousOn (fun p => (⟨φ (exteriorPoint (1, (outerScale (ρ p) : ℂ) * conj p.2)),
      F p.1 (φ (exteriorPoint (1, (outerScale (ρ p) : ℂ) * conj p.2)))⟩ :
        TangentBundle (𝓡 3) M)) A) :
    ContinuousOn (fun p : ℝ × ℂ => outerReading φ (F p.1) (ρ p) p.2) A := by
  have hsc : ContinuousOn (fun p => (outerScale (ρ p) : ℂ) * conj p.2) A := by
    have h1 : Continuous outerScale := by
      unfold outerScale
      exact Real.continuous_sqrt.comp (continuous_const.div (by fun_prop) fun _ => by positivity)
    exact (Complex.continuous_ofReal.comp_continuousOn (h1.comp_continuousOn hρ)).mul
      (Complex.continuous_conj.comp_continuousOn continuousOn_snd)
  have hγ : ContinuousOn (fun p => exteriorPoint (1, (outerScale (ρ p) : ℂ) * conj p.2)) A :=
    continuous_exteriorPoint.comp_continuousOn (continuousOn_const.prodMk hsc)
  have h := continuousOn_fieldCoord_pullBack hφ (F := fun p => F p.1) hγ
    (fun p _ => (tube 0).exterior_subset_coe_complement (exteriorPoint_mem _)) hF
  exact (continuousOn_const.add (hρ.pow 2)).smul h

/-- The readings of the solid torus are continuous in the radius and the point. -/
theorem continuousOn_innerReading {F : ℝ → ∀ x : M, TangentSpace (𝓡 3) x} {A : Set (ℝ × ℂ)}
    {ρ : ℝ × ℂ → ℝ} (hρ : ContinuousOn ρ A)
    (hF : ContinuousOn (fun p => (⟨T' 0 (0, (ρ p : ℂ) * p.2),
      F p.1 (T' 0 (0, (ρ p : ℂ) * p.2))⟩ : TangentBundle (𝓡 3) M)) A) :
    ContinuousOn (fun p : ℝ × ℂ => innerReading T' (F p.1) (ρ p) p.2) A := by
  have hw : ContinuousOn (fun p => (ρ p : ℂ) * p.2) A :=
    (Complex.continuous_ofReal.comp_continuousOn hρ).mul continuousOn_snd
  have h := T'.continuousOn_coords 0 (F := fun p => F p.1) (continuousOn_const.prodMk hw) hF
  exact (continuous_frameChange.comp_continuousOn (hw.prodMk h) :)

end Manifold3.ZeroSurgery
