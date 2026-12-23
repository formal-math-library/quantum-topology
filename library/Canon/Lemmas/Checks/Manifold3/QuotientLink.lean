/-
Quotients of the three-sphere as links of weighted homogeneous surfaces.
-/
import Canon.Lemmas.Manifold3.Brieskorn.LensLinkEmbedding

/-!
# Quotients of the three-sphere as links of surfaces

With `u = x₀ + ix₁` and `v = x₂ - ix₃` a unit quaternion acts on `ℂ²` by a unitary matrix.  Three
functions of `(u, v)` that are constant exactly on the orbits of a finite group of unit quaternions,
and have all points of a surface `∑ zᵢ ^ pᵢ = 0` as values, embed the orbit space of the 3-sphere
onto the link of the surface.  As `(u, v)` orient `ℝ⁴` negatively, the orientation of the boundary
of the surface in the ball is the reversed one of the orbit space.

The set and the orientation are written out, so that the file does not depend on the definition of
Brieskorn manifolds.

## Main results

* `Checks.QuotientLink.IsModel.exists_embedding`: the embedding, its image and the sign of the
  square of the Kähler form along it.
-/

open scoped Manifold ContDiff Quaternion Topology
open Module Complex Metric Set Function Manifold3

noncomputable section

namespace Checks.QuotientLink

/-- The map `Φ` of `ℝ⁴ = ℂ²` to `ℂ³`, with the partial derivatives `A` and `B`, is homogeneous for
the weights `W`, has the points of the surface `∑ zᵢ ^ pᵢ = 0` as values, and is constant exactly on
the orbits of the group `G` of unit quaternions. -/
structure IsModel (G : Subgroup (sphere (0 : ℍ[ℝ]) 1)) (p W : Fin 3 → ℕ) (N : ℕ)
    (Φ A B : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℂ (Fin 3)) : Prop where
  /-- The weights are positive. -/
  weight_pos : ∀ i, 0 < W i
  /-- The degree of the surface is positive. -/
  degree_pos : 0 < N
  /-- The weights belong to the exponents. -/
  mul_weight : ∀ i, p i * W i = N
  /-- The map is smooth. -/
  contDiff : ContDiff ℝ ∞ Φ
  /-- The partial derivatives. -/
  fderiv_apply : ∀ x h, fderiv ℝ Φ x h = lensFst h • A x + lensSnd h • B x
  /-- The map is homogeneous. -/
  map_smul : ∀ t : ℝ, 0 < t → ∀ x, Φ (t • x) = weightScale W ((2 * Real.log t : ℝ) : ℂ) (Φ x)
  /-- Off the origin the partial derivatives are independent. -/
  independent : ∀ x ≠ 0, LinearIndependent ℂ ![A x, B x]
  /-- The values lie on the surface. -/
  surface : ∀ x, ∑ i, Φ x i ^ p i = 0
  /-- The fibres are the orbits. -/
  fibre : ∀ a b : ℍ[ℝ], Φ (Quaternion.linearIsometryEquivTuple a) =
    Φ (Quaternion.linearIsometryEquivTuple b) ↔ ∃ g ∈ G, b = (g : ℍ[ℝ]) * a
  /-- Every point of the surface is a value. -/
  surjective : ∀ z : EuclideanSpace ℂ (Fin 3), ∑ i, z i ^ p i = 0 → ∃ x, Φ x = z

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- The projection of the sphere onto an orbit space is surjective. -/
theorem surjective_sphereCover (G : Subgroup (sphere (0 : ℍ[ℝ]) 1)) :
    Surjective (sphereCover G) := fun y => by
  obtain ⟨a, rfl⟩ := SphereQuotient.mk_surjective G y
  exact ⟨Quaternion.unitSphereHomeomorph a, by
    rw [sphereCover_def, Homeomorph.symm_apply_apply]⟩

/-- A vector scaled by the logarithm of a positive number. -/
theorem weightScale_log_apply (W : Fin 3 → ℕ) {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℂ (Fin 3))
    (i : Fin 3) :
    weightScale W ((2 * Real.log t : ℝ) : ℂ) z i = ((t ^ (2 * W i) : ℝ) : ℂ) * z i := by
  rw [weightScale_apply]
  congr 1
  rw [← ofReal_natCast, ← ofReal_mul, ← ofReal_exp]
  congr 1
  rw [show (W i : ℝ) * (2 * Real.log t) = ((2 * W i : ℕ) : ℝ) * Real.log t by push_cast; ring,
    Real.exp_nat_mul, Real.exp_log ht]

namespace IsModel

variable {G : Subgroup (sphere (0 : ℍ[ℝ]) 1)} {p W : Fin 3 → ℕ} {N : ℕ}
  {Φ A B : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℂ (Fin 3)} (h : IsModel G p W N Φ A B)

include h

/-- The exponents are positive. -/
theorem exponent_pos (i : Fin 3) : 0 < p i :=
  Nat.pos_of_ne_zero fun h0 => by
    have := h.mul_weight i
    rw [h0, zero_mul] at this
    exact h.degree_pos.ne this

/-- The origin goes to the origin. -/
theorem map_zero : Φ 0 = 0 := by
  ext i
  have h1 := congrArg (fun z : EuclideanSpace ℂ (Fin 3) => z i) (h.map_smul 2 two_pos 0)
  simp only [smul_zero, weightScale_log_apply W two_pos] at h1
  have h2 : ((2 ^ (2 * W i) : ℝ) : ℂ) ≠ 1 := by
    rw [ne_eq, ofReal_eq_one]
    exact (one_lt_pow₀ one_lt_two (by have := h.weight_pos i; omega)).ne'
  have h3 : (((2 ^ (2 * W i) : ℝ) : ℂ) - 1) * Φ 0 i = 0 := by rw [sub_mul, one_mul, ← h1, sub_self]
  simpa using (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 h2)

/-- Off the origin the map does not vanish. -/
theorem map_ne_zero {x : EuclideanSpace ℝ (Fin 4)} (hx : x ≠ 0) : Φ x ≠ 0 := fun h0 => hx <| by
  obtain ⟨a, rfl⟩ := Quaternion.linearIsometryEquivTuple.surjective x
  have h1 : Φ (Quaternion.linearIsometryEquivTuple 0) = Φ (Quaternion.linearIsometryEquivTuple a) := by
    rw [_root_.map_zero, h.map_zero, h0]
  obtain ⟨g, -, hg⟩ := (h.fibre 0 a).1 h1
  rw [hg, mul_zero, _root_.map_zero]

/-- Euler's formula for the map. -/
theorem fderiv_self (x : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ Φ x x = (2 : ℝ) • weightMul W (Φ x) := by
  have hd : HasFDerivAt Φ (fderiv ℝ Φ x) ((1 : ℝ) • x) := by
    rw [one_smul]
    exact (h.contDiff.differentiable (by simp) x).hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ => Φ (t • x)) (fderiv ℝ Φ x ((1 : ℝ) • x)) 1 :=
    hd.comp_hasDerivAt (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).smul_const x)
  rw [one_smul] at h1
  ext i
  have h2 : HasDerivAt (fun t : ℝ => Φ (t • x) i) (fderiv ℝ Φ x x i) 1 :=
    ((PiLp.proj 2 (fun _ : Fin 3 => ℂ) i :
      EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (1 : ℝ) h1
  have h3 : HasDerivAt (fun t : ℝ => ((t ^ (2 * W i) : ℝ) : ℂ) * Φ x i)
      (((2 * W i : ℕ) * 1 ^ (2 * W i - 1) : ℝ) * Φ x i) 1 :=
    ((hasDerivAt_pow (2 * W i) (1 : ℝ)).ofReal_comp).mul_const _
  have h4 : (fun t : ℝ => Φ (t • x) i) =ᶠ[𝓝 1] fun t : ℝ => ((t ^ (2 * W i) : ℝ) : ℂ) * Φ x i := by
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with t ht
    rw [h.map_smul t ht, weightScale_log_apply W ht]
  rw [h2.unique (h3.congr_of_eventuallyEq h4)]
  simp
  ring

/-- The vector `(zᵢ / pᵢ)`. -/
theorem toLp_div (z : EuclideanSpace ℂ (Fin 3)) :
    WithLp.toLp 2 (fun i => z i / (p i : ℂ)) = (1 / N : ℝ) • weightMul W z := by
  ext i
  have h1 : (p i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (h.exponent_pos i).ne'
  have h2 : (N : ℂ) = p i * W i := by rw [← h.mul_weight i]; push_cast; ring
  have h3 : (W i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (h.weight_pos i).ne'
  simp only [PiLp.smul_apply, weightMul_apply, Complex.real_smul]
  push_cast
  rw [h2]
  field_simp

/-- The two vectors of the differential span a plane with a positive Gram determinant. -/
theorem gram_pos {x : EuclideanSpace ℝ (Fin 4)} (hx : x ≠ 0)
    {S : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)} (hS : Injective S) :
    0 < ‖S (A x)‖ ^ 2 * ‖S (B x)‖ ^ 2 - ‖inner ℂ (S (A x)) (S (B x))‖ ^ 2 := by
  have hi := LinearIndependent.pair_iff.1 (h.independent x hx)
  have hA : A x ≠ 0 := fun h0 => one_ne_zero (hi 1 0 (by simp [h0])).1
  have hB : B x ≠ 0 := fun h0 => one_ne_zero (hi 0 1 (by simp [h0])).2
  have hA' : S (A x) ≠ 0 := (hS.ne_iff' (_root_.map_zero S)).2 hA
  have hB' : S (B x) ≠ 0 := (hS.ne_iff' (_root_.map_zero S)).2 hB
  have hlt : ‖inner ℂ (S (A x)) (S (B x))‖ < ‖S (A x)‖ * ‖S (B x)‖ := by
    refine lt_of_le_of_ne (norm_inner_le_norm _ _) fun h0 => ?_
    obtain ⟨c, hc, hBA⟩ := (norm_inner_eq_norm_iff hA' hB').1 h0
    rw [← _root_.map_smul] at hBA
    have h1 := hS hBA
    exact one_ne_zero (hi (-c) 1 (by rw [h1]; simp)).2
  nlinarith [norm_nonneg (inner ℂ (S (A x)) (S (B x)))]

omit h in
/-- The map of the sphere onto the link. -/
def onSphere (W : Fin 3 → ℕ) (Φ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℂ (Fin 3))
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℂ (Fin 3) :=
  weightNormalize W (Φ x)

omit h in
/-- The map of the orbit space onto the link. -/
def link (G : Subgroup (sphere (0 : ℍ[ℝ]) 1)) (W : Fin 3 → ℕ)
    (Φ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℂ (Fin 3)) (y : SphereQuotient G) :
    EuclideanSpace ℂ (Fin 3) :=
  onSphere W Φ (surjInv (surjective_sphereCover G) y)

/-- On the sphere the map does not vanish. -/
theorem map_coe_ne_zero (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Φ (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 :=
  h.map_ne_zero (ne_zero_of_mem_unit_sphere x)

/-- Two points of the sphere have one image exactly when the map takes one value on them. -/
theorem sphereCover_eq_iff (x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphereCover G x = sphereCover G y ↔
      Φ (x : EuclideanSpace ℝ (Fin 4)) = Φ (y : EuclideanSpace ℝ (Fin 4)) := by
  have hcoe : ∀ z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, (z : EuclideanSpace ℝ (Fin 4)) =
      Quaternion.linearIsometryEquivTuple (Quaternion.unitSphereHomeomorph.symm z : ℍ[ℝ]) :=
    fun z => by rw [← Quaternion.coe_unitSphereHomeomorph, Homeomorph.apply_symm_apply]
  rw [sphereCover_def, sphereCover_def, SphereQuotient.mk_eq_mk_iff, hcoe x, hcoe y, h.fibre]
  refine exists_congr fun g => and_congr_right fun _ => ?_
  rw [← Metric.unitSphere.coe_mul]
  exact Subtype.ext_iff

/-- On the sphere the two maps agree. -/
theorem link_sphereCover (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    link G W Φ (sphereCover G x) = onSphere W Φ x := by
  simp only [link, onSphere,
    (h.sphereCover_eq_iff _ x).1 (surjInv_eq (surjective_sphereCover G) _)]

/-- The map of the sphere is smooth. -/
theorem contMDiff_onSphere :
    ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) ∞ (onSphere W Φ) := fun x =>
  ((contDiffAt_weightNormalize h.weight_pos (h.map_coe_ne_zero x)).comp _
    h.contDiff.contDiffAt).contMDiffAt.comp x (contMDiff_coe_sphere x)

/-- On the sphere the square of the Kähler form, after the outward vector, is a negative multiple
of the volume form. -/
theorem exists_pos_im_inner_onSphere (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ g : ℝ, 0 < g ∧ ∀ v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) → TangentSpace (𝓡 3) x,
      let D : Fin 3 → EuclideanSpace ℂ (Fin 3) := fun j =>
        mvfderiv (𝓡 3) (onSphere W Φ) x (v (finCongr finrank_euclideanSpace_fin.symm j))
      let a : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 fun i => onSphere W Φ x i / (p i : ℂ)
      ((inner ℂ a (D 0)).im * (inner ℂ (D 1) (D 2)).im -
        (inner ℂ a (D 1)).im * (inner ℂ (D 0) (D 2)).im +
        (inner ℂ a (D 2)).im * (inner ℂ (D 0) (D 1)).im) = -g * Manifold.sphereForm 3 x v := by
  obtain ⟨r, D', hD', hDv⟩ := exists_hasFDerivAt_weightNormalize_comp h.weight_pos
    ((h.contDiff.differentiable (by simp) (x : EuclideanSpace ℝ (Fin 4))).hasFDerivAt)
    (h.map_coe_ne_zero x)
  set S := weightScale W
    (weightLog W (Φ (x : EuclideanSpace ℝ (Fin 4))) : ℂ) with hSdef
  set A' := S (A x) with hA
  set B' := S (B x) with hB
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 h.degree_pos
  refine ⟨(‖A'‖ ^ 2 * ‖B'‖ ^ 2 - ‖inner ℂ A' B'‖ ^ 2) / (2 * N),
    div_pos (h.gram_pos (ne_zero_of_mem_unit_sphere x) (weightScale_injective _))
      (by positivity), fun v => ?_⟩
  have hmf : ∀ w, mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) (onSphere W Φ) x w =
      D' (mvfderiv (𝓡 3) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) x w) :=
    fun w => by
    have h1 := mfderiv_comp x hD'.differentiableAt.mdifferentiableAt
      ((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 4)) (n := 3) (m := ∞) x).mdifferentiableAt
        (by simp))
    rw [show onSphere W Φ = (weightNormalize W ∘ Φ) ∘ Subtype.val from rfl, h1,
      mfderiv_eq_fderiv, hD'.fderiv]
    rfl
  let d : Fin 3 → EuclideanSpace ℝ (Fin 4) := fun j =>
    mvfderiv (𝓡 3) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) x
      (v (finCongr finrank_euclideanSpace_fin.symm j))
  let c : Fin 3 → ℝ := fun j => r (d j) / 2
  have hS : ∀ (t : ℝ) z, S (t • z) = t • S z := fun t z => by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
      _root_.map_smul]
  have hlin : ∀ w, S (fderiv ℝ Φ x w) = lensFst w • A' + lensSnd w • B' := fun w => by
    rw [h.fderiv_apply, map_add, _root_.map_smul, _root_.map_smul, hA, hB]
  have hout : WithLp.toLp 2 (fun i => onSphere W Φ x i / (p i : ℂ)) =
      (1 / (2 * N) : ℝ) • S (fderiv ℝ Φ x (x : EuclideanSpace ℝ (Fin 4))) := by
    rw [h.fderiv_self, hS, smul_smul, h.toLp_div]
    ext i
    simp [onSphere, weightNormalize, hSdef]
    exact Or.inl (by ring)
  have hvec : ∀ j : Fin 3, mvfderiv (𝓡 3) (onSphere W Φ) x
      (v (finCongr finrank_euclideanSpace_fin.symm j)) =
        lensFst (d j + c j • (x : EuclideanSpace ℝ (Fin 4))) • A' +
          lensSnd (d j + c j • (x : EuclideanSpace ℝ (Fin 4))) • B' := fun j => by
    rw [← hlin]
    show mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) (onSphere W Φ) x
      (v (finCongr finrank_euclideanSpace_fin.symm j)) = _
    rw [hmf, hDv, map_add (fderiv ℝ Φ x), _root_.map_smul (fderiv ℝ Φ x),
      h.fderiv_self, smul_smul, show c j * 2 = r (d j) by simp [c]]
  have hsph : Manifold.sphereForm 3 x v = (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      (Fin.cons (x : EuclideanSpace ℝ (Fin 4)) d) := rfl
  have hscale : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      (Fin.cons ((1 / (2 * N) : ℝ) • (x : EuclideanSpace ℝ (Fin 4)))
        fun j => d j + c j • (x : EuclideanSpace ℝ (Fin 4))) =
      (1 / (2 * N)) * Manifold.sphereForm 3 x v := by
    rw [← Fin.update_cons_zero (α := fun _ : Fin 4 => EuclideanSpace ℝ (Fin 4))
      (x : EuclideanSpace ℝ (Fin 4)) _ ((1 / (2 * N) : ℝ) • (x : EuclideanSpace ℝ (Fin 4))),
      AlternatingMap.map_update_smul, Fin.update_cons_zero, det_cons_add_smul, smul_eq_mul, hsph]
  intro D a
  have ha : a = lensFst ((1 / (2 * N) : ℝ) • (x : EuclideanSpace ℝ (Fin 4))) • A' +
      lensSnd ((1 / (2 * N) : ℝ) • (x : EuclideanSpace ℝ (Fin 4))) • B' := by
    rw [← hlin, _root_.map_smul (fderiv ℝ Φ x), hS]
    exact hout
  have key := im_inner_lensCoordinates A' B'
    (Fin.cons ((1 / (2 * N) : ℝ) • (x : EuclideanSpace ℝ (Fin 4)))
      fun j => d j + c j • (x : EuclideanSpace ℝ (Fin 4)))
  rw [hscale] at key
  rw [ha, show D 0 = _ from hvec 0, show D 1 = _ from hvec 1, show D 2 = _ from hvec 2]
  refine key.trans ?_
  ring

/-- The map of the sphere takes its values on the link. -/
theorem onSphere_mem (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    onSphere W Φ x ∈ {z : EuclideanSpace ℂ (Fin 3) | ‖z‖ = 1 ∧ ∑ i, z i ^ p i = 0} := by
  refine ⟨norm_weightNormalize h.weight_pos (h.map_coe_ne_zero x), ?_⟩
  have hs : ∀ i, onSphere W Φ x i ^ p i =
      cexp (N * weightLog W (Φ (x : EuclideanSpace ℝ (Fin 4)))) *
        Φ (x : EuclideanSpace ℝ (Fin 4)) i ^ p i := fun i => by
    rw [onSphere, weightNormalize, weightScale_apply, mul_pow, ← Complex.exp_nat_mul,
      ← h.mul_weight i]
    push_cast
    ring_nf
  rw [Finset.sum_congr rfl fun i _ => hs i, ← Finset.mul_sum, h.surface, mul_zero]

/-- The map of the orbit space is onto the link. -/
theorem range_link : range (link G W Φ) =
    {z : EuclideanSpace ℂ (Fin 3) | ‖z‖ = 1 ∧ ∑ i, z i ^ p i = 0} := by
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨y, rfl⟩
    exact h.onSphere_mem _
  · obtain ⟨hz1, hz2⟩ := hz
    have hz0 : z ≠ 0 := fun h0 => by simp [h0] at hz1
    obtain ⟨x, hxz⟩ := h.surjective z hz2
    have hxn : 0 < ‖x‖ := norm_pos_iff.2 fun h0 => hz0 (by rw [← hxz, h0, h.map_zero])
    let s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
      ⟨‖x‖⁻¹ • x, by simp [norm_smul, hxn.ne']⟩
    refine ⟨sphereCover G s, ?_⟩
    rw [h.link_sphereCover]
    show weightNormalize W (Φ (‖x‖⁻¹ • x)) = z
    rw [h.map_smul _ (inv_pos.2 hxn), hxz, weightNormalize_weightScale h.weight_pos _ hz0,
      weightNormalize_of_norm_eq_one h.weight_pos hz1]

/-- The map of the orbit space is injective. -/
theorem injective_link : Injective (link G W Φ) := fun y y' hy => by
  obtain ⟨x, rfl⟩ := surjective_sphereCover G y
  obtain ⟨x', rfl⟩ := surjective_sphereCover G y'
  rw [h.link_sphereCover, h.link_sphereCover] at hy
  obtain ⟨t, ht⟩ := exists_eq_weightScale hy
  refine (h.sphereCover_eq_iff x x').2 ?_
  set a := Real.exp (t / 2) • (x : EuclideanSpace ℝ (Fin 4)) with ha
  have ht' : Φ a = Φ (x' : EuclideanSpace ℝ (Fin 4)) := by
    rw [ht, ha, h.map_smul _ (Real.exp_pos _), Real.log_exp, mul_div_cancel₀ _ two_ne_zero]
  obtain ⟨b, hb⟩ := Quaternion.linearIsometryEquivTuple.surjective a
  obtain ⟨b', hb'⟩ := Quaternion.linearIsometryEquivTuple.surjective
    (x' : EuclideanSpace ℝ (Fin 4))
  obtain ⟨g, -, hg⟩ := (h.fibre b b').1 (by rw [hb, hb', ht'])
  have hn : ‖a‖ = 1 := by
    rw [← hb, LinearIsometryEquiv.norm_map, ← norm_eq_of_mem_sphere x', ← hb',
      LinearIsometryEquiv.norm_map, hg, norm_mul, norm_eq_of_mem_sphere g, one_mul]
  have h1 : Real.exp (t / 2) = 1 := by
    rw [ha, norm_smul, norm_eq_of_mem_sphere x, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
      at hn
    exact hn
  rwa [ha, h1, one_smul] at ht'

variable [Finite G]

/-- The map of the orbit space is smooth. -/
theorem contMDiff_link : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) ∞ (link G W Φ) := by
  refine ((IsLocalDiffeomorph.of_le (SphereQuotient.isLocalDiffeomorph_mk _)
    (le_top : (∞ : ℕ∞ω) ≤ ω)).contMDiff_comp_iff (SphereQuotient.mk_surjective G)).1 ?_
  have e : link G W Φ ∘ SphereQuotient.mk G = onSphere W Φ ∘ Quaternion.unitSphereHomeomorph :=
    funext fun a => by
      rw [comp_apply, comp_apply, ← h.link_sphereCover, sphereCover_def,
        Homeomorph.symm_apply_apply]
  rw [e]
  exact h.contMDiff_onSphere.comp (Quaternion.contMDiff_unitSphereHomeomorph.of_le (by simp))

/-- Along the map of the orbit space the square of the Kähler form vanishes on no basis, and is
positive on the bases of the reversed orientation. -/
theorem im_inner_link (y : SphereQuotient G)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) y)) :
    let D : Fin 3 → EuclideanSpace ℂ (Fin 3) := fun j =>
      mvfderiv (𝓡 3) (link G W Φ) y (b (finCongr finrank_euclideanSpace_fin.symm j))
    let a : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 fun i => link G W Φ y i / (p i : ℂ)
    ((inner ℂ a (D 0)).im * (inner ℂ (D 1) (D 2)).im -
        (inner ℂ a (D 1)).im * (inner ℂ (D 0) (D 2)).im +
        (inner ℂ a (D 2)).im * (inner ℂ (D 0) (D 1)).im) ≠ 0 ∧
      (b.orientation = (-SphereQuotient.orientation G).toFun y →
        0 < ((inner ℂ a (D 0)).im * (inner ℂ (D 1) (D 2)).im -
        (inner ℂ a (D 1)).im * (inner ℂ (D 0) (D 2)).im +
        (inner ℂ a (D 2)).im * (inner ℂ (D 0) (D 1)).im)) := by
  intro D a
  obtain ⟨x, rfl⟩ := surjective_sphereCover G y
  obtain ⟨g, hg, hgv⟩ := h.exists_pos_im_inner_onSphere x
  obtain ⟨T, hT, hTo⟩ := preserves_sphereCover G x
  set b₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) x) :=
    b.map T.symm with hb₀
  have hpush : ∀ i, mvfderiv (𝓡 3) (link G W Φ) (sphereCover G x) (b i) =
      mvfderiv (𝓡 3) (onSphere W Φ) x (b₀ i) := fun i => by
    rw [← mfderiv_apply_of_comp_eq h.link_sphereCover
      ((h.contMDiff_link _).mdifferentiableAt (by simp))
      ((contMDiff_sphereCover G x).mdifferentiableAt (by simp)),
      ← hT, hb₀, Basis.map_apply, LinearEquiv.apply_symm_apply]
  have hval : ((inner ℂ a (D 0)).im * (inner ℂ (D 1) (D 2)).im -
        (inner ℂ a (D 1)).im * (inner ℂ (D 0) (D 2)).im +
        (inner ℂ a (D 2)).im * (inner ℂ (D 0) (D 1)).im) = -g * Manifold.sphereForm 3 x b₀ := by
    rw [← hgv]
    simp only [a, D, hpush, h.link_sphereCover]
  have hne : Manifold.sphereForm 3 x b₀ ≠ 0 := fun h0 => by
    refine Manifold.sphereForm_ne_zero 3 x ?_
    rw [(Manifold.sphereForm 3 x).eq_smul_basis_det b₀, h0, zero_smul]
  refine ⟨by rw [hval]; exact mul_ne_zero (neg_ne_zero.2 hg.ne') hne, fun hb => ?_⟩
  rw [hval, neg_mul, ← mul_neg]
  refine mul_pos hg ?_
  have hb₀o : b₀.orientation = -(Manifold.sphereOrientation 3).toFun x := by
    rw [hb₀, Basis.orientation_map, hb]
    show _root_.Orientation.map _ T.symm
      (-(SphereQuotient.orientation G).toFun (sphereCover G x)) = _
    rw [← hTo]
    refine (congrArg _ (congrArg Neg.neg (orientation_reindex_finCongr_self _ _))).trans ?_
    refine (_root_.Orientation.map_neg _ _).trans (congrArg Neg.neg ?_)
    rw [← _root_.Orientation.map_symm]
    exact (_root_.Orientation.map _ T).symm_apply_apply _
  have hb' : rayOfNeZero ℝ b₀.det b₀.det_ne_zero =
      rayOfNeZero ℝ (-Manifold.sphereForm 3 x)
        (neg_ne_zero.2 (Manifold.sphereForm_ne_zero 3 x)) := by
    rw [← neg_rayOfNeZero]
    exact hb₀o
  have h2 := (AlternatingMap.rayOfNeZero_eq_iff_mul_pos b₀ b₀.det (-Manifold.sphereForm 3 x)
    b₀.det_ne_zero (neg_ne_zero.2 (Manifold.sphereForm_ne_zero 3 x))).1 hb'
  rwa [b₀.det_self, one_mul, AlternatingMap.neg_apply] at h2

/-- The map of the orbit space is an immersion. -/
theorem injective_mfderiv_link (y : SphereQuotient G) :
    Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) (link G W Φ) y) := by
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    Module.finBasis ℝ (EuclideanSpace ℝ (Fin 3))
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℂ (Fin 3) :=
    (mvfderiv (𝓡 3) (link G W Φ) y).toLinearMap
  refine (injective_iff_map_eq_zero L).2 fun w hw => ?_
  by_contra hw0
  obtain ⟨i, hi⟩ : ∃ i, b.repr w i ≠ 0 := by
    by_contra! hall
    exact hw0 (b.repr.injective (by ext i; simpa using hall i))
  have hli : LinearIndependent ℝ (update b i w) :=
    b.linearIndependent.update i w ⟨1, one_mem _, b.repr w, mem_nonZeroDivisors_of_ne_zero hi,
      by rw [one_smul, b.linearCombination_repr]⟩
  have hcard : Fintype.card (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) =
      finrank ℝ (EuclideanSpace ℝ (Fin 3)) := Fintype.card_fin _
  let b' := basisOfLinearIndependentOfCardEqFinrank' (update b i w) hli hcard
  obtain ⟨hne, -⟩ := h.im_inner_link y b'
  have hzero : L (b' i) = 0 := by
    simp only [b', coe_basisOfLinearIndependentOfCardEqFinrank', update_self]
    exact hw
  obtain ⟨j, rfl⟩ := (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm).surjective i
  have key : ∀ a e₀ e₁ e₂ : EuclideanSpace ℂ (Fin 3), e₀ = 0 ∨ e₁ = 0 ∨ e₂ = 0 →
      ((inner ℂ a e₀).im * (inner ℂ e₁ e₂).im -
        (inner ℂ a e₁).im * (inner ℂ e₀ e₂).im +
        (inner ℂ a e₂).im * (inner ℂ e₀ e₁).im) = 0 := by
    rintro a e₀ e₁ e₂ (rfl | rfl | rfl) <;> simp
  refine hne (key _ _ _ _ ?_)
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 :=
    (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) j
  exacts [Or.inl hzero, Or.inr (Or.inl hzero), Or.inr (Or.inr hzero)]

/-- **The orbit space embeds onto the link of the surface**, and carries the reversed orientation to
that of the boundary of the surface in the ball. -/
theorem exists_embedding :
    ∃ F : SphereQuotient G → EuclideanSpace ℂ (Fin 3),
      Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) ∞ F ∧
        range F = {z : EuclideanSpace ℂ (Fin 3) | ‖z‖ = 1 ∧ ∑ i, z i ^ p i = 0} ∧
        ∀ (y : SphereQuotient G)
          (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) y)),
          b.orientation = (-SphereQuotient.orientation G).toFun y →
            let D : Fin 3 → EuclideanSpace ℂ (Fin 3) := fun j =>
              mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) F y
                (b (finCongr finrank_euclideanSpace_fin.symm j))
            let a : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 fun i => F y i / (p i : ℂ)
            0 < ((inner ℂ a (D 0)).im * (inner ℂ (D 1) (D 2)).im -
        (inner ℂ a (D 1)).im * (inner ℂ (D 0) (D 2)).im +
        (inner ℂ a (D 2)).im * (inner ℂ (D 0) (D 1)).im) :=
  ⟨link G W Φ, Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) h.contMDiff_link
    h.injective_link h.injective_mfderiv_link, h.range_link,
    fun y b hb => (h.im_inner_link y b).2 hb⟩

end IsModel

end Checks.QuotientLink
