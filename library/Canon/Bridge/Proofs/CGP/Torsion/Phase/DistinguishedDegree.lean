/-
The degree of the distinguished field on the meridian disc of a new solid torus.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.OppositeDegree
import Canon.Bridge.Proofs.CGP.Torsion.Phase.TubeVectors
import Canon.Lemmas.EulerStructure.TorusFieldHomology

/-!
# The degree of the distinguished field

In the coordinates of a new solid torus a field of the distinguished class has degree one on the
meridian disc: the degree `n` becomes `1 - n` for the opposite and rises by one under the twist
along the core run backwards, which gives back the class.

## Main results

* `Knot.Tube.SpaceReading.hasOutDegree_distinguished`
-/

noncomputable section

open scoped Manifold ContDiff Real ComplexConjugate
open Set Function Metric Canon Canon.FieldDegree Manifold3.IsChargeStructure

namespace Knot.Tube.SpaceReading

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Tube L}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {K : Link (𝓡 3) M n} {T' : Tube K} {s : Fin n → ℤ} (S : T.SpaceReading)
  {o : ManifoldOrientation (𝓡 3) M}
  (g : S.link.toLink.IsSurgeryGluing o S.tube (φ ∘ S.toDiffeo.symm) (S.solidTubes T' s))
  (j : Fin n)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The point of the disc of radius one in the tube that is read at `z`. -/
private def tubePoint (s : Fin n → ℤ) (j : Fin n) (z : ℂ) : ℂ :=
  discPoint (s j) 0 (((1 / 8 : ℝ) : ℂ) * discRetract z)

private theorem continuous_tubePoint : Continuous (tubePoint s j) := by
  have e : tubePoint s j = fun z => conj (compressDisc (((1 / 8 : ℝ) : ℂ) * discRetract z)) :=
    funext fun z => discPoint_zero_left _ _
  rw [e]
  exact Complex.continuous_conj.comp (contDiff_compressDisc.continuous.comp (by fun_prop))

private theorem norm_tubePoint {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖tubePoint s j z‖ = compressRadius (‖z‖ / 8) := by
  rw [tubePoint, discRetract_of_le hz, norm_discPoint, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num)]
  ring_nf

private theorem norm_tubePoint_circle (a : Circle) : ‖tubePoint s j a‖ = 1 := by
  rw [norm_tubePoint j (Circle.norm_coe a).le, Circle.norm_coe, compressRadius_eighth]

private theorem norm_tubePoint_le (z : ℂ) : ‖tubePoint s j z‖ ≤ 1 := by
  have h1 : ‖((1 / 8 : ℝ) : ℂ) * discRetract z‖ ≤ 1 / 8 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    nlinarith [norm_discRetract_le z, norm_nonneg (discRetract z)]
  rw [tubePoint, norm_discPoint]
  rcases eq_or_lt_of_le h1 with h | h
  · rw [h, compressRadius_eighth]
  · exact ((compressRadius_strictMono (mem_Ici.2 (norm_nonneg _))
      (mem_Ici.2 (by norm_num)) h).trans_eq compressRadius_eighth).le

omit [IsManifold (𝓡 3) ∞ M] in
private theorem tubePoint_mem (z : ℂ) : T' j (0, tubePoint s j z) ∈ solidTorus T' j :=
  ⟨_, ⟨mem_univ _, mem_closedBall_zero_iff.2 (norm_tubePoint_le j z)⟩, rfl⟩

omit [IsManifold (𝓡 3) ∞ M] in
private theorem solidTubes_disc (w : ℂ) :
    S.solidTubes T' s (S.index j) (0, w) = T' j (0, discPoint (s j) 0 w) := by
  rw [solidTubes_apply, discPoint]
  simp

include g in
private theorem continuous_solidTubes : Continuous (S.solidTubes T' s (S.index j)) :=
  continuous_iff_continuousAt.2 fun p =>
    (g.solid_localDiffeomorph (S.index j) p).contMDiffAt.continuousAt

/-- The coordinates on the disc of radius one of the directed tube. -/
private def coordDisc (X : ∀ x : M, TangentSpace (𝓡 3) x)
    (hX : IsRelativeOn {innerCollar T' j} (solidTorus T' j) X) : C(ℂ, E3) :=
  ⟨fun z => Link.IsSurgeryGluing.coordField (S.solidTubes T' s (S.index j)) X
      (0, ((1 / 8 : ℝ) : ℂ) * discRetract z), by
    refine continuous_iff_continuousAt.2 fun z => ?_
    refine g.continuousAt_coordField (S.index j) (by fun_prop) ?_
    refine (hX.1.comp_continuous ?_ fun z => ?_).continuousAt
    · exact (continuous_solidTubes S g j).comp (by fun_prop)
    · rw [solidTubes_disc]
      exact tubePoint_mem j z⟩

private theorem coordDisc_ne_zero {X : ∀ x : M, TangentSpace (𝓡 3) x}
    (hX : IsRelativeOn {innerCollar T' j} (solidTorus T' j) X) (z : ℂ) :
    coordDisc S g j X hX z ≠ 0 := fun h => by
  have h' := g.differential_solid_inverse (S.index j) (0, ((1 / 8 : ℝ) : ℂ) * discRetract z)
    (X (S.solidTubes T' s (S.index j) (0, ((1 / 8 : ℝ) : ℂ) * discRetract z)))
  have h0 : (differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S.solidTubes T' s (S.index j))
      (0, ((1 / 8 : ℝ) : ℂ) * discRetract z)).inverse
        (X (S.solidTubes T' s (S.index j) (0, ((1 / 8 : ℝ) : ℂ) * discRetract z))) = 0 :=
    UnknotTube.splitEquiv.symm.map_eq_zero_iff.1 h
  rw [h0, map_zero] at h'
  refine hX.2.1 _ ?_ h'.symm
  rw [solidTubes_disc]
  exact tubePoint_mem j z

/-- A vector of the tube in the coordinates on the disc. -/
private theorem coordDisc_eq {X : ∀ x : M, TangentSpace (𝓡 3) x}
    (hX : IsRelativeOn {innerCollar T' j} (solidTorus T' j) X) {z : ℂ} (hz : ‖z‖ ≤ 1) (α : ℝ)
    (η : ℂ) (h : (X (T' j (0, tubePoint s j z)) : E3) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T' j) (0, tubePoint s j z)
        (α, tubePoint s j z * η)) :
    coordDisc S g j X hX z = vec (α / (2 * π))
      (((1 / 8 : ℝ) : ℂ) * z * solidCoeff (s j) (((1 / 8 : ℝ) : ℂ) * z) α η) := by
  show Link.IsSurgeryGluing.coordField _ X (0, ((1 / 8 : ℝ) : ℂ) * discRetract z) = _
  rw [discRetract_of_le hz]
  refine S.coordField_solidTubes g j 0 _ α η ?_
  rw [show tubePoint s j z = discPoint (s j) 0 (((1 / 8 : ℝ) : ℂ) * z) by
    rw [tubePoint, discRetract_of_le hz]] at h
  rw [mul_zero]
  exact h.trans (mfderiv_prod_eq_self T' j _ _)

private theorem solidCoeff_mul_circle (e : ℤ) (r : ℝ) (a : Circle) (α : ℝ) (η : ℂ) :
    solidCoeff e ((r : ℂ) * a) α η = solidCoeff e (r : ℂ) α η := by
  simp [solidCoeff, Complex.normSq_mul, Complex.normSq_eq_norm_sq (a : ℂ), Circle.norm_coe]

private theorem vec_radial (a : Circle) (e : ℤ) (r t α : ℝ) (η : ℂ) :
    vec t ((r : ℂ) * a * solidCoeff e ((r : ℂ) * a) α η) =
      rot (a, vec t ((r : ℂ) * solidCoeff e (r : ℂ) α η)) := by
  rw [rot_vec, solidCoeff_mul_circle]
  ring_nf

omit [IsManifold (𝓡 3) ∞ M] in
/-- The differential of the inner collar. -/
private theorem mfderiv_innerCollar (p v : ℝ × ℝ × ℝ) (hp : 1 - p.2.2 / 2 ≠ 0) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (innerCollar T' j) p v : E3) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T' j) (polarMap 1 (-1 / 2) p)
        (v.1, (polarMap 1 (-1 / 2) p).2 * ⟨-v.2.2 / (2 * (1 - p.2.2 / 2)), v.2.1⟩) := by
  rw [innerCollar, SphereTube.collar_eq_polar, T'.mfderiv_comp_polarMap, fderiv_polarMap]
  refine congrArg (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T' j) (polarMap 1 (-1 / 2) p))
    (Prod.ext rfl ?_)
  have hd : (⟨-v.2.2 / (2 * (1 - p.2.2 / 2)), v.2.1⟩ : ℂ) =
      ((-v.2.2 / (2 * (1 - p.2.2 / 2)) : ℝ) : ℂ) + (v.2.1 : ℂ) * Complex.I := by
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] <;> ring
  have hq0 : 2 - p.2.2 ≠ 0 := fun h0 => hp (by linarith)
  have hq : ((1 + -1 / 2 * p.2.2 : ℝ) : ℂ) * ((-v.2.2 / (2 * (1 - p.2.2 / 2)) : ℝ) : ℂ) =
      ((-1 / 2 * v.2.2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    field_simp
    ring
  show _ = ((1 + -1 / 2 * p.2.2 : ℝ) : ℂ) * _ * _
  rw [hd, ← hq]
  ring

/-- The parameter of the collar at a point of the disc. -/
private def collarParam (s : Fin n → ℤ) (j : Fin n) : C(ℂ, ℝ) :=
  ⟨fun z => min 1 (2 - 2 * ‖tubePoint s j z‖),
    continuous_const.min (continuous_const.sub
      (continuous_const.mul (continuous_tubePoint j).norm))⟩

omit [IsManifold (𝓡 3) ∞ M] in
private theorem exists_collarPoint {z : ℂ} (h : 1 / 2 ≤ ‖tubePoint s j z‖) :
    ∃ p : ℝ × ℝ × ℝ, p.1 = 0 ∧ p.2.2 = collarParam s j z ∧ p.2.2 ∈ Icc (0 : ℝ) 1 ∧
      polarMap 1 (-1 / 2) p = (0, tubePoint s j z) ∧
      innerCollar T' j p = T' j (0, tubePoint s j z) ∧ 1 - p.2.2 / 2 = ‖tubePoint s j z‖ := by
  have e : collarParam s j z = 2 - 2 * ‖tubePoint s j z‖ := min_eq_right (by linarith)
  have hp : polarMap 1 (-1 / 2) ((0 : ℝ), Complex.arg (tubePoint s j z),
      2 - 2 * ‖tubePoint s j z‖) = (0, tubePoint s j z) := by
    refine Prod.ext rfl ?_
    show ((1 + -1 / 2 * (2 - 2 * ‖tubePoint s j z‖) : ℝ) : ℂ) * _ = _
    rw [show 1 + -1 / 2 * (2 - 2 * ‖tubePoint s j z‖) = ‖tubePoint s j z‖ by ring]
    exact Complex.norm_mul_exp_arg_mul_I _
  refine ⟨((0 : ℝ), Complex.arg (tubePoint s j z), 2 - 2 * ‖tubePoint s j z‖), rfl, e.symm,
    ⟨by show (0 : ℝ) ≤ 2 - 2 * _; linarith [norm_tubePoint_le (s := s) j z],
      by show 2 - 2 * _ ≤ (1 : ℝ); linarith⟩, hp, ?_,
    by show 1 - (2 - 2 * ‖tubePoint s j z‖) / 2 = _; ring⟩
  rw [innerCollar, SphereTube.collar_eq_polar]
  exact congrArg (T' j) hp

/-- On the rim the coordinates of a relative field point outwards. -/
private theorem isOutward_coordDisc {X : ∀ x : M, TangentSpace (𝓡 3) x}
    (hX : IsRelativeOn {innerCollar T' j} (solidTorus T' j) X) :
    FieldDegree.IsOutward (coordDisc S g j X hX) := fun a => by
  obtain ⟨p, hp1, hp2, -, hp4, hp5, hp6⟩ := exists_collarPoint (T' := T') j
    (z := (a : ℂ)) (s := s) (by rw [norm_tubePoint_circle]; norm_num)
  rw [norm_tubePoint_circle] at hp6
  obtain ⟨v, hv, hneg⟩ := hX.2.2 _ rfl p (by linarith) (hp5 ▸ tubePoint_mem j _)
  have h := hv.trans (mfderiv_innerCollar j p v (by rw [hp6]; exact one_ne_zero))
  rw [hp4, hp5, hp6] at h
  rw [coordDisc_eq S g j hX (Circle.norm_coe a).le _ _ h, vec_radial, radialPart_rot,
    Complex.re_ofReal_mul]
  refine mul_pos (by norm_num) (mul_pos ?_ ?_)
  · show 0 < -v.2.2 / (2 * 1)
    linarith
  · linarith [Complex.normSq_nonneg ((1 / 8 : ℝ) : ℂ)]

/-- Homologous fields have one degree. -/
private theorem hasOutDegree_homologous {X Y : ∀ x : M, TangentSpace (𝓡 3) x}
    (hX : IsRelativeOn {innerCollar T' j} (solidTorus T' j) X)
    (hY : IsRelativeOn {innerCollar T' j} (solidTorus T' j) Y)
    (h : HomologousOn {innerCollar T' j} (solidTorus T' j) X Y) {hr : (0 : ℝ) < 1 / 8} {e : ℤ}
    (hd : HasOutDegree (g.longFrame (S.index j) hr) (coordDisc S g j X hX) e) :
    HasOutDegree (g.longFrame (S.index j) hr) (coordDisc S g j Y hY) e := by
  have hx : T' j (π, 0) ∈ solidTorus T' j := ⟨_, ⟨mem_univ _, mem_closedBall_self zero_le_one⟩, rfl⟩
  obtain ⟨F, hF, hout, h01⟩ := h.2.2 _ hx
  have hconn : connectedComponentIn (solidTorus T' j) (T' j (π, 0)) = solidTorus T' j :=
    ((isPreconnected_univ.prod (convex_closedBall (0 : ℂ) 1).isPreconnected).image _
      (T'.contMDiff j).continuous.continuousOn).connectedComponentIn hx
  rw [hconn] at hF hout h01
  have hmem : ∀ z, T' j (0, tubePoint s j z) ∈ solidTorus T' j \ {T' j (π, 0)} := fun z =>
    ⟨tubePoint_mem j z, fun e => by
      obtain ⟨k, hk⟩ := T'.exists_int_of_apply_eq (mem_singleton_iff.1 e)
      have h1 : (2 * k : ℝ) * π = (-1) * π := by linarith
      have h2 : ((2 * k : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by
        push_cast
        exact mul_right_cancel₀ Real.pi_ne_zero h1
      have h3 : 2 * k = -1 := Int.cast_inj.1 h2
      omega⟩
  let c : C(ℝ, ℝ) := ⟨fun t => (projIcc (0 : ℝ) 1 zero_le_one t : ℝ),
    continuous_subtype_val.comp continuous_projIcc⟩
  have hc : ∀ t, c t ∈ Icc (0 : ℝ) 1 := fun t => (projIcc (0 : ℝ) 1 zero_le_one t).2
  have hσ : ∀ z, S.solidTubes T' s (S.index j) (0, ((1 / 8 : ℝ) : ℂ) * discRetract z) =
      T' j (0, tubePoint s j z) := fun z => solidTubes_disc S j _
  let H : C(ℝ × ℂ, E3) := ⟨fun q => Link.IsSurgeryGluing.coordField
      (S.solidTubes T' s (S.index j)) (F (c q.1)) (0, ((1 / 8 : ℝ) : ℂ) * discRetract q.2), by
    refine continuous_iff_continuousAt.2 fun q => ?_
    refine g.continuousAt_coordField (S.index j) (by fun_prop) ?_
    refine (hF.comp_continuous (f := fun q : ℝ × ℂ => (c q.1,
      S.solidTubes T' s (S.index j) (0, ((1 / 8 : ℝ) : ℂ) * discRetract q.2))) ?_
      fun q => ⟨hc _, by rw [hσ]; exact hmem _⟩).continuousAt
    exact (c.continuous.comp continuous_fst).prodMk
      ((continuous_solidTubes S g j).comp (by fun_prop))⟩
  have hH : ∀ q, H q ≠ 0 := fun q h' => by
    have h'' := g.differential_solid_inverse (S.index j) (0, ((1 / 8 : ℝ) : ℂ) * discRetract q.2)
      (F (c q.1) (S.solidTubes T' s (S.index j) (0, ((1 / 8 : ℝ) : ℂ) * discRetract q.2)))
    have h0 := UnknotTube.splitEquiv.symm.map_eq_zero_iff.1 h'
    rw [h0, map_zero] at h''
    exact (hout _ (hc _)).1 _ (hσ q.2 ▸ hmem q.2) h''.symm
  refine hd.congr (g.isFrame_longFrame _ hr) hH (fun t ht a => ?_) (fun z _ => ?_) (fun z _ => ?_)
  · obtain ⟨p, hp1, hp2, -, hp4, hp5, hp6⟩ := exists_collarPoint (T' := T') j
      (z := (a : ℂ)) (s := s) (by rw [norm_tubePoint_circle]; norm_num)
    rw [norm_tubePoint_circle] at hp6
    obtain ⟨v, hv, hneg⟩ := (hout _ (hc t)).2 _ rfl p (by linarith) (hp5 ▸ hmem _)
    have h' := hv.trans (mfderiv_innerCollar j p v (by rw [hp6]; exact one_ne_zero))
    rw [hp4, hp5, hp6] at h'
    have hz : ‖(a : ℂ)‖ ≤ 1 := (Circle.norm_coe a).le
    rw [show tubePoint s j (a : ℂ) = discPoint (s j) 0 (((1 / 8 : ℝ) : ℂ) * (a : ℂ)) by
      rw [tubePoint, discRetract_of_le hz]] at h'
    show 0 < radialPart a (Link.IsSurgeryGluing.coordField _ (F (c t))
      (0, ((1 / 8 : ℝ) : ℂ) * discRetract a))
    rw [discRetract_of_le hz, S.coordField_solidTubes g j 0 _ v.1
      ⟨-v.2.2 / (2 * 1), v.2.1⟩ (by rw [mul_zero]; exact h'.trans (mfderiv_prod_eq_self T' j _ _)),
      vec_radial, radialPart_rot, Complex.re_ofReal_mul]
    refine mul_pos (by norm_num) (mul_pos ?_ ?_)
    · show 0 < -v.2.2 / (2 * 1)
      linarith
    · linarith [Complex.normSq_nonneg ((1 / 8 : ℝ) : ℂ)]
  · refine congrArg UnknotTube.splitEquiv.symm (congrArg _ ?_)
    show F (c 0) _ = X _
    rw [show c 0 = 0 by simp [c], hσ]
    exact (h01 _ (hmem z)).1
  · refine congrArg UnknotTube.splitEquiv.symm (congrArg _ ?_)
    show F (c 1) _ = Y _
    rw [show c 1 = 1 by simp [c], hσ]
    exact (h01 _ (hmem z)).2

/-- The opposite has the degree one less the degree. -/
private theorem hasOutDegree_opposite {X Y : ∀ x : M, TangentSpace (𝓡 3) x}
    (hX : IsRelativeOn {innerCollar T' j} (solidTorus T' j) X)
    (hY : IsRelativeOn {innerCollar T' j} (solidTorus T' j) Y)
    (h : IsOppositeOn {innerCollar T' j} (solidTorus T' j) X Y) {hr : (0 : ℝ) < 1 / 8}
    (he : HasTurnDegree (g.longFrame (S.index j) hr) 1) {e : ℤ}
    (hd : HasOutDegree (g.longFrame (S.index j) hr) (coordDisc S g j X hX) e) :
    HasOutDegree (g.longFrame (S.index j) hr) (coordDisc S g j Y hY) (1 - e) := by
  let Q : C(ℂ, E3) := ⟨fun z => vec (1 / (2 * π)) (((1 / 8 : ℝ) : ℂ) * z *
      ((((-(s j : ℤ) : ℝ)) : ℂ) * Complex.I)),
    UnknotTube.splitEquiv.symm.continuous.comp (by fun_prop)⟩
  have hcoll : ∀ z : ℂ, ‖z‖ ≤ 1 → 1 / 2 ≤ ‖tubePoint s j z‖ →
      ∃ x : ℂ, coordDisc S g j X hX z = vec 0 (((1 / 8 : ℝ) : ℂ) * z * x) ∧
        coordDisc S g j Y hY z = Real.cos (π * collarParam s j z) • coordDisc S g j X hX z +
          Real.sin (π * collarParam s j z) • Q z ∧
        x = solidCoeff (s j) (((1 / 8 : ℝ) : ℂ) * z) 0 ((1 / (2 * ‖tubePoint s j z‖) : ℝ) : ℂ) := by
    intro z hz hR
    obtain ⟨p, hp1, hp2, hp3, hp4, hp5, hp6⟩ := exists_collarPoint (T' := T') (s := s) j hR
    have hne : 1 - p.2.2 / 2 ≠ 0 := by rw [hp6]; linarith
    obtain ⟨h1, h2⟩ := h.1 _ rfl p hp3
    have e1 := h1.trans (mfderiv_innerCollar j p (0, 0, -1) hne)
    have e2 := mfderiv_innerCollar (T' := T') j p (1, 0, 0) hne
    rw [hp4, hp6] at e1 e2
    dsimp only at e1 e2
    rw [hp5] at e1 h2
    rw [hp2] at h2
    have c1 := coordDisc_eq S g j hX hz 0 ((1 / (2 * ‖tubePoint s j z‖) : ℝ) : ℂ) <| e1.trans <|
      congrArg (fun u : ℂ => (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T' j) (0, tubePoint s j z)
        ((0 : ℝ), tubePoint s j z * u) : E3)) (Complex.ext (by simp) (by simp))
    refine ⟨_, c1.trans (by simp), ?_, rfl⟩
    have c2 := coordDisc_eq S g j hY hz (Real.sin (π * collarParam s j z))
      ((Real.cos (π * collarParam s j z) / (2 * ‖tubePoint s j z‖) : ℝ) : ℂ) <| by
        let D : (ℝ × ℂ) →L[ℝ] E3 :=
          mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T' j) (0, tubePoint s j z)
        refine h2.trans ?_
        refine (congrArg₂ (fun a b : E3 => Real.cos (π * collarParam s j z) • a +
          Real.sin (π * collarParam s j z) • b) e1 e2).trans ?_
        show Real.cos (π * collarParam s j z) • D _ + Real.sin (π * collarParam s j z) • D _ = D _
        rw [← map_smul, ← map_smul, ← map_add]
        refine congrArg D ?_
        generalize Real.cos (π * collarParam s j z) = cc
        generalize Real.sin (π * collarParam s j z) = ss
        refine Prod.ext (by simp) ?_
        simp only [Prod.smul_mk, Prod.mk_add_mk, Complex.real_smul]
        apply Complex.ext <;> simp [-Complex.ofReal_div, -one_div] <;> ring
    rw [c2, c1]
    simp only [Q, ContinuousMap.coe_mk, vec, ← map_smul, ← map_add, Prod.smul_mk, Prod.mk_add_mk,
      Complex.real_smul]
    refine congrArg UnknotTube.splitEquiv.symm (Prod.ext (by simp; ring) ?_)
    rw [show ∀ (c d u : ℂ) (x y : ℂ), c * (u * x) + d * (u * y) = u * (c * x + d * y) from
      fun c d u x y => by ring]
    refine congrArg (((1 / 8 : ℝ) : ℂ) * z * ·) ?_
    generalize Real.cos (π * collarParam s j z) = cc
    generalize Real.sin (π * collarParam s j z) = ss
    apply Complex.ext <;> simp [solidCoeff, -Complex.ofReal_div, -one_div] <;> ring
  have hinner : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖tubePoint s j z‖ < 1 / 2 →
      collarParam s j z = 1 ∧ coordDisc S g j Y hY z = -coordDisc S g j X hX z := by
    intro z hz hR
    refine ⟨min_eq_left (by linarith), ?_⟩
    have hoff : Y (T' j (0, tubePoint s j z)) = -X (T' j (0, tubePoint s j z)) := by
      refine h.2 _ (tubePoint_mem j z) ?_
      rintro c rfl p hp e
      rw [innerCollar, SphereTube.collar_eq_polar] at e
      have e' := congrArg norm (T'.injective (show T' j (0, tubePoint s j z) =
        T' j ((polarMap 1 (-1 / 2) p).1, (polarMap 1 (-1 / 2) p).2) from e)).2.1
      simp only [polarMap, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs] at e'
      rw [abs_of_pos (by linarith [hp.2])] at e'
      linarith [hp.2]
    show Link.IsSurgeryGluing.coordField _ Y _ = -Link.IsSurgeryGluing.coordField _ X _
    rw [discRetract_of_le hz]
    rw [← Link.IsSurgeryGluing.coordField_neg]
    refine congrArg UnknotTube.splitEquiv.symm (congrArg _ ?_)
    rw [show S.solidTubes T' s (S.index j) (0, ((1 / 8 : ℝ) : ℂ) * z) =
      T' j (0, tubePoint s j z) by rw [solidTubes_disc, tubePoint, discRetract_of_le hz]]
    exact hoff
  have hrim : ∀ a : Circle, collarParam s j a = 0 := fun a => by
    show min 1 (2 - 2 * ‖tubePoint s j a‖) = 0
    rw [norm_tubePoint_circle]
    norm_num
  refine hd.opposite (σ := collarParam s j) (K := Q) (g.isFrame_longFrame _ hr) he
    (coordDisc_ne_zero S g j hX) (fun z _ => ?_) (fun z hz => ?_) (fun z hz m hm => ?_)
    (κ := 1 / 8 * (1 / 2 * (1 + 64 / 3 * (1 / 8) ^ 2))) (by positivity)
    (k := vec (1 / (2 * π)) (((1 / 8 : ℝ) : ℂ) * ((((-(s j : ℤ) : ℝ)) : ℂ) * Complex.I)))
    hrim (fun a => ?_) (fun a => ?_)
  · exact ⟨le_min zero_le_one (by linarith [norm_tubePoint_le (s := s) j z]), min_le_left _ _⟩
  · rcases lt_or_ge ‖tubePoint s j z‖ (1 / 2) with hR | hR
    · obtain ⟨e1, e2⟩ := hinner z hz hR
      rw [e2, e1]
      simp
    · exact (hcoll z hz hR).choose_spec.2.1
  · intro h0
    by_cases hs0 : Real.sin (π * m) = 0
    · rw [hs0, zero_smul, add_zero, smul_eq_zero] at h0
      rcases h0 with h0 | h0
      · simpa [hs0, h0] using Real.sin_sq_add_cos_sq (π * m)
      · exact coordDisc_ne_zero S g j hX z h0
    · rcases lt_or_ge ‖tubePoint s j z‖ (1 / 2) with hR | hR
      · obtain rfl : m = 1 := le_antisymm hm.2 ((hinner z hz hR).1 ▸ hm.1)
        simp at hs0
      · obtain ⟨x, e, -⟩ := hcoll z hz hR
        have h' := congrArg (fun v => (UnknotTube.splitEquiv v).1) h0
        rw [e] at h'
        simp [Q, vec, hs0] at h'
  · obtain ⟨x, e, -, rfl⟩ := hcoll a (Circle.norm_coe a).le (by
      rw [norm_tubePoint_circle]; norm_num)
    rw [e, rot_vec, solidCoeff_mul_circle, norm_tubePoint_circle]
    refine congrArg (vec 0) ?_
    rw [mul_comm _ (a : ℂ), mul_assoc]
    refine congrArg _ (Complex.ext ?_ ?_) <;>
      simp [solidCoeff, -Complex.ofReal_div, -one_div, Complex.normSq_ofReal, sq]
  · show vec _ (_ * (a : ℂ) * _) = _
    rw [rot_vec]
    exact congrArg _ (by ring)

/-- The twist along the core run backwards raises the degree by one. -/
private theorem hasOutDegree_twist {X Y : ∀ x : M, TangentSpace (𝓡 3) x}
    (hX : IsRelativeOn {innerCollar T' j} (solidTorus T' j) X)
    (hY : IsRelativeOn {innerCollar T' j} (solidTorus T' j) Y) {c : ℝ} {l : Link (𝓡 3) M 1}
    {V : Tube l} (hV : ∀ (t : ℝ) (w : ℂ), V 0 (t, w) = T' j (-t, (c : ℂ) * starRingEnd ℂ w))
    (h : IsTwistOn (solidTorus T' j) V X Y) {hr : (0 : ℝ) < 1 / 8}
    (he : HasTurnDegree (g.longFrame (S.index j) hr) 1) {e : ℤ}
    (hd : HasOutDegree (g.longFrame (S.index j) hr) (coordDisc S g j X hX) e) :
    HasOutDegree (g.longFrame (S.index j) hr) (coordDisc S g j Y hY) (e + 1) := by
  have hc0 : c ≠ 0 := fun h0 => by
    have h1 := (V.injective (show V 0 (0, 1) = V 0 (0, 0) by rw [hV, hV, h0]; simp)).2.1
    exact one_ne_zero h1
  have hcn : 0 < |c| := abs_pos.2 hc0
  have hc1 : |c| ≤ 1 := by
    have hmem : V 0 (0, 1) ∈ V.closedTube :=
      mem_iUnion.2 ⟨0, (0, 1), ⟨mem_univ _, mem_closedBall_zero_iff.2 (by simp)⟩, rfl⟩
    obtain ⟨⟨b, z⟩, ⟨-, hz⟩, e⟩ := interior_subset (h.1 hmem)
    rw [hV] at e
    rw [(T'.injective e).2.1, mem_closedBall_zero_iff] at hz
    simpa using hz
  obtain ⟨ρ, ⟨hρ0', hρ1⟩, hρ⟩ : ∃ ρ ∈ Icc (0 : ℝ) 1, ‖tubePoint s j (ρ : ℂ)‖ = |c| := by
    refine intermediate_value_Icc zero_le_one
      ((continuous_tubePoint j).norm.comp Complex.continuous_ofReal).continuousOn ⟨?_, ?_⟩
    · show ‖tubePoint s j ((0 : ℝ) : ℂ)‖ ≤ |c|
      rw [norm_tubePoint j (by simp), Complex.ofReal_zero, norm_zero, zero_div, compressRadius,
        mul_zero, zero_div]
      exact hcn.le
    · show |c| ≤ ‖tubePoint s j ((1 : ℝ) : ℂ)‖
      rwa [show ((1 : ℝ) : ℂ) = ((1 : Circle) : ℂ) by simp, norm_tubePoint_circle]
  have hρn : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_of_nonneg hρ0']
  have hρ0 : 0 < ρ := hρ0'.lt_of_ne' fun h0 => by
    subst h0
    rw [norm_tubePoint j (by simp), Complex.ofReal_zero, norm_zero, zero_div, compressRadius,
      mul_zero, zero_div] at hρ
    exact hcn.ne hρ
  have hle : ∀ z : ℂ, ‖z‖ ≤ 1 → (‖tubePoint s j z‖ ≤ |c| ↔ ‖z‖ ≤ ρ) := fun z hz => by
    rw [← hρ, norm_tubePoint j hz, norm_tubePoint j (by rwa [hρn]), hρn,
      compressRadius_strictMono.le_iff_le (mem_Ici.2 (by positivity)) (mem_Ici.2 (by positivity))]
    constructor <;> intro <;> linarith
  let f : ℝ × ℂ → ℝ × ℂ := fun p => (-p.1, (c : ℂ) * starRingEnd ℂ p.2)
  have hf : ∀ x v : ℝ × ℂ, fderiv ℝ f x v = f v := fun x v => by
    let F : (ℝ × ℂ) →L[ℝ] ℝ × ℂ := (-ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      ((ContinuousLinearMap.mul ℝ ℂ (c : ℂ)).comp
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))
    rw [show f = ⇑F from rfl, F.fderiv]
  have hdV : ∀ (t : ℝ) (w : ℂ) (u : ℝ × ℂ),
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (V 0) (t, w) u : E3) =
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T' j) (-t, (c : ℂ) * starRingEnd ℂ w)
          (-u.1, (c : ℂ) * starRingEnd ℂ u.2) := fun t w u => by
    refine (mfderiv_prod_eq_self V 0 _ _).trans (Eq.trans ?_ (mfderiv_prod_eq_self T' j _ _).symm)
    have hfd : DifferentiableAt ℝ f (t, w) := by
      show DifferentiableAt ℝ (fun p : ℝ × ℂ => (-p.1, (c : ℂ) * Complex.conjCLE p.2)) (t, w)
      fun_prop
    have hd := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℂ)) (I' := 𝓘(ℝ, ℝ × ℂ)) (I'' := 𝓡 3) (t, w)
      ((T'.contMDiff_self j).mdifferentiableAt (x := f (t, w)) (by simp)) hfd.mdifferentiableAt
    rw [show V 0 = T' j ∘ f from funext fun p => hV p.1 p.2, hd, mfderiv_eq_fderiv]
    exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T' j) (f (t, w))) (hf _ u)
  -- the coordinates inside the tube
  have hin : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖tubePoint s j z‖ ≤ |c| →
      coordDisc S g j X hX z = vec (1 / (2 * π))
        (((1 / 8 : ℝ) : ℂ) * z * solidCoeff (s j) (((1 / 8 : ℝ) : ℂ) * z) 1 0) ∧
      coordDisc S g j Y hY z = vec (-Real.cos (π * (‖tubePoint s j z‖ / |c|)) / (2 * π))
        (((1 / 8 : ℝ) : ℂ) * z * solidCoeff (s j) (((1 / 8 : ℝ) : ℂ) * z)
          (-Real.cos (π * (‖tubePoint s j z‖ / |c|)))
          ((π * Real.sinc (π * (‖tubePoint s j z‖ / |c|)) : ℝ) : ℂ)) := by
    intro z hz hzc
    set w := starRingEnd ℂ (tubePoint s j z) / (c : ℂ) with hw
    have hcw : (c : ℂ) * starRingEnd ℂ w = tubePoint s j z := by
      rw [hw, map_div₀, Complex.conj_conj, Complex.conj_ofReal,
        mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hc0)]
    have hwn : ‖w‖ = ‖tubePoint s j z‖ / |c| := by
      rw [hw, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    obtain ⟨h1, h2⟩ := h.2.1 0 w (by rw [hwn, div_le_one hcn]; exact hzc)
    have e1 := h1.trans (hdV 0 w (-1, 0))
    have e2 := h2.trans (hdV 0 w _)
    rw [hV, hcw, neg_zero] at e1 e2
    refine ⟨coordDisc_eq S g j hX hz 1 0 (e1.trans ?_), coordDisc_eq S g j hY hz _ _ (e2.trans ?_)⟩
    · exact congrArg (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T' j) (0, tubePoint s j z))
        (Prod.ext (by simp) (by simp))
    · refine congrArg (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T' j) (0, tubePoint s j z))
        (Prod.ext (by simp [hwn]) ?_)
      show (c : ℂ) * starRingEnd ℂ (((Real.sin (π * ‖w‖) / ‖w‖ : ℝ) : ℂ) * w) = _
      rw [map_mul, Complex.conj_ofReal, mul_left_comm, hcw, mul_comm, ← hwn]
      rcases eq_or_ne ‖w‖ 0 with hw0 | hw0
      · rw [norm_eq_zero.1 hw0, map_zero, mul_zero] at hcw
        rw [← hcw]
        simp
      · rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hw0)]
        congr 2
        field_simp
  have hout : ∀ z : ℂ, ρ ≤ ‖z‖ → ‖z‖ ≤ 1 → coordDisc S g j X hX z = coordDisc S g j Y hY z := by
    intro z hzρ hz
    rcases hzρ.eq_or_lt with heq | hlt
    · have hR : ‖tubePoint s j z‖ = |c| := by
        rw [← hρ, norm_tubePoint j hz, norm_tubePoint j (by rwa [hρn]), hρn, heq]
      obtain ⟨e1, e2⟩ := hin z hz hR.le
      rw [e1, e2, hR, div_self hcn.ne', mul_one, Real.cos_pi, neg_neg,
        Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi, zero_div, mul_zero, Complex.ofReal_zero]
    · have hoff : T' j (0, tubePoint s j z) ∉ V.closedTube := fun hm => by
        obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, e⟩ := mem_iUnion.1 hm
        obtain rfl := Subsingleton.elim i 0
        rw [hV] at e
        rw [mem_closedBall_zero_iff] at hw
        refine absurd ((hle z hz).1 ?_) (not_le.2 hlt)
        rw [← (T'.injective e).2.1, norm_mul, Complex.norm_conj, Complex.norm_real,
          Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg c) hw
      refine congrArg UnknotTube.splitEquiv.symm (congrArg _ ?_)
      rw [show S.solidTubes T' s (S.index j) (0, ((1 / 8 : ℝ) : ℂ) * discRetract z) =
        T' j (0, tubePoint s j z) from solidTubes_disc S j _]
      exact (h.2.2 _ (tubePoint_mem j z) hoff).symm
  let ν : C(ℝ, ℝ) := ⟨fun t => ‖tubePoint s j ((ρ * t : ℝ) : ℂ)‖ / |c|,
    (((continuous_tubePoint j).comp (Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id))).norm).div_const _⟩
  let γ : C(ℝ, E3) := ⟨fun t => vec (1 / (2 * π))
      (((1 / 8 * (ρ * t) : ℝ) : ℂ) * solidCoeff (s j) ((1 / 8 * (ρ * t) : ℝ) : ℂ) 1 0),
    UnknotTube.splitEquiv.symm.continuous.comp (continuous_const.prodMk (by
      simp only [solidCoeff, Complex.mk_eq_add_mul_I, Complex.normSq_ofReal]
      fun_prop))⟩
  let γ' : C(ℝ, E3) := ⟨fun t => vec (-Real.cos (π * ν t) / (2 * π))
      (((1 / 8 * (ρ * t) : ℝ) : ℂ) * solidCoeff (s j) ((1 / 8 * (ρ * t) : ℝ) : ℂ)
        (-Real.cos (π * ν t)) ((π * Real.sinc (π * ν t) : ℝ) : ℂ)),
    UnknotTube.splitEquiv.symm.continuous.comp ((by fun_prop : Continuous fun t =>
      -Real.cos (π * ν t) / (2 * π)).prodMk (by
      simp only [solidCoeff, Complex.mk_eq_add_mul_I, Complex.normSq_ofReal,
        Complex.ofReal_re, Complex.ofReal_im]
      fun_prop))⟩
  have hmove : ∀ (a : Circle) (t : ℝ),
      ((1 / 8 : ℝ) : ℂ) * ((ρ : ℂ) * ((t : ℂ) * a)) = ((1 / 8 * (ρ * t) : ℝ) : ℂ) * a :=
    fun a t => by push_cast; ring
  have hzt : ∀ (a : Circle), ∀ t ∈ Icc (0 : ℝ) 1, ‖(ρ : ℂ) * ((t : ℂ) * a)‖ = ρ * t := by
    intro a t ht
    rw [norm_mul, norm_mul, hρn, Complex.norm_real, Real.norm_of_nonneg ht.1, Circle.norm_coe,
      mul_one]
  have hν : ∀ (a : Circle), ∀ t ∈ Icc (0 : ℝ) 1,
      ‖tubePoint s j ((ρ : ℂ) * ((t : ℂ) * a))‖ / |c| = ν t ∧
        ‖tubePoint s j ((ρ : ℂ) * ((t : ℂ) * a))‖ ≤ |c| ∧ ‖(ρ : ℂ) * ((t : ℂ) * a)‖ ≤ 1 := by
    intro a t ht
    have h1 : ρ * t ≤ ρ := mul_le_of_le_one_right hρ0.le ht.2
    have h2 : ‖(ρ : ℂ) * ((t : ℂ) * a)‖ ≤ 1 := by rw [hzt a t ht]; linarith
    refine ⟨?_, (hle _ h2).2 (by rw [hzt a t ht]; exact h1), h2⟩
    show _ = ‖tubePoint s j ((ρ * t : ℝ) : ℂ)‖ / |c|
    have h3 : ‖((ρ * t : ℝ) : ℂ)‖ = ρ * t := by
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hρ0.le ht.1)]
    rw [norm_tubePoint j h2, norm_tubePoint j (by rw [h3]; linarith), hzt a t ht, h3]
  refine hasOutDegree_add_of_radial (g.isFrame_longFrame _ hr) he (coordDisc_ne_zero S g j hX)
    (coordDisc_ne_zero S g j hY) hρ0 hρ1 hout γ γ' (fun a t ht => ?_) (fun a t ht => ?_)
    (p := 1 / (2 * π)) (by positivity) ?_ ?_ hd
  · obtain ⟨e1, e2, e3⟩ := hν a t ht
    rw [(hin _ e3 e2).1, hmove]
    exact vec_radial a (s j) _ _ _ _
  · obtain ⟨e1, e2, e3⟩ := hν a t ht
    rw [(hin _ e3 e2).2, e1, hmove]
    exact vec_radial a (s j) _ _ _ _
  · show vec _ _ = _
    simp
  · show vec _ _ = _
    have hν0 : ν 0 = 0 := by
      show ‖tubePoint s j ((ρ * 0 : ℝ) : ℂ)‖ / |c| = 0
      rw [mul_zero, norm_tubePoint j (by simp), Complex.ofReal_zero, norm_zero, zero_div,
        compressRadius, mul_zero, zero_div, zero_div]
    rw [hν0]
    simp [neg_div]

/-- **The distinguished field has degree one on the meridian disc.** -/
theorem hasOutDegree_distinguished {hr : (0 : ℝ) < 1 / 8}
    (hsign : Canon.tubeSign (S.tube (S.index j)) = 1) {u₁ : ∀ x : M, TangentSpace (𝓡 3) x}
    (hu : IsDistinguishedField T' j u₁) {W : C(ℂ, E3)}
    (hW : ∀ z : ℂ, ‖z‖ ≤ 1 → W z = Link.IsSurgeryGluing.coordField
      (S.solidTubes T' s (S.index j)) u₁ (0, ((1 / 8 : ℝ) : ℂ) * z)) :
    HasOutDegree (g.longFrame (S.index j) hr) W 1 := by
  obtain ⟨c, l, V, hV, ū, ⟨u', hu', hop⟩, u'', v'', hu'', htw, hv''⟩ := hu
  have he := g.hasTurnDegree_longFrame (S.index j) hr hsign
  have h1 := hu'.1
  have h2 := hu''.1
  obtain ⟨m, hm⟩ := exists_hasOutDegree (g.isFrame_longFrame (S.index j) hr)
    (coordDisc_ne_zero S g j h1) (isOutward_coordDisc S g j h1)
  have step := hasOutDegree_homologous S g j hv''.1 h1 ⟨hv''.1, h1, hv''.2.2⟩
    (hasOutDegree_twist S g j hu''.2.1 hv''.1 hV htw he (hasOutDegree_homologous S g j h2 hu''.2.1
      hu'' (hasOutDegree_opposite S g j hu'.2.1 h2 hop he
        (hasOutDegree_homologous S g j h1 hu'.2.1 hu' hm))))
  obtain rfl : m = 1 := by
    have := FieldDegree.HasDegree.unique hm step
    omega
  show FieldDegree.HasDegree (outClass _ W) 1
  rw [outClass_congr (W' := coordDisc S g j u₁ h1) fun z hz => by
    rw [hW z hz]
    show _ = Link.IsSurgeryGluing.coordField _ u₁ (0, ((1 / 8 : ℝ) : ℂ) * discRetract z)
    rw [discRetract_of_le hz]]
  exact hm

end Knot.Tube.SpaceReading
