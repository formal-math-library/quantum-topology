/-
Tests for the values of the Hennings algorithm.
-/
import Canon.Export.Invariant.HenningsAlgorithm
import Canon.Hennings.Invariant.Sanity
import Canon.Lemmas.Hennings.BasePointChoice
import Canon.Lemmas.Hennings.SplitDiagram

/-!
# Tests for the values of the Hennings algorithm

The relation gives back `Hennings.IsLinkValue`. Its values on the empty link and on the framed
unknots are `1`, `λ(1)`, `λ(v)` and `λ(v⁻¹)`; it is invariant under isotopy and under rewriting the
R-matrix, does not depend on the base points, and is multiplicative under disjoint union. For the
double of the group of order two the value of every framed link is computed from its linking matrix,
and for Nichols' Hopf algebra `E(2)` that of the Hopf link. The relation demands a ribbon element,
the balancing element and a right integral.
-/

open scoped Manifold ContDiff TensorProduct

namespace Export

open Metric Diagram

section General

variable {k : Type*} [Field k] {H : Type*} [Ring H] [HopfAlgebra k H] {ι : Type*} [Fintype ι]
  {lam : H →ₗ[k] k} {G : Hˣ} {s t : ι → H} {v : H}

/-- Link with the normalised invariant: a scalar is a normalised value exactly when the Hopf
algebra is finite-dimensional, `λ(v) λ(v⁻¹) ≠ 0` and it is a value of the algorithm divided by
`λ(v)^b₊ λ(v⁻¹)^b₋`. -/
theorem isLinkValue_iff_exists_isHenningsAlgorithmValue {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (z : k) :
    Hennings.IsLinkValue lam G s t v L z ↔
      Module.Finite k H ∧ lam v * lam (Ring.inverse v) ≠ 0 ∧
        ∃ T, IsHenningsAlgorithmValue lam G s t v L T ∧
          z = (lam v ^ ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia)⁻¹ *
            (lam (Ring.inverse v) ^
              ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia)⁻¹ * T := by
  constructor
  · rintro ⟨hfin, hv, hG, ⟨K, D, b, m, pos, W, code, hK, hD, hf, hc, rfl⟩, hlam, hne⟩
    exact ⟨hfin, hne, _, ⟨hv, hG, hlam, K, D, b, m, pos, W, code, hK, hD, hf, hc, rfl⟩, rfl⟩
  · rintro ⟨hfin, hne, T, ⟨hv, hG, hlam, K, D, b, m, pos, W, code, hK, hD, hf, hc, rfl⟩, rfl⟩
    exact ⟨hfin, hv, hG, ⟨K, D, b, m, pos, W, code, hK, hD, hf, hc, rfl⟩, hlam, hne⟩

/-- Value. The link without components has the value `1` and no other. -/
theorem isHenningsAlgorithmValue_empty_iff (hv : Hopf.IsRibbonElement k (∑ j, s j ⊗ₜ[k] t j) v)
    (hG : (G : H) = Hopf.balancingElement k (∑ j, s j ⊗ₜ[k] t j) v)
    (hlam : Hopf.IsRightIntegralOn k lam)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) (T : k) :
    IsHenningsAlgorithmValue lam G s t v L T ↔ T = 1 := by
  constructor
  · rintro ⟨-, -, -, K, D, b, m, pos, W, code, -, -, -, hread, rfl⟩
    obtain rfl := (Hennings.isRotationalGaussCode_empty_iff D b pos W code).1 hread
    exact Hennings.bracket_empty ..
  · rintro rfl
    exact ⟨hv, hG, hlam, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0⟩, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i _ => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0, 0,
      fun c => c.elim0, fun i => i.elim0, fun i => i.elim0, Knot.Link.isotopic_of_zero _ _,
      ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0,
      (Hennings.isRotationalGaussCode_empty_iff _ _ _ _ _).2 rfl,
      (Hennings.bracket_empty ..).symm⟩

/-- Value. The unknot with framing `0` has the value `λ(1)`. -/
theorem isHenningsAlgorithmValue_unknot_zero
    (hv : Hopf.IsRibbonElement k (∑ j, s j ⊗ₜ[k] t j) v)
    (hG : (G : H) = Hopf.balancingElement k (∑ j, s j ⊗ₜ[k] t j) v)
    (hlam : Hopf.IsRightIntegralOn k lam)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL : L.toLink.IsotopicB Knot.unknot.toSphere) (hf : L.framing 0 = 0) :
    IsHenningsAlgorithmValue lam G s t v L (lam 1) := by
  refine ⟨hv, hG, hlam, Knot.unknot, roundCircle, fun _ => 0, 0, fun c => c.elim0,
    fun _ => 1, fun _ => [], hL, roundCircle_isProjectionOf_unknot, fun i => ?_,
    (Hennings.isRotationalGaussCode_roundCircle_iff roundCircle (roundCircle_apply 0) _ _ _ _).2
      ⟨rfl, rfl, rfl⟩, ?_⟩
  · obtain rfl := Subsingleton.elim 0 i
    rw [PlaneDiagram.selfWrithe_roundCircle roundCircle (roundCircle_apply 0), hf]
  · rw [Hennings.bracket_round_circle]

/-- Value. The unknot with framing `1` has the value `λ(v)`, read from the figure eight with one
positive crossing. -/
theorem isHenningsAlgorithmValue_unknot_one
    (hv : Hopf.IsRibbonElement k (∑ j, s j ⊗ₜ[k] t j) v)
    (hG : (G : H) = Hopf.balancingElement k (∑ j, s j ⊗ₜ[k] t j) v)
    (hlam : Hopf.IsRightIntegralOn k lam)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL : L.toLink.IsotopicB Knot.unknot.toSphere) (hf : L.framing 0 = 1) :
    IsHenningsAlgorithmValue lam G s t v L (lam v) := by
  refine ⟨hv, hG, hlam, Knot.curl, Knot.curlDiagram, fun _ => 0, 1, fun _ => true,
    fun _ => 0, fun _ => [(0, true, 1), (0, false, -1)],
    hL.trans Knot.curl_isotopic_unknot.symm.toSphere,
    PlaneDiagram.isProjectionOf_ofLink Knot.curl _ _ _, fun i => ?_,
    Hennings.isRotationalGaussCode_figureEight Knot.curlDiagram (Knot.curlDiagram_apply 0)
      Knot.curlDiagram_isOver_pi_div_two, ?_⟩
  · obtain rfl := Subsingleton.elim 0 i
    rw [PlaneDiagram.selfWrithe_curlDiagram Knot.curlDiagram (Knot.curlDiagram_apply 0)
      Knot.curlDiagram_isOver_pi_div_two, hf]
  · rw [Hennings.bracket_curl_pos G lam s t hv hG rfl]

/-- Value. The unknot with framing `-1` has the value `λ(v⁻¹)`. -/
theorem isHenningsAlgorithmValue_unknot_neg_one
    (hv : Hopf.IsRibbonElement k (∑ j, s j ⊗ₜ[k] t j) v)
    (hG : (G : H) = Hopf.balancingElement k (∑ j, s j ⊗ₜ[k] t j) v)
    (hlam : Hopf.IsRightIntegralOn k lam)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL : L.toLink.IsotopicB Knot.unknot.toSphere) (hf : L.framing 0 = -1) :
    IsHenningsAlgorithmValue lam G s t v L (lam (Ring.inverse v)) := by
  have hiso : Knot.unknot.IsotopicB Knot.curl.mirror := by
    have h := Knot.curl_isotopic_unknot.mirror
    rw [Knot.mirror_unknot_eq] at h
    exact h.symm
  refine ⟨hv, hG, hlam, Knot.curl.mirror, Knot.curlDiagram.mirror, fun _ => 0, 1,
    fun _ => false, fun _ => 0, fun _ => [(0, false, 1), (0, true, -1)], hL.trans hiso.toSphere,
    (PlaneDiagram.isProjectionOf_ofLink Knot.curl _ _ _).mirror, fun i => ?_,
    Hennings.isRotationalGaussCode_figureEight_mirror Knot.curlDiagram.mirror
      (Knot.curlDiagram_apply 0) (fun h => h.2 Knot.curlDiagram_isOver_pi_div_two), ?_⟩
  · obtain rfl := Subsingleton.elim 0 i
    rw [PlaneDiagram.selfWrithe_mirror_curlDiagram Knot.curlDiagram.mirror
      (Knot.curlDiagram_apply 0) (fun h => h.2 Knot.curlDiagram_isOver_pi_div_two), hf]
  · rw [Hennings.bracket_curl_neg G lam s t hv hG rfl]

/-- Property. Isotopic framed links with the same framings have the same values. -/
theorem IsHenningsAlgorithmValue.of_isotopic {n : ℕ}
    {L L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : k}
    (h : IsHenningsAlgorithmValue lam G s t v L T) (hiso : L'.toLink.IsotopicB L.toLink)
    (hfr : L'.framing = L.framing) : IsHenningsAlgorithmValue lam G s t v L' T := by
  obtain ⟨hv, hG, hlam, K, D, b, m, pos, W, code, hK, hD, hDfr, hcode, rfl⟩ := h
  exact ⟨hv, hG, hlam, K, D, b, m, pos, W, code, hiso.trans hK, hD,
    fun i => by rw [hfr, hDfr], hcode, rfl⟩

/-- Property. Only the tensor `∑ j, s j ⊗ t j` matters, not the way it is written. -/
theorem IsHenningsAlgorithmValue.of_sum_tmul_eq {ι' : Type*} [Fintype ι'] {s' t' : ι' → H}
    {n : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : k}
    (h : IsHenningsAlgorithmValue lam G s t v L T)
    (hst : ∑ j, s j ⊗ₜ[k] t j = ∑ j, s' j ⊗ₜ[k] t' j) :
    IsHenningsAlgorithmValue lam G s' t' v L T := by
  obtain ⟨hv, hG, hlam, K, D, b, m, pos, W, code, hK, hD, hDfr, hcode, rfl⟩ := h
  exact ⟨hst ▸ hv, hst ▸ hG, hlam, K, D, b, m, pos, W, code, hK, hD, hDfr, hcode,
    hcode.bracket_eq_of_sum_tmul_eq lam G hst⟩

/-- Property: base points. In a finite-dimensional unimodular Hopf algebra all rotational Gauss
codes of a plane diagram of `L` with the framing of `L` give one value, whatever the base points and
the numbering of the crossings. -/
theorem isHenningsAlgorithmValue_and_bracket_eq [Module.Finite k H] (hu : Hopf.IsUnimodular k H)
    (hv : Hopf.IsRibbonElement k (∑ j, s j ⊗ₜ[k] t j) v)
    (hG : (G : H) = Hopf.balancingElement k (∑ j, s j ⊗ₜ[k] t j) v)
    (hlam : Hopf.IsRightIntegralOn k lam) {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {D : PlaneDiagram n} (hK : L.toLink.IsotopicB K.toSphere) (hD : D.IsProjectionOf K)
    (hf : ∀ i, D.selfWrithe i = L.framing i) {b b' : Fin n → ℝ} {m m' : ℕ} {pos : Fin m → Bool}
    {pos' : Fin m' → Bool} {W W' : Fin n → ℤ} {code : Fin n → List (Fin m × Bool × ℤ)}
    {code' : Fin n → List (Fin m' × Bool × ℤ)}
    (hc : Hennings.IsRotationalGaussCode D b pos W code)
    (hc' : Hennings.IsRotationalGaussCode D b' pos' W' code') :
    IsHenningsAlgorithmValue lam G s t v L (Hennings.bracket lam G s t pos W code) ∧
      Hennings.bracket lam G s t pos' W' code' = Hennings.bracket lam G s t pos W code :=
  ⟨⟨hv, hG, hlam, K, D, b, m, pos, W, code, hK, hD, hf, hc, rfl⟩,
    (hc.bracket_eq (hG ▸ hv.isPivotalElem_balancingElement) (hlam.mul_comm hu) hc').symm⟩

/-- Property: disjoint unions. If `T` is a value of `L` and `T'` one of `L'`, then `T T'` is a value
of a framed link whose first components form `L` and whose others form `L'`, up to isotopy, and
which has a diagram where the two parts do not meet. -/
theorem IsHenningsAlgorithmValue.exists_mul {n n' : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n'} {T T' : k}
    (h : IsHenningsAlgorithmValue lam G s t v L T)
    (h' : IsHenningsAlgorithmValue lam G s t v L' T') :
    ∃ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + n')) (D : PlaneDiagram (n + n')),
      D.IsProjectionOf K ∧ (∀ i j x y, D (Fin.castAdd n' i) x ≠ D (Fin.natAdd n j) y) ∧
      L.toLink.IsotopicB (K.sublink (Fin.castAddEmb n')).toSphere ∧
      L'.toLink.IsotopicB (K.sublink (Fin.natAddEmb n)).toSphere ∧
      IsHenningsAlgorithmValue lam G s t v ⟨K.toSphere, Fin.append L.framing L'.framing⟩
        (T * T') := by
  obtain ⟨hv, hG, hlam, K, E, b, m, pos, W, code, hK, hE, hf, hc, rfl⟩ := h
  obtain ⟨-, -, -, K', E', b', m', pos', W', code', hK', hE', hf', hc', rfl⟩ := h'
  obtain ⟨J, D, w, hD, hJ, hJ', hl, hr, ho, ho', hd⟩ := hE.exists_beside hE'
  refine ⟨J, D, hD, fun i j x y => by rw [hl, hr]; exact hd i j x y, hK.trans hJ.toSphere,
    hK'.trans hJ'.toSphere, hv, hG, hlam, J, D, _, _, _, _, _, Knot.Link.IsotopicB.refl _, hD,
    fun i => ?_, hc.append hl hr ho ho' hd hc', (Hennings.bracket_append ..).symm⟩
  show D.selfWrithe i = Fin.append L.framing L'.framing i
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.append_left, ← hf]
    exact PlaneDiagram.selfWrithe_of_inside (w := 0) (Fin.castAdd_injective n n')
      (fun i t => by rw [hl, add_zero]) ho i
  | right i =>
    rw [Fin.append_right, ← hf']
    exact PlaneDiagram.selfWrithe_of_inside (Fin.natAdd_injective n' n) hr ho' i

end General

section Field

variable {k : Type*} [Field k]

/-- Example and uniqueness. For the ground field with `R = 1 ⊗ 1`, `v = 1`, `G = 1` and the
integral `c · id`, with `c` possibly zero, a framed unknot of framing `0` has the value `c` and
no other. -/
theorem isHenningsAlgorithmValue_field_unknot_iff (c : k)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL : L.toLink.IsotopicB Knot.unknot.toSphere) (hf : L.framing 0 = 0) (T : k) :
    IsHenningsAlgorithmValue (c • (LinearMap.id : k →ₗ[k] k)) 1 (fun _ : Fin 1 => (1 : k))
      (fun _ => 1) 1 L T ↔ T = c := by
  constructor
  · rintro ⟨-, -, -, K, D, b, m, pos, W, code, -, -, -, -, rfl⟩
    rw [Hennings.bracket_one]
    simp
  · rintro rfl
    simpa using isHenningsAlgorithmValue_unknot_zero (Hennings.isRibbonElement_field k)
      (by rw [Hennings.balancingElement_field]; rfl) (Hennings.isRightIntegralOn_smul_id k T) L hL hf

/-- Non-example. Without the balancing element there is no value: in characteristic not two,
`-1` in place of `G = 1` gives none, on any framed link. -/
theorem not_isHenningsAlgorithmValue_field_neg_one [NeZero (2 : k)] {c : k} {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (T : k) :
    ¬ IsHenningsAlgorithmValue (c • (LinearMap.id : k →ₗ[k] k)) (-1) (fun _ : Fin 1 => (1 : k))
      (fun _ => 1) 1 L T := fun h => by
  have h1 := h.2.1
  rw [Hennings.balancingElement_field] at h1
  have h3 : (-1 : k) = 1 := by simpa using h1
  exact NeZero.ne (2 : k) (by linear_combination -h3)

/-- Non-example. The ribbon element is demanded: `2` in place of `v = 1` gives no value. -/
theorem not_isHenningsAlgorithmValue_field_two {c : k} {G : kˣ} {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (T : k) :
    ¬ IsHenningsAlgorithmValue (c • (LinearMap.id : k →ₗ[k] k)) G (fun _ : Fin 1 => (1 : k))
      (fun _ => 1) 2 L T := fun h => by
  have h2 : (2 : k) = 1 := by simpa using h.1.counit_eq
  exact one_ne_zero (by linear_combination h2 : (1 : k) = 0)

end Field

/-- Non-example. The form must be a right integral: for Sweedler's Hopf algebra with the
R-matrix `R_a` the counit, which is none, gives no value on any framed link. -/
theorem not_isHenningsAlgorithmValue_sweedler_counit {k : Type*} [Field k] {h : k} (a : k)
    (G : (Hopf.Sweedler k)ˣ) (v : Hopf.Sweedler k) {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (T : k) :
    ¬ IsHenningsAlgorithmValue (Coalgebra.counit (R := k) (A := Hopf.Sweedler k)) G
      (fun j => h • Hopf.Sweedler.rLegFst a j) Hopf.Sweedler.rLegSnd v L T := fun hT => by
  have h1 := hT.2.2.1 Hopf.Sweedler.g
  have h2 := congrArg (TensorProduct.lid k (Hopf.Sweedler k)) (Coalgebra.rTensor_counit_comul
    (R := k) (Hopf.Sweedler.g : Hopf.Sweedler k))
  rw [h1] at h2
  simp at h2
  simpa using congrArg Hopf.Sweedler.coeffGLin h2

open scoped TensorProduct in
/-- Example, of infinite dimension. In the group algebra of an infinite cyclic group, with
`R = 1 ⊗ 1`, `v = 1`, `G = 1` and the integral that reads the coefficient of the unit, the unknot
with framing `0` has the value `1`, though it has no normalised value, which asks for finite
dimension. -/
theorem isHenningsAlgorithmValue_groupAlgebra_int {k : Type*} [Field k] :
    IsHenningsAlgorithmValue (Hopf.coeffOne k (Multiplicative ℤ)) 1
        (fun _ : Fin 1 => (1 : MonoidAlgebra k (Multiplicative ℤ))) (fun _ => 1) 1
        (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
          Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) 1 ∧
      ¬ Module.Finite k (MonoidAlgebra k (Multiplicative ℤ)) := by
  have hR : (∑ _j : Fin 1, (1 : MonoidAlgebra k (Multiplicative ℤ)) ⊗ₜ[k]
      (1 : MonoidAlgebra k (Multiplicative ℤ))) = 1 := by
    simp [Algebra.TensorProduct.one_def]
  have hU : Hopf.IsUniversalRMatrix k
      (1 : MonoidAlgebra k (Multiplicative ℤ) ⊗[k] MonoidAlgebra k (Multiplicative ℤ)) :=
    Hopf.isUniversalRMatrix_one_iff.2 fun x => by
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => simp [ha, hb]
      | single g c =>
        have h : (MonoidAlgebra.single g c : MonoidAlgebra k (Multiplicative ℤ)) =
            c • MonoidAlgebra.single g 1 := by simp
        rw [h, map_smul, map_smul]
        simp
  have hv : Hopf.IsRibbonElement k (∑ _j : Fin 1, (1 : MonoidAlgebra k (Multiplicative ℤ)) ⊗ₜ[k]
      (1 : MonoidAlgebra k (Multiplicative ℤ))) 1 := by
    rw [hR]
    exact Hopf.isRibbonElement_one_iff.2 ⟨hU, by simp [Hopf.comm_one]⟩
  have hG : ((1 : (MonoidAlgebra k (Multiplicative ℤ))ˣ) : MonoidAlgebra k (Multiplicative ℤ)) =
      Hopf.balancingElement k (∑ _j : Fin 1, (1 : MonoidAlgebra k (Multiplicative ℤ)) ⊗ₜ[k]
        (1 : MonoidAlgebra k (Multiplicative ℤ))) 1 := by
    rw [hR, Hopf.balancingElement, Ring.inverse_one, mul_one, Hopf.drinfeldElement,
      Algebra.TensorProduct.one_def]
    simp
  refine ⟨?_, fun hf => ?_⟩
  · have h := isHenningsAlgorithmValue_unknot_zero (lam := Hopf.coeffOne k (Multiplicative ℤ)) hv hG
      Hopf.isRightIntegralOn_coeffOne
      (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (Knot.Link.IsotopicB.refl _) rfl
    simpa [Hopf.coeffOne, MonoidAlgebra.one_def] using h
  · have := (MonoidAlgebra.basis (Multiplicative ℤ) k).linearIndependent.finite
    exact not_finite (Multiplicative ℤ)

/-! ### Links with crossings between the components -/

section Toric

variable {𝕜 : Type*} [Field 𝕜] [Invertible (2 : 𝕜)]

/-- Uniqueness, for framed links with any number of components. In the double of the group of
order two, the group algebra of `ℤ/2 × ℤ/2` with generators `a`, `b`, the R-matrix
`½ (1 ⊗ 1 + 1 ⊗ b + a ⊗ 1 - a ⊗ b)` and `v = ½ (1 + b + a - b a)`, and for the coefficient of the
unit as integral, a framed link with `n` components and linking matrix `A` has no value but
`4⁻ⁿ ∑ (-1) ^ (∑ Aᵢⱼ)`: the outer sum is over all pairs `e`, `d` of sets of components, the inner
one over `i` in `e` and `j` in `d`. So the value depends neither on the diagram nor on the base
points. -/
theorem IsHenningsAlgorithmValue.eq_of_toric {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : 𝕜}
    (h : IsHenningsAlgorithmValue (Hopf.coeffOne 𝕜 (ℤˣ × ℤˣ)) 1 (Hennings.toricLeft 𝕜)
      (Hennings.toricRight 𝕜) (Hennings.toricRibbon 𝕜) L T) :
    T = (⅟2 * ⅟2) ^ n * ∑ e : Fin n → Bool, ∑ d : Fin n → Bool, ∏ i, ∏ j,
      if e i ∧ d j ∧ Odd (L.toLink.linkingMatrix L.framing i j) then (-1 : 𝕜) else 1 := by
  obtain ⟨-, -, -, K, D, b, m, pos, W, code, hiso, hproj, hfr, hread, rfl⟩ := h
  rw [hread.bracket_toric (𝕜 := 𝕜) hproj]
  refine congrArg₂ (· * ·) rfl ?_
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => ?_
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, Knot.Link.linkingMatrix_apply_self, hfr]
  · rw [if_neg hij, Knot.Link.linkingMatrix_apply_of_ne _ _ hij,
      Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere hiso]

/-- Value. In the double of the group of order two the Hopf link with both framings `0` has the
value `¼` and no other. -/
theorem isHenningsAlgorithmValue_toric_hopfLink_iff
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (hL : L.toLink.IsotopicB Knot.hopfLink.toSphere) (hf : ∀ i, L.framing i = 0) (T : 𝕜) :
    IsHenningsAlgorithmValue (Hopf.coeffOne 𝕜 (ℤˣ × ℤˣ)) 1 (Hennings.toricLeft 𝕜)
      (Hennings.toricRight 𝕜) (Hennings.toricRibbon 𝕜) L T ↔ T = ⅟2 * ⅟2 := by
  have hl : L.toLink.sphereLinkingNumber 0 1 = -1 := by
    rw [Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere hL,
      Knot.Link.linkingNumber_hopfLink (by decide)]
  have h01 : L.toLink.linkingMatrix L.framing 0 1 = -1 := by
    rw [Knot.Link.linkingMatrix_apply_of_ne _ _ (by decide), hl]
  have h10 : L.toLink.linkingMatrix L.framing 1 0 = -1 := by
    rw [Knot.Link.linkingMatrix_apply_of_ne _ _ (by decide),
      Knot.Link.sphereLinkingNumber_symm, hl]
  have huniv : (Finset.univ : Finset (Fin 2 → Bool)) =
      {![false, false], ![false, true], ![true, false], ![true, true]} := by decide
  have h2 : (2 : 𝕜) ≠ 0 := (isUnit_of_invertible (2 : 𝕜)).ne_zero
  have key : ∀ {T : 𝕜}, IsHenningsAlgorithmValue (Hopf.coeffOne 𝕜 (ℤˣ × ℤˣ)) 1
      (Hennings.toricLeft 𝕜) (Hennings.toricRight 𝕜) (Hennings.toricRibbon 𝕜) L T →
      T = ⅟2 * ⅟2 := fun h => by
    rw [h.eq_of_toric, huniv]
    simp [Fin.prod_univ_two, hf, h01, h10, invOf_eq_inv]
    field_simp
    norm_num
  refine ⟨key, ?_⟩
  rintro rfl
  obtain ⟨-, -, T, hT, -⟩ := (isLinkValue_iff_exists_isHenningsAlgorithmValue L _).1
    ((Hennings.isLinkValue_toric_hopfLink_iff L hL hf (1 : 𝕜)).2 rfl)
  exact key hT ▸ hT

end Toric

/-- Value, in a Hopf algebra that is neither commutative nor cocommutative nor semisimple. For
Nichols' Hopf algebra `E(2)` with the R-matrix `R_s`, `s ≠ 0`, the ribbon element `1 - s xy`, the
balancing element `c` and the coordinate along `xy` as integral, the Hopf link with both framings
`0` has the value `-s²`. -/
theorem isHenningsAlgorithmValue_nicholsTwo_hopfLink {k : Type*} [Field k] {h s : k}
    (hh : 2 * h = 1) (hs : s ≠ 0)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (hL : L.toLink.IsotopicB Knot.hopfLink.toSphere) (hf : ∀ i, L.framing i = 0) :
    IsHenningsAlgorithmValue (Hopf.NicholsTwo.coeffXYLin : Hopf.NicholsTwo k →ₗ[k] k)
      Hopf.NicholsTwo.cUnit (fun j => h • Hopf.NicholsTwo.rLegFst s j) Hopf.NicholsTwo.rLegSnd
      (1 - s • Hopf.NicholsTwo.xy) L (-s ^ 2) := by
  have hinv : Ring.inverse ((1 : Hopf.NicholsTwo k) - s • Hopf.NicholsTwo.xy) =
      1 + s • Hopf.NicholsTwo.xy :=
    Ring.inverse_unit (⟨1 - s • Hopf.NicholsTwo.xy, 1 + s • Hopf.NicholsTwo.xy,
      by rw [Hopf.NicholsTwo.one_sub_smul_xy_mul, Hopf.NicholsTwo.one_add_smul_xy_mul_one_sub],
      Hopf.NicholsTwo.one_add_smul_xy_mul_one_sub s⟩ : (Hopf.NicholsTwo k)ˣ)
  have hl : L.toLink.sphereLinkingNumber 0 1 = -1 := by
    rw [Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere hL,
      Knot.Link.linkingNumber_hopfLink (by decide)]
  obtain ⟨hp, hn⟩ := Hennings.posInertia_negInertia_linkingMatrix_fin_two L hf (by rw [hl]; decide)
  obtain ⟨-, -, T, hT, h1⟩ := (isLinkValue_iff_exists_isHenningsAlgorithmValue L _).1
    (Hennings.isLinkValue_nicholsTwo_hopfLink hh hs L hL hf)
  have e : T = -s ^ 2 := by
    rw [hp, hn, hinv] at h1
    simp only [map_sub, map_add, map_smul, Hopf.NicholsTwo.coeffXYLin_apply] at h1
    simp at h1
    field_simp at h1
    linear_combination h1
  exact e ▸ hT

end Export
