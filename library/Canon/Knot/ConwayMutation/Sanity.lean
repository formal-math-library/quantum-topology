/-
Tests of Conway mutation of links.
-/
import Canon.Knot.ConwayMutation
import Canon.Knot.JonesPolynomial
import Canon.Lemmas.Diagram.KinkedUnlink
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Khovanov.HomologyEuler
import Canon.Lemmas.Khovanov.Mutation.Mutant
import Canon.Lemmas.Khovanov.Mutation.TurnedPairHomology
import Canon.Lemmas.Knot.ConwayKnotMutant
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.LinkPoly.HomflyExistence
import Canon.Lemmas.LinkPoly.HomflyUnique
import Canon.Lemmas.LinkPoly.Mutation.Homfly
import Canon.Lemmas.LinkPoly.Mutation.Mutant
import Canon.Lemmas.LinkPoly.SkeinModels
import Canon.Lemmas.Knot.MutationModel
import Canon.Lemmas.Knot.PositiveDiagrams
import Canon.Lemmas.Knot.TwistKnotJones
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Tests of Conway mutation

* The values of the half turns and the four points.
* General laws: a link meets the sphere in exactly four points; mutation is symmetric; the outer
  orientation is fixed; a link without components has no mutant; isotopic links have the same
  mutants; the coordinates may be changed by symmetries of the four points.
* Examples: a three-component link with two strands and a circle in the ball, turned to a link
  with the same outside; the wrong links are refuted.
* Mutation is determined by the link, the ball and the axis; the coordinates are an open embedding
  with differentiable inverse; both links meet all spheres near that of the ball in four points.
* Knots: mutants have the same Jones polynomial; the left trefoil is no mutant of the unknot; the Conway knot and the Kinoshita–Terasaka knot are mutants, by a turn about an axis in
  the plane of the four points.
-/

noncomputable section

namespace Knot

namespace ConwayMutationTests

open scoped Manifold ContDiff
open Metric

theorem halfTurn_zero (a b c : ℝ) : halfTurn 0 !₂[a, b, c] = !₂[a, -b, -c] := by
  ext k; fin_cases k <;> simp [halfTurn]

theorem halfTurn_one (a b c : ℝ) : halfTurn 1 !₂[a, b, c] = !₂[-a, b, -c] := by
  ext k; fin_cases k <;> simp [halfTurn]

theorem halfTurn_two (a b c : ℝ) : halfTurn 2 !₂[a, b, c] = !₂[-a, -b, c] := by
  ext k; fin_cases k <;> simp [halfTurn]

theorem halfTurn_halfTurn (a : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    halfTurn a (halfTurn a x) = x := by
  ext k; by_cases h : k = a <;> simp [halfTurn, h]

theorem norm_halfTurn (a : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : ‖halfTurn a x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : k = a <;> simp [halfTurn, h]

theorem halfTurn_smul (a : Fin 3) (r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    halfTurn a (r • x) = r • halfTurn a x := by
  ext k; by_cases h : k = a <;> simp [halfTurn, h]

/-- The four points are `(±1/√2, ±1/√2, 0)`. -/
theorem mutationPoints_eq : mutationPoints =
    {!₂[(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0], !₂[(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹, 0],
      !₂[-(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0], !₂[-(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹, 0]} := by
  have hs : (0 : ℝ) ≤ (Real.sqrt 2)⁻¹ := by positivity
  have key : ∀ (x : EuclideanSpace ℝ (Fin 3)) (a b : ℝ),
      x 0 = a → x 1 = b → x 2 = 0 → x = !₂[a, b, 0] := fun x a b h0 h1 h2 => by
    ext k; fin_cases k <;> simp [h0, h1, h2]
  ext x
  simp only [mutationPoints, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, abs_eq hs]
  constructor
  · rintro ⟨h0 | h0, h1 | h1, h2⟩
    · exact Or.inl (key x _ _ h0 h1 h2)
    · exact Or.inr (Or.inl (key x _ _ h0 h1 h2))
    · exact Or.inr (Or.inr (Or.inl (key x _ _ h0 h1 h2)))
    · exact Or.inr (Or.inr (Or.inr (key x _ _ h0 h1 h2)))
  · rintro (rfl | rfl | rfl | rfl) <;> simp

/-- A half turn permutes the four points. -/
theorem halfTurn_mem_mutationPoints (a : Fin 3) {p : EuclideanSpace ℝ (Fin 3)}
    (h : p ∈ mutationPoints) : halfTurn a p ∈ mutationPoints := by
  obtain ⟨h0, h1, h2⟩ := h
  fin_cases a <;> exact ⟨by simpa [halfTurn] using h0, by simpa [halfTurn] using h1,
    by simpa [halfTurn] using h2⟩

theorem norm_of_mem_mutationPoints {p : EuclideanSpace ℝ (Fin 3)} (h : p ∈ mutationPoints) :
    ‖p‖ = 1 := by
  obtain ⟨h0, h1, h2⟩ := h
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, h0, h1, h2]
  simp [inv_pow]
  norm_num

theorem firstPoint_mem :
    (!₂[(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0] : EuclideanSpace ℝ (Fin 3)) ∈ mutationPoints := by
  rw [mutationPoints_eq]; exact Or.inl rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L L' : Link (𝓡 3) M n} {φ : EuclideanSpace ℝ (Fin 3) → M} {a : Fin 3}

/-- A link meets the boundary of the ball in exactly the four points. -/
theorem carrier_inter_sphere (h : L.IsMutationAlong L' φ a) :
    L.carrier ∩ φ '' sphere 0 1 = φ '' mutationPoints := by
  obtain ⟨δ, hδ, hrad⟩ := h.radial
  ext q
  constructor
  · rintro ⟨hq, x, hx, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hx
    obtain ⟨p, hp, hxp⟩ := (hrad x (by simp [hx, hδ])).1 hq
    exact ⟨p, hp, by rw [hxp, hx, one_smul]⟩
  · rintro ⟨p, hp, rfl⟩
    have hn := norm_of_mem_mutationPoints hp
    exact ⟨(hrad p (by simp [hn, hδ])).2 ⟨p, hp, by simp [hn]⟩,
      p, mem_sphere_zero_iff_norm.2 hn, rfl⟩

/-- The link crosses the sphere along the rays: it contains a short radial segment on both sides
of each of the four points. -/
theorem eventually_mem_carrier_ray (h : L.IsMutationAlong L' φ a)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ mutationPoints) :
    ∀ᶠ r in nhds (1 : ℝ), φ (r • p) ∈ L.carrier := by
  obtain ⟨δ, hδ, hrad⟩ := h.radial
  filter_upwards [ball_mem_nhds (1 : ℝ) (lt_min hδ one_pos)] with r hr
  rw [mem_ball, Real.dist_eq] at hr
  have h1 := hr.trans_le (min_le_left δ 1)
  have h0 : 0 < r := by linarith [(abs_lt.1 (hr.trans_le (min_le_right δ 1))).1]
  have hn : ‖r • p‖ = r := by
    rw [norm_smul, norm_of_mem_mutationPoints hp, Real.norm_eq_abs, abs_of_pos h0, mul_one]
  exact (hrad _ (by rwa [hn])).2 ⟨p, hp, by rw [hn]⟩

/-- A mutation along any coordinates about any of the three axes gives a mutant. -/
theorem isMutant_of_isMutationAlong (h : L.IsMutationAlong L' φ a) : L.IsMutant L' :=
  ⟨L, L', φ, a, Link.IsotopicB.refl _, h, Link.IsotopicB.refl _⟩

/-- A link without components has no mutant. -/
theorem not_isMutant_of_no_components (L L' : Link (𝓡 3) M 0) : ¬ L.IsMutant L' := by
  rintro ⟨L₁, L₁', φ, a, -, h, -⟩
  have : φ !₂[(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0] ∈ L₁.carrier ∩ φ '' sphere 0 1 := by
    rw [carrier_inter_sphere h]
    exact ⟨_, firstPoint_mem, rfl⟩
  simpa [Link.carrier] using this.1

/-- The orientation outside the ball is that of the link, so the reverse of a mutation is none
about any axis. -/
theorem not_isMutationAlong_reverse (h : L.IsMutationAlong L' φ a) (b : Fin 3) :
    ¬ L.IsMutationAlong L'.reverse φ b := by
  intro hb
  have hp := firstPoint_mem
  set p : EuclideanSpace ℝ (Fin 3) := !₂[(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0]
  have hn := norm_of_mem_mutationPoints hp
  have hout : φ p ∉ φ '' ball 0 1 := by
    rintro ⟨x, hx, he⟩
    rw [h.injective he, mem_ball_zero_iff, hn] at hx
    exact lt_irrefl _ hx
  have hm : φ p ∈ L.carrier ∩ φ '' sphere 0 1 := by
    rw [carrier_inter_sphere h]; exact ⟨p, hp, rfl⟩
  obtain ⟨i, t, hit⟩ : ∃ i t, L i t = φ p := by simpa [Link.carrier] using hm.1
  obtain ⟨j, s, hjs⟩ : ∃ j s, L' j s = φ p := by
    simpa [Link.carrier] using (h.carrier_outside _ hout).2 hm.1
  obtain ⟨c, hc, hv⟩ := h.direction_outside i t j s (hjs.trans hit.symm) (hit ▸ hout)
  have hrev : L'.reverse j (-s) = L i t := by
    show L' j (Link.flip true (-s)) = L i t
    rw [Link.flip_true, neg_neg, hjs, hit]
  obtain ⟨d, hd, hw⟩ := hb.direction_outside i t j (-s) hrev (hit ▸ hout)
  have hneg : L'.reverse.velocity j (-s) = -L'.velocity j s := by
    have hf : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => -u) (-s)
        (-ContinuousLinearMap.id ℝ ℝ) :=
      (hasFDerivAt_id (-s)).neg.hasMFDerivAt
    have hg : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (L' j) s (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L' j) s) :=
      ((L'.contMDiff j).mdifferentiableAt (by simp)).hasMFDerivAt
    have hg' : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (L' j) (-(-s)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L' j) s) := by
      rw [neg_neg]; exact hg
    have hh := HasMFDerivAt.comp (-s) hg' hf
    show (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L' j ∘ fun u : ℝ => -u) (-s)) (1 : ℝ) = _
    rw [hh.mfderiv]
    exact map_neg (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L' j) s) (1 : ℝ)
  have hL : L.velocity i t ≠ 0 := fun h0 => L.mfderiv_ne_zero i t
    (ContinuousLinearMap.ext_ring h0)
  rw [hneg, hv, ← neg_smul] at hw
  linarith [smul_left_injective ℝ hL hw]

/-- The coordinates are local diffeomorphisms: their differential is everywhere bijective. -/
theorem bijective_mfderiv (h : L.IsMutationAlong L' φ a) (x : EuclideanSpace ℝ (Fin 3)) :
    Function.Bijective (mfderiv (𝓡 3) (𝓡 3) φ x :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
  by
    refine ⟨h.mfderiv_injective x, ?_⟩
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 3) (𝓡 3) φ x
    exact LinearMap.surjective_of_injective (f := D.toLinearMap) (h.mfderiv_injective x)

/-- Mutation is symmetric: a half turn is its own inverse. -/
theorem isMutationAlong_symm (h : L.IsMutationAlong L' φ a) : L'.IsMutationAlong L φ a := by
  obtain ⟨δ, hδ, hrad⟩ := h.radial
  obtain ⟨ε, hε⟩ := h.direction_inside
  refine ⟨h.contMDiff, h.injective, h.mfderiv_injective, ⟨δ, hδ, fun x hx => ?_⟩,
    fun q hq => (h.carrier_outside q hq).symm, fun x hx => ?_, fun i t j s he hout => ?_,
    ⟨ε, fun x hx i t j s w hit hjs hw => ?_⟩⟩
  · rcases lt_or_ge ‖x‖ 1 with hlt | hge
    · have h1 := h.carrier_inside (halfTurn a x)
        (by simp [norm_halfTurn, hlt.le])
      rw [halfTurn_halfTurn] at h1
      rw [h1, hrad _ (by rwa [norm_halfTurn]), norm_halfTurn]
      constructor <;> rintro ⟨p, hp, hxp⟩
      · refine ⟨halfTurn a p, halfTurn_mem_mutationPoints a hp, ?_⟩
        rw [← halfTurn_smul, ← hxp, halfTurn_halfTurn]
      · refine ⟨halfTurn a p, halfTurn_mem_mutationPoints a hp, ?_⟩
        rw [← halfTurn_smul, ← hxp]
    · rw [h.carrier_outside, hrad x hx]
      rintro ⟨y, hy, he⟩
      rw [h.injective he, mem_ball_zero_iff] at hy
      linarith
  · have h1 := h.carrier_inside (halfTurn a x)
      (by simpa [mem_closedBall_zero_iff, norm_halfTurn] using hx)
    rw [halfTurn_halfTurn] at h1
    exact h1.symm
  · obtain ⟨c, hc, hv⟩ := h.direction_outside j s i t he.symm (by rwa [he])
    exact ⟨c⁻¹, inv_pos.2 hc, by rw [hv, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]⟩
  · let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 3) (𝓡 3) φ (halfTurn a x)
    let Dx : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 3) (𝓡 3) φ x
    obtain ⟨u, hu⟩ := LinearMap.surjective_of_injective (f := D.toLinearMap)
      (h.mfderiv_injective (halfTurn a x)) (L.velocity j s)
    obtain ⟨c, hc, hv⟩ := hε (halfTurn a x)
      (by simpa [norm_halfTurn] using hx) j s i t u hjs (by rwa [halfTurn_halfTurn]) hu
    refine ⟨c⁻¹, inv_pos.2 hc, ?_⟩
    have hsq : ((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
    have hG : ∀ y, y = x → (mfderiv (𝓡 3) (𝓡 3) φ y :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) = Dx := by
      rintro y rfl; rfl
    have hv' : L'.velocity i t = (((ε : ℤ) : ℝ) * c) • Dx (halfTurn a u) :=
      hv.trans (congrArg _ (DFunLike.congr_fun (hG _ (halfTurn_halfTurn a x)) _))
    have hwu : w = (((ε : ℤ) : ℝ) * c) • halfTurn a u := by
      refine h.mfderiv_injective x (show Dx w = Dx _ from ?_)
      rw [map_smul, ← hv']
      exact hw
    show (L.velocity j s : EuclideanSpace ℝ (Fin 3)) =
      @HSMul.hSMul ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) instHSMul
        (((ε : ℤ) : ℝ) * c⁻¹) (D (halfTurn a w))
    rw [hwu, halfTurn_smul, halfTurn_halfTurn, map_smul, smul_smul,
      show ((ε : ℤ) : ℝ) * c⁻¹ * (((ε : ℤ) : ℝ) * c) =
        ((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ) * (c⁻¹ * c) by ring, hsq, inv_mul_cancel₀ hc.ne', mul_one,
      one_smul]
    exact hu.symm

/-- The three half turns and the identity form a group with two generators. -/
theorem halfTurn_comp {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x : EuclideanSpace ℝ (Fin 3)) : halfTurn b (halfTurn a x) = halfTurn c x := by
  ext k
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at hab hac hbc <;>
    fin_cases k <;> simp [halfTurn]

/-- Two mutations in the same ball about different axes make the mutation about the third axis. -/
theorem isMutationAlong_trans {L'' : Link (𝓡 3) M n} {b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (h : L.IsMutationAlong L' φ a) (h' : L'.IsMutationAlong L'' φ b) :
    L.IsMutationAlong L'' φ c := by
  obtain ⟨ε, hε⟩ := h.direction_inside
  obtain ⟨ε', hε'⟩ := h'.direction_inside
  have hcomp := fun x => halfTurn_comp hab hac hbc x
  refine ⟨h.contMDiff, h.injective, h.mfderiv_injective, h.radial,
    fun q hq => (h'.carrier_outside q hq).trans (h.carrier_outside q hq), fun x hx => ?_,
    fun i t k u e hq => ?_, ⟨ε' * ε, fun x hx i t k u w hi hk hw => ?_⟩⟩
  · rw [← hcomp x]
    exact (h'.carrier_inside (halfTurn a x) (by simpa [norm_halfTurn] using hx)).trans
      (h.carrier_inside x hx)
  · have hm : L i t ∈ L'.carrier := (h.carrier_outside _ hq).2 (Set.mem_iUnion.2 ⟨i, t, rfl⟩)
    obtain ⟨j, s, hs⟩ : ∃ j s, L' j s = L i t := by simpa [Link.carrier] using hm
    obtain ⟨d, hd, hv⟩ := h.direction_outside i t j s hs hq
    obtain ⟨d', hd', hv'⟩ := h'.direction_outside j s k u (e.trans hs.symm) (hs ▸ hq)
    exact ⟨d' * d, mul_pos hd' hd, by rw [hv', hv, smul_smul]⟩
  · have hm : φ (halfTurn a x) ∈ L'.carrier :=
      (h.carrier_inside x hx).2 (Set.mem_iUnion.2 ⟨i, t, hi⟩)
    obtain ⟨j, s, hs⟩ : ∃ j s, L' j s = φ (halfTurn a x) := by simpa [Link.carrier] using hm
    obtain ⟨d, hd, hv⟩ := hε x hx i t j s w hi hs hw
    let D : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      fun y => mfderiv (𝓡 3) (𝓡 3) φ y
    have hv₁ : D (halfTurn a x) ((((ε : ℤ) : ℝ) * d) • halfTurn a w) = L'.velocity j s :=
      (map_smul _ _ _).trans hv.symm
    obtain ⟨d', hd', hv'⟩ := hε' (halfTurn a x) (by simpa [norm_halfTurn] using hx) j s k u
      ((((ε : ℤ) : ℝ) * d) • halfTurn a w) hs (by rw [hk, hcomp]) hv₁
    refine ⟨d' * d, mul_pos hd' hd, ?_⟩
    have hv₂ : L''.velocity k u = (((ε' : ℤ) : ℝ) * d') •
        D (halfTurn b (halfTurn a x)) (halfTurn b ((((ε : ℤ) : ℝ) * d) • halfTurn a w)) := hv'
    rw [hcomp, halfTurn_smul, hcomp, map_smul, smul_smul] at hv₂
    refine hv₂.trans (congrArg (fun r : ℝ => r • D (halfTurn c x) (halfTurn c w)) ?_)
    push_cast
    ring

/-- The relation of mutants is symmetric. -/
theorem isMutant_symm (h : L.IsMutant L') : L'.IsMutant L := by
  obtain ⟨L₁, L₁', φ, a, h1, h2, h3⟩ := h
  exact ⟨L₁', L₁, φ, a, h3.symm, isMutationAlong_symm h2, h1.symm⟩

/-- Isotopic links have the same mutants, and a link isotopic to a mutant is one. -/
theorem isMutant_of_isotopicB {K K' : Link (𝓡 3) M n} (hK : K.IsotopicB L) (h : L.IsMutant L')
    (hK' : L'.IsotopicB K') : K.IsMutant K' := by
  obtain ⟨L₁, L₁', φ, a, h1, h2, h3⟩ := h
  exact ⟨L₁, L₁', φ, a, hK.trans h1, h2, h3.trans hK'⟩

/-- Coordinates may be changed by a linear isometry `Q` that preserves the four points, the axis
moving along: this contains the mirror in their plane and the exchange of the first two axes. -/
theorem isMutationAlong_comp_linearIsometry (h : L.IsMutationAlong L' φ a)
    (Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hQ : ∀ p, Q p ∈ mutationPoints ↔ p ∈ mutationPoints) (b : Fin 3)
    (hab : ∀ x, Q (halfTurn b x) = halfTurn a (Q x)) :
    L.IsMutationAlong L' (φ ∘ Q) b := by
  obtain ⟨δ, hδ, hrad⟩ := h.radial
  obtain ⟨ε, hε⟩ := h.direction_inside
  have hQc : ContMDiff (𝓡 3) (𝓡 3) ∞ Q := Q.toContinuousLinearEquiv.contDiff.contMDiff
  let G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    fun y => mfderiv (𝓡 3) (𝓡 3) φ y
  have hd : ∀ (x w : EuclideanSpace ℝ (Fin 3)),
      mfderiv (𝓡 3) (𝓡 3) (φ ∘ Q) x w = G (Q x) (Q w) := by
    intro x w
    have hg : MDifferentiableAt (𝓡 3) (𝓡 3) φ (Q x) := h.contMDiff.mdifferentiableAt (by simp)
    have hf : HasMFDerivAt (𝓡 3) (𝓡 3) Q x
        (Q.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
      (Q.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ]
        EuclideanSpace ℝ (Fin 3)).hasFDerivAt.hasMFDerivAt
    rw [(hg.hasMFDerivAt.comp x hf).mfderiv]
    rfl
  have hball : (φ ∘ Q) '' ball (0 : EuclideanSpace ℝ (Fin 3)) 1 = φ '' ball 0 1 := by
    rw [Set.image_comp, Q.image_ball, map_zero]
  refine ⟨h.contMDiff.comp hQc, h.injective.comp Q.injective, fun x v w hvw => ?_,
    ⟨δ, hδ, fun x hx => ?_⟩, fun q hq => h.carrier_outside q (hball ▸ hq), fun x hx => ?_,
    fun i t j s he hq => h.direction_outside i t j s he (hball ▸ hq),
    ⟨ε, fun x hx i t j s w hi hj hw => ?_⟩⟩
  · exact Q.injective (h.mfderiv_injective (Q x) ((hd x v).symm.trans (hvw.trans (hd x w))))
  · rw [Function.comp_apply, hrad (Q x) (by rwa [Q.norm_map]), Q.norm_map]
    constructor <;> rintro ⟨p, hp, hxp⟩
    · refine ⟨Q.symm p, (hQ _).1 (by simpa using hp), Q.injective ?_⟩
      rw [map_smul, Q.apply_symm_apply, hxp]
    · exact ⟨Q p, (hQ p).2 hp, by rw [← map_smul, ← hxp]⟩
  · rw [Function.comp_apply, Function.comp_apply, hab]
    exact h.carrier_inside (Q x) (by simpa [mem_closedBall_zero_iff] using hx)
  · obtain ⟨c, hc, hv⟩ := hε (Q x) (by simpa [mem_closedBall_zero_iff] using hx) i t j s (Q w) hi
      (by rw [hj, Function.comp_apply, hab]) ((hd x w).symm.trans hw)
    refine ⟨c, hc, hv.trans (congrArg _ ?_)⟩
    refine Eq.trans ?_ (hd _ _).symm
    rw [hab, hab]
    rfl

/-- Mutation is transversal: both links meet every sphere near that of the ball in four points,
which lie on the four radii. -/
theorem carrier_inter_sphere_near (h : L.IsMutationAlong L' φ a) :
    ∀ᶠ r in nhds (1 : ℝ), L.carrier ∩ φ '' sphere 0 r = φ '' ((r • ·) '' mutationPoints) ∧
      L'.carrier ∩ φ '' sphere 0 r = φ '' ((r • ·) '' mutationPoints) := by
  have key : ∀ {K K' : Link (𝓡 3) M n}, K.IsMutationAlong K' φ a →
      ∀ᶠ r in nhds (1 : ℝ), K.carrier ∩ φ '' sphere 0 r = φ '' ((r • ·) '' mutationPoints) := by
    intro K K' hK
    obtain ⟨δ, hδ, hrad⟩ := hK.radial
    filter_upwards [ball_mem_nhds (1 : ℝ) (lt_min hδ one_pos)] with r hr
    rw [mem_ball, Real.dist_eq] at hr
    have hd := hr.trans_le (min_le_left δ 1)
    have h0 : 0 < r := by linarith [(abs_lt.1 (hr.trans_le (min_le_right δ 1))).1]
    ext q
    constructor
    · rintro ⟨hq, x, hx, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hx
      obtain ⟨p, hp, hxp⟩ := (hrad x (by rwa [hx])).1 hq
      exact ⟨x, ⟨p, hp, by rw [hxp, hx]⟩, rfl⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      have hn : ‖r • p‖ = r := by
        rw [norm_smul, norm_of_mem_mutationPoints hp, Real.norm_eq_abs, abs_of_pos h0, mul_one]
      exact ⟨(hrad _ (by rwa [hn])).2 ⟨p, hp, by rw [hn]⟩,
        r • p, mem_sphere_zero_iff_norm.2 hn, rfl⟩
  filter_upwards [key h, key (isMutationAlong_symm h)] with r h₁ h₂
  exact ⟨h₁, h₂⟩

/-- The coordinates are an open embedding with a differentiable inverse. -/
theorem isOpen_range_and_mdifferentiable_invFun (h : L.IsMutationAlong L' φ a) :
    IsOpen (Set.range φ) ∧
      MDifferentiableOn (𝓡 3) (𝓡 3) (Function.invFun φ) (Set.range φ) := by
  have key : ∀ x, Filter.map φ (nhds x) = nhds (φ x) ∧
      MDifferentiableAt (𝓡 3) (𝓡 3) (Function.invFun φ) (φ x) := by
    intro x
    set c := chartAt (EuclideanSpace ℝ (Fin 3)) (φ x) with hc
    set f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := c ∘ φ with hf
    have hcd : ContDiffAt ℝ ∞ f x := by
      have h1 := (contMDiffAt_iff.1 (h.contMDiff x)).2
      simpa [hf, hc, Function.comp_def, chartAt_self_eq, contDiffWithinAt_univ] using h1
    have hder : fderiv ℝ f x = mfderiv (𝓡 3) (𝓡 3) φ x := by
      simp [mfderiv, h.contMDiff.mdifferentiableAt (x := x) (by simp), hf, hc, Function.comp_def,
        writtenInExtChartAt, chartAt_self_eq, fderivWithin_univ]
    let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap
        (hder ▸ bijective_mfderiv h x)).toContinuousLinearEquiv
    have hs : HasStrictFDerivAt f (e : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
        x := by
      have hse : (e : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ f x := by
        ext v
        rfl
      rw [hse]
      exact hcd.hasStrictFDerivAt (by simp)
    have hsrc : ∀ᶠ y in nhds x, φ y ∈ c.source :=
      h.contMDiff.continuous.continuousAt.preimage_mem_nhds
        (c.open_source.mem_nhds (mem_chart_source _ _))
    have hmap : Filter.map φ (nhds x) = nhds (φ x) := by
      rw [Filter.map_congr (f := nhds x) (m₁ := φ) (m₂ := c.symm ∘ f)
        (hsrc.mono fun y hy => (c.left_inv hy).symm), ← Filter.map_map, hs.map_nhds_eq_of_equiv]
      exact c.symm_map_nhds_eq (mem_chart_source _ _)
    have hinv : ∀ y, Function.invFun φ (φ y) = y := Function.leftInverse_invFun h.injective
    have hcont : ContinuousAt (Function.invFun φ) (φ x) := by
      show Filter.Tendsto _ _ _
      rw [hinv, ← hmap, Filter.tendsto_map'_iff]
      exact Filter.tendsto_id.congr fun y => (hinv y).symm
    refine ⟨hmap, mdifferentiableAt_iff _ _ |>.2 ⟨hcont, ?_⟩⟩
    have hdiff : DifferentiableAt ℝ (Function.invFun φ ∘ c.symm) (f x) := by
      refine hs.to_localInverse.differentiableAt.congr_of_eventuallyEq ?_
      rw [← hs.map_nhds_eq_of_equiv, Filter.EventuallyEq, Filter.eventually_map]
      filter_upwards [hsrc, hs.eventually_left_inverse] with y hy hy'
      show Function.invFun φ (c.symm (c (φ y))) = _
      rw [c.left_inv hy, hinv]
      exact hy'.symm
    simpa [writtenInExtChartAt, hf, hc, Function.comp_def, chartAt_self_eq, differentiableWithinAt_univ]
      using hdiff
  refine ⟨isOpen_iff_mem_nhds.2 ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    rw [← (key x).1]
    exact Filter.range_mem_map
  · rintro _ ⟨x, rfl⟩
    exact (key x).2.mdifferentiableWithinAt

/-- A link, a ball with its coordinates and an axis determine the mutant as an oriented link: two
mutations with these data have the same points and, at each of them, the same direction. -/
theorem mutation_unique {L'' : Link (𝓡 3) M n} (h : L.IsMutationAlong L' φ a)
    (h' : L.IsMutationAlong L'' φ a) :
    L'.carrier = L''.carrier ∧ ∀ j s k u, L' j s = L'' k u →
      ∃ c : ℝ, 0 < c ∧ L''.velocity k u = c • L'.velocity j s := by
  have hball : ∀ x, φ x ∈ φ '' ball 0 1 ↔ ‖x‖ < 1 := fun x => by
    rw [h.injective.mem_set_image, mem_ball_zero_iff]
  have hmem : ∀ {K : Link (𝓡 3) M n} {q : M}, q ∈ K.carrier ↔ ∃ i t, K i t = q := by
    intro K q
    simp [Link.carrier]
  have hcar : L'.carrier = L''.carrier := by
    ext q
    by_cases hq : q ∈ φ '' ball 0 1
    · obtain ⟨x, hx, rfl⟩ := hq
      rw [mem_ball_zero_iff] at hx
      have hx' : halfTurn a x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
        simp [norm_halfTurn, hx.le]
      have h1 := h.carrier_inside _ hx'
      have h2 := h'.carrier_inside _ hx'
      rw [halfTurn_halfTurn] at h1 h2
      exact h1.trans h2.symm
    · exact (h.carrier_outside q hq).trans (h'.carrier_outside q hq).symm
  refine ⟨hcar, ?_⟩
  obtain ⟨ε, hε⟩ := h.direction_inside
  obtain ⟨η, hη⟩ := h'.direction_inside
  -- at one of the four points both signs are fixed by the directions outside
  have hεη : ε = η := by
    set p : EuclideanSpace ℝ (Fin 3) := !₂[(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0]
    have hp : p ∈ mutationPoints := firstPoint_mem
    have hp' := halfTurn_mem_mutationPoints a hp
    have hn := norm_of_mem_mutationPoints hp
    have hout : φ (halfTurn a p) ∉ φ '' ball 0 1 := by
      rw [hball, norm_halfTurn, hn]
      exact lt_irrefl _
    have hL : φ p ∈ L.carrier ∧ φ (halfTurn a p) ∈ L.carrier := by
      have := carrier_inter_sphere h
      exact ⟨(this.ge ⟨p, hp, rfl⟩).1, (this.ge ⟨_, hp', rfl⟩).1⟩
    obtain ⟨i, t, hit⟩ := hmem.1 hL.1
    obtain ⟨i₀, t₀, hit₀⟩ := hmem.1 hL.2
    obtain ⟨j, s, hjs⟩ := hmem.1 ((h.carrier_outside _ hout).2 hL.2)
    obtain ⟨k, u, hku⟩ := hmem.1 ((h'.carrier_outside _ hout).2 hL.2)
    obtain ⟨w, hw⟩ := (bijective_mfderiv h p).2 (L.velocity i t)
    have hpc : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by simp [hn]
    obtain ⟨c₁, hc₁, e₁⟩ := hε p hpc i t j s w hit hjs hw
    obtain ⟨c₂, hc₂, e₂⟩ := hη p hpc i t k u w hit hku hw
    obtain ⟨d₁, hd₁, f₁⟩ := h.direction_outside i₀ t₀ j s (hjs.trans hit₀.symm) (hit₀ ▸ hout)
    obtain ⟨d₂, hd₂, f₂⟩ := h'.direction_outside i₀ t₀ k u (hku.trans hit₀.symm) (hit₀ ▸ hout)
    generalize hV : (mfderiv (𝓡 3) (𝓡 3) φ (halfTurn a p) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (halfTurn a w) = V at e₁ e₂
    have h0 : L.velocity i₀ t₀ ≠ 0 := fun h0 => L.mfderiv_ne_zero i₀ t₀
      (ContinuousLinearMap.ext_ring h0)
    have g₁ : (((ε : ℤ) : ℝ) * c₁) • V = d₁ • L.velocity i₀ t₀ := e₁.symm.trans f₁
    have g₂ : (((η : ℤ) : ℝ) * c₂) • V = d₂ • L.velocity i₀ t₀ := e₂.symm.trans f₂
    have key : ((η : ℤ) : ℝ) * c₂ * d₁ = ((ε : ℤ) : ℝ) * c₁ * d₂ := by
      have aux : ∀ (W v : EuclideanSpace ℝ (Fin 3)) (α β d d' : ℝ), v ≠ 0 → α • W = d • v →
          β • W = d' • v → β * d = α * d' := by
        intro W v α β d d' hv h₁ h₂
        refine smul_left_injective ℝ hv ?_
        show (β * d) • v = (α * d') • v
        rw [mul_smul, ← h₁, smul_comm, h₂, smul_smul]
      exact aux _ _ _ _ _ _ h0 g₁ g₂
    have p₁ := mul_pos hc₂ hd₁
    have p₂ := mul_pos hc₁ hd₂
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or η with rfl | rfl <;>
      simp at key ⊢ <;> nlinarith
  intro j s k u he
  by_cases hq : L' j s ∈ φ '' ball 0 1
  · obtain ⟨x, hx, hxe⟩ := hq
    rw [mem_ball_zero_iff] at hx
    have hx' : halfTurn a x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      simp [norm_halfTurn, hx.le]
    have hm := h.carrier_inside _ hx'
    rw [halfTurn_halfTurn] at hm
    obtain ⟨i, t, hit⟩ := hmem.1 (hm.1 (hmem.2 ⟨j, s, hxe.symm⟩))
    obtain ⟨w, hw⟩ := (bijective_mfderiv h (halfTurn a x)).2 (L.velocity i t)
    obtain ⟨c₁, hc₁, e₁⟩ := hε _ hx' i t j s w hit (by rw [halfTurn_halfTurn]; exact hxe.symm) hw
    obtain ⟨c₂, hc₂, e₂⟩ := hη _ hx' i t k u w hit
      (by rw [halfTurn_halfTurn, ← he]; exact hxe.symm) hw
    refine ⟨c₂ / c₁, div_pos hc₂ hc₁, ?_⟩
    have aux : ∀ X Y V : EuclideanSpace ℝ (Fin 3), X = (((ε : ℤ) : ℝ) * c₁) • V →
        Y = (((η : ℤ) : ℝ) * c₂) • V → Y = (c₂ / c₁) • X := by
      intro X Y V hX hY
      rw [hX, hY, smul_smul, hεη]
      congr 1
      field_simp
    exact aux _ _ _ e₁ e₂
  · obtain ⟨i, t, hit⟩ := hmem.1 ((h.carrier_outside _ hq).1 (hmem.2 ⟨j, s, rfl⟩))
    obtain ⟨c₁, hc₁, e₁⟩ := h.direction_outside i t j s hit.symm (hit ▸ hq)
    obtain ⟨c₂, hc₂, e₂⟩ := h'.direction_outside i t k u (he ▸ hit.symm) (hit ▸ hq)
    refine ⟨c₂ / c₁, div_pos hc₂ hc₁, ?_⟩
    have aux : ∀ X Y V : EuclideanSpace ℝ (Fin 3), X = c₁ • V → Y = c₂ • V →
        Y = (c₂ / c₁) • X := by
      intro X Y V hX hY
      rw [hX, hY, smul_smul]
      congr 1
      field_simp
    exact aux _ _ _ e₁ e₂

open LaurentPolynomial in
/-- Mutant knots have the same Jones polynomial. -/
theorem jonesPolynomial_eq_of_isMutant (K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : K.toSphere.IsMutant K'.toSphere) : K.jonesPolynomial = K'.jonesPolynomial := by
  obtain ⟨C, C', P, o, P', o', μ, hC, hC', hP, hP', hcurl, hcar⟩ := h.exists_discMutation
  have hj : ∀ {J : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {D : Diagram.PD}
      {q : D.Orientation}, D.IsDiagramOf q J → J.jonesPolynomial = LinkPoly.jones D q :=
    fun {J _ _} hD => LinkPoly.jones_eq_of_isDiagramOf
      (Diagram.PD.exists_isDiagramOf_link J).choose_spec.choose_spec hD
  have hD := hP.of_isotopic (Link.isotopic_toSphere_iff.1 hC).symm
  have hD' := hP'.of_isotopic (Link.isotopic_toSphere_iff.1 hC').symm
  rw [hj hD, hj hD']
  set x : ℤ[T;T⁻¹]ˣ := (isUnit_T 1).unit with hx
  have hxv : (x : ℤ[T;T⁻¹]) = T 1 := rfl
  have hxi : ((x⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hxv, ← T_add, add_neg_cancel, T_zero])
  set δ : ℤ[T;T⁻¹] := -((x : ℤ[T;T⁻¹]) + ((x⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]))
  set z : ℤ[T;T⁻¹] := (x : ℤ[T;T⁻¹]) - ((x⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) with hz
  have hδ : z * δ = (((x ^ 2)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) -
      ((((x ^ 2)⁻¹)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) := by
    rw [inv_inv, ← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    ring
  have hreg : IsLeftRegular z := by
    refine (IsRegular.of_ne_zero ?_).left
    rw [hz, hxv, hxi, sub_ne_zero]
    intro e
    have h2 := congrArg LaurentPolynomial.degree e
    rw [degree_T, degree_T] at h2
    exact absurd (WithBot.coe_injective h2) (by decide)
  have hne : ∀ {J : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {D : Diagram.PD}
      {q : D.Orientation}, D.IsDiagramOf q J → 0 < D.numCrossings + D.loops := by
    intro J D q hD
    by_contra hc
    have hk := hD.numComponents_eq
    rw [(Diagram.PD.numComponents_eq_zero_iff _).2 ⟨by omega, by omega⟩] at hk
    exact absurd hk (by omega)
  have hv := LinkPoly.Descent.isHomflyPT_homflyValue (x ^ 2)⁻¹ z δ hδ
  have hJ := LinkPoly.isHomflyPT_jonesAt x
  show LinkPoly.jonesAt x P o = LinkPoly.jonesAt x P' o'
  exact (hJ.eq_of_isPlanar hreg hv P o hP.isPlanar (hne hP)).trans
    ((LinkPoly.Descent.homflyValue_eq_of_discMutation hδ μ o o' hP.isPlanar hP'.isPlanar hcurl
      hcar).trans (hJ.eq_of_isPlanar hreg hv P' o' hP'.isPlanar (hne hP')).symm)

open MutationModel

theorem halfTurn_two_eq_turn : halfTurn 2 = turn := by
  funext x; ext k; fin_cases k <;> simp [halfTurn, turn]

/-- The mutation of the model link about the vertical axis. -/
theorem model_isMutationAlong (η σ : Bool) :
    (link η σ false).IsMutationAlong (link (!η) (!σ) false) chart 2 := by
  refine ⟨contMDiff_chart, injective_chart, mfderiv_chart_injective,
    ⟨1 / 10, by norm_num, fun x hx => MutationModel.radial η σ false hx⟩,
    fun q hq => MutationModel.carrier_outside hq, fun x _ => ?_,
    fun i t j s e hq => ⟨1, one_pos, ?_⟩,
    ⟨-1, fun x _ i t j s w hi hj hw => ⟨1, one_pos, ?_⟩⟩⟩
  · rw [halfTurn_two_eq_turn]
    exact MutationModel.carrier_inside η σ false false x
  · rw [one_smul]
    exact vel_outside e hq
  · rw [halfTurn_two_eq_turn] at hj ⊢
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, mul_one]
    exact vel_inside hi hj hw

/-- The model link and its mutation are mutants. -/
theorem model_isMutant : (link false false false).IsMutant (link true true false) :=
  ⟨_, _, _, _, Link.IsotopicB.refl _, model_isMutationAlong false false, Link.IsotopicB.refl _⟩

open ConwayKnotMutant in
/-- The source's example, a pair of knots: some Conway knot has a Kinoshita–Terasaka knot as a
mutant, by a half turn about an axis in the plane of the four points. -/
theorem exists_conway_kinoshitaTerasaka_mutants :
    ∃ C KT : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      IsConwayKnot C ∧ IsKinoshitaTerasakaKnot KT ∧ C.IsMutant KT ∧
        ∃ φ, C.IsMutationAlong KT φ 0 := by
  obtain ⟨L, L', ⟨p, hp⟩, ⟨q, hq⟩, hturn⟩ :=
    Diagram.IntPolygon.exists_turnedRoundings inDisc keepsNeighbours draws draws_turned
  obtain ⟨φ, hφ⟩ := hturn.exists_isMutationAlong
  exact ⟨L.toSphere, L'.toSphere, ⟨p, L, Link.IsotopicB.refl _, hp⟩,
    ⟨q, L', Link.IsotopicB.refl _, hq⟩, isMutant_of_isMutationAlong hφ, φ, hφ⟩

open Diagram Module in
/-- Not all knots are mutants of one another: the unknot is no mutant of the left trefoil, as
mutants have the same Khovanov homology over the field with two elements. -/
theorem not_isMutant_leftTrefoil_unknot :
    ¬ leftTrefoil.toSphere.IsMutant unknot.toSphere := by
  intro h
  obtain ⟨M, M', hK, hK', ⟨T⟩⟩ := Link.IsMutant.exists_turnedPair h
  obtain ⟨D₀, o₀, hD₀, hP₀⟩ : ∃ (P : PD) (o : P.Orientation),
      P.IsDiagramOfSphere o unknot.toSphere ∧ P.numCrossings = 0 ∧ P.loops = 1 := by
    refine ⟨⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
      fun d => d.1.elim0, fun c => c.elim0, 1⟩, ⟨fun d => d.1.elim0, fun d => d.1.elim0,
      fun d => d.1.elim0, fun _ => true⟩, ?_, rfl, rfl⟩
    have h1 : unlink 1 = unknot := by
      refine Link.ext fun i t => ?_
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      show unlinkCurve ((0 : Fin 1) : ℕ) t = unknotCurve t
      rw [Fin.val_zero, unlinkCurve_zero]
    rw [← h1]
    exact PD.isDiagramOfSphere_unlink_of_numCrossings_eq_zero _ _ rfl
  have hD := PD.isDiagramOf_trefoilCode_leftTrefoil.toSphere
  obtain ⟨e⟩ := T.nonempty_evenHomologyEquiv hK hK' (ZMod 2) (by decide) hD hD₀ (-3) (-9)
  have hr := e.finrank_eq
  rw [KhovanovB.finrank_homology_of_crossingless_loop (ZMod 2) hP₀.1 hP₀.2] at hr
  simp only [show ¬((-3 : ℤ) = 0) by decide, false_and, if_false] at hr
  rw [KhovanovB.finrank_homology_of_forall_ne (ZMod 2) hD.isPlanar] at hr
  · revert hr
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  all_goals decide +kernel

/-- The tangle is really turned: the link is not its own mutation along the same coordinates. -/
theorem not_isMutationAlong_self :
    ¬ (link false false false).IsMutationAlong (link false false false) chart 2 := by
  intro h
  obtain ⟨x, hx, h1, h2⟩ := exists_turn_not_mem
  exact h2 (halfTurn_two_eq_turn ▸ (h.carrier_inside x hx).2 h1)

/-- Nothing changes outside the ball. -/
theorem not_isMutationAlong_changed_outside :
    ¬ (link false false false).IsMutationAlong (link true true true) chart 2 := by
  intro h
  obtain ⟨q, h1, h2, h3⟩ := exists_outside_mem
  exact h3 ((h.carrier_outside q h1).1 h2)

/-- One sign serves for the whole ball: the closed component in it is reversed with the strands. -/
theorem not_isMutationAlong_circle_kept :
    ¬ (link false false false).IsMutationAlong (link true false false) chart 2 := by
  intro h
  obtain ⟨ε, hε⟩ := h.direction_inside
  have hmem : ∀ i : Fin 3, ∀ t, 0 < curve false false false i t 0 →
      ‖coords (curve false false false i t)‖ ^ 2 ≤ 1 →
        coords (curve false false false i t) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun i t _ hle => by rw [mem_closedBall_zero_iff]; nlinarith
  have key : ∀ i : Fin 3, ∀ t s, 0 < curve false false false i t 0 →
      ‖coords (curve false false false i t)‖ ^ 2 ≤ 1 →
          ∃ (v : EuclideanSpace ℝ (Fin 3)), v ≠ 0 ∧ vel true true false i (turnShift i - t) = v ∧
            (link true false false i s = link true true false i (turnShift i - t) →
              ∃ c : ℝ, 0 < c ∧ vel true false false i s = (-((ε : ℤ) : ℝ) * c) • v) := by
    intro i t s hpos hle
    refine ⟨_, vel_ne_zero true true false i _, rfl, fun he => ?_⟩
    obtain ⟨h1, h2⟩ := turn_coords_curve false false false false i hpos
    set x := coords (curve false false false i t)
    have hi : link false false false i t = chart x :=
      (chart_coords (y := link false false false i t) hpos).symm
    have hj : link true true false i (turnShift i - t) = chart (turn x) := by
      rw [h2]
      exact (chart_coords (y := link true true false i (turnShift i - t)) h1).symm
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 3) (𝓡 3) chart x
    obtain ⟨w, hw⟩ := LinearMap.surjective_of_injective (f := D.toLinearMap)
      (mfderiv_chart_injective x) (vel false false false i t)
    have hv : vel true true false i (turnShift i - t) =
        (-1 : ℝ) • mfderiv (𝓡 3) (𝓡 3) chart (turn x) (turn w) :=
      vel_inside (η := false) (σ := false) (τ := false) (τ' := false) hi hj hw
    obtain ⟨c, hc, hv'⟩ := hε x (hmem i t hpos hle) i t i s w hi
      (by rw [halfTurn_two_eq_turn, he, hj]) hw
    let E : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 3) (𝓡 3) chart (turn x)
    have hE : ∀ y, y = turn x → (mfderiv (𝓡 3) (𝓡 3) chart y :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) = E := by
      rintro y rfl; rfl
    have e : ((link true false false).velocity i s : EuclideanSpace ℝ (Fin 3)) =
        (((ε : ℤ) : ℝ) * c) • E (turn w) :=
      hv'.trans (congrArg _ ((DFunLike.congr_fun (hE _ (congrFun halfTurn_two_eq_turn x)) _).trans
        (congrArg E (congrFun halfTurn_two_eq_turn w))))
    have hv2 : vel true true false i (turnShift i - t) = (-1 : ℝ) • E (turn w) := hv
    refine ⟨c, hc, e.trans ?_⟩
    rw [hv2, smul_smul]
    congr 1
    ring
  have hp0 : 0 < curve false false false 0 0 0 := curve_apply_zero_pos_iff.2 (Or.inr (by simp))
  have hl0 : ‖coords (curve false false false 0 0)‖ ^ 2 ≤ 1 := by
    rw [norm_sq_coords_strand _ _ _ (by decide) (by simp)]
    nlinarith [height_sq_le (u := Real.tan 0) (coef_mem false false 0 0) 0, Real.tan_zero]
  have hs0 : link true false false 0 (turnShift 0 - 0) = link true true false 0 (turnShift 0 - 0) :=
    Subtype.ext (by simp [coe_link, curve, vec])
  obtain ⟨v, hv0, hv, hcmp⟩ := key 0 0 (turnShift 0 - 0) hp0 hl0
  obtain ⟨c, hc, e0⟩ := hcmp hs0
  have hsame : vel true false false 0 (turnShift 0 - 0) = v := hv ▸ vel_eq_vel hs0
    (deriv_curve_eq (by decide) rfl rfl)
  rw [hsame] at e0
  have e0' : -((ε : ℤ) : ℝ) * c = 1 :=
    smul_left_injective ℝ hv0 (e0.symm.trans (one_smul ℝ v).symm)
  have hp2 : 0 < curve false false false 2 0 0 := curve_apply_zero_pos_iff.2 (Or.inl rfl)
  have hl2 : ‖coords (curve false false false 2 0)‖ ^ 2 ≤ 1 := by
    rw [norm_sq_coords_circle]; norm_num
  have hs2 : link true false false 2 Real.pi = link true true false 2 (turnShift 2 - 0) :=
    Subtype.ext (by simp [coe_link, curve, vec, turnShift])
  obtain ⟨v', hv0', hv', hcmp'⟩ := key 2 0 Real.pi hp2 hl2
  obtain ⟨d, hd, e2⟩ := hcmp' hs2
  have hflip : deriv (curve true false false 2) Real.pi =
      -deriv (curve true true false 2) Real.pi := by
    have hrev : curve true false false 2 = fun u => curve true true false 2 (-u) := by
      funext u
      simp [curve, vec, coef, sgn]
    rw [hrev, deriv_comp_neg]
    congr 1
    exact periodic_deriv_curve _ _ _ _ (k := -1) (by push_cast; ring)
  have hopp : vel true false false 2 Real.pi = -v' := by
    have hπ : turnShift 2 - 0 = Real.pi := by simp [turnShift]
    rw [hπ] at hs2 hv'
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    refine Manifold.injective_mfderiv_coe_sphere (link true false false 2 Real.pi) ?_
    refine (coe_vel true false false 2 Real.pi).trans ?_
    rw [hflip, hs2, ← hv']
    exact ((map_neg _ _).trans (congrArg Neg.neg (coe_vel true true false 2 Real.pi))).symm
  rw [hopp] at e2
  have e2' : -((ε : ℤ) : ℝ) * d = -1 :=
    smul_left_injective ℝ hv0' (e2.symm.trans (neg_one_smul ℝ v').symm)
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp at e0' e2' <;> linarith

end ConwayMutationTests

end Knot

end
