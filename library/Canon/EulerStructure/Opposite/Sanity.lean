/-
Tests for the opposite of a smooth Euler structure.
-/
import Canon.EulerStructure.Opposite
import Canon.EulerStructure.Smooth.Sanity
import Canon.Lemmas.EulerStructure.CappedCylinder
import Canon.Lemmas.EulerStructure.IntervalField
import Canon.Lemmas.EulerStructure.ToralBoundary
import Canon.Lemmas.EulerStructure.TorusEnds
import Canon.Lemmas.EulerStructure.TorusField
import Canon.Lemmas.EulerStructure.TorusWinding
import Canon.Lemmas.Manifold.CircleTangent
import Canon.Lemmas.Manifold.BoundaryDirection
import Canon.Lemmas.Manifold.IccInterior
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Canon.Manifold.Models.ClosedBall
import Canon.Lemmas.Topology.SphereDegree
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Tests for the opposite of a smooth Euler structure

* Without boundary the opposite of the class of `u` is the class of `-u`.
* The class of any field opposite to `u` is the opposite class; in particular that of Turaev's
  collar formula `cos (π s) u + sin (π s) w`, continued by `-u` off the collar.
* Taking the opposite is an involution, also for manifolds bounded by tori.
* The opposite has a representative equal to the given field on the boundary; the negated field
  of a field directed outwards is never a relative vector field there.
* Twisting along a knot: if `v` is the twist of `u` along a knot, the opposite of the class of `v`
  is the class of the twist along the reversed knot of a field opposite to `u`,
  `(h e)⁻¹ = h⁻¹ e⁻¹`, also for manifolds bounded by tori.
* Values: on a Lie group of dimension at least two a left-invariant class is its own opposite; in
  the plane so is that of a constant field; on the line and on the circle the opposite is
  different; on the closed three-manifold `S¹ × S²` the class of the field along the circles
  differs from its opposite, so the opposite is not the identity in dimension three.
* Bounded by tori means: each boundary component is a torus; equivalently each boundary point
  lies on a torus parametrised by the plane modulo `ℤ × ℤ`.  For smooth three-manifolds it is
  enough that the boundary components are homeomorphic to `S¹ × S¹`.  The solid torus `S¹ × D²` is
  such a manifold; the ball `D³` and the interval are not.
* The thickened torus `T² × [0, 1]` is bounded by tori; the class of the field
  `(∂/∂x₀, (2 t - 1) ∂/∂t)` is its own opposite, turned through the circles of the other
  coordinate, while that of `sin (π t) W - cos (π t) ∂/∂t`, with `W` winding once, differs from
  its opposite, so the opposite is not the identity on manifolds with boundary either.  The
  half-space is not bounded by tori.
-/

noncomputable section

namespace SmoothEulerStructure

open scoped Manifold Topology ContDiff
open Set

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace.MetrizableSpace M]

/-- The class of any field opposite to `u` is the opposite of the class of `u`. -/
theorem conj_mk_eq_of_isOppositeField [HasTorusBoundary I M] {u v : ∀ x : M, TangentSpace I x}
    (hu : IsRelativeVectorField I u) (hv : IsOppositeField I u v) :
    (mk u hu).conj = mk v (hv.isRelativeVectorField hu) :=
  Quotient.sound ((Classical.choose_spec (exists_isOppositeField hu)).homologous hv
    (Homologous.of_isRelativeVectorField hu))

/-- Without boundary the opposite of the class of `u` is the class of `-u`. -/
theorem conj_mk [BoundarylessManifold I M] {u : ∀ x : M, TangentSpace I x}
    (hu : IsRelativeVectorField I u) : (mk u hu).conj = mk (fun x => -u x) hu.neg := by
  have hb : ∀ x : M, x ∉ I.boundary M := fun x hx => by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact absurd hx (notMem_empty x)
  exact conj_mk_eq_of_isOppositeField hu (v := fun x => -u x)
    ⟨fun _ => 0, fun _ x => -u x, fun x hx => absurd hx (hb x),
      Manifold.continuousOn_tangent_neg (p := fun z : ℝ × M => z.2)
        (hu.1.comp continuous_snd).continuousOn,
      fun _ _ x => neg_ne_zero.2 (hu.2.1 x), fun _ => ⟨rfl, rfl⟩,
      fun _ _ x hx => absurd hx (hb x)⟩

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] [TopologicalSpace.MetrizableSpace M] in
/-- The negative of a canonical field is canonical: run the circles of each torus backwards. -/
theorem IsCanonicalField.neg {w : ∀ x : M, TangentSpace I x} (hw : IsCanonicalField I w) :
    IsCanonicalField I fun x => -w x := by
  intro x hx
  obtain ⟨c, hc, ⟨p₀, hp₀⟩, hwc⟩ := hw x hx
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hLL : ∀ p, L (L p) = p := fun p => by simp [L]
  have hd : ∀ p, HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) I (c ∘ L) p
      ((mfderiv 𝓘(ℝ, ℝ × ℝ) I c (L p)).comp L) := fun p =>
    ((hc.contMDiff (L p)).mdifferentiableAt one_ne_zero).hasMFDerivAt.comp p L.hasMFDerivAt
  have hr : range (c ∘ L) = range c :=
    Function.Surjective.range_comp (fun p => ⟨L p, hLL p⟩) c
  refine ⟨c ∘ L, ⟨hc.contMDiff.comp L.contMDiff, fun p => ?_, fun p q => ?_,
    fun p => hc.mem_boundary _, fun p => hr ▸ hc.range_mem_nhdsWithin _⟩,
    hr ▸ ⟨p₀, hp₀⟩, fun p => ?_⟩
  · rw [(hd p).mfderiv]
    intro a b hab
    have hab' : L a = L b := hc.injective_mfderiv _ hab
    exact (hLL a).symm.trans ((congrArg L hab').trans (hLL b))
  · rw [Function.comp_apply, Function.comp_apply, hc.apply_eq_iff]
    constructor <;> rintro ⟨⟨a, b⟩, h⟩ <;> refine ⟨(-a, b), ?_⟩
    · have h' := congrArg L h
      rw [hLL, map_add, hLL] at h'
      rw [h']
      simp [L]
    · rw [h, map_add]
      simp [L]
  · show -w (c (L p)) = mfderiv 𝓘(ℝ, ℝ × ℝ) I (c ∘ L) p (1, 0)
    rw [(hd p).mfderiv, hwc]
    show -((mfderiv 𝓘(ℝ, ℝ × ℝ) I c (L p) : ℝ × ℝ →L[ℝ] E) (1, 0)) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I c (L p) : ℝ × ℝ →L[ℝ] E) (L (1, 0))
    let D : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I c (L p)
    show -D (1, 0) = D (L (1, 0))
    rw [show L (1, 0) = -((1, 0) : ℝ × ℝ) by simp [L], map_neg]

omit [FiniteDimensional ℝ E] [TopologicalSpace.MetrizableSpace M] in
/-- If `v` is opposite to `u` then `u` is opposite to `v`: run the homotopy backwards, negated. -/
theorem IsOppositeField.symm {u v : ∀ x : M, TangentSpace I x} (h : IsOppositeField I u v) :
    IsOppositeField I v u := by
  obtain ⟨w, G, hw, hG, hne, h01, hb⟩ := h
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨fun x => -w x, fun t x => -G (1 - t) x, hw.neg, ?_,
    fun t ht x => neg_ne_zero.2 (hne _ (hI t ht) x), fun x => ⟨?_, ?_⟩, fun t ht x hx => ?_⟩
  · refine Manifold.continuousOn_tangent_neg (p := fun z : ℝ × M => z.2) ?_
    exact hG.comp (f := fun z : ℝ × M => (1 - z.1, z.2)) (by fun_prop)
      fun z hz => ⟨hI _ hz.1, mem_univ _⟩
  · simp [(h01 x).2]
  · simp [(h01 x).1]
  · have hv : v x = u x := by
      have h1 := hb 1 (right_mem_Icc.2 zero_le_one) x hx
      rw [(h01 x).2] at h1
      simpa using h1
    show -G (1 - t) x = _
    rw [hb _ (hI t ht) x hx, hv, mul_sub, mul_one, Real.cos_pi_sub, Real.sin_pi_sub, neg_neg,
      smul_neg, neg_smul, neg_add]

/-- Taking the opposite is an involution, for manifolds bounded by tori. -/
theorem conj_conj [HasTorusBoundary I M] (e : SmoothEulerStructure I M) : e.conj.conj = e := by
  obtain ⟨u, hu, rfl⟩ := exists_mk_eq e
  obtain ⟨v, hv⟩ := exists_isOppositeField hu
  rw [conj_mk_eq_of_isOppositeField hu hv,
    conj_mk_eq_of_isOppositeField (hv.isRelativeVectorField hu) hv.symm]

/-- A smooth Euler structure of a manifold without boundary is its own opposite as soon as one
field representing it is homologous to its negative. -/
theorem conj_mk_eq_self_iff [BoundarylessManifold I M] {u : ∀ x : M, TangentSpace I x}
    (hu : IsRelativeVectorField I u) :
    (mk u hu).conj = mk u hu ↔ Homologous I (fun x => -u x) u := by
  rw [conj_mk, mk_eq_mk_iff]

/-- The opposite class has a representative which is equal to the given field on the boundary,
where the negated field is not allowed. -/
theorem exists_conj_mk_eq_eqOn_boundary [HasTorusBoundary I M] {u : ∀ x : M, TangentSpace I x}
    (hu : IsRelativeVectorField I u) :
    ∃ (v : ∀ x : M, TangentSpace I x) (hv : IsRelativeVectorField I v),
      (mk u hu).conj = mk v hv ∧ ∀ x ∈ I.boundary M, v x = u x ∧ ¬ IsOutward I x (-u x) := by
  obtain ⟨v, hv⟩ := exists_isOppositeField hu
  refine ⟨v, hv.isRelativeVectorField hu, conj_mk_eq_of_isOppositeField hu hv, fun x hx => ?_⟩
  obtain ⟨w, G, -, -, -, h01, hb⟩ := hv
  refine ⟨?_, fun hneg => ?_⟩
  · have h1 := hb 1 (right_mem_Icc.2 zero_le_one) x hx
    rw [(h01 x).2] at h1
    simpa using h1
  · obtain ⟨t, h1, h2⟩ := ((hu.2.2 x hx).and hneg).exists
    have h3 := I.convex_range.interior h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have h4 : ∀ e a : E, (1 / 2 : ℝ) • (e - t • a) + (1 / 2 : ℝ) • (e - t • -a) = e :=
      fun e a => by module
    exact hx.2 ((congrArg (· ∈ interior (range I)) (h4 (extChartAt I x x) (u x))).mp h3)

/-- **Turaev's collar formula.**  Let `s` be a function with values in `[0, 1]`, zero on the
boundary, the collar coordinate continued by `1`, and `w` a continuous canonical field which is
independent of `u` where `s < 1`.  The field `cos (π s) u + sin (π s) w`, which is `u` on the
boundary and `-u` where `s = 1`, represents the opposite of the class of `u`. -/
theorem conj_mk_collar [HasTorusBoundary I M] {u w : ∀ x : M, TangentSpace I x}
    (hu : IsRelativeVectorField I u) (hw : IsCanonicalField I w)
    (hwc : Continuous fun x => (⟨x, w x⟩ : TangentBundle I M)) {s : M → ℝ} (hs : Continuous s)
    (hsI : ∀ x, s x ∈ Icc (0 : ℝ) 1) (hsb : ∀ x ∈ I.boundary M, s x = 0)
    (hind : ∀ x, s x < 1 → ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 → a • u x + b • w x ≠ 0)
    (hv : IsRelativeVectorField I
      fun x => Real.cos (Real.pi * s x) • u x + Real.sin (Real.pi * s x) • w x) :
    (mk u hu).conj =
      mk (fun x => Real.cos (Real.pi * s x) • u x + Real.sin (Real.pi * s x) • w x) hv := by
  refine conj_mk_eq_of_isOppositeField hu (v := fun x =>
    Real.cos (Real.pi * s x) • u x + Real.sin (Real.pi * s x) • w x)
    ⟨w, fun t x => -Real.cos (Real.pi * (t * (1 - s x))) • u x +
      Real.sin (Real.pi * (t * (1 - s x))) • w x, hw, ?_, fun t _ x => ?_, fun x => ⟨?_, ?_⟩,
      fun t _ x hx => by simp [hsb x hx]⟩
  · exact (Manifold.continuous_tangent_smul_add_smul (p := fun z : ℝ × M => z.2)
      (hu.1.comp continuous_snd) (hwc.comp continuous_snd) (by fun_prop)
      (by fun_prop)).continuousOn
  · rcases (hsI x).2.lt_or_eq with h | h
    · refine hind x h _ _ ?_
      by_contra h'
      push Not at h'
      have h1 := Real.sin_sq_add_cos_sq (Real.pi * (t * (1 - s x)))
      rw [h'.2, neg_eq_zero.1 h'.1] at h1
      norm_num at h1
    · simp [h, hu.2.1 x]
  · simp
  · simp [mul_sub, Real.cos_pi_sub, Real.sin_pi_sub]

end General

section LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I (minSmoothness ℝ 3) G] [IsManifold I 1 G] [BoundarylessManifold I G]
  [FiniteDimensional ℝ E] [TopologicalSpace.MetrizableSpace G]

/-- On a Lie group without boundary whose Lie algebra has two linearly independent vectors `v`,
`w`, the class of the left-invariant field of `v` is its own opposite. -/
theorem conj_mk_mulInvariantVectorField {v w : GroupLieAlgebra I G}
    (h : LinearIndependent ℝ ![v, w]) (hv : IsRelativeVectorField I (mulInvariantVectorField v)) :
    (mk (mulInvariantVectorField v) hv).conj = mk (mulInvariantVectorField v) hv := by
  rw [conj_mk, mk_eq_mk_iff]
  have h1 : Homologous I (mulInvariantVectorField v) (mulInvariantVectorField (-v)) :=
    homologous_mulInvariantVectorField_neg h
  have h2 : (fun x => -mulInvariantVectorField v x) = mulInvariantVectorField (-v) :=
    funext fun x => (Manifold.mulInvariantVectorField_neg v x).symm
  rw [h2]
  exact h1.symm

end LieGroup

section Torus

/-- The distinguished smooth Euler structure of the torus is its own opposite. -/
theorem conj_torusClass : torusClass.conj = torusClass :=
  conj_mk_mulInvariantVectorField linearIndependent_torusSecond_torusFirst _

end Torus

section Circle

/-- On the circle, the class of a left-invariant field differs from its opposite: unlike on the
torus, taking the opposite is not the identity. -/
theorem conj_mk_circle_ne :
    (mk (mulInvariantVectorField (G := Circle) (I := 𝓡 1) (EuclideanSpace.single 0 (1 : ℝ)))
        isRelativeVectorField_circle).conj ≠
      mk (mulInvariantVectorField (G := Circle) (I := 𝓡 1) (EuclideanSpace.single 0 (1 : ℝ)))
        isRelativeVectorField_circle := by
  intro h
  rw [conj_mk, mk_eq_mk_iff] at h
  have h2 : (fun x : Circle => -mulInvariantVectorField (I := 𝓡 1)
      (EuclideanSpace.single 0 (1 : ℝ)) x) =
      mulInvariantVectorField (-(EuclideanSpace.single 0 (1 : ℝ))) :=
    funext fun x => (Manifold.mulInvariantVectorField_neg _ x).symm
  rw [h2] at h
  exact not_homologous_circle_neg _ (Homologous.symm h)

end Circle

section VectorSpace

/-- On the real line, the opposite of the class of the constant field `1` is not this class:
it is the class of the constant field `-1`. -/
theorem conj_mk_real_one_ne (h : IsRelativeVectorField 𝓘(ℝ, ℝ) (fun _ : ℝ => (1 : ℝ))) :
    (mk (fun _ : ℝ => (1 : ℝ)) h).conj ≠ mk (fun _ : ℝ => (1 : ℝ)) h := fun heq =>
  not_homologous_const_neg_real
    (Homologous.symm ((mk_eq_mk_iff h.neg h).1 ((conj_mk h).symm.trans heq)))

/-- In the plane, the opposite of the class of the constant field `e₀` is this class: unlike on
the real line, the field `-e₀` is homologous to `e₀`. -/
theorem conj_mk_plane_single
    (h : IsRelativeVectorField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun _ : EuclideanSpace ℝ (Fin 2) => EuclideanSpace.single 0 (1 : ℝ))) :
    (mk (fun _ : EuclideanSpace ℝ (Fin 2) => EuclideanSpace.single 0 (1 : ℝ)) h).conj =
      mk (fun _ : EuclideanSpace ℝ (Fin 2) => EuclideanSpace.single 0 (1 : ℝ)) h :=
  (conj_mk h).trans (mk_plane_single_eq_mk_neg h h.neg).symm

/-- On the real line, the opposite of the class of the constant field `1` is the class of the
constant field `-1`. -/
theorem conj_mk_real_one (h : IsRelativeVectorField 𝓘(ℝ, ℝ) (fun _ : ℝ => (1 : ℝ)))
    (h' : IsRelativeVectorField 𝓘(ℝ, ℝ) (fun _ : ℝ => (-1 : ℝ))) :
    (mk (fun _ : ℝ => (1 : ℝ)) h).conj = mk (fun _ : ℝ => (-1 : ℝ)) h' :=
  conj_mk h

end VectorSpace

section TorusBoundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]

/-- The boundary consists of tori exactly when each of its points lies on a torus, open in the
boundary, which is parametrised by the plane modulo `ℤ × ℤ`. -/
theorem hasTorusBoundary_iff :
    HasTorusBoundary I M ↔
      ∀ x ∈ I.boundary M, ∃ c, IsTorusParametrisation I c ∧ x ∈ range c := by
  refine ⟨fun _ => HasTorusBoundary.exists_parametrisation, fun h => ⟨fun x hx => ?_⟩⟩
  obtain ⟨c, hc, hxc⟩ := h x hx
  obtain ⟨e, h1, h2, h3, hr⟩ :=
    exists_embedding_of_parametrisation hc.contMDiff hc.injective_mfderiv hc.apply_eq_iff
  exact ⟨e, h1, h2, h3, hr.trans (range_eq_connectedComponentIn hc.contMDiff.continuous
    hc.apply_eq_iff hc.mem_boundary hc.range_mem_nhdsWithin hxc)⟩

/-- **The source's notion.**  A smooth three-manifold is bounded by tori exactly when each component
of its boundary is homeomorphic to `S¹ × S¹`: the embeddings of the definition then exist. -/
theorem hasTorusBoundary_iff_forall_nonempty_homeomorph {N : Type*} [TopologicalSpace N]
    [T2Space N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] :
    HasTorusBoundary (𝓡∂ 3) N ↔ ∀ x ∈ (𝓡∂ 3).boundary N,
      Nonempty (connectedComponentIn ((𝓡∂ 3).boundary N) x ≃ₜ Circle × Circle) :=
  Published3.Links.hasTorusBoundary_iff_forall_nonempty_homeomorph

/-- Each component of the boundary of a manifold bounded by tori is homeomorphic to `S¹ × S¹`,
so it is compact. -/
theorem HasTorusBoundary.component_torus [HasTorusBoundary I M] {x : M} (hx : x ∈ I.boundary M) :
    Nonempty ((Circle × Circle) ≃ₜ connectedComponentIn (I.boundary M) x) ∧
      IsCompact (connectedComponentIn (I.boundary M) x) := by
  obtain ⟨e, -, -, he, hr⟩ := exists_embedding (I := I) x hx
  exact ⟨⟨he.toHomeomorph.trans (Homeomorph.setCongr hr)⟩,
    hr ▸ isCompact_range he.continuous⟩

end TorusBoundary

section SolidTorus

open Manifold

/-- The solid torus `S¹ × D²` is bounded by a torus: its boundary is connected and is the image
of `(z, w) ↦ (z, w)`, `|w| = 1`. -/
theorem hasTorusBoundary_solidTorus :
    HasTorusBoundary ((𝓡 1).prod (𝓡∂ 2)) (Circle × ClosedBall 2) where
  exists_embedding x hx := by
    have hbd : ((𝓡 1).prod (𝓡∂ 2)).boundary (Circle × ClosedBall 2) =
        univ ×ˢ {y | ‖y.val‖ = 1} := by
      rw [ModelWithCorners.boundary_of_boundaryless_left, ClosedBall.boundary_eq]
      rfl
    let L : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
    have hL : ∀ w : Circle, ‖L (w : ℂ)‖ = 1 := fun w => by rw [L.norm_map, Circle.norm_coe]
    let ι : Circle → ClosedBall 2 := fun w => ClosedBall.mk (L (w : ℂ)) (hL w).le
    have hLs : ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 fun w : Circle => L (w : ℂ) :=
      L.toContinuousLinearEquiv.toContinuousLinearMap.contMDiff.comp
        (Manifold.contMDiff_circle_coe (n := 1))
    have hι : ContMDiff (𝓡 1) (𝓡∂ 2) 1 ι := ClosedBall.contMDiff_mk (m := 1) hLs _
    have hιd : ∀ w, Function.Injective (mfderiv (𝓡 1) (𝓡∂ 2) ι w) := fun w => by
      have h1 : HasMFDerivAt (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun w : Circle => L (w : ℂ)) w
          ((L.toContinuousLinearEquiv : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
            (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle => (w : ℂ)) w)) :=
        L.toContinuousLinearEquiv.hasFDerivAt.hasMFDerivAt.comp w
          ((Manifold.contMDiff_circle_coe (n := 1) w).mdifferentiableAt one_ne_zero).hasMFDerivAt
      have h2 : HasMFDerivAt (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun w : Circle => L (w : ℂ)) w
          ((mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ClosedBall.val (ι w)).comp
            (mfderiv (𝓡 1) (𝓡∂ 2) ι w)) :=
        ((ClosedBall.contMDiff_val (ι w)).mdifferentiableAt (by norm_num)).hasMFDerivAt.comp w
          ((hι w).mdifferentiableAt one_ne_zero).hasMFDerivAt
      have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
      intro v v' hv
      have h3 := congrArg (fun T : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) => T v)
        (h1.mfderiv.symm.trans h2.mfderiv)
      have h4 := congrArg (fun T : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) => T v')
        (h1.mfderiv.symm.trans h2.mfderiv)
      refine injective_mvfderiv_subtypeVal_sphere (n := 1) w (L.injective ?_)
      exact h3.trans ((congrArg (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ClosedBall.val
        (ι w)) hv).trans h4.symm)
    let e : Circle × Circle → Circle × ClosedBall 2 := Prod.map id ι
    have he : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡∂ 2)) 1 e :=
      contMDiff_id.prodMap hι
    have hei : Function.Injective e := fun a b h => Prod.ext
      (congrArg (fun q : Circle × ClosedBall 2 => q.1) h :)
      (Subtype.ext (L.injective (congrArg (fun q : Circle × ClosedBall 2 => q.2.val) h :)))
    have hr : range e = univ ×ˢ {y : ClosedBall 2 | ‖y.val‖ = 1} := by
      ext ⟨z, y⟩
      simp only [mem_range, mem_prod, mem_univ, true_and, mem_ofPred_eq]
      refine ⟨?_, fun hy => ?_⟩
      · rintro ⟨⟨a, b⟩, hab⟩
        exact (congrArg (fun q => ‖(Prod.snd q).val‖) hab).symm.trans (hL b)
      · refine ⟨(z, ⟨L.symm y.val, by simp [Submonoid.unitSphere, hy]⟩), Prod.ext rfl ?_⟩
        exact ClosedBall.ext (L.apply_symm_apply _)
    refine ⟨e, he, fun z => ?_, (he.continuous.isClosedEmbedding hei).isEmbedding, ?_⟩
    · rw [mfderiv_prodMap mdifferentiableAt_id ((hι _).mdifferentiableAt one_ne_zero),
        mfderiv_id]
      exact Function.Injective.prodMap Function.injective_id (hιd z.2)
    · have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
      rw [hr, ← hbd]
      exact (IsPreconnected.connectedComponentIn (hbd ▸ hr ▸ isPreconnected_range he.continuous)
        hx).symm

/-- The closed three-ball is not bounded by tori, though its boundary is a compact connected
surface: a torus has a circle with a retraction, and on the sphere every circle which misses a
point is null-homotopic. -/
theorem not_hasTorusBoundary_closedBall : ¬ HasTorusBoundary (𝓡∂ 3) (ClosedBall 3) := by
  intro h
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  have hS : IsPreconnected S :=
    (isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) 0 zero_le_one).isPreconnected
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS
  let j : S → ClosedBall 3 := fun p => ClosedBall.mk p (norm_eq_of_mem_sphere p).le
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have hbd : (𝓡∂ 3).boundary (ClosedBall 3) = range j := by
    rw [ClosedBall.boundary_eq]
    ext y
    refine ⟨fun hy => ⟨⟨y.val, mem_sphere_zero_iff_norm.2 hy⟩, ClosedBall.ext rfl⟩, ?_⟩
    rintro ⟨p, rfl⟩
    exact norm_eq_of_mem_sphere p
  obtain ⟨p₀⟩ : Nonempty S := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  obtain ⟨⟨φ⟩, -⟩ := HasTorusBoundary.component_torus (I := 𝓡∂ 3)
    (hbd.symm ▸ mem_range_self p₀)
  have hcomp : connectedComponentIn ((𝓡∂ 3).boundary (ClosedBall 3)) (j p₀) = range j := by
    rw [hbd]
    exact (isPreconnected_range hj).connectedComponentIn (mem_range_self p₀)
  let ψ : Circle × Circle → EuclideanSpace ℝ (Fin 3) := fun t => (φ t).1.val
  have hψc : Continuous ψ :=
    ClosedBall.continuous_val.comp (continuous_subtype_val.comp φ.continuous)
  have hψ : ∀ t, ‖ψ t‖ = 1 := fun t => by
    obtain ⟨p, hp⟩ := hcomp.subset (φ t).2
    show ‖(φ t).1.val‖ = 1
    rw [← hp]
    exact norm_eq_of_mem_sphere p
  -- the circle `Circle × {1}` misses the image `p` of `(1, -1)`, so it shrinks to a point
  have hne : ∀ z : Circle, ψ (z, 1) ≠ ψ (1, -1) := fun z hz => by
    have h1 := congrArg Prod.snd (φ.injective (Subtype.ext (ClosedBall.ext hz)))
    have h2 := congrArg (fun w : Circle => (w : ℂ).re) h1
    norm_num at h2
  let G : unitInterval × Circle → EuclideanSpace ℝ (Fin 3) := fun q =>
    (1 - (q.1 : ℝ)) • ψ (q.2, 1) - (q.1 : ℝ) • ψ (1, -1)
  have hG : Continuous G := by fun_prop
  have hG0 : ∀ q, G q ≠ 0 := fun q h0 => by
    have h1 := sub_eq_zero.1 h0
    have h2 := congrArg norm h1
    rw [norm_smul, norm_smul, hψ, hψ, mul_one, mul_one,
      Real.norm_of_nonneg (sub_nonneg.2 q.1.2.2), Real.norm_of_nonneg q.1.2.1] at h2
    have h3 : (q.1 : ℝ) = 1 / 2 := by linarith
    rw [h3, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at h1
    exact hne q.2 (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) h1)
  have hmem : ∀ q, ClosedBall.mk (‖G q‖⁻¹ • G q) (by simp [norm_smul, hG0 q]) ∈
      connectedComponentIn ((𝓡∂ 3).boundary (ClosedBall 3)) (j p₀) := fun q =>
    hcomp.symm.subset ⟨⟨‖G q‖⁻¹ • G q, by simp [S, norm_smul, hG0 q]⟩, rfl⟩
  let F : C(unitInterval × Circle, Circle) :=
    ⟨fun q => (φ.symm ⟨_, hmem q⟩).1, continuous_fst.comp (φ.symm.continuous.comp
      ((((hG.norm.inv₀ fun q => norm_ne_zero_iff.2 (hG0 q)).smul hG).subtype_mk _).subtype_mk _))⟩
  refine Circle.not_nullhomotopic_of_odd (ContinuousMap.id Circle)
    (fun _ => rfl) ⟨F (1, 1), ⟨⟨F, fun z => ?_, fun z => ?_⟩⟩⟩
  · show (φ.symm ⟨_, hmem (0, z)⟩).1 = z
    have h1 : (⟨_, hmem (0, z)⟩ : connectedComponentIn _ (j p₀)) = φ (z, 1) :=
      Subtype.ext (ClosedBall.ext (by simp [G, hψ]; rfl))
    rw [h1, φ.symm_apply_apply]
  · show (φ.symm ⟨_, hmem (1, z)⟩).1 = (φ.symm ⟨_, hmem (1, 1)⟩).1
    simp [G]

/-- The unit interval is not bounded by tori: the components of its boundary are points. -/
theorem not_hasTorusBoundary_Icc : ¬ HasTorusBoundary (𝓡∂ 1) (Icc (0 : ℝ) 1) := by
  intro h
  obtain ⟨e, -, -, he, hr⟩ := h.exists_embedding ⊥ (by rw [boundary_Icc]; exact mem_insert _ _)
  have hbot : ∀ t, e t = ⊥ := fun t =>
    BoundaryDirection.connectedComponentIn_boundary_Icc_bot (hr ▸ mem_range_self t)
  have h1 := congrArg (fun t : Circle × Circle => (t.1 : ℂ).re)
    (he.injective ((hbot (1, 1)).trans (hbot (-1, 1)).symm))
  norm_num at h1

end SolidTorus

section Twist

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The field `v` is the twist of `u` along the core of the tube `V`, a map of `ℝ × ℂ` periodic in
the first coordinate: on the closed tube `u` is `-∂/∂θ` and `v` is
`cos (π r) ∂/∂θ + sin (π r) ∂/∂r`, and `v = u` elsewhere.  This is the action of the class of
the core on the class of `u`. -/
def IsTwistAlong (V : ℝ × ℂ → M) (u v : ∀ x : M, TangentSpace I x) : Prop :=
  (∀ (t : ℝ) (z : ℂ), ‖z‖ ≤ 1 →
    u (V (t, z)) = mfderiv 𝓘(ℝ, ℝ × ℂ) I V (t, z) (-1, 0) ∧
    v (V (t, z)) = mfderiv 𝓘(ℝ, ℝ × ℂ) I V (t, z)
      (Real.cos (Real.pi * ‖z‖), (Real.pi * Real.sinc (Real.pi * ‖z‖) : ℝ) • z)) ∧
  ∀ x, (∀ (t : ℝ) (z : ℂ), ‖z‖ ≤ 1 → x ≠ V (t, z)) → v x = u x

variable [IsManifold I 1 M] [T2Space M]

/-- On a tube the radial field, rotated in the discs by a complex number `a` and weighted by
`sin (π r)`, extended by zero, is continuous. -/
theorem exists_radialField {V : ℝ × ℂ → M} (hV : ContMDiff 𝓘(ℝ, ℝ × ℂ) I 1 V) (hVo : IsOpenMap V)
    (hVeq : ∀ p q, V p = V q ↔ ∃ k : ℤ, q = (p.1 + k, p.2)) (a : ℂ) :
    ∃ R : ∀ x : M, TangentSpace I x, Continuous (fun x => (⟨x, R x⟩ : TangentBundle I M)) ∧
      (∀ (t : ℝ) (z : ℂ), ‖z‖ ≤ 1 → R (V (t, z)) = mfderiv 𝓘(ℝ, ℝ × ℂ) I V (t, z)
        (0, (Real.pi * Real.sinc (Real.pi * ‖z‖) : ℝ) • (a * z))) ∧
      ∀ x, x ∉ V '' (univ ×ˢ Metric.closedBall (0 : ℂ) 1) → R x = 0 := by
  classical
  set K := V '' (univ ×ˢ Metric.closedBall (0 : ℂ) 1) with hKdef
  let D : ℝ × ℂ → E := fun p => (mfderiv 𝓘(ℝ, ℝ × ℂ) I V p : ℝ × ℂ →L[ℝ] E)
    (0, (Real.pi * Real.sinc (Real.pi * ‖p.2‖) : ℝ) • (a * p.2))
  have hper : ∀ p q, V p = V q → D p = D q := by
    intro p q h
    obtain ⟨k, rfl⟩ := (hVeq p q).1 h
    have hτ : V ∘ (fun r : ℝ × ℂ => r + ((k : ℝ), 0)) = V := funext fun r =>
      ((hVeq r _).2 ⟨k, by ext <;> simp⟩).symm
    have hd : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (fun r : ℝ × ℂ => r + ((k : ℝ), 0)) p
        (ContinuousLinearMap.id ℝ (ℝ × ℂ)) :=
      ((hasFDerivAt_id p).add_const _).hasMFDerivAt
    have h1 := (((hV (p + ((k : ℝ), 0))).mdifferentiableAt one_ne_zero).hasMFDerivAt.comp p
      hd).mfderiv
    rw [hτ] at h1
    show (mfderiv 𝓘(ℝ, ℝ × ℂ) I V p : ℝ × ℂ →L[ℝ] E) _ =
      (mfderiv 𝓘(ℝ, ℝ × ℂ) I V (p.1 + (k : ℝ), p.2) : ℝ × ℂ →L[ℝ] E) _
    rw [h1, show p + ((k : ℝ), (0 : ℂ)) = (p.1 + (k : ℝ), p.2) by ext <;> simp]
    rfl
  let R : ∀ x : M, TangentSpace I x := fun x =>
    if h : x ∈ K then D (Classical.choose h) else (0 : E)
  have hR : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → R (V p) = D p := fun p hp => by
    have h : V p ∈ K := mem_image_of_mem V ⟨mem_univ _, mem_closedBall_zero_iff.2 hp⟩
    exact (dif_pos h).trans (hper _ _ (Classical.choose_spec h).2)
  have hR0 : ∀ x ∉ V '' (univ ×ˢ Metric.ball (0 : ℂ) 1), R x = 0 := by
    intro x hx
    by_cases h : x ∈ K
    · obtain ⟨p, ⟨-, hp⟩, rfl⟩ := h
      have hp' : ‖p.2‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hp)
        (not_lt.1 fun h' => hx (mem_image_of_mem V ⟨mem_univ _, mem_ball_zero_iff.2 h'⟩))
      rw [hR p hp'.le]
      show (mfderiv 𝓘(ℝ, ℝ × ℂ) I V p : ℝ × ℂ →L[ℝ] E) _ = 0
      rw [hp', mul_one, Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi]
      simp
      exact map_zero (mfderiv 𝓘(ℝ, ℝ × ℂ) I V p)
    · exact dif_neg h
  let Q : Set (ℝ × ℂ) := Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
  have hQ : IsCompact Q := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hQK : V '' Q = K := by
    refine (image_mono (prod_mono (subset_univ _) subset_rfl)).antisymm ?_
    rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
    exact ⟨(Int.fract p.1, p.2), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hp⟩,
      (hVeq _ _).2 ⟨⌊p.1⌋, by ext <;> simp [Int.fract_add_floor]⟩⟩
  have hKc : IsClosed K := hQK ▸ (hQ.image hV.continuous).isClosed
  have hDc : Continuous fun p => (⟨V p, D p⟩ : TangentBundle I M) :=
    (hV.continuous_tangentMap le_rfl).comp
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℂ)).symm.continuous.comp
        (f := fun p : ℝ × ℂ =>
          (p, ((0 : ℝ), (Real.pi * Real.sinc (Real.pi * ‖p.2‖) : ℝ) • (a * p.2))))
        (by fun_prop))
  have hon : ContinuousOn (fun x => (⟨x, R x⟩ : TangentBundle I M)) K := by
    have : CompactSpace Q := isCompact_iff_compactSpace.1 hQ
    let j : Q → K := fun p => ⟨V p.1, hQK ▸ mem_image_of_mem V p.2⟩
    have hj : Continuous j := (hV.continuous.comp continuous_subtype_val).subtype_mk _
    have hjs : Function.Surjective j := fun x => by
      obtain ⟨p, hp, hpx⟩ : (x : M) ∈ V '' Q := hQK.symm ▸ x.2
      exact ⟨⟨p, hp⟩, Subtype.ext hpx⟩
    rw [continuousOn_iff_continuous_domRestrict,
      (hj.isClosedMap.isQuotientMap hj hjs).continuous_iff]
    refine (hDc.comp continuous_subtype_val).congr fun p => ?_
    show (⟨V p.1, D p.1⟩ : TangentBundle I M) = ⟨V p.1, R (V p.1)⟩
    rw [hR p.1 (mem_closedBall_zero_iff.1 p.2.2)]
  have hoff : ContinuousOn (fun x => (⟨x, R x⟩ : TangentBundle I M))
      (V '' (univ ×ˢ Metric.ball (0 : ℂ) 1))ᶜ :=
    (Manifold.continuous_tangent_zero (I := I) (p := fun x : M => x)
      continuous_id).continuousOn.congr fun x hx => by simp [hR0 x hx]
  have hclosed : IsClosed (V '' (univ ×ˢ Metric.ball (0 : ℂ) 1))ᶜ :=
    (hVo _ (isOpen_univ.prod Metric.isOpen_ball)).isClosed_compl
  have hcover : K ∪ (V '' (univ ×ˢ Metric.ball (0 : ℂ) 1))ᶜ = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases h : x ∈ V '' (univ ×ˢ Metric.ball (0 : ℂ) 1)
    · exact Or.inl (image_mono (prod_mono subset_rfl Metric.ball_subset_closedBall) h)
    · exact Or.inr h
  refine ⟨R, ?_, fun t z hz => hR (t, z) hz, fun x hx => dif_neg hx⟩
  rw [← continuousOn_univ, ← hcover]
  exact hon.union_of_isClosed hoff hKc hclosed

/-- **`(h e)⁻¹ = h⁻¹ e⁻¹`**, for manifolds bounded by tori.  Let `v` be the twist of the relative
vector field `u` along the core of a tube `V` away from the boundary.  The opposite of the class of
`u` is represented by a field `u'` whose twist `v'` along the reversed core, of the tube
`(t, z) ↦ V (-t, z)`, represents the opposite of the class of `v`: on the tube `u'` is `-u`, and the
radial parts of `v'` and of `-v` differ by a half turn of the discs. -/
theorem conj_mk_twist [FiniteDimensional ℝ E] [TopologicalSpace.MetrizableSpace M]
    [HasTorusBoundary I M] {V : ℝ × ℂ → M} (hV : ContMDiff 𝓘(ℝ, ℝ × ℂ) I 1 V)
    (hVo : IsOpenMap V) (hVi : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) I V p))
    (hVeq : ∀ p q, V p = V q ↔ ∃ k : ℤ, q = (p.1 + k, p.2)) (hVb : ∀ p, V p ∉ I.boundary M)
    {u v : ∀ x : M, TangentSpace I x} (hu : IsRelativeVectorField I u)
    (hv : IsRelativeVectorField I v) (h : IsTwistAlong V u v) :
    ∃ (u' v' : ∀ x : M, TangentSpace I x) (hu' : IsRelativeVectorField I u')
      (hv' : IsRelativeVectorField I v'), IsTwistAlong (fun p => V (-p.1, p.2)) u' v' ∧
        (mk u hu).conj = mk u' hu' ∧ (mk v hv).conj = mk v' hv' := by
  obtain ⟨R, hR, hRK, hR0⟩ := exists_radialField hV hVo hVeq 1
  obtain ⟨R', hR', hR'K, hR'0⟩ := exists_radialField hV hVo hVeq Complex.I
  obtain ⟨u₀, w, G, hw, hG, hGne, hG01, hGb⟩ := exists_isOppositeField hu
  set K := V '' (univ ×ˢ Metric.closedBall (0 : ℂ) 1) with hKdef
  -- a homotopy which turns near the boundary only: it is constant on the closed tube
  have hKc : IsClosed K := by
    have hQ : IsCompact (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1) :=
      isCompact_Icc.prod (isCompact_closedBall _ _)
    have hQK : V '' (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1) = K := by
      refine (image_mono (prod_mono (subset_univ _) subset_rfl)).antisymm ?_
      rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
      exact ⟨(Int.fract p.1, p.2), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hp⟩,
        (hVeq _ _).2 ⟨⌊p.1⌋, by ext <;> simp [Int.fract_add_floor]⟩⟩
    exact hQK ▸ (hQ.image hV.continuous).isClosed
  let _ : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  obtain ⟨s, hs0, hs1, hsI⟩ := exists_continuous_zero_one_of_isClosed hKc
    hVo.isOpen_range.isClosed_compl
    (disjoint_compl_right_iff_subset.2 (image_subset_range V _))
  let G' : ℝ → ∀ x : M, TangentSpace I x := fun t x => G (t * s x) x
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, t * s x ∈ Icc (0 : ℝ) 1 := fun t ht x =>
    ⟨mul_nonneg ht.1 (hsI x).1, mul_le_one₀ ht.2 (hsI x).1 (hsI x).2⟩
  have hG' : ContinuousOn (fun z : ℝ × M => (⟨z.2, G' z.1 z.2⟩ : TangentBundle I M))
      (Icc 0 1 ×ˢ univ) :=
    hG.comp (f := fun z : ℝ × M => (z.1 * s z.2, z.2)) (by fun_prop)
      fun z hz => ⟨hmem _ hz.1 _, mem_univ _⟩
  have hG'K : ∀ t, ∀ x ∈ K, G' t x = -u x := fun t x hx => by
    show G (t * s x) x = _
    rw [hs0 hx]
    simp [(hG01 x).1]
  have hG'b : ∀ t, ∀ x ∈ I.boundary M, G' t x = G t x := fun t x hx => by
    show G (t * s x) x = _
    rw [hs1 fun ⟨p, hp⟩ => hVb p (hp ▸ hx)]
    simp
  have hu' : IsOppositeField I u (G' 1) :=
    ⟨w, G', hw, hG', fun t ht x => hGne _ (hmem t ht x) x,
      fun x => ⟨by simp [G', (hG01 x).1], rfl⟩, fun t ht x hx => by rw [hG'b t x hx, hGb t ht x hx]⟩
  -- the homotopy of the twisted fields, with a half turn of the discs
  let F : ℝ → ∀ x : M, TangentSpace I x := fun t x =>
    G' t x + ((u x - v x) +
      ((1 - Real.cos (Real.pi * t)) • R x + (-Real.sin (Real.pi * t)) • R' x))
  have hFc : ContinuousOn (fun z : ℝ × M => (⟨z.2, F z.1 z.2⟩ : TangentBundle I M))
      (Icc 0 1 ×ˢ univ) := by
    have h1 := Manifold.continuous_tangent_smul_add_smul (p := fun q : ℝ × M => q.2)
      (a := fun q => 1 - Real.cos (Real.pi * q.1)) (b := fun q => -Real.sin (Real.pi * q.1))
      (hR.comp continuous_snd) (hR'.comp continuous_snd) (by fun_prop) (by fun_prop)
    have h2 := Manifold.continuous_tangent_smul_add_smul (p := fun q : ℝ × M => q.2)
      (hu.1.comp continuous_snd) (hv.1.comp continuous_snd) (continuous_const (y := (1 : ℝ)))
      (continuous_const (y := (-1 : ℝ)))
    have h3 := Manifold.continuous_tangent_smul_add_smul (p := fun q : ℝ × M => q.2) h2 h1
      (continuous_const (y := (1 : ℝ))) (continuous_const (y := (1 : ℝ)))
    have h4 := Manifold.continuousOn_tangent_smul_add_smul (p := fun q : ℝ × M => q.2) hG'
      h3.continuousOn (continuousOn_const (c := (1 : ℝ))) (continuousOn_const (c := (1 : ℝ)))
    simpa [F, sub_eq_add_neg] using h4
  -- its value on the tube
  let e : ℝ → ℂ → ℝ × ℂ := fun s z => (-Real.cos (Real.pi * ‖z‖),
    (Real.pi * Real.sinc (Real.pi * ‖z‖) : ℝ) •
      ((-(Real.cos (Real.pi * s) : ℂ) - (Real.sin (Real.pi * s) : ℂ) * Complex.I) * z))
  have hFK : ∀ s t z, ‖z‖ ≤ 1 →
      F s (V (t, z)) = mfderiv 𝓘(ℝ, ℝ × ℂ) I V (t, z) (e s z) := by
    intro s t z hz
    let D : ℝ × ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℂ) I V (t, z)
    have hF : F s (V (t, z)) = -v (V (t, z)) +
        ((1 - Real.cos (Real.pi * s)) • R (V (t, z)) +
          (-Real.sin (Real.pi * s)) • R' (V (t, z))) := by
      show G' s _ + _ = _
      rw [hG'K s _ (mem_image_of_mem V ⟨mem_univ _, mem_closedBall_zero_iff.2 hz⟩)]
      abel
    rw [hF, (h.1 t z hz).2, hRK t z hz, hR'K t z hz]
    show -D _ + ((1 - Real.cos (Real.pi * s)) • D _ + (-Real.sin (Real.pi * s)) • D _) = D _
    rw [← map_neg, ← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 1
    refine Prod.ext (by simp [e]) ?_
    simp only [e, Prod.snd_add, Prod.snd_neg, Prod.smul_snd, Complex.real_smul]
    push_cast
    ring
  have hFoff : ∀ t, ∀ x ∉ K, F t x = G' t x := fun t x hx => by
    have hvu : v x = u x := h.2 x fun t z hz hp =>
      hx ⟨(t, z), ⟨mem_univ _, mem_closedBall_zero_iff.2 hz⟩, hp.symm⟩
    simp [F, hvu, hR0 x hx, hR'0 x hx]
  have hFne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, F s x ≠ 0 := by
    intro s hs x h0
    by_cases hx : x ∈ K
    · obtain ⟨⟨t, z⟩, ⟨-, hz⟩, rfl⟩ := hx
      rw [hFK s t z (mem_closedBall_zero_iff.1 hz)] at h0
      have he : e s z = 0 := hVi (t, z) (h0.trans (map_zero _).symm)
      have hc : Real.cos (Real.pi * ‖z‖) = 0 := neg_eq_zero.1 (congrArg Prod.fst he)
      have hw := congrArg (fun p : ℝ × ℂ => ‖p.2‖) he
      have hunit : ∀ c d : ℝ, c ^ 2 + d ^ 2 = 1 → ‖-(c : ℂ) - (d : ℂ) * Complex.I‖ = 1 := by
        intro c d hcd
        rw [Complex.norm_def, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          mul_zero, Complex.ofReal_im, Complex.I_im, sub_self, sub_zero,
          Complex.sub_im, Complex.neg_im, Complex.mul_im, add_zero, neg_zero, zero_sub, mul_one]
        rw [Real.sqrt_eq_one]
        linarith
      have h1 := hunit (Real.cos (Real.pi * s)) (Real.sin (Real.pi * s))
        (Real.cos_sq_add_sin_sq _)
      simp only [e, norm_smul, norm_mul, h1, one_mul, Prod.snd_zero, norm_zero, Real.norm_eq_abs]
        at hw
      rcases eq_or_ne ‖z‖ 0 with hn | hn
      · rw [hn, mul_zero, Real.cos_zero] at hc
        exact one_ne_zero hc
      · rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hn)] at hw
        have hs : Real.sin (Real.pi * ‖z‖) = 0 := by
          simpa [Real.pi_ne_zero, norm_ne_zero_iff.1 hn] using hw
        have h2 := Real.sin_sq_add_cos_sq (Real.pi * ‖z‖)
        rw [hs, hc] at h2
        norm_num at h2
    · rw [hFoff s x hx] at h0
      exact hGne _ (hmem s hs x) x h0
  have hbK : ∀ x ∈ I.boundary M, x ∉ K := fun x hx ⟨p, _, hp⟩ => hVb p (hp ▸ hx)
  have hv' : IsOppositeField I v (F 1) := by
    refine ⟨w, F, hw, hFc, hFne, fun x => ⟨?_, rfl⟩, fun t ht x hx => ?_⟩
    · simp only [F, G', mul_zero, zero_mul, (hG01 x).1, Real.cos_zero, Real.sin_zero, sub_self,
        neg_zero, zero_smul, add_zero]
      abel
    · rw [hFoff t x (hbK x hx), hG'b t x hx, hGb t ht x hx,
        h.2 x fun t z _ hp => hVb (t, z) (hp ▸ hx)]
  refine ⟨G' 1, F 1, hu'.isRelativeVectorField hu, hv'.isRelativeVectorField hv,
    ⟨fun t z hz => ?_, fun x hx => ?_⟩, conj_mk_eq_of_isOppositeField hu hu',
    conj_mk_eq_of_isOppositeField hv hv'⟩
  · let L : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
      (-ContinuousLinearMap.fst ℝ ℝ ℂ).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)
    have hd : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) I (fun p => V (-p.1, p.2)) (t, z)
        ((mfderiv 𝓘(ℝ, ℝ × ℂ) I V (-t, z)).comp L) :=
      ((hV (-t, z)).mdifferentiableAt one_ne_zero).hasMFDerivAt.comp (t, z) L.hasMFDerivAt
    rw [hd.mfderiv]
    let D : ℝ × ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℂ) I V (-t, z)
    constructor
    · rw [hG'K 1 _ (mem_image_of_mem V ⟨mem_univ _, mem_closedBall_zero_iff.2 hz⟩)]
      show -(u (V (-t, z)) : E) = D (L (-1, 0))
      rw [(h.1 (-t) z hz).1]
      show -D (-1, 0) = _
      rw [← map_neg]
      congr 1
      simp [L]
    · show (F 1 (V (-t, z)) : E) = D (L _)
      rw [hFK 1 (-t) z hz]
      show D _ = _
      congr 1
      simp [L, e]
  · refine hFoff 1 x ?_
    rintro ⟨⟨t, z⟩, ⟨-, hz⟩, hp⟩
    exact hx (-t) z (mem_closedBall_zero_iff.1 hz) (by simpa using hp.symm)

end Twist

section ThickenedTorus

open Manifold.FlatTorus

/-- The map `(a, b) ↦ proj (b, a)` onto the torus `ℝ² / ℤ²`, paired with an end `e` of the
interval: a parametrisation of an end of the thickened torus whose first circles are those of
the second coordinate. -/
theorem isTorusParametrisation_end {e : unitInterval} (he : e = 0 ∨ e = 1) :
    IsTorusParametrisation ((𝓡 2).prod (𝓡∂ 1)) fun p : ℝ × ℝ =>
      (proj (p.2 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + p.1 • EuclideanSpace.single 1 1),
        e) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := thickenedTorus_end_parametrisation he
  exact ⟨h1, h2, h3, h4, h5⟩

/-- The thickened torus `T² × [0, 1]` is bounded by tori, its two ends. -/
theorem hasTorusBoundary_thickenedTorus :
    HasTorusBoundary ((𝓡 2).prod (𝓡∂ 1)) (Manifold.FlatTorus 2 × unitInterval) := by
  refine hasTorusBoundary_iff.2 fun x hx => ?_
  rw [boundary_product] at hx
  refine ⟨_, isTorusParametrisation_end hx.2, ?_⟩
  obtain ⟨z, hz⟩ := proj_surjective x.1
  refine ⟨(z 1, z 0), Prod.ext ?_ rfl⟩
  rw [← hz]
  refine congrArg proj ?_
  ext i
  fin_cases i <;> simp

attribute [local instance] hasTorusBoundary_thickenedTorus

/-- The field `∂/∂x₁` of the thickened torus is a canonical field of both ends, for the splitting
which puts the circles of the second coordinate first, and it is continuous. -/
theorem isCanonicalField_torusSecond :
    let w : ∀ x : Manifold.FlatTorus 2 × unitInterval, TangentSpace ((𝓡 2).prod (𝓡∂ 1)) x :=
      fun _ => ((EuclideanSpace.single 1 1, 0) :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
    IsCanonicalField ((𝓡 2).prod (𝓡∂ 1)) w ∧ Continuous fun x => (⟨x, w x⟩ :
      TangentBundle ((𝓡 2).prod (𝓡∂ 1)) (Manifold.FlatTorus 2 × unitInterval)) := by
  refine ⟨fun x hx => ?_, (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.comp
      (((isRelativeVectorField_torusFrame (1 : Fin 2)).1.comp continuous_fst).prodMk
        ((Manifold.continuous_tangent_zero (I := 𝓡∂ 1) (p := fun t : unitInterval => t)
          continuous_id).comp continuous_snd))⟩
  rw [boundary_product] at hx
  obtain ⟨z, hz⟩ := proj_surjective x.1
  refine ⟨_, isTorusParametrisation_end hx.2, ⟨(z 1, z 0), Prod.ext ?_ rfl⟩, fun p => ?_⟩
  · rw [← hz]
    refine congrArg proj ?_
    ext i
    fin_cases i <;> simp
  · let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1) +
        (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 1)
    have hd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod (𝓡∂ 1)) (fun p => (proj (L p), x.2)) p
        (((mfderiv (𝓡 2) (𝓡 2) proj (L p)).comp L).prod 0) :=
      ((((contMDiff_proj 1) (L p)).mdifferentiableAt one_ne_zero).hasMFDerivAt.comp p
        L.hasMFDerivAt).prodMk (hasMFDerivAt_const x.2 p)
    show _ = mfderiv _ _ (fun p => (proj (L p), x.2)) p (1, 0)
    rw [hd.mfderiv]
    show ((EuclideanSpace.single 1 1, 0) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
      ((mfderiv (𝓡 2) (𝓡 2) proj (L p) (L (1, 0)), 0) :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
    rw [mfderiv_proj]
    simp [L]
    rfl

/-- A tangent field of an end of the thickened torus which turns once along a coordinate circle
is not canonical: the coordinate field of a splitting into two circles does not turn. -/
theorem not_isCanonicalField_windingField
    {w : ∀ x : Manifold.FlatTorus 2 × unitInterval, TangentSpace ((𝓡 2).prod (𝓡∂ 1)) x}
    (hw : ∀ q, w (q, 0) =
      ((windingField ![0, 1] q, 0) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))) :
    ¬ IsCanonicalField ((𝓡 2).prod (𝓡∂ 1)) w := by
  intro h
  have hend := isTorusParametrisation_end (e := 0) (Or.inl rfl)
  set c' : ℝ × ℝ → Manifold.FlatTorus 2 × unitInterval := fun p =>
    (proj (p.2 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + p.1 • EuclideanSpace.single 1 1), 0)
    with hc'def
  have hc'surj : ∀ q, (q, (0 : unitInterval)) ∈ range c' := fun q => by
    obtain ⟨z, rfl⟩ := proj_surjective q
    refine ⟨(z 1, z 0), Prod.ext (congrArg proj ?_) rfl⟩
    ext i
    fin_cases i <;> simp
  obtain ⟨c, hc, hxc, hwc⟩ := h (proj 0, 0) (by
    rw [boundary_product]
    exact ⟨mem_univ _, Or.inl rfl⟩)
  have hr : range c = range c' := range_eq_of_mem_range (P := IsTorusParametrisation _)
    (fun _ h => h) hc hend hxc (hc'surj _)
  obtain ⟨V, hV, hVt, hV0, hV1⟩ := exists_homotopy_torus_coordinateFields hc.contMDiff
    hc.injective_mfderiv hc.apply_eq_iff hend.contMDiff hend.injective_mfderiv hend.apply_eq_iff hr
  let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1) +
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 1)
  have hdc' : ∀ p a, (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod (𝓡∂ 1)) c' p a :
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = (L a, 0) := by
    intro p a
    have hd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod (𝓡∂ 1))
        (fun p => (proj (L p), (0 : unitInterval))) p
        (((mfderiv (𝓡 2) (𝓡 2) proj (L p)).comp L).prod 0) :=
      ((((contMDiff_proj 1) (L p)).mdifferentiableAt one_ne_zero).hasMFDerivAt.comp p
        L.hasMFDerivAt).prodMk (hasMFDerivAt_const _ p)
    show mfderiv _ _ (fun p => (proj (L p), (0 : unitInterval))) p a = _
    rw [hd.mfderiv]
    show ((mfderiv (𝓡 2) (𝓡 2) proj (L p) (L a), 0) :
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = _
    rw [mfderiv_proj]
    rfl
  -- the first components join the winding field to a coordinate field without zeros
  let F : ℝ → ∀ q : Manifold.FlatTorus 2, TangentSpace (𝓡 2) q := fun t q =>
    Prod.fst (β := EuclideanSpace ℝ (Fin 1)) (V t (q, 0))
  have hF : Continuous fun z : ℝ × Manifold.FlatTorus 2 =>
      (⟨z.2, F z.1 z.2⟩ : TangentBundle (𝓡 2) (Manifold.FlatTorus 2)) :=
    continuous_fst.comp ((contMDiff_equivTangentBundleProd (I := 𝓡 2) (M := Manifold.FlatTorus 2)
      (I' := 𝓡∂ 1) (M' := unitInterval) (n := 0)).continuous.comp
      (hV.comp_continuous (f := fun z : ℝ × Manifold.FlatTorus 2 => (z.1, (z.2, 0)))
        (by fun_prop) fun z => ⟨mem_univ _, hr ▸ hc'surj z.2⟩))
  have hFne : ∀ t q, F t q ≠ 0 := fun t q h0 => by
    obtain ⟨p, hp⟩ := hc'surj q
    obtain ⟨a, ha, hVa⟩ := hVt t p
    have h1 : L a = 0 := by
      have h2 : F t q = L a := by
        show Prod.fst (β := EuclideanSpace ℝ (Fin 1)) (V t (q, 0)) = L a
        rw [← hp, hVa]
        exact congrArg Prod.fst (hdc' p a)
      exact h2.symm.trans h0
    refine ha (Prod.ext ?_ ?_)
    · simpa [L] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h1
    · simpa [L] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h1
  have hF0 : ∀ q, F 0 q = windingField ![0, 1] q := fun q => by
    obtain ⟨p, hp⟩ : (q, (0 : unitInterval)) ∈ range c := hr ▸ hc'surj q
    show Prod.fst (β := EuclideanSpace ℝ (Fin 1)) (V 0 (q, 0)) = _
    rw [← hp, hV0, ← hwc, hp, hw]
  have hF1 : ∀ q, F 1 q = torusFrame 1 q := fun q => by
    obtain ⟨p, hp⟩ := hc'surj q
    show Prod.fst (β := EuclideanSpace ℝ (Fin 1)) (V 1 (q, 0)) = _
    rw [← hp, hV1]
    refine (congrArg Prod.fst (hdc' p (1, 0))).trans ?_
    simp [L, torusFrame]
  have hnb : ∀ q : Manifold.FlatTorus 2, q ∉ (𝓡 2).boundary (Manifold.FlatTorus 2) :=
      fun q hq => by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hq
    exact absurd hq (notMem_empty q)
  have h1 : Homologous (𝓡 2) (windingField ![0, 1]) (torusFrame (1 : Fin 2)) := fun _ =>
    ⟨F, hF.continuousOn, fun t _ q _ => ⟨hFne t q, fun hq => absurd hq (hnb q)⟩,
      fun q _ => ⟨hF0 q, hF1 q⟩⟩
  have h2 : Homologous (𝓡 2) (torusFrame (1 : Fin 2)) (windingField 0) := fun _ =>
    ⟨fun t q => (1 - t) • torusFrame 1 q + t • torusFrame 0 q,
      (Manifold.continuous_tangent_smul_add_smul
        (p := fun z : ℝ × Manifold.FlatTorus 2 => z.2)
        ((contMDiff_torusFrame (1 : Fin 2)).continuous.comp continuous_snd)
        ((contMDiff_torusFrame (0 : Fin 2)).continuous.comp continuous_snd)
        (by fun_prop) (by fun_prop)).continuousOn,
      fun t _ q _ => ⟨fun h0 => by
        have h3 : (1 - t) • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
            t • EuclideanSpace.single 0 1 = 0 := h0
        have e0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h3
        have e1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h3
        simp at e0 e1
        linarith, fun hq => absurd hq (hnb q)⟩,
      fun q _ => ⟨by simp, by
        have hq : (windingField 0 q : EuclideanSpace ℝ (Fin 2)) = EuclideanSpace.single 0 1 := by
          obtain ⟨z, rfl⟩ := proj_surjective q
          exact (windingField_proj _ _).trans (PiLp.ext fun i => by fin_cases i <;> simp)
        simp only [sub_self, zero_smul, one_smul, zero_add]
        exact hq.symm⟩⟩
  have h3 := apply_eq_of_homologous_windingField (h1.trans h2) 1
  simp at h3

/-- **The opposite on the thickened torus.**  The field `(∂/∂x₀, (2 t - 1) ∂/∂t)` represents a
class equal to its opposite: it is turned to itself through `∂/∂x₁`, a canonical field of both
ends for the splitting by the other coordinate. -/
theorem conj_mk_cylinderField_torusFrame :
    (mk (cylinderField (torusFrame (0 : Fin 2)))
        (isRelativeVectorField_cylinderField (isRelativeVectorField_torusFrame 0))).conj =
      mk (cylinderField (torusFrame (0 : Fin 2)))
        (isRelativeVectorField_cylinderField (isRelativeVectorField_torusFrame 0)) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let w : ∀ x : Manifold.FlatTorus 2 × unitInterval, TangentSpace ((𝓡 2).prod (𝓡∂ 1)) x :=
    fun _ => ((e1, 0) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
  obtain ⟨hw, hwc⟩ : IsCanonicalField ((𝓡 2).prod (𝓡∂ 1)) w ∧ Continuous fun x => (⟨x, w x⟩ :
      TangentBundle ((𝓡 2).prod (𝓡∂ 1)) (Manifold.FlatTorus 2 × unitInterval)) :=
    isCanonicalField_torusSecond
  refine conj_mk_eq_of_isOppositeField _ (v := cylinderField (torusFrame (0 : Fin 2)))
    ⟨w, fun t x => -Real.cos (Real.pi * t) • cylinderField (torusFrame (0 : Fin 2)) x +
      Real.sin (Real.pi * t) • w x, hw,
      (Manifold.continuous_tangent_smul_add_smul
        (p := fun z : ℝ × (Manifold.FlatTorus 2 × unitInterval) => z.2)
        ((isRelativeVectorField_cylinderField (isRelativeVectorField_torusFrame 0)).1.comp
          continuous_snd) (hwc.comp continuous_snd) (by fun_prop) (by fun_prop)).continuousOn,
      fun t _ x h0 => ?_, fun x => ⟨by simp, by simp⟩, fun _ _ _ _ => rfl⟩
  have h1 : -Real.cos (Real.pi * t) • e0 + Real.sin (Real.pi * t) • e1 = 0 :=
    congrArg Prod.fst h0
  have hc : Real.cos (Real.pi * t) = 0 := by
    simpa [e0, e1] using congrArg (fun z => z 0) h1
  have hs : Real.sin (Real.pi * t) = 0 := by
    simpa [e0, e1] using congrArg (fun z => z 1) h1
  have h2 := Real.sin_sq_add_cos_sq (Real.pi * t)
  rw [hc, hs] at h2
  norm_num at h2

/-- The opposite turns only through fields of the circles of a splitting. On the thickened torus
the coordinate field turns the class of `(∂/∂x₀, (2 t - 1) ∂/∂t)` to itself, while the winding
field, which is also tangent to the ends and has no zeros, may not be used for the turn. -/
theorem conj_mk_cylinderField_and_not_windingField :
    (mk (cylinderField (torusFrame (0 : Fin 2)))
        (isRelativeVectorField_cylinderField (isRelativeVectorField_torusFrame 0))).conj =
      mk (cylinderField (torusFrame (0 : Fin 2)))
        (isRelativeVectorField_cylinderField (isRelativeVectorField_torusFrame 0)) ∧
      ∀ w : ∀ x : Manifold.FlatTorus 2 × unitInterval, TangentSpace ((𝓡 2).prod (𝓡∂ 1)) x,
        (∀ q, w (q, 0) =
          ((windingField ![0, 1] q, 0) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))) →
        ¬ IsCanonicalField ((𝓡 2).prod (𝓡∂ 1)) w :=
  ⟨conj_mk_cylinderField_torusFrame, fun _ => not_isCanonicalField_windingField⟩

/-- At an end of the thickened torus a vector is directed outwards exactly when its interval
component, in the chart which reads the interval as a half-line from that end, is negative. -/
theorem isOutward_thickenedTorus_end_iff {p : Manifold.FlatTorus 2 × unitInterval}
    (hp : p.2 = 0 ∨ p.2 = 1) (v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :
    IsOutward ((𝓡 2).prod (𝓡∂ 1)) p v ↔ v.2 0 < 0 := by
  rw [← isOutward_unitInterval_end_iff hp v.2]
  unfold IsOutward
  rw [extChartAt_prod, ModelWithCorners.range_prod, interior_prod_eq, (𝓡 2).range_eq_univ,
    interior_univ]
  exact ⟨fun h => h.mono fun _ hs => hs.2, fun h => h.mono fun _ hs => ⟨mem_univ _, hs⟩⟩

/-- **The opposite is not the identity for manifolds with boundary.**  On the thickened torus let
`u` be `sin (π t) W - cos (π t) ∂/∂t`, where `W` turns once along the second coordinate circle.
Read on an annulus `{1 / 2} × S¹ × [0, 1]` and capped by the poles it is a map of degree one of
the sphere; turned at the ends and negated, as the opposite, it has degree minus one. -/
theorem conj_ne_self_thickenedTorus :
    ∃ e : SmoothEulerStructure ((𝓡 2).prod (𝓡∂ 1)) (Manifold.FlatTorus 2 × unitInterval),
      e.conj ≠ e := by
  let W : ∀ q : Manifold.FlatTorus 2, TangentSpace (𝓡 2) q := windingField ![0, 1]
  let u : ∀ p : Manifold.FlatTorus 2 × unitInterval, TangentSpace ((𝓡 2).prod (𝓡∂ 1)) p :=
    fun p => ((Real.sin (Real.pi * p.2) • W p.1,
      -Real.cos (Real.pi * p.2) • (1 : TangentSpace (𝓡∂ 1) p.2)) :
      TangentSpace (𝓡 2) p.1 × TangentSpace (𝓡∂ 1) p.2)
  have h1t : ∀ (t : unitInterval) (a : ℝ),
      WithLp.ofLp (a • (1 : TangentSpace (𝓡∂ 1) t)) 0 = a * IntervalOverPoint.chartSign t :=
    fun t a => congrArg (a * ·) (IntervalOverPoint.one_tangent_coord t)
  have hu : IsRelativeVectorField ((𝓡 2).prod (𝓡∂ 1)) u := by
    have hW := isRelativeVectorField_windingField ![0, 1]
    refine ⟨?_, fun p h0 => ?_, fun p hp => ?_⟩
    · have h1 : Continuous fun p : Manifold.FlatTorus 2 × unitInterval =>
          (⟨p.1, Real.sin (Real.pi * p.2) • W p.1⟩ : TangentBundle (𝓡 2) _) := by
        simpa using Manifold.continuous_tangent_smul_add_smul
          (p := fun p : Manifold.FlatTorus 2 × unitInterval => p.1)
          (a := fun p => Real.sin (Real.pi * p.2)) (b := fun _ => (0 : ℝ))
          (hW.1.comp continuous_fst) (hW.1.comp continuous_fst) (by fun_prop) continuous_const
      have h2 : Continuous fun p : Manifold.FlatTorus 2 × unitInterval =>
          (⟨p.2, -Real.cos (Real.pi * p.2) • (1 : TangentSpace (𝓡∂ 1) p.2)⟩ :
            TangentBundle (𝓡∂ 1) unitInterval) := by
        have h := continuous_unitInterval_one.comp
          (continuous_snd (X := Manifold.FlatTorus 2) (Y := unitInterval))
        simpa using Manifold.continuous_tangent_smul_add_smul
          (p := fun p : Manifold.FlatTorus 2 × unitInterval => p.2)
          (a := fun p => -Real.cos (Real.pi * p.2)) (b := fun _ => (0 : ℝ))
          h h (by fun_prop) continuous_const
      exact (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.comp (h1.prodMk h2)
    · have hs : Real.sin (Real.pi * p.2) = 0 :=
        (smul_eq_zero.1 (congrArg Prod.fst h0)).resolve_right (hW.2.1 p.1)
      have hc : -Real.cos (Real.pi * p.2) = 0 :=
        (smul_eq_zero.1 (congrArg Prod.snd h0)).resolve_right (unitInterval_one_ne_zero p.2)
      have h := Real.sin_sq_add_cos_sq (Real.pi * p.2)
      rw [hs, neg_eq_zero.1 hc] at h
      norm_num at h
    · rw [boundary_product] at hp
      refine (isOutward_thickenedTorus_end_iff hp.2 _).2 ?_
      refine lt_of_eq_of_lt (h1t p.2 _) ?_
      have ht : p.2 = 0 ∨ p.2 = 1 := hp.2
      rcases ht with h | h <;> simp [h, IntervalOverPoint.chartSign]
  refine ⟨mk u hu, fun heq => ?_⟩
  let w : ∀ x : Manifold.FlatTorus 2 × unitInterval, TangentSpace ((𝓡 2).prod (𝓡∂ 1)) x :=
    fun _ => ((EuclideanSpace.single 1 1, 0) :
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
  obtain ⟨hw, hwc⟩ : IsCanonicalField ((𝓡 2).prod (𝓡∂ 1)) w ∧ Continuous fun x => (⟨x, w x⟩ :
      TangentBundle ((𝓡 2).prod (𝓡∂ 1)) (Manifold.FlatTorus 2 × unitInterval)) :=
    isCanonicalField_torusSecond
  obtain ⟨G, hG, hGne, hG0, hGb⟩ := exists_turn hu hwc fun x hx Z hZ a b hab h0 => by
    rw [boundary_product] at hx
    have hZ' := (isOutward_thickenedTorus_end_iff hx.2 Z).1 hZ
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) => z.2 0) h0
    have ha : a = 0 := by
      have : a * WithLp.ofLp (Prod.snd (α := EuclideanSpace ℝ (Fin 2)) Z) 0 + b * 0 = 0 := h1
      rw [mul_zero, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_right hZ'.ne
    have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) => z.1 1) h0
    have h3 : a * WithLp.ofLp (Prod.fst (β := EuclideanSpace ℝ (Fin 1)) Z) 1 +
        b * WithLp.ofLp (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 0 := h2
    simp [ha] at h3
    exact hab.elim (fun h => h ha) (fun h => h h3)
  have hv : IsOppositeField ((𝓡 2).prod (𝓡∂ 1)) u (G 1) :=
    ⟨w, G, hw, hG.continuousOn, hGne, fun x => ⟨hG0 x, rfl⟩, fun t _ => hGb t⟩
  rw [conj_mk_eq_of_isOppositeField hu hv, mk_eq_mk_iff] at heq
  obtain ⟨F, hF, hFne, hF01⟩ := heq (proj 0, ⟨1 / 2, by norm_num, by norm_num⟩)
  -- the annulus, and tangent vectors read in `ℝ³` along it
  let σ : Circle → Manifold.FlatTorus 2 := fun c i =>
    if i = 0 then ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
    else (AddCircle.homeomorphCircle one_ne_zero).symm c
  have hσc : Continuous σ := continuous_pi fun i => by
    show Continuous fun c : Circle => if i = 0 then ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
      else (AddCircle.homeomorphCircle one_ne_zero).symm c
    by_cases h : i = 0
    · simp only [h, if_true]
      exact continuous_const
    · simp only [h, if_false]
      exact Homeomorph.continuous _
  have hσW : ∀ c : Circle, (W (σ c) : EuclideanSpace ℝ (Fin 2)) = !₂[(c : ℂ).re, (c : ℂ).im] := by
    intro c
    have h : torusPhase ![0, 1] (σ c) = (c : ℂ) := by
      show UnitAddTorus.mFourier ![0, 1] (σ c) = (c : ℂ)
      simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, fourier_zero, one_mul, fourier_one]
      simp only [σ, show (1 : Fin 2) ≠ 0 by decide, if_false]
      rw [← AddCircle.homeomorphCircle_apply one_ne_zero, Homeomorph.apply_symm_apply]
    show (!₂[(torusPhase ![0, 1] (σ c)).re, (torusPhase ![0, 1] (σ c)).im] :
      EuclideanSpace ℝ (Fin 2)) = _
    rw [h]
  have : PreconnectedSpace (Manifold.FlatTorus 2) := ⟨by
    rw [← connectedComponent_flatTorus (proj 0)]
    exact isPreconnected_connectedComponent⟩
  have hmem : ∀ z : Circle × unitInterval, (σ z.1, z.2) ∈ connectedComponent
      ((proj 0, ⟨1 / 2, by norm_num, by norm_num⟩) : Manifold.FlatTorus 2 × unitInterval) \
        {(proj 0, ⟨1 / 2, by norm_num, by norm_num⟩)} := by
    refine fun z => ⟨by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial, fun h => ?_⟩
    have h1 : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) :=
      congrFun (congrArg Prod.fst (mem_singleton_iff.1 h)) 0
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_iff_sub_mem).1 h1)
    have h2 : (2 : ℝ) * n = 1 := by
      rw [zsmul_eq_mul, mul_one, sub_zero] at hn
      linarith
    have h3 : (2 * n : ℤ) = 1 := by exact_mod_cast h2
    omega
  let rd : TangentBundle ((𝓡 2).prod (𝓡∂ 1)) (Manifold.FlatTorus 2 × unitInterval) →
      EuclideanSpace ℝ (Fin 3) := fun x =>
    !₂[(Prod.fst (β := EuclideanSpace ℝ (Fin 1)) x.2 : EuclideanSpace ℝ (Fin 2)) 0,
      (Prod.fst (β := EuclideanSpace ℝ (Fin 1)) x.2 : EuclideanSpace ℝ (Fin 2)) 1,
      IntervalOverPoint.chartSign x.1.2 *
        (Prod.snd (α := EuclideanSpace ℝ (Fin 2)) x.2 : EuclideanSpace ℝ (Fin 1)) 0]
  have hrd : Continuous rd := by
    have h := (contMDiff_equivTangentBundleProd (I := 𝓡 2) (M := Manifold.FlatTorus 2)
      (I' := 𝓡∂ 1) (M' := unitInterval) (n := 0)).continuous
    have h1 := continuous_tangentBundle_snd.comp (continuous_fst.comp h)
    have h2 := (continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).continuous.comp
      (contMDiff_subtypeVal_Icc.continuous_tangentMap
        (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)))).comp (continuous_snd.comp h)
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (0 : Fin 2)).continuous.comp h1
    · exact (EuclideanSpace.proj (1 : Fin 2)).continuous.comp h1
    · exact h2.congr fun x => IntervalOverPoint.mfderiv_subtypeVal x.1.2 _
  let R : (∀ x : Manifold.FlatTorus 2 × unitInterval, TangentSpace ((𝓡 2).prod (𝓡∂ 1)) x) →
      Circle × unitInterval → EuclideanSpace ℝ (Fin 3) := fun X z =>
    rd ⟨(σ z.1, z.2), X (σ z.1, z.2)⟩
  have hRne : ∀ X z, X (σ z.1, z.2) ≠ 0 → R X z ≠ 0 := by
    intro X z hX h0
    refine hX (Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_))
    · fin_cases i
      · exact congrArg (fun r : EuclideanSpace ℝ (Fin 3) => r 0) h0
      · exact congrArg (fun r : EuclideanSpace ℝ (Fin 3) => r 1) h0
    · rw [Subsingleton.elim i 0]
      exact (mul_eq_zero.1 (congrArg (fun r : EuclideanSpace ℝ (Fin 3) => r 2) h0)).resolve_left
        (IntervalOverPoint.chartSign_ne_zero _)
  have hRu : ∀ z, R u z = latitudeMap z := by
    intro z
    have hW0 := hσW z.1
    ext i
    fin_cases i
    · show Real.sin (Real.pi * z.2) * WithLp.ofLp (W (σ z.1)) 0 = _
      rw [hW0]
      simp [latitudeMap]
    · show Real.sin (Real.pi * z.2) * WithLp.ofLp (W (σ z.1)) 1 = _
      rw [hW0]
      simp [latitudeMap]
    · show IntervalOverPoint.chartSign z.2 * WithLp.ofLp
        (-Real.cos (Real.pi * z.2) • (1 : TangentSpace (𝓡∂ 1) z.2)) 0 = _
      rw [h1t, mul_comm (-Real.cos _), ← mul_assoc, IntervalOverPoint.chartSign_mul_self, one_mul]
      simp [latitudeMap]
  -- the turn
  obtain ⟨a, b, ha, hb, hab⟩ := homotopic_capMap (J := fun s => R (G s))
    (hrd.comp (hG.comp (f := fun z : unitInterval × Circle × unitInterval =>
      ((z.1 : ℝ), (σ z.2.1, z.2.2))) (by fun_prop)))
    (P := fun s q => !₂[0, Real.sin (Real.pi * s), -Real.cos (Real.pi * s) * q 2]) (by fun_prop)
    (fun s z => hRne _ z (hGne s s.2 _)) (fun s q c l hl => by
      have key : ∀ e : unitInterval, e = 0 ∨ e = 1 → R (G s) (c, e) =
          !₂[0, Real.sin (Real.pi * s), -Real.cos (Real.pi * s) * (2 * (e : ℝ) - 1)] := by
        intro e he
        have hbd : ((σ c, e) : Manifold.FlatTorus 2 × unitInterval) ∈
            ((𝓡 2).prod (𝓡∂ 1)).boundary _ := by
          rw [boundary_product]
          exact ⟨mem_univ _, he⟩
        have hu' := hRu (c, e)
        show rd ⟨_, G s (σ c, e)⟩ = _
        rw [hGb s _ hbd]
        ext i
        fin_cases i
        · show -Real.cos (Real.pi * s) * R u (c, e) 0 + Real.sin (Real.pi * s) * 0 = _
          rw [hu']
          rcases he with rfl | rfl <;> simp [latitudeMap]
        · show -Real.cos (Real.pi * s) * R u (c, e) 1 + Real.sin (Real.pi * s) * 1 = _
          rw [hu']
          rcases he with rfl | rfl <;> simp [latitudeMap]
        · show IntervalOverPoint.chartSign e * (-Real.cos (Real.pi * s) * _ +
            Real.sin (Real.pi * s) * 0) = _
          rw [mul_zero, add_zero, mul_left_comm]
          show -Real.cos (Real.pi * s) * R u (c, e) 2 = _
          rw [hu']
          rcases he with rfl | rfl <;> (simp [latitudeMap]; try norm_num)
      have fin : ∀ e : unitInterval, e = 0 ∨ e = 1 → (0 < (2 * (e : ℝ) - 1) * q 2) →
          l • R (G s) (c, e) + (1 - l) •
            !₂[0, Real.sin (Real.pi * s), -Real.cos (Real.pi * s) * q 2] ≠ 0 := by
        intro e he hpos h0
        rw [key e he] at h0
        have h1 : Real.sin (Real.pi * s) = 0 := by
          have := congrArg (fun r : EuclideanSpace ℝ (Fin 3) => r 1) h0
          simp at this
          linarith
        have h2 : Real.cos (Real.pi * s) * (l * (2 * (e : ℝ) - 1) + (1 - l) * q 2) = 0 := by
          have := congrArg (fun r : EuclideanSpace ℝ (Fin 3) => r 2) h0
          simp at this
          linear_combination -this
        have h3 := Real.sin_sq_add_cos_sq (Real.pi * s)
        have h4 : Real.cos (Real.pi * s) ≠ 0 := fun h => by rw [h1, h] at h3; norm_num at h3
        have h5 := (mul_eq_zero.1 h2).resolve_left h4
        rcases he with rfl | rfl <;> norm_num at hpos h5 <;>
          rcases hl.2.eq_or_lt with rfl | h <;> nlinarith [hl.1]
      exact ⟨fun h => fin 1 (Or.inr rfl) (by norm_num; linarith),
        fun h => fin 0 (Or.inl rfl) (by norm_num; linarith)⟩)
  -- the homology
  obtain ⟨b', d, hb', hd, hbd⟩ := homotopic_capMap (J := fun s => R (F s))
    (hrd.comp (hF.comp_continuous (f := fun z : unitInterval × Circle × unitInterval =>
      ((z.1 : ℝ), (σ z.2.1, z.2.2))) (by fun_prop) fun z => ⟨z.1.2, hmem z.2⟩))
    (P := fun _ => axisMap) (continuous_axisMap.comp continuous_snd)
    (fun s z => hRne _ z (hFne s s.2 _ (hmem z)).1) (fun s q c l hl => by
      have key : ∀ e : unitInterval, e = 0 ∨ e = 1 → 0 < (2 * (e : ℝ) - 1) * R (F s) (c, e) 2 := by
        intro e he
        have hbd : ((σ c, e) : Manifold.FlatTorus 2 × unitInterval) ∈
            ((𝓡 2).prod (𝓡∂ 1)).boundary _ := by
          rw [boundary_product]
          exact ⟨mem_univ _, he⟩
        have h := (isOutward_thickenedTorus_end_iff he _).1
          ((hFne s s.2 _ (hmem (c, e))).2 hbd)
        show 0 < (2 * (e : ℝ) - 1) * (IntervalOverPoint.chartSign e * _)
        rcases he with rfl | rfl <;> norm_num [IntervalOverPoint.chartSign] <;> exact h
      have fin : ∀ e : unitInterval, e = 0 ∨ e = 1 → (0 < (2 * (e : ℝ) - 1) * q 2) →
          l • R (F s) (c, e) + (1 - l) • axisMap q ≠ 0 := by
        intro e he hpos h0
        have := congrArg (fun r : EuclideanSpace ℝ (Fin 3) => r 2) h0
        simp [axisMap] at this
        have h1 := key e he
        rcases he with rfl | rfl <;> norm_num at hpos h1 <;>
          rcases hl.2.eq_or_lt with rfl | h <;> nlinarith [hl.1]
      exact ⟨fun h => fin 1 (Or.inr rfl) (by norm_num; linarith),
        fun h => fin 0 (Or.inl rfl) (by norm_num; linarith)⟩)
  -- the two ends
  let i : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      {x : EuclideanSpace ℝ (Fin 3) // x ≠ 0}) :=
    ⟨fun q => ⟨q, ne_zero_of_mem_unit_sphere q⟩, by fun_prop⟩
  let n : C({x : EuclideanSpace ℝ (Fin 3) // x ≠ 0}, {x : EuclideanSpace ℝ (Fin 3) // x ≠ 0}) :=
    ⟨fun x => ⟨-x.1, neg_ne_zero.2 x.2⟩, by fun_prop⟩
  have hbb : b = b' := by
    refine ContinuousMap.ext fun q => Subtype.ext ?_
    rw [hb, hb']
    simp only [Icc.coe_one, Icc.coe_zero, mul_one, Real.sin_pi, Real.cos_pi, neg_neg, one_mul]
    simp only [capMap, R, axisMap]
    rw [(hF01 _ (hmem (capAngle (q : EuclideanSpace ℝ (Fin 3)),
      capHeight (q : EuclideanSpace ℝ (Fin 3))))).1]
  have hdi : d.Homotopic i := homotopic_capMap_latitude d fun q => by
    rw [hd]
    simp only [Icc.coe_one, capMap]
    congr 2
    rw [← hRu]
    exact congrArg rd (congrArg (Bundle.TotalSpace.mk _) (hF01 _ (hmem _)).2)
  have hna : (n.comp a).Homotopic i := homotopic_capMap_latitude _ fun q => by
    show -(a q : EuclideanSpace ℝ (Fin 3)) = _
    rw [ha]
    have hR0 : ∀ z, R (G 0) z = -latitudeMap z := by
      intro z
      rw [← hRu]
      show rd ⟨_, G 0 _⟩ = -rd ⟨_, u _⟩
      rw [hG0]
      ext i
      fin_cases i
      · rfl
      · rfl
      · exact mul_neg _ _
    simp only [capMap, Icc.coe_zero, mul_zero, Real.sin_zero, Real.cos_zero]
    rw [hR0]
    ext i
    fin_cases i <;> (simp [axisMap]; try ring)
  have hnn : ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      {x : EuclideanSpace ℝ (Fin 3) // x ≠ 0}), n.comp (n.comp f) = f := fun f =>
    ContinuousMap.ext fun q => Subtype.ext (neg_neg _)
  have hai : a.Homotopic (n.comp i) :=
    hnn a ▸ (ContinuousMap.Homotopic.refl n).comp hna
  obtain ⟨K⟩ := ((hdi.symm.trans hbd.symm).trans (hbb ▸ hab.symm)).trans hai
  have hdet := SphereDegree.det_eq_one_of_homotopy
    (LinearIsometryEquiv.neg ℝ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (fun z => (K z : EuclideanSpace ℝ (Fin 3))) (by fun_prop) (fun z => (K z).2)
    (fun q => by rw [K.apply_zero]; rfl) (fun q => by rw [K.apply_one]; rfl)
  have h1 : ((LinearIsometryEquiv.neg ℝ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin 3)).toLinearEquiv :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = (-1 : ℝ) • LinearMap.id :=
    LinearMap.ext fun x => by simp
  rw [h1, LinearMap.det_smul, LinearMap.det_id] at hdet
  norm_num at hdet

/-- The half-space is Hausdorff. -/
theorem t2Space_halfSpace : T2Space (EuclideanHalfSpace 3) :=
  inferInstanceAs (T2Space (Subtype _))

attribute [local instance] t2Space_halfSpace

/-- The half-space of dimension three is not bounded by tori: its boundary is a plane, which is
not compact. -/
theorem not_hasTorusBoundary_halfSpace :
    ¬ HasTorusBoundary (𝓡∂ 3) (EuclideanHalfSpace 3) := by
  intro h
  obtain ⟨c, hc, -⟩ := h.exists_parametrisation 0
    ((Manifold.euclideanHalfSpace_mem_boundary_iff _).2 rfl)
  obtain ⟨φ, hφ⟩ := exists_homeomorph_range hc.contMDiff.continuous hc.apply_eq_iff
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hcomp : IsCompact (range c) := by
    rw [show range c = range fun t => (φ t : EuclideanHalfSpace 3) by
      rw [show (fun t => (φ t : EuclideanHalfSpace 3)) = Subtype.val ∘ φ from rfl, range_comp,
        φ.range_coe, image_univ, Subtype.range_coe]]
    exact isCompact_range (continuous_subtype_val.comp φ.continuous)
  let plane : EuclideanSpace ℝ (Fin 3) → EuclideanHalfSpace 3 := fun v =>
    ⟨v - v 0 • EuclideanSpace.single 0 1, le_of_eq (by simp)⟩
  have hplane : Continuous plane := (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 3) =>
    v - v 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)).subtype_mk _
  have hmem : ∀ v, plane v ∈ (𝓡∂ 3).boundary (EuclideanHalfSpace 3) := fun v =>
    (Manifold.euclideanHalfSpace_mem_boundary_iff _).2 (by simp [plane])
  have hopen : IsOpen (plane ⁻¹' range c) := by
    refine isOpen_iff_mem_nhds.2 fun a ha => ?_
    obtain ⟨p, hp⟩ := ha
    exact tendsto_nhdsWithin_iff.2 ⟨hplane.continuousAt, Filter.Eventually.of_forall hmem⟩
      (hp ▸ hc.range_mem_nhdsWithin p)
  have huniv : plane ⁻¹' range c = univ := by
    refine IsClopen.eq_univ ⟨hcomp.isClosed.preimage hplane, hopen⟩ ⟨(c 0).1, 0, ?_⟩
    apply Subtype.ext
    have h0 : (c 0).1 0 = 0 :=
      (Manifold.euclideanHalfSpace_mem_boundary_iff _).1 (hc.mem_boundary 0)
    simp [plane, h0]
  obtain ⟨C, hC⟩ := (hcomp.image (f := fun x : EuclideanHalfSpace 3 => x.1 1)
    (by fun_prop)).bddAbove
  have h1 := hC ⟨plane ((C + 1) • EuclideanSpace.single 1 1), (huniv.symm ▸ mem_univ _ :
    (C + 1) • EuclideanSpace.single 1 1 ∈ plane ⁻¹' range c), rfl⟩
  simp [plane] at h1
  linarith

end ThickenedTorus

section SphereTimesCircle

open Metric

/-- **The closed three-manifold `S¹ × S²`.**  The class of the field along the circles differs
from its opposite.  A homotopy between the two fields, restricted to a sphere `{1} × S²` which
avoids the removed point and read through the differential of `(z, q) ↦ (1 + Im z) q`, would
join the identity of the sphere to the antipodal map through maps without zeros to the space. -/
theorem conj_ne_self_circle_prod_sphere :
    ∃ e : SmoothEulerStructure ((𝓡 1).prod (𝓡 2))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), e.conj ≠ e := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere
      (by rw [← Module.finrank_eq_rank]; norm_num) 0 zero_le_one)
  let S := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let v : GroupLieAlgebra (𝓡 1) Circle := Manifold.circleExpVelocity 0
  have hv : v ≠ 0 := Manifold.circleExpVelocity_ne_zero 0
  let u : ∀ x : Circle × S, TangentSpace ((𝓡 1).prod (𝓡 2)) x := fun x =>
    ((mulInvariantVectorField (I := 𝓡 1) v x.1, 0) :
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2))
  have hu : IsRelativeVectorField ((𝓡 1).prod (𝓡 2)) u := by
    refine ⟨?_, fun x h => Manifold.mulInvariantVectorField_ne_zero hv x.1 (congrArg Prod.fst h),
      fun x hx => ?_⟩
    · exact (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.comp
        (((Manifold.continuous_mulInvariantVectorField v).comp continuous_fst).prodMk
          (((Manifold.continuous_tangent_zero (I := 𝓡 2) (p := fun x : S => x)
            continuous_id)).comp continuous_snd))
    · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
      exact absurd hx (notMem_empty x)
  refine ⟨mk u hu, fun h => ?_⟩
  rw [conj_mk, mk_eq_mk_iff] at h
  have hne1 : Circle.exp Real.pi ≠ Circle.exp 0 := by
    intro h'
    have h'' := congrArg (fun z : Circle => (z : ℂ).re) h'
    norm_num [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at h''
  obtain ⟨q₀⟩ : Nonempty S := inferInstance
  obtain ⟨F, hF, hFne, hF01⟩ := h (Circle.exp Real.pi, q₀)
  have hmem : ∀ q : S, ((Circle.exp 0, q) : Circle × S) ∈
      connectedComponent (Circle.exp Real.pi, q₀) \ {(Circle.exp Real.pi, q₀)} := fun q => by
    refine ⟨?_, fun h' => hne1 (congrArg Prod.fst h').symm⟩
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial
  -- the map whose differential identifies the tangent spaces along the sphere with `ℝ³`
  let g : Circle → ℝ := fun z => 1 + (z : ℂ).im
  have hg : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ g := by
    have h1 : ContDiff ℝ ∞ fun z : ℂ => 1 + z.im := contDiff_const.add Complex.imCLM.contDiff
    exact h1.contMDiff.comp Manifold.contMDiff_circle_coe
  let f : Circle × S → EuclideanSpace ℝ (Fin 3) := fun x => g x.1 • (x.2 : EuclideanSpace ℝ (Fin 3))
  have hf : ContMDiff ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ f :=
    (hg.comp contMDiff_fst).smul (contMDiff_coe_sphere.comp contMDiff_snd)
  let Dg : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := mfderiv (𝓡 1) 𝓘(ℝ, ℝ) g (Circle.exp 0)
  have hg1 : Dg (Manifold.circleExpVelocity 0) = 1 := by
    have h1 := Manifold.mvfderiv_circleExpVelocity (f := g) (t := 0)
      ((hg _).mdifferentiableAt (by norm_num))
    have h2 : g ∘ Circle.exp = fun t : ℝ => 1 + Real.sin t := funext fun t => by
      simp [g, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    rw [h2] at h1
    have h3 : deriv (fun t : ℝ => 1 + Real.sin t) 0 = 1 := by
      simp
    exact h1.trans h3
  let D : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun q =>
    mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun r : S => (r : EuclideanSpace ℝ (Fin 3))) q
  let Df : S → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) := fun q =>
    mfderiv ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f (Circle.exp 0, q)
  -- the differential at the points of the sphere
  have hDf : ∀ q a b, Df q (a, b) = Dg a • (q : EuclideanSpace ℝ (Fin 3)) + D q b := by
    intro q a b
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      ContinuousLinearMap.toSpanSingleton ℝ (q : EuclideanSpace ℝ (Fin 3))
    have h1 : mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun z : Circle => f (z, q))
        (Circle.exp 0) = L.comp Dg :=
      (L.hasMFDerivAt.comp (Circle.exp 0)
        ((hg _).mdifferentiableAt (by norm_num)).hasMFDerivAt).mfderiv
    have h2 : (fun r : S => f (Circle.exp 0, r)) = fun r : S => (r : EuclideanSpace ℝ (Fin 3)) :=
      funext fun r => by simp [f, g]
    refine (mfderiv_prod_eq_add_apply (p := ((Circle.exp 0, q) : Circle × S)) (v := (a, b))
      ((hf _).mdifferentiableAt (by norm_num))).trans ?_
    show (mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun z : Circle => f (z, q))
      (Circle.exp 0) : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 3)) a +
      (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun r : S => f (Circle.exp 0, r)) q :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3)) b = _
    rw [h1, h2]
    rfl
  have hinj : ∀ q : S, Function.Injective (Df q) := by
    intro q
    refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨a, b⟩ hz
    rw [hDf] at hz
    obtain ⟨c, rfl⟩ := Manifold.exists_eq_smul_circleExpVelocity 0 a
    rw [map_smul, hg1, smul_eq_mul, mul_one] at hz
    have h5 : D q b ∈ (ℝ ∙ (q : EuclideanSpace ℝ (Fin 3)))ᗮ := by
      rw [← range_mvfderiv_subtypeVal (n := 2) q]
      exact ⟨b, rfl⟩
    have h6 : c = 0 := by
      have h7 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 h5
      have h8 := congrArg (inner ℝ (q : EuclideanSpace ℝ (Fin 3))) hz
      rw [inner_add_right, h7, inner_smul_right, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere q, inner_zero_right] at h8
      simpa using h8
    rw [h6, zero_smul, zero_add] at hz
    have h9 : b = 0 :=
      injective_mvfderiv_subtypeVal_sphere (n := 2) q (hz.trans (map_zero (D q)).symm)
    rw [h6, h9, zero_smul]
    rfl
  let Φ : unitInterval × S → EuclideanSpace ℝ (Fin 3) := fun p =>
    -Df p.2 (F p.1 (Circle.exp 0, p.2))
  have hΦ : Continuous Φ := by
    refine Continuous.neg ?_
    exact (continuous_snd.comp
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))).continuous).comp
      ((hf.continuous_tangentMap (by norm_num)).comp
        (hF.comp_continuous (f := fun p : unitInterval × S => ((p.1 : ℝ), (Circle.exp 0, p.2)))
          (by fun_prop) fun p => ⟨p.1.2, hmem p.2⟩))
  have hval : ∀ q : S, Df q (u (Circle.exp 0, q)) = q := by
    intro q
    refine (hDf q _ _).trans ?_
    have h1 : mulInvariantVectorField (I := 𝓡 1) v (Circle.exp 0) = v := by
      have hid : (fun x : Circle => Circle.exp 0 * x) = id :=
        funext fun x => by simp [Circle.exp_zero]
      show mfderiv (𝓡 1) (𝓡 1) (fun x : Circle => Circle.exp 0 * x) 1 v = v
      rw [hid, mfderiv_id]
      rfl
    rw [h1, hg1, one_smul, map_zero, add_zero]
  have hdet := SphereDegree.det_eq_one_of_homotopy
    (LinearIsometryEquiv.neg ℝ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) Φ hΦ
    (fun p => neg_ne_zero.2 fun h0 =>
      (hFne p.1 p.1.2 _ (hmem p.2)).1 (hinj p.2 (h0.trans (map_zero _).symm)))
    (fun q => ?_) (fun q => ?_)
  · have h1 : ((LinearIsometryEquiv.neg ℝ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ]
        EuclideanSpace ℝ (Fin 3)).toLinearEquiv :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = (-1 : ℝ) • LinearMap.id :=
      LinearMap.ext fun x => by simp
    rw [h1, LinearMap.det_smul, LinearMap.det_id] at hdet
    norm_num at hdet
  · show -Df q (F 0 (Circle.exp 0, q)) = q
    rw [(hF01 _ (hmem q)).1]
    show -Df q (-(u (Circle.exp 0, q))) = q
    exact ((congrArg Neg.neg (map_neg (Df q) _)).trans (neg_neg _)).trans (hval q)
  · show -Df q (F 1 (Circle.exp 0, q)) = _
    rw [(hF01 _ (hmem q)).2]
    exact congrArg Neg.neg (hval q)

end SphereTimesCircle

end SmoothEulerStructure

end
