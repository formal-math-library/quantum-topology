/-
Tests for coarse equivalence and ambient isotopy of subsets.
-/
import Canon.Knot.Ambient
import Canon.Lemmas.Knot.AmbientWitnesses
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Knot.TrefoilGroup
import Canon.Lemmas.Knot.TrefoilMirror
import Canon.Lemmas.Skein.AmbientIsotopyStages
import Canon.Knot.PiecewiseLinear
import Canon.MarkedSurface.CurveDiagram
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Tests for `Knot.CoarseEquivalent` and `Knot.AmbientIsotopic`

Both relations are equivalence relations; ambient isotopy implies coarse equivalence, and coarse
equivalence implies that the sets and their complements are homeomorphic and that their connected
components, and what remains without them, correspond. Examples: a trefoil and
its mirror image are coarsely equivalent, in `ℝ³` and in `S³`; round circles in `ℝ³` of any centre
and radius, and two great circles of `S³`, are ambient isotopic. Non-examples: a circle and a pair
of circles are not coarsely equivalent; the trefoil is not coarsely equivalent to the round
circle; on the real line the set `{0} ∪ [1, 2]` is coarsely equivalent to its mirror image but not
ambient isotopic to it. Isotopic links in a finite-dimensional normed space have ambient isotopic
images; in particular links in `ℝ³` with the same diagram do. Subsets of a manifold that are
ambient isotopic through diffeomorphisms with compact support are ambient isotopic, and two
parallel lines of the plane show that the converse fails; piecewise linearly ambient isotopic
subsets of `S³` are ambient isotopic; ambient isotopy on a marked surface without marked points
is ambient isotopy, and a marked point on the line shows that marked points restrict it.
-/

namespace Knot

open AmbientWitness

open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M]

/-! ### Coarse equivalence -/

/-- Coarse equivalence is an equivalence relation on the subsets of a space. -/
theorem coarseEquivalent_equivalence : Equivalence (CoarseEquivalent (M := M)) := by
  refine ⟨fun L => ⟨Homeomorph.refl M, by simp⟩, ?_, ?_⟩
  · rintro L₁ L₂ ⟨f, rfl⟩
    exact ⟨f.symm, by simp [Set.image_image]⟩
  · rintro L₁ L₂ L₃ ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨f.trans g, by ext x; simp⟩

/-- Coarsely equivalent subsets are homeomorphic. -/
theorem nonempty_homeomorph_of_coarseEquivalent {L₁ L₂ : Set M} (h : CoarseEquivalent L₁ L₂) :
    Nonempty (L₁ ≃ₜ L₂) := by
  obtain ⟨f, rfl⟩ := h
  exact ⟨f.image L₁⟩

/-- Coarsely equivalent subsets have homeomorphic complements. -/
theorem nonempty_homeomorph_compl_of_coarseEquivalent {L₁ L₂ : Set M}
    (h : CoarseEquivalent L₁ L₂) : Nonempty ((L₁ᶜ : Set M) ≃ₜ (L₂ᶜ : Set M)) := by
  obtain ⟨f, rfl⟩ := h
  refine ⟨(f.image L₁ᶜ).trans (Homeomorph.setCongr ?_)⟩
  simp [Set.image_compl_eq f.bijective]

/-- A set coarsely equivalent to a connected set is connected. -/
theorem isConnected_of_coarseEquivalent {L₁ L₂ : Set M} (h : CoarseEquivalent L₁ L₂)
    (h₁ : IsConnected L₁) : IsConnected L₂ := by
  obtain ⟨f, rfl⟩ := h
  exact h₁.image f f.continuous.continuousOn

/-- A coarse equivalence matches the connected components of the two sets, and what is left of
the sets when matching components are deleted: for every point `x` of `L₁` there is a point `y` of
`L₂` such that the component of `x` in `L₁` is coarsely equivalent to the component of `y` in
`L₂`, and `L₁` without the first to `L₂` without the second. For links: a component of the one is
equivalent to a component of the other, and so are the sublinks that remain. -/
theorem exists_coarseEquivalent_connectedComponentIn {L₁ L₂ : Set M}
    (h : CoarseEquivalent L₁ L₂) {x : M} (hx : x ∈ L₁) :
    ∃ y ∈ L₂, CoarseEquivalent (connectedComponentIn L₁ x) (connectedComponentIn L₂ y) ∧
      CoarseEquivalent (L₁ \ connectedComponentIn L₁ x) (L₂ \ connectedComponentIn L₂ y) := by
  obtain ⟨f, rfl⟩ := h
  refine ⟨f x, Set.mem_image_of_mem f hx, ⟨f, f.image_connectedComponentIn hx⟩, f, ?_⟩
  rw [Set.image_sdiff f.injective, f.image_connectedComponentIn hx]

/-- The trefoil `((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)` and its mirror image
`((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, -sin 3t)` are coarsely equivalent: the reflection of
`ℝ³` in the plane `z = 0` maps one onto the other. -/
theorem coarseEquivalent_trefoil_mirror :
    CoarseEquivalent
      (Set.range fun t : ℝ => (!₂[(2 + Real.cos (3 * t)) * Real.cos (2 * t),
        (2 + Real.cos (3 * t)) * Real.sin (2 * t), Real.sin (3 * t)] : EuclideanSpace ℝ (Fin 3)))
      (Set.range fun t : ℝ => (!₂[(2 + Real.cos (3 * t)) * Real.cos (2 * t),
        (2 + Real.cos (3 * t)) * Real.sin (2 * t), -Real.sin (3 * t)] :
          EuclideanSpace ℝ (Fin 3))) := by
  have h := reflectZ_image_trefoil 1
  simp only [trefoil, one_mul, neg_one_mul] at h
  exact ⟨reflectZ, h⟩

/-- The left-handed and the right-handed trefoil knots in `ℝ³` are coarsely equivalent: the
reflection in the plane `z = 0` maps the image of the first onto the image of the second. -/
theorem coarseEquivalent_leftTrefoil_rightTrefoil :
    CoarseEquivalent leftTrefoil.carrier rightTrefoil.carrier :=
  ⟨mirrorMap.toHomeomorph, mirrorMap_image_carrier_leftTrefoil⟩

/-- The left-handed and the right-handed trefoil knots in the 3-sphere are coarsely equivalent:
the reflection `(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, -x₂, x₃)` of the sphere maps the image of the first
onto the image of the second. -/
theorem coarseEquivalent_toSphere_leftTrefoil_rightTrefoil :
    CoarseEquivalent leftTrefoil.toSphere.carrier rightTrefoil.toSphere.carrier :=
  ⟨sphereReflect, sphereReflect_image_carrier_toSphere_leftTrefoil⟩

/-- The round circle `t ↦ (cos t, sin t, 0)` is not coarsely equivalent to its union with the
round circle `t ↦ (5 + cos t, sin t, 0)`: a knot is not equivalent to a link of two components. -/
theorem not_coarseEquivalent_circle_two_circles :
    ¬ CoarseEquivalent
      (Set.range fun t : ℝ => (!₂[Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3)))
      (Set.range (fun t : ℝ => (!₂[Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3))) ∪
        Set.range fun t : ℝ => (!₂[5 + Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3))) := by
  rw [← roundCircle_zero_one, ← roundCircle_five_one]
  rintro ⟨f, hf⟩
  exact not_isConnected_two_circles
    (hf ▸ (isConnected_roundCircle 0 1).image f f.continuous.continuousOn)

/-- The trefoil is knotted: no homeomorphism of `ℝ³` maps the image of the trefoil curve
`((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)` onto the round circle, since the complement
of the trefoil has a non-commutative fundamental group and the complement of the circle has a
commutative one. -/
theorem not_coarseEquivalent_trefoilCurve_unknotCurve :
    ¬ CoarseEquivalent
      (Set.range fun t : ℝ => (!₂[(2 + Real.cos (3 * t)) * Real.cos (2 * t),
        (2 + Real.cos (3 * t)) * Real.sin (2 * t), Real.sin (3 * t)] : EuclideanSpace ℝ (Fin 3)))
      (Set.range fun t : ℝ => (!₂[Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3))) :=
  not_exists_homeomorph_image_range_trefoilCurve

/-! ### Ambient isotopy -/

/-- Ambient isotopy is an equivalence relation on the subsets of a space. -/
theorem ambientIsotopic_equivalence : Equivalence (AmbientIsotopic (M := M)) := by
  refine ⟨fun K => ⟨fun _ => Homeomorph.refl M, by simpa using continuous_snd, rfl, by simp⟩,
    ?_, ?_⟩
  · rintro K₁ K₂ ⟨h, hc, h0, rfl⟩
    refine ⟨fun t => (h 1).symm.trans (h (unitInterval.symm t)), ?_, ?_, ?_⟩
    · have : Continuous fun p : unitInterval × M => (unitInterval.symm p.1, (h 1).symm p.2) := by
        fun_prop
      exact hc.comp this
    · ext x
      simp
    · ext x
      simp [h0]
  · rintro K₁ K₂ K₃ ⟨h, hc, h0, rfl⟩ ⟨k, kc, k0, rfl⟩
    refine ⟨fun t => (h t).trans (k t), ?_, ?_, ?_⟩
    · have : Continuous fun p : unitInterval × M => (p.1, h p.1 p.2) := by fun_prop
      exact kc.comp this
    · ext x
      simp [h0, k0]
    · ext x
      simp

/-- Ambient isotopic subsets are coarsely equivalent: the last stage of the isotopy is a
homeomorphism of the space that maps one onto the other. -/
theorem coarseEquivalent_of_ambientIsotopic {K₁ K₂ : Set M} (h : AmbientIsotopic K₁ K₂) :
    CoarseEquivalent K₁ K₂ := by
  obtain ⟨h, -, -, h1⟩ := h
  exact ⟨h 1, h1⟩

/-- Ambient isotopy in the form of Purcell, Definition 0.2: a homotopy `h : M × [0, 1] → M` all
of whose stages are homeomorphisms, whose first stage maps `K₁` onto itself and whose last stage
maps `K₁` onto `K₂`. -/
theorem ambientIsotopic_iff_exists_homotopy {K₁ K₂ : Set M} :
    AmbientIsotopic K₁ K₂ ↔ ∃ h : C(M × unitInterval, M), (∀ t, IsHomeomorph fun x => h (x, t)) ∧
      (fun x => h (x, 0)) '' K₁ = K₁ ∧ (fun x => h (x, 1)) '' K₁ = K₂ := by
  constructor
  · rintro ⟨h, hc, h0, h1⟩
    refine ⟨⟨fun p => h p.2 p.1, hc.comp continuous_swap⟩, fun t => (h t).isHomeomorph, ?_, h1⟩
    simp [h0]
  · rintro ⟨H, hH, h0, h1⟩
    let e : unitInterval → M ≃ₜ M := fun t => (hH t).homeomorph
    refine ⟨fun t => (e 0).symm.trans (e t), ?_, ?_, ?_⟩
    · have : Continuous fun p : unitInterval × M => ((e 0).symm p.2, p.1) := by fun_prop
      exact H.continuous.comp this
    · ext x
      simp
    · have h0' : (e 0).symm '' K₁ = K₁ := by
        have : e 0 '' K₁ = K₁ := h0
        conv_lhs => rw [← this]
        simp [Set.image_image]
      have : e 1 '' K₁ = K₂ := h1
      have hcomp : ⇑((e 0).symm.trans (e 1)) = e 1 ∘ (e 0).symm := rfl
      change ⇑((e 0).symm.trans (e 1)) '' K₁ = K₂
      rw [← this, hcomp, Set.image_comp, h0']

/-- In a real topological vector space every set is ambient isotopic to its image under a
positive scaling followed by a translation. -/
theorem ambientIsotopic_image_smul_add {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] (K : Set E) {c : ℝ} (hc : 0 < c)
    (v : E) : AmbientIsotopic K ((fun x => c • x + v) '' K) := by
  have hpos : ∀ t : unitInterval, (1 + (t : ℝ) * (c - 1)) ≠ 0 := by
    intro t
    have h0 := t.2.1
    have h1 := t.2.2
    have : 0 < 1 + (t : ℝ) * (c - 1) := by
      rcases le_total c 1 with hc1 | hc1
      · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hc1)]
      · nlinarith [mul_nonneg h0 (sub_nonneg.2 hc1)]
    exact this.ne'
  refine ⟨fun t => (Homeomorph.smulOfNeZero _ (hpos t)).trans (Homeomorph.addRight ((t : ℝ) • v)),
    ?_, ?_, ?_⟩
  · simp only [Homeomorph.trans_apply, Homeomorph.smulOfNeZero_apply, Homeomorph.coe_addRight]
    fun_prop
  · ext x
    simp
  · ext x
    simp

/-- All round circles `t ↦ (a + r cos t, r sin t, 0)` in the plane `z = 0` of `ℝ³`, with centre
on the `x`-axis, are ambient isotopic to the unit circle `t ↦ (cos t, sin t, 0)`. -/
theorem ambientIsotopic_roundCircle (a : ℝ) {r : ℝ} (hr : 0 < r) :
    AmbientIsotopic
      (Set.range fun t : ℝ => (!₂[Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3)))
      (Set.range fun t : ℝ =>
        (!₂[a + r * Real.cos t, r * Real.sin t, 0] : EuclideanSpace ℝ (Fin 3))) := by
  rw [← roundCircle_zero_one]
  change AmbientIsotopic (roundCircle 0 1) (roundCircle a r)
  exact image_roundCircle a r ▸ ambientIsotopic_image_smul_add (roundCircle 0 1) hr _

/-- In `S³` the great circles `x₂ = x₃ = 0` and `x₀ = x₁ = 0` are ambient isotopic, through
rotations. -/
theorem ambientIsotopic_greatCircles :
    AmbientIsotopic
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) ∈ {y : EuclideanSpace ℝ (Fin 4) | y 2 = 0 ∧ y 3 = 0}}
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) ∈ {y : EuclideanSpace ℝ (Fin 4) | y 0 = 0 ∧ y 1 = 0}} :=
  ⟨sphereRotPath, continuous_sphereRotPath, sphereRotPath_zero, sphereRotPath_one_image⟩

/-- The round circle `t ↦ (cos t, sin t, 0)` is not ambient isotopic to its union with the round
circle `t ↦ (5 + cos t, sin t, 0)`. -/
theorem not_ambientIsotopic_circle_two_circles :
    ¬ AmbientIsotopic
      (Set.range fun t : ℝ => (!₂[Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3)))
      (Set.range (fun t : ℝ => (!₂[Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3))) ∪
        Set.range fun t : ℝ => (!₂[5 + Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3))) := by
  rw [← roundCircle_zero_one, ← roundCircle_five_one]
  rintro ⟨h, -, -, h1⟩
  exact not_isConnected_two_circles
    (h1 ▸ (isConnected_roundCircle 0 1).image (h 1) (h 1).continuous.continuousOn)

/-- On the real line the reflection in the origin maps `{0} ∪ [1, 2]` onto `{0} ∪ [-2, -1]`, so
these two sets are coarsely equivalent. -/
theorem coarseEquivalent_insert_Icc :
    CoarseEquivalent {x : ℝ | x = 0 ∨ 1 ≤ x ∧ x ≤ 2} {x : ℝ | x = 0 ∨ -2 ≤ x ∧ x ≤ -1} := by
  rw [setOf_eq_insert_Icc, setOf_eq_insert_Icc_neg]
  refine ⟨Homeomorph.neg ℝ, ?_⟩
  simp [Set.image_insert_eq]

/-- The sets `{0} ∪ [1, 2]` and `{0} ∪ [-2, -1]` of the real line are not ambient isotopic: an
isotopy that starts at the identity keeps the order of the line, so an ambient isotopy is more
than a homeomorphism of the pair. -/
theorem not_ambientIsotopic_insert_Icc :
    ¬ AmbientIsotopic {x : ℝ | x = 0 ∨ 1 ≤ x ∧ x ≤ 2} {x : ℝ | x = 0 ∨ -2 ≤ x ∧ x ≤ -1} := by
  rw [setOf_eq_insert_Icc, setOf_eq_insert_Icc_neg]
  rintro ⟨h, hc, h0, h1⟩
  exact not_image_insert_Icc_of_strictMono (h 1) (strictMono_of_isotopy_real h hc h0) h1

/-- The trefoil `((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)` is not ambient isotopic to
the round circle `(cos t, sin t, 0)`. -/
theorem not_ambientIsotopic_trefoilCurve_unknotCurve :
    ¬ AmbientIsotopic
      (Set.range fun t : ℝ => (!₂[(2 + Real.cos (3 * t)) * Real.cos (2 * t),
        (2 + Real.cos (3 * t)) * Real.sin (2 * t), Real.sin (3 * t)] : EuclideanSpace ℝ (Fin 3)))
      (Set.range fun t : ℝ => (!₂[Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3))) := by
  rintro ⟨h, -, -, h1⟩
  exact not_exists_homeomorph_image_range_trefoilCurve ⟨h 1, h1⟩

/-- Isotopic links in a finite-dimensional normed space have ambient isotopic images: an isotopy
through links extends to a family of diffeomorphisms of the space. -/
theorem ambientIsotopic_carrier_of_isotopic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {n : ℕ} {L L' : Link 𝓘(ℝ, F) F n} (h : L.IsotopicB L') :
    AmbientIsotopic L.carrier L'.carrier := by
  obtain ⟨G, hG, rfl, rfl⟩ := h
  obtain ⟨ψ, hψ, h0, h1, -⟩ := exists_diffeomorph_family_of_curveFamily
    (F := fun u i t => G u i t) (fun i => Link.contMDiff_prod_iff_contDiff.1 (hG i))
    (fun u i => (G u).periodic i) (fun u i t => (G u).deriv_ne_zero i t)
    (fun u _ _ _ _ h => (G u).injective h) 0 1
  refine ⟨fun t => (ψ t).toHomeomorph, ?_, ?_, ?_⟩
  · exact hψ.continuous.comp (continuous_subtype_val.prodMap continuous_id)
  · ext x
    simp [h0]
  · simp only [Link.carrier, Set.image_iUnion]
    refine Set.iUnion_congr fun i => ?_
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun t => h1 i t)

/-- Links with the same diagram have ambient isotopic images: if two links in `ℝ³` have the same
projection to the plane `z = 0`, this projection has nowhere vanishing velocity, and at every
double point of the projection the same branch is the upper one for both links, then the
straight vertical motion from one to the other is an isotopy through links. -/
theorem ambientIsotopic_carrier_of_same_diagram {n : ℕ}
    (L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hxy : ∀ i t, L i t 0 = L' i t 0 ∧ L i t 1 = L' i t 1)
    (himm : ∀ i t, deriv (fun s => L i s 0) t ≠ 0 ∨ deriv (fun s => L i s 1) t ≠ 0)
    (hcross : ∀ i j s t, L i s 0 = L j t 0 → L i s 1 = L j t 1 →
      (L i s 2 < L j t 2 ↔ L' i s 2 < L' j t 2)) :
    AmbientIsotopic L.carrier L'.carrier := by
  refine ambientIsotopic_carrier_of_isotopic ?_
  have hc : ∀ (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
      (j : Fin 3), ContDiff ℝ ∞ fun s : ℝ => K i s j := fun K i j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp (K.contDiff i)
  have hΓ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (!₂[L i p.2 0, L i p.2 1, (1 - p.1) * L i p.2 2 + p.1 * L' i p.2 2] :
        EuclideanSpace ℝ (Fin 3)) := by
    intro i
    rw [contDiff_euclidean]
    intro j
    fin_cases j
    · exact (hc L i 0).comp contDiff_snd
    · exact (hc L i 1).comp contDiff_snd
    · exact ((contDiff_const.sub contDiff_fst).mul ((hc L i 2).comp contDiff_snd)).add
        (contDiff_fst.mul ((hc L' i 2).comp contDiff_snd))
  refine Link.isotopic_of_curveFamily L L'
    (fun u i t => !₂[L i t 0, L i t 1, (1 - u) * L i t 2 + u * L' i t 2]) hΓ ?_ ?_ ?_ ?_ ?_
  · intro u _ i t
    simp only [L.periodic i t, L'.periodic i t]
  · intro u _ i t h0
    have hd : DifferentiableAt ℝ (fun s : ℝ => (!₂[L i s 0, L i s 1,
        (1 - u) * L i s 2 + u * L' i s 2] : EuclideanSpace ℝ (Fin 3))) t :=
      (((hΓ i).comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun s : ℝ => (u, s))).differentiable
        (by simp)) t
    have key : ∀ j : Fin 3, deriv (fun s : ℝ => (!₂[L i s 0, L i s 1,
        (1 - u) * L i s 2 + u * L' i s 2] : EuclideanSpace ℝ (Fin 3)).ofLp j) t = 0 := by
      intro j
      have h := ((EuclideanSpace.proj j :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv
      rw [h0, map_zero] at h
      exact h
    rcases himm i t with h | h
    · exact h (key 0)
    · exact h (key 1)
  · intro u hu i j s t h
    have e0 : L i s 0 = L j t 0 := congrFun (congrArg WithLp.ofLp h) 0
    have e1 : L i s 1 = L j t 1 := congrFun (congrArg WithLp.ofLp h) 1
    have e2 : (1 - u) * L i s 2 + u * L' i s 2 = (1 - u) * L j t 2 + u * L' j t 2 :=
      congrFun (congrArg WithLp.ofLp h) 2
    have aux : ∀ a b a' b' : ℝ, (1 - u) * a + u * a' = (1 - u) * b + u * b' → a < b → a' < b' →
        False := by
      intro a b a' b' e hab hab'
      have hsum : (1 - u) * (b - a) + u * (b' - a') = 0 := by linear_combination (-1 : ℝ) * e
      rcases hu.2.lt_or_eq with hu1 | rfl
      · have h1 : 0 < (1 - u) * (b - a) := mul_pos (by linarith) (sub_pos.2 hab)
        have h2 : 0 ≤ u * (b' - a') := mul_nonneg hu.1 (sub_nonneg.2 hab'.le)
        linarith
      · linarith
    have hz : L i s 2 = L j t 2 := by
      rcases lt_trichotomy (L i s 2) (L j t 2) with hlt | heq | hgt
      · exact (aux _ _ _ _ e2 hlt ((hcross i j s t e0 e1).1 hlt)).elim
      · exact heq
      · exact (aux _ _ _ _ e2.symm hgt ((hcross j i t s e0.symm e1.symm).1 hgt)).elim
    refine L.injective ?_
    ext k
    fin_cases k
    · exact e0
    · exact e1
    · exact hz
  · intro i t
    ext k
    fin_cases k <;> simp
  · intro i t
    ext k
    fin_cases k <;> simp [(hxy i t).1, (hxy i t).2]

/-! ### Comparison with the other ambient isotopies of the library -/

/-- Subsets of a manifold that are ambient isotopic through diffeomorphisms with compact support,
in the sense of `Skein.AmbientIsotopic`, are ambient isotopic: the stages of the smooth isotopy
between the times `0` and `1` are homeomorphisms that depend continuously on the time. -/
theorem ambientIsotopic_of_skein_ambientIsotopic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H N] {S T : Set N} (h : Skein.AmbientIsotopic I S T) :
    AmbientIsotopic S T := by
  obtain ⟨ψ, hψ, h0, -, rfl⟩ := h.exists_diffeomorph_family
  refine ⟨fun t => (ψ t).toHomeomorph, ?_, ?_, rfl⟩
  · exact hψ.continuous.comp (continuous_subtype_val.prodMap continuous_id)
  · ext x
    simp [h0]

/-- The converse fails, ambient isotopy through homeomorphisms being the weaker relation: in the
plane the lines `y = 0` and `y = 1` are ambient isotopic, by the translations
`(x, y) ↦ (x, y + t)`, but they are not ambient isotopic through diffeomorphisms with compact
support. -/
theorem ambientIsotopic_lines_and_not_skein_ambientIsotopic :
    AmbientIsotopic (Set.range fun x : ℝ => (!₂[x, 0] : EuclideanSpace ℝ (Fin 2)))
        (Set.range fun x : ℝ => (!₂[x, 1] : EuclideanSpace ℝ (Fin 2))) ∧
      ¬ Skein.AmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (Set.range fun x : ℝ => (!₂[x, 0] : EuclideanSpace ℝ (Fin 2)))
        (Set.range fun x : ℝ => (!₂[x, 1] : EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨?_, Skein.not_ambientIsotopic_range_horizontal_lines⟩
  have h := ambientIsotopic_image_smul_add
    (Set.range fun x : ℝ => (!₂[x, 0] : EuclideanSpace ℝ (Fin 2))) one_pos
    (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))
  have e : (fun p : EuclideanSpace ℝ (Fin 2) => (1 : ℝ) • p + !₂[0, 1]) ''
      (Set.range fun x : ℝ => (!₂[x, 0] : EuclideanSpace ℝ (Fin 2))) =
      Set.range fun x : ℝ => (!₂[x, 1] : EuclideanSpace ℝ (Fin 2)) := by
    rw [← Set.range_comp]
    refine congrArg Set.range (funext fun x => ?_)
    ext i
    fin_cases i <;> simp
  rw [e] at h
  exact h

/-- Piecewise linearly ambient isotopic subsets of the 3-sphere, in the sense of
`Knot.PLAmbientIsotopic`, are ambient isotopic: a piecewise linear homotopy is continuous, and
its first stage, which maps the first subset onto itself, may be undone. -/
theorem ambientIsotopic_of_plAmbientIsotopic
    {K₁ K₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : PLAmbientIsotopic K₁ K₂) :
    AmbientIsotopic K₁ K₂ := by
  obtain ⟨h, ⟨hc, -⟩, hhom, h0, h1⟩ := h
  exact ambientIsotopic_iff_exists_homotopy.2 ⟨⟨h, hc⟩, hhom, h0, h1⟩

/-- Ambient isotopy on a marked surface, `MarkedSurface.AmbientIsotopic`, is ambient isotopy
through homeomorphisms that fix every marked point: with no marked point it is ambient isotopy
of subsets. -/
theorem markedSurface_ambientIsotopic_empty_iff {K K' : Set M} :
    MarkedSurface.AmbientIsotopic (∅ : Set M) K K' ↔ AmbientIsotopic K K' :=
  ⟨fun ⟨h, hc, h0, _, h1⟩ => ⟨h, hc, h0, h1⟩,
    fun ⟨h, hc, h0, h1⟩ => ⟨h, hc, h0, fun _ _ hx => hx.elim, h1⟩⟩

/-- Marked points restrict the isotopies: on the line the points `1` and `-1` are ambient
isotopic, by translations, but not by an isotopy of the line marked at `0`, since an isotopy
that fixes `0` keeps `1` on the positive side. -/
theorem ambientIsotopic_and_not_markedSurface_ambientIsotopic :
    AmbientIsotopic ({1} : Set ℝ) {-1} ∧
      ¬ MarkedSurface.AmbientIsotopic ({0} : Set ℝ) {1} {-1} := by
  constructor
  · have h := ambientIsotopic_image_smul_add ({1} : Set ℝ) one_pos (-2 : ℝ)
    have e : (fun x : ℝ => (1 : ℝ) • x + -2) '' ({1} : Set ℝ) = {-1} := by
      rw [Set.image_singleton]
      norm_num
    rw [e] at h
    exact h
  · rintro ⟨h, hc, h0, hfix, h1⟩
    have hmono := strictMono_of_isotopy_real h hc h0
    have h10 : h 1 0 = 0 := hfix 1 0 rfl
    have h11 : h 1 1 = -1 := by
      have : h 1 1 ∈ ({-1} : Set ℝ) := h1 ▸ Set.mem_image_of_mem _ rfl
      exact this
    have := hmono (zero_lt_one' ℝ)
    rw [h10, h11] at this
    norm_num at this

end Knot
