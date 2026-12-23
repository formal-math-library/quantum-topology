/-
The canonical correspondence of Euler structures on the annulus.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.PrismCylinder
import Canon.Lemmas.EulerStructure.CanonicalField
import Canon.Lemmas.EulerStructure.CircleBall
import Canon.Lemmas.EulerStructure.EnclosingBall
import Canon.Lemmas.EulerStructure.HollowTriangleAnnulus
import Canon.Lemmas.EulerStructure.IntervalField
import Canon.Lemmas.EulerStructure.TorusField

/-!
# The canonical correspondence on the annulus

The annulus is triangulated by the prism over the boundary of a triangle. Over the first third of an
edge of the triangle the singular field of this triangulation has a positive component along the
circle, and so is nowhere opposite to the unit field along the circle. The remainder of the annulus
is an open ball, which touches both boundary circles.

* `TriangulationB.IsOfClass.prismTriangulation`: the prism over a `C¹` triangulation is `C¹`.
* `SmoothEulerStructure.exists_isCanonical_hollowTriangleAnnulus`: the class of the unit field along
  the circle corresponds to a combinatorial Euler structure.
-/

open Set Metric Topology AbstractSimplicialComplex Manifold.FlatTorus
open scoped Manifold

noncomputable section

/-- The cylinder over the interior of an embedded closed ball is the interior of an embedded closed
ball. -/
theorem Topology.IsEmbedding.exists_closedBall_prod_unitInterval {E N : Type*}
    [NormedAddCommGroup E] [TopologicalSpace N] {ψ : closedBall (0 : E) 1 → N}
    (hψ : IsEmbedding ψ) :
    ∃ Φ : closedBall (0 : E × EuclideanSpace ℝ (Fin 1)) 1 → N × unitInterval, IsEmbedding Φ ∧
      interior (range Φ) = interior (range ψ) ×ˢ univ := by
  have hz : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1, |z 0| ≤ 1 := fun z hz =>
    (PiLp.norm_apply_le z 0).trans (mem_closedBall_zero_iff.1 hz)
  let f : closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 → unitInterval := fun z =>
    ⟨(1 + z.1 0) / 2, by linarith [(abs_le.1 (hz z z.2)).1], by linarith [(abs_le.1 (hz z z.2)).2]⟩
  have hfc : Continuous f := by fun_prop
  have hf : IsClosedEmbedding f := hfc.isClosedEmbedding fun z z' h => by
    have h1 : (1 + z.1 0) / 2 = (1 + z'.1 0) / 2 := congrArg Subtype.val h
    refine Subtype.ext (PiLp.ext fun i => ?_)
    rw [Subsingleton.elim i 0]
    linarith
  have hfr : range f = univ := by
    refine eq_univ_of_forall fun t => ⟨⟨EuclideanSpace.single 0 (2 * (t : ℝ) - 1), ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, PiLp.norm_single, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [t.2.1, t.2.2]
    · refine Subtype.ext ?_
      simp [f]
  let e : closedBall (0 : E × EuclideanSpace ℝ (Fin 1)) 1 ≃ₜ
      closedBall (0 : E) 1 × closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    (Homeomorph.setCongr (closedBall_prod_same 0 0 1).symm).trans (Homeomorph.Set.prod _ _)
  refine ⟨Prod.map ψ f ∘ e, (hψ.prodMap hf.isEmbedding).comp e.isEmbedding, ?_⟩
  rw [e.surjective.range_comp, range_prodMap, interior_prod_eq, hfr, interior_univ]

/-- An open arc of length less than one of the circle is the interior of an embedded closed
ball. -/
theorem Manifold.FlatTorus.exists_closedBall_arc (c : ℝ) {r : ℝ} (h0 : 0 < r) (h1 : r < 1 / 2) :
    ∃ ψ : closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 → Manifold.FlatTorus 1, IsEmbedding ψ ∧
      interior (range ψ) = angle '' Ioo (c - r) (c + r) := by
  have hn : ∀ z : EuclideanSpace ℝ (Fin 1), ‖z‖ = |z 0| := fun z => by
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  let ψ : closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 → Manifold.FlatTorus 1 := fun z =>
    angle (c + r * z.1 0)
  have hψ : IsClosedEmbedding ψ := by
    refine Continuous.isClosedEmbedding (continuous_angle.comp (by fun_prop)) fun z z' h => ?_
    obtain ⟨n, hz⟩ := angle_eq_angle_iff.1 h
    have h2 := abs_le.1 ((hn z).symm.trans_le (mem_closedBall_zero_iff.1 z.2))
    have h3 := abs_le.1 ((hn z').symm.trans_le (mem_closedBall_zero_iff.1 z'.2))
    have h4 : (n : ℝ) < 1 := by nlinarith
    have h5 : (-1 : ℝ) < n := by nlinarith
    have h6 : n < 1 := by exact_mod_cast h4
    have h7 : -1 < n := by exact_mod_cast h5
    obtain rfl : n = 0 := by omega
    refine Subtype.ext (PiLp.ext fun i => ?_)
    rw [Subsingleton.elim i 0]
    have h8 : r * (z'.1 0 - z.1 0) = 0 := by linarith [hz, Int.cast_zero (R := ℝ)]
    linarith [(mul_eq_zero.1 h8).resolve_left h0.ne']
  refine ⟨ψ, hψ.isEmbedding, ?_⟩
  rw [Manifold.interior_range_closedBall (𝓡 1) hψ.isEmbedding]
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h := abs_lt.1 ((hn z).symm.trans_lt hz)
    exact ⟨_, ⟨by nlinarith, by nlinarith⟩, rfl⟩
  · rintro ⟨θ, hθ, rfl⟩
    have h : ‖(EuclideanSpace.single 0 ((θ - c) / r) : EuclideanSpace ℝ (Fin 1))‖ < 1 := by
      rw [PiLp.norm_single, Real.norm_eq_abs, abs_lt, lt_div_iff₀ h0, div_lt_iff₀ h0]
      constructor <;> linarith [hθ.1, hθ.2]
    refine ⟨⟨_, mem_closedBall_zero_iff.2 h.le⟩, h, congrArg angle ?_⟩
    simp [mul_div_cancel₀ _ h0.ne']

namespace TriangulationB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold J 1 N]

/-- The prism over a `C¹` triangulation of `N` is a `C¹` triangulation of `N × [0, 1]`. -/
theorem IsOfClass.prismTriangulation {S : TriangulationB N} (hS : S.IsOfClass J 1) :
    S.prismTriangulation.IsOfClass (J.prod (𝓡∂ 1)) 1 := by
  classical
  show (TriangulationB.ofHomeomorph S.prismComplex (S.prismHomeomorph.trans
    (S.toHomeomorph.prodCongr (Homeomorph.refl unitInterval)))).IsOfClass (J.prod (𝓡∂ 1)) 1
  refine ⟨le_rfl, fun s hs => ?_⟩
  obtain ⟨g, hg, hgc, hinj⟩ := hS.2 _ hs.1
  set b := s.image (prismProj S.numVertices)
  set P := DefectTQFT.prismCoord S.numVertices
  have hmaps : ∀ z ∈ closedFace s, (P z).1 ∈ Icc (0 : ℝ) 1 ∧ (P z).2 ∈ closedFace b := by
    intro z hz
    rw [DefectTQFT.prismCoord_apply]
    exact ⟨prismHeight_mem_Icc hz.1, prismBase_mem_closedFace hz⟩
  refine ⟨fun z => (g (P z).2, projIcc 0 1 zero_le_one (P z).1), fun z hz => ?_, ?_, ?_⟩
  · refine Prod.ext ?_ (Subtype.ext ?_)
    · refine Eq.trans ?_ (hg (S.prismHomeomorph z).1 (prismBase_mem_closedFace hz))
      exact congrArg g (congrArg Prod.snd (DefectTQFT.prismCoord_apply z.1))
    · exact (congrArg Subtype.val (projIcc_of_mem zero_le_one (hmaps _ hz).1)).trans
        (congrArg Prod.fst (DefectTQFT.prismCoord_apply z.1))
  · exact (hgc.comp (contDiff_snd.contMDiff.comp P.contMDiff).contMDiffOn
      fun z hz => (hmaps z hz).2).prodMk
        (contMDiffOn_projIcc.comp (contDiff_fst.contMDiff.comp P.contMDiff).contMDiffOn
          fun z hz => (hmaps z hz).1)
  intro z hz L hL v hv hsum hLv
  -- the component along the interval
  have h1 := (((contMDiff_subtypeVal_Icc (n := 1)).mdifferentiable one_ne_zero
    _).hasMFDerivAt.comp _ (hasMFDerivAt_snd _)).comp_hasMFDerivWithinAt z hL
  have hval : ∀ w ∈ closedFace s, (P w).1 = (projIcc (0 : ℝ) 1 zero_le_one (P w).1 : ℝ) :=
    fun w hw => congrArg Subtype.val (projIcc_of_mem zero_le_one (hmaps w hw).1).symm
  have hlev : (P v).1 = 0 := by
    refine (mfderivWithin_eq_on_directions hz hv hsum
      ((ContinuousLinearMap.fst ℝ ℝ (Fin S.numVertices → ℝ)).comp
        P).hasFDerivWithinAt.hasMFDerivWithinAt
      (h1.congr_mono hval (hval z hz) Subset.rfl)).trans ?_
    show mfderiv (𝓡∂ 1) 𝓘(ℝ) Subtype.val _ (L v).2 = 0
    rw [hLv]
    exact map_zero _
  -- the component along `N`
  have hg₂ := ((hgc _ (hmaps z hz).2).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
  have h3 := HasMFDerivWithinAt.comp (f := fun w => (P w).2) z hg₂
    ((ContinuousLinearMap.snd ℝ ℝ (Fin S.numVertices → ℝ)).comp
      P).hasFDerivWithinAt.hasMFDerivWithinAt fun w hw => (hmaps w hw).2
  have h2 := mfderivWithin_eq_on_directions hz hv hsum h3
    ((hasMFDerivAt_fst _).comp_hasMFDerivWithinAt z hL)
  have hbv : ∀ i, i ∉ b → (P v).2 i = 0 := fun i hi => by
    rw [DefectTQFT.prismCoord_apply]
    show v (Fin.castAdd _ i) + v (Fin.natAdd _ i) = 0
    rw [hv _ fun h => hi (Finset.mem_image.2 ⟨_, h, prismProj_castAdd _ i⟩),
      hv _ fun h => hi (Finset.mem_image.2 ⟨_, h, prismProj_natAdd _ i⟩), add_zero]
  have hsum₂ : ∑ i, (P v).2 i = 0 := by
    rw [DefectTQFT.prismCoord_apply, sum_prismBase]
    exact hsum
  have hbase := hinj _ (hmaps z hz).2 _ hg₂ _ hbv hsum₂ (h2.trans (congrArg Prod.fst hLv))
  exact DefectTQFT.eq_zero_of_prismBase_eq_zero S hs hv
    ((congrArg Prod.snd (DefectTQFT.prismCoord_apply v)).symm.trans hbase)
    ((congrArg Prod.fst (DefectTQFT.prismCoord_apply v)).symm.trans hlev)

end TriangulationB

namespace AbstractSimplicialComplex

open TriangulationB

/-- Over the first third of an edge the singular field of the prism has a positive component along
the edge. -/
theorem prism_component_pos {p q r u : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hu : 0 ≤ u)
    (h : q = 0 ∨ r = 0) (hs : p + q + r + u = 1) (h0 : 0 < r + u) (h1 : r + u < 1 / 3) :
    0 < r * (p ^ 2 + q ^ 2 + r ^ 2 + u ^ 2 - r) + u * (p ^ 2 + q ^ 2 + r ^ 2 + u ^ 2 - u) := by
  rcases h with rfl | rfl
  · obtain rfl : p = 1 - (r + u) := by linarith
    have h2 : 0 < (1 - (r + u)) * ((r + u) * (1 - 2 * (r + u)) + 2 * (r * u)) :=
      mul_pos (by linarith) (add_pos_of_pos_of_nonneg (mul_pos h0 (by linarith)) (by positivity))
    nlinarith
  · have h2 : (1 - u) ^ 2 / 2 ≤ p ^ 2 + q ^ 2 := by nlinarith [sq_nonneg (p - q)]
    have h3 : 0 < (1 - 3 * u) * (1 - u) := mul_pos (by linarith) (by linarith)
    have h4 : 0 < u := by linarith
    have h5 : 0 < p ^ 2 + q ^ 2 + 0 ^ 2 + u ^ 2 - u := by nlinarith
    have := mul_pos h4 h5
    linarith

/-- The triangulation of the annulus is of class `C¹`. -/
theorem isOfClass_hollowTriangleAnnulus :
    hollowTriangleAnnulus.IsOfClass ((𝓡 1).prod (𝓡∂ 1)) 1 :=
  IsOfClass.prismTriangulation (S := hollowTriangleCircle)
    ⟨le_rfl, fun _ hs => hollowTriangleHomeomorph_c1 hs⟩

/-- Over the first third of an edge of the triangle, the singular field of the triangulated annulus
has a positive component along the circle. -/
theorem exists_pos_fst_eq_smul_torusFrame {A : Set (Manifold.FlatTorus 1 × unitInterval)}
    {v : ∀ x : Manifold.FlatTorus 1 × unitInterval, TangentSpace ((𝓡 1).prod (𝓡∂ 1)) x}
    (hv : hollowTriangleAnnulus.IsCanonicalFieldOn ((𝓡 1).prod (𝓡∂ 1)) v A)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (1 / 9)) {t : unitInterval} (hx : (angle θ, t) ∈ A) :
    ∃ a : ℝ, 0 < a ∧ (v (angle θ, t)).1 = a • torusFrame (0 : Fin 1) (angle θ) := by
  obtain ⟨y, hy⟩ := hollowTriangleAnnulus.toHomeomorph.surjective (angle θ, t)
  obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 y.2
  obtain ⟨g, hg, hgc, -⟩ := isOfClass_hollowTriangleAnnulus.2 s hs
  have hL := ((hgc _ hys).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
  have hval := hv s hs g hg y hys (by rwa [hy]) _ hL
  -- the point of the edge below
  have hw₀ : (![1 - 3 * θ, 3 * θ, 0] : Fin 3 → ℝ) ∈ closedFace ({0, 1} : Finset (Fin 3)) := by
    refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩
    · fin_cases i <;> simp <;> linarith [hθ.1, hθ.2]
    · simp [Fin.sum_univ_three]
    · fin_cases i
      · simp at hi
      · simp at hi
      · rfl
  have hbase : ∀ i, prismBase (n := 3) y.1 i = (![1 - 3 * θ, 3 * θ, 0] : Fin 3 → ℝ) i := by
    have h1 := hollowTriangleHomeomorph_eq (j := 2) (by decide)
      ⟨_, closedFace_subset_realization _ (pair_mem_hollowTriangle 0 1) hw₀⟩ hw₀
    have h2 : hollowTriangleEdgeAngle 2 ![1 - 3 * θ, 3 * θ, 0] = θ := by
      show (((0 : ℕ) : ℝ) + 3 * θ) / 3 = θ
      simp
    have h3 : hollowTriangleHomeomorph (hollowTriangleCircle.prismHomeomorph y).1 = angle θ :=
      congrArg Prod.fst hy
    have h4 := hollowTriangleHomeomorph.injective
      (h3.trans ((congrArg angle h2).symm.trans h1.symm))
    exact fun i => congrFun (congrArg Subtype.val h4) i
  have hj : (2 : Fin 3) ∉ Finset.image (prismProj 3) s := by
    obtain ⟨j, hj⟩ := exists_notMem_of_mem_hollowTriangle hs.1
    have h0 := (prismBase_mem_closedFace hys).2 j hj
    rw [hbase] at h0
    fin_cases j
    · have h1 : 1 - 3 * θ = 0 := h0
      linarith [hθ.2]
    · have h1 : 3 * θ = 0 := h0
      linarith [hθ.1]
    · exact hj
  -- the component along the circle is computed on the edge
  let ℓ : (Fin (3 + 3) → ℝ) →L[ℝ] ℝ := (3 : ℝ)⁻¹ •
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (3 + 3) => ℝ) (Fin.castAdd 3 1) +
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (3 + 3) => ℝ) (Fin.natAdd 3 1))
  have hfst := hasMFDerivWithinAt_closedFace_apply (f := fun w => ℓ w •
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)))
    ((hasMFDerivAt_fst _).comp_hasMFDerivWithinAt y.1 hL) (fun w hw => ?_)
    (ℓ.smulRight (EuclideanSpace.single 0 1)).hasFDerivWithinAt hys
    (barycentreField_direction hys).1 (barycentreField_direction hys).2
  · have hval' : ∀ x, hollowTriangleAnnulus.toHomeomorph y = x →
        (v x).1 = ℓ (barycentreField y.1) • torusFrame (0 : Fin 1) x.1 := by
      rintro _ rfl
      exact (congrArg Prod.fst hval).trans hfst
    refine ⟨_, ?_, hval' _ hy⟩
    have h0 : ∀ i, 0 ≤ y.1 i := hys.1.1
    have hb0 : y.1 (Fin.castAdd 3 0) + y.1 (Fin.natAdd 3 0) = 1 - 3 * θ := hbase 0
    have hb1 : y.1 (Fin.castAdd 3 1) + y.1 (Fin.natAdd 3 1) = 3 * θ := hbase 1
    have hb2 : y.1 (Fin.castAdd 3 2) + y.1 (Fin.natAdd 3 2) = 0 := hbase 2
    have h2 : y.1 (Fin.castAdd 3 2) = 0 := by linarith [h0 (Fin.castAdd 3 2), h0 (Fin.natAdd 3 2)]
    have h2' : y.1 (Fin.natAdd 3 2) = 0 := by linarith
    have hor : y.1 (Fin.natAdd 3 0) = 0 ∨ y.1 (Fin.castAdd 3 1) = 0 := by
      by_contra hne
      push Not at hne
      exact absurd (hs.2 0 1 (not_not.1 fun h => hne.1 (hys.2 _ h))
        (not_not.1 fun h => hne.2 (hys.2 _ h))) (by decide)
    have hpos := prism_component_pos (h0 (Fin.castAdd 3 0)) (h0 (Fin.natAdd 3 0))
      (h0 (Fin.castAdd 3 1)) (h0 (Fin.natAdd 3 1)) hor (by linarith) (by linarith [hθ.1])
      (by linarith [hθ.2])
    have hS : ∑ j, y.1 j ^ 2 = y.1 (Fin.castAdd 3 0) ^ 2 + y.1 (Fin.natAdd 3 0) ^ 2 +
        y.1 (Fin.castAdd 3 1) ^ 2 + y.1 (Fin.natAdd 3 1) ^ 2 := by
      refine (Fin.sum_univ_add (a := 3) (b := 3) fun j => y.1 j ^ 2).trans ?_
      rw [Fin.sum_univ_three, Fin.sum_univ_three, h2, h2']
      ring
    show 0 < (3 : ℝ)⁻¹ * (y.1 (Fin.castAdd 3 1) * (∑ j, y.1 j ^ 2 - y.1 (Fin.castAdd 3 1)) +
      y.1 (Fin.natAdd 3 1) * (∑ j, y.1 j ^ 2 - y.1 (Fin.natAdd 3 1)))
    rw [hS]
    positivity
  · refine (congrArg Prod.fst (hg ⟨w, closedFace_subset_realization _ hs hw⟩ hw)).trans
      ((hollowTriangleHomeomorph_eq hj _ (prismBase_mem_closedFace hw)).trans ?_)
    rw [angle_eq_proj_smul]
    refine congrArg (fun a : ℝ => proj (a • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) ?_
    show (((0 : ℕ) : ℝ) + (w (Fin.castAdd 3 1) + w (Fin.natAdd 3 1))) / 3 =
      (3 : ℝ)⁻¹ * (w (Fin.castAdd 3 1) + w (Fin.natAdd 3 1))
    simp
    ring

end AbstractSimplicialComplex

namespace SmoothEulerStructure

open TriangulationB Topology.CWComplex

attribute [local instance] hollowTriangleAnnulusCW finite_hollowTriangleAnnulusCW

/-- On the triangulated annulus the class of the unit field along the circle corresponds to a
combinatorial Euler structure. -/
theorem exists_isCanonical_hollowTriangleAnnulus :
    ∃ e' : EulerStructure (Manifold.FlatTorus 1 × unitInterval),
      IsCanonical ((𝓡 1).prod (𝓡∂ 1)) hollowTriangleAnnulus e'
        (mk (cylinderField (torusFrame (0 : Fin 1)))
          (isRelativeVectorField_cylinderField (isRelativeVectorField_torusFrame 0))) := by
  have hconn : ConnectedSpace (Manifold.FlatTorus 1) :=
    proj_surjective.connectedSpace continuous_proj
  -- the ball
  obtain ⟨ψ, hψ, hψr⟩ := Manifold.FlatTorus.exists_closedBall_arc (7 / 12)
    (r := 23 / 48) (by norm_num) (by norm_num)
  obtain ⟨Φ, hΦ, hΦr⟩ := hψ.exists_closedBall_prod_unitInterval
  rw [hψr] at hΦr
  set B := (angle '' Ioo (7 / 12 - 23 / 48 : ℝ) (7 / 12 + 23 / 48)) ×ˢ (univ : Set unitInterval)
  -- outside the ball the singular field has a positive component along the circle
  obtain ⟨v, -, hv⟩ := isOfClass_hollowTriangleAnnulus.exists_continuous_isCanonicalFieldOn
  have hout : ∀ x ∉ B, ∃ a : ℝ, 0 < a ∧ (v x).1 = a • torusFrame (0 : Fin 1) x.1 := by
    rintro ⟨q, t⟩ hx
    obtain ⟨θ, hθ, rfl⟩ : ∃ θ ∈ Ioo (0 : ℝ) (1 / 9), angle θ = q := by
      obtain ⟨θ', rfl⟩ := angle_surjective q
      have h1 := Int.floor_le (θ' - 1 / 12)
      have h2 := Int.lt_floor_add_one (θ' - 1 / 12)
      have hn : ∀ n : ℤ, angle (θ' - n) = angle θ' := fun n => by
        rw [sub_eq_add_neg, ← Int.cast_neg, angle_add_intCast]
      have h3 : θ' - ⌊θ' - 1 / 12⌋ ∉ Ioo (7 / 12 - 23 / 48 : ℝ) (7 / 12 + 23 / 48) := fun h =>
        hx ⟨⟨_, h, hn _⟩, trivial⟩
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at h3
      rcases h3 with h3 | h3
      · exact ⟨_, ⟨by linarith, by linarith⟩, hn ⌊θ' - 1 / 12⌋⟩
      · refine ⟨_, ⟨?_, ?_⟩, hn (⌊θ' - 1 / 12⌋ + 1)⟩ <;> push_cast <;> linarith
    exact exists_pos_fst_eq_smul_torusFrame hv hθ trivial
  have hbary : ∀ s (hs : s ∈ hollowTriangleAnnulus.faces),
      hollowTriangleAnnulus.barycentre s hs ∈ B := by
    intro s hs
    by_contra hx
    obtain ⟨a, ha, h⟩ := hout _ hx
    obtain ⟨g, hg, hgc, -⟩ := isOfClass_hollowTriangleAnnulus.2 s hs
    have hy := TriangulationB.barycentre_mem_closedFace (hollowTriangleAnnulus.nonempty_of_mem s hs)
    have hval := hv s hs g hg (hollowTriangleAnnulus.barycentreCoord s hs) hy trivial _
      ((hgc _ hy).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
    have h0 := hval.trans ((congrArg _ (Manifold.mul_sum_sq_sub_barycentre s)).trans (map_zero _))
    have h1 : a • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) = 0 :=
      h.symm.trans (congrArg Prod.fst h0)
    simp [ha.ne'] at h1
  have hI : PathConnectedSpace unitInterval := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected (nonempty_Icc.2 zero_le_one))
  have hP : PathConnectedSpace ↥B := isPathConnected_iff_pathConnectedSpace.1
    (IsPathConnected.prod (((convex_Ioo _ _).isPathConnected (nonempty_Ioo.2 (by norm_num))).image
      continuous_angle) isPathConnected_univ)
  obtain ⟨ξ, hξ, ζ, hζ⟩ := hollowTriangleAnnulus.exists_eulerChain_barycentre
    signedCellSum_one_hollowTriangleAnnulus B hbary
  refine ⟨EulerStructure.mk ξ, isOfClass_hollowTriangleAnnulus, ?_, ?_, ξ, rfl, ?_, B,
    fun x => ⟨Φ, hΦ, ?_⟩, ⟨ζ, hζ⟩, cylinderField (torusFrame 0), v,
    isRelativeVectorField_cylinderField (isRelativeVectorField_torusFrame 0), rfl,
    fun s hs g hg y hy _ => hv s hs g hg y hy trivial, fun x hx h => ?_⟩
  · rintro n ⟨s⟩
    exact ⟨s.1, s.2.1, s.2.2, TriangulationB.closedCell_cwComplex s⟩
  · intro s hs
    have hcard := Finset.card_pos.2 (hollowTriangleAnnulus.nonempty_of_mem s hs)
    exact ⟨s.card - 1, ULift.up ⟨s, hs, (Nat.sub_add_cancel hcard).symm⟩,
      (Nat.sub_add_cancel hcard).symm, TriangulationB.closedCell_cwComplex _⟩
  · rintro ⟨n, ⟨t⟩⟩ s hs hcell
    obtain rfl : t.1 = s := TriangulationB.eq_of_simplex_eq t.2.1 hs
      ((TriangulationB.closedCell_cwComplex t).symm.trans hcell)
    exact ⟨hollowTriangleAnnulus.barycentreCoord t.1 t.2.1, fun i => rfl, (hξ ⟨n, ⟨t⟩⟩).symm⟩
  · rw [PreconnectedSpace.connectedComponent_eq_univ, inter_univ, hΦr]
  · obtain ⟨a, ha, hva⟩ := hout x hx
    have h1 : SameRay ℝ (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))
        (-(a • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)))) :=
      hva ▸ h.map (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
    rw [← neg_smul, sameRay_smul_right_iff] at h1
    simp [ha.not_ge] at h1

end SmoothEulerStructure
