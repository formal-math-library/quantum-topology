/-
A triangulation of the solid torus.
-/
import Canon.Lemmas.ComplementaryLemmas.HopfExterior.DiscTriangulation
import Canon.Lemmas.ComplementaryLemmas.HopfExterior.SolidTorus
import Canon.Lemmas.EulerStructure.CanonicalField
import Canon.Lemmas.EulerStructure.TriangulatedCircleChain
import Canon.Lemmas.Triangulation.ProductClass

/-!
# A triangulation of the solid torus

The solid torus is triangulated by the product of the boundary of a triangle and the cone over it.
Over the end of the first edge of the triangle the singular field of the triangulation runs
backwards along the circle.

## Main definitions and results

* `ComplementaryLemmas.HopfExterior.solidTriangulation`: the triangulation.
* `ComplementaryLemmas.HopfExterior.isOfClass_solidTriangulation`: it is of class `C¹`.
* `ComplementaryLemmas.HopfExterior.exists_neg_fst_eq_smul_torusFrame`: the singular field over the end of
  the first edge.
-/

open Set Metric Topology AbstractSimplicialComplex Manifold.FlatTorus TriangulationB
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.HopfExterior

/-- The triangulation of the solid torus by the product of the boundary of a triangle and the cone
over it. -/
abbrev solidTriangulation : TriangulationB SolidTorus :=
  .ofHomeomorph (hollowTriangleCircle.prodComplex discTriangulation)
    ((hollowTriangleCircle.prodHomeomorph discTriangulation).trans
      (hollowTriangleHomeomorph.prodCongr coneHomeomorph))

/-- The triangulation of the solid torus is of class `C¹`. -/
theorem isOfClass_solidTriangulation : solidTriangulation.IsOfClass solidModel 1 :=
  IsOfClass.prod (S := hollowTriangleCircle) (T := discTriangulation)
    ⟨le_rfl, fun _ hs => hollowTriangleHomeomorph_c1 hs⟩ isOfClass_discTriangulation

/-- Of four small and four large weights the small ones grow under the singular field. -/
theorem sum_mul_sub_pos {p q : Fin 4 → ℝ} {ε Q : ℝ} (hp : ∀ j, 0 ≤ p j) (hε : ∑ j, p j = ε)
    (hq : ∑ j, q j = 1 - ε) (h0 : 0 < ε) (h1 : ε < 1 / 8) (hQ : ∑ j, q j ^ 2 ≤ Q) :
    0 < ∑ j, p j * (Q - p j) := by
  have h2 : (1 - ε) ^ 2 ≤ 4 * ∑ j, q j ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := q)
    rw [hq] at h
    simpa using h
  have h3 : ∀ j, p j * (Q - ε) ≤ p j * (Q - p j) := fun j => by
    have : p j ≤ ε := hε ▸ Finset.single_le_sum (fun i _ => hp i) (Finset.mem_univ j)
    exact mul_le_mul_of_nonneg_left (by linarith) (hp j)
  refine lt_of_lt_of_le ?_ (Finset.sum_le_sum fun j _ => h3 j)
  rw [← Finset.sum_mul, hε]
  exact mul_pos h0 (by nlinarith)

/-- Over the end of the first edge of the triangle, the singular field of the triangulated solid
torus has a negative component along the circle. -/
theorem exists_neg_fst_eq_smul_torusFrame {A : Set SolidTorus}
    {v : ∀ x : SolidTorus, TangentSpace solidModel x}
    (hv : solidTriangulation.IsCanonicalFieldOn solidModel v A) {θ : ℝ}
    (hθ : θ ∈ Ioo (7 / 24 : ℝ) (1 / 3)) {d : Disc} (hx : (angle θ, d) ∈ A) :
    ∃ a : ℝ, a < 0 ∧ (v (angle θ, d)).1 = a • torusFrame (0 : Fin 1) (angle θ) := by
  obtain ⟨y, hy⟩ := solidTriangulation.toHomeomorph.surjective (angle θ, d)
  obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 y.2
  obtain ⟨g, hg, hgc, -⟩ := isOfClass_solidTriangulation.2 s hs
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
  have hbase : ∀ i, fstWeights (n := 3) (m := 4) y.1 i =
      (![1 - 3 * θ, 3 * θ, 0] : Fin 3 → ℝ) i := by
    have h1 := hollowTriangleHomeomorph_eq (j := 2) (by decide)
      ⟨_, closedFace_subset_realization _ (pair_mem_hollowTriangle 0 1) hw₀⟩ hw₀
    have h2 : hollowTriangleEdgeAngle 2 ![1 - 3 * θ, 3 * θ, 0] = θ := by
      show (((0 : ℕ) : ℝ) + 3 * θ) / 3 = θ
      simp
    have h3 : hollowTriangleHomeomorph
        (hollowTriangleCircle.prodHomeomorph discTriangulation y).1 = angle θ :=
      congrArg Prod.fst hy
    have h4 := hollowTriangleHomeomorph.injective
      (h3.trans ((congrArg angle h2).symm.trans h1.symm))
    exact fun i => congrFun (congrArg Subtype.val h4) i
  have hj : (2 : Fin 3) ∉ s.image (Fin.divNat (m := 3) (n := 4)) := by
    obtain ⟨j, hj⟩ := exists_notMem_of_mem_hollowTriangle hs.1
    have h0 := (fstWeights_mem_closedFace (n := 3) (m := 4) hys).2 j hj
    rw [hbase] at h0
    fin_cases j
    · have h1 : 1 - 3 * θ = 0 := h0
      linarith [hθ.2]
    · have h1 : 3 * θ = 0 := h0
      linarith [hθ.1]
    · exact hj
  -- the component along the circle is computed on the edge
  let ℓ : (Fin (3 * 4) → ℝ) →L[ℝ] ℝ := (3 : ℝ)⁻¹ •
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).comp (fstWeightsL 3 4)
  have hℓ : ∀ w, ℓ w = (3 : ℝ)⁻¹ * fstWeights (n := 3) (m := 4) w 1 := fun w => by
    rw [← fstWeightsL_apply]
    rfl
  have hfst := hasMFDerivWithinAt_closedFace_apply (f := fun w => ℓ w •
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)))
    ((hasMFDerivAt_fst _).comp_hasMFDerivWithinAt y.1 hL) (fun w hw => ?_)
    (ℓ.smulRight (EuclideanSpace.single 0 1)).hasFDerivWithinAt hys
    (barycentreField_direction hys).1 (barycentreField_direction hys).2
  · have hval' : ∀ x, solidTriangulation.toHomeomorph y = x →
        (v x).1 = ℓ (barycentreField y.1) • torusFrame (0 : Fin 1) x.1 := by
      rintro _ rfl
      exact (congrArg Prod.fst hval).trans hfst
    refine ⟨_, ?_, hval' _ hy⟩
    have h0 : ∀ i, 0 ≤ y.1 i := hys.1.1
    set b : Fin (3 * 4) → ℝ := barycentreField y.1
    have hsum : fstWeights (n := 3) (m := 4) b 0 + fstWeights (n := 3) (m := 4) b 1 +
        fstWeights (n := 3) (m := 4) b 2 = 0 := by
      rw [← Fin.sum_univ_three, sum_fstWeights]
      exact (barycentreField_direction hys).2
    have hb2 : fstWeights (n := 3) (m := 4) b 2 = 0 := Finset.sum_eq_zero fun j _ => by
      have h := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => h0 _).1 (hbase 2) j (Finset.mem_univ j)
      show y.1 _ * _ = 0
      rw [h, zero_mul]
    have hb0 : 0 < fstWeights (n := 3) (m := 4) b 0 := by
      refine sum_mul_sub_pos (p := fun j => y.1 (finProdFinEquiv (0, j)))
        (q := fun j => y.1 (finProdFinEquiv (1, j))) (ε := 1 - 3 * θ) (fun j => h0 _) (hbase 0)
        ((hbase 1).trans ?_) (by linarith [hθ.2]) (by linarith [hθ.1]) ?_
      · show 3 * θ = 1 - (1 - 3 * θ)
        ring
      · have h := Finset.single_le_sum (f := fun i : Fin 3 =>
          ∑ j : Fin 4, y.1 (finProdFinEquiv (i, j)) ^ 2)
          (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ 1)
        refine h.trans_eq ?_
        rw [← Fintype.sum_prod_type' (f := fun (i : Fin 3) (j : Fin 4) =>
          y.1 (finProdFinEquiv (i, j)) ^ 2)]
        exact finProdFinEquiv.sum_comp fun k => y.1 k ^ 2
    rw [hℓ]
    linarith
  · refine (congrArg Prod.fst (hg ⟨w, closedFace_subset_realization _ hs hw⟩ hw)).trans
      ((hollowTriangleHomeomorph_eq hj _ (fstWeights_mem_closedFace hw)).trans ?_)
    rw [angle_eq_proj_smul]
    refine congrArg (fun a : ℝ => proj (a • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) ?_
    rw [hℓ]
    show (((0 : ℕ) : ℝ) + fstWeights (n := 3) (m := 4) w 1) / 3 = _
    rw [Nat.cast_zero, zero_add, div_eq_inv_mul]

end ComplementaryLemmas.HopfExterior
