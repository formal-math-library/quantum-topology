/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.CPT.DiagramTarget
import Canon.Lemmas.FloerApplications.Based.HS.PairData
import Canon.Lemmas.FloerApplications.Based.TR.PathSpace.Taming
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChartFamily

/-!
# Families over the triangle in the three charts, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.TRI.TriangleChartFamily`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open Set Filter Metric Complex HeegaardFloer
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FarFloer.Based

open FloerAnalysis

open FamilySpace (Family familyDomain familyCoefficients familyDeriv triangleCore)

/-! ### A compact family read through a map into the triangle -/

/-! ### The charts -/

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (A : MultiAnalyticData D)

/-- The nearly symmetric structures are totally real for every torus, in every chart that
straightens it. -/
theorem totallyReal_curve {F : ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hF : IsNearlySymmetricPathFor SymmetricProductSpace.mk A.nearDiagonal A.metric fun _ => F)
    (j : Fin N) {φ : OpenPartialHomeomorph (SymmetricProductSpace D.Surface D.d) (Fin D.d → ℂ)}
    {L : Submodule ℝ (Fin D.d → ℂ)}
    (hφ : IsStraightened φ L (torus (range ∘ D.curve j))) {y : Fin D.d → ℂ} (hy : y ∈ φ.target)
    (hyL : y ∈ L) {v : Fin D.d → ℂ} (hv : v ∈ L)
    (hmem : chartCoeff φ (fun _ => F) ((0, 0), y) v ∈ L) : v = 0 := by
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 D.two_le
  obtain ⟨i, hij⟩ := exists_ne j
  exact (A.pairData i j hij).totallyReal_upper (J := fun _ => F) hF hφ hy hyL hv hmem

variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] {a b c : Fin N} (hab : a ≠ b)
  {Jab Jbc Jac : ι → ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {T : ℝ} {K : ι → Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hK : Continuous K)
  (hfam : ∀ o, IsTriangleFamily (range ∘ D.curve a) (range ∘ D.curve b) (range ∘ D.curve c)
    A.marked A.nearDiagonal A.metric (Jab o) (Jbc o) (Jac o) T (K o))

include hK hfam in
/-- Read through a map into a core, the families are a family for compactness for any two of the
tori. -/
theorem isStructureFamily_comp {par : ℝ × ℝ → ℂ} {n : ℕ}
    (hparm : MapsTo par (Icc (0 : ℝ) 1 ×ˢ univ) (triangleCore n))
    (hpar : HasUniformDerivBounds ⊤ (fun _ : ι => par) (Icc (0 : ℝ) 1 ×ˢ univ)) (i j : Fin N) :
    IsStructureFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      fun o w => K o (par w) := by
  have hpath : ∀ o, ∀ q ∈ puncturedTriangle, IsNearlySymmetricPathFor SymmetricProductSpace.mk
      A.nearDiagonal A.metric fun _ => K o q := fun o q hq => ((hfam o).2.1 q hq).1.2
  refine isStructureFamily_comp_family hK (fun o => contDiffOn_coefficients_family (hfam o).1)
    (fun o q hq x v => (hpath o q hq).1.1 0 ⟨le_rfl, zero_le_one⟩ x v) hpar hparm ?_
  rintro T' (rfl | rfl) φ L hφ o q hq y hy hyL v hv hmem
  · exact A.totallyReal_curve (hpath o q hq) i hφ hy hyL hv hmem
  · exact A.totallyReal_curve (hpath o q hq) j hφ hy hyL hv hmem

include hK hfam in
/-- **The families in the two charts of the strip.** -/
theorem exists_structureFamily {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ι → ℝ × ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x,
      (∀ i j, IsStructureFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) J) ∧
        ∀ o, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ε < dist z (0, 0) →
          J o z = K o (discChart 1 (z.1 + z.2 * I)) := by
  have havoid : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), p ≠ (0, 0) →
      discChart 1 (p.1 + p.2 * I) ∉ triangleVertices := fun p hp h0 => by
    rw [discChart, one_mul]
    exact stripMap_notMem_vertices (re_coord_mem hp) fun h => h0
      (Prod.ext (by simpa using congrArg Complex.re h) (by simpa using congrArg Complex.im h))
  obtain ⟨n, par, hparm, hpar, hagree⟩ := exists_chartParameter ι false norm_one
    (fun p hp h0 _ => havoid p hp h0) (lt_min hε (by norm_num : (0 : ℝ) < 1 / 4))
    (min_le_right _ _) (show (1 : ℝ) ≤ |T| + 2 by linarith [abs_nonneg T])
  refine ⟨fun o w => K o (par w), fun i j => A.isStructureFamily_comp hK hfam hparm hpar i j,
    fun o z hz hzε => ?_⟩
  obtain ⟨u, hu, hmid, hhi, hlo⟩ :=
    hagree z hz ((min_le_left _ _).trans_lt hzε) (fun h => absurd h (by simp))
  have hzu : ((z.1, u) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨hz.1, mem_univ _⟩
  have hpt : ∀ w : ℝ, w ≠ 0 → discChart 1 ((z.1 : ℂ) + w * I) ∈ puncturedTriangle := fun w hw =>
    ⟨mem_closedBall_zero_iff.2 (norm_discChart_le norm_one (re_coord_mem (p := (z.1, w))
      ⟨hz.1, mem_univ _⟩)), havoid (z.1, w) ⟨hz.1, mem_univ _⟩ fun h => hw (congrArg Prod.snd h)⟩
  have hsc : ∀ w : ℝ, stripCoordinate (discChart 1 ((z.1 : ℂ) + w * I)) = z.1 := fun w => by
    simpa using stripCoordinate_inv_mul_discChart (r := 1) norm_one
      (re_coord_mem (p := (z.1, w)) ⟨hz.1, mem_univ _⟩)
  have hre : ∀ w : ℝ, ((z.1 : ℂ) + w * I).re ∈ Icc (0 : ℝ) 1 := fun w =>
    re_coord_mem (p := (z.1, w)) ⟨hz.1, mem_univ _⟩
  show K o (par z) = _
  rw [hu]
  rcases le_or_gt |z.2| (|T| + 2) with h | h
  · rw [hmid h]
  have hT := le_abs_self T
  have hT' := neg_abs_le T
  rcases lt_abs.1 h with hgt | hlt
  · have hu' := hhi hgt.le
    have hout : ∀ w : ℝ, |T| + 2 ≤ w → discChart 1 ((z.1 : ℂ) + w * I) ∈ outgoingEnd T :=
      fun w hw => by
      rw [discChart, one_mul]
      exact stripMap_mem_outgoingEnd (hre w) (by simp; linarith)
    rw [(hfam o).2.2.2.2 _ (hpt u (by linarith [abs_nonneg T])) (hout u hu'),
      (hfam o).2.2.2.2 _ (hpt z.2 (by linarith [abs_nonneg T])) (hout z.2 hgt.le), hsc, hsc]
  · have hu' := hlo (by linarith)
    have hin : ∀ w : ℝ, w ≤ -(|T| + 2) → discChart 1 ((z.1 : ℂ) + w * I) ∈ incomingEnd T :=
      fun w hw => by
      rw [discChart, one_mul]
      exact stripMap_mem_incomingEnd (hre w) (by simp; linarith)
    rw [(hfam o).2.2.1 _ (hpt u (by linarith [abs_nonneg T])) (hin u hu'),
      (hfam o).2.2.1 _ (hpt z.2 (by linarith [abs_nonneg T])) (hin z.2 (by linarith)), hsc, hsc]

include hK hfam in
/-- **The families in the chart at `-1`.** -/
theorem exists_structureFamily_corner {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ι → ℝ × ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x,
      (∀ i j, IsStructureFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) J) ∧
        ∀ o, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ε < dist z (0, 0) → ε < dist z (1, 0) →
          z.2 ≤ 0 → J o z = K o (discChart (-I) (z.1 + z.2 * I)) := by
  have hr : ‖(-I : ℂ)‖ = 1 := by simp
  obtain ⟨n, par, hparm, hpar, hagree⟩ := exists_chartParameter ι true hr
    (fun p hp h0 h1 => cornerChart_notMem_vertices hp h0 (h1 rfl))
    (lt_min hε (by norm_num : (0 : ℝ) < 1 / 4)) (min_le_right _ _)
    (show (1 : ℝ) ≤ |T| + 2 by linarith [abs_nonneg T])
  refine ⟨fun o w => K o (par w), fun i j => A.isStructureFamily_comp hK hfam hparm hpar i j,
    fun o z hz hz0 hz1 hneg => ?_⟩
  obtain ⟨u, hu, hmid, -, hlo⟩ := hagree z hz ((min_le_left _ _).trans_lt hz0)
    fun _ => (min_le_left _ _).trans_lt hz1
  have hre : ∀ w : ℝ, ((z.1 : ℂ) + w * I).re ∈ Icc (0 : ℝ) 1 := fun w =>
    re_coord_mem (p := (z.1, w)) ⟨hz.1, mem_univ _⟩
  have hrot : ∀ w : ℝ, I * discChart (-I) ((z.1 : ℂ) + w * I) = stripMap ((z.1 : ℂ) + w * I) :=
    fun w => by rw [discChart]; linear_combination -stripMap ((z.1 : ℂ) + w * I) * I_mul_I
  have hsc : ∀ w : ℝ,
      stripCoordinate (I * discChart (-I) ((z.1 : ℂ) + w * I)) = z.1 := fun w => by
    rw [hrot]
    simpa [discChart] using stripCoordinate_inv_mul_discChart (r := 1) norm_one (hre w)
  have hpt : ∀ w : ℝ, w ≠ 0 → discChart (-I) ((z.1 : ℂ) + w * I) ∈ puncturedTriangle := fun w hw =>
    ⟨mem_closedBall_zero_iff.2 (norm_discChart_le hr (hre w)),
      cornerChart_notMem_vertices (p := (z.1, w)) ⟨hz.1, mem_univ _⟩
        (fun h => hw (congrArg Prod.snd h)) fun h => hw (congrArg Prod.snd h)⟩
  show K o (par z) = _
  rw [hu]
  rcases le_or_gt |z.2| (|T| + 2) with h | h
  · rw [hmid h]
  rw [abs_of_nonpos hneg] at h
  have hu' := hlo (by linarith)
  have hin : ∀ w : ℝ, w ≤ -(|T| + 2) →
      I * discChart (-I) ((z.1 : ℂ) + w * I) ∈ incomingEnd T := fun w hw => by
    rw [hrot]
    exact stripMap_mem_incomingEnd (hre w) (by simp; linarith [neg_abs_le T, le_abs_self T])
  rw [(hfam o).2.2.2.1 _ (hpt u (by linarith [abs_nonneg T])) (hin u hu'),
    (hfam o).2.2.2.1 _ (hpt z.2 (by linarith [abs_nonneg T])) (hin z.2 (by linarith)), hsc, hsc]

end MultiAnalyticData

end FarFloer.Based
