/-
The charts of a part of a degenerating rectangle in which its structures are those of a triangle.
-/
import Canon.Lemmas.FloerAnalysis.CPT.StripCongr
import Canon.Lemmas.FloerAnalysis.TRI.NeckEnergy
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBoundedCharts
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEndModels
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSquares
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCores

/-!
# The triangle parts of a degenerating rectangle

When the height of a rectangle of a plumbed family tends to an end of its range, the coordinates
of the two parts see, on each compact set, exactly the structures of two triangle families.  In
charts of the disc in which the structures are those of one fixed family, holomorphic rectangles
with little energy on small squares are bounded pieces (Ozsváth and Szabó, §8.4.3).

## Main results

* `FloerAnalysis.rectangleFamily_eq_left`, `FloerAnalysis.rectangleFamily_eq_right`: the plumbed
  family at the points of the disc.
* `FloerAnalysis.MultiAnalyticData.isBoundedPiece_polygon`: a piece with one family.
* `FloerAnalysis.MultiAnalyticData.exists_isBoundedPiece_cores`: the cores of one part.
-/

open Bundle Set Filter Metric MeasureTheory Complex HeegaardFloer
open scoped Manifold ContDiff Topology Real NNReal ENNReal

noncomputable section

namespace FloerAnalysis

/-- A solution for structures that agree inside with others is one for those. -/
theorem IsStripSolution.congr_structure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T₀ T₁ : Set X}
    {J J' : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {D : Set (ℝ × ℝ)} {v : ℝ × ℝ → X} (h : IsStripSolution T₀ T₁ J D v)
    (heq : ∀ p ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ, J' p = J p) : IsStripSolution T₀ T₁ J' D v where
  isOpen := h.isOpen
  contMDiffOn := h.contMDiffOn
  equation p hp := by rw [heq p hp]; exact h.equation p hp
  edge_zero := h.edge_zero
  edge_one := h.edge_one

/-- The coordinate in the strip of a point of the disc off `±i`. -/
theorem trianglePoint_stripInv {z : ℂ} (hz : ‖z‖ ≤ 1) (h₁ : z ≠ -I) (h₂ : z ≠ I) :
    ((stripInv z).re, (stripInv z).im) ∈ strip ∧
      trianglePoint ((stripInv z).re, (stripInv z).im) = z :=
  ⟨⟨re_stripInv_mem hz h₁ h₂, mem_univ _⟩, by
    rw [trianglePoint, re_add_im, stripMap_stripInv_of_ne hz h₁ h₂]⟩

/-- The plumbed family at a point of the rectangle below the height `h - R` is the first. -/
theorem rectangleFamily_eq_left {α : Type*} {F₁ F₂ : ℂ → α} {P : ℝ → α} {R h : ℝ}
    (hRh : R < h / 2) (hp : IsPlumbable R puncturedTriangle puncturedTriangle F₁ F₂ P) {z : ℂ}
    (hz : (h, z) ∈ rectangleDomain) (ht : (stripInv z).im < h - R) :
    rectangleFamily (h / 2) F₁ F₂ z = F₁ z := by
  have hn : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz.2.1
  have hv : z ∉ rectangleCorners h := hz.2.2
  simp only [rectangleCorners, mem_insert_iff, mem_singleton_iff, not_or] at hv
  obtain ⟨hx, he⟩ := trianglePoint_stripInv hn hv.1 hv.2.2.2
  conv_lhs => rw [← he]
  conv_rhs => rw [← he]
  refine rectangleFamily_left hRh hp hx (fun e => hv.2.1 ?_) (fun e => hv.2.2.1 ?_) ?_
  · rw [coe_heightPoint_zero, ← he, e, trianglePoint, Prod.fst_zero, Prod.snd_zero]
    simp [stripMap_zero_eq]
  · rw [← he, e, trianglePoint]
    simp [heightPoint, mul_div_cancel₀]
  · linarith

/-- The plumbed family at a point of the rectangle moved back by `h`, above the height `R - h`,
is the second. -/
theorem rectangleFamily_eq_right {α : Type*} {F₁ F₂ : ℂ → α} {P : ℝ → α} {R h : ℝ}
    (hRh : R < h / 2) (hp : IsPlumbable R puncturedTriangle puncturedTriangle F₁ F₂ P) {z : ℂ}
    (hzn : ‖z‖ ≤ 1) (hz : (h, stripShift h z) ∈ rectangleDomain)
    (ht : R - h < (stripInv z).im) :
    rectangleFamily (h / 2) F₁ F₂ (stripShift h z) = F₂ z := by
  have hv : stripShift h z ∉ rectangleCorners h := hz.2.2
  simp only [rectangleCorners, mem_insert_iff, mem_singleton_iff, not_or] at hv
  have h₁ : z ≠ -I := fun e => hv.1 (by rw [e, stripShift_neg_I])
  have h₂ : z ≠ I := fun e => hv.2.2.2 (by rw [e, stripShift_I])
  obtain ⟨hx, he⟩ := trianglePoint_stripInv hzn h₁ h₂
  set x : ℝ × ℝ := ((stripInv z).re, (stripInv z).im)
  have hy : x + (0, h) ∈ strip := ⟨by simpa using hx.1, mem_univ _⟩
  rw [← he, stripShift_trianglePoint h hx]
  rw [← he, stripShift_trianglePoint h hx] at hv
  have e : x + (0, h) + (0, -(2 * (h / 2))) = x := by
    rw [add_assoc]
    simp [mul_div_cancel₀]
  refine (rectangleFamily_right hRh hp hy (fun e' => hv.2.1 ?_) (fun e' => hv.2.2.1 ?_)
    (by simp [x]; linarith)).trans (by rw [e])
  · rw [coe_heightPoint_zero, e', trianglePoint, Prod.fst_zero, Prod.snd_zero]
    simp [stripMap_zero_eq]
  · rw [e', trianglePoint]
    simp [heightPoint, mul_div_cancel₀]

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)
  {J : ℕ → ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve a)) e)

include he in
/-- **A piece with one family.**  In charts `κ n` in which the structures are those of `F`, on an
open set, rectangles with little energy on small squares are a bounded piece. -/
theorem isBoundedPiece_polygon {c₀ c₁ : Fin N} (hne : c₀ ≠ c₁) {U : Set (ℝ × ℝ)} (hUo : IsOpen U)
    {κ : ℕ → ℂ → ℂ}
    (hsq : HasSmallSquares e (fun _ => U)
      fun n p => diskExtension (u n) (κ n (p.1 + p.2 * I)))
    {F : ℝ × ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hfam : IsLocalStructureFamily (torus (range ∘ D.curve c₁)) (torus (range ∘ D.curve c₀)) U
      fun _ : ℕ => F)
    (hcoe : ∀ (x : SymmetricProductSpace D.Surface D.d), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      z ∈ U → ∀ y ∈ (chartAt (Fin D.d → ℂ) x).target,
        Tendsto (fun p : ℕ × (Fin D.d → ℂ) =>
            chartCoeff (chartAt (Fin D.d → ℂ) x) F (z, p.2))
          (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt (Fin D.d → ℂ) x) F (z, y))))
    (hs : ∀ n, IsStripSolution (torus (range ∘ D.curve c₁)) (torus (range ∘ D.curve c₀))
      (fun p => J n (κ n (p.1 + p.2 * I))) U
      (fun p => diskExtension (u n) (κ n (p.1 + p.2 * I))))
    (heq : ∀ n, ∀ p ∈ U ∩ Ioo (0 : ℝ) 1 ×ˢ univ, J n (κ n (p.1 + p.2 * I)) = F p) :
    let _ : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he _ _ hne).isClosedEmbedding.isEmbedding.comapMetricSpace e
    IsBoundedPiece (E := Fin D.d → ℂ) (torus (range ∘ D.curve c₁)) (torus (range ∘ D.curve c₀)) e
      U (fun _ => F) F fun n p => diskExtension (u n) (κ n (p.1 + p.2 * I)) := by
  intro inst
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  exact ⟨he _ _ hne, hUo, fun n => (hs n).congr_structure fun p hp => (heq n p hp).symm, hfam,
    hsq, hcoe⟩

end MultiAnalyticData

namespace MultiAnalyticData

open FamilySpace (Family)

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {a b c : Fin N}
  {Q₁ Q₂ Q₃ : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {T : ℝ} {F : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hF : IsTriangleFamily (range ∘ D.curve a) (range ∘ D.curve b) (range ∘ D.curve c) Δ.marked
    Δ.nearDiagonal Δ.metric Q₁ Q₂ Q₃ T F)

include hF in
/-- One triangle family has continuous coefficients in every chart that avoids the vertices. -/
theorem tendsto_chartCoeff_triangle {r : ℂ} (x : SymmetricProductSpace D.Surface D.d) {z : ℝ × ℝ}
    (hz : discChart r (z.1 + z.2 * I) ∈ puncturedTriangle) {y : Fin D.d → ℂ}
    (hy : y ∈ (chartAt (Fin D.d → ℂ) x).target) :
    Tendsto (fun p : ℕ × (Fin D.d → ℂ) =>
        chartCoeff (chartAt (Fin D.d → ℂ) x) (fun q => F (discChart r (q.1 + q.2 * I))) (z, p.2))
      (atTop ×ˢ 𝓝 y)
      (𝓝 (chartCoeff (chartAt (Fin D.d → ℂ) x)
        (fun q => F (discChart r (q.1 + q.2 * I))) (z, y))) :=
  Δ.tendsto_chartCoeff_triangles (fun _ => hF) hF tendsto_const_nhds x
    (g := fun q => discChart r (q.1 + q.2 * I)) hz hy

include hF in
/-- One triangle family is locally a family for compactness on the parts of the domains of the
three charts. -/
theorem isLocalStructureFamily_triangle (c₀ c₁ : Fin N) {U : Set (ℝ × ℝ)} :
    (U ⊆ upperDomain → IsLocalStructureFamily (torus (range ∘ D.curve c₁))
      (torus (range ∘ D.curve c₀)) U
      fun (_ : ℕ) (p : ℝ × ℝ) => F (discChart 1 (p.1 + p.2 * I))) ∧
    (U ⊆ lowerDomain → IsLocalStructureFamily (torus (range ∘ D.curve c₁))
      (torus (range ∘ D.curve c₀)) U
      fun (_ : ℕ) (p : ℝ × ℝ) => F (discChart 1 (p.1 + p.2 * I))) ∧
    (U ⊆ cornerDomain → IsLocalStructureFamily (torus (range ∘ D.curve c₁))
      (torus (range ∘ D.curve c₀)) U
      fun (_ : ℕ) (p : ℝ × ℝ) => F (discChart (-I) (p.1 + p.2 * I))) := by
  have mono : ∀ {D₀ : Set (ℝ × ℝ)} {K : ℝ × ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x},
      IsLocalStructureFamily (torus (range ∘ D.curve c₁)) (torus (range ∘ D.curve c₀)) D₀
        (fun _ : Unit => K) → U ⊆ D₀ →
      IsLocalStructureFamily (torus (range ∘ D.curve c₁)) (torus (range ∘ D.curve c₀)) U
        (fun _ : ℕ => K) := by
    intro D₀ K hK hsub δ hδ
    obtain ⟨J', hJ', he⟩ := (hK.comp fun _ : ℕ => ()) δ hδ
    exact ⟨J', hJ', fun i z hz hzU => he i z hz (hzU.trans hsub)⟩
  exact ⟨mono (Δ.isLocalStructureFamily_upper continuous_const (fun _ : Unit => hF) c₁ c₀),
    mono (Δ.isLocalStructureFamily_lower continuous_const (fun _ : Unit => hF) c₁ c₀),
    mono (Δ.isLocalStructureFamily_corner continuous_const (fun _ : Unit => hF) c₁ c₀)⟩

variable {J : ℕ → ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve a)) e)
  {A : ℕ → ℂ → ℂ} {V : ℕ → Set (ℝ × ℝ)}
  (hsq : HasSmallSquares e V fun n p => diskExtension (u n) (A n (discChart 1 (p.1 + p.2 * I))))
  (hV : ∀ β ≥ (2 : ℝ), ∀ᶠ n in atTop, upperCore β ∪ lowerCore β ⊆ V n)
  {g : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (hg : ∀ n (z : closedBall (0 : ℂ) 1), g n z = diskExtension (u n) (A n z))

include hF he hsq hV hg in
/-- **The cores of one part.**  If on every core the maps `g n`, which are the rectangles in the
coordinates `A n`, solve the equation from some index on and see the structures of `F` there, and
small squares carry little energy, their restrictions to the cores are bounded pieces. -/
theorem exists_isBoundedPiece_cores (hab : a ≠ b) (hac : a ≠ c)
    (hup : ∀ β ≥ (2 : ℝ), ∀ᶠ n in atTop,
      IsStripSolution (torus (range ∘ D.curve c)) (torus (range ∘ D.curve a))
        (fun p => J n (A n (discChart 1 (p.1 + p.2 * I)))) (upperCore β)
        (fun p => diskExtension (u n) (A n (discChart 1 (p.1 + p.2 * I)))) ∧
      ∀ p ∈ upperCore β ∩ Ioo (0 : ℝ) 1 ×ˢ univ,
        J n (A n (discChart 1 (p.1 + p.2 * I))) = F (discChart 1 (p.1 + p.2 * I)))
    (hlow : ∀ β ≥ (2 : ℝ), ∀ᶠ n in atTop,
      IsStripSolution (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a))
        (fun p => J n (A n (discChart 1 (p.1 + p.2 * I)))) (lowerCore β)
        (fun p => diskExtension (u n) (A n (discChart 1 (p.1 + p.2 * I)))) ∧
      ∀ p ∈ lowerCore β ∩ Ioo (0 : ℝ) 1 ×ˢ univ,
        J n (A n (discChart 1 (p.1 + p.2 * I))) = F (discChart 1 (p.1 + p.2 * I))) :
    let _ : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he _ _ hab).isClosedEmbedding.isEmbedding.comapMetricSpace e
    (∀ β ≥ (2 : ℝ), ∃ M, IsBoundedPiece (E := Fin D.d → ℂ) (torus (range ∘ D.curve c))
      (torus (range ∘ D.curve a)) e (upperCore β) (fun _ p => F (discChart 1 (p.1 + p.2 * I)))
      (fun p => F (discChart 1 (p.1 + p.2 * I)))
      fun n => cornerForm 1 (diskExtension (g (n + M)))) ∧
    ∀ β ≥ (2 : ℝ), ∃ M, IsBoundedPiece (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e (lowerCore β) (fun _ p => F (discChart 1 (p.1 + p.2 * I)))
      (fun p => F (discChart 1 (p.1 + p.2 * I)))
      fun n => cornerForm 1 (diskExtension (g (n + M))) := by
  intro inst
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have key : ∀ {c₀ : Fin N} {U : Set (ℝ × ℝ)}, a ≠ c₀ → IsOpen U →
      IsLocalStructureFamily (torus (range ∘ D.curve c₀)) (torus (range ∘ D.curve a)) U
        (fun (_ : ℕ) (p : ℝ × ℝ) => F (discChart 1 (p.1 + p.2 * I))) →
      (∀ p ∈ U ∩ Icc (0 : ℝ) 1 ×ˢ univ, discChart 1 (p.1 + p.2 * I) ∈ puncturedTriangle) →
      (∀ᶠ n in atTop, U ⊆ V n) →
      (∀ᶠ n in atTop, IsStripSolution (torus (range ∘ D.curve c₀)) (torus (range ∘ D.curve a))
          (fun p => J n (A n (discChart 1 (p.1 + p.2 * I)))) U
          (fun p => diskExtension (u n) (A n (discChart 1 (p.1 + p.2 * I)))) ∧
        ∀ p ∈ U ∩ Ioo (0 : ℝ) 1 ×ˢ univ,
          J n (A n (discChart 1 (p.1 + p.2 * I))) = F (discChart 1 (p.1 + p.2 * I))) →
      ∃ M, IsBoundedPiece (E := Fin D.d → ℂ) (torus (range ∘ D.curve c₀))
        (torus (range ∘ D.curve a)) e U (fun _ p => F (discChart 1 (p.1 + p.2 * I)))
        (fun p => F (discChart 1 (p.1 + p.2 * I)))
        fun n => cornerForm 1 (diskExtension (g (n + M))) := by
    intro c₀ U hne hUo hfam hav hUV hev
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hUV.and hev)
    have hp := isBoundedPiece_polygon he (u := fun n => u (n + M)) (J := fun n => J (n + M)) hne
      hUo (κ := fun n w => A (n + M) (discChart 1 w))
      ((hsq.comp (· + M)).mono fun n => (hM _ (Nat.le_add_left M n)).1) hfam
      (fun x z hz hzU y hy => Δ.tendsto_chartCoeff_triangle hF x (hav z ⟨hzU, hz⟩) hy)
      (fun n => (hM _ (Nat.le_add_left M n)).2.1) fun n => (hM _ (Nat.le_add_left M n)).2.2
    refine ⟨M, ⟨hp.target, hp.isOpen, fun n => (hp.solution n).congr_strip fun p hpU => ?_,
      hp.family, fun η hη δ hδ => ?_, hp.tendsto_coeff⟩⟩
    · have hre : ((p.1 : ℂ) + p.2 * I).re ∈ Icc (0 : ℝ) 1 := by rw [re_coord]; exact hpU.2.1
      rw [cornerForm, diskExtension, dif_pos (mem_closedBall_zero_iff.2
        (norm_discChart_le norm_one hre)), hg]
    · obtain ⟨ρ, hρ, hsm⟩ := hp.small η hη δ hδ
      refine ⟨ρ, hρ, fun n z hz s hs' hzU => le_trans (le_of_eq ?_) (hsm n z hz s hs' hzU)⟩
      refine setLIntegral_congr_fun ((measurableSet_Ioo.prod MeasurableSet.univ).inter
        measurableSet_closedBall) fun w hw => ?_
      rw [Filter.EventuallyEq.fderiv_eq]
      refine eventually_of_mem (Icc_prod_univ_mem_nhds hw.1) fun q hq => congrArg e ?_
      have hre : ((q.1 : ℂ) + q.2 * I).re ∈ Icc (0 : ℝ) 1 := by rw [re_coord]; exact hq.1
      rw [cornerForm, diskExtension, dif_pos (mem_closedBall_zero_iff.2
        (norm_discChart_le norm_one hre)), hg]
  have hav : ∀ p ∈ (upperDomain ∪ lowerDomain) ∩ Icc (0 : ℝ) 1 ×ˢ univ,
      discChart 1 (p.1 + p.2 * I) ∈ puncturedTriangle := by
    intro p hp
    refine ⟨mem_closedBall_zero_iff.2 (norm_discChart_le norm_one
      (by rw [re_coord]; exact hp.2.1)), ?_⟩
    rw [discChart, one_mul]
    refine stripMap_notMem_vertices (by rw [re_coord]; exact hp.2.1) fun h => ?_
    have h1 : p.1 = 0 := by simpa using congrArg Complex.re h
    have h2 : p.2 = 0 := by simpa using congrArg Complex.im h
    rcases hp.1 with (h' | h') | (h' | h') <;> linarith
  refine ⟨fun β hβ => ?_, fun β hβ => ?_⟩
  · have hsub := (cores_subset (b := β) (by linarith)).1
    exact key hac (isOpen_cores β).1 ((Δ.isLocalStructureFamily_triangle hF a c).1 hsub)
      (fun p hp => hav p ⟨Or.inl (hsub hp.1), hp.2⟩)
      ((hV β hβ).mono fun n hn => subset_union_left.trans hn) (hup β hβ)
  · have hsub := (cores_subset (b := β) (by linarith)).2
    exact key hab (isOpen_cores β).2 ((Δ.isLocalStructureFamily_triangle hF a b).2.1 hsub)
      (fun p hp => hav p ⟨Or.inr (hsub hp.1), hp.2⟩)
      ((hV β hβ).mono fun n hn => subset_union_right.trans hn) (hlow β hβ)

end MultiAnalyticData

end FloerAnalysis
