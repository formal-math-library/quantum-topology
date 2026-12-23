/-
Triangular regions for three families: the class of their product and its count.
-/
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.HS.Proofs.ProductTriangleCount
import Canon.Lemmas.FloerAnalysis.HS.SmallTriangles
import Canon.Lemmas.FloerAnalysis.HS.TriangleNonneg
import Canon.Lemmas.FloerAnalysis.SURG.TriangleParity
import Canon.Lemmas.FloerAnalysis.Triangle.Multiplicity

/-!
# Triangular regions of three families

One triangular region for each index, in a chart in which its sides, on the circles of that index
of three families, turn as straight sides, gives a holomorphic triangle in a class of index zero
whose domain is non-negative and zero off the regions.  At points dense outside the regions it is
the only one, so it is counted oddly once the linearised equation is Fredholm.

## Main definitions

* `FloerAnalysis.Surgery.EdgeRegions`: the regions and their data.

## Main results

* `FloerAnalysis.Surgery.EdgeRegions.exists_class`: the class and its domain.
* `FloerAnalysis.Surgery.EdgeRegions.hasOddCountAt`: the odd count.
-/

open Set Metric Function HeegaardFloer HeegaardFloer.ClassMaslov HeegaardFloer.CurveFamily
open Manifold Manifold3
open scoped Manifold ContDiff Real ENNReal

noncomputable section

namespace FloerAnalysis.Surgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- Triangular regions for the circles of each index of three families, their conformal maps,
charts and directions of the sides. -/
structure EdgeRegions (a b c : Fin d → Circle → S) where
  /-- The regions. -/
  K : Fin d → Set S
  /-- The conformal maps. -/
  Φ : Fin d → S → ℂ
  /-- The inverse maps. -/
  Ψ : Fin d → ℂ → S
  /-- The charts. -/
  φ : Fin d → OpenPartialHomeomorph S ℂ
  /-- The parameters of the first edge. -/
  σa : ℝ → Fin d → Circle
  /-- The parameters of the second edge. -/
  σb : ℝ → Fin d → Circle
  /-- The parameters of the third edge. -/
  σc : ℝ → Fin d → Circle
  /-- The directions of the first edge. -/
  La : ℝ → Fin d → ℝ
  /-- The directions of the second edge. -/
  Lb : ℝ → Fin d → ℝ
  /-- The directions of the third edge. -/
  Lc : ℝ → Fin d → ℝ
  /-- The regions are triangles for the three families. -/
  region : ∀ k, IsTriangleRegion (K k) (circleSet a) (circleSet b ∪ circleSet c) (Φ k) (Ψ k)
  /-- The charts are in the atlas. -/
  chart_mem : ∀ k, φ k ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S
  /-- The charts hold the regions. -/
  subset_source : ∀ k, K k ⊆ (φ k).source
  /-- The edges. -/
  edges : ∀ k, Isotopy.IsEdgeTurns (φ k) (Ψ k) (a k) (b k) (c k) (fun s => σa s k)
    (fun s => σb s k) (fun s => σc s k) (fun s => La s k) (fun s => Lb s k) (fun s => Lc s k)

namespace EdgeRegions

variable {a b c : Fin d → Circle → S} (T : EdgeRegions a b c)

/-- The products of the edges lie on the tori. -/
theorem mem_torus :
    (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (SymmetricProductSpace.mk fun k => T.Ψ k z) ∈
      HeegaardFloer.torus (range ∘ a)) ∧
    (∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → (SymmetricProductSpace.mk fun k => T.Ψ k z) ∈
      HeegaardFloer.torus (range ∘ b)) ∧
    ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → (SymmetricProductSpace.mk fun k => T.Ψ k z) ∈
      HeegaardFloer.torus (range ∘ c) := by
  have hpi := Real.pi_pos
  have key : ∀ z : ℂ, ‖z‖ = 1 → Complex.exp (z.arg * Complex.I) = z := fun z hz => by
    simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
  refine ⟨fun z hz hre => ⟨_, fun k => ⟨_, ((T.edges k).param_a z.arg ?_).trans
    (by rw [key z hz])⟩, rfl⟩, fun z hz hre him => ?_, fun z hz hre him =>
    ⟨_, fun k => ⟨_, ((T.edges k).param_c z.arg ?_).trans (by rw [key z hz])⟩, rfl⟩⟩
  · exact abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 hre)
  · obtain ⟨s, hs, e⟩ : ∃ s ∈ Icc π (3 * π / 2), Complex.exp ((s : ℂ) * Complex.I) = z := by
      set α := (-z).arg
      have h0 : 0 ≤ α := Complex.arg_nonneg_iff.2 (by simpa using him)
      have h1 : α ≤ π / 2 := (abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 (by simpa using hre))).2
      refine ⟨α + π, ⟨by linarith, by linarith⟩, ?_⟩
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, key _ (by simpa using hz)]
      ring
    exact ⟨_, fun k => ⟨_, ((T.edges k).param_b s hs).trans (by rw [e])⟩, rfl⟩
  · refine ⟨?_, Complex.arg_le_pi z⟩
    by_contra hlt
    push Not at hlt
    have h1 : z.re = Real.cos z.arg := by
      rw [Complex.cos_arg (norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)), hz, div_one]
    have h2 := Real.cos_pos_of_mem_Ioo (x := z.arg)
      ⟨by linarith [Complex.arg_nonneg_iff.2 him], hlt⟩
    linarith

/-- The regions are closed. -/
theorem isClosed_iUnion [T2Space S] : IsClosed (⋃ k, T.K k) :=
  isClosed_iUnion_of_finite fun k => ((T.region k).image_eq ▸
    (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      (T.region k).inv_continuousOn).isClosed

variable [RiemannSurface S] [Nonempty S] {x y v : SymmetricProductSpace S d}

/-- **The class at the vertices.**  The product of disjoint regions gives a class of index zero at
their vertices with a non-negative domain that is zero off the regions. -/
theorem exists_class (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (hdisj : Pairwise (Function.onFun Disjoint T.K))
    (hx : x = SymmetricProductSpace.mk fun k => T.Ψ k (-Complex.I))
    (hy : y = SymmetricProductSpace.mk fun k => T.Ψ k (-1))
    (hv : v = SymmetricProductSpace.mk fun k => T.Ψ k Complex.I) :
    ∃ (ψ : TriangleClass (HeegaardFloer.torus (range ∘ a)) (HeegaardFloer.torus (range ∘ b))
        (HeegaardFloer.torus (range ∘ c)) x y v) (f : S → ℤ),
      IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ 0 ∧
      (∀ p, (∀ k, p ∉ T.K k) → IsTriangleMultiplicity p ψ 0) ∧
      HS.IsTriangleDomain a b c x y v f ∧
      ∀ p, p ∉ circleSet a → p ∉ circleSet b → p ∉ circleSet c →
        0 ≤ f p ∧ ((∀ k, p ∉ T.K k) → f p = 0) ∧
          ∀ n, IsTriangleMultiplicity p ψ n ↔ n = f p := by
  obtain ⟨hta, htb, htc⟩ := T.mem_torus
  obtain ⟨u, hu, huΨ, hmem, hzero⟩ := exists_smallTriangle hta htb htc hx hy hv T.region
  obtain ⟨f, hf, hnn, hmult⟩ := HS.exists_nonneg_isTriangleDomain
    (a := a) (b := b) (c := c) (B := univ) ha hb hc isOpen_univ
    (subset_univ _) (fun _ _ _ _ _ => rfl)
    (fun p hp => ⟨p, mem_connectedComponentIn hp, trivial⟩) hmem
  refine ⟨Quot.mk _ ⟨u, hu⟩, f, ?_, hzero, hf, fun p h₁ h₂ h₃ =>
    ⟨hnn p ⟨⟨trivial, fun e => e.elim h₁ h₂⟩, h₃⟩, fun hp => ((hmult p h₁ h₂ h₃ 0).1
      (hzero p hp)).symm, hmult p h₁ h₂ h₃⟩⟩
  exact isTriangleIndex_smallTriangle T.region hdisj huΨ hu T.chart_mem T.subset_source
    ha hb hc 1 1 1
    (fun s hs k => (T.edges k).param_a s hs) (fun s hs k => (T.edges k).param_c s hs)
    (fun s hs k => (T.edges k).param_b s hs) (fun k => (T.edges k).cont_a)
    (fun k => (T.edges k).cont_c) (fun k => (T.edges k).cont_b)
    (fun s hs k => (T.edges k).turn_a s hs) (fun s hs k => (T.edges k).turn_c s hs)
    (fun s hs k => (T.edges k).turn_b s hs) (mx := 0) (my := 0) (mv := 0)
    (fun k => by simpa using (T.edges k).vertex_x) (fun k => by simpa using (T.edges k).vertex_y)
    (fun k => by simpa using (T.edges k).vertex_v) fun k => by simp

end EdgeRegions

section Count

variable {N : ℕ} {M : MultiDiagram N} {i j l : Fin N} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The count at the vertices**, at points dense outside the regions and off the three
families. -/
theorem EdgeRegions.hasOddCountAt
    (T : EdgeRegions (M.curve i) (M.curve j) (M.curve l)) (hij : i ≠ j) (hjl : j ≠ l)
    (hil : i ≠ l) (hdisj : Pairwise (Function.onFun Disjoint T.K)) (hadm : M.IsAdmissible)
    (hp : 2 < p) (hp' : p ≠ ⊤) (Δ : MultiAnalyticData M)
    (hfred : HasTriangleFredholm (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 p)
    (hindex : HasTriangleFredholmIndex (range ∘ M.curve i) (range ∘ M.curve j)
      (range ∘ M.curve l) Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _)
        (complexStructurePath _) (complexStructurePath _) 1 p)
    (x : M.Generator i j) (y : M.Generator j l) (v : M.Generator i l)
    (hx : x.1 = SymmetricProductSpace.mk fun k => T.Ψ k (-Complex.I))
    (hy : y.1 = SymmetricProductSpace.mk fun k => T.Ψ k (-1))
    (hv : v.1 = SymmetricProductSpace.mk fun k => T.Ψ k Complex.I) {D : Set M.Surface}
    (hw : range M.w ⊆ D) (hdense : (⋃ k, T.K k)ᶜ ⊆ closure D)
    (hoff : ∀ q ∈ D, q ∉ circleSet (M.curve i) ∧ q ∉ circleSet (M.curve j) ∧
      q ∉ circleSet (M.curve l))
    (hDK : ∀ q ∈ D, ∀ k, q ∉ T.K k) :
    HasOddCountAt Δ i j l x.1 y.1 v.1 D := by
  intro J hJ hlim L hL hLlim
  obtain ⟨hta, htb, htc⟩ := T.mem_torus
  obtain ⟨u, hu, huniq⟩ := setOf_smallTriangle_eq (a := range ∘ M.curve i)
    (b := range ∘ M.curve j) (c := range ∘ M.curve l) T.region hta htb htc hx hy hv hdisj hdense
    (fun q hq => (hoff q hq).1) (fun q hq => (hoff q hq).2.1) (fun q hq => (hoff q hq).2.2) hDK
  obtain ⟨-, -, h₀, -⟩ := huniq.superset rfl
  obtain ⟨hr₁, hr₂, hr₃⟩ := MultiAnalyticData.meetsEveryRegion_smallTriangles
    (D := M) (i := i) (j := j) (l := l) hjl T.region hdisj
    (fun k z h1 h2 h3 => mem_iUnion_of_mem_points (htb z h1 h2 h3)
      (SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩))
    (fun k z h1 h2 h3 => mem_iUnion_of_mem_points (htc z h1 h2 h3)
      (SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩)) hdense
  exact Δ.eventually_odd_edgeTurns (x := x) (y := y) (v := v) hij hjl hil hp hp' hfred hindex
    T.region hdisj T.chart_mem T.subset_source h₀ hu hadm hw
    (fun q hq k => ⟨fun e => (hoff q hq).1 (mem_iUnion.2 ⟨k, e⟩),
      fun e => (hoff q hq).2.1 (mem_iUnion.2 ⟨k, e⟩),
      fun e => (hoff q hq).2.2 (mem_iUnion.2 ⟨k, e⟩)⟩)
    hr₁ hr₂ hr₃ huniq hJ hlim hL hLlim T.edges

end Count

end FloerAnalysis.Surgery

end
