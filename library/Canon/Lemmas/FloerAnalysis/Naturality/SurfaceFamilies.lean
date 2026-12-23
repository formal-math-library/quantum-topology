/-
Periodic domains of two families of circles on the surface of a diagram.
-/
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.Lemmas.FloerAnalysis.CLS.DomainBoundary
import Canon.Lemmas.Manifold3.DiagramTransport

/-!
# Periodic domains on the surface of a diagram

Periodic domains of two families of circles on the surface of a diagram are locally constant off the
circles, so a third family of circles hides none of their values.

## Main results

* `HeegaardFloer.AnalyticDiagram.eventually_eq_of_isPeriodicDomain`: domains are locally constant.
* `HeegaardFloer.AnalyticDiagram.exists_notMem_circleSet`: every value is one off a third family.
-/

open scoped Manifold ContDiff Topology
open Set Topology Manifold3 HeegaardFloer.CurveFamily FloerAnalysis

namespace HeegaardFloer.AnalyticDiagram

/-- The standard handlebody has an interior point. -/
private theorem interior_handlebody_nonempty (g : ℕ) : (interior (handlebody g)).Nonempty := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (g : ℝ) + 1 / 2 := ⟨_, rfl⟩
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hn : ∀ x : ℝ, 0 ≤ x → ‖(x : ℂ)‖ = x := fun x hx => by
    rw [Complex.norm_real, Real.norm_of_nonneg hx]
  refine ⟨((a : ℂ), (1 / 2 : ℝ)), mem_interior.2
    ⟨Metric.ball (a : ℂ) (1 / 4) ×ˢ Ioo (0 : ℝ) 1, ?_, Metric.isOpen_ball.prod isOpen_Ioo,
      Metric.mem_ball_self (by norm_num), by norm_num, by norm_num⟩⟩
  rintro ⟨z, t⟩ ⟨hz, ht⟩
  have hz' : ‖z - (a : ℂ)‖ < 1 / 4 := mem_ball_iff_norm.1 hz
  have h1 : ‖z‖ ≤ (g : ℝ) + 3 / 4 := by
    have := norm_add_le (z - (a : ℂ)) (a : ℂ)
    rw [sub_add_cancel, hn a (by linarith)] at this
    linarith
  have h2 : ∀ k : ℕ, k < g → 1 ≤ ‖z - (k : ℂ)‖ := fun k hk => by
    have hk' : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
    have h3 : ‖(a : ℂ) - (k : ℂ)‖ = a - k := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, hn _ (by linarith)]
    have := norm_add_le ((a : ℂ) - z) (z - (k : ℂ))
    rw [sub_add_sub_cancel, norm_sub_rev (a : ℂ) z, h3] at this
    linarith
  refine ⟨⟨h1.trans ?_, fun k hk => le_trans ?_ (h2 k hk)⟩, ht.1.le, ht.2.le⟩
  · linarith
  · norm_num

/-- A family of embedded circles has dense complement. -/
private theorem dense_compl_iUnion_range {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {d : ℕ} {c : Fin d → Circle → S} (hc : IsCurveFamily c) :
    Dense (⋃ k, range (c k))ᶜ := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨p, hp⟩
  by_cases hpc : p ∈ ⋃ k, range (c k)
  · obtain ⟨k, s, rfl⟩ := mem_iUnion.1 hpc
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
    obtain ⟨r, Ψ, -, -, hΨ, hsub, -, hline⟩ :=
      exists_straightening_arc (n := 1) one_ne_zero hc hc.contMDiff k θ (hU.mem_nhds hp)
    have hmem : (Complex.I / 2 : ℂ) ∈ Ψ.target := by
      rw [hΨ.target_eq, mem_ball_zero_iff]
      norm_num
    refine ⟨Ψ.symm (Complex.I / 2), hsub (Ψ.map_target hmem), fun h => ?_⟩
    have := (hline _ (Ψ.map_target hmem)).1 h
    rw [Ψ.right_inv hmem] at this
    norm_num at this
  · exact ⟨p, hp, hpc⟩

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)
  {a b c : Fin (D.genus + 1 - 1) → Circle → D.Surface}

/-- The two handlebodies are different. -/
theorem upperBody_ne_lowerBody : D.upperBody ≠ D.lowerBody := by
  intro h
  obtain ⟨e, he⟩ := D.isDiagram.isPointed.isHeegaardSplitting.exists_homeomorph_fst
  obtain ⟨p, hp⟩ := interior_handlebody_nonempty D.genus
  have := (he (e.symm ⟨p, interior_subset hp⟩)).1 (h.symm.subset (e.symm _).2)
  rw [e.apply_symm_apply] at this
  exact this.2 hp

/-- The surface off a set of points, seen in the manifold. -/
theorem image_compl (A : Set D.Surface) :
    D.inclusion '' Aᶜ = (D.lowerBody ∩ D.upperBody) \ (D.inclusion '' A) := by
  rw [image_compl_eq_range_sdiff_image D.isDiagram.complexStructure.isEmbedding.injective,
    D.isDiagram.complexStructure.range_eq]

/-- A periodic domain is locally constant off its circles. -/
theorem eventually_eq_of_isPeriodicDomain (hb : IsCurveFamily b) (hc : IsCurveFamily c) {w : Set M}
    {φ : M → ℤ} (h : IsPeriodicDomain (D.lowerBody ∩ D.upperBody)
      (circleSet fun i => D.inclusion ∘ b i) (circleSet fun i => D.inclusion ∘ c i) w φ)
    {q : D.Surface} (hq : q ∉ circleSet b ∪ circleSet c) :
    ∀ᶠ y in 𝓝 q, φ (D.inclusion y) = φ (D.inclusion q) := by
  have hι := D.isDiagram.complexStructure.isEmbedding
  have : T2Space D.Surface := hι.t2Space
  refine DomainBoundary.eventually_eq_of_regions (f := φ ∘ D.inclusion)
    (DomainBoundary.isClosed_curves hb) (DomainBoundary.isClosed_curves hc) (fun z hz y hy => ?_) hq
  have e := D.image_compl (circleSet b ∪ circleSet c)
  rw [image_union, ← circleSet_comp, ← circleSet_comp] at e
  refine h.1 _ (e ▸ mem_image_of_mem _ hz) _ ?_
  rw [← e, ← BordismB.image_connectedComponentIn_of_isEmbedding hι rfl]
  exact mem_image_of_mem _ hy

/-- Every value of a periodic domain off its circles is one off the circles of a third family. -/
theorem exists_notMem_circleSet (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) {w : Set M} {φ : M → ℤ} (h : IsPeriodicDomain
      (D.lowerBody ∩ D.upperBody) (circleSet fun i => D.inclusion ∘ a i)
      (circleSet fun i => D.inclusion ∘ b i) w φ) {y : M}
    (hy : y ∈ (D.lowerBody ∩ D.upperBody) \ (circleSet (fun i => D.inclusion ∘ a i) ∪
      circleSet fun i => D.inclusion ∘ b i)) :
    ∃ p ∈ (D.lowerBody ∩ D.upperBody) \ (circleSet (fun i => D.inclusion ∘ a i) ∪
      circleSet fun i => D.inclusion ∘ b i),
      p ∉ circleSet (fun i => D.inclusion ∘ c i) ∧ φ p = φ y := by
  have hι := D.isDiagram.complexStructure.isEmbedding
  have : T2Space D.Surface := hι.t2Space
  simp only [circleSet_comp, ← image_union, ← D.image_compl] at hy ⊢
  obtain ⟨q, hq, rfl⟩ := hy
  obtain ⟨y, hyc, hyP, hyab⟩ := (dense_compl_iUnion_range hc).inter_nhds_nonempty
    ((D.eventually_eq_of_isPeriodicDomain ha hb h hq).and
      (((DomainBoundary.isClosed_curves ha).union
        (DomainBoundary.isClosed_curves hb)).isOpen_compl.mem_nhds hq))
  exact ⟨_, mem_image_of_mem _ hyab, fun h => hyc (hι.injective.mem_set_image.1 h), hyP⟩

end HeegaardFloer.AnalyticDiagram
