/-
A closed part of a surface with circles as frontier.
-/
import Canon.Other.Proofs.Lemmas.Manifold.CompactDomain.HalfCharts
import Canon.Other.Proofs.Lemmas.Manifold.Surface.FlatCurve
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# A part of a surface with circles as frontier

Let a closed part of a surface be the closure of an open part that holds each point with a
neighbourhood in the part, and let the rest be finitely many disjoint circles. Embedded curves in
surfaces are locally flat, so near each circle the part is one half plane: it is a surface with
boundary and its boundary lies in the circles.

## Main results

* `LowDimensionalTopology.Tower.isTopologicalManifoldWithBoundary_of_frontier_circles`.

This file contains auxiliary lemmas only.
-/

open Set Metric Filter Function Topology Canon
open scoped Manifold

noncomputable section

namespace LowDimensionalTopology.Tower

variable {E : Type*} [TopologicalSpace E] [T2Space E] [SecondCountableTopology E] {X S I : Set E}

/-- The plane as pairs of a height above the real axis, in either direction, and a place on it. -/
def axisCoordinates (σ : ℝ) (hσ : σ * σ = 1) : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun z := !₂[σ * z.im, z.re]
  invFun v := ⟨v 1, σ * v 0⟩
  left_inv z := Complex.ext (by simp) (by simp [← mul_assoc, hσ])
  right_inv v := PiLp.ext fun l => by fin_cases l <;> simp [← mul_assoc, hσ]
  continuous_toFun := by fun_prop
  continuous_invFun := Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop :
    Continuous fun v : EuclideanSpace ℝ (Fin 2) => (v 1, σ * v 0))

omit [T2Space E] [SecondCountableTopology E] in
/-- A point of the open part has a chart in which the part is everything and higher than zero. -/
theorem exists_chart_of_mem_interior (hX : HasPlaneCharts X) (hI : I ⊆ S)
    (hIo : IsOpen (Subtype.val ⁻¹' I : Set X)) {p : X} (hp : (p : E) ∈ I) :
    ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2)), p ∈ e.source ∧
      (∀ y ∈ e.source, y ∈ Subtype.val ⁻¹' S ↔ 0 ≤ e y 0) ∧ 0 < e p 0 := by
  obtain ⟨φ, hφ⟩ := hX p
  let T : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    ((Homeomorph.addRight (-φ p + Complex.I)).trans (axisCoordinates 1 (one_mul 1)))
  let e₀ := φ.trans T.toOpenPartialHomeomorph
  have hT : ∀ y, e₀ y 0 = (φ y - φ p).im + 1 := fun y => by
    simp [e₀, T, axisCoordinates, sub_eq_add_neg, add_assoc]
  have hU : IsOpen (Subtype.val ⁻¹' I ∩ (e₀.source ∩ e₀ ⁻¹' {v | 0 < v 0})) :=
    hIo.inter (e₀.isOpen_inter_preimage (isOpen_lt continuous_const (by fun_prop)))
  refine ⟨e₀.restrOpen _ hU, ⟨by simp [e₀, hφ], hp, by simp [e₀, hφ], ?_⟩, fun y hy => ?_, ?_⟩
  · show 0 < e₀ p 0
    simp [hT]
  · exact iff_of_true (hI hy.2.1) (show 0 ≤ e₀ y 0 from le_of_lt hy.2.2.2)
  · show 0 < e₀ p 0
    simp [hT]

omit [SecondCountableTopology E] in
/-- A point of a frontier circle has a chart in which the part is the closed upper half. -/
theorem exists_chart_of_mem_circle (hX : HasPlaneCharts X) (hI : I ⊆ S) (hSX : S ⊆ X)
    (hS : IsClosed S) (hIo : IsOpen (Subtype.val ⁻¹' I : Set X))
    (hmax : ∀ y ∈ S, (∀ᶠ z in 𝓝[X] y, z ∈ S) → y ∈ I) (hcl : S ⊆ closure I) {k : ℕ}
    {r : Fin k → C(Circle, E)} (hr : ∀ i, IsEmbedding (r i))
    (hdisj : Pairwise fun i j => Disjoint (range (r i)) (range (r j)))
    (hfr : S \ I = ⋃ i, range (r i)) {p : X} (hp : (p : E) ∈ S \ I) :
    ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2)), p ∈ e.source ∧
      ∀ y ∈ e.source, y ∈ Subtype.val ⁻¹' S ↔ 0 ≤ e y 0 := by
  classical
  obtain ⟨i, θ, hθ⟩ := mem_iUnion.1 (hfr.subset hp)
  obtain ⟨t₀, ht₀⟩ : ∃ t : ℝ, Circle.exp (2 * Real.pi * t) = θ := by
    obtain ⟨u, rfl⟩ := Circle.exp_surjective θ
    exact ⟨u / (2 * Real.pi), by rw [mul_div_cancel₀ u (by positivity)]⟩
  have hrX : ∀ j z, r j z ∈ X := fun j z =>
    hSX (hfr.superset (mem_iUnion.2 ⟨j, z, rfl⟩)).1
  let γ : ℝ → X := fun t => ⟨r i (Circle.exp (2 * Real.pi * t)), hrX i _⟩
  obtain ⟨c, δ₀, hδ₀, hsrc, hcγ, hflat⟩ := exists_flatChart hX (γ := γ) (by fun_prop)
    (fun t => Subtype.ext <| congrArg (r i) <| by
      rw [mul_add, mul_one, Circle.exp_add_two_pi]) (fun s t h => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hr i).injective (congrArg Subtype.val h))
      refine ⟨-m, ?_⟩
      push_cast
      nlinarith [Real.pi_pos, hm]) t₀
  have hct₀ : c (t₀ : ℂ) = p := by
    rw [hcγ t₀ (by simpa using hδ₀)]
    exact Subtype.ext (by rw [← hθ, ← ht₀])
  -- away from the other circles
  set O := (Subtype.val ⁻¹' (⋃ j ∈ {j | j ≠ i}, range (r j)) : Set X)ᶜ
  have hO : IsOpen O := (IsClosed.preimage continuous_subtype_val ((Set.toFinite _).isClosed_biUnion
    fun j _ => (isCompact_range (r j).continuous).isClosed)).isOpen_compl
  have hpO : p ∈ O := fun h => by
    obtain ⟨j, hj, hpj⟩ := mem_iUnion₂.1 h
    exact disjoint_left.1 (hdisj hj) hpj ⟨θ, hθ⟩
  obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.1 (c.isOpen_inter_preimage hO) t₀
    ⟨by rw [hsrc]; exact mem_ball_self hδ₀, by rwa [mem_preimage, hct₀]⟩
  have haxis : ∀ z ∈ ball (t₀ : ℂ) δ, (c z : E) ∈ S \ I ↔ z.im = 0 := fun z hz => by
    have hz₀ : z ∈ ball (t₀ : ℂ) δ₀ := hsrc ▸ (hδO hz).1
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨j, ψ, hψ⟩ := mem_iUnion.1 (hfr.subset h)
      obtain rfl : j = i := by_contra fun hj => (hδO hz).2 (mem_biUnion hj ⟨ψ, hψ⟩)
      obtain ⟨u, rfl⟩ := Circle.exp_surjective ψ
      exact hflat z hz₀ ⟨u / (2 * Real.pi), Subtype.ext (by
        show r j (Circle.exp _) = _
        rw [mul_div_cancel₀ u (by positivity), hψ])⟩
    · have hz' : z = (z.re : ℂ) := Complex.ext rfl (by simp [h])
      rw [hz', hcγ z.re (by
        rw [hz', mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] at hz₀
        exact hz₀)]
      exact hfr.superset (mem_iUnion.2 ⟨i, _, rfl⟩)
  obtain ⟨W, hW, hWe⟩ := isOpen_induced_iff.1 hIo
  have hside : ∀ σ : ℝ, (∀ z ∈ ball (t₀ : ℂ) δ, 0 < σ * z.im → (c z : E) ∈ S) ∨
      ∀ z ∈ ball (t₀ : ℂ) δ, 0 < σ * z.im → (c z : E) ∉ S := fun σ => by
    set H := ball (t₀ : ℂ) δ ∩ {z | 0 < σ * z.im}
    have hH : IsPreconnected ((fun z => (c z : E)) '' H) :=
      (((convex_ball _ _).inter ((convex_Ioi (0 : ℝ)).linear_preimage
        (σ • Complex.imLm))).isPreconnected).image _
        (continuous_subtype_val.comp_continuousOn (c.continuousOn.mono fun z hz => (hδO hz.1).1))
    have hoff : ∀ y ∈ (fun z => (c z : E)) '' H, y ∈ W ∨ y ∈ Sᶜ := by
      rintro _ ⟨z, ⟨hz, hz0⟩, rfl⟩
      refine (em ((c z : E) ∈ S)).imp (fun hzS => ?_) id
      refine hWe.superset (show (c z : E) ∈ I from by_contra fun hzI => ?_)
      simp [(haxis z hz).1 ⟨hzS, hzI⟩] at hz0
    by_contra! h
    obtain ⟨⟨a, ha, ha0, haS⟩, b, hb, hb0, hbS⟩ := h
    obtain ⟨_, ⟨z, hz, rfl⟩, hzW, hzS⟩ := hH W Sᶜ hW hS.isOpen_compl hoff
      ⟨_, mem_image_of_mem _ ⟨hb, hb0⟩, (hoff _ (mem_image_of_mem _ ⟨hb, hb0⟩)).resolve_right
        fun h => h hbS⟩ ⟨_, mem_image_of_mem _ ⟨ha, ha0⟩, haS⟩
    exact hzS (hI (hWe.subset hzW))
  -- one side is in the part and the other is not
  have hnbhd : c '' ball (t₀ : ℂ) δ ∈ 𝓝 p :=
    (c.isOpen_image_of_subset_source isOpen_ball fun z hz => (hδO hz).1).mem_nhds
      ⟨t₀, mem_ball_self hδ, hct₀⟩
  have haxisS : ∀ z ∈ ball (t₀ : ℂ) δ, z.im = 0 → (c z : E) ∈ S := fun z hz h =>
    ((haxis z hz).2 h).1
  obtain ⟨σ, hσ, hσS⟩ : ∃ σ : ℝ, σ * σ = 1 ∧
      ∀ z ∈ ball (t₀ : ℂ) δ, ((c z : E) ∈ S ↔ 0 ≤ σ * z.im) := by
    rcases hside 1 with hu | hu <;> rcases hside (-1) with hd | hd
    · refine absurd (hmax p hp.1 ?_) hp.2
      rw [← map_nhds_subtype_val p, eventually_map]
      filter_upwards [hnbhd] with _ ⟨z, hz, hy⟩
      subst hy
      rcases lt_trichotomy z.im 0 with h | h | h
      exacts [hd z hz (by linarith), haxisS z hz h, hu z hz (by linarith)]
    · refine ⟨1, one_mul 1, fun z hz => ⟨fun hzS => ?_, fun h => ?_⟩⟩
      · by_contra hlt
        exact hd z hz (by linarith) hzS
      · rcases h.lt_or_eq with h | h
        exacts [hu z hz h, haxisS z hz (by linarith)]
    · refine ⟨-1, by norm_num, fun z hz => ⟨fun hzS => ?_, fun h => ?_⟩⟩
      · by_contra hlt
        exact hu z hz (by linarith) hzS
      · rcases h.lt_or_eq with h | h
        exacts [hd z hz h, haxisS z hz (by linarith)]
    · exfalso
      have hnb := image_mem_map (m := (Subtype.val : X → E)) hnbhd
      rw [map_nhds_subtype_val] at hnb
      obtain ⟨V, hV, hVsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hnb
      obtain ⟨y, hyV, hyI⟩ := mem_closure_iff_nhds.1 (hcl hp.1) V hV
      obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hVsub ⟨hyV, hSX (hI hyI)⟩
      rcases lt_trichotomy z.im 0 with h | h | h
      exacts [hd z hz (by linarith) (hI hyI), ((haxis z hz).2 h).2 hyI,
        hu z hz (by linarith) (hI hyI)]
  refine ⟨((c.restrOpen _ (isOpen_ball (x := (t₀ : ℂ)) (ε := δ))).symm.trans
    (axisCoordinates σ hσ).toOpenPartialHomeomorph), ?_, fun y hy => ?_⟩
  · refine ⟨?_, trivial⟩
    show p ∈ (c.restrOpen (ball (t₀ : ℂ) δ) isOpen_ball).target
    rw [← hct₀]
    exact (c.restrOpen (ball (t₀ : ℂ) δ) isOpen_ball).map_source
      ⟨(hδO (mem_ball_self hδ)).1, mem_ball_self hδ⟩
  · obtain ⟨⟨hyt, hyb⟩, -⟩ := hy
    show (y : E) ∈ S ↔ 0 ≤ σ * (c.symm y).im
    rw [← hσS _ hyb, c.right_inv hyt]

/-- **A part of a surface with circles as frontier is a surface with boundary.** -/
theorem isTopologicalManifoldWithBoundary_of_frontier_circles (hX : HasPlaneCharts X)
    (hSX : S ⊆ X) (hS : IsClosed S) (hI : I ⊆ S) (hIo : IsOpen (Subtype.val ⁻¹' I : Set X))
    (hmax : ∀ y ∈ S, (∀ᶠ z in 𝓝[X] y, z ∈ S) → y ∈ I) (hcl : S ⊆ closure I) {k : ℕ}
    {r : Fin k → C(Circle, E)} (hr : ∀ i, IsEmbedding (r i))
    (hdisj : Pairwise fun i j => Disjoint (range (r i)) (range (r j)))
    (hfr : S \ I = ⋃ i, range (r i)) :
    IsTopologicalManifoldWithBoundary 2 S ∧ Subtype.val '' manifoldBoundary 2 S ⊆ S \ I := by
  classical
  let P : Set X := Subtype.val ⁻¹' S
  let ψ : P ≃ₜ S :=
    { toFun := fun y => ⟨y.1.1, y.2⟩
      invFun := fun y => ⟨⟨y.1, hSX y.2⟩, y.2⟩
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hex : ∀ q : S, ∃ c : OpenPartialHomeomorph S (EuclideanHalfSpace 2), q ∈ c.source ∧
      ((q : E) ∈ I → 0 < (c q).val 0) := fun q => by
    obtain ⟨e, he, hiff, hpos⟩ : ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2)),
        (⟨q, hSX q.2⟩ : X) ∈ e.source ∧ (∀ y ∈ e.source, y ∈ P ↔ 0 ≤ e y 0) ∧
          ((q : E) ∈ I → 0 < e ⟨q, hSX q.2⟩ 0) := by
      by_cases hq : (q : E) ∈ I
      · obtain ⟨e, h1, h2, h3⟩ := exists_chart_of_mem_interior hX hI hIo (p := ⟨q, hSX q.2⟩) hq
        exact ⟨e, h1, h2, fun _ => h3⟩
      · obtain ⟨e, h1, h2⟩ := exists_chart_of_mem_circle hX hI hSX hS hIo hmax hcl hr hdisj hfr
          (p := ⟨q, hSX q.2⟩) ⟨q.2, hq⟩
        exact ⟨e, h1, h2, fun h => absurd h hq⟩
    refine ⟨ψ.symm.toOpenPartialHomeomorph.trans (halfChart e (ψ.symm q) hiff),
      ⟨trivial, he⟩, fun hq => ?_⟩
    have hr' : e ⟨q, hSX q.2⟩ ∈ range (𝓡∂ 2) := by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact (hiff _ he).1 q.2
    show 0 < ((𝓡∂ 2).symm (e ⟨q, hSX q.2⟩)).val 0
    rw [show ((𝓡∂ 2).symm (e ⟨q, hSX q.2⟩)).val = e ⟨q, hSX q.2⟩ from (𝓡∂ 2).right_inv hr']
    exact hpos hq
  refine ⟨⟨inferInstance, inferInstance, fun q => (hex q).imp fun c h => h.1⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  refine ⟨q.2, fun hqI => hq ?_⟩
  obtain ⟨c, hc, hpos⟩ := hex q
  exact (Canon.OpenPartialHomeomorph.mem_manifoldInterior_iff c hc).2
    (mem_manifoldInterior_of_pos (hpos hqI))

end LowDimensionalTopology.Tower
