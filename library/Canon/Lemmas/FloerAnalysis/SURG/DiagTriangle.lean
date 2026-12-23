/-
The product of the triangles beside a generator of the winding diagram.
-/
import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.FloerAnalysis.HS.TriangleProduct
import Canon.Lemmas.FloerAnalysis.SURG.WindingComponent

/-!
# The triangle beside a generator

The product of the conformal triangles beside a generator `σ` of the knot's diagram is a
holomorphic Whitney triangle from the generator of the winding diagram with `k` full turns,
through the distinguished point, to `σ`.  A holomorphic triangle with these vertices that avoids
inside a dense set of the points outside the images of the triangles in the bands is this product.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.exists_diagDisc`: the product triangle.
* `FloerAnalysis.Surgery.WindingFrame.eq_diagDisc`: it is the only one.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter Metric HeegaardFloer Manifold3 SymmetricProductSpace

noncomputable section

namespace FloerAnalysis.Surgery

open Isotopy (mem_bandStrip)

/-- A point of a torus has its points on the curves. -/
theorem mem_circleSet_of_mem_torus {S : Type*} [TopologicalSpace S] {d : ℕ}
    {c : Fin d → Circle → S} {x : SymmetricProductSpace S d} (hx : x ∈ torus (range ∘ c)) {q : S}
    (hq : q ∈ points x) : q ∈ circleSet c := by
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨i, rfl⟩ := mem_points_mk.1 hq
  exact mem_iUnion.2 ⟨i, hp i⟩

namespace WindingFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} (F : WindingFrame S d)
  {a b : ℕ} {σ : Fin d → Circle} {k : ℕ}

/-- The upper vertex in each band is the generator of the winding diagram over `σ`. -/
theorem band_diagHeight (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) (hk : k ≤ a + b)
    (j : Fin d) : F.band j (F.diagLevel σ k j, F.diagHeight a b σ k j) =
      F.winding a b j (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j) := by
  rcases eq_or_ne j F.μ with rfl | hj
  · obtain ⟨hL, -⟩ := F.diagLevel_mem_self hσ (a := a) (b := b) hk
    obtain ⟨hθ, hiff, -⟩ := F.windingLevel_eq_iff a b hL
    rw [diagHeight, if_pos rfl, windingTuple, update_self,
      show coreLevel F.s₀ (σ F.μ) - 2 * π * k = F.diagLevel σ k F.μ by rw [diagLevel, if_pos rfl],
      winding_self, F.isRadius.windingCurve_exp (F.isBand _) a b (hθ.trans (by norm_num))]
    exact congrArg _ (Prod.ext ((hiff _).2 rfl).symm rfl)
  · rw [diagHeight, if_neg hj, windingTuple, update_of_ne hj, id]
    obtain ⟨m, hm⟩ : ∃ m : ℤ, σ j = Circle.exp (F.diagLevel σ k j + m * (2 * π)) := by
      refine ⟨toIcoDiv Real.two_pi_pos 0 (Complex.arg (σ j : ℂ)), ?_⟩
      rw [diagLevel, if_neg hj, ← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul, Circle.exp_arg]
    rw [hm, F.winding_exp a b hj, (translateHeight_spec.2.1.int_mul m) _,
      (F.isBand j).periodic_int]

/-- The vertex on the core and the winding family is the distinguished point. -/
theorem band_coreVertex (j : Fin d) : F.band j (F.coreVertex a b j, 0) =
    F.winding a b j (Circle.exp (F.thetaAngle j)) := by
  rw [coreVertex, thetaAngle]
  rcases eq_or_ne j F.μ with rfl | hj
  · rw [if_pos rfl, if_pos rfl, winding_self,
      F.isRadius.windingCurve_exp (F.isBand _) a b (θ := 0) (by norm_num), windingLevel]
  · rw [if_neg hj, if_neg hj, F.winding_exp a b hj]
    simp [translateHeight]

variable [RiemannSurface S] [Nonempty S] {Ψ : Fin d → ℂ → ℝ × ℝ}

/-- **The product triangle.** -/
theorem exists_diagDisc (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) (hk : k ≤ a + b)
    (hΨ : ∀ j, F.IsDiagTriangle a b σ k j (Ψ j)) :
    ∃ u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d),
      (∀ z, u z = SymmetricProductSpace.mk fun j => F.band j (Ψ j z)) ∧
      IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI u ∧
      IsWhitneyTriangle (torus (range ∘ F.lower)) (torus (range ∘ F.winding a b))
        (torus (range ∘ F.core))
        (SymmetricProductSpace.mk fun j =>
          F.winding a b j (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j))
        (F.theta a b) (SymmetricProductSpace.mk fun j => F.core j (σ j)) u := by
  obtain ⟨u, hu, hhol⟩ := exists_productDisc (Ψ := fun j => F.band j ∘ Ψ j)
    (fun j => (F.isBand j).contMDiff.continuous.comp_continuousOn (hΨ j).continuousOn)
    fun j => (hΨ j).mdifferentiableAt
  have hcirc : ∀ (j : Fin d) {z : ℂ}, ‖z‖ = 1 → |(Ψ j z).2| < 1 := fun j z hz =>
    mem_bandStrip.1 ((hΨ j).subset_strip
      ((hΨ j).bijOn.mapsTo (mem_closedBall_zero_iff.2 hz.le)))
  refine ⟨u, hu, hhol, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz hre => ?_,
    fun z hz hre him => ?_, fun z hz hre him => ?_⟩
  · rw [hu, hz]
    exact congrArg SymmetricProductSpace.mk (funext fun j => by
      simp only [comp_apply, (hΨ j).apply_x, F.band_diagHeight hσ hk j])
  · rw [hu, hz, theta]
    exact congrArg SymmetricProductSpace.mk (funext fun j => by
      simp only [comp_apply, (hΨ j).apply_y, F.band_coreVertex j])
  · rw [hu, hz]
    exact congrArg SymmetricProductSpace.mk (funext fun j => by
      simp only [comp_apply, (hΨ j).apply_v, F.band_diagLevel_zero j])
  · obtain ⟨e, he⟩ := hσ
    rw [hu]
    refine ⟨fun i => F.band (e.symm i) (Ψ (e.symm i) z), fun i => ?_,
      (mk_eq_mk_iff _ _).2 ⟨e, funext fun j => by simp⟩⟩
    have h := ((F.isRadial (e.symm i)).mem_iff i (F.diagLevel σ k (e.symm i), 0) (by simp)).1
      (F.band_diagLevel_zero (k := k) (e.symm i) ▸ (by simpa using he (e.symm i)))
    exact ((F.isRadial (e.symm i)).mem_iff i _ (hcirc _ hz)).2
      ((hΨ (e.symm i)).mem_a z hz hre ▸ h)
  · rw [hu]
    refine ⟨_, fun j => ?_, rfl⟩
    have h := (hΨ j).mem_b z hz hre him
    rw [windingEdge] at h
    simp only [comp_apply]
    rcases eq_or_ne j F.μ with rfl | hj
    · rw [if_pos rfl] at h
      refine ⟨Circle.exp (Ψ F.μ z).2, ?_⟩
      rw [winding_self, F.isRadius.windingCurve_exp (F.isBand _) a b (hcirc _ hz)]
      exact congrArg _ (Prod.ext h.symm rfl)
    · rw [if_neg hj] at h
      refine ⟨Circle.exp (Ψ j z).1, ?_⟩
      rw [F.winding_exp a b hj]
      exact congrArg _ (Prod.ext rfl h.symm)
  · rw [hu]
    refine ⟨_, fun j => ?_, rfl⟩
    have h : (Ψ j z).2 = 0 := (hΨ j).mem_c z hz hre him
    refine ⟨Circle.exp (Ψ j z).1, ?_⟩
    rw [F.core_exp]
    exact congrArg _ (Prod.ext rfl h.symm)

/-- **Uniqueness over all classes.**  A holomorphic triangle with these vertices that avoids
inside a dense set of the points outside the images of the triangles is the product triangle. -/
theorem eq_diagDisc (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) (hk : k ≤ a + b)
    (hΨ : ∀ j, F.IsDiagTriangle a b σ k j (Ψ j))
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hW : IsWhitneyTriangle (torus (range ∘ F.lower)) (torus (range ∘ F.winding a b))
      (torus (range ∘ F.core))
      (SymmetricProductSpace.mk fun j => F.winding a b j (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j))
      (F.theta a b) (SymmetricProductSpace.mk fun j => F.core j (σ j)) u)
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI u)
    {D : Set S} (hD : (⋃ j, F.band j '' F.diagTriangle a b σ k j)ᶜ ⊆ closure D)
    (havoid : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → ∀ p ∈ D, p ∉ points (u z)) :
    ∀ z, u z = SymmetricProductSpace.mk fun j => F.band j (Ψ j z) := by
  set K : Fin d → Set S := fun j => F.band j '' F.diagTriangle a b σ k j
  have hKc : ∀ j, IsCompact (K j) := fun j => by
    refine IsCompact.image ?_ (F.isBand j).contMDiff.continuous
    rw [← (hΨ j).bijOn.image_eq]
    exact (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (hΨ j).continuousOn
  have hdisj : Pairwise (Function.onFun Disjoint K) := fun i j hij => disjoint_left.2 fun q hi hj => by
    obtain ⟨p, hp, rfl⟩ := hi
    obtain ⟨p', hp', he⟩ := hj
    exact hij (F.band_disjoint j i p' p (mem_bandStrip.1 ((hΨ j).subset_strip hp'))
      (mem_bandStrip.1 ((hΨ i).subset_strip hp)) he).symm
  have hvert : ∀ (w : ℂ), w ∈ closedBall (0 : ℂ) 1 → ∀ j, Ψ j w ∈ F.diagTriangle a b σ k j :=
    fun w hw j => (hΨ j).bijOn.mapsTo hw
  have hcm : (-Complex.I) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by simp)
  have hcp : Complex.I ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by simp)
  obtain ⟨f, hfc, hfK, hfd, hfu, hfp⟩ := exists_components_of_avoids hKc hdisj hu
    (p₀ := fun j => F.band j (F.diagLevel σ k j, F.diagHeight a b σ k j))
    (fun j => ⟨_, (hΨ j).apply_x ▸ hvert _ hcm j, rfl⟩) hcm
    (fun z hz => (hW.1 z hz).trans
      (congrArg SymmetricProductSpace.mk (funext fun j => (F.band_diagHeight hσ hk j).symm))) hD havoid
  have hpt : ∀ j (w : closedBall (0 : ℂ) 1), f j w ∈ points (u w) := fun j w => by
    rw [hfu]
    exact mem_points_mk.2 ⟨j, rfl⟩
  intro z
  rw [hfu z]
  refine congrArg SymmetricProductSpace.mk (funext fun j => ?_)
  refine IsDiagTriangle.eqOn_comp F hσ hk (hΨ j) (hfc j) (hfK j) (hfd j) (fun w hw hre => ?_)
    (fun w hw hre him => ?_) (fun w hw hre him => ?_) ?_ ?_ z.2
  · exact mem_circleSet_of_mem_torus (hW.2.2.2.1 ⟨w, mem_closedBall_zero_iff.2 hw.le⟩ hw hre)
      (hpt j _)
  · exact mem_circleSet_of_mem_torus
      (hW.2.2.2.2.1 ⟨w, mem_closedBall_zero_iff.2 hw.le⟩ hw hre him) (hpt j _)
  · exact mem_circleSet_of_mem_torus
      (hW.2.2.2.2.2 ⟨w, mem_closedBall_zero_iff.2 hw.le⟩ hw hre him) (hpt j _)
  · exact hfp ⟨_, hcm⟩ _ (fun i => ⟨_, (hΨ i).apply_x ▸ hvert _ hcm i, rfl⟩)
      ((hW.1 ⟨_, hcm⟩ rfl).trans
        (congrArg SymmetricProductSpace.mk (funext fun i => (F.band_diagHeight hσ hk i).symm))) j
  · exact hfp ⟨_, hcp⟩ _ (fun i => ⟨_, (hΨ i).apply_v ▸ hvert _ hcp i, rfl⟩)
      ((hW.2.2.1 ⟨_, hcp⟩ rfl).trans
        (congrArg SymmetricProductSpace.mk (funext fun i => (F.band_diagLevel_zero i).symm))) j

end WindingFrame

end FloerAnalysis.Surgery
