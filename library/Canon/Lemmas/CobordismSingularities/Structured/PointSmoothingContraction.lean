import Canon.Lemmas.CobordismSingularities.Structured.ForgetSmoothing
import Canon.Lemmas.CobordismSingularities.Structured.SmoothingPaths

/-!
# The smoothings of a point contract to the point at rest

A smoothing of the end of the half-interval along a family of parameters is a smooth bounded
family of points off the slots of a multiplied bordism.  Scaling such families to the origin
contracts the smoothed frames onto the frame at rest.

## Main definitions

* `CobordismSingularities.SimpleData.contraction`: the contraction.

## Main results

* `CobordismSingularities.SimpleData.exists_eq_pointPath_family`: every smoothing is a family of
  points.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Bundle HigherBord HigherCat
open StableMappingClass.Classifying

open scoped ContDiff

namespace CobordismSingularities.SimpleData

open StructuredSingularityDatum

variable {l l' : ℕ}

/-- The frame of the point is the only one. -/
theorem eq_onlyFrame (α : pointDatum.TopFrame) : α = onlyFrame := by
  obtain ⟨x, b⟩ := α
  cases x
  exact congrArg (TotalSpace.mk PUnit.unit)
    (DFunLike.ext b _ fun i => absurd i.isLt (by omega))

/-- A family of smoothings of a point over the extended simplex is a smooth bounded family of
points off the slots of a multiplied bordism. -/
theorem exists_eq_pointPath_family (p : pointDatum.SmoothFrame l) :
    ∃ (r : ℕ) (γ : (Fin (l + 1) → ℝ) → Fin r → ℝ), ContDiff ℝ ∞ γ ∧
      (∃ C, ∀ s : ExtSimplex l, ‖γ s.1‖ ≤ C) ∧
      (∀ (s : Fin (l + 1) → ℝ) q, extendZero r (γ s) (bodySlot 0 q) = 0) ∧
      p.1 = (ContinuousMap.const _ onlyFrame, pointPath γ) := by
  obtain ⟨r, γ, hγ, hb, hp⟩ := pointDatum.exists_eq_sheetsMove p (m := 1)
    (e := fun _ => ContinuousMap.const _ 0) fun s v =>
      (linkVectors_pointShape _ v).trans ⟨fun h => ⟨0, h⟩, fun ⟨_, h⟩ => h⟩
  have hfree := fun s => (injective_and_free_of_isSmoothing
    (fun _ => Function.injective_of_subsingleton _)
    (hp ▸ p.2 : pointDatum.IsSmoothing p.1.1 _) s).2 0
  refine ⟨r, fun x => γ 0 (simplexPoint x).1, (hγ 0).comp contDiff_simplexPoint, ?_,
    fun s => hfree (simplexPoint s), Prod.ext (ContinuousMap.ext fun s => eq_onlyFrame _) ?_⟩
  · simpa only [simplexPoint_val] using hb 0
  · rw [hp]
    funext j
    ext w
    simp [sheetsMove, pointPath, simplexPoint_val, Prod.ext_iff]

/-- The weight of the contraction over a simplex of the interval: `1` over the vertices at `0`
and `0` over those at `1`. -/
noncomputable def contractionWeight (θ : Fin (l + 1) → Fin 2) (x : Fin (l + 1) → ℝ) : ℝ :=
  1 - Real.smoothTransition (ExtSimplex.pushforward θ x 1)

/-- A smoothing graph with its values scaled by the weight of the contraction. -/
def scaledGraph (θ : Fin (l + 1) → Fin 2) (S : SmoothingGraph 0 l) : SmoothingGraph 0 l :=
  fun j => (fun w => (w.1, contractionWeight θ w.1.1.1 • w.2)) '' S j

/-- Scaling commutes with maps of simplices. -/
theorem scaledGraph_spatial (θ : Fin (l + 1) → Fin 2) (f : Fin (l' + 1) → Fin (l + 1))
    (S : SmoothingGraph 0 l) :
    scaledGraph (θ ∘ f) (S.spatial f) = (scaledGraph θ S).spatial f := by
  have hw : ∀ s : ExtSimplex l', contractionWeight θ (ExtSimplex.map f s).1 =
      contractionWeight (θ ∘ f) s.1 := fun s => by
    show 1 - Real.smoothTransition ((ExtSimplex.map θ (ExtSimplex.map f s)).1 1) =
      1 - Real.smoothTransition ((ExtSimplex.map (θ ∘ f) s).1 1)
    rw [ExtSimplex.map_comp]
  funext j
  ext w
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, hu, Prod.ext rfl (congrArg (· • u.2) (hw u.1.1))⟩
  · rintro ⟨u, hu, he⟩
    have h1 : u.1 = (ExtSimplex.map f w.1.1, w.1.2) := congrArg Prod.fst he
    refine ⟨(w.1, u.2), ?_, Prod.ext rfl ?_⟩
    · show ((ExtSimplex.map f w.1.1, w.1.2), u.2) ∈ S j
      rw [← h1]
      exact hu
    · have h2 : contractionWeight θ u.1.1.1 • u.2 = w.2 := congrArg Prod.snd he
      rwa [h1, hw] at h2

/-- A scaled family of points is the family of scaled points. -/
theorem scaledGraph_pointPath {r : ℕ} (θ : Fin (l + 1) → Fin 2)
    (γ : (Fin (l + 1) → ℝ) → Fin r → ℝ) :
    scaledGraph θ (pointPath γ) = pointPath fun x => contractionWeight θ x • γ x := by
  have he : ∀ (c : ℝ) (v : Fin r → ℝ),
      c • ((extendZero r v, 0) : PointVector) = (extendZero r (c • v), 0) := fun c v =>
    Prod.ext (funext fun i => by by_cases hi : i < r <;> simp [extendZero, hi]) (smul_zero _)
  funext j
  ext w
  constructor
  · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
    refine ⟨h1, ?_⟩
    show _ • u.2 = _
    rw [h2, he]
  · rintro ⟨h1, h2⟩
    exact ⟨(w.1, (extendZero r (γ w.1.1.1), 0)), ⟨h1, rfl⟩, Prod.ext rfl ((he _ _).trans h2.symm)⟩

/-- Scaled smoothings are smoothings. -/
theorem isSmoothing_scaledGraph (θ : Fin (l + 1) → Fin 2) (p : pointDatum.SmoothFrame l) :
    pointDatum.IsSmoothing p.1.1 (scaledGraph θ p.1.2) := by
  obtain ⟨r, γ, hγ, ⟨C, hC⟩, hfree, hp⟩ := exists_eq_pointPath_family p
  rw [hp, scaledGraph_pointPath]
  refine isSmoothing_pointPath _ ((contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_apply ℝ ℝ (1 : Fin 2)).comp (ExtSimplex.pushforward θ).contDiff))).smul hγ)
    ⟨C, fun s => ?_⟩ fun s q => ?_
  · rw [norm_smul]
    refine le_trans (mul_le_of_le_one_left (norm_nonneg _) ?_) (hC s)
    have h0 := Real.smoothTransition.nonneg (ExtSimplex.pushforward θ s.1 1)
    have h1 := Real.smoothTransition.le_one (ExtSimplex.pushforward θ s.1 1)
    rw [Real.norm_eq_abs, abs_le, contractionWeight]
    constructor <;> linarith
  · have h := hfree s q
    by_cases hi : bodySlot 0 q < r
    · simp only [extendZero, dif_pos hi] at h ⊢
      simp [h]
    · simp [extendZero, hi]

/-- The contraction of the smoothed frames of a point to the frame at rest, as a simplicial
homotopy. -/
noncomputable def contraction : pointDatum.smoothFrames ⊗ Δ[1] ⟶ pointDatum.smoothFrames where
  app L := ↾fun pb => ⟨(pb.1.1.1, scaledGraph (SSet.stdSimplex.asOrderHom pb.2) pb.1.1.2),
    isSmoothing_scaledGraph _ pb.1⟩
  naturality L L' f := by
    ext ⟨p, b⟩
    exact Subtype.ext (Prod.ext rfl (scaledGraph_spatial _ f.unop.toOrderHom p.1.2))

/-- The frame at rest over every simplex. -/
noncomputable def restSection : pointDatum.singularFrames ⟶ pointDatum.smoothFrames :=
  SSet.const restFrame

/-- At the end `0` the contraction changes nothing. -/
theorem contraction_app_zero (L : SimplexCategoryᵒᵖ) (p : pointDatum.smoothFrames.obj L)
    (b : (Δ[1] : SSet.{0}).obj L) (hb : ∀ i, SSet.stdSimplex.asOrderHom b i = 0) :
    contraction.app L (p, b) = p := by
  refine Subtype.ext (Prod.ext rfl ?_)
  show scaledGraph _ p.1.2 = p.1.2
  have h : ∀ x, contractionWeight (SSet.stdSimplex.asOrderHom b) x = 1 := fun x => by
    simp [contractionWeight, ExtSimplex.pushforward, hb]
  funext j
  simp [scaledGraph, h]

/-- At the end `1` the contraction gives the frame at rest. -/
theorem contraction_app_one (L : SimplexCategoryᵒᵖ) (p : pointDatum.smoothFrames.obj L)
    (b : (Δ[1] : SSet.{0}).obj L) (hb : ∀ i, SSet.stdSimplex.asOrderHom b i = 1) :
    contraction.app L (p, b) = (pointDatum.forgetSmoothing ≫ restSection).app L p := by
  obtain ⟨r, γ, -, -, -, hp⟩ := exists_eq_pointPath_family p
  refine Subtype.ext (Prod.ext (congrArg Prod.fst hp :) ?_)
  show scaledGraph _ p.1.2 = (restingGraph 0).spatial _
  have h : ∀ s : ExtSimplex L.unop.len,
      contractionWeight (SSet.stdSimplex.asOrderHom b) s.1 = 0 := fun s => by
    simp [contractionWeight, ExtSimplex.pushforward, hb, s.2]
  rw [show p.1.2 = pointPath γ from congrArg Prod.snd hp, scaledGraph_pointPath]
  funext j
  ext w
  show _ ∧ w.2 = (extendZero r (_ • γ w.1.1.1), 0) ↔ w.1.2 = 0 ∧ w.2 = 0
  rw [h, zero_smul, show extendZero r (0 : Fin r → ℝ) = 0 from
    funext fun i => by simp [extendZero]]
  rfl

end CobordismSingularities.SimpleData
