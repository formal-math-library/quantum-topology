/-
Cuts of the three-sphere and of `S² × S¹` for the puncture argument.
-/
import Canon.Bordism.StablyDiffeomorphic.Proofs.PositiveSemisimple
import Canon.Bordism.StablyDiffeomorphic.Proofs.Puncture.CutExists
import Canon.Lemmas.Bordism.ThickenedCircle
import Canon.Lemmas.Manifold.SphereBall
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Manifold.Orientation.ModelChange

/-!
# Cuts of the three-sphere and of `S² × S¹`

A round disc in the unit sphere of `ℝⁿ` cuts `Y` for the models of the two algebras: some
direction has its part of `Y` on either side.

## Main definitions

* `BordismB.HandleCalculus.RoundAlgebra.discRim`: `S¹ × S¹`, charted over the plane.

## Main results

* `BordismB.HandleCalculus.RoundAlgebra.exists_cut_sphereModel`, `exists_cut_torusModel`: the cuts.
-/

open Set Filter Topology Function Metric Module
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

namespace HandleCalculus.RoundAlgebra

/-- The model change from `ℝ¹ × ℝ¹` to `ℝ²`. -/
def rimCoord :
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

/-- The model change, as a partial homeomorphism of models. -/
def rimChange :
    OpenPartialHomeomorph (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
      (EuclideanSpace ℝ (Fin 2)) :=
  rimCoord.toHomeomorph.toOpenPartialHomeomorph

/-- The model change is smooth. -/
theorem contMDiffOn_rimChange :
    ContMDiffOn ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ rimChange rimChange.source :=
  Manifold.contMDiffOn_of_model_eq (Φ := rimCoord) (U := univ) rimCoord.continuous.continuousOn
    rimCoord.contDiff.contDiffOn (subset_univ _) fun _ _ => rfl

/-- The inverse model change is smooth. -/
theorem contMDiffOn_rimChange_symm :
    ContMDiffOn (𝓡 2) ((𝓡 1).prod (𝓡 1)) ∞ rimChange.symm rimChange.target :=
  Manifold.contMDiffOn_of_model_eq (Φ := rimCoord.symm) (U := univ)
    rimCoord.symm.continuous.continuousOn rimCoord.symm.contDiff.contDiffOn (subset_univ _)
    fun _ _ => rfl

/-- Every chart value lies in the source of the model change. -/
theorem chartAt_mem_rimChange
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Circle) :
    chartAt (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) x x ∈
      rimChange.source :=
  mem_univ _

/-- The points of the rim of the disc times the circle. -/
abbrev RimCarrier : Type :=
  Manifold.ModelChange rimChange (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Circle)
    chartAt_mem_rimChange

instance : IsManifold (𝓡 2) ∞ RimCarrier :=
  Manifold.ModelChange.isManifold ((𝓡 1).prod (𝓡 1)) (𝓡 2) contMDiffOn_rimChange
    contMDiffOn_rimChange_symm (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Circle)
    chartAt_mem_rimChange

/-- The rim of the disc times the circle, a torus. -/
abbrev discRim : ClosedOrientedManifold 2 where
  carrier := RimCarrier
  orientation := Manifold.ModelChange.orientation (contMDiffOn_rimChange.of_le (by simp))
    (contMDiffOn_rimChange_symm.of_le (by simp))
    ((Manifold.sphereOrientation 1).prod Surface.circleOrientation)

/-- The rim as a product. -/
def rimProd : discRim.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Circle :=
  (Manifold.ModelChange.diffeomorph ((𝓡 1).prod (𝓡 1)) (𝓡 2) contMDiffOn_rimChange
    contMDiffOn_rimChange_symm (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Circle)
    chartAt_mem_rimChange).symm

/-- The radial band of a sphere, squashed. -/
def rimBand {k : ℕ} (p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    EuclideanSpace ℝ (Fin (k + 1)) :=
  Manifold.radial (squash p.1, p.2)

/-- The norm on the squashed band. -/
theorem norm_rimBand {k : ℕ} (p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    ‖rimBand p‖ = 1 + squash p.1 :=
  Manifold.norm_radial (by linarith [(abs_lt.1 (abs_squash_lt p.1)).1])

/-- The squashed band is a local diffeomorphism. -/
theorem isLocalDiffeomorph_rimBand {k : ℕ} :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 k)) (𝓡 (k + 1)) ∞ (rimBand (k := k)) := fun p =>
  IsLocalDiffeomorphAt.comp _ _
    (IsLocalDiffeomorphAt.prodMap (f := squash)
      (g := (id : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → _))
      (RoundModel.lineMap_spec contDiff_squash (hasDerivAt_squash p.1) (by positivity))
      ((Diffeomorph.refl (𝓡 k) _ ∞).isLocalDiffeomorph p.2))
    (Manifold.isLocalDiffeomorphAt_radial (by
      show -1 < squash p.1
      linarith [(abs_lt.1 (abs_squash_lt p.1)).1]))

/-- The squashed band is injective. -/
theorem injective_rimBand {k : ℕ} : Injective (rimBand (k := k)) := fun p q h => by
  have e : squash p.1 = squash q.1 := by
    linarith [(norm_rimBand p).symm.trans ((congrArg norm h).trans (norm_rimBand q))]
  refine Prod.ext (injective_squash e) (Subtype.ext ?_)
  simp only [rimBand, Manifold.radial, e] at h
  exact smul_right_injective _ (by linarith [(abs_lt.1 (abs_squash_lt q.1)).1]) h

/-- The band is inside the ball at negative heights. -/
theorem rimBand_mem_ball_iff {k : ℕ}
    (p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    rimBand p ∈ ball 0 1 ↔ p.1 < 0 := by
  rw [mem_ball_zero_iff, norm_rimBand, ← not_le, ← not_le (a := 0), ← squash_nonneg_iff]
  exact not_congr ⟨fun h => by linarith, fun h => by linarith⟩

/-- The unit sphere is the middle of the band. -/
theorem exists_rimBand_eq {k : ℕ} {x : EuclideanSpace ℝ (Fin (k + 1))} (hx : ‖x‖ = 1) :
    ∃ θ, rimBand (0, θ) = x :=
  ⟨⟨x, mem_sphere_zero_iff_norm.2 hx⟩, by simp [rimBand, Manifold.radial, squash]⟩

/-- A band in a chart of `Y` about a compact piece cuts `Y`. -/
theorem exists_cut_of_chart (Y : ClosedOrientedManifold 3) (L : ClosedOrientedManifold 2)
    [PreconnectedSpace L.carrier] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {P : Type} [TopologicalSpace P]
    [ChartedSpace H P] {j : P → Y.carrier} (hj : IsLocalDiffeomorph I (𝓡 3) ∞ j) (hji : Injective j)
    {β : ℝ × L.carrier → P} (hβ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) I ∞ β)
    (hβi : Injective β) {B C : Set P} (hB : IsOpen B) (hC : IsCompact C) (hBC : B ⊆ C)
    (hβB : ∀ p, β p ∈ B ↔ p.1 < 0) (hCB : C ⊆ B ∪ β '' {p | p.1 = 0}) :
    ∃ (b : ClosedOrientedManifold 2) (f : BordismB (ClosedOrientedManifold.empty 2) b)
      (g : BordismB b (ClosedOrientedManifold.empty 2))
      (e₀ : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ (glue f g).carrier),
      Y.orientation.Preserves (glue f g).orientation e₀ ∧
        (∀ z ∈ j '' B, e₀ z ∉ range (glueR f g)) ∧
        ∀ z ∉ j '' C, e₀ z ∉ range (glueL f g) := by
  have ho : IsOpen (j '' B) := hj.isOpenMap _ hB
  have hc : IsClosed (j '' C) := (hC.image hj.contMDiff.continuous).isClosed
  obtain ⟨b, f, g, e₀, he₀, h₁, h₂⟩ := exists_cut_of_band Y L (m := 2) (β := j ∘ β)
    (fun p => IsLocalDiffeomorphAt.comp _ _ (hβ p) (hj _)) (hji.comp hβi)
    (K := (j '' B)ᶜ) ho.isClosed_compl (fun p => by
      show ¬ j (β p) ∈ j '' B ↔ _
      rw [hji.mem_set_image, hβB, not_lt])
    (by
      rw [frontier_compl, ho.frontier_eq]
      rintro x ⟨hx, hx'⟩
      obtain ⟨q, hq, rfl⟩ := closure_minimal (image_mono hBC) hc hx
      rcases hCB hq with h | ⟨p, hp, rfl⟩
      · exact absurd ⟨q, h, rfl⟩ hx'
      · exact ⟨p, hp, rfl⟩)
  refine ⟨b, f, g, e₀, he₀, fun z hz => h₁ z (not_not.2 hz), fun z hz => h₂ z ?_⟩
  exact interior_maximal (compl_subset_compl.2 (image_mono hBC)) hc.isOpen_compl hz

/-- **The three-sphere is cut, with directions on either side.** -/
theorem exists_cut_sphereModel :
    ∃ (b : ClosedOrientedManifold 2) (f : BordismB (ClosedOrientedManifold.empty 2) b)
      (g : BordismB b (ClosedOrientedManifold.empty 2))
      (e₀ : (ClosedOrientedManifold.sphere 3).carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ (glue f g).carrier),
      (ClosedOrientedManifold.sphere 3).orientation.Preserves (glue f g).orientation e₀ ∧
        (∃ d, ‖d‖ = 1 ∧ ∀ z, sphereModel.proj (sphereModel.collar (0, z)) = d →
          e₀ z ∉ range (glueR f g)) ∧
        ∃ d, ‖d‖ = 1 ∧ ∀ z, sphereModel.proj (sphereModel.collar (0, z)) = d →
          e₀ z ∉ range (glueL f g) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have := Manifold.connectedSpace_sphere 2
  have : PreconnectedSpace (ClosedOrientedManifold.sphere 2).carrier :=
    inferInstanceAs (PreconnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  set v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨b, f, g, e₀, he₀, h₁, h₂⟩ := exists_cut_of_chart (ClosedOrientedManifold.sphere 3)
    (ClosedOrientedManifold.sphere 2) (j := Manifold.sphereBall (n := 3) v)
    (Manifold.isLocalDiffeomorph_sphereBall v) (Manifold.injective_sphereBall v)
    (β := rimBand (k := 2)) isLocalDiffeomorph_rimBand injective_rimBand
    (B := ball 0 1) (C := closedBall 0 1) isOpen_ball (isCompact_closedBall _ _)
    ball_subset_closedBall rimBand_mem_ball_iff fun x hx => by
      rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with h | h
      · exact Or.inl (mem_ball_zero_iff.2 h)
      · obtain ⟨θ, hθ⟩ := exists_rimBand_eq h
        exact Or.inr ⟨(0, θ), rfl, hθ⟩
  have hp : ∀ z : (ClosedOrientedManifold.sphere 3).carrier,
      sphereModel.proj (sphereModel.collar (0, z)) = (z.1 : EuclideanSpace ℝ (Fin 4)) := fun z => by
    show Manifold.radial (0, z) = _
    simp [Manifold.radial]
  refine ⟨b, f, g, e₀, he₀, ⟨(Manifold.sphereBall (n := 3) v 0).1,
    mem_sphere_zero_iff_norm.1 (Manifold.sphereBall (n := 3) v 0).2, fun z hz => ?_⟩,
    ⟨v.1, mem_sphere_zero_iff_norm.1 v.2, fun z hz => ?_⟩⟩
  · rw [hp] at hz
    exact h₁ z ⟨0, mem_ball_self one_pos, (Subtype.ext hz).symm⟩
  · rw [hp] at hz
    refine h₂ z ?_
    rintro ⟨x, -, hx⟩
    exact (Manifold.range_sphereBall (n := 3) v).subset (mem_range_self x)
      (hx.trans (Subtype.ext hz))

/-- **A copy of `S² × S¹` is cut, with directions on either side.** -/
theorem exists_cut_torusModel {Y : ClosedOrientedManifold 3}
    {e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    (he : Y.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e) :
    ∃ (b : ClosedOrientedManifold 2) (f : BordismB (ClosedOrientedManifold.empty 2) b)
      (g : BordismB b (ClosedOrientedManifold.empty 2))
      (e₀ : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ (glue f g).carrier),
      Y.orientation.Preserves (glue f g).orientation e₀ ∧
        (∃ d, ‖d‖ = 1 ∧ ∀ z, (torusModel he).proj ((torusModel he).collar (0, z)) = d →
          e₀ z ∉ range (glueR f g)) ∧
        ∃ d, ‖d‖ = 1 ∧ ∀ z, (torusModel he).proj ((torusModel he).collar (0, z)) = d →
          e₀ z ∉ range (glueL f g) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have := Manifold.connectedSpace_sphere 1
  have : PreconnectedSpace discRim.carrier :=
    inferInstanceAs (PreconnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Circle))
  set v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  set j : EuclideanSpace ℝ (Fin 2) × Circle → Y.carrier :=
    fun p => e.symm (Manifold.sphereBall (n := 2) v p.1, p.2)
  set β : ℝ × discRim.carrier → EuclideanSpace ℝ (Fin 2) × Circle :=
    fun p => (rimBand (p.1, (rimProd p.2).1), (rimProd p.2).2)
  obtain ⟨b, f, g, e₀, he₀, h₁, h₂⟩ := exists_cut_of_chart Y discRim (j := j)
    (fun p => IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.prodMap
      (Manifold.isLocalDiffeomorph_sphereBall v p.1)
      ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph p.2)) (e.symm.isLocalDiffeomorph _))
    (fun p q h => by
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (e.symm.injective h)
      exact Prod.ext (Manifold.injective_sphereBall v e1) e2)
    (β := β) (fun p => IsLocalDiffeomorphAt.comp (f := fun p : ℝ × discRim.carrier =>
        (((p.1, (rimProd p.2).1), (rimProd p.2).2) :
          (ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) × Circle))
      (g := Prod.map rimBand id) _ _
      (IsLocalDiffeomorphAt.comp _ _
        (IsLocalDiffeomorphAt.prodMap (f := (id : ℝ → ℝ))
          ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph p.1)
          (rimProd.isLocalDiffeomorph p.2))
        ((Diffeomorph.prodAssoc 𝓘(ℝ, ℝ) (𝓡 1) (𝓡 1) ℝ _ Circle ∞).symm.isLocalDiffeomorph _))
      (IsLocalDiffeomorphAt.prodMap (isLocalDiffeomorph_rimBand _)
        ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph _)))
    (fun p q h => by
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h
      obtain ⟨e3, e4⟩ := Prod.ext_iff.1 (injective_rimBand e1)
      exact Prod.ext e3 (rimProd.injective (Prod.ext e4 e2)))
    (B := ball 0 1 ×ˢ univ) (C := closedBall 0 1 ×ˢ univ) (isOpen_ball.prod isOpen_univ)
    ((isCompact_closedBall _ _).prod isCompact_univ)
    (prod_mono ball_subset_closedBall Subset.rfl)
    (fun p => (and_iff_left (mem_univ _)).trans (rimBand_mem_ball_iff _)) fun x hx => by
      rcases (mem_closedBall_zero_iff.1 hx.1).lt_or_eq with h | h
      · exact Or.inl ⟨mem_ball_zero_iff.2 h, mem_univ _⟩
      · obtain ⟨θ, hθ⟩ := exists_rimBand_eq h
        refine Or.inr ⟨(0, rimProd.symm (θ, x.2)), rfl, ?_⟩
        simp only [β, rimProd.apply_symm_apply, hθ]
  have hp : ∀ z, (torusModel he).proj ((torusModel he).collar (0, z)) =
      ((e z).1 : EuclideanSpace ℝ (Fin 3)) := fun z => by
    show (torusBand e (0, z)).1 = _
    simp [torusBand, torusCollar, Manifold.radial]
  refine ⟨b, f, g, e₀, he₀, ⟨(Manifold.sphereBall (n := 2) v 0).1,
    mem_sphere_zero_iff_norm.1 (Manifold.sphereBall (n := 2) v 0).2, fun z hz => ?_⟩,
    ⟨v.1, mem_sphere_zero_iff_norm.1 v.2, fun z hz => ?_⟩⟩
  · rw [hp] at hz
    refine h₁ z ⟨(0, (e z).2), ⟨mem_ball_self one_pos, mem_univ _⟩, ?_⟩
    show e.symm (Manifold.sphereBall (n := 2) v 0, (e z).2) = z
    rw [← Subtype.ext hz]
    exact e.symm_apply_apply z
  · rw [hp] at hz
    refine h₂ z ?_
    rintro ⟨x, -, rfl⟩
    refine (Manifold.range_sphereBall (n := 2) v).subset (mem_range_self x.1) ?_
    have h := Subtype.ext hz
    simp only [j, e.apply_symm_apply] at h
    exact h

end HandleCalculus.RoundAlgebra

end BordismB
