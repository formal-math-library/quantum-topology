/-
The parts of a charge structure carried along a diffeomorphism.
-/
import Canon.EulerStructure.Charge
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Knot.TubeExteriorMap
import Canon.Lemmas.Knot.PolarChart
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Fields of a charge structure and diffeomorphisms

A diffeomorphism carries relative vector fields, the relation of being homologous, opposites,
twists, Chern classes, distinguished fields and glued fields to those of the image.

## Main definitions

* `Manifold3.IsChargeStructure.pushField Φ u`: the carried field.

## Main results

* `Manifold3.IsChargeStructure.HomologousOn.pushField`
* `Manifold3.IsChargeStructure.IsDistinguishedField.pushField`
* `Manifold3.IsChargeStructure.IsGluedField.pushField`
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace Manifold3.IsChargeStructure

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {Y' : Type*} [TopologicalSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  (Φ : Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y') {C : Set (ℝ × ℝ × ℝ → Y)} {R : Set Y}
  {u v : ∀ x : Y, TangentSpace (𝓡 3) x}

/-- The field `u` carried along `Φ`. -/
def pushField (u : ∀ x : Y, TangentSpace (𝓡 3) x) (y : Y') : TangentSpace (𝓡 3) y :=
  show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) Φ (Φ.symm y) (u (Φ.symm y))

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 3) ∞ Y'] in
theorem pushField_apply (u : ∀ x : Y, TangentSpace (𝓡 3) x) (x : Y) :
    (pushField Φ u (Φ x) : EuclideanSpace ℝ (Fin 3)) = mfderiv (𝓡 3) (𝓡 3) Φ x (u x) := by
  have key : ∀ y : Y, y = x → (mfderiv (𝓡 3) (𝓡 3) Φ y (u y) : EuclideanSpace ℝ (Fin 3)) =
      mfderiv (𝓡 3) (𝓡 3) Φ x (u x) := by
    rintro y rfl
    rfl
  exact key _ (Φ.symm_apply_apply x)

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 3) ∞ Y'] in
theorem pushField_eq_zero_iff (x : Y) : pushField Φ u (Φ x) = 0 ↔ u x = 0 := by
  rw [show (pushField Φ u (Φ x) = 0) ↔
      (mfderiv (𝓡 3) (𝓡 3) Φ x (u x) : EuclideanSpace ℝ (Fin 3)) = 0 by
    rw [← pushField_apply Φ u x]]
  exact (Φ.mfderivToContinuousLinearEquiv (by simp) x).map_eq_zero_iff

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 3) ∞ Y'] in
/-- The differential of a chart followed by the diffeomorphism. -/
theorem pushField_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : E → Y} {p : E}
    (hc : MDifferentiableAt 𝓘(ℝ, E) (𝓡 3) c p) {w : E}
    (h : u (c p) = mfderiv 𝓘(ℝ, E) (𝓡 3) c p w) :
    (pushField Φ u (Φ (c p)) : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, E) (𝓡 3) (Φ ∘ c) p w := by
  rw [mfderiv_comp p (Φ.mdifferentiable (by simp) _) hc, pushField_apply, h]
  rfl

/-- Carried collar charts. -/
def pushCharts (C : Set (ℝ × ℝ × ℝ → Y)) : Set (ℝ × ℝ × ℝ → Y') := (fun c => Φ ∘ c) '' C

variable (hC : ∀ c ∈ C, MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) c)
include hC

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 3) ∞ Y'] in
theorem IsOutwardOn.pushField {A : Set Y} (h : IsOutwardOn C A u) :
    IsOutwardOn (pushCharts Φ C) (Φ '' A) (pushField Φ u) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact fun e => h.1 x hx ((pushField_eq_zero_iff Φ x).1 e)
  · rintro _ ⟨c, hc, rfl⟩ p hp ⟨x, hx, e⟩
    obtain rfl : x = c p := Φ.injective e
    obtain ⟨w, hw, hneg⟩ := h.2 c hc p hp hx
    exact ⟨w, pushField_chart Φ (hC c hc p) hw, hneg⟩

theorem IsRelativeOn.pushField (h : IsRelativeOn C R u) :
    IsRelativeOn (pushCharts Φ C) (Φ '' R) (pushField Φ u) := by
  refine ⟨?_, h.2.pushField Φ hC⟩
  have h1 : ContinuousOn (fun y => tangentMap (𝓡 3) (𝓡 3) Φ
      (⟨Φ.symm y, u (Φ.symm y)⟩ : TangentBundle (𝓡 3) Y)) (Φ '' R) :=
    (Φ.contMDiff.continuous_tangentMap (by simp)).comp_continuousOn
      (h.1.comp Φ.symm.continuous.continuousOn (by
        rintro _ ⟨x, hx, rfl⟩
        rwa [Φ.symm_apply_apply]))
  exact h1.congr fun y _ => Bundle.TotalSpace.ext (Φ.apply_symm_apply y).symm HEq.rfl

/-- Homologous fields are carried to homologous fields. -/
theorem HomologousOn.pushField (h : HomologousOn C R u v) :
    HomologousOn (pushCharts Φ C) (Φ '' R) (pushField Φ u) (pushField Φ v) := by
  refine ⟨h.1.pushField Φ hC, h.2.1.pushField Φ hC, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨F, hF, hout, h01⟩ := h.2.2 x hx
  set A := connectedComponentIn R x \ {x}
  have hA : connectedComponentIn (Φ '' R) (Φ x) \ {Φ x} = Φ '' A := by
    rw [show Φ '' A = Φ '' connectedComponentIn R x \ Φ '' {x} from image_sdiff Φ.injective _ _,
      image_singleton, show Φ '' connectedComponentIn R x = connectedComponentIn (Φ '' R) (Φ x) from
        Φ.toHomeomorph.image_connectedComponentIn hx]
  rw [hA]
  refine ⟨fun t => IsChargeStructure.pushField Φ (F t), ?_,
    fun t ht => (hout t ht).pushField Φ hC, ?_⟩
  · have h1 : ContinuousOn (fun p : ℝ × Y' => tangentMap (𝓡 3) (𝓡 3) Φ
        (⟨Φ.symm p.2, F p.1 (Φ.symm p.2)⟩ : TangentBundle (𝓡 3) Y)) (Icc 0 1 ×ˢ (Φ '' A)) :=
      (Φ.contMDiff.continuous_tangentMap (by simp)).comp_continuousOn
        (hF.comp (f := fun p : ℝ × Y' => (p.1, Φ.symm p.2))
          (continuous_fst.prodMk (Φ.symm.continuous.comp continuous_snd)).continuousOn (by
            rintro ⟨t, _⟩ ⟨ht, y, hy, rfl⟩
            exact ⟨ht, (congrArg (· ∈ A) (Φ.symm_apply_apply y)).mpr hy⟩))
    exact h1.congr fun p _ => Bundle.TotalSpace.ext (Φ.apply_symm_apply p.2).symm HEq.rfl
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨(pushField_apply Φ (F 0) y).trans
        ((congrArg _ (h01 y hy).1).trans (pushField_apply Φ u y).symm),
      (pushField_apply Φ (F 1) y).trans
        ((congrArg _ (h01 y hy).2).trans (pushField_apply Φ v y).symm)⟩

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 3) ∞ Y'] in
/-- Opposites are carried to opposites. -/
theorem IsOppositeOn.pushField (h : IsOppositeOn C R u v) :
    IsOppositeOn (pushCharts Φ C) (Φ '' R) (pushField Φ u) (pushField Φ v) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩ p hp
    obtain ⟨hu, hv⟩ := h.1 c hc p hp
    refine ⟨pushField_chart Φ (hC c hc p) hu, ?_⟩
    show (IsChargeStructure.pushField Φ v (Φ (c p)) : EuclideanSpace ℝ (Fin 3)) =
      Real.cos (Real.pi * p.2.2) • (show EuclideanSpace ℝ (Fin 3) from
        IsChargeStructure.pushField Φ u (Φ (c p))) + Real.sin (Real.pi * p.2.2) •
        (show EuclideanSpace ℝ (Fin 3) from
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (Φ ∘ c) p (1, 0, 0))
    rw [pushField_apply, hv, map_add, map_smul, map_smul, ← pushField_apply,
      mfderiv_comp p (Φ.mdifferentiable (by simp) _) (hC c hc p)]
    rfl
  · rintro _ ⟨x, hx, rfl⟩ hout
    rw [pushField_apply, h.2 x hx fun c hc p hp e => hout _ ⟨c, hc, rfl⟩ p hp (congrArg Φ e),
      map_neg, ← pushField_apply]

theorem IsOppositeClassOn.pushField (h : IsOppositeClassOn C R u v) :
    IsOppositeClassOn (pushCharts Φ C) (Φ '' R) (pushField Φ u) (pushField Φ v) := by
  obtain ⟨u', hu, hop⟩ := h
  exact ⟨_, hu.pushField Φ hC, hop.pushField Φ hC⟩

variable [T2Space Y']

omit hC [IsManifold (𝓡 3) ∞ Y] in
/-- Twists are carried to twists. -/
theorem IsTwistOn.pushField {l : Knot.Link (𝓡 3) Y 1} {V : Knot.Tube l}
    (h : IsTwistOn R V u v) :
    IsTwistOn (Φ '' R) (V.mapDiffeo Φ) (pushField Φ u) (pushField Φ v) := by
  have hd : ∀ p, MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (V 0) p := fun p =>
    (V.contMDiff 0).mdifferentiable (by simp) p
  have hclosed : (V.mapDiffeo Φ).closedTube = Φ '' V.closedTube := by
    simp only [Knot.Tube.closedTube, image_iUnion, image_image]
    rfl
  refine ⟨?_, fun t w hw => ?_, ?_⟩
  · rw [hclosed]
    exact (image_mono h.1).trans (Φ.toHomeomorph.image_interior R).subset
  · have hc : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Φ ∘ V 0) (t, w) =
        (mfderiv (𝓡 3) (𝓡 3) Φ (V 0 (t, w))).comp
          (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (V 0) (t, w)) :=
      mfderiv_comp _ (Φ.mdifferentiable (by simp) _) (hd _)
    rw [show ((V.mapDiffeo Φ) 0 : ℝ × ℂ → Y') = Φ ∘ V 0 from rfl, hc]
    obtain ⟨h1, h2⟩ := h.2.1 t w hw
    exact ⟨(pushField_apply Φ _ _).trans (congrArg _ h1),
      (pushField_apply Φ _ _).trans (congrArg _ h2)⟩
  · rintro _ ⟨x, hx, rfl⟩ hxV
    rw [pushField_apply, h.2.2 x hx fun e => hxV (hclosed ▸ mem_image_of_mem Φ e),
      ← pushField_apply]

theorem IsTwistClassOn.pushField {l : Knot.Link (𝓡 3) Y 1} {V : Knot.Tube l}
    (h : IsTwistClassOn C R V u v) :
    IsTwistClassOn (pushCharts Φ C) (Φ '' R) (V.mapDiffeo Φ) (pushField Φ u)
      (pushField Φ v) := by
  obtain ⟨u', v', hu, htw, hv⟩ := h
  exact ⟨_, _, hu.pushField Φ hC, htw.pushField Φ, hv.pushField Φ hC⟩

/-- Chern classes are carried along. -/
theorem HasChernClassOn.pushField {l : Knot.Link (𝓡 3) Y 1} {V : Knot.Tube l}
    (h : HasChernClassOn C R V u) :
    HasChernClassOn (pushCharts Φ C) (Φ '' R) (V.mapDiffeo Φ) (pushField Φ u) := by
  obtain ⟨ū, hop, htw⟩ := h
  exact ⟨_, hop.pushField Φ hC, htw.pushField Φ hC⟩

omit hC

variable {n : ℕ} {L : Knot.Link (𝓡 3) Y n} (T : Knot.Tube L)

/-- Distinguished fields are carried to distinguished fields. -/
theorem IsDistinguishedField.pushField {i : Fin n} (h : IsDistinguishedField T i u) :
    IsDistinguishedField (T.mapDiffeo Φ) i (pushField Φ u) := by
  obtain ⟨c, l, V, hV, hch⟩ := h
  refine ⟨c, l.mapDiffeo Φ, V.mapDiffeo Φ, fun t w => congrArg Φ (hV t w), ?_⟩
  have hC : ∀ d ∈ ({innerCollar T i} : Set (ℝ × ℝ × ℝ → Y)),
      MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) d := by
    rintro _ rfl p
    rw [show innerCollar T i = fun q => T i (Knot.Tube.polarMap 1 (-1 / 2) q) from
      funext fun q => by
        simp only [innerCollar, collar, Knot.Tube.polarMap]
        ring_nf]
    exact T.mdifferentiableAt_comp_polarMap i _ _ p
  have h' := hch.pushField Φ hC
  rw [show pushCharts Φ {innerCollar T i} = {innerCollar (T.mapDiffeo Φ) i} from image_singleton,
    show Φ '' solidTorus T i = solidTorus (T.mapDiffeo Φ) i from image_image _ _ _] at h'
  exact h'

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Glued fields are carried to glued fields. -/
theorem IsGluedField.pushField {w : ∀ x : Y, TangentSpace (𝓡 3) x}
    (h : IsGluedField T u v w) :
    IsGluedField (T.mapDiffeo Φ) (pushField Φ u) (pushField Φ v) (pushField Φ w) := by
  have hd : ∀ i p, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (seam T i) p := fun i p => by
    rw [show seam T i = fun q => T i (Knot.Tube.polarMap (3 / 2) (-1) q) from
      funext fun q => by simp only [seam, Knot.Tube.polarMap]; ring_nf]
    exact T.mdifferentiableAt_comp_polarMap i _ _ p
  have hs : ∀ i, seam (T.mapDiffeo Φ) i = Φ ∘ seam T i := fun i => rfl
  have key : ∀ (i : Fin n) p (a b : ℝ) (x : ∀ q : Y, TangentSpace (𝓡 3) q) (e : ℝ × ℝ × ℝ),
      w (seam T i p) = a • x (seam T i p) +
        b • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (seam T i) p e →
      (IsChargeStructure.pushField Φ w (Φ (seam T i p)) : EuclideanSpace ℝ (Fin 3)) =
        a • (show EuclideanSpace ℝ (Fin 3) from IsChargeStructure.pushField Φ x (Φ (seam T i p))) +
          b • (show EuclideanSpace ℝ (Fin 3) from
            mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (Φ ∘ seam T i) p e) := by
    intro i p a b x e he
    rw [mfderiv_comp p (Φ.mdifferentiable (by simp) _) (hd i p)]
    show (IsChargeStructure.pushField Φ w (Φ _) : EuclideanSpace ℝ (Fin 3)) = _
    rw [pushField_apply, he, map_add, map_smul, map_smul, ← pushField_apply]
    rfl
  refine ⟨fun i p hp => ?_, fun i p hp => ?_, fun y hy => ?_⟩
  · obtain ⟨h1, h2⟩ := h.1 i p hp
    rw [hs]
    exact ⟨pushField_chart Φ (hd i p) h1, key i p _ _ u _ h2⟩
  · obtain ⟨h1, h2⟩ := h.2.1 i p hp
    rw [hs]
    exact ⟨pushField_chart Φ (hd i p) h1, key i p _ _ v _ h2⟩
  · obtain ⟨x, rfl⟩ := Φ.surjective y
    obtain ⟨h1, h2⟩ := h.2.2 x fun i p hp e => hy i p hp (congrArg Φ e)
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · rw [T.exterior_mapDiffeo Φ] at hx
      exact (pushField_apply Φ w x).trans ((congrArg _ (h1 (Φ.injective.mem_set_image.1 hx))).trans
        (pushField_apply Φ u x).symm)
    · have hc : (T.mapDiffeo Φ).closedTube = Φ '' T.closedTube := by
        simp only [Knot.Tube.closedTube, image_iUnion, image_image]
        rfl
      rw [hc] at hx
      exact (pushField_apply Φ w x).trans ((congrArg _ (h2 (Φ.injective.mem_set_image.1 hx))).trans
        (pushField_apply Φ v x).symm)

end Manifold3.IsChargeStructure
