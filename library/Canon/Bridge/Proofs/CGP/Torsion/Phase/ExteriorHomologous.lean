/-
The degree on a chain of homologous fields of the exterior.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.ExteriorRim
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Rim

/-!
# Homologous fields on a chain in the exterior

Homologous relative fields of the exterior are homotopic off the point at infinity of the reading
through fields directed outside, so on a chain whose rim is on the boundary tori their degrees
differ by the turn between their values on the rim, when these are constant.

## Main results

* `Knot.Tube.SpaceReading.degreeClass_read_add`: two homologies joined at a common middle.
* `Knot.Tube.SpaceReading.degreeClass_read_sub`: one homology.
-/

noncomputable section

open scoped Manifold ContDiff Real Topology
open Set Function Metric Canon Canon.FieldDegree Manifold3.IsChargeStructure

namespace Canon.Link.IsSurgeryGluing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {L : Link}
  {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M} (g : L.IsSurgeryGluing o τ ψ σ)
  (i : Fin L.numComponents) {r : ℝ} (hr : 0 < r)

/-- The frames on the rim are linear. -/
theorem rimFrame_linear (a : Option (Fin L.numComponents)) (x : Circle) (v w : E3) (s t : ℝ) :
    g.rimFrame i hr a (x, s • v + t • w) =
      s • g.rimFrame i hr a (x, v) + t • g.rimFrame i hr a (x, w) := by
  cases a with
  | some j =>
    exact (map_add (solidReadMap ψ (σ j) (g.merPoint j r x) (x, (r : ℂ))) _ _).trans
      (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _))
  | none =>
    have h : rot (x, s • v + t • w) = s • rot (x, v) + t • rot (x, w) := by
      simp only [rot, ContinuousMap.coe_mk, map_add, map_smul, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, mul_add, mul_smul_comm]
      rw [← map_smul, ← map_smul, ← map_add]
      rfl
    show g.longFrame i hr (x, rot (x, s • v + t • w)) = _
    rw [h]
    exact (map_add (solidReadMap ψ (σ i) (g.longPoint i r x) (1, (r : ℂ) * x)) _ _).trans
      (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _))

end Canon.Link.IsSurgeryGluing

namespace Knot.Tube.SpaceReading

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Tube L}
  (S : T.SpaceReading) {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {K : Link (𝓡 3) M n} {T' : Tube K} {s : Fin n → ℤ} {o : ManifoldOrientation (𝓡 3) M}
  (g : S.link.toLink.IsSurgeryGluing o S.tube (φ ∘ S.toDiffeo.symm) (S.solidTubes T' s))
  (i : Fin S.link.numComponents) (c : Fin S.link.numComponents → ℤ)

include g in
/-- The surgery map is injective on the exterior. -/
theorem eq_of_surgery_eq {y y' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hy : y ∈ T.exterior)
    (hy' : y' ∈ T.exterior) (h : φ y = φ y') : y = y' := by
  have hout : ∀ q ∈ T.exterior, S.toDiffeo q ∉ S.link.toLink.sphereImage := by
    rintro q hq ⟨x, hx, e⟩
    obtain ⟨i, b, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨j, rfl⟩ := S.index.surjective i
    rw [Knot.toSphereThree_eq_stereoInv, ← S.hasTubeFramings.1.core, S.stereoInv_tube,
      compressDisc_zero] at e
    exact hq (mem_iUnion.2 ⟨j, _, ⟨mem_univ _, mem_ball_self one_pos⟩, S.toDiffeo.injective e⟩)
  exact S.toDiffeo.injective (g.exterior_injective (hout y hy) (hout y' hy') (by simpa using h))

include g in
/-- A field of the exterior carried by the surgery map. -/
theorem exists_carried (Y : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x) :
    ∃ X : ∀ x : M, TangentSpace (𝓡 3) x, ∀ y ∈ T.exterior,
      (X (φ y) : EuclideanSpace ℝ (Fin 3)) = mfderiv (𝓡 3) (𝓡 3) φ y (Y y) := by
  refine ⟨extend (fun y : T.exterior => φ y)
    (fun y => (mfderiv (𝓡 3) (𝓡 3) φ y.1 (Y y.1) : EuclideanSpace ℝ (Fin 3))) 0, fun y hy => ?_⟩
  exact Injective.extend_apply (f := fun y : T.exterior => φ y)
    (fun a b h => Subtype.ext (S.eq_of_surgery_eq g a.2 b.2 h)) _ _ ⟨y, hy⟩

variable (hs : ∀ (j : Fin n) (t a θ : ℝ),
    T' j (t, Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I)) =
      φ (T j (-θ - (s j : ℝ) * t, Complex.exp ((a : ℂ) + (t : ℂ) * Complex.I))))
include hs

/-- A field with constant coordinates on the boundary tori is constant on the rim. -/
theorem read_rimLoop_of_torus
    {Y : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x} {β γ : ℝ}
    (hY : ∀ (j : Fin n) (x : ℝ) (w : ℂ), ‖w‖ = 1 → (Y (T j (x, w)) : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j) (x, w) (-γ, w * (β : ℂ)))
    (a : Option (Fin S.link.numComponents)) (x : Circle) :
    S.read Y (g.rimLoop i (1 / 8) a x) =
      g.rimFrame i (show (0 : ℝ) < 1 / 8 by norm_num) a (x, rimVec β γ) := by
  obtain ⟨X, hX⟩ := S.exists_carried g Y
  exact S.read_rimLoop g i hs hX hY a x

/-- **Two homologies with a common middle on the rim.** -/
theorem degreeClass_read_add
    {Y₀ Y₁ Y₂ Y₃ : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x}
    (h₁ : HomologousOn (range fun j => collar T j 1) T.exterior Y₀ Y₁)
    (h₂ : HomologousOn (range fun j => collar T j 1) T.exterior Y₂ Y₃) {β β' : ℝ} (hβ : β < 0)
    (hβ' : β' < 0)
    (hY₁ : ∀ (j : Fin n) (x : ℝ) (w : ℂ), ‖w‖ = 1 →
      (Y₁ (T j (x, w)) : EuclideanSpace ℝ (Fin 3)) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j) (x, w) (-(0 : ℝ), w * (β : ℂ)))
    (hY₂ : ∀ (j : Fin n) (x : ℝ) (w : ℂ), ‖w‖ = 1 →
      (Y₂ (T j (x, w)) : EuclideanSpace ℝ (Fin 3)) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j) (x, w) (-(0 : ℝ), w * (β' : ℂ)))
    (h03 : ∀ a x, S.read Y₀ (g.rimLoop i (1 / 8) a x) = S.read Y₃ (g.rimLoop i (1 / 8) a x))
    {Sc : singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (hS : Sc ∈ chainsWithin S.spaceExterior 2)
    (hSb : singularBoundary _ 1 Sc = tubeBoundary g.tubes i c (1 / 8)) :
    (degreeClass (fieldPush (S.read Y₁) 2 Sc) - degreeClass (fieldPush (S.read Y₀) 2 Sc)) +
        (degreeClass (fieldPush (S.read Y₃) 2 Sc) - degreeClass (fieldPush (S.read Y₂) 2 Sc)) =
      g.rimArc i c (show (0 : ℝ) < 1 / 8 by norm_num) (rimVec β' 0) (rimVec β 0) := by
  have hr : (0 : ℝ) < 1 / 8 := by norm_num
  set p := S.toDiffeo.symm spherePole
  obtain ⟨F, hF, hout, h01⟩ := h₁.2.2 p S.pole_mem_exterior
  obtain ⟨F', hF', hout', h23⟩ := h₂.2.2 p S.pole_mem_exterior
  rw [connectedComponentIn_exterior (T := T) S.pole_mem_exterior] at hF hF' hout hout' h01 h23
  have hR : ∀ y ∈ S.spaceExterior, S.spaceMap y ∈ T.exterior \ {p} := fun y hy =>
    ⟨hy, S.spaceMap_ne_pole y⟩
  obtain ⟨G, hG, hGe⟩ := S.exists_readFamily hF (fun t ht => (hout t ht).1) hR
  obtain ⟨G', hG', hGe'⟩ := S.exists_readFamily hF' (fun t ht => (hout' t ht).1) hR
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let l : Option (Fin S.link.numComponents) → C(Circle, ↥S.spaceExterior) := fun a =>
    ⟨fun x => ⟨g.rimLoop i (1 / 8) a x, S.rimLoop_mem g i a x⟩,
      (g.rimLoop i (1 / 8) a).continuous.subtype_mk _⟩
  have e0 : ∀ y : S.spaceExterior, G (y, 0) = S.read Y₀ y := fun y =>
    (hGe y 0 h0).trans (S.read_congr (h01 _ (hR y y.2)).1)
  have e1 : ∀ y : S.spaceExterior, G (y, 1) = S.read Y₁ y := fun y =>
    (hGe y 1 h1).trans (S.read_congr (h01 _ (hR y y.2)).2)
  have e2 : ∀ y : S.spaceExterior, G' (y, 0) = S.read Y₂ y := fun y =>
    (hGe' y 0 h0).trans (S.read_congr (h23 _ (hR y y.2)).1)
  have e3 : ∀ y : S.spaceExterior, G' (y, 1) = S.read Y₃ y := fun y =>
    (hGe' y 1 h1).trans (S.read_congr (h23 _ (hR y y.2)).2)
  rw [g.degreeClass_sub_eq_rimSum i c G hG e0 e1 hS hSb l (fun _ _ => rfl),
    g.degreeClass_sub_eq_rimSum i c G' hG' e2 e3 hS hSb l (fun _ _ => rfl),
    g.rimArc_eq_rimSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← smul_add]
  congr 1
  have hv : ∀ b : ℝ, b < 0 → rimVec b 0 ≠ 0 := fun b hb h => by
    have h' := congrArg Complex.re (vec_eq_zero.1 h).2
    simp at h'
    linarith
  have hA1 : ∀ x, (G.comp ((l a).prodMap (ContinuousMap.id ℝ))) (x, 1) =
      g.rimFrame i hr a (x, rimVec β 0) := fun x =>
    (e1 (l a x)).trans (S.read_rimLoop_of_torus g i hs hY₁ a x)
  have hB0 : ∀ x, (G'.comp ((l a).prodMap (ContinuousMap.id ℝ))) (x, 0) =
      g.rimFrame i hr a (x, rimVec β' 0) := fun x =>
    (e2 (l a x)).trans (S.read_rimLoop_of_torus g i hs hY₂ a x)
  refine cylinderClass_add_eq_arcClass (g.isFrame_rimFrame i hr a) (fun q => hG _) (fun q => hG' _)
    (hv β hβ) (hv β' hβ') hA1 hB0
    (fun x => (e0 (l a x)).trans ((h03 a x).trans (e3 (l a x)).symm)) (fun x t => ?_)
    (fun x t ht s' hs' => ?_) singularBoundary_circleCycle
  · exact (g.rimFrame_linear i hr a x _ _ _ _).symm
  · have hmem := hR _ (S.rimLoop_mem g i a x)
    have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    show (1 - s') • G (l a x, t) + s' • G' (l a x, 1 - t) ≠ 0
    rw [hGe _ t ht, hGe' _ _ ht']
    exact S.segment_read_ne_zero g i (hout t ht) (hout' _ ht') a x hmem hs'

/-- **Homologous fields with constant values on the rim.** -/
theorem degreeClass_read_sub
    {Y₀ Y₁ : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x}
    (h : HomologousOn (range fun j => collar T j 1) T.exterior Y₀ Y₁) {β β' : ℝ} (hβ : β < 0)
    (hβ' : β' < 0)
    (hY₀ : ∀ (j : Fin n) (x : ℝ) (w : ℂ), ‖w‖ = 1 →
      (Y₀ (T j (x, w)) : EuclideanSpace ℝ (Fin 3)) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j) (x, w) (-(0 : ℝ), w * (β : ℂ)))
    (hY₁ : ∀ (j : Fin n) (x : ℝ) (w : ℂ), ‖w‖ = 1 →
      (Y₁ (T j (x, w)) : EuclideanSpace ℝ (Fin 3)) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j) (x, w) (-(0 : ℝ), w * (β' : ℂ)))
    {Sc : singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (hS : Sc ∈ chainsWithin S.spaceExterior 2)
    (hSb : singularBoundary _ 1 Sc = tubeBoundary g.tubes i c (1 / 8)) :
    degreeClass (fieldPush (S.read Y₁) 2 Sc) - degreeClass (fieldPush (S.read Y₀) 2 Sc) =
      g.rimArc i c (show (0 : ℝ) < 1 / 8 by norm_num) (rimVec β 0) (rimVec β' 0) := by
  have hrefl : HomologousOn (range fun j => collar T j 1) T.exterior Y₀ Y₀ :=
    ⟨h.1, h.1, fun x hx => ⟨fun _ => Y₀, h.1.1.comp continuous_snd.continuousOn
      fun q hq => connectedComponentIn_subset _ _ hq.2.1,
      fun t _ => ⟨fun y hy => h.1.2.1 y (connectedComponentIn_subset _ _ hy.1),
        fun c hc q hq hm => h.1.2.2 c hc q hq (connectedComponentIn_subset _ _ hm.1)⟩,
      fun y _ => ⟨rfl, rfl⟩⟩⟩
  have := S.degreeClass_read_add g i c hs h hrefl hβ' hβ hY₁ hY₀ (fun _ _ => rfl) hS hSb
  rwa [sub_self, add_zero] at this

end Knot.Tube.SpaceReading
