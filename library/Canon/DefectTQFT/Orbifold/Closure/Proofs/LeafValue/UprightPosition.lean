/-
The position of the collar of a region with upright coupons in its layers, and its separation.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Bends.BentLegs
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.ViewedTwist
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerLift
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerMoved
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerPieces

/-!
# An upright position of a collar and its separation

The system of the layers with straight legs, with each crossing turned to its screen, is one more
regular position of the collar: the coupons of the flags stay under the roofs and those of the
layers are small and upright near the centres of their tetrahedra.  A move of the heights then
takes the former below one half and the latter above it.

## Main definitions

* `FurtherProofs.Orbifold.LayerPosition`: such a position.
* `FurtherProofs.Orbifold.LayerSeparation`: a separation of it at a height below five sixths.

## Main results

* `FurtherProofs.Orbifold.eventually_exists_layerPosition`: positions exist.
* `FurtherProofs.Orbifold.LayerPosition.eventually_exists_separation`: separations exist.
-/

open Set Filter Function Topology DefectTQFT RibbonGraphB FieldTheoryResults.Orbifold
open DefectTQFT.DualModel (openTetrahedron)
open TangleB (spaceEquiv)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

variable {g N : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {h₀ : 1 + g ≤ g + 2}
  {K₀ : ℝ × ℝ × ℝ → ℂ} {hδ : IsRegionPattern g δ} {hK : IsRegionChart h₀ δ K₀}

variable (hδ hK) in
/-- The part under the two roofs of the double. -/
def roofPart : Set (BordismB.cylinder (atomSurface g).surface).carrier :=
  range ((doublePattern hδ hK).shrink (doublePole g δ true) ∘
    (doublePattern hδ hK).shrink (doublePole g δ false))

/-- **An upright position of a collar** with stagger `K`: a regular position that agrees with the
collar on the ends, is under the roofs wherever the straight one is, and off them is a system with
straight legs but for their ends shorter than `η`, after a turning of radius `r₀` of each
crossing. -/
structure LayerPosition (A : RegionCollar hδ hK) (N : ℕ) (K ε η r₀ : ℝ) where
  /-- The position. -/
  map : (BordismB.cylinder (atomSurface g).surface).carrier ≃ₜ
    (BordismB.cylinder (atomSurface g).surface).carrier
  map_boundary : map '' (𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier =
    (𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier
  regular : ((doubleCollar hδ hK).map map map_boundary).IsRegular
  map_inEnd : ∀ y, map ((BordismB.cylinder (atomSurface g).surface).inEnd y) =
    A.map ((BordismB.cylinder (atomSurface g).surface).inEnd y)
  map_outEnd : ∀ y, map ((BordismB.cylinder (atomSurface g).surface).outEnd y) =
    A.map ((BordismB.cylinder (atomSurface g).surface).outEnd y)
  /-- What the position is off the part under the roofs. -/
  inner : (BordismB.cylinder (atomSurface g).surface).carrier ≃ₜ
    (BordismB.cylinder (atomSurface g).surface).carrier
  inner_part : ∀ z ∈ roofPart hδ hK, inner z = z ∧ map z ∈ roofPart hδ hK
  inner_off : ∀ z ∉ roofPart hδ hK, map z = inner z ∧ map z ∉ roofPart hδ hK
  /-- The move at the faces; it is the identity near the straight parts of the legs. -/
  straight : (BordismB.cylinder (atomSurface g).surface).carrier ≃ₜ
    (BordismB.cylinder (atomSurface g).surface).carrier
  straight_smooth : ∀ x c, ∀ p ∈ openTetrahedron, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞
    (straight ∘ (doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c)) p
  /-- The length of the ends of the legs that are not straight. -/
  legLength : ℝ
  legLength_mem : 0 < legLength ∧ legLength < η ∧ legLength < 17 / 100
  straight_legPoint : ∀ a, ∀ u ∈ Icc (0 : ℝ) (1 - 20 / 17 * legLength),
    straight =ᶠ[𝓝 ((doubleCollar hδ hK).legPoint a u)] id
  straight_coreLeg : ∀ a, (IsCollarCore hδ hK a.1 ∨ ∃ b, (doubleCollar hδ hK).mate a = some b ∧
      IsCollarCore hδ hK b.1) → ∀ u ∈ Icc (0 : ℝ) 1,
    straight =ᶠ[𝓝 ((doubleCollar hδ hK).legPoint a u)] id
  straight_line : ∀ a b, (doubleCollar hδ hK).mate a = some b → ¬ IsCollarCore hδ hK a.1 →
    ¬ IsCollarCore hδ hK b.1 → (doubleCollar hδ hK).outgoing a = true →
    IsBentLine hδ hK a b N legLength ε straight
  straight_top : ∀ a, (doubleCollar hδ hK).mate a = none → ¬ IsCollarCore hδ hK a.1 →
    IsBentTopLine hδ hK a legLength ε straight
  /-- The turnings. -/
  twist : RegionIndex g → (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ)
  /-- Their scales. -/
  twistScale : RegionIndex g → ℝ
  twistScale_pos : ∀ x, 0 < twistScale x
  isTwist : ∀ x, IsUprightTwist (regionAbove x) x.isLeft K r₀ (twistScale x) (twist x)
  /-- In every time of the third coordinate the turned legs are seen immersed, framed to the
  viewer. -/
  twist_viewed : ∀ x, ∀ τ : ℝ → ℝ,
    (∀ W ∈ Icc (-(1 / 4) : ℝ) (1 / 12), DifferentiableAt ℝ τ W ∧ deriv τ W ≠ 0) →
    ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      let Φ := fun q => screenPoint x τ (layerScreen (regionAbove x) (twist x q))
      (deriv (Φ ∘ DualModel.leg j) t).2 ≠ 0 ∧ ∀ b : ℝ, 0 < b → ∀ c : ℝ,
        IsToViewer (deriv (Φ ∘ DualModel.leg j) t)
          (b • fderiv ℝ Φ (DualModel.leg j t) (DualModel.legFraming j t) +
            c • deriv (Φ ∘ DualModel.leg j) t)
  twist_mem : ∀ x, ∀ p ∈ openTetrahedron, twist x p ∈ openTetrahedron
  twist_square : ∀ x, ∀ q ∈ unitSquare, ∃ P W : ℝ,
    P = twistScale x * (outward x.isLeft * (3 * Real.sqrt 2 / 5)) * (q.1 - 1 / 2) ∧
    W = twistScale x * (outward x.isLeft / 10) * (q.2 - 1 / 2) + outward x.isLeft * K * P ∧
    |P| ≤ 1 / 20 ∧ |W| ≤ 1 / 20 ∧
    layerScreen (regionAbove x) (twist x (DualModel.square q)) = (0, P, W)
  inner_chart : ∀ x c p, DualModel.bary p ∈ stdSimplex ℝ (Fin 4) →
    inner ((doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c) p) =
      straight ((doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c) (twist x p))
  straight_twist : ∀ x c p, ‖spaceEquiv p‖ ≤ 89 / 200 →
    straight ((doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c) (twist x p)) =
      (doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c) (twist x p)

/-- **Upright positions exist** for every small radius of the turnings, given before all else. -/
theorem eventually_exists_layerPosition {K : ℝ} (hKs : 1 ≤ K) : ∀ᶠ r₀ in 𝓝[>] (0 : ℝ),
    ∀ {g N : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {h₀ : 1 + g ≤ g + 2}
      {K₀ : ℝ × ℝ × ℝ → ℂ} {hδ : IsRegionPattern g δ} {hK : IsRegionChart h₀ δ K₀},
      (∀ x q, δ x q = referenceTriangle g N x q) → ∀ (A : RegionCollar hδ hK) {ε η : ℝ},
        0 < ε → 0 < η → Nonempty (LayerPosition A N K ε η r₀) := by
  classical
  filter_upwards [eventually_all.2 fun a : Bool × Bool =>
    eventually_exists_viewedTwist a.1 a.2 hKs] with r₀ htwist g N δ h₀ K₀ hδ hK hN A ε η hε hη
  choose lam hlam R hR hRmem hRsq hRview using fun x : RegionIndex g =>
    htwist (regionAbove x, x.isLeft)
  set T := doubleCollar hδ hK with hT
  set t := fun a : RegionIndex g × Bool => layerTetrahedron hδ hK a.1 a.2 with ht
  set ball : Set (ℝ × ℝ × ℝ) := {p | ‖spaceEquiv p‖ ≤ 89 / 200} with hball
  have hballc : IsCompact ball := by
    have e : ball = spaceEquiv.symm '' Metric.closedBall 0 (89 / 200) := by
      ext p
      simp [hball, Metric.mem_closedBall, ContinuousLinearEquiv.symm_apply_eq]
    rw [e]
    exact (isCompact_closedBall _ _).image spaceEquiv.symm.continuous
  have hballo : ∀ x, R x '' ball ⊆ openTetrahedron := fun x => image_subset_iff.2 fun p hp =>
    hRmem x p (mem_openTetrahedron_of_norm hp)
  set Z : Set (BordismB.cylinder (atomSurface g).surface).carrier :=
    ⋃ a : RegionIndex g × Bool, T.chart (t a) '' (R a.1 '' ball)
  have hZ : IsClosed Z := isClosed_iUnion_of_finite fun a =>
    (((hballc.image (R a.1).continuous).image_of_continuousOn ((T.continuousOn_chart _).mono
      fun p hp => TetraSystem.openTetrahedron_mem_stdSimplex (hballo a.1 hp)))).isClosed
  obtain ⟨e, k, he, r, hr, hrη, hr₁, hreg, hor, hin, hout, hpart, hoff, hsm, hkZ, -, hleg, hcoreleg,
      hline, htop⟩ := exists_bentStraightLegs hδ hK hN A hε hη hZ fun a ha hmem => by
    obtain ⟨b, p, hp, hpe⟩ := mem_iUnion.1 hmem
    refine sew_notMem_openTetrahedron T a a (Metric.mem_ball_self (by norm_num)) rfl (t b)
      ⟨p, hballo b.1 hp, ?_⟩
    rw [T.sew_of_le a a (w := (0 : ℝ × ℝ × ℝ)) le_rfl]
    simpa [show ((0, 0, 0) : ℝ × ℝ × ℝ) = 0 from rfl] using hpe
  have htinj : Injective t := injective_layerTetrahedron hδ hK
  let H : Fin T.card → (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ) :=
    extend t (fun a => R a.1) fun _ => Diffeomorph.refl _ _ _
  set core : Set (Fin T.card) := {t | IsCollarCore hδ hK t}
  have hHt : ∀ x c, H (layerTetrahedron hδ hK x c) = R x := fun x c =>
    htinj.extend_apply (fun a => R a.1) _ (x, c)
  have hH : ∀ s, (s ∈ core → H s = Diffeomorph.refl _ _ _) ∧ (s ∉ core → ∃ x, H s = R x) :=
    fun s => ⟨fun hs => extend_apply' _ _ _ (by
      rintro ⟨a, rfl⟩
      exact layerTetrahedron_notCore hδ hK a.1 a.2 hs), fun hs => by
      obtain ⟨x, c, rfl⟩ := exists_layerTetrahedron_eq hδ hK s hs
      exact ⟨x, hHt x c⟩⟩
  choose Cx hCx hCxo hCxfix using fun x => (hR x).support
  have hcell : cellPart T core = roofPart hδ hK := cellPart_isCollarCore hδ hK
  obtain ⟨h, hhe, hfix, hform, hpart', hoff', hreg'⟩ := exists_turnedOutside (T := T) core
    (e := e) (k := k) (he := he) hreg hor
    (fun y hy => (hoff y (show y ∉ roofPart hδ hK by rwa [← hcell])).1) hsm H
    (isCompact_iUnion hCx) (iUnion_subset hCxo)
    (fun s p hp => by
      by_cases hs : s ∈ core
      · rw [(hH s).1 hs]; rfl
      · obtain ⟨x, hx⟩ := (hH s).2 hs
        rw [hx]
        exact hCxfix x p fun hc => hp (mem_iUnion.2 ⟨x, hc⟩))
    (fun s hs p => by rw [(hH s).1 hs]; rfl)
    (fun s p => by
      by_cases hs : s ∈ core
      · rw [(hH s).1 hs]
        simp [show ((Diffeomorph.refl 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ∞ :
          (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ)) :
            ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) = id from rfl, ContinuousLinearMap.det,
          ContinuousLinearMap.coe_id]
      · obtain ⟨x, hx⟩ := (hH s).2 hs
        rw [hx]
        exact (hR x).det_pos p)
  have hhout : ∀ z ∉ roofPart hδ hK, h z ∉ roofPart hδ hK := fun z hz hm => hz (by
    have e' : h z = z := h.injective (hpart' _ (by rwa [hcell]))
    rwa [e'] at hm)
  exact ⟨{
    map := h.trans e
    map_boundary := hhe
    regular := hreg'
    map_inEnd := fun y => by
      rw [Homeomorph.trans_apply, hfix _ (BordismB.inEnd_mem_boundary _ y)]
      exact hin y
    map_outEnd := fun y => by
      rw [Homeomorph.trans_apply, hfix _ (BordismB.outEnd_mem_boundary _ y)]
      exact hout y
    inner := h.trans k
    inner_part := fun z hz => by
      simp only [Homeomorph.trans_apply, hpart' z (hcell.symm ▸ hz)]
      exact hpart z hz
    inner_off := fun z hz => by
      simp only [Homeomorph.trans_apply]
      exact hoff _ (hhout z hz)
    straight := k
    straight_smooth := fun x c => hsm _ (layerTetrahedron_notCore hδ hK x c)
    legLength := r
    legLength_mem := ⟨hr, hrη, hr₁⟩
    straight_legPoint := hleg
    straight_coreLeg := hcoreleg
    straight_line := hline
    straight_top := htop
    twist := R
    twistScale := lam
    twistScale_pos := hlam
    isTwist := hR
    twist_viewed := fun x => hRview x x rfl
    twist_mem := hRmem
    twist_square := hRsq
    inner_chart := fun x c p hp => by
      rw [Homeomorph.trans_apply, hform _ p hp, hHt x c]
    straight_twist := fun x c p hp => hkZ _
      (mem_iUnion.2 ⟨(x, c), mem_image_of_mem _ (mem_image_of_mem _ hp)⟩) }⟩

/-! ### The separation -/

/-- **A separation of a position at five sixths less `d`**, lowered to three quarters between the
weights `w₁` and `w₂` of a pole: a move of the heights that fixes the ends, is one function of the
height over each foot, and takes below one half the coupons and the legs under the roofs, but for
the last `σ` of those to the layers, and above it the coupons of the layers. -/
structure LayerSeparation {A : RegionCollar hδ hK} {K ε η r₀ : ℝ}
    (P : LayerPosition A N K ε η r₀) (d w₁ w₂ σ : ℝ) where
  /-- The threshold. -/
  threshold : (atomSurface g).surface.carrier → ℝ
  threshold_mem : ∀ p, threshold p ∈ Ioo (0 : ℝ) 1 ∧ 3 / 4 ≤ threshold p
  threshold_eq : ∀ p b, (doublePattern hδ hK).cornerWeight (doublePole g δ b) p ∈
    Icc (1 / 3 - 5 * d) w₁ → threshold p = 5 / 6 - d
  threshold_high : ∀ p b, w₂ ≤ (doublePattern hδ hK).cornerWeight (doublePole g δ b) p →
    threshold p = 3 / 4
  threshold_le : ∀ p b, 1 / 3 - 5 * d ≤ (doublePattern hδ hK).cornerWeight (doublePole g δ b) p →
    threshold p ≤ 5 / 6 - d
  threshold_ge : ∀ p, (∀ b, (doublePattern hδ hK).cornerWeight (doublePole g δ b) p ≤ w₁) →
    5 / 6 - d ≤ threshold p
  /-- The move. -/
  move : (BordismB.cylinder (atomSurface g).surface).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
    (BordismB.cylinder (atomSurface g).surface).carrier
  move_collars : CGP.IsBordismEquiv (BordismB.cylinder (atomSurface g).surface)
    (BordismB.cylinder (atomSurface g).surface) move
  move_boundary : ∀ z ∈ (𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier,
    move z = z
  move_foot : ∀ z, (BordismB.cylinderDiffeomorph (atomSurface g).surface (move z)).2 =
    (BordismB.cylinderDiffeomorph (atomSurface g).surface z).2
  /-- The height it gives at a threshold. -/
  height : ℝ → ℝ → ℝ
  height_smooth : ∀ p, ContDiff ℝ ∞ (height (threshold p)) ∧
    (∀ h, 0 < deriv (height (threshold p)) h) ∧ height (threshold p) (threshold p) = 1 / 2 ∧
    height (threshold p) 0 = 0 ∧ height (threshold p) 1 = 1
  move_height : ∀ z, ((BordismB.cylinderDiffeomorph (atomSurface g).surface (move z)).1 : ℝ) =
    height (threshold (BordismB.cylinderDiffeomorph (atomSurface g).surface z).2)
      (BordismB.cylinderDiffeomorph (atomSurface g).surface z).1
  core_below : ∀ t, IsCollarCore hδ hK t → ∀ q ∈ unitSquare,
    ((BordismB.cylinderDiffeomorph (atomSurface g).surface
      (move (P.map ((doubleCollar hδ hK).plaque t q)))).1 : ℝ) < 1 / 2
  core_leg_below : ∀ a, IsCollarCore hδ hK a.1 → ∀ u ∈ Icc (0 : ℝ) 1,
    (∀ b, (doubleCollar hδ hK).mate a = some b → ¬ IsCollarCore hδ hK b.1 → u ≤ 1 - σ) →
    ((BordismB.cylinderDiffeomorph (atomSurface g).surface
      (move (P.map ((doubleCollar hδ hK).legPoint a u)))).1 : ℝ) < 1 / 2
  layer_above : ∀ x c, ∀ q ∈ unitSquare,
    1 / 2 < ((BordismB.cylinderDiffeomorph (atomSurface g).surface
      (move (P.map ((doubleCollar hδ hK).plaque (layerTetrahedron hδ hK x c) q)))).1 : ℝ)
  layer_height : ∀ x c, ∀ q ∈ unitSquare,
    threshold (BordismB.cylinderDiffeomorph (atomSurface g).surface
      (P.map ((doubleCollar hδ hK).plaque (layerTetrahedron hδ hK x c) q))).2 = 5 / 6 - d

namespace LayerPosition

variable {A : RegionCollar hδ hK} {K ε η r₀ : ℝ} (P : LayerPosition A N K ε η r₀)

/-- The coupon of a layer in the position: the straight chart at the turned square. -/
theorem map_plaque (x : RegionIndex g) (c : Bool) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    ∃ p : ℝ × ℝ × ℝ,
      p = P.twist x (DualModel.square (q.1, if layerPositive x c then q.2 else 1 - q.2)) ∧
      p ∈ openTetrahedron ∧
      P.map ((doubleCollar hδ hK).plaque (layerTetrahedron hδ hK x c) q) =
        (doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c) p := by
  have hq' := (doubleCollar hδ hK).plaque_coord_mem (layerTetrahedron hδ hK x c) hq
  rw [positive_layerTetrahedron] at hq'
  have hsq := DualModel.square_mem_openTetrahedron hq'
  refine ⟨_, rfl, P.twist_mem x _ hsq, ?_⟩
  rw [TetraSystem.plaque, positive_layerTetrahedron]
  have hout : (doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c)
      (DualModel.square (q.1, if layerPositive x c then q.2 else 1 - q.2)) ∉ roofPart hδ hK := by
    intro h
    rw [roofPart, ← cellPart_isCollarCore hδ hK] at h
    exact layerTetrahedron_notCore hδ hK x c (mem_of_chart_mem_cellPart _ hsq h)
  rw [(P.inner_off _ hout).1, P.inner_chart x c _ (TetraSystem.openTetrahedron_mem_stdSimplex hsq),
    P.straight_twist x c _ ((norm_spaceEquiv_square hq').trans (by norm_num))]

omit A K ε η r₀ in
/-- Near each foot there is one with a weight at a pole. -/
theorem mem_closure_weight (p : (atomSurface g).surface.carrier) :
    p ∈ closure {p | ∃ b, 0 < (doublePattern hδ hK).cornerWeight (doublePole g δ b) p} := by
  set Q := doublePattern hδ hK
  obtain ⟨i, q, rfl⟩ := Q.surjective p
  obtain ⟨⟨x, c⟩, rfl⟩ := (doubleIndex g).surjective i
  set k := poleIdx (regionAbove x)
  let t : ℝ → ℝ := fun s => (projIcc (0 : ℝ) 1 zero_le_one s : ℝ)
  have ht : ∀ s, t s ∈ Icc (0 : ℝ) 1 := fun s => (projIcc (0 : ℝ) 1 zero_le_one s).2
  let γ : ℝ → stdSimplex ℝ (Fin 3) := fun s =>
    ⟨(1 - t s) • ⇑q + t s • ⇑(stdSimplex.vertex k : stdSimplex ℝ (Fin 3)),
      convex_stdSimplex ℝ _ q.2 (stdSimplex.vertex k).2 (sub_nonneg.2 (ht s).2) (ht s).1
        (sub_add_cancel 1 (t s))⟩
  have hγ : Continuous γ := Continuous.subtype_mk (by fun_prop) _
  have h0 : γ 0 = q := stdSimplex.ext (by
    show (1 - t 0) • ⇑q + t 0 • _ = _
    simp [t])
  rw [← h0]
  refine mem_closure_of_tendsto (((Q.tri (doubleIndex g (x, c))).continuous.comp hγ).tendsto 0
    |>.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))) ?_
  filter_upwards [Ioc_mem_nhdsGT one_pos] with s hs
  refine ⟨regionAbove x, ?_⟩
  rw [comp_apply, doublePattern_cornerWeight, if_pos rfl]
  show 0 < (1 - t s) * q k + t s * (stdSimplex.vertex k : stdSimplex ℝ (Fin 3)) k
  simp only [t]
  rw [projIcc_of_mem zero_le_one ⟨hs.1.le, hs.2⟩]
  simp only [stdSimplex.vertex_coe, Pi.single_eq_same, mul_one]
  linarith [hs.1, mul_nonneg (sub_nonneg.2 hs.2) (stdSimplex.zero_le q k)]

/-- What is of the part under the roofs alone stays strictly under them. -/
theorem map_lt_roof {y : (BordismB.cylinder (atomSurface g).surface).carrier}
    (hy : y ∉ cellPart (doubleCollar hδ hK) {t | IsCollarCore hδ hK t}ᶜ) :
    let z := BordismB.cylinderDiffeomorph (atomSurface g).surface (P.map y)
    (z.1 : ℝ) < 1 ∧
      ∀ b, (z.1 : ℝ) < (doublePattern hδ hK).roof (doublePole g δ b) z.2 := by
  intro z
  set Q := doublePattern hδ hK
  have hcl : P.map y ∉ closure (roofPart hδ hK)ᶜ := by
    have himage' : P.map '' (roofPart hδ hK)ᶜ = (roofPart hδ hK)ᶜ :=
      (show P.map '' (roofPart hδ hK)ᶜ ⊆ (roofPart hδ hK)ᶜ from
          image_subset_iff.2 fun w hw => (P.inner_off w hw).2).antisymm fun w hw =>
        ⟨P.map.symm w, fun hm => hw (by simpa using (P.inner_part _ hm).2),
          P.map.apply_symm_apply w⟩
    rw [← himage', ← P.map.image_closure]
    rintro ⟨y', hy', e⟩
    rw [P.map.injective e] at hy'
    refine hy (closure_minimal (fun w hw => ?_) (isClosed_cellPart _ _) hy')
    refine ((cellPart_union_compl (doubleCollar hδ hK) {s | IsCollarCore hδ hK s}).ge
      (mem_univ w)).resolve_right fun hm => hw ?_
    rwa [roofPart, ← cellPart_isCollarCore hδ hK]
  have hlev : P.map y = cylinderLevel (atomSurface g).surface z :=
    (BordismB.cylinderDiffeomorph (atomSurface g).surface).injective
      (SurfacePattern.cylinderDiffeomorph_level (S := (atomSurface g).surface) z).symm
  have hout : ∀ w, (∃ b, Q.roof (doublePole g δ b) w.2 < w.1) →
      cylinderLevel (atomSurface g).surface w ∈ (roofPart hδ hK)ᶜ := by
    rintro w ⟨b, hb⟩ hm
    obtain ⟨h₁, h₀⟩ := Q.height_le_roof (doublePole g δ true) (doublePole g δ false) hm
    simp only [SurfacePattern.cylinderDiffeomorph_level] at h₁ h₀
    cases b <;> linarith
  have hone : (z.1 : ℝ) < 1 := by
    refine z.1.2.2.lt_of_ne fun e => hcl ?_
    rw [hlev]
    have hc : Continuous fun p => cylinderLevel (atomSurface g).surface (z.1, p) :=
      (cylinderLevel (atomSurface g).surface).continuous.comp
        (continuous_const.prodMk continuous_id)
    refine closure_mono ?_ (image_closure_subset_closure_image hc
      (mem_image_of_mem _ (mem_closure_weight (hδ := hδ) (hK := hK) z.2)))
    rintro _ ⟨p, ⟨b, hb⟩, rfl⟩
    refine hout (z.1, p) ⟨b, ?_⟩
    simp only [SurfacePattern.roof, e]
    linarith
  refine ⟨hone, fun b => lt_of_not_ge fun hle => hcl ?_⟩
  rw [hlev]
  let γ : ℝ → (BordismB.cylinder (atomSurface g).surface).carrier := fun s =>
    cylinderLevel (atomSurface g).surface (projIcc 0 1 zero_le_one ((z.1 : ℝ) + s), z.2)
  have hγ : Continuous γ := (cylinderLevel (atomSurface g).surface).continuous.comp
    ((continuous_projIcc.comp (continuous_const.add continuous_id)).prodMk continuous_const)
  have hγ0 : γ 0 = cylinderLevel (atomSurface g).surface z := by simp [γ, projIcc_val]
  rw [← hγ0]
  refine mem_closure_of_tendsto ((hγ.tendsto 0).mono_left nhdsWithin_le_nhds)
    (show ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s ∈ (roofPart hδ hK)ᶜ from ?_)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 - z.1 by linarith)] with s hs
  refine hout _ ⟨b, ?_⟩
  rw [projIcc_of_mem zero_le_one ⟨by linarith [hs.1, z.1.2.1], by linarith [hs.2]⟩]
  show Q.roof (doublePole g δ b) z.2 < _
  linarith [hs.1]

/-- **Separations exist** at every small enough distance below five sixths, between any weights
from one half on, for any short ends of the legs to the layers. -/
theorem eventually_exists_separation (hN : ∀ x q, δ x q = referenceTriangle g N x q)
    {w₁ w₂ σ : ℝ} (hw₁ : 1 / 2 ≤ w₁) (hw : w₁ < w₂) (hw₂ : w₂ ≤ 2 / 3) (hσ : 0 < σ) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), Nonempty (LayerSeparation P d w₁ w₂ σ) := by
  classical
  set T := doubleCollar hδ hK with hT
  set e := BordismB.cylinderDiffeomorph (atomSurface g).surface
  set w := fun b => (doublePattern hδ hK).cornerWeight (doublePole g δ b) with hwdef
  let U : Fin T.card × Fin 4 → Set ℝ := fun a => {u ∈ Icc (0 : ℝ) 1 |
    ∀ b, T.mate a = some b → ¬ IsCollarCore hδ hK b.1 → u ≤ 1 - σ}
  have hUc : ∀ a, IsCompact (U a) := fun a => by
    refine isCompact_Icc.of_isClosed_subset ?_ (sep_subset _ _)
    simp only [U, ofPred_and, ofPred_forall]
    exact isClosed_Icc.inter
      (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_Iic)
  set Z : Set (BordismB.cylinder (atomSurface g).surface).carrier :=
    (⋃ t ∈ {t | IsCollarCore hδ hK t}, (fun q => P.map (T.plaque t q)) '' unitSquare) ∪
      ⋃ a ∈ {a | IsCollarCore hδ hK a.1}, P.map '' (T.legPoint a '' U a)
  have hZ : IsCompact Z := ((Set.toFinite _).isCompact_biUnion fun t _ => by
    refine (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (P.map.continuous.comp_continuousOn ((T.continuousOn_chart t).comp
        (DualModel.contDiff_square.continuous.comp (continuous_fst.prodMk
          (continuous_snd.if_const _ (continuous_const.sub continuous_snd)))).continuousOn
        fun q hq => TetraSystem.openTetrahedron_mem_stdSimplex
          (DualModel.square_mem_openTetrahedron (T.plaque_coord_mem t hq))))).union
    ((Set.toFinite _).isCompact_biUnion fun a _ =>
      (T.isCompact_legPoint_image a (hUc a) (sep_subset _ _)).image P.map.continuous)
  have hroof : ∀ z ∈ Z, ((e z).1 : ℝ) < 1 ∧
      ∀ b, ((e z).1 : ℝ) < (doublePattern hδ hK).roof (doublePole g δ b) (e z).2 := by
    rintro z (hz | hz)
    · obtain ⟨t, ht, q, hq, rfl⟩ := mem_iUnion₂.1 hz
      exact P.map_lt_roof fun hm => mem_of_chart_mem_cellPart T
        (DualModel.square_mem_openTetrahedron (T.plaque_coord_mem t hq)) hm ht
    · obtain ⟨a, ha, _, ⟨u, ⟨hu, hub⟩, rfl⟩, rfl⟩ := mem_iUnion₂.1 hz
      refine P.map_lt_roof fun hm => ?_
      rcases hu.2.lt_or_eq with h | rfl
      · exact mem_of_chart_mem_cellPart T (DualModel.leg_mem_openTetrahedron a.2 ⟨hu.1, h⟩) hm ha
      · rw [TetraSystem.legPoint_eq_faceMap a (by norm_num), sub_self, mul_zero,
          show ((0, 0, 0) : ℝ × ℝ × ℝ) = 0 from rfl] at hm
        rcases mem_of_faceMap_mem_cellPart T hm with h | ⟨b, hb, hbc⟩
        · exact h ha
        · linarith [hub b hb hbc]
  have hbase := eventually_exists_layerThreshold hδ hK hZ (fun z hz => (hroof z hz).1)
    fun z hz b hb => ((hroof z hz).2 b).trans_le (by
      rw [SurfacePattern.roof]
      linarith [hb.1])
  have h5 : Tendsto (fun d : ℝ => 5 * d) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero 5))
      |>.mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun d hd => by
        simpa using hd⟩
  filter_upwards [h5.eventually hbase, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 100 by norm_num))]
    with d ⟨θ₅, hθ₅, hmem₅, heq₅, hbelow₅⟩ hd hd'
  simp only [mem_Ioi] at hd
  simp only [mem_Iio] at hd'
  -- the lowering
  obtain ⟨χ, hχA, hχB, hχ⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 2)
    (s := ⋂ b, w b ⁻¹' Iic w₁) (t := ⋃ b, w b ⁻¹' Ici w₂)
    (isClosed_iInter fun b => isClosed_Iic.preimage (w b).continuous)
    (isClosed_iUnion_of_finite fun b => isClosed_Ici.preimage (w b).continuous)
    (disjoint_left.2 fun p hp hp' => by
      obtain ⟨b, hb⟩ := mem_iUnion.1 hp'
      exact absurd (mem_iInter.1 hp b) (not_le.2 (hw.trans_le hb))) (n := ⊤)
  set ρ := (1 / 6 + d) / (1 / 6 + 5 * d) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hρe : ρ * (1 / 6 + 5 * d) = 1 / 6 + d := div_mul_cancel₀ _ (by linarith)
  set θ₀ : (atomSurface g).surface.carrier → ℝ := fun p => 1 - (1 - θ₅ p) * ρ
  have hθ₀ : ∀ p, 5 / 6 - d ≤ θ₀ p ∧ θ₅ p ≤ θ₀ p ∧ θ₀ p < 1 := fun p => by
    obtain ⟨⟨-, h₁⟩, h₂⟩ := hmem₅ p
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  set θ : (atomSurface g).surface.carrier → ℝ := fun p => θ₀ p + χ p * (3 / 4 - θ₀ p)
  have hθ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ θ := by
    have h := (contMDiff_const (c := (1 : ℝ))).sub
      (((contMDiff_const (c := (1 : ℝ))).sub hθ₅).mul (contMDiff_const (c := ρ)))
    exact h.add (χ.contMDiff.mul ((contMDiff_const (c := (3 / 4 : ℝ))).sub h))
  have hmem : ∀ p, θ p ∈ Ioo (0 : ℝ) 1 ∧ 3 / 4 ≤ θ p := fun p => by
    obtain ⟨h₁, -, h₃⟩ := hθ₀ p
    obtain ⟨c₀, c₁⟩ := hχ p
    have a : 3 / 4 ≤ θ p := by simp only [θ]; nlinarith
    exact ⟨⟨by linarith, by simp only [θ]; nlinarith⟩, a⟩
  have hzero : ∀ p b, 1 / 2 < w b p → ∀ b', b' ≠ b → w b' p = 0 := fun p b hb b' hne => by
    obtain ⟨i, q, rfl⟩ := (doublePattern hδ hK).surjective p
    obtain ⟨⟨x, c⟩, rfl⟩ := (doubleIndex g).surjective i
    simp only [hwdef, doublePattern_cornerWeight] at hb ⊢
    rcases eq_or_ne b (regionAbove x) with rfl | h
    · rw [if_neg hne]
    · rw [if_neg h] at hb
      norm_num at hb
  have hlow : ∀ p b, w b p ∈ Icc (1 / 3 - 5 * d) w₁ → θ p = 5 / 6 - d := fun p b hb => by
    have hp : p ∈ ⋂ b, w b ⁻¹' Iic w₁ := mem_iInter.2 fun b' => by
      show w b' p ≤ w₁
      by_contra hlt
      rcases eq_or_ne b' b with rfl | hne
      · exact hlt hb.2
      · have := hzero p b' (hw₁.trans_lt (not_le.1 hlt)) b hne.symm
        linarith [hb.1]
    have h5eq := heq₅ p b ⟨hb.1, hb.2.trans (by linarith)⟩
    simp only [θ, θ₀, hχA hp, h5eq, Pi.zero_apply, zero_mul, add_zero]
    linarith [show (1 - (5 / 6 - 5 * d)) * ρ = 1 / 6 + d by rw [← hρe]; ring]
  have hbelow : ∀ z ∈ Z, ((e z).1 : ℝ) < θ (e z).2 := fun z hz => by
    by_cases hp : (e z).2 ∈ ⋂ b, w b ⁻¹' Iic w₁
    · simp only [θ, hχA hp, Pi.zero_apply, zero_mul, add_zero]
      exact (hbelow₅ z hz).trans_le (hθ₀ _).2.1
    · simp only [mem_iInter, mem_preimage, mem_Iic, not_forall, not_le] at hp
      obtain ⟨b, hb⟩ := hp
      have h := (hroof z hz).2 b
      rw [SurfacePattern.roof] at h
      linarith [(hmem (e z).2).2, show w b (e z).2 =
        (doublePattern hδ hK).cornerWeight (doublePole g δ b) (e z).2 from rfl]
  obtain ⟨Φ, η', hη', hΦ, hΦb, hΦz, f, hf, hΦf⟩ := exists_collarSeparation hθ fun p => (hmem p).1
  have hlayer : ∀ x c, ∀ q ∈ unitSquare,
      θ (e (P.map (T.plaque (layerTetrahedron hδ hK x c) q))).2 = 5 / 6 - d ∧
        5 / 6 - d < ((e (P.map (T.plaque (layerTetrahedron hδ hK x c) q))).1 : ℝ) := by
    intro x c q hq
    obtain ⟨p, rfl, hp, hmap⟩ := P.map_plaque x c hq
    obtain ⟨a, W, -, -, -, hW, hsc⟩ :=
      P.twist_square x (q.1, if layerPositive x c then q.2 else 1 - q.2) (by
        have := T.plaque_coord_mem (layerTetrahedron hδ hK x c) hq
        rwa [positive_layerTetrahedron] at this)
    have hps := TetraSystem.openTetrahedron_mem_stdSimplex hp
    obtain ⟨e₁, e₂⟩ := cylinderDiffeomorph_layerChart (T := T) hδ hK hN
      (cell_layerTetrahedron hδ hK x c) hps
    rw [hmap]
    refine ⟨hlow _ (regionAbove x) ?_, ?_⟩
    · have hw : w (regionAbove x)
          (e (T.chart (layerTetrahedron hδ hK x c)
            (P.twist x (DualModel.square (q.1, if layerPositive x c then q.2 else 1 - q.2))))).2 =
          1 / 2 := by
        simp only [hwdef]
        rw [e₂, ← hN, ← doublePattern_tri hδ hK, doublePattern_cornerWeight, if_pos rfl,
          (collapse_layerScreen _ hps).1, hsc]
        simp
      rw [hw]
      constructor <;> linarith
    · rw [e₁, hsc]
      linarith [(abs_le.1 hW).2]
  refine ⟨{
    threshold := θ
    threshold_mem := hmem
    threshold_eq := hlow
    threshold_high := fun p b hb => by
      simp only [θ, hχB (show p ∈ ⋃ b, w b ⁻¹' Ici w₂ from mem_iUnion.2 ⟨b, hb⟩),
        Pi.one_apply, one_mul, add_sub_cancel]
    threshold_le := fun p b hb => by
      by_cases hb₂ : w b p ≤ 2 / 3 + 5 * d
      · have h5eq := heq₅ p b ⟨hb, hb₂⟩
        have h₀ : θ₀ p = 5 / 6 - d := by
          simp only [θ₀, h5eq]
          linarith [show (1 - (5 / 6 - 5 * d)) * ρ = 1 / 6 + d by rw [← hρe]; ring]
        simp only [θ, h₀]
        nlinarith [(hχ p).1]
      · have h₂ : χ p = 1 := hχB (mem_iUnion.2 ⟨b, show w₂ ≤ w b p by linarith⟩)
        simp only [θ, h₂, one_mul, add_sub_cancel]
        linarith
    threshold_ge := fun p hp => by
      have h₂ : χ p = 0 := hχA (mem_iInter.2 hp)
      simp only [θ, h₂, zero_mul, add_zero]
      exact (hθ₀ p).1
    move := Φ
    move_collars := hΦ
    move_boundary := hΦb
    move_foot := fun z => (hΦz z).1
    height := f
    height_smooth := fun p => ⟨(hf p).1, (hf p).2.1, (hf p).2.2.1, ?_, ?_⟩
    move_height := hΦf
    core_below := fun t ht q hq => ((hΦz _).2.2.1).2
      (hbelow _ (.inl (mem_iUnion₂.2 ⟨t, ht, mem_image_of_mem _ hq⟩)))
    core_leg_below := fun a ha u hu hub => ((hΦz _).2.2.1).2
      (hbelow _ (.inr (mem_iUnion₂.2
        ⟨a, ha, mem_image_of_mem _ (mem_image_of_mem _ ⟨hu, hub⟩)⟩)))
    layer_above := fun x c q hq => ((hΦz _).2.2.2).2 ?_
    layer_height := fun x c q hq => (hlayer x c q hq).1 }⟩
  · exact (hf p).2.2.2 0 (.inl hη'.le)
  · exact (hf p).2.2.2 1 (.inr (by linarith))
  · rw [(hlayer x c q hq).1]
    exact (hlayer x c q hq).2

end LayerPosition

end FurtherProofs.Orbifold

end
