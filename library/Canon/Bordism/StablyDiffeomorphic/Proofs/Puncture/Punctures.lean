/-
The pair of pants is a puncture of either piece of a cut.
-/
import Canon.Bordism.StablyDiffeomorphic.Proofs.Puncture.PantsCell
import Canon.Bordism.StablyDiffeomorphic.Proofs.Puncture.Reduced

/-!
# The pair of pants is a puncture of either piece

Let `Y` be cut into `f` and `g`, and let some point of the unit sphere have its part of `Y` away
from `g`.  A small ball about the point of radius `3/4` in that direction gives a puncture of `f`
which whiskered with `g` is the pair of pants; likewise for `g`.

## Main results

* `BordismB.HandleCalculus.RoundAlgebra.RoundModel.exists_puncture_left`, `exists_puncture_right`.
-/

open Set Filter Topology Function Metric CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

namespace HandleCalculus.RoundAlgebra

namespace RoundModel

open TQFT.HandleCalculus (cell)

variable {n : ℕ} [NeZero n] {Y : ClosedOrientedManifold 3} {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] [T2Space X]
  {o : Manifold.Orientation I X}
  (M : RoundModel n Y o) {b : ClosedOrientedManifold 2}
  {f : BordismB (ClosedOrientedManifold.empty 2) b}
  {g : BordismB b (ClosedOrientedManifold.empty 2)}
  (e₀ : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ (glue f g).carrier)
  (he₀ : Y.orientation.Preserves (glue f g).orientation e₀)
  {P : BordismB (Y.sum Y) Y}

omit [NeZero n] [T2Space X] in
/-- The fibre over the point of radius `3/4` lies inside, when the directions do. -/
theorem preimage_center_subset {A B : ClosedOrientedManifold 2} {S : BordismB A B}
    (a : S.carrier → Y.carrier) {d : EuclideanSpace ℝ (Fin n)} (hd : ‖d‖ = 1)
    (h : ∀ z, M.proj (M.collar (0, z)) = d → ∃ w, (𝓡∂ 3).IsInteriorPoint w ∧ a w = z) :
    M.proj ⁻¹' {(3 / 4 : ℝ) • d} ⊆ M.cylinderShell a '' shellInterior S := by
  intro x hx
  have hx' : M.proj x = (3 / 4 : ℝ) • d := hx
  have hn : ‖M.proj x‖ = 3 / 4 := by
    rw [hx', norm_smul, hd]
    norm_num
  obtain ⟨z, hz⟩ := M.exists_ray_eq (x := x) (norm_pos_iff.1 (by rw [hn]; norm_num))
  rw [hn] at hz
  have hdz : M.proj (M.collar (0, z)) = d := by
    refine smul_right_injective _ (by norm_num : (3 / 4 : ℝ) ≠ 0) ?_
    show (3 / 4 : ℝ) • M.proj (M.collar (0, z)) = (3 / 4 : ℝ) • d
    rw [← hx', ← hz, ray, boundary, M.proj_lift]
  obtain ⟨w, hw, rfl⟩ := h z hdz
  refine ⟨(⟨2 / 3, by norm_num⟩, w), ⟨by norm_num, hw⟩, ?_⟩
  show M.ray (radius (2 / 3), a w) = x
  rw [show radius (2 / 3) = 3 / 4 by norm_num [radius]]
  exact hz

omit [T2Space X] in
/-- A pair of pants moved to the holed ball. -/
theorem exists_realises_holed (hn : 2 ≤ n) {c : EuclideanSpace ℝ (Fin n)} {s : ℝ} (hs : 0 < s)
    (hc : ‖c‖ + 2 * s ≤ 1) (hcd : 2 * s + 1 / 2 ≤ ‖c‖)
    (hP : M.Realises P (pants n) (Sum.elim (M.boundary (hom (pt (-(1 / 2))) (1 / 4)))
      (M.boundary (hom (pt (1 / 2)) (1 / 4)))) (M.boundary id)) :
    M.Realises P (holed c s) (Sum.elim (M.boundary (hom c s)) (M.boundary (hom 0 (1 / 4))))
        (M.boundary id) ∧
      M.Realises P (holed c s) (Sum.elim (M.boundary (hom 0 (1 / 4))) (M.boundary (hom c s)))
        (M.boundary id) := by
  have h4 : (0 : ℝ) < 1 / 4 := by norm_num
  have hl : ‖(pt (-(1 / 2)) : EuclideanSpace ℝ (Fin n))‖ + 2 * (1 / 4) ≤ 1 := by
    rw [norm_pt]
    norm_num
  have hr : ‖(pt (1 / 2) : EuclideanSpace ℝ (Fin n))‖ + 2 * (1 / 4) ≤ 1 := by
    rw [norm_pt]
    norm_num
  have hlr : 2 * (1 / 4) + 2 * (1 / 4) ≤
      dist (pt (-(1 / 2)) : EuclideanSpace ℝ (Fin n)) (pt (1 / 2)) := by
    rw [dist_pt]
    norm_num
  have h0 : ‖(0 : EuclideanSpace ℝ (Fin n))‖ + 2 * (1 / 4) ≤ 1 := by
    rw [norm_zero]
    norm_num
  have hdist : 2 * s + 2 * (1 / 4) ≤ dist c (0 : EuclideanSpace ℝ (Fin n)) := by
    rw [dist_zero_right]
    linarith
  have move : ∀ (c₁ c₂ : EuclideanSpace ℝ (Fin n)) (s₁ s₂ : ℝ), 0 < s₁ → 0 < s₂ →
      ‖c₁‖ + 2 * s₁ ≤ 1 → ‖c₂‖ + 2 * s₂ ≤ 1 → 2 * s₁ + 2 * s₂ ≤ dist c₁ c₂ →
      M.Realises P (closedBall 0 1 \ (ball c₁ s₁ ∪ ball c₂ s₂))
        (Sum.elim (M.boundary (hom c₁ s₁)) (M.boundary (hom c₂ s₂))) (M.boundary id) := by
    intro c₁ c₂ s₁ s₂ hs₁ hs₂ h₁ h₂ h₁₂
    obtain ⟨h, hh, e₁, e₂⟩ := exists_isMove_two hn h4 h4 hl hr hlr hs₁ hs₂ h₁ h₂ h₁₂
    refine (hP.map_emb hh.isEmb).congr ?_ ?_ ?_
    · rw [pants, hh.image_diff, image_union, image_ball_of_eqOn h4 e₁, image_ball_of_eqOn h4 e₂,
        (isRound_hom c₁ hs₁).image_ball, (isRound_hom c₂ hs₂).image_ball]
    · funext q
      rcases q with q | q
      · exact (M.lift_boundary _ _ q).trans
          (congrFun (M.boundary_congr fun v hv => e₁ v hv.le) q)
      · exact (M.lift_boundary _ _ q).trans
          (congrFun (M.boundary_congr fun v hv => e₂ v hv.le) q)
    · funext q
      exact (M.lift_boundary _ _ q).trans (congrFun (M.boundary_congr fun v hv =>
        hh.2 v fun hm => (mem_ball_zero_iff.1 hm).ne hv) q)
  refine ⟨move c 0 s (1 / 4) hs h4 hc h0 hdist, ?_⟩
  have h := move 0 c (1 / 4) s h4 hs h0 hc (by rw [dist_comm, add_comm]; exact hdist)
  rwa [union_comm] at h

include he₀ in
/-- The identification of the disjoint union of `Y` and `Y` with a gluing of two copies of the
cut `Y`. -/
theorem exists_sum_glue {y : BordismB (ClosedOrientedManifold.empty 2)
      (ClosedOrientedManifold.empty 2)} {eY : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ y.carrier}
    (heY : Y.orientation.Preserves y.orientation eY) :
    (∃ e : (Y.sum Y).carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ (glue y (glue f g)).carrier,
      (Y.sum Y).orientation.Preserves (glue y (glue f g)).orientation e ∧
        (∀ q, e (Sum.inl q) = glueL y (glue f g) (eY q)) ∧
        ∀ q, e (Sum.inr q) = glueR y (glue f g) (e₀ q)) ∧
    ∃ e : (Y.sum Y).carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ (glue (glue f g) y).carrier,
      (Y.sum Y).orientation.Preserves (glue (glue f g) y).orientation e ∧
        (∀ q, e (Sum.inl q) = glueL (glue f g) y (e₀ q)) ∧
        ∀ q, e (Sum.inr q) = glueR (glue f g) y (eY q) := by
  have aux : ∀ {y₁ y₂ : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)}
      (e₁ : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ y₁.carrier) (e₂ : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ y₂.carrier),
      Y.orientation.Preserves y₁.orientation e₁ → Y.orientation.Preserves y₂.orientation e₂ →
      ∃ e : (Y.sum Y).carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ (glue y₁ y₂).carrier,
        (Y.sum Y).orientation.Preserves (glue y₁ y₂).orientation e ∧
          (∀ q, e (Sum.inl q) = glueL y₁ y₂ (e₁ q)) ∧
          ∀ q, e (Sum.inr q) = glueR y₁ y₂ (e₂ q) := by
    intro y₁ y₂ e₁ e₂ h₁ h₂
    refine ⟨(e₁.sumCongrModel e₂).trans (glueSum y₁ y₂), ?_, fun _ => rfl, fun _ => rfl⟩
    obtain ⟨p₁, p₂⟩ := (Manifold.Orientation.preserves_sum_iff _ _ _ _).1 (glueSum_spec y₁ y₂).2.2
    exact (Manifold.Orientation.preserves_sum_iff _ _ _ _).2
      ⟨fun q => Manifold.Orientation.PreservesAt.comp
          (g := fun w => Sum.elim (glueL y₁ y₂) (glueR y₁ y₂) (Sum.inl w)) (p₁ _) (h₁ q)
          (((glueSum_spec y₁ y₂).1.contMDiff.comp ContMDiff.inl).mdifferentiableAt (by simp))
          (e₁.contMDiff.mdifferentiableAt (by simp)),
        fun q => Manifold.Orientation.PreservesAt.comp
          (g := fun w => Sum.elim (glueL y₁ y₂) (glueR y₁ y₂) (Sum.inr w)) (p₂ _) (h₂ q)
          (((glueSum_spec y₁ y₂).1.contMDiff.comp ContMDiff.inr).mdifferentiableAt (by simp))
          (e₂.contMDiff.mdifferentiableAt (by simp))⟩
  exact ⟨aux eY e₀ heY he₀, aux e₀ eY he₀ heY⟩

include he₀ in
/-- **The pair of pants is a puncture of the first piece, whiskered with the second.** -/
theorem exists_puncture_left (hn : 2 ≤ n)
    (hP : M.Realises P (pants n) (Sum.elim (M.boundary (hom (pt (-(1 / 2))) (1 / 4)))
      (M.boundary (hom (pt (1 / 2)) (1 / 4)))) (M.boundary id))
    {d : EuclideanSpace ℝ (Fin n)} (hd : ‖d‖ = 1)
    (hfib : ∀ z, M.proj (M.collar (0, z)) = d → e₀ z ∉ range (glueR f g)) :
    ∃ Q : cell (glue f g) ≫ cell f ⟶ cell f,
      ∃ (V : TwoBordism (glue (glue f g) (glue f g)) (glue f g))
        (e : (Y.sum Y).carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ (glue (glue f g) (glue f g)).carrier),
        (Y.sum Y).orientation.Preserves (glue (glue f g) (glue f g)).orientation e ∧
        (∀ q, e (Sum.inl q) = glueL (glue f g) (glue f g) (e₀ q)) ∧
        (∀ q, e (Sum.inr q) = glueR (glue f g) (glue f g) (e₀ q)) ∧
        (Bicategory.associator (cell (glue f g)) (cell f) (cell g)).inv ≫
            Bicategory.whiskerRight Q (cell g) = TwoBordism.Class.mk V ∧
        HandleCalculus.IsCellOfBordism P V e e₀ := by
  obtain ⟨hglued, hin⟩ : (∀ w, w ∈ f.outCollar '' {p | p.1.1 0 = 0} →
      glueL f g w ∈ range (glueR f g)) ∧
      ∀ w, (𝓡∂ 3).IsInteriorPoint w ↔ w ∉ f.outCollar '' {p | p.1.1 0 = 0} := by
    constructor
    · rintro _ ⟨p, hp, rfl⟩
      refine ⟨g.inCollar (Manifold.halfLineMk 0, p.2),
        ((glueInl_eq_glueInr_iff f g _ _).2 ⟨p.2, ?_, rfl⟩).symm⟩
      exact congrArg f.outCollar (Manifold.eq_halfLineMk_zero_prod hp)
    · intro w
      rw [(𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint]
      show ¬ w ∈ (𝓡∂ 3).boundary f.carrier ↔ _
      rw [f.boundary_eq, image_eq_empty.2 (eq_empty_of_isEmpty _), empty_union]
  set a : f.carrier → Y.carrier := e₀.symm ∘ glueL f g
  have hloc : ∀ w, (𝓡∂ 3).IsInteriorPoint w →
      IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡 3) ∞ a w ∧
        f.orientation.PreservesAt Y.orientation a w := fun w hw => by
    have h1 := isLocalDiffeomorphAt_glueInl f g w ((hin w).1 hw)
    exact ⟨IsLocalDiffeomorphAt.comp _ _ h1 (e₀.symm.isLocalDiffeomorph _),
      Manifold.Orientation.PreservesAt.comp (g := e₀.symm) (he₀.diffeomorph_symm _)
        (preservesAt_glueInl f g w ((hin w).1 hw))
        (e₀.symm.contMDiff.mdifferentiableAt (by simp)) (h1.mdifferentiableAt (by simp))⟩
  have hcen := M.preimage_center_subset a hd fun z hz => by
    rcases glue_cases f g (e₀ z) with ⟨w, hw⟩ | ⟨w, hw⟩
    · refine ⟨w, (hin w).2 fun hm => hfib z hz (hw ▸ hglued w hm), ?_⟩
      show e₀.symm (glueL f g w) = z
      rw [← hw, e₀.symm_apply_apply]
    · exact absurd ⟨w, hw.symm⟩ (hfib z hz)
  have hc : ‖(3 / 4 : ℝ) • d‖ = 3 / 4 := by
    rw [norm_smul, hd]
    norm_num
  obtain ⟨s, hs, hs16, hsub⟩ := M.exists_radius (a := a) (b := e₀.symm) (F := glue f g)
    e₀.symm.contMDiff.continuous e₀.symm.surjective (fun w hw => (hloc w hw).1)
    (c := (3 / 4 : ℝ) • d) (by rw [hc]; norm_num) (by rw [hc]; norm_num) hcen
  have ha : Continuous a :=
    e₀.symm.contMDiff.continuous.comp (continuous_glueInl f g)
  have hai : Injective a := e₀.symm.injective.comp (injective_glueInl f g)
  have hloc' : ∀ w : (glue f g).carrier, (𝓡∂ 3).IsInteriorPoint w →
      IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡 3) ∞ e₀.symm w ∧
        (glue f g).orientation.PreservesAt Y.orientation e₀.symm w := fun w _ =>
    ⟨e₀.symm.isLocalDiffeomorph w, he₀.diffeomorph_symm w⟩
  have hsub' : M.proj ⁻¹' closedBall ((3 / 4 : ℝ) • d) (2 * s) ⊆
      M.cylinderShell e₀.symm '' shellInterior (glue f g) := fun x hx => by
    obtain ⟨u, hu, rfl⟩ := hsub hx
    exact ⟨Prod.map id (glueL f g) u,
      ⟨hu.1, BoundarylessManifold.isInteriorPoint⟩, rfl⟩
  set D := M.roundTube ha hai hloc he₀ hs hsub
  set D' := M.roundTube e₀.symm.contMDiff.continuous e₀.symm.injective hloc' he₀ hs hsub'
  obtain ⟨e, he, hel, her⟩ := (exists_sum_glue e₀ he₀ (y := glue f g) he₀).1
  refine ⟨TwoBordism.Class.mk (D.bordism (TwoBordism.HandleCalculus.SourceSplit.left (glue f g)
      f)), D'.wholeLeft,
    e, he, hel, her, ?_, ?_⟩
  · exact D.whiskerRight_eq D'
      (M.band_roundTube_eq rfl hs hsub hsub' ha hai _ _ hloc hloc' he₀)
      (M.inside_roundTube_eq rfl hs hsub hsub' ha hai _ _ hloc hloc' he₀)
  · exact M.isCellOfBordism_wholeLeft e₀ he₀ (fun p => (M.pulledBand_spec hs hsub' p).2) rfl
      (M.exists_realises_holed hn hs (by rw [hc]; linarith) (by rw [hc]; linarith) hP).1 e hel her

include he₀ in
/-- **The pair of pants is a puncture of the second piece, whiskered with the first.** -/
theorem exists_puncture_right (hn : 2 ≤ n)
    (hP : M.Realises P (pants n) (Sum.elim (M.boundary (hom (pt (-(1 / 2))) (1 / 4)))
      (M.boundary (hom (pt (1 / 2)) (1 / 4)))) (M.boundary id))
    {d : EuclideanSpace ℝ (Fin n)} (hd : ‖d‖ = 1)
    (hfib : ∀ z, M.proj (M.collar (0, z)) = d → e₀ z ∉ range (glueL f g)) :
    ∃ Q : cell g ≫ cell (glue f g) ⟶ cell g,
      ∃ (V : TwoBordism (glue (glue f g) (glue f g)) (glue f g))
        (e : (Y.sum Y).carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ (glue (glue f g) (glue f g)).carrier),
        (Y.sum Y).orientation.Preserves (glue (glue f g) (glue f g)).orientation e ∧
        (∀ q, e (Sum.inl q) = glueL (glue f g) (glue f g) (e₀ q)) ∧
        (∀ q, e (Sum.inr q) = glueR (glue f g) (glue f g) (e₀ q)) ∧
        (Bicategory.associator (cell f) (cell g) (cell (glue f g))).hom ≫
            Bicategory.whiskerLeft (cell f) Q = TwoBordism.Class.mk V ∧
        HandleCalculus.IsCellOfBordism P V e e₀ := by
  obtain ⟨hglued, hin⟩ : (∀ w, w ∈ g.inCollar '' {p | p.1.1 0 = 0} →
      glueR f g w ∈ range (glueL f g)) ∧
      ∀ w, (𝓡∂ 3).IsInteriorPoint w ↔ w ∉ g.inCollar '' {p | p.1.1 0 = 0} := by
    constructor
    · rintro _ ⟨p, hp, rfl⟩
      refine ⟨f.outCollar (Manifold.halfLineMk 0, p.2),
        (glueInl_eq_glueInr_iff f g _ _).2 ⟨p.2, rfl, ?_⟩⟩
      exact congrArg g.inCollar (Manifold.eq_halfLineMk_zero_prod hp)
    · intro w
      rw [(𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint]
      show ¬ w ∈ (𝓡∂ 3).boundary g.carrier ↔ _
      rw [g.boundary_eq, union_comm, image_eq_empty.2 (eq_empty_of_isEmpty _), empty_union]
  set a : g.carrier → Y.carrier := e₀.symm ∘ glueR f g
  have hloc : ∀ w, (𝓡∂ 3).IsInteriorPoint w →
      IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡 3) ∞ a w ∧
        g.orientation.PreservesAt Y.orientation a w := fun w hw => by
    have h1 := isLocalDiffeomorphAt_glueInr f g w ((hin w).1 hw)
    exact ⟨IsLocalDiffeomorphAt.comp _ _ h1 (e₀.symm.isLocalDiffeomorph _),
      Manifold.Orientation.PreservesAt.comp (g := e₀.symm) (he₀.diffeomorph_symm _)
        (preservesAt_glueInr f g w ((hin w).1 hw))
        (e₀.symm.contMDiff.mdifferentiableAt (by simp)) (h1.mdifferentiableAt (by simp))⟩
  have hcen := M.preimage_center_subset a hd fun z hz => by
    rcases glue_cases f g (e₀ z) with ⟨w, hw⟩ | ⟨w, hw⟩
    · exact absurd ⟨w, hw.symm⟩ (hfib z hz)
    · refine ⟨w, (hin w).2 fun hm => hfib z hz (hw ▸ hglued w hm), ?_⟩
      show e₀.symm (glueR f g w) = z
      rw [← hw, e₀.symm_apply_apply]
  have hc : ‖(3 / 4 : ℝ) • d‖ = 3 / 4 := by
    rw [norm_smul, hd]
    norm_num
  obtain ⟨s, hs, hs16, hsub⟩ := M.exists_radius (a := a) (b := e₀.symm) (F := glue f g)
    e₀.symm.contMDiff.continuous e₀.symm.surjective (fun w hw => (hloc w hw).1)
    (c := (3 / 4 : ℝ) • d) (by rw [hc]; norm_num) (by rw [hc]; norm_num) hcen
  have ha : Continuous a :=
    e₀.symm.contMDiff.continuous.comp (continuous_glueInr f g)
  have hai : Injective a := e₀.symm.injective.comp (injective_glueInr f g)
  have hloc' : ∀ w : (glue f g).carrier, (𝓡∂ 3).IsInteriorPoint w →
      IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡 3) ∞ e₀.symm w ∧
        (glue f g).orientation.PreservesAt Y.orientation e₀.symm w := fun w _ =>
    ⟨e₀.symm.isLocalDiffeomorph w, he₀.diffeomorph_symm w⟩
  have hsub' : M.proj ⁻¹' closedBall ((3 / 4 : ℝ) • d) (2 * s) ⊆
      M.cylinderShell e₀.symm '' shellInterior (glue f g) := fun x hx => by
    obtain ⟨u, hu, rfl⟩ := hsub hx
    exact ⟨Prod.map id (glueR f g) u,
      ⟨hu.1, BoundarylessManifold.isInteriorPoint⟩, rfl⟩
  set D := M.roundTube ha hai hloc he₀ hs hsub
  set D' := M.roundTube e₀.symm.contMDiff.continuous e₀.symm.injective hloc' he₀ hs hsub'
  obtain ⟨e, he, hel, her⟩ := (exists_sum_glue e₀ he₀ (y := glue f g) he₀).2
  refine ⟨TwoBordism.Class.mk (D.bordism (TwoBordism.HandleCalculus.SourceSplit.right (glue f g)
      g)),
    D'.wholeRight, e, he, hel, her, ?_, ?_⟩
  · exact D.whiskerLeft_eq D'
      (M.band_roundTube_eq rfl hs hsub hsub' ha hai _ _ hloc hloc' he₀)
      (M.inside_roundTube_eq rfl hs hsub hsub' ha hai _ _ hloc hloc' he₀)
  · exact M.isCellOfBordism_wholeRight e₀ he₀ (fun p => (M.pulledBand_spec hs hsub' p).2) rfl
      (M.exists_realises_holed hn hs (by rw [hc]; linarith) (by rw [hc]; linarith) hP).2 e hel her

end RoundModel

end HandleCalculus.RoundAlgebra

end BordismB
