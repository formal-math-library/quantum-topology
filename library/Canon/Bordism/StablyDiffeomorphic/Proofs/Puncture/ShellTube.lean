/-
Tubes about round spheres in shells.
-/
import Canon.Bordism.StablyDiffeomorphic.Proofs.Puncture.Ray
import Canon.Bordism.StablyDiffeomorphic.Proofs.Puncture.Removed
import Canon.Bordism.StablyDiffeomorphic.Proofs.RoundPieces
import Canon.Bordism.TwoCylinder

/-!
# Tubes about round spheres in shells

A bordism `S` mapped one-to-one to `Y` makes the cylinder over `S` a part of the shell of a round
model.  The part over a small round ball lying inside gives a tube in the cylinder.

## Main definitions

* `BordismB.HandleCalculus.RoundAlgebra.RoundModel.shellInterior S`: the interior of the cylinder
  over `S`.
* `BordismB.HandleCalculus.RoundAlgebra.RoundModel.roundTube`: the tube.

## Main results

* `BordismB.HandleCalculus.RoundAlgebra.RoundModel.exists_radius`: small balls lie inside.
-/

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

namespace HandleCalculus.RoundAlgebra

namespace RoundModel

variable {n : ℕ} {Y : ClosedOrientedManifold 3} {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] {o : Manifold.Orientation I X}
  (M : RoundModel n Y o) {A B : ClosedOrientedManifold 2} {S : BordismB A B}
  {a : S.carrier → Y.carrier}

/-- The interior of the cylinder over `S`. -/
def shellInterior (S : BordismB A B) : Set (TwoBordism.cylinder S).carrier :=
  {w : Icc (0 : ℝ) 1 × S.carrier |
    (0 < (w.1 : ℝ) ∧ (w.1 : ℝ) < 1) ∧ (𝓡∂ 3).IsInteriorPoint w.2}

/-- The interior of the cylinder is open. -/
theorem isOpen_shellInterior : IsOpen (shellInterior S) :=
  ((isOpen_Ioo (a := (0 : ℝ)) (b := 1)).preimage (continuous_subtype_val.comp continuous_fst)).inter
    ((ModelWithCorners.isOpen_interior (I := 𝓡∂ 3) (M := S.carrier) (n := ∞)
      (by simp)).preimage continuous_snd)

/-- The shell, on the carrier of the cylinder over `S`. -/
def cylinderShell (a : S.carrier → Y.carrier) : (TwoBordism.cylinder S).carrier → X :=
  M.shell a

/-- The shell on the cylinder over a continuous map is continuous. -/
theorem continuous_cylinderShell [NeZero n] (ha : Continuous a) :
    Continuous (M.cylinderShell a) :=
  M.continuous_shell ha

/-- The shell on the cylinder over an injective map is injective. -/
theorem injective_cylinderShell (ha : Injective a) : Injective (M.cylinderShell a) :=
  M.injective_shell ha

/-- The points of the interior of the cylinder are interior points. -/
theorem isInteriorPoint_of_mem {w : (TwoBordism.cylinder S).carrier}
    (hw : w ∈ shellInterior S) : ((𝓡∂ 1).prod (𝓡∂ 3)).IsInteriorPoint w := by
  show (w : Icc (0 : ℝ) 1 × S.carrier) ∈
    ((𝓡∂ 1).prod (𝓡∂ 3)).interior (Icc (0 : ℝ) 1 × S.carrier)
  rw [ModelWithCorners.interior_prod]
  exact ⟨Icc_isInteriorPoint_interior hw.1, hw.2⟩

/-- A continuous map's fibre over `c` inside an open set brings a neighbourhood of it inside. -/
theorem exists_closedBall_preimage_subset {p : X → EuclideanSpace ℝ (Fin n)}
    (hp : Continuous p) {c : EuclideanSpace ℝ (Fin n)} {δ : ℝ} (hδ : 0 < δ) {K V : Set X}
    (hK : IsCompact K) (hKc : p ⁻¹' ball c δ ⊆ K) (hV : IsOpen V) (hc : p ⁻¹' {c} ⊆ V) :
    ∃ ε, 0 < ε ∧ p ⁻¹' closedBall c ε ⊆ V := by
  have h : IsOpen ((p '' (K \ V))ᶜ ∩ ball c δ) :=
    ((hK.diff hV).image hp).isClosed.isOpen_compl.inter isOpen_ball
  have hm : c ∈ (p '' (K \ V))ᶜ ∩ ball c δ :=
    ⟨fun ⟨x, hx, e⟩ => hx.2 (hc e), mem_ball_self hδ⟩
  obtain ⟨ε, hε, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (h.mem_nhds hm)
  exact ⟨ε, hε, fun x hx => by_contra fun hxV =>
    (hsub hx).1 ⟨x, ⟨hKc (hsub hx).2, hxV⟩, rfl⟩⟩

variable [NeZero n]

/-- The image of the interior is open. -/
theorem isOpen_image_shellInterior
    (hloc : ∀ w : S.carrier, (𝓡∂ 3).IsInteriorPoint w →
      IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡 3) ∞ a w) :
    IsOpen (M.cylinderShell a '' shellInterior S) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨Φ, hwΦ, hΦ⟩ := (M.isLocalDiffeomorphAt_shell (J := 𝓡∂ 3) (A := S.carrier) (p := w)
    hw.1.1 hw.1.2 (hloc _ hw.2) :
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ 3)) I ∞ (M.cylinderShell a) w)
  refine Filter.mem_of_superset
    ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (Φ.open_source.inter isOpen_shellInterior) inter_subset_left).mem_nhds
        ⟨w, ⟨hwΦ, hw⟩, (hΦ hwΦ).symm⟩) ?_
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨u, hu.2, hΦ hu.1⟩

/-- **Small balls lie in the image of the interior** about a centre whose fibre does. -/
theorem exists_radius {A' B' : ClosedOrientedManifold 2} {F : BordismB A' B'}
    {b : F.carrier → Y.carrier} (hb : Continuous b) (hb' : Surjective b)
    (hloc : ∀ w : S.carrier, (𝓡∂ 3).IsInteriorPoint w →
      IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡 3) ∞ a w)
    {c : EuclideanSpace ℝ (Fin n)} (hc₀ : 1 / 4 < ‖c‖) (hc₁ : ‖c‖ < 1)
    (hc : M.proj ⁻¹' {c} ⊆ M.cylinderShell a '' shellInterior S) :
    ∃ s, 0 < s ∧ s ≤ 1 / 16 ∧
      M.proj ⁻¹' closedBall c (2 * s) ⊆ M.cylinderShell a '' shellInterior S := by
  obtain ⟨ε, hε, hsub⟩ := exists_closedBall_preimage_subset M.continuous_proj
    (δ := min (‖c‖ - 1 / 4) (1 - ‖c‖)) (lt_min (by linarith) (by linarith))
    (K := range (M.shell b)) (isCompact_range (M.continuous_shell hb))
    (fun x hx => by
      rw [M.range_shell hb']
      have h1 := mem_ball.1 (show M.proj x ∈ ball c _ from hx)
      rw [dist_eq_norm] at h1
      have h2 := norm_sub_norm_le c (M.proj x)
      have h3 := norm_sub_norm_le (M.proj x) c
      rw [norm_sub_rev] at h2
      have h4 := min_le_left (‖c‖ - 1 / 4) (1 - ‖c‖)
      have h5 := min_le_right (‖c‖ - 1 / 4) (1 - ‖c‖)
      exact ⟨by linarith, by linarith⟩)
    (M.isOpen_image_shellInterior hloc) hc
  refine ⟨min (ε / 2) (1 / 16), lt_min (by linarith) (by norm_num), min_le_right _ _,
    fun x hx => hsub (closedBall_subset_closedBall ?_ hx)⟩
  linarith [min_le_left (ε / 2) (1 / 16)]

variable (y : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2))
  (e : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ y.carrier)

/-- The band about a round sphere, read on `y`. -/
def sphereBand (c : EuclideanSpace ℝ (Fin n)) (s : ℝ) (p : ℝ × y.carrier) : X :=
  M.lift (hom c s) (M.collar (squash p.1, e.symm p.2))

omit [NeZero n] in
/-- Where a point of the band lies. -/
theorem exists_proj_sphereBand (c : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s)
    (p : ℝ × y.carrier) : dist (M.proj (M.sphereBand y e c s p)) c = s * (1 + squash p.1) := by
  obtain ⟨v, hv, hpv⟩ := M.proj_band (hom c s) (t := squash p.1) (e.symm p.2)
    ((abs_squash_lt _).trans (by norm_num))
  rw [sphereBand, hpv, (isRound_hom c hs).2.1, hv]

omit [NeZero n] in
/-- The band lies in the doubled ball. -/
theorem sphereBand_mem (c : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s) (p : ℝ × y.carrier) :
    M.proj (M.sphereBand y e c s p) ∈ closedBall c (2 * s) := by
  rw [mem_closedBall, M.exists_proj_sphereBand y e c hs p, mul_comm 2 s]
  exact mul_le_mul_of_nonneg_left (by linarith [(abs_lt.1 (abs_squash_lt p.1)).2]) hs.le

omit [NeZero n] in
/-- The band is inside the ball at negative heights. -/
theorem sphereBand_mem_ball_iff (c : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s)
    (p : ℝ × y.carrier) : M.proj (M.sphereBand y e c s p) ∈ ball c s ↔ p.1 < 0 := by
  rw [mem_ball, M.exists_proj_sphereBand y e c hs p, ← not_le, ← not_le (a := 0),
    ← squash_nonneg_iff]
  refine not_congr ⟨fun h => ?_, fun h => le_mul_of_one_le_right hs.le (by linarith)⟩
  nlinarith

variable {y e} {c : EuclideanSpace ℝ (Fin n)} {s : ℝ}

/-- The band pulled back to the cylinder. -/
def pulledBand (hs : 0 < s)
    (hsub : M.proj ⁻¹' closedBall c (2 * s) ⊆ M.cylinderShell a '' shellInterior S)
    (p : ℝ × y.carrier) : (TwoBordism.cylinder S).carrier :=
  (hsub (M.sphereBand_mem y e c hs p)).choose

omit [NeZero n] in
/-- The pulled band lies inside and maps to the band. -/
theorem pulledBand_spec (hs : 0 < s)
    (hsub : M.proj ⁻¹' closedBall c (2 * s) ⊆ M.cylinderShell a '' shellInterior S)
    (p : ℝ × y.carrier) : M.pulledBand (e := e) hs hsub p ∈ shellInterior S ∧
      M.cylinderShell a (M.pulledBand (e := e) hs hsub p) = M.sphereBand y e c s p :=
  (hsub (M.sphereBand_mem y e c hs p)).choose_spec

omit [NeZero n] in
/-- The band about a positive sphere is a local diffeomorphism preserving orientation. -/
theorem sphereBand_spec (he : Y.orientation.Preserves y.orientation e) (hs : 0 < s)
    (p : ℝ × y.carrier) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) I ∞ (M.sphereBand y e c s) p ∧
      (Manifold.lineOrientation.prod y.orientation).PreservesAt o (M.sphereBand y e c s) p := by
  have hb := M.band_pos (isEmb_hom c hs)
  refine ⟨IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.prodMap (f := (id : ℝ → ℝ))
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph p.1) (e.symm.isLocalDiffeomorph p.2))
      (hb.1 _), ?_⟩
  exact Manifold.Orientation.PreservesAt.comp (f := Prod.map id e.symm) (hb.2.2 _)
    (Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ _)
      (he.diffeomorph_symm p.2)
      mdifferentiableAt_id (e.symm.contMDiff.mdifferentiableAt (by simp)))
    ((hb.1 _).mdifferentiableAt (by simp))
    (mdifferentiableAt_id.prodMap (e.symm.contMDiff.mdifferentiableAt (by simp)))

/-- The shell on the interior of the cylinder. -/
theorem shell_spec
    (hloc : ∀ w : S.carrier, (𝓡∂ 3).IsInteriorPoint w →
      IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡 3) ∞ a w ∧
        S.orientation.PreservesAt Y.orientation a w)
    {w : (TwoBordism.cylinder S).carrier} (hw : w ∈ shellInterior S) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ 3)) I ∞ (M.cylinderShell a) w ∧
      (TwoBordism.cylinder S).orientation.PreservesAt o (M.cylinderShell a) w :=
  ⟨M.isLocalDiffeomorphAt_shell hw.1.1 hw.1.2 (hloc _ hw.2).1,
    M.preservesAt_shell ((hloc _ hw.2).1.mdifferentiableAt (by simp)) (hloc _ hw.2).2⟩

/-- The pulled band is a local diffeomorphism preserving orientation. -/
theorem pulledBand_diffeo (ha : Injective a)
    (hloc : ∀ w : S.carrier, (𝓡∂ 3).IsInteriorPoint w →
      IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡 3) ∞ a w ∧
        S.orientation.PreservesAt Y.orientation a w)
    (he : Y.orientation.Preserves y.orientation e) (hs : 0 < s)
    (hsub : M.proj ⁻¹' closedBall c (2 * s) ⊆ M.cylinderShell a '' shellInterior S)
    (p : ℝ × y.carrier) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) ((𝓡∂ 1).prod (𝓡∂ 3)) ∞
        (M.pulledBand (e := e) hs hsub) p ∧
      (Manifold.lineOrientation.prod y.orientation).PreservesAt
        (TwoBordism.cylinder S).orientation (M.pulledBand (e := e) hs hsub) p := by
  obtain ⟨hd, ho⟩ := M.shell_spec hloc (M.pulledBand_spec (e := e) hs hsub p).1
  have hcomp : M.cylinderShell a ∘ M.pulledBand (e := e) hs hsub = M.sphereBand y e c s :=
    funext fun q => (M.pulledBand_spec hs hsub q).2
  have hl : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) ((𝓡∂ 1).prod (𝓡∂ 3)) ∞
      (M.pulledBand (e := e) hs hsub) p :=
    Manifold.isLocalDiffeomorphAt_of_comp_left (j := M.cylinderShell a) (M.injective_cylinderShell ha)
      hd
      (by rw [hcomp]; exact (M.sphereBand_spec he hs p).1)
  exact ⟨hl, Manifold.Orientation.PreservesAt.of_comp_left (g := M.cylinderShell a) ho
    (by rw [hcomp]; exact (M.sphereBand_spec he hs p).2) (hd.mdifferentiableAt (by simp))
    (hl.mdifferentiableAt (by simp))⟩

/-- **The tube of a round ball inside the shell.** -/
def roundTube (ha : Continuous a) (ha' : Injective a)
    (hloc : ∀ w : S.carrier, (𝓡∂ 3).IsInteriorPoint w →
      IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡 3) ∞ a w ∧
        S.orientation.PreservesAt Y.orientation a w)
    (he : Y.orientation.Preserves y.orientation e) (hs : 0 < s)
    (hsub : M.proj ⁻¹' closedBall c (2 * s) ⊆ M.cylinderShell a '' shellInterior S) :
    TwoBordism.HandleCalculus.Tube (TwoBordism.cylinder S) y where
  band := M.pulledBand (e := e) hs hsub
  inside := M.cylinderShell a ⁻¹' (M.proj ⁻¹' ball c s)
  isLocalDiffeomorph_band p := (M.pulledBand_diffeo ha' hloc he hs hsub p).1
  injective_band p q h := by
    have h1 := congrArg (M.cylinderShell a) h
    rw [(M.pulledBand_spec hs hsub p).2, (M.pulledBand_spec hs hsub q).2] at h1
    have h2 : ((p.1, e.symm p.2) : ℝ × Y.carrier) = (q.1, e.symm q.2) :=
      (M.band_pos (isEmb_hom c hs)).2.1 h1
    exact Prod.ext (Prod.ext_iff.1 h2).1 (e.symm.injective (Prod.ext_iff.1 h2).2)
  preserves_band q :=
    ((M.pulledBand_diffeo ha' hloc he hs hsub _).2).halfCollar
      ((M.pulledBand_diffeo ha' hloc he hs hsub _).1.mdifferentiableAt (by simp))
  isOpen_inside := (isOpen_ball.preimage M.continuous_proj).preimage (M.continuous_cylinderShell ha)
  band_mem_inside p := by
    show M.proj (M.cylinderShell a (M.pulledBand hs hsub p)) ∈ ball c s ↔ _
    rw [(M.pulledBand_spec hs hsub p).2]
    exact M.sphereBand_mem_ball_iff y e c hs p
  closure_inside w hw := by
    have h1 : M.proj (M.cylinderShell a w) ∈ closedBall c s :=
      closure_minimal (t := M.cylinderShell a ⁻¹' (M.proj ⁻¹' closedBall c s))
        (fun x hx => ball_subset_closedBall (hx :))
        (((isClosed_closedBall).preimage M.continuous_proj).preimage
          (M.continuous_cylinderShell ha)) hw
    rcases (mem_closedBall.1 h1).lt_or_eq with h | h
    · exact Or.inl h
    · right
      have hx : M.cylinderShell a w ∈ range (M.boundary (hom c s)) := by
        rw [M.range_boundary_round (isRound_hom c hs) (isEmb_hom c hs).2.1]
        exact h
      obtain ⟨z, hz⟩ := hx
      refine ⟨(0, e z), rfl, M.injective_cylinderShell ha' ?_⟩
      rw [(M.pulledBand_spec hs hsub _).2, ← hz, sphereBand, e.symm_apply_apply,
        show squash 0 = 0 by simp [squash]]
      rfl
  isInteriorPoint w hw := by
    have h1 : M.proj (M.cylinderShell a w) ∈ closedBall c (2 * s) := by
      refine closure_minimal (t := M.cylinderShell a ⁻¹' (M.proj ⁻¹' closedBall c (2 * s))) ?_
        (((isClosed_closedBall).preimage M.continuous_proj).preimage
          (M.continuous_cylinderShell ha)) hw
      rintro u (hu | ⟨p, rfl⟩)
      · exact closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hu)
      · show M.proj (M.cylinderShell a (M.pulledBand hs hsub p)) ∈ closedBall c (2 * s)
        rw [(M.pulledBand_spec hs hsub p).2]
        exact M.sphereBand_mem y e c hs p
    obtain ⟨u, hu, heq⟩ := hsub h1
    exact M.injective_cylinderShell ha' heq ▸ isInteriorPoint_of_mem hu

end RoundModel

end HandleCalculus.RoundAlgebra

end BordismB
