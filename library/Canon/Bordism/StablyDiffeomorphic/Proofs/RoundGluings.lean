/-
Filling the legs of the round pair of pants, thick shells, and the inverted pair of pants.
-/
import Canon.Bordism.StablyDiffeomorphic.Proofs.RoundPieces
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-!
# The pair of pants of a round model and its reverse

The pair of pants is the closed unit ball less two round balls.  Bordisms placed in its legs
compose with it to a ball less smaller sets, and an inversion shows that its reverse is a ball
less two round balls too, the incoming end about one of them and the second outgoing end, read
through a mirror, about the other.

## Main definitions

* `BordismB.HandleCalculus.RoundAlgebra.pants n`: the closed unit ball less two round balls.

## Main results

* `BordismB.HandleCalculus.RoundAlgebra.RoundModel.exists_comp_legs`: filling the legs.
* `BordismB.HandleCalculus.RoundAlgebra.RoundModel.realises_reverse_pants`: the inverted model.
-/

open Set Filter Topology Function Metric EuclideanGeometry
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

namespace HandleCalculus.RoundAlgebra

variable {n : ℕ} [NeZero n]

/-- The closed unit ball less the open balls of radius `1 / 4` about `-1 / 2` and `1 / 2` on the
first axis. -/
def pants (n : ℕ) [NeZero n] : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.closedBall 0 1 \ (Metric.ball (pt (-(1 / 2))) (1 / 4) ∪ Metric.ball (pt (1 / 2)) (1 / 4))

omit [NeZero n] in
/-- A move carries the unit ball less a set to the unit ball less the image. -/
theorem IsMove.image_diff {h : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ EuclideanSpace ℝ (Fin n)}
    (hh : IsMove h) (A : Set (EuclideanSpace ℝ (Fin n))) :
    h '' (Metric.closedBall 0 1 \ A) = Metric.closedBall 0 1 \ h '' A := by
  have hi : Injective (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := h.injective
  rw [image_sdiff hi, hh.image_closedBall]

omit [NeZero n] in
/-- A map known on a round ball carries it to the image of the known map. -/
theorem image_ball_of_eqOn {f γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n)} {s : ℝ} (hs : 0 < s)
    (h : ∀ v, ‖v‖ ≤ 1 → f (hom c s v) = γ v) :
    f '' Metric.ball c s = γ '' Metric.ball 0 1 := by
  rw [← (isRound_hom c hs).image_ball, image_image]
  exact image_congr fun v hv => h v (mem_ball_zero_iff.1 hv).le

/-- The mirrored homothety on a round ball. -/
theorem image_ball_mirror (c : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s) :
    mirror c s '' Metric.ball 0 1 = Metric.ball c s :=
  (isRound_mirror c hs).image_ball

/-- The mirror is an involution. -/
theorem flipAxis_flipAxis (v : EuclideanSpace ℝ (Fin n)) : flipAxis (flipAxis v) = v :=
  Submodule.reflection_reflection _ v

omit [NeZero n] in
/-- A homothety after a dilation. -/
theorem hom_comp_smul (c : EuclideanSpace ℝ (Fin n)) (s t : ℝ) :
    hom c s ∘ (fun v => t • v) = hom c (s * t) := by
  funext v
  simp [hom, smul_smul]

/-- A mirrored homothety after a dilation. -/
theorem mirror_comp_smul (c : EuclideanSpace ℝ (Fin n)) (s t : ℝ) :
    mirror c s ∘ (fun v => t • v) = mirror c (s * t) := by
  funext v
  simp [mirror, smul_smul]

omit [NeZero n] in
/-- Composites of homotheties. -/
theorem hom_comp_hom (c d : EuclideanSpace ℝ (Fin n)) (s t : ℝ) :
    hom c s ∘ hom d t = hom (c + s • d) (s * t) := by
  funext v
  simp [hom, smul_smul, add_assoc]

/-- A homothety after a mirrored one. -/
theorem hom_comp_mirror (c d : EuclideanSpace ℝ (Fin n)) (s t : ℝ) :
    hom c s ∘ mirror d t = mirror (c + s • d) (s * t) := by
  funext v
  simp [hom, mirror, smul_smul, add_assoc]

omit [NeZero n] in
/-- A round ball inside another misses a far one. -/
theorem lt_dist_of_dist_le {x c d : EuclideanSpace ℝ (Fin n)} {r s D : ℝ} (h : D ≤ dist c d)
    (hx : dist x c ≤ r) (hrs : r + s < D) : s < dist x d := by
  linarith [dist_triangle c x d, dist_comm c x]

omit [NeZero n] in
/-- A point near a centre stays in the unit ball. -/
theorem mem_closedBall_of_dist {x c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hx : dist x c ≤ r)
    (h : ‖c‖ + r ≤ 1) : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  Metric.closedBall_subset_closedBall' (by rw [dist_zero_right]; linarith) (mem_closedBall.2 hx)

variable {m : ℕ} {Y : ClosedOrientedManifold m} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold I 1 X] {o : Manifold.Orientation I X}

namespace RoundModel

variable (M : RoundModel n Y o)

omit [NeZero n]

/-- The band about a round ball, inside first. -/
def posBand (γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (p : ℝ × Y.carrier) : X :=
  M.lift γ (M.collar (squash p.1, p.2))

/-- The band about a round ball, outside first. -/
def negBand (γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (p : ℝ × Y.carrier) : X :=
  M.lift γ (M.collar (-squash p.1, p.2))

/-- The middle of the band. -/
theorem posBand_zero (γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (y : Y.carrier) :
    M.posBand γ (0, y) = M.boundary γ y := by
  simp [posBand, boundary, squash]

/-- The middle of the band. -/
theorem negBand_zero (γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (y : Y.carrier) :
    M.negBand γ (0, y) = M.boundary γ y := by
  simp [negBand, boundary, squash]

/-- Where a band lies. -/
theorem dist_posBand {γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n)} {s : ℝ} (hγ : IsRound γ c s) (p : ℝ × Y.carrier) :
    ∃ q : ℝ, |q| < 1 / 4 ∧ (q ≤ 0 ↔ p.1 ≤ 0) ∧ (0 ≤ q ↔ 0 ≤ p.1) ∧
      dist (M.proj (M.posBand γ p)) c = s * (1 + q) :=
  ⟨squash p.1, abs_squash_lt _, squash_nonpos_iff, squash_nonneg_iff,
    M.dist_proj_band hγ p.2 ((abs_squash_lt _).trans (by norm_num))⟩

/-- Where a band lies. -/
theorem dist_negBand {γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n)} {s : ℝ} (hγ : IsRound γ c s) (p : ℝ × Y.carrier) :
    ∃ q : ℝ, |q| < 1 / 4 ∧ (q ≤ 0 ↔ 0 ≤ p.1) ∧ (0 ≤ q ↔ p.1 ≤ 0) ∧
      dist (M.proj (M.negBand γ p)) c = s * (1 + q) :=
  ⟨-squash p.1, (abs_neg _).trans_lt (abs_squash_lt _), neg_nonpos.trans squash_nonneg_iff,
    neg_nonneg.trans squash_nonpos_iff,
    M.dist_proj_band hγ p.2 (((abs_neg _).trans_lt (abs_squash_lt _)).trans (by norm_num))⟩

variable [NeZero n] [T2Space X] [BoundarylessManifold I X]

/-- **Filling the legs of the pair of pants.** -/
theorem exists_comp_legs {P : BordismB (Y.sum Y) Y}
    (hP : M.Realises P (pants n) (Sum.elim (M.boundary (hom (pt (-(1 / 2))) (1 / 4)))
      (M.boundary (hom (pt (1 / 2)) (1 / 4)))) (M.boundary id))
    {A B : ClosedOrientedManifold m} {W₁ : BordismB A Y} {W₂ : BordismB B Y}
    {a : A.carrier → X} {b : B.carrier → X} {H₁ H₂ : Set (EuclideanSpace ℝ (Fin n))}
    (h₁ : M.Realises W₁ (Metric.closedBall (pt (-(1 / 2))) (1 / 4) \ H₁) a
      (M.boundary (hom (pt (-(1 / 2))) (1 / 4))))
    (h₂ : M.Realises W₂ (Metric.closedBall (pt (1 / 2)) (1 / 4) \ H₂) b
      (M.boundary (hom (pt (1 / 2)) (1 / 4))))
    (hH₁ : H₁ ⊆ Metric.closedBall (pt (-(1 / 2))) (3 / 16))
    (hH₂ : H₂ ⊆ Metric.closedBall (pt (1 / 2)) (3 / 16)) :
    ∃ U : BordismB (A.sum B) Y, (Hom.mk (W₁.sum W₂)).comp (Hom.mk P) = Hom.mk U ∧
      M.Realises U (Metric.closedBall 0 1 \ (H₁ ∪ H₂)) (Sum.elim a b) (M.boundary id) := by
  set cL : EuclideanSpace ℝ (Fin n) := pt (-(1 / 2)) with hcL
  set cR : EuclideanSpace ℝ (Fin n) := pt (1 / 2) with hcR
  have hq : (0 : ℝ) < 1 / 4 := by norm_num
  have hL := isRound_hom cL hq
  have hR := isRound_hom cR hq
  have hD : (1 : ℝ) ≤ dist cL cR := by rw [hcL, hcR, dist_pt]; norm_num
  have hD' : (1 : ℝ) ≤ dist cR cL := by rwa [dist_comm]
  have hnL : ‖cL‖ = 1 / 2 := by rw [hcL, norm_pt]; norm_num
  have hnR : ‖cR‖ = 1 / 2 := by rw [hcR, norm_pt]; norm_num
  have far : ∀ {c d : EuclideanSpace ℝ (Fin n)}, 1 ≤ dist c d → ∀ {x}, dist x c ≤ 5 / 16 →
      5 / 16 < dist x d := fun h x hx => lt_dist_of_dist_le h hx (by norm_num)
  have hLp : ∀ p : ℝ × Y.carrier, M.proj (M.posBand (hom cL (1 / 4)) p) ∈
      Metric.ball cL (5 / 16) := fun p => by
    obtain ⟨q, hq', -, -, hd⟩ := M.dist_posBand hL p
    rw [mem_ball, hd]
    linarith [(abs_lt.1 hq').2]
  have hRp : ∀ p : ℝ × Y.carrier, M.proj (M.posBand (hom cR (1 / 4)) p) ∈
      Metric.ball cR (5 / 16) := fun p => by
    obtain ⟨q, hq', -, -, hd⟩ := M.dist_posBand hR p
    rw [mem_ball, hd]
    linarith [(abs_lt.1 hq').2]
  have hband := IsBand.sum (M.band_pos (isEmb_hom cL hq)) (M.band_pos (isEmb_hom cR hq))
    (by
      rw [Set.disjoint_left]
      rintro _ ⟨p, rfl⟩ ⟨p', e⟩
      have h1 := mem_ball.1 (hLp p)
      have h2 := far hD h1.le
      have h3 := mem_ball.1 (hRp p')
      simp only [posBand] at h2 h3
      dsimp only at e
      rw [e] at h3
      linarith)
  have hS : Disjoint (Metric.closedBall cL (1 / 4) \ H₁) (Metric.closedBall cR (1 / 4) \ H₂) :=
    (Set.disjoint_left.2 fun x hx hx' => by
      have := far hD (x := x) (by linarith [mem_closedBall.1 hx.1])
      linarith [mem_closedBall.1 hx'.1])
  obtain ⟨U, hU, hUr⟩ := (h₁.sum h₂ hS).comp hP hband
    (fun y => by rcases y with y | y <;> exact M.posBand_zero _ y)
    (by
      rintro ⟨t, y | y⟩
      · show M.proj (M.posBand (hom cL (1 / 4)) (t, y)) ∈ _ ↔ t ≤ 0
        obtain ⟨q, hq', hle, -, hd⟩ := M.dist_posBand hL (t, y)
        set x := M.proj (M.posBand (hom cL (1 / 4)) (t, y))
        have hx := far hD (x := x) (by linarith [(abs_lt.1 hq').2])
        constructor
        · rintro (h | h)
          · exact hle.1 (by linarith [mem_closedBall.1 h.1])
          · linarith [mem_closedBall.1 h.1]
        · intro ht
          refine Or.inl ⟨mem_closedBall.2 (by linarith [hle.2 ht]), fun h => ?_⟩
          linarith [mem_closedBall.1 (hH₁ h), (abs_lt.1 hq').1]
      · show M.proj (M.posBand (hom cR (1 / 4)) (t, y)) ∈ _ ↔ t ≤ 0
        obtain ⟨q, hq', hle, -, hd⟩ := M.dist_posBand hR (t, y)
        set x := M.proj (M.posBand (hom cR (1 / 4)) (t, y))
        have hx := far hD' (x := x) (by linarith [(abs_lt.1 hq').2])
        constructor
        · rintro (h | h)
          · linarith [mem_closedBall.1 h.1]
          · exact hle.1 (by linarith [mem_closedBall.1 h.1])
        · intro ht
          refine Or.inr ⟨mem_closedBall.2 (by linarith [hle.2 ht]), fun h => ?_⟩
          linarith [mem_closedBall.1 (hH₂ h), (abs_lt.1 hq').1])
    (by
      rintro ⟨t, y | y⟩
      · show M.proj (M.posBand (hom cL (1 / 4)) (t, y)) ∈ _ ↔ 0 ≤ t
        obtain ⟨q, hq', -, hge, hd⟩ := M.dist_posBand hL (t, y)
        set x := M.proj (M.posBand (hom cL (1 / 4)) (t, y))
        have hx := far hD (x := x) (by linarith [(abs_lt.1 hq').2])
        constructor
        · intro h
          refine hge.1 ?_
          by_contra hc
          exact h.2 (Or.inl (mem_ball.2 (by linarith)))
        · intro ht
          refine ⟨mem_closedBall_of_dist (c := cL) (r := 5 / 16) (by linarith [(abs_lt.1 hq').2])
            (by linarith [hnL]), ?_⟩
          rintro (h | h)
          · linarith [mem_ball.1 h, hge.2 ht]
          · linarith [mem_ball.1 h]
      · show M.proj (M.posBand (hom cR (1 / 4)) (t, y)) ∈ _ ↔ 0 ≤ t
        obtain ⟨q, hq', -, hge, hd⟩ := M.dist_posBand hR (t, y)
        set x := M.proj (M.posBand (hom cR (1 / 4)) (t, y))
        have hx := far hD' (x := x) (by linarith [(abs_lt.1 hq').2])
        constructor
        · intro h
          refine hge.1 ?_
          by_contra hc
          exact h.2 (Or.inr (mem_ball.2 (by linarith)))
        · intro ht
          refine ⟨mem_closedBall_of_dist (c := cR) (r := 5 / 16) (by linarith [(abs_lt.1 hq').2])
            (by linarith [hnR]), ?_⟩
          rintro (h | h)
          · linarith [mem_ball.1 h]
          · linarith [mem_ball.1 h, hge.2 ht])
    (by
      rintro x ⟨(h | h), hp⟩
      · have hs : M.proj x ∈ Metric.sphere cL (1 / 4) := Metric.mem_sphere.2
          (le_antisymm (mem_closedBall.1 h.1) (not_lt.1 fun hc => hp.2 (Or.inl (mem_ball.2 hc))))
        obtain ⟨y, hy⟩ : x ∈ range (M.boundary (hom cL (1 / 4))) := by
          rw [M.range_boundary_round hL (isEmb_hom cL hq).2.1]
          exact hs
        exact ⟨Sum.inl y, hy⟩
      · have hs : M.proj x ∈ Metric.sphere cR (1 / 4) := Metric.mem_sphere.2
          (le_antisymm (mem_closedBall.1 h.1) (not_lt.1 fun hc => hp.2 (Or.inr (mem_ball.2 hc))))
        obtain ⟨y, hy⟩ : x ∈ range (M.boundary (hom cR (1 / 4))) := by
          rw [M.range_boundary_round hR (isEmb_hom cR hq).2.1]
          exact hs
        exact ⟨Sum.inr y, hy⟩)
  refine ⟨U, hU, hUr.congr ?_ rfl rfl⟩
  ext x
  constructor
  · rintro ((⟨hx, hn⟩ | ⟨hx, hn⟩) | hx)
    · refine ⟨mem_closedBall_of_dist (mem_closedBall.1 hx) (by linarith [hnL]), ?_⟩
      rintro (h | h)
      · exact hn h
      · linarith [far hD (x := x) (by linarith [mem_closedBall.1 hx]), mem_closedBall.1 (hH₂ h)]
    · refine ⟨mem_closedBall_of_dist (mem_closedBall.1 hx) (by linarith [hnR]), ?_⟩
      rintro (h | h)
      · linarith [far hD' (x := x) (by linarith [mem_closedBall.1 hx]), mem_closedBall.1 (hH₁ h)]
      · exact hn h
    · refine ⟨hx.1, ?_⟩
      rintro (h | h)
      · exact hx.2 (Or.inl (mem_ball.2 (by linarith [mem_closedBall.1 (hH₁ h)])))
      · exact hx.2 (Or.inr (mem_ball.2 (by linarith [mem_closedBall.1 (hH₂ h)])))
  · rintro ⟨hx, hn⟩
    by_cases h1 : x ∈ Metric.ball cL (1 / 4)
    · exact Or.inl (Or.inl ⟨ball_subset_closedBall h1, fun h => hn (Or.inl h)⟩)
    by_cases h2 : x ∈ Metric.ball cR (1 / 4)
    · exact Or.inl (Or.inr ⟨ball_subset_closedBall h2, fun h => hn (Or.inr h)⟩)
    exact Or.inr ⟨hx, fun h => h.elim h1 h2⟩

omit [NeZero n] [T2Space X] [BoundarylessManifold I X] in
/-- The inversion in the sphere of radius `1 / 4` exchanges radius `r` and `1 / (16 r)`. -/
theorem norm_inversion (x : EuclideanSpace ℝ (Fin n)) :
    ‖inversion (0 : EuclideanSpace ℝ (Fin n)) (1 / 4) x‖ = 1 / (16 * ‖x‖) := by
  rw [← dist_zero_right, dist_inversion_center, dist_zero_right]
  ring

omit [NeZero n] [T2Space X] [BoundarylessManifold I X] in
/-- The inversion in the sphere of radius `1 / 4` reverses orientation off the origin. -/
theorem inversion_spec {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (inversion (0 : EuclideanSpace ℝ (Fin n)) (1 / 4)) x ∧
      (Manifold.Orientation.euclidean n).PreservesAt (-Manifold.Orientation.euclidean n)
        (inversion (0 : EuclideanSpace ℝ (Fin n)) (1 / 4)) x := by
  have hR : (1 / 4 : ℝ) ≠ 0 := by norm_num
  have hne : ∀ {x : EuclideanSpace ℝ (Fin n)}, x ∈ ({0}ᶜ : Set _) →
      inversion 0 (1 / 4) x ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) :=
    fun hx e => hx ((inversion_eq_center hR).1 e)
  have hs : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (inversion 0 (1 / 4))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := fun x hx =>
    (contDiffAt_const.inversion contDiffAt_const contDiffAt_id hx).contMDiffAt.contMDiffWithinAt
  refine ⟨⟨{ toFun := inversion 0 (1 / 4)
             invFun := inversion 0 (1 / 4)
             source := {0}ᶜ
             target := {0}ᶜ
             map_source' := fun _ => hne
             map_target' := fun _ => hne
             left_inv' := fun x _ => inversion_inversion 0 hR x
             right_inv' := fun x _ => inversion_inversion 0 hR x
             open_source := isOpen_compl_singleton
             open_target := isOpen_compl_singleton
             contMDiffOn_toFun := hs
             contMDiffOn_invFun := hs }, hx, fun _ _ => rfl⟩, ?_⟩
  have e : (inversion 0 (1 / 4) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      hom 0 (1 / 16) ∘ inversion 0 1 := by
    funext v
    simp [inversion, hom, smul_smul, div_pow]
    ring_nf
  rw [e]
  exact Manifold.Orientation.PreservesAt.comp
    ((isEmb_hom (0 : EuclideanSpace ℝ (Fin n)) (by norm_num : (0 : ℝ) < 1 / 16)).2.2 _).neg
    (Manifold.Orientation.preservesAt_neg_inversion _ hx)
    (((isEmb_hom (0 : EuclideanSpace ℝ (Fin n))
      (by norm_num : (0 : ℝ) < 1 / 16)).1 _).mdifferentiableAt (by simp))
    (Manifold.mdifferentiableAt_inversion hx)

omit [NeZero n] [T2Space X] [BoundarylessManifold I X] in
/-- A move fixes the outer boundary. -/
theorem boundary_comp_isMove {h : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ EuclideanSpace ℝ (Fin n)}
    (hh : IsMove h) : M.lift h ∘ M.boundary id = M.boundary id := by
  funext y
  rw [comp_apply, M.lift_boundary]
  refine congrFun (M.boundary_congr fun v hv => hh.2 v fun hc => ?_) y
  rw [mem_ball_zero_iff, hv] at hc
  exact lt_irrefl _ hc

omit [NeZero n] [T2Space X] [BoundarylessManifold I X] in
/-- A map carries a parametrisation of a disjoint union to the parametrisation by the parts. -/
theorem lift_comp_elim {A B : ClosedOrientedManifold m}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (a : A.carrier → X)
    (b : B.carrier → X) :
    M.lift f ∘ (Sum.elim a b : (A.sum B).carrier → X) =
      (Sum.elim (M.lift f ∘ a) (M.lift f ∘ b) : (A.sum B).carrier → X) :=
  funext fun x => by rcases x with x | x <;> rfl

omit [NeZero n] [T2Space X] [BoundarylessManifold I X] in
/-- A map carries a parametrisation to that of the composite. -/
theorem lift_comp_boundary {f γ γ' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : ∀ v, ‖v‖ = 1 → f (γ v) = γ' v) : M.lift f ∘ M.boundary γ = M.boundary γ' :=
  funext fun y => (M.lift_boundary f γ y).trans (congrFun (M.boundary_congr h) y)

omit [T2Space X] [BoundarylessManifold I X] in
/-- **The inverted model of the pair of pants.**  For any two far apart round balls in the unit
ball, the reversed pair of pants is the unit ball less them, the incoming end about the first and
the second outgoing end, mirrored, about the second. -/
theorem realises_reverse_pants (hn : 2 ≤ n) {P : BordismB (Y.sum Y) Y}
    (hP : M.Realises P (pants n) (Sum.elim (M.boundary (hom (pt (-(1 / 2))) (1 / 4)))
      (M.boundary (hom (pt (1 / 2)) (1 / 4)))) (M.boundary id))
    {a c : EuclideanSpace ℝ (Fin n)} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (ha : ‖a‖ + 2 * s ≤ 1) (hc : ‖c‖ + 2 * t ≤ 1) (hd : 2 * s + 2 * t ≤ dist a c) :
    M.Realises P.reverse (Metric.closedBall 0 1 \ (Metric.ball a s ∪ Metric.ball c t))
      (M.boundary (hom a s)) (Sum.elim (M.boundary id) (M.boundary (mirror c t))) := by
  set z : EuclideanSpace ℝ (Fin n) := pt (1 / 4) with hz
  have h16 : (0 : ℝ) < 1 / 16 := by norm_num
  have hnz : ‖z‖ = 1 / 4 := by rw [hz, norm_pt]; norm_num
  have hd0 : dist (0 : EuclideanSpace ℝ (Fin n)) z = 1 / 4 := by rw [dist_zero_left, hnz]
  -- the first move
  obtain ⟨h, hh, hh₁, hh₂⟩ := exists_isMove_two hn (c₁ := pt (-(1 / 2))) (c₂ := pt (1 / 2))
    (d₁ := (0 : EuclideanSpace ℝ (Fin n))) (d₂ := z) (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (0 : ℝ) < 1 / 4) (by rw [norm_pt]; norm_num) (by rw [norm_pt]; norm_num)
    (by rw [dist_pt]; norm_num) h16 h16 (by rw [norm_zero]; norm_num) (by rw [hnz]; norm_num)
    (by rw [hd0]; norm_num)
  have hP₀ := hP.map_emb hh.isEmb
  rw [pants, hh.image_diff, image_union, image_ball_of_eqOn (by norm_num) hh₁,
    image_ball_of_eqOn (by norm_num) hh₂, (isRound_hom _ h16).image_ball,
    (isRound_hom _ h16).image_ball, boundary_comp_isMove M hh] at hP₀
  replace hP₀ := hP₀.congr rfl ((M.lift_comp_elim (A := Y) (B := Y) h _ _).trans
    (congrArg₂ Sum.elim (M.lift_comp_boundary fun v hv => hh₁ v hv.le)
      (M.lift_comp_boundary fun v hv => hh₂ v hv.le))) rfl
  -- the inversion
  set J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := inversion 0 (1 / 4) with hJ
  have hR : (1 / 4 : ℝ) ≠ 0 := by norm_num
  have hJJ : ∀ x, J (J x) = x := fun x => inversion_inversion 0 hR x
  have hPJ := hP₀.map_neg (f := J) (U := {0}ᶜ) isOpen_compl_singleton
    (fun x hx h0 => hx.2 (Or.inl (by
      rw [h0]
      exact mem_ball_self h16)))
    (fun x _ y _ e => by rw [← hJJ x, e, hJJ y]) fun v hv => inversion_spec hv
  have hJ1 : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 → J v = hom 0 (1 / 16) v := fun v hv => by
    simp [hJ, inversion, hom, hv]
    norm_num
  replace hPJ := hPJ.congr rfl (M.lift_comp_boundary hJ1)
    ((M.lift_comp_elim (A := Y) (B := Y) J _ _).trans (congrArg₂ Sum.elim
      (M.lift_comp_boundary (γ' := id) (fun v hv => by rw [← hJ1 v hv, hJJ]; rfl)) rfl))
  -- the second hole as a positive ball
  obtain ⟨B, hB, hBr, hBe⟩ := exists_ball_round hn z h16
  have hBn : ∀ v, 1 / 8 < ‖B v‖ ∧ ‖B v‖ < 3 / 8 := fun v => by
    have h1 := mem_ball.1 (hBr (mem_range_self v))
    rw [dist_eq_norm] at h1
    have h2 := norm_sub_norm_le z (B v)
    have h3 := norm_sub_norm_le (B v) z
    rw [norm_sub_rev z (B v)] at h2
    constructor <;> linarith [hnz]
  have hB0 : ∀ v, B v ≠ 0 := fun v e => by
    have h1 := (hBn v).1
    rw [e, norm_zero] at h1
    linarith
  set b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun v => J (B (flipAxis v))
  have hBf : IsEmb (-Manifold.Orientation.euclidean n) (B ∘ flipAxis) := hB.comp_neg isEmb_flipAxis
  have hb : IsEmb (Manifold.Orientation.euclidean n) b :=
    ⟨fun v => IsLocalDiffeomorphAt.comp _ _ (hBf.1 v) (inversion_spec (hB0 _)).1,
      fun u v e => flipAxis.injective (hB.2.1 (by
        rw [← hJJ (B (flipAxis u)), show J (B (flipAxis u)) = J (B (flipAxis v)) from e, hJJ])),
      fun v => Manifold.Orientation.PreservesAt.comp (g := J) (f := B ∘ flipAxis)
        (Manifold.Orientation.preservesAt_neg_left_iff.2 (inversion_spec (hB0 _)).2) (hBf.2.2 v)
        ((inversion_spec (hB0 _)).1.mdifferentiableAt (by simp))
        ((hBf.1 v).mdifferentiableAt (by simp))⟩
  have hbn : ∀ v, 1 / 6 < ‖b v‖ ∧ ‖b v‖ < 1 / 2 := fun v => by
    obtain ⟨h1, h2⟩ := hBn (flipAxis v)
    show 1 / 6 < ‖J (B (flipAxis v))‖ ∧ ‖J (B (flipAxis v))‖ < 1 / 2
    rw [hJ, norm_inversion, lt_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
    constructor <;> linarith
  -- the second move, to the given balls
  obtain ⟨a₁, ha₁, hq₁, hf₁⟩ := exists_ball_round hn (0 : EuclideanSpace ℝ (Fin n)) h16
  obtain ⟨a₂, ha₂, hq₂, hf₂⟩ := exists_ball_round hn z h16
  have himg : a₁ '' Metric.closedBall 0 1 =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 16) := by
    rw [image_congr fun v hv => hf₁ v (mem_closedBall_zero_iff.1 hv),
      (isRound_hom (0 : EuclideanSpace ℝ (Fin n)) h16).image_closedBall]
  obtain ⟨g, hg, hg₁, hg₂⟩ := exists_isMove_pair hn h16 ha₁ hb
    (by
      rw [Set.disjoint_left]
      rintro x hx ⟨v, rfl⟩
      have h1 := mem_ball.1 (hq₁ hx)
      rw [dist_zero_right] at h1
      linarith [(hbn v).1])
    (hq₁.trans (ball_subset_unit (by rw [norm_zero]; norm_num)))
    (range_subset_iff.2 fun v => mem_ball_zero_iff.2 (by linarith [(hbn v).2])) ha₁ ha₂
    ((Metric.ball_disjoint_ball (by rw [hd0]; norm_num)).mono hq₁ hq₂)
    (hq₁.trans (ball_subset_unit (by rw [norm_zero]; norm_num)))
    (hq₂.trans (ball_subset_unit (by rw [hnz]; norm_num))) himg
  obtain ⟨k, hk, hk₁, hk₂⟩ := exists_isMove_two hn (c₁ := (0 : EuclideanSpace ℝ (Fin n)))
    (c₂ := z) (d₁ := a) (d₂ := c) h16 h16 (by rw [norm_zero]; norm_num) (by rw [hnz]; norm_num)
    (by rw [hd0]; norm_num) hs ht ha hc hd
  have e₁ : ∀ v, ‖v‖ ≤ 1 → g.trans k (hom 0 (1 / 16) v) = hom a s v := fun v hv => by
    show k (g (hom 0 (1 / 16) v)) = _
    rw [← hf₁ v hv, hg₁ v hv, hf₁ v hv, hk₁ v hv]
  have e₂ : ∀ v, ‖v‖ ≤ 1 → g.trans k (J (hom z (1 / 16) v)) = mirror c t v := fun v hv => by
    have hv' : ‖flipAxis v‖ ≤ 1 := (flipAxis.norm_map v).trans_le hv
    have e := hg₂ (flipAxis v) hv'
    rw [hf₂ _ hv'] at e
    show k (g (J (hom z (1 / 16) v))) = _
    rw [← hBe v hv, show J (B v) = b (flipAxis v) by
      show J (B v) = J (B (flipAxis (flipAxis v)))
      rw [flipAxis_flipAxis], e, hk₂ _ hv']
    rfl
  refine (hPJ.map_emb (hg.trans hk).isEmb).congr ?_ ?_ ?_
  · -- the region
    have hJS : J '' (Metric.closedBall 0 1 \ (Metric.ball 0 (1 / 16) ∪ Metric.ball z (1 / 16))) =
        Metric.closedBall 0 1 \ (Metric.ball 0 (1 / 16) ∪ J '' Metric.ball z (1 / 16)) := by
      have hz8 : ∀ x ∈ Metric.ball z (1 / 16), 3 / 16 < ‖x‖ ∧ ‖x‖ < 5 / 16 := fun x hx => by
        rw [mem_ball, dist_eq_norm] at hx
        have h2 := norm_sub_norm_le z x
        have h3 := norm_sub_norm_le x z
        rw [norm_sub_rev z x] at h2
        constructor <;> linarith [hnz]
      ext x
      constructor
      · rintro ⟨y, ⟨hy1, hy⟩, rfl⟩
        have h0 : 1 / 16 ≤ ‖y‖ := not_lt.1 fun hh => hy (Or.inl (mem_ball_zero_iff.2 hh))
        refine ⟨mem_closedBall_zero_iff.2 ?_, ?_⟩
        · rw [hJ, norm_inversion, div_le_one (by linarith)]
          linarith
        · rintro (hh | ⟨u, hu, e⟩)
          · rw [mem_ball_zero_iff, hJ, norm_inversion, div_lt_iff₀ (by linarith)] at hh
            linarith [mem_closedBall_zero_iff.1 hy1]
          · rw [← hJJ y, ← e, hJJ] at hy
            exact hy (Or.inr hu)
      · rintro ⟨hx1, hx⟩
        have h0 : 1 / 16 ≤ ‖x‖ := not_lt.1 fun hh => hx (Or.inl (mem_ball_zero_iff.2 hh))
        refine ⟨J x, ⟨mem_closedBall_zero_iff.2 ?_, ?_⟩, hJJ x⟩
        · rw [hJ, norm_inversion, div_le_one (by linarith)]
          linarith
        · rintro (hh | hh)
          · rw [mem_ball_zero_iff, hJ, norm_inversion, div_lt_iff₀ (by linarith)] at hh
            linarith [mem_closedBall_zero_iff.1 hx1]
          · exact hx (Or.inr ⟨J x, hh, hJJ x⟩)
    rw [hJS, (hg.trans hk).image_diff, image_union,
      image_ball_of_eqOn h16 e₁, (isRound_hom a hs).image_ball, image_image,
      image_ball_of_eqOn h16 e₂, image_ball_mirror c ht]
  · exact M.lift_comp_boundary fun v hv => e₁ v hv.le
  · refine (M.lift_comp_elim (A := Y) (B := Y) _ _ _).trans
      (congrArg₂ Sum.elim (boundary_comp_isMove M (hg.trans hk)) (funext fun y => ?_))
    rw [comp_apply, comp_apply, M.lift_boundary, M.lift_boundary]
    exact congrFun (M.boundary_congr fun v hv => e₂ v hv.le) y

end RoundModel

end HandleCalculus.RoundAlgebra

end BordismB
