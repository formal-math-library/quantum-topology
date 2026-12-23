/-
The cone on a closed disc.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SphereTriangles
import Canon.Other.Proofs.Lemmas.Manifold.Handlebody.Boundary
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# The cone on a disc

A homeomorphism of compact sets extends to their cones on a point of one dimension higher.  The
cone on the round disc is a convex body, so the cone on any closed disc is a three-manifold with
boundary; its apex is on the boundary, and the middle of the segment to a point of the disc is on
it exactly when the point is on the rim.

## Main definitions

* `LowDimensionalTopology.Tower.conePoint`, `LowDimensionalTopology.Tower.coneSet`.

## Main results

* `LowDimensionalTopology.Tower.exists_homeomorph_coneSet`.
* `LowDimensionalTopology.Tower.exists_discCone`: **the cone on a disc**.
-/

open Set Metric Topology Canon

noncomputable section

namespace LowDimensionalTopology.Tower

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The point at parameter `c` of the segment from the apex to a point. -/
def conePoint (p : V × ℝ) : V × ℝ :=
  (p.2 • p.1, 1 - p.2)

/-- The cone on a set. -/
def coneSet (X : Set V) : Set (V × ℝ) :=
  conePoint '' (X ×ˢ Icc (0 : ℝ) 1)

/-- The segments of a cone are continuous in their points and parameters. -/
theorem continuous_conePoint : Continuous (conePoint (V := V)) := by
  unfold conePoint
  fun_prop

/-- Equal points of two segments have equal parameters, and equal ends unless at the apex. -/
theorem conePoint_eq_iff {p q : V × ℝ} :
    conePoint p = conePoint q ↔ p.2 = q.2 ∧ (p.2 = 0 ∨ p.1 = q.1) := by
  rw [conePoint, conePoint, Prod.ext_iff]
  refine ⟨fun ⟨h, hc⟩ => ?_, fun ⟨hc, h⟩ => ⟨?_, by rw [hc]⟩⟩
  · have he : p.2 = q.2 := by simpa using hc
    refine ⟨he, or_iff_not_imp_left.2 fun h0 => smul_right_injective V h0 ?_⟩
    simpa [← he] using h
  · rcases h with h | h
    · simp [← hc, h]
    · rw [h, hc]

/-- **Cones of homeomorphic compact sets are homeomorphic**, segment to segment. -/
theorem exists_homeomorph_coneSet {X : Set V} {Y : Set W} (hX : IsCompact X) (e : X ≃ₜ Y) :
    ∃ H : coneSet X ≃ₜ coneSet Y, ∀ (x : X) (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1),
      (H ⟨conePoint ((x : V), c), mem_image_of_mem _ ⟨x.2, hc⟩⟩ : W × ℝ) =
        conePoint ((e x : W), c) := by
  have hcX : IsCompact (X ×ˢ Icc (0 : ℝ) 1) := hX.prod isCompact_Icc
  have := isCompact_iff_compactSpace.1 hcX
  let S := (X ×ˢ Icc (0 : ℝ) 1 : Set (V × ℝ))
  let q : S → coneSet X := fun p => ⟨conePoint p, mem_image_of_mem _ p.2⟩
  have hq : Continuous q := (continuous_conePoint.comp continuous_subtype_val).subtype_mk _
  have hqs : Function.Surjective q := by
    rintro ⟨_, p, hp, rfl⟩
    exact ⟨⟨p, hp⟩, rfl⟩
  have hquot : IsQuotientMap q :=
    hq.isClosedMap.isQuotientMap hq hqs
  let φ : S → coneSet Y := fun p => ⟨conePoint ((e ⟨p.1.1, p.2.1⟩ : W), p.1.2),
    mem_image_of_mem _ ⟨(e _).2, p.2.2⟩⟩
  have hφ : Continuous φ :=
    (continuous_conePoint.comp ((continuous_subtype_val.comp (e.continuous.comp
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _))).prodMk
        (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  have hfib : ∀ p p' : S, q p = q p' ↔ φ p = φ p' := fun p p' => by
    rw [← Subtype.coe_inj, ← Subtype.coe_inj (a := φ p)]
    simp only [q, φ, conePoint_eq_iff]
    refine and_congr_right fun _ => or_congr_right ?_
    rw [Subtype.coe_inj, e.injective.eq_iff, Subtype.mk.injEq]
  let G : coneSet X → coneSet Y := fun z => φ (Function.surjInv hqs z)
  have hG : ∀ p, G (q p) = φ p := fun p => (hfib _ _).1 (Function.surjInv_eq hqs _)
  have hGc : Continuous G := hquot.continuous_iff.2 ((funext hG : G ∘ q = φ) ▸ hφ)
  have hbij : Function.Bijective G := by
    refine ⟨fun z z' h => ?_, ?_⟩
    · obtain ⟨p, rfl⟩ := hqs z
      obtain ⟨p', rfl⟩ := hqs z'
      exact (hfib p p').2 (by rwa [hG, hG] at h)
    · rintro ⟨_, ⟨y, c⟩, ⟨hy, hc⟩, rfl⟩
      refine ⟨q ⟨((e.symm ⟨y, hy⟩ : V), c), (e.symm _).2, hc⟩, (hG _).trans (Subtype.ext ?_)⟩
      simp [φ]
  have : CompactSpace (coneSet X) := isCompact_iff_compactSpace.1
    (hcX.image continuous_conePoint)
  exact ⟨(isHomeomorph_iff_continuous_bijective.2 ⟨hGc, hbij⟩).homeomorph G, fun x c hc =>
    congrArg Subtype.val (hG ⟨((x : V), c), x.2, hc⟩)⟩

/-- The cone on the round disc is cut out by the height and the norm. -/
theorem coneSet_closedBall :
    coneSet (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) = {p | 0 ≤ p.2 ∧ ‖p.1‖ + p.2 ≤ 1} := by
  ext ⟨y, h⟩
  constructor
  · rintro ⟨⟨x, c⟩, ⟨hx, hc⟩, he⟩
    rw [← he]
    simp only [mem_ofPred_eq, conePoint]
    rw [norm_smul, Real.norm_of_nonneg hc.1]
    refine ⟨by linarith [hc.2], ?_⟩
    nlinarith [mem_closedBall_zero_iff.1 hx, hc.1]
  · rintro ⟨h0, hle⟩
    dsimp only at h0 hle
    rcases eq_or_lt_of_le (by linarith [norm_nonneg y] : h ≤ 1) with rfl | h1
    · have hy : y = 0 := norm_eq_zero.1 (le_antisymm (by linarith) (norm_nonneg y))
      exact ⟨(0, 0), ⟨mem_closedBall_self zero_le_one, left_mem_Icc.2 zero_le_one⟩,
        by simp [conePoint, hy]⟩
    · refine ⟨((1 - h)⁻¹ • y, 1 - h), ⟨?_, by linarith, by linarith⟩, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by linarith),
          inv_mul_le_iff₀ (by linarith)]
        linarith
      · simp [conePoint, smul_smul, mul_inv_cancel₀ (sub_pos.2 h1).ne']

/-- **The cone on a disc.**  It is a three-manifold with boundary, the apex is on the boundary,
and the middle of a segment is on it exactly over the rim. -/
theorem exists_discCone {X : Set V} (e : X ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    IsTopologicalManifoldWithBoundary 3 (coneSet X) ∧
      (∀ a : coneSet X, (a : V × ℝ) = coneApex V → a ∈ manifoldBoundary 3 (coneSet X)) ∧
      ∀ (x : X) (a : coneSet X), (a : V × ℝ) = conePoint ((x : V), 1 / 2) →
        (a ∈ manifoldBoundary 3 (coneSet X) ↔ ‖(e x : EuclideanSpace ℝ (Fin 2))‖ = 1) := by
  have hX : IsCompact X := isCompact_iff_compactSpace.2 e.symm.compactSpace
  set C := coneSet (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
  obtain ⟨H, hH⟩ : ∃ H : coneSet X ≃ₜ C, ∀ (x : X) (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1),
      (H ⟨conePoint ((x : V), c), mem_image_of_mem _ ⟨x.2, hc⟩⟩ : EuclideanSpace ℝ (Fin 2) × ℝ) =
        conePoint ((e x : EuclideanSpace ℝ (Fin 2)), c) := exists_homeomorph_coneSet hX e
  have hCdef : C = {p | 0 ≤ p.2 ∧ ‖p.1‖ + p.2 ≤ 1} := coneSet_closedBall
  have hcomp : IsCompact C :=
    ((isCompact_closedBall 0 1).prod isCompact_Icc).image continuous_conePoint
  have hopen : {p : EuclideanSpace ℝ (Fin 2) × ℝ | 0 < p.2 ∧ ‖p.1‖ + p.2 < 1} ⊆ interior C :=
    interior_maximal (hCdef ▸ fun p hp => ⟨hp.1.le, hp.2.le⟩)
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt (continuous_fst.norm.add continuous_snd) continuous_const))
  have hfr : ∀ y : C, y ∈ manifoldBoundary 3 C ↔
      (y : EuclideanSpace ℝ (Fin 2) × ℝ) ∉ interior C := by
    intro y
    have hset := image_manifoldBoundary_eq_frontier (n := 3)
      (E := EuclideanSpace ℝ (Fin 2) × ℝ) (by simp) hcomp.isClosed
    rw [← Subtype.val_injective.mem_set_image (s := manifoldBoundary 3 C), hset,
      hcomp.isClosed.frontier_eq]
    exact ⟨fun h => h.2, fun h => ⟨y.2, h⟩⟩
  have hHb : ∀ a : coneSet X, a ∈ manifoldBoundary 3 (coneSet X) ↔ H a ∈ manifoldBoundary 3 C :=
    fun a => by rw [← image_manifoldBoundary H, H.injective.mem_set_image]
  -- the frontier points
  have hout : ∀ p : EuclideanSpace ℝ (Fin 2) × ℝ, ‖p.1‖ + p.2 = 1 → p ∉ interior C := by
    intro p hp hint
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
    have : (p.1, p.2 + ε / 2) ∈ C := hball (by
      rw [mem_ball, Prod.dist_eq]
      refine max_lt (by simpa using hε) ?_
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      linarith)
    rw [hCdef] at this
    linarith [this.2]
  refine ⟨?_, fun a ha => ?_, fun x a ha => ?_⟩
  · -- a convex body
    let L : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp)
    have hconv : Convex ℝ C := by
      rw [hCdef]
      intro p hp q hq r s hr hs hrs
      refine ⟨by simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith [hp.1, hq.1], ?_⟩
      simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      refine le_trans (add_le_add (norm_add_le _ _) le_rfl) ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hr, Real.norm_of_nonneg hs]
      nlinarith [hp.2, hq.2]
    have hne : (interior C).Nonempty := ⟨(0, 1 / 2), hopen ⟨by norm_num, by norm_num⟩⟩
    have hconv' : Convex ℝ (L '' C) :=
      hconv.linear_image (L : (EuclideanSpace ℝ (Fin 2) × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    have hne' : (interior (L '' C)).Nonempty := by
      have := hne.image L.toHomeomorph
      rw [L.toHomeomorph.image_interior C] at this
      exact this
    obtain ⟨h, -, hh, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv'
      hne' (hcomp.image L.continuous).isBounded
    rw [(hcomp.image L.continuous).isClosed.closure_eq, ← image_comp] at hh
    let G : C ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ((L.toHomeomorph.trans h).image C).trans (Homeomorph.setCongr hh)
    exact isTopologicalManifoldWithBoundary_closedBall.of_homeomorph (H.trans G).symm
  · obtain ⟨z, hz⟩ : ∃ z : X, True := ⟨e.symm ⟨0, mem_closedBall_self zero_le_one⟩, trivial⟩
    have h0 := hH z 0 (left_mem_Icc.2 zero_le_one)
    have ha' : a = ⟨conePoint ((z : V), 0), mem_image_of_mem _ ⟨z.2, left_mem_Icc.2 zero_le_one⟩⟩ :=
      Subtype.ext (ha.trans (by simp [conePoint, coneApex]))
    rw [hHb, hfr, ha', h0]
    exact hout _ (by simp [conePoint])
  · have hc : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    have h0 := hH x (1 / 2) hc
    have ha' : a = ⟨conePoint ((x : V), 1 / 2), mem_image_of_mem _ ⟨x.2, hc⟩⟩ := Subtype.ext ha
    rw [hHb, hfr, ha', h0]
    refine ⟨fun h => by_contra fun hne => h (hopen ?_), fun h => hout _ ?_⟩
    · have hlt := lt_of_le_of_ne (mem_closedBall_zero_iff.1 (e x).2) hne
      simp only [conePoint, mem_ofPred_eq, norm_smul]
      norm_num
      linarith
    · simp only [conePoint, norm_smul, h]
      norm_num

end LowDimensionalTopology.Tower
