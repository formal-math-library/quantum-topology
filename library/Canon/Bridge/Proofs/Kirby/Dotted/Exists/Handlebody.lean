/-
The hollowed trace copied onto the hollow ball with columns.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.Exists.HandlePoint
import Canon.Lemmas.Kirby.DottedBasic

/-!
# The handlebody in the manifold

When attaching maps trace the feet of columns on the hollow ball, the hollow ball and the handle
coordinates give a closed copy of the hollowed trace: the hollow ball with columns, whose part off
the open region is the copy of the boundary.

## Main definitions

* `Kirby.handleMap`.

## Main results

* `Kirby.IsColumns.exists_handlebody`, `Kirby.IsColumns.bijective_mfderiv_handleMap`.
-/

open Set Filter Metric Topology Function Canon Canon.FlowHandle
open scoped Manifold ContDiff

noncomputable section

namespace Kirby

/-- Four-dimensional Euclidean space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W] [T2Space W]
  {o : Manifold.Orientation (𝓡 4) W} {f : W → ℝ} {φ : ℝ → W → W} {X : W → E4} {a b : ℝ} {k m : ℕ}
  {c : Fin k → ℂ} {ε δ ρ r : ℝ} {Φ : E4 → W} {U : Set E4} {B : Fin m → ℂ × ℂ → W}

/-- The map of a handle into its column. -/
def handleMap (φ : ℝ → W → W) (Φ : E4 → W) (c : Fin k → ℂ) (ε : ℝ) (B : ℂ × ℂ → W) (ρ r : ℝ)
    (q : ℂ × ℂ) : W :=
  boxExtend φ B (handlePoint φ Φ c ε B ρ r q)

namespace IsColumns

variable (hC : IsColumns f φ b Φ c ε B δ ρ) (h : IsHandleOrder f X φ a b)
  (hR : IsLowRegion o f φ a c ε Φ U) (hB : IsBoxSystem f X φ a B) (hr : 0 < r)
  (hrδ : r * √2 ≤ δ)

include hC hr hrδ in
omit [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W] [T2Space W] in
/-- A handle goes into its column, up to the radius. -/
theorem handlePoint_mem (j : Fin m) {q : ℂ × ℂ} (hq : ‖q.1‖ ≤ 1) :
    ‖(handlePoint φ Φ c ε (B j) ρ r q).1‖ < ρ ∧
      ‖(handlePoint φ Φ c ε (B j) ρ r q).2‖ ≤ δ := by
  refine ⟨?_, (norm_columnDisc_lt hr q.2).le.trans hrδ⟩
  rw [norm_fst_handlePoint]
  rcases eq_or_ne q.1 0 with ha | ha
  · simpa [ha] using zero_lt_one.trans_le hC.one_le
  · refine lt_of_le_of_lt (mul_le_of_le_one_right (Real.exp_pos _).le hq) ?_
    exact lt_of_le_of_lt (hC.handleScale_spec hr hrδ j ha).2.1 (hC.radius_spec j
      (q := (q.1, columnDisc r q.2)) ha ((norm_columnDisc_lt hr q.2).le.trans hrδ)).1.2

include hC h hR hB hr hrδ in
/-- A handle meets the hollow ball in its attaching region, and not the open one. -/
theorem handleMap_mem_iff (j : Fin m) {q : ℂ × ℂ} (hq : ‖q.1‖ ≤ 1) :
    (handleMap φ Φ c ε (B j) ρ r q ∈ Φ '' squeezedHollow c ε 1 ↔ ‖q.1‖ = 1) ∧
      handleMap φ Φ c ε (B j) ρ r q ∉ Φ '' openSqueezedHollow c ε 1 := by
  obtain ⟨h1, h2⟩ := hC.handlePoint_mem hr hrδ j hq
  obtain ⟨ho, hw⟩ := hC.mem_boxOrbits h1.le h2
  obtain ⟨e1, e2⟩ := hB.mem_image_iff h hR j ho hw
  rw [handleMap, e1, e2]
  set p := handlePoint φ Φ c ε (B j) ρ r q
  rcases eq_or_ne q.1 0 with ha | ha
  · have hp : p.1 = 0 := by simp [p, handlePoint, ha]
    exact ⟨iff_of_false (fun h' => h'.1 hp) (by simp [ha]), fun h' => h'.1 hp⟩
  have hp : p.1 ≠ 0 := smul_ne_zero (Real.exp_pos _).ne' ha
  obtain ⟨hR', -, hsign⟩ := hC.radius_spec j hp h2
  have hray : columnRadius φ Φ c ε (B j) ρ p =
      columnRadius φ Φ c ε (B j) ρ (q.1, columnDisc r q.2) :=
    columnRadius_smul (B j) (Real.exp_pos _) (q.1, columnDisc r q.2)
  obtain ⟨s1, s2⟩ := hsign ‖p.1‖ ⟨norm_pos_iff.2 hp, h1.le⟩
  rw [rayPoint_norm hp] at s1 s2
  rw [s1, s2, hray, norm_fst_handlePoint]
  obtain ⟨-, hle, heq⟩ := hC.handleScale_spec hr hrδ j ha
  have hpos : 0 < handleScale φ Φ c ε (B j) ρ r q := Real.exp_pos _
  refine ⟨⟨fun h' => le_antisymm hq ?_, fun h' => ⟨hp, by rw [h', mul_one, heq h']⟩⟩,
    fun h' => h'.2.not_ge ((mul_le_of_le_one_right hpos.le hq).trans hle)⟩
  exact le_of_mul_le_mul_left (by rw [mul_one]; exact hle.trans h'.2) hpos

include hC h hR hB hr hrδ in
/-- A point of a column off the open hollow ball is a point of its handle. -/
theorem exists_handleMap_eq (j : Fin m) {q : ℂ × ℂ} (h1 : ‖q.1‖ ≤ ρ) (h2 : ‖q.2‖ ≤ r)
    (hno : boxExtend φ (B j) q ∉ Φ '' openSqueezedHollow c ε 1) :
    ∃ s : ℂ × ℂ, ‖s.1‖ ≤ 1 ∧ ‖s.2‖ ≤ 1 ∧ handleMap φ Φ c ε (B j) ρ r s = boxExtend φ (B j) q := by
  have hle : r ≤ δ := (le_mul_of_one_le_right hr.le Real.one_lt_sqrt_two.le).trans hrδ
  obtain ⟨ho, hw⟩ := hC.mem_boxOrbits h1 (h2.trans hle)
  obtain ⟨s, hs1, hs2, he⟩ := hC.exists_handlePoint_eq hr hrδ j h2 fun hu => by
    obtain ⟨-, -, hsign⟩ := hC.radius_spec j hu (h2.trans hle)
    have h3 := (hsign ‖q.1‖ ⟨norm_pos_iff.2 hu, h1⟩).2
    rw [rayPoint_norm hu] at h3
    exact le_of_not_gt fun hlt => hno ((hB.mem_image_iff h hR j ho hw).2.2 ⟨hu, h3.2 hlt⟩)
  exact ⟨s, hs1, hs2, by rw [handleMap, he]⟩

include hC h hB hr hrδ in
omit [T2Space W] in
/-- The map of a handle is smooth with bijective derivative on the closed handle. -/
theorem contMDiffAt_handleMap (j : Fin m) {q : ℂ × ℂ} (hq : ‖q.1‖ ≤ 1) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ (handleMap φ Φ c ε (B j) ρ r) q :=
  ((hB.box j).isLocalDiffeomorphAt_boxExtend h.isFlow (hC.mem_boxOrbits
    (hC.handlePoint_mem hr hrδ j hq).1.le (hC.handlePoint_mem hr hrδ j hq).2).1).contMDiffAt.comp q
      (hC.contDiff_handlePoint hr hrδ j).contMDiff.contMDiffAt

include hC h hB hr hrδ in
omit [T2Space W] in
/-- The derivative of the map of a handle is bijective. -/
theorem bijective_mfderiv_handleMap (j : Fin m) {q : ℂ × ℂ} (hq : ‖q.1‖ ≤ 1) :
    Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (handleMap φ Φ c ε (B j) ρ r) q) := by
  have hL := (hB.box j).isLocalDiffeomorphAt_boxExtend h.isFlow (hC.mem_boxOrbits
    (hC.handlePoint_mem hr hrδ j hq).1.le (hC.handlePoint_mem hr hrδ j hq).2).1
  rw [show handleMap φ Φ c ε (B j) ρ r = boxExtend φ (B j) ∘ handlePoint φ Φ c ε (B j) ρ r from rfl,
    mfderiv_comp q (hL.contMDiffAt.mdifferentiableAt (by simp))
      ((hC.contDiff_handlePoint hr hrδ j).contMDiff.contMDiffAt.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv]
  exact (hL.mfderivToContinuousLinearEquiv (by simp)).bijective.comp
    (hC.bijective_fderiv_handlePoint hr hrδ j q)

variable (t : Fin m → Circle × closedBall (0 : ℂ) 1 → sphere (0 : E4) 1)

include hC h hR hB hr hrδ in
/-- The hollowed trace of attaching maps along the feet of the columns is copied onto the hollow
ball with columns, its boundary onto the part off the open region. -/
theorem exists_handlebody (htc : ∀ j, Continuous (t j))
    (hmem : ∀ j p, ((t j p : sphere (0 : E4) 1) : E4) ∈ hollowBall (range c) ε)
    (hfoot : ∀ j (x : Circle) (z : closedBall (0 : ℂ) 1), Φ (t j (x, z) : E4) =
      boxExtend φ (B j) (rayPoint (columnRadius φ Φ c ε (B j) ρ ((x : ℂ), columnDisc r z))
        ((x : ℂ), columnDisc r z))) :
    ∃ ψ : Trace.hollow t (range c) ε → W, IsClosedEmbedding ψ ∧
      range ψ = columnRegion φ Φ c ε B r ρ ∧
      ψ '' {x | (x : Trace t) ∈ Trace.hollowBoundary t (range c) ε} =
        columnRegion φ Φ c ε B r ρ \ openColumnRegion φ Φ c ε B r ρ ∧
      (∀ (p : closedBall (0 : E4) 1) (x : Trace.hollow t (range c) ε),
        (x : Trace t) = Trace.ball t p → Φ p = ψ x) ∧
      ∀ (j : Fin m) (q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1)
        (x : Trace.hollow t (range c) ε), (x : Trace t) = Trace.handle t j q →
          handleMap φ Φ c ε (B j) ρ r ((q.1 : ℂ), (q.2 : ℂ)) = ψ x := by
  have hle : r ≤ δ := (le_mul_of_one_le_right hr.le Real.one_lt_sqrt_two.le).trans hrδ
  have hdisc : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖columnDisc r z‖ ≤ r := fun z hz =>
    (norm_columnDisc_le_iff hr z).1.2 hz
  have hcirc : ∀ j (x : Circle) (z : ℂ), handlePoint φ Φ c ε (B j) ρ r ((x : ℂ), z) =
      rayPoint (columnRadius φ Φ c ε (B j) ρ ((x : ℂ), columnDisc r z))
        ((x : ℂ), columnDisc r z) := fun j x z => by
    rw [handlePoint, (hC.handleScale_spec hr hrδ j (q := ((x : ℂ), z)) x.coe_ne_zero).2.2
      x.norm_coe]
    simp [rayPoint, x.norm_coe]
  have hfoot' : ∀ j (x : Circle) (z : closedBall (0 : ℂ) 1),
      Φ (t j (x, z) : E4) = handleMap φ Φ c ε (B j) ρ r ((x : ℂ), (z : ℂ)) := fun j x z => by
    rw [hfoot, handleMap, hcirc]
  let F : Trace t → W := Quot.lift
    (Sum.elim (fun p => Φ p)
      fun q => handleMap φ Φ c ε (B q.1) ρ r ((q.2.1 : ℂ), (q.2.2 : ℂ)))
    (by rintro _ _ ⟨j, x, z, rfl, rfl⟩; exact hfoot' j x z)
  have hball : ∀ p, F (Trace.ball t p) = Φ p := fun p => rfl
  have hhandle : ∀ j q, F (Trace.handle t j q) =
      handleMap φ Φ c ε (B j) ρ r ((q.1 : ℂ), (q.2 : ℂ)) := fun j q => rfl
  have hmemball : ∀ p, Trace.ball t p ∈ Trace.hollow t (range c) ε →
      (p : E4) ∈ squeezedHollow c ε 1 := fun p hp => squeezedHollow_one ▸ hp p rfl
  have hmemhandle : ∀ j q, Trace.handle t j q ∈ Trace.hollow t (range c) ε := fun j q p hp => by
    obtain ⟨h1, h2⟩ := (Trace.ball_eq_handle_iff t).1 hp
    rw [h2, Trace.attach_of_norm_eq_one t (q := (j, q)) h1]
    exact hmem _ _
  have hint : ∀ j q, ‖q.1‖ < ρ → ‖q.2‖ < r →
      boxExtend φ (B j) q ∈ openColumnRegion φ Φ c ε B r ρ := fun j q h1 h2 =>
    Or.inr (mem_iUnion.2 ⟨j, q, ⟨h1, h2⟩, rfl⟩)
  -- a point of the hollow ball in an open column and off the open hollow ball is in a tube
  have hcol : ∀ (p : E4), p ∈ squeezedHollow c ε 1 → p ∉ openSqueezedHollow c ε 1 →
      Φ p ∈ openColumnRegion φ Φ c ε B r ρ →
        ∃ j x, ∃ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 ∧ (t j (x, z) : E4) = p := by
    intro p hp hpo hpR
    have hno : Φ p ∉ Φ '' openSqueezedHollow c ε 1 := fun ⟨y, hy, hye⟩ =>
      hpo
        (hR.injOn (hR.hollow_subset (openSqueezedHollow_subset hy)) (hR.hollow_subset hp) hye ▸ hy)
    obtain ⟨j, q, ⟨h1, h2⟩, hqe⟩ := mem_iUnion.1 (hpR.resolve_left hno)
    obtain ⟨s, hs1, hs2, hse⟩ :=
      hC.exists_handleMap_eq h hR hB hr hrδ j h1.le h2.le (hqe ▸ hno)
    have hs := (hC.handleMap_mem_iff h hR hB hr hrδ j hs1).1.1 ⟨p, hp, (hse.trans hqe).symm⟩
    set x : Circle := ⟨s.1, mem_sphere_zero_iff_norm.2 hs⟩
    refine ⟨j, x, ⟨s.2, mem_closedBall_zero_iff.2 hs2⟩, ?_, ?_⟩
    · obtain ⟨h3, h4⟩ := hC.handlePoint_mem hr hrδ j hs1
      have := (hB.boxExtend_injective h (hC.mem_boxOrbits h3.le h4).1
        (hC.mem_boxOrbits h1.le (h2.le.trans hle)).1 (hC.mem_boxOrbits h3.le h4).2
        (hC.mem_boxOrbits h1.le (h2.le.trans hle)).2 hse).2
      rw [← this] at h2
      exact (norm_columnDisc_le_iff hr s.2).2.2.1 h2
    · refine hR.injOn (hR.hollow_subset (squeezedHollow_one ▸ hmem _ _)) (hR.hollow_subset hp) ?_
      rw [hfoot']
      exact hse.trans hqe
  have hbd : ∀ x ∈ Trace.hollow t (range c) ε,
      (x ∈ Trace.hollowBoundary t (range c) ε ↔ F x ∉ openColumnRegion φ Φ c ε B r ρ) := by
    intro x hx
    constructor
    · rintro ⟨-, (⟨p, hp, rfl⟩ | hx') | ⟨p, ⟨w, hw, hpw⟩, rfl⟩⟩
      · intro hF
        have hp1 : ‖(p : E4)‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
        obtain ⟨j, y, z, hz, he⟩ := hcol p (hmemball _ hx) (fun ho => by
          have := ho.1
          simp [stretchSq, ← norm_sq_eq_add, hp1] at this) hF
        exact hp j y z hz (Subtype.ext he)
      · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hx'
        intro hF
        have hq1 : ‖(q.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 q.1.2
        rcases hF with hF | hF
        · exact (hC.handleMap_mem_iff h hR hB hr hrδ j hq1).2 hF
        · obtain ⟨i, s, ⟨h1, h2⟩, he⟩ := mem_iUnion.1 hF
          obtain ⟨h3, h4⟩ := hC.handlePoint_mem hr hrδ j (q := ((q.1 : ℂ), (q.2 : ℂ))) hq1
          obtain ⟨rfl, rfl⟩ := hB.boxExtend_injective h (hC.mem_boxOrbits h3.le h4).1
            (hC.mem_boxOrbits h1.le (h2.le.trans hle)).1 (hC.mem_boxOrbits h3.le h4).2
            (hC.mem_boxOrbits h1.le (h2.le.trans hle)).2 he.symm
          exact h2.ne ((norm_columnDisc_le_iff hr _).2.1.2 hq)
      · intro hF
        obtain ⟨i, rfl⟩ := hw
        have hps := hmemball _ hx
        obtain ⟨j, y, z, -, he⟩ := hcol p hps (fun ho => (ho.2 i).ne' hpw) hF
        have hoff := hC.offHoles j (rayPoint (columnRadius φ Φ c ε (B j) ρ
          ((y : ℂ), columnDisc r z)) ((y : ℂ), columnDisc r z))
        have hz := (hdisc z (mem_closedBall_zero_iff.1 z.2)).trans hle
        obtain ⟨hρ', -, -⟩ := hC.radius_spec j (q := ((y : ℂ), columnDisc r z)) y.coe_ne_zero hz
        have hRpos : 0 < columnRadius φ Φ c ε (B j) ρ ((y : ℂ), columnDisc r z) :=
          (inv_pos.2 (zero_lt_one.trans_le hC.one_le)).trans hρ'.1
        refine (hoff ?_ ?_ hz (p : E4) hps ?_ i).ne' hpw
        · rw [← norm_pos_iff, norm_rayPoint hRpos.le y.coe_ne_zero]
          exact hRpos
        · rw [norm_rayPoint hRpos.le y.coe_ne_zero]
          exact hρ'.2.le
        · rw [← he, hfoot]
    · intro hF
      refine ⟨hx, ?_⟩
      have key : ∀ p, Trace.ball t p ∈ Trace.hollow t (range c) ε →
          F (Trace.ball t p) ∉ openColumnRegion φ Φ c ε B r ρ →
          Trace.ball t p ∈ Trace.surgeredSphere t ∪
            Trace.ball t '' {p | ∃ w ∈ range c, ‖secondCoord (p : E4) - w‖ = ε} := by
        intro p hx hF
        have hp := hmemball p hx
        by_cases hwall : ∃ i, ‖secondCoord (p : E4) - c i‖ = ε
        · obtain ⟨i, hi⟩ := hwall
          exact Or.inr ⟨p, ⟨c i, ⟨i, rfl⟩, hi⟩, rfl⟩
        push Not at hwall
        have hp1 : ‖(p : E4)‖ = 1 := (mem_closedBall_zero_iff.1 p.2).eq_of_not_lt fun hlt =>
          hF (Or.inl ⟨p, ⟨by simpa [stretchSq, ← norm_sq_eq_add] using
            (sq_lt_one_iff₀ (norm_nonneg _)).2 hlt, fun i => (hp.2 i).lt_of_ne (hwall i).symm⟩,
            rfl⟩)
        refine Or.inl (Or.inl ⟨⟨p, mem_sphere_zero_iff_norm.2 hp1⟩, fun j x z hz he => hF ?_, rfl⟩)
        have hp' : (t j (x, z) : E4) = p := congrArg Subtype.val he
        rw [hball, ← hp', hfoot']
        refine hint j _ (hC.handlePoint_mem hr hrδ j (q := ((x : ℂ), (z : ℂ))) x.norm_coe.le).1 ?_
        exact (norm_columnDisc_le_iff hr _).2.2.2 hz
      rcases Trace.exists_ball_or_handle t x with ⟨p, rfl⟩ | ⟨j, q, rfl⟩
      · exact key p hx hF
      · have hq1 : ‖(q.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 q.1.2
        by_cases hq2 : ‖(q.2 : ℂ)‖ = 1
        · exact Or.inl (Or.inr (mem_iUnion.2 ⟨j, q, hq2, rfl⟩))
        · refine absurd (hint j _ (hC.handlePoint_mem hr hrδ j (q := ((q.1 : ℂ), (q.2 : ℂ))) hq1).1
            ?_) hF
          exact (norm_columnDisc_le_iff hr _).2.2.2
            (lt_of_le_of_ne (mem_closedBall_zero_iff.1 q.2.2) hq2)
  have hinj : InjOn F (Trace.hollow t (range c) ε) := by
    have key : ∀ p, Trace.ball t p ∈ Trace.hollow t (range c) ε → ∀ j q,
        F (Trace.ball t p) = F (Trace.handle t j q) → Trace.ball t p = Trace.handle t j q := by
      intro p hp j q he
      have hq1 : ‖(q.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 q.1.2
      have h1 := (hC.handleMap_mem_iff h hR hB hr hrδ j (q := ((q.1 : ℂ), (q.2 : ℂ))) hq1).1.1
        ⟨p, hmemball p hp, he⟩
      refine (Trace.ball_eq_handle_iff t).2 ⟨h1, Subtype.ext ?_⟩
      rw [Trace.attach_of_norm_eq_one t (q := (j, q)) h1]
      refine hR.injOn (hR.hollow_subset (hmemball p hp))
        (hR.hollow_subset (squeezedHollow_one ▸ hmem _ _)) ?_
      exact he.trans (hfoot' j ⟨(q.1 : ℂ), mem_sphere_zero_iff_norm.2 h1⟩ q.2).symm
    intro x hx y hy he
    rcases Trace.exists_ball_or_handle t x with ⟨p, rfl⟩ | ⟨i, q, rfl⟩ <;>
      rcases Trace.exists_ball_or_handle t y with ⟨p', rfl⟩ | ⟨j, q', rfl⟩
    · exact congrArg _ (Subtype.ext (hR.injOn (hR.hollow_subset (hmemball p hx))
        (hR.hollow_subset (hmemball p' hy)) he))
    · exact key p hx j q' he
    · exact (key p' hy i q he.symm).symm
    · rw [hhandle, hhandle] at he
      obtain ⟨h3, h4⟩ := hC.handlePoint_mem hr hrδ i (q := ((q.1 : ℂ), (q.2 : ℂ)))
        (mem_closedBall_zero_iff.1 q.1.2)
      obtain ⟨h5, h6⟩ := hC.handlePoint_mem hr hrδ j (q := ((q'.1 : ℂ), (q'.2 : ℂ)))
        (mem_closedBall_zero_iff.1 q'.1.2)
      obtain ⟨rfl, e⟩ := hB.boxExtend_injective h (hC.mem_boxOrbits h3.le h4).1
        (hC.mem_boxOrbits h5.le h6).1 (hC.mem_boxOrbits h3.le h4).2 (hC.mem_boxOrbits h5.le h6).2 he
      have e' := hC.injective_handlePoint hr hrδ i e
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e'
      rw [Prod.ext (Subtype.ext e1) (Subtype.ext e2) (α := closedBall (0 : ℂ) 1)
        (β := closedBall (0 : ℂ) 1)]
  set K : Set (closedBall (0 : E4) 1 ⊕ Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) :=
    Sum.inl '' {p | (p : E4) ∈ hollowBall (range c) ε} ∪ range Sum.inr with hK
  have himage : Trace.hollow t (range c) ε = Trace.mk t '' K := Trace.hollow_eq_image t _ ε hmem
  have hKc : IsCompact K := IsClosed.isCompact ((IsClosedEmbedding.inl.isClosedMap _
    ((isClosed_hollowBall _ ε).preimage continuous_subtype_val)).union
      IsClosedEmbedding.inr.isClosed_range)
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have : T2Space (Trace t) := Trace.t2Space t htc
  have : CompactSpace (Trace.hollow t (range c) ε) :=
    isCompact_iff_compactSpace.1 (Trace.isCompact_hollow t _ ε hmem)
  let g : K → Trace.hollow t (range c) ε := fun q =>
    ⟨Trace.mk t q, himage.symm ▸ mem_image_of_mem _ q.2⟩
  have hg : Continuous g := ((Trace.continuous_mk t).comp continuous_subtype_val).subtype_mk _
  have hgq : IsQuotientMap g := hg.isClosedMap.isQuotientMap hg fun x => by
    obtain ⟨q, hq, hqe⟩ : (x : Trace t) ∈ Trace.mk t '' K := himage ▸ x.2
    exact ⟨⟨q, hq⟩, Subtype.ext hqe⟩
  have hcont : Continuous fun x : Trace.hollow t (range c) ε => F x := by
    rw [hgq.continuous_iff, continuous_iff_continuousAt]
    rintro ⟨q, hq⟩
    have hon : ContinuousOn (fun q => F (Trace.mk t q)) K := by
      refine ContinuousOn.union_of_isClosed ?_ ?_ (IsClosedEmbedding.inl.isClosedMap _
        ((isClosed_hollowBall _ ε).preimage continuous_subtype_val))
        IsClosedEmbedding.inr.isClosed_range
      · refine IsEmbedding.inl.continuousOn_image_iff.2 ?_
        exact hR.continuousOn.comp continuous_subtype_val.continuousOn fun p hp =>
          hR.hollow_subset (squeezedHollow_one ▸ hp)
      · rw [← image_univ]
        refine IsEmbedding.inr.continuousOn_image_iff.2 (continuousOn_univ.2 ?_)
        refine continuous_prod_of_discrete_left.2 fun j => continuous_iff_continuousAt.2 fun q => ?_
        exact ((hC.contMDiffAt_handleMap h hB hr hrδ j (q := ((q.1 : ℂ), (q.2 : ℂ)))
          (mem_closedBall_zero_iff.1 q.1.2)).continuousAt).comp
            (f := fun q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 => ((q.1 : ℂ), (q.2 : ℂ)))
            ((continuous_subtype_val.comp continuous_fst).prodMk
              (continuous_subtype_val.comp continuous_snd)).continuousAt
    exact (hon.domRestrict.continuousAt (x := ⟨q, hq⟩))
  refine ⟨fun x => F x, hcont.isClosedEmbedding fun x y he => Subtype.ext (hinj x.2 y.2 he),
    ?_, ?_, fun p x hx => ?_, fun j q x hx => ?_⟩
  · refine subset_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨⟨x, hx⟩, rfl⟩
      rcases Trace.exists_ball_or_handle t x with ⟨p, rfl⟩ | ⟨j, q, rfl⟩
      · exact Or.inl ⟨p, hmemball p hx, rfl⟩
      · obtain ⟨h1, -⟩ := hC.handlePoint_mem hr hrδ j (q := ((q.1 : ℂ), (q.2 : ℂ)))
          (mem_closedBall_zero_iff.1 q.1.2)
        exact Or.inr (mem_iUnion.2 ⟨j, _, ⟨h1.le, hdisc _ (mem_closedBall_zero_iff.1 q.2.2)⟩, rfl⟩)
    · have hP : ∀ p ∈ squeezedHollow c ε 1,
          Φ p ∈ range fun x : Trace.hollow t (range c) ε => F x := fun p hp => by
        rw [squeezedHollow_one] at hp
        refine ⟨⟨Trace.ball t ⟨p, mem_closedBall_zero_iff.2 hp.1⟩, fun p' hp' => ?_⟩, rfl⟩
        rw [Trace.ball_injective t hp']
        exact hp
      rcases hy with ⟨p, hp, rfl⟩ | hy
      · exact hP p hp
      obtain ⟨j, q, ⟨h1, h2⟩, rfl⟩ := mem_iUnion.1 hy
      by_cases ho : boxExtend φ (B j) q ∈ Φ '' openSqueezedHollow c ε 1
      · obtain ⟨p, hp, hpe⟩ := ho
        exact hpe ▸ hP p (openSqueezedHollow_subset hp)
      obtain ⟨s, hs1, hs2, hse⟩ := hC.exists_handleMap_eq h hR hB hr hrδ j h1 h2 ho
      exact ⟨⟨Trace.handle t j (⟨s.1, mem_closedBall_zero_iff.2 hs1⟩,
        ⟨s.2, mem_closedBall_zero_iff.2 hs2⟩), hmemhandle _ _⟩, hse⟩
  · have hrange : ∀ x : Trace.hollow t (range c) ε, F x ∈ columnRegion φ Φ c ε B r ρ := by
      rintro ⟨x, hx⟩
      rcases Trace.exists_ball_or_handle t x with ⟨p, rfl⟩ | ⟨j, q, rfl⟩
      · exact Or.inl ⟨p, hmemball p hx, rfl⟩
      · obtain ⟨h1, -⟩ := hC.handlePoint_mem hr hrδ j (q := ((q.1 : ℂ), (q.2 : ℂ)))
          (mem_closedBall_zero_iff.1 q.1.2)
        exact Or.inr (mem_iUnion.2 ⟨j, _, ⟨h1.le, hdisc _ (mem_closedBall_zero_iff.1 q.2.2)⟩, rfl⟩)
    refine subset_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨hrange x, (hbd x x.2).1 hx⟩
    · rcases hy.1 with ⟨p, hp, rfl⟩ | hy'
      · rw [squeezedHollow_one] at hp
        refine ⟨⟨Trace.ball t ⟨p, mem_closedBall_zero_iff.2 hp.1⟩, fun p' hp' => ?_⟩, ?_, rfl⟩
        · rw [Trace.ball_injective t hp']
          exact hp
        · exact (hbd _ fun p' hp' => by rw [Trace.ball_injective t hp']; exact hp).2 hy.2
      obtain ⟨j, q, ⟨h1, h2⟩, rfl⟩ := mem_iUnion.1 hy'
      obtain ⟨s, hs1, hs2, hse⟩ := hC.exists_handleMap_eq h hR hB hr hrδ j h1 h2
        fun ho => hy.2 (Or.inl ho)
      refine ⟨⟨Trace.handle t j (⟨s.1, mem_closedBall_zero_iff.2 hs1⟩,
        ⟨s.2, mem_closedBall_zero_iff.2 hs2⟩), hmemhandle _ _⟩, (hbd _ (hmemhandle _ _)).2 ?_, hse⟩
      rw [hhandle, hse]
      exact hy.2

  · show Φ p = F x
    rw [hx]
    rfl
  · show _ = F x
    rw [hx]
    rfl

end IsColumns

end Kirby

end
