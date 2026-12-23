/-
Lifts to a universal cover of the motions along the fibres of a frame.
-/
import Canon.Bridge.Proofs.Manifold3.AnnularSurgery.Ends
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CutHomeomorph
import Canon.Other.Proofs.Lemmas.Topology.DeckGroup
import Canon.Other.Proofs.Manifold.Aspherical
import Mathlib.Topology.Homotopy.Lifting

/-!
# Motions of a frame in the universal cover

The motion along the fibres of the slab to one level and the raising of the collar lift to a
universal cover. The first gives a retraction of what lies over the slab to what lies over the
level, the second a motion that commutes with the deck transformations and takes what lies over
the core into what lies over the cut side.

## Main results

* `Canon.CutFrame.exists_lift_level`: the lifted retraction to a level.
* `Canon.CutFrame.exists_lift_raise`: the lifted raising of the collar.
-/

noncomputable section

open Set Function Topology unitInterval
open scoped Manifold ContDiff

namespace Canon.CutFrame

variable {M W : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [TopologicalSpace W] {S : Set M} (D : CutFrame S) {p : W → M}

/-- **Moving along the fibres to a level, lifted.** -/
theorem exists_lift_level (hp : IsUniversalCover p) (e : Ioo (-3 : ℝ) 3) :
    ∃ P : C(↥(p ⁻¹' range D.slab), W), ∀ w : ↥(p ⁻¹' range D.slab), ∃ q, D.slab q = p w ∧
      p (P w) = D.slab (q.1, e) ∧ (q.2 = e → P w = (w : W)) := by
  let sl := D.isOpenEmbedding.toIsEmbedding.toHomeomorph
  have hmem : ∀ (τ : I) (t : Ioo (-3 : ℝ) 3), (1 - (τ : ℝ)) * t + τ * e ∈ Ioo (-3 : ℝ) 3 :=
    fun τ t => (convex_Ioo (-3 : ℝ) 3) t.2 e.2 (by linarith [τ.2.2]) τ.2.1 (by ring)
  let pr : C(↥(p ⁻¹' range D.slab), S × Ioo (-3 : ℝ) 3) := ⟨fun w => sl.symm ⟨p w, w.2⟩,
    sl.symm.continuous.comp
      ((hp.isCoveringMap.continuous.comp continuous_subtype_val).subtype_mk _)⟩
  let H : C(I × ↥(p ⁻¹' range D.slab), M) :=
    ⟨fun z => D.slab ((pr z.2).1, ⟨_, hmem z.1 (pr z.2).2⟩),
      D.isOpenEmbedding.continuous.comp (by fun_prop)⟩
  have hpr : ∀ w, D.slab (pr w) = p w := fun w =>
    congrArg Subtype.val (sl.apply_symm_apply ⟨p w, w.2⟩)
  have h0 : ∀ w, H (0, w) = p ((⟨Subtype.val, continuous_subtype_val⟩ :
      C(↥(p ⁻¹' range D.slab), W)) w) := fun w => by
    show D.slab _ = p w
    rw [← hpr]
    exact congrArg D.slab (Prod.ext rfl (Subtype.ext (by simp)))
  let G := hp.isCoveringMap.liftHomotopy H
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(p ⁻¹' range D.slab), W)) h0
  have hG : ∀ z, p (G z) = H z :=
    congrFun (hp.isCoveringMap.liftHomotopy_lifts H ⟨Subtype.val, continuous_subtype_val⟩ h0)
  refine ⟨⟨fun w => G (1, w), by fun_prop⟩, fun w => ⟨pr w, hpr w, ?_, fun hw => ?_⟩⟩
  · show p (G (1, w)) = _
    rw [hG]
    exact congrArg D.slab (Prod.ext rfl (Subtype.ext (by simp)))
  · have hc := hp.isCoveringMap.eq_of_comp_eq (g₁ := fun τ => G (τ, w)) (g₂ := fun _ => (w : W))
      (by fun_prop) continuous_const (funext fun τ => ?_) 0
      (hp.isCoveringMap.liftHomotopy_zero H _ h0 w)
    · exact congrFun hc 1
    · show p (G (τ, w)) = p w
      rw [hG, ← hpr w]
      exact congrArg D.slab (Prod.ext rfl (Subtype.ext (by rw [hw]; ring)))

variable [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]

/-- **Raising the collar, lifted.** At time `τ` the heights are at least `τ` times the depth. What
is as high stays, and at the end the core is in the cut side. -/
theorem exists_lift_raise (hp : IsUniversalCover p) :
    ∃ G : C(I × W, W), (∀ w, G (0, w) = w) ∧
      (∀ (δ : deckTransformations p) z, G (z.1, δ • z.2) = δ • G z) ∧
      (∀ (τ : I) w q, D.collar q = p w → ∃ t : Ico (0 : ℝ) 1,
        (t : ℝ) = max (q.2 : ℝ) (τ * D.depth) ∧ p (G (τ, w)) = D.collar (q.1, t)) ∧
      (∀ (τ : I) w, p w ∉ D.collar '' {q | (q.2 : ℝ) ≤ D.depth} → G (τ, w) = w) ∧
      ∀ w, p w ∈ D.cutCore → 1 / 2 ≤ D.cutFunction (p (G (1, w))) := by
  have hc := hp.isCoveringMap
  have hco := D.isCollar.isOpenEmbedding
  have hlt : ∀ (τ : I) (t : Ico (0 : ℝ) 1), max (t : ℝ) (τ * D.depth) ∈ Ico (0 : ℝ) 1 :=
    fun τ t => ⟨le_max_of_le_left t.2.1,
      max_lt t.2.2 ((mul_le_of_le_one_left D.depth_pos.le τ.2.2).trans_lt D.depth_lt)⟩
  let j : I × (manifoldBoundary 3 M × Ico (0 : ℝ) 1) → I × M := Prod.map id D.collar
  have hj : IsOpenEmbedding j := IsOpenEmbedding.id.prodMap hco
  let g : I × (manifoldBoundary 3 M × Ico (0 : ℝ) 1) → M := fun z =>
    D.collar (z.2.1, ⟨_, hlt z.1 z.2.2⟩)
  let R : C(I × M, M) := ⟨extend j g Prod.snd,
    continuous_extend_of_isOpenEmbedding hj (hco.continuous.comp (by fun_prop))
      continuous_snd ((D.isCompact_collar_le D.depth_lt).isClosed.preimage continuous_snd)
      (fun z ⟨q, _, hq⟩ => ⟨(z.1, q), Prod.ext rfl hq⟩)
      fun z hz => congrArg D.collar (Prod.ext rfl (Subtype.ext (max_eq_left
        ((mul_le_of_le_one_left D.depth_pos.le z.1.2.2).trans
          (le_of_not_ge fun hle => hz ⟨z.2, hle, rfl⟩)))))⟩
  have hin : ∀ τ q, R (τ, D.collar q) = g (τ, q) := fun τ q => hj.injective.extend_apply g _ (τ, q)
  have hfix : ∀ τ m, m ∉ D.collar '' {q | (q.2 : ℝ) ≤ D.depth} → R (τ, m) = m := fun τ m hm => by
    by_cases h : m ∈ range D.collar
    · obtain ⟨q, rfl⟩ := h
      rw [hin]
      exact congrArg D.collar (Prod.ext rfl (Subtype.ext (max_eq_left
        ((mul_le_of_le_one_left D.depth_pos.le τ.2.2).trans
          (le_of_not_ge fun hle => hm ⟨q, hle, rfl⟩)))))
    · exact extend_apply' g _ _ fun ⟨q, hq⟩ => h ⟨q.2, congrArg Prod.snd hq⟩
  let H : C(I × W, M) := R.comp ⟨fun z => (z.1, p z.2), by have := hc.continuous; fun_prop⟩
  have h0 : ∀ w, H (0, w) = p (ContinuousMap.id W w) := fun w => by
    show R (0, p w) = p w
    by_cases h : p w ∈ range D.collar
    · obtain ⟨q, hq⟩ := h
      rw [← hq, hin]
      exact congrArg D.collar (Prod.ext rfl (Subtype.ext (by simp [q.2.2.1])))
    · exact hfix 0 _ fun h' => h (image_subset_range _ _ h')
  let G := hc.liftHomotopy H (ContinuousMap.id W) h0
  have hG : ∀ z, p (G z) = R (z.1, p z.2) :=
    congrFun (hc.liftHomotopy_lifts H (ContinuousMap.id W) h0)
  have hG0 : ∀ w, G (0, w) = w := hc.liftHomotopy_zero H (ContinuousMap.id W) h0
  refine ⟨G, hG0, fun δ z => ?_, fun τ w q hq => ⟨_, rfl, by rw [hG, ← hq, hin]⟩,
    fun τ w hw => ?_, fun w hw => ?_⟩
  · have hcδ : Continuous fun e : W => δ • e := δ.1.continuous
    refine congrFun (hc.eq_of_comp_eq (g₁ := fun τ => G (τ, δ • z.2))
      (g₂ := fun τ => δ • G (τ, z.2)) (by fun_prop) (hcδ.comp (by fun_prop)) (funext fun τ => ?_)
      0 ?_) z.1
    · show p (G _) = p (δ • G _)
      rw [hG, show p (δ • G (τ, z.2)) = p (G (τ, z.2)) from δ.2 _, hG]
      exact congrArg (fun m => R (τ, m)) (δ.2 z.2)
    · show G (0, δ • z.2) = δ • G (0, z.2)
      rw [hG0, hG0]
  · exact congrFun (hc.eq_of_comp_eq (g₁ := fun τ' => G (τ', w)) (g₂ := fun _ => w)
      (by fun_prop) continuous_const (funext fun τ' => by
        show p (G (τ', w)) = p w
        rw [hG, hfix τ' _ hw]) 0 (hG0 w)) τ
  · rw [hG, cutFunction]
    by_cases hcw : p w ∈ D.collar '' {q | (q.2 : ℝ) ≤ D.depth}
    · obtain ⟨q, hq, hqw⟩ := hcw
      replace hq : (q.2 : ℝ) ≤ D.depth := hq
      rw [← hqw] at hw ⊢
      have ht : max (q.2 : ℝ) (((1 : I) : ℝ) * D.depth) = D.depth := by simpa using hq
      have hq' : ((q.1, (⟨_, hlt 1 q.2⟩ : Ico (0 : ℝ) 1)) :
          manifoldBoundary 3 M × Ico (0 : ℝ) 1).2.1 ≤ D.depth := ht.le
      rw [hin, D.collarFactor_collar, collarProfile_eq_one D.depth_pos ht.ge, one_mul,
        D.half_le_slabFactor_iff, D.collar_mem_cutCore_iff hq']
      exact (D.collar_mem_cutCore_iff hq).1 hw
    · rw [hfix 1 _ hcw, D.collarFactor_eq_one hcw, one_mul, D.half_le_slabFactor_iff]
      exact hw

end Canon.CutFrame

end
