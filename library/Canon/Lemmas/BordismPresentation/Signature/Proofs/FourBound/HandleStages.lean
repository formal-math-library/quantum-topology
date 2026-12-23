/-
The handles of a surgery done in two stages.
-/
import Canon.Lemmas.BordismPresentation.Signature.FourBound.LineShift
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.HandleGerm
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.NeckLine
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.StageTubes

/-!
# The handles of a surgery in two stages

Let surgery on two sets of tubes be done at once, or first on one set and then on the other.  The
handles of the whole fill exactly the union of the handles of the stages, glued along the end
between them: the heights are shifted along the glued line so that the first handles sit around
its `0` and the second around its `3`.

## Main results

* `BordismPresentation.Signature.eq_of_eqOn_compl_cores`: continuous maps equal off the cores.
* `BordismPresentation.Signature.IsHandleModel.exists_stageMap`: the map of the union.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter
open Canon (IsFramedSurgeryGluing coreCircle circleDir norm_mul_circleDir)
open Canon.RokhlinTrace (handleTube)

noncomputable section

namespace BordismPresentation.Signature

open BordismB

/-- Continuous maps that agree off the cores of tubes agree everywhere. -/
theorem eq_of_eqOn_compl_cores {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {ι : Type*} {τ : ι → Circle × ℂ → X} (hτ : ∀ i, Continuous (τ i))
    (hoff : ∀ i (q : Circle × ℂ), q.2 ≠ 0 → τ i q ∉ ⋃ j, coreCircle (τ j)) {f g : X → Y}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ x, x ∉ (⋃ j, coreCircle (τ j)) → f x = g x) :
    f = g := funext fun x => by
  by_cases hx : x ∈ ⋃ j, coreCircle (τ j)
  · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hx
    exact congrFun (Continuous.ext_on ((dense_compl_singleton (0 : ℂ)).preimage isOpenMap_snd)
      (hf.comp (hτ i)) (hg.comp (hτ i)) fun q hq => h _ (hoff i q hq)) (z, 0)
  · exact h x hx

/-- Levels read in other coordinates and mapped on: a local diffeomorphism which preserves
orientation where the three maps do. -/
theorem isLocalDiffeomorphAt_preservesAt_levels {M M' : ClosedOrientedManifold 3} {Z W : Type*}
    [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) Z] [IsManifold (𝓡 4) ∞ Z]
    [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W]
    {oZ : Manifold.Orientation (𝓡 4) Z} {oW : Manifold.Orientation (𝓡 4) W} {g : Z → W}
    {left : ℝ × M'.carrier → Z} {φ : ℝ → ℝ} {ψ : M.carrier → M'.carrier} {q : ℝ × M.carrier}
    (hg : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ g) (hgp : oZ.Preserves oW g)
    (hl : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ left (φ q.1, ψ q.2))
    (hlp : (Manifold.lineOrientation.prod M'.orientation).PreservesAt oZ left (φ q.1, ψ q.2))
    (hφ : IsLineChange φ q.1) (hψ : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ q.2)
    (hψp : M.orientation.PreservesAt M'.orientation ψ q.2) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞
        (fun q => g (left (φ q.1, ψ q.2))) q ∧
      (Manifold.lineOrientation.prod M.orientation).PreservesAt oW
        (fun q => g (left (φ q.1, ψ q.2))) q := by
  have hm : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (Prod.map φ ψ) q :=
    hφ.1.prodMap hψ
  have hgl : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (g ∘ left) (φ q.1, ψ q.2) :=
    hl.comp (𝓡 4) W (hg _)
  refine ⟨hm.comp (𝓡 4) W hgl, ((hgp _).comp hlp ((hg _).mdifferentiableAt (by simp))
    (hl.mdifferentiableAt (by simp))).comp (f := Prod.map φ ψ) (hφ.2.prodMap hψp
      (hφ.1.mdifferentiableAt (by simp)) (hψ.mdifferentiableAt (by simp)))
    (hgl.mdifferentiableAt (by simp)) (hm.mdifferentiableAt (by simp))⟩

namespace IsHandleModel

variable {ρ : ℝ → ℝ} {N₀ N₁ N₂ : ClosedOrientedManifold 3} {ι₁ ι₂ : Type*}
  {τ₁ : ι₁ → Circle × ℂ → N₀.carrier} {σ₁ : ι₁ → Circle × ℂ → N₁.carrier}
  {ψ₁ : N₀.carrier → N₁.carrier} {H₁ : EndCobordism N₀ N₁}
  {left₁ : ℝ × N₀.carrier → H₁.carrier} {handle₁ : ι₁ → ℂ × ℂ → H₁.carrier}
  {τ₂ : ι₂ → Circle × ℂ → N₁.carrier} {σ₂ : ι₂ → Circle × ℂ → N₂.carrier}
  {ψ₂ : N₁.carrier → N₂.carrier} {H₂ : EndCobordism N₁ N₂}
  {left₂ : ℝ × N₁.carrier → H₂.carrier} {handle₂ : ι₂ → ℂ × ℂ → H₂.carrier}
  {τ₁₂ : ι₂ → Circle × ℂ → N₀.carrier} {σ : ι₁ ⊕ ι₂ → Circle × ℂ → N₂.carrier}
  {ψ : N₀.carrier → N₂.carrier} {H : EndCobordism N₀ N₂}
  {left : ℝ × N₀.carrier → H.carrier} {handle : ι₁ ⊕ ι₂ → ℂ × ℂ → H.carrier}

/-- **The handles of two stages are those of the whole**: two cobordisms of handles, in any
manifold and meeting on the end between them alone, are covered by the cobordism of the handles of
the whole, which carries its ends to theirs. -/
theorem exists_stageMap (h₁ : IsHandleModel ρ τ₁ σ₁ ψ₁ H₁ left₁ handle₁)
    (h₂ : IsHandleModel ρ τ₂ σ₂ ψ₂ H₂ left₂ handle₂)
    (h : IsHandleModel ρ (Sum.elim τ₁ τ₁₂) σ ψ H left handle)
    (hτ : ∀ j, τ₂ j = ψ₁ ∘ τ₁₂ j)
    (hψ : ∀ p, p ∉ (⋃ c, coreCircle (Sum.elim τ₁ τ₁₂ c)) → ψ p = ψ₂ (ψ₁ p))
    {W : Type*} [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
    [IsManifold (𝓡 4) ∞ W] (oW : Manifold.Orientation (𝓡 4) W)
    (g₁ : H₁.carrier → W) (g₂ : H₂.carrier → W)
    (hg₁ : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ g₁) (hg₂ : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ g₂)
    (hi₁ : Injective g₁) (hi₂ : Injective g₂) (hp₁ : H₁.orientation.Preserves oW g₁)
    (hp₂ : H₂.orientation.Preserves oW g₂)
    (hglue : ∀ q, g₁ (H₁.outMap q) = g₂ (H₂.inMap q))
    (hmeet : ∀ z z', g₁ z = g₂ z' → z ∈ range H₁.outMap) :
    ∃ G : H.carrier → W, IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ G ∧
      H.orientation.Preserves oW G ∧ Injective G ∧ range G = range g₁ ∪ range g₂ ∧
      (∀ t p, t ≤ -5 → G (H.inMap (t, p)) = g₁ (H₁.inMap (t, p))) ∧
      ∀ t y, 2 < t → G (H.outMap (t, y)) = g₂ (H₂.outMap (t, y)) := by
  classical
  have hρ := h.profile
  obtain ⟨φ, φ', U, hU, hφU, hφ'U, hφlow, hφ'high, hφ, hφ', hφc, hφ'c⟩ := hρ.exists_neckLine
  have he := hρ.pos (-1)
  have he1 := hρ.le_one (show (-1 : ℝ) ≤ 1 by norm_num)
  have hUlt : ∀ t, 0 < U t ∧ U t < 3 := fun t => hU.subset (mem_range_self t)
  set C := ⋃ c, coreCircle (Sum.elim τ₁ τ₁₂ c)
  set C₁ := ⋃ a, coreCircle (τ₁ a)
  set C₂ := ⋃ j, coreCircle (τ₂ j)
  have hC₁ : ∀ {p}, p ∉ C → p ∉ C₁ := fun {p} hp hm => by
    obtain ⟨a, ha⟩ := mem_iUnion.1 hm
    exact hp (mem_iUnion.2 ⟨.inl a, ha⟩)
  have hτ₁₂ : ∀ j q, τ₁₂ j q ∉ C₁ := fun j q hm =>
    IsFramedSurgeryGluing.range_subset_compl h.gluing j (mem_range_self q) hm
  have hC₂ : ∀ {p}, p ∉ C₁ → (ψ₁ p ∉ C₂ ↔ p ∉ C) := fun hp =>
    h₁.map_notMem_cores_iff h.gluing hτ hp
  have hσ₁ : ∀ a q, σ₁ a q ∉ C₂ := h₁.newTube_notMem_cores h.gluing hτ
  obtain ⟨w, w', δ, hδ, hw, hw', hwI, hw'I, hww', hw1, hw'1, hw0⟩ :=
    h₁.exists_stage_weights h.gluing
  let K : ℝ × N₀.carrier → ℝ := fun q => shiftHeight (w q.2) q.1
  let K' : ℝ × N₁.carrier → ℝ := fun q => shiftHeight (w' q.2) q.1
  have hKs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ K :=
    contDiff_shiftHeight.contMDiff.comp ((hw.comp contMDiff_snd).prodMk_space contMDiff_fst)
  have hK's : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ K' :=
    contDiff_shiftHeight.contMDiff.comp ((hw'.comp contMDiff_snd).prodMk_space contMDiff_fst)
  have hKd : ∀ p v, 0 < deriv (fun s => K (s, p)) v := fun p v => deriv_shiftHeight_pos (hwI p) v
  have hK'd : ∀ p v, 0 < deriv (fun s => K' (s, p)) v := fun p v =>
    deriv_shiftHeight_pos (hw'I p) v
  -- the two stages on the glued line
  let B : ℝ × N₀.carrier → W := fun q => g₁ (left₁ (φ q.1, q.2))
  let B' : ℝ × N₁.carrier → W := fun q => g₂ (left₂ (φ' q.1, q.2))
  let P : ℝ × N₀.carrier → W := fun q => if q.1 < 3 then B q else B' (q.1, ψ₁ q.2)
  have hkey : ∀ t p, p ∉ C₁ → g₁ (H₁.outMap (t, ψ₁ p)) = B (U t, p) := fun t p hp => by
    rw [h₁.outMap_eq t p hp, ← hφU]
  have hkey' : ∀ t y, y ∉ C₂ → g₁ (H₁.outMap (t, y)) = B' (U t, y) := fun t y hy => by
    rw [hglue, h₂.inMap_eq t y hy, ← hφ'U]
  have hBB : ∀ u p, 0 < u → u < 3 → p ∉ C → B (u, p) = B' (u, ψ₁ p) := fun u p hu hu' hp => by
    obtain ⟨t, rfl⟩ := hU.ge ⟨hu, hu'⟩
    exact (hkey t p (hC₁ hp)).symm.trans (hkey' t _ ((hC₂ (hC₁ hp)).2 hp))
  have hPB' : ∀ u p, 0 < u → p ∉ C → P (u, p) = B' (u, ψ₁ p) := fun u p hu hp => by
    simp only [P]
    split_ifs with hlt
    exacts [hBB u p hu hlt hp, rfl]
  have hPB : ∀ u p, u < 3 → P (u, p) = B (u, p) := fun u p hu => if_pos hu
  have hBd : ∀ u p, u < 3 → p ∉ C₁ → IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ B (u, p) ∧
      (Manifold.lineOrientation.prod N₀.orientation).PreservesAt oW B (u, p) := fun u p hu hp =>
    isLocalDiffeomorphAt_preservesAt_levels (ψ := id) hg₁ hp₁
      (h₁.isLocalDiffeomorphAt_left _ _ hp) (h₁.preservesAt_left _ _ hp) (hφc u hu)
      ((Diffeomorph.refl (𝓡 3) N₀.carrier ∞).isLocalDiffeomorph p)
      (Manifold.Orientation.preservesAt_id _ _)
  have hB'd : ∀ u y, 0 < u → y ∉ C₂ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ B' (u, y) ∧
      (Manifold.lineOrientation.prod N₁.orientation).PreservesAt oW B' (u, y) := fun u y hu hy =>
    isLocalDiffeomorphAt_preservesAt_levels (ψ := id) hg₂ hp₂
      (h₂.isLocalDiffeomorphAt_left _ _ hy) (h₂.preservesAt_left _ _ hy) (hφ'c u hu)
      ((Diffeomorph.refl (𝓡 3) N₁.carrier ∞).isLocalDiffeomorph y)
      (Manifold.Orientation.preservesAt_id _ _)
  have hPd : ∀ u p, p ∉ C → IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ P (u, p) ∧
      (Manifold.lineOrientation.prod N₀.orientation).PreservesAt oW P (u, p) := fun u p hp => by
    rcases lt_or_ge u 3 with hu | hu
    · have hev : B =ᶠ[𝓝 (u, p)] P := by
        filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
          (show (u, p).1 < 3 from hu)] with q hq using (hPB q.1 q.2 hq).symm
      exact ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hBd u p hu (hC₁ hp)).1 hev,
        (hBd u p hu (hC₁ hp)).2.congr_of_eventuallyEq hev⟩
    · have hy := (hC₂ (hC₁ hp)).2 hp
      obtain ⟨hd, ho⟩ := isLocalDiffeomorphAt_preservesAt_levels (q := (u, p)) (φ := φ') (ψ := ψ₁)
        hg₂ hp₂ (h₂.isLocalDiffeomorphAt_left _ _ hy) (h₂.preservesAt_left _ _ hy)
        (hφ'c u (by linarith)) (h₁.gluing.isLocalDiffeomorphAt (hC₁ hp))
        ((Manifold.Orientation.preservesAt_iff_other _ _ _ _).2
          (h₁.gluing.preservesOrientationAt (hC₁ hp)))
      have hev : (fun q : ℝ × N₀.carrier => g₂ (left₂ (φ' q.1, ψ₁ q.2))) =ᶠ[𝓝 (u, p)] P := by
        filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
          (show 0 < (u, p).1 by linarith),
          (h.gluing.isOpen_compl_core.preimage continuous_snd).mem_nhds
            (show (u, p).2 ∈ Cᶜ from hp)] with q hq hq'
        exact (hPB' q.1 q.2 hq hq').symm
      exact ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hd hev,
        ho.congr_of_eventuallyEq hev⟩
  let fL : ℝ × N₀.carrier → W := fun q => P (K q, q.2)
  -- the handles
  let old : ∀ a : ι₁ ⊕ ι₂, ℂ × ℂ → ℝ × N₀.carrier := fun a x =>
    ((handleTube x).2, Sum.elim τ₁ τ₁₂ a (handleTube x).1)
  let new : ι₁ → ℂ × ℂ → ℝ × N₁.carrier := fun a x =>
    ((handleTube x).2, σ₁ a (circleDir x.2, (‖x.2‖ : ℂ) * x.1))
  let fH : ι₁ ⊕ ι₂ → ℂ × ℂ → W := fun c x => match c with
    | .inl a =>
      if (handleTube x).2 < ρ (-1) ∧ ‖x.1‖ * ‖x.2‖ < δ then g₁ (handle₁ a x)
      else if 0 < (handleTube x).2 then B' (K' (new a x), (new a x).2) else fL (old (.inl a) x)
    | .inr j =>
      if -ρ (-1) < (handleTube x).2 ∧ ‖x.1‖ * ‖x.2‖ < δ then g₂ (handle₂ j x)
      else if (handleTube x).2 < 0 then B (K (old (.inr j) x), (old (.inr j) x).2)
      else fL (old (.inr j) x)
  have hth : ∀ x : ℂ × ℂ, ‖(handleTube x).1.2‖ = ‖x.1‖ * ‖x.2‖ := fun x => by simp [handleTube]
  have hthnew : ∀ x : ℂ × ℂ, ‖((circleDir x.2, (‖x.2‖ : ℂ) * x.1) : Circle × ℂ).2‖ =
      ‖x.1‖ * ‖x.2‖ := fun x => by simp [mul_comm]
  have hpos : ∀ a x, 0 < (handleTube x).2 → fH (.inl a) x = B' (K' (new a x), (new a x).2) :=
    fun a x hx => by
    simp only [fH]
    split_ifs with hA
    · obtain ⟨t, ht, htx⟩ := h₁.handle_eq_outMap a x hx
      rw [htx, hkey' t _ (hσ₁ _ _)]
      have hUt : U t = (handleTube x).2 := hφ.injOn (hUlt t).2
        (show (handleTube x).2 < 3 by linarith [hA.1]) (by rw [hφU, ht, hφlow _ hA.1])
      show B' (U t, _) = B' (shiftHeight _ _, _)
      rw [hw'1 a _ (by rw [hthnew]; exact hA.2),
        shiftHeight_one_of_le (by linarith [hA.1]), hUt]
    · rfl
  have hneg : ∀ j x, (handleTube x).2 < 0 →
      fH (.inr j) x = B (K (old (.inr j) x), (old (.inr j) x).2) := fun j x hx => by
    simp only [fH]
    split_ifs with hA
    · obtain ⟨t, ht, htx⟩ := h₂.handle_eq_inMap j x hx
      rw [htx, ← hglue, hτ]
      show g₁ (H₁.outMap (t, ψ₁ (τ₁₂ j _))) = B (shiftHeight (w (τ₁₂ j _)) _, τ₁₂ j _)
      rw [hkey t _ (hτ₁₂ _ _), hw0 j _ (by rw [hth]; exact hA.2),
        shiftHeight_zero_of_ge (by linarith [hA.1])]
      have hUt : U t = (handleTube x).2 + 3 := hφ'.injOn (hUlt t).1
        (show 0 < (handleTube x).2 + 3 by linarith [hA.1])
        (by rw [hφ'U, ht, hφ'high _ (by linarith [hA.1])]; ring)
      rw [hUt]
    · rfl
  have hnotC : ∀ c {x : ℂ × ℂ}, x.1 ≠ 0 → x.2 ≠ 0 → (old c x).2 ∉ C := fun c x hx1 hx2 =>
    h.tube_notMem c (mul_ne_zero (by simpa using hx1) hx2)
  have hcompat : ∀ c (x : ℂ × ℂ), x.1 ≠ 0 → x.2 ≠ 0 →
      fH c x = fL ((handleTube x).2, Sum.elim τ₁ τ₁₂ c (handleTube x).1) := by
    intro c x hx1 hx2
    obtain a | j := c
    · have hC : τ₁ a (handleTube x).1 ∉ C := hnotC (.inl a) hx1 hx2
      rcases lt_or_ge 0 (handleTube x).2 with hx | hx
      · rw [hpos a x hx]
        have hy : (new a x).2 = ψ₁ (τ₁ a (handleTube x).1) := by
          show σ₁ a _ = _
          exact (congrArg (σ₁ a) (exchangeCircles_handleTube hx1 hx2)).symm.trans
            (h₁.gluing.gluing a (handleTube x).1.1 _ (mul_ne_zero (by simpa using hx1) hx2)).symm
        show _ = P (shiftHeight (w (τ₁ a (handleTube x).1)) _, τ₁ a (handleTube x).1)
        rw [hPB' _ _ (hx.trans_le (shiftHeight_mem_Icc (hwI _) _).1) hC,
          ← hww' _ (hC₁ hC), ← hy]
      · simp only [fH]
        split_ifs with hA h0
        · rw [h₁.handle_eq_left a x hx1 hx2]
          show _ = P (shiftHeight (w (τ₁ a (handleTube x).1)) _, τ₁ a (handleTube x).1)
          rw [hw1 a _ (by rw [hth]; exact hA.2), shiftHeight_one_of_le (by linarith),
            hPB _ _ (by linarith)]
          show _ = g₁ (left₁ (φ _, _))
          rw [hφlow _ hA.1]
        · linarith
        · rfl
    · have hC : τ₁₂ j (handleTube x).1 ∉ C := hnotC (.inr j) hx1 hx2
      rcases lt_or_ge (handleTube x).2 0 with hx | hx
      · rw [hneg j x hx]
        exact (hPB _ _ (lt_of_le_of_lt (shiftHeight_mem_Icc (hwI _) _).2
          (by show (handleTube x).2 + 3 < 3; linarith))).symm
      · simp only [fH]
        split_ifs with hA h0
        · rw [h₂.handle_eq_left j x hx1 hx2, hτ]
          show _ = P (shiftHeight (w (τ₁₂ j (handleTube x).1)) _, τ₁₂ j (handleTube x).1)
          rw [hw0 j _ (by rw [hth]; exact hA.2), shiftHeight_zero_of_ge (by linarith),
            hPB' _ _ (by linarith) hC]
          show _ = g₂ (left₂ (φ' _, _))
          rw [hφ'high _ (by linarith), add_sub_cancel_right]
          rfl
        · linarith
        · rfl
  have hLd : ∀ v p, p ∉ C →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ fL (v, p) ∧
      (Manifold.lineOrientation.prod N₀.orientation).PreservesAt oW fL (v, p) := fun v p hp => by
    have hs := isLocalDiffeomorphAt_lineShift hKs hKd (v, p)
    exact ⟨hs.comp (𝓡 4) W (hPd (K (v, p)) p hp).1, (hPd (K (v, p)) p hp).2.comp
      (f := fun q => (K q, q.2))
      (preservesAt_lineShift _ hKs hKd (a := -5)
        (fun v p hv => shiftHeight_of_le _ hv) (v, p))
      ((hPd (K (v, p)) p hp).1.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))⟩
  have hoff : ∀ c (x : ℂ × ℂ), x.1 ≠ 0 → x.2 ≠ 0 →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ (fH c) x := fun c x hx1 hx2 => by
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((isLocalDiffeomorphAt_tubeHeight (h.gluing.link.tube c).isLocalDiffeomorph hx1).comp _ _
        (hLd _ _ (hnotC c hx1 hx2)).1) ?_
    filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds hx1,
      (isOpen_ne.preimage continuous_snd).mem_nhds hx2] with y hy1 hy2
    exact (hcompat c y hy1 hy2).symm
  have hheight : Continuous fun x : ℂ × ℂ => (handleTube x).2 := by
    show Continuous fun x : ℂ × ℂ => ‖x.2‖ ^ 2 - ‖x.1‖ ^ 2
    fun_prop
  have hprod : Continuous fun x : ℂ × ℂ => ‖x.1‖ * ‖x.2‖ := by fun_prop
  have hne : ∀ x : ℂ × ℂ, ¬ ‖x.1‖ * ‖x.2‖ < δ → x.1 ≠ 0 ∧ x.2 ≠ 0 := fun x hx => by
    constructor <;> exact fun h0 => hx (by simpa [h0] using hδ)
  have hHd : ∀ c, IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ (fH c) := by
    rintro (a | j) x
    · by_cases hA : (handleTube x).2 < ρ (-1) ∧ ‖x.1‖ * ‖x.2‖ < δ
      · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
          ((h₁.isLocalDiffeomorph_handle a x).comp (𝓡 4) W (hg₁ _)) ?_
        filter_upwards [((isOpen_lt hheight continuous_const).inter
          (isOpen_lt hprod continuous_const)).mem_nhds hA] with y hy
        exact (if_pos hy).symm
      rcases lt_or_ge 0 (handleTube x).2 with hx | hx
      · have hx2 : x.2 ≠ 0 := fun h0 => by
          have : (handleTube x).2 ≤ 0 := by simp [handleTube, h0]
          linarith
        have hcoord : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (new a) x := by
          refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
            ((((ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).toDiffeomorph.isLocalDiffeomorph x).comp _ _
              (isLocalDiffeomorphAt_tubeHeight (x := x.swap)
                (h₁.gluing.newTube_isLocalDiffeomorph a) hx2)).comp _ _
              (((ContinuousLinearEquiv.neg ℝ).toDiffeomorph.isLocalDiffeomorph _).prodMap
                ((Diffeomorph.refl (𝓡 3) N₁.carrier ∞).isLocalDiffeomorph _)))
            (Eventually.of_forall fun y => ?_)
          refine Prod.ext ?_ rfl
          show -(‖y.1‖ ^ 2 - ‖y.2‖ ^ 2) = ‖y.2‖ ^ 2 - ‖y.1‖ ^ 2
          ring
        refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
          ((hcoord.comp _ _ (isLocalDiffeomorphAt_lineShift hK's hK'd _)).comp _ _
            (hB'd _ _ (hx.trans_le (shiftHeight_mem_Icc (hw'I _) _).1) (hσ₁ _ _)).1) ?_
        filter_upwards [(isOpen_lt continuous_const hheight).mem_nhds hx] with y hy
        exact (hpos a y hy).symm
      · obtain ⟨hx1, hx2⟩ := hne x fun h' => hA ⟨hx.trans_lt he, h'⟩
        exact hoff (.inl a) x hx1 hx2
    · by_cases hA : -ρ (-1) < (handleTube x).2 ∧ ‖x.1‖ * ‖x.2‖ < δ
      · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
          ((h₂.isLocalDiffeomorph_handle j x).comp (𝓡 4) W (hg₂ _)) ?_
        filter_upwards [((isOpen_lt continuous_const hheight).inter
          (isOpen_lt hprod continuous_const)).mem_nhds hA] with y hy
        exact (if_pos hy).symm
      rcases lt_or_ge (handleTube x).2 0 with hx | hx
      · have hx1 : x.1 ≠ 0 := fun h0 => by
          have : 0 ≤ (handleTube x).2 := by simp [handleTube, h0]
          linarith
        refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
          (((isLocalDiffeomorphAt_tubeHeight (h.gluing.link.tube (.inr j)).isLocalDiffeomorph
            hx1).comp _ _ (isLocalDiffeomorphAt_lineShift hKs hKd _)).comp _ _
            (hBd _ _ (lt_of_le_of_lt (shiftHeight_mem_Icc (hwI _) _).2
              (by show (handleTube x).2 + 3 < 3; linarith)) (hτ₁₂ j _)).1) ?_
        filter_upwards [(isOpen_lt hheight continuous_const).mem_nhds hx] with y hy
        exact (hneg j y hy).symm
      · obtain ⟨hx1, hx2⟩ := hne x fun h' => hA ⟨(neg_lt_zero.2 he).trans_le hx, h'⟩
        exact hoff (.inr j) x hx1 hx2
  obtain ⟨G, hGl, hGh, hGd, hGp, hGi⟩ := h.exists_desc oW fL fH hcompat
    (fun v p hp => (hLd v p hp).1) hHd fun v p hp => (hLd v p hp).2
  -- values on the axes
  have haxis : ∀ c (x : ℂ × ℂ), (x.1 = 0 ∨ x.2 = 0) →
      (∃ a, c = .inl a ∧ x.2 = 0 ∧ fH c x = g₁ (handle₁ a x)) ∨
      (∃ a, c = .inl a ∧ x.1 = 0 ∧ 0 < K' (new a x) ∧
        fH c x = B' (K' (new a x), σ₁ a (circleDir x.2, 0))) ∨
      (∃ j, c = .inr j ∧ x.1 = 0 ∧ fH c x = g₂ (handle₂ j x)) ∨
      ∃ j, c = .inr j ∧ x.2 = 0 ∧ K (old (.inr j) x) < 3 ∧
        fH c x = B (K (old (.inr j) x), τ₁₂ j (circleDir x.1, 0)) := by
    intro c x hx
    have hp0 : ‖x.1‖ * ‖x.2‖ < δ := by rcases hx with h0 | h0 <;> simpa [h0] using hδ
    obtain a | j := c
    · by_cases h2 : x.2 = 0
      · exact .inl ⟨a, rfl, h2, if_pos ⟨lt_of_le_of_lt (by simp [handleTube, h2]) he, hp0⟩⟩
      · have h1 := hx.resolve_right h2
        have hh : 0 < (handleTube x).2 := by simp [handleTube, h1, h2]
        refine .inr (.inl ⟨a, rfl, h1, hh.trans_le (shiftHeight_mem_Icc (hw'I _) _).1, ?_⟩)
        rw [hpos a x hh]
        simp [new, h1]
    · by_cases h1 : x.1 = 0
      · exact .inr (.inr (.inl ⟨j, rfl, h1, if_pos ⟨(neg_lt_zero.2 he).trans_le
          (by simp [handleTube, h1]), hp0⟩⟩))
      · have h2 := hx.resolve_left h1
        have hh : (handleTube x).2 < 0 := by simp [handleTube, h1, h2]
        refine .inr (.inr (.inr ⟨j, rfl, h2, lt_of_le_of_lt (shiftHeight_mem_Icc (hwI _) _).2
          (by show (handleTube x).2 + 3 < 3; linarith), ?_⟩))
        rw [hneg j x hh]
        simp [old, handleTube, h2]
  have hBB' : ∀ {u u' p y}, u < 3 → 0 < u' → p ∉ C₁ → y ∉ C₂ → B (u, p) = B' (u', y) →
      u = u' ∧ y = ψ₁ p := fun {u u' p y} hu hu' hp hy e => by
    obtain ⟨⟨t, y₁⟩, hq⟩ := hmeet _ _ e
    obtain ⟨hv, rfl⟩ := h₁.of_left_eq_outMap hp hq.symm
    have e' : g₂ (H₂.inMap (t, ψ₁ p)) = g₂ (left₂ (φ' u', y)) := by rw [← hglue, hq]; exact e
    obtain ⟨hv', hy'⟩ := h₂.of_left_eq_inMap hy (hi₂ e').symm
    refine ⟨(hφ.injOn hu (hUlt t).2 (by rw [hφU]; exact hv)).trans
      (hφ'.injOn hu' (hUlt t).1 (by rw [hφ'U]; exact hv')).symm, hy'.symm⟩
  have hBi : ∀ {u u' p p'}, u < 3 → u' < 3 → p ∉ C₁ → p' ∉ C₁ → B (u, p) = B (u', p') →
      u = u' ∧ p = p' := fun {u u' p p'} hu hu' hp hp' e => by
    obtain ⟨hv, rfl⟩ := Prod.mk.inj (h₁.injOn_left hp hp' (hi₁ e))
    exact ⟨hφ.injOn hu hu' hv, rfl⟩
  have hB'i : ∀ {u u' y y'}, 0 < u → 0 < u' → y ∉ C₂ → y' ∉ C₂ → B' (u, y) = B' (u', y') →
      u = u' ∧ y = y' := fun {u u' y y'} hu hu' hy hy' e => by
    obtain ⟨hv, rfl⟩ := Prod.mk.inj (h₂.injOn_left hy hy' (hi₂ e))
    exact ⟨hφ'.injOn hu hu' hv, rfl⟩
  have hne₁ : ∀ a {x : ℂ × ℂ}, x.2 = 0 → ∀ z, g₁ (handle₁ a x) ≠ g₂ z := fun a x hx z e => by
    obtain ⟨q, hq⟩ := hmeet _ _ e
    exact h₁.handle_ne_outMap a hx q hq.symm
  have hne₂ : ∀ j {x : ℂ × ℂ}, x.1 = 0 → ∀ z, g₂ (handle₂ j x) ≠ g₁ z := fun j x hx z e => by
    obtain ⟨q, rfl⟩ := hmeet _ _ e.symm
    exact h₂.handle_ne_inMap j hx q (hi₂ (e.trans (hglue q)))
  have hcore : ∀ a z p, p ∉ C₁ → σ₁ a (z, 0) ≠ ψ₁ p := fun a z p hp e =>
    h₁.gluing.map_notMem_core hp a ⟨z, e⟩
  have hinj : Injective G := by
    refine hGi (fun q hq q' hq' e => ?_) (fun c c' x y hx hy e => ?_)
      fun c x v p hx hp e => ?_
    · have hKK : K q = K q' ∧ q.2 = q'.2 := by
        change P (K q, q.2) = P (K q', q'.2) at e
        rcases lt_or_ge (K q) 3 with hu | hu <;> rcases lt_or_ge (K q') 3 with hu' | hu'
        · rw [hPB _ _ hu, hPB _ _ hu'] at e
          exact hBi hu hu' (hC₁ hq) (hC₁ hq') e
        · rw [hPB _ _ hu, hPB' _ _ (by linarith) hq'] at e
          have := hBB' hu (by linarith) (hC₁ hq) ((hC₂ (hC₁ hq')).2 hq') e
          linarith [this.1]
        · rw [hPB' _ _ (by linarith) hq, hPB _ _ hu'] at e
          have := hBB' hu' (by linarith) (hC₁ hq') ((hC₂ (hC₁ hq)).2 hq) e.symm
          linarith [this.1]
        · rw [hPB' _ _ (by linarith) hq, hPB' _ _ (by linarith) hq'] at e
          obtain ⟨e1, e2⟩ := hB'i (by linarith) (by linarith) ((hC₂ (hC₁ hq)).2 hq)
            ((hC₂ (hC₁ hq')).2 hq') e
          exact ⟨e1, h₁.gluing.injOn (hC₁ hq) (hC₁ hq') e2⟩
      obtain ⟨e1, e2⟩ := hKK
      refine Prod.ext ((strictMono_shiftHeight (hwI q.2)).injective ?_) e2
      simpa only [K, ← e2] using e1
    · rcases haxis c x hx with ⟨a, rfl, hx', hf⟩ | ⟨a, rfl, hx', hu, hf⟩ | ⟨j, rfl, hx', hf⟩ |
          ⟨j, rfl, hx', hu, hf⟩ <;>
        rcases haxis c' y hy with ⟨b, rfl, hy', hf'⟩ | ⟨b, rfl, hy', hu', hf'⟩ |
          ⟨k, rfl, hy', hf'⟩ |
          ⟨k, rfl, hy', hu', hf'⟩ <;> rw [hf, hf'] at e
      · obtain ⟨rfl, rfl⟩ := h₁.handle_eq_handle a b x y hx (hi₁ e)
        exact ⟨rfl, rfl⟩
      · exact absurd e (hne₁ a hx' _)
      · exact absurd e (hne₁ a hx' _)
      · exact absurd (hi₁ e) (h₁.handle_ne_left a x _ _ hx (hτ₁₂ _ _))
      · exact absurd e.symm (hne₁ b hy' _)
      · obtain ⟨e1, e2⟩ := hB'i hu hu' (hσ₁ _ _) (hσ₁ _ _) e
        obtain ⟨rfl, ez⟩ := h₁.gluing.newTube_eq_core e2
        refine ⟨rfl, Prod.ext (hx'.trans hy'.symm) (eq_of_circleDir_eq ez ?_)⟩
        simp only [K', new, hx', hy', ez, mul_zero] at e1
        have h' := (strictMono_shiftHeight (hw'I _)).injective e1
        simpa [handleTube, hx', hy'] using h'
      · exact absurd (hi₂ e).symm (h₂.handle_ne_left k y _ _ hy (hσ₁ _ _))
      · exact absurd (hBB' hu' hu (hτ₁₂ _ _) (hσ₁ _ _) e.symm).2 (hcore _ _ _ (hτ₁₂ _ _))
      · exact absurd e (hne₂ j hx' _)
      · exact absurd (hi₂ e) (h₂.handle_ne_left j x _ _ hx (hσ₁ _ _))
      · obtain ⟨rfl, rfl⟩ := h₂.handle_eq_handle j k x y hx (hi₂ e)
        exact ⟨rfl, rfl⟩
      · exact absurd e (hne₂ j hx' _)
      · exact absurd (hi₁ e).symm (h₁.handle_ne_left b y _ _ hy (hτ₁₂ _ _))
      · exact absurd (hBB' hu hu' (hτ₁₂ _ _) (hσ₁ _ _) e).2 (hcore _ _ _ (hτ₁₂ _ _))
      · exact absurd e.symm (hne₂ k hy' _)
      · obtain ⟨e1, e2⟩ := hBi hu hu' (hτ₁₂ _ _) (hτ₁₂ _ _) e
        obtain rfl : j = k := by
          by_contra hjk
          exact disjoint_left.1 (h.gluing.link.disjoint (i := .inr j) (j := .inr k)
            (Sum.inr_injective.ne hjk)) (mem_range_self (_, (0 : ℂ))) ⟨_, e2.symm⟩
        have ez : circleDir x.1 = circleDir y.1 :=
          congrArg Prod.fst ((h.gluing.link.tube (.inr j)).isOpenEmbedding.injective e2)
        refine ⟨rfl, Prod.ext (eq_of_circleDir_eq ez ?_) (hx'.trans hy'.symm)⟩
        simp only [K, old, Sum.elim_inr, handleTube, hx', hy', ez, mul_zero] at e1
        simpa using (strictMono_shiftHeight (hwI _)).injective e1
    · change fH c x = P (K (v, p), p) at e
      rcases haxis c x hx with ⟨a, rfl, hx', hf⟩ | ⟨a, rfl, hx', hu, hf⟩ | ⟨j, rfl, hx', hf⟩ |
          ⟨j, rfl, hx', hu, hf⟩ <;> rw [hf] at e <;> rcases lt_or_ge (K (v, p)) 3 with hK | hK
      · rw [hPB _ _ hK] at e
        exact h₁.handle_ne_left a x _ _ hx (hC₁ hp) (hi₁ e)
      · rw [hPB' _ _ (by linarith) hp] at e
        exact hne₁ a hx' _ e
      · rw [hPB _ _ hK] at e
        exact hcore _ _ _ (hC₁ hp) (hBB' hK hu (hC₁ hp) (hσ₁ _ _) e.symm).2
      · rw [hPB' _ _ (by linarith) hp] at e
        exact hcore _ _ _ (hC₁ hp) (hB'i hu (by linarith) (hσ₁ _ _) ((hC₂ (hC₁ hp)).2 hp) e).2
      · rw [hPB _ _ hK] at e
        exact hne₂ j hx' _ e
      · rw [hPB' _ _ (by linarith) hp] at e
        exact h₂.handle_ne_left j x _ _ hx ((hC₂ (hC₁ hp)).2 hp) (hi₂ e)
      all_goals
        have hD : p ≠ τ₁₂ j (circleDir x.1, 0) := fun hh =>
          hp (mem_iUnion.2 ⟨.inr j, circleDir x.1, hh.symm⟩)
      · rw [hPB _ _ hK] at e
        exact hD (hBi hu hK (hτ₁₂ _ _) (hC₁ hp) e).2.symm
      · rw [hPB' _ _ (by linarith) hp] at e
        exact hD (h₁.gluing.injOn (hC₁ hp) (hτ₁₂ _ _)
          (hBB' hu (by linarith) (hτ₁₂ _ _) ((hC₂ (hC₁ hp)).2 hp) e).2)
  -- what is covered
  have hrB : ∀ u p, u < 3 → p ∉ C₁ → B (u, p) ∈ range G := fun u p hu hp => by
    obtain ⟨v, hv⟩ := surjective_shiftHeight (w p) u
    by_cases hpC : p ∈ C
    · obtain ⟨a | j, z, rfl⟩ := mem_iUnion.1 hpC
      · exact absurd (mem_iUnion.2 ⟨a, z, rfl⟩ : τ₁ a (z, 0) ∈ C₁) hp
      simp only [Sum.elim_inr] at hv hu ⊢
      have hw00 := hw0 j (z, 0) (by simpa using hδ)
      have hv0 : v < 0 := lt_of_not_ge fun hv0 => by
        rw [hw00, shiftHeight_zero_of_ge (by linarith)] at hv
        linarith
      refine ⟨handle (.inr j) ((√(-v) : ℂ) * z, 0), ?_⟩
      rw [hGh, hneg j _ (by rw [handleTube_axis hv0]; exact hv0)]
      simp only [K, old, Sum.elim_inr, handleTube_axis hv0, hv]
    · exact ⟨left (v, p), by rw [hGl v p hpC, ← hPB u p hu]; simp [fL, K, hv]⟩
  have hrB' : ∀ u y, 0 < u → y ∉ C₂ → B' (u, y) ∈ range G := fun u y hu hy => by
    obtain ⟨v, hv⟩ := surjective_shiftHeight (w' y) u
    by_cases hyC : y ∈ ⋃ a, coreCircle (σ₁ a)
    · obtain ⟨a, z, rfl⟩ := mem_iUnion.1 hyC
      have hv0 : 0 < v := lt_of_not_ge fun hv0 => by
        rw [hw'1 a (z, 0) (by simpa using hδ), shiftHeight_one_of_le (by linarith)] at hv
        linarith
      have hx := handleTube_axis (neg_lt_zero.2 hv0) z
      rw [neg_neg] at hx
      have hd : circleDir ((√v : ℂ) * z) = z := congrArg (fun q => q.1.1) hx
      have hh : (handleTube (0, (√v : ℂ) * z)).2 = v := by
        have := congrArg Prod.snd hx
        simp only [handleTube] at this ⊢
        linarith
      refine ⟨handle (.inl a) (0, (√v : ℂ) * z), ?_⟩
      rw [hGh, hpos a _ (hh.symm ▸ hv0)]
      simp only [K', new, hh, hd, mul_zero, hv]
    · obtain ⟨p, hp, rfl⟩ := h₁.gluing.image_compl.ge hyC
      have hpC := (hC₂ hp).1 hy
      rw [hww' p hp] at hv
      exact ⟨left (v, p), by rw [hGl v p hpC, ← hPB' u p hu hpC]; simp [fL, K, hv]⟩
  have hr₁ : ∀ z, g₁ z ∈ range G := fun z => by
    rcases h₁.cover z with ⟨v, p, hp, rfl⟩ | ⟨a, x, hx, rfl⟩
    · obtain ⟨u, hu, rfl⟩ := hφ.surjOn (mem_univ v)
      exact hrB u p hu hp
    · rcases haxis (.inl a) x hx with ⟨b, hb, -, hf⟩ | ⟨b, -, h1, -, -⟩ | ⟨_, h', -⟩ |
        ⟨_, h', -⟩
      · obtain rfl := Sum.inl.inj hb
        exact ⟨handle (.inl a) x, by rw [hGh, hf]⟩
      · by_cases h2 : x.2 = 0
        · exact ⟨handle (.inl a) x, by
            rw [hGh]
            exact if_pos ⟨by simp [handleTube, h1, h2, he], by simpa [h1] using hδ⟩⟩
        · obtain ⟨t, -, htx⟩ := h₁.handle_eq_outMap a x (by simp [handleTube, h1, h2])
          rw [htx, hkey' t _ (hσ₁ _ _)]
          exact hrB' _ _ (hUlt t).1 (hσ₁ _ _)
      all_goals exact absurd h' (by simp)
  have hr₂ : ∀ z, g₂ z ∈ range G := fun z => by
    rcases h₂.cover z with ⟨v, y, hy, rfl⟩ | ⟨j, x, hx, rfl⟩
    · obtain ⟨u, hu, rfl⟩ := hφ'.surjOn (mem_univ v)
      exact hrB' u y hu hy
    · by_cases h1 : x.1 = 0
      · exact ⟨handle (.inr j) x, by
          rw [hGh]
          exact if_pos ⟨(neg_lt_zero.2 he).trans_le (by simp [handleTube, h1]),
            by simpa [h1] using hδ⟩⟩
      · obtain ⟨t, -, htx⟩ := h₂.handle_eq_inMap j x
          (by simp [handleTube, h1, hx.resolve_left h1])
        rw [htx, ← hglue, hτ, comp_apply, hkey t _ (hτ₁₂ _ _)]
        exact hrB _ _ (hUlt t).2 (hτ₁₂ _ _)
  have hval : ∀ u p, P (u, p) ∈ range g₁ ∪ range g₂ := fun u p => by
    simp only [P]
    split_ifs
    exacts [.inl ⟨_, rfl⟩, .inr ⟨_, rfl⟩]
  refine ⟨G, hGd, hGp, hinj, subset_antisymm (range_subset_iff.2 fun z => ?_)
    (union_subset (range_subset_iff.2 hr₁) (range_subset_iff.2 hr₂)), fun t p ht => ?_,
    fun t y ht => ?_⟩
  · rcases h.cover z with ⟨v, p, hp, rfl⟩ | ⟨c, x, hx, rfl⟩
    · rw [hGl v p hp]
      exact hval _ _
    · rw [hGh]
      rcases haxis c x hx with ⟨a, rfl, -, hf⟩ | ⟨a, rfl, -, -, hf⟩ | ⟨j, rfl, -, hf⟩ |
          ⟨j, rfl, -, -, hf⟩ <;> rw [hf]
      exacts [.inl ⟨_, rfl⟩, .inr ⟨_, rfl⟩, .inr ⟨_, rfl⟩, .inl ⟨_, rfl⟩]
  · refine congrFun (eq_of_eqOn_compl_cores
      (fun c => (h.gluing.link.tube c).isOpenEmbedding.continuous)
      (fun c q hq => h.tube_notMem c hq)
      (hGd.contMDiff.continuous.comp (H.isOpenEmbedding_inMap.continuous.comp
        (continuous_const.prodMk continuous_id)))
      (hg₁.contMDiff.continuous.comp (H₁.isOpenEmbedding_inMap.continuous.comp
        (continuous_const.prodMk continuous_id))) fun p hp => ?_) p
    show G (H.inMap (t, p)) = g₁ (H₁.inMap (t, p))
    rw [h.inMap_eq t p hp, hGl _ _ hp, h₁.inMap_eq t p (hC₁ hp), hρ.eq_self (-t) (by linarith),
      neg_neg]
    show P (shiftHeight _ t, p) = _
    rw [shiftHeight_of_le _ ht, hPB _ _ (by linarith)]
    show g₁ (left₁ (φ t, p)) = _
    rw [hφlow t (by linarith)]
  · refine congrFun (eq_of_eqOn_compl_cores
      (fun c => (h.gluing.newTube_isOpenEmbedding c).continuous)
      (fun c q hq => ?_)
      (hGd.contMDiff.continuous.comp (H.isOpenEmbedding_outMap.continuous.comp
        (continuous_const.prodMk continuous_id)))
      (hg₂.contMDiff.continuous.comp (H₂.isOpenEmbedding_outMap.continuous.comp
        (continuous_const.prodMk continuous_id))) fun y hy => ?_) y
    · rw [h.gluing.newTube_eq c hq]
      exact h.gluing.image_compl.subset
        (mem_image_of_mem ψ (h.tube_notMem c (Canon.exchangeCircles_snd_ne_zero hq)))
    show G (H.outMap (t, y)) = g₂ (H₂.outMap (t, y))
    obtain ⟨p, hp, rfl⟩ := h.gluing.image_compl.ge hy
    rw [h.outMap_eq t p hp, hGl _ _ hp, hρ.eq_self t (by linarith), hψ p hp,
      h₂.outMap_eq t _ ((hC₂ (hC₁ hp)).2 hp), hρ.eq_self t (by linarith)]
    show P (shiftHeight _ t, p) = _
    rw [shiftHeight_of_ge _ ht.le, hPB' _ _ (by linarith) hp]
    show g₂ (left₂ (φ' (t + 3), _)) = _
    rw [hφ'high _ (by linarith), add_sub_cancel_right]

end IsHandleModel

end BordismPresentation.Signature
