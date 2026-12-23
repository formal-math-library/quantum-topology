/-
The winding function of a node component of a clasper, carried to a larger space.
-/
import Canon.Lemmas.Clasper.SurgeryHomology

/-!
# The node winding function with compact support

`Clasper.IsAtlas.exists_nodeWinding` gives a circle-valued function on the manifold of the
clasper.  It can be taken equal to `1` off a compact set, so it extends by `1` to every space
which contains that manifold as an open subset.

## Main results

* `FiniteTypeFoundations.exists_nodeWinding_compact`: the function, `1` off a compact set.
* `FiniteTypeFoundations.exists_nodeCircle`: its extension, with the degrees on meridians and
  parallels.
-/

open Set Metric Topology Clasper
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

variable {W : Type} [TopologicalSpace W] [T2Space W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] [IsManifold (𝓡 3) ∞ W]
  {o : Manifold.Orientation (𝓡 3) W} {γ : Set W} {nl nd nn ne : ℕ}
  {leaf : Fin nl → Set W} {diskLeaf : Fin nd → Set W} {node : Fin nn → Set W}
  {edge : Fin ne → Set W} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → W}

/-- The product which `Clasper.IsAtlas.exists_nodeWinding` gives, for a function which is `1`
off a compact set. -/
theorem exists_nodeWinding_compact
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) (v : Fin nn) (k : Fin 3) :
    IsCompact ((fun p => χ (Sum.inr (Sum.inr v)) (slotRot k p)) '' windingSupport) ∧
    ∃ Φ : W → Circle,
      (∀ y ∉ (fun p => χ (Sum.inr (Sum.inr v)) (slotRot k p)) '' windingSupport, Φ y = 1) ∧
      ContinuousOn Φ
        (range fun t : ℝ => χ (Sum.inr (Sum.inr v)) (slotRot k (stdTube (t, 0))))ᶜ ∧
      ∀ (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
        Φ (χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w)))) =
          (if endConstituent x = Sum.inr (Sum.inr v) then
              coreWinding (slotRot (endSlot x - k) (stdTube (t, w))) else 1) *
            (if x ≠ Sum.inr (Sum.inr (v, k)) ∧
                (ends x).1 = (ends (Sum.inr (Sum.inr (v, k)))).1 then
              coreWinding (stdFlip (twist (ends x).1) (stdTube (t, w))) else 1) := by
  obtain ⟨hsm, -, -, -, -, -, hinj, -⟩ := h
  let ψ : ℝ × ℂ → W := fun p => χ (Sum.inr (Sum.inr v)) (slotRot k p)
  have hdom : ∀ p ∈ windingBox,
      slotRot k p ∈ chartDomain (Sum.inr (Sum.inr v) : Fin nl ⊕ Fin nd ⊕ Fin nn) :=
    fun p hp => slotRot_mem_nodeDomain_of_mem_windingBox k hp
  have hψc : ContinuousOn ψ windingBox :=
    (hsm _).continuousOn.comp (contDiff_slotRot k).continuous.continuousOn hdom
  have hψi : InjOn ψ windingBox := fun p hp q hq e => by
    rcases (hinj _ _ _ _ (hdom p hp) (hdom q hq)).1 e with
      ⟨-, e⟩ | ⟨a, b, hab, -, ha, hb, r, hr, ea, eb⟩
    · exact slotRot_injective k e
    · exact absurd (eq_of_endConstituent_eq_of_endSlot_eq (ha.trans hb.symm)
        ((eq_of_slotRot_eq hp hr ea).trans
          (eq_of_slotRot_eq hq (stdOverlap_stdFlip_mem _ hr) eb).symm)) hab
  obtain ⟨Φ, hΦc, hΦ, hΦ1⟩ := exists_extend_one (Z := range fun t : ℝ => stdTube (t, 0))
    isOpen_windingBox isCompact_windingSupport windingSupport_subset_windingBox hψc hψi
    (f := coreWinding) (continuousOn_coreWinding.mono fun p hp t e => hp.2 ⟨t, e.symm⟩)
    (fun _ => coreWinding_eq_one_of_notMem_windingSupport)
  have hcore : ψ '' (windingBox ∩ range fun t : ℝ => stdTube (t, 0)) =
      range fun t : ℝ => χ (Sum.inr (Sum.inr v)) (slotRot k (stdTube (t, 0))) := by
    rw [inter_eq_right.2 (range_subset_iff.2 stdTube_zero_mem_windingBox), ← range_comp]
    rfl
  refine ⟨isCompact_windingSupport.image_of_continuousOn
    (hψc.mono windingSupport_subset_windingBox), Φ, hΦ1, hcore ▸ hΦc, fun x t w hw => ?_⟩
  set p := stdTube (t, w) with hp
  set y := χ (endConstituent x) (slotRot (endSlot x) p) with hy
  have hu := slotRot_stdTube_mem_chartDomain_of_norm_le_two x t (hw.trans one_le_two)
  have hne : x ≠ Sum.inr (Sum.inr (v, k)) → endConstituent x = Sum.inr (Sum.inr v) →
      endSlot x - k ≠ 0 := fun hx hc e =>
    hx (eq_of_endConstituent_eq_of_endSlot_eq hc (sub_eq_zero.1 e))
  by_cases hA : endConstituent x = Sum.inr (Sum.inr v) ∧ slotRot (endSlot x - k) p ∈ windingBox
  · -- the point is in the box of the node: only the first factor counts
    have hy' : y = ψ (slotRot (endSlot x - k) p) := by
      rw [hy, hA.1]
      simp only [ψ, slotRot_slotRot, add_sub_cancel]
    have hB : (if x ≠ Sum.inr (Sum.inr (v, k)) ∧
        (ends x).1 = (ends (Sum.inr (Sum.inr (v, k)))).1 then
          coreWinding (stdFlip (twist (ends x).1) p) else 1) = 1 := by
      split_ifs with hB
      · exact coreWinding_eq_one fun hc => slotRot_notMem_windingBox (hne hB.1 hA.1)
          (stdTube_mem_stdOverlap_of_stdFlip hw hc.1) hA.2
      · rfl
    rw [hy', hΦ _ hA.2, if_pos hA.1, hB, mul_one]
  rw [show (if endConstituent x = Sum.inr (Sum.inr v) then
      coreWinding (slotRot (endSlot x - k) p) else 1) = 1 by
    split_ifs with hc
    · exact coreWinding_eq_one_of_notMem_windingBox fun h => hA ⟨hc, h⟩
    · rfl, one_mul]
  by_cases hq : ∃ q ∈ windingBox, y = ψ q
  · -- the point is in the box through the band of the edge
    obtain ⟨q, hq, hyq⟩ := hq
    rcases (hinj _ _ _ _ hu (hdom q hq)).1 hyq with
      ⟨hc, e⟩ | ⟨a, b, hab, hedge, ha, hb, r, hr, ea, eb⟩
    · refine absurd ⟨hc, ?_⟩ hA
      rwa [show slotRot (endSlot x - k) p = q from
        slotRot_injective k (by rw [slotRot_slotRot, add_sub_cancel]; exact e)]
    · obtain rfl : a = x :=
        eq_of_endConstituent_eq_of_endSlot_eq ha (eq_of_slotRot_stdTube_eq hw hr ea)
      obtain rfl : b = Sum.inr (Sum.inr (v, k)) := eq_of_endConstituent_eq_of_endSlot_eq hb
        (eq_of_slotRot_eq hq (stdOverlap_stdFlip_mem _ hr) eb)
      obtain rfl : r = p := (slotRot_injective _ ea).symm
      rw [hyq, hΦ q hq, if_pos ⟨hab, hedge⟩, slotRot_injective k eb]
  · rw [hΦ1 y fun ⟨q, hq', e⟩ => hq ⟨q, windingSupport_subset_windingBox hq', e.symm⟩]
    split_ifs with hB
    · refine (coreWinding_eq_one fun hc => hq ?_).symm
      have hb : stdFlip (twist (ends x).1) p ∈ windingBox :=
        ⟨lt_trans hc.2 (by norm_num), lt_trans hc.1 (by norm_num)⟩
      exact ⟨_, hb, (hinj _ _ _ _ hu (hdom _ hb)).2 (Or.inr ⟨x, Sum.inr (Sum.inr (v, k)), hB.1,
        hB.2, rfl, rfl, p, stdTube_mem_stdOverlap_of_stdFlip hw hc.1, rfl, rfl⟩)⟩
    · rfl

/-- **The winding function around a node component on a larger space**: continuous off the
core, `1` off a compact part of the manifold of the clasper, of degree `1` on the meridian of the component,
`±1` on the parallel of the other component of its edge and `0` on the other meridians and
parallels. -/
theorem exists_nodeCircle {M : Type} [TopologicalSpace M] [T2Space M] {j : W → M}
    (hj : IsOpenEmbedding j) (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) (v : Fin nn)
    (k : Fin 3) :
    ∃ Φ : M → Circle,
      ContinuousOn Φ
        (j '' range fun t : ℝ => χ (Sum.inr (Sum.inr v)) (slotRot k (stdTube (t, 0))))ᶜ ∧
      (∀ y ∉ j '' ((fun p => χ (Sum.inr (Sum.inr v)) (slotRot k p)) '' windingSupport),
        Φ y = 1) ∧
      ∀ (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (f : C(Circle, Circle)),
        ((∀ z : Circle, f z =
            Φ (j (χ (endConstituent x) (slotRot (endSlot x) (stdTube (0, z)))))) →
          Circle.degree f = if x = Sum.inr (Sum.inr (v, k)) then 1 else 0) ∧
        ((∀ z : Circle, f z =
            Φ (j (χ (endConstituent x) (slotRot (endSlot x) (stdTube ((z : ℂ).arg, 1)))))) →
          Circle.degree f =
            if x ≠ Sum.inr (Sum.inr (v, k)) ∧
                (ends x).1 = (ends (Sum.inr (Sum.inr (v, k)))).1
            then (if twist (ends x).1 then 1 else -1) else 0) := by
  obtain ⟨hC, Φ₀, hΦ1, hΦc, hΦ⟩ := exists_nodeWinding_compact h v k
  set C := (fun p => χ (Sum.inr (Sum.inr v)) (slotRot k p)) '' windingSupport
  set K := range fun t : ℝ => χ (Sum.inr (Sum.inr v)) (slotRot k (stdTube (t, 0))) with hK
  let Φ : M → Circle := Function.extend j Φ₀ fun _ => 1
  have hΦj : ∀ w, Φ (j w) = Φ₀ w := fun w => hj.injective.extend_apply Φ₀ _ w
  have hout : ∀ y ∉ j '' C, Φ y = 1 := fun y hy => by
    by_cases hyj : y ∈ range j
    · obtain ⟨w, rfl⟩ := hyj
      rw [hΦj, hΦ1 w fun hw => hy ⟨w, hw, rfl⟩]
    · exact Function.extend_apply' Φ₀ _ y hyj
  refine ⟨Φ, ?_, hout,
    fun x f => ⟨fun hf => ?_, fun hf => ?_⟩⟩
  · intro y hy
    by_cases hyj : y ∈ range j
    · obtain ⟨w, rfl⟩ := hyj
      have hpre : j ⁻¹' (j '' K)ᶜ = Kᶜ := by
        rw [preimage_compl, preimage_image_eq K hj.injective]
      have h1 : Filter.Tendsto Φ₀ (𝓝[j ⁻¹' (j '' K)ᶜ] w) (𝓝 (Φ₀ w)) :=
        hpre ▸ hΦc w fun hw => hy ⟨w, hw, rfl⟩
      have h2 : 𝓝[(j '' K)ᶜ] (j w) = Filter.map j (𝓝[j ⁻¹' (j '' K)ᶜ] w) :=
        hj.map_nhdsWithin_preimage_eq _ w |>.symm
      rw [ContinuousWithinAt, hΦj, h2, Filter.tendsto_map'_iff]
      exact h1.congr fun w' => (hΦj w').symm
    · have hopen : IsOpen (j '' C)ᶜ := (hC.image hj.continuous).isClosed.isOpen_compl
      refine ContinuousAt.continuousWithinAt
        (continuousAt_const.congr (f := fun _ => (1 : Circle)) ?_)
      filter_upwards [hopen.mem_nhds fun ⟨w, _, e⟩ => hyj ⟨w, e⟩] with z hz
      exact (hout z hz).symm
  · rw [degree_eq_of_meridian_model (endSlot x - k) (twist (ends x).1)
      (endConstituent x = Sum.inr (Sum.inr v))
      (x ≠ Sum.inr (Sum.inr (v, k)) ∧ (ends x).1 = (ends (Sum.inr (Sum.inr (v, k)))).1) f
      fun z => by rw [hf, hΦj]; exact hΦ x 0 z (Circle.norm_coe z).le]
    exact if_congr (eq_node_place_iff x v k) rfl rfl
  · exact degree_eq_of_parallel_model (endSlot x - k) (twist (ends x).1)
      (endConstituent x = Sum.inr (Sum.inr v)) _ f
      fun z => by rw [hf, hΦj]; exact hΦ x _ 1 (by simp)

end FiniteTypeFoundations
