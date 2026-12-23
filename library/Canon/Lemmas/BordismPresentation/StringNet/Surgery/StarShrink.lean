/-
Stars seen in smaller discs.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.StarDisc
import Canon.Lemmas.BordismPresentation.StringNet.Value.Pieces

/-!
# Stars in small discs

A star in a piece of a disc, with its legs counterclockwise, is near its vertex the model star of
a disc with the legs downwards; and a disc shrunk towards its centre is a disc, in any given
neighbourhood of the image of the centre.

## Main results

* `BordismPresentation.StringNets.exists_isStar_disc`: the model star disc of a star.
* `BordismPresentation.StringNets.exists_isEmbeddedDisc_homothety`: the shrunk disc.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology Function CategoryTheory MonoidalCategory
open BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s}

/-- The centre is in the open square. -/
theorem squareCentre_mem : squareCentre ∈ openUnitSquare :=
  ⟨by constructor <;> norm_num, by constructor <;> norm_num⟩

theorem squareCentre_mem_interior : squareCentre ∈ interior unitSquare :=
  interior_unitSquare ▸ squareCentre_mem

theorem bottomPoint_mem_frontier {n i : ℕ} (hi : i < n) :
    bottomPoint n i ∈ frontier unitSquare := by
  refine ⟨subset_closure ⟨⟨by positivity, ?_⟩, by simp⟩, fun h => ?_⟩
  · rw [div_le_one (by positivity)]
    exact_mod_cast Nat.succ_le_succ hi.le
  · rw [interior_unitSquare] at h
    exact lt_irrefl _ h.2.1

/-- A point of the square on the half-line from the centre through a point of the bottom side lies
on the segment to it. -/
theorem mem_segment_bottom {q w : ℂ} (hq : q.im = 0) (hw : w ∈ unitSquare) {k : ℝ} (hk : 0 ≤ k)
    (e : w = squareCentre + k • (q - squareCentre)) : w ∈ segment ℝ squareCentre q := by
  have := congrArg Complex.im e
  simp [squareCentre, hq] at this
  refine ⟨1 - k, k, by linarith [hw.2.1], hk, by ring, ?_⟩
  rw [e]
  module

variable [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} {h : ℂ → S}

/-- **The model star disc of a star.** -/
theorem exists_isStar_disc {G : GraphData C S} {v : Fin G.numVertices} {m : ℂ} {q : List ℂ}
    {Q : Set ℂ} (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q) (hs : G.IsStar h Q v m q)
    (hnd : q.Nodup) (hccw : IsCcwList m id q) :
    ∃ h' : ℂ → S, IsEmbeddedDisc σ U h' ∧ G.IsStar h' unitSquare v squareCentre
      ((List.range (G.halfEdges v).length).map fun i => bottomPoint (G.halfEdges v).length i) := by
  obtain ⟨hm, hfr, hlen, hv, hlegs, huniq, hedge⟩ := hs
  obtain ⟨R, hR, hRc, hRQ, hRl⟩ := exists_starDisc hd hQ.convex hQ.subset hm hfr hnd hccw
  have hbp : ∀ i, bottomPoint q.length i = bottomPoint (G.halfEdges v).length i := fun i => by
    rw [hlen]
  have hsub : (h ∘ R) '' unitSquare ⊆ h '' Q := by
    rw [image_comp]
    exact image_mono hRQ.image_subset
  refine ⟨h ∘ R, hR, squareCentre_mem_interior, ?_, by simp, by simp [hRc, hv],
    fun i a x ha hx => ?_, fun w hw => huniq w (hsub hw), fun e t ht het => ?_⟩
  · simp only [List.mem_map, List.mem_range]
    rintro _ ⟨i, hi, rfl⟩
    exact bottomPoint_mem_frontier hi
  · obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.1 ha
    simp [hi] at hx
    subst hx
    obtain ⟨ρ, hρ, hρl, -⟩ := hRl i (hlen ▸ hi)
    rw [hbp] at hρl
    obtain ⟨ψ, h0, hmo, hc, hI, hg⟩ := hlegs i a _ ha (List.getElem?_eq_getElem (hlen ▸ hi))
    have hρI : MapsTo (fun t => ρ * t) (Icc 0 1) (Icc 0 1) := fun t ht =>
      ⟨mul_nonneg hρ.1.le ht.1, mul_le_one₀ hρ.2 ht.1 ht.2⟩
    refine ⟨fun t => ψ (ρ * t), by simp [h0],
      fun r hr t ht hrt => hmo (hρI hr) (hρI ht) (mul_lt_mul_of_pos_left hrt hρ.1),
      hc.comp (by fun_prop) hρI, hI.comp hρI, fun t ht => ?_⟩
    rw [hg _ (hρI ht), comp_apply,
      show ((1 - t : ℝ) : ℂ) * squareCentre + (t : ℂ) * bottomPoint (G.halfEdges v).length i =
          squareCentre + t • (bottomPoint (G.halfEdges v).length i - squareCentre) by
        simp [Complex.real_smul]; ring, hρl t ht.1]
    simp [Complex.real_smul]
    ring_nf
  · obtain ⟨w, hw, hwe⟩ := het
    obtain ⟨x, hx, y, hy, hye⟩ := hedge e t ht (hsub ⟨w, hw, hwe⟩)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨-, -, -, hρw⟩ := hRl i hi
    rw [hbp] at hρw
    have hRw := hd.injOn (hQ.subset (hRQ hw)) (hQ.subset (hQ.segment_subset hm (hfr _ hx) hy))
      (hwe.trans hye.symm)
    rw [segment_eq_image'] at hy
    obtain ⟨r, hr, rfl⟩ := hy
    exact ⟨_, List.mem_map.2 ⟨i, List.mem_range.2 (hlen ▸ hi), rfl⟩, w, hρw w hw r hr.1 hRw, hwe⟩

theorem isPositiveConeMap_id : IsPositiveConeMap (id : ℂ → ℂ) where
  continuous := continuous_id
  injective := injective_id
  smul _ _ _ := rfl
  pieces := ⟨{LinearMap.id}, by simp, fun _ => ⟨_, Finset.mem_singleton_self _, rfl⟩⟩

/-- **A disc shrunk towards its centre** lies near the image of the centre. -/
theorem exists_isEmbeddedDisc_homothety (hd : IsEmbeddedDisc σ U h) {O : Set S}
    (hO : O ∈ 𝓝 (h squareCentre)) :
    ∃ ε ∈ Ioc (0 : ℝ) 1, IsEmbeddedDisc σ U (fun w => h (squareCentre + ε • (w - squareCentre))) ∧
      ∀ w ∈ unitSquare,
        squareCentre + ε • (w - squareCentre) ∈ unitSquare ∧
          h (squareCentre + ε • (w - squareCentre)) ∈ O := by
  have hc : squareCentre ∈ openUnitSquare := interior_unitSquare ▸ squareCentre_mem_interior
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((continuousOn_disc hd _ (openUnitSquare_subset hc)) hO)
  obtain ⟨M, hM⟩ := (isCompact_unitSquare.image
    (continuous_id.sub (continuous_const (y := squareCentre)))).isBounded.exists_norm_le
  obtain ⟨ε, hε, hεM, hε1⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * (|M| + 1) < δ ∧ ε ≤ 1 := by
    refine ⟨min 1 (δ / (|M| + 2)), lt_min one_pos (by positivity), ?_, min_le_left _ _⟩
    calc min 1 (δ / (|M| + 2)) * (|M| + 1) ≤ δ / (|M| + 2) * (|M| + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ < δ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
  have hsq : ∀ w ∈ unitSquare, squareCentre + ε • (w - squareCentre) ∈ unitSquare := fun w hw =>
    isPiece_unitSquare.convex.add_smul_sub_mem (openUnitSquare_subset hc) hw ⟨hε.le, hε1⟩
  refine ⟨ε, ⟨hε, hε1⟩, ?_, fun w hw => ⟨hsq w hw, hball ⟨?_, hsq w hw⟩⟩⟩
  · exact isEmbeddedDisc_comp hd
      (continuous_const.add ((continuous_id.sub continuous_const).const_smul ε))
      (fun w w' e => sub_left_injective (smul_right_injective ℂ hε.ne' (add_right_injective _ e)))
      hsq (fun w hw => by
        rw [← interior_unitSquare] at hw ⊢
        exact isPiece_unitSquare.convex.interior.add_smul_sub_mem squareCentre_mem_interior hw
          ⟨hε.le, hε1⟩)
      (isSignedAffineSelectionAt_coneMap isPositiveConeMap_id hε squareCentre squareCentre)
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hε]
    exact (mul_le_mul_of_nonneg_left ((hM _ (mem_image_of_mem _ hw)).trans
      ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))) hε.le).trans_lt hεM

end BordismPresentation.StringNets
