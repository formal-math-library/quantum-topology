/-
The bars that a cut leaves in a lifted cusp component.
-/
import Canon.Bridge.Proofs.Manifold3.Lifted.CuspRim
import Canon.Bridge.Proofs.Manifold3.Lifted.FixedPiece
import Canon.Bridge.Proofs.Manifold3.Pattern.CrossedCusp.Box
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.RimChart
import Canon.Lemmas.Jordan.StripSides

/-!
# The bars of a cut in a lifted cusp component

Let the rim leave the cusp part only at sides.  What is off the edges of a lifted cusp component is
open in the lifted boundary, and a lifted surface has its two pieces on its two sides there.  So
what a piece leaves of it is connected, and a lifted surface that crosses from one horizontal edge to
the other is a bar, with the whole of what a piece at it leaves there on one side.

## Main results

* `Manifold3.Pattern.exists_two_sides`: the two sides of a lifted surface off the edges.
* `Manifold3.Pattern.isPreconnected_diff_inter_piece`: one component in each piece.
* `Manifold3.Pattern.CuspBox.exists_bar_sides`: left and right of a bar, and the side of a piece.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Filter Topology TopManifold Canon

namespace Manifold3.Pattern

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W] {p : W → X} {C : TwoSidedCut X}
  (hp : IsUniversalCover p) (w₀ : W) [T2Space X] [PathConnectedSpace X]
  [LocallyPathConnectedSpace X] [LocallyPathConnectedSpace W]
  (hloc : ∀ x : X, ∃ N ∈ 𝓝 x, ∀ (a : X) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a))
  (hS : IsTopologicalManifold 2 C.surface) {K D O : Set X} (hKb : K ⊆ boundary 3 X)
  (hO : IsClosed O) (hOK : boundary 3 X \ K ⊆ O) (hfr : C.surface ∩ K ∩ O ⊆ D) (hDO : D ⊆ O)
  {w : W}

include hKb hOK in
omit [T2Space X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  [LocallyPathConnectedSpace W] in
/-- What is off the edges is a component of what lies over the boundary off them. -/
theorem component_diff_eq (hconn : IsPreconnected (connectedComponentIn (p ⁻¹' K) w \ p ⁻¹' O))
    {y : W} (hy : y ∈ connectedComponentIn (p ⁻¹' K) w) (hyO : p y ∉ O) :
    connectedComponentIn (p ⁻¹' (boundary 3 X \ O)) y =
      connectedComponentIn (p ⁻¹' K) w \ p ⁻¹' O := by
  refine Subset.antisymm (fun z hz => ⟨?_, (connectedComponentIn_subset _ _ hz).2⟩)
    (hconn.subset_connectedComponentIn ⟨hy, hyO⟩ fun z hz =>
      ⟨hKb (connectedComponentIn_subset (p ⁻¹' K) w hz.1), hz.2⟩)
  rw [connectedComponentIn_eq hy]
  exact connectedComponentIn_mono y (fun u hu => by_contra fun hK => hu.2 (hOK ⟨hu.1, hK⟩)) hz

include hloc hS hO hOK in
/-- **Two sides off the edges**, in the two pieces at the lifted surface. -/
theorem exists_two_sides {y : W} (hy : y ∈ connectedComponentIn (p ⁻¹' K) w) (hyO : p y ∉ O)
    (hyb : p y ∈ boundary 3 X) {e : Piece (p w₀) C.surface} (he : y ∈ hp.pieceSet w₀ e) :
    ∃ N M M' : Set W, N ∈ 𝓝[p ⁻¹' boundary 3 X] y ∧
      N ⊆ connectedComponentIn (p ⁻¹' K) w \ p ⁻¹' O ∧ IsPreconnected M ∧ IsPreconnected M' ∧
      M ⊆ hp.pieceSet w₀ (C.minus e) ∧ M' ⊆ hp.pieceSet w₀ (C.plus e) ∧
      N \ hp.pieceSet w₀ e = M ∪ M' ∧ N ∩ hp.pieceSet w₀ e ⊆ closure M ∧
      N ∩ hp.pieceSet w₀ e ⊆ closure M' := by
  set B := p ⁻¹' boundary 3 X
  set z : B := ⟨y, hyb⟩
  obtain ⟨φ, hzφ, hφO, hφ0, hφ⟩ := C.exists_rim_chart hp w₀ hloc hS z he
    (O := {u : B | p u ∉ O}) ((hO.isOpen_compl.preimage
      (hp.isCoveringMap.continuous.comp continuous_subtype_val)).mem_nhds hyO)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 φ.open_target (φ z) (φ.map_source hzφ)
  set E := EuclideanSpace ℝ (Fin 1) × ℝ
  set G : E → W := fun q => (φ.symm q : W)
  set T := Metric.ball (φ z) r
  have hG : ContinuousOn G T := continuous_subtype_val.comp_continuousOn
    (φ.continuousOn_symm.mono hball)
  have hTc : Convex ℝ T := convex_ball _ _
  have hsrc : ∀ q ∈ T, φ.symm q ∈ φ.source := fun q hq => φ.map_target (hball hq)
  have hval : ∀ q ∈ T, φ (φ.symm q) = q := fun q hq => φ.right_inv (hball hq)
  have hzT : φ z ∈ T := Metric.mem_ball_self hr
  have hGz : G (φ z) = y := congrArg Subtype.val (φ.left_inv hzφ)
  have hNP : G '' T ⊆ connectedComponentIn (p ⁻¹' K) w \ p ⁻¹' O := by
    intro u hu
    refine ⟨?_, ?_⟩
    · rw [connectedComponentIn_eq hy]
      refine (hTc.isPreconnected.image G hG).subset_connectedComponentIn ⟨_, hzT, hGz⟩ ?_ hu
      rintro _ ⟨q, hq, rfl⟩
      exact by_contra fun hK => hφO (hsrc q hq) (hOK ⟨(φ.symm q).2, hK⟩)
    · obtain ⟨q, hq, rfl⟩ := hu
      exact hφO (hsrc q hq)
  have hpos : IsPreconnected (G '' (T ∩ {q | 0 < q.2})) :=
    (hTc.inter ((convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.snd ℝ _ ℝ))).isPreconnected.image G
      (hG.mono inter_subset_left)
  have hneg : IsPreconnected (G '' (T ∩ {q | q.2 < 0})) :=
    (hTc.inter ((convex_Iio (0 : ℝ)).linear_preimage (LinearMap.snd ℝ _ ℝ))).isPreconnected.image G
      (hG.mono inter_subset_left)
  have hzero : ∀ q ∈ T, G q ∈ hp.pieceSet w₀ e ↔ q.2 = 0 := fun q hq => by
    refine ⟨fun h => ?_, fun h => (hφ _ (hsrc q hq)).2.1 (by rwa [hval q hq])⟩
    have := (hφ _ (hsrc q hq)).1.1 h.1
    rwa [hval q hq] at this
  -- a point of the rim is between the two halves
  have hcl : ∀ (S : Set ℝ), (0 : ℝ) ∈ closure S → ∀ q ∈ T, q.2 = 0 →
      G q ∈ closure (G '' (T ∩ Prod.snd ⁻¹' S)) := fun S h0 q hq hq0 => by
    have hmem : q ∈ closure (Prod.snd ⁻¹' S : Set E) :=
      (isOpenMap_snd.preimage_closure_eq_closure_preimage continuous_snd S).le (by
        show q.2 ∈ closure S
        rwa [hq0])
    exact ((hG.continuousAt (Metric.isOpen_ball.mem_nhds hq)).continuousWithinAt).mem_closure_image
      (Metric.isOpen_ball.inter_closure ⟨hq, hmem⟩)
  refine ⟨G '' T, G '' (T ∩ {q | 0 < q.2}), G '' (T ∩ {q | q.2 < 0}), ?_, hNP, hpos, hneg, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [← map_nhds_subtype_val z, mem_map]
    refine mem_of_superset (inter_mem (φ.open_source.mem_nhds hzφ)
      ((φ.continuousAt hzφ).preimage_mem_nhds (Metric.ball_mem_nhds _ hr))) fun u ⟨hu, huT⟩ =>
      ⟨φ u, huT, congrArg Subtype.val (φ.left_inv hu)⟩
  · rintro _ ⟨q, ⟨hq, hq0⟩, rfl⟩
    exact (hφ _ (hsrc q hq)).2.2.1 (by rwa [hval q hq])
  · rintro _ ⟨q, ⟨hq, hq0⟩, rfl⟩
    exact (hφ _ (hsrc q hq)).2.2.2 (by rwa [hval q hq])
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨q, hq, rfl⟩, hqe⟩
      rcases lt_trichotomy q.2 0 with h | h | h
      · exact .inr ⟨q, ⟨hq, h⟩, rfl⟩
      · exact absurd ((hzero q hq).2 h) hqe
      · exact .inl ⟨q, ⟨hq, h⟩, rfl⟩
    · rintro _ (⟨q, ⟨hq, hq0⟩, rfl⟩ | ⟨q, ⟨hq, hq0⟩, rfl⟩)
      · exact ⟨⟨q, hq, rfl⟩, fun h => (hq0 : (0 : ℝ) < q.2).ne' ((hzero q hq).1 h)⟩
      · exact ⟨⟨q, hq, rfl⟩, fun h => (hq0 : q.2 < (0 : ℝ)).ne ((hzero q hq).1 h)⟩
  · rintro _ ⟨⟨q, hq, rfl⟩, hqe⟩
    exact hcl (Ioi 0) (by rw [closure_Ioi]; exact self_mem_Ici) q hq ((hzero q hq).1 hqe)
  · rintro _ ⟨⟨q, hq, rfl⟩, hqe⟩
    exact hcl (Iio 0) (by rw [closure_Iio]; exact self_mem_Iic) q hq ((hzero q hq).1 hqe)

include hp w₀ hloc hS hKb hO hOK hfr hDO in
/-- **One component in each piece.** -/
theorem isPreconnected_diff_inter_piece
    (hconn : IsPreconnected (connectedComponentIn (p ⁻¹' K) w \ p ⁻¹' O))
    (honce : ∀ u v : W, IsPreconnected
      (connectedComponentIn (p ⁻¹' C.surface) u ∩ connectedComponentIn (p ⁻¹' K) v))
    (harc : ∀ z ∈ p ⁻¹' (C.surface ∩ K),
      IsPreconnected (connectedComponentIn (p ⁻¹' (C.surface ∩ K)) z \ p ⁻¹' D)) (x : W) :
    IsPreconnected ((connectedComponentIn (p ⁻¹' K) w ∩
      connectedComponentIn (p ⁻¹' C.surfaceᶜ) x) \ p ⁻¹' O) := by
  set P := connectedComponentIn (p ⁻¹' K) w
  rw [show (P ∩ connectedComponentIn (p ⁻¹' C.surfaceᶜ) x) \ p ⁻¹' O =
    P \ p ⁻¹' O ∩ connectedComponentIn (p ⁻¹' C.surfaceᶜ) x from inter_sdiff_right_comm]
  by_cases hne : (P \ p ⁻¹' O).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.1 hne, empty_inter]
    exact isPreconnected_empty
  obtain ⟨y, hy, hyO⟩ := hne
  rw [← component_diff_eq hKb hOK hconn hy hyO]
  refine C.isPreconnected_inter_piece hp w₀ hloc (O := boundary 3 X \ O) (fun s hs => ?_)
    (fun u => ?_) x
  · have hev : ∀ᶠ q in 𝓝 (s, (0 : ℝ)), C.collar q ∉ O ∧ (q.1 : X) ∉ O :=
      ((C.isOpenEmbedding.continuous.tendsto (s, 0)).eventually
        (hO.isOpen_compl.mem_nhds (by rw [C.collar_zero]; exact hs.2))).and
        ((continuous_subtype_val.comp continuous_fst).tendsto (s, (0 : ℝ))
          |>.eventually (hO.isOpen_compl.mem_nhds hs.2))
    filter_upwards [hev] with q hq
    exact ⟨fun h => ⟨(C.mem_boundary_iff hS q.1).2
        ((C.collar_mem_boundary_iff_surface hS q.1 q.2).1 h.1), hq.2⟩,
      fun h => ⟨(C.collar_mem_boundary_iff_surface hS q.1 q.2).2
        ((C.mem_boundary_iff hS q.1).1 h.1), hq.1⟩⟩
  · rw [component_diff_eq hKb hOK hconn hy hyO]
    set U := connectedComponentIn (p ⁻¹' C.surface) u
    by_cases hne : (U ∩ (P \ p ⁻¹' O)).Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.1 hne]
      exact isPreconnected_empty
    obtain ⟨z, hzU, hzP, -⟩ := hne
    have hzK : z ∈ p ⁻¹' (C.surface ∩ K) :=
      ⟨connectedComponentIn_subset (p ⁻¹' C.surface) u hzU,
        connectedComponentIn_subset (p ⁻¹' K) w hzP⟩
    have hUP : U ∩ P = connectedComponentIn (p ⁻¹' (C.surface ∩ K)) z := by
      refine Subset.antisymm ((honce u w).subset_connectedComponentIn ⟨hzU, hzP⟩ fun a ha =>
        ⟨connectedComponentIn_subset (p ⁻¹' C.surface) u ha.1,
          connectedComponentIn_subset (p ⁻¹' K) w ha.2⟩) (subset_inter ?_ ?_)
      · rw [show U = _ from connectedComponentIn_eq hzU]
        exact connectedComponentIn_mono z (preimage_mono inter_subset_left)
      · rw [show P = _ from connectedComponentIn_eq hzP]
        exact connectedComponentIn_mono z (preimage_mono inter_subset_right)
    rw [← inter_sdiff_assoc, hUP]
    rw [show connectedComponentIn (p ⁻¹' (C.surface ∩ K)) z \ p ⁻¹' O =
        connectedComponentIn (p ⁻¹' (C.surface ∩ K)) z \ p ⁻¹' D from
      Subset.antisymm (sdiff_subset_sdiff_right (preimage_mono hDO)) fun a ha => ⟨ha.1, fun h =>
        ha.2 (hfr ⟨connectedComponentIn_subset (p ⁻¹' (C.surface ∩ K)) z ha.1, h⟩)⟩]
    exact harc z hzK

namespace CuspBox

variable (χ : CuspBox p (connectedComponentIn (p ⁻¹' K) w) D O)

omit [TopologicalSpace X] [T2Space X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  [LocallyPathConnectedSpace W] in
/-- A lifted set off the edges in coordinates is in the open box. -/
theorem pull_subset_inner {Z : Set W} (hZ : Disjoint Z (p ⁻¹' O)) : χ.pull Z ⊆ χ.inner :=
  fun _ ⟨h, hx⟩ => χ.pull_inner.le ⟨h, (χ.chart _).2, disjoint_left.1 hZ hx⟩

include hloc hS hKb hO hOK in
/-- **Left and right of a bar**, and what a piece at it leaves on one of them. -/
theorem exists_bar_sides {e : Piece (p w₀) C.surface} {v : Piece (p w₀) C.surfaceᶜ}
    (hv : C.minus e = v ∨ C.plus e = v) {a b : ℝ}
    (hab : ∀ x ∈ χ.pull (hp.pieceSet w₀ e), x.1 ∈ Icc a b)
    (hKc : IsPreconnected (χ.pull (hp.pieceSet w₀ e)))
    (hKi : IsPreconnected (univ ×ˢ Ioo (-1) 1 ∩ χ.pull (hp.pieceSet w₀ e)))
    (hKU : univ ×ˢ Ioo (-1) 1 ∩ χ.pull (hp.pieceSet w₀ e) ⊆ χ.inner) {s t : ℝ × ℝ}
    (hs : s ∈ χ.pull (hp.pieceSet w₀ e)) (hs2 : s.2 = -1)
    (ht : t ∈ χ.pull (hp.pieceSet w₀ e)) (ht2 : t.2 = 1)
    (hQ : IsPreconnected ((connectedComponentIn (p ⁻¹' K) w ∩ hp.pieceSet w₀ v) \ p ⁻¹' O)) :
    ∃ l r : Set (ℝ × ℝ), IsOpen l ∧ IsOpen r ∧ IsPreconnected l ∧ IsPreconnected r ∧
      Disjoint l r ∧ l ∪ r = univ ×ˢ Ioo (-1) 1 \ χ.pull (hp.pieceSet w₀ e) ∧
      Iio a ×ˢ Ioo (-1) 1 ⊆ l ∧ Ioi b ×ˢ Ioo (-1) 1 ⊆ r ∧
      univ ×ˢ Ioo (-1) 1 ∩ χ.pull (hp.pieceSet w₀ e) ⊆ closure l ∧
      univ ×ˢ Ioo (-1) 1 ∩ χ.pull (hp.pieceSet w₀ e) ⊆ closure r ∧
      IsPreconnected (χ.inner ∩ l) ∧ IsPreconnected (χ.inner ∩ r) ∧
      (χ.pull ((connectedComponentIn (p ⁻¹' K) w ∩ hp.pieceSet w₀ v) \ p ⁻¹' O) ⊆ l ∨
        χ.pull ((connectedComponentIn (p ⁻¹' K) w ∩ hp.pieceSet w₀ v) \ p ⁻¹' O) ⊆ r) ∧
      univ ×ˢ Ioo (-1) 1 ∩ χ.pull (hp.pieceSet w₀ e) ⊆
        closure (χ.pull ((connectedComponentIn (p ⁻¹' K) w ∩ hp.pieceSet w₀ v) \ p ⁻¹' O)) := by
  set Z := χ.pull (hp.pieceSet w₀ e)
  set Q := (connectedComponentIn (p ⁻¹' K) w ∩ hp.pieceSet w₀ v) \ p ⁻¹' O
  have hchart : ∀ x ∈ χ.inner, ∀ h : x ∈ χ.domain, p (χ.chart ⟨x, h⟩) ∉ O := fun x hx h hO' => by
    obtain ⟨_, -, hn⟩ := χ.pull_inner.ge hx
    exact hn hO'
  -- the two sides of the bar at a point off the edges
  have hloc2 : ∀ x ∈ χ.inner ∩ Z, ∃ N ∈ 𝓝 x, N ⊆ χ.inner ∧ ∃ M M' : Set W,
      IsPreconnected M ∧ IsPreconnected M' ∧ M ⊆ connectedComponentIn (p ⁻¹' K) w \ p ⁻¹' O ∧ M' ⊆ connectedComponentIn (p ⁻¹' K) w \ p ⁻¹' O ∧
      M ⊆ hp.pieceSet w₀ (C.minus e) ∧ M' ⊆ hp.pieceSet w₀ (C.plus e) ∧
      N \ Z = χ.pull M ∪ χ.pull M' ∧ N ∩ Z ⊆ closure (χ.pull M) ∧
      N ∩ Z ⊆ closure (χ.pull M') := by
    rintro x ⟨hxi, hxd, hxe⟩
    obtain ⟨N, M, M', hN, hNP, hM, hM', hMm, hMp, hNe, hcM, hcM'⟩ := exists_two_sides hp w₀ hloc
      hS hO hOK (χ.chart ⟨x, hxd⟩).2 (hchart x hxi hxd)
      (hKb (connectedComponentIn_subset (p ⁻¹' K) w (χ.chart ⟨x, hxd⟩).2)) hxe
    refine ⟨χ.pull N, ?_, χ.pull_subset_inner (disjoint_left.2 fun u hu => (hNP hu).2), M, M',
      hM, hM', fun u hu => hNP (hNe.ge (.inl hu)).1, fun u hu => hNP (hNe.ge (.inr hu)).1, hMm,
      hMp, ?_, ?_, ?_⟩
    · obtain ⟨V, hVo, hxV, hVN⟩ := mem_nhdsWithin.1 hN
      refine mem_of_superset (((isOpen_interior.prod isOpen_Ioo).sdiff
        (χ.isClosed_pull hVo.isClosed_compl)).mem_nhds ⟨hxi, fun ⟨_, h⟩ => h hxV⟩) ?_
      rintro u ⟨hu, huV⟩
      exact ⟨χ.inner_subset hu, hVN ⟨by_contra fun h => huV ⟨χ.inner_subset hu, h⟩,
        hKb (connectedComponentIn_subset (p ⁻¹' K) w (χ.chart _).2)⟩⟩
    · refine Subset.antisymm (fun u ⟨⟨h, hu⟩, huZ⟩ => ?_) ?_
      · exact (hNe.le ⟨hu, fun he => huZ ⟨h, he⟩⟩).imp (fun hM => ⟨h, hM⟩) fun hM => ⟨h, hM⟩
      · rintro u (⟨h, hu⟩ | ⟨h, hu⟩)
        · exact ⟨⟨h, (hNe.ge (.inl hu)).1⟩, fun ⟨_, he⟩ => (hNe.ge (.inl hu)).2 he⟩
        · exact ⟨⟨h, (hNe.ge (.inr hu)).1⟩, fun ⟨_, he⟩ => (hNe.ge (.inr hu)).2 he⟩
    · rintro u ⟨⟨h, hu⟩, _, he⟩
      exact χ.mem_closure_pull (Z := M) (x := ⟨u, h⟩)
        (closure_mono (subset_inter (fun a ha => (hNP (hNe.ge (Or.inl ha)).1).1) subset_rfl)
          (hcM ⟨hu, he⟩))
    · rintro u ⟨⟨h, hu⟩, _, he⟩
      exact χ.mem_closure_pull (Z := M') (x := ⟨u, h⟩)
        (closure_mono (subset_inter (fun a ha => (hNP (hNe.ge (Or.inr ha)).1).1) subset_rfl)
          (hcM' ⟨hu, he⟩))
  have hpc : ∀ {M : Set W}, IsPreconnected M → M ⊆ connectedComponentIn (p ⁻¹' K) w \ p ⁻¹' O → IsPreconnected (χ.pull M) :=
    fun hM hMP => χ.isPreconnected_pull (by rwa [inter_eq_right.2 (hMP.trans sdiff_subset)])
  have hinner : χ.inner ⊆ univ ×ˢ Ioo (-1) 1 := prod_mono (subset_univ _) subset_rfl
  obtain ⟨l, r, hlo, hro, hlc, hrc, hlr, hcov, hl, hr, hZl, hZr, hil, hir⟩ :=
    Jordan.exists_strip_sides (χ.isClosed_pull (C.isClosed_pieceSet hp w₀ e)) hKc hKi hs hs2 ht
      ht2 hab (isOpen_interior.prod isOpen_Ioo) χ.isPreconnected_inner hinner hKU fun x hx => by
        obtain ⟨N, hN, hNi, M, M', hM, hM', hMP, hM'P, -, -, h1, h2, h3⟩ := hloc2 x hx
        exact ⟨N, hN, hNi, _, _, hpc hM hMP, hpc hM' hM'P, h1, h2, h3⟩
  have hQsub : χ.pull Q ⊆ l ∪ r := by
    rw [hcov]
    exact fun x ⟨h, hx⟩ => ⟨hinner (χ.pull_inner.le ⟨h, hx.1.1, hx.2⟩),
      fun ⟨_, he⟩ => hx.1.2.1 he.1⟩
  refine ⟨l, r, hlo, hro, hlc, hrc, hlr, hcov, hl, hr, hZl, hZr, hil, hir,
    (χ.isPreconnected_pull (by rwa [inter_eq_right.2 (sdiff_subset.trans inter_subset_left)])
      ).subset_or_subset hlo hro hlr hQsub, fun x hx => ?_⟩
  obtain ⟨N, hN, -, M, M', -, -, hMP, hM'P, hMm, hMp, -, hcM, hcM'⟩ := hloc2 x ⟨hKU hx, hx.2⟩
  have hx' : x ∈ N ∩ Z := ⟨mem_of_mem_nhds hN, hx.2⟩
  rcases hv with rfl | rfl
  · refine closure_mono ?_ (hcM hx')
    rintro u ⟨h, hu⟩
    exact ⟨h, ⟨(hMP hu).1, hMm hu⟩, (hMP hu).2⟩
  · refine closure_mono ?_ (hcM' hx')
    rintro u ⟨h, hu⟩
    exact ⟨h, ⟨(hM'P hu).1, hMp hu⟩, (hM'P hu).2⟩

end CuspBox

end Manifold3.Pattern

end
