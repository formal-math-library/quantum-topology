/-
The turning round the cell of a corner.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Gleam.CornerChain
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Gleam.CornerProduct
import Canon.Lemmas.HandleCalculus.LineField.Proofs.RimLift
import Canon.Lemmas.HandleCalculus.LineField.Proofs.TriangleCharts
import Canon.Lemmas.Topology.PlaneDiscs

/-!
# The turning round a cell

In the chart of a corner the product of short pushes has no zeros off small discs round the
singular points and is real on the rim.  By the argument principle its turning along the two outer
sides of each small triangle adds up to `4 π` times the indices in the cell of the corner.

## Main results

* `Canon.ShadowRow.IsSetting.exists_cornerTurning`: the turning round a cell.
-/

open Set Metric Filter Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines
open Topology HandleCalculus HandleCalculus.LineField
open scoped Real

noncomputable section

namespace Canon.ShadowRow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [FiniteDimensional ℝ E] {W : SimplicialComplex ℝ E} {oW : W.Orientation 4} {X : Set E} {x₀ : E}
  {T K : SimplicialComplex ℝ E} {g : E → (Fin 4 → ℝ) → E}
  {κ : Fin 3} {A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ} {v : E} {t₀ t₁ : Finset E}
  {hS : IsSpineComplex (restrict K X)} {ε : (restrict K X).RegionOrientation}
  {i₀ : Fin (sheetCorners hS t₀).card} {μ : Fin (sheetCorners hS t₀).card → ℝ}
  {q : Finset E → Fin 3 → E}

open Classical in
/-- **The turning round the cell of a corner.**  Side lifts exist along the rim of the cell, and
for short pushes the product turns along the outer sides of the small triangles by `4 π` times the
indices in the cell. -/
theorem IsSetting.exists_cornerTurning (h : IsSetting oW X T K g)
    (hA : IsSheetFrame X (g v) κ A) (hF : IsSectorFrame hS ε (g v) κ A v t₁)
    (hpos : ∀ t ∈ (restrict K X).faces, t.card = 3 → ∃ p, (restrict K X).IsOrderedFace p ∧
      Finset.univ.image p = t ∧ ε.toFun p = 1)
    (ht₁ : t₁ ∈ sheet hS t₀) (hv : v ∈ t₁) (hi₀ : cornerLift hS t₀ t₁ v = Pi.single i₀ 1)
    (hq : ∀ t ∈ cornerTriangles hS t₀ t₁ v, (restrict K X).IsOrderedFace (q t) ∧
      Finset.univ.image (q t) = t ∧ ε.toFun (q t) = 1 ∧ q t 0 = v)
    (hC : IsCutSurface X (regionAt X x₀) (sheetSurface hS t₀) (sheetProj hS t₀))
    {P : SheetSpace hS t₀ → ℝ → Sym2 E} {S : Finset (SheetSpace hS t₀)}
    {c : SheetSpace hS t₀ → ℝ}
    (hSsub : ↑S ⊆ (sheetSurface hS t₀).space \ ((sheetSurface hS t₀).boundary 2).space)
    (hP : ∀ y ∈ (sheetSurface hS t₀).space, y ∉ S → IsPushOffAt W.space X
      (sheetSurface hS t₀).space ((sheetSurface hS t₀).boundary 2).space (sheetProj hS t₀) P y)
    (hexp : ∀ x ∈ S, HasExponentAt oW X (sheetSurface hS t₀) (sheetProj hS t₀) P x (c x))
    (hgen : IsGenericWeight μ S) :
    ∃ (V : Set (SheetSpace hS t₀)) (τ : ℝ) (a b : SheetSpace hS t₀ × ℝ → Fin 4 → ℝ),
      IsOpen V ∧
      closure V ∩ (sheetSurface hS t₀).space ⊆ (sheetSurface hS t₀).space ∩
        starOpen (sheetSurface hS t₀) (cornerLift hS t₀ t₁ v) ∧
      (∀ z ∈ ((sheetSurface hS t₀).boundary 2).space, IsLargest μ i₀ z → z ∈ V) ∧
      IsSideLift (sheetSurface hS t₀) (sheetProj hS t₀) P (frameCube (g v) A) κ
        (closure V ∩ (sheetSurface hS t₀).space) τ a b ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ),
        ∑ t ∈ cornerTriangles hS t₀ t₁ v,
            (Complex.segTurn (cornerProduct (frameCube (g v) A) κ V a b P s)
                (sheetMark hS t₀ μ t {v, q t 1}) (sheetMark hS t₀ μ t t) +
              Complex.segTurn (cornerProduct (frameCube (g v) A) κ V a b P s)
                (sheetMark hS t₀ μ t t) (sheetMark hS t₀ μ t {q t 2, v})) =
          4 * π * ∑ x ∈ S, if IsLargest μ i₀ x then c x else 0 := by
  set C := sheetSurface hS t₀
  set G := cornerMap hS t₀ A (g v)
  set B := (C.boundary 2).space
  have hμ := hgen.1
  have hc := h.isSheetChart_corner hA hF hpos ht₁ hv
  set η₀ := μ i₀ / ∑ k, μ k
  have hη₀ : 0 < η₀ :=
    div_pos (hμ i₀) (Finset.sum_pos (fun k _ => hμ k) ⟨i₀, Finset.mem_univ i₀⟩)
  obtain ⟨η, ⟨hη, hηlt⟩, hηS⟩ := ((Ioo_infinite (lt_min hη₀ one_pos)).sdiff
    (S.image fun x => x i₀).finite_toSet).nonempty
  obtain ⟨hηlt, hη1⟩ := lt_min_iff.1 hηlt
  set U := cornerPart hS t₀ i₀ η
  have hUN := cornerPart_subset_star hi₀ hη (t₁ := t₁) (v := v)
  have hUc : IsCompact U := isCompact_cornerPart
  have hUG : EqOn G (sheetParam (frameCube (g v) A) (sheetProj hS t₀)) U :=
    h.eqOn_cornerMap ht₁ hv hi₀ hη hA
  have hinj : InjOn G U := (hc.injOn_param.mono hUN).congr hUG.symm
  have hGc : ContinuousOn G U := ((hc.continuousOn_param hC).mono hUN).congr hUG
  have hmemU : ∀ z ∈ C.space, IsLargest μ i₀ z → z ∈ U := fun z hz hl =>
    ⟨hz, hηlt.le.trans (le_of_isLargest hμ (coords_spec hz).2 hl)⟩
  -- lifts along the rim
  have hBc : IsClosed B := isClosed_boundary hC
  obtain ⟨V, hV, hRV, hVN, τ₀, a, b, hl⟩ := hc.exists_isSideLift_rim hC (hUc.inter_right hBc)
    (inter_subset_left.trans hUN) inter_subset_right (P := P) fun z hz =>
      hP z hz.1.1 fun hzS => (hSsub hzS).2 hz.2
  refine ⟨V, τ₀, a, b, hV, hVN, fun z hz hl' =>
    hRV ⟨hmemU z (IsCutSurface.boundary_subset hz) hl', hz⟩, hl, ?_⟩
  -- the singular points of the part and their coordinates
  set S' := S.filter fun x => η < x i₀
  have hS'U : ∀ x ∈ S', x ∈ U := fun x hx =>
    ⟨(hSsub (Finset.mem_filter.1 hx).1).1, (Finset.mem_filter.1 hx).2.le⟩
  have hUS : ∀ x ∈ U, x ∈ S → x ∈ S' := fun x hxU hxS => Finset.mem_filter.2
    ⟨hxS, lt_of_le_of_ne hxU.2 fun e => hηS (Finset.mem_image.2 ⟨x, hxS, e.symm⟩)⟩
  set Z := Function.invFunOn G U
  have hZ : ∀ {y}, y ∈ U → Z (G y) = y := fun hy => hinj.leftInvOn_invFunOn hy
  set e := chainEnds hS t₀ μ v q
  set ι := cornerTriangles hS t₀ t₁ v
  have hseg : ∀ (t : ι) k, segment ℝ (e t k).1 (e t k).2 ⊆ U := fun t k =>
    segment_chainEnds_subset hi₀ hq hμ hηlt.le t.2 k
  have hline : ∀ (t : ι) k, ∀ θ ∈ Icc (0 : ℝ) 1, AffineMap.lineMap (e t k).1 (e t k).2 θ ∈
      segment ℝ (e t k).1 (e t k).2 ∧ G (AffineMap.lineMap (e t k).1 (e t k).2 θ) =
        AffineMap.lineMap (G (e t k).1) (G (e t k).2) θ := fun t k θ hθ =>
    ⟨(segment_eq_image_lineMap ℝ _ _).symm.subset (mem_image_of_mem _ hθ),
      h.cornerMap_lineMap t.2 (mem_chainEnds hi₀ hq hμ t.2 k (left_mem_segment ℝ _ _)).1
        (mem_chainEnds hi₀ hq hμ t.2 k (right_mem_segment ℝ _ _)).1 hθ⟩
  have hoff : ∀ x ∈ S', ∀ (t : ι) k, G x ∉ G '' segment ℝ (e t k).1 (e t k).2 := by
    rintro x hx t k ⟨z, hz, hzG⟩
    obtain rfl := hinj (hseg t k hz) (hS'U x hx) hzG
    exact notMem_segment_chainEnds hi₀ hq hμ hgen t.2 (Finset.mem_filter.1 hx).1
      (hSsub (Finset.mem_filter.1 hx).1).2 k hz
  -- the radius
  have hnhds : ∀ x ∈ S', (G '' U) ∩ sheetCore κ ∈ 𝓝 (G x) := fun x hx => by
    have hxN := hUN (hS'U x hx)
    have hxS := (Finset.mem_filter.1 hx).1
    obtain ⟨r, hr, hpre⟩ := hc.exists_preimage hC hxN (U := {y | η < y i₀})
      (mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const (continuous_apply i₀)).mem_nhds
        (Finset.mem_filter.1 hx).2))
    have hcore : G x ∈ sheetCore κ := hUG (hS'U x hx) ▸
      not_not.1 fun hn => (hSsub hxS).2 ((hc.mem_boundary_iff hC hxN).2 hn)
    refine inter_mem (mem_of_superset (inter_mem (ball_mem_nhds _ hr)
      ((isOpen_sheetCore κ).mem_nhds hcore)) fun u hu => ?_) ((isOpen_sheetCore κ).mem_nhds hcore)
    obtain ⟨w, ⟨hwN, hwη⟩, hwu⟩ := hpre u (by rw [← hUG (hS'U x hx)]; exact hu.1)
      (sideFun_eq_zero_of_mem_sheetCore hu.2)
    have hwU : w ∈ U := ⟨hwN.1, (le_of_lt hwη : η ≤ w i₀)⟩
    exact ⟨w, hwU, (hUG hwU).trans hwu⟩
  choose! ρ hρ hρex using fun x (hx : x ∈ S') =>
    hexp x (Finset.mem_filter.1 hx).1 _ _ _ _ hc (hUN (hS'U x hx))
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ ∀ x ∈ S', δ ≤ ρ x ∧
      closedBall (G x) δ ⊆ G '' U ∩ sheetCore κ ∧
      (∀ x' ∈ S', x ≠ x' → 2 * δ < ‖G x - G x'‖) ∧
      ∀ (t : ι) k, Disjoint (ball (G x) δ) (G '' segment ℝ (e t k).1 (e t k).2) := by
    refine Eventually.and self_mem_nhdsWithin (eventually_all_finset S' |>.2 fun x hx => ?_)
    refine Eventually.and ((Ioc_mem_nhdsGT (hρ x hx) : _ ∈ 𝓝[>] (0 : ℝ))
      |> fun m => mem_of_superset m fun δ hδ => hδ.2) (Eventually.and ?_ (Eventually.and ?_ ?_))
    · obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (hnhds x hx)
      exact mem_of_superset (Ioc_mem_nhdsGT hr) fun δ hδ =>
        (closedBall_subset_closedBall hδ.2).trans hsub
    · refine eventually_all_finset S' |>.2 fun x' hx' => ?_
      rcases eq_or_ne x x' with rfl | hne
      · exact Eventually.of_forall fun _ hne => absurd rfl hne
      · have hd : 0 < ‖G x - G x'‖ :=
          norm_pos_iff.2 (sub_ne_zero.2 fun e' => hne (hinj (hS'U x hx) (hS'U x' hx') e'))
        exact mem_of_superset (Ioo_mem_nhdsGT (half_pos hd)) fun δ hδ _ => by linarith [hδ.2]
    · refine eventually_all.2 fun t => eventually_all.2 fun k => ?_
      have hcl : IsClosed (G '' segment ℝ (e t k).1 (e t k).2) := by
        refine (IsCompact.image_of_continuousOn ?_ (hGc.mono (hseg t k))).isClosed
        rw [segment_eq_image_lineMap]
        exact isCompact_Icc.image AffineMap.lineMap_continuous
      obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 (hcl.isOpen_compl.mem_nhds (hoff x hx t k))
      exact mem_of_superset (Ioc_mem_nhdsGT hr) fun δ hδ =>
        disjoint_left.2 fun z hz hz' => hsub (ball_subset_ball hδ.2 hz) hz'
  obtain ⟨δ, hδ, hδS⟩ := hsmall.exists
  set Q := S'.image G
  set Ω := G '' U \ ⋃ p ∈ Q, ball p δ
  -- the compact parts
  set A₁ := U ∩ G ⁻¹' (⋃ p ∈ Q, ball p δ)ᶜ
  have hA₁ : IsCompact A₁ := hUc.of_isClosed_subset (hGc.preimage_isClosed_of_isClosed
    hUc.isClosed (isOpen_biUnion fun _ _ => isOpen_ball).isClosed_compl) inter_subset_left
  have hA₁S : ∀ z ∈ A₁, z ∉ S := fun z hz hzS =>
    hz.2 (mem_biUnion (Finset.mem_image_of_mem G (hUS z hz.1 hzS)) (mem_ball_self hδ))
  set A₂ := U ∩ G ⁻¹' (⋃ p ∈ Q, sphere p δ)
  have hA₂ : IsCompact A₂ := hUc.of_isClosed_subset (hGc.preimage_isClosed_of_isClosed
    hUc.isClosed (Q.finite_toSet.isClosed_biUnion fun _ _ => isClosed_sphere)) inter_subset_left
  have hA₂A₁ : A₂ ⊆ A₁ := fun z hz => by
    refine ⟨hz.1, fun hb => ?_⟩
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 hz.2
    obtain ⟨p', hp', hzp'⟩ := mem_iUnion₂.1 hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hp'
    rcases eq_or_ne x x' with rfl | hne
    · exact (mem_ball.1 hzp').ne (mem_sphere.1 hzp)
    · have := (hδS x hx).2.2.1 x' hx' hne
      rw [← dist_eq_norm] at this
      linarith [dist_triangle_left (G x) (G x') (G z), mem_sphere.1 hzp, mem_ball.1 hzp']
  have hA₂B : Disjoint A₂ B := disjoint_left.2 fun z hz hzB => by
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 hz.2
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
    have := ((hδS x hx).2.1 (sphere_subset_closedBall hzp)).2
    rw [hUG hz.1] at this
    exact (hc.mem_boundary_iff hC (hUN hz.1)).1 hzB this
  have hP₁ : ∀ z ∈ A₁, IsPushOffAt W.space X C.space B (sheetProj hS t₀) P z := fun z hz =>
    hP z hz.1.1 (hA₁S z hz)
  filter_upwards [eventually_cornerProduct hc hC hl hA₁ (inter_subset_left.trans hUN) hP₁ hV
      (fun z hz => hRV ⟨hz.1.1, hz.2⟩),
    eventually_cornerProduct_eq hc hC hl hA₂ (inter_subset_left.trans hUN)
      (fun z hz => hP₁ z (hA₂A₁ hz)) hA₂B,
    eventually_all_finset S' |>.2 fun x hx => hρex x hx δ ⟨hδ, (hδS x hx).1⟩]
    with s ⟨hcont, hne, hreal⟩ heq hpow
  set F₀ := cornerProduct (frameCube (g v) A) κ V a b P s
  set F : ℂ → ℂ := fun u => F₀ (Z u)
  have hΩ : ∀ {u}, u ∈ Ω → Z u ∈ A₁ := fun {u} hu => by
    obtain ⟨y, hy, rfl⟩ := hu.1
    rw [hZ hy]
    exact ⟨hy, hu.2⟩
  set m : ℂ → ℤ := fun u => round (2 * c (Z u))
  have hturn : ∀ p ∈ Q, Complex.logChange (fun t => F (Complex.smallCircle p δ t)) =
      m p * (2 * π * Complex.I) := fun p hp => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨n, l, hn, hlc, hlF⟩ := hpow x hx
    have hmn : m (G x) = n := by simp [m, hZ (hS'U x hx), ← hn]
    have hann : Complex.closedAnnulus δ δ ⊆ Complex.closedAnnulus δ (ρ x) :=
      fun w hw => ⟨hw.1, hw.2.trans (hδS x hx).1⟩
    have hw : ∀ w ∈ Complex.closedAnnulus δ δ, F (G x + w) = w ^ n * Complex.exp (l w) := by
      intro w hw
      have hsph : G x + w ∈ sphere (G x) δ := by
        simp [le_antisymm hw.2 hw.1]
      obtain ⟨z, hz, hzG⟩ := ((hδS x hx).2.1 (sphere_subset_closedBall hsph)).1
      have hzA : z ∈ A₂ := ⟨hz, mem_biUnion hp (hzG ▸ hsph)⟩
      have hsub : sheetParam (frameCube (g v) A) (sheetProj hS t₀) z -
          sheetParam (frameCube (g v) A) (sheetProj hS t₀) x = w := by
        rw [← hUG hz, ← hUG (hS'U x hx), hzG, add_sub_cancel_left]
      have := hlF z (hUN hz) (hsub ▸ hann hw)
      rw [hsub] at this
      simp only [F, ← hzG, hZ hz]
      rw [← this]
      exact heq z hzA
    have key := Complex.logChange_zpow_mul_exp_annulus hδ (F := fun w => F (G x + w))
      (hlc.mono hann) hw (γ := fun t => Complex.smallCircle (G x) δ t - G x)
      (by unfold Complex.smallCircle; fun_prop)
      fun t => by simp [Complex.closedAnnulus, Complex.norm_smallCircle_sub (G x) hδ.le t]
    simpa [hmn, Complex.logChange_smallCircle_self hδ.ne', Complex.smallCircle_zero_eq_one] using
      key
  -- the argument principle along the chain
  have hmemΩ : ∀ (t : ι) k, ∀ θ ∈ Icc (0 : ℝ) 1,
      AffineMap.lineMap (G (e t k).1) (G (e t k).2) θ ∈ Ω := fun t k θ hθ => by
    obtain ⟨hz, hzG⟩ := hline t k θ hθ
    rw [← hzG]
    refine ⟨mem_image_of_mem _ (hseg t k hz), fun hb => ?_⟩
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
    exact disjoint_left.1 ((hδS x hx).2.2.2 t k) hzp (mem_image_of_mem _ hz)
  obtain ⟨hstar₀, hstar⟩ := h.starConvex_cornerMap_image (A := A) ht₁ hv hi₀ hη hη1.le
  have hmain := Complex.sum_logChange_eq_sum_mul_of_discs (S := Q) hstar hstar₀ hδ
    (fun p hp => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
      exact (hδS x hx).2.1.trans inter_subset_left)
    (fun p hp => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
      exact mem_of_superset (hnhds x hx) inter_subset_left)
    (fun p hp p' hp' hne' => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hp'
      exact (hδS x hx).2.2.1 x' hx' fun e' => hne' (e' ▸ rfl))
    (F := F) (hcont.comp ((continuousOn_invFunOn_of_isCompact hUc hGc hinj).mono sdiff_subset)
      fun u hu => hΩ hu)
    (fun u hu => hne _ (hΩ hu)) m hturn
    (γ := fun (i : ι × Fin 4) (t : unitInterval) =>
      AffineMap.lineMap (G (e i.1 i.2).1) (G (e i.1 i.2).2) (t : ℝ))
    (fun i => by simp only [AffineMap.lineMap_apply_module]; fun_prop)
    (fun i t => hmemΩ i.1 i.2 t t.2) fun l => by
      simp only [Set.Icc.coe_one, Set.Icc.coe_zero, AffineMap.lineMap_apply_one,
        AffineMap.lineMap_apply_zero]
      apply Complex.ext <;> simp only [Complex.re_sum, Complex.im_sum, Complex.sub_re,
        Complex.sub_im, Complex.zero_re, Complex.zero_im]
      · rw [sum_chainEnds hq (G := G) (fun u w => (l w).re - (l u).re) fun _ _ => by ring]
        exact Finset.sum_eq_zero fun _ _ => by ring
      · rw [sum_chainEnds hq (G := G) (fun u w => (l w).im - (l u).im) fun _ _ => by ring]
        exact Finset.sum_eq_zero fun _ _ => by ring
  -- the turnings along the pieces
  have hpiece : ∀ (t : ι) k, (Complex.logChange fun θ : unitInterval =>
      F (AffineMap.lineMap (G (e t k).1) (G (e t k).2) (θ : ℝ))).im =
        Complex.segTurn F₀ (e t k).1 (e t k).2 := fun t k => by
    rw [Complex.segTurn]
    congr 2
    funext θ
    obtain ⟨hz, hzG⟩ := hline t k θ θ.2
    simp only [F, ← hzG, hZ (hseg t k hz)]
  have hA₁seg : ∀ (t : ι) k, segment ℝ (e t k).1 (e t k).2 ⊆ A₁ := fun t k z hz => by
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨θ, hθ, rfl⟩ := hz
    refine ⟨hseg t k (hline t k θ hθ).1, ?_⟩
    show G _ ∉ ⋃ p ∈ Q, ball p δ
    rw [(hline t k θ hθ).2]
    exact (hmemΩ t k θ hθ).2
  have hrim : ∀ t : ι, Complex.segTurn F₀ (e t 0).1 (e t 0).2 = 0 ∧
      Complex.segTurn F₀ (e t 3).1 (e t 3).2 = 0 := fun t => by
    obtain ⟨hts, hvt, -⟩ := mem_cornerTriangles.1 t.2
    obtain ⟨hord, himg, -, hq0⟩ := hq t t.2
    obtain ⟨ι', hι', -⟩ := exists_cornerIndices hts hvt
    have hmem : ∀ i, q t i ∈ (t : Finset E) := fun i =>
      himg.subset (Finset.mem_image_of_mem (q t) (Finset.mem_univ i))
    have hzero : ∀ k, ((e t k).1 = (e t k).2 ∨ ∀ z ∈ segment ℝ (e t k).1 (e t k).2, z ∈ B) →
        Complex.segTurn F₀ (e t k).1 (e t k).2 = 0 := fun k hk => by
      rcases hk with heq' | hB'
      · rw [Complex.segTurn, ← heq']
        simp only [AffineMap.lineMap_same, AffineMap.const_apply]
        rw [Complex.logChange_const (hne _ (hA₁seg t k (left_mem_segment ℝ _ _)))]
        rfl
      · exact Complex.segTurn_eq_zero_of_im_eq_zero (hcont.mono (hA₁seg t k))
          (fun z hz => hne z (hA₁seg t k hz)) fun z hz => hreal z (hA₁seg t k hz) (hB' z hz)
    have hspoke : ∀ i, i ≠ 0 →
        (trianglesAt hS.finite ({v, q t i} : Finset E)).card ≠ 2 →
        ∀ z ∈ segment ℝ (cornerLift hS t₀ t v) (sheetMark hS t₀ μ t {v, q t i}), z ∈ B :=
      fun i hi h2 z hz => mem_boundary_of_singularSpoke
        (fun e' => hi (hord.1 (e'.trans hq0.symm))) t.2 (hmem i) h2
        ((convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _
          (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (by simp))))
          (openFace_subset_convexHull _ (sheetMark_mem_openFace hμ
            (Finset.insert_subset hvt (Finset.singleton_subset_iff.2 (hmem i)))
            (Finset.insert_nonempty _ _) hι')) hz)
    refine ⟨hzero 0 ?_, hzero 3 ?_⟩
    · simp only [e, chainEnds, Matrix.cons_val]
      split_ifs with h2
      exacts [.inl rfl, .inr (hspoke 1 (by decide) h2)]
    · simp only [e, chainEnds, Matrix.cons_val]
      split_ifs with h2
      · exact .inl rfl
      · rw [Finset.pair_comm] at h2
        rw [Finset.pair_comm, segment_symm]
        exact .inr (hspoke 2 (by decide) h2)
  have himL := congrArg Complex.im hmain
  simp only [Complex.im_sum, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, hpiece] at himL
  rw [Fintype.sum_prod_type] at himL
  simp only [Fin.sum_univ_four, (hrim _).1, (hrim _).2, zero_add, add_zero] at himL
  rw [← Finset.sum_coe_sort]
  refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) (himL.trans ?_)
  · simp [e, chainEnds]
  rw [Finset.sum_image (fun x hx y hy he => hinj (hS'U x hx) (hS'U y hy) he)]
  have hw : ∀ x ∈ S', (m (G x) : ℝ) * ∑ i : ι × Fin 4,
      (Complex.logChange fun θ : unitInterval =>
        AffineMap.lineMap (G (e i.1 i.2).1) (G (e i.1 i.2).2) (θ : ℝ) - G x).im =
        4 * π * if IsLargest μ i₀ x then c x else 0 := fun x hx => by
    obtain ⟨n, l, hn, -, -⟩ := hpow x hx
    have hmn : m (G x) = n := by simp [m, hZ (hS'U x hx), ← hn]
    have := h.sum_segTurn_chainEnds ht₁ hv hi₀ hq hμ hF hηlt.le hinj hgen
      (Finset.mem_filter.1 hx).1 (hS'U x hx) (hSsub (Finset.mem_filter.1 hx).1).2
    simp only [Complex.segTurn] at this
    rw [this, hmn, hn]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hw, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_subset (Finset.filter_subset _ _) fun x hxS hx => if_neg fun hl' => hx ?_
  exact hUS x (hmemU x (hSsub hxS).1 hl') hxS

end Canon.ShadowRow

end
