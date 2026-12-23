/-
Arcs out of a convex body, carried onto radial segments.
-/
import Canon.FoamCategories.Ball.Proofs.RoundMoves.CutCylinder
import Canon.FoamCategories.Ball.Proofs.RoundMoves.RadialRing
import Canon.Lemmas.FoamCategories.Lasagna.RoundDisc
import Canon.Lemmas.Jordan.Annulus
import Canon.Lemmas.Jordan.ConvexCell
import Canon.Lemmas.Jordan.CutCompletion
import Canon.Lemmas.Jordan.CutHomeomorph
import Canon.Lemmas.Jordan.Mesh
import Canon.Lemmas.Jordan.PlaneSchoenflies

/-!
# Arcs out of a convex body

Disjoint arcs that lead from different points of the boundary of a convex body to the rim of a
Jordan domain about it are carried onto radial segments by a homeomorphism of the plane that fixes
the body and takes the domain to a round disc.  The ring between them is cut along the first arc
into a capped square, where the other arcs are straightened and their ends slid above their feet.

## Main results

* `FloerLinks.RoundMoves.exists_homeomorph_rays`: in complex coordinates.
* `FloerLinks.RoundMoves.exists_homeomorph_radial`: in the product plane, from the segments to
  the arcs.
-/

noncomputable section

open Set Metric Jordan
open scoped Real

namespace FloerLinks.RoundMoves

/-- **The map of the ring.**  The ring between a convex body and a Jordan curve about it
goes to the radial ring, fixed on the inner rim, the arcs to rays. -/
theorem exists_ringMap {U : Set ℂ} (hU : Convex ℝ U) (hUc : IsCompact U) {o : ℂ}
    (ho : o ∈ interior U) {ρ : ℝ} (hρ : ∀ ξ, rimRadius U o ξ < ρ) {J : Set ℂ}
    (hJ : IsJordanCurve J) (hUJ : U ⊆ inside J) {ι : Type*} [Finite ι] {ζ : ι → Circle}
    (hζ : Function.Injective ζ) {R : ι → ℂ} {S : ι → Set ℂ} (htwo : ∃ i j : ι, i ≠ j)
    (hS : ∀ i, IsArc (S i) (rim U o (ζ i)) (R i)) (hR : ∀ i, R i ∈ J)
    (hsub : ∀ i, S i ⊆ inside J \ U ∪ {rim U o (ζ i), R i})
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    ∃ F : ℂ → ℂ, ContinuousOn F (cell J \ interior U) ∧ InjOn F (cell J \ interior U) ∧
      F '' (cell J \ interior U) = closedBall o ρ \ interior U ∧
      (∀ ξ, F (rim U o ξ) = rim U o ξ) ∧ F '' J = sphere o ρ ∧
      (∀ i, S i ⊆ cell J \ interior U) ∧
      ∀ i, F '' S i = (fun t => ringPt U o ρ (ζ i, t)) '' Icc (0 : ℝ) 1 := by
  classical
  obtain ⟨i₁, i₂, h12⟩ := htwo
  set ζ₁ := ζ i₁
  have hρ0 : 0 < ρ := (rimRadius_pos hUc ho 1).trans (hρ 1)
  have hUne : (interior U).Nonempty := ⟨o, ho⟩
  have hrange := range_rim hU hUc ho
  have hfrU : ∀ ξ, rim U o ξ ∈ frontier U := fun ξ => hrange ▸ mem_range_self ξ
  have hfrsub : frontier U ⊆ U := hUc.isClosed.frontier_subset
  have hin : inside (range (rim U o)) = interior U := by
    rw [hrange, inside_frontier_of_convex hU hUc hUne]
  have hout : outside (range (rim U o)) = Uᶜ := by
    rw [← compl_cell, hrange, cell_frontier_of_convex hU hUc hUne]
  have hsub' : ∀ i, S i ⊆ inside J ∩ outside (range (rim U o)) ∪ {rim U o (ζ i), R i} := fun i => by
    rw [hout, ← sdiff_eq]
    exact hsub i
  obtain ⟨G₀, hG₀c, hG₀i, hG₀im, hG₀b, hG₀J, hG₀S⟩ := exists_annulus_map_cut
    (continuous_rim hU hUc ho) (rim_injective hUc ho) hJ
    (hrange ▸ hfrsub.trans hUJ) (hR i₁) (hR i₂) (hS i₁) (hS i₂) (hdisj _ _ h12) (hsub' i₁)
    (hsub' i₂)
  rw [hin] at hG₀c hG₀i hG₀im
  set A := (inside J ∪ J) \ interior U with hA
  have hAc : IsCompact A := hJ.isCompact_cell.diff isOpen_interior
  have hJA : J ⊆ A := fun z hz =>
    ⟨Or.inr hz, fun h => inside_subset_compl (hUJ (interior_subset h)) hz⟩
  have hrimA : ∀ ξ, rim U o ξ ∈ A := fun ξ => ⟨Or.inl (hUJ (hfrsub (hfrU ξ))), (hfrU ξ).2⟩
  have hSA : ∀ i, S i ⊆ A := fun i z hz => by
    rcases hsub i hz with ⟨h1, h2⟩ | rfl | rfl
    · exact ⟨Or.inl h1, fun h => h2 (interior_subset h)⟩
    · exact hrimA _
    · exact hJA (hR i)
  have hht : ∀ z ∈ A, (G₀ z).2 ∈ Icc (0 : ℝ) 1 := fun z hz =>
    (hG₀im.subset (mem_image_of_mem G₀ hz)).2
  have hmid : ∀ i, ∀ z ∈ S i, z ∉ ({rim U o (ζ i), R i} : Set ℂ) →
      (G₀ z).2 ∈ Ioo (0 : ℝ) 1 := fun i z hz hne => by
    obtain ⟨h1, h2⟩ := (hsub i hz).resolve_right hne
    obtain ⟨hl, hu⟩ := hht z (hSA i hz)
    refine ⟨hl.lt_of_ne' fun h0 => h2 ?_, hu.lt_of_ne fun h1' => ?_⟩
    · rw [hG₀i (hSA i hz) (hrimA (G₀ z).1) (by rw [hG₀b]; exact Prod.ext rfl h0)]
      exact hfrsub (hfrU _)
    · obtain ⟨w, hw, hwe⟩ := hG₀J.symm.subset (⟨mem_univ _, h1'⟩ : G₀ z ∈ univ ×ˢ {(1 : ℝ)})
      exact inside_subset_compl h1 (hG₀i (hJA hw) (hSA i hz) hwe ▸ hw)
  have hR2 : ∀ i, (G₀ (R i)).2 = 1 := fun i => (hG₀J.subset (mem_image_of_mem G₀ (hR i))).2
  have hcut : ∀ i, i ≠ i₁ → ∀ z ∈ S i, (G₀ z).1 ≠ ζ₁ := fun i hi z hz h => by
    obtain ⟨w, hw, hwe⟩ :=
      hG₀S.symm.subset (⟨h, hht z (hSA i hz)⟩ : G₀ z ∈ {ζ₁} ×ˢ Icc (0 : ℝ) 1)
    exact disjoint_left.1 (hdisj i i₁ hi) hz (hG₀i (hSA i₁ hw) (hSA i hz) hwe ▸ hw)
  -- the other arcs in the capped square
  let x : {i // i ≠ i₁} → ℝ := fun i => angleTurn ζ₁ (ζ i.1)
  let y : {i // i ≠ i₁} → ℝ := fun i => angleTurn ζ₁ (G₀ (R i.1)).1
  have hxexp : ∀ i, Circle.exp (2 * π * x i) * ζ₁ = ζ i.1 := fun i => exp_angleTurn
  have hxmem : ∀ i, x i ∈ Ioo (0 : ℝ) 1 := fun i => angleTurn_mem (hζ.ne i.2)
  have hxinj : Function.Injective x := fun i j h =>
    Subtype.ext (hζ (by rw [← hxexp i, ← hxexp j, h]))
  have hSoff : ∀ i : {i // i ≠ i₁}, MapsTo G₀ (S i.1) (offCut ζ₁) := fun i z hz =>
    ⟨hcut i.1 i.2 z hz, hht z (hSA _ hz)⟩
  have hlow : ∀ i : {i // i ≠ i₁}, rollBack ζ₁ (G₀ (rim U o (ζ i.1))) = lowPt (x i) := fun i => by
    rw [hG₀b, ← hxexp i, rollBack_low (hxmem i)]
  have hymem : ∀ i, y i ∈ Ioo (0 : ℝ) 1 := fun i =>
    angleTurn_mem (hcut i.1 i.2 _ (hS i.1).right_mem)
  have hG₀R : ∀ i : {i // i ≠ i₁}, G₀ (R i.1) = (Circle.exp (2 * π * y i) * ζ₁, 1) := fun i =>
    Prod.ext exp_angleTurn.symm (hR2 i.1)
  have hhigh : ∀ i : {i // i ≠ i₁}, rollBack ζ₁ (G₀ (R i.1)) = highPt (y i) := fun i => by
    rw [hG₀R, rollBack_high (hymem i)]
  have H : IsArcSystem x y fun i => rollBack ζ₁ '' (G₀ '' S i.1) := by
    refine ⟨hxmem, hymem, fun i j h => ?_, fun i => ⟨?_, ?_⟩, fun i j hne w _ hi hj => ?_⟩
    · by_contra hne
      have hRR : R i.1 = R j.1 :=
        hG₀i (hJA (hR _)) (hJA (hR _)) (by rw [hG₀R, hG₀R, h])
      exact disjoint_left.1 (hdisj _ _ fun e => hne (Subtype.ext e)) (hS i.1).right_mem
        (hRR ▸ (hS j.1).right_mem)
    · have ha := (hS i.1).image ((continuousOn_rollBack.comp (hG₀c.mono (hSA _)) (hSoff i)))
        (injOn_rollBack.comp (hG₀i.mono (hSA _)) (hSoff i))
      simp only [Function.comp_apply, hlow, hhigh] at ha
      rwa [image_image]
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      by_cases hend : z ∈ ({rim U o (ζ i.1), R i.1} : Set ℂ)
      · rcases hend with rfl | rfl
        · exact Or.inr (Or.inl (hlow i))
        · exact Or.inr (Or.inr (hhigh i))
      · exact Or.inl (rollBack_mem_open (hcut i.1 i.2 z hz) (hmid i.1 z hz hend))
    · obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := hi
      obtain ⟨_, ⟨b, hb, rfl⟩, he⟩ := hj
      exact disjoint_left.1 (hdisj _ _ fun e => hne (Subtype.ext e)) ha
        (hG₀i (hSA _ hb) (hSA _ ha) (injOn_rollBack (hSoff j hb) (hSoff i ha) he) ▸ hb)
  -- their ends are slid above their feet
  have := Fintype.ofFinite {i // i ≠ i₁}
  have : Nonempty {i // i ≠ i₁} := ⟨⟨i₂, h12.symm⟩⟩
  have hfy : ∀ i, x (Function.invFun y (y i)) = x i := fun i => by
    rw [Function.leftInverse_invFun H.high_inj i]
  obtain ⟨h, hhc, hm, h₀, h₁, hh⟩ := exists_interpolation (Finset.univ.image y)
    (fun w => x (Function.invFun y w)) (Finset.forall_mem_image.2 fun i _ => hymem i)
    (Finset.forall_mem_image.2 fun i _ => hfy i ▸ hxmem i)
    (by
      simp only [Finset.coe_image, Finset.coe_univ, image_univ]
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hlt
      simp only [hfy]
      refine lt_of_le_of_ne (not_lt.1 fun hcon => hlt.not_gt (H.lt_of_lt hcon)) fun e => ?_
      exact hlt.ne (congrArg y (hxinj e)))
  have hhy : h ∘ y = x := funext fun i =>
    (hh _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))).trans (hfy i)
  obtain ⟨g, hg, hgS⟩ :=
    (hhy ▸ H.warp hm h₀ h₁ hhc).exists_homeomorph (isArcSystem_vertical hxmem hxinj)
  set τ : ℂ → ℂ := fun z => g (warp h z)
  have hgmem : ∀ z ∈ cappedSquare, g z ∈ cappedSquare := fun z hz => by
    by_cases hzo : z ∈ openCapped
    · exact openCapped_subset (mapsTo_of_fix_compl g hg hzo)
    · rwa [hg z hzo]
  have hτmem : MapsTo τ cappedSquare cappedSquare := fun z hz =>
    hgmem _ (warp_mem hm h₀ h₁ hz)
  have hτc : ContinuousOn τ cappedSquare := g.continuous.comp_continuousOn (continuousOn_warp hhc)
  have hτi : InjOn τ cappedSquare := g.injective.comp_injOn (injOn_warp hm h₀ h₁)
  have hτs : SurjOn τ cappedSquare cappedSquare := fun w hw => by
    have hw' : g.symm w ∈ cappedSquare := by
      by_cases hwo : g.symm w ∈ openCapped
      · exact openCapped_subset hwo
      · rwa [show g.symm w = w by rw [← hg _ hwo, g.apply_symm_apply]]
    obtain ⟨z, hz, hze⟩ := exists_warp_eq h₀ h₁ hhc hw'
    exact ⟨z, hz, by rw [show τ z = g (warp h z) from rfl, hze, g.apply_symm_apply]⟩
  have hside : ∀ z, z.re = 0 ∨ z.re = 1 → τ z = z := fun z hz => by
    show g (warp h z) = z
    rw [warp_side h₀ h₁ hz]
    refine hg z fun ho' => ?_
    rcases hz with hz | hz <;> linarith [ho'.1.1, ho'.1.2]
  have hbot : ∀ t, τ (lowPt t) = lowPt t := fun t => by
    show g (warp h _) = _
    rw [warp_lowPt, hg _ (lowPt_notMem t)]
  have hfib : ∀ a ∈ cappedSquare, ∀ b ∈ cappedSquare,
      unroll ζ₁ a = unroll ζ₁ b ↔ unroll ζ₁ (τ a) = unroll ζ₁ (τ b) := fun a ha b hb => by
    constructor <;> intro he
    · rcases eq_or_sides_of_unroll_eq ha hb he with rfl | ⟨ha', hb'⟩
      · rfl
      · rwa [hside a ha', hside b hb']
    · rcases eq_or_sides_of_unroll_eq (hτmem ha) (hτmem hb) he with he' | ⟨ha', hb'⟩
      · rw [hτi ha hb he']
      · rwa [hτi (hτmem ha) ha (hside _ ha'), hτi (hτmem hb) hb (hside _ hb')] at he
  -- the map of the ring
  set Gi := Function.invFunOn G₀ A
  have hGi : ∀ p : Circle × ℝ, p.2 ∈ Icc (0 : ℝ) 1 → Gi p ∈ A ∧ G₀ (Gi p) = p := fun p hp =>
    Function.invFunOn_pos (hG₀im.symm.subset ⟨mem_univ _, hp⟩)
  have hring := image_ringPt hU hUc ho hρ
  obtain ⟨F, hFc, hFi, hFeq⟩ := exists_descend isCompact_cappedSquare
    (f := Gi ∘ unroll ζ₁) (g := fun z => ringPt U o ρ (unroll ζ₁ (τ z)))
    ((continuousOn_invFunOn hAc hG₀c hG₀i).comp continuousOn_unroll
      fun z hz => hG₀im.symm.subset (unroll_mem hz))
    ((continuous_ringPt hU hUc ho).comp_continuousOn (continuousOn_unroll.comp hτc hτmem))
    fun a ha b hb => by
      rw [(injOn_ringPt hUc ho hρ).eq_iff (unroll_mem (hτmem ha)) (unroll_mem (hτmem hb)),
        ← hfib a ha b hb]
      refine ⟨fun he => ?_, congrArg Gi⟩
      rw [← (hGi _ (unroll_mem (ζ₁ := ζ₁) ha).2).2, ← (hGi _ (unroll_mem (ζ₁ := ζ₁) hb).2).2]
      exact congrArg G₀ he
  have hfA : (Gi ∘ unroll ζ₁) '' cappedSquare = A := by
    refine Subset.antisymm (image_subset_iff.2 fun z hz => (hGi _ (unroll_mem hz).2).1)
      fun z hz => ?_
    obtain ⟨c, hc, hce⟩ := exists_unroll_eq (ζ₁ := ζ₁) (hht z hz)
    exact ⟨c, hc, by rw [Function.comp_apply, hce]; exact hG₀i.leftInvOn_invFunOn hz⟩
  rw [hfA] at hFc hFi
  have key : ∀ z ∈ A, ∀ c ∈ cappedSquare, unroll ζ₁ c = G₀ z →
      F z = ringPt U o ρ (unroll ζ₁ (τ c)) := fun z hz c hc hce => by
    rw [← hFeq c hc, Function.comp_apply, hce,
      show Gi (G₀ z) = z from hG₀i.leftInvOn_invFunOn hz]
  have hFim : F '' A = closedBall o ρ \ interior U := by
    rw [← hring]
    refine Subset.antisymm (image_subset_iff.2 fun z hz => ?_) ?_
    · obtain ⟨c, hc, hce⟩ := exists_unroll_eq (ζ₁ := ζ₁) (hht z hz)
      exact ⟨_, unroll_mem (hτmem hc), (key z hz c hc hce).symm⟩
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨d, hd, rfl⟩ := exists_unroll_eq (ζ₁ := ζ₁) hp.2
      obtain ⟨c, hc, rfl⟩ := hτs hd
      exact ⟨_, (hfA.subset (mem_image_of_mem _ hc)), hFeq c hc⟩
  have hFrim : ∀ ξ, F (rim U o ξ) = rim U o ξ := fun ξ => by
    obtain ⟨c, hc, hce⟩ := exists_unroll_eq (ζ₁ := ζ₁) (p := (ξ, 0)) (left_mem_Icc.2 zero_le_one)
    have hc0 : c = lowPt c.re := Complex.ext rfl ((div_eq_zero_iff.1
      (congrArg Prod.snd hce)).resolve_right (cap_pos_of_mem hc).ne')
    rw [key _ (hrimA ξ) c hc (by rw [hG₀b, hce]), hc0, hbot, ← hc0, hce, ← rim_eq_ringPt]
  have hFS : ∀ i, F '' S i = (fun t => ringPt U o ρ (ζ i, t)) '' Icc (0 : ℝ) 1 := fun i => by
    by_cases hi : i = i₁
    · subst hi
      have hfib₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ A, G₀ z = (ζ₁, t) →
          F z = ringPt U o ρ (ζ₁, t) := fun t ht z hz hzt => by
        obtain ⟨hm', hh'⟩ := mk_mul_cap (x := 0) (left_mem_Icc.2 zero_le_one) ht
        have hu : unroll ζ₁ ⟨0, t * cap 0⟩ = (ζ₁, t) := Prod.ext (by simp [unroll]) hh'
        rw [key z hz _ hm' (hu.trans hzt.symm), hside _ (Or.inl rfl), hu]
      refine Subset.antisymm (image_subset_iff.2 fun z hz => ?_) (image_subset_iff.2 fun t ht => ?_)
      · obtain ⟨h1, h2⟩ := hG₀S.subset (mem_image_of_mem G₀ hz)
        exact ⟨_, h2, (hfib₁ _ h2 z (hSA _ hz) (Prod.ext h1 rfl)).symm⟩
      · obtain ⟨z, hz, hze⟩ := hG₀S.symm.subset (⟨rfl, ht⟩ : (ζ₁, t) ∈ {ζ₁} ×ˢ Icc (0 : ℝ) 1)
        exact ⟨z, hz, hfib₁ t ht z (hSA _ hz) hze⟩
    · have hseg := hgS ⟨i, hi⟩
      rw [image_image, image_image, segment_lowPt_highPt] at hseg
      have e1 : F '' S i = (fun c => ringPt U o ρ (unroll ζ₁ c)) ''
          ((fun z => g (warp h (rollBack ζ₁ z))) '' (G₀ '' S i)) := by
        simp only [image_image]
        exact image_congr fun z hz =>
          key z (hSA i hz) _ (rollBack_mem (hSoff ⟨i, hi⟩ hz)) (unroll_rollBack (hSoff ⟨i, hi⟩ hz))
      rw [show ((⟨i, hi⟩ : {j // j ≠ i₁}) : ι) = i from rfl] at hseg
      rw [e1, hseg, image_image]
      refine image_congr fun t ht => ?_
      rw [show ζ i = _ from (hxexp ⟨i, hi⟩).symm]
      exact congrArg (ringPt U o ρ)
        (Prod.ext rfl (mk_mul_cap (Ioo_subset_Icc_self (hxmem ⟨i, hi⟩)) ht).2)
  have hτtop : ∀ c ∈ cappedSquare, (unroll ζ₁ c).2 = 1 ↔ (unroll ζ₁ (τ c)).2 = 1 := fun c hc => by
    refine ⟨fun h1 => ?_, fun h1 => by_contra fun hlt => ?_⟩
    · have hc1 : c = highPt c.re := Complex.ext rfl ((div_eq_one_iff_eq
        (cap_pos_of_mem hc).ne').1 h1)
      rw [hc1, show τ (highPt c.re) = highPt (h c.re) from ?_]
      · exact div_self (zero_lt_one.trans_le (one_le_cap
          ⟨h₀ ▸ hm.monotone hc.1.1, h₁ ▸ hm.monotone hc.1.2⟩)).ne'
      · show g (warp h _) = _
        rw [warp_highPt hc.1, hg _ (highPt_notMem _)]
    · by_cases hco : c ∈ openCapped
      · exact (height_mem_Ioo (mapsTo_of_fix_compl g hg (warp_mem_open hm h₀ h₁ hco))).2.ne h1
      · suffices hfix : τ c = c by rw [hfix] at h1; exact hlt h1
        by_cases hre : c.re = 0 ∨ c.re = 1
        · exact hside c hre
        push Not at hre
        have him : c.im = 0 := by
          by_contra him
          exact hco ⟨⟨hc.1.1.lt_of_ne' hre.1, hc.1.2.lt_of_ne hre.2⟩, hc.2.1.lt_of_ne' him,
            hc.2.2.lt_of_ne fun e => hlt (by
              show c.im / cap c.re = 1
              rw [e, div_self (cap_pos_of_mem hc).ne'])⟩
        rw [show c = lowPt c.re from Complex.ext rfl him, hbot]
  have hFJ : F '' J = sphere o ρ := by
    have hnorm : ∀ p : Circle × ℝ, p.2 ∈ Icc (0 : ℝ) 1 →
        (p.2 = 1 ↔ ringPt U o ρ p ∈ sphere o ρ) := fun p hp => by
      rw [mem_sphere, dist_eq_norm, ringPt, add_sub_cancel_left, norm_smul, Circle.norm_coe,
        mul_one, Real.norm_of_nonneg (ringPt_radius_pos hUc ho hρ0 hp).le]
      constructor <;> intro h'
      · rw [h']
        ring
      · have h0 : (1 - p.2) * (ρ - rimRadius U o p.1) = 0 := by linear_combination -h'
        linarith [(mul_eq_zero.1 h0).resolve_right (sub_ne_zero.2 (hρ p.1).ne')]
    refine Subset.antisymm (image_subset_iff.2 fun z hz => ?_) fun w hw => ?_
    · obtain ⟨c, hc, hce⟩ := exists_unroll_eq (ζ₁ := ζ₁) (hht z (hJA hz))
      have h1 : (unroll ζ₁ c).2 = 1 := by
        rw [hce]
        exact (hG₀J.subset (mem_image_of_mem G₀ hz)).2
      rw [mem_preimage, key z (hJA hz) c hc hce]
      exact (hnorm _ (height_mem (hτmem hc))).1 ((hτtop c hc).1 h1)
    · have hw' : w ∈ closedBall o ρ \ interior U := by
        refine ⟨sphere_subset_closedBall hw, fun hwi => ?_⟩
        have hne : w ≠ o := ne_of_mem_sphere hw hρ0.ne'
        obtain ⟨ξ, hξ⟩ := exists_polar hne
        have := (polar_mem_iff hU hUc ho (norm_nonneg (w - o)) ξ).2.1.1 (hξ ▸ hwi)
        rw [← dist_eq_norm, mem_sphere.1 hw] at this
        exact (hρ ξ).not_gt this
      obtain ⟨z, hz, rfl⟩ := hFim.symm.subset hw'
      obtain ⟨c, hc, hce⟩ := exists_unroll_eq (ζ₁ := ζ₁) (hht z hz)
      rw [key z hz c hc hce, ← hnorm _ (height_mem (hτmem hc)), ← hτtop c hc, hce] at hw
      obtain ⟨z', hz', hze⟩ := hG₀J.symm.subset (⟨mem_univ _, hw⟩ : G₀ z ∈ univ ×ˢ {(1 : ℝ)})
      exact ⟨z, hG₀i (hJA hz') hz hze ▸ hz', rfl⟩
  exact ⟨F, hFc, hFi, hFim, hFrim, hFJ, hSA, hFS⟩

/-- **Arcs to rays.**  A homeomorphism of the plane that fixes a convex body carries a Jordan
domain about it to a round disc and given disjoint arcs to radial segments. -/
theorem exists_homeomorph_rays {U : Set ℂ} (hU : Convex ℝ U) (hUc : IsCompact U) {o : ℂ}
    (ho : o ∈ interior U) {ρ : ℝ} (hρ : ∀ ξ, rimRadius U o ξ < ρ) {J : Set ℂ}
    (hJ : IsJordanCurve J) (hUJ : U ⊆ inside J) {ι : Type*} [Finite ι] {ζ : ι → Circle}
    (hζ : Function.Injective ζ) {R : ι → ℂ} {S : ι → Set ℂ} (htwo : ∃ i j : ι, i ≠ j)
    (hS : ∀ i, IsArc (S i) (rim U o (ζ i)) (R i)) (hR : ∀ i, R i ∈ J)
    (hsub : ∀ i, S i ⊆ inside J \ U ∪ {rim U o (ζ i), R i})
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    ∃ G : ℂ ≃ₜ ℂ, EqOn G id U ∧ G '' cell J = closedBall o ρ ∧
      ∀ i, G '' S i = (fun t => ringPt U o ρ (ζ i, t)) '' Icc (0 : ℝ) 1 := by
  have hρ0 : 0 < ρ := (rimRadius_pos hUc ho 1).trans (hρ 1)
  obtain ⟨F, hFc, hFi, hFim, hFrim, hFJ, hSA, hFS⟩ :=
    exists_ringMap hU hUc ho hρ hJ hUJ hζ htwo hS hR hsub hdisj
  set A := cell J \ interior U with hA
  have hAc : IsCompact A := hJ.isCompact_cell.diff isOpen_interior
  have hrange := range_rim hU hUc ho
  have hJA : J ⊆ A := fun z hz =>
    ⟨Or.inr hz, fun h => inside_subset_compl (hUJ (interior_subset h)) hz⟩
  -- the map of the closed domain
  have hUA : U ∩ A = frontier U := by
    rw [hA, cell, ← inter_sdiff_assoc, inter_eq_left.2 (hUJ.trans subset_union_left),
      hUc.isClosed.frontier_eq]
  have hUball : U ⊆ ball o ρ := fun z hz => by
    by_cases hzo : z = o
    · rw [hzo]
      exact mem_ball_self hρ0
    obtain ⟨ξ, hξ⟩ := exists_polar hzo
    rw [mem_ball, dist_eq_norm]
    exact ((polar_mem_iff hU hUc ho (norm_nonneg (z - o)) ξ).1.1 (hξ ▸ hz)).trans_lt (hρ ξ)
  obtain ⟨k, hkc, hki, hkU, hkA⟩ := exists_glue_of_isClosed hUc.isClosed hAc.isClosed
    continuousOn_id hFc (injOn_id U) hFi
    (fun z hz => by
      obtain ⟨ξ, rfl⟩ := hrange.symm.subset (hUA.subset hz)
      exact (hFrim ξ).symm)
    (by
      rw [image_id, image_id, hUA, hFim, hUc.isClosed.frontier_eq]
      exact fun z hz => ⟨hz.1, hz.2.2⟩)
  have hcell : U ∪ A = cell J := by
    rw [hA]
    exact Subset.antisymm (union_subset (hUJ.trans subset_union_left) sdiff_subset)
      fun z hz => (em (z ∈ interior U)).imp (fun h => interior_subset h) fun h => ⟨hz, h⟩
  rw [hcell] at hkc hki
  have hkim : k '' cell J = closedBall o ρ := by
    rw [← hcell, image_union, hkU.image_eq, hkA.image_eq, image_id, hFim]
    exact Subset.antisymm (union_subset (hUball.trans ball_subset_closedBall) sdiff_subset)
      fun z hz => (em (z ∈ interior U)).imp (fun h => interior_subset h) fun h => ⟨hz, h⟩
  have hkJ : k '' J = sphere o ρ := by rw [(hkA.mono hJA).image_eq, hFJ]
  -- and of the plane
  have hball : interior (closedBall o ρ) = ball o ρ := interior_closedBall o hρ0.ne'
  have hne : (interior (closedBall o ρ)).Nonempty := ⟨o, hball ▸ mem_ball_self hρ0⟩
  have hsph : IsJordanCurve (sphere o ρ) := frontier_closedBall o hρ0.ne' ▸
    isJordanCurve_frontier_of_convex (convex_closedBall o ρ) (isCompact_closedBall o ρ) hne
  have hsin : inside (sphere o ρ) = ball o ρ := by
    rw [← frontier_closedBall o hρ0.ne', inside_frontier_of_convex (convex_closedBall o ρ)
      (isCompact_closedBall o ρ) hne, hball]
  obtain ⟨G₁, hG₁⟩ := Jordan.exists_homeomorph_plane hJ hsph (hkc.mono subset_union_right)
    (hki.mono subset_union_right) hkJ
  have hG₁in : G₁ '' (inside J)ᶜ = (ball o ρ)ᶜ := by
    rw [image_compl_eq G₁.bijective, ← inside_image, hG₁.image_eq, hkJ, hsin]
  have hinter : cell J ∩ (inside J)ᶜ = J := by
    rw [cell, union_inter_distrib_right, inter_compl_self, empty_union,
      inter_eq_left.2 (show J ⊆ (inside J)ᶜ from fun z hz h => inside_subset_compl h hz)]
  obtain ⟨G, hGc, hGi', hGk, hG₁'⟩ := exists_glue_of_isClosed hJ.isCompact_cell.isClosed
    hJ.isOpen_inside.isClosed_compl hkc G₁.continuous.continuousOn hki G₁.injective.injOn
    (by rw [hinter]; exact hG₁.symm)
    (by
      rw [hkim, hG₁in, hinter, hkJ]
      intro z hz
      rcases lt_or_eq_of_le (mem_closedBall.1 hz.1) with h' | h'
      · exact absurd (mem_ball.2 h') hz.2
      · exact h')
  have huniv : cell J ∪ (inside J)ᶜ = univ :=
    eq_univ_of_forall fun z => (em (z ∈ inside J)).imp (fun h => Or.inl h) id
  rw [huniv] at hGc hGi'
  have hGsurj : Function.Surjective G := fun w => by
    by_cases hw : w ∈ closedBall o ρ
    · obtain ⟨z, hz, rfl⟩ := hkim.symm.subset hw
      exact ⟨z, hGk hz⟩
    · obtain ⟨z, hz, rfl⟩ := hG₁in.symm.subset fun h' => hw (ball_subset_closedBall h')
      exact ⟨z, hG₁' hz⟩
  obtain ⟨Ge, hGe⟩ := exists_homeomorph_of_bijective (continuousOn_univ.1 hGc)
    ⟨injOn_univ.1 hGi', hGsurj⟩
  refine ⟨Ge, fun z hz => ?_, ?_, fun i => ?_⟩
  · rw [hGe, hGk (hcell ▸ Or.inl hz), hkU hz]
  · rw [image_congr fun z _ => hGe z, hGk.image_eq, hkim]
  · rw [image_congr fun z _ => hGe z, ← hFS i]
    exact image_congr fun z hz =>
      (hGk (hcell ▸ Or.inr (hSA i hz))).trans (hkA (hSA i hz))

/-- A homeomorphism of the plane that fixes a convex body takes radial segments about it onto
given disjoint arcs that lead out of it. -/
theorem exists_homeomorph_radial {ι : Type} [Finite ι] {Q : Set (ℝ × ℝ)} {o : ℝ × ℝ} {ρ : ℝ}
    (hQc : IsCompact Q) (hQ : Convex ℝ Q) (ho : o ∈ interior Q)
    (hQD : Q ⊆ interior (FoamCat.roundDisc o ρ)) (Ψ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
    (hQV : Q ⊆ interior (Ψ '' FoamCat.roundDisc o ρ)) {q w z : ι → ℝ × ℝ}
    {L : ι → Set (ℝ × ℝ)} (htwo : ∃ i j : ι, i ≠ j) (hq : ∀ i, q i ∈ frontier Q)
    (hinj : Function.Injective q) (hw : ∀ i, w i ∈ frontier (FoamCat.roundDisc o ρ))
    (hray : ∀ i, q i ∈ segment ℝ o (w i)) (hL : ∀ i, Jordan.IsArc (L i) (q i) (z i))
    (hz : ∀ i, z i ∈ frontier (Ψ '' FoamCat.roundDisc o ρ))
    (hLV : ∀ i, L i ⊆ interior (Ψ '' FoamCat.roundDisc o ρ) \ Q ∪ {q i, z i})
    (hdisj : ∀ i j, i ≠ j → Disjoint (L i) (L j)) :
    ∃ k : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), EqOn k id Q ∧
      k '' FoamCat.roundDisc o ρ = Ψ '' FoamCat.roundDisc o ρ ∧
      ∀ i, k '' segment ℝ (q i) (w i) = L i := by
  set e : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
  set e' : ℂ ≃ₜ ℝ × ℝ := e.toHomeomorph
  set r := |ρ| with hr
  set c := e.symm o
  set U := e ⁻¹' Q
  have hdisc : e' ⁻¹' FoamCat.roundDisc o ρ = closedBall c r := by
    ext x
    rw [mem_closedBall, dist_eq_norm, Complex.norm_def, Real.sqrt_le_left (abs_nonneg ρ), sq_abs,
      Complex.normSq_apply]
    simp [e', e, c, FoamCat.roundDisc, pow_two]
  have hr0 : r ≠ 0 := fun h0 => by
    have h1 : interior (closedBall c r) = ∅ := by rw [h0, closedBall_zero, interior_singleton]
    have h2 : e'.symm o ∈ e' ⁻¹' interior (FoamCat.roundDisc o ρ) := by
      rw [mem_preimage, e'.apply_symm_apply]
      exact hQD (interior_subset ho)
    rw [e'.preimage_interior, hdisc, h1] at h2
    exact h2
  have hU : Convex ℝ U := hQ.linear_preimage e.toLinearMap
  have hUc : IsCompact U := e'.isCompact_preimage.2 hQc
  have hc : c ∈ interior U := by
    show c ∈ interior (e' ⁻¹' Q)
    rw [← e'.preimage_interior, mem_preimage]
    simpa [e', c] using ho
  have hUD : U ⊆ ball c r := by
    rw [← interior_closedBall c hr0, ← hdisc, ← e'.preimage_interior]
    exact preimage_mono hQD
  have hρ : ∀ ξ, rimRadius U c ξ < r := fun ξ => by
    have h1 := hUD ((polar_mem_iff hU hUc hc (rimRadius_pos hUc hc ξ).le ξ).1.2 le_rfl)
    rwa [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg (rimRadius_pos hUc hc ξ).le] at h1
  have hrpos : 0 < r := abs_nonneg ρ |>.lt_of_ne' hr0
  have hsph : IsJordanCurve (sphere c r) := frontier_closedBall c hr0 ▸
    isJordanCurve_frontier_of_convex (convex_closedBall c r) (isCompact_closedBall c r)
      ⟨c, interior_closedBall c hr0 ▸ mem_ball_self hrpos⟩
  have hsin : inside (sphere c r) = ball c r := by
    rw [← frontier_closedBall c hr0, inside_frontier_of_convex (convex_closedBall c r)
      (isCompact_closedBall c r) ⟨c, interior_closedBall c hr0 ▸ mem_ball_self hrpos⟩,
      interior_closedBall c hr0]
  set φ : ℂ ≃ₜ ℂ := (e'.trans Ψ).trans e'.symm
  set J := φ '' sphere c r
  have hJ : IsJordanCurve J := by
    obtain ⟨γ, hγ, hγi, hγr⟩ := hsph
    exact ⟨φ ∘ γ, φ.continuous.comp hγ, φ.injective.comp hγi, by rw [range_comp, hγr]⟩
  have hV : e' ⁻¹' (Ψ '' FoamCat.roundDisc o ρ) = φ '' closedBall c r := by
    rw [← hdisc, ← e'.image_symm]
    simp [φ, image_image]
  have hVi : e' ⁻¹' interior (Ψ '' FoamCat.roundDisc o ρ) = inside J := by
    rw [e'.preimage_interior, hV, ← φ.image_interior, interior_closedBall c hr0, inside_image,
      hsin]
  have hVf : e' ⁻¹' frontier (Ψ '' FoamCat.roundDisc o ρ) = J := by
    rw [e'.preimage_frontier, hV, ← φ.image_frontier, frontier_closedBall c hr0]
  have hdir : ∀ i, ∃ ξ : Circle, e.symm (q i) = rim U c ξ ∧ e.symm (w i) = ringPt U c r (ξ, 1) := by
    intro i
    have hwf : e.symm (w i) ∈ sphere c r := by
      rw [← frontier_closedBall c hr0, ← hdisc, ← e'.preimage_frontier, mem_preimage]
      simpa [e'] using hw i
    have hqf : e.symm (q i) ∈ frontier U := by
      show e.symm (q i) ∈ frontier (e' ⁻¹' Q)
      rw [← e'.preimage_frontier, mem_preimage]
      simpa [e'] using hq i
    obtain ⟨ξ, hξ⟩ := exists_polar (ne_of_mem_sphere hwf hr0)
    rw [← dist_eq_norm, mem_sphere.1 hwf] at hξ
    obtain ⟨a, b, ha, hb, hab, hq'⟩ := hray i
    have hqe : e.symm (q i) = c + (b * r) • (ξ : ℂ) := by
      rw [← hq', map_add, map_smul, map_smul, hξ]
      obtain rfl : a = 1 - b := by linarith
      show (1 - b) • c + b • (c + r • (ξ : ℂ)) = _
      module
    refine ⟨ξ, ?_, by simp [ringPt, hξ]⟩
    have hb' := (polar_mem_iff hU hUc hc (mul_nonneg hb hrpos.le) ξ).2.2.1 (hqe ▸ hqf)
    rw [hqe, hb', rim]
  choose ξ hξq hξw using hdir
  obtain ⟨G, hGU, hGJ, hGS⟩ := exists_homeomorph_rays hU hUc hc hρ hJ
    (hVi ▸ preimage_mono hQV) (ζ := ξ)
    (fun i j h => hinj (e.symm.injective (by rw [hξq, hξq, h]))) (R := fun i => e'.symm (z i))
    (S := fun i => e' ⁻¹' L i) htwo
    (fun i => by
      rw [← hξq i, ← e'.image_symm]
      exact (hL i).image e'.symm.continuous.continuousOn e'.symm.injective.injOn)
    (fun i => by
      rw [← hVf, mem_preimage, e'.apply_symm_apply]
      exact hz i)
    (fun i x hx => by
      rcases hLV i hx with ⟨h1, h2⟩ | h1 | h1
      · exact Or.inl ⟨hVi.subset h1, h2⟩
      · refine Or.inr (Or.inl ?_)
        rw [← hξq i, ← h1]
        exact (e'.symm_apply_apply x).symm
      · refine Or.inr (Or.inr ?_)
        rw [mem_singleton_iff, ← mem_singleton_iff.1 h1]
        exact (e'.symm_apply_apply x).symm)
    fun i j hne => (hdisj i j hne).preimage e'
  have hcellJ : cell J = φ '' closedBall c r := by
    rw [cell_image, cell, hsin, ball_union_sphere]
  refine ⟨(e'.symm.trans G.symm).trans e', fun x hx => ?_, ?_, fun i => ?_⟩
  · have hxU : e'.symm x ∈ U := by simpa [U, e'] using hx
    have : G.symm (e'.symm x) = e'.symm x := G.injective (by rw [G.apply_symm_apply, hGU hxU]; rfl)
    simp [this]
  · show (fun x => e' (G.symm (e'.symm x))) '' _ = _
    rw [← image_image e', ← image_image G.symm, e'.image_symm, hdisc, ← hGJ, hcellJ]
    simp [φ, ← hdisc, image_image]
    rw [← image_image Ψ e', e'.image_preimage]
  · show (fun x => e' (G.symm (e'.symm x))) '' _ = _
    have hsg : e'.symm '' segment ℝ (q i) (w i) =
        segment ℝ (rim U c (ξ i)) (ringPt U c r (ξ i, 1)) := by
      rw [← hξq i, ← hξw i]
      exact image_segment ℝ e.symm.toLinearMap.toAffineMap _ _
    have hlin : (fun t => ringPt U c r (ξ i, t)) '' Icc (0 : ℝ) 1 =
        segment ℝ (rim U c (ξ i)) (ringPt U c r (ξ i, 1)) := by
      rw [segment_eq_image]
      refine image_congr fun t _ => ?_
      simp only [rim, ringPt]
      module
    rw [← image_image e', ← image_image G.symm, hsg, ← hlin, ← hGS i]
    simp [image_image, e'.image_preimage]

end FloerLinks.RoundMoves
