/-
The motion that carries the reading of a piece beside the unit circle.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.Collar
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.WindowReading
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GraphPullback
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PeriodWindow

/-!
# Compact sets of a piece moved beside the unit circle

In a non-separating cut read by a link that sees the two balls, a compact set of the piece that
lies in the low part of the column of the first ball, in the middle part seen through the turn in
the second, or on the graph away from both, is read in one period of space off the south ray. One
motion of space carries the link and this set beside the unit circle, where the reading of the
glued manifold is the image of the reading of the piece.

## Main results

* `DGGPR.SphereSum.IsSelfGraphCut.exists_periodMotion`
-/

noncomputable section

open Set Function Metric Filter Canon
open Canon.CircleSurgery
open scoped Real Manifold ContDiff Topology

namespace DGGPR.SphereSum

universe u v

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {X Y : Canon.ClosedOrientedManifold 3} {φ₁ φ₂ : E3 → Y.carrier} {e : Y.carrier → X.carrier}
  {TX : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) X.carrier}
  {T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Y.carrier} {n : ℕ} {x : Fin n → ℝ}
  {L : SpatialFramedLink} {τ : Fin L.numComponents → ℝ × ℂ → E3}
  {ψ : SphereThree → Y.carrier} {σ : Fin L.numComponents → ℝ × ℂ → Y.carrier}

/-- In the collar of the second ball the graph of the piece covers the turned radial lines. -/
private lemma exists_place_of_mem (h : IsSelfGraphCut X Y φ₁ φ₂ e TX T x) {w : E3}
    (hw : w ∈ collarShell) (hT : φ₂ w ∈ T.1.image) :
    ∃ (j : Fin n) (s : ℝ), 0 < s ∧ Canon.sphereTurn w = s • !₂[x j, -1, 0] := by
  have hw' := sphereTurn_mem_collarShell hw
  have hB : φ₂ w ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1 := by
    rintro (⟨u, hu, he⟩ | ⟨u, hu, he⟩)
    · exact disjoint_left.1 h.cut.disjoint
        (mem_image_of_mem _ (closedBall_subset_closedBall (by norm_num) hu))
        ⟨w, mem_closedBall_zero_iff.2 hw.2.le, he.symm⟩
    · rw [h.cut.injective.2 he] at hu
      linarith [mem_closedBall_zero_iff.1 hu, hw.1]
  refine (h.apply_collar_mem_image_iff hw').1 ?_
  rw [h.cut.turn _ hw', sphereTurn_sphereTurn]
  exact (h.apply_mem_image_iff hB).2 hT

/-- The points of an open part of the column have the radii of its heights. -/
private lemma mem_bounds_of_columnPart {f : ℝ → ℝ} {v : E3} {a b : ℝ}
    (hv : v ∈ columnPart f a b) :
    heightRadius b < ‖v‖ ∧ ‖v‖ < heightRadius a ∧ v ∈ range boxShell := by
  obtain ⟨y, ⟨-, -, hy⟩, rfl⟩ := hv
  rw [comp_apply, norm_boxShell_column]
  exact ⟨strictAnti_heightRadius hy.2, strictAnti_heightRadius hy.1, _, rfl⟩

/-- What reads the compact set lies in the period that starts in the middle of the column; its
classes there are those of the column unless they are graph points, and on the sphere of radius
`2 exp (2π)` it is on the side of the row. -/
private lemma bounds_of_mem (h : IsSelfGraphCut X Y φ₁ φ₂ e TX T x)
    (hg : L.toLink.IsSurgeryGluing Y.orientation τ ψ σ)
    (hk₁ : ∀ w ∈ closedBall (0 : E3) 4,
      toSphereThree w ∉ L.toLink.sphereImage ∧ ψ (toSphereThree w) = φ₁ w)
    (hk₂ : ∀ w ∈ closedBall (0 : E3) 4,
      periodTurnChart w ∉ L.toLink.sphereImage ∧ ψ (periodTurnChart w) = φ₂ w)
    {f : ℝ → ℝ} {z : E3} (hzL : z ∉ L.toLink.image)
    (hz : ψ (toSphereThree z) ∈ φ₁ '' columnPart f 2 (14 / 5) ∨
      ψ (toSphereThree z) ∈ φ₂ '' (Canon.sphereTurn '' columnPart f (16 / 5) (15 / 4)) ∨
      (ψ (toSphereThree z) ∈ T.1.image ∧
        ψ (toSphereThree z) ∉ φ₁ '' closedBall 0 (heightRadius (203 / 100)) ∧
        ψ (toSphereThree z) ∉ φ₂ '' closedBall 0 (4 / heightRadius (37 / 10)))) :
    (heightRadius 3 < ‖z‖ ∧ ‖z‖ < heightRadius 3 * Real.exp (2 * π)) ∧
      ((∃ u : E3, 2 < ‖u‖ ∧ ‖u‖ ≤ 3 ∧ u ∈ range boxShell ∧ shellProj z = shellProj u) ∨
        ψ (toSphereThree z) ∈ T.1.image) ∧
      (‖z‖ = 2 * Real.exp (2 * π) → z 0 = 0 → z 1 < 0) := by
  set Λ := Real.exp (2 * π) with hΛdef
  have hΛ : 7 < Λ := seven_lt_exp_two_pi
  obtain ⟨hρ, hρ'⟩ := heightRadius_mem 3
  have hzS : toSphereThree z ∉ L.toLink.sphereImage := fun hm =>
    hzL (toSphereThree_injective.mem_set_image.1 hm)
  rcases hz with ⟨v, hv, e'⟩ | ⟨_, ⟨v, hv, rfl⟩, e'⟩ | ⟨hy, hy₁, hy₂⟩
  · obtain ⟨h1, h2, hr⟩ := mem_bounds_of_columnPart hv
    have h3 := strictAnti_heightRadius (show (14 / 5 : ℝ) < 3 by norm_num)
    have hv3 : ‖v‖ ≤ 3 := by linarith [(heightRadius_mem 2).2]
    have hv4 : v ∈ closedBall (0 : E3) 4 := mem_closedBall_zero_iff.2 (by linarith)
    obtain rfl : z = v := toSphereThree_injective <| hg.exterior_injective hzS (hk₁ v hv4).1
      (e'.symm.trans (hk₁ v hv4).2.symm)
    refine ⟨⟨by linarith, ?_⟩, .inl ⟨z, by linarith, hv3, hr, rfl⟩, fun h0 => by linarith⟩
    nlinarith
  · obtain ⟨h1, h2, hr⟩ := mem_bounds_of_columnPart hv
    have h3 := strictAnti_heightRadius (show (3 : ℝ) < 16 / 5 by norm_num)
    obtain ⟨hρ₁, -⟩ := heightRadius_mem (15 / 4)
    have hvc : v ∈ collarShell := ⟨by linarith, by linarith⟩
    have hw := sphereTurn_mem_collarShell hvc
    have hw4 : Canon.sphereTurn v ∈ closedBall (0 : E3) 4 :=
      mem_closedBall_zero_iff.2 hw.2.le
    obtain rfl : z = Λ • v := by
      refine toSphereThree_injective ((hg.exterior_injective hzS (hk₂ _ hw4).1
        (e'.symm.trans (hk₂ _ hw4).2.symm)).trans ?_)
      rw [periodTurnChart_eq (norm_pos_iff.1 (zero_lt_one.trans hw.1)), sphereTurn_sphereTurn]
    rw [norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ Λ)]
    exact ⟨⟨by nlinarith, by nlinarith⟩,
      .inl ⟨v, by linarith, by linarith, hr, shellProj_exp_smul v⟩, fun h0 => by nlinarith⟩
  · have hlow : heightRadius 3 < ‖z‖ := not_le.1 fun hle =>
      hy₁ ⟨z, mem_closedBall_zero_iff.2 (hle.trans
          (strictAnti_heightRadius (show (203 / 100 : ℝ) < 3 by norm_num)).le),
        ((hk₁ z (mem_closedBall_zero_iff.2 (by linarith))).2).symm⟩
    have hz0 : 0 < ‖z‖ := by linarith
    obtain ⟨hn, hp⟩ := periodTurnChart_sphereTurn_smul hz0
    set w := Canon.sphereTurn (Λ⁻¹ • z) with hwdef
    have hφw : ‖w‖ ≤ 4 → φ₂ w = ψ (toSphereThree z) := fun hw4 => by
      rw [← (hk₂ w (mem_closedBall_zero_iff.2 hw4)).2, hp]
    refine ⟨⟨hlow, not_le.1 fun hle => ?_⟩, .inr hy, fun hn2 _ => ?_⟩
    · obtain ⟨hρ₁, hρ₁'⟩ := heightRadius_mem (37 / 10)
      have hle' : ‖w‖ ≤ 4 / heightRadius (37 / 10) := by
        rw [hn, div_le_div_iff₀ hz0 (by linarith)]
        nlinarith [strictAnti_heightRadius (show (3 : ℝ) < 37 / 10 by norm_num)]
      exact hy₂ ⟨w, mem_closedBall_zero_iff.2 hle',
        hφw (hle'.trans (div_le_self (by norm_num) (by linarith)))⟩
    · have hw2 : ‖w‖ = 2 := by rw [hn, hn2]; field_simp; ring
      obtain ⟨j, s, hs, hes⟩ := exists_place_of_mem h (w := w)
        ⟨by linarith, by linarith⟩ (by rwa [hφw (by linarith)])
      rw [hwdef, sphereTurn_sphereTurn] at hes
      have h1 := congrArg (fun q : E3 => q 1) hes
      simp only [PiLp.smul_apply, smul_eq_mul] at h1
      norm_num at h1
      nlinarith [inv_pos.2 (show 0 < Λ by linarith)]

/-- A compact set off the cores and the image of the pole is read by a compact set of space. -/
private lemma exists_compact_reading (hg : L.toLink.IsSurgeryGluing Y.orientation τ ψ σ)
    {P : Set Y.carrier} (hP : IsCompact P)
    (hsub : P ⊆ (ψ ∘ toSphereThree) '' L.toLink.imageᶜ) :
    ∃ Z : Set E3, IsCompact Z ∧
      ∀ z, z ∈ Z ↔ z ∉ L.toLink.image ∧ ψ (toSphereThree z) ∈ P := by
  set F := ψ ∘ toSphereThree
  set U := L.toLink.imageᶜ
  have hU : IsOpen U := L.toLink.isCompact_image.isClosed.isOpen_compl
  have hinj : InjOn F U := hg.injOn_comp_toSphereThree
  have hη := (isOpen_image_and_contMDiffAt_invFunOn (f := F) hU
    (fun v hv => hg.isLocalDiffeomorphAt_comp_toSphereThree hv) hinj).2
  refine ⟨invFunOn F U '' P,
    hP.image_of_continuousOn fun y hy => (hη y (hsub hy)).continuousAt.continuousWithinAt,
    fun z => ⟨?_, fun ⟨hz, hzP⟩ => ⟨F z, hzP, hinj.leftInvOn_invFunOn hz⟩⟩⟩
  rintro ⟨y, hy, rfl⟩
  refine ⟨invFunOn_mem (hsub hy), show F (invFunOn F U y) ∈ P from ?_⟩
  rwa [invFunOn_eq (hsub hy)]

/-- **The motion beside the circle.** One motion of space carries the link to the link of the
reading of the glued manifold; a compact set of the piece that lies in the column or on the graph
away from both balls is read off the link, and there the motion carries its reading off the new
link to the reading of its image. -/
theorem IsSelfGraphCut.exists_periodMotion (h : IsSelfGraphCut X Y φ₁ φ₂ e TX T x)
    (hg : L.toLink.IsSurgeryGluing Y.orientation τ ψ σ)
    (hk₁ : ∀ w ∈ closedBall (0 : E3) 4,
      toSphereThree w ∉ L.toLink.sphereImage ∧ ψ (toSphereThree w) = φ₁ w)
    (hk₂ : ∀ w ∈ closedBall (0 : E3) 4,
      periodTurnChart w ∉ L.toLink.sphereImage ∧ ψ (periodTurnChart w) = φ₂ w)
    {A : AmbientIsotopy} {L' U : SpatialFramedLink} {hap : L'.IsApart U}
    (hn : L'.numComponents = L.numComponents) {ψ' : SphereThree → X.carrier}
    {σ' : Fin (L'.join U hap).numComponents → ℝ × ℂ → X.carrier}
    (hU : U.numComponents = 1 ∧
      (∀ k s, U.curve k s = !₂[Real.cos (2 * π * s), -Real.sin (2 * π * s), 0]) ∧
      ∀ k, U.framingNumber k = 0)
    (hL' : ∀ i s, L'.curve i s = windowMap (A.toFun 1 (L.curve (Fin.cast hn i) s)) ∧
      A.toFun 1 (L.curve (Fin.cast hn i) s) ∈ range boxShell ∧
      3 < ‖A.toFun 1 (L.curve (Fin.cast hn i) s)‖)
    (hcoreX : ∀ i s, σ' i (s, 0) ∉ TX.1.image)
    {E : CircleTimesSphere → X.carrier} {m : CircleTimesSphere → CircleTimesSphere}
    (hm : IsIsotopicToIdIn (𝓡 3)
      (shellProj '' {v : E3 | 3 < ‖v‖ ∧ ‖v‖ < 2 * Real.exp (2 * π)}) m)
    (hψ' : ψ' = (E ∘ m) ∘ flatExterior)
    (hE : ∀ v : E3, 1 < ‖v‖ → ‖v‖ < 4 * Real.exp (2 * π) → v ∉ L.toLink.image →
      ψ (toSphereThree v) ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1 ∧
        E (shellProj v) = e (ψ (toSphereThree v)))
    (hσU : ∀ k s, m (stereoProd 1 (-s, 0)) ∉ shellProj '' L.toLink.image ∧
      σ' (Fin.natAdd L'.numComponents k) (s, 0) = E (m (stereoProd 1 (-s, 0))))
    (hA : ∀ v ∈ periodShell,
      A.toFun 1 v ∈ periodShell ∧ m (shellProj (A.toFun 1 v)) = shellProj v)
    {f : ℝ → ℝ} {P : Set Y.carrier} (hP : IsCompact P) (hPcore : ∀ i s, σ i (s, 0) ∉ P)
    (hPmem : ∀ y ∈ P, y ∈ φ₁ '' columnPart f 2 (14 / 5) ∨
      y ∈ φ₂ '' (Canon.sphereTurn '' columnPart f (16 / 5) (15 / 4)) ∨
      (y ∈ T.1.image ∧ y ∉ φ₁ '' closedBall 0 (heightRadius (203 / 100)) ∧
        y ∉ φ₂ '' closedBall 0 (4 / heightRadius (37 / 10)))) :
    ∃ M : AmbientIsotopy,
      (∀ i s, L'.curve i s = M.toFun 1 (L.curve (Fin.cast hn i) s)) ∧
      P ⊆ (ψ ∘ toSphereThree) '' L.toLink.imageᶜ ∧
      ∀ z ∉ L.toLink.image, ψ (toSphereThree z) ∈ P →
        M.toFun 1 z ∉ (L'.join U hap).toLink.image ∧
        ψ (toSphereThree z) ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1 ∧
        ∀ᶠ v in 𝓝 z, ψ' (toSphereThree (M.toFun 1 v)) = e (ψ (toSphereThree v)) := by
  set Λ := Real.exp (2 * π) with hΛdef
  have hΛ : 7 < Λ := seven_lt_exp_two_pi
  obtain ⟨hρ, hρ'⟩ := heightRadius_mem 3
  have hper : ∀ i s, 4 < ‖L.curve i s‖ ∧ ‖L.curve i s‖ < Λ :=
    ColouredTriple.norm_curve_mem (fun w hw => (hk₁ w hw).1) fun w hw => (hk₂ w hw).1
  have h0 : (0 : E3) ∈ closedBall (0 : E3) 4 := mem_closedBall_self (by norm_num)
  have hpole : ψ SphereThree.northPole ∉ P := fun hm' => by
    have e0 : ψ SphereThree.northPole = φ₂ 0 := by
      rw [← (hk₂ 0 h0).2, periodTurnChart, smul_zero, turnChart_zero]
    rw [e0] at hm'
    rcases hPmem _ hm' with ⟨v, hv, e'⟩ | ⟨_, ⟨v, hv, rfl⟩, e'⟩ | ⟨-, -, h₂⟩
    · obtain ⟨-, h2, -⟩ := mem_bounds_of_columnPart hv
      exact disjoint_left.1 h.cut.disjoint
        ⟨v, mem_closedBall_zero_iff.2 (by linarith [(heightRadius_mem 2).2]), e'⟩
        (mem_image_of_mem _ h0)
    · obtain ⟨h1, -, -⟩ := mem_bounds_of_columnPart hv
      have e'' := congrArg norm (h.cut.injective.2 e')
      rw [norm_sphereTurn, norm_zero, div_eq_zero_iff] at e''
      rcases e'' with e'' | e'' <;> linarith [(heightRadius_mem (15 / 4)).1]
    · exact h₂ (mem_image_of_mem _ (mem_closedBall_self
        (div_nonneg (by norm_num) (by linarith [(heightRadius_mem (37 / 10)).1]))))
  have hsub : P ⊆ (ψ ∘ toSphereThree) '' L.toLink.imageᶜ := fun y hy => by
    rcases hg.cover y with ⟨q, hq, rfl⟩ | ⟨i, s, rfl⟩
    · have hqN : q ≠ SphereThree.northPole := fun e' => hpole (e' ▸ hy)
      obtain ⟨v, rfl⟩ : ∃ v, toSphereThree v = q := ⟨_, toSphereThree_ofSphereThree hqN⟩
      exact ⟨v, fun hm' => hq ⟨v, hm', rfl⟩, rfl⟩
    · exact absurd hy (hPcore i s)
  obtain ⟨Z, hZc, hZ⟩ := exists_compact_reading hg hP hsub
  have hb := fun z (hz : z ∈ Z) =>
    bounds_of_mem h hg hk₁ hk₂ (f := f) ((hZ z).1 hz).1 (hPmem _ ((hZ z).1 hz).2)
  -- the south ray
  obtain ⟨k₀⟩ : Nonempty (Fin U.numComponents) := ⟨⟨0, by omega⟩⟩
  have hray : ∀ u : ℝ, m (stereoProd 1 (u, 0)) ∉ shellProj '' L.toLink.image ∧
      E (m (stereoProd 1 (u, 0))) ∉ TX.1.image := fun u => by
    obtain ⟨h1, h2⟩ := hσU k₀ (-u)
    rw [neg_neg] at h1 h2
    exact ⟨h1, h2 ▸ hcoreX _ _⟩
  -- the motion
  obtain ⟨M, hM⟩ := exists_ambientIsotopy_periodWindow hm (c := heightRadius 3 / 2)
    (by linarith) (by linarith) (L.toLink.isCompact_image.union hZc)
    (fun z hz => by
      rw [mul_div_cancel₀ _ two_ne_zero]
      rcases hz with hz | hz
      · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hz
        exact ⟨by linarith [(hper i s).1], by nlinarith [(hper i s).2]⟩
      · exact (hb z hz).1)
    (fun z hz u he => by
      rcases hz with hz | hz
      · exact (hray u).1 (he ▸ mem_image_of_mem _ hz)
      obtain ⟨⟨hlo, hhi⟩, ⟨v, h2, h3, ⟨y, rfl⟩, hv⟩ | hy, -⟩ := hb z hz
      · rw [hv, ← hm.apply_of_notMem (shellProj_notMem_middle h2.le h3)] at he
        exact core_ne_shellProj_boxShell u y (hm.bijective.1 he).symm
      · obtain ⟨hB, hEz⟩ := hE z (by linarith) (by nlinarith) ((hZ z).1 hz).1
        exact (hray u).2 (by rw [← he, hEz, h.apply_mem_image_iff hB]; exact hy))
    fun z hz hn0 h00 => by
      rcases hz with hz | hz
      · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hz
        linarith [(hper i s).2]
      · exact (hb z hz).2.2 hn0 h00
  obtain ⟨N, hNo, hSN, hN⟩ := eventually_nhdsSet_iff_exists.1 hM
  have hflat : ∀ {z : E3}, (toSphereThree z).wCoord ≠ 0 →
      toSphereThree z ∉ (Link.unlink 1).sphereImage := fun hw hm' =>
    hw (sphereImage_unlink_one.subset hm')
  have hML : ∀ i s, L'.curve i s = M.toFun 1 (L.curve (Fin.cast hn i) s) := fun i s => by
    set v := L.curve (Fin.cast hn i) s
    obtain ⟨hw, he⟩ := hN v (hSN (.inl (mem_iUnion.2 ⟨_, s, rfl⟩)))
    obtain ⟨hc, hr, -⟩ := hL' i s
    have hv : v ∈ periodShell :=
      ⟨by linarith [(hper (Fin.cast hn i) s).1], by linarith [(hper (Fin.cast hn i) s).2]⟩
    rw [← (hA v hv).2, ← flatExterior_windowMap hr] at he
    obtain ⟨y, hy⟩ := hr
    refine hc.trans (toSphereThree_injective (isSurgeryGluing_flat.exterior_injective ?_
      (hflat hw) (hm.bijective.1 he).symm))
    rw [← hy, windowMap_boxShell]
    exact fun hm' => boxSpace_notMem_unlink y (toSphereThree_injective.mem_set_image.1 hm')
  have hUw : ∀ k s, (toSphereThree (U.curve k s)).wCoord = 0 := fun k s => by
    refine sphereImage_unlink_one.subset (mem_image_of_mem _ (mem_iUnion.2
      ⟨⟨0, Nat.zero_lt_one⟩, -s, ?_⟩))
    rw [curve_unlink_one, hU.2.1]
    ext a
    fin_cases a <;> simp [HopfPair.horizontalCircle]
  refine ⟨M, hML, hsub, fun z hzL hzP => ?_⟩
  have hzZ : z ∈ Z := (hZ z).2 ⟨hzL, hzP⟩
  have hzN : z ∈ N := hSN (.inr hzZ)
  obtain ⟨⟨hlo, hhi⟩, -⟩ := hb z hzZ
  have h1 : 1 < ‖z‖ := by linarith
  have h4 : ‖z‖ < 4 * Λ := by nlinarith
  refine ⟨fun hm' => ?_, (hE z h1 h4 hzL).1, ?_⟩
  · obtain ⟨a, s, ha⟩ := mem_iUnion.1 hm'
    induction a using Fin.addCases with
    | left i =>
      rw [SpatialFramedLink.join_curve_left, hML] at ha
      exact hzL (mem_iUnion.2 ⟨_, s, M.injective_at 1 ha⟩)
    | right k =>
      rw [SpatialFramedLink.join_curve_right] at ha
      exact (hN z hzN).1 (ha ▸ hUw k s)
  · filter_upwards [hNo.mem_nhds hzN, L.toLink.isCompact_image.isClosed.isOpen_compl.mem_nhds hzL,
      (isOpen_lt continuous_const continuous_norm).mem_nhds h1,
      (isOpen_lt continuous_norm continuous_const).mem_nhds h4] with v hvN hvL hv1 hv4
    rw [hψ', comp_apply, comp_apply, (hN v hvN).2]
    exact (hE v hv1 hv4 hvL).2

end DGGPR.SphereSum

end
