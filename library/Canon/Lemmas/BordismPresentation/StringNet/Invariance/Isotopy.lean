import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Fragments
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Link
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# A small displacement of a disc links

A displacement that keeps the vertices of a graph off the punctures is linked with the identity:
it is cut into fragments, each supported in a small place of invariance.

## Main results

* `BordismPresentation.StringNets.linked_of_displacement`: the displacement links.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Topology Function
open _root_.BordismPresentation.StringNet
open scoped Manifold NNReal

universe w s v u

/-- Finitely many positive numbers have a positive lower bound. -/
theorem exists_pos_le_of_finite {α : Type*} {Z : Set α} (hZ : Z.Finite) {φ : α → ℝ}
    (hφ : ∀ x ∈ Z, 0 < φ x) : ∃ η > (0 : ℝ), ∀ x ∈ Z, η ≤ φ x := by
  rcases Z.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun x hx => hx.elim⟩
  · obtain ⟨m, hm, hmin⟩ := hZ.toFinset.exists_min_image φ (hZ.toFinset_nonempty.2 hne)
    exact ⟨φ m, hφ m (hZ.mem_toFinset.1 hm), fun x hx => hmin x (hZ.mem_toFinset.2 hx)⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  [T2Space S] {σ : SurfaceOrientation S} {M : Type w} {P : Set S} {h : ℂ → S}

/-- **A displacement that keeps the vertices off the punctures is linked with the identity.** -/
theorem linked_of_displacement (hd : IsEmbeddedDisc σ univ h) (hP : P.Finite)
    {s : ColouredGraph C σ Pᶜ → M} (hinv : IsMoveInvariant σ P h s) (G : ColouredGraph C σ Pᶜ)
    {F : ℂ ≃ₜ ℂ} (hF : IsPlaneAut F) {f g : ℂ → ℝ} (hf : IsTameFun (1 / 4) f)
    (hg : IsTameFun (1 / 4) g) (hf0 : ∀ x, x ∉ openUnitSquare → f x = 0)
    (hg0 : ∀ x, x ∉ openUnitSquare → g x = 0)
    (hkeep : ∀ v, ∀ y ∈ unitSquare, discMap h F (G.vertex v) = h y →
      ∀ p ∈ punctures h P, max |f y| |g y| < boxDist p y)
    {D : ℂ ≃ₜ ℂ} (hD : ∀ x, D x = disp f g x) : Linked s h G F (F.trans D) := by
  classical
  -- the markers, in the coordinates of the disc
  have hMfin : (markers G.toGraphData).Finite := (finite_range _).union (finite_range _)
  let Y : Set ℂ := unitSquare ∩ h ⁻¹' (discMap h F '' markers G.toGraphData)
  have hY : Y.Finite := ((hMfin.image _).image (invFunOn h unitSquare)).subset fun y hy =>
    ⟨h y, hy.2, invFunOn_disc_eq hd hy.1⟩
  have hZ := finite_punctures hd hP
  obtain ⟨η, hη, hsepY⟩ := exists_pos_le_of_finite hY.offDiag (φ := fun q => dist q.1 q.2)
    fun q hq => dist_pos.2 hq.2.2
  obtain ⟨δ, hδ, hsepV⟩ := exists_pos_le_of_finite
    (Z := {q ∈ Y ×ˢ punctures h P | ∃ v, discMap h F (G.vertex v) = h q.1})
    ((hY.prod hZ).subset fun q hq => hq.1)
    (φ := fun q => boxDist q.2 q.1 - max |f q.1| |g q.1|)
    fun q ⟨hq, v, hv⟩ => sub_pos.2 (hkeep v q.1 hq.1.1 hv q.2 hq.2)
  obtain ⟨κ, hκ, hsepP⟩ : ∃ κ : ℂ → ℝ, (∀ z, 0 < κ z) ∧
      ∀ z, ∀ p ∈ punctures h P, p ≠ z → κ z ≤ dist z p := by
    choose κ hκ hκ' using fun z : ℂ => exists_pos_le_of_finite (hZ.subset
      (sdiff_subset : punctures h P \ {z} ⊆ punctures h P)) (φ := fun p => dist z p)
      fun p hp => dist_pos.2 fun e => hp.2 e.symm
    exact ⟨κ, hκ, fun z p hp hne => hκ' z p ⟨hp, hne⟩⟩
  let r : ℂ → ℝ := fun z => min (min (η / 8) (δ / 2)) (κ z / 4)
  have hr : ∀ z, 0 < r z := fun z =>
    lt_min (lt_min (by positivity) (by positivity)) (by linarith [hκ z])
  let O : ℂ → Set S := fun z =>
    (h '' (unitSquare \ Metric.ball z (r z)))ᶜ ∩
      (discMap h F '' markers G.toGraphData \ h '' unitSquare)ᶜ
  have hO : ∀ z ∈ unitSquare, O z ∈ 𝓝 (h z) := fun z hz => by
    refine IsOpen.mem_nhds (IsOpen.inter
      ((isCompact_unitSquare.diff Metric.isOpen_ball).image_of_continuousOn
        ((continuousOn_disc hd).mono sdiff_subset)).isClosed.isOpen_compl
      ((hMfin.image _).sdiff.isClosed.isOpen_compl)) ⟨?_, fun hm => hm.2 (mem_image_of_mem h hz)⟩
    rintro ⟨w, hw, hwz⟩
    exact hw.2 (by rw [hd.injOn hw.1 hz hwz]; exact Metric.mem_ball_self (hr z))
  have hmem : ∀ z, ∀ y ∈ unitSquare, h y ∈ O z → dist y z < r z := fun z y hy hyO =>
    not_le.1 fun hle => hyO.1 ⟨y, ⟨hy, fun hb => (Metric.mem_ball.1 hb).not_ge hle⟩, rfl⟩
  choose! K hK V hV hKV hVO _ hmove using fun z hz => hinv z hz (O z) (hO z hz)
  choose! a ha hball using fun z (hz : z ∈ unitSquare) =>
    Metric.mem_nhdsWithin_iff.1 (continuousOn_disc hd z hz (hK z hz))
  obtain ⟨ℓ, hℓ, hcover⟩ := lebesgue_number_lemma_of_metric isCompact_unitSquare
    (c := fun z : unitSquare => Metric.ball z.1 (a z.1)) (fun _ => Metric.isOpen_ball)
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (ha x hx)⟩
  obtain ⟨n, Φ, c, hΦ, hΦ0, hΦn, hΦd, hΦlow, hΦstep⟩ :=
    exists_fragments hf hg hf0 hg0 (ε := ℓ / 256) (by positivity)
  have hsteps : ∀ j, Linked s h G (F.trans (Φ j)) (F.trans (Φ (j + 1))) := by
    intro j
    by_cases hmeet : ∃ x ∈ unitSquare, dist x (c j) < ℓ / 4
    swap
    · -- the fragment moves nothing in the square
      push Not at hmeet
      have e : Φ (j + 1) = Φ j := Homeomorph.ext fun x => by
        by_cases hx : x ∈ unitSquare
        · have h1 := hmeet _ ((hΦ j).mapsTo_unitSquare hx)
          have h2 := hΦstep j (Φ j x) (by linarith [dist_le_two_mul_boxDist (c j) (Φ j x)])
          rwa [(Φ j).symm_apply_apply] at h2
        · rw [(hΦ (j + 1)).fixed x fun h => hx (openUnitSquare_subset h),
            (hΦ j).fixed x fun h => hx (openUnitSquare_subset h)]
      rw [e]
      exact Linked.refl s h G _
    obtain ⟨x, hx, hxc⟩ := hmeet
    obtain ⟨⟨z, hz⟩, hzc⟩ := hcover x hx
    -- the marker at `discMap h F m` when it lies in `V` after the fragments
    have hin : ∀ m ∈ markers G.toGraphData, discMap h (F.trans (Φ j)) m ∈ V z →
        ∃ y ∈ Y, discMap h F m = h y ∧ discMap h (F.trans (Φ j)) m = h (Φ j y) ∧
          dist (Φ j y) z < r z := by
      intro m hm hmV
      rw [discMap_trans hd hF] at hmV ⊢
      by_cases hq : discMap h F m ∈ h '' unitSquare
      · obtain ⟨y, hy, hye⟩ := hq
        rw [← hye, discMap_apply hd _ hy] at hmV ⊢
        exact ⟨y, ⟨hy, m, hm, hye.symm⟩, rfl, rfl,
          hmem z _ ((hΦ j).mapsTo_unitSquare hy) (hVO z hz hmV)⟩
      · rw [discMap_of_notMem hq] at hmV
        exact absurd ⟨mem_image_of_mem _ hm, hq⟩ (hVO z hz hmV).2
    refine linked_of_step hd (hF.trans (hΦ j)) (hF.trans (hΦ (j + 1))) hz (hK z hz) (hKV z hz)
      (hmove z hz) (ρ₁ := r z / 2) (half_pos (hr z)) (fun p hp hpz x' hx' hxp hxV => ?_)
      (fun y hy hyK => ?_) ?_ (fun hzP => ?_)
    · have h1 := hmem z x' hx' (hVO z hz hxV)
      have h2 := (dist_le_two_mul_boxDist p x').trans_lt (by linarith : 2 * boxDist p x' < r z)
      have h3 : r z ≤ κ z / 4 := min_le_right _ _
      linarith [hsepP z p hp hpz, dist_triangle_left z p x', hκ z]
    · refine Eq.trans ?_ (hΦstep j y ?_)
      · simp
      · by_contra hlt
        refine hyK (hball z hz ⟨hzc (Metric.mem_ball.2 ?_), hy⟩)
        linarith [dist_le_two_mul_boxDist (c j) y, dist_triangle_right y x (c j)]
    · rintro _ ⟨⟨m, hm, rfl⟩, hmV⟩ _ ⟨⟨m', hm', rfl⟩, hmV'⟩
      obtain ⟨y, hy, -, e, hyz⟩ := hin m hm hmV
      obtain ⟨y', hy', -, e', hyz'⟩ := hin m' hm' hmV'
      rw [e, e']
      by_contra hne
      have h1 := hsepY (y, y') ⟨hy, hy', fun e : y = y' => hne (by rw [e])⟩
      have h2 := hΦlow j y y'
      have h3 : r z ≤ η / 8 := (min_le_left _ _).trans (min_le_left _ _)
      linarith [dist_triangle_right (Φ j y) (Φ j y') z]
    · rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩ hmV
      obtain ⟨y, hy, e, -, hyz⟩ := hin _ (Or.inl (mem_range_self i)) hmV
      have h1 := hsepV (y, z) ⟨⟨hy, hz, hzP⟩, i, e⟩
      have h3 : r z ≤ δ / 2 := (min_le_left _ _).trans (min_le_right _ _)
      linarith [boxDist_le_dist z (Φ j y), boxDist_triangle z (Φ j y) y,
        boxDist_comm (Φ j y) y, hΦd j y]
  have hall : ∀ j, Linked s h G F (F.trans (Φ j)) := by
    intro j
    induction j with
    | zero =>
      rw [show F.trans (Φ 0) = F from Homeomorph.ext fun x => hΦ0 (F x)]
      exact Linked.refl s h G F
    | succ j ih => exact ih.trans hd hP (hF.trans (hΦ j)) (hsteps j)
  rw [show F.trans D = F.trans (Φ n) from Homeomorph.ext fun x =>
    (hD (F x)).trans (hΦn (F x)).symm]
  exact hall n

end BordismPresentation.StringNets
