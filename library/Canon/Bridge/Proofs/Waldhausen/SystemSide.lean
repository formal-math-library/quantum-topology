import Canon.Bridge.Proofs.Waldhausen.LayerMoves
import Canon.Bridge.Proofs.Waldhausen.SystemSurface
import Canon.Bridge.Proofs.Waldhausen.SystemTransfer

/-!
# The cut side of a system

The cut side lies in the side; cutting the other side gives a function with the signs of the old
one off the slabs.  The surgered surface collapses into the surface with the discs, and a disc in
the side with boundary off the slabs gives one in the cut side with that boundary.

* `WaldhausenSphere.DiscSystem.IsCut.nonneg_of_nonneg`, `WaldhausenSphere.signsAgree_of_isCut`.
* `WaldhausenSphere.DiscSystem.exists_collapseCaps_sided`,
  `WaldhausenSphere.DiscSystem.exists_collapseCaps`: the collapse.
* `WaldhausenSphere.DiscSystem.exists_disc_side`: discs pushed into the cut side.
* `WaldhausenSphere.DiscSystem.exists_disc_lower`: the same in a layer.
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h g : N → ℝ}

namespace DiscSystem

variable {D : DiscSystem h}

/-- The cut side lies in the side. -/
theorem IsCut.nonneg_of_nonneg (hc : D.IsCut g) {x : N} (hx : 0 ≤ g x) : 0 ≤ h x := by
  have hmem : x ∈ {x | 0 ≤ g x} := hx
  rw [hc.side_eq, side, mem_union_iUnion_iff] at hmem
  rcases hmem with ⟨h0, -⟩ | ⟨i, p, hp, h0, rfl⟩
  · exact h0
  · refine ((D.isMeridianChart i).nonneg_iff (D.slab_subset i hp)).2 ?_
    have := le_trans (show 0 ≤ handleModel (D.height i) p from h0) (handleModel_le _ p)
    nlinarith [norm_nonneg p.1]

/-- The open cut side lies in the open side. -/
theorem IsCut.pos_of_pos (hc : D.IsCut g) {x : N} (hx : 0 < g x) : 0 < h x := by
  rcases D.notMem_slabs_or x with hn | ⟨i, p, hp, rfl⟩
  · exact (hc.pos_iff x hn).1 hx
  · refine ((D.isMeridianChart i).pos_iff p (D.slab_subset i hp)).2 ?_
    have := lt_of_lt_of_le ((hc.pos_iff_chart i p hp).1 hx) (handleModel_le _ p)
    nlinarith [norm_nonneg p.1]

/-- Outside the slabs a cut has the signs of the function. -/
theorem IsCut.nonneg_iff (hc : D.IsCut g) {x : N} (hx : x ∉ D.slabs) : 0 ≤ g x ↔ 0 ≤ h x := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, hc.pos_iff x hx, eq_comm, hc.eq_zero_iff x hx, eq_comm]

end DiscSystem

/-- Cutting the other side along discs keeps the signs off their slabs, and the positive side
positive. -/
theorem signsAgree_of_isCut {h₂ g₂ k : N → ℝ} {D₂ : DiscSystem h₂} (hneg : ∀ x, h₂ x = -h x)
    (hg₂ : D₂.IsCut g₂) (hk : ∀ x, k x = -g₂ x) : SignsAgree h k D₂.slabs where
  pos_of_pos x hx := by
    rw [hk, neg_pos]
    by_contra hn
    have := hg₂.nonneg_of_nonneg (not_lt.1 hn)
    rw [hneg] at this
    linarith
  pos_iff x hx := by
    rw [hk, neg_pos, ← not_le, hg₂.nonneg_iff hx, hneg, neg_nonneg, not_le]
  eq_zero_iff x hx := by rw [hk, neg_eq_zero, hg₂.eq_zero_iff x hx, hneg, neg_eq_zero]

/-- The collapse of a cap in coordinates: the inner part onto the middle disc, the outer part onto
the side of the cylinder. -/
private def capCollapse (τ : ℝ) (p : ℂ × ℝ) : ℂ × ℝ :=
  if ‖p.1‖ ≤ 1 / 2 then ((2 : ℝ) • p.1, 0)
  else (‖p.1‖⁻¹ • p.1, slabEnd τ p.2 * (2 * ‖p.1‖ - 1))

/-- The collapse of a cap is continuous off the height zero. -/
private theorem continuousOn_capCollapse (τ : ℝ) :
    ContinuousOn (capCollapse τ) {p | p.2 ≠ 0} := by
  refine ContinuousOn.if (fun p hp => ?_) (by fun_prop) ?_
  · have hr : ‖p.1‖ = 1 / 2 := by
      simpa using frontier_le_subset_eq continuous_fst.norm continuous_const hp.2
    rw [hr]
    norm_num
  · set S := {p : ℂ × ℝ | p.2 ≠ 0} ∩ closure {p | ¬ ‖p.1‖ ≤ 1 / 2}
    have hn : ContinuousOn (fun p : ℂ × ℝ => ‖p.1‖) S := (continuous_fst.norm).continuousOn
    have hne : ∀ p ∈ S, ‖p.1‖ ≠ 0 := fun p hp => by
      have : 1 / 2 ≤ ‖p.1‖ := by
        refine closure_minimal (s := {q : ℂ × ℝ | ¬ ‖q.1‖ ≤ 1 / 2})
          (t := {q | 1 / 2 ≤ ‖q.1‖}) (fun q hq => ?_)
          (isClosed_le continuous_const continuous_fst.norm) hp.2
        exact (not_le.1 hq).le
      linarith
    exact ((hn.inv₀ hne).smul continuous_fst.continuousOn).prodMk
      (((continuousOn_slabEnd τ).comp continuous_snd.continuousOn fun p hp => hp.1).mul
        ((continuousOn_const.mul hn).sub continuousOn_const))

/-- The points of the caps are off the height zero. -/
private theorem ne_zero_of_mem_caps {τ : ℝ} {p : ℂ × ℝ} (hp : p ∈ caps τ) : p.2 ≠ 0 :=
  fun h0 => by
    have := handleModel_neg (τ := τ) p.1
    rw [show (p.1, (0 : ℝ)) = p from Prod.ext rfl h0.symm] at this
    exact this.ne hp.2

/-- The points of the caps lie over the unit disc. -/
private theorem norm_le_one_of_mem_caps {τ : ℝ} {p : ℂ × ℝ} (hp : p ∈ caps τ) : ‖p.1‖ ≤ 1 := by
  have := handleModel_le τ p
  rw [hp.2] at this
  nlinarith [norm_nonneg p.1]

/-- The collapse carries the caps into the middle disc with the side of the cylinder. -/
private theorem capCollapse_mem {τ : ℝ} (hτ : 0 < τ) {p : ℂ × ℝ} (hp : p ∈ caps τ) :
    capCollapse τ p ∈ spokes τ := by
  have h1 := norm_le_one_of_mem_caps hp
  by_cases hr : ‖p.1‖ ≤ 1 / 2
  · rw [capCollapse, if_pos hr]
    refine ⟨by simpa using hτ.le, Or.inr ⟨?_, rfl⟩⟩
    rw [norm_smul, Real.norm_eq_abs, abs_two]
    linarith
  · rw [capCollapse, if_neg hr]
    push Not at hr
    refine ⟨?_, Or.inl ?_⟩
    · rw [abs_mul, abs_slabEnd hτ, abs_of_pos (by linarith)]
      exact mul_le_of_le_one_right hτ.le (by linarith)
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]

/-- The collapse fixes the rims at the two ends. -/
private theorem capCollapse_of_abs_eq {τ : ℝ} (hτ : 0 < τ) {p : ℂ × ℝ} (hp : |p.2| = τ)
    (h1 : ‖p.1‖ = 1) : capCollapse τ p = p := by
  rw [capCollapse, if_neg (by rw [h1]; norm_num), h1, inv_one, one_smul]
  refine Prod.ext rfl ?_
  show slabEnd τ p.2 * (2 * 1 - 1) = p.2
  rw [show slabEnd τ p.2 = p.2 from ?_]
  · ring
  unfold slabEnd
  rcases (abs_eq hτ.le).1 hp with h | h <;> rw [h]
  · rw [if_pos hτ]
  · rw [if_neg (by linarith)]

namespace DiscSystem

variable (D : DiscSystem h)

/-- The surgered surface collapses into the surface with the discs, fixed off the slabs, each cap
on its own side of the middle disc. -/
theorem exists_collapseCaps_sided [T2Space N] (hh : Continuous h) :
    ∃ κ : N → N, ContinuousOn κ D.zeros ∧ MapsTo κ D.zeros ({x | h x = 0} ∪ D.discs) ∧
      EqOn κ id (D.zeros \ D.slabs) ∧
      ∀ i, ∀ p ∈ caps (D.height i), ∃ q ∈ spokes (D.height i),
        κ (D.chart i p) = D.chart i q ∧ 0 ≤ p.2 * q.2 := by
  classical
  let κ : N → N := fun x => if hx : ∃ i, x ∈ D.chart i '' caps (D.height i) then
    D.chart hx.choose (capCollapse (D.height hx.choose) ((D.chart hx.choose).symm x)) else x
  have hκi : ∀ i, ∀ p ∈ caps (D.height i),
      κ (D.chart i p) = D.chart i (capCollapse (D.height i) p) := fun i p hp => by
    have hx : ∃ j, D.chart i p ∈ D.chart j '' caps (D.height j) := ⟨i, mem_image_of_mem _ hp⟩
    have hj : hx.choose = i := by
      obtain ⟨q, hq, he⟩ := hx.choose_spec
      exact (D.chart_eq hq.1 hp.1 he).1
    simp only [κ, dif_pos hx, hj, (D.chart i).left_inv (D.slab_subset i hp.1)]
  have hκo : ∀ x ∉ D.slabs, κ x = x := fun x hx =>
    dif_neg fun ⟨i, p, hp, he⟩ => hx (he ▸ D.mem_slabs hp.1)
  -- the part outside the slabs, closed up
  let A : Set N := {x | h x = 0} ∩ closure D.slabsᶜ
  have hκA : EqOn κ id A := fun x hx => by
    rcases D.notMem_slabs_or x with hn | ⟨i, p, hp, rfl⟩
    · exact hκo x hn
    have hsrc := D.slab_subset i hp
    have h1 : ‖p.1‖ = 1 := ((D.isMeridianChart i).eq_zero_iff p hsrc).1 hx.1
    have habs : |p.2| = D.height i := by
      refine (abs_le.2 hp.2).antisymm (not_lt.1 fun hlt => ?_)
      set V : Set (ℂ × ℝ) := (D.chart i).source ∩
        (ball 0 (1 + D.height i) ×ˢ Ioo (-D.height i) (D.height i))
      have hVo : IsOpen (D.chart i '' V) := (D.chart i).isOpen_image_of_subset_source
        ((D.chart i).open_source.inter (isOpen_ball.prod isOpen_Ioo)) inter_subset_left
      have hxV : D.chart i p ∈ D.chart i '' V := mem_image_of_mem _ ⟨hsrc,
        mem_ball_zero_iff.2 (by linarith [D.height_pos i]), abs_lt.1 hlt⟩
      obtain ⟨y, ⟨q, hq, rfl⟩, hy⟩ := mem_closure_iff.1 hx.2 _ hVo hxV
      exact hy (D.mem_slabs ⟨ball_subset_closedBall hq.2.1, Ioo_subset_Icc_self hq.2.2⟩)
    rw [id, hκi i p ⟨hp, by
      rw [mem_ofPred_eq, handleModel_of_le (D.height_pos i) habs.ge, h1]
      norm_num⟩, capCollapse_of_abs_eq (D.height_pos i) habs h1]
  have hcl : ∀ i, IsClosed (D.chart i '' caps (D.height i)) := fun i =>
    (((isCompact_slab _).inter_right (isClosed_eq
      (contDiff_handleModel _).continuous continuous_const)).image_of_continuousOn
        ((D.chart i).continuousOn.mono fun p hp => D.slab_subset i hp.1)).isClosed
  have hcover : D.zeros ⊆ A ∪ ⋃ i, D.chart i '' caps (D.height i) := by
    rintro x (⟨h0, hn⟩ | hx)
    · exact Or.inl ⟨h0, subset_closure hn⟩
    · exact Or.inr hx
  have hκc : ContinuousOn κ (A ∪ ⋃ i, D.chart i '' caps (D.height i)) := by
    refine ContinuousOn.union_of_isClosed (continuousOn_id.congr hκA) ?_
      ((isClosed_eq hh continuous_const).inter isClosed_closure)
      (isClosed_iUnion_of_finite hcl)
    refine (locallyFinite_of_finite fun i => D.chart i '' caps (D.height i)).continuousOn_iUnion
      hcl fun i => ?_
    have hv : ContinuousOn (D.chart i).symm (D.chart i '' caps (D.height i)) :=
      (D.chart i).continuousOn_symm.mono fun x ⟨p, hp, he⟩ =>
        he ▸ (D.chart i).map_source (D.slab_subset i hp.1)
    refine ((D.chart i).continuousOn.comp (((continuousOn_capCollapse (D.height i)).mono
      (fun p hp => ne_zero_of_mem_caps hp : caps (D.height i) ⊆ _)).comp hv fun x ⟨p, hp, he⟩ => ?_)
        fun x ⟨p, hp, he⟩ => ?_).congr fun x ⟨p, hp, he⟩ => ?_
    · rw [← he, (D.chart i).left_inv (D.slab_subset i hp.1)]
      exact hp
    · rw [comp_apply, ← he, (D.chart i).left_inv (D.slab_subset i hp.1)]
      exact D.slab_subset i (spokes_subset_slab (D.height_pos i)
        (capCollapse_mem (D.height_pos i) hp))
    · simp only [comp_apply]
      rw [← he, hκi i p hp, (D.chart i).left_inv (D.slab_subset i hp.1)]
  refine ⟨κ, hκc.mono hcover, fun x hx => ?_, fun x hx => hκo x hx.2, fun i p hp =>
    ⟨_, capCollapse_mem (D.height_pos i) hp, hκi i p hp, ?_⟩⟩
  swap
  · unfold capCollapse slabEnd
    have := D.height_pos i
    split_ifs with hr ht
    · simp
    · exact mul_nonneg ht.le (mul_nonneg this.le (by linarith))
    · exact mul_nonneg_of_nonpos_of_nonpos (not_lt.1 ht)
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  rcases hx with ⟨h0, hn⟩ | hx
  · rw [hκo x hn]
    exact Or.inl h0
  · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
    rw [hκi i p hp]
    have hc := capCollapse_mem (D.height_pos i) hp
    rcases hc.2 with h1 | h1
    · exact Or.inl (((D.isMeridianChart i).eq_zero_iff _
        (D.slab_subset i (spokes_subset_slab (D.height_pos i) hc))).2 h1)
    · refine Or.inr (mem_iUnion.2 ⟨i, _, mem_closedBall_zero_iff.2 h1.1, ?_⟩)
      show D.chart i ((capCollapse (D.height i) p).1, 0) = _
      rw [← h1.2]

/-- The surgered surface collapses into the surface with the discs, fixed off the slabs. -/
theorem exists_collapseCaps [T2Space N] (hh : Continuous h) :
    ∃ κ : N → N, ContinuousOn κ D.zeros ∧ MapsTo κ D.zeros ({x | h x = 0} ∪ D.discs) ∧
      EqOn κ id (D.zeros \ D.slabs) :=
  let ⟨κ, h1, h2, h3, _⟩ := D.exists_collapseCaps_sided hh
  ⟨κ, h1, h2, h3⟩

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]

/-- A disc in the side with boundary in the surface off the slabs gives one in the cut side with
the same boundary. -/
theorem exists_disc_side (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) {g : N → ℝ} (hg : D.IsCut g)
    {F : ℂ → N} (hF : ContinuousOn F (closedBall 0 1)) (hF0 : ∀ z ∈ closedBall 0 1, 0 ≤ h (F z))
    (hF1 : ∀ z, ‖z‖ = 1 → h (F z) = 0 ∧ F z ∉ D.slabs) :
    ∃ F' : ℂ → N, ContinuousOn F' (closedBall 0 1) ∧ (∀ z ∈ closedBall 0 1, 0 ≤ g (F' z)) ∧
      ∀ z, ‖z‖ = 1 → F' z = F z := by
  suffices ∀ n, ∀ E : DiscSystem h, E.card = n → E.slabs ⊆ D.slabs → ∀ g' : N → ℝ, E.IsCut g' →
      ∃ F' : ℂ → N, ContinuousOn F' (closedBall 0 1) ∧ (∀ z ∈ closedBall 0 1, 0 ≤ g' (F' z)) ∧
        ∀ z, ‖z‖ = 1 → F' z = F z from this D.card D rfl subset_rfl g hg
  intro n
  induction n with
  | zero =>
    intro E hE _ g' hg'
    have hs : E.slabs = ∅ := iUnion_eq_empty.2 fun i => (Fin.cast hE i).elim0
    exact ⟨F, hF, fun z hz => (hg'.nonneg_iff (by simp [hs])).2 (hF0 z hz), fun _ _ => rfl⟩
  | succ n ih =>
    intro E hE hsub g' hg'
    let i₀ : Fin E.card := Fin.cast hE.symm 0
    let f : Fin n → Fin E.card := fun j => Fin.cast hE.symm j.succ
    have hf : Injective f := fun a b hab => Fin.succ_injective _ (Fin.cast_injective _ hab)
    set E₁ := E.restrict f hf
    have hdisj : Disjoint (E.chart i₀ '' slab (E.height i₀)) E₁.slabs :=
      disjoint_iUnion_right.2 fun j => E.pairwise_disjoint fun e =>
        Fin.succ_ne_zero j (Fin.cast_injective _ e).symm
    have hE₁ : E₁.slabs ⊆ E.slabs := iUnion_subset fun j =>
      subset_iUnion (fun i => E.chart i '' slab (E.height i)) (f j)
    obtain ⟨g₁, hg₁⟩ := E₁.exists_isCut hh hreg
    obtain ⟨F₁, hF₁, hF₁0, hF₁1⟩ := ih E₁ rfl (hE₁.trans hsub) g₁ hg₁
    obtain ⟨U, hU, g₂, he', hc, hg₂⟩ := hg₁.exists_isHandleCut_cons _ (E.isMeridianChart i₀)
      (E.height_pos i₀) (E.slab_subset i₀) hdisj
    obtain ⟨F₂, hF₂, hF₂0, hF₂1⟩ := hc.exists_disc he' hF₁ hF₁0 fun z hz => by
      have hn : F z ∉ E.slabs := fun hs => (hF1 z hz).2 (hsub hs)
      rw [hF₁1 z hz]
      exact ⟨(hg₁.eq_zero_iff _ fun hs => hn (hE₁ hs)).2 (hF1 z hz).1,
        fun ⟨p, hp, he⟩ => hn (mem_iUnion.2 ⟨i₀, p, hp, he⟩)⟩
    -- the two cuts have one side
    have hside : (E₁.cons _ (E.isMeridianChart i₀) (E.height_pos i₀) (E.slab_subset i₀)
        hdisj).side = E.side := by
      have hsur : ∀ i, i = i₀ ∨ ∃ j, f j = i := fun i => by
        rcases Fin.eq_zero_or_eq_succ (Fin.cast hE i) with h | ⟨j, hj⟩
        · exact Or.inl (by simp [i₀, ← h])
        · exact Or.inr ⟨j, by simp [f, ← hj]⟩
      have key : ∀ P : Fin E.card → Set N, P i₀ ∪ ⋃ j, P (f j) = ⋃ i, P i := fun P =>
        subset_antisymm (union_subset (subset_iUnion P i₀) (iUnion_subset fun j =>
          subset_iUnion P (f j))) (iUnion_subset fun i => by
            rcases hsur i with rfl | ⟨j, rfl⟩
            · exact subset_union_left
            · exact (subset_iUnion (fun j => P (f j)) j).trans subset_union_right)
      ext x
      simp only [side, slabs]
      rw [← key fun i => E.chart i '' slab (E.height i),
        ← key fun i => E.chart i '' (slab (E.height i) ∩ {p | 0 ≤ handleModel (E.height i) p})]
      simp [cons, Fin.exists_fin_succ, E₁, restrict, not_or]
    refine ⟨F₂, hF₂, fun z hz => ?_, fun z hz => (hF₂1 z hz).trans (hF₁1 z hz)⟩
    have : F₂ z ∈ {x | 0 ≤ g₂ x} := hF₂0 z hz
    rw [hg₂.side_eq, hside, ← hg'.side_eq] at this
    exact this

/-- A disc in the lower part of a layer with boundary in the surface off the slabs gives one in
the lower part of the cut layer. -/
theorem exists_disc_lower {f₀ : N → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f₀)
    (hfreg : ∀ x, f₀ x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f₀ x ≠ 0)
    (hpos : ∀ x, 0 ≤ f₀ x → 0 < h x) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (hD : D.slabs ⊆ {x | f₀ x < 0})
    {g : N → ℝ} (hg : D.IsCut g) {F : ℂ → N} (hF : ContinuousOn F (closedBall 0 1))
    (hF0 : MapsTo F (closedBall 0 1) (lower f₀ h))
    (hF1 : ∀ z, ‖z‖ = 1 → h (F z) = 0 ∧ F z ∉ D.slabs) :
    ∃ F' : ℂ → N, ContinuousOn F' (closedBall 0 1) ∧ MapsTo F' (closedBall 0 1) (lower f₀ g) ∧
      ∀ z, ‖z‖ = 1 → F' z = F z := by
  have hposg : ∀ x, 0 ≤ f₀ x → 0 < g x := fun x hx =>
    (hg.pos_iff x fun hs => (hD hs : f₀ x < 0).not_ge hx).2 (hpos x hx)
  set H : N → ℝ := fun x => -(f₀ x * h x)
  have hW : IsOpen {x | f₀ x < 0} := isOpen_lt hf.continuous continuous_const
  have hsign : ∀ x ∈ {x | f₀ x < 0}, (0 < H x ↔ 0 < h x) ∧ (H x = 0 ↔ h x = 0) :=
    fun x (hx : f₀ x < 0) => ⟨(pos_neg_mul_iff hpos x).trans (and_iff_right hx),
      by simp [H, hx.ne]⟩
  have hcut : (D.transfer hW hD hsign).IsCut fun x => -(f₀ x * g x) :=
    { contMDiff := (hf.mul hg.contMDiff).neg
      regular := mfderiv_neg_mul_ne_zero hf hg.contMDiff hfreg hg.regular hposg
      pos_iff_chart := fun i p hp => (pos_neg_mul_iff hposg _).trans
        ((and_iff_right (hD (D.mem_slabs hp))).trans (hg.pos_iff_chart i p hp))
      eq_zero_iff_chart := fun i p hp => by
        have : f₀ (D.chart i p) < 0 := hD (D.mem_slabs hp)
        refine Iff.trans ?_ (hg.eq_zero_iff_chart i p hp)
        show -(f₀ (D.chart i p) * g (D.chart i p)) = 0 ↔ _
        simp [this.ne]
      pos_iff := fun x hx => by
        rw [pos_neg_mul_iff hposg, pos_neg_mul_iff hpos, hg.pos_iff x hx]
      eq_zero_iff := fun x hx => by simp [H, hg.eq_zero_iff x hx] }
  obtain ⟨F', h1, h2, h3⟩ := (D.transfer hW hD hsign).exists_disc_side (hf.mul hh).neg
    (mfderiv_neg_mul_ne_zero hf hh hfreg hreg hpos) hcut hF
    (fun z hz => (nonneg_neg_mul_iff hpos _).2 (hF0 hz))
    fun z hz => ⟨by simp [H, (hF1 z hz).1], (hF1 z hz).2⟩
  exact ⟨F', h1, fun z hz => (nonneg_neg_mul_iff hposg _).1 (h2 z hz), h3⟩

end DiscSystem

end WaldhausenSphere
