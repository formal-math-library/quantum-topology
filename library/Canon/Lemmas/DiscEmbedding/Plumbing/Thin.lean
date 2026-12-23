import Canon.Lemmas.DiscEmbedding.Grope.TorusSources
import Canon.Lemmas.Manifold.ImmersionInjOn
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Plumbed discs from their cores

Thickened discs which are plumbed near finitely many pairs of points, and whose cores meet only
at these points, become plumbed discs after their fibres are made thin.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding.Plumbing

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}

/-- The change of coordinates at a double point is continuous. -/
theorem continuous_flip (b : Bool) : Continuous (sheetFlip b) := by
  cases b
  · exact Complex.continuous_conj
  · exact continuous_id

/-- A positive radius below finitely many positive bounds. -/
theorem exists_radius_le {κ : Type*} [Finite κ] (m : κ → ℝ) (hm : ∀ s, 0 < m s) {c : ℝ}
    (hc : 0 < c) : ∃ r, 0 < r ∧ r ≤ c ∧ ∀ s, r ≤ m s := by
  have := Fintype.ofFinite κ
  refine ⟨Finset.univ.fold min c m, (Finset.lt_fold_min _).2 ⟨hc, fun s _ => hm s⟩,
    (Finset.le_fold_min _).1 le_rfl |>.1,
    fun s => ((Finset.le_fold_min _).1 le_rfl).2 s (Finset.mem_univ s)⟩

variable [T2Space M] [Finite ι]

/-- **Thin plumbed discs.**  Thickened discs plumbed near the pairs `P` of points of the open
discs, whose cores meet at these pairs alone, are plumbed discs with thinner fibres. -/
theorem exists_plumbedDiscs_of_core (G : ι → ℂ × ℂ → M) {ρ : ℝ} (hρ : 0 < ρ)
    (P : Finset ((ι × ℂ) × (ι × ℂ))) (sgn : (ι × ℂ) × (ι × ℂ) → Bool)
    (hG : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ × ℂ) J ∞ (G i) (ball 0 2 ×ˢ ball 0 ρ))
    (hbij : ∀ i, ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) ρ,
      Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) J (G i) p))
    (hint : ∀ i, ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) ρ, G i p ∈ J.interior M)
    (hnorm : ∀ z ∈ P, ‖z.1.2‖ < 1 ∧ ‖z.2.2‖ < 1)
    (hdist : Injective fun s : P × Bool => if s.2 then s.1.1.1 else s.1.1.2)
    (hplumb : ∀ z ∈ P, ∀ᶠ p : ℂ × ℂ in 𝓝 0, G z.1.1 (z.1.2 + p.1, p.2) =
      G z.2.1 (z.2.2 + sheetFlip (sgn z) p.2, sheetFlip (sgn z) p.1))
    (hcore : ∀ i j, ∀ x ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall (0 : ℂ) 1,
      G i (x, 0) = G j (y, 0) → (i = j ∧ x = y) ∨
        ∃ z ∈ P, (z.1 = (i, x) ∧ z.2 = (j, y)) ∨ (z.1 = (j, y) ∧ z.2 = (i, x))) :
    ∃ D : PlumbedDiscs J M ι, D.radius ≤ ρ ∧ D.toFun = G ∧ D.pairs = P ∧ D.sign = sgn := by
  classical
  set S : Set (ℂ × ℂ) := ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) ρ
  have hS : IsOpen S := isOpen_ball.prod isOpen_ball
  have h0 : ∀ x ∈ closedBall (0 : ℂ) 1, (x, (0 : ℂ)) ∈ S := fun x hx =>
    ⟨closedBall_subset_ball one_lt_two hx, mem_ball_self hρ⟩
  have hinj : ∀ i, ∀ x ∈ closedBall (0 : ℂ) 1, ∃ N ∈ 𝓝 (x, (0 : ℂ)), InjOn (G i) N :=
    fun i x hx => Manifold.exists_mem_nhds_injOn_of_injective_mfderiv
      (((hG i).contMDiffAt (hS.mem_nhds (h0 x hx))).of_le (by simp)) (hbij i _ (h0 x hx)).1
  let Rel : ι → ι → (ℂ × ℂ) × (ℂ × ℂ) → Prop := fun i j pq =>
    (i = j ∧ pq.1 = pq.2) ∨ ∃ z ∈ P,
      ((z.1.1 = i ∧ z.2.1 = j ∧ ‖pq.1.1 - z.1.2‖ ≤ ‖pq.2.2‖ ∧
          ‖pq.2.1 - z.2.2‖ ≤ ‖pq.1.2‖) ∨
        (z.2.1 = i ∧ z.1.1 = j ∧ ‖pq.1.1 - z.2.2‖ ≤ ‖pq.2.2‖ ∧
          ‖pq.2.1 - z.1.2‖ ≤ ‖pq.1.2‖))
  -- one box decides its neighbourhood
  have hbox : ∀ z ∈ P, ∀ᶠ pq : (ℂ × ℂ) × (ℂ × ℂ) in 𝓝 ((z.1.2, 0), (z.2.2, 0)),
      G z.1.1 pq.1 = G z.2.1 pq.2 →
        ‖pq.1.1 - z.1.2‖ = ‖pq.2.2‖ ∧ ‖pq.2.1 - z.2.2‖ = ‖pq.1.2‖ := by
    intro z hz
    obtain ⟨N, hN, hNinj⟩ := hinj z.2.1 z.2.2 (mem_closedBall_zero_iff.2 (hnorm z hz).2.le)
    set T : (ℂ × ℂ) × (ℂ × ℂ) → ℂ × ℂ := fun pq =>
      (z.2.2 + sheetFlip (sgn z) pq.1.2, sheetFlip (sgn z) (pq.1.1 - z.1.2))
    have hT : Continuous T :=
      (continuous_const.add ((continuous_flip _).comp
        (continuous_snd.comp continuous_fst))).prodMk ((continuous_flip _).comp
          ((continuous_fst.comp continuous_fst).sub continuous_const))
    have hT0 : T ((z.1.2, 0), (z.2.2, 0)) = (z.2.2, 0) := by
      cases h : sgn z <;> simp [T, sheetFlip, h]
    have hA : Tendsto (fun pq : (ℂ × ℂ) × (ℂ × ℂ) => (pq.1.1 - z.1.2, pq.1.2))
        (𝓝 ((z.1.2, (0 : ℂ)), (z.2.2, (0 : ℂ)))) (𝓝 0) :=
      (by fun_prop : Continuous fun pq : (ℂ × ℂ) × (ℂ × ℂ) =>
        (pq.1.1 - z.1.2, pq.1.2)).tendsto' _ _ (by simp)
    filter_upwards [hA.eventually (hplumb z hz),
      hT.continuousAt.preimage_mem_nhds (hT0.symm ▸ hN),
      continuousAt_snd.preimage_mem_nhds hN] with pq hp hpT hq heq
    obtain ⟨⟨x, v⟩, ⟨y, w⟩⟩ := pq
    dsimp only at hp heq ⊢
    rw [add_sub_cancel] at hp
    obtain ⟨rfl, rfl⟩ : y = z.2.2 + sheetFlip (sgn z) v ∧
        w = sheetFlip (sgn z) (x - z.1.2) :=
      Prod.ext_iff.1 (hNinj hq hpT (heq.symm.trans hp))
    exact ⟨(PlumbedDiscs.norm_sheetFlip _ _).symm, by rw [add_sub_cancel_left]; exact PlumbedDiscs.norm_sheetFlip _ _⟩
  have hloc : ∀ i j, ∀ x ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall (0 : ℂ) 1,
      ∀ᶠ pq in 𝓝 (((x, (0 : ℂ)), (y, (0 : ℂ)))), G i pq.1 = G j pq.2 → Rel i j pq := by
    intro i j x hx y hy
    by_cases he0 : G i (x, 0) = G j (y, 0)
    · rcases hcore i j x hx y hy he0 with ⟨rfl, rfl⟩ | ⟨⟨⟨a, s⟩, ⟨b, t⟩⟩, hz, hz'⟩
      · obtain ⟨N, hN, hNi⟩ := hinj i x hx
        filter_upwards [continuousAt_fst.preimage_mem_nhds hN,
          continuousAt_snd.preimage_mem_nhds hN] with pq h1 h2 h3
        exact Or.inl ⟨rfl, hNi h1 h2 h3⟩
      · simp only [Prod.mk.injEq] at hz'
        rcases hz' with ⟨⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl, rfl⟩
        · filter_upwards [hbox _ hz] with pq h1 h2
          exact Or.inr ⟨_, hz, Or.inl ⟨rfl, rfl, (h1 h2).1.le, (h1 h2).2.le⟩⟩
        · have hsw : Tendsto Prod.swap (𝓝 ((t, (0 : ℂ)), (s, (0 : ℂ))))
              (𝓝 ((s, (0 : ℂ)), (t, (0 : ℂ)))) := continuous_swap.tendsto' _ _ rfl
          filter_upwards [hsw.eventually (hbox _ hz)] with pq h1 h2
          exact Or.inr ⟨_, hz, Or.inr ⟨rfl, rfl, (h1 h2.symm).2.le, (h1 h2.symm).1.le⟩⟩
    · have hc : ∀ k, ∀ t ∈ closedBall (0 : ℂ) 1, ContinuousAt (G k) (t, 0) := fun k t ht =>
        (hG k).continuousOn.continuousAt (hS.mem_nhds (h0 t ht))
      have hcont : ContinuousAt (fun pq : (ℂ × ℂ) × (ℂ × ℂ) => (G i pq.1, G j pq.2))
          ((x, (0 : ℂ)), (y, (0 : ℂ))) :=
        (ContinuousAt.comp (g := G i) (f := Prod.fst) (x := ((x, (0 : ℂ)), (y, (0 : ℂ))))
          (hc i x hx) continuousAt_fst).prodMk
          (ContinuousAt.comp (g := G j) (f := Prod.snd) (x := ((x, (0 : ℂ)), (y, (0 : ℂ))))
            (hc j y hy) continuousAt_snd)
      filter_upwards [hcont.preimage_mem_nhds
        (isClosed_diagonal.isOpen_compl.mem_nhds he0)] with pq h1 h2
      exact absurd h2 h1
  have hεex : ∀ ij : ι × ι, ∃ ε, 0 < ε ∧ ∀ x v y w : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖v‖ < ε → ‖w‖ < ε →
      G ij.1 (x, v) = G ij.2 (y, w) → Rel ij.1 ij.2 ((x, v), (y, w)) := by
    rintro ⟨i, j⟩
    obtain ⟨ε, hε, hsub⟩ := ((((isCompact_closedBall (0 : ℂ) 1).prod
      (isCompact_singleton (x := (0 : ℂ))))).prod ((isCompact_closedBall (0 : ℂ) 1).prod
      (isCompact_singleton (x := (0 : ℂ))))).exists_thickening_subset_open
        (isOpen_interior (s := {pq | G i pq.1 = G j pq.2 → Rel i j pq})) (by
          rintro ⟨⟨x, v⟩, ⟨y, w⟩⟩ ⟨⟨hx, rfl : v = 0⟩, hy, rfl : w = 0⟩
          exact mem_interior_iff_mem_nhds.2 (hloc i j x hx y hy))
    refine ⟨ε, hε, fun x v y w hx hy hv hw => ?_⟩
    have hmem : ((x, v), (y, w)) ∈ thickening ε ((closedBall (0 : ℂ) 1 ×ˢ {(0 : ℂ)}) ×ˢ
        (closedBall (0 : ℂ) 1 ×ˢ {(0 : ℂ)})) :=
      mem_thickening_iff.2 ⟨((x, 0), (y, 0)),
        ⟨⟨mem_closedBall_zero_iff.2 hx, rfl⟩, mem_closedBall_zero_iff.2 hy, rfl⟩,
        by simp [Prod.dist_eq, hv, hw]⟩
    exact (interior_subset (hsub hmem) :)
  choose ε hε hεp using hεex
  set e : P × Bool → ι × ℂ := fun s => if s.2 then s.1.1.1 else s.1.1.2 with he
  obtain ⟨r₁, hr₁, hr₁c, hr₁n⟩ := exists_radius_le (fun s => (1 - ‖(e s).2‖) / 2) (fun s => by
    obtain ⟨⟨z, hz⟩, b⟩ := s
    have := hnorm z hz
    cases b <;> simp [he] <;> linarith) hρ
  obtain ⟨r₂, hr₂, hr₂c, hr₂s⟩ := exists_radius_le
    (fun st : (P × Bool) × (P × Bool) => if (e st.1).1 = (e st.2).1 ∧ st.1 ≠ st.2
      then dist (e st.1).2 (e st.2).2 / 3 else 1)
    (fun st => by
      show 0 < ite _ _ _
      split_ifs with hc
      · exact div_pos (dist_pos.2 fun h2 => hc.2 (hdist (Prod.ext hc.1 h2))) (by norm_num)
      · exact one_pos) hr₁
  obtain ⟨r₃, hr₃, hr₃c, hr₃p⟩ : ∃ r, 0 < r ∧ r ≤ r₂ ∧ ∀ z ∈ P, ∀ a b : ℂ, ‖a‖ < r → ‖b‖ < r →
      G z.1.1 (z.1.2 + a, b) = G z.2.1 (z.2.2 + sheetFlip (sgn z) b, sheetFlip (sgn z) a) := by
    choose d hd hdp using fun z : P => Metric.eventually_nhds_iff.1 (hplumb z.1 z.2)
    obtain ⟨r, hr, hrc, hrd⟩ := exists_radius_le d hd hr₂
    refine ⟨r, hr, hrc, fun z hz a b ha hb => hdp ⟨z, hz⟩ (y := (a, b)) ?_⟩
    rw [Prod.dist_eq]
    simp only [Prod.fst_zero, Prod.snd_zero, dist_zero_right]
    exact max_lt (ha.trans_le (hrd _)) (hb.trans_le (hrd _))
  obtain ⟨rad, hrad, hradc, hradε⟩ := exists_radius_le ε hε hr₃
  have hradρ : rad ≤ ρ := hradc.trans (hr₃c.trans (hr₂c.trans hr₁c))
  refine ⟨{
    toFun := G
    radius := rad
    pairs := P
    sign := sgn
    radius_pos := hrad
    contMDiffOn := fun i => (hG i).mono (prod_mono Subset.rfl (ball_subset_ball hradρ))
    bijective_mfderiv := fun i p hp => hbij i p ⟨hp.1, ball_subset_ball hradρ hp.2⟩
    mem_interior := fun i p hp => hint i p ⟨hp.1, ball_subset_ball hradρ hp.2⟩
    norm_pairs := fun z hz => by
      have h1 := hr₁n (⟨z, hz⟩, true)
      have h2 := hr₁n (⟨z, hz⟩, false)
      simp only [he, ↓reduceIte, Bool.false_eq_true] at h1 h2
      have := hnorm z hz
      constructor <;> linarith
    separated := fun z hz z' hz' => by
      have key : ∀ b b' : Bool, (e (⟨z, hz⟩, b)).1 = (e (⟨z', hz'⟩, b')).1 →
          ((⟨z, hz⟩ : P), b) ≠ (⟨z', hz'⟩, b') →
          2 * rad < ‖(e (⟨z, hz⟩, b)).2 - (e (⟨z', hz'⟩, b')).2‖ := fun b b' h1 h2 => by
        have := hr₂s ((⟨z, hz⟩, b), (⟨z', hz'⟩, b'))
        simp only [if_pos (And.intro h1 h2)] at this
        rw [← dist_eq_norm]
        linarith
      refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 => ?_⟩
      · exact key true true h1 fun h' => h2 (Subtype.ext_iff.1 (Prod.ext_iff.1 h').1)
      · exact key false false h1 fun h' => h2 (Subtype.ext_iff.1 (Prod.ext_iff.1 h').1)
      · exact key true false h1 fun h' => Bool.noConfusion (Prod.ext_iff.1 h').2
    plumbed := fun z hz a b ha hb => hr₃p z hz a b (ha.trans_le hradc) (hb.trans_le hradc)
    eq_imp := fun i j x hx y hy v w hv hw heq => by
      rcases hεp (i, j) x v y w (mem_closedBall_zero_iff.1 hx) (mem_closedBall_zero_iff.1 hy)
        (hv.trans_le (hradε _)) (hw.trans_le (hradε _)) heq with h1 | ⟨z, hz, h1⟩
      · exact Or.inl ⟨h1.1, congrArg Prod.fst h1.2, congrArg Prod.snd h1.2⟩
      · refine Or.inr ⟨z, hz, ?_⟩
        rcases h1 with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩
        · exact Or.inl ⟨a1, a2, a3.trans_lt hw, a4.trans_lt hv⟩
        · exact Or.inr ⟨a1, a2, a3.trans_lt hw, a4.trans_lt hv⟩ },
    hradρ, rfl, rfl, rfl⟩

end DiscEmbedding.Plumbing
