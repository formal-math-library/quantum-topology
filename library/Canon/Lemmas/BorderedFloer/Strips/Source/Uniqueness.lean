/-
The parameters of the deformed projections are told apart.
-/
import Canon.Lemmas.BorderedFloer.Strips.Source.Completion
import Canon.Lemmas.BorderedFloer.Strips.Source.Lifts
import Canon.Lemmas.BorderedFloer.Strips.Source.UnfoldingRigidity

/-!
# Uniqueness of the parameters

Let changes of the source tend to the identity, keep a finite set of boundary points that meets the
preimage of every given point of the plane, and carry deformed projections with parameters tending
to zero to deformed projections of the same kind.  Then in the end the parameters agree and the
changes are the identity: at the centres by the rigidity of unfolded powers, at the given points
by their heights, and elsewhere as the deformed projections are injective near each point.

## Main results

* `BorderedFloer.Strips.DeformationData.eventually_eq_of_completion_comp_eq`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace BorderedFloer.Strips.DeformationData

open StripCover StripCover.IsStripMap

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X] {v : X → ℂ} {ι κ : Type*}
  [Fintype ι] [Fintype κ] (D : DeformationData v ι κ) {P Q : Set X} {α : Type*} {l : Filter α}

omit [CompactSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X] in
/-- Changes of the source tending to the identity are, late, uniformly near it on compact sets. -/
private theorem eventually_forall_mem {Θ : α → X → X}
    (hΘ : ∀ r, Tendsto (fun a : α × X => Θ a.1 a.2) (l ×ˢ 𝓝 r) (𝓝 r)) {K : Set X}
    (hK : IsCompact K) {p : X → X → Prop} (hp : ∀ r ∈ K, ∀ᶠ a in 𝓝 r ×ˢ 𝓝 r, p a.1 a.2) :
    ∀ᶠ n in l, ∀ r ∈ K, p (Θ n r) r := by
  have h : ∀ r ∈ K, {a : α × X | p (Θ a.1 a.2) a.2} ∈ l ×ˢ 𝓝 r := fun r hr =>
    ((hΘ r).prodMk tendsto_snd).eventually (hp r hr)
  exact Eventually.mono (Eventually.curry (hK.mem_prod_nhdsSet_of_forall h))
    fun n hn r hr => hn.self_of_nhdsSet r hr

/-- **Uniqueness.** Parameters tending to zero whose deformed projections correspond under changes
of the source tending to the identity agree in the end, and the changes are the identity. -/
theorem eventually_eq_of_completion_comp_eq (hv : IsStripMap v P Q) {E : Set X} (hE : E.Finite)
    (hEb : E ⊆ (𝓡∂ 2).boundary X) (hEP : Disjoint E (P ∪ Q))
    (hEl : ∀ c, ∃ q ∈ E, v q = D.centre c)
    (hsep : Pairwise fun c c' => Disjoint (closedBall (D.centre c) (D.bump c).rOut)
      (closedBall (D.centre c') (D.bump c').rOut))
    {b b' : α → D.Parameter} (hb : Tendsto b l (𝓝 0)) (hb' : Tendsto b' l (𝓝 0)) {Θ : α → X → X}
    (hΘ : ∀ r, Tendsto (fun a : α × X => Θ a.1 a.2) (l ×ˢ 𝓝 r) (𝓝 r))
    (heq : ∀ᶠ n in l, Continuous (Θ n) ∧ Function.Injective (Θ n) ∧ MapsTo (Θ n) E E ∧
      ∀ r, completion (D.deform (b' n)) P Q (Θ n r) = completion (D.deform (b n)) P Q r) :
    ∀ᶠ n in l, b n = b' n ∧ Θ n = id := by
  classical
  set ρ : ι → ℝ := fun i => min ((D.cut i).rIn / 2) 1
  have hρ : ∀ i, 0 < ρ i := fun i => lt_min (half_pos (D.cut i).rIn_pos) one_pos
  have hρr : ∀ i, ρ i < (D.cut i).rIn := fun i =>
    (min_le_left _ _).trans_lt (half_lt_self (D.cut i).rIn_pos)
  have hsub : ∀ i, closedBall 0 (ρ i) ⊆ (D.disc i).target := fun i =>
    (closedBall_subset_closedBall ((hρr i).le.trans (D.cut i).rIn_lt_rOut.le)).trans
      (D.closedBall_subset i)
  -- the centres
  have hcen : ∀ i, ∀ᶠ n in l, (b n).1 i = (b' n).1 i ∧
      ∀ z ∈ closedBall (0 : ℂ) (ρ i), Θ n ((D.disc i).symm z) = (D.disc i).symm z := fun i => by
    set φ := D.disc i
    set K := φ.symm '' closedBall (0 : ℂ) (ρ i)
    have hK : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
      (φ.continuousOn_symm.mono (hsub i))
    have hO : ∀ r ∈ K, φ.source ∩ φ ⁻¹' ball 0 (D.cut i).rIn ∈ 𝓝 r := by
      rintro r ⟨z, hz, rfl⟩
      refine inter_mem (φ.open_source.mem_nhds (φ.map_target (hsub i hz)))
        ((φ.continuousAt (φ.map_target (hsub i hz))).preimage_mem_nhds (isOpen_ball.mem_nhds ?_))
      rw [φ.right_inv (hsub i hz)]
      exact closedBall_subset_ball (hρr i) hz
    have hnear := eventually_forall_mem hΘ hK
      (p := fun a _ => a ∈ φ.source ∩ φ ⁻¹' ball 0 (D.cut i).rIn)
      fun r hr => tendsto_fst.eventually (hO r hr)
    set θ : α → ℂ → ℂ := fun n z => φ (Θ n (φ.symm z))
    have hlim : TendstoUniformlyOn θ id l (sphere 0 (ρ i)) := by
      refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
      have h := eventually_forall_mem hΘ hK (p := fun a c => dist (φ c) (φ a) < ε) fun r hr => by
        obtain ⟨z, hz, rfl⟩ := hr
        have hc := φ.continuousAt (φ.map_target (hsub i hz))
        exact ((hc.tendsto.comp tendsto_snd).dist (hc.tendsto.comp tendsto_fst)).eventually
          (gt_mem_nhds (by rwa [dist_self]))
      filter_upwards [h] with n hn z hz
      have := hn _ (mem_image_of_mem φ.symm (sphere_subset_closedBall hz))
      rwa [φ.right_inv (hsub i (sphere_subset_closedBall hz))] at this
    have hθ : ∀ᶠ n in l, ContinuousOn (θ n) (closedBall 0 (ρ i)) ∧
        InjOn (θ n) (closedBall 0 (ρ i)) ∧ ∀ z ∈ closedBall (0 : ℂ) (ρ i),
          θ n z ^ D.order i + ∑ j, (b' n).1 i j * θ n z ^ (j : ℕ) =
            z ^ D.order i + ∑ j, (b n).1 i j * z ^ (j : ℕ) := by
      filter_upwards [heq, hnear, hb.eventually (D.eventually_re_deform_mem hv),
        hb'.eventually (D.eventually_re_deform_mem hv)] with n ⟨hc, hi, _, he⟩ hn hre hre'
      have hmem := fun z (hz : z ∈ closedBall (0 : ℂ) (ρ i)) => hn _ (mem_image_of_mem φ.symm hz)
      refine ⟨φ.continuousOn.comp
          (hc.comp_continuousOn (φ.continuousOn_symm.mono (hsub i))) fun z hz => (hmem z hz).1,
        fun z hz z' hz' h => φ.symm.injOn (hsub i hz) (hsub i hz')
          (hi (φ.injOn (hmem z hz).1 (hmem z' hz').1 h)), fun z hz => ?_⟩
      have hs : φ.symm z ∈ φ.source := φ.map_target (hsub i hz)
      have hP : ∀ p ∈ φ.source, p ∉ P ∪ Q := fun p hp h => D.inside i p hp (hv.subset_boundary h)
      have h := he (φ.symm z)
      rw [completion_of_notMem (hP _ (hmem z hz).1), completion_of_notMem (hP _ hs)] at h
      have h1 := toDisc_inj (hre' _ (hP _ (hmem z hz).1)) (hre _ (hP _ hs)) h
      rw [D.deform_of_mem _ (hmem z hz).1, D.deform_of_mem _ hs, φ.right_inv (hsub i hz)] at h1
      have h2 := add_left_cancel h1
      rwa [unfolding_of_le_rIn _ _ (mem_ball_zero_iff.1 (hmem z hz).2).le,
        unfolding_of_le_rIn _ _ ((mem_closedBall_zero_iff.1 hz).trans (hρr i).le)] at h2
    have hbi : Tendsto (fun n => (b' n).1 i) l (𝓝 0) :=
      (((continuous_apply i).comp continuous_fst).tendsto' (0 : D.Parameter) 0 rfl).comp hb'
    filter_upwards [hnear, eventually_unfolding_rigid (D.order_pos i) (hρ i) (min_le_right _ _)
      (b := fun n => (b n).1 i) hbi hθ hlim] with n hn ⟨h1, h2⟩
    refine ⟨h1, fun z hz => φ.injOn (hn _ (mem_image_of_mem _ hz)).1 (φ.map_target (hsub i hz)) ?_⟩
    rw [φ.right_inv (hsub i hz)]
    exact h2 hz
  -- the heights
  have hht : ∀ c, ∀ᶠ n in l, (b n).2 c = (b' n).2 c := fun c => by
    obtain ⟨q, hq, hvq⟩ := hEl c
    have hqP : q ∉ P ∪ Q := fun h => disjoint_left.1 hEP hq h
    have hnh : (E \ {q})ᶜ ∈ 𝓝 q :=
      (hE.sdiff.isClosed.isOpen_compl).mem_nhds fun h => h.2 rfl
    filter_upwards [heq, eventually_forall_mem hΘ (isCompact_singleton (x := q))
      (p := fun a _ => a ∈ (E \ {q})ᶜ) (fun r hr => by
        rw [mem_singleton_iff.1 hr]; exact tendsto_fst.eventually hnh),
      hb.eventually (D.eventually_re_deform_mem hv),
      hb'.eventually (D.eventually_re_deform_mem hv)] with n ⟨_, _, hmaps, he⟩ hn hre hre'
    have hfix : Θ n q = q := by
      by_contra hne
      exact hn q rfl ⟨hmaps hq, hne⟩
    have h := he q
    rw [hfix, completion_of_notMem hqP, completion_of_notMem hqP] at h
    have h1 := toDisc_inj (hre' q hqP) (hre q hqP) h
    have hb2 : ∀ β : D.Parameter, D.deform β q = v q + Complex.I * β.2 c := fun β => by
      rw [D.deform_of_mem_boundary β (hEb hq)]
      refine heightShift_of_dist_le D.bump β.2 ?_ fun c' hc' => ?_
      · rw [hvq, dist_self]; exact (D.bump c).rIn_pos.le
      · rw [hvq]
        by_contra hlt
        exact disjoint_left.1 (hsep hc'.symm) (mem_closedBall_self (D.bump c).rOut_pos.le)
          (mem_closedBall.2 (not_le.1 hlt).le)
    rw [hb2, hb2] at h1
    exact_mod_cast (mul_left_cancel₀ Complex.I_ne_zero (add_left_cancel h1)).symm
  -- the changes
  have hall : ∀ᶠ n in l, b n = b' n := by
    filter_upwards [eventually_all.2 hcen, eventually_all.2 hht] with n h1 h2
    exact Prod.ext (funext fun i => (h1 i).1) (funext h2)
  have hloc : ∀ r ∈ (univ : Set X),
      {a : α × X | Θ a.1 a.2 = a.2} ∈ l ×ˢ 𝓝 r := fun r _ => by
    by_cases hr : ∃ i, r ∈ (D.disc i).source ∧ D.disc i r = 0
    · obtain ⟨i, hi, hi0⟩ := hr
      have hN : (D.disc i).source ∩ D.disc i ⁻¹' ball 0 (ρ i) ∈ 𝓝 r :=
        inter_mem ((D.disc i).open_source.mem_nhds hi)
          (((D.disc i).continuousAt hi).preimage_mem_nhds (by
            rw [hi0]; exact ball_mem_nhds _ (hρ i)))
      filter_upwards [prod_mem_prod (hcen i) hN] with a ha
      have := ha.1.2 (D.disc i a.2) (ball_subset_closedBall ha.2.2)
      rwa [(D.disc i).left_inv ha.2.1] at this
    · push Not at hr
      have hs : DiscBranchedCover.IsSimplePoint (completion v P Q) r := by
        by_cases hrb : r ∈ (𝓡∂ 2).boundary X
        · exact hv.isDiscMap.isSimplePoint_of_mem_boundary hv.isNowhereConstant hrb
        · exact D.isSimplePoint_of_ne_centre hv hrb hr
      obtain ⟨U, hU, hinj⟩ := D.exists_injOn_completion_deform hv hs hr
      filter_upwards [tendsto_fst.eventually ((hb.eventually hinj).and (hall.and heq)),
        (hΘ r).eventually hU, tendsto_snd.eventually hU] with a ⟨hi, hab, _, _, _, he⟩ h1 h2
      have h := he a.2
      rw [← hab] at h
      exact hi h1 h2 h
  filter_upwards [hall, (Eventually.curry (isCompact_univ.mem_prod_nhdsSet_of_forall hloc) :
    ∀ᶠ n in l, ∀ᶠ r in 𝓝ˢ (univ : Set X), Θ n r = r)] with n h1 h2
  exact ⟨h1, funext fun r => h2.self_of_nhdsSet r (mem_univ r)⟩

end BorderedFloer.Strips.DeformationData
