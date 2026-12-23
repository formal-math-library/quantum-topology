/-
A map given on the free part of a figure, extended over its nodes and bands.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Chain.Pair
import Canon.Lemmas.Jordan.Ladder

/-!
# Extending a map of the free parts

A bijection of the free parts of two figures that agrees with the charts on the sides of the
bands and keeps to the nodes extends to a homeomorphism of the spaces that carries each band by
its charts and each node onto its partner, the latter as cones.

## Main results

* `Canon.ShadowRow.RibbonFigure.exists_homeomorph_of_free`: the extension.
-/

open Set Metric Function Topology

noncomputable section

namespace Canon.ShadowRow.RibbonFigure

variable {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X'] {N B : Type*}
  (F : RibbonFigure X N B)

/-- A point of the free part on a node is on its circle. -/
theorem exists_sphere_of_free {n : N} {x : X} (hx : x ∈ F.free)
    (h : x ∈ F.node n '' closedBall 0 1) : x ∈ F.node n '' sphere 0 1 := by
  obtain ⟨z, hz, rfl⟩ := h
  rw [← ball_union_sphere] at hz
  exact hz.elim (fun hz => absurd hx (F.notMem_free_node hz)) (mem_image_of_mem _)

/-- A point of the circle of a node is free or is in a band. -/
theorem sphere_subset (n : N) :
    F.node n '' sphere 0 1 ⊆ F.free ∪ ⋃ e, F.band e '' bandDomain := by
  rintro _ ⟨z, hz, rfl⟩
  refine (F.circle_cases hz).imp id ?_
  rintro ⟨e, b, a, ha, -, h⟩
  exact mem_iUnion.2 ⟨e, _, ⟨endTime_mem b, Ioo_subset_Icc_self ha⟩, h⟩

open Classical in
/-- A bijection of the free parts, agreeing with the charts on the sides of the bands and keeping
to the nodes, extends to a homeomorphism carrying bands by their charts and nodes onto nodes. -/
theorem exists_homeomorph_of_free [CompactSpace X] [T2Space X] [T2Space X'] [Nonempty X]
    [Finite N] [Finite B] (F' : RibbonFigure X' N B) (hF : IsClosed F.free) (hends : F'.ends = F.ends)
    {k : X → X'} (hk : ContinuousOn k F.free) (hb : BijOn k F.free F'.free)
    (hside : ∀ e, ∀ p ∈ bandDomain, p.2 = -1 ∨ p.2 = 1 → k (F.band e p) = F'.band e p)
    (hnode : ∀ n, ∀ x ∈ F.free,
      (x ∈ F.node n '' closedBall 0 1 ↔ k x ∈ F'.node n '' closedBall 0 1)) :
    ∃ H : X ≃ₜ X', EqOn H k F.free ∧
      (∀ n, H '' (F.node n '' closedBall 0 1) = F'.node n '' closedBall 0 1) ∧
      ∀ e, ∀ p ∈ bandDomain, H (F.band e p) = F'.band e p := by
  -- the free part and the bands
  obtain ⟨f₂, hf₂, hf₂i, hf₂b⟩ : ∃ f₂ : X → X', ContinuousOn f₂ (⋃ e, F.band e '' bandDomain) ∧
      InjOn f₂ (⋃ e, F.band e '' bandDomain) ∧
      ∀ e, ∀ p ∈ bandDomain, f₂ (F.band e p) = F'.band e p := by
    have key : ∀ e, ∀ p ∈ bandDomain,
        (if h : ∃ e', F.band e p ∈ F.band e' '' bandDomain
          then F'.band h.choose (invFunOn (F.band h.choose) bandDomain (F.band e p))
          else k (F.band e p)) = F'.band e p := by
      intro e p hp
      have h : ∃ e', F.band e p ∈ F.band e' '' bandDomain := ⟨e, p, hp, rfl⟩
      have he : h.choose = e := by
        by_contra hne
        exact disjoint_left.1 (F.disjoint_band hne) h.choose_spec ⟨p, hp, rfl⟩
      rw [dif_pos h, he, (F.injOn_band e).leftInvOn_invFunOn hp]
    refine ⟨fun x => if h : ∃ e, x ∈ F.band e '' bandDomain
      then F'.band h.choose (invFunOn (F.band h.choose) bandDomain x) else k x, ?_, ?_, ?_⟩
    · refine (locallyFinite_of_finite _).continuousOn_iUnion
        (fun e => (isCompact_bandDomain.image_of_continuousOn (F.continuousOn_band e)).isClosed)
        fun e => ?_
      refine ((F'.continuousOn_band e).comp
        (Canon.continuousOn_invFunOn isCompact_bandDomain (F.continuousOn_band e) (F.injOn_band e))
        fun x hx => invFunOn_mem hx).congr ?_
      rintro _ ⟨p, hp, rfl⟩
      rw [comp_apply, (F.injOn_band e).leftInvOn_invFunOn hp]
      exact key e p hp
    · intro x hx y hy e
      obtain ⟨a, p, hp, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hy
      simp only at e
      rw [key a p hp, key c q hq] at e
      obtain rfl : a = c := by
        by_contra hne
        exact disjoint_left.1 (F'.disjoint_band hne) ⟨p, hp, e⟩ ⟨q, hq, rfl⟩
      rw [F'.injOn_band a hp hq e]
    · exact key
  have hbands : IsClosed (⋃ e, F.band e '' bandDomain) :=
    isClosed_iUnion_of_finite fun e =>
      (isCompact_bandDomain.image_of_continuousOn (F.continuousOn_band e)).isClosed
  obtain ⟨K, hK, hKi, hKk, hKb⟩ := Jordan.exists_glue_of_isClosed hF hbands hk hf₂ hb.injOn hf₂i
    (fun x ⟨hxf, hxb⟩ => by
      obtain ⟨e, p, hp, rfl⟩ := mem_iUnion.1 hxb
      rw [hf₂b e p hp, hside e p hp ((F.band_mem_free_iff hp).1 hxf)])
    (by
      rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, e⟩⟩
      obtain ⟨a, p, hp, rfl⟩ := mem_iUnion.1 hy
      rw [hf₂b a p hp] at e
      have hp' := (F'.band_mem_free_iff hp).1 (e ▸ hb.mapsTo hx)
      exact ⟨F.band a p, ⟨(F.band_mem_free_iff hp).2 hp', mem_iUnion.2 ⟨a, p, hp, rfl⟩⟩,
        (hside a p hp hp').trans e⟩)
  have hKband : ∀ e, ∀ p ∈ bandDomain, K (F.band e p) = F'.band e p := fun e p hp =>
    (hKb (mem_iUnion.2 ⟨e, p, hp, rfl⟩)).trans (hf₂b e p hp)
  -- circles go onto circles
  have hcircle : ∀ n, MapsTo K (F.node n '' sphere 0 1) (F'.node n '' sphere 0 1) := by
    rintro n _ ⟨z, hz, rfl⟩
    rcases F.circle_cases hz with h | ⟨e, b, a, ha, hn, h⟩
    · rw [hKk h]
      exact F'.exists_sphere_of_free (hb.mapsTo h)
        ((hnode n _ h).1 (mem_image_of_mem _ (sphere_subset_closedBall hz)))
    · rw [← h, hKband e _ ⟨endTime_mem b, Ioo_subset_Icc_self ha⟩,
        show n = F'.ends e b by rw [hends, hn]]
      exact F'.band_end e b a (Ioo_subset_Icc_self ha)
  have hcircle' : ∀ n, SurjOn K (F.node n '' sphere 0 1) (F'.node n '' sphere 0 1) := by
    rintro n _ ⟨z, hz, rfl⟩
    rcases F'.circle_cases hz with h | ⟨e, b, a, ha, hn, h⟩
    · obtain ⟨x, hx, e⟩ := hb.surjOn h
      refine ⟨x, F.exists_sphere_of_free hx ((hnode n x hx).2 ?_), (hKk hx).trans e⟩
      exact e ▸ mem_image_of_mem _ (sphere_subset_closedBall hz)
    · refine ⟨F.band e (endTime b, a), ?_, ?_⟩
      · rw [← hn, hends]
        exact F.band_end e b a (Ioo_subset_Icc_self ha)
      · rw [hKband e _ ⟨endTime_mem b, Ioo_subset_Icc_self ha⟩, h]
  -- a node as the cone on its circle
  have hdom : ∀ n, F.node n '' sphere 0 1 ⊆ F.free ∪ ⋃ e, F.band e '' bandDomain :=
    fun n => F.sphere_subset n
  let χ : N → ℂ → ℂ := fun n z => invFunOn (F'.node n) (closedBall 0 1) (K (F.node n z))
  have hχe : ∀ n, ∀ z ∈ sphere (0 : ℂ) 1,
      χ n z ∈ sphere (0 : ℂ) 1 ∧ F'.node n (χ n z) = K (F.node n z) := by
    intro n z hz
    obtain ⟨w, hw, e⟩ := hcircle n (mem_image_of_mem _ hz)
    simp only [χ, ← e, (F'.injOn_node n).leftInvOn_invFunOn (sphere_subset_closedBall hw)]
    exact ⟨hw, trivial⟩
  have hχc : ∀ n, ContinuousOn (χ n) (sphere 0 1) := fun n => by
    refine (Canon.continuousOn_invFunOn (isCompact_closedBall 0 1) (F'.continuousOn_node n)
      (F'.injOn_node n)).comp ((hK.mono (hdom n)).comp
        ((F.continuousOn_node n).mono sphere_subset_closedBall) (mapsTo_image _ _)) fun z hz => ?_
    exact image_mono sphere_subset_closedBall (hcircle n (mem_image_of_mem _ hz))
  have hcone : ∀ n, ∃ T : ℂ ≃ₜ ℂ, (∀ z, ‖T z‖ = ‖z‖) ∧ ∀ z ∈ sphere (0 : ℂ) 1, T z = χ n z := by
    intro n
    let c : sphere (0 : ℂ) 1 → sphere (0 : ℂ) 1 := fun z => ⟨χ n z, (hχe n z z.2).1⟩
    have hc : Continuous c :=
      ((hχc n).comp_continuous continuous_subtype_val fun z => z.2).subtype_mk _
    have hbij : Bijective c := by
      refine ⟨fun z w e => ?_, fun w => ?_⟩
      · have h := congrArg (F'.node n) (congrArg Subtype.val e)
        simp only [c, (hχe n z z.2).2, (hχe n w w.2).2] at h
        exact Subtype.ext (F.injOn_node n (sphere_subset_closedBall z.2)
          (sphere_subset_closedBall w.2) (hKi (hdom n (mem_image_of_mem _ z.2))
            (hdom n (mem_image_of_mem _ w.2)) h))
      · obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hcircle' n (mem_image_of_mem _ w.2)
        refine ⟨⟨z, hz⟩, Subtype.ext ?_⟩
        exact F'.injOn_node n (sphere_subset_closedBall (hχe n z hz).1)
          (sphere_subset_closedBall w.2) ((hχe n z hz).2.trans e)
    refine ⟨radialHomeomorph (hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective c hbij)),
      fun z => norm_radialHomeomorph _ z, fun z hz => ?_⟩
    exact radialHomeomorph_coe _ ⟨z, hz⟩
  choose T hT hTχ using hcone
  obtain ⟨f₃, hf₃, hf₃i, hf₃n⟩ : ∃ f₃ : X → X', ContinuousOn f₃ (⋃ n, F.node n '' closedBall 0 1) ∧
      InjOn f₃ (⋃ n, F.node n '' closedBall 0 1) ∧
      ∀ n, ∀ z ∈ closedBall (0 : ℂ) 1, f₃ (F.node n z) = F'.node n (T n z) := by
    have key : ∀ n, ∀ z ∈ closedBall (0 : ℂ) 1,
        (if h : ∃ m, F.node n z ∈ F.node m '' closedBall 0 1
          then F'.node h.choose (T h.choose
            (invFunOn (F.node h.choose) (closedBall 0 1) (F.node n z)))
          else k (F.node n z)) = F'.node n (T n z) := by
      intro n z hz
      have h : ∃ m, F.node n z ∈ F.node m '' closedBall 0 1 := ⟨n, z, hz, rfl⟩
      have hn : h.choose = n := by
        by_contra hne
        exact disjoint_left.1 (F.disjoint_node hne) h.choose_spec ⟨z, hz, rfl⟩
      rw [dif_pos h, hn, (F.injOn_node n).leftInvOn_invFunOn hz]
    have hTm : ∀ n, MapsTo (T n) (closedBall 0 1) (closedBall 0 1) := fun n z hz => by
      rwa [mem_closedBall_zero_iff, hT, ← mem_closedBall_zero_iff]
    refine ⟨fun x => if h : ∃ n, x ∈ F.node n '' closedBall 0 1
      then F'.node h.choose (T h.choose (invFunOn (F.node h.choose) (closedBall 0 1) x)) else k x,
      ?_, ?_, ?_⟩
    · refine (locallyFinite_of_finite _).continuousOn_iUnion
        (fun n => ((isCompact_closedBall _ _).image_of_continuousOn
          (F.continuousOn_node n)).isClosed) fun n => ?_
      refine (((F'.continuousOn_node n).comp (T n).continuous.continuousOn (hTm n)).comp
        (Canon.continuousOn_invFunOn (isCompact_closedBall 0 1) (F.continuousOn_node n)
          (F.injOn_node n)) fun x hx => invFunOn_mem hx).congr ?_
      rintro _ ⟨z, hz, rfl⟩
      rw [comp_apply, comp_apply, (F.injOn_node n).leftInvOn_invFunOn hz]
      exact key n z hz
    · intro x hx y hy e
      obtain ⟨a, z, hz, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨c, w, hw, rfl⟩ := mem_iUnion.1 hy
      simp only at e
      rw [key a z hz, key c w hw] at e
      obtain rfl : a = c := by
        by_contra hne
        exact disjoint_left.1 (F'.disjoint_node hne) ⟨_, hTm a hz, e⟩ ⟨_, hTm c hw, rfl⟩
      rw [(T a).injective (F'.injOn_node a (hTm a hz) (hTm a hw) e)]
    · exact key
  have hnodes : IsClosed (⋃ n, F.node n '' closedBall 0 1) :=
    isClosed_iUnion_of_finite fun n =>
      ((isCompact_closedBall _ _).image_of_continuousOn (F.continuousOn_node n)).isClosed
  obtain ⟨L, hL, hLi, hLK, hL₃⟩ := Jordan.exists_glue_of_isClosed (hF.union hbands) hnodes hK hf₃
    hKi hf₃i
    (fun x ⟨hx, hxn⟩ => by
      obtain ⟨n, z, hz, rfl⟩ := mem_iUnion.1 hxn
      have hzs : z ∈ sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm]
        refine (mem_closedBall_zero_iff.1 hz).antisymm (not_lt.1 fun hlt => ?_)
        rcases hx with hx | hx
        · exact F.notMem_free_node (mem_ball_zero_iff.2 hlt) hx
        · obtain ⟨e, p, hp, he⟩ := mem_iUnion.1 hx
          exact F.band_ne_node hp (mem_ball_zero_iff.2 hlt) he.symm
      rw [hf₃n n z hz, hTχ n z hzs, (hχe n z hzs).2])
    (by
      rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, e⟩⟩
      obtain ⟨n, z, hz, rfl⟩ := mem_iUnion.1 hy
      rw [hf₃n n z hz] at e
      have hzs : z ∈ sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm]
        refine (mem_closedBall_zero_iff.1 hz).antisymm (not_lt.1 fun hlt => ?_)
        have hTz : T n z ∈ ball (0 : ℂ) 1 := by rwa [mem_ball_zero_iff, hT]
        rcases hx with hx | hx
        · rw [hKk hx] at e
          exact F'.notMem_free_node hTz (e ▸ hb.mapsTo hx)
        · obtain ⟨a, p, hp, rfl⟩ := mem_iUnion.1 hx
          rw [hKband a p hp] at e
          exact F'.band_ne_node hp hTz e
      refine ⟨F.node n z, ⟨hdom n (mem_image_of_mem _ hzs), mem_iUnion.2 ⟨n, z, hz, rfl⟩⟩, ?_⟩
      rw [← e, hTχ n z hzs, (hχe n z hzs).2])
  have huniv : F.free ∪ (⋃ e, F.band e '' bandDomain) ∪ (⋃ n, F.node n '' closedBall 0 1) =
      univ := by
    rw [union_assoc, union_comm (⋃ e, F.band e '' bandDomain)]
    exact F.free_union_support
  rw [huniv] at hL hLi
  have hLband : ∀ e, ∀ p ∈ bandDomain, L (F.band e p) = F'.band e p := fun e p hp =>
    (hLK (.inr (mem_iUnion.2 ⟨e, p, hp, rfl⟩))).trans (hKband e p hp)
  have hLnode : ∀ n, ∀ z ∈ closedBall (0 : ℂ) 1, L (F.node n z) = F'.node n (T n z) :=
    fun n z hz => (hL₃ (mem_iUnion.2 ⟨n, z, hz, rfl⟩)).trans (hf₃n n z hz)
  have hnodeIm : ∀ n, L '' (F.node n '' closedBall 0 1) = F'.node n '' closedBall 0 1 := by
    intro n
    ext y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rw [hLnode n z hz]
      exact mem_image_of_mem _ (by rwa [mem_closedBall_zero_iff, hT, ← mem_closedBall_zero_iff])
    · rintro ⟨w, hw, rfl⟩
      have hz : (T n).symm w ∈ closedBall (0 : ℂ) 1 := by
        rwa [mem_closedBall_zero_iff, ← hT n, (T n).apply_symm_apply, ← mem_closedBall_zero_iff]
      exact ⟨_, mem_image_of_mem _ hz, by rw [hLnode n _ hz, (T n).apply_symm_apply]⟩
  have hsurj : Surjective L := fun y => by
    have hy : y ∈ F'.free ∪ F'.support := F'.free_union_support ▸ mem_univ y
    rcases hy with hy | hy | hy
    · obtain ⟨x, hx, e⟩ := hb.surjOn hy
      exact ⟨x, ((hLK (.inl hx)).trans (hKk hx)).trans e⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hy
      obtain ⟨x, -, e⟩ := (hnodeIm n).superset hn
      exact ⟨x, e⟩
    · obtain ⟨a, p, hp, e⟩ := mem_iUnion.1 hy
      exact ⟨F.band a p, (hLband a p hp).trans e⟩
  refine ⟨(continuousOn_univ.1 hL).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective L ⟨injOn_univ.1 hLi, hsurj⟩),
    fun x hx => (hLK (.inl hx)).trans (hKk hx), hnodeIm, hLband⟩

end Canon.ShadowRow.RibbonFigure

end
