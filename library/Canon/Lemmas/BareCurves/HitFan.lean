/-
Families of four-manifolds in six-space that leave a threefold along a common edge.
-/
import Canon.Lemmas.BareCurves.HitSheet
import Canon.Lemmas.Bordism.PlanarCollar
import Canon.Lemmas.Manifold.BoundaryCoordinates
import Canon.Lemmas.Manifold.CircleExp

/-!
# Fans of four-manifolds

A family of four-manifolds leaves a threefold along a common edge in changing directions.  It is
moved into the family of the half-lines in these directions.  A surface that leaves the threefold in
another direction at the beginning and at the end of the family meets the moving family near the
edge only in between.

## Main results

* `BareCurves.IsFan`, `BareCurves.blend`: the family and its motion.
* `BareCurves.IsFan.exists_isBlock`: the family near a compact part of the edge.
* `BareCurves.IsBlock.eventually_mem`: where a surface meets the moving family.
-/

open Filter Function Manifold Set SkeinCount Topology TopologicalSpace
open scoped ContDiff InnerProductSpace

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Four-space. -/
private abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W} {U : Opens R3} {j : U → Room}
  {N : U → R3 →L[ℝ] Room} {P : Set U} {D : ℝ → R3 → R3} {e : U → W} {g : ℝ → W → Room}
  {Θ : Room → R3 × R3} {O : Set Room}

variable (j N) in
/-- The four-manifolds `g s` leave the threefold `j` along one edge `e`, in the directions `D s`. -/
structure IsFan (P : Set U) (Θ : Room → R3 × R3) (O : Set Room) (D : ℝ → R3 → R3)
    (o : Manifold.Orientation (𝓡∂ 4) W) (e : U → W) (g : ℝ → W → Room) : Prop where
  isTube : IsTube j N P Θ O
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, Room) ∞ fun q : ℝ × W => g q.1 q.2
  contDiff : ContDiff ℝ ∞ fun x : ℝ × R3 => D x.1 x.2
  isSheet : ∀ s ∈ Icc (0 : ℝ) 1, IsSheet j N P (fun m => D s m) o e (g s)
  ne_zero : ∀ s ∈ Icc (0 : ℝ) 1, ∀ m ∈ P, D s m ≠ 0

/-- **The two fans** of a family of chains near a compact part of the threefold. -/
theorem exists_isFan (hj : IsCore j N) (hP : IsOpen P) {g : ℝ → W → Room} {V : ℝ → U → R3}
    {edge : U ⊕ U → W}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, Room) ∞ fun q : ℝ × W => g q.1 q.2)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, R3) ∞ fun q : ℝ × U => V q.1 q.2)
    (hwall : ∀ s ∈ Icc (0 : ℝ) 1, IsWall j N P (V s) o edge (g s))
    (hV0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ m ∈ P, V s m ≠ 0) {C : Set U} (hC : IsCompact C) (hCP : C ⊆ P) :
    ∃ (P' : Set U) (Θ : Room → R3 × R3) (O : Set Room) (D : ℝ → R3 → R3), C ⊆ P' ∧ P' ⊆ P ∧
      (∀ m ∈ C, j m ∈ O) ∧ (∀ s ∈ Icc (0 : ℝ) 1, ∀ m ∈ P', D s m = V s m) ∧
        IsFan j N P' Θ O D o (edge ∘ Sum.inl) g ∧
          IsFan j N P' Θ O (fun s m => -D s m) o (edge ∘ Sum.inr) g := by
  have hι : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × R3) ∞
      (Prod.map id Subtype.val : ℝ × U → ℝ × R3) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact IsLocalDiffeomorph.prodMap (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph
      (isLocalDiffeomorph_subtype_val U)
  obtain ⟨D, hD, hDV⟩ := exists_contDiff_comp_eq hι (injective_id.prodMap Subtype.val_injective) hV
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hC)
  have h1 : ∀ m ∈ C, ∀ᶠ m' : U in 𝓝 m, ∀ s ∈ Icc (0 : ℝ) 1, D (s, m') = V s m' := fun m hm =>
    isCompact_Icc.eventually_forall_of_forall_eventually fun s hs =>
      (continuous_swap.tendsto (m, s)).eventually
        (eventually_nhdsSet_iff_forall.1 hDV (s, m) ⟨hs, hm⟩)
  obtain ⟨P', hP', hCP', hP'V⟩ :=
    eventually_nhdsSet_iff_exists.1 (eventually_nhdsSet_iff_forall.2 h1)
  obtain ⟨Θ, O, hT, hCO⟩ := hj.exists_isTube (hP.inter hP') hC (subset_inter hCP hCP')
  have hsheet := fun s hs => (hwall s hs).isSheet
  have hD0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ m ∈ P ∩ P', D (s, ↑m) ≠ 0 := fun s hs m hm => by
    rw [hP'V m hm.2 s hs]
    exact hV0 s hs m hm.1
  refine ⟨P ∩ P', Θ, O, fun s m => D (s, m), subset_inter hCP hCP', inter_subset_left,
    fun m hm => hCO ⟨m, hm, rfl⟩, fun s hs m hm => hP'V m hm.2 s hs,
    ⟨hT, hg, hD, fun s hs => (hsheet s hs).1.mono inter_subset_left fun m hm => hP'V m hm.2 s hs,
      hD0⟩,
    ⟨hT, hg, hD.neg, fun s hs => (hsheet s hs).2.mono inter_subset_left fun m hm =>
      congrArg Neg.neg (hP'V m hm.2 s hs), fun s hs m hm => neg_ne_zero.2 (hD0 s hs m hm)⟩⟩

/-- The chain `g s` in the coordinates `Θ`, moved into half-lines in the directions `D s`. -/
def blend (Θ : Room → R3 × R3) (D : ℝ → R3 → R3) (g : ℝ → W → Room) (s u : ℝ) (w : W) : R3 × R3 :=
  ((1 - u) • (Θ (g s w)).1 + u • (Θ (g 0 w)).1,
    (1 - u) • (Θ (g s w)).2 + (u * ⟪(Θ (g 0 w)).2, D 0 (Θ (g 0 w)).1⟫_ℝ) •
      D s ((1 - u) • (Θ (g s w)).1 + u • (Θ (g 0 w)).1))

/-- The moving chain is continuous. -/
theorem IsFan.continuous_blend (h : IsFan j N P Θ O D o e g) :
    Continuous fun x : (ℝ × ℝ) × W => blend Θ D g x.1.1 x.1.2 x.2 := by
  have h1 : Continuous fun x : (ℝ × ℝ) × W => Θ (g x.1.1 x.2) :=
    h.isTube.contDiff.continuous.comp (h.contMDiff.continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  have h2 : Continuous fun x : (ℝ × ℝ) × W => Θ (g 0 x.2) :=
    h.isTube.contDiff.continuous.comp (h.contMDiff.continuous.comp
      (continuous_const.prodMk continuous_snd))
  have hu : Continuous fun x : (ℝ × ℝ) × W => x.1.2 := continuous_snd.comp continuous_fst
  have h3 : Continuous fun x : (ℝ × ℝ) × W =>
      (1 - x.1.2) • (Θ (g x.1.1 x.2)).1 + x.1.2 • (Θ (g 0 x.2)).1 :=
    ((continuous_const.sub hu).smul h1.fst).add (hu.smul h2.fst)
  have h4 : Continuous fun x : (ℝ × ℝ) × W => D 0 (Θ (g 0 x.2)).1 :=
    h.contDiff.continuous.comp (continuous_const.prodMk h2.fst)
  have h5 : Continuous fun x : (ℝ × ℝ) × W => D x.1.1
      ((1 - x.1.2) • (Θ (g x.1.1 x.2)).1 + x.1.2 • (Θ (g 0 x.2)).1) :=
    h.contDiff.continuous.comp ((continuous_fst.comp continuous_fst).prodMk h3)
  exact h3.prodMk (((continuous_const.sub hu).smul h1.snd).add
    ((hu.mul (h2.snd.inner h4)).smul h5))

/-- The edge does not move. -/
theorem IsFan.blend_edge (h : IsFan j N P Θ O D o e g) {m : U} (hm : j m ∈ O) {s u : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : blend Θ D g s u (e m) = (↑m, 0) := by
  have h1 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : Θ (g s (e m)) = (↑m, 0) := by
    rw [(h.isSheet s hs).apply_edge, h.isTube.apply_core m hm]
  rw [blend, h1 s hs, h1 0 (left_mem_Icc.2 zero_le_one)]
  refine Prod.ext ?_ ?_
  · show (1 - u) • (m : R3) + u • (m : R3) = m
    module
  · simp

/-- **Near the edge** the moving chain leaves the threefold in one direction. -/
theorem IsFan.eventually_exists_ray (h : IsFan j N P Θ O D o e g) {m : U} (hm : m ∈ P)
    (hmO : j m ∈ O) {s₀ u₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝[(Icc (0 : ℝ) 1 ×ˢ Icc 0 1) ×ˢ univ] ((s₀, u₀), e m), ∃ y : ℝ, 0 ≤ y ∧
      (y = 0 → x.2 ∈ (𝓡∂ 4).boundary W) ∧
        ‖(blend Θ D g x.1.1 x.1.2 x.2).2 - y • D s₀ m‖ ≤ ε * y := by
  have h0 : ContDiff ℝ ∞ (D 0) := h.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hx : Tendsto id (𝓝[(Icc (0 : ℝ) 1 ×ˢ Icc 0 1) ×ˢ univ] ((s₀, u₀), e m))
      (𝓝 ((s₀, u₀), e m)) := nhdsWithin_le_nhds
  refine h.isTube.eventually_exists_ray h.contMDiff h.isSheet h0 hm hmO rfl
    (h.ne_zero 0 (left_mem_Icc.2 zero_le_one) m hm) hs₀
    (tendsto_nhdsWithin_iff.2 ⟨(continuous_fst.comp continuous_fst).continuousAt.tendsto.comp hx,
      ?_⟩) ?_ (continuous_snd.continuousAt.tendsto.comp hx) ?_ hε
  · filter_upwards [self_mem_nhdsWithin] with x hx using hx.1.1
  · filter_upwards [self_mem_nhdsWithin] with x hx using hx.1.2
  · have h1 : ContinuousAt (fun x : (ℝ × ℝ) × W => D x.1.1 (blend Θ D g x.1.1 x.1.2 x.2).1)
        ((s₀, u₀), e m) := (h.contDiff.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
          h.continuous_blend.fst)).continuousAt
    have h2 := h1.tendsto.comp hx
    rw [h.blend_edge hmO hs₀] at h2
    exact h2

/-- The distance from the threefold and the coordinates along it. -/
def sheetCoord (Θ : Room → R3 × R3) (D₀ : R3 → R3) (r : Room) : R4 :=
  stacked (⟪(Θ r).2, D₀ (Θ r).1⟫_ℝ, (Θ r).1)

/-- These coordinates of the chain are smooth. -/
theorem IsFan.contMDiff_sheetCoord (h : IsFan j N P Θ O D o e g) :
    ContMDiff (𝓡∂ 4) 𝓘(ℝ, R4) ∞ fun w => sheetCoord Θ (D 0) (g 0 w) := by
  have hD0 : ContDiff ℝ ∞ (D 0) := h.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have h1 : ContDiff ℝ ∞ fun r => stacked (⟪(Θ r).2, D 0 (Θ r).1⟫_ℝ, (Θ r).1) :=
    stacked.contDiff.comp ((h.isTube.contDiff.snd.inner ℝ (hD0.comp h.isTube.contDiff.fst)).prodMk
      h.isTube.contDiff.fst)
  exact h1.contMDiff.comp (h.isSheet 0 (left_mem_Icc.2 zero_le_one)).contMDiff

variable (o D e g Θ O) in
/-- A compact neighbourhood `B` of the part `C` of the edge in which the moving chain and its
coordinates behave as at the edge. -/
structure IsBlock (C : Set U) (B : Set W) : Prop where
  isCompact : IsCompact B
  mem_nhds : ∀ m ∈ C, B ∈ 𝓝 (e m)
  mem_tube : ∀ w ∈ B, ∀ s ∈ Icc (0 : ℝ) 1, g s w ∈ O
  mem_range : ∀ w ∈ B, w ∈ (𝓡∂ 4).boundary W → w ∈ range e
  blend_ne : ∀ w ∈ B, w ∈ (𝓡∂ 4).interior W → ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
    (blend Θ D g x.1 x.2 w).2 ≠ 0
  pos : ∀ w ∈ B, w ∈ (𝓡∂ 4).interior W → 0 < sheetCoord Θ (D 0) (g 0 w) 0
  preservesAt : ∀ w ∈ B, o.PreservesAt (-Manifold.Orientation.euclidean 4)
    (fun w => sheetCoord Θ (D 0) (g 0 w)) w
  injOn : InjOn (fun w => sheetCoord Θ (D 0) (g 0 w)) B
  le_map : ∀ m ∈ C, 𝓝[{y | 0 ≤ y 0}] sheetCoord Θ (D 0) (g 0 (e m)) ≤
    map (fun w => sheetCoord Θ (D 0) (g 0 w)) (𝓝 (e m))

theorem IsFan.exists_isBlock (h : IsFan j N P Θ O D o e g) {C : Set U} (hC : IsCompact C)
    (hCP : C ⊆ P) (hCO : ∀ m ∈ C, j m ∈ O) {G : Set W} (hG : IsOpen G) (hCG : ∀ m ∈ C, e m ∈ G) :
    ∃ B ⊆ G, IsBlock o D e g Θ O C B := by
  have : LocallyCompactSpace W := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 4)
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h0 := h.isSheet 0 h01
  have hD0 : ContDiff ℝ ∞ (D 0) := h.contDiff.comp (contDiff_const.prodMk contDiff_id)
  let ψ : W → R4 := fun w => sheetCoord Θ (D 0) (g 0 w)
  have hψ : ContMDiff (𝓡∂ 4) 𝓘(ℝ, R4) ∞ ψ := h.contMDiff_sheetCoord
  have hψe : ∀ m ∈ C, ψ (e m) = stacked (0, m) := fun m hm => by
    show sheetCoord Θ (D 0) (g 0 (e m)) = _
    rw [h0.apply_edge, sheetCoord, h.isTube.apply_core m (hCO m hm), inner_zero_left]
  have hor : ∀ m ∈ C, o.PreservesAt (-Manifold.Orientation.euclidean 4) ψ (e m) := fun m hm =>
    h0.preservesAt_stacked h.isTube hD0 (hCP hm) (hCO m hm) rfl (h.ne_zero 0 h01 m (hCP hm))
  have hψ0 : ∀ w, ψ w 0 = ⟪(Θ (g 0 w)).2, D 0 (Θ (g 0 w)).1⟫_ℝ := fun w => rfl
  have h1 : ∀ m ∈ C, ∀ᶠ w in 𝓝 (e m), ∀ s ∈ Icc (0 : ℝ) 1, g s w ∈ O := fun m hm =>
    isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => by
      have h2 : ContinuousAt (fun z : W × ℝ => g z.2 z.1) (e m, s) :=
        (h.contMDiff.continuous.comp (continuous_snd.prodMk continuous_fst)).continuousAt
      exact h2.eventually (h.isTube.isOpen.mem_nhds
        (by simpa [(h.isSheet s hs).apply_edge] using hCO m hm))
  have h2 : ∀ m ∈ C, ∀ᶠ w in 𝓝 (e m), w ∈ (𝓡∂ 4).interior W →
      ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (blend Θ D g x.1 x.2 w).2 ≠ 0 := fun m hm => by
    have h3 := (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      (x₀ := e m) (K := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (P := fun w x => x ∈ Icc (0 : ℝ) 1 ×ˢ
        Icc (0 : ℝ) 1 → w ∈ (𝓡∂ 4).interior W → (blend Θ D g x.1 x.2 w).2 ≠ 0) fun x hx => ?_
    · filter_upwards [h3] with w hw hwi x hx using hw x hx hx hwi
    · have h4 := norm_pos_iff.2 (h.ne_zero x.1 hx.1 m (hCP hm))
      have h5 := eventually_nhdsWithin_iff.1
        (h.eventually_exists_ray (hCP hm) (hCO m hm) (u₀ := x.2) hx.1 (half_pos h4))
      filter_upwards [(continuous_swap.tendsto (e m, x)).eventually h5] with z hz hzx hzi h6
      obtain ⟨y, hy, hy0, hz⟩ := hz ⟨hzx, mem_univ _⟩
      rw [show (blend Θ D g z.swap.1.1 z.swap.1.2 z.swap.2).2 = 0 from h6, zero_sub, norm_neg,
        norm_smul, Real.norm_of_nonneg hy] at hz
      exact (𝓡∂ 4).disjoint_interior_boundary.le_bot ⟨hzi, hy0 (by nlinarith)⟩
  have h3 : ∀ m ∈ C, ∀ᶠ w in 𝓝 (e m), w ∈ (𝓡∂ 4).interior W → 0 < ψ w 0 := fun m hm => by
    obtain ⟨_, _, c', hc', h4⟩ := h.isTube.eventually_exists_foot h.contMDiff h.isSheet hD0 (hCP hm)
      (hCO m hm) rfl (h.ne_zero 0 h01 m (hCP hm)) h01
    have h5 : Tendsto (fun w => ((0 : ℝ), w)) (𝓝 (e m)) (𝓝[Icc 0 1] 0 ×ˢ 𝓝 (e m)) :=
      (tendsto_const_pure.mono_right (pure_le_nhdsWithin h01)).prodMk tendsto_id
    filter_upwards [h5.eventually (h4 _ (half_pos hc'))] with w ⟨y, hy, hy0, _, hw⟩ hwi
    have h6 : 0 < y := hy.lt_of_ne fun h => (𝓡∂ 4).disjoint_interior_boundary.le_bot
      ⟨hwi, hy0 h.symm⟩
    rw [hψ0]
    nlinarith [abs_le.1 hw]
  have h4 : ∀ m ∈ C, ∀ᶠ w in 𝓝 (e m), w ∈ (𝓡∂ 4).boundary W → ψ w 0 = 0 := fun m hm => by
    filter_upwards [h0.eventually_mem_range m, h1 m hm] with w hw hwO hwb
    obtain ⟨m', rfl⟩ := hw hwb
    have h5 := hwO 0 h01
    rw [h0.apply_edge] at h5
    rw [hψ0, h0.apply_edge, h.isTube.apply_core m' h5, inner_zero_left]
  have h5 : ∀ m ∈ C, (∃ G ∈ 𝓝 (e m), InjOn ψ G) ∧ 𝓝[{y | 0 ≤ y 0}] ψ (e m) ≤ map ψ (𝓝 (e m)) :=
    fun m hm => Manifold.HalfSpace.injOn_and_nhdsWithin_le_map ((hψ _).of_le (by simp))
      (hor m hm).bijective_mfderiv (h0.mem_boundary m) (by
        filter_upwards [h3 m hm, h4 m hm] with w hw hw'
        rcases (𝓡∂ 4).isInteriorPoint_or_isBoundaryPoint w with h | h
        · exact (hw h).le
        · exact (hw' h).ge) (h4 m hm)
  have h6 : ContinuousOn e C := h0.contMDiff_edge.continuous.continuousOn
  have h7 : InjOn ψ (e '' C) := by
    rintro _ ⟨m, hm, rfl⟩ _ ⟨m', hm', rfl⟩ h8
    rw [hψe m hm, hψe m' hm'] at h8
    exact congrArg e (Subtype.ext (congrArg Prod.snd (stacked_injective h8)))
  obtain ⟨t, ht, hti⟩ := h7.exists_mem_nhdsSet (hC.image_of_continuousOn h6)
    (fun w _ => hψ.continuous.continuousAt) (by
      rintro _ ⟨m, hm, rfl⟩
      exact (h5 m hm).1)
  have h8 : ∀ᶠ w in 𝓝ˢ (e '' C), w ∈ G ∧ w ∈ t ∧ (∀ s ∈ Icc (0 : ℝ) 1, g s w ∈ O) ∧
      (w ∈ (𝓡∂ 4).boundary W → w ∈ range e) ∧ (w ∈ (𝓡∂ 4).interior W →
        ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (blend Θ D g x.1 x.2 w).2 ≠ 0) ∧
      (w ∈ (𝓡∂ 4).interior W → 0 < ψ w 0) ∧
        o.PreservesAt (-Manifold.Orientation.euclidean 4) ψ w := by
    rw [eventually_nhdsSet_iff_forall]
    rintro _ ⟨m, hm, rfl⟩
    filter_upwards [hG.mem_nhds (hCG m hm), mem_nhdsSet_iff_forall.1 ht _ ⟨m, hm, rfl⟩, h1 m hm,
      h0.eventually_mem_range m, h2 m hm, h3 m hm, (hor m hm).eventually ((hψ _).of_le (by simp))]
      with w hw1 hw2 hw3 hw4 hw5 hw6 hw7 using ⟨hw1, hw2, hw3, hw4, hw5, hw6, hw7⟩
  obtain ⟨V, hV, hCV, hVQ⟩ := eventually_nhdsSet_iff_exists.1 h8
  obtain ⟨B, hB, hCB, hBV⟩ := exists_compact_between (hC.image_of_continuousOn h6) hV hCV
  exact ⟨B, fun w hw => (hVQ w (hBV hw)).1, hB,
    fun m hm => mem_interior_iff_mem_nhds.1 (hCB ⟨m, hm, rfl⟩),
    fun w hw => (hVQ w (hBV hw)).2.2.1, fun w hw => (hVQ w (hBV hw)).2.2.2.1,
    fun w hw => (hVQ w (hBV hw)).2.2.2.2.1, fun w hw => (hVQ w (hBV hw)).2.2.2.2.2.1,
    fun w hw => (hVQ w (hBV hw)).2.2.2.2.2.2, hti.mono fun w hw => (hVQ w (hBV hw)).2.1,
    fun m hm => (h5 m hm).2⟩

/-- The direction of a vector. -/
def direction (v : R3) : R3 := ‖v‖⁻¹ • v

/-- The direction of a positive multiple. -/
theorem direction_smul {y : ℝ} (hy : 0 < y) (v : R3) : direction (y • v) = direction v := by
  rw [direction, direction, norm_smul, Real.norm_of_nonneg hy.le, smul_smul, mul_inv,
    mul_right_comm, inv_mul_cancel₀ hy.ne', one_mul]

/-- Vectors that are close to a half-line have about its direction. -/
theorem eventually_direction_mem {Q : Type*} {l : Filter Q} {v : Q → R3} {a : R3} (ha : a ≠ 0)
    {Z : Q → Prop} (h : ∀ ε > 0, ∀ᶠ x in l, ∃ y : ℝ, 0 ≤ y ∧ (y = 0 → Z x) ∧
      ‖v x - y • a‖ ≤ ε * y) {V : Set R3} (hV : V ∈ 𝓝 (direction a)) :
    ∀ᶠ x in l, Z x ∨ direction (v x) ∈ V := by
  have h1 : ContinuousAt direction a := by
    unfold direction
    fun_prop (disch := simpa using ha)
  obtain ⟨ε, hε, h2⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (h1.preimage_mem_nhds hV)
  filter_upwards [h ε hε] with x ⟨y, hy, hy0, hx⟩
  rcases hy.eq_or_lt with h3 | h3
  · exact .inl (hy0 h3.symm)
  · refine .inr ?_
    rw [← direction_smul (inv_pos.2 h3)]
    refine h2 (mem_closedBall_iff_norm.2 ?_)
    have h4 : y⁻¹ • v x - a = y⁻¹ • (v x - y • a) := by
      rw [smul_sub, inv_smul_smul₀ h3.ne']
    rw [h4, norm_smul, norm_inv, Real.norm_of_nonneg hy, inv_mul_le_iff₀ h3, mul_comm]
    exact hx

/-- **A surface** that leaves the threefold at a boundary point in the direction `N τ`. -/
theorem IsTube.eventually_direction_mem {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {f : S → Room}
    (hT : IsTube j N P Θ O) (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Room) ∞ f) {p₀ : S}
    (hp₀ : p₀ ∈ (𝓡∂ 2).boundary S) {m : U}
    (hm : j m = f p₀) (hmO : j m ∈ O)
    (hb : ∀ᶠ p in 𝓝 p₀, p ∈ (𝓡∂ 2).boundary S → f p ∈ range j) {τ : R3} (hτ0 : τ ≠ 0)
    (hτ : (show Room from mfderiv (𝓡∂ 2) 𝓘(ℝ, Room) f p₀ (EuclideanSpace.single 0 (1 : ℝ))) =
      N m τ) {V : Set R3} (hV : V ∈ 𝓝 (direction τ)) :
    ∀ᶠ p in 𝓝 p₀, p ∈ (𝓡∂ 2).boundary S ∨ direction (Θ (f p)).2 ∈ V := by
  refine BareCurves.eventually_direction_mem hτ0 (fun ε hε => ?_) hV
  let F : S → R3 := fun p => (Θ (f p)).2
  have hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, R3) ∞ F := (hT.contDiff.snd).contMDiff.comp hf
  have h1 : TendsC1 (𝓡∂ 2) 𝓘(ℝ, R3) (pure ()) (fun _ => F) F univ := fun ξ _ =>
    (continuousAt_tangentMap ((hF _).of_le (by simp))).tendsto.comp tendsto_snd
  have h2 : ∀ᶠ q in pure () ×ˢ 𝓝 p₀, q.2 ∈ (𝓡∂ 2).boundary S → F q.2 = 0 := by
    filter_upwards [tendsto_snd.eventually hb, tendsto_snd.eventually
      (hf.continuous.continuousAt.eventually_mem (hT.isOpen.mem_nhds (hm ▸ hmO)))] with q hq hqO hqb
    obtain ⟨m', hm'⟩ := hq hqb
    show (Θ (f q.2)).2 = 0
    rw [← hm'] at hqO ⊢
    rw [hT.apply_core m' hqO]
  have h3 := h1.eventually_exists_foot isOpen_univ (fun _ => hF.contMDiffOn) (mem_univ p₀) hp₀ h2 hε
  have h4 : (show R3 from mfderiv (𝓡∂ 2) 𝓘(ℝ, R3) F p₀ (EuclideanSpace.single 0 (1 : ℝ))) = τ := by
    have h5 := HasMFDerivAt.comp p₀
      (hT.contDiff.differentiable (by simp) (f p₀)).hasFDerivAt.snd.hasMFDerivAt
      (hf.mdifferentiable (by simp) p₀).hasMFDerivAt
    refine (DFunLike.congr_fun h5.mfderiv _).trans ?_
    have h6 := congrArg Prod.snd (hT.fderiv_core m hmO 0 τ)
    rw [map_zero, zero_add, ← hτ, hm] at h6
    exact h6
  have h5 : Tendsto (fun p => ((), p)) (𝓝 p₀) (pure () ×ˢ 𝓝 p₀) :=
    tendsto_const_pure.prodMk tendsto_id
  filter_upwards [h5.eventually h3] with p ⟨b, hb, y, hy, hy0, hb0, hpy⟩
  refine ⟨y, hy, fun h => hy0 h ▸ hb, ?_⟩
  rw [h4, hb0 hb, sub_zero] at hpy
  exact hpy

/-- **Near the edge** the moving chain has the direction of the field. -/
theorem IsFan.eventually_direction_mem (h : IsFan j N P Θ O D o e g) {m : U} (hm : m ∈ P)
    (hmO : j m ∈ O) {s₀ u₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) {V : Set R3}
    (hV : V ∈ 𝓝 (direction (D s₀ m))) :
    ∀ᶠ x in 𝓝 ((s₀, u₀), e m), x.1 ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 →
      x.2 ∈ (𝓡∂ 4).boundary W ∨ direction (blend Θ D g x.1.1 x.1.2 x.2).2 ∈ V := by
  have h1 := eventually_nhdsWithin_iff.1 (BareCurves.eventually_direction_mem
    (h.ne_zero s₀ hs₀ m hm) (fun ε hε => h.eventually_exists_ray hm hmO (u₀ := u₀) hs₀ hε) hV)
  filter_upwards [h1] with x hx hx' using hx ⟨hx', mem_univ _⟩

variable {S : Type} [TopologicalSpace S] {f : S → Room} {C : Set U} {B : Set W}

/-- **Near the boundary of the surface** the moving chain meets it only inside the block, and only
while it moves. -/
theorem IsBlock.eventually_mem [ChartedSpace (EuclideanHalfSpace 2) S]
    (hB : IsBlock o D e g Θ O C B) (h : IsFan j N P Θ O D o e g) (hCP : C ⊆ P) (hf : Continuous f)
    {p₀ : S} {m : U} (hmC : m ∈ C) (hm : j m = f p₀) {τ : R3}
    (hτ : ∀ V ∈ 𝓝 (direction τ), ∀ᶠ p in 𝓝 p₀, p ∈ (𝓡∂ 2).boundary S ∨ direction (Θ (f p)).2 ∈ V)
    (h0 : direction τ ≠ direction (D 0 m)) (h1 : direction τ ≠ direction (D 1 m))
    (hf0 : ∀ᶠ p in 𝓝 p₀, p ∈ (𝓡∂ 2).interior S → (Θ (f p)).2 ≠ 0) :
    ∀ᶠ p in 𝓝 p₀, p ∈ (𝓡∂ 2).interior S → ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ B,
      Θ (f p) = blend Θ D g x.1.1 x.1.2 x.2 →
        x.2 ∈ interior B ∩ (𝓡∂ 4).interior W ∧ x.1.1 ≠ 0 ∧ x.1.1 ≠ 1 := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  -- points of the edge
  have hedge : ∀ w ∈ B, w ∈ (𝓡∂ 4).boundary W → ∃ m', e m' = w ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ u, blend Θ D g s u w = (↑m', 0) := fun w hw hwb => by
    obtain ⟨m', rfl⟩ := hB.mem_range w hw hwb
    have h2 := hB.mem_tube _ hw 0 h01
    rw [(h.isSheet 0 h01).apply_edge] at h2
    exact ⟨m', rfl, fun s hs u => h.blend_edge h2 hs⟩
  have hmO : j m ∈ O := by
    have h2 := hB.mem_tube _ (mem_of_mem_nhds (hB.mem_nhds m hmC)) 0 h01
    rwa [(h.isSheet 0 h01).apply_edge] at h2
  have hF : Continuous fun p => Θ (f p) := h.isTube.contDiff.continuous.comp hf
  have h2 := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ))
    (b := 1))).prod hB.isCompact |>.eventually_forall_of_forall_eventually (x₀ := p₀)
      (P := fun p x => x ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ B → p ∈ (𝓡∂ 2).interior S →
        Θ (f p) = blend Θ D g x.1.1 x.1.2 x.2 →
          x.2 ∈ interior B ∩ (𝓡∂ 4).interior W ∧ x.1.1 ≠ 0 ∧ x.1.1 ≠ 1) fun x hx => ?_
  · filter_upwards [h2] with p hp hpi x hx using hp x hx hx hpi
  by_cases h3 : Θ (f p₀) = blend Θ D g x.1.1 x.1.2 x.2
  · have h4 : Θ (f p₀) = (↑m, 0) := by rw [← hm, h.isTube.apply_core m hmO]
    have h5 : x.2 ∈ (𝓡∂ 4).boundary W := by
      by_contra h5
      refine hB.blend_ne x.2 hx.2 (((𝓡∂ 4).compl_boundary (M := W)).subset h5) x.1 hx.1 ?_
      rw [← h3, h4]
    obtain ⟨m', h6, h7⟩ := hedge x.2 hx.2 h5
    obtain rfl : m' = m := Subtype.ext (congrArg Prod.fst ((h7 _ hx.1.1 _).symm.trans
      (h3.symm.trans h4)))
    obtain ⟨⟨s₀, u₀⟩, w₀⟩ := x
    obtain rfl : e m' = w₀ := h6
    have h8 (s₁ : ℝ) (hs₁ : s₁ ∈ Icc (0 : ℝ) 1) (h9 : direction τ ≠ direction (D s₁ m')) :
        ∀ᶠ z in 𝓝 (p₀, ((s₀, u₀), e m')), z.2.1 ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 →
          z.1 ∈ (𝓡∂ 2).interior S → z.2.2 ∈ (𝓡∂ 4).interior W →
            Θ (f z.1) = blend Θ D g z.2.1.1 z.2.1.2 z.2.2 → z.2.1.1 ≠ s₁ := by
      rcases eq_or_ne s₀ s₁ with rfl | hs
      · obtain ⟨V₁, V₂, hV₁, hV₂, hd⟩ := t2_separation_nhds h9
        filter_upwards [(continuous_fst.tendsto _).eventually (hτ V₁ hV₁),
          (continuous_snd.tendsto _).eventually
            (h.eventually_direction_mem (hCP hmC) hmO (u₀ := u₀) hs₁ hV₂)] with z h9 h10 h11 h12 h13
            h14
        have h15 := h9.resolve_left fun h => (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨h12, h⟩
        have h16 := (h10 h11).resolve_left fun h =>
          (𝓡∂ 4).disjoint_interior_boundary.le_bot ⟨h13, h⟩
        rw [h14] at h15
        exact (disjoint_left.1 hd h15 h16).elim
      · filter_upwards [((continuous_fst.comp (continuous_fst.comp continuous_snd)).tendsto
          (p₀, ((s₀, u₀), e m'))).eventually (isOpen_ne.mem_nhds hs)] with z hz _ _ _ _ using hz
    filter_upwards [h8 0 h01 h0, h8 1 (right_mem_Icc.2 zero_le_one) h1,
      (continuous_fst.tendsto _).eventually hf0, ((continuous_snd.comp continuous_snd).tendsto
        (p₀, ((s₀, u₀), e m'))).eventually (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2
          (hB.mem_nhds m' hmC)))] with z h10 h11 h12 h13 hzK hzi hz
    have h14 : z.2.2 ∈ (𝓡∂ 4).interior W := by
      by_contra h14
      obtain ⟨m'', -, h15⟩ := hedge z.2.2 hzK.2 (((𝓡∂ 4).compl_interior (M := W)).subset h14)
      exact h12 hzi (by rw [hz, h15 _ hzK.1.1])
    exact ⟨⟨h13, h14⟩, h10 hzK.1 hzi h14 hz, h11 hzK.1 hzi h14 hz⟩
  · have h4 : Continuous fun z : S × (ℝ × ℝ) × W => blend Θ D g z.2.1.1 z.2.1.2 z.2.2 :=
      h.continuous_blend.comp continuous_snd
    filter_upwards [(isOpen_ne_fun (hF.comp continuous_fst) h4).mem_nhds (x := (p₀, x)) h3] with
      z hz _ _ h5 using absurd h5 hz

/-- **The half-lines** near the edge hit all points of the surface that have their direction. -/
theorem IsBlock.eventually_exists_hit (hB : IsBlock o D e g Θ O C B) (h : IsFan j N P Θ O D o e g)
    (hCP : C ⊆ P) (hf : Continuous f) {p₀ : S} {m : U} (hmC : m ∈ C) (hm : j m = f p₀) :
    ∀ᶠ p in 𝓝 p₀, ∀ s ∈ Icc (0 : ℝ) 1, D s (Θ (f p)).1 ≠ 0 ∧
      ∀ l > 0, D s (Θ (f p)).1 = l • (Θ (f p)).2 → ∃ w ∈ interior B ∩ (𝓡∂ 4).interior W,
        sheetCoord Θ (D 0) (g 0 w) = stacked (l⁻¹, (Θ (f p)).1) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hedge : ∀ m', e m' ∈ B → Θ (j m') = (↑m', 0) := fun m' hm' => by
    have h2 := hB.mem_tube _ hm' 0 h01
    rw [(h.isSheet 0 h01).apply_edge] at h2
    exact h.isTube.apply_core m' h2
  have h1 : Θ (f p₀) = (↑m, 0) := hm ▸ hedge m (mem_of_mem_nhds (hB.mem_nhds m hmC))
  have h2 : (fun w => sheetCoord Θ (D 0) (g 0 w)) '' interior B ∈
      𝓝[{y | 0 ≤ y 0}] (stacked (0, ↑m) : R4) := by
    have h3 := hB.le_map m hmC (image_mem_map (interior_mem_nhds.2 (hB.mem_nhds m hmC)))
    rwa [(h.isSheet 0 h01).apply_edge, sheetCoord, hm, h1, inner_zero_left] at h3
  have hF : Continuous fun p => Θ (f p) := h.isTube.contDiff.continuous.comp hf
  have h3 := isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := p₀) (K := Icc (0 : ℝ) 1)
    (P := fun p s => D s (Θ (f p)).1 ≠ 0 ∧
      stacked (‖(Θ (f p)).2‖ / ‖D s (Θ (f p)).1‖, (Θ (f p)).1) ∈
        (fun w => sheetCoord Θ (D 0) (g 0 w)) '' interior B) fun s hs => ?_
  · filter_upwards [h3] with p hp s hs
    obtain ⟨hD, w, hw, hwp⟩ := hp s hs
    refine ⟨hD, fun l hl hlp => ?_⟩
    have h4 : ‖(Θ (f p)).2‖ / ‖D s (Θ (f p)).1‖ = l⁻¹ := by
      rw [hlp] at hD ⊢
      have := norm_ne_zero_iff.2 (smul_ne_zero_iff.1 hD).2
      rw [norm_smul, Real.norm_of_nonneg hl.le]
      field_simp
    rw [h4] at hwp
    refine ⟨w, ⟨hw, ?_⟩, hwp⟩
    by_contra h5
    obtain ⟨m', rfl⟩ := hB.mem_range w (interior_subset hw)
      (((𝓡∂ 4).compl_interior (M := W)).subset h5)
    have h6 := congrArg (fun y : R4 => y 0) hwp
    have h7 : sheetCoord Θ (D 0) (g 0 (e m')) 0 = 0 := by
      rw [(h.isSheet 0 h01).apply_edge, sheetCoord, hedge m' (interior_subset hw), inner_zero_left]
      rfl
    exact (inv_pos.2 hl).ne (h7.symm.trans h6)
  · have hD : Continuous fun z : S × ℝ => D z.2 (Θ (f z.1)).1 :=
      h.contDiff.continuous.comp (continuous_snd.prodMk (hF.comp continuous_fst).fst)
    have hD0 : D s (Θ (f p₀)).1 ≠ 0 := by
      rw [h1]
      exact h.ne_zero s hs m (hCP hmC)
    have h4 : ContinuousAt (fun z : S × ℝ => stacked (‖(Θ (f z.1)).2‖ / ‖D z.2 (Θ (f z.1)).1‖,
        (Θ (f z.1)).1)) (p₀, s) :=
      stacked.continuous.continuousAt.comp (((hF.comp continuous_fst).snd.norm.continuousAt.div
        hD.norm.continuousAt (norm_ne_zero_iff.2 hD0)).prodMk
          (hF.comp continuous_fst).fst.continuousAt)
    have h5 : Tendsto _ (𝓝 (p₀, s)) (𝓝[{y : R4 | 0 ≤ y 0}] _) := tendsto_nhdsWithin_iff.2
      ⟨h4.tendsto, .of_forall fun z =>
        div_nonneg (norm_nonneg (Θ (f z.1)).2) (norm_nonneg (D z.2 (Θ (f z.1)).1))⟩
    rw [h1, norm_zero, zero_div] at h5
    filter_upwards [hD.continuousAt.eventually_ne hD0, h5.eventually h2] with z hz hz'
      using ⟨hz, hz'⟩

end BareCurves
