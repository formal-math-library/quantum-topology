/-
A minimal pair gives a wall injecting on both of its faces.
-/
import Canon.Bridge.Proofs.Waldhausen.InjectsGlue
import Canon.Bridge.Proofs.Waldhausen.InjectsInBody
import Canon.Bridge.Proofs.Waldhausen.Lift
import Canon.Bridge.Proofs.Waldhausen.PairCut

/-!
# The piece between the layer's boundary and the doubly cut surface

For a minimal pair the layer between the first boundary and the surface surgered along both
systems, split by the surface surgered along the first, has no pair: one would lift to a pair of
systems with smaller first weight.  When both its parts have compressing bands both its
boundaries inject in it.

## Main results

* `WaldhausenSphere.PairCut.not_hasPair_collar`
* `WaldhausenSphere.PairCut.exists_bands_collar`
* `WaldhausenSphere.PairCut.injectsIn_body_cut`
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise Manifold3.Sweep
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h f₀ : N → ℝ}

/-- A band of a function is one of any function with the same zeros, essential with it. -/
theorem Band.exists_congr_zeros {h' : N → ℝ} (a : Band h) (hz : ∀ x, h x = 0 ↔ h' x = 0) :
    ∃ b : Band h', EqOn b.toFun a.toFun (sphere 0 1) ∧ (a.IsEssential ↔ b.IsEssential) := by
  obtain ⟨b, hb, -⟩ := a.exists_of_isOpen (h' := h') isOpen_univ (subset_univ _)
    fun x _ hx => (hz x).1 hx
  exact ⟨b, hb, fun ha => ha.of_eqOn (fun x => (hz x).2) hb.symm,
    fun ha => ha.of_eqOn (fun x => (hz x).1) hb⟩

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- The lower part below an opposite function. -/
theorem lower_fun_neg (f₀ k : N → ℝ) :
    lower f₀ (fun x => -k x) = upper k fun x => -f₀ x := by
  ext x
  simp [lower, upper, and_comm]

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- The upper part below an opposite function. -/
theorem upper_fun_neg (k g : N → ℝ) :
    upper (fun x => -k x) g = lower (fun x => -g x) k := by
  ext x
  simp [lower, upper, and_comm]

variable [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N]

namespace PairCut

variable {P : SystemPair f₀ h} (C : PairCut P)

/-- The surface surgered along the first system has a collar above, inside the layer. -/
theorem nonempty_collarRight (hl : IsLayer f₀ h fun _ => 1) :
    Nonempty (Collar C.right' (fun x => -C.g x) fun x => -f₀ x) :=
  C.right'.nonempty_collar C.isCut_left.contMDiff.neg (regular_neg C.isCut_left.regular)
    C.isCut_right' hl.contMDiff₀.neg (regular_neg hl.regular₀) fun x hx =>
      neg_pos.2 (not_le.1 fun h0 => by linarith [(C.pos_of_nonneg hl h0).1])

variable (Ca : Collar C.right' (fun x => -C.g x) fun x => -f₀ x)

omit [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- The collar splits the layer of the first boundary and both cuts. -/
theorem isLayer_collar : IsLayer f₀ (fun x => -Ca.fn x) C.g := by
  simpa only [neg_neg, Collar.fn] using Ca.isLayer.neg

/-- For a minimal pair that layer has no pair. -/
theorem not_hasPair_collar (o : Manifold.Orientation (𝓡 3) N) (hl : IsLayer f₀ h fun _ => 1)
    (hP : P.IsMinimal) : ¬ HasPair f₀ (fun x => -Ca.fn x) C.g := by
  rintro ⟨b', c', hb', hc', hbA, hcB, hbc⟩
  obtain ⟨b, hbeq, hbe⟩ := b'.exists_congr_zeros (h' := Ca.fn) fun x => neg_eq_zero
  obtain ⟨c, hceq, hce⟩ := c'.exists_congr_zeros (h' := Ca.fn) fun x => neg_eq_zero
  obtain ⟨b₀, hb₀⟩ := Ca.exists_raises b
  obtain ⟨c₀, hc₀⟩ := Ca.exists_raises c
  have hk : Continuous fun x => -C.g₁ x := C.isCut_left.contMDiff.continuous.neg
  have hb₀e : b₀.IsEssential := (Ca.isEssential_iff hk hb₀).2 (hbe.1 hb')
  have hc₀e : c₀.IsEssential := (Ca.isEssential_iff hk hc₀).2 (hce.1 hc')
  have hdis₀ : Disjoint b₀.core c₀.core := by
    rw [Ca.disjoint_core_iff hb₀ hc₀, Band.core_congr b b' hbeq, Band.core_congr c c' hceq]
    exact hbc
  have hb₀n : b₀.IsNullIn (lower f₀ C.g₁) := by
    rw [← upper_neg f₀ C.g₁, ← Ca.isNullIn_upper_iff hb₀, ← lower_fun_neg]
    exact SpansIn.congr hbA hbeq.symm
  have hc₀n : c₀.IsNullIn ({x | -C.g₁ x = 0} ∪ P.right.discs) := by
    rw [← C.right'_discs, ← Ca.isNullIn_lower_iff hc₀, ← upper_fun_neg]
    exact SpansIn.congr hcB hceq.symm
  -- the second band becomes the rim of a disc
  have hneg : ∀ x, h x = - -h x := fun x => (neg_neg _).symm
  have hDE : Disjoint P.right.rims P.left.slabs :=
    C.disjoint_slabs.symm.mono_left P.right.rims_subset_slabs
  obtain ⟨D', Φ, hR, hj⟩ := exists_lift_bands (f₀ := fun _ => -1) (k := fun x => -C.g₁ x)
    o hl.contMDiff.neg (regular_neg hl.regular) hneg C.isCut_left (fun _ => rfl) contMDiff_const
    (fun x hx => by norm_num at hx) (fun x hx => by norm_num at hx)
    (D := P.right) (fun x _ => (by norm_num : (-1 : ℝ) < 0)) hDE ![c₀]
    (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun i => by
      rw [Subsingleton.elim i 0]
      exact hc₀n)
  obtain ⟨j, hjr⟩ := hj 0
  obtain ⟨r, -, hrc, hrn⟩ := D'.exists_rimBand j
  have hΦ := hR.isLevelMove
  have hΦ0 : ∀ x, -C.g₁ x = 0 → -C.g₁ (Φ x) = 0 := fun x hx => (hΦ.apply_eq x).trans hx
  have hrΦ : r.core = (c₀.map (h' := fun x => -C.g₁ x) Φ hΦ0).core := by
    rw [hrc, hjr, Band.core_map]
    rfl
  have hrL : Disjoint r.core P.left.slabs :=
    hrc ▸ hR.rims_disjoint.mono_left (subset_iUnion D'.rim j)
  have hre : r.IsEssential := r.isEssential_iff.2 fun hn => by
    obtain ⟨F, hF, hFA, hFr⟩ := hn
    obtain ⟨F', hF', hF'A, hF'F⟩ := P.left.exists_disc_zeros hF
      (hFA.mono_right fun x hx => Or.inl (neg_eq_zero.1 hx))
      fun z hz => by
        rw [hFr (mem_sphere_zero_iff_norm.2 hz)]
        exact disjoint_left.1 hrL (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hz))
    have hr0 : r.IsNullIn {x | -C.g₁ x = 0} := by
      refine ⟨F', hF', fun z hz => ?_, fun z hz =>
        (hF'F z (mem_sphere_zero_iff_norm.1 hz)).trans (hFr hz)⟩
      have : F' z ∈ {x | C.g₁ x = 0} := C.isCut_left.zeros_eq ▸ hF'A hz
      exact neg_eq_zero.2 this
    exact c₀.isEssential_iff.1 hc₀e ((hΦ.isNullIn_map_iff c₀
      (b := c₀.map (h' := fun x => -C.g₁ x) Φ hΦ0)
      (fun _ _ => rfl) Subset.rfl).2 (hr0.of_core_eq hrΦ.symm))
  have hrside : r.IsNullIn (lower (fun _ => (-1 : ℝ)) fun x => -h x) :=
    hrn.mono fun x hx => ⟨by norm_num, D'.disc_subset_nonneg j hx⟩
  obtain ⟨D'', -, hr'', -, -, hlt'', -⟩ := (DiscSystem.empty fun x => -h x).exists_cons_band
    hl.contMDiff.neg (regular_neg hl.regular) (f₀ := fun _ => -1) contMDiff_const
    (fun x hx => by norm_num at hx) (fun x hx => by norm_num at hx)
    (by simp [DiscSystem.slabs_empty])
    (DiscSystem.isCut_empty hl.contMDiff.neg (regular_neg hl.regular)) r
    (by simp [DiscSystem.slabs_empty]) hrside
  have hlt₂ : D''.weight < (DiscSystem.empty h).weight :=
    DiscSystem.weight_empty_neg (h := h) ▸ hlt'' fun hd => r.isEssential_iff.1 hre
      (r.isNullIn_of_boundsDiscIn (DiscSystem.zeros_empty (fun x => -h x) ▸ hd))
  rw [DiscSystem.rims_empty, empty_union] at hr''
  -- the first band is pushed off the slabs, keeping that rim
  set b₁ := b₀.map (h' := fun x => -C.g₁ x) Φ hΦ0
  have hb₁r : Disjoint b₁.core r.core := by
    rw [hrΦ, Band.core_map, Band.core_map]
    exact disjoint_image_of_injective Φ.injective hdis₀
  obtain ⟨Ψ, hΨ, hΨoff⟩ := exists_pushOff (h := fun x => -h x) hneg C.isCut_left (fun _ => rfl)
    D'' (hr'' ▸ hrL) b₁ (hr'' ▸ hb₁r)
  set b₂ := b₁.map (h' := fun x => -C.g₁ x) Ψ fun x hx => (hΨ.apply_eq x).trans hx
  have hb₂c : b₂.core = Ψ '' b₁.core := Band.core_map _ _ _
  have hb₂r : Disjoint b₂.core r.core := by
    rw [hb₂c, disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ hyr
    have hfix : Ψ (Ψ y) = Ψ y := hΨ.eq_self fun hn =>
      hn (iUnion_mono D''.rim_subset_disc (show Ψ y ∈ D''.rims from hr''.ge hyr))
    rw [Ψ.injective hfix] at hyr
    exact disjoint_left.1 hb₁r hy hyr
  obtain ⟨bh, hbh⟩ := exists_band_off (h' := h) (isClosed_iUnion_of_finite P.left.isClosed_slab)
    (fun x hx h0 => (C.isCut_left.eq_zero_iff x hx).1 (neg_eq_zero.1 h0)) b₂ (hb₂c ▸ hΨoff)
  have hbhc : bh.core = b₂.core := Band.core_congr bh b₂ hbh
  have hA : {x | -C.g₁ x = 0} ⊆ lower f₀ C.g₁ := fun x (hx : -C.g₁ x = 0) =>
    ⟨le_of_not_gt fun hlt => (C.pos_of_nonneg hl hlt.le).1.ne' (neg_eq_zero.1 hx),
      (neg_eq_zero.1 hx).ge⟩
  have hiff : ∀ A : Set N, {x | -C.g₁ x = 0} ⊆ A → (b₀.IsNullIn A ↔ b₂.IsNullIn A) :=
    fun A hA => (hΦ.isNullIn_map_iff b₀ (b := b₁) (fun _ _ => rfl) hA).trans
      (hΨ.isNullIn_map_iff b₁ (b := b₂) (fun _ _ => rfl) hA)
  obtain ⟨D₁, hD₁, hr₁, -, -, hlt₁, -⟩ := P.left.exists_cons_band hl.contMDiff hl.regular
    hl.contMDiff₀ hl.regular₀ hl.pos_of_nonneg₀ P.left_subset C.isCut_left bh
    (hbhc ▸ hb₂c ▸ hΨoff) (SpansIn.congr ((hiff _ hA).1 hb₀n) hbh.symm)
  have hless : D₁.weight < P.left.weight := hlt₁ fun hd => by
    have h1 : bh.IsNullIn P.left.zeros := bh.isNullIn_of_boundsDiscIn hd
    refine b₀.isEssential_iff.1 hb₀e ((hiff _ Subset.rfl).2 (SpansIn.congr (h1.mono ?_) hbh))
    rw [← C.isCut_left.zeros_eq]
    exact fun x (hx : C.g₁ x = 0) => neg_eq_zero.2 hx
  refine hless.not_ge (hP ⟨D₁, D'', hD₁, ?_, hless.trans P.left_lt, hlt₂⟩).1
  rw [hr₁, hr'', hbhc]
  exact disjoint_union_left.2 ⟨hrL.symm.mono_left P.left.rims_subset_slabs, hb₂r⟩

/-- Compressing bands of the first cut on both of its sides give bands compressing both parts of
the piece between the first boundary and both cuts. -/
theorem exists_bands_collar (a₁ : Band C.g₁) (ha : a₁.IsEssential)
    (han : a₁.IsNullIn (lower f₀ C.g₁)) (e₁ : Band C.g₁) (he : e₁.IsEssential)
    (hen : e₁.IsNullIn P.right.discs) :
    (∃ a : Band fun x => -Ca.fn x, a.IsEssential ∧
      a.IsNullIn (lower f₀ fun x => -Ca.fn x)) ∧
    ∃ e : Band fun x => -Ca.fn x, e.IsEssential ∧
      e.IsNullIn (upper (fun x => -Ca.fn x) C.g) := by
  have hk : Continuous fun x => -C.g₁ x := C.isCut_left.contMDiff.continuous.neg
  obtain ⟨a₀, ha₀, hae⟩ := a₁.exists_congr_zeros (h' := fun x => -C.g₁ x)
    fun x => neg_eq_zero.symm
  obtain ⟨e₀, he₀, hee⟩ := e₁.exists_congr_zeros (h' := fun x => -C.g₁ x)
    fun x => neg_eq_zero.symm
  obtain ⟨a, hal⟩ := Ca.exists_lowers a₀
  obtain ⟨e, hel⟩ := Ca.exists_lowers e₀
  obtain ⟨a', ha', hae'⟩ := a.exists_congr_zeros (h' := fun x => -Ca.fn x)
    fun x => neg_eq_zero.symm
  obtain ⟨e', he', hee'⟩ := e.exists_congr_zeros (h' := fun x => -Ca.fn x)
    fun x => neg_eq_zero.symm
  refine ⟨⟨a', hae'.1 ((Ca.isEssential_iff hk hal).1 (hae.1 ha)), ?_⟩,
    e', hee'.1 ((Ca.isEssential_iff hk hel).1 (hee.1 he)), ?_⟩
  · rw [lower_fun_neg]
    refine SpansIn.congr ?_ ha'.symm
    show a.IsNullIn (upper Ca.fn fun x => -f₀ x)
    rw [Ca.isNullIn_upper_iff hal, upper_neg]
    exact SpansIn.congr han ha₀.symm
  · rw [upper_fun_neg]
    refine SpansIn.congr ?_ he'.symm
    show e.IsNullIn (lower (fun x => -C.g x) Ca.fn)
    rw [Ca.isNullIn_lower_iff hel, C.right'_discs]
    exact SpansIn.mono (SpansIn.congr hen he₀.symm) subset_union_right

/-- With compressing bands on both sides of the first cut, the first boundary and both cuts inject
in the piece between them. -/
theorem injectsIn_body_cut (o : Manifold.Orientation (𝓡 3) N) (hl : IsLayer f₀ h fun _ => 1)
    (hP : P.IsMinimal) (h0 : InjectsIn f₀ (lower f₀ h)) (a₁ : Band C.g₁) (ha : a₁.IsEssential)
    (han : a₁.IsNullIn (lower f₀ C.g₁)) (e₁ : Band C.g₁) (he : e₁.IsEssential)
    (hen : e₁.IsNullIn P.right.discs) :
    InjectsIn f₀ (body f₀ C.g) ∧ InjectsIn C.g (body f₀ C.g) := by
  obtain ⟨Ca⟩ := C.nonempty_collarRight hl
  have hlA := C.isLayer_collar Ca
  have hsi := C.not_hasPair_collar Ca o hl hP
  obtain ⟨⟨a, hae, haA⟩, e, hee, heB⟩ := C.exists_bands_collar Ca a₁ ha han e₁ he hen
  refine ⟨injectsIn_body hlA hsi ⟨a, hae, haA⟩ ⟨e, hee, heB⟩ (h0.mono fun x hx => ⟨hx.1, ?_⟩), ?_⟩
  · have : 0 ≤ -(-C.g₁ x + Ca.ε) := hx.2
    exact C.isCut_left.nonneg_of_nonneg (by linarith [Ca.pos])
  · obtain ⟨a₂, ha₂, hae₂⟩ := a.exists_congr_zeros (h' := Ca.fn) fun x => neg_eq_zero
    obtain ⟨e₂, he₂, hee₂⟩ := e.exists_congr_zeros (h' := Ca.fn) fun x => neg_eq_zero
    have heL : e₂.IsNullIn (lower (fun x => -C.g x) Ca.fn) := by
      rw [← upper_fun_neg]
      exact SpansIn.congr heB he₂.symm
    have haU : a₂.IsNullIn (upper Ca.fn fun x => -f₀ x) := by
      rw [← lower_fun_neg]
      exact SpansIn.congr haA ha₂.symm
    have := injectsIn_body Ca.isLayer (fun hp => hsi (HasPair.of_neg ?_))
      ⟨e₂, hee₂.1 hee, heL⟩ ⟨a₂, hae₂.1 hae, haU⟩ Ca.injectsIn
    · rwa [injectsIn_neg_iff, body_neg] at this
    · simpa only [neg_neg, Collar.fn] using hp

end PairCut

end WaldhausenSphere
