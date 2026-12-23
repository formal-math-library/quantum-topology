/-
A closed three-manifold in which the exterior of a knot with tunnels is a handlebody is orientable.
-/
import Canon.Lemmas.Checks.Proofs.NeighbourhoodExterior
import Canon.Lemmas.Checks.Proofs.SmoothTunnels
import Canon.Lemmas.Checks.Spine.Tunnels
import Canon.Lemmas.Jordan.Eilenberg
import Canon.Lemmas.Knot.CarrierComponents
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Manifold.ComplementImage
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.LocalDiffeomorphCodRestrict
import Canon.Lemmas.Manifold.Orientation.OnSets

/-!
# Orientability from a handlebody as exterior

Handlebodies are orientable, and a knot with tunnels is too thin to make a three-manifold
non-orientable.  So a closed three-manifold is orientable if the exterior of a regular neighbourhood
of a knot with tunnels is a handlebody.

## Main results

* `Checks.Tunnels.IsArcSystem.nonempty_orientation`: the statement for smooth arcs and smooth
  regular neighbourhoods.
* `Checks.Tunnels.nonempty_orientation_of_isTunnelNeighbourhood`: the statement for the regular
  neighbourhoods in the definition of the tunnel number.
-/

open Filter Function Supplements Manifold Manifold3 Set Topology
open scoped ContDiff Manifold

namespace Checks.Tunnels

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {X N V : Set M} {g : ℕ}

/-- A handlebody in a three-manifold has a map to three-space which is a local diffeomorphism at its
points. -/
theorem exists_isLocalDiffeomorphAt_of_isSmoothHandlebody (h : IsSmoothHandlebody g V) :
    ∃ q : M → EuclideanSpace ℝ (Fin 3), ∀ x ∈ V, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ q x := by
  obtain ⟨f, hf, hinj, rfl⟩ := h
  obtain ⟨t, ht, hti⟩ := hinj.exists_mem_nhdsSet (isCompact_smoothHandlebody g)
    (fun y hy => (hf ⟨y, hy⟩).contMDiffAt.continuousAt) fun y hy => (hf ⟨y, hy⟩).exists_injOn
  refine ⟨invFunOn f (interior t), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact isLocalDiffeomorphAt_invFunOn isOpen_interior (hti.mono interior_subset)
    (subset_interior_iff_mem_nhdsSet.2 ht hy) (hf ⟨y, hy⟩)

/-- The exterior of the set itself is orientable. -/
theorem exists_orientsOn_compl [CompactSpace M] (hN : IsSmoothRegularNeighbourhood 3 X N)
    (hg : IsSmoothHandlebody g (closure Nᶜ)) : ∃ f, OrientsOn (𝓡 3) f Xᶜ := by
  obtain ⟨-, r, ε, hε, hr, hr0, hrX, rfl, hreg⟩ := hN
  have hreg' : ∀ x, 0 < r x → r x ≤ ε → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) r x ≠ 0 := fun x h0 hx =>
    hreg x hx fun h => h0.ne' ((hrX x).2 h)
  rw [closure_compl_sublevel hr.continuous fun x hx => hreg' x (hx ▸ hε) hx.le] at hg
  obtain ⟨q, hq⟩ := exists_isLocalDiffeomorphAt_of_isSmoothHandlebody hg
  have hΦ : ∀ a ∈ Ioc 0 ε, ∃ Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, ∀ x, ε ≤ r (Φ x) ↔ a ≤ r x := fun a ha => by
    obtain ⟨Φ, -, he, hl, -⟩ := exists_isotopicThrough_of_regular_band hr ha.2
      fun x hx => hreg' x (ha.1.trans_le hx.1) hx.2
    refine ⟨Φ, fun x => ?_⟩
    rw [← not_lt, ← not_lt, lt_iff_le_and_ne, lt_iff_le_and_ne, Ne, he, hl]
  have hc : IsConnected {x | ε ≤ r x} := by
    obtain ⟨f, hf, -, hfr⟩ := hg
    rw [← hfr]
    exact (isPathConnected_smoothHandlebody g).isConnected.image f fun y hy =>
      (hf ⟨y, hy⟩).contMDiffAt.continuousAt.continuousWithinAt
  obtain ⟨p, hp⟩ := hc.nonempty
  set a : ℕ → ℝ := fun n => ε / (n + 2)
  have ha : ∀ n, a n ∈ Ioo 0 ε := fun n =>
    ⟨by positivity, div_lt_self hε (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hU : Xᶜ = ⋃ n, {x | a n < r x} := by
    ext x
    rw [mem_compl_iff, ← hrX, mem_iUnion]
    refine ⟨fun h => ?_, fun ⟨n, hn⟩ => ((ha n).1.trans hn).ne'⟩
    have h0 : 0 < r x := (hr0 x).lt_of_ne' h
    obtain ⟨n, hn⟩ := exists_nat_gt (ε / r x)
    rw [div_lt_iff₀ h0] at hn
    refine ⟨n, (div_lt_iff₀ (by positivity : (0 : ℝ) < n + 2)).2 ?_⟩
    linarith
  rw [hU]
  refine exists_orientsOn_iUnion (fun n => isOpen_lt continuous_const hr.continuous)
    (fun m n hmn x (hx : a m < r x) => lt_of_le_of_lt ?_ hx) (fun n => ?_) fun n => ?_
  · exact div_le_div_of_nonneg_left hε.le (by positivity) (by
      have : (m : ℝ) ≤ n := by exact_mod_cast hmn
      linarith)
  · refine isPreconnected_of_forall p fun y (hy : a n < r y) => ?_
    obtain ⟨Φ, hΦ⟩ := hΦ (min (r y) ε) ⟨lt_min ((ha n).1.trans hy) hε, min_le_right _ _⟩
    refine ⟨{x | min (r y) ε ≤ r x}, fun x hx => (lt_min hy (ha n).2).trans_le hx,
      show min (r y) ε ≤ r p from (min_le_right _ _).trans hp,
      show min (r y) ε ≤ r y from min_le_left _ _, ?_⟩
    rw [show {x | min (r y) ε ≤ r x} = Φ.symm '' {x | ε ≤ r x} by
      rw [Φ.symm.image_eq_preimage_symm]
      ext x
      exact (hΦ x).symm]
    exact hc.isPreconnected.image _ Φ.symm.continuous.continuousOn
  · obtain ⟨Φ, hΦ⟩ := hΦ (a n) ⟨(ha n).1, (ha n).2.le⟩
    exact exists_orientsOn_of_isLocalDiffeomorphAt (Orientation.euclidean 3) (q := q ∘ Φ)
      (isOpen_lt continuous_const hr.continuous) fun x hx =>
        (Φ.isLocalDiffeomorph x).comp _ _ (hq _ ((hΦ x).2 (le_of_lt hx)))

variable {K : Knot.Link (𝓡 3) M 1} {t : ℕ} {τ : Fin t → ℝ → M}

/-- A knot with smooth arcs does not disconnect open sets. -/
theorem IsArcSystem.isPreconnected_sdiff_graph (h : IsArcSystem K τ) (hV : IsOpen V)
    (hVc : IsPreconnected V) (hne : V.Nonempty) :
    IsPreconnected (V \ Spine.graph K τ) ∧ (V \ Spine.graph K τ).Nonempty := by
  have key : ∀ {W G : Set M} {c : ℝ → M}, IsOpen W → IsPreconnected W → W.Nonempty → IsClosed G →
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c → G ⊆ range c →
        IsOpen (W \ G) ∧ IsPreconnected (W \ G) ∧ (W \ G).Nonempty :=
    fun {W G c} hW hWc hWn hG hc hGc => by
      obtain ⟨h1, h2⟩ := isPreconnected_sdiff_of_image (I := 𝓡 3) (J := 𝓘(ℝ, ℝ)) (by simp) hW hWc
        (fun _ _ => BoundarylessManifold.isInteriorPoint) (hc.of_le (by simp))
        (inter_subset_left.trans hGc)
      exact ⟨hW.sdiff hG, h1, h2 hWn⟩
  choose σ hσ hστ using fun i =>
    Published2.Links.SkeinCategory.exists_contMDiff_eqOn_Icc (h.contMDiffOn i)
  have h1 : ∀ S : Finset (Fin t), IsOpen (V \ (range (K 0) ∪ ⋃ i ∈ S, τ i '' Icc 0 1)) ∧
      IsPreconnected (V \ (range (K 0) ∪ ⋃ i ∈ S, τ i '' Icc 0 1)) ∧
        (V \ (range (K 0) ∪ ⋃ i ∈ S, τ i '' Icc 0 1)).Nonempty := fun S => by
    induction S using Finset.induction_on with
    | empty => simpa using key hV hVc hne (K.isCompact_range 0).isClosed (K.contMDiff' 0) subset_rfl
    | insert i S hi ih =>
      rw [Finset.set_biUnion_insert, union_left_comm, union_comm, ← sdiff_sdiff]
      refine key ih.1 ih.2.1 ih.2.2 (isCompact_Icc.image_of_continuousOn
        (h.contMDiffOn i).continuousOn).isClosed (hσ i) ?_
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨s, hστ i hs⟩
  have h2 := h1 Finset.univ
  simp only [Finset.mem_univ, iUnion_true] at h2
  exact h2.2

/-- **Orientability.**  A closed three-manifold is orientable if the exterior of a regular
neighbourhood of a knot with smooth arcs attached to it is a handlebody. -/
theorem IsArcSystem.nonempty_orientation [CompactSpace M] (h : IsArcSystem K τ)
    (hN : IsSmoothRegularNeighbourhood 3 (Spine.graph K τ) N)
    (hg : IsSmoothHandlebody g (closure Nᶜ)) : Nonempty (Orientation (𝓡 3) M) := by
  obtain ⟨f, hf⟩ := exists_orientsOn_compl hN hg
  have hcl : IsClosed (Spine.graph K τ) := (K.isCompact_range 0).isClosed.union
    (isClosed_iUnion_of_finite fun i => (isCompact_Icc.image_of_continuousOn
      (h.contMDiffOn i).continuousOn).isClosed)
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  refine hf.nonempty_orientation hcl.isOpen_compl fun x U hU => ?_
  have hx : x ∈ interior U := mem_interior_iff_mem_nhds.2 hU
  refine ⟨connectedComponentIn (interior U) x, isOpen_interior.connectedComponentIn,
    mem_connectedComponentIn hx, (connectedComponentIn_subset _ _).trans interior_subset, ?_⟩
  exact h.isPreconnected_sdiff_graph isOpen_interior.connectedComponentIn
    isPreconnected_connectedComponentIn ⟨x, mem_connectedComponentIn hx⟩

/-- The part of three-space outside the standard tunnel is connected. -/
theorem isPreconnected_compl_tunnelModel : IsPreconnected tunnelModelᶜ := by
  have hmem : ∀ q : EuclideanSpace ℝ (Fin 3), q ∈ tunnelModelᶜ ↔
      q 2 ^ 2 + 2 * (1 - Real.smoothTransition (q 0 ^ 2 + q 1 ^ 2)) < 1 := fun q => by
    rw [mem_compl_iff, tunnelModel, mem_ofPred_eq, not_le]
  -- the part outside the cylinder
  set A : Set (EuclideanSpace ℝ (Fin 3)) :=
    (fun p : ℂ × ℝ => !₂[p.1.re, p.1.im, p.2]) '' ((Metric.closedBall 0 1)ᶜ ×ˢ Ioo (-1) 1)
  have hA : IsPreconnected A := ((Jordan.isPreconnected_compl_closedBall 0 1).prod
    isPreconnected_Ioo).image _ (by fun_prop)
  have hA' : ∀ q : EuclideanSpace ℝ (Fin 3), 1 < q 0 ^ 2 + q 1 ^ 2 → q 2 ∈ Ioo (-1) 1 → q ∈ A :=
    fun q h0 h1 => ⟨(⟨q 0, q 1⟩, q 2), ⟨fun h => by
      rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
        Complex.normSq_mk] at h
      nlinarith, h1⟩, by ext i; fin_cases i <;> rfl⟩
  have hAm : A ⊆ tunnelModelᶜ := by
    rintro _ ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, ← one_lt_sq_iff₀ (norm_nonneg _),
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hw
    rw [hmem]
    simp only [Matrix.cons_val]
    rw [Real.smoothTransition.one_of_one_le (by nlinarith)]
    nlinarith [hz.1, hz.2]
  refine isPreconnected_of_forall !₂[2, 0, 0] fun q hq => ?_
  have hq' := (hmem q).1 hq
  have hρ : 0 < q 0 ^ 2 + q 1 ^ 2 := by
    by_contra h
    rw [Real.smoothTransition.zero_of_nonpos (not_lt.1 h)] at hq'
    nlinarith [sq_nonneg (q 2)]
  set ray : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => !₂[s * q 0, s * q 1, q 2]
  have hray : ray '' Ici 1 ⊆ tunnelModelᶜ := by
    rintro _ ⟨s, hs, rfl⟩
    rw [hmem]
    have h1 : q 0 ^ 2 + q 1 ^ 2 ≤ (s * q 0) ^ 2 + (s * q 1) ^ 2 := by
      have h2 : 1 ≤ s ^ 2 := one_le_pow₀ hs
      nlinarith
    have h2 := Real.smoothTransition.monotone h1
    simp only [ray, Matrix.cons_val]
    linarith
  refine ⟨ray '' Ici 1 ∪ A, union_subset hray hAm, .inr (hA' _ (by norm_num) (by simp)),
    .inl ⟨1, self_mem_Ici, by ext i; fin_cases i <;> simp [ray]⟩, IsPreconnected.union
      (ray (1 + 1 / (q 0 ^ 2 + q 1 ^ 2))) (mem_image_of_mem ray ?_) (hA' _ ?_ ?_)
      (isPreconnected_Ici.image _ (by fun_prop)) hA⟩
  · exact mem_Ici.2 (by linarith [one_div_pos.2 hρ])
  · have h1 : 1 / (q 0 ^ 2 + q 1 ^ 2) * (q 0 ^ 2 + q 1 ^ 2) = 1 := div_mul_cancel₀ 1 hρ.ne'
    have h2 := one_div_pos.2 hρ
    simp only [ray, Matrix.cons_val]
    generalize 1 / (q 0 ^ 2 + q 1 ^ 2) = k at h1 h2 ⊢
    nlinarith
  · have h1 := Real.smoothTransition.le_one (q 0 ^ 2 + q 1 ^ 2)
    exact abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (show q 2 ^ 2 < 1 by linarith))

omit [T2Space M] in
/-- An open tube is orientable. -/
theorem exists_orientsOn_range (T : Knot.Tube K) :
    IsOpen (range (T 0)) ∧ ∃ f, OrientsOn (𝓡 3) f (range (T 0)) := by
  have hT : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T 0) := T.isLocalDiffeomorphAt_self 0
  refine ⟨hT.isOpen_range, ?_⟩
  set U : TopologicalSpace.Opens M := ⟨range (T 0), hT.isOpen_range⟩
  have hq := isLocalDiffeomorph_codRestrict_opens hT U mem_range_self
  set w := Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) (Module.finBasis ℝ (ℝ × ℂ)).orientation
  have htr : ∀ x y, T 0 x = T 0 y → ∃ φ : ℝ × ℂ → ℝ × ℂ, φ x = y ∧ (∀ z, T 0 (φ z) = T 0 z) ∧
      MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) φ x ∧ w.PreservesAt w φ x := fun x y hxy => by
    obtain ⟨-, h2, k, hk⟩ := T.injective hxy
    refine ⟨fun z => z + (y - x), add_sub_cancel x y, fun z => ?_, ?_, ?_⟩
    · have h3 : z + (y - x) = (z.1 + ((-k : ℤ) : ℝ) * (2 * Real.pi), z.2) := by
        refine Prod.ext ?_ (by simp [h2])
        push_cast
        show z.1 + (y.1 - x.1) = _
        linarith
      exact (congrArg (T 0) h3).trans (T.apply_add_int_mul 0 _ _ _)
    · exact (differentiableAt_id.add_const _).mdifferentiableAt
    · have h4 : CarriesOrientation (E := ℝ × ℂ) (E' := ℝ × ℂ) (w.toFun x)
          (w.toFun (x + (y - x))) (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (fun z => z + (y - x)) x) := by
        rw [mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id]
        exact CarriesOrientation.id _
      exact h4
  obtain ⟨o, -, -⟩ := Orientation.existsUnique_preserves_of_isLocalDiffeomorph (by simp) w hq
    (fun ⟨_, p, hp⟩ => ⟨p, Subtype.ext hp⟩) fun x y hxy => by
      obtain ⟨φ, h1, h2, h3⟩ := htr x y (Subtype.ext_iff.1 hxy)
      exact ⟨φ, h1, Eventually.of_forall fun z => Subtype.ext (h2 z), h3⟩
  exact exists_orientsOn U o

/-- **Orientability**, for the regular neighbourhoods in the definition of the tunnel number. -/
theorem nonempty_orientation_of_isTunnelNeighbourhood (h : K.IsTunnelNeighbourhood τ N)
    (hg : IsSmoothHandlebody g (closure Nᶜ)) : Nonempty (Orientation (𝓡 3) M) := by
  obtain ⟨-, -, T, φ, hφ, hdis, hpre, -, rfl⟩ := h
  have hmem : ∀ i q, φ i q ∈ T.closedTube ↔ 1 ≤ |q 2| := fun i q => Set.ext_iff.1 (hpre i) q
  have hφc : ∀ i, Continuous (φ i) := fun i => (hφ i).1.contMDiff.continuous
  have hN : IsClosed (T.closedTube ∪ ⋃ i, φ i '' tunnelModel) := by
    have h1 : T.closedTube ∪ ⋃ i, φ i '' tunnelModel =
        T.closedTube ∪ ⋃ i, φ i '' Spine.tunnelCore := by
      refine Subset.antisymm (union_subset subset_union_left (iUnion_subset fun i => ?_))
        (union_subset_union_right _ (iUnion_mono fun i => image_mono fun q hq => hq.1))
      rintro _ ⟨q, hq, rfl⟩
      rcases le_or_gt 1 |q 2| with h1 | h1
      · exact .inl ((hmem i q).2 h1)
      · exact .inr (mem_iUnion.2 ⟨i, mem_image_of_mem _
          ((Spine.mem_tunnelCore hq h1.le).resolve_left h1.not_ge)⟩)
    rw [h1]
    exact T.isCompact_closedTube.isClosed.union (isClosed_iUnion_of_finite fun i =>
      (Spine.isCompact_tunnelCore.image (hφc i)).isClosed)
  -- the exterior
  obtain ⟨q, hq⟩ := exists_isLocalDiffeomorphAt_of_isSmoothHandlebody hg
  obtain ⟨f, hf⟩ := exists_orientsOn_of_isLocalDiffeomorphAt (Orientation.euclidean 3)
    hN.isOpen_compl fun x hx => hq x (subset_closure hx)
  -- the tunnels
  set B : Fin t → Set M := fun i => φ i '' {q | |q 2| < 1}
  have hslab : IsOpen {q : EuclideanSpace ℝ (Fin 3) | |q 2| < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have hB : ∀ i, IsOpen (B i) := fun i => (hφ i).1.isOpenMap _ hslab
  have hBo : ∀ i, ∃ f, OrientsOn (𝓡 3) f (B i) := fun i =>
    exists_orientsOn_of_isLocalDiffeomorphAt (Orientation.euclidean 3) (q := invFunOn (φ i) univ)
      (hB i) (by
        rintro _ ⟨q, -, rfl⟩
        exact isLocalDiffeomorphAt_invFunOn isOpen_univ (hφ i).2.injOn (mem_univ q) ((hφ i).1 q))
  have hrange : ∀ {i j p q}, φ i p = φ j q → i = j := fun {i j p q} h => by
    by_contra hij
    exact disjoint_left.1 (hdis hij) (mem_range_self p) (h ▸ mem_range_self q)
  have hslab' : ∀ q : EuclideanSpace ℝ (Fin 3), 1 ≤ |q 2| → q ∈ tunnelModel := fun q h => by
    have h1 := (one_le_sq_iff_one_le_abs _).2 h
    have h2 := Real.smoothTransition.le_one (q 0 ^ 2 + q 1 ^ 2)
    show 1 ≤ q 2 ^ 2 + 2 * (1 - Real.smoothTransition (q 0 ^ 2 + q 1 ^ 2))
    linarith
  have key : ∀ S : Finset (Fin t), ∃ f, OrientsOn (𝓡 3) f
      ((T.closedTube ∪ ⋃ i, φ i '' tunnelModel)ᶜ ∪ ⋃ i ∈ S, B i) := fun S => by
    induction S using Finset.induction_on with
    | empty => exact ⟨f, by simpa using hf⟩
    | insert k S hk ih =>
      obtain ⟨f, hf⟩ := ih
      obtain ⟨f', hf'⟩ := hBo k
      have hc : ((T.closedTube ∪ ⋃ i, φ i '' tunnelModel)ᶜ ∪ ⋃ i ∈ S, B i) ∩ B k =
          φ k '' tunnelModelᶜ := by
        ext x
        constructor
        · rintro ⟨h1 | h1, q, hq, rfl⟩
          · exact ⟨q, fun h2 => h1 (.inr (mem_iUnion.2 ⟨k, mem_image_of_mem _ h2⟩)), rfl⟩
          · obtain ⟨i, hi, q', -, h2⟩ := mem_iUnion₂.1 h1
            exact absurd (hrange h2) (ne_of_mem_of_not_mem hi hk)
        · rintro ⟨q, hq, rfl⟩
          have h1 : |q 2| < 1 := not_le.1 fun h => hq (hslab' q h)
          refine ⟨.inl fun h2 => ?_, mem_image_of_mem _ h1⟩
          rcases h2 with h2 | h2
          · exact h1.not_ge ((hmem k q).1 h2)
          · obtain ⟨i, q', hq', h3⟩ := mem_iUnion.1 h2
            obtain rfl := hrange h3
            exact hq ((hφ i).2 h3 ▸ hq')
      obtain ⟨f'', hf'', -⟩ := exists_orientsOn_union (hN.isOpen_compl.union
        (isOpen_biUnion fun i _ => hB i)) (hB k)
        (hc ▸ isPreconnected_compl_tunnelModel.image _ (hφc k).continuousOn) hf hf'
      rw [Finset.set_biUnion_insert, union_left_comm, union_comm]
      exact ⟨f'', hf''⟩
  -- the tube
  obtain ⟨f₁, hf₁⟩ := key Finset.univ
  obtain ⟨hT, f₂, hf₂⟩ := exists_orientsOn_range T
  have hcompl : (T.closedTube ∪ ⋃ i, φ i '' tunnelModel)ᶜ ∪ ⋃ i ∈ Finset.univ, B i =
      T.closedTubeᶜ := by
    ext x
    constructor
    · rintro (h1 | h1) h2
      · exact h1 (.inl h2)
      · obtain ⟨i, -, q, hq, rfl⟩ := mem_iUnion₂.1 h1
        exact (not_le.2 hq) ((hmem i q).1 h2)
    · intro h1
      by_cases h2 : x ∈ ⋃ i, φ i '' tunnelModel
      · obtain ⟨i, q, -, rfl⟩ := mem_iUnion.1 h2
        exact .inr (mem_iUnion₂.2 ⟨i, Finset.mem_univ i, q, not_le.1 fun h => h1 ((hmem i q).2 h),
          rfl⟩)
      · exact .inl fun h3 => h3.elim h1 h2
  rw [hcompl] at hf₁
  have hc : T.closedTubeᶜ ∩ range (T 0) =
      T 0 '' (univ ×ˢ (Metric.closedBall (0 : ℂ) 1)ᶜ) := by
    ext x
    constructor
    · rintro ⟨hx, ⟨s, w⟩, rfl⟩
      exact ⟨(s, w), ⟨mem_univ s, fun h => hx (T.apply_mem_closedTube_iff.2
        (mem_closedBall_zero_iff.1 h))⟩, rfl⟩
    · rintro ⟨⟨s, w⟩, ⟨-, hw⟩, rfl⟩
      exact ⟨fun h => hw (mem_closedBall_zero_iff.2 (T.apply_mem_closedTube_iff.1 h)),
        mem_range_self _⟩
  obtain ⟨f₃, hf₃, -⟩ := exists_orientsOn_union T.isCompact_closedTube.isClosed.isOpen_compl hT
    (hc ▸ (isPreconnected_univ.prod (Jordan.isPreconnected_compl_closedBall 0 1)).image _
      (T.contMDiff_self 0).continuous.continuousOn) hf₁ hf₂
  refine ⟨⟨f₃, fun x => hf₃ x ?_⟩⟩
  by_cases hx : x ∈ T.closedTube
  · obtain ⟨k, p, -, hp⟩ := mem_iUnion.1 hx
    exact .inr ⟨p, by rw [← hp, Subsingleton.elim k 0]⟩
  · exact .inl hx

end Checks.Tunnels
