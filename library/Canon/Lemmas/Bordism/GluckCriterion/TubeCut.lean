/-
Cuts of domains along the boundaries of embedded tubes.
-/
import Canon.Lemmas.Bordism.GluckCriterion.DomainCut
import Canon.Lemmas.Bordism.PuncturedSphereDisc

/-!
# Cuts along tubes

A tube is an embedding of a model `A` with a radial function `r` and a collar of the level
`r = 1`.  It gives a bicollared level of the ambient manifold, so a domain is cut along the
boundary of the tube into a domain of the model and a domain outside the tube.

## Main definitions

* `BordismB.IsTubeLevel o β g`: the function `g` has the bicollar `β` about its zero level.
* `BordismB.IsRadialCollar oA r c`: `c` is a collar of the level `r = 1` of a model.
* `BordismB.tubeLevel F r`: the function `r - 1` cut off at `1`, extended from the tube by `1`.

## Main results

* `BordismB.isTubeLevel_tubeLevel`: a tube gives a level.
* `BordismB.IsTubeLevel.add`: two levels of disjoint supports give a level.
* `BordismB.IsDomain.exists_cut_tube`: a domain is cut along the boundary of a tube.
-/

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ} {M N L L' : ClosedOrientedManifold m} {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] {o : Manifold.Orientation I X}
  {EA : Type} [NormedAddCommGroup EA] [NormedSpace ℝ EA] {HA : Type} [TopologicalSpace HA]
  {J : ModelWithCorners ℝ EA HA} {A : Type} [TopologicalSpace A] [ChartedSpace HA A]
  [IsManifold J 1 A] {oA : Manifold.Orientation J A}

/-- The function `g` is continuous and `β` is an oriented bicollar of its zero level on which
`g` is the first coordinate, filling `|g| < 1 / 2`. -/
structure IsTubeLevel (o : Manifold.Orientation I X) (β : ℝ × L.carrier → X) (g : X → ℝ) :
    Prop where
  continuous : Continuous g
  smooth : ∀ p : ℝ × L.carrier, |p.1| < 1 / 2 →
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) I ∞ β p
  injOn : InjOn β {p | |p.1| < 1 / 2}
  preserves : ∀ p : ℝ × L.carrier, |p.1| < 1 / 2 →
    (Manifold.lineOrientation.prod L.orientation).PreservesAt o β p
  eq : ∀ p : ℝ × L.carrier, |p.1| < 1 / 2 → g (β p) = p.1
  cover : ∀ x, |g x| < 1 / 2 → x ∈ β '' {p | |p.1| < 1 / 2}

/-- The collar `c` of the level `r = 1` of the model `A` is oriented and fills `|r - 1| < 1 / 2`,
and the sublevel `r ≤ 2` is compact. -/
structure IsRadialCollar (oA : Manifold.Orientation J A) (r : A → ℝ)
    (c : ℝ × L.carrier → A) : Prop where
  continuous : Continuous r
  compact : IsCompact {a | r a ≤ 2}
  smooth : ∀ p : ℝ × L.carrier, |p.1| < 1 / 2 →
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) J ∞ c p
  injOn : InjOn c {p | |p.1| < 1 / 2}
  preserves : ∀ p : ℝ × L.carrier, |p.1| < 1 / 2 →
    (Manifold.lineOrientation.prod L.orientation).PreservesAt oA c p
  eq : ∀ p : ℝ × L.carrier, |p.1| < 1 / 2 → r (c p) = 1 + p.1
  cover : ∀ a, |r a - 1| < 1 / 2 → a ∈ c '' {p | |p.1| < 1 / 2}

/-- The function `r - 1` cut off at `1`, extended from the tube `F` by `1`. -/
def tubeLevel (F : A → X) (r : A → ℝ) : X → ℝ :=
  Function.extend F (fun a => min (r a - 1) 1) fun _ => 1

variable {F : A → X} {r : A → ℝ}

section

omit [TopologicalSpace X] [TopologicalSpace A]

/-- The level of a tube at a point of the tube. -/
theorem tubeLevel_apply (hFi : Injective F) (a : A) : tubeLevel F r (F a) = min (r a - 1) 1 :=
  hFi.extend_apply _ _ a

/-- Off the part `r ≤ 2` of the tube its level is `1`. -/
theorem tubeLevel_eq_one (hFi : Injective F) {x : X} (hx : x ∉ F '' {a | r a ≤ 2}) :
    tubeLevel F r x = 1 := by
  by_cases h : x ∈ range F
  · obtain ⟨a, rfl⟩ := h
    have h2 : ¬ r a ≤ 2 := fun e => hx ⟨a, e, rfl⟩
    rw [tubeLevel_apply hFi]
    exact min_eq_right (by linarith)
  · exact Function.extend_apply' _ _ _ h

/-- The non-positive part of the level is the part `r ≤ 1` of the tube. -/
theorem setOf_tubeLevel_le (hFi : Injective F) :
    {x | tubeLevel F r x ≤ 0} = F '' {a | r a ≤ 1} := by
  refine Subset.antisymm (fun x (hx : tubeLevel F r x ≤ 0) => ?_) ?_
  · have hm : x ∈ F '' {a | r a ≤ 2} := by
      by_contra h
      rw [tubeLevel_eq_one hFi h] at hx
      linarith
    obtain ⟨a, -, rfl⟩ := hm
    rw [tubeLevel_apply hFi] at hx
    rcases min_le_iff.1 hx with h | h
    · exact ⟨a, by simp only [mem_ofPred_eq]; linarith, rfl⟩
    · linarith
  · rintro _ ⟨a, (ha : r a ≤ 1), rfl⟩
    show tubeLevel F r (F a) ≤ 0
    rw [tubeLevel_apply hFi]
    exact min_le_of_left_le (by linarith)

/-- The non-negative part of the level is the complement of the part `r < 1` of the tube. -/
theorem setOf_le_tubeLevel (hFi : Injective F) :
    {x | 0 ≤ tubeLevel F r x} = (F '' {a | r a < 1})ᶜ := by
  refine Subset.antisymm ?_ (fun x hx => ?_)
  · rintro _ (hx : 0 ≤ tubeLevel F r _) ⟨a, (ha : r a < 1), rfl⟩
    rw [tubeLevel_apply hFi, le_min_iff] at hx
    linarith [hx.1]
  · show 0 ≤ tubeLevel F r x
    by_cases h : x ∈ F '' {a | r a ≤ 2}
    · obtain ⟨a, -, rfl⟩ := h
      have ha : ¬ r a < 1 := fun e => hx ⟨a, e, rfl⟩
      rw [tubeLevel_apply hFi]
      exact le_min (by linarith) zero_le_one
    · rw [tubeLevel_eq_one hFi h]
      exact zero_le_one

end

/-- A tube gives a bicollared level. -/
theorem isTubeLevel_tubeLevel [T2Space X] {c : ℝ × L.carrier → A}
    (hc : IsRadialCollar oA r c) (hF : IsLocalDiffeomorph J I ∞ F) (hFi : Injective F)
    (hFo : oA.Preserves o F) : IsTubeLevel o (F ∘ c) (tubeLevel F r) where
  continuous := (IsOpenEmbedding.of_continuous_injective_isOpenMap hF.contMDiff.continuous hFi
      hF.isOpenMap).continuous_extend_const ((hc.continuous.sub continuous_const).min
      continuous_const) hc.compact fun a ha => min_eq_right (by
        simp only [mem_ofPred_eq, not_le] at ha
        show 1 ≤ r a - 1
        linarith)
  smooth p hp := IsLocalDiffeomorphAt.comp _ _ (hc.smooth p hp) (hF _)
  injOn _ hp _ hq e := hc.injOn hp hq (hFi e)
  preserves p hp := Manifold.Orientation.PreservesAt.comp
    (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hFo _) (hc.preserves p hp)
    ((hF _).contMDiffAt.mdifferentiableAt (by simp))
    ((hc.smooth p hp).contMDiffAt.mdifferentiableAt (by simp))
  eq p hp := by
    rw [comp_apply, tubeLevel_apply hFi, hc.eq p hp, add_sub_cancel_left,
      min_eq_left (by linarith [(abs_lt.1 hp).2])]
  cover x hx := by
    have hm : x ∈ F '' {a | r a ≤ 2} := by
      by_contra h
      rw [tubeLevel_eq_one hFi h] at hx
      norm_num at hx
    obtain ⟨a, -, rfl⟩ := hm
    rw [tubeLevel_apply hFi] at hx
    have ha : |r a - 1| < 1 / 2 := by
      rcases le_total (r a - 1) 1 with h | h
      · rwa [min_eq_left h] at hx
      · rw [min_eq_right h] at hx
        norm_num at hx
    obtain ⟨p, hp, rfl⟩ := hc.cover a ha
    exact ⟨p, hp, rfl⟩

/-- A domain is cut along a level whose bicollar lies in it. -/
theorem IsDomain.exists_cut_tubeLevel [T2Space X] {W : BordismB M N} {ι : W.carrier → X}
    (h : IsDomain o W ι) {β : ℝ × L.carrier → X} {g : X → ℝ} (hg : IsTubeLevel o β g)
    (hr : ∀ p : ℝ × L.carrier, |p.1| < 1 / 2 → range ι ∈ 𝓝 (β p))
    (hin : ∀ a, g (ι (W.inEnd a)) < -(1 / 2)) (hout : ∀ b, 1 / 2 < g (ι (W.outEnd b))) :
    ∃ (W₁ : BordismB M L) (W₂ : BordismB L N) (ι₁ : W₁.carrier → X) (ι₂ : W₂.carrier → X),
      (Hom.mk W₁).comp (Hom.mk W₂) = Hom.mk W ∧ IsDomain o W₁ ι₁ ∧ IsDomain o W₂ ι₂ ∧
      range ι₁ = range ι ∩ {x | g x ≤ 0} ∧ range ι₂ = range ι ∩ {x | 0 ≤ g x} ∧
      (∀ y, ι₁ (W₁.outEnd y) = β (0, y)) ∧ (∀ y, ι₂ (W₂.inEnd y) = β (0, y)) ∧
      (∀ a, ι₁ (W₁.inEnd a) = ι (W.inEnd a)) ∧ ∀ b, ι₂ (W₂.outEnd b) = ι (W.outEnd b) :=
  h.exists_cut_level β g (by norm_num : (0 : ℝ) < 1 / 2) hg.continuous.continuousOn hg.smooth
    hg.injOn hg.preserves hr hg.eq (fun x _ hx => hg.cover x hx) hin hout

/-- **A domain is cut along the boundary of a tube.**  The part inside is a domain of the model
of the tube. -/
theorem IsDomain.exists_cut_tube [T2Space X] [Nonempty A] {W : BordismB M N}
    {ι : W.carrier → X} (h : IsDomain o W ι) {c : ℝ × L.carrier → A}
    (hc : IsRadialCollar oA r c) (hF : IsLocalDiffeomorph J I ∞ F) (hFi : Injective F)
    (hFo : oA.Preserves o F)
    (hsub : ∀ a, 1 / 2 < r a → r a < 3 / 2 → range ι ∈ 𝓝 (F a))
    (hin : ∀ x, ∃ a, r a < 1 / 2 ∧ F a = ι (W.inEnd x))
    (hout : ∀ b a, r a ≤ 3 / 2 → F a ≠ ι (W.outEnd b)) :
    ∃ (W₁ : BordismB M L) (W₂ : BordismB L N) (κ : W₁.carrier → A) (ι₂ : W₂.carrier → X),
      (Hom.mk W₁).comp (Hom.mk W₂) = Hom.mk W ∧ IsDomain oA W₁ κ ∧ IsDomain o W₂ ι₂ ∧
      range κ = {a | r a ≤ 1} ∩ F ⁻¹' range ι ∧ range ι₂ = range ι \ F '' {a | r a < 1} ∧
      (∀ y, κ (W₁.outEnd y) = c (0, y)) ∧ (∀ y, ι₂ (W₂.inEnd y) = F (c (0, y))) ∧
      (∀ x, F (κ (W₁.inEnd x)) = ι (W.inEnd x)) ∧
      ∀ b, ι₂ (W₂.outEnd b) = ι (W.outEnd b) := by
  obtain ⟨W₁, W₂, ι₁, ι₂, hW, h₁, h₂, hr₁, hr₂, he₁, he₂, hi₁, ho₂⟩ :=
    h.exists_cut_tubeLevel (isTubeLevel_tubeLevel hc hF hFi hFo)
      (fun p hp => by
        have he := hc.eq p hp
        exact hsub _ (by linarith [(abs_lt.1 hp).1]) (by linarith [(abs_lt.1 hp).2]))
      (fun x => by
        obtain ⟨a, ha, e⟩ := hin x
        rw [← e, tubeLevel_apply hFi]
        exact min_lt_of_left_lt (by linarith))
      (fun b => by
        by_cases hb : ι (W.outEnd b) ∈ F '' {a | r a ≤ 2}
        · obtain ⟨a, -, e⟩ := hb
          rw [← e, tubeLevel_apply hFi]
          have ha : ¬ r a ≤ 3 / 2 := fun hle => hout b a hle e
          exact lt_min (by linarith) (by norm_num)
        · rw [tubeLevel_eq_one hFi hb]
          norm_num)
  rw [setOf_tubeLevel_le hFi] at hr₁
  have hs : range ι₁ ⊆ F '' univ := fun x hx => by
    obtain ⟨a, -, rfl⟩ := (hr₁.subset hx).2
    exact ⟨a, mem_univ a, rfl⟩
  have hF' : ∀ w, F (invFunOn F univ (ι₁ w)) = ι₁ w := fun w => invFunOn_eq (hs ⟨w, rfl⟩)
  refine ⟨W₁, W₂, invFunOn F univ ∘ ι₁, ι₂, hW, h₁.pull isOpen_univ hFi.injOn
    (fun a _ => ⟨hF a, Manifold.Orientation.preserves_iff_forall_preservesAt.1 hFo a⟩) hs, h₂,
    ?_, ?_, fun y => hFi ((hF' _).trans (he₁ y)), he₂,
    fun x => (hF' _).trans (hi₁ x), ho₂⟩
  · ext a
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨hw, b, hb, hbe⟩ := hr₁.subset (mem_range_self w)
      have e : F (invFunOn F univ (ι₁ w)) = ι₁ w := hF' w
      refine ⟨?_, ?_⟩
      · show r (invFunOn F univ (ι₁ w)) ≤ 1
        rwa [← hFi (hbe.trans e.symm)]
      · show F (invFunOn F univ (ι₁ w)) ∈ range ι
        rwa [e]
    · rintro ⟨ha, hai⟩
      obtain ⟨w, hw⟩ := hr₁.symm.subset ⟨hai, a, ha, rfl⟩
      exact ⟨w, hFi ((hF' w).trans hw)⟩
  · rw [hr₂, setOf_le_tubeLevel hFi]
    rfl

/-- The radial collar of the unit sphere. -/
theorem isRadialCollar_radial (hm : 0 < m) :
    IsRadialCollar (L := ClosedOrientedManifold.sphere m)
      (Manifold.Orientation.euclidean (m + 1)) (fun v => ‖v‖) Manifold.radial where
  continuous := continuous_norm
  compact := by
    simpa [closedBall, dist_zero_right] using
      isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 2
  smooth p hp := Manifold.isLocalDiffeomorphAt_radial (by linarith [(abs_lt.1 hp).1])
  injOn p hp q hq e := by
    have hp' : -1 < p.1 := by linarith [(abs_lt.1 (show |p.1| < 1 / 2 from hp)).1]
    have hq' : -1 < q.1 := by linarith [(abs_lt.1 (show |q.1| < 1 / 2 from hq)).1]
    have e1 : p.1 = q.1 := by
      linarith [(Manifold.norm_radial hp').symm.trans
        ((congrArg norm e).trans (Manifold.norm_radial hq'))]
    refine Prod.ext e1 (Subtype.ext ?_)
    simp only [Manifold.radial, e1] at e
    exact smul_right_injective _ (by linarith) e
  preserves p hp := Manifold.preservesAt_radial hm (by linarith [(abs_lt.1 hp).1])
  eq p hp := Manifold.norm_radial (by linarith [(abs_lt.1 hp).1])
  cover a ha := by
    have h0 : a ≠ 0 := by
      rintro rfl
      norm_num at ha
    exact ⟨(‖a‖ - 1, Schoenflies.sphereRetraction m a), ha,
      Manifold.radial_sub_one_retraction h0⟩

/-- The collar of the torus in `ℝ³ × S¹`. -/
theorem isRadialCollar_torusCollar :
    IsRadialCollar (L := SphereCircle.manifold)
      ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation) (fun p => ‖p.1‖)
      torusCollar where
  continuous := continuous_norm.comp continuous_fst
  compact := by
    have := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2).prod
      (isCompact_univ (X := Circle))
    convert this using 1
    ext a
    simp
  smooth p hp := isLocalDiffeomorphAt_torusCollar (by linarith [(abs_lt.1 hp).1])
  injOn p hp q hq e := injOn_torusCollar
    (show -1 < p.1 by linarith [(abs_lt.1 (show |p.1| < 1 / 2 from hp)).1])
    (show -1 < q.1 by linarith [(abs_lt.1 (show |q.1| < 1 / 2 from hq)).1]) e
  preserves p hp := preservesAt_torusCollar (by linarith [(abs_lt.1 hp).1])
  eq p hp := Manifold.norm_radial (by linarith [(abs_lt.1 hp).1])
  cover a ha := by
    have h0 : a.1 ≠ 0 := by
      intro e
      simp only [e, norm_zero] at ha
      norm_num at ha
    obtain ⟨y, hy⟩ := exists_torusCollar_eq h0
    exact ⟨(‖a.1‖ - 1, y), ha, hy⟩

open SphereDiscModel Manifold.CircleSurgery in
/-- The collar of the boundary of `S² × D²`. -/
theorem isRadialCollar_discCollar :
    IsRadialCollar (L := SphereCircle.manifold)
      ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2))
      (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) =>
        ‖q.2‖) SphereDiscModel.collar := by
  have hne : ∀ {p : ℝ × SphereCircle.manifold.carrier}, |p.1| < 1 / 2 →
      (torusCollar p).1 ≠ 0 := fun {p} hp e => by
    have := Manifold.norm_radial (p := (p.1, (SphereCircle.prod p.2).1))
      (show -1 < p.1 by linarith [(abs_lt.1 hp).1])
    rw [show Manifold.radial (p.1, (SphereCircle.prod p.2).1) = 0 from e, norm_zero] at this
    linarith [(abs_lt.1 hp).1]
  have hlt : ∀ {p : ℝ × SphereCircle.manifold.carrier}, |p.1| < 1 / 2 → -1 < p.1 :=
    fun hp => by linarith [(abs_lt.1 hp).1]
  refine ⟨continuous_norm.comp continuous_snd, ?_, fun p hp => IsLocalDiffeomorphAt.comp _ _
    (isLocalDiffeomorphAt_torusCollar (hlt hp)) (isLocalDiffeomorphAt_exchange (hne hp)),
    fun p hp q hq e => injOn_torusCollar (hlt hp) (hlt hq)
      (injOn_exchange (hne hp) (hne hq) e),
    fun p hp => Manifold.Orientation.PreservesAt.comp
      (Manifold.preservesAt_meridianSwap (hne hp)) (preservesAt_torusCollar (hlt hp))
      ((contMDiffAt_exchange (hne hp)).mdifferentiableAt (by simp))
      ((isLocalDiffeomorphAt_torusCollar (hlt hp)).contMDiffAt.mdifferentiableAt (by simp)),
    fun p hp => ?_, fun a ha => ?_⟩
  · have := (isCompact_univ (X := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).prod
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2)
    convert this using 1
    ext a
    simp
  · rw [collar_eq (hlt hp)]
    show ‖(1 + p.1) • circleVector (SphereCircle.prod p.2).2‖ = 1 + p.1
    rw [norm_smul, norm_circleVector, mul_one, Real.norm_of_nonneg (by linarith [hlt hp])]
  · have h0 : a.2 ≠ 0 := by
      intro e
      simp only [e, norm_zero] at ha
      norm_num at ha
    obtain ⟨y, hy⟩ := exists_torusCollar_eq (exchangeInv_fst_ne h0)
    rw [norm_exchangeInv_fst] at hy
    exact ⟨(‖a.2‖ - 1, y), ha, (congrArg exchange hy).trans (exchange_exchangeInv h0)⟩

/-- Two levels of disjoint supports give a level with a bicollar of two components. -/
theorem IsTubeLevel.add {β : ℝ × L.carrier → X} {g : X → ℝ} {β' : ℝ × L'.carrier → X}
    {g' : X → ℝ} (h : IsTubeLevel o β g) (h' : IsTubeLevel o β' g')
    (hsep : ∀ x, g x = 1 ∨ g' x = 1) :
    IsTubeLevel (L := L.sum L') o (fun p => Sum.elim (fun y => β (p.1, y))
      (fun y => β' (p.1, y)) p.2) (fun x => g x + g' x - 1) := by
  have hinl : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
      (Prod.map id Sum.inl : ℝ × L.carrier → ℝ × (L.sum L').carrier) := fun p =>
    IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph p.1)
      (isLocalDiffeomorphAt_inl p.2)
  have hinr : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
      (Prod.map id Sum.inr : ℝ × L'.carrier → ℝ × (L.sum L').carrier) := fun p =>
    IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph p.1)
      (isLocalDiffeomorphAt_inr p.2)
  have hl : ∀ p : ℝ × L.carrier, |p.1| < 1 / 2 → g' (β p) = 1 := fun p hp => by
    rcases hsep (β p) with e | e
    · rw [h.eq p hp] at e
      linarith [(abs_lt.1 hp).2]
    · exact e
  have hr : ∀ p : ℝ × L'.carrier, |p.1| < 1 / 2 → g (β' p) = 1 := fun p hp => by
    rcases hsep (β' p) with e | e
    · exact e
    · rw [h'.eq p hp] at e
      linarith [(abs_lt.1 hp).2]
  let B : ℝ × (L.sum L').carrier → X := fun p =>
    Sum.elim (fun y => β (p.1, y)) (fun y => β' (p.1, y)) p.2
  have hl' : ∀ t y, |t| < 1 / 2 →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) I ∞ B (t, Sum.inl y) := fun t y hp =>
    Manifold.isLocalDiffeomorphAt_of_comp_right (j := Prod.map id Sum.inl) (w := (t, y)) (ψ := B)
      (hinl _) (h.smooth (t, y) hp)
  have hr' : ∀ t y, |t| < 1 / 2 →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) I ∞ B (t, Sum.inr y) := fun t y hp =>
    Manifold.isLocalDiffeomorphAt_of_comp_right (j := Prod.map id Sum.inr) (w := (t, y)) (ψ := B)
      (hinr _) (h'.smooth (t, y) hp)
  refine ⟨(h.continuous.add h'.continuous).sub continuous_const, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨t, y | y⟩ hp
    · exact hl' t y hp
    · exact hr' t y hp
  · rintro ⟨t, y | y⟩ hp ⟨s, z | z⟩ hq e
    · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (h.injOn (x₁ := (t, y)) hp (x₂ := (s, z)) hq e)
      dsimp only at e1 e2
      rw [e1, e2]
    · have e1 := hl (t, y) hp
      rw [show β (t, y) = β' (s, z) from e, h'.eq (s, z) hq] at e1
      have hs : |s| < 1 / 2 := hq
      linarith [(abs_lt.1 hs).2]
    · have e1 := hr (t, y) hp
      rw [show β' (t, y) = β (s, z) from e, h.eq (s, z) hq] at e1
      have hs : |s| < 1 / 2 := hq
      linarith [(abs_lt.1 hs).2]
    · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (h'.injOn (x₁ := (t, y)) hp (x₂ := (s, z)) hq e)
      dsimp only at e1 e2
      rw [e1, e2]
  · rintro ⟨t, y | y⟩ hp
    · refine Manifold.Orientation.PreservesAt.of_comp_right
        (j := (Prod.map id Sum.inl : ℝ × L.carrier → ℝ × (L.sum L').carrier))
        (w := (t, y)) (ψ := B) ?_ (h.preserves (t, y) hp)
        ((hl' t y hp).contMDiffAt.mdifferentiableAt (by simp))
        ((hinl _).contMDiffAt.mdifferentiableAt (by simp))
      exact Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ _)
        (Manifold.Orientation.preserves_iff_forall_preservesAt.1
          (Manifold.Orientation.preserves_inl _ _) _)
        mdifferentiableAt_id
        ((isLocalDiffeomorphAt_inl (n := ∞) _).contMDiffAt.mdifferentiableAt (by simp))
    · refine Manifold.Orientation.PreservesAt.of_comp_right
        (j := (Prod.map id Sum.inr : ℝ × L'.carrier → ℝ × (L.sum L').carrier))
        (w := (t, y)) (ψ := B) ?_ (h'.preserves (t, y) hp)
        ((hr' t y hp).contMDiffAt.mdifferentiableAt (by simp))
        ((hinr _).contMDiffAt.mdifferentiableAt (by simp))
      exact Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ _)
        (Manifold.Orientation.preserves_iff_forall_preservesAt.1
          (Manifold.Orientation.preserves_inr _ _) _)
        mdifferentiableAt_id
        ((isLocalDiffeomorphAt_inr (n := ∞) _).contMDiffAt.mdifferentiableAt (by simp))
  · rintro ⟨t, y | y⟩ hp
    · show g (β (t, y)) + g' (β (t, y)) - 1 = t
      rw [h.eq (t, y) hp, hl (t, y) hp]
      ring
    · show g (β' (t, y)) + g' (β' (t, y)) - 1 = t
      rw [h'.eq (t, y) hp, hr (t, y) hp]
      ring
  · intro x hx
    rcases hsep x with e | e
    · rw [e, add_sub_cancel_left] at hx
      obtain ⟨⟨t, y⟩, hy, rfl⟩ := h'.cover x hx
      exact ⟨(t, Sum.inr y), hy, rfl⟩
    · rw [e, add_sub_cancel_right] at hx
      obtain ⟨⟨t, y⟩, hy, rfl⟩ := h.cover x hx
      exact ⟨(t, Sum.inl y), hy, rfl⟩

end BordismB
