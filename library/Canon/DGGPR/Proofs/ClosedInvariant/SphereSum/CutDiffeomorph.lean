/-
Two cuts of a cobordism along one sphere differ by a diffeomorphism.
-/
import Canon.DGGPR.Proofs.Spanning.Neck.SphereCut
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Cuts along one sphere

Two cobordisms cut from one along the same sphere are the exterior of two balls with the balls
filled, so there is a positive diffeomorphism between them that carries the chart of either ball
onto that of the other cut, in the ball of radius four, and commutes with the maps of the
exteriors.

## Main results

* `DGGPR.DecoratedCobordism.IsSphereCut.exists_diffeomorph`
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory RibbonGraphB Set Filter Function

noncomputable section

universe v u

namespace DGGPR

/-- The square of the distance from the origin is continuous. -/
theorem continuous_sqRadius : Continuous sqRadius := by
  unfold sqRadius
  fun_prop

/-- A round ball about the origin is compact. -/
theorem isCompact_spaceBall (r : ℝ) : IsCompact (spaceBall r) := by
  refine ((isCompact_Icc (a := -|r|) (b := |r|)).prod
    ((isCompact_Icc (a := -|r|) (b := |r|)).prod (isCompact_Icc (a := -|r|) (b := |r|))))
    |>.of_isClosed_subset (isClosed_le continuous_sqRadius continuous_const) fun p hp => ?_
  have h : ∀ x : ℝ, x ^ 2 ≤ r ^ 2 → x ∈ Icc (-|r|) |r| := fun x hx =>
    abs_le.1 (sq_le_sq.1 hx)
  have hp : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ r ^ 2 := hp
  exact ⟨h _ (by nlinarith), h _ (by nlinarith), h _ (by nlinarith)⟩

/-- The turn takes the square of the distance from the origin to sixteen over it. -/
theorem sqRadius_sphereTurn {p : ℝ × ℝ × ℝ} (hp : sqRadius p ≠ 0) :
    sqRadius (sphereTurn p) = 16 / sqRadius p := by
  have h : sqRadius (sphereTurn p) = (4 / sqRadius p) ^ 2 * sqRadius p := by
    simp only [sphereTurn, sqRadius, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [h]
  field_simp
  ring

/-- The turn keeps the shell. -/
theorem mapsTo_sphereTurn_cutShell : MapsTo sphereTurn cutShell cutShell := by
  intro p hp
  have h0 : (0 : ℝ) < sqRadius p := zero_lt_one.trans hp.1
  show sqRadius (sphereTurn p) ∈ Ioo (1 : ℝ) 16
  rw [sqRadius_sphereTurn h0.ne', mem_Ioo, lt_div_iff₀ h0, div_lt_iff₀ h0]
  exact ⟨by linarith [hp.2], by linarith [hp.1]⟩

/-- The turn is an involution of the shell. -/
theorem sphereTurn_sphereTurn_of_mem {p : ℝ × ℝ × ℝ} (hp : p ∈ cutShell) :
    sphereTurn (sphereTurn p) = p := by
  have h0 : sqRadius p ≠ 0 := (zero_lt_one.trans hp.1).ne'
  show (4 / sqRadius (sphereTurn p)) • _ = _
  rw [sqRadius_sphereTurn h0]
  ext <;> simp only [sphereTurn, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_neg] <;>
    field_simp <;> ring

/-- The shell with the outer sphere lies in the closure of the shell. -/
theorem subset_closure_cutShell :
    {p | 1 < sqRadius p ∧ sqRadius p ≤ 16} ⊆ closure cutShell := by
  rintro p ⟨h1, h16⟩
  have hc : ∀ t : ℝ, sqRadius (t • p) = t ^ 2 * sqRadius p := fun t => by
    simp only [sqRadius, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have ht : Tendsto (fun t : ℝ => t • p) (𝓝[<] 1) (𝓝 p) := by
    have h : Continuous fun t : ℝ => t • p := continuous_id.smul continuous_const
    simpa using (h.tendsto 1).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  have hlow : ∀ᶠ t in 𝓝 (1 : ℝ), 1 < t ^ 2 * sqRadius p :=
    ((continuous_pow 2).mul continuous_const).continuousAt.eventually
      (lt_mem_nhds (by simpa using h1))
  filter_upwards [nhdsWithin_le_nhds hlow, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (lt_mem_nhds (zero_lt_one (α := ℝ)))] with t hl (hlt : t < 1) h0
  show sqRadius (t • p) ∈ Ioo (1 : ℝ) 16
  rw [hc]
  refine ⟨hl, ?_⟩
  have : t ^ 2 < 1 := by nlinarith
  nlinarith

namespace DecoratedCobordism

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : DecoratedSurface C} {M M₁ M₂ : DecoratedCobordism S T}
  {e₁ : M₁.toBordismB.carrier → M.toBordismB.carrier}
  {e₂ : M₂.toBordismB.carrier → M.toBordismB.carrier}
  {φ φ' : ℝ × ℝ × ℝ → M₁.toBordismB.carrier} {ψ ψ' : ℝ × ℝ × ℝ → M₂.toBordismB.carrier}
  {F F' G G' : Figure C}

/-- The filled cuts correspond: in the balls by the charts and outside by the exterior maps. -/
private def Match (e₁ : M₁.toBordismB.carrier → M.toBordismB.carrier)
    (e₂ : M₂.toBordismB.carrier → M.toBordismB.carrier)
    (φ φ' : ℝ × ℝ × ℝ → M₁.toBordismB.carrier) (ψ ψ' : ℝ × ℝ × ℝ → M₂.toBordismB.carrier)
    (p : M₁.toBordismB.carrier) (q : M₂.toBordismB.carrier) : Prop :=
  (∃ z ∈ spaceBall 4, p = φ z ∧ q = ψ z) ∨ (∃ z ∈ spaceBall 4, p = φ' z ∧ q = ψ' z) ∨
    p ∉ φ '' spaceBall 4 ∪ φ' '' spaceBall 4 ∧ q ∉ ψ '' spaceBall 4 ∪ ψ' '' spaceBall 4 ∧
      e₁ p = e₂ q

namespace IsSphereCut

/-- The unit ball lies in the ball of radius four. -/
theorem spaceBall_one_subset : spaceBall 1 ⊆ spaceBall 4 := fun _ hp =>
  le_trans (α := ℝ) hp (by norm_num)

variable (h₁ : IsSphereCut M M₁ e₁ φ φ' F F') (h₂ : IsSphereCut M M₂ e₂ ψ ψ' G G')

include h₁ in
/-- The charts send the part of the ball of radius four outside the unit ball outside the cut. -/
theorem apply_notMem {z : ℝ × ℝ × ℝ} (hz : z ∈ spaceBall 4) (h1 : 1 < sqRadius z) :
    φ z ∉ φ '' spaceBall 1 ∪ φ' '' spaceBall 1 ∧ φ' z ∉ φ '' spaceBall 1 ∪ φ' '' spaceBall 1 := by
  have hn : z ∉ spaceBall 1 := fun h => by
    have : sqRadius z ≤ 1 ^ 2 := h
    linarith
  refine ⟨fun h => h.elim (fun h => hn (h₁.chart₁.injective.mem_set_image.1 h)) fun h => ?_,
    fun h => h.elim (fun h => ?_) fun h => hn (h₁.chart₂.injective.mem_set_image.1 h)⟩
  · exact disjoint_left.1 h₁.disjoint ⟨z, hz, rfl⟩ (image_mono spaceBall_one_subset h)
  · exact disjoint_left.1 h₁.disjoint (image_mono spaceBall_one_subset h) ⟨z, hz, rfl⟩

variable (hι : ∀ z ∈ cutShell, e₁ (φ z) = e₂ (ψ z))

include h₁ h₂ hι in
/-- The exterior maps agree through the second charts as well. -/
theorem apply_chart₂_eq {z : ℝ × ℝ × ℝ} (hz : z ∈ cutShell) : e₁ (φ' z) = e₂ (ψ' z) := by
  have ht := mapsTo_sphereTurn_cutShell hz
  have := (h₁.turn _ ht).symm.trans ((hι _ ht).trans (h₂.turn _ ht))
  rwa [sphereTurn_sphereTurn_of_mem hz] at this

include h₁ h₂ in
/-- The exterior maps agree through the charts up to the outer spheres of the collars. -/
private theorem eqOn_collar {φ₀ : ℝ × ℝ × ℝ → M₁.toBordismB.carrier}
    {ψ₀ : ℝ × ℝ × ℝ → M₂.toBordismB.carrier} (hφ : φ₀ = φ ∧ ψ₀ = ψ ∨ φ₀ = φ' ∧ ψ₀ = ψ')
    (h : ∀ z ∈ cutShell, e₁ (φ₀ z) = e₂ (ψ₀ z)) {z : ℝ × ℝ × ℝ} (hz : z ∈ spaceBall 4)
    (h1 : 1 < sqRadius z) : e₁ (φ₀ z) = e₂ (ψ₀ z) := by
  have hmem : ∀ {w : ℝ × ℝ × ℝ}, w ∈ spaceBall 4 → 1 < sqRadius w →
      φ₀ w ∉ φ '' spaceBall 1 ∪ φ' '' spaceBall 1 ∧
        ψ₀ w ∉ ψ '' spaceBall 1 ∪ ψ' '' spaceBall 1 := fun hw hw1 => by
    rcases hφ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨(h₁.apply_notMem hw hw1).1, (h₂.apply_notMem hw hw1).1⟩,
      ⟨(h₁.apply_notMem hw hw1).2, (h₂.apply_notMem hw hw1).2⟩]
  have hcφ : Continuous φ₀ := by
    rcases hφ with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [h₁.chart₁.isLocalDiffeomorph.contMDiff.continuous,
      h₁.chart₂.isLocalDiffeomorph.contMDiff.continuous]
  have hcψ : Continuous ψ₀ := by
    rcases hφ with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [h₂.chart₁.isLocalDiffeomorph.contMDiff.continuous,
      h₂.chart₂.isLocalDiffeomorph.contMDiff.continuous]
  have hle : ∀ {w : ℝ × ℝ × ℝ}, sqRadius w ≤ 16 → w ∈ spaceBall 4 := fun hw =>
    show _ ≤ (4 : ℝ) ^ 2 by linarith
  refine Set.EqOn.of_subset_closure (s := cutShell) (t := {w | 1 < sqRadius w ∧ sqRadius w ≤ 16})
    (f := e₁ ∘ φ₀) (g := e₂ ∘ ψ₀) h (fun w hw => ?_) (fun w hw => ?_)
    (fun w hw => ⟨hw.1, hw.2.le⟩) subset_closure_cutShell
    ⟨h1, le_of_le_of_eq hz (by norm_num)⟩
  · exact (((h₁.exterior.isLocalDiffeomorphAt _ (hmem (hle hw.2) hw.1).1).contMDiffAt.continuousAt
      ).comp hcφ.continuousAt).continuousWithinAt
  · exact (((h₂.exterior.isLocalDiffeomorphAt _ (hmem (hle hw.2) hw.1).2).contMDiffAt.continuousAt
      ).comp hcψ.continuousAt).continuousWithinAt

include h₁ in
/-- A point off the balls of radius four shares its image with no other point of the exterior. -/
theorem eq_of_apply_eq {p q : M₁.toBordismB.carrier}
    (hp : p ∉ φ '' spaceBall 4 ∪ φ' '' spaceBall 4) (hq : q ∉ φ '' spaceBall 1 ∪ φ' '' spaceBall 1)
    (he : e₁ q = e₁ p) : q = p := by
  have hs : ∀ z ∈ cutShell, z ∈ spaceBall 4 := fun z hz =>
    le_of_le_of_eq hz.2.le (by norm_num)
  have hp' : p ∉ φ '' spaceBall 1 ∪ φ' '' spaceBall 1 := fun h =>
    hp (union_subset_union (image_mono spaceBall_one_subset) (image_mono spaceBall_one_subset) h)
  rcases h₁.eq_iff q hq p hp' he with h | ⟨z, hz, ⟨-, rfl⟩ | ⟨rfl, -⟩⟩
  · exact h
  · exact absurd (Or.inr ⟨_, hs _ (mapsTo_sphereTurn_cutShell hz), rfl⟩) hp
  · exact absurd (Or.inl ⟨z, hs z hz, rfl⟩) hp

include h₁ h₂ hι in
/-- Every point of one filled cut corresponds to exactly one of the other. -/
private theorem existsUnique_match (p : M₁.toBordismB.carrier) :
    ∃! q, Match e₁ e₂ φ φ' ψ ψ' p q := by
  have hcross : ∀ {z w}, z ∈ spaceBall 4 → w ∈ spaceBall 4 → φ z ≠ φ' w := fun hz hw e =>
    disjoint_left.1 h₁.disjoint ⟨_, hz, rfl⟩ ⟨_, hw, e.symm⟩
  by_cases hp : p ∈ φ '' spaceBall 4 ∪ φ' '' spaceBall 4
  · rcases hp with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · refine ⟨ψ z, Or.inl ⟨z, hz, rfl, rfl⟩, ?_⟩
      rintro q (⟨w, -, hw, rfl⟩ | ⟨w, hw, hw', -⟩ | ⟨hn, -⟩)
      · rw [h₁.chart₁.injective hw]
      · exact absurd hw' (hcross hz hw)
      · exact absurd (Or.inl ⟨z, hz, rfl⟩) hn
    · refine ⟨ψ' z, Or.inr (Or.inl ⟨z, hz, rfl, rfl⟩), ?_⟩
      rintro q (⟨w, hw, hw', -⟩ | ⟨w, -, hw, rfl⟩ | ⟨hn, -⟩)
      · exact absurd hw'.symm (hcross hw hz)
      · rw [h₁.chart₂.injective hw]
      · exact absurd (Or.inr ⟨z, hz, rfl⟩) hn
  · obtain ⟨q, hq, he⟩ := h₂.exterior.image_compl.superset (mem_univ (e₁ p))
    have hq4 : q ∉ ψ '' spaceBall 4 ∪ ψ' '' spaceBall 4 := by
      rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) <;> refine hp ?_
      · have h1 : 1 < sqRadius z :=
          not_le.1 fun h => hq (Or.inl ⟨z, le_of_le_of_eq h (one_pow 2).symm, rfl⟩)
        rw [← h₁.eqOn_collar h₂ (Or.inl ⟨rfl, rfl⟩) hι hz h1] at he
        exact Or.inl ⟨z, hz, h₁.eq_of_apply_eq hp (h₁.apply_notMem hz h1).1 he⟩
      · have h1 : 1 < sqRadius z :=
          not_le.1 fun h => hq (Or.inr ⟨z, le_of_le_of_eq h (one_pow 2).symm, rfl⟩)
        rw [← h₁.eqOn_collar h₂ (Or.inr ⟨rfl, rfl⟩) (fun w hw => h₁.apply_chart₂_eq h₂ hι hw) hz
          h1] at he
        exact Or.inr ⟨z, hz, h₁.eq_of_apply_eq hp (h₁.apply_notMem hz h1).2 he⟩
    refine ⟨q, Or.inr (Or.inr ⟨hp, hq4, he.symm⟩), ?_⟩
    rintro q' (⟨w, hw, rfl, -⟩ | ⟨w, hw, rfl, -⟩ | ⟨-, hq', he'⟩)
    · exact absurd (Or.inl ⟨w, hw, rfl⟩) hp
    · exact absurd (Or.inr ⟨w, hw, rfl⟩) hp
    · refine h₂.eq_of_apply_eq hq4 (fun h => hq' ?_) (he'.symm.trans he.symm)
      exact union_subset_union (image_mono spaceBall_one_subset) (image_mono spaceBall_one_subset) h

include h₁ h₂ hι in
/-- **Two cuts along one sphere differ by a diffeomorphism** that carries the charts of the balls
of one onto those of the other and commutes with the exterior maps. -/
theorem exists_diffeomorph :
    ∃ g : M₁.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M₂.toBordismB.carrier,
      M₁.toBordismB.orientation.Preserves M₂.toBordismB.orientation g ∧
      (∀ z ∈ spaceBall 4, g (φ z) = ψ z ∧ g (φ' z) = ψ' z) ∧
      ∀ p ∉ φ '' spaceBall 1 ∪ φ' '' spaceBall 1,
        g p ∉ ψ '' spaceBall 1 ∪ ψ' '' spaceBall 1 ∧ e₂ (g p) = e₁ p := by
  choose g hg huniq using h₁.existsUnique_match h₂ hι
  have hι' : ∀ z ∈ cutShell, e₂ (ψ z) = e₁ (φ z) := fun z hz => (hι z hz).symm
  have hbij : Bijective g := by
    have hswap : ∀ {p q}, Match e₁ e₂ φ φ' ψ ψ' p q → Match e₂ e₁ ψ ψ' φ φ' q p := by
      rintro p q (⟨z, hz, a, b⟩ | ⟨z, hz, a, b⟩ | ⟨a, b, c⟩)
      exacts [Or.inl ⟨z, hz, b, a⟩, Or.inr (Or.inl ⟨z, hz, b, a⟩), Or.inr (Or.inr ⟨b, a, c.symm⟩)]
    have hswap' : ∀ {p q}, Match e₂ e₁ ψ ψ' φ φ' q p → Match e₁ e₂ φ φ' ψ ψ' p q := by
      rintro p q (⟨z, hz, a, b⟩ | ⟨z, hz, a, b⟩ | ⟨a, b, c⟩)
      exacts [Or.inl ⟨z, hz, b, a⟩, Or.inr (Or.inl ⟨z, hz, b, a⟩), Or.inr (Or.inr ⟨b, a, c.symm⟩)]
    refine ⟨fun a b hab => ?_, fun q => ?_⟩
    · obtain ⟨p, -, hp⟩ := h₂.existsUnique_match h₁ hι' (g a)
      exact (hp a (hswap (hg a))).trans (hp b (hab ▸ hswap (hg b))).symm
    · obtain ⟨p, hp, -⟩ := h₂.existsUnique_match h₁ hι' q
      exact ⟨p, (huniq p q (hswap' hp)).symm⟩
  have hball : ∀ z ∈ spaceBall 4, g (φ z) = ψ z ∧ g (φ' z) = ψ' z := fun z hz =>
    ⟨(huniq _ _ (Or.inl ⟨z, hz, rfl, rfl⟩)).symm,
      (huniq _ _ (Or.inr (Or.inl ⟨z, hz, rfl, rfl⟩))).symm⟩
  have hout : ∀ p ∉ φ '' spaceBall 1 ∪ φ' '' spaceBall 1,
      g p ∉ ψ '' spaceBall 1 ∪ ψ' '' spaceBall 1 ∧ e₂ (g p) = e₁ p := by
    intro p hp
    rcases hg p with ⟨z, hz, rfl, he⟩ | ⟨z, hz, rfl, he⟩ | ⟨-, hn, he⟩
    · have h1 : 1 < sqRadius z :=
        not_le.1 fun h => hp (Or.inl ⟨z, le_of_le_of_eq h (one_pow 2).symm, rfl⟩)
      rw [he]
      exact ⟨(h₂.apply_notMem hz h1).1,
        (h₁.eqOn_collar h₂ (Or.inl ⟨rfl, rfl⟩) hι hz h1).symm⟩
    · have h1 : 1 < sqRadius z :=
        not_le.1 fun h => hp (Or.inr ⟨z, le_of_le_of_eq h (one_pow 2).symm, rfl⟩)
      rw [he]
      exact ⟨(h₂.apply_notMem hz h1).2,
        (h₁.eqOn_collar h₂ (Or.inr ⟨rfl, rfl⟩)
          (fun w hw => h₁.apply_chart₂_eq h₂ hι hw) hz h1).symm⟩
    · exact ⟨fun h => hn (union_subset_union (image_mono spaceBall_one_subset)
        (image_mono spaceBall_one_subset) h), he.symm⟩
  -- germs in the open balls and outside
  have hopen : IsOpen {z : ℝ × ℝ × ℝ | sqRadius z < 16} :=
    isOpen_lt continuous_sqRadius continuous_const
  have hS : IsClosed (φ '' spaceBall 4 ∪ φ' '' spaceBall 4) :=
    ((isCompact_spaceBall 4).image h₁.chart₁.isLocalDiffeomorph.contMDiff.continuous).isClosed.union
      ((isCompact_spaceBall 4).image h₁.chart₂.isLocalDiffeomorph.contMDiff.continuous).isClosed
  have inner : ∀ {φ₀ : ℝ × ℝ × ℝ → M₁.toBordismB.carrier}
      {ψ₀ : ℝ × ℝ × ℝ → M₂.toBordismB.carrier},
      IsSpaceChart M₁.toBordismB.orientation φ₀ → IsSpaceChart M₂.toBordismB.orientation ψ₀ →
      (∀ z ∈ spaceBall 4, g (φ₀ z) = ψ₀ z) → ∀ {z}, sqRadius z < 16 →
        IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ g (φ₀ z) ∧
          M₁.toBordismB.orientation.PreservesAt M₂.toBordismB.orientation g (φ₀ z) := by
    intro φ₀ ψ₀ hφ hψ hgφ z hz
    have hev : ∀ᶠ w in 𝓝 z, g (φ₀ w) = ψ₀ w :=
      eventually_of_mem (hopen.mem_nhds hz) fun w (hw : sqRadius w < 16) =>
        hgφ w (le_of_le_of_eq hw.le (by norm_num))
    have hd := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hφ.isLocalDiffeomorph z)
      (hψ.isLocalDiffeomorph z) hev
    exact ⟨hd, (hφ.preserves z).of_comp_right
      ((hψ.preserves z).congr_of_eventuallyEq (hev.mono fun w hw => hw.symm))
      (hd.mdifferentiableAt (by simp)) ((hφ.isLocalDiffeomorph z).mdifferentiableAt (by simp))⟩
  have outer : ∀ p, (¬ ∃ z, sqRadius z < 16 ∧ (p = φ z ∨ p = φ' z)) →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ g p ∧
        M₁.toBordismB.orientation.PreservesAt M₂.toBordismB.orientation g p := by
    intro p hp
    have hpK : p ∉ φ '' spaceBall 1 ∪ φ' '' spaceBall 1 := by
      rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) <;>
        refine hp ⟨z, lt_of_le_of_lt (show sqRadius z ≤ 1 ^ 2 from hz) (by norm_num), ?_⟩
      exacts [Or.inl rfl, Or.inr rfl]
    obtain ⟨hqK, hq⟩ := hout p hpK
    have hL₂ := h₂.exterior.isLocalDiffeomorphAt _ hqK
    have hL₁ := h₁.exterior.isLocalDiffeomorphAt _ hpK
    have hev : e₁ =ᶠ[𝓝 p] e₂ ∘ g := eventually_of_mem
      (h₁.exterior.isClosed.isOpen_compl.mem_nhds hpK) fun x hx => (hout x hx).2.symm
    -- continuity: near the balls by the charts, off them by the inverse of the exterior map
    have hcont : ContinuousAt g p := by
      intro N hN
      rw [Filter.mem_map]
      have hLN : ∀ᶠ x in 𝓝 p, hL₂.localInverse (e₁ x) ∈ N ∩
          (ψ '' spaceBall 1 ∪ ψ' '' spaceBall 1)ᶜ ∧ e₂ (hL₂.localInverse (e₁ x)) = e₁ x := by
        have hc : ContinuousAt (fun x => hL₂.localInverse (e₁ x)) p := by
          refine ContinuousAt.comp' ?_ hL₁.contMDiffAt.continuousAt
          rw [← hq]
          exact hL₂.localInverse_contMDiffAt.continuousAt
        have hv : hL₂.localInverse (e₁ p) = g p := by
          rw [← hq]
          exact hL₂.localInverse_left_inv hL₂.localInverse_mem_target
        refine (hc.eventually_mem (s := N ∩ (ψ '' spaceBall 1 ∪ ψ' '' spaceBall 1)ᶜ) ?_).and ?_
        · show N ∩ _ ∈ 𝓝 (hL₂.localInverse (e₁ p))
          rw [hv]
          exact inter_mem hN (h₂.exterior.isClosed.isOpen_compl.mem_nhds hqK)
        · have h :=
            hL₁.contMDiffAt.continuousAt.eventually (hq ▸ hL₂.localInverse_eventuallyEq_right)
          exact h
      have hoff : ∀ x, x ∉ φ '' spaceBall 4 ∪ φ' '' spaceBall 4 →
          hL₂.localInverse (e₁ x) ∈ (ψ '' spaceBall 1 ∪ ψ' '' spaceBall 1)ᶜ →
          e₂ (hL₂.localInverse (e₁ x)) = e₁ x → g x = hL₂.localInverse (e₁ x) := by
        intro x hx hK he
        rcases hg x with ⟨z, hz, rfl, -⟩ | ⟨z, hz, rfl, -⟩ | ⟨-, hn, hge⟩
        · exact absurd (Or.inl ⟨z, hz, rfl⟩) hx
        · exact absurd (Or.inr ⟨z, hz, rfl⟩) hx
        · exact (h₂.eq_of_apply_eq hn hK (he.trans hge)).symm
      by_cases hpS : p ∈ φ '' spaceBall 4 ∪ φ' '' spaceBall 4
      · have key : ∀ {φ₀ φ₁ : ℝ × ℝ × ℝ → M₁.toBordismB.carrier}
            {ψ₀ : ℝ × ℝ × ℝ → M₂.toBordismB.carrier},
            IsSpaceChart M₁.toBordismB.orientation φ₀ →
            IsSpaceChart M₁.toBordismB.orientation φ₁ →
            IsSpaceChart M₂.toBordismB.orientation ψ₀ →
            Disjoint (φ₀ '' spaceBall 4) (φ₁ '' spaceBall 4) →
            φ '' spaceBall 4 ∪ φ' '' spaceBall 4 = φ₀ '' spaceBall 4 ∪ φ₁ '' spaceBall 4 →
            (∀ z ∈ spaceBall 4, g (φ₀ z) = ψ₀ z) → p ∈ φ₀ '' spaceBall 4 →
              g ⁻¹' N ∈ 𝓝 p := by
          intro φ₀ φ₁ ψ₀ hφ hφ₁ hψ hd hSe hgφ ⟨z, hz, hzp⟩
          obtain rfl := hzp.symm
          have h1 : φ₀ '' (ψ₀ ⁻¹' interior N) ∈ 𝓝 (φ₀ z) :=
            hφ.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap.image_mem_nhds
              (hψ.isLocalDiffeomorph.contMDiff.continuous.continuousAt.preimage_mem_nhds
                (interior_mem_nhds.2 (hgφ z hz ▸ hN)))
          have h2 : (φ₁ '' spaceBall 4)ᶜ ∈ 𝓝 (φ₀ z) :=
            ((isCompact_spaceBall 4).image hφ₁.isLocalDiffeomorph.contMDiff.continuous
              ).isClosed.isOpen_compl.mem_nhds (disjoint_left.1 hd ⟨z, hz, rfl⟩)
          filter_upwards [hLN, h1, h2] with x ⟨⟨hxN, hxK⟩, hxe⟩ ⟨w, hw, hwx⟩ hx2
          by_cases hxS : x ∈ φ '' spaceBall 4 ∪ φ' '' spaceBall 4
          · rw [hSe] at hxS
            obtain ⟨w', hw', hwx'⟩ := hxS.resolve_right hx2
            obtain rfl : w' = w := hφ.injective (hwx'.trans hwx.symm)
            show g x ∈ N
            rw [← hwx, hgφ w' hw']
            exact interior_subset hw
          · show g x ∈ N
            rw [hoff x hxS hxK hxe]
            exact hxN
        rcases hpS with hpS | hpS
        · exact key h₁.chart₁ h₁.chart₂ h₂.chart₁ h₁.disjoint rfl (fun z hz => (hball z hz).1) hpS
        · exact key h₁.chart₂ h₁.chart₁ h₂.chart₂ h₁.disjoint.symm (union_comm _ _)
            (fun z hz => (hball z hz).2) hpS
      · filter_upwards [hLN, hS.isOpen_compl.mem_nhds hpS] with x ⟨⟨hxN, hxK⟩, hxe⟩ hxS
        show g x ∈ N
        rw [hoff x hxS hxK hxe]
        exact hxN
    have hd : IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ g p := by
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (f := hL₂.localInverse ∘ e₁) ?_ ?_
      · exact hL₁.comp _ _ (hq ▸ hL₂.localInverse_isLocalDiffeomorphAt)
      · filter_upwards [hev, hcont.eventually hL₂.localInverse_eventuallyEq_left] with x hx hx'
        exact (congrArg hL₂.localInverse hx).trans hx'
    exact ⟨hd, (h₂.exterior.preservesAt _ hqK).of_comp_left
      ((h₁.exterior.preservesAt _ hpK).congr_of_eventuallyEq hev)
      (hL₂.mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp))⟩
  have hgerm : ∀ p, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ g p ∧
      M₁.toBordismB.orientation.PreservesAt M₂.toBordismB.orientation g p := fun p => by
    by_cases hp : ∃ z, sqRadius z < 16 ∧ (p = φ z ∨ p = φ' z)
    · obtain ⟨z, hz, rfl | rfl⟩ := hp
      · exact inner h₁.chart₁ h₂.chart₁ (fun w hw => (hball w hw).1) hz
      · exact inner h₁.chart₂ h₂.chart₂ (fun w hw => (hball w hw).2) hz
    · exact outer p hp
  exact ⟨IsLocalDiffeomorph.diffeomorphOfBijective (fun p => (hgerm p).1) hbij,
    fun p => (hgerm p).2, hball, hout⟩

end IsSphereCut

end DecoratedCobordism

end DGGPR

end
