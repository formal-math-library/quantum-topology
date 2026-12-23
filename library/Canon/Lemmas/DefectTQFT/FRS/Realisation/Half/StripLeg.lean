/-
The ribbon of a field right of the line of a strip.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Cube.StraightenLine
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.StripEdges

/-!
# The leg of a strip with a line

Right of the line a strip has at most one ribbon.  It comes into the rectangle at the bottom,
rises along its line and then stays in the square until it ends at the bottom of the coupon of
the field, right of the place where this crosses the line.

## Main definitions

* `DefectTQFT.FRS.IsStripLeg Γ N ℓ e r c s₀ s₁`: the ribbon and where it enters and leaves the
  straight part.

## Main results

* `DefectTQFT.FRS.IsStripPart.exists_low`: a height below which there are only the bottom lines.
* `DefectTQFT.FRS.IsHalfStrip.exists_leg`: a point right of the line is on such a ribbon.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB Function
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- An interval of parameters before a point of a closed set, from the last one outside. -/
theorem exists_entrance {K : Set ℝ} (hK : IsClosed K) {a s : ℝ} (ha : a ∉ K) (hs : s ∈ K)
    (has : a ≤ s) : ∃ u ∈ Ioc a s, Icc u s ⊆ K ∧ u ∈ closure (Icc a s \ K) := by
  set S := Icc a s \ K
  have hne : S.Nonempty := ⟨a, left_mem_Icc.2 has, ha⟩
  have hbdd : BddAbove S := ⟨s, fun v hv => hv.1.2⟩
  have hus : sSup S ≤ s := csSup_le hne fun v hv => hv.1.2
  have hau : a ≤ sSup S := le_csSup hbdd ⟨left_mem_Icc.2 has, ha⟩
  have hsub : Ioc (sSup S) s ⊆ K := fun v hv =>
    by_contra fun hvK => hv.1.not_ge (le_csSup hbdd ⟨⟨hau.trans hv.1.le, hv.2⟩, hvK⟩)
  have hIcc : Icc (sSup S) s ⊆ K := by
    rcases hus.eq_or_lt with e | hlt
    · rw [e, Icc_self]
      exact singleton_subset_iff.2 hs
    · rw [← closure_Ioc hlt.ne]
      exact hK.closure_subset_iff.2 hsub
  exact ⟨_, ⟨hau.lt_of_ne fun e => ha (e ▸ hIcc (left_mem_Icc.2 hus)), hus⟩, hIcc,
    csSup_mem_closure hne hbdd⟩

/-- An exit from a closed set after one of its points and before a point outside. -/
theorem exists_exit {K : Set ℝ} (hK : IsClosed K) {s v : ℝ} (hs : s ∈ K) (hv : v ∉ K)
    (hsv : s ≤ v) : ∃ u ∈ Ico s v, u ∈ K ∧ u ∈ closure (Icc s v \ K) := by
  obtain ⟨u, ⟨hu1, hu2⟩, hsub, hcl⟩ := exists_entrance (hK.preimage continuous_neg)
    (a := -v) (s := -s) (by simpa using hv) (by simpa using hs) (neg_le_neg hsv)
  refine ⟨-u, ⟨le_neg.1 hu2, neg_lt.1 hu1⟩, hsub (left_mem_Icc.2 hu2), ?_⟩
  exact map_mem_closure continuous_neg hcl fun x hx =>
    ⟨⟨le_neg.1 hx.1.2, neg_le.1 hx.1.1⟩, by simpa using hx.2⟩

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {Γ : ColumnChart X}
  {N : Network X} {n m : ℕ} {a : Fin n → ℝ} {b : Fin m → ℝ} {ℓ : ℝ} {src tgt : Mod C A}

/-- In a chart the derivative of a coupon is that of its coordinates. -/
theorem squareDeriv_eq_diff {c : Fin N.graph.coupons}
    (hc : ∀ p ∈ unitSquare, N.plaque c p ∈ Γ '' Γ.dom) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (v : ℝ × ℝ) : squareDeriv (N.plaque c) q v = Γ.diff (Γ.inv (N.plaque c q))
      (fderivWithin ℝ (Γ.inv ∘ N.plaque c) unitSquare q v) := by
  set g := Γ.inv ∘ N.plaque c with hg
  have hgs : ContDiffWithinAt ℝ ∞ g unitSquare q :=
    ((Γ.contMDiffAt_inv (hc q hq)).comp_contMDiffWithinAt q
      (N.plaque_contMDiffOn c q hq)).contDiffWithinAt
  have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Γ ∘ g) unitSquare q
      ((Γ.diff (g q)).comp (fderivWithin ℝ g unitSquare q)) :=
    (Γ.mdifferentiableAt (Γ.inv_mem (hc q hq))).hasMFDerivAt.comp_hasMFDerivWithinAt q
      ((hgs.differentiableWithinAt (by simp)).hasFDerivWithinAt.hasMFDerivWithinAt)
  have hS := ((uniqueDiffOn_Icc zero_lt_one).prod
    (uniqueDiffOn_Icc (zero_lt_one (α := ℝ)))) q hq
  exact congrArg (fun L => L v) ((h1.congr_of_eventuallyEq
    (eventually_nhdsWithin_of_forall fun p hp => (Γ.apply_inv (hc p hp)).symm)
    (Γ.apply_inv (hc q hq)).symm).mfderivWithin hS.uniqueMDiffWithinAt :)

/-- A ribbon over the rectangle up to its end is a regular curve in the plane of the chart. -/
theorem IsStripPart.deriv_coord (h : IsStripPart Γ N a b) {r : Fin N.graph.ribbons} {s₀ : ℝ}
    (h₀ : 0 ≤ s₀) (h₁ : s₀ < 1)
    (hin : ∀ u ∈ Icc s₀ 1, (N.strand r u).1 ∈ Γ '' columnRect) {s : ℝ} (hs : s ∈ Icc s₀ 1) :
    derivWithin (fun u => Γ.inv (N.strand r u).1) (Icc s₀ 1) s ≠ 0 ∧
      curveVelocity (N.strand r) s = (Γ.diff (Γ.inv (N.strand r s).1)
        (derivWithin (fun u => Γ.inv (N.strand r u).1) (Icc s₀ 1) s), 0) := by
  have hsub : Icc s₀ 1 ⊆ Icc 0 1 := Icc_subset_Icc_left h₀
  have hd := image_mono Γ.rect_subset (hin s hs)
  set g : ℝ → ℝ × ℝ := fun u => Γ.inv (N.strand r u).1 with hg
  have hgd : HasDerivWithinAt g (derivWithin g (Icc s₀ 1) s) (Icc s₀ 1) s :=
    (((contDiffWithinAt_coord N (hsub hs) hd).mono hsub).differentiableWithinAt
      (by simp)).hasDerivWithinAt
  have hev : ∀ u ∈ Icc s₀ 1, N.strand r u = (Γ (g u), 0) := fun u hu =>
    Prod.ext (Γ.apply_inv (image_mono Γ.rect_subset (hin u hu))).symm
      (h.slice r u (hsub hu) (hin u hu)).1
  have hv : curveVelocity (N.strand r) s =
      (Γ.diff (g s) (derivWithin g (Icc s₀ 1) s), 0) := by
    have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (Γ ∘ g) (Icc s₀ 1) s
        ((Γ.diff (g s)).comp
          (ContinuousLinearMap.toSpanSingleton ℝ (derivWithin g (Icc s₀ 1) s))) :=
      (Γ.mdifferentiableAt (Γ.inv_mem hd)).hasMFDerivAt.comp_hasMFDerivWithinAt s
        hgd.hasFDerivWithinAt.hasMFDerivWithinAt
    have hus : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc s₀ 1) s :=
      (uniqueDiffOn_Icc h₁ s hs).uniqueMDiffWithinAt
    unfold curveVelocity
    rw [← ((N.strand_contMDiffOn r s (hsub hs)).mdifferentiableWithinAt
      (by simp)).mfderivWithin_mono hus hsub]
    erw [((h1.prodMk (hasMFDerivWithinAt_const (0 : ℝ) _ s)).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall hev) (hev s hs)).mfderivWithin hus]
    exact Prod.ext (congrArg (Γ.diff (g s)) (one_smul ℝ _)) rfl
  refine ⟨fun e => ?_, hv⟩
  have hind := (LinearIndependent.pair_iff.1 (N.framing_independent r s (hsub hs))) 1 0
  rw [hv, e, map_zero] at hind
  exact one_ne_zero (hind (by simp)).1

/-- Below some height there are no coupons of the square and only the lines of the bottom. -/
theorem IsStripPart.exists_low (h : IsStripPart Γ N a b) : ∃ e ∈ Ioo (0 : ℝ) 1,
    (∀ q ∈ columnRect, q.2 ≤ e → Γ q ∈ N.trace → q.1 ∈ range b) ∧
      ∀ c, N.plaque c '' unitSquare ⊆ Γ '' openSquare →
        ∀ q ∈ unitSquare, e < (Γ.inv (N.plaque c q)).2 := by
  obtain ⟨ε, hε, hstr⟩ := h.straight
  have hsub : openSquare ⊆ Γ.dom := openSquare_subset_columnRect.trans Γ.rect_subset
  have hc' : ∀ c : {c // N.plaque c '' unitSquare ⊆ Γ '' openSquare},
      ∀ q ∈ unitSquare, Γ.inv (N.plaque c.1 q) ∈ openSquare := fun c q hq => by
    obtain ⟨p, hp, he⟩ := c.2 (mem_image_of_mem _ hq)
    rwa [← he, Γ.inv_apply (hsub hp)]
  set K := ⋃ c : {c // N.plaque c '' unitSquare ⊆ Γ '' openSquare},
    (fun q => Γ.inv (N.plaque c.1 q)) '' unitSquare with hK
  have hKc : IsCompact K := isCompact_iUnion fun c =>
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn fun q hq =>
      (Γ.contMDiffAt_inv (image_mono hsub (c.2 (mem_image_of_mem _ hq)))).continuousAt
        |>.comp_continuousWithinAt ((N.plaque_contMDiffOn c.1 q hq).continuousWithinAt)
  obtain ⟨t, ht, hmin⟩ := hKc.exists_forall_le' (f := Prod.snd) continuous_snd.continuousOn
    (a := 0) fun p hp => by
      obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
      exact (hc' c q hq).2.1
  refine ⟨min (min ε (t / 2)) (1 / 2), ⟨lt_min (lt_min hε (half_pos ht)) one_half_pos,
    (min_le_right _ _).trans_lt one_half_lt_one⟩, fun q hq hqe hqT => ?_, fun c hc q hq => ?_⟩
  · exact ((hstr q hq).2 (hqe.trans ((min_le_left _ _).trans (min_le_left _ _)))).1 hqT
  · exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt
      ((half_lt_self ht).trans_le (hmin _ (mem_iUnion.2 ⟨⟨c, hc⟩, mem_image_of_mem _ hq⟩)))

/-- The ribbon `r` is the part right of the line: from `s₀` on it is over the rectangle, rising up
to the height `e`, reached at `s₁`, and then above it in the square, until it ends at the bottom
of the coupon `c`. -/
structure IsStripLeg (Γ : ColumnChart X) (N : Network X) (ℓ e : ℝ) (r : Fin N.graph.ribbons)
    (c : Fin N.graph.coupons) (s₀ s₁ : ℝ) : Prop where
  nonneg : 0 ≤ s₀
  start_lt : s₀ < s₁
  start_lt_one : s₁ < 1
  mem_rect : ∀ s ∈ Icc s₀ 1, (N.strand r s).1 ∈ Γ '' columnRect
  right : ∀ s ∈ Icc s₀ 1, (Γ.inv (N.strand r s).1).1 ∈ Ioo ℓ 1
  only : ∀ r', ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r' s).1 ∈ Γ '' columnRect →
    ℓ < (Γ.inv (N.strand r' s).1).1 → r' = r ∧ s₀ ≤ s
  low : ∀ s ∈ Icc s₀ s₁,
    (Γ.inv (N.strand r s).1).2 ≤ e ∧
      0 < (derivWithin (fun u => Γ.inv (N.strand r u).1) (Icc s₀ 1) s).2
  start_height : (Γ.inv (N.strand r s₁).1).2 = e
  high : ∀ s ∈ Ioc s₁ 1, (Γ.inv (N.strand r s).1).2 ∈ Ioo e 1
  coupon_inside : N.plaque c '' unitSquare ⊆ Γ '' openSquare
  ends : ∃ x₀ ∈ Ioo (0 : ℝ) 1, ∃ x ∈ Ioo x₀ 1,
    CrossesLine (Γ.inv ∘ N.plaque c) ℓ x₀ ∧
      Γ.inv (N.strand r 1).1 = Γ.inv (N.plaque c (x, 0)) ∧ ∃ α : ℝ, ∃ β > (0 : ℝ),
        derivWithin (fun u => Γ.inv (N.strand r u).1) (Icc s₀ 1) 1 =
          α • fderivWithin ℝ (Γ.inv ∘ N.plaque c) unitSquare (x, 0) (1, 0) +
            β • fderivWithin ℝ (Γ.inv ∘ N.plaque c) unitSquare (x, 0) (0, 1)

namespace IsHalfStrip

/-- There is only one place at the bottom right of the line. -/
theorem bottom_unique (h : IsHalfStrip Γ N a b ℓ src tgt) {i j : Fin m} (hi : ℓ < b i)
    (hj : ℓ < b j) : i = j := by
  have hm : m ≤ 2 := by
    by_cases hex : ∃ c β, N.kind c = .boundaryField β ∧
        N.plaque c '' unitSquare ⊆ Γ '' openSquare
    · obtain ⟨c, β, hk, hc⟩ := hex
      exact (h.field c β hk hc).2.2.1.le
    · exact (h.no_field fun c β hk hc => hex ⟨c, β, hk, hc⟩).1.le.trans one_le_two
  have hne : ∀ {k : Fin m}, ℓ < b k → k.1 = 1 := fun {k} hk => by
    have : k.1 ≠ 0 := fun e => hk.ne' ((h.bottom_line k).1 e)
    have := k.2
    omega
  exact Fin.ext ((hne hi).trans (hne hj).symm)

/-- Right of the line a ribbon over the rectangle meets its edge only at the bottom, at a place. -/
theorem right_edge (h : IsHalfStrip Γ N a b ℓ src tgt) {r : Fin N.graph.ribbons} {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (huR : (N.strand r u).1 ∈ Γ '' columnRect)
    (hright : ℓ < (Γ.inv (N.strand r u).1).1)
    (hcl : u ∈ closure (Icc (0 : ℝ) 1 \ {v | (N.strand r v).1 ∈ Γ '' columnRect})) :
    ∃ i, ℓ < b i ∧ Γ.inv (N.strand r u).1 = (b i, -1) := by
  obtain ⟨q, hq, hqe⟩ := huR
  rw [← hqe, Γ.inv_apply (Γ.rect_subset hq)] at hright ⊢
  have hqT : Γ q ∈ N.trace := Or.inr (mem_iUnion.2 ⟨r, u, hu, hqe.symm⟩)
  have hx := h.strip.inside q hq hqT
  obtain ⟨ε, hε, hstr⟩ := h.strip.straight
  have hfar : q.2 ∉ Ioo (-1 : ℝ) 2 := fun ht => by
    have hI := rectInterior_subset.trans Γ.rect_subset
    obtain ⟨W, hWo, huW, hW⟩ := mem_nhdsWithin.1
      (((continuous_fst.comp_continuousOn (N.strand_contMDiffOn r).continuousOn) u
        hu).preimage_mem_nhdsWithin ((Γ.isOpen_image (isOpen_Ioo.prod isOpen_Ioo) hI).mem_nhds
          (show (N.strand r u).1 ∈ Γ '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 2) from
            ⟨q, ⟨hx, ht⟩, hqe⟩)))
    obtain ⟨v, hvW, hv, hvR⟩ := mem_closure_iff.1 hcl W hWo huW
    exact hvR (image_mono rectInterior_subset (hW ⟨hvW, hv⟩))
  have h1 := hq.2.1
  have h2 := hq.2.2
  rcases not_and_or.1 hfar with hlo | hhi
  · have ht : q.2 = -1 := le_antisymm (not_lt.1 hlo) h1
    obtain ⟨i, hi⟩ := ((hstr q hq).2 (by linarith)).1 hqT
    exact ⟨i, hi.symm ▸ hright, Prod.ext hi.symm ht⟩
  · obtain ⟨i, hi⟩ := ((hstr q hq).1 (by linarith [not_lt.1 hhi])).1 hqT
    rcases h.top_line i with hlt | ⟨heq, -⟩ <;> linarith

/-- **The leg.**  A point right of the line is on the one ribbon there. -/
theorem exists_leg (h : IsHalfStrip Γ N a b ℓ src tgt) {e : ℝ} (he : e ∈ Ioo (0 : ℝ) 1)
    (hlow : ∀ q ∈ columnRect, q.2 ≤ e → Γ q ∈ N.trace → q.1 ∈ range b)
    (hhigh : ∀ c, N.plaque c '' unitSquare ⊆ Γ '' openSquare →
      ∀ q ∈ unitSquare, e < (Γ.inv (N.plaque c q)).2)
    {r' : Fin N.graph.ribbons} {s' : ℝ} (hs' : s' ∈ Icc (0 : ℝ) 1)
    (hR' : (N.strand r' s').1 ∈ Γ '' columnRect)
    (hright' : ℓ < (Γ.inv (N.strand r' s').1).1) :
    ∃ r c s₀ s₁, IsStripLeg Γ N ℓ e r c s₀ s₁ := by
  set K := fun r => Icc (0 : ℝ) 1 ∩ {v | (N.strand r v).1 ∈ Γ '' columnRect} with hKdef
  have hKc : ∀ r, IsClosed (K r) := fun r =>
    ((continuous_fst.comp_continuousOn (N.strand_contMDiffOn r).continuousOn)
      ).preimage_isClosed_of_isClosed isClosed_Icc Γ.isCompact_image_rect.isClosed
  have hside : ∀ {r : Fin N.graph.ribbons} {s v : ℝ}, s ∈ K r → v ∈ K r →
      ℓ < (Γ.inv (N.strand r s).1).1 → ℓ < (Γ.inv (N.strand r v).1).1 := fun {r s v} hs hv hl =>
    (h.right r v hv.1 hv.2).1 ((h.right r s hs.1 hs.2).2 hl)
  -- the crossing of the bottom before any point on the right
  have hin : ∀ {r s}, s ∈ K r → ℓ < (Γ.inv (N.strand r s).1).1 →
      ∃ u ∈ Icc (0 : ℝ) s, Icc u s ⊆ K r ∧
        ∃ i, ℓ < b i ∧ Γ.inv (N.strand r u).1 = (b i, -1) := fun {r s} hs hl => by
    obtain ⟨β, hβ⟩ := (h.right r s hs.1 hs.2).2 hl
    obtain ⟨u, hu, hsub, hcl⟩ := exists_entrance (hKc r)
      (fun h0 => h.leg_start β r hβ h0.2) hs hs.1.1
    have huK := hsub (left_mem_Icc.2 hu.2)
    exact ⟨u, Ioc_subset_Icc_self hu, hsub, h.right_edge huK.1 huK.2 (hside hs huK hl)
      (closure_mono (fun v (hv : v ∈ Icc 0 s \ K r) =>
        (⟨⟨hv.1.1, hv.1.2.trans hs.1.2⟩, fun hR => hv.2 ⟨⟨hv.1.1, hv.1.2.trans hs.1.2⟩, hR⟩⟩ :
          v ∈ Icc (0 : ℝ) 1 \ {v | (N.strand r v).1 ∈ Γ '' columnRect})) hcl)⟩
  obtain ⟨s₀, hs₀, hsub', i, hi, hκ₀⟩ := hin (r := r') ⟨hs', hR'⟩ hright'
  have hs₀K : s₀ ∈ K r' := hsub' (left_mem_Icc.2 hs₀.2)
  have hinj : ∀ {r₁ r₂ u v}, u ∈ K r₁ → v ∈ K r₂ →
      Γ.inv (N.strand r₁ u).1 = Γ.inv (N.strand r₂ v).1 → r₁ = r₂ ∧ u = v :=
    fun {r₁ r₂ u v} hu hv e => by
      have e' := congrArg Γ e
      rw [Γ.apply_inv (image_mono Γ.rect_subset hu.2),
        Γ.apply_inv (image_mono Γ.rect_subset hv.2)] at e'
      exact N.strand_injective r₁ r₂ u hu.1 v hv.1 (Prod.ext e'
        ((h.strip.slice r₁ u hu.1 hu.2).1.trans (h.strip.slice r₂ v hv.1 hv.2).1.symm))
  have honly : ∀ r s, s ∈ K r → ℓ < (Γ.inv (N.strand r s).1).1 →
      r = r' ∧ s₀ ≤ s ∧ Icc s₀ s ⊆ K r' := fun r s hs hl => by
    obtain ⟨u, hu, hsub, j, hj, hκ⟩ := hin hs hl
    obtain ⟨rfl, rfl⟩ := hinj (hsub (left_mem_Icc.2 hu.2)) hs₀K
      (by rw [hκ, hκ₀, h.bottom_unique hj hi])
    exact ⟨rfl, hu.2, hsub⟩
  -- it goes on upwards
  have hbR : (b i, (0 : ℝ)) ∈ columnRect :=
    rectInterior_subset (h.strip.line_mem_interior (top := false) ⟨i, rfl⟩
      (level_mem_lineSpan false))
  obtain ⟨r₂, s₂, hs₂, hpt₂⟩ := h.strip.exists_strand_line (top := false)
    (⟨i, rfl⟩ : b i ∈ places a b false) (level_mem_lineSpan false)
  have hp₂ : (N.strand r₂ s₂).1 = Γ (b i, 0) := congrArg Prod.fst hpt₂
  have hs₂K : s₂ ∈ K r₂ := ⟨hs₂, show (N.strand r₂ s₂).1 ∈ _ from hp₂ ▸ mem_image_of_mem Γ hbR⟩
  have hκ₂ : Γ.inv (N.strand r₂ s₂).1 = (b i, 0) := by
    rw [hp₂, Γ.inv_apply (Γ.rect_subset hbR)]
  obtain ⟨rfl, h02, hsub₂⟩ := honly r₂ s₂ hs₂K (hκ₂.symm ▸ hi)
  have h02' : s₀ < s₂ := h02.lt_of_ne fun e => by
    rw [e, hκ₂] at hκ₀
    simp at hκ₀
  have h₀ : ℓ < (Γ.inv (N.strand r₂ s₀).1).1 := hκ₀.symm ▸ hi
  -- and stays over the rectangle
  have hall : ∀ v ∈ Icc s₀ 1, v ∈ K r₂ := fun v hv => by
    by_contra hvK
    rcases le_or_gt v s₂ with hle | hlt
    · exact hvK (hsub₂ ⟨hv.1, hle⟩)
    · obtain ⟨u, hu, huK, hcl⟩ := exists_exit (hKc r₂) hs₂K hvK hlt.le
      obtain ⟨j, hj, hκ⟩ := h.right_edge huK.1 huK.2 (hside hs₀K huK h₀)
        (closure_mono (fun w (hw : w ∈ Icc s₂ v \ K r₂) =>
          (⟨⟨hs₂.1.trans hw.1.1, hw.1.2.trans hv.2⟩, fun hR =>
            hw.2 ⟨⟨hs₂.1.trans hw.1.1, hw.1.2.trans hv.2⟩, hR⟩⟩ :
          w ∈ Icc (0 : ℝ) 1 \ {v | (N.strand r₂ v).1 ∈ Γ '' columnRect})) hcl)
      obtain ⟨-, rfl⟩ := hinj huK hs₀K (by rw [hκ, hκ₀, h.bottom_unique hj hi])
      exact hu.1.not_gt h02'
  have h01 : s₀ ≤ 1 := h02.trans hs₂.2
  set κ := fun u => Γ.inv (N.strand r₂ u).1 with hκdef
  have hrt : ∀ v ∈ Icc s₀ 1, (κ v).1 ∈ Ioo ℓ 1 ∧ κ v ∈ columnRect ∧ Γ (κ v) ∈ N.trace :=
    fun v hv => by
      obtain ⟨⟨hvI, hvR⟩, hl⟩ := hall v hv, hside hs₀K (hall v hv) h₀
      obtain ⟨q, hq, hqe⟩ := hvR
      have hκv : κ v = q := (congrArg Γ.inv hqe.symm).trans (Γ.inv_apply (Γ.rect_subset hq))
      have hT : Γ q ∈ N.trace := Or.inr (mem_iUnion.2 ⟨r₂, v, hvI, hqe.symm⟩)
      rw [hκv]
      exact ⟨⟨by rw [← hκv]; exact hl, (h.strip.inside q hq hT).2⟩, hq, hT⟩
  have hline : ∀ v ∈ Icc s₀ 1, (κ v).2 ≤ e → (κ v).1 = b i := fun v hv hve => by
    obtain ⟨j, hj⟩ := hlow _ (hrt v hv).2.1 hve (hrt v hv).2.2
    obtain rfl := h.bottom_unique (i := j) (j := i) (hj.symm ▸ (hrt v hv).1.1) hi
    exact hj.symm
  -- the coupon at its end
  obtain ⟨β, c, hk, hget⟩ := (h.right r₂ s₀ hs₀K.1 hs₀K.2).2 h₀
  obtain ⟨xs, -, hxs, hF⟩ := N.legs_attached c false
  obtain ⟨hi₁, hget'⟩ := List.getElem?_eq_some_iff.1 hget
  obtain ⟨hlen, hall₂⟩ := List.forall₂_iff_get.1 hF
  have hat := hall₂ 1 hi₁ (hlen ▸ hi₁)
  simp only [List.get_eq_getElem, hget'] at hat
  set x := xs[1]'(hlen ▸ hi₁)
  have hx : x ∈ Ioo (0 : ℝ) 1 := hxs x (List.getElem_mem _)
  have hxq : ((x, 0) : ℝ × ℝ) ∈ unitSquare :=
    ⟨Ioo_subset_Icc_self hx, le_rfl, zero_le_one⟩
  obtain ⟨hend, ⟨α, βc, hβc, hvel⟩, -⟩ := hat
  simp only [level, outward, if_true, Bool.false_eq_true, if_false] at hend hvel
  have h1mem : (1 : ℝ) ∈ Icc s₀ 1 := right_mem_Icc.2 h01
  have hpl : (N.strand r₂ 1).1 = N.plaque c (x, 0) := congrArg Prod.fst hend
  have hc : N.plaque c '' unitSquare ⊆ Γ '' openSquare :=
    (h.strip.coupon c).resolve_right fun hdis =>
      hdis.notMem_of_mem_left (mem_image_of_mem _ hxq) (hpl ▸ (hall 1 h1mem).2)
  have hcd : ∀ p ∈ unitSquare, N.plaque c p ∈ Γ '' Γ.dom := fun p hp =>
    image_mono (openSquare_subset_columnRect.trans Γ.rect_subset) (hc (mem_image_of_mem _ hp))
  have hκ1 : κ 1 = Γ.inv (N.plaque c (x, 0)) := congrArg Γ.inv hpl
  obtain ⟨x₀, hx₀, hcr⟩ : ∃ x₀ ∈ Ioo (0 : ℝ) 1, CrossesLine (Γ.inv ∘ N.plaque c) ℓ x₀ := by
    rcases h.coupon c hc with ⟨-, hleft⟩ | ⟨-, x₀, hx₀, hcr, -⟩
    · exact absurd (hκ1 ▸ (hrt 1 h1mem).1.1) (hleft _ hxq).not_gt
    · exact ⟨x₀, hx₀, hcr⟩
  have hxx : x₀ < x :=
    (hcr.lt_iff hxq).1 (show ℓ < (Γ.inv (N.plaque c (x, 0))).1 from hκ1 ▸ (hrt 1 h1mem).1.1)
  -- where it reaches the height `e`
  have hκc : ContinuousOn κ (Icc s₀ 1) := fun v hv =>
    ((contDiffWithinAt_coord N (hall v hv).1
      (image_mono Γ.rect_subset (hall v hv).2)).continuousWithinAt).mono
      (Icc_subset_Icc_left hs₀K.1.1)
  have he1 : e < (κ 1).2 := hκ1 ▸ hhigh c hc _ hxq
  have he0 : (κ s₀).2 < e := by
    rw [hκdef]; simp only; rw [hκ₀]; linarith [he.1]
  set Y : Set ℝ := {v ∈ Icc s₀ 1 | e ≤ (κ v).2}
  have hYc : IsCompact Y := isCompact_Icc.of_isClosed_subset
    ((hκc.snd.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici : IsClosed _))
    inter_subset_left
  obtain ⟨s₁, ⟨hs₁, hs₁e⟩, hleast⟩ := hYc.exists_isLeast ⟨1, h1mem, he1.le⟩
  have hs₁eq : (κ s₁).2 = e := by
    obtain ⟨v, hv, hve⟩ := intermediate_value_Icc hs₁.1
      (hκc.snd.mono (Icc_subset_Icc_right hs₁.2)) (show e ∈ Icc _ _ from ⟨he0.le, hs₁e⟩)
    obtain rfl := le_antisymm hv.2 (hleast ⟨⟨hv.1, hv.2.trans hs₁.2⟩, hve.ge⟩)
    exact hve
  have hlt₀ : s₀ < s₁ := hs₁.1.lt_of_ne fun e' => by rw [← e'] at hs₁eq; linarith
  have hlt₁ : s₁ < 1 := hs₁.2.lt_of_ne fun e' => by rw [e'] at hs₁eq; linarith
  have hbelow : ∀ v ∈ Icc s₀ s₁, (κ v).2 ≤ e := fun v hv => by
    by_contra hcon
    have hlast := le_antisymm hv.2 (hleast ⟨⟨hv.1, hv.2.trans hlt₁.le⟩, (not_le.1 hcon).le⟩)
    rw [hlast, hs₁eq] at hcon
    exact hcon le_rfl
  have hsub₁ : Icc s₀ s₁ ⊆ Icc s₀ 1 := Icc_subset_Icc_right hlt₁.le
  have hx₁ : ∀ v ∈ Icc s₀ s₁, (κ v).1 = b i := fun v hv => hline v (hsub₁ hv) (hbelow v hv)
  have hmono : StrictMonoOn (fun v => (κ v).2) (Icc s₀ s₁) :=
    (hκc.snd.mono hsub₁).strictMonoOn_of_injOn_Icc hlt₀.le (he0.le.trans hs₁eq.ge)
      fun u hu v hv e' => (hinj (hall u (hsub₁ hu)) (hall v (hsub₁ hv))
        (Prod.ext ((hx₁ u hu).trans (hx₁ v hv).symm) e')).2
  have hder : ∀ v ∈ Icc s₀ 1, HasDerivWithinAt κ (derivWithin κ (Icc s₀ 1) v) (Icc s₀ 1) v :=
    fun v hv => (((contDiffWithinAt_coord N (hall v hv).1
      (image_mono Γ.rect_subset (hall v hv).2)).mono
        (Icc_subset_Icc_left hs₀K.1.1)).differentiableWithinAt (by simp)).hasDerivWithinAt
  refine ⟨r₂, c, s₀, s₁, hs₀K.1.1, hlt₀, hlt₁, fun v hv => (hall v hv).2,
    fun v hv => (hrt v hv).1, fun r v hv hR hl => ⟨(honly r v ⟨hv, hR⟩ hl).1,
      (honly r v ⟨hv, hR⟩ hl).2.1⟩, fun v hv => ⟨hbelow v hv, ?_⟩, hs₁eq, fun v hv => ?_, hc,
    x₀, hx₀, x, ⟨hxx, hx.2⟩, hcr, hκ1, ?_⟩
  · have hu := uniqueDiffOn_Icc hlt₀ v hv
    have hd2 : (derivWithin (fun v => (κ v).2) (Icc s₀ s₁) v) =
        (derivWithin κ (Icc s₀ 1) v).2 :=
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt v
        (hder v (hsub₁ hv))).mono hsub₁).derivWithin hu
    have hd1 : (derivWithin κ (Icc s₀ 1) v).1 = 0 :=
      hu.eq_deriv _ (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt v
        (hder v (hsub₁ hv))).mono hsub₁)
        ((hasDerivWithinAt_const v (Icc s₀ s₁) (b i)).congr hx₁ (hx₁ v hv))
    refine lt_of_le_of_ne (hd2 ▸ hmono.monotoneOn.derivWithin_nonneg) fun e' => ?_
    exact (h.strip.deriv_coord hs₀K.1.1 (hlt₀.trans hlt₁) (fun u hu => (hall u hu).2)
      (hsub₁ hv)).1 (Prod.ext hd1 e'.symm)
  · have hvI : v ∈ Icc s₀ 1 := ⟨hlt₀.le.trans hv.1.le, hv.2⟩
    refine ⟨?_, ?_⟩
    · by_contra hcon
      have hm := (hrt v hvI).2.1.2.1
      obtain ⟨u, hu, hue⟩ := intermediate_value_Icc hlt₀.le (hκc.snd.mono hsub₁)
        (show (κ v).2 ∈ Icc _ _ from ⟨by
          rw [show κ s₀ = _ from hκ₀]; exact hm, hs₁eq.symm ▸ not_lt.1 hcon⟩)
      have huv := (hinj (hall u (hsub₁ hu)) (hall v hvI) (Prod.ext
        ((hx₁ u hu).trans (hline v hvI (not_lt.1 hcon)).symm) hue)).2
      exact hv.1.not_ge (huv ▸ hu.2)
    · by_contra hcon
      obtain ⟨ε, hε, hstr⟩ := h.strip.straight
      obtain ⟨j, hj⟩ := ((hstr _ (hrt v hvI).2.1).1
        (by linarith [not_lt.1 hcon])).1 (hrt v hvI).2.2
      have := (hrt v hvI).1.1
      rcases h.top_line j with hj' | ⟨hj', -⟩ <;> linarith
  · refine ⟨-α, βc, hβc, (Γ.bijective_diff
      (Γ.rect_subset (hrt 1 h1mem).2.1)).1 ?_⟩
    have hv1 := (h.strip.deriv_coord hs₀K.1.1 (hlt₀.trans hlt₁)
      (fun u hu => (hall u hu).2) h1mem).2
    have hvel' := congrArg Prod.fst hvel
    rw [hv1] at hvel'
    simp only [squareDeriv_eq_diff hcd hxq] at hvel'
    rw [← hκ1] at hvel'
    simp only [neg_smul, one_smul, mul_neg, mul_one, Prod.fst_neg] at hvel'
    rw [map_add, map_smul, map_smul, ← neg_neg (Γ.diff (κ 1) _), hvel', neg_add, neg_neg,
      neg_smul]

end IsHalfStrip

end DefectTQFT.FRS

end
