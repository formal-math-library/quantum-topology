/-
The input of the static construction made from a capped body.
-/
import Canon.Lemmas.DiscEmbedding.Good.CopyBody.Coincidences
import Canon.Lemmas.DiscEmbedding.Good.CopyLift

/-!
# The static construction's input from a capped body

A capped body downstairs, with radii of thinner tubes, is for every small size an input of the
static construction for the trivial group; lifting it gives the input upstairs.  Its plumbings are
those of the caps, finitely many, none its own reversal and far apart on every cap.

## Main definitions

* `DiscEmbedding.CappedBody.Radii.IsFit`: the facts needed of a size.
* `DiscEmbedding.CappedBody.Radii.input`: the input.

## Main results

* `DiscEmbedding.CappedBody.Radii.eventually_isFit`.
* `DiscEmbedding.CappedBody.Radii.finite_capSites`, `revSite_ne`, `sep_capSites`.
-/

open Set Metric Function Filter Complex Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] {κ : Type} {B : CappedBody J M κ}

namespace CappedBody.Radii

variable (R : B.Radii)

/-- **A fit size**: within the bounds, and with only the coincidences of the static
construction. -/
structure IsFit (δ : ℝ) : Prop where
  small : R.IsSmall δ
  inj_root : ∀ u u' : R.RootSpace × ℂ, squareNorm u.2 < δ → squareNorm u'.2 < δ →
    R.rootMap u = R.rootMap u' → u = u'
  child_child : ∀ c c' (u : R.ChildSpace c × ℂ) (u' : R.ChildSpace c' × ℂ),
    squareNorm u.2 < δ → squareNorm u'.2 < δ →
    R.childMap c u = R.childMap c' u' → (∃ h : c' = c, u = h ▸ u') ∨
      c' = (c.1, !c.2) ∧ ∃ z ∈ torusSquare, ∃ t : ℝ, |z.re| < δ ∧ |z.im| < δ ∧
        u.1 = R.childRim c (alongCoord c.2 z) 0 ∧ u.2 = ⟨acrossCoord c.2 z, t⟩ ∧
        u'.1 = R.childRim c' (alongCoord c'.2 z) 0 ∧ u'.2 = ⟨acrossCoord c'.2 z, t⟩
  child_root : ∀ c (u : R.ChildSpace c × ℂ) (u' : R.RootSpace × ℂ),
    squareNorm u.2 < δ → squareNorm u'.2 < δ → R.childMap c u = R.rootMap u' →
      ∃ z ∈ torusSquare, |acrossCoord c.2 z| < δ ∧ 0 ≤ (sideFlip c.2 u'.2).re ∧
        u'.1 = R.rootTorus c.1 z ∧
        u.1 = R.childRim c (alongCoord c.2 z) (sideFlip c.2 u'.2).re ∧
        u.2 = ⟨acrossCoord c.2 z, u'.2.im⟩
  cap_root : ∀ k (u : ℂ × ℂ) (u' : R.RootSpace × ℂ),
    ‖u.1‖ ≤ 1 → squareNorm u.2 < δ → squareNorm u'.2 < δ → R.capMap k u ≠ R.rootMap u'
  cap_child : ∀ k c (u : ℂ × ℂ) (u' : R.ChildSpace c × ℂ),
    ‖u.1‖ ≤ 1 → squareNorm u.2 < δ → squareNorm u'.2 < δ →
    R.capMap k u = R.childMap c u' → ∃ h : c = k.1, ∃ z ∈ torusSquare,
      |acrossCoord k.2.2 z| < δ ∧ 0 ≤ (sideFlip k.2.2 u'.2).re ∧
      (h ▸ u'.1) = R.childTorus k.1 k.2.1 z ∧
      u.1 = collarPoint (alongCoord k.2.2 z) (sideFlip k.2.2 u'.2).re ∧
      u.2 = ⟨acrossCoord k.2.2 z, u'.2.im⟩
  cap_cap : ∀ k k' (u u' : ℂ × ℂ),
    ‖u.1‖ ≤ 1 → squareNorm u.2 < δ → ‖u'.1‖ ≤ 1 → squareNorm u'.2 < δ →
    R.capMap k u = R.capMap k' u' → (k = k' ∧ u = u') ∨
      (∃ x y b, (k, x, k', y, (), b) ∈ R.capSites ∧ squareNorm (u.1 - x) < δ ∧
        (u'.1 - y, u'.2) = plumbSwap b (u.1 - x, u.2)) ∨
      k' = ⟨k.1, k.2.1, !k.2.2⟩ ∧ ∃ z ∈ torusSquare, ∃ t : ℝ, |z.re| < δ ∧ |z.im| < δ ∧
        u.1 = collarPoint (alongCoord k.2.2 z) 0 ∧ u.2 = ⟨acrossCoord k.2.2 z, t⟩ ∧
        u'.1 = collarPoint (alongCoord k'.2.2 z) 0 ∧ u'.2 = ⟨acrossCoord k'.2.2 z, t⟩

/-- **Every small size is fit.** -/
theorem eventually_isFit [T2Space M] [Finite κ] : ∀ᶠ δ in 𝓝[>] (0 : ℝ), R.IsFit δ := by
  filter_upwards [R.eventually_isSmall, R.eventually_injective, R.eventually_child_child,
    R.eventually_child_root, R.eventually_cap_root, R.eventually_cap_child, R.eventually_cap_cap]
    with δ h1 h2 h3 h4 h5 h6 h7
  exact ⟨h1, h2.1, h3, h4, h5, h6, h7⟩

variable {R} {δ : ℝ}

theorem norm_le_two_mul_of_lt {w : ℂ} (hw : squareNorm w < δ) : ‖w‖ ≤ 2 * δ :=
  (norm_le_two_mul_squareNorm w).trans (by linarith)

/-- The parts of a plumbing. -/
theorem of_mem_capSites {k k' : Σ c, B.ChildPair c × Bool} {x y : ℂ} {g : Unit} {b : Bool}
    (h : (k, x, k', y, g, b) ∈ R.capSites) :
    k' = k ∧ ∃ e ∈ (B.cap k.1.2 k.2.2).pairs, e.1.1 = B.capIndex k ∧
      b = (B.cap k.1.2 k.2.2).sign e ∧
        ((x = e.1.2 ∧ y = e.2.2) ∨ (x = e.2.2 ∧ y = e.1.2)) := by
  obtain ⟨e, he, hi, hk, hb, hcase⟩ := h
  exact ⟨hk, e, he, hi, hb, hcase⟩

/-- At a plumbing the two sheets of a cap coincide by the swap. -/
theorem capMap_plumbed (hs : R.IsSmall δ) {k k' : Σ c, B.ChildPair c × Bool} {x y : ℂ} {g : Unit}
    {b : Bool} (h : (k, x, k', y, g, b) ∈ R.capSites) {u v : ℂ} (hu : squareNorm u < δ)
    (hv : squareNorm v < δ) :
    R.capMap k (x + u, v) = R.capMap k' (y + sheetFlip b v, sheetFlip b u) := by
  obtain ⟨hk, e, he, hi, rfl, hcase⟩ := of_mem_capSites h
  subst k'
  set D := B.cap k.1.2 k.2.2
  have hj : e.2.1 = B.capIndex k := (B.cap_self _ _ e he).symm.trans hi
  obtain ⟨hp, hq⟩ := D.norm_pairs e he
  have hR : 20 * δ ≤ D.radius := hs.le_cap _ _
  have hu' := norm_le_two_mul_of_lt hu
  have hv' := norm_le_two_mul_of_lt hv
  have h10 : ∀ {w : ℂ}, ‖w‖ ≤ 2 * δ → ‖sheetFlip (D.sign e) w‖ < D.radius ∧
      ‖w‖ < D.radius ∧ ‖w‖ ≤ 10 * δ := fun {w} hw => by
    rw [PlumbedDiscs.norm_sheetFlip]
    exact ⟨by linarith [hs.pos], by linarith [hs.pos], by linarith [hs.pos]⟩
  have hx : ‖x‖ + D.radius < 1 ∧ ‖y‖ + D.radius < 1 := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨hp, hq⟩, ⟨hq, hp⟩]
  have hl : collarLevel (B.capWidth k.1.2 k.2.2) (x + u) = 1 :=
    collarLevel_box hs hx.1 (by rw [add_sub_cancel_left]; exact (h10 hu').2.2)
  have hl' : collarLevel (B.capWidth k.1.2 k.2.2) (y + sheetFlip (D.sign e) v) = 1 :=
    collarLevel_box hs hx.2 (by
      rw [add_sub_cancel_left, PlumbedDiscs.norm_sheetFlip]; exact (h10 hv').2.2)
  simp only [capMap, hl, hl', bandFibre_one]
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h := D.plumbed e he u v (h10 hu').2.1 (h10 hv').2.1
    rw [hi, hj] at h
    exact h
  · have h := D.plumbed e he (sheetFlip (D.sign e) v) (sheetFlip (D.sign e) u) (h10 hv').1
      (h10 hu').1
    rw [hi, hj, sheetFlip_sheetFlip, sheetFlip_sheetFlip] at h
    exact h.symm

/-- The plumbings come in both orders. -/
theorem revSite_mem {k k' : Σ c, B.ChildPair c × Bool} {x y : ℂ} {g : Unit} {b : Bool}
    (h : (k, x, k', y, g, b) ∈ R.capSites) : (k', y, k, x, g⁻¹, b) ∈ R.capSites := by
  obtain ⟨hk, e, he, hi, hb, hcase⟩ := of_mem_capSites h
  subst k'
  exact ⟨e, he, hi, rfl, hb, hcase.symm.imp And.symm And.symm⟩

/-- A plumbing is none of its reversal. -/
theorem revSite_ne {s} (h : s ∈ R.capSites) : revSite s ≠ s := by
  obtain ⟨k, x, k', y, g, b⟩ := s
  obtain ⟨hk, e, he, hi, hb, hcase⟩ := of_mem_capSites h
  subst k'
  intro hrev
  have hxy : y = x := congrArg (fun t => t.2.1) hrev
  have h3 := ((B.cap k.1.2 k.2.2).separated e he e he).2.2 (B.cap_self _ _ e he)
  have h2 : e.2.2 = e.1.2 := by
    rcases hcase with ⟨hx, hy⟩ | ⟨hx, hy⟩
    exacts [hy.symm.trans (hxy.trans hx), hx.symm.trans (hxy.symm.trans hy)]
  rw [h2, sub_self, norm_zero] at h3
  linarith [(B.cap k.1.2 k.2.2).radius_pos]

variable (R) in
/-- The plumbings are finitely many. -/
theorem finite_capSites [Finite κ] : R.capSites.Finite := by
  have := finite_childPair (B := B)
  refine (Set.finite_iUnion fun k : Σ c, B.ChildPair c × Bool =>
    Set.Finite.biUnion (B.cap k.1.2 k.2.2).pairs.finite_toSet fun e _ =>
      (Set.toFinite ({(k, e.1.2, k, e.2.2, (), (B.cap k.1.2 k.2.2).sign e),
        (k, e.2.2, k, e.1.2, (), (B.cap k.1.2 k.2.2).sign e)} : Set _))).subset ?_
  rintro ⟨k, x, k', y, ⟨⟩, b⟩ h
  obtain ⟨hk, e, he, hi, rfl, hcase⟩ := of_mem_capSites h
  subst k'
  refine mem_iUnion.2 ⟨k, mem_iUnion₂.2 ⟨e, he, ?_⟩⟩
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- The boxes on one cap are far apart. -/
theorem sep_capSites (hs : R.IsSmall δ) {s t} (h : s ∈ R.capSites) (h' : t ∈ R.capSites)
    (hk : s.1 = t.1) (hne : s ≠ t) : 2 * δ < squareNorm (s.2.1 - t.2.1) := by
  obtain ⟨k, x, k₁, y, ⟨⟩, b⟩ := s
  obtain ⟨k', x', k₁', y', ⟨⟩, b'⟩ := t
  obtain ⟨hk₁, e, he, hi, rfl, hcase⟩ := of_mem_capSites h
  obtain ⟨hk₁', e', he', hi', rfl, hcase'⟩ := of_mem_capSites h'
  simp only at hk
  subst k₁ k₁' k'
  set D := B.cap k.1.2 k.2.2
  have hjj : e.1.1 = e'.1.1 := hi.trans hi'.symm
  have hs1 : e.1.1 = e.2.1 := B.cap_self _ _ e he
  have hs1' : e'.1.1 = e'.2.1 := B.cap_self _ _ e' he'
  have hR : 20 * δ ≤ D.radius := hs.le_cap _ _
  have key : ∀ {p q : ℂ}, 2 * D.radius < ‖p - q‖ → 2 * δ < squareNorm (p - q) := fun {p q} h => by
    linarith [norm_le_two_mul_squareNorm (p - q), hs.pos]
  obtain ⟨h1, h2, h3⟩ := D.separated e he e' he'
  obtain ⟨-, -, h3'⟩ := D.separated e' he' e he
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hcase' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact key (h1 hjj fun e0 => hne (by subst e0; rfl))
  · exact key (h3 (hjj.trans hs1'))
  · refine key ?_
    rw [norm_sub_rev]
    exact h3' (hjj.symm.trans hs1)
  · exact key (h2 (hs1.symm.trans (hjj.trans hs1')) fun e0 => hne (by subst e0; rfl))

variable (R)

/-- **The input of the static construction** downstairs, of a fit size. -/
def input [T2Space M] [Finite κ] (hδ : R.IsFit δ) : CopyInput Unit M where
  ι := B.Pair
  Ω₀ := R.RootSpace
  Ω₁ := R.ChildSpace
  J := B.ChildPair
  δ := δ
  φ₀ := R.rootMap
  φ₁ := R.childMap
  φ₂ := R.capMap
  σ := R.rootTorus
  τ := R.childTorus
  rim := R.childRim
  pairs := R.capSites
  δ_pos := ⟨hδ.small.pos, hδ.small.le.trans_lt (by norm_num)⟩
  continuous_φ₀ := continuous_rootMap.continuousOn
  continuous_φ₁ := continuousOn_childMap hδ.small
  continuous_φ₂ := continuousOn_capMap hδ.small
  eq_root_root _ u u' hu hu' he := ⟨rfl, hδ.inj_root u u' hu hu' he⟩
  eq_child_child _ c c' u u' hu hu' he := ⟨rfl, hδ.child_child c c' u u' hu hu' he⟩
  eq_child_root _ c u u' hu hu' he := ⟨rfl, hδ.child_root c u u' hu hu' he⟩
  eq_cap_root _ k u u' h₁ h₂ hu' := hδ.cap_root k u u' h₁ h₂ hu'
  eq_cap_child _ k c u u' h₁ h₂ hu' he := ⟨rfl, hδ.cap_child k c u u' h₁ h₂ hu' he⟩
  eq_cap_cap _ k k' u u' h₁ h₂ h₁' h₂' he := by
    rcases hδ.cap_cap k k' u u' h₁ h₂ h₁' h₂' he with h | h | h
    exacts [Or.inl ⟨rfl, h⟩, Or.inr (Or.inl h), Or.inr (Or.inr ⟨rfl, h⟩)]
  plumbed _ _ _ _ _ _ hs _ _ hu hv := capMap_plumbed hδ.small hs hu hv
  rev_mem _ _ _ _ _ _ hs := revSite_mem hs
  pairs_norm k x k' y g b hs := by
    obtain ⟨-, e, he, -, -, hcase⟩ := of_mem_capSites hs
    have h1 := hδ.small.le_cap k.1.2 k.2.2
    have h2 := hδ.small.pos
    obtain ⟨hp, hq⟩ := (B.cap k.1.2 k.2.2).norm_pairs e he
    rcases hcase with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> linarith
  glue_cap k z _ _ _ hz hρ ht := capMap_collarPoint hδ.small k hz hρ ht
  glue_child c z _ _ _ hz hρ ht := childMap_rim hδ.small c hz hρ ht
  σ_periodic pq z l hl :=
    congrArg (Sigma.mk pq.1.1.1) (TubedDiscs.stageTorus_periodic (T := R.rootDiscs) pq.2 rfl z hl)
  τ_periodic c j z l hl :=
    TubedDiscs.stageTorus_periodic (T := R.childDiscs c.2) j.2.1 j.2.2 z hl
  continuous_σ pq := continuous_sigmaMk.comp_continuousOn
    (TubedDiscs.continuousOn_stageTorus (T := R.rootDiscs) pq.2 rfl (by linarith [hδ.small.le]))
  continuous_τ c j := TubedDiscs.continuousOn_stageTorus (T := R.childDiscs c.2) j.2.1 j.2.2
    (by linarith [hδ.small.le])
  continuous_rim c :=
    TubedDiscs.continuousOn_stageRim (T := R.childDiscs c.2) (hδ.small.le_collarDepth c.2)
  isOpen_rim c _ ha :=
    TubedDiscs.isOpen_stageRim (T := R.childDiscs c.2) (ha.trans (hδ.small.le_collarDepth c.2))
  σ_inj _ _ z _ hz hz' hn := rootTorus_inj hz hz'
    (hn.imp (fun h => h.trans_le (by linarith [hδ.small.le]))
      fun h => h.trans_le (by linarith [hδ.small.le]))
  τ_inj c j j' z _ hz hz' hn he := (TubedDiscs.stageTorus_inj (T := R.childDiscs c.2) j.2.1 j.2.2
    j'.2.1 j'.2.2 hz hz' (hn.imp (fun h => h.trans_le (by linarith [hδ.small.le]))
      fun h => h.trans_le (by linarith [hδ.small.le])) he).imp_left Subtype.ext
  rim_inj c _ _ _ _ hs hs' hρ hρ' := TubedDiscs.stageRim_inj (T := R.childDiscs c.2) hs hs'
    ⟨hρ.1, hρ.2.le.trans (hδ.small.le_collarDepth c.2)⟩
    ⟨hρ'.1, hρ'.2.le.trans (hδ.small.le_collarDepth c.2)⟩
  rim_ne_τ c j z s _ _ _ hρ := TubedDiscs.stageRim_ne_stageTorus (T := R.childDiscs c.2)
    j.2.1 j.2.2 ⟨hρ.1, hρ.2.le.trans (hδ.small.le_collarDepth c.2)⟩ s z

end CappedBody.Radii

end DiscEmbedding
