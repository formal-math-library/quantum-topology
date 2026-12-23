/-
Small discs, and cobordisms with one saddle over a small disc.
-/
import Canon.Lasagna.SphereProduct.Proofs.CapCup.CriticalPoints

/-!
# One saddle over a small disc

A disc is small for a link if all double points of the link over it lie at one place and every
component leaves it.  A cobordism between drawn links that moves over a disc only is an elementary
column if it has one saddle over the disc and the disc is small for both links.

## Main results

* `StatementNotions.exists_isSmallDisc`: about every point there are arbitrarily small discs;
* `StatementNotions.isElementaryColumn_of_saddle`: one saddle makes an elementary column.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace StatementNotions

open Canon Canon.LinkCobordism

variable {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r : ℝ}

/-- Over the closed disc the link has double points at one place at most, and no component. -/
structure IsSmallDisc (L : Canon.Link) (c : ℝ × ℝ) (r : ℝ) : Prop where
  /-- All double points lie over one place. -/
  exists_place : ∃ x : ℝ × ℝ, ∀ i s j u, L.shadow i s ∈ roundDisc c r →
    L.shadow i s = L.shadow j u → L.curve i s ≠ L.curve j u → L.shadow i s = x
  /-- Every component leaves the disc. -/
  leaves : ∀ i, ∃ s, L.shadow i s ∉ roundDisc c r

/-- A drawn slice that crosses the rim of a small disc transversally descends steadily over it. -/
theorem IsSmallDisc.isSteadilyDescendingOver {L : Canon.Link} {D : Canon.LinkDiagram}
    (h : IsSmallDisc L c r) {t : ℝ} (hL : T.IsSliceAt t L) (V : D.Drawing L)
    (hne : ∀ i s, ((L.shadow i s).1 - c.1) ^ 2 + ((L.shadow i s).2 - c.2) ^ 2 = r ^ 2 →
      L.radialSpeed c i s ≠ 0) : T.IsSteadilyDescendingOver t c r 0 := by
  obtain ⟨x₀, hx₀⟩ := h.exists_place
  refine hL.isSteadilyDescendingOver_of_subsingleton (hL.isGenericOver_of_drawing V) V hne h.leaves
    fun x hx y hy => V.crossingPoint_injective ?_
  have key : ∀ x, V.crossingPoint x ∈ roundDisc c r → V.crossingPoint x = x₀ := fun x hx => by
    have h1 := V.shadow_strand x true
    have h2 := V.shadow_strand x false
    rw [← h1] at hx ⊢
    exact hx₀ _ _ (V.strand (x, false)).1 (V.strand (x, false)).2 hx (h1.trans h2.symm) fun e =>
      (V.higher x).ne' (congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) e)
  rw [key x hx, key y hy]

/-- About every point there are arbitrarily small discs that are small for a link in general
position and whose rim it crosses transversally and at no crossing. -/
theorem exists_isSmallDisc {L : Canon.Link} (hL : L.IsGeneric) (c : ℝ × ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r, 0 < r ∧ r < ρ ∧ IsSmallDisc L c r ∧ (∀ i s j u, L.shadow i s ∈ roundDisc c r →
      L.shadow i s = L.shadow j u → L.curve i s ≠ L.curve j u → L.shadow i s = c) ∧
      ∀ i s, ((L.shadow i s).1 - c.1) ^ 2 + ((L.shadow i s).2 - c.2) ^ 2 = r ^ 2 →
        L.radialSpeed c i s ≠ 0 ∧
          ∀ j t, L.shadow i s = L.shadow j t → L.curve i s = L.curve j t := by
  have hbig : ∀ x : ℝ × ℝ, x ≠ c → ∀ᶠ r in 𝓝[>] (0 : ℝ), x ∉ roundDisc c r := fun x hx => by
    have hsmall : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (continuous_pow 2) 0 0 (by simp))
    refine (hsmall.eventually (gt_mem_nhds ?_)).mono fun r hr h => absurd h (not_le.2 hr)
    rcases (add_nonneg (sq_nonneg (x.1 - c.1)) (sq_nonneg (x.2 - c.2))).lt_or_eq with h | h
    · exact h
    · obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h.symm
      exact absurd (Prod.ext (by simpa [sub_eq_zero] using h1) (by simpa [sub_eq_zero] using h2)) hx
  obtain ⟨N, P, -, -, hP⟩ := Canon.Link.exists_crossingsIn hL univ
  have hout : ∀ k, ∃ u, L.shadow k u ≠ c := fun k => by
    by_contra hcon
    push Not at hcon
    exact hL.immersed k 0 (by rw [show L.shadow k = fun _ => c from funext hcon]; simp)
  choose out hout using hout
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), (∀ k, L.shadow k (out k) ∉ roundDisc c r) ∧
      ∀ x : Fin N, P x ≠ c → P x ∉ roundDisc c r :=
    (eventually_all.2 fun k => hbig _ (hout k)).and (eventually_all.2 fun x => by
      by_cases h : P x = c
      · simp [h]
      · exact (hbig _ h).mono fun r hr _ => hr)
  obtain ⟨δ, hδ, hδr⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (show (0 : ℝ) < ρ from hρ)).1 hev
  obtain ⟨r, hr, hrim⟩ := hL.exists_cleanRadius c le_rfl (lt_min (mem_Ioi.1 hδ) hρ)
  have hh := hδr ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
  have hone : ∀ i s j u, L.shadow i s ∈ roundDisc c r →
      L.shadow i s = L.shadow j u → L.curve i s ≠ L.curve j u → L.shadow i s = c := by
    intro i s j u hs e hne
    obtain ⟨x, hx⟩ := hP i j s u e hne (mem_univ _)
    by_contra hcon
    exact hh.2 x (hx ▸ hcon) (hx ▸ hs)
  exact ⟨r, hr.1, hr.2.trans_le (min_le_right _ _), ⟨⟨c, hone⟩, fun k => ⟨out k, hh.1 k⟩⟩, hone,
    hrim⟩

/-- A cobordism between drawn links that rests outside a closed part of an open disc, with one
critical point over it, a saddle, is an elementary column if the disc is small for both links. -/
theorem isElementaryColumn_of_saddle {D₀ D₁ : Canon.LinkDiagram} (V₀ : D₀.Drawing L₀)
    (V₁ : D₁.Drawing L₁) (hr : 0 < r) {K : Set (ℝ × ℝ)} (hK : IsClosed K)
    (hKd : K ⊆ openRoundDisc c r) {L : Canon.Link} (hL : L.IsGeneric)
    (hrest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin 3),
      (x 0, x 1) ∉ K → ((x, t) ∈ T.carrier ↔ x ∈ L.image))
    (hrim : ∀ i s, ((L.shadow i s).1 - c.1) ^ 2 + ((L.shadow i s).2 - c.2) ^ 2 = r ^ 2 →
      L.radialSpeed c i s ≠ 0 ∧ ∀ j t, L.shadow i s = L.shadow j t → L.curve i s = L.curve j t)
    (h₀ : IsSmallDisc L₀ c r) (h₁ : IsSmallDisc L₁ c r) {p : SpaceTime} (hp : IsOneSaddle T p)
    (hpd : shadowPoint p ∈ roundDisc c r) : T.IsElementaryColumn c r 0 1 (-1) := by
  have hcol : T.IsColumn c r 0 1 := isColumn_of_resting hr one_pos subset_rfl hK hKd hrest hL
    (IsSliceAt.isGenericOver_of_drawing T.slice_zero V₀)
    (IsSliceAt.isGenericOver_of_drawing T.slice_one V₁) hrim
  have hone := h₁.isSteadilyDescendingOver T.slice_one V₁ fun i s =>
    hcol.radialSpeed_ne_zero (right_mem_Icc.2 zero_le_one) T.slice_one i s
  have hzero := h₀.isSteadilyDescendingOver T.slice_zero V₀ fun i s =>
    hcol.radialSpeed_ne_zero (left_mem_Icc.2 zero_le_one) T.slice_zero i s
  have hstart : ∀ q ∈ T.carrier, q.2 = 0 → shadowPoint q ∈ roundDisc c r → ¬ T.IsCriticalPoint q :=
    fun q hq hq0 _ => (hcol.generic_start.1 q ⟨hq, hq0, mem_univ _⟩).1
  have hend : ∀ q ∈ T.carrier, q.2 = 1 → shadowPoint q ∈ roundDisc c r → ¬ T.IsCriticalPoint q :=
    fun q hq hq1 _ => (hcol.generic_end.1 q ⟨hq, hq1, mem_univ _⟩).1
  have huniq' : ∀ q, T.IsCriticalPoint q → shadowPoint q ∈ roundDisc c r → q = p := fun q hq hqd =>
    have ht := T.mem_slab q hq.1
    hp.unique q hq ⟨ht.1.lt_of_ne fun e => hstart q hq.1 e.symm hqd hq,
      ht.2.lt_of_ne fun e => hend q hq.1 e hqd hq⟩
  refine ⟨hcol, .inr ⟨⟨⟨hr, one_pos, subset_rfl, hstart, hend, hcol.rim_transverse,
    hcol.rim_injective⟩, p, ⟨hp.1.1.1, hpd, T.mem_slab p hp.1.1.1⟩, hp.1,
    fun q hq hqc => huniq' q hqc hq.2.1, .inr (.inr ⟨hp.not_min, hp.not_max, hzero, hone⟩)⟩,
    fun q hq hqc => ?_⟩⟩
  obtain rfl := huniq' q hqc hq.2.1
  exact .inr ⟨rfl, hp.not_min, hp.not_max⟩

end StatementNotions
