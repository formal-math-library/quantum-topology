/-
The closed surface parallel to the frontier of one piece, with its labels.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Extension.Levels
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Extension.Tubes

/-!
# The surface pushed off the torus

When the part of the collar below height one is taken from the first piece and given to the
second, the two closed sets meet in the surface with all the annuli of the first piece, pushed off
the torus.  Smoothed by an isotopy fixing the boundary it carries the cosets of the group of the
spine, and the side of the torus those of that group with the group of the second piece.

## Main definitions

* `CyclicSurgery.Split.pushedAllOne`, `pushedAllTwo`: the two closed sides.

## Main results

* `CyclicSurgery.Split.hasLevelCharts_pushedAll`: the charts.
* `CyclicSurgery.Split.exists_pushed_labelled`: the smooth labelled surface.
-/

open Set Metric Topology Real
open scoped Manifold ContDiff unitInterval NNReal
open CyclicSurgery.Compress

noncomputable section

namespace CyclicSurgery.Split

variable {M : Type*} [TopologicalSpace M] (S : Split M)

/-- The first piece without the collar below height one. -/
def pushedAllOne : Set M := S.pieceOne \ S.collar '' {p | p.2 < 1}

/-- The second piece with the collar up to height one. -/
def pushedAllTwo : Set M := S.pieceTwo ∪ S.collar '' {p | p.2 ≤ 1}

theorem collar_mem_pushedAllOne (p : (Circle × Circle) × ℝ≥0) :
    S.collar p ∈ S.pushedAllOne ↔ ((p.1.2 : ℂ) ^ S.num).im ≤ 0 ∧ 1 ≤ p.2 := by
  rw [pushedAllOne, mem_sdiff, S.collar_mem_pieceOne,
    S.isOpenEmbedding_collar.injective.mem_set_image, mem_ofPred_eq, not_lt]

theorem collar_mem_pushedAllTwo (p : (Circle × Circle) × ℝ≥0) :
    S.collar p ∈ S.pushedAllTwo ↔ 0 ≤ ((p.1.2 : ℂ) ^ S.num).im ∨ p.2 ≤ 1 := by
  rw [pushedAllTwo, mem_union, S.collar_mem_pieceTwo,
    S.isOpenEmbedding_collar.injective.mem_set_image, mem_ofPred_eq]

theorem isClosed_pushedAllOne : IsClosed S.pushedAllOne :=
  S.isClosed_pieceOne.sdiff (S.isOpenEmbedding_collar.isOpenMap _
    (isOpen_lt (by fun_prop) continuous_const))

theorem isClosed_pushedAllTwo [T2Space M] : IsClosed S.pushedAllTwo :=
  S.isClosed_pieceTwo.union S.isClosed_collar_low

theorem pushedAllOne_union_pushedAllTwo : S.pushedAllOne ∪ S.pushedAllTwo = univ :=
  eq_univ_of_forall fun x => by
    by_cases h : x ∈ S.collar '' {p | p.2 < 1}
    · obtain ⟨p, hp, rfl⟩ := h
      exact .inr (.inr ⟨p, le_of_lt (a := p.2) hp, rfl⟩)
    · exact (S.union_eq_univ ▸ mem_univ x : x ∈ S.pieceOne ∪ S.pieceTwo).elim
        (fun h1 => .inl ⟨h1, h⟩) fun h2 => .inr (.inl h2)

/-- The torus is on the outer side. -/
theorem torus_notMem_pushedAllOne (q : Circle × Circle) : S.torus q ∉ S.pushedAllOne := fun h =>
  h.2 ⟨(q, 0), show (0 : ℝ≥0) < 1 from one_pos, rfl⟩

/-- **The charts of the pushed surface.** -/
theorem hasLevelCharts_pushedAll [T2Space M]
    (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0)) :
    HasLevelCharts S.pushedAllOne S.pushedAllTwo := by
  intro x hx
  by_cases hr : x ∈ range S.collar
  swap
  · -- away from the collar nothing has changed
    have hxs : x ∈ S.surface :=
      ⟨hx.1.1, hx.2.resolve_right fun ⟨p, _, hp⟩ => hr ⟨p, hp⟩⟩
    obtain ⟨Φ, hxΦ, hΦ⟩ := hflat x hxs hr
    refine ⟨Φ.restrOpen _ S.isClosed_collar_low.isOpen_compl,
      ⟨hxΦ, fun ⟨p, _, hp⟩ => hr ⟨p, hp⟩⟩, fun y ⟨hyΦ, hyl⟩ => ?_⟩
    refine ⟨Iff.trans ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩ (hΦ y hyΦ).1,
      Iff.trans ⟨fun h => h.resolve_right hyl, .inl⟩ (hΦ y hyΦ).2⟩
    rintro ⟨p, hp, rfl⟩
    exact hyl ⟨p, le_of_lt (a := p.2) hp, rfl⟩
  obtain ⟨⟨⟨u, θ⟩, h⟩, rfl⟩ := hr
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  obtain ⟨t₀, rfl⟩ := S.exists_rimAngle_eq θ
  rw [mem_inter_iff, collar_mem_pushedAllOne, collar_mem_pushedAllTwo, S.im_rimAngle_pow] at hx
  obtain ⟨⟨hx1, h1⟩, hx2⟩ := hx
  have hpos : 0 < h := lt_of_lt_of_le one_pos h1
  have hsides : ∀ (t : ℝ) (r : ℝ≥0) (u : Circle),
      (S.collar ((u, S.rimAngle t), r) ∈ S.pushedAllOne ↔ sin (π * t) ≤ 0 ∧ 0 ≤ (r : ℝ) - 1) ∧
        (S.collar ((u, S.rimAngle t), r) ∈ S.pushedAllTwo ↔
          0 ≤ sin (π * t) ∨ (r : ℝ) - 1 ≤ 0) := fun t r u => by
    rw [collar_mem_pushedAllOne, collar_mem_pushedAllTwo, S.im_rimAngle_pow, sub_nonneg,
      sub_nonpos, NNReal.one_le_coe, NNReal.coe_le_one]
    exact ⟨Iff.rfl, Iff.rfl⟩
  let lift := (OpenPartialHomeomorph.refl ℝ).prod
    ((OpenPartialHomeomorph.refl ℝ).prod liftHeight)
  by_cases h0 : sin (π * t₀) = 0
  · -- a corner or a line above a corner
    have hσ : cos (π * t₀) ≠ 0 := fun e => by nlinarith [sin_sq_add_cos_sq (π * t₀), h0, e]
    let G : OpenPartialHomeomorph (ℝ × ℝ × ℝ≥0) (EuclideanSpace ℝ (Fin 2) × ℝ) :=
      (lift.restrOpen {x | |x.2.1 - t₀| < 1} (isOpen_lt (by fun_prop)
        continuous_const)).transHomeomorph (cornerHomeo π (cos (π * t₀)) t₀ pi_ne_zero hσ)
    obtain ⟨c, hc, hcs⟩ := S.exists_chart_of_angles G (p := (s, t₀, h))
      (by simp [G, lift, liftHeight, hpos])
    refine ⟨c, hc, fun y hy => ?_⟩
    obtain ⟨⟨s', t, r⟩, ⟨-, ht⟩, rfl, hcy⟩ := hcs y hy
    obtain ⟨hs1, hs2⟩ := hsides t r (Circle.exp s')
    obtain ⟨hn1, hn2⟩ := sin_sign_iff h0 (show |t - t₀| < 1 from ht)
    rw [hcy]
    show (_ ↔ 0 ≤ min ((r : ℝ) - 1) (-(cos (π * t₀) * (π * (t - t₀))))) ∧
      (_ ↔ min ((r : ℝ) - 1) (-(cos (π * t₀) * (π * (t - t₀)))) ≤ 0)
    rw [le_min_iff, min_le_iff, neg_nonneg, neg_nonpos, ← hn1, ← hn2]
    exact ⟨hs1.trans and_comm, hs2.trans or_comm⟩
  · -- an inner point of a pushed annulus
    have hneg : sin (π * t₀) < 0 := lt_of_le_of_ne hx1 h0
    let G : OpenPartialHomeomorph (ℝ × ℝ × ℝ≥0) (EuclideanSpace ℝ (Fin 2) × ℝ) :=
      (lift.restrOpen {x | sin (π * x.2.1) < 0}
        (isOpen_lt (f := fun x : ℝ × ℝ × ℝ≥0 => sin (π * x.2.1)) (by fun_prop)
          continuous_const)).transHomeomorph faceHomeo
    obtain ⟨c, hc, hcs⟩ := S.exists_chart_of_angles G (p := (s, t₀, h))
      (by simp [G, lift, liftHeight, hpos, hneg])
    refine ⟨c, hc, fun y hy => ?_⟩
    obtain ⟨⟨s', t, r⟩, ⟨-, ht⟩, rfl, hcy⟩ := hcs y hy
    obtain ⟨hs1, hs2⟩ := hsides t r (Circle.exp s')
    rw [hcy]
    show (_ ↔ 0 ≤ (r : ℝ) - 1) ∧ (_ ↔ (r : ℝ) - 1 ≤ 0)
    have hts : sin (π * t) < 0 := ht
    exact ⟨hs1.trans (and_iff_right hts.le), hs2.trans (or_iff_right hts.not_ge)⟩

section Labels

variable {x₀ : M} (hx : x₀ ∈ S.surface)

/-- The labels of the pushed surface by the cosets of the group of the spine. -/
theorem exists_pushedAll_labelling [T2Space M] (hsurf : IsPathConnected S.surface) :
    Nonempty (Canon.Labelling
      (fun (g : FundamentalGroup M x₀)
        (v : FundamentalGroup M x₀ ⧸ loopsIn (A := S.tubesOne) (.inl hx)) => g • v)
      (S.pushedAllOne ∩ S.pushedAllTwo)) := by
  obtain ⟨L⟩ := exists_loopsInLabelling (S.isPathConnected_tubesOne hsurf) (.inl hx)
  obtain ⟨f, F, -, h1, h2, hlow⟩ := S.exists_squash
  refine ⟨pullbackLabelling L (F.comp (.refl ⟨Subtype.val, continuous_subtype_val⟩)) fun z => ?_⟩
  have hz1 : f z ∈ S.pieceOne := h1 z.2.1.1
  exact z.2.2.elim (fun h => .inl ⟨hz1, h2 h⟩) fun h => .inr ⟨hz1, hlow h⟩

/-- The labels of the outer side by the cosets of the group of the spine with the second piece. -/
theorem exists_pushedAllTwo_labelling [T2Space M] (hsurf : IsPathConnected S.surface)
    (h₂ : IsPathConnected S.pieceTwo) (hxt : x₀ ∈ range S.torus) :
    ∃ L : Canon.Labelling (fun (g : FundamentalGroup M x₀) (v : FundamentalGroup M x₀ ⧸
        (loopsIn (A := S.tubesOne) (.inl hx) ⊔ loopsIn hx.2)) => g • v) S.pushedAllTwo,
      ∀ hm, L.toFun x₀ hm (.refl x₀) = (1 : FundamentalGroup M x₀) := by
  have hY := S.isPathConnected_tubesOne hsurf
  have hroute : ∀ y ∈ S.pieceTwo ∪ S.tubesOne, ∃ γ : Path x₀ y,
      (y ∈ S.pieceTwo → ∀ t, γ t ∈ S.pieceTwo) ∧ (y ∈ S.tubesOne → ∀ t, γ t ∈ S.tubesOne) := by
    intro y hy
    by_cases hs : y ∈ S.surface
    · obtain ⟨γ, hγ⟩ := hsurf.joinedIn x₀ hx y hs
      exact ⟨γ, fun _ t => (hγ t).2, fun _ t => .inl (hγ t)⟩
    rcases hy with hy | hy
    · obtain ⟨γ, hγ⟩ := h₂.joinedIn x₀ hx.2 y hy
      exact ⟨γ, fun _ => hγ, fun hB => absurd ⟨S.tubesOne_subset_pieceOne hB, hy⟩ hs⟩
    · obtain ⟨γ, hγ⟩ := hY.joinedIn x₀ (.inl hx) y hy
      exact ⟨γ, fun hA => absurd ⟨S.tubesOne_subset_pieceOne hy, hA⟩ hs, fun _ => hγ⟩
  obtain ⟨L, hL⟩ := S.exists_spineLabelling (A := S.pieceTwo) (B := S.tubesOne) hx.2 (.inl hx)
    (K := loopsIn (A := S.tubesOne) (.inl hx) ⊔ loopsIn hx.2)
    le_sup_right le_sup_left hroute
    (fun y hy => hy.1.elim (fun h => h.2) fun h => absurd h.2 hy.2)
    (fun q r s hq _ _ => (S.collar_mem_pieceTwo _).2 ((S.collar_mem_pieceTwo _).1 hq :))
    fun m => (Int.even_or_odd m).imp (fun hm u t ht => (S.torus_mem_piece_of_mem_Icc m ht).1 hm)
      fun hm u t ht => .inr ⟨(S.torus_mem_piece_of_mem_Icc m ht).2 hm, mem_range_self _⟩
  obtain ⟨f, F, hfix, -, h2, hlow⟩ := S.exists_squash
  refine ⟨pullbackLabelling L (F.comp (.refl ⟨Subtype.val, continuous_subtype_val⟩)) fun z =>
    z.2.elim (fun h => .inl (h2 h)) fun h => ?_, fun hm => ?_⟩
  · exact (S.union_eq_univ ▸ mem_univ (f z) : f z ∈ S.pieceOne ∪ S.pieceTwo).elim
      (fun h1 => .inr (.inr ⟨h1, hlow h⟩)) .inl
  · exact (pullbackLabelling_refl _ _ _ hm (.inl hx.2) fun s => hfix s _ hxt).trans hL

end Labels

/-- **The labelled pushed surface.**  The surface with all annuli of the first piece, pushed off the
torus and made smooth, is labelled by the cosets of the group of its spine; its complement by those
of that group with the group of the second piece, the torus side, and a point, the other side.  The
base point on the torus has the trivial coset. -/
theorem exists_pushed_labelled {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] (S : Split M)
    (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
    (hsurf : IsPathConnected S.surface) (h₂ : IsPathConnected S.pieceTwo) {x₀ : M}
    (hx : x₀ ∈ S.surface) (hxt : x₀ ∈ range S.torus) (hxb : x₀ ∈ (𝓡∂ 3).boundary M) :
    ∃ T : Set M, Canon.IsSmoothTwoSidedSurface T ∧ T ∩ Canon.manifoldBoundary 3 M = ∅ ∧
      ∃ (hx' : x₀ ∈ Tᶜ)
        (Lc : Canon.Labelling (fun (g : FundamentalGroup M x₀)
          (v : (FundamentalGroup M x₀ ⧸ (loopsIn (A := S.tubesOne) (.inl hx) ⊔ loopsIn hx.2)) ⊕
            Unit) => Sum.map (g • ·) id v) Tᶜ)
        (_ : Canon.Labelling (fun (g : FundamentalGroup M x₀)
          (v : FundamentalGroup M x₀ ⧸ loopsIn (A := S.tubesOne) (.inl hx)) => g • v) T),
        Lc.toFun x₀ hx' (.refl x₀) = Sum.inl (QuotientGroup.mk 1) := by
  obtain ⟨Ls⟩ := S.exists_pushedAll_labelling hx hsurf
  obtain ⟨Lo, hLo⟩ := S.exists_pushedAllTwo_labelling hx hsurf h₂ hxt
  let act := fun (g : FundamentalGroup M x₀)
    (v : (FundamentalGroup M x₀ ⧸ (loopsIn (A := S.tubesOne) (.inl hx) ⊔ loopsIn hx.2)) ⊕
      Unit) => Sum.map (g • ·) id v
  have hcov := S.pushedAllOne_union_pushedAllTwo
  let Lout : Canon.Labelling act S.pushedAllOneᶜ :=
    mapLabelling (Lo.restrict fun y hy => (hcov.ge (mem_univ y)).resolve_left hy) Sum.inl
      fun _ _ => rfl
  let Lin : Canon.Labelling act S.pushedAllTwoᶜ :=
    { toFun := fun _ _ _ => Sum.inr ()
      map_loop := fun _ _ _ _ => rfl
      map_path := fun _ _ _ _ _ _ _ => rfl }
  let Lc : Canon.Labelling act (S.pushedAllOne ∩ S.pushedAllTwo)ᶜ :=
    (Lout.union Lin S.isClosed_pushedAllOne.isOpen_compl S.isClosed_pushedAllTwo.isOpen_compl
      fun y hy₁ hy₂ => absurd (hcov.ge (mem_univ y)) (not_or.2 ⟨hy₁, hy₂⟩)).restrict
      (compl_inter _ _).subset
  obtain ⟨T, hT, hoff, hx', Lc', Ls', hLc'⟩ :=
    (S.hasLevelCharts_pushedAll hflat).exists_smooth_labelled
      S.isClosed_pushedAllOne S.isClosed_pushedAllTwo hcov hxb Lc Ls
  refine ⟨T, hT, hoff, hx', Lc', Ls', hLc'.trans ?_⟩
  obtain ⟨q, rfl⟩ := hxt
  refine (dif_pos (S.torus_notMem_pushedAllOne q)).trans ?_
  exact congrArg Sum.inl (hLo _)

end CyclicSurgery.Split

end
