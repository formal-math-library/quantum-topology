/-
Links of a marked surface are moved to links whose bands enter the surface transversally.
-/
import Canon.Bridge.Proofs.Skein.Marked.Curves
import Canon.Bridge.Proofs.Skein.Marked.Untwisted
import Canon.Lemmas.Manifold.BoundaryLevelSet
import Canon.Lemmas.Manifold.InwardSpeed
import Canon.Lemmas.Skein.HelixBand
import Canon.Lemmas.Skein.Wall.ThinArc

/-!
# Pushing the bands of a marked surface to good bands

An inward push of the surface, run for a time which vanishes at the two ends of a rectangle,
fixes the ends and adds a multiple of its speed to their normal speeds, which are never outward.
For small times a smooth family of links stays a family of links.  With the time
`ε ^ 2 * (t * (1 - t))` at the point `(t, s)` it is moved to a family of links with good bands, and
the members that are good stay good on the way.

## Main results

* `Skein.MarkedBridge.exists_pos_forall_isBandSystem_timedPush`: small pushes keep systems of
  bands.
* `Skein.MarkedBridge.exists_pushBand_isGood`: small pushes make bands good.
* `Skein.MarkedBridge.exists_goodPush`: the family of good links.
-/

noncomputable section

open Set Filter Manifold
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {F : Type*}

/-- The time for which the point at `t` of a rectangle is pushed. -/
def pushTime (ε t : ℝ) : ℝ := ε ^ 2 * (t * (1 - t))

theorem pushTime_nonneg (ε : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ pushTime ε t :=
  mul_nonneg (sq_nonneg ε) (mul_nonneg ht.1 (sub_nonneg.2 ht.2))

@[simp] theorem pushTime_zero_left (t : ℝ) : pushTime 0 t = 0 := by simp [pushTime]

theorem pushTime_end (ε : ℝ) {t : ℝ} (ht : t = 0 ∨ t = 1) : pushTime ε t = 0 := by
  rcases ht with rfl | rfl <;> simp [pushTime]

/-- A rectangle pushed by the family `Ψ` of maps of the surface, for the time `T p` at the point
`p`. -/
def timedPush (Ψ : EuclideanHalfSpace 1 × F → F) (T : ℝ × ℝ → ℝ) (g : ℝ × ℝ → F × ℝ)
    (p : ℝ × ℝ) : F × ℝ :=
  (Ψ (halfLineMk (T p), (g p).1), (g p).2)

@[simp] theorem timedPush_snd (Ψ : EuclideanHalfSpace 1 × F → F) (T : ℝ × ℝ → ℝ)
    (g : ℝ × ℝ → F × ℝ) (p : ℝ × ℝ) : (timedPush Ψ T g p).2 = (g p).2 := rfl

theorem timedPush_of_eq_zero {Ψ : EuclideanHalfSpace 1 × F → F}
    (h0 : ∀ x, Ψ (halfLineMk 0, x) = x) {T : ℝ × ℝ → ℝ} (g : ℝ × ℝ → F × ℝ) {p : ℝ × ℝ}
    (h : T p = 0) : timedPush Ψ T g p = g p := by
  simp [timedPush, h, h0]

/-- A rectangle pushed inwards by the family `Ψ` of maps of the surface, less and less towards
its two ends. -/
def pushBand (Ψ : EuclideanHalfSpace 1 × F → F) (ε : ℝ) (g : ℝ × ℝ → F × ℝ) : ℝ × ℝ → F × ℝ :=
  timedPush Ψ (fun p => pushTime ε p.1) g

theorem pushBand_zero {Ψ : EuclideanHalfSpace 1 × F → F}
    (h0 : ∀ x, Ψ (halfLineMk 0, x) = x) (g : ℝ × ℝ → F × ℝ) : pushBand Ψ 0 g = g :=
  funext fun _ => timedPush_of_eq_zero h0 g (pushTime_zero_left _)

variable [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {Ψ : EuclideanHalfSpace 1 × F → F}

/-- Pushed rectangles depend smoothly on all parameters. -/
theorem contMDiffOn_timedPush {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {D : Set X}
    (hΨ : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ Ψ) {T : X → ℝ × ℝ → ℝ} {q : X → ℝ × ℝ}
    {g : X → ℝ × ℝ → F × ℝ} (hT : ContDiffOn ℝ ∞ (fun x => T x (q x)) D)
    (hT0 : ∀ x ∈ D, 0 ≤ T x (q x))
    (hg : ContMDiffOn 𝓘(ℝ, X) ((𝓡∂ 2).prod 𝓘(ℝ)) ∞ (fun x => g x (q x)) D) :
    ContMDiffOn 𝓘(ℝ, X) ((𝓡∂ 2).prod 𝓘(ℝ)) ∞ (fun x => timedPush Ψ (T x) (g x) (q x)) D := by
  have hτ : ContMDiffOn 𝓘(ℝ, X) (𝓡∂ 1) ∞ (fun x => halfLineMk (T x (q x))) D := by
    rw [contMDiffOn_iff_halfLineCoord_comp]
    exact hT.contMDiffOn.congr fun x hx => halfLineCoord_mk_of_nonneg (hT0 x hx)
  exact (hΨ.comp_contMDiffOn (hτ.prodMk (contMDiff_fst.comp_contMDiffOn hg))).prodMk
    (contMDiff_snd.comp_contMDiffOn hg)

/-- A smooth time along the rectangle is the time of a smooth pushed rectangle. -/
theorem contMDiffOn_pushBand {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {D : Set X}
    (hΨ : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ Ψ) {e : X → ℝ} {q : X → ℝ × ℝ}
    {g : X → ℝ × ℝ → F × ℝ} (he : ContDiffOn ℝ ∞ e D) (hq : ContDiffOn ℝ ∞ q D)
    (hD : ∀ x ∈ D, q x ∈ bandRect)
    (hg : ContMDiffOn 𝓘(ℝ, X) ((𝓡∂ 2).prod 𝓘(ℝ)) ∞ (fun x => g x (q x)) D) :
    ContMDiffOn 𝓘(ℝ, X) ((𝓡∂ 2).prod 𝓘(ℝ)) ∞ (fun x => pushBand Ψ (e x) (g x) (q x)) D :=
  contMDiffOn_timedPush hΨ (T := fun x p => pushTime (e x) p.1)
    ((he.pow 2).mul (hq.fst.mul (contDiffOn_const.sub hq.fst)))
    (fun x hx => pushTime_nonneg _ (hD x hx).1) hg

/-- A family which starts at the identity and moves all points to the interior keeps the interior
points there. -/
theorem isInteriorPoint_push (h0 : ∀ x, Ψ (halfLineMk 0, x) = x)
    (hint : ∀ t x, 0 < halfLineCoord t → (𝓡∂ 2).IsInteriorPoint (Ψ (t, x)))
    (t : EuclideanHalfSpace 1) (x : F) (hx : (𝓡∂ 2).IsInteriorPoint x) :
    (𝓡∂ 2).IsInteriorPoint (Ψ (t, x)) := by
  rcases (halfLineCoord_nonneg t).lt_or_eq with h | h
  · exact hint t x h
  · rwa [← halfLineMk_coord t, ← h, h0]

/-- The pushed rectangles meet the boundary exactly where the given ones do. -/
theorem timedPush_mem_boundary_iff (h0 : ∀ x, Ψ (halfLineMk 0, x) = x)
    (hint : ∀ t x, (𝓡∂ 2).IsInteriorPoint x → (𝓡∂ 2).IsInteriorPoint (Ψ (t, x)))
    {T : ℝ × ℝ → ℝ} {g : ℝ × ℝ → F × ℝ} {p : ℝ × ℝ}
    (hg : g p ∈ ((𝓡∂ 2).prod 𝓘(ℝ)).boundary (F × ℝ) ↔ p.1 = 0 ∨ p.1 = 1)
    (hTe : p.1 = 0 ∨ p.1 = 1 → T p = 0) :
    timedPush Ψ T g p ∈ ((𝓡∂ 2).prod 𝓘(ℝ)).boundary (F × ℝ) ↔ p.1 = 0 ∨ p.1 = 1 := by
  by_cases he : p.1 = 0 ∨ p.1 = 1
  · rwa [timedPush_of_eq_zero h0 g (hTe he)]
  · refine iff_of_false (fun hb => ?_) he
    rw [ModelWithCorners.boundary_of_boundaryless_right] at hb hg
    exact ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 hb.1 (hint _ _
      (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h => he (hg.1 ⟨h, mem_univ _⟩)))

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- **Small pushes keep systems of bands.** -/
theorem exists_pos_forall_isBandSystem_timedPush [T2Space F] {n m : ℕ}
    (hΨ : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ Ψ) (h0 : ∀ x, Ψ (halfLineMk 0, x) = x)
    (hint : ∀ t x, (𝓡∂ 2).IsInteriorPoint x → (𝓡∂ 2).IsInteriorPoint (Ψ (t, x)))
    {C : ℝ → Fin n → ℝ × ℝ → F × ℝ} {A : ℝ → Fin m → ℝ × ℝ → F × ℝ}
    (hd : IsSmoothBandDeformation ((𝓡∂ 2).prod 𝓘(ℝ)) C A)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ)) (C u) (A u))
    {T : Fin m → ℝ × ℝ → ℝ × ℝ → ℝ}
    (hTs : ∀ j, ContDiffOn ℝ ∞ (fun x : (ℝ × ℝ) × ℝ × ℝ => T j x.1 x.2) (univ ×ˢ bandRect))
    (hT : ∀ j e, ∀ p ∈ bandRect, 0 ≤ T j e p ∧ (p.1 = 0 ∨ p.1 = 1 → T j e p = 0))
    (hT0 : ∀ j u, ∀ p ∈ bandRect, T j (0, u) p = 0) :
    ∃ κ > 0, ∀ ε : ℝ, |ε| ≤ κ → ∀ u ∈ Icc (0 : ℝ) 1,
      IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ)) (C u) (fun j => timedPush Ψ (T j (ε, u)) (A u j)) ∧
        ∀ j, IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ)) (Fin.elim0 : Fin 0 → ℝ × ℝ → F × ℝ)
          ![timedPush Ψ (T j (ε, u)) (A u j)] := by
  set Φ : Fin m → (ℝ × ℝ) × ℝ × ℝ → F × ℝ := fun j x =>
    timedPush Ψ (T j x.1) (A x.1.2 j) x.2 with hΦ
  have hA : ∀ j, ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ)) ∞
      (fun x : (ℝ × ℝ) × ℝ × ℝ => A x.1.2 j x.2) (univ ×ˢ bandRect) := fun j =>
    (hd.2 j).comp (contDiff_fst.snd.prodMk contDiff_snd).contMDiff.contMDiffOn
      fun x hx => ⟨mem_univ _, hx.2⟩
  have hsm : ∀ j, ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ)) ∞ (Φ j)
      (univ ×ˢ bandRect) := fun j =>
    contMDiffOn_timedPush hΨ (hTs j) (fun x hx => (hT j x.1 x.2 hx.2).1) (hA j)
  have hΦ0 : ∀ j (u : ℝ), ∀ p ∈ bandRect, Φ j ((0, u), p) = A u j p := fun j u p hp =>
    timedPush_of_eq_zero h0 (A u j) (hT0 j u p hp)
  have hrect : IsCompact bandRect := isCompact_Icc.prod isCompact_Icc
  set K₀ : Set ((ℝ × ℝ) × ℝ × ℝ) := ({0} ×ˢ Icc 0 1) ×ˢ bandRect with hK₀
  -- the differentials
  have hinj0 : ∀ j, ∀ x ∈ K₀, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ)) (fun q : ℝ × ℝ => Φ j (x.1, q))
        bandRect x.2) := by
    rintro j ⟨⟨e, u⟩, p⟩ ⟨⟨he, hu⟩, hp⟩
    obtain rfl : e = 0 := he
    change Function.Injective (mfderivWithin _ _ (fun q : ℝ × ℝ => Φ j ((0, u), q)) bandRect p)
    rw [mfderivWithin_congr (fun q hq => hΦ0 j u q hq) (hΦ0 j u p hp)]
    exact (h u hu).2.2.1 j p hp
  choose δ hδ0 hδ using fun j => KRel.exists_pos_forall_injective_mfderivWithin_slice_prod
    uniqueDiffOn_bandRect (hsm j) ((isCompact_singleton.prod isCompact_Icc).prod hrect)
    (fun x hx => ⟨mem_univ _, hx.2⟩) (hinj0 j)
  -- the rectangles among themselves
  obtain ⟨η, hη0, hη⟩ := KRel.exists_pos_forall_eq_slice_prod uniqueDiffOn_bandRect
    convex_bandRect hsm (K := (Icc (-1) 1 ×ˢ Icc 0 1) ×ˢ bandRect)
    ((isCompact_Icc.prod isCompact_Icc).prod hrect) (fun x hx => ⟨mem_univ _, hx.2⟩)
    (h := fun x => |x.1.1|) continuous_fst.fst.abs
    (by
      rintro i j ⟨⟨e, u⟩, p⟩ ⟨⟨-, hu⟩, hp⟩ ⟨⟨e', u'⟩, p'⟩ ⟨-, hp'⟩ he he' h1 heq
      obtain rfl : e = 0 := abs_nonpos_iff.1 he
      obtain rfl : e' = 0 := abs_nonpos_iff.1 he'
      obtain rfl : u = u' := (Prod.ext_iff.1 h1).2
      rw [hΦ0 _ _ _ hp, hΦ0 _ _ _ hp'] at heq
      obtain ⟨rfl, rfl⟩ := (h u hu).2.2.2.1 i j p hp p' hp' heq
      exact ⟨rfl, rfl⟩)
    (by
      rintro j ⟨⟨e, u⟩, p⟩ ⟨⟨-, hu⟩, hp⟩ he
      exact hinj0 j _ ⟨⟨abs_nonpos_iff.1 he, hu⟩, hp⟩)
  -- the rectangles and the annuli
  set Z : Set (((ℝ × ℝ) × ℝ × ℝ) × ℝ × ℝ) :=
    ((Icc (-1) 1 ×ˢ Icc 0 1) ×ˢ bandRect) ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1) with hZ
  have hZc : IsCompact Z := ((isCompact_Icc.prod isCompact_Icc).prod hrect).prod
    (isCompact_Icc.prod isCompact_Icc)
  set S : Set (((ℝ × ℝ) × ℝ × ℝ) × ℝ × ℝ) := ⋃ i, ⋃ j,
    Z ∩ (fun z => (Φ j z.1, C z.1.1.2 i z.2)) ⁻¹' diagonal (F × ℝ) with hS
  have hScl : IsClosed S := isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
    (((hsm j).continuousOn.comp continuousOn_fst fun z hz => ⟨mem_univ _, hz.1.2⟩).prodMk
      ((hd.1 i).continuous.comp
        (continuous_fst.fst.snd.prodMk continuous_snd)).continuousOn).preimage_isClosed_of_isClosed
      hZc.isClosed isClosed_diagonal
  have hSc : IsCompact ((fun z : ((ℝ × ℝ) × ℝ × ℝ) × ℝ × ℝ => z.1.1.1) '' S) :=
    (hZc.of_isClosed_subset hScl
      (iUnion₂_subset fun _ _ => inter_subset_left)).image continuous_fst.fst.fst
  have hS0 : (0 : ℝ) ∉ (fun z : ((ℝ × ℝ) × ℝ × ℝ) × ℝ × ℝ => z.1.1.1) '' S := by
    rintro ⟨⟨⟨⟨e, u⟩, p⟩, s, t⟩, hz, rfl : e = 0⟩
    obtain ⟨i, j, ⟨⟨⟨-, hu⟩, hp⟩, -, ht⟩, heq⟩ := mem_iUnion₂.1 hz
    replace heq : Φ j ((0, u), p) = C u i (s, t) := heq
    rw [hΦ0 _ _ _ hp] at heq
    exact Set.disjoint_left.1 (h u hu).2.2.2.2.2 ⟨i, s, t, abs_le.2 ht, rfl⟩
      (mem_iUnion.2 ⟨j, p, hp, heq⟩)
  obtain ⟨ρ, hρ0, hρ⟩ := Metric.isOpen_iff.1 hSc.isClosed.isOpen_compl 0 hS0
  -- one bound
  obtain ⟨κ, ⟨⟨hκ0, hκ1⟩, hκη, hκρ⟩, hκδ⟩ : ∃ κ : ℝ,
      ((0 < κ ∧ κ ≤ 1) ∧ κ ≤ η ∧ κ < ρ) ∧ ∀ j, κ < δ j := by
    have h1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    have h2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), (x ≤ 1 ∧ x ≤ η ∧ x < ρ) ∧ ∀ j, x < δ j :=
      nhdsWithin_le_nhds (((eventually_le_nhds zero_lt_one).and ((eventually_le_nhds hη0).and
        (eventually_lt_nhds hρ0))).and (eventually_all.2 fun j => eventually_lt_nhds (hδ0 j)))
    obtain ⟨κ, hκ, ⟨a, b, c⟩, d⟩ := (h1.and h2).exists
    exact ⟨κ, ⟨⟨hκ, a⟩, b, c⟩, d⟩
  refine ⟨κ, hκ0, fun ε hε u hu => ?_⟩
  have hεI : ε ∈ Icc (-1 : ℝ) 1 := abs_le.1 (hε.trans hκ1)
  obtain ⟨hC, -, -, -, hb, -⟩ := h u hu
  have smooth : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ)) ∞ (timedPush Ψ (T j (ε, u)) (A u j))
      bandRect := fun j => KRel.contMDiffOn_slice_prod (hsm j) (ε, u)
  have immersed : ∀ j, ∀ p ∈ bandRect, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ)) (timedPush Ψ (T j (ε, u)) (A u j))
        bandRect p) :=
    fun j p hp => hδ j ((ε, u), p) ⟨Metric.mem_thickening_iff.2
      ⟨((0, u), p), ⟨⟨rfl, hu⟩, hp⟩, by simpa [Prod.dist_eq, hδ0 j] using hε.trans_lt (hκδ j)⟩,
      mem_univ _, hp⟩
  have embedded : ∀ i j, ∀ p ∈ bandRect, ∀ p' ∈ bandRect,
      timedPush Ψ (T i (ε, u)) (A u i) p = timedPush Ψ (T j (ε, u)) (A u j) p' → i = j ∧ p = p' :=
    fun i j p hp p' hp' e =>
    (hη i j ((ε, u), p) ⟨⟨hεI, hu⟩, hp⟩ ((ε, u), p') ⟨⟨hεI, hu⟩, hp'⟩ (hε.trans hκη)
      (hε.trans hκη) rfl e).imp id fun e => (Prod.ext_iff.1 e).2
  have wall := fun j (p : ℝ × ℝ) (hp : p ∈ bandRect) =>
    timedPush_mem_boundary_iff h0 hint (hb j p hp) (hT j (ε, u) p hp).2
  refine ⟨⟨hC, smooth, immersed, embedded, wall, ?_⟩, fun j => ⟨⟨fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩,
    fun k => by fin_cases k; exact smooth j, fun k => by fin_cases k; exact immersed j,
    fun k k' p hp p' hp' e => ?_, fun k => by fin_cases k; exact wall j, ?_⟩⟩
  · rw [Set.disjoint_left]
    rintro y ⟨i, s, t, ht, rfl⟩ hy
    obtain ⟨j, p, hp, hy⟩ := mem_iUnion.1 hy
    refine hρ (show ε ∈ Metric.ball 0 ρ by simpa using hε.trans_lt hκρ)
      ⟨(((ε, u), p), Int.fract s, t), mem_iUnion₂.2 ⟨i, j, ⟨⟨⟨hεI, hu⟩, hp⟩,
        ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, abs_le.1 ht⟩, ?_⟩, rfl⟩
    change Φ j ((ε, u), p) = C u i (Int.fract s, t)
    have hper : Function.Periodic (fun x => C u i (x, t)) 1 := fun x => hC.2.1 i x t
    rw [show C u i (Int.fract s, t) = C u i (s, t) by
      have := hper.sub_int_mul_eq ⌊s⌋ (x := s)
      rwa [mul_one] at this]
    exact hy
  · obtain rfl := Subsingleton.elim k k'
    fin_cases k
    exact ⟨rfl, (embedded j j p hp p' hp' e).2⟩
  · exact Set.disjoint_left.2 fun y hy => hy.choose.elim0

/-- At the ends of a rectangle the velocity along it does not point outwards. -/
theorem bandVel_normal_sign {g : ℝ × ℝ → F × ℝ}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ)) ∞ g bandRect) {p : ℝ × ℝ}
    (hp : p ∈ bandRect) (hb : (𝓡∂ 2).IsBoundaryPoint (g p).1) :
    0 ≤ (1 - 2 * p.1) * (bandVel g p).1 0 := by
  set x := (g p).1 with hx
  have hgd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ)) g bandRect p :=
    (hg p hp).mdifferentiableWithinAt (by simp)
  have h1 := (contMDiff_fst.comp_contMDiffOn hg) p hp
  have hext : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (extChartAt (𝓡∂ 2) x) x := mdifferentiableAt_extChartAt (mem_chart_source _ x)
  set L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => (g q).1) bandRect p with hL
  have hF : HasFDerivWithinAt (fun q => extChartAt (𝓡∂ 2) x (g q).1 0)
      ((EuclideanSpace.proj (0 : Fin 2)).comp L) bandRect p := by
    have hc := (hext.hasMFDerivAt).comp_hasMFDerivWithinAt p
      (h1.mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    rw [mfderiv_extChartAt_self] at hc
    exact (EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt.comp_hasFDerivWithinAt p
      (hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 hc)
  have hzero : extChartAt (𝓡∂ 2) x x 0 = 0 :=
    (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero (mem_chart_source _ x)).1 hb
  have hmin : IsMinOn (fun q => extChartAt (𝓡∂ 2) x (g q).1 0) bandRect p := fun q _ => by
    have h := mem_range_self (f := (𝓡∂ 2)) (chartAt (EuclideanHalfSpace 2) x (g q).1)
    rw [range_modelWithCornersEuclideanHalfSpace] at h
    exact hzero.trans_le h
  have key : ∀ q ∈ bandRect, 0 ≤ EuclideanSpace.proj (0 : Fin 2) (L (q - p)) := fun q hq =>
    hmin.localize.hasFDerivWithinAt_nonneg hF (mem_posTangentConeAt_of_segment_subset (by
      rw [add_sub_cancel]; exact convex_bandRect.segment_subset hp hq))
  have hvel : (bandVel g p).1 = L ((1 : ℝ), (0 : ℝ)) := by
    have hc := mfderiv_comp_mfderivWithin p mdifferentiableAt_fst hgd
      (uniqueDiffOn_bandRect p hp).uniqueMDiffWithinAt
    rw [mfderiv_fst] at hc
    exact (congrArg (fun T : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => T (1, 0)) hc).symm
  have e0 := key (0, p.2) ⟨⟨le_rfl, zero_le_one⟩, hp.2⟩
  have e1 := key (1, p.2) ⟨⟨zero_le_one, le_rfl⟩, hp.2⟩
  rw [show (((0 : ℝ), p.2) - p) = (-p.1) • ((1 : ℝ), (0 : ℝ)) by ext <;> simp, map_smul,
    ← hvel] at e0
  rw [show (((1 : ℝ), p.2) - p) = (1 - p.1) • ((1 : ℝ), (0 : ℝ)) by ext <;> simp, map_smul,
    ← hvel] at e1
  simp only [map_smul, PiLp.proj_apply, smul_eq_mul] at e0 e1
  linarith

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The normal component of the velocity of a pushed rectangle at an end. -/
theorem bandVel_timedPush_normal (hΨ : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ Ψ)
    (h0 : ∀ x, Ψ (halfLineMk 0, x) = x) {g : ℝ × ℝ → F × ℝ}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ)) ∞ g bandRect) {T : ℝ × ℝ → ℝ}
    (hTs : ContDiffOn ℝ ∞ T bandRect) (hT : ∀ q ∈ bandRect, 0 ≤ T q) {p : ℝ × ℝ}
    (hp : p ∈ bandRect) (hTp : T p = 0) :
    (bandVel (timedPush Ψ T g) p).1 0 =
      fderivWithin ℝ T bandRect p (1, 0) * normalSpeed 2 Ψ (g p).1 + (bandVel g p).1 0 := by
  have hu := (uniqueDiffOn_bandRect p hp).uniqueMDiffWithinAt
  set τ : ℝ × ℝ → EuclideanHalfSpace 1 := fun q => halfLineMk (T q) with hτdef
  have hτ0 : τ p = halfLineMk 0 := congrArg halfLineMk hTp
  have hτs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 1) ∞ τ bandRect := by
    rw [contMDiffOn_iff_halfLineCoord_comp]
    exact hTs.contMDiffOn.congr fun q hq => halfLineCoord_mk_of_nonneg (hT q hq)
  have hτd := (hτs p hp).mdifferentiableWithinAt (by simp)
  have hfd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => (g q).1) bandRect p :=
    ((contMDiff_fst.comp_contMDiffOn hg) p hp).mdifferentiableWithinAt (by simp)
  have hP : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ)) ∞ (timedPush Ψ T g) bandRect :=
    contMDiffOn_timedPush hΨ (q := id) hTs hT hg
  -- the velocity of a pair and of a composite
  have hv : ∀ {f : ℝ × ℝ → F × ℝ},
      MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ)) f bandRect p →
      (bandVel f p).1 = mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => (f q).1) bandRect p
        ((1 : ℝ), (0 : ℝ)) := fun {f} hf => by
    have hc := mfderiv_comp_mfderivWithin p mdifferentiableAt_fst hf hu
    rw [mfderiv_fst] at hc
    exact (congrArg (fun L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L (1, 0)) hc).symm
  have hΨd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡∂ 2)) (𝓡∂ 2) Ψ (halfLineMk 0, (g p).1) :=
    hΨ.mdifferentiableAt (by simp)
  -- the time
  have hφ' : HasFDerivWithinAt (fun q : ℝ × ℝ => halfLineCoord (τ q))
      (fderivWithin ℝ T bandRect p) bandRect p :=
    ((hTs.differentiableOn (by simp)) p hp).hasFDerivWithinAt.congr
      (fun q hq => halfLineCoord_mk_of_nonneg (hT q hq))
      (halfLineCoord_mk_of_nonneg (hT p hp))
  set d := fderivWithin ℝ T bandRect p (1, 0) with hd
  set a : EuclideanSpace ℝ (Fin 1) :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 1) τ bandRect p ((1 : ℝ), (0 : ℝ)) with ha
  have ha0 : a 0 = d := by
    have hc := (hasMFDerivAt_halfLineCoord (τ p)).comp_hasMFDerivWithinAt p hτd.hasMFDerivWithinAt
    have e := hu.eq hc hφ'.hasMFDerivWithinAt
    exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0)) e
  have ha' : a = d • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext i
    rw [Subsingleton.elim i 0, ha0]
    simp
  -- assembly
  have hpair := mfderivWithin_prodMk hτd hfd hu
  have hcomp := mfderiv_comp_mfderivWithin (g := Ψ) (f := fun q => (τ q, (g q).1)) p
    (by simpa only [hτ0] using hΨd) (hτd.prodMk hfd) hu
  rw [hpair] at hcomp
  have hmain := congrArg (fun L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L (1, 0)) hcomp
  rw [hv ((hP p hp).mdifferentiableWithinAt (by simp)), hv ((hg p hp).mdifferentiableWithinAt
    (by simp))]
  refine (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hmain).trans ?_
  set b : EuclideanSpace ℝ (Fin 2) :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => (g q).1) bandRect p ((1 : ℝ), (0 : ℝ)) with hb
  have key : ∀ t₀, t₀ = halfLineMk 0 → EuclideanSpace.proj (0 : Fin 2)
      (mfderiv ((𝓡∂ 1).prod (𝓡∂ 2)) (𝓡∂ 2) Ψ (t₀, (g p).1) (a, b)) =
      d * normalSpeed 2 Ψ (g p).1 + b 0 := by
    rintro _ rfl
    have hsplit := mfderiv_prod_eq_add_apply
      (v := ((a, b) : TangentSpace ((𝓡∂ 1).prod (𝓡∂ 2)) (halfLineMk 0, (g p).1))) hΨd
    have hid : mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun z : F => Ψ (halfLineMk 0, z)) (g p).1 =
        ContinuousLinearMap.id ℝ (TangentSpace (𝓡∂ 2) (g p).1) := by
      rw [show (fun z : F => Ψ (halfLineMk 0, z)) = id from funext h0]
      exact mfderiv_id
    refine (congrArg (EuclideanSpace.proj (0 : Fin 2)) hsplit).trans
      ((map_add (EuclideanSpace.proj (0 : Fin 2)) _ _).trans (congrArg₂ (· + ·) ?_ ?_))
    · let La : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        mfderiv (𝓡∂ 1) (𝓡∂ 2) (fun t => Ψ (t, (g p).1)) (halfLineMk 0)
      change EuclideanSpace.proj (0 : Fin 2) (La a) = _
      rw [ha', map_smul, map_smul]
      rfl
    · exact congrArg (EuclideanSpace.proj (0 : Fin 2)) (DFunLike.congr_fun hid b)
  exact key _ hτ0

/-- The time of a push along a rectangle has the derivative `ε ^ 2 * (1 - 2 t)` along it. -/
theorem fderivWithin_pushTime (ε : ℝ) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    fderivWithin ℝ (fun q : ℝ × ℝ => pushTime ε q.1) bandRect p (1, 0) =
      ε ^ 2 * (1 - 2 * p.1) := by
  have h : HasFDerivAt (fun q : ℝ × ℝ => pushTime ε q.1)
      ((ε ^ 2 * (1 - 2 * p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    refine (((hasFDerivAt_fst).mul ((hasFDerivAt_fst).const_sub 1)).const_mul _).congr_fderiv ?_
    ext <;> simp
    ring
  rw [h.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_bandRect p hp)]
  simp

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A pushed rectangle is untwisted as long as all smaller pushes keep it embedded. -/
theorem isUntwistedBand_timedPush (hΨ : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ Ψ)
    (h0 : ∀ x, Ψ (halfLineMk 0, x) = x) {g : ℝ × ℝ → F × ℝ}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ)) ∞ g bandRect)
    (hu : IsUntwistedBand (𝓡∂ 2) g) {T : ℝ → ℝ × ℝ → ℝ}
    (hTs : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ × ℝ => T x.1 x.2) (univ ×ˢ bandRect))
    (hT : ∀ v, ∀ p ∈ bandRect, 0 ≤ T v p ∧ (p.1 = 0 ∨ p.1 = 1 → T v p = 0))
    (hT1 : ∀ p ∈ bandRect, T 1 p = 0)
    (hsys : ∀ v ∈ Icc (0 : ℝ) 1, IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ))
      (Fin.elim0 : Fin 0 → ℝ × ℝ → F × ℝ) ![timedPush Ψ (T v) g]) :
    IsUntwistedBand (𝓡∂ 2) (timedPush Ψ (T 0) g) := by
  refine isUntwistedBand_of_deformation (G := fun v => timedPush Ψ (T v) g)
    (contMDiffOn_timedPush hΨ hTs (fun x hx => (hT x.1 x.2 hx.2).1)
      (hg.comp contDiff_snd.contMDiff.contMDiffOn fun x hx => hx.2))
    (fun v hv => isBandSystem_single_iff.1 (hsys v hv)) (fun v _ p hp he => ?_)
    (fun p _ => rfl) ?_
  swap
  · obtain ⟨G, hd, hb, he, hG0, hf⟩ := hu
    have e : ∀ p ∈ bandRect, g p = timedPush Ψ (T 1) g p := fun p hp =>
      (timedPush_of_eq_zero h0 g (hT1 p hp)).symm
    exact ⟨G, hd, hb, fun u hu p hp hpe => (he u hu p hp hpe).trans (e p hp),
      fun p hp => (hG0 p hp).trans (e p hp), hf⟩
  rw [timedPush_of_eq_zero h0 g ((hT v p hp).2 he), timedPush_of_eq_zero h0 g ((hT 0 p hp).2 he)]

variable [CompactSpace F] [T2Space F] {B : Set F} {n m : ℕ}

/-- Small pushes of the bands of a family of links give links, with good bands unless the push
is trivial. -/
theorem exists_pushBand_isGood {C : ℝ → Fin n → ℝ × ℝ → F × ℝ} {A : ℝ → Fin m → ℝ × ℝ → F × ℝ}
    (hd : IsSmoothBandDeformation Canon.Skein.thickeningModel C A)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsMarkedLinkParam (𝓡∂ 2) B (C u) (A u)) :
    ∃ Ψ : EuclideanHalfSpace 1 × F → F, ContMDiff ((𝓡∂ 1).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ Ψ ∧
      (∀ x, Ψ (halfLineMk 0, x) = x) ∧ ∃ κ > 0, ∀ ε : ℝ, |ε| ≤ κ → ∀ u ∈ Icc (0 : ℝ) 1,
        IsMarkedLinkParam (𝓡∂ 2) B (C u) (fun j => pushBand Ψ ε (A u j)) ∧
          ∀ j, ε ≠ 0 ∨ IsGood (A u j) → IsGood (pushBand Ψ ε (A u j)) := by
  obtain ⟨Ψ, hΨ, h0, hint, hspeed⟩ := exists_contMDiff_normalSpeed_pos (n := 2) (M := F)
  obtain ⟨κ, hκ, hsys⟩ := exists_pos_forall_isBandSystem_timedPush hΨ h0
    (isInteriorPoint_push h0 hint) hd (fun u hu => (h u hu).1) (T := fun _ e p => pushTime e.1 p.1)
    (fun _ => by
      refine ContDiff.contDiffOn ?_
      unfold pushTime
      fun_prop)
    (fun _ e p hp => ⟨pushTime_nonneg _ hp.1, pushTime_end _⟩)
    (fun _ _ p _ => pushTime_zero_left _)
  refine ⟨Ψ, hΨ, h0, κ, hκ, fun ε hε u hu => ⟨?_, ?_⟩⟩
  · obtain ⟨⟨-, hs, -⟩, hh, hB, hU⟩ := h u hu
    refine ⟨(hsys _ hε u hu).1, fun j => hh j, fun j t ht => ?_, fun j => ?_⟩
    · refine (existsUnique_congr fun p => and_congr_right fun hp => and_congr_right fun he => ?_).2
        (hB j t ht)
      have e : pushBand Ψ ε (A u j) p = A u j p :=
        timedPush_of_eq_zero h0 (A u j) (pushTime_end _ (he ▸ ht))
      show (pushBand Ψ ε (A u j) p).1 ∈ B ↔ _
      rw [e]
    have hbv : ∀ v ∈ Icc (0 : ℝ) 1, |ε * (1 - v)| ≤ κ := fun v hv => by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 - v by linarith [hv.2])]
      exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith [hv.1])).trans hε
    have := isUntwistedBand_timedPush hΨ h0 (hs j) (hU j)
      (T := fun v p => pushTime (ε * (1 - v)) p.1)
      (by refine ContDiff.contDiffOn ?_; unfold pushTime; fun_prop)
      (fun v p hp => ⟨pushTime_nonneg _ hp.1, pushTime_end _⟩) (fun p _ => by simp)
      fun v hv => (hsys _ (hbv v hv) u hu).2 j
    simpa [pushBand] using this
  · intro j hor p hp he
    have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ => pushTime ε q.1 := by unfold pushTime; fun_prop
    show (bandVel (timedPush Ψ (fun q => pushTime ε q.1) (A u j)) p).1 0 ≠ 0
    rw [bandVel_timedPush_normal hΨ h0 ((h u hu).1.2.1 j) hc.contDiffOn
      (fun q hq => pushTime_nonneg _ hq.1) hp (pushTime_end _ he), fderivWithin_pushTime _ hp]
    have hbd : (𝓡∂ 2).IsBoundaryPoint (A u j p).1 := by
      have := ((h u hu).1.2.2.2.2.1 j p hp).2 he
      rw [ModelWithCorners.boundary_of_boundaryless_right] at this
      exact this.1
    have hn := bandVel_normal_sign ((h u hu).1.2.1 j) hp hbd
    rcases eq_or_ne ε 0 with rfl | hε0
    · simpa using hor.resolve_left (fun h => h rfl) p hp he
    · have hpos : 0 < ε ^ 2 * normalSpeed 2 Ψ (A u j p).1 :=
        mul_pos (by positivity) (hspeed _ hbd)
      rcases he with he | he <;> rw [he] at hn ⊢ <;> intro hc <;> linarith

/-- **A family of links is moved to a family of links with good bands**, keeping good members
good on the way. -/
theorem exists_goodPush {C : ℝ → Fin n → ℝ × ℝ → F × ℝ} {A : ℝ → Fin m → ℝ × ℝ → F × ℝ}
    (hd : IsSmoothBandDeformation Canon.Skein.thickeningModel C A)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsMarkedLinkParam (𝓡∂ 2) B (C u) (A u)) :
    ∃ A' : ℝ → ℝ → Fin m → ℝ × ℝ → F × ℝ,
      (∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) Canon.Skein.thickeningModel ∞
        (fun p : ℝ × ℝ × ℝ × ℝ => A' p.1 p.2.1 j p.2.2) (Icc 0 1 ×ˢ univ ×ˢ bandRect)) ∧
      (∀ δ ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
        IsMarkedLinkParam (𝓡∂ 2) B (C u) (A' δ u)) ∧
      (∀ u j, ∀ p ∈ bandRect, A' 0 u j p = A u j p) ∧
      ∀ δ ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ j,
        0 < δ ∨ IsGood (A u j) → IsGood (A' δ u j) := by
  obtain ⟨Ψ, hΨ, h0, κ, hκ, hpush⟩ := exists_pushBand_isGood hd h
  have hb : ∀ δ ∈ Icc (0 : ℝ) 1, |κ * δ| ≤ κ := fun δ hδ => by
    rw [abs_mul, abs_of_pos hκ, abs_of_nonneg hδ.1]
    exact mul_le_of_le_one_right hκ.le hδ.2
  refine ⟨fun δ u j => pushBand Ψ (κ * δ) (A u j), fun j => ?_,
    fun δ hδ u hu => (hpush _ (hb δ hδ) u hu).1,
    fun u j p _ => by simp only [mul_zero, pushBand_zero h0],
    fun δ hδ u hu j hor => (hpush _ (hb δ hδ) u hu).2 j
      (hor.imp (fun h => (mul_pos hκ h).ne') id)⟩
  exact contMDiffOn_pushBand hΨ (contDiff_const.mul contDiff_fst).contDiffOn
    contDiff_snd.snd.contDiffOn (fun x hx => hx.2.2)
    ((hd.2 j).comp (contDiff_snd.fst.prodMk contDiff_snd.snd).contMDiff.contMDiffOn
      fun x hx => ⟨mem_univ _, hx.2.2⟩)

end Skein.MarkedBridge
