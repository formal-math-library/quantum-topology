import Canon.CobordismGeneral.Generation.Proofs.Legs.StraightBirth
import Canon.CobordismGeneral.Sites.Proofs.Patches.Basic
import Canon.CobordismGeneral.Generation.Proofs.Star.Curve
import Canon.CobordismGeneral.Sites.Proofs.Patches.Coordinates

/-!
# The axis of a patch

Let a patch of a whole family carry a line over the time before the last one along which the last
time has the differential of that time times the slope of its values.  The member submerses there
onto no two last times, so the line avoids the intervals of every direction before the last, and
properness makes it closed in the box.  So the values along it form a fold curve, whatever the
other coordinates and times.

## Main definitions

* `CobordismGeneral.Generation.axisSet`: the parameters of the line in the domain.

## Main results

* `CobordismGeneral.Sites.IsPatchOf.isFoldCurve_axisSet`: they form a fold curve.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism CobordismLow
open CobordismLow.Sites (spanFold HasPositiveThird)
open CobordismGeneral.Sites (gridOf IsPatchOf)
open scoped Topology

noncomputable section

namespace CobordismGeneral.Generation

variable {j m N : ℕ} {k : Fin (j + 2) → ℕ} {a : SimplexCategory}

/-- The parameters of a line which lie in the domain of a patch. -/
def axisSet (dom : Set ((Fin (j + 2) → ℝ) × Canon.TopologicalSimplex a.len))
    (ax : ℝ × Canon.TopologicalSimplex a.len → Fin (j + 2) → ℝ) :
    Set (ℝ × Canon.TopologicalSimplex a.len) :=
  {z | (ax z, z.2) ∈ dom}

/-- Membership in the parameters of a line. -/
@[simp]
theorem mem_axisSet {dom : Set ((Fin (j + 2) → ℝ) × Canon.TopologicalSimplex a.len)}
    {ax : ℝ × Canon.TopologicalSimplex a.len → Fin (j + 2) → ℝ}
    {z : ℝ × Canon.TopologicalSimplex a.len} : z ∈ axisSet dom ax ↔ (ax z, z.2) ∈ dom :=
  Iff.rfl

variable {σ : BordismFamily (j + 2) m k a.len}
  {dom : Set ((Fin (j + 2) → ℝ) × Canon.TopologicalSimplex a.len)}
  {φ : (Fin (j + 2) → ℝ) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin (j + 2) → ℝ)}
  {q : (Fin (j + 2) → ℝ) × Canon.TopologicalSimplex a.len} {c : ℝ}

/-- Where the last time is a multiple of the one before it to first order, the member submerses
onto the times from no direction before the last. -/
theorem _root_.CobordismGeneral.Sites.IsPatchOf.not_surjects_of_proportional
    (h : IsPatchOf σ.total univ dom φ) (hq : q ∈ dom)
    (hd : ∀ v, (fibreDeriv φ q v).2 (Fin.last (j + 1)) =
      c * (fibreDeriv φ q v).2 (Fin.last j).castSucc)
    {r : Fin (j + 2)} (hr : r ≤ (Fin.last j).castSucc) :
    ¬ SurjectsOntoTimesFrom (verticalTangent σ.total (inclPoint N (φ q, q.2))) r := by
  intro hs
  rw [h.verticalTangent_eq hq] at hs
  obtain ⟨_, ⟨_, ⟨v, rfl⟩, rfl⟩, hv⟩ := hs (Pi.single (Fin.last (j + 1)) (1 : ℝ))
  have e₁ := hv (Fin.last (j + 1)) (Fin.le_last r)
  have e₀ := hv (Fin.last j).castSucc hr
  rw [Pi.single_eq_same] at e₁
  rw [Pi.single_eq_of_ne (Fin.castSucc_lt_last _).ne] at e₀
  change (fibreDeriv φ q v).2 (Fin.last j).castSucc = 0 at e₀
  change (fibreDeriv φ q v).2 (Fin.last (j + 1)) = 1 at e₁
  rw [hd, e₀, mul_zero] at e₁
  exact zero_ne_one e₁

/-- A point at which the last time is proportional to the one before it has all earlier times
outside the intervals. -/
theorem _root_.CobordismGeneral.Sites.IsPatchOf.notMem_Icc_of_proportional
    (h : IsPatchOf σ.total univ dom φ) (hq : q ∈ dom)
    (hd : ∀ v, (fibreDeriv φ q v).2 (Fin.last (j + 1)) =
      c * (fibreDeriv φ q v).2 (Fin.last j).castSucc)
    {r : Fin (j + 2)} (hr : r ≤ (Fin.last j).castSucc) (i : Fin (k r + 1)) :
    (φ q).2 r ∉ Icc ((σ.intervals r).lo i q.2) ((σ.intervals r).hi i q.2) := fun hi ↦
  h.not_surjects_of_proportional hq hd hr (σ.isBordismFamily_total.submersive _
    (h.mem_inter hq).2 r i (by rw [inclPoint_eq]; exact hi))

/-- A point of a segment is one of its convex combinations. -/
theorem exists_add_mul_sub_eq {a b x : ℝ} (h : x ∈ Icc a b) :
    ∃ θ ∈ Icc (0 : ℝ) 1, a + θ * (b - a) = x := by
  rcases (h.1.trans h.2).eq_or_lt with e | hlt
  · exact ⟨0, left_mem_Icc.2 zero_le_one, by linarith [h.1, h.2]⟩
  · exact ⟨(x - a) / (b - a), ⟨div_nonneg (sub_nonneg.2 h.1) (sub_nonneg.2 hlt.le),
      (div_le_one (sub_pos.2 hlt)).2 (sub_le_sub_right h.2 a)⟩,
      by rw [div_mul_cancel₀ _ (sub_ne_zero.2 hlt.ne')]; ring⟩

variable {ax : ℝ × Canon.TopologicalSimplex a.len → Fin (j + 2) → ℝ}
  {μ : ℝ × Canon.TopologicalSimplex a.len → ℝ}

/-- The coordinates with times between two levels of the last time and outside the intervals at
the ends of the earlier directions form a closed set. -/
theorem _root_.CobordismGeneral.Sites.IsPatchOf.isClosed_between (h : IsPatchOf σ.total univ dom φ)
    (l u : C(Canon.TopologicalSimplex a.len, ℝ))
    (hl : ∀ s, (σ.intervals (Fin.last (j + 1))).lo 0 s < l s)
    (hu : ∀ s, u s < (σ.intervals (Fin.last (j + 1))).hi (Fin.last _) s) :
    IsClosed {q | q ∈ dom ∧
      (∀ r : Fin (j + 1), (φ q).2 r.castSucc ∈ Icc ((σ.intervals r.castSucc).hi 0 q.2)
        ((σ.intervals r.castSucc).lo (Fin.last _) q.2)) ∧
      (φ q).2 (Fin.last (j + 1)) ∈ Icc (l q.2) (u q.2)} := by
  have : CompactSpace (Canon.TopologicalSimplex a.len) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (a.len + 1)))
  let D := gridOf σ.intervals
  let A : Fin (j + 2) → C(Canon.TopologicalSimplex a.len, ℝ) :=
    Fin.lastCases l fun r ↦ D.hi r.castSucc 0
  let B : Fin (j + 2) → C(Canon.TopologicalSimplex a.len, ℝ) :=
    Fin.lastCases u fun r ↦ D.lo r.castSucc (Fin.last _)
  let K : Set ((Fin (j + 2) → ℝ) × Canon.TopologicalSimplex a.len) :=
    {p | ∀ r, p.1 r ∈ Icc (A r p.2) (B r p.2)}
  have hK : IsCompact K := by
    refine ((isCompact_univ_pi fun _ : Fin (j + 2) ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_univ (X := Canon.TopologicalSimplex a.len))).image
        (f := fun w ↦ ((fun r ↦ A r w.2 + w.1 r * (B r w.2 - A r w.2)), w.2)) (by fun_prop)
      |>.of_isClosed_subset ?_ fun p hp ↦ ?_
    · simp only [K, ofPred_forall]
      exact isClosed_iInter fun r ↦
        (isClosed_le ((A r).continuous.comp continuous_snd)
          ((continuous_apply r).comp continuous_fst)).inter
        (isClosed_le ((continuous_apply r).comp continuous_fst)
          ((B r).continuous.comp continuous_snd))
    · choose θ hθ he using fun r ↦ exists_add_mul_sub_eq (hp r)
      exact ⟨(θ, p.2), ⟨fun r _ ↦ hθ r, trivial⟩, Prod.ext (funext he) rfl⟩
  have hKI : K ⊆ σ.intervals.box := fun p hp r ↦ by
    induction r using Fin.lastCases with
    | last =>
      have := hp (Fin.last (j + 1))
      simp only [A, B, Fin.lastCases_last] at this
      exact ⟨(hl p.2).trans_le this.1, this.2.trans_lt (hu p.2)⟩
    | cast r =>
      have := hp r.castSucc
      simp only [A, B, Fin.lastCases_castSucc] at this
      exact ⟨((σ.intervals _).lo_lt_hi 0 p.2).trans_le this.1,
        this.2.trans_lt ((σ.intervals _).lo_lt_hi _ p.2)⟩
  convert (h.isCompact_inter σ.isBordismFamily_total hK hKI).isClosed using 1
  ext q
  simp [K, A, B, D, gridOf, Fin.forall_fin_succ']

/-- **The values along the axis form a fold curve.** -/
theorem _root_.CobordismGeneral.Sites.IsPatchOf.isFoldCurve_axisSet
    (h : IsPatchOf σ.total univ dom φ)
    (hax : Continuous ax) (hμ : IsSmoothAlongFibres μ univ)
    (h3 : ∀ s, HasPositiveThird fun x ↦ μ (x, s))
    (hpen : ∀ z ∈ axisSet dom ax, (φ (ax z, z.2)).2 (Fin.last j).castSucc = z.1)
    (hlast : ∀ z ∈ axisSet dom ax, (φ (ax z, z.2)).2 (Fin.last (j + 1)) = μ z)
    (hd : ∀ z ∈ axisSet dom ax, ∀ v, (fibreDeriv φ (ax z, z.2) v).2 (Fin.last (j + 1)) =
      deriv (fun x ↦ μ (x, z.2)) z.1 * (fibreDeriv φ (ax z, z.2) v).2 (Fin.last j).castSucc) :
    IsFoldCurve (lastTwoGrid (gridOf σ.intervals)) μ (axisSet dom ax) where
  smooth := hμ
  third := h3
  isOpen := h.isOpen.preimage (hax.prodMk continuous_snd)
  subset z hz r := by
    have hb := h.mem_box hz (lastDirections j r)
    fin_cases r
    · simpa [lastTwoGrid, lastDirections, gridOf, hpen z hz] using hb
    · simpa [lastTwoGrid, lastDirections, gridOf, hlast z hz] using hb
  avoid z hz i hi := by
    refine h.notMem_Icc_of_proportional hz (hd z hz) le_rfl i ?_
    rw [hpen z hz]
    simpa [lastTwoGrid, lastDirections, gridOf] using hi
  deriv_ne_zero z hz i hi hzero := by
    have hs : ¬ SurjectsOntoTimesFrom (verticalTangent σ.total
        (inclPoint N (φ (ax z, z.2), z.2))) (Fin.last (j + 1)) := by
      rw [h.surjects_last_iff hz]
      simp only [not_exists, not_not]
      intro v
      rw [hd z hz, hzero, zero_mul]
    refine hs (σ.isBordismFamily_total.submersive _ (h.mem_inter hz).2 _ i ?_)
    rw [inclPoint_eq]
    change (φ (ax z, z.2)).2 (Fin.last (j + 1)) ∈ _
    rw [hlast z hz]
    simpa [lastTwoGrid, lastDirections, gridOf] using hi
  closed z hz hspan := by
    obtain ⟨hlo, hhi⟩ : (σ.intervals (Fin.last (j + 1))).lo 0 z.2 < μ z ∧
        μ z < (σ.intervals (Fin.last (j + 1))).hi (Fin.last _) z.2 := by
      exact hspan 1
    set I := σ.intervals (Fin.last (j + 1))
    have hw : 0 < I.hi (Fin.last _) z.2 - I.lo 0 z.2 := sub_pos.2 (hlo.trans hhi)
    set θ := (μ z - I.lo 0 z.2) / (I.hi (Fin.last _) z.2 - I.lo 0 z.2)
    have hθ₀ : 0 < θ := div_pos (sub_pos.2 hlo) hw
    have hθ₁ : θ < 1 := (div_lt_one hw).2 (sub_lt_sub_right hhi _)
    have heθ : I.lo 0 z.2 + θ * (I.hi (Fin.last _) z.2 - I.lo 0 z.2) = μ z := by
      rw [div_mul_cancel₀ _ hw.ne']
      ring
    let L : ℝ → C(Canon.TopologicalSimplex a.len, ℝ) := fun η ↦
      ⟨fun s ↦ I.lo 0 s + η * (I.hi (Fin.last _) s - I.lo 0 s),
        (I.continuous_lo 0).add
          (continuous_const.mul ((I.continuous_hi _).sub (I.continuous_lo 0)))⟩
    have hlen : ∀ s, 0 < I.hi (Fin.last _) s - I.lo 0 s := fun s ↦
      sub_pos.2 ((I.lo_lt_hi 0 s).trans_le (I.monotone_hi s (Fin.le_last _)))
    have hC := h.isClosed_between (L (θ / 2)) (L ((θ + 1) / 2))
      (fun s ↦ lt_add_of_pos_right _ (mul_pos (by linarith) (hlen s)))
      (fun s ↦ by
        change I.lo 0 s + _ * _ < I.hi (Fin.last _) s
        nlinarith [hlen s])
    refine (closure_minimal ?_ (hC.preimage (hax.prodMk continuous_snd))
      (mem_closure_iff_nhds.2 fun U hU ↦ ?_ :
        z ∈ closure ({w | μ w ∈ Icc (L (θ / 2) w.2) (L ((θ + 1) / 2) w.2)} ∩ axisSet dom ax))).1
    · rintro w ⟨hw', hwJ⟩
      refine ⟨hwJ, fun r ↦ ?_, by rw [hlast w hwJ]; exact hw'⟩
      have hr : r.castSucc ≤ (Fin.last j).castSucc := Fin.castSucc_le_castSucc_iff.2 (Fin.le_last r)
      have hb := h.mem_box hwJ r.castSucc
      exact ⟨le_of_lt (not_le.1 fun e ↦
          h.notMem_Icc_of_proportional hwJ (hd w hwJ) hr 0 ⟨hb.1.le, e⟩),
        le_of_lt (not_le.1 fun e ↦
          h.notMem_Icc_of_proportional hwJ (hd w hwJ) hr (Fin.last _) ⟨e, hb.2.le⟩)⟩
    · have hμc : Continuous μ := continuousOn_univ.1 hμ.continuousOn
      obtain ⟨w, ⟨hwU, hw₀, hw₁⟩, hwJ⟩ := mem_closure_iff_nhds.1 hz _ (inter_mem hU (inter_mem
        ((((L (θ / 2)).continuous.comp continuous_snd).continuousAt.eventually_lt
          hμc.continuousAt (by
            change I.lo 0 z.2 + _ * _ < μ z
            nlinarith)).mono fun _ e ↦ e.le)
        ((hμc.continuousAt.eventually_lt
          ((L ((θ + 1) / 2)).continuous.comp continuous_snd).continuousAt (by
            change μ z < I.lo 0 z.2 + _ * _
            nlinarith)).mono fun _ e ↦ e.le)))
      exact ⟨w, hwU, ⟨hw₀, hw₁⟩, hwJ⟩

end CobordismGeneral.Generation
