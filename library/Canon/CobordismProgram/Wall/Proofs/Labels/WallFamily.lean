import Canon.CobordismProgram.Wall.Proofs.Folded.Filtration

/-!
# The wall of a family as a family of bordisms

The wall of a labelled family with a wall keeps away from the cuts of the first direction, so with
the first time as its first position it is a family of bordisms in the other times, one dimension
lower.  Its frame is that of the wall and its labels are those of the family.

## Main definitions

* `CobordismProgram.Wall.IsWalled x`: a labelled family has a wall.
* `CobordismProgram.Wall.wallFamily hx`: the wall, as a labelled family one dimension lower.

## Main results

* `CobordismProgram.Wall.exists_chart_wallSet`: the wall in coordinates, with its tangent spaces.
* `CobordismProgram.Wall.isBordismFamily_wallSet`.
-/

open CategoryTheory Opposite Set Filter Canon Canon.Bordism
open CobordismGeneral (labelType)
open CobordismLow.Opens (value)
open CobordismProgram.Folded (wallPlace wallLift wallSet wallFrame wallPlace_apply wallLift_apply
  wallPlace_wallLift wallLift_wallPlace wallLift_wallFrame linearIndependent_wallFrame)
open scoped Topology

noncomputable section

namespace CobordismProgram.Wall

variable {n l : ℕ}

/-- The first coordinates of a place of the wall over first coordinates one dimension lower. -/
def wallLiftChart (n N : ℕ) :
    (Fin (N + 1) → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin (N + 1) → ℝ) × (Fin (n + 1) → ℝ) :=
  (projLinear (n + 1) (N + 1)).comp ((wallLift n).comp (inclLinear n (N + 1)))

/-- A place with positions in the first coordinates lies over one with positions there. -/
theorem inclPoint_wallLiftChart {N : ℕ}
    (q : ((Fin (N + 1) → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l) :
    inclPoint (N + 1) (wallLiftChart n N q.1, q.2) =
      ((wallLift n (inclPoint (N + 1) q).1, q.2) : Point (n + 1) l) := by
  rw [inclPoint_eq q]
  refine inclPoint_projLinear (p := ((wallLift n (inclLinear n (N + 1) q.1), q.2) :
    Point (n + 1) l)) fun j hj ↦ ?_
  simp [wallLift_apply, inclLinear, show ¬ j ≤ N by omega, show j ≠ 0 by omega]

/-- A vector with first coordinate zero comes from one dimension lower. -/
theorem exists_wallLiftChart_eq {N : ℕ} {u : (Fin (N + 1) → ℝ) × (Fin (n + 1) → ℝ)}
    (hu : u.1 0 = 0) : ∃ v, wallLiftChart n N v = u := by
  refine ⟨projLinear n (N + 1) (wallPlace n (inclLinear (n + 1) (N + 1) u)), ?_⟩
  have hfix : inclLinear n (N + 1) (projLinear n (N + 1)
      (wallPlace n (inclLinear (n + 1) (N + 1) u))) =
        wallPlace n (inclLinear (n + 1) (N + 1) u) := by
    refine Prod.ext (funext fun j ↦ ?_) rfl
    by_cases hj : j < N + 1
    · simp [inclLinear, projLinear, show j ≤ N by omega]
    · simp [inclLinear, projLinear, wallPlace_apply, show ¬ j ≤ N by omega, show j ≠ 0 by omega]
  show projLinear (n + 1) (N + 1) (wallLift n (inclLinear n (N + 1) _)) = u
  rw [hfix, wallLift_wallPlace (by simpa [inclLinear] using hu), projLinear_inclLinear]

/-- **The wall in coordinates.** Where the members are transverse to the wall it is a family of
submanifolds of one dimension less, tangent to what of the tangent spaces lies in the wall. -/
theorem exists_chart_wallSet {N : ℕ} {M : Set (Point (n + 1) l)}
    (hN : ∀ p ∈ M, ∀ j, N + 1 ≤ j → p.1.1 j = 0)
    (hfam : IsFibrewiseSubmanifold (n + 1) (inclPoint (N + 1) ⁻¹' M))
    (h0 : ∀ p ∈ M, p.1.1 0 = 0 → ∃ v ∈ verticalTangent M p, v.1 0 ≠ 0) :
    (∀ q ∈ wallSet M, ∀ j, N + 1 ≤ j → q.1.1 j = 0) ∧
      IsFibrewiseSubmanifold n (inclPoint (N + 1) ⁻¹' wallSet M) ∧
      ∀ q ∈ wallSet M, ∀ u, u ∈ verticalTangent (wallSet M) q ↔
        wallLift n u ∈ verticalTangent M ((wallLift n q.1, q.2) : Point (n + 1) l) := by
  have hNM : ∀ q ∈ wallSet M, ∀ j, N + 1 ≤ j → q.1.1 j = 0 := fun q hq j hj ↦ by
    simpa [wallLift_apply, show j ≠ 0 by omega] using hN _ hq j hj
  let Ψ := wallLiftChart n N
  have hd : ∀ q : ((Fin (N + 1) → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l,
      fibreDeriv (fun y ↦ Ψ y.1) q = Ψ := fun q ↦ Ψ.fderiv
  obtain ⟨hsub, htan⟩ := hfam.preimage_transverse (d' := n) continuous_id isOpen_univ
    (IsSmoothAlongFibres.of_contDiff (g := Ψ) Ψ.contDiff) (by simp; omega) fun q _ hq ↦ by
      let r : Point (n + 1) l := inclPoint (N + 1) (Ψ q.1, q.2)
      have hr0 : r.1.1 0 = 0 := by
        show (inclPoint (N + 1) (wallLiftChart n N q.1, q.2)).1.1 0 = 0
        rw [inclPoint_wallLiftChart]
        simp [wallLift_apply]
      obtain ⟨v, hv, hv0⟩ := h0 r hq hr0
      rw [show verticalTangent M r = _ from verticalTangent_inclPoint hN _] at hv
      obtain ⟨e, he, rfl⟩ := hv
      have he0 : e.1 0 ≠ 0 := by simpa [inclLinear] using hv0
      refine eq_top_iff.2 fun w _ ↦ Submodule.mem_sup.2 ⟨w - (w.1 0 / e.1 0) • e, ?_,
        (w.1 0 / e.1 0) • e, Submodule.smul_mem _ _ he, sub_add_cancel _ _⟩
      rw [hd]
      exact exists_wallLiftChart_eq (by simp [he0])
  have hset : inclPoint (N + 1) ⁻¹' wallSet M =
      univ ∩ (fun q ↦ (Ψ q.1, id q.2)) ⁻¹' (inclPoint (N + 1) ⁻¹' M) := by
    ext q
    rw [mem_inter_iff, and_iff_right (mem_univ q)]
    show ((wallLift n (inclPoint (N + 1) q).1, (inclPoint (N + 1) q).2) : Point (n + 1) l) ∈ M ↔
      inclPoint (N + 1) (wallLiftChart n N q.1, q.2) ∈ M
    rw [inclPoint_wallLiftChart]
    rfl
  refine ⟨hNM, hset ▸ hsub, fun q hq u ↦ ?_⟩
  obtain ⟨q₀, rfl⟩ := exists_inclPoint (hNM q hq)
  have hq₀ : inclPoint (N + 1) (Ψ q₀.1, q₀.2) =
      ((wallLift n (inclPoint (N + 1) q₀).1, (inclPoint (N + 1) q₀).2) : Point (n + 1) l) :=
    inclPoint_wallLiftChart q₀
  have hT : ∀ v, v ∈ Submodule.span ℝ (tangentConeAt ℝ
      {e | (e, q₀.2) ∈ inclPoint (N + 1) ⁻¹' wallSet M} q₀.1) ↔
        Ψ v ∈ Submodule.span ℝ (tangentConeAt ℝ
          {e | (e, q₀.2) ∈ inclPoint (N + 1) ⁻¹' M} (Ψ q₀.1)) := fun v ↦ by
    rw [hset, htan q₀ (hset ▸ hq), Submodule.mem_comap, hd]
    rfl
  rw [verticalTangent_inclPoint hNM, ← hq₀, verticalTangent_inclPoint hN]
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨Ψ v, (hT v).1 hv, ?_⟩
    have h := congrArg Prod.fst (inclPoint_wallLiftChart (l := l) (v, q₀.2))
    simp only [inclPoint_eq] at h
    exact h
  · rintro ⟨e, he, heu⟩
    have hpl : inclLinear n (N + 1) (projLinear n (N + 1) u) = u := by
      refine Prod.ext (funext fun j ↦ ?_) rfl
      by_cases hj : j < N + 1
      · simp [inclLinear, projLinear, show j ≤ N by omega]
      · have := congrFun (congrArg Prod.fst heu) j
        simpa [inclLinear, projLinear, wallLift_apply, show ¬ j ≤ N by omega,
          show j ≠ 0 by omega] using this
    refine ⟨projLinear n (N + 1) u, (hT _).2 ?_, hpl⟩
    have hΨ : Ψ (projLinear n (N + 1) u) = e := by
      show projLinear (n + 1) (N + 1) (wallLift n (inclLinear n (N + 1) _)) = e
      rw [hpl, ← heu]
      exact projLinear_inclLinear e
    exact hΨ.symm ▸ he

variable {L : Type} [TopologicalSpace L] {m : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory}
  {x : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k a}

/-- A labelled family has a wall. -/
abbrev IsWalled (x : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k a) : Prop :=
  Excision.IsAdmissible (Folded.labelledWallSide n L) x

variable (hx : IsWalled x)
include hx

/-- At the wall the last vector of the frame points to the positive side. -/
theorem IsWalled.inward (p : x.family.total) (h0 : p.1.1.1 0 = 0) :
    0 < ((value x p).1 (Fin.last n)).1 0 :=
  hx.1 p h0

/-- Over an interval the tangent vectors map onto the first coordinate and the later times. -/
theorem IsWalled.exists_leaving (p : x.family.total) (h0 : p.1.1.1 0 = 0) (i : Fin (n + 1))
    (j : Fin (k i + 1))
    (hj : p.1.1.2 i ∈ Icc ((x.family.intervals i).lo j p.1.2) ((x.family.intervals i).hi j p.1.2))
    (c : ℝ) (w : Fin (n + 1) → ℝ) :
    ∃ v ∈ verticalTangent x.family.total p.1, v.1 0 = c ∧ ∀ i', i ≤ i' → v.2 i' = w i' :=
  hx.2 i j p hj h0 c w

/-- The wall keeps away from the cuts of the first direction. -/
theorem IsWalled.notMem_first (p : x.family.total) (h0 : p.1.1.1 0 = 0) (j : Fin (k 0 + 1)) :
    p.1.1.2 0 ∉ Icc ((x.family.intervals 0).lo j p.1.2) ((x.family.intervals 0).hi j p.1.2) := by
  intro hj
  obtain ⟨hd, hfin⟩ := x.family.isBordismFamily_total.finrank_verticalTangent p.2
  let T : verticalTangent x.family.total p.1 →ₗ[ℝ] ℝ × (Fin (n + 1) → ℝ) :=
    (((LinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) 0).comp
      (LinearMap.fst ℝ (ℕ → ℝ) (Fin (n + 1) → ℝ))).prod
        (LinearMap.snd ℝ (ℕ → ℝ) (Fin (n + 1) → ℝ))).comp (Submodule.subtype _)
  have hT : Function.Surjective T := fun ⟨c, w⟩ ↦ by
    obtain ⟨v, hv, hv0, hvw⟩ := hx.exists_leaving p h0 0 j hj c w
    exact ⟨⟨v, hv⟩, Prod.ext hv0 (funext fun i ↦ hvw i (Fin.zero_le _))⟩
  have h := T.finrank_le_finrank_of_surjective hT
  simp [hd] at h

/-- The times of the wall in the first direction lie between the first and the last interval. -/
theorem IsWalled.first_mem (p : x.family.total) (h0 : p.1.1.1 0 = 0) :
    p.1.1.2 0 ∈ Icc ((x.family.intervals 0).hi 0 p.1.2)
      ((x.family.intervals 0).lo (Fin.last _) p.1.2) := by
  have hb := x.family.isBordismFamily_total.mem_box p.1 p.2 0
  constructor
  · by_contra h
    exact hx.notMem_first p h0 0 ⟨hb.1.le, (not_le.1 h).le⟩
  · by_contra h
    exact hx.notMem_first p h0 (Fin.last _) ⟨(not_le.1 h).le, hb.2.le⟩

omit hx in
/-- Tangent vectors of a part are those of the family. -/
theorem mem_total_of_mem (β : Fin m) {p : Point (n + 1) a.len} (hp : p ∈ x.family.part β) :
    p ∈ x.family.total :=
  mem_iUnion.2 ⟨β, hp⟩

/-- **The wall of a part is a family of bordisms** in the other times. -/
theorem isBordismFamily_wallSet (β : Fin m) :
    IsBordismFamily (fun i : Fin n ↦ x.family.intervals i.succ)
      (wallSet (x.family.part β)) := by
  have hM := x.family.isBordismFamily β
  have hω : Continuous fun q : Point n a.len ↦ ((wallLift n q.1, q.2) : Point (n + 1) a.len) :=
    ((wallLift n).continuous.comp continuous_fst).prodMk continuous_snd
  obtain ⟨N₀, hN₀⟩ := hM.exists_chart_le
  obtain ⟨hN, hfam⟩ := hN₀ (N₀ + 1) N₀.le_succ
  have htrans : ∀ p ∈ x.family.part β, p.1.1 0 = 0 →
      ∃ v ∈ verticalTangent (x.family.part β) p, v.1 0 ≠ 0 := fun p hp h0 ↦
    ⟨(value x ⟨p, mem_total_of_mem β hp⟩).1 (Fin.last n),
      (BordismFamily.verticalTangent_part x.family hp).ge
        (((x.str : TangentField (labelType (n + 1) L) x.family.total).isAdmissible
          ⟨p, mem_total_of_mem β hp⟩).2 (Fin.last n)),
      (hx.inward ⟨p, mem_total_of_mem β hp⟩ h0).ne'⟩
  obtain ⟨hNw, hfamw, htanw⟩ := exists_chart_wallSet hN hfam htrans
  have hmem : ∀ q ∈ wallSet (x.family.part β),
      q.1.1 0 ∈ Icc ((x.family.intervals 0).hi 0 q.2)
        ((x.family.intervals 0).lo (Fin.last _) q.2) := fun q hq ↦ by
    simpa [wallLift_apply] using
      hx.first_mem ⟨_, mem_total_of_mem β hq⟩ (by simp [wallLift_apply])
  have htime : ∀ q : Point n a.len, ∀ i : Fin n, (wallLift n q.1).2 i.succ = q.1.2 i := fun q i ↦ by
    simp [wallLift_apply]
  refine
    { mem_box := fun q hq i ↦ by simpa [timeParam, htime] using hM.mem_box _ hq i.succ
      exists_chart := ⟨N₀ + 1, hNw, hfamw⟩
      isClosed := fun q hq hbox ↦ ?_
      proper := fun K hK hKbox ↦ ?_
      bounded := ?_
      submersive := fun q hq i j hij ↦ ?_ }
  · refine hM.isClosed ((wallLift n q.1, q.2) : Point (n + 1) a.len)
      (map_mem_closure (f := fun q ↦ ((wallLift n q.1, q.2) : Point (n + 1) a.len)) hω hq
        fun q' hq' ↦ hq') fun i ↦ ?_
    induction i using Fin.cases with
    | zero =>
      have hc : IsClosed {q : Point n a.len | q.1.1 0 ∈ Icc ((x.family.intervals 0).hi 0 q.2)
          ((x.family.intervals 0).lo (Fin.last _) q.2)} :=
        (isClosed_le (((x.family.intervals 0).continuous_hi 0).comp continuous_snd)
          (by fun_prop)).inter (isClosed_le (by fun_prop)
            (((x.family.intervals 0).continuous_lo _).comp continuous_snd))
      obtain ⟨h₁, h₂⟩ := closure_minimal (fun q' hq' ↦ hmem q' hq') hc hq
      simp only [timeParam, wallLift_apply, Fin.cons_zero]
      exact ⟨((x.family.intervals 0).lo_lt_hi 0 _).trans_le h₁,
        h₂.trans_lt ((x.family.intervals 0).lo_lt_hi _ _)⟩
    | succ i => simpa [timeParam, htime] using hbox i
  · let K' : Set ((Fin (n + 1) → ℝ) × TopologicalSimplex a.len) :=
      {z | (Fin.tail z.1, z.2) ∈ K ∧ z.1 0 ∈ Icc ((x.family.intervals 0).hi 0 z.2)
        ((x.family.intervals 0).lo (Fin.last _) z.2)}
    obtain ⟨A, hA⟩ := (isCompact_range ((x.family.intervals 0).continuous_hi 0)).bddBelow
    obtain ⟨B, hB⟩ :=
      (isCompact_range ((x.family.intervals 0).continuous_lo (Fin.last _))).bddAbove
    have hK' : IsCompact K' := by
      have hc : Continuous fun z : ℝ × ((Fin n → ℝ) × TopologicalSimplex a.len) ↦
          ((Fin.cons z.1 z.2.1, z.2.2) : (Fin (n + 1) → ℝ) × TopologicalSimplex a.len) :=
        (continuous_pi fun i ↦ by
          induction i using Fin.cases with
          | zero => exact continuous_fst
          | succ i => exact (continuous_apply i).comp (continuous_fst.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_snd)
      refine ((isCompact_Icc (a := A) (b := B)).prod hK |>.image hc).of_isClosed_subset ?_ ?_
      · exact (hK.isClosed.preimage (((continuous_pi fun i : Fin n ↦
            (continuous_apply i.succ).comp continuous_fst)).prodMk continuous_snd)).inter
          ((isClosed_le (((x.family.intervals 0).continuous_hi 0).comp continuous_snd)
            ((continuous_apply 0).comp continuous_fst)).inter
              (isClosed_le ((continuous_apply 0).comp continuous_fst)
                (((x.family.intervals 0).continuous_lo _).comp continuous_snd)))
      · rintro ⟨z, s⟩ ⟨hzK, h₁, h₂⟩
        exact ⟨(z 0, (Fin.tail z, s)),
          ⟨⟨(hA ⟨s, rfl⟩).trans h₁, h₂.trans (hB ⟨s, rfl⟩)⟩, hzK⟩,
          Prod.ext (Fin.cons_self_tail z) rfl⟩
    have hK'box : K' ⊆ x.family.intervals.box := fun z hz i ↦ by
      induction i using Fin.cases with
      | zero => exact ⟨((x.family.intervals 0).lo_lt_hi 0 _).trans_le hz.2.1,
          hz.2.2.trans_lt ((x.family.intervals 0).lo_lt_hi _ _)⟩
      | succ i => exact hKbox hz.1 i
    have hc := (hM.proper K' hK' hK'box).inter_right
      (isClosed_eq (f := fun p : Point (n + 1) a.len ↦ p.1.1 0) (g := fun _ ↦ 0) (by fun_prop)
        continuous_const)
    have hπ : Continuous fun p : Point (n + 1) a.len ↦ ((wallPlace n p.1, p.2) : Point n a.len) :=
      ((wallPlace n).continuous.comp continuous_fst).prodMk continuous_snd
    convert hc.image hπ using 1
    ext q
    constructor
    · rintro ⟨hq, hqK⟩
      refine ⟨(wallLift n q.1, q.2), ⟨⟨hq, ⟨?_, ?_⟩⟩, by simp [wallLift_apply]⟩, ?_⟩
      · simpa [timeParam, wallLift_apply] using hqK
      · simpa [timeParam, wallLift_apply] using hmem q hq
      · exact Prod.ext (wallPlace_wallLift q.1) rfl
    · rintro ⟨p, ⟨⟨hp, hpK⟩, hp0⟩, rfl⟩
      refine ⟨?_, by simpa [timeParam, wallPlace_apply] using hpK.1⟩
      show (wallLift n (wallPlace n p.1), p.2) ∈ x.family.part β
      rwa [wallLift_wallPlace hp0]
  · refine Bornology.forall_isBounded_image_eval_iff.1 fun j ↦ ?_
    rcases eq_or_ne j 0 with rfl | hj
    · obtain ⟨A, hA⟩ := (isCompact_range ((x.family.intervals 0).continuous_hi 0)).bddBelow
      obtain ⟨B, hB⟩ :=
        (isCompact_range ((x.family.intervals 0).continuous_lo (Fin.last _))).bddAbove
      refine (Metric.isBounded_Icc A B).subset ?_
      rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨(hA ⟨q.2, rfl⟩).trans (hmem q hq).1, (hmem q hq).2.trans (hB ⟨q.2, rfl⟩)⟩
    · refine (Bornology.forall_isBounded_image_eval_iff.2 hM.bounded j).subset ?_
      rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, hq, rfl⟩, by simp [wallLift_apply, hj]⟩
  · intro w
    let p : x.family.total := ⟨(wallLift n q.1, q.2), mem_total_of_mem β hq⟩
    obtain ⟨v, hv, hv0, hvw⟩ := hx.exists_leaving p (by simp [p, wallLift_apply]) i.succ j
      (by simpa [p, htime] using hij) 0 (Fin.cons 0 w)
    refine ⟨wallPlace n v, ?_, fun i' hi' ↦ ?_⟩
    · rw [htanw q hq, wallLift_wallPlace hv0, BordismFamily.verticalTangent_part x.family hq]
      exact hv
    · simpa [wallPlace_apply, Fin.tail] using hvw i'.succ (Fin.succ_le_succ_iff.2 hi')

/-- The wall as a family of bordisms one dimension lower. -/
def wallBordism : BordismFamily n m (fun i ↦ k i.succ) a.len where
  intervals i := x.family.intervals i.succ
  part β := wallSet (x.family.part β)
  isBordismFamily := isBordismFamily_wallSet hx
  disjoint _ _ hne := Set.disjoint_left.2 fun _ h h' ↦
    Set.disjoint_left.1 (x.family.disjoint hne) h h'

/-- The points of the wall are those of the family on the wall. -/
theorem total_wallBordism : (wallBordism hx).total = wallSet x.family.total :=
  Set.ext fun q ↦ by simp [BordismFamily.total, wallBordism, wallSet]

/-- The tangent spaces of the wall. -/
theorem mem_verticalTangent_wallBordism {q : Point n a.len} (hq : q ∈ (wallBordism hx).total)
    (u : Ambient n) : u ∈ verticalTangent (wallBordism hx).total q ↔
      wallLift n u ∈ verticalTangent x.family.total
        ((wallLift n q.1, q.2) : Point (n + 1) a.len) := by
  obtain ⟨N₀, hN₀⟩ := x.family.isBordismFamily_total.exists_chart_le
  obtain ⟨hN, hfam⟩ := hN₀ (N₀ + 1) N₀.le_succ
  have htrans : ∀ p ∈ x.family.total, p.1.1 0 = 0 →
      ∃ v ∈ verticalTangent x.family.total p, v.1 0 ≠ 0 := fun p hp h0 ↦
    ⟨(value x ⟨p, hp⟩).1 (Fin.last n),
      ((x.str : TangentField (labelType (n + 1) L) x.family.total).isAdmissible ⟨p, hp⟩).2 _,
      (hx.inward ⟨p, hp⟩ h0).ne'⟩
  rw [total_wallBordism] at hq ⊢
  exact (exists_chart_wallSet hN hfam htrans).2.2 q hq u

/-- The point of the family under a point of the wall. -/
def wallPoint (q : (wallBordism hx).total) : x.family.total :=
  ⟨(wallLift n q.1.1, q.1.2), (Set.ext_iff.1 (total_wallBordism hx) q.1).1 q.2⟩

/-- It depends continuously on the point. -/
theorem continuous_wallPoint : Continuous (wallPoint hx) :=
  (((wallLift n).continuous.comp continuous_subtype_val.fst).prodMk
    continuous_subtype_val.snd).subtype_mk _

/-- It lies on the wall. -/
theorem wallPoint_fst_zero (q : (wallBordism hx).total) : (wallPoint hx q).1.1.1 0 = 0 :=
  Folded.fst_wallLift_zero q.1.1

/-- **The wall of a labelled family**, with the frame of the wall and the labels of the family. -/
def wallFamily : StructuredFamily (fieldStructure (labelType n L)) m (fun i ↦ k i.succ) a :=
  ⟨wallBordism hx, ({
    value := fun q ↦ ((wallFrame (value x (wallPoint hx q)).1, (value x (wallPoint hx q)).2) :
      (Fin n → Ambient n) × L)
    continuous_value := by
      have hv : Continuous fun q ↦ ((value x (wallPoint hx q)) :
          (Fin (n + 1) → Ambient (n + 1)) × L) :=
        (x.str : TangentField (labelType (n + 1) L) x.family.total).continuous_value.comp
          (continuous_wallPoint hx)
      have hc : ∀ i, Continuous fun q ↦ (value x (wallPoint hx q)).1 i := fun i ↦
        (continuous_apply i).comp hv.fst
      have h0 : ∀ i, Continuous fun q ↦ ((value x (wallPoint hx q)).1 i).1 0 := fun i ↦
        ((continuous_apply 0).comp continuous_fst).comp (hc i)
      exact (continuous_pi fun j ↦ (wallPlace n).continuous.comp ((hc _).sub
        (((h0 _).div (h0 _) fun q ↦
          (hx.inward _ (wallPoint_fst_zero hx q)).ne').smul (hc _)))).prodMk hv.snd
    isAdmissible := fun q ↦ by
      have hadm := (x.str : TangentField (labelType (n + 1) L) x.family.total).isAdmissible
        (wallPoint hx q)
      have hpos := hx.inward _ (wallPoint_fst_zero hx q)
      refine ⟨linearIndependent_wallFrame hpos.ne' hadm.1, fun i ↦ ?_⟩
      rw [mem_verticalTangent_wallBordism hx q.2, wallLift_wallFrame hpos.ne']
      exact Submodule.sub_mem _ (hadm.2 _) (Submodule.smul_mem _ _ (hadm.2 _)) } :
    TangentField (labelType n L) (wallBordism hx).total)⟩

omit hx in
/-- A pullback of a family with a wall has one. -/
theorem IsWalled.pullField {b : SimplexCategory} (hx : IsWalled x)
    (u : C(TopologicalSimplex b.len, TopologicalSimplex a.len)) :
    IsWalled (CobordismLow.DimensionOne.pullField u x) :=
  Excision.IsAdmissible.piece_top hx (CobordismLow.Stage.isPiece_pullField (n + 1) x u)

omit hx in
/-- The wall of a pullback is the pullback of the wall. -/
theorem wallFamily_pullField {b : SimplexCategory} (hx : IsWalled x)
    (u : C(TopologicalSimplex b.len, TopologicalSimplex a.len)) :
    wallFamily (hx.pullField u) = CobordismLow.DimensionOne.pullField u (wallFamily hx) :=
  StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl

omit hx in
/-- A labelled family has a wall on which the critical points of the last time have data in
`Q`. -/
def IsWallDataIn {n : ℕ} {k : Fin (n + 2) → ℕ}
    (Q : CobordismGeneral.CriticalData (n + 1) L → Prop)
    (x : StructuredFamily (fieldStructure (labelType (n + 2) L)) m k a) : Prop :=
  ∃ hx : IsWalled x, CobordismGeneral.HasCriticalPointsIn Q (wallFamily hx)

end CobordismProgram.Wall
