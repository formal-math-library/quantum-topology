import Canon.HigherFusion.Ribbon.Proofs.BeadHeights
import Canon.HigherFusion.Ribbon.Proofs.GlueDerivative

/-!
# Functions of the times on the same sides of the middles as the height

A function of times and parameters is compatible with the height of a family of tangles with
beads at a point when it is on the same side of every middle as the height and rises along the
upward directions at the beads.  These conditions are convex, so functions with them glue: over
a closed set of parameters near which the family has germs of heights the glued function is the
height.

## Main definitions

* `HigherFusion.Bead.IsCompatibleHeight`

## Main results

* `HigherFusion.Bead.exists_compatibleHeight`
-/

open Set Filter Canon.Bordism HigherBord HigherTangle
open TangleGeneral.Continuous
open TangleGeneral.Labels (PathSpace)
open scoped Topology ContDiff

noncomputable section

namespace HigherFusion.Bead

variable {S : Type} [TopologicalSpace S] {K : Fin (2 + 1) → ℕ} {c : ℕ} {P : Type}

/-- The number `x` is on the same side of every middle as `y`. -/
def IsOnSameSides (c : ℕ) (y x : ℝ) : Prop :=
  ∀ m, IsMiddle c m → (x < m ↔ y < m) ∧ (m < x ↔ m < y)

/-- The numbers on the same sides of the middles form a convex set. -/
theorem convex_setOf_isOnSameSides (c : ℕ) (y : ℝ) : Convex ℝ {x | IsOnSameSides c y x} := by
  rw [show {x | IsOnSameSides c y x} = ⋂ (m) (_ : IsMiddle c m), {x : ℝ |
      (x < m ↔ y < m) ∧ (m < x ↔ m < y)} by ext x; simp [IsOnSameSides]]
  refine convex_iInter fun m ↦ convex_iInter fun _ ↦ ?_
  rcases lt_trichotomy y m with h | h | h
  · rw [show {x : ℝ | (x < m ↔ y < m) ∧ (m < x ↔ m < y)} = Iio m from Set.ext fun x ↦
      ⟨fun hx ↦ hx.1.2 h, fun hx ↦ ⟨iff_of_true hx h, iff_of_false (mem_Iio.1 hx).not_gt h.not_gt⟩⟩]
    exact convex_Iio m
  · rw [show {x : ℝ | (x < m ↔ y < m) ∧ (m < x ↔ m < y)} = {m} from Set.ext fun x ↦
      ⟨fun hx ↦ le_antisymm (not_lt.1 fun hlt ↦ h.not_gt (hx.2.1 hlt))
        (not_lt.1 fun hlt ↦ h.not_lt (hx.1.1 hlt)), fun hx ↦ by
          rw [mem_singleton_iff.1 hx]
          exact ⟨iff_of_false (lt_irrefl m) h.not_lt, iff_of_false (lt_irrefl m) h.not_gt⟩⟩]
    exact convex_singleton m
  · rw [show {x : ℝ | (x < m ↔ y < m) ∧ (m < x ↔ m < y)} = Ioi m from Set.ext fun x ↦
      ⟨fun hx ↦ hx.2.2 h, fun hx ↦ ⟨iff_of_false (mem_Ioi.1 hx).not_gt h.not_gt, iff_of_true hx h⟩⟩]
    exact convex_Ioi m

/-- On the same sides as a middle is the middle itself. -/
theorem IsOnSameSides.eq {y x : ℝ} (h : IsOnSameSides c y x) (hy : IsMiddle c y) : x = y :=
  le_antisymm (not_lt.1 fun hlt ↦ lt_irrefl y ((h y hy).2.1 hlt))
    (not_lt.1 fun hlt ↦ lt_irrefl y ((h y hy).1.1 hlt))

/-- Near a number that is no middle all numbers are on its sides. -/
theorem eventually_isOnSameSides {y : ℝ} (hy : ¬ IsMiddle c y) :
    ∀ᶠ x in 𝓝 y, IsOnSameSides c x y := by
  have h : ∀ j ∈ Iio c, ∀ᶠ x in 𝓝 y,
      (y < (j : ℝ) + 1 / 2 ↔ x < (j : ℝ) + 1 / 2) ∧
        ((j : ℝ) + 1 / 2 < y ↔ (j : ℝ) + 1 / 2 < x) := fun j hj ↦ by
    rcases lt_trichotomy y ((j : ℝ) + 1 / 2) with h | h | h
    · filter_upwards [Iio_mem_nhds h] with x hx
      exact ⟨iff_of_true h hx, iff_of_false h.not_gt (mem_Iio.1 hx).not_gt⟩
    · exact absurd ⟨j, hj, h⟩ hy
    · filter_upwards [Ioi_mem_nhds h] with x hx
      exact ⟨iff_of_false h.not_gt (mem_Ioi.1 hx).not_gt, iff_of_true h hx⟩
  filter_upwards [(finite_Iio c).eventually_all.2 h] with x hx
  rintro _ ⟨j, hj, rfl⟩
  exact hx j hj

/-- The function is compatible with the height at the point. -/
def IsCompatibleHeight (c : ℕ) (v : P → TangMember (beadPlane S) K) (H : Times × P → ℝ)
    (q : Times × P) : Prop :=
  ∀ z, (v q.2).label (inclLinear (2 + 1) 0 q.1) = some z → IsOnSameSides c z.1.1.2 (H q) ∧
    (IsMiddle c z.1.1.2 → ∀ w, IsUpwardVector z.1.2 w → 0 < fibreDeriv H q (timesDirection w))

/-- A function giving the height is compatible with it. -/
theorem IsHeight.isCompatibleHeight {v : P → TangMember (beadPlane S) K} {H : Times × P → ℝ}
    {q : Times × P} (h : IsHeight c v H q) : IsCompatibleHeight c v H q := fun z hz ↦
  ⟨fun _ _ ↦ by simp [(h z hz).1], (h z hz).2⟩

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Compatible functions of the times.** Germs of heights over an open set of parameters and
compatible functions near the beads elsewhere glue to a function compatible with the height
everywhere, which is the height over a closed set inside the open one. -/
theorem exists_compatibleHeight {v : V → TangMember (beadPlane S) K} (hv : IsTangFamily v)
    {M : Set (Times × V)} (hM : IsOpen M) (hsub : timesTotal v ⊆ M)
    (hclosed : IsOpen (M \ timesTotal v)) {U A : Set V} (hU : IsOpen U) (hA : IsClosed A)
    (hAU : A ⊆ U) (hgerms : HasHeightGerms c fun s : U ↦ v s)
    (hbead : ∀ p ∈ timesTotal v, ∀ z, (v p.2).label (inclLinear (2 + 1) 0 p.1) = some z →
      IsMiddle c z.1.1.2 → ∃ (W : Set (Times × V)) (G : Times × V → ℝ), IsOpen W ∧ p ∈ W ∧
        IsSmoothAlongFibres G W ∧ ∀ q ∈ W, IsCompatibleHeight c v G q) :
    ∃ H : Times × V → ℝ, IsSmoothAlongFibres H M ∧ ∀ q ∈ timesTotal v,
      IsCompatibleHeight c v H q ∧
        (q.2 ∈ A → ∀ z, (v q.2).label (inclLinear (2 + 1) 0 q.1) = some z → z.1.1.2 = H q) := by
  classical
  obtain ⟨w, hw, hwv⟩ := hv.exists_label
  -- the local functions, exact over the closed set
  have hloc : ∀ p : timesTotal v, ∃ (W : Set (Times × V)) (G : Times × V → ℝ), IsOpen W ∧
      p.1 ∈ W ∧ IsSmoothAlongFibres G W ∧ ∀ q ∈ W, IsCompatibleHeight c v G q ∧
        (q.2 ∈ A → IsHeight c v G q) := by
    rintro ⟨p, hp⟩
    by_cases hpA : p.2 ∈ A
    · obtain ⟨W, G, hW, hpW, -, hG, hGv⟩ := hgerms.exists_of_open hU hp (hAU hpA)
      exact ⟨W, G, hW, hpW, hG, fun q hq ↦ ⟨(hGv q hq).isCompatibleHeight, fun _ ↦ hGv q hq⟩⟩
    have hoff : IsOpen {q : Times × V | q.2 ∉ A} := hA.isOpen_compl.preimage continuous_snd
    let x₀ : CobordismLow.totalSet fun s ↦ (v s).base := ⟨(inclLinear (2 + 1) 0 p.1, p.2), hp⟩
    by_cases hm : IsMiddle c (w x₀).1.1.2
    · obtain ⟨W, G, hW, hpW, hG, hGv⟩ := hbead p hp (w x₀) (hwv x₀).1 hm
      exact ⟨W ∩ {q | q.2 ∉ A}, G, hW.inter hoff, ⟨hpW, hpA⟩, hG.mono inter_subset_left,
        fun q hq ↦ ⟨hGv q hq.1, fun h ↦ absurd h hq.2⟩⟩
    · set y := (w x₀).1.1.2
      obtain ⟨O, hOy, hO, hyO⟩ := eventually_nhds_iff.1 (eventually_isOnSameSides (c := c) hm)
      have hpre : IsOpen {x : CobordismLow.totalSet fun s ↦ (v s).base | (w x).1.1.2 ∈ O} :=
        hO.preimage (continuous_snd.comp (continuous_fst.comp (continuous_subtype_val.comp hw)))
      obtain ⟨O', hO', hO'eq⟩ := isOpen_induced_iff.1 hpre
      refine ⟨{q | q.2 ∉ A} ∩ (fun q ↦ (inclLinear (2 + 1) 0 q.1, q.2)) ⁻¹' O', fun _ ↦ y,
        hoff.inter (hO'.preimage (((inclLinear (2 + 1) 0).continuous.comp continuous_fst).prodMk
          continuous_snd)), ⟨hpA, (Set.ext_iff.1 hO'eq x₀).2 hyO⟩,
        isSmoothAlongFibres_const y, fun q hq ↦ ⟨fun z hz ↦ ?_, fun h ↦ absurd h hq.1⟩⟩
      let x : CobordismLow.totalSet fun s ↦ (v s).base :=
        ⟨(inclLinear (2 + 1) 0 q.1, q.2), hv.mem_union hz⟩
      have hwz : w x = z := Option.some_injective _ ((hwv x).1.symm.trans hz)
      rw [← hwz]
      have hxO : (w x).1.1.2 ∈ O := (Set.ext_iff.1 hO'eq x).1 hq.2
      have hside : IsOnSameSides c (w x).1.1.2 y := hOy _ hxO
      exact ⟨hside, fun hz' ↦ absurd ((hside.eq hz').symm ▸ hz') hm⟩
  choose W G hW hpW hG hGv using hloc
  let U' : Option (timesTotal v) → Set (Times × V) := fun i ↦ i.elim (M \ timesTotal v) W
  let g : Option (timesTotal v) → Times × V → ℝ := fun i ↦ i.elim (fun _ ↦ 0) G
  obtain ⟨ρ, hρ⟩ := exists_smoothPartition hM U' (fun i ↦ by cases i; exacts [hclosed, hW _])
    fun q hq ↦ by
      by_cases hqt : q ∈ timesTotal v
      · exact mem_iUnion.2 ⟨some ⟨q, hqt⟩, hpW _⟩
      · exact mem_iUnion.2 ⟨none, hq, hqt⟩
  have hg : ∀ i, IsSmoothAlongFibres (g i) (U' i) := fun i ↦ by
    cases i
    exacts [isSmoothAlongFibres_const 0, hG _]
  refine ⟨fun q ↦ ∑ᶠ i, ρ i q • g i q, hρ.isSmoothAlongFibres_glue hg,
    fun q hq ↦ ⟨fun z hz ↦ ⟨?_, fun hm w' hw' ↦ ?_⟩, fun hqA z hz ↦ ?_⟩⟩
  · refine hρ.glue_mem_convex g (hsub hq) (convex_setOf_isOnSameSides c _) fun i hi ↦ ?_
    cases i with
    | none => exact absurd hq hi.2
    | some j => exact ((hGv j q hi).1 z hz).1
  · refine hρ.fibreDeriv_glue_mem_convex hg (hsub hq) (y := z.1.1.2) (fun i hi ↦ ?_)
      (C := {L | 0 < L (timesDirection w')}) ?_ fun i hi ↦ ?_
    · cases i with
      | none => exact absurd hq hi.2
      | some j => exact ((hGv j q hi).1 z hz).1.eq hm
    · exact convex_halfSpace_gt (𝕜 := ℝ)
        (ContinuousLinearMap.apply ℝ ℝ (timesDirection w')).toLinearMap.isLinear 0
    · cases i with
      | none => exact absurd hq hi.2
      | some j => exact ((hGv j q hi).1 z hz).2 hm w' hw'
  · refine Eq.symm (hρ.glue_mem_convex g (hsub hq) (convex_singleton z.1.1.2) fun i hi ↦ ?_)
    cases i with
    | none => exact absurd hq hi.2
    | some j => exact ((hGv j q hi).2 hqA z hz).1.symm

end HigherFusion.Bead

end
