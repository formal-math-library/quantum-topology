/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Layering.Basic
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Model.Flip
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# A layering between flips of its first stage

Disjoint flips that lead to the first stage of a layering are put before it, and the same flips
undone, moved to the last stage by the monodromy, after it.  The layering so obtained starts at the
triangulation before the flips.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.FirstFlips`: disjoint flips onto the first stage.
* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.FirstFlips.mixed`: the stages between.
* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.FirstFlips.layering`: the layering.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.FirstFlips.stage_middle`: its middle stages are those
  of the given layering.
-/

open Set Function Topology

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

/-- The exchange of the two diagonals in the places round a quadrilateral. -/
def crossPlaces : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 1 * Equiv.swap 2 3

/-- The ratios with the diagonals exchanged. -/
def Ratios.crossed (r : Ratios) : Ratios where
  coeff i := r.coeff (crossPlaces i)
  pos i := r.pos _
  sum₀ := by simpa [crossPlaces, Equiv.swap_apply_def] using r.sum₁
  sum₁ := by simpa [crossPlaces, Equiv.swap_apply_def] using r.sum₀

/-- The reflection of the square that exchanges the diagonals. -/
def crossSquare : C(Square, Square) :=
  ⟨fun x => ⟨(-x.1.2, -x.1.1), by rw [abs_neg, abs_neg, add_comm]; exact x.2⟩, by fun_prop⟩

theorem crossSquare_crossSquare (x : Square) : crossSquare (crossSquare x) = x := by
  simp [crossSquare]

theorem crossSquare_mem_innerSquare {x : Square} :
    crossSquare x ∈ innerSquare ↔ x ∈ innerSquare := by
  simp [crossSquare, innerSquare, add_comm]

/-- The projection with the diagonals exchanged is the reflected one. -/
theorem proj_crossed (ρ : Equiv.Perm (Fin 4)) (r : Ratios) (y : stdSimplex ℝ (Fin 4)) :
    proj (ρ * crossPlaces) r.crossed y = crossSquare (proj ρ r y) := by
  have h : ∀ i, scaled (ρ * crossPlaces) r.crossed y i = scaled ρ r y (crossPlaces i) := fun i =>
    rfl
  have hneg : ∀ a b s : ℝ, sided a b (-s) = -sided b a s := fun a b s => by
    rcases le_total s 0 with hs | hs <;> simp [sided, hs]
  refine Subtype.ext (Prod.ext ?_ ?_)
  · show sided _ _ _ = -sided _ _ _
    rw [← hneg, neg_sub, h, h]
    simp [Ratios.crossed, crossPlaces, Equiv.swap_apply_def]
  · show sided _ _ _ = -sided _ _ _
    rw [← hneg, neg_sub, h, h]
    simp [Ratios.crossed, crossPlaces, Equiv.swap_apply_def]

theorem lowerFace_crossed (ρ : Equiv.Perm (Fin 4)) (b : Bool) :
    lowerFace (ρ * crossPlaces) b = upperFace ρ b := by
  cases b <;> simp [lowerFace, upperFace, crossPlaces, Equiv.swap_apply_def]

theorem upperFace_crossed (ρ : Equiv.Perm (Fin 4)) (b : Bool) :
    upperFace (ρ * crossPlaces) b = lowerFace ρ b := by
  cases b <;> simp [lowerFace, upperFace, crossPlaces, Equiv.swap_apply_def]

/-- An open point of a lower face is known from its projection among those of the lower faces. -/
theorem eq_of_proj_lowerFace_eq {ρ : Equiv.Perm (Fin 4)} {r : Ratios} {b b' : Bool}
    {q q' : stdSimplex ℝ (Fin 3)} (hq : ∀ l, 0 < q l)
    (e : proj ρ r (stdSimplex.map (lowerFace ρ b).succAbove q) =
      proj ρ r (stdSimplex.map (lowerFace ρ b').succAbove q')) : b = b' ∧ q = q' := by
  have hy := Model.eq_of_proj_eq_of_weight e
    (by rw [Model.lowWeight_face, Model.lowWeight_face])
  have hb : lowerFace ρ b' = lowerFace ρ b := by
    by_contra hne
    obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hne
    have h₀ : (stdSimplex.map (lowerFace ρ b).succAbove q : stdSimplex ℝ (Fin 4))
        ((lowerFace ρ b).succAbove l) = 0 := by
      rw [hl, hy]
      exact Model.map_succAbove_apply_self _ _
    exact (hq l).ne' ((stdSimplex.map_succAbove_apply _ q l).symm.trans h₀)
  obtain rfl := lowerFace_injective ρ hb
  exact ⟨rfl, stdSimplex.ext (funext fun l =>
    ((stdSimplex.map_succAbove_apply (lowerFace ρ b') q l).symm.trans
      (congrArg (fun y : stdSimplex ℝ (Fin 4) => y ((lowerFace ρ b').succAbove l)) hy)).trans
      (stdSimplex.map_succAbove_apply _ q' l))⟩

/-- An open point of a lower face lies over the inside of the square. -/
theorem proj_lowerFace_mem_innerSquare (ρ : Equiv.Perm (Fin 4)) (r : Ratios) (b : Bool)
    {q : stdSimplex ℝ (Fin 3)} (hq : ∀ l, 0 < q l) :
    proj ρ r (stdSimplex.map (lowerFace ρ b).succAbove q) ∈ innerSquare := by
  obtain ⟨⟨h₁, h₂⟩, -⟩ := weights_face ρ r hq b
  rw [proj_mem_innerSquare]
  linarith

namespace Layering

variable {Y : Type} [TopologicalSpace Y] {U : Set Y} {μ : Y → Y}

/-- **Disjoint flips onto the first stage** of a layering: their quadrilaterals have the triangles
of the first stage as upper faces, and meet no other one inside. -/
structure FirstFlips (L : Layering Y U μ) (m : ℕ) where
  /-- The two triangles of a flip. -/
  pair : Fin m → Bool → Fin L.size
  /-- The places of the corners in the quadrilateral. -/
  order : Fin m → Equiv.Perm (Fin 4)
  /-- The ratios in which its diagonals cut each other. -/
  ratios : Fin m → Ratios
  /-- The signs of the tetrahedra. -/
  positive : Fin m → Bool
  /-- The quadrilaterals. -/
  quad : Fin m → C(Square, Y)
  pair_injective : Injective fun x : Fin m × Bool => pair x.1 x.2
  tri_upper : ∀ g b q, L.tri 0 (pair g b) q =
    quad g (proj (order g) (ratios g) (stdSimplex.map (upperFace (order g) b).succAbove q))
  rising_upper : ∀ g b, L.rising 0 (pair g b) =
    (positive g == DualModel.isUpper (upperFace (order g) b))
  quad_eq : ∀ g x x', x ∈ innerSquare → quad g x = quad g x' → x = x'
  quad_mem : ∀ g, ∀ x ∈ innerSquare, quad g x ∈ U
  notMem : ∀ g i, (∀ b, pair g b ≠ i) → ∀ q, L.tri 0 i q ∉ quad g '' innerSquare

namespace FirstFlips

variable {L : Layering Y U μ} {m : ℕ} (F : L.FirstFlips m)

/-- A triangle before its flip. -/
def turned (g : Fin m) (b : Bool) : C(stdSimplex ℝ (Fin 3), Y) :=
  (F.quad g).comp ⟨fun q => proj (F.order g) (F.ratios g)
      (stdSimplex.map (lowerFace (F.order g) b).succAbove q),
    (continuous_proj _ _).comp (stdSimplex.continuous_map _)⟩

open scoped Classical in
/-- **The stage before the flips in `P`**: their triangles are not flipped yet. -/
def mixed (P : Fin m → Prop) : Fin L.size → C(stdSimplex ℝ (Fin 3), Y) :=
  extend (fun x : Fin m × Bool => F.pair x.1 x.2)
    (fun x => if P x.1 then F.turned x.1 x.2 else L.tri 0 (F.pair x.1 x.2)) (L.tri 0)

open scoped Classical in
/-- The directions of the dual strands before the flips in `P`. -/
def mixedRising (P : Fin m → Prop) : Fin L.size → Bool :=
  extend (fun x : Fin m × Bool => F.pair x.1 x.2)
    (fun x => if P x.1 then !(F.positive x.1 == DualModel.isUpper (lowerFace (F.order x.1) x.2))
      else L.rising 0 (F.pair x.1 x.2)) (L.rising 0)

variable {P : Fin m → Prop}

theorem mixed_pair {g : Fin m} (b : Bool) (h : P g) :
    F.mixed P (F.pair g b) = F.turned g b ∧
      F.mixedRising P (F.pair g b) =
        !(F.positive g == DualModel.isUpper (lowerFace (F.order g) b)) := by
  constructor
  · refine (F.pair_injective.extend_apply _ _ (g, b)).trans ?_
    simp [h]
  · refine (F.pair_injective.extend_apply _ _ (g, b)).trans ?_
    simp [h]

theorem mixed_of_notMem {i : Fin L.size} (h : ∀ g b, P g → F.pair g b ≠ i) :
    F.mixed P i = L.tri 0 i ∧ F.mixedRising P i = L.rising 0 i := by
  by_cases hi : ∃ x : Fin m × Bool, F.pair x.1 x.2 = i
  · obtain ⟨x, rfl⟩ := hi
    have hP : ¬ P x.1 := fun hx => h x.1 x.2 hx rfl
    constructor
    · refine (F.pair_injective.extend_apply _ _ x).trans ?_
      simp [hP]
    · refine (F.pair_injective.extend_apply _ _ x).trans ?_
      simp [hP]
  · exact ⟨extend_apply' _ _ _ hi, extend_apply' _ _ _ hi⟩

theorem mixed_cases (P : Fin m → Prop) (i : Fin L.size) :
    (∃ g b, P g ∧ F.pair g b = i) ∨ ∀ g b, P g → F.pair g b ≠ i := by
  by_cases h : ∃ g b, P g ∧ F.pair g b = i
  · exact Or.inl h
  · exact Or.inr fun g b hg e => h ⟨g, b, hg, e⟩

/-- Off the flips in which two stages differ their triangles agree. -/
theorem mixed_congr {P P' : Fin m → Prop} {i : Fin L.size}
    (h : ∀ g b, F.pair g b = i → (P g ↔ P' g)) :
    F.mixed P i = F.mixed P' i ∧ F.mixedRising P i = F.mixedRising P' i := by
  rcases F.mixed_cases P i with ⟨g, b, hg, rfl⟩ | hn
  · obtain ⟨e, e'⟩ := F.mixed_pair b hg
    obtain ⟨f, f'⟩ := F.mixed_pair b ((h g b rfl).1 hg)
    exact ⟨e.trans f.symm, e'.trans f'.symm⟩
  · obtain ⟨e, e'⟩ := F.mixed_of_notMem hn
    obtain ⟨f, f'⟩ := F.mixed_of_notMem (P := P') fun g b hg hgi =>
      hn g b ((h g b hgi).2 hg) hgi
    exact ⟨e.trans f.symm, e'.trans f'.symm⟩

/-- An open triangle of a stage between is off the binding. -/
theorem mixed_mem (P : Fin m → Prop) (i : Fin L.size) {q : stdSimplex ℝ (Fin 3)}
    (hq : ∀ l, 0 < q l) : F.mixed P i q ∈ U := by
  rcases F.mixed_cases P i with ⟨g, b, hg, rfl⟩ | hn
  · rw [(F.mixed_pair b hg).1]
    exact F.quad_mem g _ (proj_lowerFace_mem_innerSquare _ _ b hq)
  · rw [(F.mixed_of_notMem hn).1]
    exact L.tri_mem 0 (Nat.zero_le _) i q hq

/-- **An open point of a stage between is in one triangle only.** -/
theorem mixed_eq (P : Fin m → Prop) {i i' : Fin L.size} {q q' : stdSimplex ℝ (Fin 3)}
    (hq : ∀ l, 0 < q l) (e : F.mixed P i q = F.mixed P i' q') : i = i' ∧ q = q' := by
  -- a turned triangle is made of the triangles of its flip
  have flat : ∀ g b (q : stdSimplex ℝ (Fin 3)), ∃ b' q'',
      F.turned g b q = L.tri 0 (F.pair g b') q'' := fun g b q => by
    obtain ⟨e₁, -, e₂⟩ := exists_proj_eq (F.order g) (F.ratios g)
      (proj (F.order g) (F.ratios g) (stdSimplex.map (lowerFace (F.order g) b).succAbove q)) 1
    obtain ⟨b', q'', hy⟩ := exists_upperFace (F.order g) (F.ratios g) _ (by simpa using e₂)
    refine ⟨b', q'', ?_⟩
    rw [F.tri_upper, hy, e₁]
    rfl
  rcases F.mixed_cases P i with ⟨g, b, hg, rfl⟩ | hn <;>
    rcases F.mixed_cases P i' with ⟨g', b', hg', rfl⟩ | hn'
  · rw [(F.mixed_pair b hg).1, (F.mixed_pair b' hg').1] at e
    have hx := proj_lowerFace_mem_innerSquare (F.order g) (F.ratios g) b hq
    obtain rfl : g = g' := by
      by_contra hne
      obtain ⟨b'', q'', h''⟩ := flat g' b' q'
      refine F.notMem g (F.pair g' b'') (fun c hc => hne ?_) q'' ⟨_, hx, e.trans h''⟩
      exact congrArg Prod.fst (F.pair_injective (a₁ := (g, c)) (a₂ := (g', b'')) hc)
    obtain ⟨rfl, rfl⟩ := eq_of_proj_lowerFace_eq hq (F.quad_eq g _ _ hx e)
    exact ⟨rfl, rfl⟩
  · rw [(F.mixed_pair b hg).1, (F.mixed_of_notMem hn').1] at e
    exact absurd ⟨_, proj_lowerFace_mem_innerSquare _ _ b hq, e⟩
      (F.notMem g i' (fun c => hn' g c hg) q')
  · rw [(F.mixed_of_notMem hn).1, (F.mixed_pair b' hg').1] at e
    obtain ⟨b'', q'', h''⟩ := flat g' b' q'
    exact absurd (L.tri_eq 0 (Nat.zero_le _) _ _ _ _ hq (e.trans h'')).1.symm (hn g' b'' hg')
  · rw [(F.mixed_of_notMem hn).1, (F.mixed_of_notMem hn').1] at e
    exact L.tri_eq 0 (Nat.zero_le _) _ _ _ _ hq e

/-! ### The stages -/

variable (e : Y ≃ₜ Y)

/-- The stages: the flips first, then those of the layering, then the flips undone, moved by the
monodromy. -/
def stage (k : ℕ) (i : Fin L.size) : C(stdSimplex ℝ (Fin 3), Y) :=
  if k ≤ m then F.mixed (fun g => k ≤ g) i
  else if k ≤ m + L.flips then L.tri (k - m) i
  else (e.symm : C(Y, Y)).comp (F.mixed (fun g => (g : ℕ) < k - (m + L.flips)) (L.closing i))

/-- The directions of the dual strands at the stages. -/
def stageRising (k : ℕ) (i : Fin L.size) : Bool :=
  if k ≤ m then F.mixedRising (fun g => k ≤ g) i
  else if k ≤ m + L.flips then L.rising (k - m) i
  else F.mixedRising (fun g => (g : ℕ) < k - (m + L.flips)) (L.closing i)

variable (he : ∀ p, μ p = e p)

theorem stage_first {k : ℕ} (hk : k ≤ m) (i : Fin L.size) :
    F.stage e k i = F.mixed (fun g => k ≤ g) i ∧
      F.stageRising k i = F.mixedRising (fun g => k ≤ g) i := by
  simp [stage, stageRising, hk]

/-- **The middle stages** are those of the given layering. -/
theorem stage_middle {k : ℕ} (hk : k ≤ L.flips) (i : Fin L.size) :
    F.stage e (m + k) i = L.tri k i ∧ F.stageRising (m + k) i = L.rising k i := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · obtain ⟨e₁, e₂⟩ := F.mixed_of_notMem (P := fun g => m + 0 ≤ (g : ℕ)) (i := i)
      fun g _ hg => absurd hg (by omega)
    simp [stage, stageRising] at e₁ e₂ ⊢
    exact ⟨e₁, e₂⟩
  · have h₁ : ¬ m + k ≤ m := by omega
    simp [stage, stageRising, h₁, hk]

include he in
/-- The last stages are the first ones moved by the monodromy. -/
theorem stage_last (j : ℕ) (i : Fin L.size) :
    F.stage e (m + L.flips + j) i =
        (e.symm : C(Y, Y)).comp (F.mixed (fun g => (g : ℕ) < j) (L.closing i)) ∧
      F.stageRising (m + L.flips + j) i =
        F.mixedRising (fun g => (g : ℕ) < j) (L.closing i) := by
  rcases Nat.eq_zero_or_pos j with rfl | h
  · obtain ⟨e₁, e₂⟩ := F.mixed_of_notMem (P := fun g => (g : ℕ) < 0) (i := L.closing i)
      fun g _ hg => absurd hg (by omega)
    obtain ⟨f₁, f₂⟩ := F.stage_middle e le_rfl i
    rw [Nat.add_zero]
    refine ⟨f₁.trans (ContinuousMap.ext fun q => ?_), f₂.trans ?_⟩
    · show _ = e.symm (F.mixed _ (L.closing i) q)
      rw [e₁, ← L.tri_closing i q, he, e.symm_apply_apply]
    · rw [e₂, L.rising_closing]
  · have h₁ : ¬ m + L.flips + j ≤ m := by omega
    have h₂ : ¬ m + L.flips + j ≤ m + L.flips := by omega
    simp [stage, stageRising, h₁, h₂]

include he in
/-- An open triangle of a stage is off the binding. -/
theorem stage_mem (hU : ∀ p, e p ∈ U ↔ p ∈ U) {k : ℕ} (hk : k ≤ m + (L.flips + m))
    (i : Fin L.size) {q : stdSimplex ℝ (Fin 3)} (hq : ∀ l, 0 < q l) : F.stage e k i q ∈ U := by
  rcases le_or_gt k m with h | h
  · rw [(F.stage_first e h i).1]
    exact F.mixed_mem _ i hq
  rcases le_or_gt k (m + L.flips) with h' | h'
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h.le
    rw [(F.stage_middle e (by omega) i).1]
    exact L.tri_mem j (by omega) i q hq
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h'.le
    rw [(F.stage_last e he j i).1]
    refine (hU _).1 ?_
    show e (e.symm _) ∈ U
    rw [e.apply_symm_apply]
    exact F.mixed_mem _ _ hq

include he in
/-- An open point of a stage is in one triangle only. -/
theorem stage_eq {k : ℕ} (hk : k ≤ m + (L.flips + m)) {i i' : Fin L.size}
    {q q' : stdSimplex ℝ (Fin 3)} (hq : ∀ l, 0 < q l)
    (h : F.stage e k i q = F.stage e k i' q') : i = i' ∧ q = q' := by
  rcases le_or_gt k m with hk₁ | hk₁
  · rw [(F.stage_first e hk₁ i).1, (F.stage_first e hk₁ i').1] at h
    exact F.mixed_eq _ hq h
  rcases le_or_gt k (m + L.flips) with hk₂ | hk₂
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk₁.le
    rw [(F.stage_middle e (by omega) i).1, (F.stage_middle e (by omega) i').1] at h
    exact L.tri_eq j (by omega) _ _ _ _ hq h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk₂.le
    rw [(F.stage_last e he j i).1, (F.stage_last e he j i').1] at h
    obtain ⟨hi, rfl⟩ := F.mixed_eq _ hq (e.symm.injective h)
    exact ⟨L.closing.injective hi, rfl⟩

end FirstFlips

end Layering

/-! ### The rises and the layering -/

namespace Layering.FirstFlips

variable {Y : Type} [MetricSpace Y] {U : Set Y} {μ : Y → Y} {L : Layering Y U μ} {m : ℕ}
  (F : L.FirstFlips m)

/-- The points that the flip `g` leaves where they are. -/
def still (g : Fin m) : Set Y :=
  (⋃ i : {i // ∀ b, F.pair g b ≠ i}, range (L.tri 0 i)) ∪ F.quad g '' innerSquareᶜ

/-- The rise over a flip: the distance from the points it leaves where they are. -/
def rise (g : Fin m) (p : Y) : ℝ :=
  Metric.infDist p (F.still g)

variable (cover : ∀ p, ∃ i q, L.tri 0 i q = p)

include cover in
/-- **The rise is positive exactly inside the quadrilateral.** -/
theorem rise_pos_iff (g : Fin m) (p : Y) : 0 < F.rise g p ↔ p ∈ F.quad g '' innerSquare := by
  have : CompactSpace Square := by
    refine (isCompact_iff_compactSpace (s := {x : ℝ × ℝ | |x.1| + |x.2| ≤ 1})).1
      (Metric.isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) continuous_const)
        ((Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := 1)).subset fun x hx => ?_))
    rw [mem_ofPred_eq] at hx
    simp only [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, max_le_iff]
    exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans hx,
      (le_add_of_nonneg_left (abs_nonneg _)).trans hx⟩
  have hclosed : IsClosed (F.still g) := by
    have h : IsClosed (innerSquareᶜ : Set Square) := IsOpen.isClosed_compl
      (isOpen_lt (f := fun x : Square => |x.1.1| + |x.1.2|) (by fun_prop) continuous_const)
    exact ((isCompact_iUnion fun i : {i // ∀ b, F.pair g b ≠ i} => isCompact_range
      (L.tri 0 i.1).continuous).union (h.isCompact.image (F.quad g).continuous)).isClosed
  have hne : (F.still g).Nonempty :=
    ⟨F.quad g ⟨(1, 0), by norm_num⟩, Or.inr ⟨_, by simp [innerSquare], rfl⟩⟩
  rw [rise, ← hclosed.notMem_iff_infDist_pos hne]
  constructor
  · intro hp
    obtain ⟨i, q, e⟩ := cover p
    by_cases hi : ∃ b, F.pair g b = i
    · obtain ⟨b, rfl⟩ := hi
      rw [F.tri_upper] at e
      exact ⟨_, by_contra fun hx => hp (Or.inr ⟨_, hx, e⟩), e⟩
    · rw [not_exists] at hi
      exact (hp (Or.inl (mem_iUnion.2 ⟨⟨i, hi⟩, q, e⟩))).elim
  · rintro ⟨x, hx, rfl⟩ (h | ⟨x', hx', e⟩)
    · obtain ⟨⟨i, hi⟩, q, e⟩ := mem_iUnion.1 h
      exact F.notMem g i hi q ⟨x, hx, e.symm⟩
    · exact hx' (F.quad_eq g x x' hx e.symm ▸ hx)

theorem rise_nonneg (g : Fin m) (p : Y) : 0 ≤ F.rise g p :=
  Metric.infDist_nonneg

theorem continuous_rise (g : Fin m) : Continuous (F.rise g) :=
  Metric.continuous_infDist_pt _

variable (e : Y ≃ₜ Y)

/-- The share of the rises passed before the stage `k`. -/
def passed (k : ℕ) (p : Y) : ℝ :=
  ∑ g ∈ Finset.univ.filter (fun g : Fin m => (g : ℕ) < k), F.rise g p +
      L.height (min (k - m) L.flips) p +
    ∑ g ∈ Finset.univ.filter (fun g : Fin m => (g : ℕ) < k - (m + L.flips)), F.rise g (e p)

/-- All rises together. -/
def total (p : Y) : ℝ :=
  ∑ g, F.rise g p + 1 + ∑ g, F.rise g (e p)

theorem total_pos (p : Y) : 0 < F.total e p := by
  have h₁ := Finset.sum_nonneg fun g (_ : g ∈ Finset.univ) => F.rise_nonneg g p
  have h₂ := Finset.sum_nonneg fun g (_ : g ∈ Finset.univ) => F.rise_nonneg g (e p)
  unfold total
  linarith

/-- The heights of the stages. -/
def heightAt (k : ℕ) (p : Y) : ℝ :=
  F.passed e k p / F.total e p

theorem passed_le_total {k : ℕ} (p : Y) : F.passed e k p ≤ F.total e p :=
  add_le_add (add_le_add
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun g _ _ => F.rise_nonneg g p)
      (L.height_le_one _ (min_le_right _ _) p))
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun g _ _ => F.rise_nonneg g (e p))

theorem sum_filter_succ {k : ℕ} (h : k < m) (f : Fin m → ℝ) :
    ∑ g ∈ Finset.univ.filter (fun g : Fin m => (g : ℕ) < k + 1), f g =
      ∑ g ∈ Finset.univ.filter (fun g : Fin m => (g : ℕ) < k), f g + f ⟨k, h⟩ := by
  rw [show (Finset.univ.filter fun g : Fin m => (g : ℕ) < k + 1) =
      insert ⟨k, h⟩ (Finset.univ.filter fun g : Fin m => (g : ℕ) < k) by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega,
    Finset.sum_insert (by simp), add_comm]

theorem filter_lt_of_le {a : ℕ} (h : m ≤ a) :
    (Finset.univ.filter fun g : Fin m => (g : ℕ) < a) = Finset.univ :=
  Finset.filter_true_of_mem fun g _ => g.isLt.trans_le h

theorem passed_succ_first (g : Fin m) (p : Y) :
    F.passed e (g + 1) p = F.passed e g p + F.rise g p := by
  have h₁ : (g : ℕ) + 1 - m = g - m := by omega
  have h₂ : (g : ℕ) + 1 - (m + L.flips) = g - (m + L.flips) := by omega
  rw [passed, passed, sum_filter_succ g.isLt, h₁, h₂]
  ring

theorem passed_succ_middle (k : Fin L.flips) (p : Y) :
    F.passed e (m + k + 1) p - F.passed e (m + k) p = L.height (k + 1) p - L.height k p := by
  have h₁ : min (m + k + 1 - m) L.flips = k + 1 := by omega
  have h₂ : min (m + k - m) L.flips = k := by omega
  have h₃ : m + k + 1 - (m + L.flips) = m + k - (m + L.flips) := by omega
  rw [passed, passed, filter_lt_of_le (show m ≤ m + k + 1 by omega),
    filter_lt_of_le (show m ≤ m + (k : ℕ) by omega), h₁, h₂, h₃]
  ring

theorem passed_succ_last (g : Fin m) (p : Y) :
    F.passed e (m + L.flips + g + 1) p = F.passed e (m + L.flips + g) p + F.rise g (e p) := by
  have h₁ : min (m + L.flips + g + 1 - m) L.flips = L.flips := by omega
  have h₂ : min (m + L.flips + g - m) L.flips = L.flips := by omega
  have h₃ : m + L.flips + (g : ℕ) + 1 - (m + L.flips) = g + 1 := by omega
  have h₄ : m + L.flips + (g : ℕ) - (m + L.flips) = g := by omega
  rw [passed, passed, filter_lt_of_le (show m ≤ m + L.flips + g + 1 by omega),
    filter_lt_of_le (show m ≤ m + L.flips + (g : ℕ) by omega), h₁, h₂, h₃, h₄,
    sum_filter_succ g.isLt]
  ring

theorem continuousOn_heightAt (k : ℕ) : ContinuousOn (F.heightAt e k) U := by
  refine ContinuousOn.div ((ContinuousOn.add ?_ (L.height_continuousOn _ (min_le_right _ _))).add
    ?_) ?_ fun p _ => (F.total_pos e p).ne'
  · exact (continuous_finsetSum _ fun g _ => F.continuous_rise g).continuousOn
  · exact (continuous_finsetSum _ fun g _ =>
      (F.continuous_rise g).comp e.continuous).continuousOn
  · exact (((continuous_finsetSum _ fun g _ => F.continuous_rise g).add continuous_const).add
      (continuous_finsetSum _ fun g _ =>
        (F.continuous_rise g).comp e.continuous)).continuousOn

/-- The two triangles of a flip. -/
def flipPair : Fin (m + (L.flips + m)) → Bool → Fin L.size :=
  Fin.addCases F.pair (Fin.addCases L.pair fun g b => L.closing.symm (F.pair g b))

/-- The places of the corners in the quadrilaterals. -/
def flipOrder : Fin (m + (L.flips + m)) → Equiv.Perm (Fin 4) :=
  Fin.addCases F.order (Fin.addCases L.order fun g => F.order g * crossPlaces)

/-- The ratios of the diagonals. -/
def flipRatios : Fin (m + (L.flips + m)) → Ratios :=
  Fin.addCases F.ratios (Fin.addCases L.ratios fun g => (F.ratios g).crossed)

/-- The signs of the tetrahedra. -/
def flipPositive : Fin (m + (L.flips + m)) → Bool :=
  Fin.addCases F.positive (Fin.addCases L.positive fun g => !F.positive g)

/-- The quadrilaterals. -/
def flipQuad : Fin (m + (L.flips + m)) → C(Square, Y) :=
  Fin.addCases F.quad
    (Fin.addCases L.quad fun g => (e.symm : C(Y, Y)).comp ((F.quad g).comp crossSquare))

variable (he : ∀ p, μ p = e p) (hU : ∀ p, e p ∈ U ↔ p ∈ U)

include cover in
theorem heightAt_lt_succ_iff (k : Fin (m + (L.flips + m))) {p : Y} (hp : p ∈ U) :
    F.heightAt e k p < F.heightAt e (k + 1) p ↔ p ∈ F.flipQuad e k '' innerSquare := by
  rw [heightAt, heightAt, div_lt_div_iff_of_pos_right (F.total_pos e p)]
  refine k.addCases (fun g => ?_) fun k' => k'.addCases (fun j => ?_) fun g => ?_
  · simp only [flipQuad, Fin.addCases_left, Fin.val_castAdd, passed_succ_first,
      lt_add_iff_pos_right]
    exact F.rise_pos_iff cover g p
  · have h := F.passed_succ_middle e j p
    simp only [flipQuad, Fin.addCases_right, Fin.addCases_left, Fin.val_natAdd, Fin.val_castAdd]
    rw [← L.height_lt_succ_iff j p hp]
    constructor <;> intro h' <;> linarith
  · simp only [flipQuad, Fin.addCases_right, Fin.val_natAdd, ← Nat.add_assoc, passed_succ_last,
      lt_add_iff_pos_right]
    rw [F.rise_pos_iff cover g]
    constructor
    · rintro ⟨x, hx, h⟩
      refine ⟨crossSquare x, crossSquare_mem_innerSquare.2 hx, ?_⟩
      show e.symm (F.quad g (crossSquare (crossSquare x))) = p
      rw [crossSquare_crossSquare, h, e.symm_apply_apply]
    · rintro ⟨x, hx, rfl⟩
      exact ⟨crossSquare x, crossSquare_mem_innerSquare.2 hx, (e.apply_symm_apply _).symm⟩

theorem heightAt_le_succ (k : Fin (m + (L.flips + m))) (p : Y) :
    F.heightAt e k p ≤ F.heightAt e (k + 1) p := by
  refine div_le_div_of_nonneg_right ?_ (F.total_pos e p).le
  refine k.addCases (fun g => ?_) fun k' => k'.addCases (fun j => ?_) fun g => ?_
  · simp only [Fin.val_castAdd, passed_succ_first]
    linarith [F.rise_nonneg g p]
  · simp only [Fin.val_natAdd, Fin.val_castAdd]
    linarith [F.passed_succ_middle e j p, L.height_le_succ j p]
  · simp only [Fin.val_natAdd, ← Nat.add_assoc, passed_succ_last]
    linarith [F.rise_nonneg g (e p)]

include he in
theorem stage_succ (k : Fin (m + (L.flips + m))) (i : Fin L.size)
    (h : ∀ b, F.flipPair k b ≠ i) :
    F.stage e (k + 1) i = F.stage e k i ∧ F.stageRising (k + 1) i = F.stageRising k i := by
  revert h
  refine k.addCases (fun g => ?_) fun k' => k'.addCases (fun j => ?_) fun g => ?_ <;> intro h
  · simp only [flipPair, Fin.addCases_left] at h
    simp only [Fin.val_castAdd]
    obtain ⟨a, a'⟩ := F.stage_first e (Nat.succ_le_of_lt g.isLt) i
    obtain ⟨c, c'⟩ := F.stage_first e g.isLt.le i
    obtain ⟨d, d'⟩ := F.mixed_congr (P := fun g' => (g : ℕ) + 1 ≤ g')
      (P' := fun g' => (g : ℕ) ≤ g') (i := i) fun g' b hb => by
        have : g' ≠ g := fun e' => h b (e' ▸ hb)
        have := Fin.val_ne_iff.2 this
        omega
    exact ⟨a.trans (d.trans c.symm), a'.trans (d'.trans c'.symm)⟩
  · simp only [flipPair, Fin.addCases_right, Fin.addCases_left] at h
    simp only [Fin.val_natAdd, Fin.val_castAdd, Nat.add_assoc]
    obtain ⟨a, a'⟩ := F.stage_middle e (Nat.succ_le_of_lt j.isLt) i
    obtain ⟨c, c'⟩ := F.stage_middle e j.isLt.le i
    obtain ⟨d, d'⟩ := L.tri_succ j i h
    exact ⟨a.trans (d.trans c.symm), a'.trans (d'.trans c'.symm)⟩
  · simp only [flipPair, Fin.addCases_right] at h
    simp only [Fin.val_natAdd]
    obtain ⟨a, a'⟩ := F.stage_last e he (g + 1) i
    obtain ⟨c, c'⟩ := F.stage_last e he g i
    obtain ⟨d, d'⟩ := F.mixed_congr (P := fun g' => (g' : ℕ) < g + 1)
      (P' := fun g' => (g' : ℕ) < g) (i := L.closing i) fun g' b hb => by
        have : g' ≠ g := fun e' => h b ((L.closing.symm_apply_eq).2 (e' ▸ hb))
        have := Fin.val_ne_iff.2 this
        omega
    simp only [← Nat.add_assoc] at a a' c c' ⊢
    exact ⟨a.trans (d ▸ c.symm), a'.trans (d'.trans c'.symm)⟩

include he in
theorem stage_pair (k : Fin (m + (L.flips + m))) (b : Bool) :
    (∀ q, F.stage e k (F.flipPair k b) q = F.flipQuad e k (proj (F.flipOrder k) (F.flipRatios k)
        (stdSimplex.map (lowerFace (F.flipOrder k) b).succAbove q))) ∧
      (∀ q, F.stage e (k + 1) (F.flipPair k b) q = F.flipQuad e k
        (proj (F.flipOrder k) (F.flipRatios k)
          (stdSimplex.map (upperFace (F.flipOrder k) b).succAbove q))) ∧
      F.stageRising k (F.flipPair k b) =
        !(F.flipPositive k == DualModel.isUpper (lowerFace (F.flipOrder k) b)) ∧
      F.stageRising (k + 1) (F.flipPair k b) =
        (F.flipPositive k == DualModel.isUpper (upperFace (F.flipOrder k) b)) := by
  refine k.addCases (fun g => ?_) fun k' => k'.addCases (fun j => ?_) fun g => ?_
  · simp only [flipPair, flipQuad, flipOrder, flipRatios, flipPositive, Fin.addCases_left,
      Fin.val_castAdd]
    obtain ⟨a, a'⟩ := F.stage_first e g.isLt.le (F.pair g b)
    obtain ⟨c, c'⟩ := F.stage_first e (Nat.succ_le_of_lt g.isLt) (F.pair g b)
    obtain ⟨d, d'⟩ := F.mixed_pair (P := fun g' => (g : ℕ) ≤ g') b le_rfl
    obtain ⟨d₂, d₂'⟩ := F.mixed_of_notMem (P := fun g' => (g : ℕ) + 1 ≤ g') (i := F.pair g b)
      fun g' c hg' hc => by
        have := congrArg Prod.fst (F.pair_injective (a₁ := (g', c)) (a₂ := (g, b)) hc)
        simp only at this
        subst this
        omega
    exact ⟨fun q => by rw [a, d]; rfl, fun q => by rw [c, d₂, F.tri_upper], a'.trans d',
      c'.trans (d₂'.trans (F.rising_upper g b))⟩
  · simp only [flipPair, flipQuad, flipOrder, flipRatios, flipPositive, Fin.addCases_right,
      Fin.addCases_left, Fin.val_natAdd, Fin.val_castAdd, Nat.add_assoc]
    obtain ⟨a, a'⟩ := F.stage_middle e j.isLt.le (L.pair j b)
    obtain ⟨c, c'⟩ := F.stage_middle e (Nat.succ_le_of_lt j.isLt) (L.pair j b)
    exact ⟨fun q => by rw [a, L.tri_lower], fun q => by rw [c, L.tri_upper],
      a'.trans (L.rising_lower j b), c'.trans (L.rising_upper j b)⟩
  · simp only [flipPair, flipQuad, flipOrder, flipRatios, flipPositive, Fin.addCases_right,
      Fin.val_natAdd, ← Nat.add_assoc, lowerFace_crossed, upperFace_crossed, proj_crossed]
    obtain ⟨a, a'⟩ := F.stage_last e he g (L.closing.symm (F.pair g b))
    obtain ⟨c, c'⟩ := F.stage_last e he (g + 1) (L.closing.symm (F.pair g b))
    obtain ⟨d, d'⟩ := F.mixed_of_notMem (P := fun g' => (g' : ℕ) < g) (i := F.pair g b)
      fun g' c hg' hc => by
        have := congrArg Prod.fst (F.pair_injective (a₁ := (g', c)) (a₂ := (g, b)) hc)
        simp only at this
        subst this
        omega
    obtain ⟨d₂, d₂'⟩ := F.mixed_pair (P := fun g' => (g' : ℕ) < g + 1) b (Nat.lt_succ_self _)
    rw [L.closing.apply_symm_apply] at a a' c c'
    rw [← Nat.add_assoc] at c c'
    refine ⟨fun q => ?_, fun q => ?_, a'.trans (d'.trans ?_), c'.trans (d₂'.trans ?_)⟩
    · rw [a, d]
      show e.symm _ = e.symm (F.quad g (crossSquare (crossSquare _)))
      rw [crossSquare_crossSquare, F.tri_upper]
    · rw [c, d₂]
      show e.symm _ = e.symm (F.quad g (crossSquare (crossSquare _)))
      rw [crossSquare_crossSquare]
      rfl
    · rw [F.rising_upper]
      cases F.positive g <;> cases DualModel.isUpper (upperFace (F.order g) b) <;> rfl
    · cases F.positive g <;> cases DualModel.isUpper (lowerFace (F.order g) b) <;> rfl

/-- **The layering between the flips.** -/
def layering : Layering Y U μ where
  size := L.size
  flips := m + (L.flips + m)
  tri := F.stage e
  rising := F.stageRising
  pair := F.flipPair
  quad := F.flipQuad e
  order := F.flipOrder
  ratios := F.flipRatios
  positive := F.flipPositive
  height := F.heightAt e
  closing := L.closing
  pair_ne k := by
    refine k.addCases (fun g => ?_) fun k' => k'.addCases (fun j => ?_) fun g => ?_
    · simp only [flipPair, Fin.addCases_left]
      exact fun h => by simpa using F.pair_injective (a₁ := (g, false)) (a₂ := (g, true)) h
    · simpa [flipPair] using L.pair_ne j
    · simp only [flipPair, Fin.addCases_right]
      exact fun h => by
        simpa using F.pair_injective (a₁ := (g, false)) (a₂ := (g, true))
          (L.closing.symm.injective h)
  tri_succ := F.stage_succ e he
  tri_lower k b q := (F.stage_pair e he k b).1 q
  tri_upper k b q := (F.stage_pair e he k b).2.1 q
  rising_lower k b := (F.stage_pair e he k b).2.2.1
  rising_upper k b := (F.stage_pair e he k b).2.2.2
  tri_closing i q := by
    rw [he, ← Nat.add_assoc, (F.stage_last e he m i).1,
      (F.stage_first e (Nat.zero_le m) (L.closing i)).1]
    show e (e.symm _) = _
    rw [e.apply_symm_apply]
    exact congrArg (fun t : C(stdSimplex ℝ (Fin 3), Y) => t q)
      (F.mixed_congr fun g b _ => iff_of_true g.isLt (Nat.zero_le _)).1
  rising_closing i := by
    rw [← Nat.add_assoc, (F.stage_last e he m i).2,
      (F.stage_first e (Nat.zero_le m) (L.closing i)).2]
    exact (F.mixed_congr fun g b _ => iff_of_true (Nat.zero_le _) g.isLt).2
  tri_mem _ hk i _ hq := F.stage_mem e he hU hk i hq
  tri_eq _ hk _ _ _ _ hq h := F.stage_eq e he hk hq h
  quad_eq k := by
    refine k.addCases (fun g => ?_) fun k' => k'.addCases (fun j => ?_) fun g => ?_
    · simpa [flipQuad] using F.quad_eq g
    · simpa [flipQuad] using L.quad_eq j
    · intro x x' hx h
      simp only [flipQuad, Fin.addCases_right] at h
      have := congrArg crossSquare
        (F.quad_eq g _ _ (crossSquare_mem_innerSquare.2 hx) (e.symm.injective h))
      rwa [crossSquare_crossSquare, crossSquare_crossSquare] at this
  quad_mem k := by
    refine k.addCases (fun g => ?_) fun k' => k'.addCases (fun j => ?_) fun g => ?_
    · simpa [flipQuad] using F.quad_mem g
    · simpa [flipQuad] using L.quad_mem j
    · intro x hx
      simp only [flipQuad, Fin.addCases_right]
      refine (hU _).1 ?_
      show e (e.symm _) ∈ U
      rw [e.apply_symm_apply]
      exact F.quad_mem g _ (crossSquare_mem_innerSquare.2 hx)
  height_zero p := by simp [heightAt, passed, L.height_zero]
  height_flips p hp := by
    have h₁ : min (m + (L.flips + m) - m) L.flips = L.flips := by omega
    rw [heightAt, passed, filter_lt_of_le (show m ≤ m + (L.flips + m) by omega),
      filter_lt_of_le (show m ≤ m + (L.flips + m) - (m + L.flips) by omega), h₁,
      L.height_flips p hp]
    exact div_self (F.total_pos e p).ne'
  height_le_one _ _ p := (div_le_one (F.total_pos e p)).2 (F.passed_le_total e p)
  height_le_succ := F.heightAt_le_succ e
  height_lt_succ_iff k _ hp := F.heightAt_lt_succ_iff cover e k hp
  height_continuousOn k _ := F.continuousOn_heightAt e k

end Layering.FirstFlips

end DefectTQFT.SurgeryHQFT.OpenBook

end
