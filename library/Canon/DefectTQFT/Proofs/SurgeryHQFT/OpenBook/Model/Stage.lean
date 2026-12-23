/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Model.Lift
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Layering.BookMap

/-!
# The stages of the straight model on the page

At the depth `s` of a word the straight triangles at the places of the strands go to the page by
their lifts followed by the inverse of the map that follows the braid.  Points of the boundary of
the page come from the rim and the slits and stay where they are when `s` moves, so for a fixed
triangulation the stages differ by an isotopy.  At the end of the word the monodromy carries the
stage to the first one with the vertices renamed by the permutation of the strands.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Model.stage`: a triangle of a stage.
* `DefectTQFT.SurgeryHQFT.OpenBook.Model.rename`: the renaming of the slits.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Model.stage_eq_of_isBound`: the boundary stands still.
* `DefectTQFT.SurgeryHQFT.OpenBook.Model.pageMonodromy_stage`: the end of the word.
-/

open Set Function

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Model

variable {n N : ℕ} {w : List (Fin (n - 1) × Bool)} {tri : Fin N → Fin 3 → Vertex n} {s s' : ℝ}

/-- The places of the strands at a depth. -/
abbrev centres (w : List (Fin (n - 1) × Bool)) (s : ℝ) : Fin n → ℂ :=
  fun k => Braid.strand w k s

theorem continuous_centres (w : List (Fin (n - 1) × Bool)) : Continuous (centres w) :=
  continuous_pi fun k => (Braid.contDiff_strand w k).continuous

theorem turnInv_eq_iff (w : List (Fin (n - 1) × Bool)) (s : ℝ) {p q : ℂ} :
    turnInv w s q = p ↔ turn w s p = q :=
  ⟨fun e => by rw [← e, turn_turnInv], fun e => by rw [← e, turnInv_turn]⟩

theorem norm_turnInv_add_nine (w : List (Fin (n - 1) × Bool)) (s : ℝ) (q : ℂ) :
    (‖turnInv w s q + 9‖ ≤ (n : ℝ) + 9 ↔ ‖q + 9‖ ≤ (n : ℝ) + 9) ∧
      (‖q + 9‖ = (n : ℝ) + 9 → turnInv w s q = q) := by
  have hbox : ∀ p ∈ box n, ‖p + 9‖ < (n : ℝ) + 9 := fun p h =>
    norm_add_nine_lt_of_safe h.2.1.le h.1.le h.2.2.le
  by_cases h : turnInv w s q ∈ box n
  · have h' : q ∈ box n := by
      have := (turn_mem_box_iff w s _).2 h
      rwa [turn_turnInv] at this
    exact ⟨iff_of_true (hbox _ h).le (hbox _ h').le, fun e => absurd e (hbox _ h').ne⟩
  · have e := turn_of_notMem_box w s h
    rw [turn_turnInv] at e
    rw [← e]
    exact ⟨Iff.rfl, fun _ => rfl⟩

theorem norm_turnInv_sub (w : List (Fin (n - 1) × Bool)) (s : ℝ) (q : ℂ) (k : Fin n) {r : ℝ}
    (hr : r ≤ 1 / 10) : (‖turnInv w s q - k.val‖ < r → ‖q - centres w s k‖ < r) ∧
      (‖turnInv w s q - k.val‖ = r → ‖q - centres w s k‖ = r) := by
  have key : ‖turnInv w s q - k.val‖ ≤ r →
      ‖q - centres w s k‖ = ‖turnInv w s q - k.val‖ := fun hle => by
    have e := turn_near w k s (o := turnInv w s q - k.val) (hle.trans hr)
    rw [add_sub_cancel, turn_turnInv] at e
    rw [← eq_sub_iff_add_eq'.2 e.symm]
  exact ⟨fun h => key h.le ▸ h, fun h => (key h.le).trans h⟩

/-- The place of a point of a triangle at the depth `s`. -/
def stagePoint (w : List (Fin (n - 1) × Bool)) (tri : Fin N → Fin 3 → Vertex n) (s : ℝ)
    (i : Fin N) (q : stdSimplex ℝ (Fin 3)) : ℂ :=
  turnInv w s (lift (centres w s) tri i q)

theorem stagePoint_mem_page (h : Triangulates (centres w s) tri) (i : Fin N)
    (q : stdSimplex ℝ (Fin 3)) : stagePoint w tri s i q ∈ page n := by
  refine ⟨(norm_turnInv_add_nine w s _).1.2 (h.lift_mem i q).1, fun k => ?_⟩
  by_contra hlt
  exact ((h.lift_mem i q).2 k).not_gt
    ((norm_turnInv_sub w s _ k (by norm_num)).1 (not_le.1 hlt))

theorem continuous_stagePoint {S : Type*} [TopologicalSpace S] {c : S → ℝ} (hc : Continuous c)
    (h : ∀ x, Triangulates (centres w (c x)) tri) (i : Fin N) :
    Continuous fun x : S × stdSimplex ℝ (Fin 3) => stagePoint w tri (c x.1) i x.2 :=
  (contDiff_turnInv w contDiff_snd contDiff_fst).continuous.comp
    ((continuous_lift ((continuous_centres w).comp hc) h i).prodMk (hc.comp continuous_fst))

/-- A triangle of the stage at the depth `s`. -/
def stage (h : Triangulates (centres w s) tri) (i : Fin N) :
    C(stdSimplex ℝ (Fin 3), page n) where
  toFun q := ⟨stagePoint w tri s i q, stagePoint_mem_page h i q⟩
  continuous_toFun := Continuous.subtype_mk
    ((continuous_stagePoint (S := Unit) (c := fun _ => s) continuous_const (fun _ => h) i).comp
      ((continuous_const (y := ())).prodMk continuous_id)) _

theorem stage_apply (h : Triangulates (centres w s) tri) (i : Fin N)
    (q : stdSimplex ℝ (Fin 3)) : (stage h i q : ℂ) = stagePoint w tri s i q :=
  rfl

/-- **The identifications of a stage.** -/
theorem stage_eq_iff (h : Triangulates (centres w s) tri) (i j : Fin N)
    (q q' : stdSimplex ℝ (Fin 3)) : stage h i q = stage h j q' ↔
      weight tri i q = weight tri j q' ∧ ∀ k, OnSlit tri i q k → side tri i k = side tri j k := by
  rw [Subtype.ext_iff, stage_apply, stage_apply, stagePoint, stagePoint,
    (LeftInverse.injective (turn_turnInv w s)).eq_iff, h.lift_eq_iff]

/-- A triangle of a stage depends only on the depth and its corners. -/
theorem stage_congr {M : ℕ} {tri' : Fin M → Fin 3 → Vertex n} (hs : s = s')
    (h : Triangulates (centres w s) tri) (h' : Triangulates (centres w s') tri') {i : Fin N}
    {j : Fin M} (e : tri i = tri' j) (q : stdSimplex ℝ (Fin 3)) : stage h i q = stage h' j q := by
  subst hs
  have hside : side tri i = side tri' j := funext fun k => by simp only [side, e]
  exact Subtype.ext (by simp only [stage_apply, stagePoint, lift, point, hside, e])

/-- **A stage covers the page.** -/
theorem exists_stage_eq (h : Triangulates (centres w s) tri) (p : page n) :
    ∃ i q, stage h i q = p := by
  have hp : turn w s (p : ℂ) ∈ holed (centres w s) := by
    refine ⟨?_, fun k => ?_⟩
    · have := (norm_turnInv_add_nine w s (turn w s (p : ℂ))).1
      rw [turnInv_turn] at this
      exact this.1 p.2.1
    · by_contra hlt
      have hd : ‖turn w s (p : ℂ) - centres w s k‖ ≤ 1 / 10 := by linarith [not_le.1 hlt]
      have e := turn_near w k s hd
      rw [add_sub_cancel] at e
      have e' : (p : ℂ) = k.val + (turn w s (p : ℂ) - centres w s k) :=
        turn_injective w s e.symm
      exact hlt ((congrArg (fun z => ‖z - (k.val : ℂ)‖) e').trans (by rw [add_sub_cancel_left]) ▸
        p.2.2 k)
  obtain ⟨i, q, e⟩ := h.exists_lift_eq hp
  exact ⟨i, q, Subtype.ext (by rw [stage_apply, stagePoint, e, turnInv_turn])⟩

/-- **The boundary of the page** comes from the rim and the slits. -/
theorem isBound_iff_notMem (h : Triangulates (centres w s) tri) (i : Fin N)
    (q : stdSimplex ℝ (Fin 3)) : IsBound tri i q ↔ stage h i q ∉ innerPage n := by
  rw [h.isBound_iff]
  show _ ↔ stagePoint w tri s i q ∉ pageInterior n
  obtain ⟨hle, hne⟩ := stagePoint_mem_page h i q
  constructor
  · rintro (hb | ⟨k, hk⟩) ⟨h₁, h₂⟩
    · rw [stagePoint, (norm_turnInv_add_nine w s _).2 hb, hb] at h₁
      exact lt_irrefl _ h₁
    · have e := turn_near w k s (o := lift (centres w s) tri i q - centres w s k)
        (by rw [hk]; norm_num)
      rw [add_sub_cancel, ← turnInv_eq_iff] at e
      have := h₂ k
      rw [stagePoint, e, add_sub_cancel_left, hk] at this
      exact lt_irrefl _ this
  · intro hb
    simp only [pageInterior, mem_ofPred_eq, not_and_or, not_forall, not_lt] at hb
    rcases hb with hb | ⟨k, hk⟩
    · left
      refine le_antisymm (h.lift_mem i q).1 (not_lt.1 fun hlt => ?_)
      have := (norm_turn_add_nine_lt_iff (w := w) (q := stagePoint w tri s i q) s).1
        (by rwa [stagePoint, turn_turnInv])
      linarith
    · exact Or.inr ⟨k, (norm_turnInv_sub w s _ k (by norm_num)).2 (le_antisymm hk (hne k))⟩

/-- The points inside a triangle are off the boundary. -/
theorem stage_mem_innerPage (h : Triangulates (centres w s) tri) {i : Fin N}
    {q : stdSimplex ℝ (Fin 3)} (hq : ∀ l, 0 < q l) : stage h i q ∈ innerPage n := by
  by_contra hn
  exact h.not_isBound_of_pos hq ((isBound_iff_notMem h i q).2 hn)

/-- **The boundary stands still.** -/
theorem stage_eq_of_isBound (h : Triangulates (centres w s) tri)
    (h' : Triangulates (centres w s') tri) {i : Fin N} {q : stdSimplex ℝ (Fin 3)}
    (hb : IsBound tri i q) : stage h i q = stage h' i q := by
  apply Subtype.ext
  simp only [stage_apply, stagePoint]
  rcases hb with ⟨e, he, hq⟩ | ⟨k, hq⟩
  · obtain ⟨a, a'⟩ := h.lift_of_rim he hq
    obtain ⟨b, b'⟩ := h'.lift_of_rim he hq
    rw [(norm_turnInv_add_nine w s _).2 a', (norm_turnInv_add_nine w s' _).2 b', a, b,
      hq.point_eq (ne_of_mem_rimEdges he), hq.point_eq (ne_of_mem_rimEdges he)]
    simp [rimEdges] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · obtain ⟨a, a'⟩ := h.lift_of_slit hq
    obtain ⟨b, b'⟩ := h'.lift_of_slit hq
    have e := turn_near w k s (o := lift (centres w s) tri i q - centres w s k)
      (by rw [a']; norm_num)
    have e' := turn_near w k s' (o := lift (centres w s') tri i q - centres w s' k)
      (by rw [b']; norm_num)
    rw [add_sub_cancel, ← turnInv_eq_iff] at e e'
    rw [e, e', a, b, add_sub_cancel_left, add_sub_cancel_left]

/-! ### Renaming the slits -/

/-- The vertices renamed by a permutation of the slits. -/
def rename (σ : Equiv.Perm (Fin n)) : Vertex n → Vertex n
  | .leftEnd k => .leftEnd (σ k)
  | .rightEnd k => .rightEnd (σ k)
  | v => v

theorem rename_injective (σ : Equiv.Perm (Fin n)) : Injective (rename σ) := by
  intro u v e
  cases u <;> cases v <;> simp_all [rename]

theorem position_rename (c : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) (v : Vertex n) :
    position c (rename σ v) = position (c ∘ σ) v := by
  cases v <;> rfl

theorem lift_rename (c : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) {tri₀ : Fin N → Fin 3 → Vertex n}
    {i j : Fin N} (hij : tri₀ j = rename σ ∘ tri i) (q : stdSimplex ℝ (Fin 3)) :
    lift c tri₀ j q = lift (c ∘ σ) tri i q := by
  have hp : point (position c) tri₀ j q = point (position (c ∘ σ)) tri i q :=
    Finset.sum_congr rfl fun l _ => by rw [hij, comp_apply, position_rename]
  have hside : ∀ k, side tri₀ j (σ k) = side tri i k := fun k => by
    simp only [side, hij, comp_apply,
      ← show rename σ (.leftEnd k) = .leftEnd (σ k) from rfl,
      ← show rename σ (.rightEnd k) = .rightEnd (σ k) from rfl, (rename_injective σ).eq_iff]
  rw [lift, lift, hp, push, push, ← Equiv.sum_comp σ]
  simp only [hside, comp_apply]

/-- Renaming keeps triangulations, at the renamed centres. -/
theorem Triangulates.rename {c : Fin n → ℂ} (σ : Equiv.Perm (Fin n))
    (h : Triangulates (c ∘ σ) tri) (π : Equiv.Perm (Fin N)) :
    Triangulates c fun j => Model.rename σ ∘ tri (π j) where
  isCentres :=
    { re_mem := fun k => by simpa using h.isCentres.re_mem (σ.symm k)
      abs_im_le := fun k => by simpa using h.isCentres.abs_im_le (σ.symm k)
      apart := fun j k hjk => by
        simpa using h.isCentres.apart (σ.symm j) (σ.symm k) fun e => hjk (σ.symm.injective e) }
  area_pos j := by
    simpa [area, position_rename] using h.area_pos (π j)
  chain f hf := by
    have := h.chain (fun u v => f (Model.rename σ u) (Model.rename σ v)) fun u v => hf _ _
    rw [← Equiv.sum_comp π] at this
    simpa [rimEdges, Model.rename] using this
  slit k := by
    obtain ⟨i, l, e₁, e₂⟩ := h.slit (σ.symm k)
    exact ⟨π.symm i, l, by simp [e₁, Model.rename], by simp [e₂, Model.rename]⟩

/-- **At the end of the word** the monodromy carries a stage to the first one with the slits
renamed by the permutation of the strands. -/
theorem pageMonodromy_stage {tri₀ : Fin N → Fin 3 → Vertex n}
    (h : Triangulates (centres w w.length) tri) (h₀ : Triangulates (centres w 0) tri₀)
    {i j : Fin N} (hij : tri₀ j = rename (Braid.strandPerm w) ∘ tri i)
    (q : stdSimplex ℝ (Fin 3)) : pageMonodromy w (stage h i q) = stage h₀ j q := by
  apply Subtype.ext
  show monodromy w (stagePoint w tri w.length i q) = stagePoint w tri₀ 0 j q
  rw [monodromy, stagePoint, turn_turnInv, stagePoint, turnInv_of_nonpos w le_rfl,
    lift_rename _ _ hij]
  congr 1
  funext k
  simp [centres, Braid.strand_length, Braid.strand_zero]

end DefectTQFT.SurgeryHQFT.OpenBook.Model

end
