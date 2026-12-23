/-
Sequences of flips on the page of an open book, and their tetrahedra.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Layering.Projection

/-!
# Layerings

A sequence of flips of triangulations of a page, the last carried to the first by the monodromy,
puts the tetrahedron of a flip over its quadrilateral between the heights of two stages, which
differ exactly over the inside of the quadrilateral.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.IsBookMap`: maps of a page times the interval onto the open
  book of a monodromy.
* `DefectTQFT.SurgeryHQFT.OpenBook.Layering`: the sequences of flips.
* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.cellMap`: the tetrahedra.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.exists_atFace`: the tetrahedra at an open point of a
  stage.
-/

open Set Function Filter Topology

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

variable {Y M : Type} [TopologicalSpace Y] [TopologicalSpace M]

/-- A map of the page `Y` times the interval onto the open book of the monodromy `μ`: off the
binding `Uᶜ` the two ends are glued by `μ`, over the binding the interval is one point. -/
structure IsBookMap (U : Set Y) (μ : Y → Y) (f : C(Y × Icc (0 : ℝ) 1, M)) : Prop where
  /-- The binding is closed. -/
  isOpen : IsOpen U
  /-- The page is the closure of the rest. -/
  dense : Dense U
  /-- The monodromy keeps the rest. -/
  mapsTo : MapsTo μ U U
  /-- The open book is covered. -/
  surjective : Surjective f
  /-- The fibres off the binding. -/
  eq_iff : ∀ p ∈ U, ∀ (p' : Y) (t t' : Icc (0 : ℝ) 1), f (p, t) = f (p', t') ↔
    (p = p' ∧ t = t') ∨ ((t : ℝ) = 1 ∧ (t' : ℝ) = 0 ∧ μ p = p') ∨
      ((t : ℝ) = 0 ∧ (t' : ℝ) = 1 ∧ μ p' = p)
  /-- The intervals over the binding are points. -/
  collapse : ∀ p ∉ U, ∀ t t' : Icc (0 : ℝ) 1, f (p, t) = f (p, t')

/-- The monodromy is injective off the binding. -/
theorem IsBookMap.eq_of_map_eq {U : Set Y} {μ : Y → Y} {f : C(Y × Icc (0 : ℝ) 1, M)}
    (hf : IsBookMap U μ f) {p p' : Y} (hp : p ∈ U) (h : μ p' = μ p) : p = p' := by
  have hm := hf.mapsTo hp
  have e : f (p, 1) = f (p', 1) :=
    ((hf.eq_iff _ hm p 0 1).2 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))).symm.trans
      ((hf.eq_iff _ hm p' 0 1).2 (Or.inr (Or.inr ⟨rfl, rfl, h⟩)))
  rcases (hf.eq_iff p hp p' 1 1).1 e with ⟨e', -⟩ | ⟨-, h', -⟩ | ⟨h', -⟩
  · exact e'
  · exact absurd h' one_ne_zero
  · exact absurd h' one_ne_zero

/-- **A layering** of the page `Y` with the monodromy `μ`: triangulations, each got from the one
before by a flip, the last carried to the first by `μ`, and heights of the stages. -/
structure Layering (Y : Type) [TopologicalSpace Y] (U : Set Y) (μ : Y → Y) where
  /-- The number of triangles. -/
  size : ℕ
  /-- The number of flips. -/
  flips : ℕ
  /-- The triangulations. -/
  tri : ℕ → Fin size → C(stdSimplex ℝ (Fin 3), Y)
  /-- Whether the dual strand through a triangle runs forwards in time. -/
  rising : ℕ → Fin size → Bool
  /-- The two triangles of a flip. -/
  pair : Fin flips → Bool → Fin size
  /-- The quadrilateral of a flip. -/
  quad : Fin flips → C(Square, Y)
  /-- The places of the four vertices in the quadrilateral. -/
  order : Fin flips → Equiv.Perm (Fin 4)
  /-- The ratios in which the diagonals of the quadrilateral cut each other. -/
  ratios : Fin flips → Ratios
  /-- The signs of the tetrahedra. -/
  positive : Fin flips → Bool
  /-- The heights of the stages. -/
  height : ℕ → Y → ℝ
  /-- The last triangulation in the first. -/
  closing : Equiv.Perm (Fin size)
  pair_ne : ∀ k, pair k false ≠ pair k true
  tri_succ : ∀ (k : Fin flips) i, (∀ b, pair k b ≠ i) →
    tri (k + 1) i = tri k i ∧ rising (k + 1) i = rising k i
  tri_lower : ∀ (k : Fin flips) b q, tri k (pair k b) q =
    quad k (proj (order k) (ratios k) (stdSimplex.map (lowerFace (order k) b).succAbove q))
  tri_upper : ∀ (k : Fin flips) b q, tri (k + 1) (pair k b) q =
    quad k (proj (order k) (ratios k) (stdSimplex.map (upperFace (order k) b).succAbove q))
  rising_lower : ∀ (k : Fin flips) b, rising k (pair k b) =
    !(positive k == DualModel.isUpper (lowerFace (order k) b))
  rising_upper : ∀ (k : Fin flips) b, rising (k + 1) (pair k b) =
    (positive k == DualModel.isUpper (upperFace (order k) b))
  tri_closing : ∀ i q, μ (tri flips i q) = tri 0 (closing i) q
  rising_closing : ∀ i, rising 0 (closing i) = rising flips i
  tri_mem : ∀ k ≤ flips, ∀ i q, (∀ l, 0 < (q : stdSimplex ℝ (Fin 3)) l) → tri k i q ∈ U
  tri_eq : ∀ k ≤ flips, ∀ i i' q q', (∀ l, 0 < (q : stdSimplex ℝ (Fin 3)) l) →
    tri k i q = tri k i' q' → i = i' ∧ q = q'
  quad_eq : ∀ k x x', x ∈ innerSquare → quad k x = quad k x' → x = x'
  quad_mem : ∀ k, ∀ x ∈ innerSquare, quad k x ∈ U
  height_zero : ∀ p, height 0 p = 0
  height_flips : ∀ p ∈ U, height flips p = 1
  height_le_one : ∀ k ≤ flips, ∀ p, height k p ≤ 1
  height_le_succ : ∀ (k : Fin flips) p, height k p ≤ height (k + 1) p
  height_lt_succ_iff : ∀ (k : Fin flips), ∀ p ∈ U,
    height k p < height (k + 1) p ↔ p ∈ quad k '' innerSquare
  height_continuousOn : ∀ k ≤ flips, ContinuousOn (height k) U

namespace Layering

variable {U : Set Y} {μ : Y → Y} (L : Layering Y U μ)

theorem height_mono {j k : ℕ} (h : j ≤ k) (hk : k ≤ L.flips) (p : Y) :
    L.height j p ≤ L.height k p := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (Nat.le_of_succ_le hk)).trans (L.height_le_succ ⟨k, hk⟩ p)

theorem height_mem {k : ℕ} (hk : k ≤ L.flips) (p : Y) : L.height k p ∈ Icc (0 : ℝ) 1 :=
  ⟨(L.height_zero p).ge.trans (L.height_mono (Nat.zero_le k) hk p), L.height_le_one k hk p⟩

theorem height_succ_of_notMem (k : Fin L.flips) {p : Y} (hp : p ∈ U)
    (h : p ∉ L.quad k '' innerSquare) : L.height (k + 1) p = L.height k p :=
  le_antisymm (not_lt.1 fun h' => h ((L.height_lt_succ_iff k p hp).1 h')) (L.height_le_succ k p)

/-- Every point off the binding is over the inside of some quadrilateral. -/
theorem exists_mem_quad {p : Y} (hp : p ∈ U) : ∃ k, p ∈ L.quad k '' innerSquare := by
  by_contra h
  push Not at h
  have key : ∀ k ≤ L.flips, L.height k p = 0 := by
    intro k hk
    induction k with
    | zero => exact L.height_zero p
    | succ k ih =>
      exact (L.height_succ_of_notMem ⟨k, hk⟩ hp (h _)).trans (ih (Nat.le_of_succ_le hk))
  exact one_ne_zero ((L.height_flips p hp).symm.trans (key _ le_rfl))

/-- The flip `k` does not change the triangle `i`. -/
def Keeps (k : Fin L.flips) (i : Fin L.size) : Prop :=
  ∀ b, L.pair k b ≠ i

/-- **An open triangle meets a flip only as one of its triangles.** -/
theorem mem_quad_iff (k : Fin L.flips) {i : Fin L.size} {q : stdSimplex ℝ (Fin 3)}
    (hq : ∀ l, 0 < q l) : L.tri k i q ∈ L.quad k '' innerSquare ↔ ¬ L.Keeps k i := by
  simp only [Keeps, not_forall, not_not]
  constructor
  · rintro ⟨x, hx, e⟩
    obtain ⟨hy, hlow, -⟩ := exists_proj_eq (L.order k) (L.ratios k) x 0
    obtain ⟨b, q', hq'⟩ := exists_lowerFace (L.order k) (L.ratios k) _ (by simpa using hlow)
    rw [← hy, ← hq'] at e
    rw [← L.tri_lower] at e
    exact ⟨b, (L.tri_eq k k.isLt.le _ _ _ _ hq e.symm).1.symm⟩
  · rintro ⟨b, rfl⟩
    refine ⟨_, ?_, (L.tri_lower k b q).symm⟩
    rw [proj_mem_innerSquare]
    obtain ⟨⟨h1, h2⟩, -⟩ := weights_face (L.order k) (L.ratios k) hq b
    linarith

/-- The height changes at an open triangle exactly when it is flipped. -/
theorem height_succ_eq_iff (k : Fin L.flips) {i : Fin L.size} {q : stdSimplex ℝ (Fin 3)}
    (hq : ∀ l, 0 < q l) :
    L.height (k + 1) (L.tri k i q) = L.height k (L.tri k i q) ↔ L.Keeps k i := by
  have hp := L.tri_mem k k.isLt.le i q hq
  constructor
  · intro h
    by_contra h'
    exact ((L.height_lt_succ_iff k _ hp).2 ((L.mem_quad_iff k hq).2 h')).ne' h
  · exact fun h => L.height_succ_of_notMem k hp fun h' => (L.mem_quad_iff k hq).1 h' h

/-- Between stages with equal heights an open triangle stands still. -/
theorem stable_of_height_eq {j : ℕ} {i : Fin L.size} {q : stdSimplex ℝ (Fin 3)}
    (hq : ∀ l, 0 < q l) : ∀ {k : ℕ}, j ≤ k → k ≤ L.flips → ∀ {p : Y},
      (p = L.tri j i q ∨ p = L.tri k i q) → L.height j p = L.height k p →
        L.tri j i q = L.tri k i q ∧ L.rising j i = L.rising k i ∧
          ∀ l : Fin L.flips, j ≤ l → (l : ℕ) < k → L.Keeps l i := by
  intro k hjk
  induction k, hjk using Nat.le_induction with
  | base => intro _ p _ _; exact ⟨rfl, rfl, fun l h h' => absurd h' (by omega)⟩
  | succ k hjk ih =>
    intro hk p hp heq
    have h1 : L.height j p = L.height k p :=
      le_antisymm (L.height_mono hjk (Nat.le_of_succ_le hk) p)
        (heq ▸ L.height_le_succ ⟨k, hk⟩ p)
    let kk : Fin L.flips := ⟨k, hk⟩
    have hs : L.height (kk + 1 : ℕ) p = L.height kk p := by
      show L.height (k + 1) p = L.height k p
      rw [← heq, h1]
    rcases hp with rfl | rfl
    · obtain ⟨e, er, hkeep⟩ := ih (Nat.le_of_succ_le hk) (Or.inl rfl) h1
      have hk' : L.Keeps kk i := (L.height_succ_eq_iff kk hq).1 (by rw [← e]; exact hs)
      obtain ⟨e', er'⟩ := L.tri_succ kk i hk'
      refine ⟨e.trans (congrArg (fun f : C(stdSimplex ℝ (Fin 3), Y) => f q) e'.symm),
        er.trans er'.symm, fun l h h' => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h' with h' | h'
      · exact hkeep l h h'
      · obtain rfl : l = kk := Fin.ext h'
        exact hk'
    · have hk' : L.Keeps kk i := by
        intro b hb
        subst hb
        obtain ⟨-, h2, h3⟩ := weights_face (L.order kk) (L.ratios kk) hq b
        have hmem : L.tri (k + 1) (L.pair kk b) q ∈ L.quad kk '' innerSquare :=
          ⟨_, (proj_mem_innerSquare _ _ _).2 (by linarith), (L.tri_upper kk b q).symm⟩
        exact ((L.height_lt_succ_iff kk _ (L.tri_mem _ hk _ q hq)).2 hmem).ne' hs
      obtain ⟨e', er'⟩ := L.tri_succ kk i hk'
      have e'' : L.tri (k + 1) i q = L.tri k i q :=
        congrArg (fun f : C(stdSimplex ℝ (Fin 3), Y) => f q) e'
      obtain ⟨e, er, hkeep⟩ := ih (Nat.le_of_succ_le hk) (Or.inr e'') h1
      refine ⟨e.trans e''.symm, er.trans er'.symm, fun l h h' => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h' with h' | h'
      · exact hkeep l h h'
      · obtain rfl : l = kk := Fin.ext h'
        exact hk'

/-- A kept triangle stands still. -/
theorem stable_of_keeps {j : ℕ} {i : Fin L.size} : ∀ {k : ℕ}, j ≤ k → k ≤ L.flips →
    (∀ l : Fin L.flips, j ≤ l → (l : ℕ) < k → L.Keeps l i) →
      L.tri j i = L.tri k i ∧ L.rising j i = L.rising k i ∧
        ∀ q : stdSimplex ℝ (Fin 3), (∀ l, 0 < q l) →
          L.height j (L.tri j i q) = L.height k (L.tri k i q) := by
  intro k hjk
  induction k, hjk using Nat.le_induction with
  | base => exact fun _ _ => ⟨rfl, rfl, fun _ _ => rfl⟩
  | succ k hjk ih =>
    intro hk hkeep
    obtain ⟨e, er, eh⟩ := ih (Nat.le_of_succ_le hk) fun l h h' => hkeep l h (by omega)
    let kk : Fin L.flips := ⟨k, hk⟩
    have hk' : L.Keeps kk i := hkeep kk hjk (Nat.lt_succ_self k)
    obtain ⟨e', er'⟩ := L.tri_succ kk i hk'
    refine ⟨e.trans e'.symm, er.trans er'.symm, fun q hq => (eh q hq).trans ?_⟩
    rw [e']
    exact ((L.height_succ_eq_iff kk hq).2 hk').symm

/-- The height of a point of the tetrahedron of a flip. -/
def cellHeight (k : Fin L.flips) (y : stdSimplex ℝ (Fin 4)) : Icc (0 : ℝ) 1 :=
  let p := L.quad k (proj (L.order k) (L.ratios k) y)
  ⟨L.height k p + level (L.order k) y * (L.height (k + 1) p - L.height k p), by
    have h₁ := L.height_mem k.isLt.le p
    have h₂ := L.height_mem (show k.val + 1 ≤ L.flips from k.isLt) p
    have hl := level_mem (L.order k) y
    exact ⟨by nlinarith [h₁.1, h₂.1, hl.1, hl.2], by nlinarith [h₁.2, h₂.2, hl.1, hl.2]⟩⟩

variable {f : C(Y × Icc (0 : ℝ) 1, M)} (hf : IsBookMap U μ f)

theorem continuousAt_cellHeight (hU : IsOpen U) (k : Fin L.flips) {y : stdSimplex ℝ (Fin 4)}
    (hp : L.quad k (proj (L.order k) (L.ratios k) y) ∈ U) : ContinuousAt (L.cellHeight k) y := by
  have hP : Continuous fun y => L.quad k (proj (L.order k) (L.ratios k) y) :=
    (L.quad k).continuous.comp (continuous_proj _ _)
  have hH : ∀ j ≤ L.flips, ContinuousAt (fun y =>
      L.height j (L.quad k (proj (L.order k) (L.ratios k) y))) y := fun j hj =>
    ContinuousAt.comp (f := fun y => L.quad k (proj (L.order k) (L.ratios k) y))
      ((L.height_continuousOn j hj).continuousAt (hU.mem_nhds hp)) hP.continuousAt
  rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
  show ContinuousAt (fun y =>
    L.height k (L.quad k (proj (L.order k) (L.ratios k) y)) + level (L.order k) y *
    (L.height (k + 1) (L.quad k (proj (L.order k) (L.ratios k) y)) -
      L.height k (L.quad k (proj (L.order k) (L.ratios k) y)))) y
  have h₀ := hH k k.isLt.le
  have h₁ := hH (k + 1) k.isLt
  refine h₀.add ?_
  by_cases hM : proj (L.order k) (L.ratios k) y ∈ innerSquare
  · exact (continuousAt_level _ _ _ hM).mul (h₁.sub h₀)
  · have h0 : L.height (k + 1) (L.quad k (proj (L.order k) (L.ratios k) y)) =
        L.height k (L.quad k (proj (L.order k) (L.ratios k) y)) :=
      L.height_succ_of_notMem k hp fun ⟨x, hx, e⟩ => hM (L.quad_eq k _ _ hx e ▸ hx)
    have hd : Tendsto (fun y' => ‖L.height (k + 1) (L.quad k (proj (L.order k) (L.ratios k) y')) -
        L.height k (L.quad k (proj (L.order k) (L.ratios k) y'))‖) (𝓝 y) (𝓝 0) := by
      simpa [h0] using (h₁.sub h₀).norm.tendsto
    simp only [ContinuousAt, h0, sub_self, mul_zero]
    refine squeeze_zero_norm (fun y' => ?_) hd
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by
      rw [Real.norm_of_nonneg (level_mem _ _).1]; exact (level_mem _ _).2)

/-- **The tetrahedron of a flip** in the open book. -/
def cellMap (k : Fin L.flips) : C(stdSimplex ℝ (Fin 4), M) :=
  ⟨fun y => f (L.quad k (proj (L.order k) (L.ratios k) y), L.cellHeight k y), by
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hp : L.quad k (proj (L.order k) (L.ratios k) y) ∈ U
    · exact f.continuous.continuousAt.comp₂
        ((L.quad k).continuous.comp (continuous_proj _ _)).continuousAt
        (L.continuousAt_cellHeight hf.isOpen k hp)
    · intro s hs
      obtain ⟨v, hvs, hv, hyv⟩ := mem_nhds_iff.1 hs
      have hsub : ({L.quad k (proj (L.order k) (L.ratios k) y)} : Set Y) ×ˢ
          (univ : Set (Icc (0 : ℝ) 1)) ⊆
          f ⁻¹' v := by
        rintro ⟨p, t⟩ ⟨rfl, -⟩
        show f (_, t) ∈ v
        rw [hf.collapse _ hp t (L.cellHeight k y)]
        exact hyv
      obtain ⟨a, b, ha, -, hpa, hb, hab⟩ := generalized_tube_lemma isCompact_singleton
        isCompact_univ (hv.preimage f.continuous) hsub
      refine Filter.mem_map.2 (Filter.mem_of_superset
        (((L.quad k).continuous.comp (continuous_proj _ _)).continuousAt (ha.mem_nhds (hpa rfl)))
        fun y' hy' => hvs ?_)
      exact hab ⟨hy', hb (mem_univ _)⟩⟩

include hf in
/-- A point that is not over the inside of the quadrilateral has the height of either stage. -/
theorem eq_of_notMem_inner (k : Fin L.flips) {y : stdSimplex ℝ (Fin 4)}
    (hy : proj (L.order k) (L.ratios k) y ∉ innerSquare) (t : Icc (0 : ℝ) 1)
    (ht : (t : ℝ) = L.height k (L.quad k (proj (L.order k) (L.ratios k) y)) ∨
      (t : ℝ) = L.height (k + 1) (L.quad k (proj (L.order k) (L.ratios k) y))) :
    L.cellMap hf k y = f (L.quad k (proj (L.order k) (L.ratios k) y), t) := by
  by_cases hp : L.quad k (proj (L.order k) (L.ratios k) y) ∈ U
  · have h0 := L.height_succ_of_notMem k hp fun ⟨x, hx, e⟩ => hy (L.quad_eq k _ _ hx e ▸ hx)
    refine congrArg f (Prod.ext rfl (Subtype.ext ?_))
    show L.height k _ + _ * _ = (t : ℝ)
    rw [h0, sub_self, mul_zero, add_zero]
    rcases ht with ht | ht <;> simp [ht, h0]
  · exact hf.collapse _ hp _ _

/-- The height of the stage `k`, within the interval. -/
def stageHeight (k : ℕ) (p : Y) : Icc (0 : ℝ) 1 :=
  ⟨L.height (min k L.flips) p, L.height_mem (min_le_right _ _) p⟩

theorem stageHeight_coe {k : ℕ} (hk : k ≤ L.flips) (p : Y) :
    (L.stageHeight k p : ℝ) = L.height k p := by
  show L.height (min k L.flips) p = _
  rw [min_eq_left hk]

include hf in
theorem cellMap_lowerFace (k : Fin L.flips) (b : Bool) (q : stdSimplex ℝ (Fin 3)) :
    L.cellMap hf k (stdSimplex.map (lowerFace (L.order k) b).succAbove q) =
      f (L.tri k (L.pair k b) q, L.stageHeight k (L.tri k (L.pair k b) q)) := by
  set y := stdSimplex.map (lowerFace (L.order k) b).succAbove q
  rw [L.tri_lower]
  by_cases hy : proj (L.order k) (L.ratios k) y ∈ innerSquare
  · have hl : lowWeight (L.order k) (L.ratios k) y = 0 := by
      have h0 : y (lowerFace (L.order k) b) = 0 := stdSimplex.map_succAbove_apply_self _ q
      refine le_antisymm ?_ (lowWeight_nonneg _ _ _)
      cases b
      · exact (min_le_left _ _).trans_eq ((scaled_eq_zero_iff _ _ _).2 h0)
      · exact (min_le_right _ _).trans_eq ((scaled_eq_zero_iff _ _ _).2 h0)
    refine congrArg f (Prod.ext rfl (Subtype.ext ?_))
    rw [L.stageHeight_coe k.isLt.le]
    show L.height k _ + _ * _ = _
    rw [(level_eq_zero_iff _ _ _ hy).2 hl, zero_mul, add_zero]
  · exact L.eq_of_notMem_inner hf k hy _ (Or.inl (L.stageHeight_coe k.isLt.le _))

include hf in
theorem cellMap_upperFace (k : Fin L.flips) (b : Bool) (q : stdSimplex ℝ (Fin 3)) :
    L.cellMap hf k (stdSimplex.map (upperFace (L.order k) b).succAbove q) =
      f (L.tri (k + 1) (L.pair k b) q, L.stageHeight (k + 1) (L.tri (k + 1) (L.pair k b) q)) := by
  set y := stdSimplex.map (upperFace (L.order k) b).succAbove q
  rw [L.tri_upper]
  by_cases hy : proj (L.order k) (L.ratios k) y ∈ innerSquare
  · have hl : highWeight (L.order k) (L.ratios k) y = 0 := by
      have h0 : y (upperFace (L.order k) b) = 0 := stdSimplex.map_succAbove_apply_self _ q
      refine le_antisymm ?_ (highWeight_nonneg _ _ _)
      cases b
      · exact (min_le_left _ _).trans_eq ((scaled_eq_zero_iff _ _ _).2 h0)
      · exact (min_le_right _ _).trans_eq ((scaled_eq_zero_iff _ _ _).2 h0)
    refine congrArg f (Prod.ext rfl (Subtype.ext ?_))
    rw [L.stageHeight_coe k.isLt]
    show L.height k _ + _ * _ = _
    rw [(level_eq_one_iff _ _ _ hy).2 hl, one_mul, add_sub_cancel]
  · exact L.eq_of_notMem_inner hf k hy _ (Or.inr (L.stageHeight_coe k.isLt _))

/-- The faces of flips next to the triangle `i` of the stage `k`, before and after it. -/
def AtStage (k : ℕ) (i : Fin L.size) (a : Fin L.flips × Fin 4) : Prop :=
  (∃ b, a.2 = lowerFace (L.order a.1) b ∧ L.pair a.1 b = i ∧ k ≤ a.1 ∧
      ∀ l : Fin L.flips, k ≤ l → l < a.1 → L.Keeps l i) ∨
    ∃ b, a.2 = upperFace (L.order a.1) b ∧ L.pair a.1 b = i ∧ (a.1 : ℕ) < k ∧
      ∀ l : Fin L.flips, a.1 < l → (l : ℕ) < k → L.Keeps l i

/-- The same, continued through the two ends by the monodromy. -/
def AtFace (k : ℕ) (i : Fin L.size) (a : Fin L.flips × Fin 4) : Prop :=
  L.AtStage k i a ∨
    ((∀ l : Fin L.flips, k ≤ l → L.Keeps l i) ∧ L.AtStage 0 (L.closing i) a) ∨
    (∀ l : Fin L.flips, (l : ℕ) < k → L.Keeps l i) ∧ L.AtStage L.flips (L.closing.symm i) a

/-- At an open point of a stage the tetrahedra are those of the neighbouring faces. -/
theorem exists_atStage {k : ℕ} (hk : k ≤ L.flips) {i : Fin L.size} {q : stdSimplex ℝ (Fin 3)}
    (hq : ∀ l, 0 < q l) {j : Fin L.flips} {y : stdSimplex ℝ (Fin 4)}
    (hp : L.quad j (proj (L.order j) (L.ratios j) y) = L.tri k i q)
    (ht : (L.cellHeight j y : ℝ) = L.height k (L.tri k i q)) :
    ∃ a, L.AtStage k i a ∧ a.1 = j ∧ y = stdSimplex.map a.2.succAbove q := by
  have hU := L.tri_mem k hk i q hq
  set x := proj (L.order j) (L.ratios j) y with hx
  set p := L.tri k i q with hpdef
  have ht' : L.height j p + level (L.order j) y * (L.height (j + 1) p - L.height j p) =
      L.height k p := by
    rw [← ht, cellHeight]
    simp only [← hx, hp]
  have hmono := L.height_le_succ j p
  have hl := level_mem (L.order j) y
  -- the point is over the inside of the quadrilateral
  have hmem : x ∈ innerSquare := by
    by_contra hne
    have h0 := L.height_succ_of_notMem j (hp ▸ hU)
      fun ⟨x', hx', e⟩ => hne (L.quad_eq j _ _ hx' (e.trans hp.symm) ▸ hx')
    rw [h0, sub_self, mul_zero, add_zero] at ht'
    have hst : L.tri j i q = p := by
      rcases le_total (j : ℕ) k with h | h
      · exact (L.stable_of_height_eq hq h hk (Or.inr rfl) ht').1
      · exact ((L.stable_of_height_eq hq h j.isLt.le (Or.inl rfl) ht'.symm).1).symm
    obtain ⟨hy₀, hlow, -⟩ := exists_proj_eq (L.order j) (L.ratios j) x 0
    obtain ⟨b, q', hq'⟩ := exists_lowerFace (L.order j) (L.ratios j) _ (by simpa using hlow)
    rw [← hq'] at hy₀
    have e : L.tri j i q = L.tri j (L.pair j b) q' := by rw [hst, L.tri_lower, hy₀, hp]
    obtain ⟨rfl, rfl⟩ := L.tri_eq j j.isLt.le _ _ _ _ hq e
    refine hne (hy₀ ▸ (proj_mem_innerSquare _ _ _).2 ?_)
    obtain ⟨⟨h₁, h₂⟩, -⟩ := weights_face (L.order j) (L.ratios j) hq b
    linarith
  have hlt : L.height j p < L.height (j + 1) p :=
    (L.height_lt_succ_iff j _ (hp ▸ hU)).2 ⟨x, hmem, hp⟩
  rcases eq_or_lt_of_le hl.1 with h0 | h0
  · -- a lower face
    rw [← h0, zero_mul, add_zero] at ht'
    obtain ⟨b, q', rfl⟩ := exists_lowerFace (L.order j) (L.ratios j) y
      ((level_eq_zero_iff _ _ _ hmem).1 h0.symm)
    rw [hx, ← L.tri_lower] at hp
    have hkj : k ≤ j := by
      by_contra h
      have := L.height_mono (show j.val + 1 ≤ k by omega) hk p
      linarith
    obtain ⟨e, -, hkeep⟩ := L.stable_of_height_eq hq hkj j.isLt.le (Or.inl rfl) ht'.symm
    obtain ⟨rfl, rfl⟩ := L.tri_eq j j.isLt.le _ _ _ _ hq (e.symm.trans hp.symm)
    exact ⟨(j, _), Or.inl ⟨b, rfl, rfl, hkj, fun l h h' => hkeep l h h'⟩, rfl, rfl⟩
  rcases eq_or_lt_of_le hl.2 with h1 | h1
  · -- an upper face
    rw [h1, one_mul, add_sub_cancel] at ht'
    obtain ⟨b, q', rfl⟩ := exists_upperFace (L.order j) (L.ratios j) y
      ((level_eq_one_iff _ _ _ hmem).1 h1)
    rw [hx, ← L.tri_upper] at hp
    have hjk : j.val + 1 ≤ k := by
      by_contra h
      have := L.height_mono (show k ≤ j.val by omega) j.isLt.le p
      linarith
    obtain ⟨e, -, hkeep⟩ := L.stable_of_height_eq hq hjk hk (Or.inr rfl) ht'
    obtain ⟨rfl, rfl⟩ := L.tri_eq _ (hjk.trans hk) _ _ _ _ hq (e.trans hp.symm)
    exact ⟨(j, _), Or.inr ⟨b, rfl, rfl, hjk, fun l h h' => hkeep l h h'⟩, rfl, rfl⟩
  · -- strictly between the stages
    exfalso
    rcases le_or_gt k j with h | h
    · have := L.height_mono h j.isLt.le p
      nlinarith
    · have := L.height_mono (show j.val + 1 ≤ k from h) hk p
      nlinarith

include hf in
/-- **At an open point of a stage the tetrahedra are those of the faces next to it.** -/
theorem exists_atFace {k : ℕ} (hk : k ≤ L.flips) {i : Fin L.size} {q : stdSimplex ℝ (Fin 3)}
    (hq : ∀ l, 0 < q l) {j : Fin L.flips} {y : stdSimplex ℝ (Fin 4)}
    (h : L.cellMap hf j y = f (L.tri k i q, L.stageHeight k (L.tri k i q))) :
    ∃ a, L.AtFace k i a ∧ a.1 = j ∧ y = stdSimplex.map a.2.succAbove q := by
  have hU := L.tri_mem k hk i q hq
  rcases (hf.eq_iff _ hU _ _ _).1 h.symm with ⟨e₁, e₂⟩ | ⟨h₁, h₂, e⟩ | ⟨h₁, h₂, e⟩
  · obtain ⟨a, ha, hj, hy⟩ := L.exists_atStage hk hq e₁.symm
      ((congrArg Subtype.val e₂).symm.trans (L.stageHeight_coe hk _))
    exact ⟨a, Or.inl ha, hj, hy⟩
  · rw [L.stageHeight_coe hk, ← L.height_flips _ hU] at h₁
    obtain ⟨hs, -, hkeep⟩ := L.stable_of_height_eq hq hk le_rfl (Or.inl rfl) h₁
    rw [hs, L.tri_closing] at e
    obtain ⟨a, ha, hj, hy⟩ := L.exists_atStage (Nat.zero_le _) hq (i := L.closing i) e.symm
      (h₂.trans (L.height_zero _).symm)
    exact ⟨a, Or.inr (Or.inl ⟨fun l h => hkeep l h l.isLt, ha⟩), hj, hy⟩
  · rw [L.stageHeight_coe hk, ← L.height_zero (L.tri k i q)] at h₁
    obtain ⟨hs, -, hkeep⟩ := L.stable_of_height_eq hq (Nat.zero_le k) hk (Or.inr rfl) h₁.symm
    have hU' := L.tri_mem L.flips le_rfl (L.closing.symm i) q hq
    have e' : L.quad j (proj (L.order j) (L.ratios j) y) = L.tri L.flips (L.closing.symm i) q :=
      (hf.eq_of_map_eq hU' (by rw [e, L.tri_closing, L.closing.apply_symm_apply, hs])).symm
    obtain ⟨a, ha, hj, hy⟩ := L.exists_atStage le_rfl hq e'
      (h₂.trans (L.height_flips _ hU').symm)
    exact ⟨a, Or.inr (Or.inr ⟨fun l h => hkeep l (Nat.zero_le _) h, ha⟩), hj, hy⟩

end Layering

end DefectTQFT.SurgeryHQFT.OpenBook

end
