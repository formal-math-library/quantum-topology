/-
The segments of the tubes of the realisation.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.PieceFrame
import Canon.Lemmas.SkeinStructure.Guts.GluedCylinders

/-!
# Segments round three edges or more

Round three edges or more a region has two sides only.  A state is a cell of that many edges seen
from one side.  Its segment runs through its slab piece to that side and through the block of that
side to the other member of the region, where the segment of the next state starts.  The segments
keep `P`, the boundary and the frontier of the realisation along their lines.

## Main definitions

* `SkeinStructure.Guts.DiscSystem.State`, `SkeinStructure.Guts.DiscSystem.flipState`.

## Main results

* `SkeinStructure.Guts.DiscSystem.exists_pairing`: the other member of the region.
* `SkeinStructure.Guts.DiscSystem.exists_segments`: the segments.
-/

open Set Metric Topology
open scoped unitInterval ComplexConjugate

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

variable (D) in
/-- The cells of three edges or more, each seen from a side. -/
abbrev State : Type :=
  {s : (Fin m × Bool) × Set (Σ i, Fin (D.sides i)) // s.2 ∈ D.cellsOn s.1.1 ∧ 3 ≤ s.2.ncard}

variable (D) in
/-- The region of a state. -/
def stateFaces (s : D.State) : Set (Set X) :=
  D.cellFaces s.1.1.2 s.1.2

/-- The same cell seen from the other side. -/
def flipState (s : D.State) : D.State :=
  ⟨((s.1.1.1, !s.1.1.2), s.1.2), s.2⟩

/-- The other side is an involution without fixed points. -/
theorem involutive_flipState :
    Function.Involutive (flipState (D := D)) ∧ ∀ s : D.State, flipState s ≠ s :=
  ⟨fun s => Subtype.ext (by simp [flipState]), fun s e => by
    simpa [flipState] using congrArg (fun s : D.State => s.1.1.2) e⟩

/-- **The other member of the region of a state.** -/
theorem exists_pairing (hX : IsPared P) (hD : D.IsPrime) :
    ∃ π : D.State → D.State, Function.Involutive π ∧ (∀ s, (π s).1.1 ≠ s.1.1) ∧
      (∀ s, D.stateFaces (π s) = D.stateFaces s ∧ (π s).1.2.ncard = s.1.2.ncard) ∧
      ∀ s e, D.stateFaces e = D.stateFaces s → e = s ∨ e = π s := by
  have hcard : ∀ (w w' : Fin m × Bool) V V', V ∈ D.cellsOn w.1 → V' ∈ D.cellsOn w'.1 →
      D.cellFaces w'.2 V' = D.cellFaces w.2 V → V'.ncard = V.ncard := fun w w' V V' hV hV' he => by
    rw [← ncard_cellFaces (b := w'.2) hD hV'.1, he, ncard_cellFaces hD hV.1]
  have hex : ∀ s : D.State, ∃ e : D.State, e.1.1 ≠ s.1.1 ∧ D.stateFaces e = D.stateFaces s ∧
      e.1.2.ncard = s.1.2.ncard := by
    rintro ⟨⟨w, V⟩, hV, h3⟩
    obtain ⟨w', V', hne, hV', he⟩ := exists_member_ne hD (w := w) hV
    have hc := hcard w w' V V' hV hV' he
    exact ⟨⟨(w', V'), hV', h3.trans hc.ge⟩, hne, he, hc⟩
  choose π hne he hn using hex
  have huniq : ∀ s e, D.stateFaces e = D.stateFaces s → e = s ∨ e = π s := by
    intro s e hes
    have key : ∀ e' : D.State, D.stateFaces e' = D.stateFaces s → e.1.1 = e'.1.1 → e = e' := by
      intro e' h' hw
      have hfe : D.stateFaces e = D.stateFaces e' := hes.trans h'.symm
      obtain ⟨⟨w, V⟩, hV, _⟩ := e
      obtain ⟨⟨w', V'⟩, hV', _⟩ := e'
      obtain rfl : w = w' := hw
      exact Subtype.ext (Prod.ext rfl (eq_of_cellFaces_eq hD hV hV' hfe))
    rcases eq_or_eq_of_three_faces hX (w := ![s.1.1, (π s).1.1, e.1.1])
        (V := ![s.1.2, (π s).1.2, e.1.2])
        (Fin.forall_fin_succ.2 ⟨s.2.1, Fin.forall_fin_two.2 ⟨(π s).2.1, e.2.1⟩⟩)
        (Fin.forall_fin_succ.2 ⟨rfl, Fin.forall_fin_two.2 ⟨he s, hes⟩⟩)
        (by
          show 3 ≤ (D.cellFaces s.1.1.2 s.1.2).ncard
          rw [ncard_cellFaces hD s.2.1.1]
          exact s.2.2) with h | h | h
    · exact absurd h (hne s).symm
    · exact Or.inl (key s rfl h.symm)
    · exact Or.inr (key (π s) (he s) h.symm)
  refine ⟨π, fun s => ?_, hne, fun s => ⟨he s, hn s⟩, huniq⟩
  rcases huniq s (π (π s)) ((he _).trans (he s)) with h | h
  · exact h
  · exact absurd (congrArg (fun s : D.State => s.1.1) h) (hne (π s))

/-- A point of a slab lies on the frontier of the realisation exactly over the chords of gaps. -/
theorem slab_mem_frontier_realisation_iff {M : Mating D} {W : WallFamily M} (B : Blocks W)
    (hfr : frontier (D.realisation B.block) = (⋃ q : D.gaps, range fun a => W.wall q (a, 0)) ∪
      ⋃ q : D.gaps, D.slab q.1.1.1 '' (range (D.gapPoint q 0) ×ˢ Icc (-1) 1))
    {i : Fin m} {z : closedBall (0 : ℂ) 1} {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    D.slab i (z, t) ∈ frontier (D.realisation B.block) ↔
      ∃ q : D.gaps, q.1.1.1 = i ∧ z ∈ range (D.gapPoint q 0) := by
  rw [hfr]
  constructor
  · rintro (h | h)
    · obtain ⟨q, ⟨a, u⟩, e⟩ := mem_iUnion.1 h
      have hcut : D.slab i (z, t) ∈ D.cut := e ▸
        connectedComponentIn_subset _ _ (W.range_wall_subset q (mem_range_self _))
      obtain ⟨b, rfl⟩ : ∃ b, t = height b := by
        rcases ht.1.eq_or_lt with e | e
        · exact ⟨false, by simp [height, ← e]⟩
        rcases ht.2.eq_or_lt with e' | e'
        · exact ⟨true, by simp [height, e']⟩
        exact absurd ⟨e, e'⟩ ((slab_mem_cut_iff i _).1 hcut)
      rcases W.side_mem q _ ⟨i, b, z, e⟩ with rfl | rfl
      · simp only [W.wall_left, W.width_zero] at e
        obtain ⟨h1, h2⟩ := side_inj e
        exact ⟨q, (Prod.mk.inj h1).1, u, h2⟩
      · simp only [W.wall_right, W.width_zero] at e
        obtain ⟨h1, h2⟩ := side_inj e
        exact ⟨M.mate q, (Prod.mk.inj h1).1, _, h2⟩
    · obtain ⟨q, ⟨z', t'⟩, ⟨hz', -⟩, e⟩ := mem_iUnion.1 h
      obtain rfl : q.1.1.1 = i := by
        by_contra hne
        exact disjoint_left.1 (D.disjoint_range hne) ⟨_, e⟩ ⟨_, rfl⟩
      obtain ⟨rfl, -⟩ := Prod.mk.inj ((D.isOpenEmbedding_slab _).injective e)
      exact ⟨q, rfl, hz'⟩
  · rintro ⟨q, rfl, hz⟩
    exact Or.inr (mem_iUnion.2 ⟨q, (z, t), ⟨hz, ht⟩, rfl⟩)

/-- A point of a block lies on the frontier of the realisation exactly on the walls. -/
theorem mem_frontier_realisation_iff_of_mem_block {M : Mating D} {W : WallFamily M} (B : Blocks W)
    (hfr : frontier (D.realisation B.block) = (⋃ q : D.gaps, range fun a => W.wall q (a, 0)) ∪
      ⋃ q : D.gaps, D.slab q.1.1.1 '' (range (D.gapPoint q 0) ×ˢ Icc (-1) 1))
    {Φ : Set (Set X)} (hΦ : Φ ∈ D.regions) {x : X} (hx : x ∈ B.block Φ) :
    x ∈ frontier (D.realisation B.block) ↔ ∃ q a, x = W.wall q (a, 0) := by
  rw [hfr]
  constructor
  · rintro (h | h)
    · obtain ⟨q, a, e⟩ := mem_iUnion.1 h
      exact ⟨q, a, e.symm⟩
    · obtain ⟨⟨⟨⟨i, b⟩, V, s⟩, hq⟩, ⟨_, t⟩, ⟨⟨u, rfl⟩, ht⟩, rfl⟩ := mem_iUnion.1 h
      dsimp only at ht
      obtain ⟨c, rfl⟩ : ∃ c, t = height c := by
        rcases ht.1.eq_or_lt with e | e
        · exact ⟨false, by simp [height, ← e]⟩
        rcases ht.2.eq_or_lt with e' | e'
        · exact ⟨true, by simp [height, e']⟩
        exact absurd ⟨e, e'⟩ ((slab_mem_cut_iff i _).1 (B.block_subset hΦ hx))
      refine ⟨⟨((i, c), V, s), hq⟩, (0, u), ?_⟩
      rw [W.wall_left, W.width_zero]
      rfl
  · rintro ⟨q, a, rfl⟩
    exact Or.inl (mem_iUnion.2 ⟨q, mem_range_self a⟩)

/-- **The segments of the tubes.**  They are glued end to start, and meet otherwise only when one
state is another side or the other member of the other. -/
theorem exists_segments (hX : IsPared P) (hD : D.IsPrime) {M : Mating D} {W : WallFamily M}
    (B : Blocks W)
    (hfr : frontier (D.realisation B.block) = (⋃ q : D.gaps, range fun a => W.wall q (a, 0)) ∪
      ⋃ q : D.gaps, D.slab q.1.1.1 '' (range (D.gapPoint q 0) ×ˢ Icc (-1) 1))
    {π : D.State → D.State} (hπ : Function.Involutive π) (hne : ∀ s, (π s).1.1 ≠ s.1.1)
    (hfaces : ∀ s, D.stateFaces (π s) = D.stateFaces s)
    (huniq : ∀ s e, D.stateFaces e = D.stateFaces s → e = s ∨ e = π s) :
    ∃ (F : D.State → closedBall (0 : ℂ) 1 × I → X) (A : D.State → ℂ ≃ₗᵢ[ℝ] ℂ),
      (∀ s, Continuous (F s)) ∧
      (∀ s, ∃ (l : ℕ) (r : Bool), ∀ z, A s z =
        Complex.exp (2 * Real.pi * l / s.1.2.ncard * Complex.I) * (bif r then conj z else z)) ∧
      (∀ s z, F s (z, 1) = F (flipState (π s)) (discAct (A s) z, 0)) ∧
      (∀ s, range (F s) = D.slabPiece s.1.1.1 s.1.2 ∪ B.block (D.stateFaces s)) ∧
      (∀ s s' z z' (u u' : I), u < 1 → u' < 1 → F s (z, u) = F s' (z', u') →
        (s' = s ∧ z = z' ∧ u = u') ∨ s' = flipState s ∨ s' = π s) ∧
      ∀ s z u, (F s (z, u) ∈ P ↔ F s (z, 0) ∈ P) ∧
        (F s (z, u) ∈ TopManifold.boundary 3 X ↔ F s (z, 0) ∈ TopManifold.boundary 3 X) ∧
        (F s (z, u) ∈ frontier (D.realisation B.block) ↔
          F s (z, 0) ∈ frontier (D.realisation B.block)) := by
  have hΦ : ∀ s : D.State, D.stateFaces s ∈ D.regions := fun s => ⟨s.1.1, s.1.2, s.2.1, rfl⟩
  choose H l r hemb hran h0 h1 hkeep using fun s : D.State =>
    B.exists_stepChart s.2.1 (π s).2.1 (hne s).symm s.2.2 (hfaces s)
  let A : D.State → ℂ ≃ₗᵢ[ℝ] ℂ := fun s =>
    rotation (Circle.exp (2 * Real.pi * l s / s.1.2.ncard)) *
      (bif r s then Complex.conjLIE else 1)
  have hA : ∀ s z, A s z =
      Complex.exp (2 * Real.pi * l s / s.1.2.ncard * Complex.I) * (bif r s then conj z else z) := by
    intro s z
    show rotation _ ((bif r s then Complex.conjLIE else 1 : ℂ ≃ₗᵢ[ℝ] ℂ) z) = _
    rw [rotation_apply, Circle.coe_exp]
    cases r s <;> simp
  let p : D.State → closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun s => B.polygonChart s.1.2
  have hp : ∀ s : D.State, IsEmbedding (p s) ∧
      range (p s) = (↑) ⁻¹' D.cellSection s.1.1.1 s.1.2 0 :=
    fun s => B.polygonChart_spec s.2.1 s.2.2
  have hpmem : ∀ s z, (p s z : ℂ) ∈ D.cellSection s.1.1.1 s.1.2 0 := fun s z =>
    (hp s).2.subset (mem_range_self z)
  let F : D.State → closedBall (0 : ℂ) 1 × I → X := fun s q =>
    if (q.2 : ℝ) ≤ 1 / 2 then D.slab s.1.1.1 (p s q.1, height s.1.1.2 * (4 * q.2 - 1))
    else H s (q.1, projIcc 0 1 zero_le_one (2 * (q.2 : ℝ) - 1))
  have hlow : ∀ s z (u : I), (u : ℝ) ≤ 1 / 2 →
      F s (z, u) = D.slab s.1.1.1 (p s z, height s.1.1.2 * (4 * u - 1)) := fun s z u h => if_pos h
  have hht : ∀ (b : Bool) (u : I), (u : ℝ) ≤ 1 / 2 →
      height b * (4 * u - 1) ∈ Icc (-1 : ℝ) 1 := fun b u h => by
    have := u.2.1
    cases b <;> simp [height] <;> constructor <;> linarith
  have hhigh : ∀ s z (u : I), 1 / 2 ≤ (u : ℝ) →
      F s (z, u) = H s (z, projIcc 0 1 zero_le_one (2 * (u : ℝ) - 1)) := fun s z u h => by
    rcases h.eq_or_lt with e | e
    · rw [hlow s z u e.ge, ← e, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, projIcc_left]
      refine Eq.trans ?_ (h0 s z).symm
      show _ = D.slab _ (p s z, height s.1.1.2)
      norm_num
    · exact if_neg e.not_ge
  have hend : ∀ s z, F s (z, 1) =
      D.side (π s).1.1.1 (π s).1.1.2 (p (π s) (discAct (A s) z)) := fun s z => by
    rw [hhigh s z 1 (by norm_num), show 2 * ((1 : I) : ℝ) - 1 = 1 by norm_num, projIcc_right]
    exact h1 s z _ (hA s z)
  refine ⟨F, A, fun s => ?_, fun s => ⟨l s, r s, hA s⟩, fun s z => ?_, fun s => ?_, ?_,
    fun s z u => ?_⟩
  · refine Continuous.if_le ((D.isOpenEmbedding_slab _).continuous.comp
      (((B.polygonChart _).continuous.comp continuous_fst).prodMk (by fun_prop)))
      ((hemb s).continuous.comp (continuous_fst.prodMk (continuous_projIcc.comp (by fun_prop))))
      (by fun_prop) continuous_const fun q hq => ?_
    exact (hlow s q.1 q.2 hq.le).symm.trans (hhigh s q.1 q.2 hq.ge)
  · rw [hend, hlow _ _ _ (by norm_num)]
    show D.slab (π s).1.1.1 (_, height (π s).1.1.2) =
      D.slab (π s).1.1.1 (p (π s) _, height (!(π s).1.1.2) * _)
    cases (π s).1.1.2 <;> simp [height]
  · refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨⟨z, u⟩, rfl⟩
      rcases le_or_gt (u : ℝ) (1 / 2) with h | h
      · exact Or.inl ⟨(p s z, _), ⟨hpmem s z, hht _ u h⟩, (hlow s z u h).symm⟩
      · exact Or.inr (hhigh s z u h.le ▸ (hran s).subset (mem_range_self _))
    · rintro _ ⟨⟨v, t⟩, ⟨hv, ht⟩, rfl⟩
      obtain ⟨z, rfl⟩ := (hp s).2.ge hv
      have hb : height s.1.1.2 * height s.1.1.2 = 1 := by cases s.1.1.2 <;> simp [height]
      have hle : |height s.1.1.2 * t| ≤ 1 := by
        rw [abs_mul, show |height s.1.1.2| = 1 by cases s.1.1.2 <;> simp [height], one_mul]
        exact abs_le.2 ht
      obtain ⟨hl, hu⟩ := abs_le.1 hle
      refine ⟨(z, ⟨(1 + height s.1.1.2 * t) / 4, by constructor <;> linarith⟩), ?_⟩
      rw [hlow _ _ _ (by show (1 + _) / 4 ≤ _; linarith)]
      refine congrArg (fun t => D.slab _ (p s z, t)) ?_
      show height s.1.1.2 * (4 * ((1 + height s.1.1.2 * t) / 4) - 1) = t
      linear_combination t * hb
    · intro y hy
      obtain ⟨⟨z, v⟩, rfl⟩ := (hran s).ge hy
      refine ⟨(z, ⟨(1 + v) / 2, by constructor <;> linarith [v.2.1, v.2.2]⟩), ?_⟩
      rw [hhigh _ _ _ (by show 1 / 2 ≤ (1 + (v : ℝ)) / 2; linarith [v.2.1])]
      refine congrArg (fun v => H s (z, v)) ?_
      rw [show 2 * ((1 + (v : ℝ)) / 2) - 1 = v by ring, projIcc_val]
  · intro s s' z z' u u' hu1 hu1' e
    -- a slab part against a block part
    have mixed : ∀ s s' z z' (u u' : I), (u : ℝ) ≤ 1 / 2 → 1 / 2 < (u' : ℝ) → u' < 1 →
        F s (z, u) = F s' (z', u') → s' = flipState s ∨ s' = π s := by
      intro s s' z z' u u' hu hu' hu1' e
      rw [hlow s z u hu, hhigh s' z' u' hu'.le] at e
      set v := projIcc (0 : ℝ) 1 zero_le_one (2 * (u' : ℝ) - 1) with hv
      have hvv : (v : ℝ) = 2 * u' - 1 := by
        rw [hv, projIcc_of_mem]
        constructor <;> linarith [u'.2.2]
      obtain ⟨c, hc, hcf⟩ := exists_height_of_mem_block hX hD B (hΦ s') s.2.1 (hpmem s z)
        (hht _ u hu) (e ▸ (hran s').subset (mem_range_self _))
      rw [hc] at e
      let s₁ : D.State := ⟨((s.1.1.1, c), s.1.2), s.2⟩
      have hs₁ : s₁ = s ∨ s₁ = flipState s := by
        rcases Bool.eq_or_eq_not c s.1.1.2 with h | h
        · exact Or.inl (Subtype.ext (Prod.ext (Prod.ext rfl h) rfl))
        · exact Or.inr (Subtype.ext (Prod.ext (Prod.ext rfl h) rfl))
      rcases huniq s' s₁ hcf with h | h
      · rcases hs₁ with h' | h'
        · exfalso
          obtain rfl : s' = s := h.symm.trans h'
          obtain rfl : c = s'.1.1.2 := congrArg (fun s : D.State => s.1.1.2) h'
          have h2 := (Prod.mk.inj ((hemb s').injective ((h0 s' z).trans e))).2
          have := congrArg Subtype.val h2
          rw [hvv] at this
          change (0 : ℝ) = _ at this
          linarith
        · exact Or.inl (h.symm.trans h')
      · rcases hs₁ with h' | h'
        · exact Or.inr (by rw [← h', h, hπ])
        · exfalso
          have hz : p s z ∈ range (p (π s')) := by
            rw [← h]
            exact (hp s).2.symm ▸ (hpmem s z)
          obtain ⟨w, hw⟩ := hz
          rw [← h] at hw
          obtain ⟨y, rfl⟩ : ∃ y, discAct (A s') y = w :=
            ⟨discAct (A s')⁻¹ w, by rw [← discAct_mul, mul_inv_cancel, discAct_one]⟩
          have e1 : H s' (y, 1) = H s' (z', v) := by
            rw [h1 s' y (discAct (A s') y) (hA s' y), ← h, ← e]
            exact congrArg (D.side s.1.1.1 c) hw
          have := congrArg Subtype.val (Prod.mk.inj ((hemb s').injective e1)).2
          rw [hvv] at this
          have h1' : (u' : ℝ) < 1 := hu1'
          change (1 : ℝ) = _ at this
          linarith
    rcases le_or_gt (u : ℝ) (1 / 2) with hu | hu <;>
      rcases le_or_gt (u' : ℝ) (1 / 2) with hu' | hu'
    · rw [hlow s z u hu, hlow s' z' u' hu'] at e
      obtain ⟨hi, hV⟩ := slabPiece_inj hX hD s.2.1 s'.2.1 ⟨(p s z, _), ⟨hpmem s z, hht _ u hu⟩, rfl⟩
        ⟨(p s' z', _), ⟨hpmem s' z', hht _ u' hu'⟩, e.symm⟩
      rcases Bool.eq_or_eq_not s'.1.1.2 s.1.1.2 with hb | hb
      · obtain rfl : s' = s := Subtype.ext (Prod.ext (Prod.ext hi hb) hV)
        obtain ⟨hz, ht⟩ := Prod.mk.inj ((D.isOpenEmbedding_slab _).injective e)
        refine Or.inl ⟨rfl, (hp s').1.injective hz, Subtype.ext ?_⟩
        have hb : height s'.1.1.2 ≠ 0 := by cases s'.1.1.2 <;> simp [height]
        linarith [mul_left_cancel₀ hb ht]
      · exact Or.inr (Or.inl (Subtype.ext (Prod.ext (Prod.ext hi hb) hV)))
    · exact Or.inr (mixed s s' z z' u u' hu hu' hu1' e)
    · rcases mixed s' s z' z u' u hu' hu hu1 e.symm with h | h
      · exact Or.inr (Or.inl (by rw [h, involutive_flipState.1]))
      · exact Or.inr (Or.inr (by rw [h, hπ]))
    · rw [hhigh s z u hu.le, hhigh s' z' u' hu'.le] at e
      have hf : D.stateFaces s' = D.stateFaces s := by_contra fun h => disjoint_left.1
        (B.disjoint_block (hΦ s') (hΦ s) h) (e ▸ (hran s').subset (mem_range_self _))
        ((hran s).subset (mem_range_self _))
      rcases huniq s s' hf with rfl | h
      · obtain ⟨rfl, hv⟩ := Prod.mk.inj ((hemb s').injective e)
        refine Or.inl ⟨rfl, rfl, Subtype.ext ?_⟩
        have := congrArg Subtype.val hv
        rw [projIcc_of_mem _ (by constructor <;> linarith [u.2.2]),
          projIcc_of_mem _ (by constructor <;> linarith [u'.2.2])] at this
        change 2 * (u : ℝ) - 1 = 2 * u' - 1 at this
        linarith
      · exact Or.inr (Or.inr h)
  · have hz0 : ((0 : I) : ℝ) ≤ 1 / 2 := by norm_num
    have slabS : ∀ (S : Set X), (∀ i z t t', t ∈ Icc (-1 : ℝ) 1 → t' ∈ Icc (-1 : ℝ) 1 →
        (D.slab i (z, t) ∈ S ↔ D.slab i (z, t') ∈ S)) →
        (∀ v, H s (z, v) ∈ S ↔ H s (z, 0) ∈ S) → (F s (z, u) ∈ S ↔ F s (z, 0) ∈ S) := by
      intro S hS hH
      rw [hlow s z 0 hz0]
      rcases le_or_gt (u : ℝ) (1 / 2) with h | h
      · rw [hlow s z u h]
        exact hS _ _ _ _ (hht _ u h) (hht _ 0 hz0)
      · rw [hhigh s z u h.le, hH, h0]
        exact hS _ _ _ _ (by cases s.1.1.2 <;> simp [height]) (hht _ 0 hz0)
    refine ⟨slabS _ (fun i z t t' _ _ => ?_) fun v => (hkeep s z v).1,
      slabS _ (fun i z t t' _ _ => ?_) fun v => (hkeep s z v).2.1,
      slabS _ (fun i z t t' ht ht' => ?_) fun v => ?_⟩
    · rw [D.slab_mem_iff, D.slab_mem_iff]
    · rw [D.slab_mem_boundary_iff, D.slab_mem_boundary_iff]
    · rw [slab_mem_frontier_realisation_iff B hfr ht, slab_mem_frontier_realisation_iff B hfr ht']
    · rw [mem_frontier_realisation_iff_of_mem_block B hfr (hΦ s)
          ((hran s).subset (mem_range_self _)),
        mem_frontier_realisation_iff_of_mem_block B hfr (hΦ s)
          ((hran s).subset (mem_range_self _))]
      exact (hkeep s z v).2.2

end SkeinStructure.Guts.DiscSystem

end
