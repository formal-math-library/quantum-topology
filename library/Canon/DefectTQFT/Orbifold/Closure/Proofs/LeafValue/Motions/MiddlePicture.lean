/-
The straight middle as the middle slab of a picture of two layers.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.Middle
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Values.Picture

/-!
# The middle slab from straight threads

Where a diagram has four straight threads outside a strip between two of its sections, the lines
of the layers first and their duals last, it shows the middle slab of two layers.

## Main results

* `FurtherProofs.Orbifold.IsStraightBetween.isStraightMiddle`: the middle slab.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Diagram
open DefectTQFT FieldTheoryResults.Orbifold
open DefectTQFT.FrobeniusNetwork (IsPiece scaleHeight)
open DefectTQFT.FRS (placeBoundary colWord_placeBoundary)
open scoped Manifold

universe w v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] {k : Type w} [Field k] [Preadditive V] [Linear k V]
  [MonoidalPreadditive V] [MonoidalLinear k V] {θ : 𝟭 V ≅ 𝟭 V}
  (d : SpecialOrbifoldDatum k θ) {A B : Boundary V}

/-- The letters of the four threads: the two lines of the layers and their duals. -/
def middleLetters : Fin 4 → V × Bool :=
  ![(d.T, true), (d.T, true), (d.T, false), (d.T, false)]

/-- **Straight threads between two sections give the middle slab.** -/
theorem IsStraightBetween.isStraightMiddle {E : Diagram A B} {a b : ℝ} (hab : a < b)
    (h : IsStraightBetween E a b (middleLetters d)) {X Y : Boundary V} (hX : X.IsCentred)
    (hY : Y.IsCentred) (hsX : X.toSurface.IsSection E.toSurface.figure a)
    (hsY : Y.toSurface.IsSection E.toSurface.figure b) : IsStraightMiddle d E a b X Y := by
  obtain ⟨lo, hi, ⟨hlo, hlh, hhi⟩, hout, hcoupon⟩ := h
  set ℓ := middleLetters d
  have hsign : ∀ {ε ε' : Bool} {x x' : ℝ}, 0 < x → 0 < x' →
      x * outward ε = x' * outward ε' → ε = ε' := fun {ε ε' x x'} hx hx' e => by
    cases ε <;> cases ε' <;> simp [outward] at e <;> first | rfl | linarith
  let pt : Fin 4 → (ℝ × ℝ) × (ℝ × ℝ) × V × Bool := fun i =>
    ((1 / 2, sidePlace i), (1, 0), (ℓ i).1, (ℓ i).2)
  have hnot : ∀ i, sidePlace i ∉ Icc lo hi := fun i hm => sidePlace_notMem_Ioo i
    ⟨hlo.trans_le hm.1, hm.2.trans_lt hhi⟩
  have hmono := strictMono_sidePlace.monotone
  have hlow : ∀ i : Fin 4, sidePlace i < lo ↔ i ≤ 1 := fun i => by
    refine ⟨fun h => le_of_not_gt fun hi' => ?_, fun h => (hmono h).trans_lt hlo⟩
    linarith [hmono (show (2 : Fin 4) ≤ i by fin_cases i <;> simp_all)]
  have hhigh : ∀ i : Fin 4, hi < sidePlace i ↔ 2 ≤ i := fun i => by
    refine ⟨fun h => le_of_not_gt fun hi' => ?_, fun h => hhi.trans_le (hmono h)⟩
    linarith [hmono (show i ≤ (1 : Fin 4) by fin_cases i <;> simp_all)]
  -- the outer points of a section are the threads
  have key : ∀ {Z : Boundary V}, Z.IsCentred → ∀ {z : ℝ}, z ∈ Icc a b →
      Z.toSurface.IsSection E.toSurface.figure z →
      ∀ p, p ∈ Z.pts ∧ p.1.2 ∉ Ioo lo hi ↔ ∃ i, p = pt i := by
    intro Z hZ z hz hs p
    rw [SurfaceBoundary.IsSection, E.figure_toSurface] at hs
    constructor
    · rintro ⟨hp, hpn⟩
      obtain ⟨hp₁, hp₂⟩ := hZ p hp
      have hm : (((p.1, z), ((0 : ℝ), (0 : ℝ), 1 * outward p.2.2.2),
          ((1 * p.2.1.1, 1 * p.2.1.2, (0 : ℝ)) : ℝ × ℝ × ℝ), p.2.2.1)) ∈
            (Z.toSurface.segments {z}).1 :=
        ⟨_, ⟨p, hp, rfl⟩, z, rfl, 1, one_pos, 1, one_pos, 0, rfl⟩
      rw [← hs] at hm
      obtain ⟨⟨z₀, hz₀, e⟩, -⟩ := hm
      simp only [Prod.mk.injEq] at e
      obtain ⟨⟨e₁, e₂⟩, e₃⟩ := e
      have hin : z₀ ∈ straightThreads ℓ (Icc a b) := by
        rw [← hout]
        refine ⟨hz₀, by rw [e₂]; exact hz, ?_⟩
        rw [show z₀.1.2.1 = p.1.2 from congrArg Prod.snd e₁]
        exact hpn
      obtain ⟨i, w, -, x, hx, y, -, c, rfl⟩ := hin
      obtain ⟨p₁, p₂, col, ε⟩ := p
      simp only [Prod.mk.injEq, one_mul] at e₁ e₃ hp₂
      exact ⟨i, Prod.ext e₁.symm (Prod.ext hp₂ (Prod.ext e₃.2.2.symm
        (hsign hx one_pos (e₃.1.2.2.trans (one_mul _).symm)).symm))⟩
    · rintro ⟨i, rfl⟩
      refine ⟨?_, fun hm => hnot i (Ioo_subset_Icc_self hm)⟩
      have hm : ((((1 / 2 : ℝ), sidePlace i), z), ((0 : ℝ), (0 : ℝ), 1 * outward (ℓ i).2),
          (((1 : ℝ), (0 : ℝ), (0 : ℝ)) : ℝ × ℝ × ℝ), (ℓ i).1) ∈ (Z.toSurface.segments {z}).1 := by
        rw [← hs]
        refine ⟨⟨((1 / 2, sidePlace i, z), (0, 0, 1 * outward (ℓ i).2), (1, 0, 0), (ℓ i).1),
          ?_, rfl⟩,
          rfl⟩
        exact (hout.symm.subset ⟨i, z, hz, 1, one_pos, 1, one_pos, 0, rfl⟩).1
      obtain ⟨_, ⟨q, hq, rfl⟩, t, -, x, hx, y, -, c, e⟩ := hm
      obtain ⟨hq₁, hq₂⟩ := hZ q hq
      obtain ⟨q₁, q₂, col, ε⟩ := q
      simp only [Prod.mk.injEq] at e hq₂
      obtain ⟨⟨e₁, -⟩, ⟨-, -, e₂⟩, -, e₃⟩ := e
      exact (show (q₁, q₂, col, ε) = pt i from Prod.ext e₁.symm
        (Prod.ext hq₂ (Prod.ext e₃.symm (hsign one_pos hx e₂).symm))) ▸ hq
  set jL : Fin 2 → Fin 4 := Fin.castAdd 2
  set jR : Fin 2 → Fin 4 := Fin.natAdd 2
  have hjL : StrictMono jL := Fin.strictMono_castAdd 2
  have hjR : StrictMono jR := Fin.strictMono_natAdd 2
  let block : (j : Fin 2 → Fin 4) → StrictMono j → Boundary V := fun j hj =>
    placeBoundary (C := V) (a := fun i => sidePlace (j i)) (strictMono_sidePlace.comp hj).injective
      (fun i => sidePlace_mem _) (fun i => (ℓ (j i)).1) fun i => (ℓ (j i)).2
  have hblock : ∀ j hj p, p ∈ (block j hj).pts ↔ ∃ i, p = pt (j i) := fun j hj p =>
    ⟨fun h => by obtain ⟨i, e⟩ := h; exact ⟨i, e.symm⟩, fun ⟨i, e⟩ => by subst e; exact ⟨i, rfl⟩⟩
  have hpts : ∀ {Z : Boundary V}, Z.IsCentred → ∀ {z : ℝ}, z ∈ Icc a b →
      Z.toSurface.IsSection E.toSurface.figure z →
      (∀ p ∈ Z.pts, p.1.2 ≠ lo ∧ p.1.2 ≠ hi) ∧ (block jL hjL).pts = Z.pts ∩ {p | p.1.2 < lo} ∧
        (block jR hjR).pts = Z.pts ∩ {p | hi < p.1.2} := by
    intro Z hZ z hz hs
    have hk := key hZ hz hs
    refine ⟨fun p hp => ⟨fun e => ?_, fun e => ?_⟩, ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := (hk p).1 ⟨hp, fun hm => by rw [e] at hm; exact lt_irrefl _ hm.1⟩
      exact hnot i (by rw [show sidePlace i = lo from e]; exact left_mem_Icc.2 hlh.le)
    · obtain ⟨i, rfl⟩ := (hk p).1 ⟨hp, fun hm => by rw [e] at hm; exact lt_irrefl _ hm.2⟩
      exact hnot i (by rw [show sidePlace i = hi from e]; exact right_mem_Icc.2 hlh.le)
    · ext p
      rw [hblock jL hjL p]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨((hk _).2 ⟨_, rfl⟩).1, (hlow _).2 (by fin_cases i <;> decide)⟩
      · rintro ⟨hp, hpl⟩
        obtain ⟨i, rfl⟩ := (hk p).1 ⟨hp, fun hm => hm.1.not_gt hpl⟩
        have hi' := (hlow i).1 hpl
        exact ⟨⟨i, by omega⟩, rfl⟩
    · ext p
      rw [hblock jR hjR p]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨((hk _).2 ⟨_, rfl⟩).1, (hhigh _).2 (by fin_cases i <;> decide)⟩
      · rintro ⟨hp, hph⟩
        obtain ⟨i, rfl⟩ := (hk p).1 ⟨hp, fun hm => hm.2.not_gt hph⟩
        have hi' := (hhigh i).1 hph
        exact ⟨⟨i - 2, by omega⟩, congrArg pt (Fin.ext (by simp [jR]; omega))⟩
  obtain ⟨hXs, hLX, hRX⟩ := hpts hX (left_mem_Icc.2 hab.le) hsX
  obtain ⟨hYs, hLY, hRY⟩ := hpts hY (right_mem_Icc.2 hab.le) hsY
  refine ⟨block jL hjL, block jR hjR, lo, hi, (sidePlace_mem 1).1.trans hlo, hlh,
    hhi.trans (sidePlace_mem 2).2, ?_, ?_, hXs, hYs, hLX, hLY, hRX, hRY, fun P hP => ⟨?_, ?_⟩⟩
  · rw [show (block jL hjL).colWord = _ from colWord_placeBoundary _ _ _ _
      (strictMono_sidePlace.comp hjL)]
    simp [ℓ, jL, middleLetters]
  · rw [show (block jR hjR).colWord = _ from colWord_placeBoundary _ _ _ _
      (strictMono_sidePlace.comp hjR)]
    simp [ℓ, jR, middleLetters]
  · have hba : 0 < b - a := sub_pos.2 hab
    ext z
    constructor
    · rintro ⟨hzP, hzn⟩
      obtain ⟨z₀, hz₀, hz₀ab, rfl⟩ := hP.mem_figure_iff.1 hzP
      obtain ⟨i, w, hw, x, hx, y, hy, c, rfl⟩ :=
        hout.subset (show z₀ ∈ {z | _ ∧ _} from ⟨hz₀, hz₀ab, hzn⟩)
      have hmem : ∀ j hj, (∃ i', pt i = pt (j i')) →
          ((scaleHeight a b (1 / 2, sidePlace i, w), slabDeriv a b (0, 0, x * outward (ℓ i).2),
            slabDeriv a b (y, 0, c), (ℓ i).1)) ∈ (block j hj).cylinder.1 := fun j hj hm => by
        refine ⟨pt i, (hblock j hj _).2 hm, (w - a) / (b - a),
          ⟨div_nonneg (by linarith [hw.1]) hba.le, (div_le_one hba).2 (by linarith [hw.2])⟩,
          (b - a)⁻¹ * x, mul_pos (inv_pos.2 hba) hx, y, hy, (b - a)⁻¹ * c, ?_⟩
        simp [scaleHeight, slabDeriv_apply, pt, mul_assoc]
      by_cases hi' : i ≤ 1
      · exact .inl (hmem jL hjL ⟨⟨i, by omega⟩, rfl⟩)
      · exact .inr (hmem jR hjR ⟨⟨i - 2, by omega⟩,
          congrArg pt (Fin.ext (by simp [jR]; omega))⟩)
    · intro hz
      obtain ⟨i, t, ht, x, hx, y, hy, c, rfl⟩ : ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, ∃ x > (0 : ℝ),
          ∃ y > (0 : ℝ), ∃ c : ℝ, z = (((1 / 2 : ℝ), sidePlace i, t),
            (0, 0, x * outward (ℓ i).2), (y, 0, c), (ℓ i).1) := by
        rcases hz with ⟨p, hp, t, ht, x, hx, y, hy, c, rfl⟩ | ⟨p, hp, t, ht, x, hx, y, hy, c, rfl⟩
        · obtain ⟨i, rfl⟩ := (hblock jL hjL p).1 hp
          exact ⟨jL i, t, ht, x, hx, y, hy, c, by simp [pt]⟩
        · obtain ⟨i, rfl⟩ := (hblock jR hjR p).1 hp
          exact ⟨jR i, t, ht, x, hx, y, hy, c, by simp [pt]⟩
      refine ⟨hP.mem_figure_iff.2 ⟨((1 / 2, sidePlace i, a + t * (b - a)),
        (0, 0, (b - a) * x * outward (ℓ i).2), (y, 0, (b - a) * c), (ℓ i).1),
        (hout.symm.subset ⟨i, _, ?_, _, mul_pos hba hx, y, hy, _, rfl⟩).1, ?_, ?_⟩,
        fun hm => hnot i (Ioo_subset_Icc_self hm)⟩
      · constructor <;> nlinarith [ht.1, ht.2]
      · constructor <;> nlinarith [ht.1, ht.2]
      · simp only [scaleHeight, slabDeriv_apply, Prod.mk.injEq, add_sub_cancel_left]
        refine ⟨⟨trivial, trivial, by field_simp⟩, ⟨trivial, trivial, by field_simp⟩,
          ⟨trivial, trivial, by field_simp⟩, trivial⟩
  · rintro _ ⟨c, rfl⟩ q
    obtain ⟨c', ⟨q₀, hq₀, hq₀ab⟩, hpl, -⟩ := hP.exists_coupon c
    show (P.plaque c q).2.1 ∈ Ioo lo hi
    rw [hpl q q.2]
    exact (hcoupon c' q₀ hq₀ hq₀ab q q.2).2

end FurtherProofs.Orbifold

end
