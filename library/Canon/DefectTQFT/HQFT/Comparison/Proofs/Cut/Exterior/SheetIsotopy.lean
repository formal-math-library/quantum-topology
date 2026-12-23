/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Exterior.RimCover

/-!
# Isotopies of the copies of the rectangles on the frontier

An isotopy of the rectangle of each coupon less its holes that fixes the circles and keeps the
edge gives, carried by both copies, an isotopy of the frontier of the thickened graph: the copies
cover the frontier and meet only along edges and on circles.

## Main definitions

* `FieldTheoryResults.CutExterior.frontierSheet`: a copy of a rectangle as a map to the frontier.

## Main results

* `FieldTheoryResults.CutExterior.exists_sheetIsotopy`: the isotopy of the frontier.
-/

open Set Complex Topology FieldTheoryResults.SurgeryHQFT HQFTExterior
open scoped unitInterval

noncomputable section

namespace FieldTheoryResults.CutExterior

/-- The rectangle less the holes is compact. -/
theorem isCompact_couponPage (r : ℕ) : IsCompact (couponPage r) := by
  refine ((isCompact_Icc (a := (-3 / 8 : ℝ)) (b := r - 5 / 8)).reProdIm
    (isCompact_Icc (a := (-1 / 8 : ℝ)) (b := 1 / 8))).of_isClosed_subset ?_ ?_
  · refine (isClosed_Icc.preimage continuous_re).inter
      ((isClosed_le (f := fun z : ℂ => |z.im|) (by fun_prop) continuous_const).inter ?_)
    change IsClosed {z : ℂ | ∀ j : Fin r, 1 / 20 ≤ ‖z - (j : ℕ)‖}
    rw [ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le continuous_const (by fun_prop)
  · rintro z ⟨hre, him, -⟩
    obtain ⟨h₁, h₂⟩ := abs_le.1 him
    exact ⟨hre, ⟨by linarith, h₂⟩⟩

/-- The ramp vanishes just on the edge of the rectangle. -/
theorem couponRamp_eq_zero_iff_edge {r : ℕ} {z : ℂ} (hz : z ∈ couponPage r) :
    couponRamp r z = 0 ↔ z.re = -3 / 8 ∨ z.re = r - 5 / 8 ∨ |z.im| = 1 / 8 := by
  obtain ⟨⟨h₁, h₂⟩, h₃, -⟩ := hz
  obtain ⟨h₄, h₅⟩ := abs_le.1 h₃
  rw [abs_eq (by norm_num), couponRamp]
  constructor
  · intro h
    by_contra hne
    simp only [not_or] at hne
    obtain ⟨n₁, n₂, n₃, n₄⟩ := hne
    refine lt_irrefl (0 : ℝ) (lt_of_lt_of_eq ?_ h)
    refine lt_max_of_lt_right (lt_min one_pos (mul_pos (by norm_num)
      (lt_min (lt_min ?_ ?_) (lt_min ?_ ?_))))
    · linarith [lt_of_le_of_ne h₁ (Ne.symm n₁)]
    · linarith [lt_of_le_of_ne h₂ n₂]
    · linarith [lt_of_le_of_ne h₅ n₃]
    · linarith [lt_of_le_of_ne h₄ (Ne.symm n₄)]
  · intro h
    refine max_eq_left ((min_le_right _ _).trans
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) ?_))
    rcases h with h | h | h | h
    · exact ((min_le_left _ _).trans (min_le_left _ _)).trans (by rw [h]; norm_num)
    · exact ((min_le_left _ _).trans (min_le_right _ _)).trans (by rw [h]; norm_num)
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (by rw [h]; norm_num)
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (by rw [h]; norm_num)

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

/-- A copy of the rectangle of a coupon, on the frontier. -/
def frontierSheet (c : Fin Γ.coupons) (b : Bool) :
    C(couponPage (Γ.size c), frontier (graphBody Γ)) :=
  ⟨fun z => ⟨rimSheet Γ c b z, rimPoint_mem_frontier Γ c b z.2⟩,
    (rimSheet Γ c b).continuous.subtype_mk _⟩

/-- Two copies meet on the edge of one rectangle or on circles. -/
theorem frontierSheet_eq_cases {c c' : Fin Γ.coupons} {b b' : Bool} {z : couponPage (Γ.size c)}
    {z' : couponPage (Γ.size c')} (e : frontierSheet Γ c b z = frontierSheet Γ c' b' z') :
    (c = c' ∧ (z : ℂ) = z' ∧ (b = b' ∨ couponRamp (Γ.size c) z = 0)) ∨
      ∃ (j : Fin (Γ.size c)) (j' : Fin (Γ.size c')),
        ‖(z : ℂ) - (j : ℕ)‖ = 1 / 20 ∧ ‖(z' : ℂ) - (j' : ℕ)‖ = 1 / 20 := by
  rcases rimPoint_eq_cases Γ z.2 z'.2 (congrArg Subtype.val e) with h | ⟨j, j', hj, hjj, -⟩
  · exact Or.inl h
  · exact Or.inr ⟨j, j', hj, hjj ▸ hj⟩

/-- On the edge the two copies agree. -/
theorem frontierSheet_eq_of_ramp (c : Fin Γ.coupons) (b b' : Bool) {z : couponPage (Γ.size c)}
    (hz : couponRamp (Γ.size c) z = 0) : frontierSheet Γ c b z = frontierSheet Γ c b' z :=
  Subtype.ext (rimPoint_eq_of_ramp Γ c b b' hz)

/-- The copies cover the frontier. -/
theorem exists_frontierSheet_eq (q : frontier (graphBody Γ)) :
    ∃ c b z, frontierSheet Γ c b z = q := by
  obtain ⟨c, b, z, hz, e⟩ := exists_rimPoint_eq Γ q.2
  exact ⟨c, b, ⟨z, hz⟩, Subtype.ext e⟩

/-- **An isotopy of each rectangle less its holes gives an isotopy of the frontier.**  It is to
start at the identity, to fix the circles and to keep the edge. -/
theorem exists_sheetIsotopy
    (H : ∀ c, C(I × couponPage (Γ.size c), couponPage (Γ.size c)))
    (hbij : ∀ c l, Function.Bijective fun z => H c (l, z))
    (h₀ : ∀ c z, H c (0, z) = z)
    (hcircle : ∀ c l (z : couponPage (Γ.size c)) (j : Fin (Γ.size c)),
      ‖(z : ℂ) - (j : ℕ)‖ = 1 / 20 → H c (l, z) = z)
    (hedge : ∀ c l (z : couponPage (Γ.size c)),
      ((z : ℂ).re = -3 / 8 ∨ (z : ℂ).re = Γ.size c - 5 / 8 ∨ |(z : ℂ).im| = 1 / 8) ↔
        ((H c (l, z) : ℂ).re = -3 / 8 ∨ (H c (l, z) : ℂ).re = Γ.size c - 5 / 8 ∨
          |(H c (l, z) : ℂ).im| = 1 / 8)) :
    ∃ K : C(I × frontier (graphBody Γ), frontier (graphBody Γ)),
      (∀ l, Function.Bijective fun q => K (l, q)) ∧ (∀ q, K (0, q) = q) ∧
        ∀ l c b (z : couponPage (Γ.size c)) (hq : rimSheet Γ c b z ∈ frontier (graphBody Γ)),
          (K (l, ⟨rimSheet Γ c b z, hq⟩) : W.W) = rimSheet Γ c b (H c (l, z)) := by
  have hramp : ∀ c l (z : couponPage (Γ.size c)),
      couponRamp (Γ.size c) z = 0 ↔ couponRamp (Γ.size c) (H c (l, z)) = 0 := fun c l z => by
    rw [couponRamp_eq_zero_iff_edge z.2, couponRamp_eq_zero_iff_edge (H c (l, z)).2]
    exact hedge c l z
  -- a circle is met by no other point
  have hfix : ∀ c l (z : couponPage (Γ.size c)) (j : Fin (Γ.size c)),
      ‖(H c (l, z) : ℂ) - (j : ℕ)‖ = 1 / 20 → H c (l, z) = z := fun c l z j hj =>
    (hbij c l).injective (hcircle c l _ j hj)
  have : ∀ r, CompactSpace (couponPage r) := fun r =>
    isCompact_iff_compactSpace.1 (isCompact_couponPage r)
  let T := (c : Fin Γ.coupons) × (_ : Bool) × (I × couponPage (Γ.size c))
  let Q : C(T, I × frontier (graphBody Γ)) :=
    ⟨fun t => (t.2.2.1, frontierSheet Γ t.1 t.2.1 t.2.2.2), continuous_sigma fun c =>
      continuous_sigma fun b =>
        continuous_fst.prodMk ((frontierSheet Γ c b).continuous.comp continuous_snd)⟩
  let G : C(T, frontier (graphBody Γ)) :=
    ⟨fun t => frontierSheet Γ t.1 t.2.1 (H t.1 t.2.2), continuous_sigma fun c =>
      continuous_sigma fun b => (frontierSheet Γ c b).continuous.comp (H c).continuous⟩
  have hQ : IsQuotientMap Q := IsQuotientMap.of_surjective_continuous
    (fun ⟨l, q⟩ => by
      obtain ⟨c, b, z, rfl⟩ := exists_frontierSheet_eq Γ q
      exact ⟨⟨c, b, l, z⟩, rfl⟩) Q.continuous
  have hG : Function.FactorsThrough G Q := by
    rintro ⟨c, b, l, z⟩ ⟨c', b', l', z'⟩ e
    change frontierSheet Γ c b (H c (l, z)) = frontierSheet Γ c' b' (H c' (l', z'))
    obtain rfl : l = l' := congrArg Prod.fst e
    have he : frontierSheet Γ c b z = frontierSheet Γ c' b' z' := congrArg Prod.snd e
    rcases frontierSheet_eq_cases Γ he with ⟨rfl, hz, hb⟩ | ⟨j, j', hj, hj'⟩
    · obtain rfl : z = z' := Subtype.ext hz
      rcases hb with rfl | hR
      · rfl
      · exact frontierSheet_eq_of_ramp Γ c b b' ((hramp c l z).1 hR)
    · rwa [hcircle c l z j hj, hcircle c' l z' j' hj']
  obtain ⟨K, hKQ⟩ : ∃ K : C(I × frontier (graphBody Γ), frontier (graphBody Γ)),
      K.comp Q = G := ⟨_, hQ.lift_comp G hG⟩
  have hK : ∀ l c b z, K (l, frontierSheet Γ c b z) = frontierSheet Γ c b (H c (l, z)) :=
    fun l c b z => DFunLike.congr_fun hKQ ⟨c, b, l, z⟩
  refine ⟨K, fun l => ⟨fun q q' e => ?_, fun q => ?_⟩, fun q => ?_,
    fun l c b z _ => congrArg Subtype.val (hK l c b z)⟩
  · obtain ⟨c, b, z, rfl⟩ := exists_frontierSheet_eq Γ q
    obtain ⟨c', b', z', rfl⟩ := exists_frontierSheet_eq Γ q'
    simp only [hK] at e
    rcases frontierSheet_eq_cases Γ e with ⟨rfl, hz, hb⟩ | ⟨j, j', hj, hj'⟩
    · obtain rfl := (hbij c l).injective (Subtype.ext hz)
      rcases hb with rfl | hR
      · rfl
      · exact frontierSheet_eq_of_ramp Γ c b b' ((hramp c l z).2 hR)
    · rwa [hfix c l z j hj, hfix c' l z' j' hj'] at e
  · obtain ⟨c, b, w, rfl⟩ := exists_frontierSheet_eq Γ q
    obtain ⟨z, rfl⟩ := (hbij c l).surjective w
    exact ⟨frontierSheet Γ c b z, hK l c b z⟩
  · obtain ⟨c, b, z, rfl⟩ := exists_frontierSheet_eq Γ q
    rw [hK, h₀]

end FieldTheoryResults.CutExterior

end
