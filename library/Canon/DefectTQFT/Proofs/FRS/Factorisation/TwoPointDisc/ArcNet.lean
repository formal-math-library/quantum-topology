/-
The straight arc over a two-point disc, as a network.
-/
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Drawn

/-!
# The arc network

The band over the vertical diameter of a two-point disc, in two halves directed from the two
insertions to a coupon at the centre, framed vertically: the network of the ball with a straight
arc.

## Main definitions

* `DefectTQFT.FRS.TwoPointDisc.arcLeg`, `DefectTQFT.FRS.TwoPointDisc.arcSquare`: the pieces.
* `DefectTQFT.FRS.TwoPointDisc.arcNet`: the network.
-/

open CategoryTheory MonoidalCategory MonObj RibbonGraphB Set DGGPR
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.TwoPointDisc

/-- The halves of the vertical diameter, from its ends to the coupon. -/
def arcLeg (r : Fin 2) (s : ℝ) : ℝ × ℝ :=
  (0, ![1, -1] r * (1 - 3 / 4 * s))

/-- The square of the coupon, of width `δ`. -/
def arcSquare (δ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (δ * (q.1 - 1 / 2), 1 / 4 * (1 - 2 * q.2))

theorem contDiff_arcLeg (r : Fin 2) : ContDiff ℝ ∞ (arcLeg r) := by
  unfold arcLeg
  fun_prop

theorem contDiff_arcSquare (δ : ℝ) : ContDiff ℝ ∞ (arcSquare δ) := by
  unfold arcSquare
  fun_prop

theorem arcLeg_sign (r : Fin 2) : (![1, -1] r : ℝ) = 1 ∨ (![1, -1] r : ℝ) = -1 := by
  fin_cases r <;> simp

theorem mapsTo_arcLeg (r : Fin 2) : MapsTo (arcLeg r) (Icc 0 1) unitDisc := fun s hs => by
  show (0 : ℝ) ^ 2 + (![1, -1] r * (1 - 3 / 4 * s)) ^ 2 ≤ 1
  rcases arcLeg_sign r with h | h <;> rw [h] <;> nlinarith [hs.1, hs.2]

theorem deriv_arcLeg (r : Fin 2) (s : ℝ) :
    deriv (arcLeg r) s = ((0 : ℝ), -(3 / 4 * ![1, -1] r)) := by
  refine (HasDerivAt.deriv ?_)
  have h : HasDerivAt (fun s : ℝ => ![1, -1] r * (1 - 3 / 4 * s)) (-(3 / 4 * ![1, -1] r)) s :=
    ((((hasDerivAt_id s).const_mul (3 / 4 : ℝ)).const_sub 1).const_mul _).congr_deriv (by ring)
  exact (hasDerivAt_const s (0 : ℝ)).prodMk h

theorem arcSquare_interior {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    (arcSquare δ q).1 ^ 2 + (arcSquare δ q).2 ^ 2 < 1 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
  obtain ⟨d1, d2⟩ := hδ
  have e1 : (δ * (q.1 - 1 / 2)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
    sq_le_sq.2 (by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩)
  have e2 : (1 / 4 * (1 - 2 * q.2)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
    sq_le_sq.2 (by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      exact abs_le.2 ⟨by linarith, by linarith⟩)
  show (δ * (q.1 - 1 / 2)) ^ 2 + (1 / 4 * (1 - 2 * q.2)) ^ 2 < 1
  nlinarith

theorem fderiv_arcSquare (δ : ℝ) (q v : ℝ × ℝ) :
    fderiv ℝ (arcSquare δ) q v = (δ * v.1, -(1 / 2 * v.2)) := by
  let L : (ℝ × ℝ) →L[ℝ] ℝ × ℝ := (δ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((-(1 / 2) : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have e : arcSquare δ = fun q => L q + ((-(δ / 2), 1 / 4) : ℝ × ℝ) := by
    funext q
    simp [arcSquare, L]
    constructor <;> ring
  rw [e, (L.hasFDerivAt.add_const _).fderiv]
  simp [L]

/-- The graph of the arc. -/
abbrev arcGraph : RibbonGraphB where
  ribbons := 2
  coupons := 1
  dir _ := true
  annular _ := false
  legs _ top := [(if top then 1 else 0, true)]
  legs_nodup _ _ := List.nodup_singleton _
  legs_disjoint c top c' top' hne := by
    obtain rfl : c = c' := Subsingleton.elim _ _
    cases top <;> cases top' <;> simp at hne ⊢
  annular_not_leg _ _ _ _ h := absurd h Bool.false_ne_true

theorem isFree_arcGraph (b : Fin 2 × Bool) : arcGraph.IsFree b ↔ b.2 = false := by
  obtain ⟨r, e⟩ := b
  constructor
  · rintro ⟨-, h⟩
    have h0 := h (0 : Fin 1) false
    have h1 := h (0 : Fin 1) true
    fin_cases r <;> cases e <;> simp at h0 h1 ⊢
  · rintro rfl
    exact ⟨rfl, fun c top => by cases top <;> simp⟩

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {M N : Mod C A} {U U' : C}
  {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
  (T : TwoPointDisc A M N U U' ψ ψ')

/-- The network of the straight arc, with a coupon of width `δ` coloured `f`. -/
def arcNet {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (f : U ⟶ U'ᘁ) : Network T.sheet where
  graph := arcGraph
  colouring :=
    { ribbon := ![U, U']
      coupon := fun _ => f }
  kind _ := .boundaryField (T.bdryEquiv true)
  strand r s := (T.pt (arcLeg r s), 0)
  framing _ _ := ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))
  plaque _ q := T.pt (arcSquare δ q)
  dir_eq _ := rfl
  annular_eq _ := rfl
  strand_contMDiffOn r := (T.contMDiffOn_curve (contDiff_arcLeg r) (mapsTo_arcLeg r)).prodMk
    contMDiffOn_const
  framing_continuousOn r := T.framing_continuousOn_drawn (contDiff_arcLeg r) (mapsTo_arcLeg r)
  framing_independent r s hs := T.linearIndependent_drawn (contDiff_arcLeg r) (mapsTo_arcLeg r) hs
    (by
      rw [deriv_arcLeg]
      rcases arcLeg_sign r with h | h <;> rw [h] <;> norm_num)
  plaque_contMDiffOn _ := T.contMDiffOn_square (contDiff_arcSquare δ)
    fun q hq => (arcSquare_interior hδ hq).le
  plaque_interior _ q hq := T.pt_mem_interior (arcSquare_interior hδ hq)
  plaque_positive _ q hq := T.isPositivePair_square (contDiff_arcSquare δ)
    (fun q hq => (arcSquare_interior hδ hq).le) hq (by
      rw [fderiv_arcSquare, fderiv_arcSquare]
      simp
      linarith [hδ.1])
  plaque_injective c c' q hq q' hq' h := by
    have h' := T.injOn_pt (arcSquare_interior hδ hq).le (arcSquare_interior hδ hq').le h
    simp only [arcSquare, Prod.mk.injEq] at h'
    refine ⟨Subsingleton.elim _ _, Prod.ext ?_ (by linarith [h'.2])⟩
    linarith [mul_left_cancel₀ hδ.1.ne' h'.1]
  strand_injective r r' s hs s' hs' h := by
    have h' := congrArg Prod.snd (T.injOn_pt (mapsTo_arcLeg r hs) (mapsTo_arcLeg r' hs')
      (congrArg Prod.fst h))
    simp only [arcLeg] at h'
    obtain ⟨a1, a2⟩ := hs
    obtain ⟨b1, b2⟩ := hs'
    fin_cases r <;> fin_cases r' <;> simp at h' ⊢ <;> linarith
  strand_plaque r c s hs q hq h := by
    have h' := T.injOn_pt (mapsTo_arcLeg r hs) (arcSquare_interior hδ hq).le (congrArg Prod.fst h)
    simp only [arcLeg, arcSquare, Prod.mk.injEq] at h'
    obtain ⟨-, h3, h4⟩ := hq
    obtain ⟨a1, a2⟩ := hs
    have hy := h'.2
    fin_cases r
    · refine ⟨true, false, by simp, ?_, ?_⟩ <;> simp [level] at hy ⊢ <;> linarith
    · refine ⟨true, true, by simp, ?_, ?_⟩ <;> simp [level] at hy ⊢ <;> linarith
  legs_attached c top := by
    refine ⟨[1 / 2], (List.pairwise_singleton _ _).sortedLT, fun x hx => ?_, ?_⟩
    · rw [List.mem_singleton.1 hx]
      norm_num
    refine List.Forall₂.cons ?_ List.Forall₂.nil
    set r : Fin 2 := if top then 1 else 0 with hr
    have hm : MapsTo (arcSquare δ) unitSquare unitDisc := fun q hq => (arcSquare_interior hδ hq).le
    have hq : ((1 / 2 : ℝ), level top) ∈ unitSquare := by
      cases top <;> exact ⟨⟨by norm_num, by norm_num⟩, by norm_num [level], by norm_num [level]⟩
    have hpt : arcLeg r (level true) = arcSquare δ (1 / 2, level top) := by
      cases top <;> simp [hr, arcLeg, arcSquare, level] <;> norm_num
    have hs : (level true : ℝ) ∈ Icc (0 : ℝ) 1 := by simp [level]
    refine ⟨congrArg (fun p => (T.pt p, (0 : ℝ))) hpt, ⟨0, 3 / 2, by norm_num, ?_⟩, rfl⟩
    dsimp only
    rw [curveVelocity_slice hs
      ((T.contMDiffOn_curve (contDiff_arcLeg r) (mapsTo_arcLeg r) _ hs).mdifferentiableWithinAt
        (by simp))]
    have hmove : ∀ {x y : T.sheet.carrier}, x = y → ∀ v : EuclideanSpace ℝ (Fin 2),
        T.rate (x := x) v = T.rate (x := y) v := fun h _ => by subst h; rfl
    have hsq : T.rate (x := T.pt (arcLeg r (level true)))
        (squareDeriv (fun q => T.pt (arcSquare δ q)) (1 / 2, level top) (0, 1)) =
        fderiv ℝ (arcSquare δ) (1 / 2, level top) (0, 1) :=
      (hmove (congrArg T.pt hpt) _).trans (T.rate_square (contDiff_arcSquare δ) hm hq (0, 1))
    have e2 : (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => T.pt (arcLeg r t)) (Icc 0 1) (level true) 1 :
        TangentSpace (𝓡∂ 2) (T.pt (arcLeg r (level true)))) =
        -(3 / 2 * outward top) • (show TangentSpace (𝓡∂ 2) (T.pt (arcLeg r (level true))) from
          squareDeriv (fun q => T.pt (arcSquare δ q)) (1 / 2, level top) (0, 1)) := by
      refine T.eq_of_rate_eq ?_
      refine (T.rate_curve (contDiff_arcLeg r) (mapsTo_arcLeg r) hs).trans ?_
      refine Eq.trans ?_ ((T.rate_smul _ _).trans (congrArg _ hsq)).symm
      rw [deriv_arcLeg, fderiv_arcSquare]
      cases top <;> simp [hr, outward] <;> norm_num
    have ho : -outward true = (-1 : ℝ) := by simp [outward]
    rw [ho]
    refine Prod.ext ?_ (smul_zero _)
    simp only [zero_smul, zero_add]
    refine ((neg_one_smul ℝ (_ : EuclideanSpace ℝ (Fin 2))).trans (congrArg Neg.neg e2)).trans ?_
    erw [← neg_smul, neg_neg]

end DefectTQFT.FRS.TwoPointDisc

end
