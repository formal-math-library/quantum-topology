/-
The middle net across the junction of a fusion of two defects.
-/
import Canon.ConformalNet.Adjunction
import Canon.Lemmas.ConformalNet.Dual.FusionUnique
import Canon.Lemmas.ConformalNet.Dual.TriangleCoordinate
import Canon.Lemmas.ConformalNet.Dual.UnitFusion
import Canon.Lemmas.ConformalNet.Intertwiners

/-!
# The middle net across the junction of a fusion

On a space on which the two continued parts of a fusion of `D` and `E` act, suppose that the
fusion of the identity defect of the middle net with `E` acts by `E` on its own part and, on the
identity part, by `D` through a right collapse. Fusion with an identity defect is padding, so this
fusion holds an interval of the middle net on both sides of the junction: such an interval acts,
as the two parts do on either side. A change from a right collapse of `D` to a left collapse of
`E` moves only the inside of such an interval.

## Main results

* `FieldTheoryResults.ConformalNets.exists_gapTransition`: the diffeomorphism between the two collapses.
* `FieldTheoryResults.ConformalNets.exists_middleRep`: the action of the middle interval.
* `FieldTheoryResults.ConformalNets.commute_middleRep`: what commutes with both parts commutes with it.
-/

open Set VonNeumannAlgebra ConformalNet
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval (standard)

/-- In the coordinate of a fusion a right collapse on the first part and a left collapse on the
second differ by a diffeomorphism fixed near and beyond the two colour changes. -/
theorem exists_gapTransition {Φ Ψ : ℝ → ℝ} (hΦ : Sector.IsRightCollapse Φ)
    (hΨ : Sector.IsLeftCollapse Ψ) :
    ∃ δ > (0 : ℝ), δ < 1 / 12 ∧ (∀ s, s ≤ -(1 / 3) + 2 * δ → Φ s = s + 1 / 3) ∧
      (∀ s, 2 / 3 - 2 * δ ≤ s → Φ s = s - 1 / 3) ∧
      (∀ s, s ≤ -(2 / 3) + 2 * δ → Ψ s = s + 1 / 3) ∧
      (∀ s, 1 / 3 - 2 * δ ≤ s → Ψ s = s - 1 / 3) ∧ δ < Φ 0 ∧ Ψ 0 < -δ ∧
      ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ s, 0 < deriv θ s) ∧
        (∀ t, θ (Φ t - 1 / 3) = Ψ (t - 2 / 3) + 1 / 3) ∧
        ∀ s, s ≤ -(1 / 3) + 2 * δ ∨ 1 / 3 - 2 * δ ≤ s → θ s = s := by
  obtain ⟨k, hks, hkd, hkc, -⟩ := (isPadCollapse_of_isRightCollapse hΦ).exists_inverse
  have hmΦ : StrictMono Φ := fun x y h => by
    have := (isPadCollapse_of_isRightCollapse hΦ).strictMono (add_lt_add_left h (1 / 3))
    simpa using this
  obtain ⟨-, -, ε₁, hε₁, hlo₁, hhi₁⟩ := id hΦ
  obtain ⟨hΨs, hΨd, ε₂, hε₂, hlo₂, hhi₂⟩ := hΨ
  have hmΨ : StrictMono Ψ := strictMono_of_deriv_pos hΨd
  have hΦlo : ∀ s, s < -(1 / 3) + ε₁ → Φ s = s + 1 / 3 := fun s hs => by
    have h : -Φ (- -s) = -s - 1 / 3 := hhi₁ (-s) (by linarith)
    rw [neg_neg] at h
    linarith
  have hΦhi : ∀ s, 2 / 3 - ε₁ < s → Φ s = s - 1 / 3 := fun s hs => by
    have h : -Φ (- -s) = -s + 1 / 3 := hlo₁ (-s) (by linarith)
    rw [neg_neg] at h
    linarith
  have h₀ : 0 < Φ 0 := by
    have := hmΦ (show -(1 / 3 : ℝ) < 0 by norm_num)
    rw [hΦlo (-(1 / 3)) (by linarith)] at this
    linarith
  have h₀' : Ψ 0 < 0 := by
    have := hmΨ (show (0 : ℝ) < 1 / 3 by norm_num)
    rw [hhi₂ (1 / 3) (by linarith)] at this
    linarith
  set δ : ℝ := min (min ε₁ ε₂) (min (min (Φ 0) (-Ψ 0)) (1 / 6)) / 3 with hδ
  have hpos : 0 < δ := by
    rw [hδ]
    have := lt_min (lt_min hε₁ hε₂) (lt_min (lt_min h₀ (neg_pos.2 h₀')) (show (0 : ℝ) < 1 / 6 by
      norm_num))
    linarith
  have hb₁ : 3 * δ ≤ ε₁ := by
    have := (min_le_left (min ε₁ ε₂) (min (min (Φ 0) (-Ψ 0)) (1 / 6))).trans (min_le_left _ _)
    linarith
  have hb₂ : 3 * δ ≤ ε₂ := by
    have := (min_le_left (min ε₁ ε₂) (min (min (Φ 0) (-Ψ 0)) (1 / 6))).trans (min_le_right _ _)
    linarith
  have hb₃ : 3 * δ ≤ Φ 0 := by
    have := (min_le_right (min ε₁ ε₂) (min (min (Φ 0) (-Ψ 0)) (1 / 6))).trans
      ((min_le_left _ _).trans (min_le_left _ _))
    linarith
  have hb₄ : 3 * δ ≤ -Ψ 0 := by
    have := (min_le_right (min ε₁ ε₂) (min (min (Φ 0) (-Ψ 0)) (1 / 6))).trans
      ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have hb₅ : 3 * δ ≤ 1 / 6 := by
    have := (min_le_right (min ε₁ ε₂) (min (min (Φ 0) (-Ψ 0)) (1 / 6))).trans (min_le_right _ _)
    linarith
  refine ⟨δ, hpos, by linarith, fun s hs => hΦlo s (by linarith), fun s hs => hΦhi s (by linarith),
    fun s hs => hlo₂ s (by linarith), fun s hs => hhi₂ s (by linarith), by linarith, by linarith,
    fun s => Ψ (k (s + 1 / 3) - 1) + 1 / 3,
    (hΨs.comp ((hks.comp (contDiff_id.add contDiff_const)).sub contDiff_const)).add contDiff_const,
    fun s => ?_, fun t => ?_, fun s hs => ?_⟩
  · have h : HasDerivAt (fun s => k (s + 1 / 3) - 1) (deriv k (s + 1 / 3)) s :=
      ((hks.differentiable (by simp) _).hasDerivAt.comp_add_const s (1 / 3)).sub_const 1
    have h' : HasDerivAt (fun s => Ψ (k (s + 1 / 3) - 1) + 1 / 3)
        (deriv Ψ (k (s + 1 / 3) - 1) * deriv k (s + 1 / 3)) s :=
      ((hΨs.differentiable (by simp) _).hasDerivAt.comp s h).add_const _
    rw [h'.deriv]
    exact mul_pos (hΨd _) (hkd _)
  · have h : k (Φ (t + 1 / 3 - 1 / 3)) = t + 1 / 3 := hkc _
    rw [add_sub_cancel_right] at h
    show Ψ (k (Φ t - 1 / 3 + 1 / 3) - 1) + 1 / 3 = _
    rw [sub_add_cancel, h, show t + 1 / 3 - 1 = t - 2 / 3 by ring]
  · show Ψ (k (s + 1 / 3) - 1) + 1 / 3 = s
    rcases hs with hs | hs
    · have h : k (Φ (s + 1 / 3 - 1 / 3)) = s + 1 / 3 := hkc _
      rw [add_sub_cancel_right, hΦlo s (by linarith)] at h
      rw [h, hlo₂ _ (by linarith)]
      ring
    · have h : k (Φ (s + 1 - 1 / 3)) = s + 1 := hkc _
      rw [hΦhi _ (by linarith), show s + 1 - 1 / 3 - 1 / 3 = s + 1 / 3 by ring] at h
      rw [h, add_sub_cancel_right, hhi₂ _ (by linarith)]
      ring

variable {A B C : Net} {D : BicolouredNet A B} {E E₁ : BicolouredNet B C} {S : Type}
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S]

/-- An operator that commutes with the two pieces of a covering commutes with the whole. -/
theorem commute_rep_of_pieces (hB : B.IsConformal) {I J K : Interval} (f : Interval.Emb I K)
    (g : Interval.Emb J K) (hcov : f.range ∪ g.range = K.carrier)
    {π : (B.alg K).Elements →⋆ₐ[ℂ] (S →L[ℂ] S)} (hπ : IsNormalMap fun x => π x) {X : S →L[ℂ] S}
    (hf : ∀ x, Commute X (π (B.map f x))) (hg : ∀ y, Commute X (π (B.map g y)))
    (z : (B.alg K).Elements) : Commute X (π z) :=
  Sector.comp_eq_of_generated (f₁ := B.map f) (f₂ := B.map g) hπ hπ (B.map_star f) (B.map_star g)
    (hB.strongAdditivity f g hcov) X hf hg z

variable {K : Interval} {δ : ℝ}

/-- A representation of the middle interval that is the first part on the left and the second part
on the right of the junction. -/
def IsMiddleRep (ℓ : (D.alg standard.leftPart).Elements →⋆ₐ[ℂ] (S →L[ℂ] S))
    (r : (E.alg standard.rightPart).Elements →⋆ₐ[ℂ] (S →L[ℂ] S))
    (γ : (B.alg K).Elements →⋆ₐ[ℂ] (S →L[ℂ] S)) : Prop :=
  IsNormalMap (fun x => γ x) ∧
    (∀ (J : Interval) (j : Interval.Emb J K) (g : BiInterval.BlackEmb J standard.leftPart),
      (∀ t, (g.toFun t : ℝ) = (j t : ℝ) + 1 / 3) → ∀ y, γ (B.map j y) = ℓ (D.black g y)) ∧
    ∀ (J : Interval) (j : Interval.Emb J K) (g : BiInterval.WhiteEmb J standard.rightPart),
      (∀ t, (g.toFun t : ℝ) = (j t : ℝ) - 1 / 3) → ∀ y, γ (B.map j y) = r (E.white g y)

variable {ℓ : (D.alg standard.leftPart).Elements →⋆ₐ[ℂ] (S →L[ℂ] S)}
  {r : (E.alg standard.rightPart).Elements →⋆ₐ[ℂ] (S →L[ℂ] S)}

/-- **What commutes with both parts commutes with the middle interval.** -/
theorem commute_middleRep (hB : B.IsConformal) (hKlo : -(1 / 3) < K.lo) (hlo : K.lo < 0)
    (hhi : 0 < K.hi) (hKhi : K.hi < 1 / 3) {γ : (B.alg K).Elements →⋆ₐ[ℂ] (S →L[ℂ] S)}
    (hγ : IsMiddleRep ℓ r γ) {X : S →L[ℂ] S}
    (hℓ : ∀ (J : Interval) (g : BiInterval.BlackEmb J standard.leftPart),
      (∀ t, K.lo + 1 / 3 ≤ (g.toFun t : ℝ)) → ∀ y, Commute X (ℓ (D.black g y)))
    (hr : ∀ (J : Interval) (g : BiInterval.WhiteEmb J standard.rightPart),
      (∀ t, (g.toFun t : ℝ) ≤ K.hi - 1 / 3) → ∀ y, Commute X (r (E.white g y)))
    (z : (B.alg K).Elements) : Commute X (γ z) := by
  let I : Interval := ⟨K.lo, 0, hlo⟩
  let J : Interval := ⟨0, K.hi, hhi⟩
  let g : BiInterval.BlackEmb I standard.leftPart :=
    ⟨Interval.Emb.shift (J := standard.leftPart.toInterval) (1 / 3)
      (show (-1 : ℝ) ≤ K.lo + 1 / 3 by linarith) (show (0 : ℝ) + 1 / 3 ≤ 1 / 3 by norm_num),
      fun t => show (0 : ℝ) < (t : ℝ) + 1 / 3 by linarith [show K.lo ≤ (t : ℝ) from t.2.1]⟩
  let g' : BiInterval.WhiteEmb J standard.rightPart :=
    ⟨Interval.Emb.shift (J := standard.rightPart.toInterval) (-(1 / 3))
      (show -(1 / 3 : ℝ) ≤ 0 + -(1 / 3) by norm_num)
      (show K.hi + -(1 / 3) ≤ (1 : ℝ) by linarith),
      fun t => show (t : ℝ) + -(1 / 3) < 0 by linarith [show (t : ℝ) ≤ K.hi from t.2.2]⟩
  refine commute_rep_of_pieces hB (Interval.Emb.incl (I := I) (J := K) le_rfl hhi.le)
    (Interval.Emb.incl (I := J) (J := K) hlo.le le_rfl) ?_ hγ.1 (fun x => ?_) (fun y => ?_) z
  · rw [Interval.Emb.range_incl, Interval.Emb.range_incl]
    exact Icc_union_Icc_eq_Icc hlo.le hhi.le
  · rw [hγ.2.1 I _ g (fun _ => rfl) x]
    exact hℓ I g (fun t => show K.lo + 1 / 3 ≤ (t : ℝ) + 1 / 3 by
      linarith [show K.lo ≤ (t : ℝ) from t.2.1]) x
  · rw [hγ.2.2 J _ g' (fun _ => (sub_eq_add_neg _ _).symm) y]
    exact hr J g' (fun t => show (t : ℝ) + -(1 / 3) ≤ K.hi - 1 / 3 by
      linarith [show (t : ℝ) ≤ K.hi from t.2.2]) y

/-- **The middle interval acts across the junction.** -/
theorem exists_middleRep (hB : B.IsConformal) (hD : D.IsDefect) (hE : E.IsDefect)
    {ψ : BicolouredNet.Fusion (BicolouredNet.identity B) E E₁} {Φ : ℝ → ℝ}
    (hΦ : Sector.IsRightCollapse Φ) (hδ : 0 < δ) (hδ' : δ < 1 / 12) (hΦ₀ : δ < Φ 0)
    (hhigh : ∀ s, 2 / 3 - 2 * δ ≤ s → Φ s = s - 1 / 3) (hKlo : K.lo = -(1 / 3) + δ)
    (hKhi : K.hi = 1 / 3 - δ) (hℓ : IsNormalMap fun x => ℓ x)
    (hcomm : ∀ x z, Commute (ℓ x) (r z))
    {τ : (E₁.alg standard.rightPart).Elements →⋆ₐ[ℂ] (S →L[ℂ] S)} (hτ : IsNormalMap fun w => τ w)
    (hτl : ∀ (q : BiInterval.BlackEmb standard.rightPart.leftPart.oriented standard.leftPart),
      (∀ u, (q.toFun u : ℝ) = Φ ((u : ℝ) + 1 / 3)) →
        ∀ m, τ (ψ.left standard.rightPart m) = ℓ (D.black q m))
    (hτr : ∀ z, τ (ψ.right standard.rightPart z) = r z) :
    ∃ γ : (B.alg K).Elements →⋆ₐ[ℂ] (S →L[ℂ] S), IsMiddleRep ℓ r γ := by
  obtain ⟨k, hks, hkd, hkc, -⟩ := (isPadCollapse_of_isRightCollapse hΦ).exists_inverse
  have hmono : StrictMono k := strictMono_of_deriv_pos hkd
  have hk : ∀ t, k (Φ t) = t + 1 / 3 := fun t => by
    have h : k (Φ (t + 1 / 3 - 1 / 3)) = t + 1 / 3 := hkc _
    rwa [add_sub_cancel_right] at h
  have hmΦ : StrictMono Φ := fun x y h => by
    have := (isPadCollapse_of_isRightCollapse hΦ).strictMono (add_lt_add_left h (1 / 3))
    simpa using this
  obtain ⟨hΦs, hΦd⟩ : ContDiff ℝ ∞ Φ ∧ ∀ t, 0 < deriv Φ t := by
    obtain ⟨hs, hd, -⟩ := id hΦ
    have e : Φ = fun t => -(fun s => -Φ (-s)) (-t) := funext fun t => by simp
    refine ⟨e ▸ (hs.comp contDiff_neg).neg, fun t => ?_⟩
    have h := hd (-t)
    rwa [deriv.fun_neg, deriv_comp_neg, neg_neg, neg_neg] at h
  have hck : ∀ x, Φ (k x - 1 / 3) = x := fun x => by
    obtain ⟨k', -, -, -, hck'⟩ := (isPadCollapse_of_isRightCollapse hΦ).exists_inverse
    have e : k x = k' x := by
      conv_lhs => rw [← hck' x]
      exact hkc _
    rw [e]
    exact hck' x
  have hΦ₁ : Φ 0 < 1 / 3 := by
    have := hmΦ (show (0 : ℝ) < 2 / 3 by norm_num)
    rw [hhigh (2 / 3) (by linarith)] at this
    linarith
  have hkend : ∀ s, 1 / 3 - δ / 2 ≤ s → k (s + 1 / 3) = s + 1 := fun s hs => by
    have h := hk (s + 2 / 3)
    rw [hhigh _ (by linarith), show s + 2 / 3 - 1 / 3 = s + 1 / 3 by ring] at h
    rw [h]
    ring
  -- the part right of the image of the collapsed gap, through the padded fusion
  obtain ⟨Kv, hKv⟩ : ∃ Kv : Sector E E, Kv.IsVacuum := by
    obtain ⟨-, Kv, -, hKv, -⟩ := ψ.realised
    exact ⟨Kv, hKv⟩
  obtain ⟨κ, hκl, hκr⟩ := (BicolouredNet.leftUnitFusion hB hE ⟨Kv, hKv⟩).exists_iso hB ψ
  let I₂ : Interval := ⟨Φ 0 - 1 / 3, 1 / 3 - δ / 2, by linarith⟩
  let f : ℝ → ℝ := fun s => k (s + 1 / 3) - 4 / 3
  have hf : ∀ s ∈ I₂.carrier, -1 ≤ f s ∧ f s ≤ -(δ / 2) := fun s hs => by
    constructor
    · have h := hmono.monotone (show Φ 0 ≤ s + 1 / 3 by
        linarith [show Φ 0 - 1 / 3 ≤ s from hs.1])
      rw [hk] at h
      show -1 ≤ k (s + 1 / 3) - 4 / 3
      linarith
    · have h := hmono.monotone (show s + 1 / 3 ≤ (1 / 3 - δ / 2) + 1 / 3 by
        linarith [show s ≤ 1 / 3 - δ / 2 from hs.2])
      rw [hkend _ le_rfl] at h
      show k (s + 1 / 3) - 4 / 3 ≤ -(δ / 2)
      linarith
  have hfd : ∀ s, 0 < deriv f s := fun s => by
    rw [((hks.differentiable (by simp) _).hasDerivAt.comp_add_const s (1 / 3)
      |>.sub_const (4 / 3)).deriv]
    exact hkd _
  let P : BiInterval := standard.rightPart.pad unitGap 0
  have hP : P.lo = -1 ∧ P.hi = 1 := by
    constructor
    · show -(1 / 3) - (unitGap : ℝ) = -1
      rw [coe_unitGap]
      norm_num
    · show (1 : ℝ) + ((0 : NNReal) : ℝ) = 1
      rw [NNReal.coe_zero, add_zero]
  let gW : BiInterval.WhiteEmb I₂ P :=
    ⟨Interval.Emb.ofFun f ((hks.comp (contDiff_id.add contDiff_const)).sub contDiff_const)
      (fun s _ => (hfd s).ne') fun s hs =>
        ⟨hP.1.trans_le (hf s hs).1, hP.2.symm ▸ (hf s hs).2.trans (by linarith)⟩,
      fun s => (hf s s.2).2.trans_lt (by linarith)⟩
  have hgW : gW.IsPreserving :=
    iff_of_true (fun s t h => strictMono_of_deriv_pos hfd h) rfl
  let σ : (E.alg P).Elements →⋆ₐ[ℂ] (S →L[ℂ] S) := τ.comp (κ.hom standard.rightPart).toStarAlgHom
  have hσ : IsNormalMap fun x => σ x :=
    isNormalMap_comp (φ := fun x => (κ.hom standard.rightPart).toStarAlgHom x)
      (κ.hom standard.rightPart).isNormal hτ
  let γ₁ := compHom σ (E.white gW) (E.white_oriented gW) hgW
  have hγ₁ : IsNormalMap fun x => γ₁ x :=
    isNormalMap_comp (φ := fun x => E.white gW x) (π := fun x => σ x) (E.white_oriented gW).normal
      hσ
  -- its two pieces
  have left₁ : ∀ (J : Interval) (j : Interval.Emb J I₂)
      (g : BiInterval.BlackEmb J standard.leftPart),
      (∀ t, (g.toFun t : ℝ) = (j t : ℝ) + 1 / 3) → ∀ y, γ₁ (B.map j y) = ℓ (D.black g y) := by
    intro J j g hg y
    have hrange : ∀ t : J.carrier, f (j t) ≤ -(1 / 3) := fun t => by
      have h := hmono.monotone (show (j t : ℝ) + 1 / 3 ≤ 1 / 3 by
        rw [← hg]; exact (g.toFun t).2.2)
      have h' := hk (2 / 3)
      rw [hhigh _ (by linarith), show (2 / 3 : ℝ) - 1 / 3 = 1 / 3 by norm_num] at h'
      rw [h'] at h
      show k (_ + 1 / 3) - 4 / 3 ≤ _
      linarith
    let w : Interval.Emb J standard.rightPart.leftPart.oriented :=
      ⟨fun t => ⟨f (j t) + 2 / 3,
        show -(1 / 3 : ℝ) ≤ f (j t) + 2 / 3 by linarith [(hf _ (j t).2).1],
        show f (j t) + 2 / 3 ≤ (1 / 3 : ℝ) by linarith [hrange t]⟩, by
        obtain ⟨F, hF, hFj⟩ := j.exists_extension
        refine ⟨fun t => f (F t) + 2 / 3,
          ((((hks.comp (contDiff_id.add contDiff_const)).sub contDiff_const).comp hF).add
            contDiff_const), fun t => ⟨by
            show f (F t) + 2 / 3 = f (j t) + 2 / 3
            rw [(hFj t).1], ?_⟩⟩
        have h₁ : DifferentiableAt ℝ f (F t) :=
          (((hks.comp (contDiff_id.add contDiff_const)).sub contDiff_const).differentiable
            (by simp)) _
        rw [deriv_add_const]
        show deriv (f ∘ F) t ≠ 0
        rw [deriv_comp _ h₁ (hF.differentiable (by simp) _)]
        exact mul_ne_zero (hfd _).ne' (hFj t).2⟩
    have hΦm : ∀ u ∈ standard.rightPart.leftPart.oriented.carrier,
        0 < Φ (u + 1 / 3) ∧ Φ (u + 1 / 3) ≤ 1 / 3 := fun u hu => by
      obtain ⟨hu₁, hu₂⟩ : -(1 / 3 : ℝ) ≤ u ∧ u ≤ 1 / 3 := hu
      have h₁ := hmΦ.monotone (show (0 : ℝ) ≤ u + 1 / 3 by linarith)
      have h₂ := hmΦ.monotone (show u + 1 / 3 ≤ (2 / 3 : ℝ) by linarith)
      rw [hhigh (2 / 3) (by linarith)] at h₂
      exact ⟨by linarith, by linarith⟩
    let q : BiInterval.BlackEmb standard.rightPart.leftPart.oriented standard.leftPart :=
      ⟨Interval.Emb.ofFun (fun u => Φ (u + 1 / 3))
        (hΦs.comp (contDiff_id.add contDiff_const))
        (fun u _ => by rw [deriv_comp_add_const]; exact (hΦd _).ne')
        fun u hu => ⟨show (-1 : ℝ) ≤ _ by linarith [(hΦm u hu).1], (hΦm u hu).2⟩,
        fun u => (hΦm u u.2).1⟩
    show σ (E.white gW (B.map j y)) = _
    have e₁ : gW.comp j = standard.rightPart.leftUnit.comp w :=
      BiInterval.WhiteEmb.ext (funext fun t => Subtype.ext (by
        show f (j t) = standard.rightPart.leftPart.sign * (f (j t) + 2 / 3) + -(unitGap : ℝ)
        rw [show standard.rightPart.leftPart.sign = (1 : ℝ) from rfl, coe_unitGap]
        ring))
    rw [← E.white_comp gW j y, e₁]
    rw [E.white_comp standard.rightPart.leftUnit w y]
    refine ((congrArg τ (hκl standard.rightPart (B.map w y))).trans
      (hτl q (fun _ => rfl) (B.map w y))).trans ?_
    rw [← D.black_comp q w y]
    refine congrArg (fun e => ℓ (D.black e y)) (BiInterval.BlackEmb.ext (funext fun t =>
      Subtype.ext ?_))
    show Φ (f (j t) + 2 / 3 + 1 / 3) = (g.toFun t : ℝ)
    rw [hg, ← hck ((j t : ℝ) + 1 / 3)]
    refine congrArg Φ ?_
    show k (_ + 1 / 3) - 4 / 3 + 2 / 3 + 1 / 3 = _
    ring
  have right₁ : ∀ (J : Interval) (j : Interval.Emb J I₂)
      (g : BiInterval.WhiteEmb J standard.rightPart),
      (∀ t, (g.toFun t : ℝ) = (j t : ℝ) - 1 / 3) → ∀ y, γ₁ (B.map j y) = r (E.white g y) := by
    intro J j g hg y
    show σ (E.white gW (B.map j y)) = _
    have e₁ : gW.comp j = standard.rightPart.rightIncl.compWhite g :=
      BiInterval.WhiteEmb.ext (funext fun t => Subtype.ext (by
        show f (j t) = (g.toFun t : ℝ)
        rw [hg]
        have h0 : 0 ≤ (j t : ℝ) := by
          linarith [hg t, show -(1 / 3 : ℝ) ≤ (g.toFun t : ℝ) from (g.toFun t).2.1]
        have h := hk ((j t : ℝ) + 2 / 3)
        rw [hhigh _ (by linarith), show (j t : ℝ) + 2 / 3 - 1 / 3 = (j t : ℝ) + 1 / 3 by ring] at h
        show k (_ + 1 / 3) - 4 / 3 = _
        rw [h]
        ring))
    rw [← E.white_comp gW j y, e₁, E.map_white standard.rightPart.rightIncl g y]
    exact (congrArg τ (hκr standard.rightPart (E.white g y))).trans (hτr _)
  -- the left piece and the gluing
  let I₁ : Interval := ⟨K.lo, 0, by linarith⟩
  let g₁ : BiInterval.BlackEmb I₁ standard.leftPart :=
    ⟨Interval.Emb.shift (J := standard.leftPart.toInterval) (1 / 3)
      (show (-1 : ℝ) ≤ K.lo + 1 / 3 by linarith) (show (0 : ℝ) + 1 / 3 ≤ 1 / 3 by norm_num),
      fun t => show (0 : ℝ) < (t : ℝ) + 1 / 3 by linarith [show K.lo ≤ (t : ℝ) from t.2.1]⟩
  have hg₁ : g₁.IsPreserving :=
    iff_of_true (fun s t h => show (s : ℝ) + 1 / 3 < t + 1 / 3 by
      linarith [show (s : ℝ) < t from h]) rfl
  let π₁ := compHom ℓ (D.black g₁) (D.black_oriented g₁) hg₁
  have hπ₁ : IsNormalMap fun x => π₁ x :=
    isNormalMap_comp (φ := fun x => D.black g₁ x) (π := fun x => ℓ x) (D.black_oriented g₁).normal
      hℓ
  let L : Interval := ⟨K.lo, Φ 0 - 1 / 3, by linarith⟩
  let M : Interval := ⟨Φ 0 - 1 / 3, 0, by linarith⟩
  let l : Interval.Emb L I₁ := Interval.Emb.incl le_rfl (show Φ 0 - 1 / 3 ≤ 0 by linarith)
  let m₁ : Interval.Emb M I₁ :=
    Interval.Emb.incl (show K.lo ≤ Φ 0 - 1 / 3 by linarith) (le_refl (0 : ℝ))
  let m₂ : Interval.Emb M I₂ :=
    Interval.Emb.incl le_rfl (show (0 : ℝ) ≤ 1 / 3 - δ / 2 by linarith)
  obtain ⟨γ, hγ, hk₁, hk₂⟩ := hB.exists_glue_right (K := K) (L := L) (M := M) π₁ hπ₁ γ₁
    (show K.lo < Φ 0 - 1 / 3 by linarith) (show Φ 0 - 1 / 3 < 0 by linarith) rfl
    (show (0 : ℝ) ≤ K.hi by linarith) (show K.hi < 1 / 3 - δ / 2 by linarith) rfl rfl rfl rfl
    l (fun _ => rfl) m₁ (fun _ => rfl) m₂ (fun _ => rfl)
    (fun z => by
      refine ((congrArg ℓ (D.black_comp g₁ m₁ z)).symm).trans ?_
      exact (left₁ M m₂ (g₁.comp m₁) (fun _ => rfl) z).symm)
    (fun x y => by
      let P₁ : Interval := ⟨Φ 0 - 1 / 3, 0, by linarith⟩
      let P₂ : Interval := ⟨0, 1 / 3 - δ / 2, by linarith⟩
      let q₁ : BiInterval.BlackEmb P₁ standard.leftPart :=
        ⟨Interval.Emb.shift (J := standard.leftPart.toInterval) (1 / 3)
          (show (-1 : ℝ) ≤ Φ 0 - 1 / 3 + 1 / 3 by linarith)
          (show (0 : ℝ) + 1 / 3 ≤ 1 / 3 by norm_num),
          fun t => show (0 : ℝ) < (t : ℝ) + 1 / 3 by
            linarith [show Φ 0 - 1 / 3 ≤ (t : ℝ) from t.2.1]⟩
      let q₂ : BiInterval.WhiteEmb P₂ standard.rightPart :=
        ⟨Interval.Emb.shift (J := standard.rightPart.toInterval) (-(1 / 3))
          (show -(1 / 3 : ℝ) ≤ 0 + -(1 / 3) by norm_num)
          (show 1 / 3 - δ / 2 + -(1 / 3) ≤ (1 : ℝ) by linarith),
          fun t => show (t : ℝ) + -(1 / 3) < 0 by
            linarith [show (t : ℝ) ≤ 1 / 3 - δ / 2 from t.2.2]⟩
      refine commute_rep_of_pieces hB (Interval.Emb.incl (I := P₁) (J := I₂) le_rfl
          (show (0 : ℝ) ≤ 1 / 3 - δ / 2 by linarith))
        (Interval.Emb.incl (I := P₂) (J := I₂) (show Φ 0 - 1 / 3 ≤ 0 by linarith) le_rfl) ?_ hγ₁
        (fun w => ?_) (fun w => ?_) y
      · rw [Interval.Emb.range_incl, Interval.Emb.range_incl]
        exact Icc_union_Icc_eq_Icc (show Φ 0 - 1 / 3 ≤ 0 by linarith)
          (show (0 : ℝ) ≤ 1 / 3 - δ / 2 by linarith)
      · rw [left₁ P₁ _ q₁ (fun _ => rfl) w]
        show Commute (ℓ (D.black g₁ (B.map l x))) _
        rw [← D.black_comp]
        refine Commute.map (hD.locality_black_black (g₁.comp l) q₁ ?_ x w) ℓ
        refine disjoint_left.2 fun t h h' => ?_
        have hl : (g₁.comp l).toEmb.range ⊆ Icc (K.lo + 1 / 3) (Φ 0) := by
          rintro _ ⟨u, rfl⟩
          obtain ⟨h₁, h₂⟩ : K.lo ≤ (u : ℝ) ∧ (u : ℝ) ≤ Φ 0 - 1 / 3 := u.2
          exact ⟨show _ ≤ (u : ℝ) + 1 / 3 by linarith, show (u : ℝ) + 1 / 3 ≤ _ by linarith⟩
        have hq : q₁.toEmb.range ⊆ Icc (Φ 0) (1 / 3) := by
          rintro _ ⟨u, rfl⟩
          obtain ⟨h₁, h₂⟩ : Φ 0 - 1 / 3 ≤ (u : ℝ) ∧ (u : ℝ) ≤ 0 := u.2
          exact ⟨show _ ≤ (u : ℝ) + 1 / 3 by linarith, show (u : ℝ) + 1 / 3 ≤ _ by linarith⟩
        have h₁ := interior_mono hl h
        have h₂ := interior_mono hq h'
        rw [interior_Icc] at h₁ h₂
        exact lt_asymm h₁.2 h₂.1
      · rw [right₁ P₂ _ q₂ (fun _ => (sub_eq_add_neg _ _).symm) w]
        exact hcomm _ _)
  refine ⟨γ, hγ, fun J j g hg y => ?_, fun J j g hg y => ?_⟩
  · have hj : j.range ⊆ I₁.carrier := by
      rintro _ ⟨t, rfl⟩
      exact ⟨(j t).2.1, by linarith [hg t, show (g.toFun t : ℝ) ≤ 1 / 3 from (g.toFun t).2.2]⟩
    have e : j = (Interval.Emb.incl (I := I₁) (J := K) le_rfl (show (0 : ℝ) ≤ K.hi by linarith)).comp
        (j.corestrict I₁ hj) := Interval.Emb.ext rfl
    rw [e, B.map_comp, hk₁ _ (fun _ => rfl)]
    show ℓ (D.black g₁ (B.map (j.corestrict I₁ hj) y)) = _
    rw [← D.black_comp]
    exact congrArg (fun e => ℓ (D.black e y))
      (BiInterval.BlackEmb.ext (funext fun t => Subtype.ext (hg t).symm))
  · have h0 : ∀ t, 0 ≤ (j t : ℝ) := fun t => by
      linarith [hg t, show -(1 / 3 : ℝ) ≤ (g.toFun t : ℝ) from (g.toFun t).2.1]
    let J₀ : Interval := ⟨0, K.hi, by linarith⟩
    have hj : j.range ⊆ J₀.carrier := by
      rintro _ ⟨t, rfl⟩
      exact ⟨h0 t, (j t).2.2⟩
    let i : Interval.Emb J₀ K := Interval.Emb.incl (show K.lo ≤ 0 by linarith) le_rfl
    let i₂ : Interval.Emb J₀ I₂ :=
      Interval.Emb.incl (show Φ 0 - 1 / 3 ≤ 0 by linarith) (show K.hi ≤ 1 / 3 - δ / 2 by linarith)
    have e : j = i.comp (j.corestrict J₀ hj) := Interval.Emb.ext rfl
    rw [e, B.map_comp, hk₂ J₀ i i₂ (fun _ => rfl) (fun _ => rfl), ← B.map_comp]
    exact right₁ J (i₂.comp (j.corestrict J₀ hj)) g (fun t => hg t) y

end FieldTheoryResults.ConformalNets
