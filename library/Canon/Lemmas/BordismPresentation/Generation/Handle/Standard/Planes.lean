/-
A disc of a surface continued to a plane across its circle.
-/
import Canon.Lemmas.Bordism.DiscHeight
import Canon.Lemmas.Bordism.MorseModels
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.PlanarDomain.PolarDiffeo
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A disc continued to a plane

A standard disc mapped into a surface, with a two-sided collar of its image circle which on the
inner side is the collar of the disc, is the closed unit disc of an embedded plane.

## Main results

* `BordismPresentation.Generation.exists_plane_of_bicollar`: the plane.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric Filter BordismB PlanarDomain
open Manifold (halfLineMk)

noncomputable section

namespace BordismPresentation.Generation

variable {D : BordismB (ClosedOrientedManifold.empty 1) circle} {κ : D.carrier → ℂ}

/-- In a disc model the collar is the inner half of the polar collar of the unit circle. -/
private theorem model_outCollar (h : IsStandardDisc D κ) {t : ℝ} (ht : 0 ≤ t) (y : Circle) :
    κ (D.outCollar (halfLineMk t, y)) = polar 0 1 (-t, y) := by
  have e : κ (D.outCollar (halfLineMk t, y)) =
      ((1 - Real.arctan (Manifold.halfLineCoord (halfLineMk t)) / Real.pi : ℝ) : ℂ) * (y : ℂ) :=
    h.2.2 (halfLineMk t, y)
  rw [e, Manifold.halfLineCoord_mk_of_nonneg ht]
  simp [polar, kappa, Real.arctan_neg, neg_div, sub_eq_add_neg]

/-- The plane shrunk onto the disc of radius `3 / 2`, keeping the closed unit disc. -/
private theorem exists_shrink : ∃ U : EuclideanSpace ℝ (Fin 2) → ℂ,
    IsLocalDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) ∞ U ∧ Injective U ∧ range U = ball 0 (3 / 2) ∧
      (∀ z, ‖U z‖ ≤ 1 ↔ ‖z‖ ≤ 1) ∧ ∀ z, ‖U z‖ = 1 ↔ ‖z‖ = 1 := by
  let L := Complex.orthonormalBasisOneI.repr.symm
  let c : ℝ := 2 / Real.sqrt 5
  have hc : 0 < c := div_pos two_pos (Real.sqrt_pos.2 (by norm_num))
  have hc2 : c ^ 2 = 4 / 5 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hr : (0 : ℝ) < 3 / 2 := by norm_num
  let B := OpenPartialHomeomorph.univBall (0 : ℂ) (3 / 2)
  let A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
    L.toContinuousLinearEquiv.trans
      (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne') : ℂ ≃L[ℝ] ℂ)
  have hA : ∀ z, ‖A z‖ = c * ‖z‖ := fun z => by
    show ‖c • L z‖ = _
    rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg hc.le]
  have hs : ∀ z, 0 < Real.sqrt (1 + ‖A z‖ ^ 2) := fun z => Real.sqrt_pos.2 (by positivity)
  have hn : ∀ z, ‖B (A z)‖ = 3 / 2 * (‖A z‖ / Real.sqrt (1 + ‖A z‖ ^ 2)) := fun z => by
    simp only [B, OpenPartialHomeomorph.univBall, dif_pos hr]
    simp [OpenPartialHomeomorph.univUnitBall, OpenPartialHomeomorph.unitBallBall,
      abs_of_nonneg (hs z).le, div_eq_inv_mul]
  refine ⟨B ∘ A, fun z => ?_, ?_, ?_, fun z => ?_, fun z => ?_⟩
  · exact (A.toDiffeomorph.isLocalDiffeomorph z).comp _ _
      ((Manifold.partialDiffeomorphUnivBall (0 : ℂ) hr).isLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
        (by simp [Manifold.partialDiffeomorphUnivBall]))
  · exact fun z w h => A.injective (B.injOn (by simp [B]) (by simp [B]) h)
  · rw [range_comp, A.surjective.range_eq, ← OpenPartialHomeomorph.univBall_source (0 : ℂ) (3 / 2),
      B.image_source_eq_target, OpenPartialHomeomorph.univBall_target _ hr]
  · show ‖B (A z)‖ ≤ 1 ↔ _
    rw [hn, hA, ← mul_div_assoc, div_le_one (by rw [← hA]; exact hs z),
      Real.le_sqrt (by positivity) (by positivity), mul_pow, mul_pow, hc2]
    constructor <;> intro h <;> nlinarith [norm_nonneg z]
  · show ‖B (A z)‖ = 1 ↔ _
    rw [hn, hA, ← mul_div_assoc, div_eq_one_iff_eq (by rw [← hA]; exact (hs z).ne'),
      eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow, mul_pow, hc2]
    constructor <;> intro h <;> nlinarith [norm_nonneg z]

/-- **A disc continued to a plane.**  A standard disc has a parametrisation `ψ` by the closed unit
disc, the circle going to the rim, with this property: whenever `F` maps the disc into a space
`X` and `β` is a two-sided collar
of the image circle whose inner half is the image of the collar of the disc, some embedded plane is
`F ∘ ψ` on the closed unit disc and lies in the image of the disc and in the outer half of the
collar. -/
theorem exists_plane_of_bicollar (h : IsStandardDisc D κ) :
    ∃ ψ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ D.carrier,
      (∀ z : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (∃ y, ψ z = D.outCollar (halfLineMk 0, y)) ↔ ‖(z : EuclideanSpace ℝ (Fin 2))‖ = 1) ∧
      ∀ {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] (F : D.carrier → X)
        (β : ℝ × Circle → X), Injective F →
        (∀ x, x ∉ D.outCollar '' {p | p.1.1 0 = 0} → IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ F x) →
        IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞ β → Injective β →
        (∀ t, 0 ≤ t → ∀ y, β (-t, y) = F (D.outCollar (halfLineMk t, y))) →
        (∀ s, 0 < s → ∀ y, β (s, y) ∉ range F) →
        ∃ d : EuclideanSpace ℝ (Fin 2) → X,
          IsLocalDiffeomorph (𝓡 2) (𝓡∂ 2) ∞ d ∧ Injective d ∧
            (∀ z : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, d z = F (ψ z)) ∧
            ∀ z, d z ∈ range F ∨ ∃ s y, 0 < s ∧ d z = β (s, y) := by
  classical
  obtain ⟨U, hU, hUi, hUr, hUle, hUeq⟩ := exists_shrink
  have hU32 : ∀ z, ‖U z‖ < 3 / 2 := fun z => mem_ball_zero_iff.1 (hUr ▸ mem_range_self z)
  have hκ : ∀ x, ‖κ x‖ ≤ 1 := norm_le_one_of_isStandardDisc h
  have : Nonempty D.carrier := ⟨D.outCollar (halfLineMk 0, (1 : Circle))⟩
  have hinv : ∀ w : ℂ, ‖w‖ ≤ 1 → κ (invFun κ w) = w := fun w hw =>
    invFun_eq (by
      show w ∈ range κ
      rw [h.2.1]
      exact mem_closedBall_zero_iff.2 hw)
  let φ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → closedBall (0 : ℂ) 1 := fun z =>
    ⟨U z, mem_closedBall_zero_iff.2 ((hUle _).2 (mem_closedBall_zero_iff.1 z.2))⟩
  have hφ : Bijective φ := by
    refine ⟨fun z z' e => Subtype.ext (hUi (congrArg Subtype.val e :)), fun w => ?_⟩
    have hw := mem_closedBall_zero_iff.1 w.2
    obtain ⟨z, hz⟩ : (w : ℂ) ∈ range U := hUr ▸ mem_ball_zero_iff.2 (by linarith)
    exact ⟨⟨z, mem_closedBall_zero_iff.2 ((hUle z).1 (hz ▸ hw))⟩, Subtype.ext hz⟩
  have hφc : Continuous φ := (hU.contMDiff.continuous.comp continuous_subtype_val).subtype_mk _
  let κ' : D.carrier → closedBall (0 : ℂ) 1 := fun x => ⟨κ x, mem_closedBall_zero_iff.2 (hκ x)⟩
  have hκ' : Bijective κ' := ⟨fun x x' e => h.1.1 (congrArg Subtype.val e :), fun w =>
    ⟨invFun κ w, Subtype.ext (hinv w (mem_closedBall_zero_iff.1 w.2))⟩⟩
  have hκc : Continuous κ' := h.1.2.1.continuous.subtype_mk _
  let ψ := (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφ) hφc).trans
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective κ' hκ') hκc).symm
  refine ⟨ψ, fun z => ?_, fun {X} _ _ F β hF hFl hβ hβi hagree hsep => ?_⟩
  · have hψ : κ (ψ z) = U z := congrArg Subtype.val
      ((Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective κ' hκ') hκc).apply_symm_apply
        (φ z))
    rw [← hUeq, ← hψ, norm_eq_one_iff_of_isStandardDisc h]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨_, Manifold.halfLineCoord_mk_of_nonneg le_rfl, hy.symm⟩
    · rintro ⟨⟨t, y⟩, ht, e⟩
      have : t = halfLineMk 0 :=
        (Manifold.halfLineMk_coord t).symm.trans (congrArg halfLineMk ht)
      exact ⟨y, by rw [← e, this]⟩
  let G : ℂ → X := fun w => if ‖w‖ ≤ 1 then F (invFun κ w) else β (polarInv 0 1 w)
  have hGo : ∀ w : ℂ, ¬‖w‖ ≤ 1 → ‖w‖ < 3 / 2 →
      G w = β (polarInv 0 1 w) ∧ 0 < (polarInv 0 1 w).1 := fun w h1 h2 => by
    refine ⟨if_neg h1, ?_⟩
    show 0 < kappaInv (‖w - 0‖ / 1)
    rw [sub_zero, div_one]
    exact kappaInv_pos (not_le.1 h1) h2
  have hGann : ∀ w : ℂ, 1 / 2 < ‖w‖ → ‖w‖ < 3 / 2 → G w = β (polarInv 0 1 w) := fun w h1 h2 => by
    by_cases hw : ‖w‖ ≤ 1
    · show (if ‖w‖ ≤ 1 then F (invFun κ w) else β (polarInv 0 1 w)) = _
      rw [if_pos hw]
      have hp := polar_polarInv (0 : ℂ) one_pos (z := w) (by simpa using h1) (by simpa using h2)
      have hs : (polarInv 0 1 w).1 ≤ 0 := by
        rw [← kappa_le_one_iff]
        show kappa (kappaInv (‖w - 0‖ / 1)) ≤ 1
        rw [sub_zero, div_one, kappa_kappaInv h1 h2]
        exact hw
      generalize polarInv 0 1 w = q at hp hs ⊢
      obtain ⟨t, y⟩ := q
      have := hagree (-t) (neg_nonneg.2 hs) y
      rw [neg_neg] at this
      rw [this]
      refine congrArg F (h.1.1 ?_)
      rw [hinv w hw, model_outCollar h (neg_nonneg.2 hs), neg_neg, hp]
    · exact if_neg hw
  have hGl : ∀ w : ℂ, ‖w‖ < 3 / 2 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ G w := fun w hw => by
    by_cases hlt : ‖w‖ < 1
    · set x := invFun κ w with hxdef
      have hx : κ x = w := hinv w hlt.le
      have hl := h.1.isLocalDiffeomorphAt isOpen_ball
        (ball_subset_closedBall.trans h.2.1.ge) (x := x) (mem_ball_zero_iff.2 (hx ▸ hlt))
      have hbd : x ∉ D.outCollar '' {p | p.1.1 0 = 0} := fun hb =>
        hlt.ne (by rw [← hx]; exact (norm_eq_one_iff_of_isStandardDisc h x).2 hb)
      have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (F ∘ hl.localInverse) w := by
        rw [← hx]
        refine hl.localInverse_isLocalDiffeomorphAt.comp _ _ ?_
        rw [hl.localInverse_left_inv hl.localInverse_mem_target]
        exact hFl x hbd
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h1 ?_
      have he : ∀ᶠ v in 𝓝 (κ x), κ (hl.localInverse v) = v := hl.localInverse_eventuallyEq_right
      rw [hx] at he
      filter_upwards [he, isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hlt)] with v hv hv1
      have hv1' : ‖v‖ ≤ 1 := (mem_ball_zero_iff.1 hv1).le
      show F (hl.localInverse v) = if ‖v‖ ≤ 1 then F (invFun κ v) else β (polarInv 0 1 v)
      rw [if_pos hv1']
      exact congrArg F (h.1.1 (hv.trans (hinv v hv1').symm))
    · have hmem : w ∈ {z : ℂ | (1 : ℝ) / 2 < ‖z - 0‖ ∧ ‖z - 0‖ < 3 * 1 / 2} :=
        ⟨by rw [sub_zero]; linarith [not_lt.1 hlt], by rw [sub_zero]; linarith⟩
      have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (β ∘ polarInv 0 1) w :=
        ((polarPartialDiffeomorph (0 : ℂ) one_pos).symm.isLocalDiffeomorphAt _ _ _ hmem).comp _ _
          (hβ _)
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h1 ?_
      filter_upwards [(isOpen_polarAnnulus (0 : ℂ) 1).mem_nhds hmem] with v hv
      exact (hGann v (by simpa using hv.1) (by simpa using hv.2)).symm
  have hGin : ∀ w : ℂ, ‖w‖ ≤ 1 → G w = F (invFun κ w) := fun w hw => if_pos hw
  have hGi : ∀ w w' : ℂ, ‖w‖ < 3 / 2 → ‖w'‖ < 3 / 2 → G w = G w' → w = w' := by
    intro w w' hw hw' he
    by_cases h1 : ‖w‖ ≤ 1 <;> by_cases h2 : ‖w'‖ ≤ 1
    · rw [hGin w h1, hGin w' h2] at he
      rw [← hinv w h1, hF he, hinv w' h2]
    · obtain ⟨e, hpos⟩ := hGo w' h2 hw'
      rw [hGin w h1, e] at he
      exact absurd ⟨_, he⟩ (hsep _ hpos (polarInv 0 1 w').2)
    · obtain ⟨e, hpos⟩ := hGo w h1 hw
      rw [hGin w' h2, e] at he
      exact absurd ⟨_, he.symm⟩ (hsep _ hpos (polarInv 0 1 w).2)
    · rw [(hGo w h1 hw).1, (hGo w' h2 hw').1] at he
      rw [← polar_polarInv (0 : ℂ) one_pos (z := w) (by simp; linarith) (by simp; linarith),
        hβi he, polar_polarInv (0 : ℂ) one_pos (z := w') (by simp; linarith) (by simp; linarith)]
  refine ⟨G ∘ U, fun z => (hU z).comp _ _ (hGl _ (hU32 z)),
    fun z z' e => hUi (hGi _ _ (hU32 z) (hU32 z') e), fun z => ?_, fun z => ?_⟩
  · have hψ : κ (ψ z) = U z := congrArg Subtype.val
      ((Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective κ' hκ') hκc).apply_symm_apply
        (φ z))
    show G (U z) = _
    rw [hGin _ (hψ ▸ hκ (ψ z))]
    exact congrArg F (h.1.1 ((hinv _ (hψ ▸ hκ (ψ z))).trans hψ.symm))
  · by_cases hz : ‖U z‖ ≤ 1
    · exact .inl ⟨_, (hGin _ hz).symm⟩
    · obtain ⟨e, hpos⟩ := hGo _ hz (hU32 z)
      exact .inr ⟨_, _, hpos, e⟩

end BordismPresentation.Generation
