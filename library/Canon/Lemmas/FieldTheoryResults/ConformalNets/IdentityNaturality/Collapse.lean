/-
Collapses of the gap of a fusion with an identity defect.
-/
import Canon.Lemmas.ConformalNet.Dual.IdentitySectorInvertible
import Canon.Lemmas.ConformalNet.Dual.TriangleCoordinate
import Canon.Lemmas.ConformalNet.IdentitySectorUnique

/-!
# Collapses of the gap of a fusion with an identity defect

A circle of the vacuum glued to a sector along the black arc `[1/3, 5/3]` is that sector once a
diffeomorphism carries the rest of the circle onto the gluing interval. Above, the diffeomorphism
reads as one collapse of the gap, below as another. Any two collapses that are translations near
the ends differ by a diffeomorphism of the standard interval moving only the inside of a white
segment, hence by an inner automorphism of the algebra of a defect.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsGapCollapse`: collapses that are translations near the ends.
* `FieldTheoryResults.ConformalNets.HasInnerCollapses`: any two of them differ by an inner automorphism.

## Main results

* `FieldTheoryResults.ConformalNets.exists_circleDiffeo_of_arc`: a diffeomorphism of the circle from one of
  an arc.
* `FieldTheoryResults.ConformalNets.exists_gluing_collapses`: the diffeomorphism with its two collapses.
* `FieldTheoryResults.ConformalNets.hasInnerCollapses_of`: two collapses differ by an inner
  automorphism.
-/

open Set VonNeumannAlgebra ConformalNet
open scoped ContDiff Topology NNReal

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open BiInterval (standard)

/-- An increasing diffeomorphism of the line that turns with the circle near `a` agrees on
`[a, a + 4]` with a diffeomorphism of the circle. -/
theorem exists_circleDiffeo_of_arc {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hd : ∀ x, 0 < deriv g x)
    {a η : ℝ} (hη : 0 < η) (hper : ∀ x, |x - a| < η → g (x + 4) = g x + 4) :
    ∃ G, IsCircleDiffeo G ∧ ∀ x ∈ Icc a (a + 4), G x = g x := by
  let G : ℝ → ℝ := fun x =>
    g (x - 4 * (⌊(x - a) / 4⌋ : ℤ)) + 4 * (⌊(x - a) / 4⌋ : ℤ)
  have hwin : ∀ x (k : ℤ), a ≤ x - 4 * (k : ℝ) → x - 4 * (k : ℝ) < a + 4 →
      G x = g (x - 4 * (k : ℝ)) + 4 * (k : ℝ) := fun x k h₁ h₂ => by
    have e : ⌊(x - a) / 4⌋ = k := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
    simp only [G, e]
  have hev : ∀ x, ∃ k : ℤ, G =ᶠ[𝓝 x] fun y => g (y - 4 * (k : ℝ)) + 4 * (k : ℝ) := fun x => by
    refine ⟨⌊(x - a) / 4⌋, ?_⟩
    have f₁ := Int.floor_le ((x - a) / 4)
    have f₂ := Int.lt_floor_add_one ((x - a) / 4)
    generalize ⌊(x - a) / 4⌋ = n at f₁ f₂ ⊢
    filter_upwards [eventually_gt_nhds (show x - min η 1 < x by linarith [lt_min hη one_pos]),
      eventually_lt_nhds (show x < a + 4 + 4 * (n : ℝ) by linarith)] with y hy hy'
    rcases le_or_gt a (y - 4 * (n : ℝ)) with h | h
    · exact hwin y n h (by linarith)
    · have hk : y - 4 * ((n - 1 : ℤ) : ℝ) = y - 4 * (n : ℝ) + 4 := by push_cast; ring
      rw [hwin y (n - 1) (by rw [hk]; linarith [min_le_right η 1])
          (by rw [hk]; linarith), hk,
        hper _ (abs_lt.2 ⟨by linarith [min_le_left η 1], by linarith⟩)]
      push_cast
      ring
  refine ⟨G, ⟨contDiff_iff_contDiffAt.2 fun x => ?_, fun x => ?_, fun x => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨k, hk⟩ := hev x
    exact ((hg.comp (contDiff_id.sub contDiff_const)).add
      contDiff_const).contDiffAt.congr_of_eventuallyEq hk
  · obtain ⟨k, hk⟩ := hev x
    rw [hk.deriv_eq, deriv_add_const, deriv_comp_sub_const]
    exact hd _
  · simp only [G, show (x + 4 - a) / 4 = (x - a) / 4 + 1 by ring, Int.floor_add_one]
    push_cast
    rw [show x + 4 - 4 * ((⌊(x - a) / 4⌋ : ℝ) + 1) = x - 4 * (⌊(x - a) / 4⌋ : ℝ) by ring]
    ring
  · rcases hx.2.lt_or_eq with h | rfl
    · have e := hwin x 0 (by push_cast; linarith [hx.1]) (by push_cast; linarith)
      simpa using e
    · rw [hwin (a + 4) 1 (by push_cast; linarith) (by push_cast; linarith)]
      push_cast
      rw [show a + 4 - 4 * 1 = a by ring, hper a (by simpa using hη)]
      ring

/-- A collapse of the white segment of length `2/3` that is a translation near both ends. -/
def IsGapCollapse (c : ℝ → ℝ) : Prop :=
  IsPadCollapse unitGap 0 c ∧
    ∃ η > (0 : ℝ), (∀ y < -(5 / 3) + η, c y = y + 2 / 3) ∧ ∀ y > -η, c y = y

/-- The collapse of a left collapse is one. -/
theorem isGapCollapse_of_isLeftCollapse {Φ : ℝ → ℝ} (hΦ : Sector.IsLeftCollapse Φ) :
    IsGapCollapse fun y => Φ (y + 1 / 3) := by
  refine ⟨isPadCollapse_of_isLeftCollapse hΦ, ?_⟩
  obtain ⟨-, -, ε, hε, hlo, hhi⟩ := hΦ
  refine ⟨ε, hε, fun y hy => ?_, fun y hy => ?_⟩
  · show Φ (y + 1 / 3) = _
    rw [hlo _ (by linarith)]
    ring
  · show Φ (y + 1 / 3) = _
    rw [hhi _ (by linarith)]
    ring

/-- **The gluing diffeomorphism.** It carries the black arc affinely, and the rest of the circle
from the gluing interval so that it reads as a collapse above and as one below. -/
theorem exists_gluing_collapses : ∃ Φ c d : ℝ → ℝ, IsCircleDiffeo Φ ∧ IsGapCollapse c ∧
    IsGapCollapse d ∧ (∀ y, -(2 / 3) ≤ y → c y = y) ∧ (∀ y, -(2 / 3) ≤ y → d y = y) ∧
      (∀ t ∈ Icc (1 : ℝ) 3, Φ t = (2 * t - 1) / 3) ∧
        (∀ x ∈ Icc (-1 : ℝ) (1 / 3), Φ (3 / 2 * (c (x - 2 / 3) + 1)) = x) ∧
          ∀ x ∈ Icc (-(7 / 3) : ℝ) (-1), Φ (3 / 2 * (-1 - d (-x - 8 / 3))) = x := by
  obtain ⟨Ψ, hΨs, hΨd, ε, hε, hlo, hhi⟩ := Sector.exists_isLeftCollapse
  have hmono : StrictMono Ψ := strictMono_of_deriv_pos hΨd
  let c : ℝ → ℝ := fun y => Ψ (y + 1) - 2 / 3
  let d : ℝ → ℝ := fun y => -1 - Ψ (-y - 4 / 3)
  have hc₁ : ∀ y < -(5 / 3) + ε, c y = y + 2 / 3 := fun y hy => by
    show Ψ (y + 1) - 2 / 3 = _
    rw [hlo _ (by linarith)]
    ring
  have hc₂ : ∀ y > -(2 / 3) - ε, c y = y := fun y hy => by
    show Ψ (y + 1) - 2 / 3 = _
    rw [hhi _ (by linarith)]
    ring
  have hd₁ : ∀ y < -(5 / 3) + ε, d y = y + 2 / 3 := fun y hy => by
    show -1 - Ψ (-y - 4 / 3) = _
    rw [hhi _ (by linarith)]
    ring
  have hd₂ : ∀ y > -(2 / 3) - ε, d y = y := fun y hy => by
    show -1 - Ψ (-y - 4 / 3) = _
    rw [hlo _ (by linarith)]
    ring
  have hgap : ∀ e : ℝ → ℝ, ContDiff ℝ ∞ e → (∀ y, 0 < deriv e y) →
      (∀ y < -(5 / 3) + ε, e y = y + 2 / 3) → (∀ y > -(2 / 3) - ε, e y = y) →
        IsGapCollapse e := fun e he he' h₁ h₂ =>
    ⟨⟨he, he', ⟨2 / 3, by norm_num, fun x hx => h₂ x (by linarith [(abs_lt.1 hx).1])⟩,
      fun x hx => by
        rw [coe_unitGap] at hx ⊢
        exact h₁ x (by linarith),
      fun x hx => by
        rw [NNReal.coe_zero] at hx ⊢
        rw [h₂ x (by linarith), sub_zero]⟩,
      ε, hε, h₁, fun y hy => h₂ y (by linarith)⟩
  have hcgap : IsGapCollapse c := by
    refine hgap c ((hΨs.comp (contDiff_id.add contDiff_const)).sub contDiff_const) (fun y => ?_)
      hc₁ hc₂
    show 0 < deriv (fun y => Ψ (y + 1) - 2 / 3) y
    rw [deriv_sub_const, deriv_comp_add_const]
    exact hΨd _
  have hdgap : IsGapCollapse d := by
    refine hgap d (contDiff_const.sub (hΨs.comp (contDiff_id.neg.sub contDiff_const))) (fun y => ?_)
      hd₁ hd₂
    have e : HasDerivAt (fun y : ℝ => -y - 4 / 3) (-1) y :=
      ((hasDerivAt_id y).neg).sub_const (4 / 3)
    have e' := ((((hΨs.differentiable (by simp)) (-y - 4 / 3)).hasDerivAt.comp y e).const_sub
      (-1 : ℝ))
    rw [show deriv d y = _ from e'.deriv]
    linarith [hΨd (-y - 4 / 3)]
  let h : ℝ → ℝ := fun x => Ψ (Ψ (x + 4 / 3) - 2 / 3) + 1 / 3
  have hleft : ∀ x, x < -2 + ε → h x = x + 5 / 3 := fun x hx => by
    show Ψ (Ψ (x + 4 / 3) - 2 / 3) + 1 / 3 = _
    rw [hlo (x + 4 / 3) (by linarith), hlo _ (by linarith)]
    ring
  have hright : ∀ x, -1 ≤ x → h x = c (x - 2 / 3) + 1 := fun x hx => by
    show Ψ (Ψ (x + 4 / 3) - 2 / 3) + 1 / 3 = Ψ (x - 2 / 3 + 1) - 2 / 3 + 1
    rw [hhi (x + 4 / 3) (by linarith), show x + 4 / 3 - 1 / 3 - 2 / 3 = x - 2 / 3 + 1 by ring]
    ring
  have hbelow : ∀ x, x ≤ -1 → h x = -1 - d (-x - 8 / 3) := fun x hx => by
    have hv : Ψ (x + 4 / 3) ≤ 0 := by
      have h₀ := hmono.monotone (show x + 4 / 3 ≤ 1 / 3 by linarith)
      rw [hhi (1 / 3) (by linarith)] at h₀
      linarith
    show Ψ (Ψ (x + 4 / 3) - 2 / 3) + 1 / 3 = -1 - (-1 - Ψ (-(-x - 8 / 3) - 4 / 3))
    rw [hlo _ (by linarith), show -(-x - 8 / 3) - 4 / 3 = x + 4 / 3 by ring]
    ring
  have hfar : ∀ x, 0 ≤ x → h x = x + 1 / 3 := fun x hx => by
    rw [hright x (by linarith), hc₂ _ (by linarith)]
    ring
  have hs : ContDiff ℝ ∞ fun x => 3 / 2 * h x := contDiff_const.mul
    ((hΨs.comp ((hΨs.comp (contDiff_id.add contDiff_const)).sub contDiff_const)).add
      contDiff_const)
  have hd' : ∀ x, 0 < deriv (fun x => 3 / 2 * h x) x := fun x => by
    have e := ((((hΨs.differentiable (by simp)) (x + 4 / 3)).hasDerivAt.comp_add_const x (4 / 3)
      ).sub_const (2 / 3))
    have e' := (((hΨs.differentiable (by simp)) (Ψ (x + 4 / 3) - 2 / 3)).hasDerivAt.comp x e
      ).add_const (1 / 3)
    rw [deriv_const_mul_field, show deriv h x = _ from e'.deriv]
    exact mul_pos (by norm_num) (mul_pos (hΨd _) (hΨd _))
  obtain ⟨G, hG, hGeq⟩ := exists_circleDiffeo_of_arc hs hd' (a := -(7 / 3)) (η := 1 / 3)
    (by norm_num) fun x hx => by
      obtain ⟨h₁, h₂⟩ := abs_lt.1 hx
      show 3 / 2 * h (x + 4) = 3 / 2 * h x + 4
      rw [hfar (x + 4) (by linarith), hleft x (by linarith)]
      ring
  obtain ⟨Φ, hΦ, hl, -⟩ := hG.exists_inverse
  refine ⟨Φ, c, d, hΦ, hcgap, hdgap, fun y hy => hc₂ y (by linarith),
    fun y hy => hd₂ y (by linarith), fun t ht => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have e := hGeq ((2 * t - 1) / 3) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp only [hfar _ (show 0 ≤ (2 * t - 1) / 3 by linarith [ht.1]),
      show 3 / 2 * ((2 * t - 1) / 3 + 1 / 3) = t by ring] at e
    nth_rewrite 1 [← e]
    exact hl _
  · have e := hGeq x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simp only [hright x hx.1] at e
    rw [← e]
    exact hl _
  · have e := hGeq x ⟨hx.1, by linarith [hx.2]⟩
    simp only [hbelow x hx.2] at e
    rw [← e]
    exact hl _

variable {A B : Net} {D : BicolouredNet A B}

/-- Any two gap collapses act on the algebra of the standard interval with an inner
difference. -/
def HasInnerCollapses (D : BicolouredNet A B) : Prop :=
  ∀ {c d : ℝ → ℝ} (hc : IsGapCollapse c) (hd : IsGapCollapse d),
    ∃ u ∈ unitary (D.alg standard).Elements,
      ∀ z, D.map hd.1.standardEmb z * u = u * D.map hc.1.standardEmb z

/-- **Two collapses differ by an inner automorphism** as soon as white intervals are local and
strongly additive. -/
theorem hasInnerCollapses_of (hA : A.IsConformal)
    (hloc : ∀ {I J : BiInterval} {K : Interval} (f : BiInterval.Emb I J)
      (g : BiInterval.WhiteEmb K J), Disjoint (interior f.toEmb.range) (interior g.toEmb.range) →
        ∀ x y, D.map f x * D.white g y = D.white g y * D.map f x)
    (hadd : ∀ {I K : BiInterval} {L : Interval} (f : BiInterval.Emb I K)
      (g : BiInterval.WhiteEmb L K), f.toEmb.range ∪ g.toEmb.range = K.toInterval.carrier →
        (D.alg K).alg.IsGeneratedBy
          (Set.range (fun x => (D.map f x).1) ∪ Set.range fun y => (D.white g y).1)) :
    HasInnerCollapses D := by
  intro c d hc hd
  obtain ⟨k, hks, hkd, hkc, hck⟩ := hc.1.exists_inverse
  obtain ⟨hcp, ηc, hηc, hc₁, hc₂⟩ := hc
  obtain ⟨hdp, ηd, hηd, hd₁, hd₂⟩ := hd
  let G : ℝ → ℝ := fun t => d (k t)
  let δ : ℝ := min (min ηc ηd) (1 / 3)
  have hδ : 0 < δ := lt_min (lt_min hηc hηd) (by norm_num)
  have hδc : δ ≤ ηc := (min_le_left _ _).trans (min_le_left _ _)
  have hδd : δ ≤ ηd := (min_le_left _ _).trans (min_le_right _ _)
  have hG : ContDiff ℝ ∞ G := hdp.contDiff.comp hks
  have hGd : ∀ x, 0 < deriv G x := fun x => by
    show 0 < deriv (d ∘ k) x
    rw [deriv_comp x (hdp.contDiff.differentiable (by simp) _) (hks.differentiable (by simp) _)]
    exact mul_pos (hdp.deriv_pos _) (hkd _)
  have hfix₁ : ∀ t, t < -1 + δ → G t = t := fun t ht => by
    have e := hkc (t - 2 / 3)
    rw [hc₁ _ (by linarith), sub_add_cancel] at e
    show d (k t) = t
    rw [e, hd₁ _ (by linarith)]
    ring
  have hfix₂ : ∀ t, -δ < t → G t = t := fun t ht => by
    have e := hkc t
    rw [hc₂ _ (by linarith)] at e
    show d (k t) = t
    rw [e, hd₂ _ (by linarith)]
  obtain ⟨hmem, -⟩ := Sector.mapsTo_and_range_ofFun (I := standard.toInterval) hG hGd
    (hfix₁ _ (show (-1 : ℝ) < -1 + δ by linarith)) (hfix₂ _ (show -δ < (1 : ℝ) by linarith))
  let f : BiInterval.Emb standard standard :=
    ⟨Interval.Emb.ofFun G hG (fun x _ => (hGd x).ne') hmem, δ, hδ,
      fun x hx => hfix₂ _ (abs_lt.1 hx).1⟩
  have hf : f.comp hcp.standardEmb = hdp.standardEmb :=
    BiInterval.Emb.ext (funext fun t => Subtype.ext (congrArg d (hkc t)))
  obtain ⟨m, hm, hm'⟩ : ∃ m, -δ < m ∧ m < 0 := exists_between (neg_neg_iff_pos.2 hδ)
  have hδ₁ : δ ≤ 1 / 3 := min_le_right _ _
  have hlt : standard.lo < m := show (-1 : ℝ) < m by linarith
  set K : Interval := standard.toInterval.initial hlt
  obtain ⟨hmemK, hrange⟩ := Sector.mapsTo_and_range_ofFun (I := K) hG hGd
    (hfix₁ _ (show (-1 : ℝ) < -1 + δ by linarith)) (hfix₂ m hm)
  let g : Interval.Emb K K := Interval.Emb.ofFun G hG (fun x _ => (hGd x).ne') hmemK
  have hgfix : ∃ ε > (0 : ℝ), ∀ x : K.carrier,
      (x : ℝ) < K.lo + ε ∨ K.hi - ε < (x : ℝ) → g x = x := by
    refine ⟨min (m + δ) δ, lt_min (by linarith) hδ, fun x hx => Subtype.ext ?_⟩
    rcases hx with h | h
    · replace h : (x : ℝ) < -1 + min (m + δ) δ := h
      exact hfix₁ _ (by linarith [min_le_right (m + δ) δ])
    · replace h : m - min (m + δ) δ < (x : ℝ) := h
      exact hfix₂ _ (by linarith [min_le_left (m + δ) δ])
  let J : BiInterval := ⟨⟨m, 1, hm'.trans one_pos⟩, hm', one_pos, true⟩
  let j : BiInterval.Emb J standard := BiInterval.Emb.incl (I := J) (J := standard) hlt.le le_rfl
  have hj : j.toEmb.range = Icc m 1 := Subtype.range_coe
  have hw : (standard.initialWhite hlt hm').toEmb.range = Icc (-1 : ℝ) m := Subtype.range_coe
  obtain ⟨u, hu, hfu⟩ := hA.toSatisfiesAxioms.exists_unitary_mul_eq g hrange hgfix
    (D.white_oriented (standard.initialWhite hlt hm'))
    (iff_of_true (fun _ _ h => h) rfl) (D.map_oriented f) rfl (fun a => by
      rw [← D.map_white, ← D.white_comp]
      exact congrArg (fun e => D.white e a) (BiInterval.WhiteEmb.ext (funext fun _ =>
        Subtype.ext rfl)))
    (S := Set.range (D.map j))
    (by
      rintro _ ⟨y, rfl⟩
      rw [← D.map_comp]
      exact congrArg (fun e => D.map e y) (BiInterval.Emb.ext (funext fun t => Subtype.ext
        (hfix₂ _ (hm.trans_le t.2.1)))))
    (by
      rintro _ ⟨y, rfl⟩ a
      refine hloc j _ ?_ y a
      rw [hj, hw, interior_Icc, interior_Icc]
      exact Set.disjoint_left.2 fun _ h h' => lt_asymm h.1 h'.2)
    (by
      rw [← Set.range_comp, union_comm]
      exact hadd j _ (by
        rw [hj, hw, union_comm]
        exact Icc_union_Icc_eq_Icc (by linarith) (by linarith)))
  refine ⟨u, hu, fun z => ?_⟩
  rw [← hf, D.map_comp]
  exact hfu _

end FieldTheoryResults.ConformalNets
