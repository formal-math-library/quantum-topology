/-
The unitary that moves a collapse from one defect of a fusion to the other.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionOperators
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionTriangleMiddle

/-!
# Moving a collapse across the junction of a fusion

Three defects `D`, the identity of the middle net and `E` act on a fusion of `D` and `E` either
with the gap collapsed inside `D` or with it collapsed inside `E`. Inner covariance on an interval
across the junction implements the diffeomorphism between the two, so one unitary from the
algebras of the two parts carries the one action to the other.

## Main results

* `FieldTheoryResults.ConformalNets.gapUnitary_spec`: any implementer of the shift moves the three parts.
* `FieldTheoryResults.ConformalNets.exists_gapUnitary`: the unitary.
-/

open Set VonNeumannAlgebra ConformalNet
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval (standard)

variable {A B C : Net} {D : BicolouredNet A B} {E E₁ : BicolouredNet B C} {S : Type}
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S]
  {ℓ : (D.alg standard.leftPart).Elements →⋆ₐ[ℂ] (S →L[ℂ] S)}
  {r : (E.alg standard.rightPart).Elements →⋆ₐ[ℂ] (S →L[ℂ] S)} {Φ Ψ : ℝ → ℝ}

/-- An implementer of the shift, acting through the middle interval, moves the three parts. -/
theorem gapUnitary_spec (hB : B.IsConformal) (hD : D.IsDefect) (hE : E.IsDefect)
    (hℓ : IsNormalMap fun x => ℓ x) (hr : IsNormalMap fun z => r z)
    (hcomm : ∀ x z, Commute (ℓ x) (r z)) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 12)
    (hΦ : Sector.IsRightCollapse Φ) (hΦlo : ∀ s, s ≤ -(1 / 3) + 2 * δ → Φ s = s + 1 / 3)
    (hΦhi : ∀ s, 2 / 3 - 2 * δ ≤ s → Φ s = s - 1 / 3)
    (hΨlo : ∀ s, s ≤ -(2 / 3) + 2 * δ → Ψ s = s + 1 / 3)
    (hΨhi : ∀ s, 1 / 3 - 2 * δ ≤ s → Ψ s = s - 1 / 3) (hΦ₀ : δ < Φ 0) {θ : ℝ → ℝ}
    (hθd : ∀ s, 0 < deriv θ s) (hθ : ∀ t, θ (Φ t - 1 / 3) = Ψ (t - 2 / 3) + 1 / 3) {K : Interval}
    (hKlo : K.lo = -(1 / 3) + δ) (hKhi : K.hi = 1 / 3 - δ)
    {γ : (B.alg K).Elements →⋆ₐ[ℂ] (S →L[ℂ] S)} (hγ : IsMiddleRep ℓ r γ)
    {g : Interval.Emb K K} (hgθ : ∀ x, (g.toFun x : ℝ) = θ x) {u : (B.alg K).Elements}
    (hu : u ∈ unitary (B.alg K).Elements) (hcov : ∀ x, B.map g x = u * x * star u)
    (l : BiInterval.Emb standard.leftPart standard.leftPart)
    (hl : ∀ u, (l.toFun u : ℝ) = Φ ((u : ℝ) - 1 / 3))
    (q : BiInterval.BlackEmb standard.rightPart.leftPart.oriented standard.leftPart)
    (hq : ∀ u, (q.toFun u : ℝ) = Φ ((u : ℝ) + 1 / 3))
    (q' : BiInterval.WhiteEmb standard.rightPart.leftPart.oriented standard.rightPart)
    (hq' : ∀ u, (q'.toFun u : ℝ) = Ψ ((u : ℝ) - 1 / 3))
    (p : BiInterval.Emb standard.rightPart standard.rightPart)
    (hp : ∀ u, (p.toFun u : ℝ) = Ψ ((u : ℝ) + 1 / 3)) :
    (∀ x, γ u * ℓ (D.map l x) = ℓ x * γ u) ∧
      (∀ m, γ u * ℓ (D.black q m) = r (E.white q' m) * γ u) ∧
        ∀ z, γ u * r z = r (E.map p z) * γ u := by
  obtain ⟨klo, khi, hKlt⟩ := K
  obtain rfl : klo = -(1 / 3) + δ := hKlo
  obtain rfl : khi = 1 / 3 - δ := hKhi
  let K : Interval := ⟨-(1 / 3) + δ, 1 / 3 - δ, hKlt⟩
  have hmθ : StrictMono θ := strictMono_of_deriv_pos hθd
  have hmΦ : StrictMono Φ := fun x y h => by
    have := (isPadCollapse_of_isRightCollapse hΦ).strictMono (add_lt_add_left h (1 / 3))
    simpa using this
  have hΦ₁ : Φ 0 < 1 / 3 := by
    have := hmΦ (show (0 : ℝ) < 2 / 3 by norm_num)
    rw [hΦhi (2 / 3) (by linarith)] at this
    linarith
  -- conjugation by the unitary follows the diffeomorphism
  have move : ∀ y, γ u * γ y = γ (B.map g y) * γ u := fun y => by
    rw [hcov, ← map_mul, ← map_mul, mul_assoc, Unitary.star_mul_self_of_mem hu, mul_one]
  refine ⟨fun x => ?_, fun m => ?_, fun z => ?_⟩
  · let I₀ : BiInterval := ⟨⟨-1, δ, by linarith⟩, by norm_num, hδ, true⟩
    let I₁ : Interval := ⟨-(1 / 3) + δ, 0, by linarith⟩
    let j : BiInterval.Emb I₀ standard.leftPart :=
      BiInterval.Emb.incl (J := standard.leftPart) (le_refl (-1 : ℝ))
        (show δ ≤ (1 / 3 : ℝ) by linarith)
    let k : BiInterval.BlackEmb I₁ standard.leftPart :=
      ⟨Interval.Emb.shift (J := standard.leftPart.toInterval) (1 / 3)
        (show (-1 : ℝ) ≤ -(1 / 3) + δ + 1 / 3 by linarith)
        (show (0 : ℝ) + 1 / 3 ≤ 1 / 3 by norm_num),
        fun t => show (0 : ℝ) < (t : ℝ) + 1 / 3 by
          linarith [show -(1 / 3) + δ ≤ (t : ℝ) from t.2.1]⟩
    have hcov' : j.toEmb.range ∪ k.toEmb.range = standard.leftPart.toInterval.carrier := by
      refine Subset.antisymm (union_subset ?_ ?_) fun t ht => ?_
      · rintro _ ⟨v, rfl⟩
        exact (j.toFun v).2
      · rintro _ ⟨v, rfl⟩
        exact (k.toFun v).2
      obtain ⟨h₁, h₂⟩ : (-1 : ℝ) ≤ t ∧ t ≤ 1 / 3 := ht
      rcases le_total t δ with h | h
      · exact Or.inl ⟨⟨t, h₁, h⟩, rfl⟩
      · exact Or.inr ⟨⟨t - 1 / 3, show -(1 / 3) + δ ≤ t - 1 / 3 by linarith,
          show t - 1 / 3 ≤ 0 by linarith⟩, show t - 1 / 3 + 1 / 3 = t by ring⟩
    refine Sector.comp_eq_of_generated (f₁ := D.map j) (f₂ := D.black k)
      (π := ℓ.comp ((D.map_oriented l).toNormalStarAlgHom rfl).toStarAlgHom) (π' := ℓ)
      (isNormalMap_comp (φ := fun x => D.map l x) (π := fun x => ℓ x) (D.map_oriented l).normal hℓ)
      hℓ (D.map_oriented j).map_star (D.black_oriented k).map_star
      (hD.additivity_black j k hcov') (γ u) (fun w => ?_) (fun w => ?_) x
    · show γ u * ℓ (D.map l (D.map j w)) = ℓ (D.map j w) * γ u
      have e : l.comp j = j := BiInterval.Emb.ext (funext fun v => Subtype.ext (by
        show (l.toFun (j.toFun v) : ℝ) = (v : ℝ)
        rw [hl]
        show Φ ((v : ℝ) - 1 / 3) = v
        rw [hΦlo _ (by linarith [show (v : ℝ) ≤ δ from v.2.2])]
        ring))
      rw [← D.map_comp, e]
      refine (commute_middleRep hB (show -(1 / 3) < -(1 / 3) + δ by linarith)
        (show -(1 / 3) + δ < 0 by linarith) (show (0 : ℝ) < 1 / 3 - δ by linarith)
        (show 1 / 3 - δ < 1 / 3 by linarith) hγ (fun J g₁ hg₁ y => ?_)
        (fun J g₁ _ y => hcomm _ _) u).eq.symm
      refine Commute.map (hD.locality_black j g₁ (disjoint_left.2 fun t h h' => ?_) w y) ℓ
      have hj : j.toEmb.range ⊆ Icc (-1) δ := by
        rintro _ ⟨v, rfl⟩
        exact v.2
      have hg : g₁.toEmb.range ⊆ Ici δ := by
        rintro _ ⟨v, rfl⟩
        show δ ≤ (g₁.toFun v : ℝ)
        linarith [show -(1 / 3) + δ + 1 / 3 ≤ (g₁.toFun v : ℝ) from hg₁ v]
      have h₁ := interior_mono hj h
      have h₂ := interior_mono hg h'
      rw [interior_Icc] at h₁
      rw [interior_Ici] at h₂
      exact lt_asymm h₁.2 h₂
    · show γ u * ℓ (D.map l (D.black k w)) = ℓ (D.black k w) * γ u
      have hΦI : ∀ t ∈ I₁.carrier, Φ t - 1 / 3 ∈ K.carrier := fun t ht => by
        have h₁ := hmΦ.monotone (show -(1 / 3) + δ ≤ t from ht.1)
        have h₂ := hmΦ.monotone (show t ≤ 0 from ht.2)
        rw [hΦlo _ (by linarith)] at h₁
        exact ⟨show -(1 / 3) + δ ≤ Φ t - 1 / 3 by linarith,
          show Φ t - 1 / 3 ≤ 1 / 3 - δ by linarith⟩
      let h : Interval.Emb I₁ K := ⟨fun t => ⟨Φ t - 1 / 3, hΦI t t.2⟩, by
        obtain ⟨F, hF, hF'⟩ := l.toEmb.exists_extension
        refine ⟨fun t => F (t + 1 / 3) - 1 / 3,
          (hF.comp (contDiff_id.add contDiff_const)).sub contDiff_const, fun t => ?_⟩
        have ht := hF' (k.toFun t)
        refine ⟨?_, ?_⟩
        · show F ((t : ℝ) + 1 / 3) - 1 / 3 = Φ t - 1 / 3
          rw [show F ((t : ℝ) + 1 / 3) = _ from ht.1, hl]
          show Φ ((t : ℝ) + 1 / 3 - 1 / 3) - 1 / 3 = _
          rw [add_sub_cancel_right]
        · rw [deriv_sub_const, deriv_comp_add_const]
          exact ht.2⟩
      have e : g.comp h = Interval.Emb.incl (I := I₁) (J := K) le_rfl
          (show (0 : ℝ) ≤ 1 / 3 - δ by linarith) :=
        Interval.Emb.ext (funext fun t => Subtype.ext (by
          show (g.toFun (h.toFun t) : ℝ) = (t : ℝ)
          rw [hgθ]
          show θ (Φ t - 1 / 3) = (t : ℝ)
          rw [hθ, hΨlo _ (by linarith [show (t : ℝ) ≤ 0 from t.2.2])]
          ring))
      rw [← D.map_black, ← hγ.2.1 I₁ h (l.compBlack k) (fun t => ?_) w, move, ← B.map_comp, e,
        hγ.2.1 I₁ _ k (fun _ => rfl) w]
      show (l.toFun (k.toFun t) : ℝ) = Φ t - 1 / 3 + 1 / 3
      rw [hl]
      show Φ ((t : ℝ) + 1 / 3 - 1 / 3) = _
      rw [add_sub_cancel_right, sub_add_cancel]
  · have hΦI : ∀ v : standard.rightPart.leftPart.oriented.carrier,
        (q.toFun v : ℝ) - 1 / 3 ∈ K.carrier := fun v => by
      have h₁ := hmΦ.monotone (show (0 : ℝ) ≤ (v : ℝ) + 1 / 3 by
        linarith [show -(1 / 3 : ℝ) ≤ (v : ℝ) from v.2.1])
      rw [← hq] at h₁
      exact ⟨show -(1 / 3) + δ ≤ _ by linarith,
        show _ ≤ 1 / 3 - δ by linarith [show (q.toFun v : ℝ) ≤ 1 / 3 from (q.toFun v).2.2]⟩
    let h : Interval.Emb standard.rightPart.leftPart.oriented K :=
      ⟨fun v => ⟨(q.toFun v : ℝ) - 1 / 3, hΦI v⟩, by
        obtain ⟨F, hF, hF'⟩ := q.toEmb.exists_extension
        refine ⟨fun t => F t - 1 / 3, hF.sub contDiff_const, fun t => ⟨?_, ?_⟩⟩
        · show F t - 1 / 3 = (q.toFun t : ℝ) - 1 / 3
          rw [(hF' t).1]
        · rw [deriv_sub_const]
          exact (hF' t).2⟩
    rw [← hγ.2.1 _ h q (fun _ => (sub_add_cancel _ _).symm) m, move, ← B.map_comp,
      hγ.2.2 _ (g.comp h) q' (fun v => ?_) m]
    show (q'.toFun v : ℝ) = (g.toFun (h.toFun v) : ℝ) - 1 / 3
    rw [hgθ]
    show (q'.toFun v : ℝ) = θ ((q.toFun v : ℝ) - 1 / 3) - 1 / 3
    rw [hq, hθ, hq', add_sub_cancel_right]
    congr 1
    ring
  · let I₀ : BiInterval := ⟨⟨-δ, 1, by linarith⟩, neg_lt_zero.2 hδ, one_pos, true⟩
    let I₁ : Interval := ⟨0, 1 / 3 - δ, by linarith⟩
    let j : BiInterval.Emb I₀ standard.rightPart :=
      BiInterval.Emb.incl (J := standard.rightPart) (show -(1 / 3 : ℝ) ≤ -δ by linarith)
        (le_refl (1 : ℝ))
    let k : BiInterval.WhiteEmb I₁ standard.rightPart :=
      ⟨Interval.Emb.shift (J := standard.rightPart.toInterval) (-(1 / 3))
        (show -(1 / 3 : ℝ) ≤ 0 + -(1 / 3) by norm_num)
        (show 1 / 3 - δ + -(1 / 3) ≤ (1 : ℝ) by linarith),
        fun t => show (t : ℝ) + -(1 / 3) < 0 by
          linarith [show (t : ℝ) ≤ 1 / 3 - δ from t.2.2]⟩
    have hcov' : j.toEmb.range ∪ k.toEmb.range = standard.rightPart.toInterval.carrier := by
      refine Subset.antisymm (union_subset ?_ ?_) fun t ht => ?_
      · rintro _ ⟨v, rfl⟩
        exact (j.toFun v).2
      · rintro _ ⟨v, rfl⟩
        exact (k.toFun v).2
      obtain ⟨h₁, h₂⟩ : -(1 / 3 : ℝ) ≤ t ∧ t ≤ 1 := ht
      rcases le_total (-δ) t with h | h
      · exact Or.inl ⟨⟨t, h, h₂⟩, rfl⟩
      · exact Or.inr ⟨⟨t + 1 / 3, show 0 ≤ t + 1 / 3 by linarith,
          show t + 1 / 3 ≤ 1 / 3 - δ by linarith⟩, show t + 1 / 3 + -(1 / 3) = t by ring⟩
    refine Sector.comp_eq_of_generated (f₁ := E.map j) (f₂ := E.white k) (π := r)
      (π' := r.comp ((E.map_oriented p).toNormalStarAlgHom rfl).toStarAlgHom) hr
      (isNormalMap_comp (φ := fun x => E.map p x) (π := fun x => r x) (E.map_oriented p).normal hr)
      (E.map_oriented j).map_star (E.white_oriented k).map_star
      (hE.additivity_white j k hcov') (γ u) (fun w => ?_) (fun w => ?_) z
    · show γ u * r (E.map j w) = r (E.map p (E.map j w)) * γ u
      have e : p.comp j = j := BiInterval.Emb.ext (funext fun v => Subtype.ext (by
        show (p.toFun (j.toFun v) : ℝ) = (v : ℝ)
        rw [hp]
        show Ψ ((v : ℝ) + 1 / 3) = v
        rw [hΨhi _ (by linarith [show -δ ≤ (v : ℝ) from v.2.1])]
        ring))
      rw [← E.map_comp, e]
      refine (commute_middleRep hB (show -(1 / 3) < -(1 / 3) + δ by linarith)
        (show -(1 / 3) + δ < 0 by linarith) (show (0 : ℝ) < 1 / 3 - δ by linarith)
        (show 1 / 3 - δ < 1 / 3 by linarith) hγ (fun J g₁ _ y => (hcomm _ _).symm)
        (fun J g₁ hg₁ y => ?_) u).eq.symm
      refine Commute.map (hE.locality_white j g₁ (disjoint_left.2 fun t h h' => ?_) w y) r
      have hj : j.toEmb.range ⊆ Icc (-δ) 1 := by
        rintro _ ⟨v, rfl⟩
        exact v.2
      have hg : g₁.toEmb.range ⊆ Iic (-δ) := by
        rintro _ ⟨v, rfl⟩
        show (g₁.toFun v : ℝ) ≤ -δ
        linarith [show (g₁.toFun v : ℝ) ≤ 1 / 3 - δ - 1 / 3 from hg₁ v]
      have h₁ := interior_mono hj h
      have h₂ := interior_mono hg h'
      rw [interior_Icc] at h₁
      rw [interior_Iic] at h₂
      exact lt_asymm h₁.1 h₂
    · show γ u * r (E.white k w) = r (E.map p (E.white k w)) * γ u
      have hi : (I₁ : Interval).hi ≤ K.hi := le_refl _
      rw [← hγ.2.2 I₁ (Interval.Emb.incl (show -(1 / 3) + δ ≤ (0 : ℝ) by linarith) hi) k
        (fun _ => (sub_eq_add_neg _ _).symm) w, move, ← B.map_comp, ← E.map_white,
        hγ.2.2 I₁ _ (p.compWhite k) (fun v => ?_) w]
      have hv : (0 : ℝ) ≤ (v : ℝ) := v.2.1
      show (p.toFun (k.toFun v) : ℝ) =
        (g.toFun ((Interval.Emb.incl (show -(1 / 3) + δ ≤ (0 : ℝ) by linarith) hi).toFun v) : ℝ) -
          1 / 3
      rw [hgθ]
      show (p.toFun (k.toFun v) : ℝ) = θ (v : ℝ) - 1 / 3
      rw [hp, show (v : ℝ) = Φ ((v : ℝ) + 2 / 3) - 1 / 3 by
        rw [hΦhi _ (by linarith)]; ring, hθ]
      show Ψ ((v : ℝ) + -(1 / 3) + 1 / 3) = _
      ring_nf


/-- **The collapse moves across the junction** by a unitary that commutes with whatever commutes
with both parts. -/
theorem exists_gapUnitary (hB : B.IsConformal) (hD : D.IsDefect) (hE : E.IsDefect)
    {ψ : BicolouredNet.Fusion (BicolouredNet.identity B) E E₁} (hΦ : Sector.IsRightCollapse Φ)
    (hΨ : Sector.IsLeftCollapse Ψ) (hℓ : IsNormalMap fun x => ℓ x)
    (hr : IsNormalMap fun z => r z) (hcomm : ∀ x z, Commute (ℓ x) (r z))
    {τ : (E₁.alg standard.rightPart).Elements →⋆ₐ[ℂ] (S →L[ℂ] S)} (hτ : IsNormalMap fun w => τ w)
    (hτl : ∀ (q : BiInterval.BlackEmb standard.rightPart.leftPart.oriented standard.leftPart),
      (∀ u, (q.toFun u : ℝ) = Φ ((u : ℝ) + 1 / 3)) →
        ∀ m, τ (ψ.left standard.rightPart m) = ℓ (D.black q m))
    (hτr : ∀ z, τ (ψ.right standard.rightPart z) = r z)
    (l : BiInterval.Emb standard.leftPart standard.leftPart)
    (hl : ∀ u, (l.toFun u : ℝ) = Φ ((u : ℝ) - 1 / 3))
    (q : BiInterval.BlackEmb standard.rightPart.leftPart.oriented standard.leftPart)
    (hq : ∀ u, (q.toFun u : ℝ) = Φ ((u : ℝ) + 1 / 3))
    (q' : BiInterval.WhiteEmb standard.rightPart.leftPart.oriented standard.rightPart)
    (hq' : ∀ u, (q'.toFun u : ℝ) = Ψ ((u : ℝ) - 1 / 3))
    (p : BiInterval.Emb standard.rightPart standard.rightPart)
    (hp : ∀ u, (p.toFun u : ℝ) = Ψ ((u : ℝ) + 1 / 3)) :
    ∃ T ∈ unitary (S →L[ℂ] S),
      (∀ X, (∀ x, Commute X (ℓ x)) → (∀ z, Commute X (r z)) → Commute X T) ∧
        (∀ x, T * ℓ (D.map l x) = ℓ x * T) ∧
        (∀ m, T * ℓ (D.black q m) = r (E.white q' m) * T) ∧
        ∀ z, T * r z = r (E.map p z) * T := by
  obtain ⟨δ, hδ, hδ', hΦlo, hΦhi, hΨlo, hΨhi, hΦ₀, hΨ₀, θ, hθs, hθd, hθ, hθfix⟩ :=
    exists_gapTransition hΦ hΨ
  let K : Interval := ⟨-(1 / 3) + δ, 1 / 3 - δ, by linarith⟩
  obtain ⟨γ, hγ⟩ := exists_middleRep (K := K) hB hD hE (ψ := ψ) hΦ hδ hδ' hΦ₀ hΦhi rfl rfl hℓ
    hcomm hτ hτl hτr
  have hmθ : StrictMono θ := strictMono_of_deriv_pos hθd
  have hm : ∀ s ∈ K.carrier, θ s ∈ K.carrier := fun s hs => by
    have h₁ := hmθ.monotone (show -(1 / 3) + δ ≤ s from hs.1)
    have h₂ := hmθ.monotone (show s ≤ 1 / 3 - δ from hs.2)
    rw [hθfix (-(1 / 3) + δ) (Or.inl (by linarith))] at h₁
    rw [hθfix (1 / 3 - δ) (Or.inr (by linarith))] at h₂
    exact ⟨h₁, h₂⟩
  let g : Interval.Emb K K := Interval.Emb.ofFun θ hθs (fun s _ => (hθd s).ne') hm
  have hg : g.range = K.carrier := by
    refine Subset.antisymm (by rintro _ ⟨x, rfl⟩; exact hm x x.2) fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc K.lt.le hθs.continuous.continuousOn
      (show y ∈ Icc (θ K.lo) (θ K.hi) by
        rw [hθfix _ (Or.inl (show -(1 / 3) + δ ≤ -(1 / 3) + 2 * δ by linarith)),
          hθfix _ (Or.inr (show 1 / 3 - 2 * δ ≤ 1 / 3 - δ by linarith))]
        exact hy)
    exact ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨u, hu, hcov⟩ := hB.innerCovariance g hg ⟨δ, hδ, fun x hx => Subtype.ext (hθfix x
    (hx.imp (fun h => by linarith [show (x : ℝ) < -(1 / 3) + δ + δ from h])
      fun h => by linarith [show 1 / 3 - δ - δ < (x : ℝ) from h]))⟩
  have hcomm' : ∀ X, (∀ x, Commute X (ℓ x)) → (∀ z, Commute X (r z)) → ∀ y, Commute X (γ y) :=
    fun X hx hz => commute_middleRep hB (show -(1 / 3) < -(1 / 3) + δ by linarith)
      (show -(1 / 3) + δ < 0 by linarith) (show (0 : ℝ) < 1 / 3 - δ by linarith)
      (show 1 / 3 - δ < 1 / 3 by linarith) hγ (fun _ g _ y => hx _) fun _ g _ y => hz _
  obtain ⟨h₁, h₂, h₃⟩ := gapUnitary_spec hB hD hE hℓ hr hcomm hδ hδ' hΦ hΦlo hΦhi hΨlo hΨhi hΦ₀
    hθd hθ rfl rfl hγ (fun _ => rfl) hu hcov l hl q hq q' hq' p hp
  exact ⟨γ u, apply_mem_unitary γ hu, fun X hx hz => hcomm' X hx hz u, h₁, h₂, h₃⟩

end FieldTheoryResults.ConformalNets
