/-
The flip operator of a gap shift on a fusion of two defects.
-/
import Canon.FieldTheoryResults.ConformalNets.Basic
import Canon.Lemmas.FieldTheoryResults.ConformalNets.CommutatorImplementer
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionTriangleUnitary
import Canon.Lemmas.FieldTheoryResults.ConformalNets.GapShift

/-!
# The flip operator

On a space on which the two continued parts of a fusion act, the interval across the junction acts
in one way only. With a gap shift fixed, the distinguished implementation of the shift therefore
gives one operator: the flip. It carries the gap collapsed inside the first defect to the gap
collapsed inside the second, and every intertwiner of the two parts over isomorphisms of nets and
defects intertwines the flips.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsFlipOperator`: the flip operator.

## Main results

* `FieldTheoryResults.ConformalNets.IsFlipOperator.eq`: it is unique.
* `FieldTheoryResults.ConformalNets.IsFlipOperator.spec`: it moves the three parts.
* `FieldTheoryResults.ConformalNets.IsFlipOperator.natural`: it is natural.
* `FieldTheoryResults.ConformalNets.exists_flipOperator`: it exists.
-/

open Set VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval (standard)

variable {A B C A' B' C' : Net} {D : BicolouredNet A B} {E E₁ : BicolouredNet B C}
  {D' : BicolouredNet A' B'} {E' : BicolouredNet B' C'} {V V' : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [NormedAddCommGroup V']
  [InnerProductSpace ℂ V'] [CompleteSpace V']

/-- The operator `T` is the flip of the gap shift `G` on a space with the actions `ℓ` and `r` of
the two parts: the distinguished implementer of the shift, acting across the junction. -/
def IsFlipOperator (G : GapShift) (ℓ : (D.alg standard.leftPart).Elements →⋆ₐ[ℂ] (V →L[ℂ] V))
    (r : (E.alg standard.rightPart).Elements →⋆ₐ[ℂ] (V →L[ℂ] V)) (T : V →L[ℂ] V) : Prop :=
  ∃ (γ : (B.alg G.gap).Elements →⋆ₐ[ℂ] (V →L[ℂ] V)) (u : (B.alg G.gap).Elements),
    IsMiddleRep ℓ r γ ∧ IsCommutatorImplementer B G.first G.second u ∧ T = γ u

variable {ℓ : (D.alg standard.leftPart).Elements →⋆ₐ[ℂ] (V →L[ℂ] V)}
  {r : (E.alg standard.rightPart).Elements →⋆ₐ[ℂ] (V →L[ℂ] V)}
  {ℓ' : (D'.alg standard.leftPart).Elements →⋆ₐ[ℂ] (V' →L[ℂ] V')}
  {r' : (E'.alg standard.rightPart).Elements →⋆ₐ[ℂ] (V' →L[ℂ] V')}

/-- An intertwiner of the two parts intertwines the actions of the middle interval. -/
theorem intertwine_middleRep (hB : B.IsConformal) {K : Interval} (hKlo : -(1 / 3) < K.lo)
    (hlo : K.lo < 0) (hhi : 0 < K.hi) (hKhi : K.hi < 1 / 3)
    {γ : (B.alg K).Elements →⋆ₐ[ℂ] (V →L[ℂ] V)} (hγ : IsMiddleRep ℓ r γ)
    {γ' : (B'.alg K).Elements →⋆ₐ[ℂ] (V' →L[ℂ] V')} (hγ' : IsMiddleRep ℓ' r' γ')
    {α : NetIso A A'} {β : NetIso B B'} {χ : NetIso C C'} (δ : DefectIsoOver α β D D')
    (ε : DefectIsoOver β χ E E') (W : V →L[ℂ] V')
    (hℓ : ∀ x, W ∘L ℓ x = ℓ' (δ.hom standard.leftPart x) ∘L W)
    (hr : ∀ z, W ∘L r z = r' (ε.hom standard.rightPart z) ∘L W) (y : (B.alg K).Elements) :
    W ∘L γ y = γ' (β.hom K y) ∘L W := by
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
  let i : Interval.Emb I K := Interval.Emb.incl (I := I) (J := K) le_rfl hhi.le
  let j : Interval.Emb J K := Interval.Emb.incl (I := J) (J := K) hlo.le le_rfl
  refine Sector.comp_eq_of_generated (f₁ := B.map i) (f₂ := B.map j)
    (π' := γ'.comp (β.hom K).toStarAlgHom) hγ.1
    (isNormalMap_comp (φ := fun y => (β.hom K).toStarAlgHom y) (β.hom K).isNormal hγ'.1)
    (B.map_star i) (B.map_star j) (hB.strongAdditivity i j ?_) W (fun x => ?_) (fun z => ?_) y
  · rw [Interval.Emb.range_incl, Interval.Emb.range_incl]
    exact Icc_union_Icc_eq_Icc hlo.le hhi.le
  · show W ∘L γ (B.map i x) = γ' (β.hom K (B.map i x)) ∘L W
    rw [hγ.2.1 I i g (fun _ => rfl), hℓ, δ.natural_black, β.natural,
      hγ'.2.1 I i g (fun _ => rfl)]
  · show W ∘L γ (B.map j z) = γ' (β.hom K (B.map j z)) ∘L W
    rw [hγ.2.2 J j g' (fun _ => (sub_eq_add_neg _ _).symm), hr, ε.natural_white, β.natural,
      hγ'.2.2 J j g' (fun _ => (sub_eq_add_neg _ _).symm)]

/-- The two parts determine the action of the middle interval. -/
theorem middleRep_eq (hB : B.IsConformal) {K : Interval} (hKlo : -(1 / 3) < K.lo)
    (hlo : K.lo < 0) (hhi : 0 < K.hi) (hKhi : K.hi < 1 / 3)
    {γ γ' : (B.alg K).Elements →⋆ₐ[ℂ] (V →L[ℂ] V)} (hγ : IsMiddleRep ℓ r γ)
    (hγ' : IsMiddleRep ℓ r γ') : γ = γ' := by
  refine StarAlgHom.ext fun y => ?_
  exact intertwine_middleRep hB hKlo hlo hhi hKhi hγ hγ' (DefectIsoOver.id D)
    (DefectIsoOver.id E) (ContinuousLinearMap.id ℂ V) (fun _ => rfl) (fun _ => rfl) y

namespace IsFlipOperator

variable {G : GapShift} {T T' : V →L[ℂ] V}

/-- The bounds of the interval across the junction. -/
theorem gap_bounds (G : GapShift) :
    -(1 / 3) < G.gap.lo ∧ G.gap.lo < 0 ∧ 0 < G.gap.hi ∧ G.gap.hi < 1 / 3 := by
  rw [G.gap_lo, G.gap_hi]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [G.margin_pos, G.margin_lt]

/-- The flip is unique. -/
theorem eq (hB : B.IsConformal) (h : IsFlipOperator G ℓ r T) (h' : IsFlipOperator G ℓ r T') :
    T = T' := by
  obtain ⟨γ, u, hγ, hu, rfl⟩ := h
  obtain ⟨γ', u', hγ', hu', rfl⟩ := h'
  obtain ⟨h₁, h₂, h₃, h₄⟩ := gap_bounds G
  rw [middleRep_eq hB h₁ h₂ h₃ h₄ hγ hγ', hu.eq hu']

/-- The flip is unitary. -/
theorem mem_unitary (h : IsFlipOperator G ℓ r T) : T ∈ unitary (V →L[ℂ] V) := by
  obtain ⟨γ, u, -, hu, rfl⟩ := h
  exact apply_mem_unitary γ hu.mem_unitary

/-- What commutes with both parts commutes with the flip. -/
theorem commute (hB : B.IsConformal) (h : IsFlipOperator G ℓ r T) {X : V →L[ℂ] V}
    (hℓ : ∀ x, Commute X (ℓ x)) (hr : ∀ z, Commute X (r z)) : Commute X T := by
  obtain ⟨γ, u, hγ, -, rfl⟩ := h
  obtain ⟨h₁, h₂, h₃, h₄⟩ := gap_bounds G
  exact commute_middleRep hB h₁ h₂ h₃ h₄ hγ (fun _ g _ y => hℓ _) (fun _ g _ y => hr _) u

/-- **The flip moves the gap** from the first defect to the second. -/
theorem spec (hB : B.IsConformal) (hD : D.IsDefect) (hE : E.IsDefect)
    (hℓ : IsNormalMap fun x => ℓ x) (hr : IsNormalMap fun z => r z)
    (hcomm : ∀ x z, Commute (ℓ x) (r z)) (h : IsFlipOperator G ℓ r T)
    (l : BiInterval.Emb standard.leftPart standard.leftPart)
    (hl : ∀ u, (l.toFun u : ℝ) = G.right ((u : ℝ) - 1 / 3))
    (q : BiInterval.BlackEmb standard.rightPart.leftPart.oriented standard.leftPart)
    (hq : ∀ u, (q.toFun u : ℝ) = G.right ((u : ℝ) + 1 / 3))
    (q' : BiInterval.WhiteEmb standard.rightPart.leftPart.oriented standard.rightPart)
    (hq' : ∀ u, (q'.toFun u : ℝ) = G.left ((u : ℝ) - 1 / 3))
    (p : BiInterval.Emb standard.rightPart standard.rightPart)
    (hp : ∀ u, (p.toFun u : ℝ) = G.left ((u : ℝ) + 1 / 3)) :
    (∀ x, T * ℓ (D.map l x) = ℓ x * T) ∧
      (∀ m, T * ℓ (D.black q m) = r (E.white q' m) * T) ∧
        ∀ z, T * r z = r (E.map p z) * T := by
  obtain ⟨γ, u, hγ, hu, rfl⟩ := h
  obtain ⟨hu₁, hu₂⟩ := hu.isImplementer G.first_comp G.second_comp
  exact gapUnitary_spec hB hD hE hℓ hr hcomm G.margin_pos G.margin_lt G.isRightCollapse G.right_lo
    G.right_hi G.left_lo G.left_hi G.margin_lt_right G.shift_deriv G.shift_collapse
    G.gap_lo G.gap_hi hγ G.commutator_eq hu₁ hu₂ l hl q hq q' hq' p hp

/-- **The flip is natural** in intertwiners over isomorphisms of the nets and defects. -/
theorem natural (hB : B.IsConformal) (h : IsFlipOperator G ℓ r T)
    {T₂ : V' →L[ℂ] V'} (h' : IsFlipOperator G ℓ' r' T₂) {α : NetIso A A'} {β : NetIso B B'}
    {χ : NetIso C C'} (δ : DefectIsoOver α β D D') (ε : DefectIsoOver β χ E E')
    (W : V →L[ℂ] V') (hℓ : ∀ x, W ∘L ℓ x = ℓ' (δ.hom standard.leftPart x) ∘L W)
    (hr : ∀ z, W ∘L r z = r' (ε.hom standard.rightPart z) ∘L W) : W ∘L T = T₂ ∘L W := by
  obtain ⟨γ, u, hγ, hu, rfl⟩ := h
  obtain ⟨γ', u', hγ', hu', rfl⟩ := h'
  obtain ⟨h₁, h₂, h₃, h₄⟩ := gap_bounds G
  rw [intertwine_middleRep hB h₁ h₂ h₃ h₄ hγ hγ' δ ε W hℓ hr u,
    (hu.map (β.bijective _).2 (fun x => β.natural _ x) (fun x => β.natural _ x)).eq hu']

end IsFlipOperator

/-- **The flip exists** where the middle net crosses the junction. -/
theorem exists_flipOperator (G : GapShift) (hB : B.IsConformal) (hD : D.IsDefect)
    (hE : E.IsDefect) {ψ : BicolouredNet.Fusion (BicolouredNet.identity B) E E₁}
    (hℓ : IsNormalMap fun x => ℓ x) (hcomm : ∀ x z, Commute (ℓ x) (r z))
    {τ : (E₁.alg standard.rightPart).Elements →⋆ₐ[ℂ] (V →L[ℂ] V)} (hτ : IsNormalMap fun w => τ w)
    (hτl : ∀ (q : BiInterval.BlackEmb standard.rightPart.leftPart.oriented standard.leftPart),
      (∀ u, (q.toFun u : ℝ) = G.right ((u : ℝ) + 1 / 3)) →
        ∀ m, τ (ψ.left standard.rightPart m) = ℓ (D.black q m))
    (hτr : ∀ z, τ (ψ.right standard.rightPart z) = r z) : ∃ T, IsFlipOperator G ℓ r T := by
  obtain ⟨γ, hγ⟩ := exists_middleRep (K := G.gap) hB hD hE (ψ := ψ) G.isRightCollapse G.margin_pos
    G.margin_lt G.margin_lt_right G.right_hi G.gap_lo G.gap_hi hℓ hcomm hτ hτl hτr
  obtain ⟨u, hu⟩ := exists_isCommutatorImplementer hB G.range_first G.fixed_first G.range_second
    G.fixed_second
  exact ⟨γ u, γ, u, hγ, hu, rfl⟩

end FieldTheoryResults.ConformalNets
