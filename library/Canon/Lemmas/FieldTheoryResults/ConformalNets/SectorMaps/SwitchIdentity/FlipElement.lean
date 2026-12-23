/-
The flip as an element of the upper half.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Flip
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Vacuum

/-!
# The flip as an element of the upper half

On the fused vacuum sector the flip commutes with the lower half, so it is one element of the
algebra of the composite defect at the upper half. On every sector under that composite this
element is the flip of the two parts. So maps that intertwine the pieces of the parts next to the
junction carry flips to flips, whatever they do to the rest of the upper half.

## Main results

* `FieldTheoryResults.ConformalNets.exists_flipElement`: the element.
* `FieldTheoryResults.ConformalNets.IsFlipOperator.comp_pieces`: maps of the pieces carry flips to flips.
-/

open Set VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval (standard isUpper_standard isLower_standard_reverse Emb BlackEmb WhiteEmb)

/-- **The flip is an element of the upper half**: on every sector under the composite defect it
acts as the flip of the two parts. -/
theorem exists_flipElement {O : Operations} {A B C : FiniteNet} {D : Defect A B} {E : Defect B C}
    {G : GapShift}
    {T : (O.vacuum (O.comp D E)).sector.space →L[ℂ] (O.vacuum (O.comp D E)).sector.space}
    (hT : IsFlipOperator G (O.firstPartRep D E) (O.secondPartRep D E) T) :
    ∃ e : ((O.comp D E).net.alg standard).Elements,
      T = (O.vacuum (O.comp D E)).sector.upper _ isUpper_standard e ∧
      ∀ {P : Defect A C} (L : DefectSector (O.comp D E) P),
        IsFlipOperator G
          ((L.sector.upper _ isUpper_standard).comp ((O.fusion D E).left standard).toStarAlgHom)
          ((L.sector.upper _ isUpper_standard).comp ((O.fusion D E).right standard).toStarAlgHom)
          (L.sector.upper _ isUpper_standard e) := by
  obtain ⟨γ, u, hγ, hu, rfl⟩ := hT
  obtain ⟨h₁, h₂, h₃, h₄⟩ := IsFlipOperator.gap_bounds G
  let V := (O.vacuum (O.comp D E)).sector
  have hcomm : ∀ m y, Commute (V.lower _ isLower_standard_reverse y) (γ m) := fun m y =>
    commute_middleRep B.isConformal h₁ h₂ h₃ h₄ hγ
      (fun _ g _ z => (V.upper_lower_comm isUpper_standard isLower_standard_reverse
        (by norm_num [standard, BiInterval.reverse]) (by norm_num [standard, BiInterval.reverse])
        _ _).symm)
      (fun _ g _ z => (V.upper_lower_comm isUpper_standard isLower_standard_reverse
        (by norm_num [standard, BiInterval.reverse]) (by norm_num [standard, BiInterval.reverse])
        _ _).symm) m
  let X : Bimodule (B.net.alg G.gap).alg ((O.comp D E).net.alg standard).alg :=
    { space := V.space
      left := γ
      right := V.toBimodule.right
      left_normal := hγ.1
      right_normal := V.toBimodule.right_normal
      left_right_comm := fun m y =>
        (hcomm m ((O.comp D E).net.map standard.flip y)).eq.symm }
  obtain ⟨hl, hr⟩ := O.isBimoduleUnitary_vacuumIso (O.comp D E)
  let η := (O.standard (O.comp D E)).unitaryHom (X := X) (O.vacuumIso (O.comp D E)) hr
  have hη : ∀ m, γ m = V.upper _ isUpper_standard (η m) := fun m =>
      ContinuousLinearMap.ext fun v => by
    obtain ⟨w, rfl⟩ := (O.vacuumIso (O.comp D E)).surjective v
    exact ((O.standard (O.comp D E)).rep_unitaryHom (X := X) (O.vacuumIso (O.comp D E)) hr m
      w).symm.trans (hl (η m) w)
  have hinj : ∀ {x y}, V.upper _ isUpper_standard x = V.upper _ isUpper_standard y → x = y :=
    fun h => (O.standard (O.comp D E)).rep_injective (ContinuousLinearMap.ext fun w =>
      (O.vacuumIso (O.comp D E)).injective
        ((hl _ w).trans ((DFunLike.congr_fun h _).trans (hl _ w).symm)))
  refine ⟨η u, hη u, fun L => ⟨(L.sector.upper _ isUpper_standard).comp η.toStarAlgHom, u,
    ⟨isNormalMap_comp (φ := fun m => η.toStarAlgHom m) η.isNormal
      (L.sector.upper_normal _ isUpper_standard),
      fun J j g hg y => congrArg (L.sector.upper _ isUpper_standard)
        (hinj ((hη _).symm.trans (hγ.2.1 J j g hg y))),
      fun J j g hg y => congrArg (L.sector.upper _ isUpper_standard)
        (hinj ((hη _).symm.trans (hγ.2.2 J j g hg y)))⟩, hu, rfl⟩⟩

variable {A B C : Net} {D D' : BicolouredNet A B} {E E' : BicolouredNet B C} {G : GapShift}
  {V V' : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [CompleteSpace V']
  {ℓ : (D.alg standard.leftPart).Elements →⋆ₐ[ℂ] (V →L[ℂ] V)}
  {r : (E.alg standard.rightPart).Elements →⋆ₐ[ℂ] (V →L[ℂ] V)}
  {ℓ' : (D'.alg standard.leftPart).Elements →⋆ₐ[ℂ] (V' →L[ℂ] V')}
  {r' : (E'.alg standard.rightPart).Elements →⋆ₐ[ℂ] (V' →L[ℂ] V')}

/-- **Maps that intertwine the pieces next to the junction carry flips to flips.** -/
theorem IsFlipOperator.comp_pieces (hB : B.IsConformal) {T : V →L[ℂ] V}
    (h : IsFlipOperator G ℓ r T) {T' : V' →L[ℂ] V'} (h' : IsFlipOperator G ℓ' r' T')
    (W : V →L[ℂ] V')
    (hℓ : ∀ (J : Interval) (g : BlackEmb J standard.leftPart),
      (∀ t, G.gap.lo + 1 / 3 ≤ (g.toFun t : ℝ)) → ∀ x,
        W ∘L ℓ (D.black g x) = ℓ' (D'.black g x) ∘L W)
    (hr : ∀ (J : Interval) (g : WhiteEmb J standard.rightPart),
      (∀ t, (g.toFun t : ℝ) ≤ G.gap.hi - 1 / 3) → ∀ x,
        W ∘L r (E.white g x) = r' (E'.white g x) ∘L W) : W ∘L T = T' ∘L W := by
  obtain ⟨γ, u, hγ, hu, rfl⟩ := h
  obtain ⟨γ', u', hγ', hu', rfl⟩ := h'
  obtain rfl : u = u' := hu.eq hu'
  obtain ⟨h₁, h₂, h₃, h₄⟩ := IsFlipOperator.gap_bounds G
  let I : Interval := ⟨G.gap.lo, 0, h₂⟩
  let J : Interval := ⟨0, G.gap.hi, h₃⟩
  let g : BlackEmb I standard.leftPart :=
    ⟨Interval.Emb.shift (J := standard.leftPart.toInterval) (1 / 3)
      (show (-1 : ℝ) ≤ G.gap.lo + 1 / 3 by linarith) (show (0 : ℝ) + 1 / 3 ≤ 1 / 3 by norm_num),
      fun t => show (0 : ℝ) < (t : ℝ) + 1 / 3 by linarith [show G.gap.lo ≤ (t : ℝ) from t.2.1]⟩
  let g' : WhiteEmb J standard.rightPart :=
    ⟨Interval.Emb.shift (J := standard.rightPart.toInterval) (-(1 / 3))
      (show -(1 / 3 : ℝ) ≤ 0 + -(1 / 3) by norm_num)
      (show G.gap.hi + -(1 / 3) ≤ (1 : ℝ) by linarith),
      fun t => show (t : ℝ) + -(1 / 3) < 0 by linarith [show (t : ℝ) ≤ G.gap.hi from t.2.2]⟩
  let i : Interval.Emb I G.gap := Interval.Emb.incl (I := I) (J := G.gap) le_rfl h₃.le
  let j : Interval.Emb J G.gap := Interval.Emb.incl (I := J) (J := G.gap) h₂.le le_rfl
  refine Sector.comp_eq_of_generated (f₁ := B.map i) (f₂ := B.map j) (π' := γ') hγ.1 hγ'.1
    (B.map_star i) (B.map_star j) (hB.strongAdditivity i j ?_) W (fun x => ?_) (fun x => ?_) u
  · rw [Interval.Emb.range_incl, Interval.Emb.range_incl]
    exact Icc_union_Icc_eq_Icc h₂.le h₃.le
  · rw [hγ.2.1 I i g (fun _ => rfl), hγ'.2.1 I i g (fun _ => rfl)]
    exact hℓ I g (fun t => show G.gap.lo + 1 / 3 ≤ (t : ℝ) + 1 / 3 by
      linarith [show G.gap.lo ≤ (t : ℝ) from t.2.1]) x
  · rw [hγ.2.2 J j g' (fun _ => (sub_eq_add_neg _ _).symm),
      hγ'.2.2 J j g' (fun _ => (sub_eq_add_neg _ _).symm)]
    exact hr J g' (fun t => show (t : ℝ) + -(1 / 3) ≤ G.gap.hi - 1 / 3 by
      linarith [show (t : ℝ) ≤ G.gap.hi from t.2.2]) x

end FieldTheoryResults.ConformalNets

end
