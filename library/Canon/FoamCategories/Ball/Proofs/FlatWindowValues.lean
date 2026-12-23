/-
Fine surfaces have one value over a pair of flat windows.
-/
import Canon.FoamCategories.Ball.Proofs.ApartHeld
import Canon.FoamCategories.Ball.Proofs.FlatColumns
import Canon.FoamCategories.Ball.Proofs.WindowValues

/-!
# Flat windows have one value

A flat window has no deaths or no births, and over a column of its disc the value carries the
power of the root value from that side.  So over the time of a pair of flat windows the values of
the two surfaces are held outside the disc by tangle maps between diagrams without crossings
inside with the powers of the two sides, and each gives the root value.  The Euler characteristics
below change alike, and at the last time one arc is mapped to one arc, where tangle maps are told
by the root value.

## Main definitions

* `FloerLinks.LocalMaps.HasFlatPowerLocality`: the sided powers are those of the pieces.
* `FloerLinks.LocalMaps.HasFlatRigidity`: tangle maps of the arcs of a flat window are told by
  the root value.

## Main results

* `FloerLinks.LocalMaps.hasApartHeldBy_flatPower`: held pairs pass small columns apart.
* `FloerLinks.LocalMaps.hasFlatEquality`: **flat windows have one value.**
-/

noncomputable section

open CategoryTheory FoamCat Set Canon.LinkCobordism

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- Between diagrams without crossings in the disc a sided power of a map made of pieces depends on
the pieces alone. -/
def HasFlatPowerLocality (N : ℕ) : Prop :=
  ∀ side, IsPieceLocal (flatPower N side)

/-- Between the arc of a flat window at its first time and that at its last, in any common
outside, tangle maps of each degree are told by the power of the root value. -/
def HasFlatRigidity (N : ℕ) : Prop :=
  ∀ {L₀ L₁ : Canon.Link} {G : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ},
    G.IsFlatWindow c r a b →
    ∀ {U V : Canon.DrawnDiagram}, G.IsSliceAt a U.link → G.IsSliceAt b V.link →
    ∀ {A₀ : Drawn U.link} {A : Drawn V.link} {E : GlFoam.DrawnDiagram} {o : ℝ × ℝ} {ρ : ℝ}
      {m₀ m : ℕ}, 0 < ρ → A₀.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r →
      A.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r →
      FitsDisc A₀.diagram (Canon.roundDisc o ρ) m₀ →
      TouchesRimAtEnds A₀.diagram (Canon.roundDisc o ρ) →
      TouchesRimAtEnds E (Canon.roundDisc o ρ) →
      TouchesRimAtEnds A.diagram (Canon.roundDisc o ρ) →
      AgreeOutside E A.diagram (Canon.roundDisc o ρ) m →
      SameInside A₀.diagram E (Canon.roundDisc o ρ) m₀ m →
      ∀ d : ℤ, TangleMaps.IsRigidAt N E A.diagram (Canon.roundDisc o ρ) m d

variable {N : ℕ} {L₀ L₁ : Canon.Link} {G G' : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ}
  {r a b : ℝ}

/-- Pairs held with sided powers go on over small columns apart. -/
theorem hasApartHeldBy_flatPower (hC : HasComparisons N) (hL : HasLocalComparisons N)
    (hA : HasAdaptedDrawings) (hT : HasTangleAlgebra N) (hR : HasMissedRigidity N)
    (he : ColumnRule.HasEventMaps (obj N) (loc N)) (hMR : HasMorseRigidity N)
    (hVR : HasWindowRigidity N) (hP : HasFlatPowerLocality N) (hO : HasApartPassing N)
    (side side' : Bool) : HasApartHeldBy N (flatPower N side) (flatPower N side') := by
  intro L₀ L₁ G G' hG hG' c r a b
  exact hasApartHeldBy hC hL hA hT hR he hMR hVR (P := flatPower N side)
    (P' := flatPower N side') (hP side) (hP side') hO hG hG'

/-- **Flat windows have one value.** -/
theorem hasFlatEquality (hC : HasComparisons N) (hL : HasLocalComparisons N)
    (hA : HasAdaptedDrawings) (hT : HasTangleAlgebra N) (hR : HasMissedRigidity N)
    (he : ColumnRule.HasEventMaps (obj N) (loc N)) (hX : HasTwinExtensions)
    (hP : HasTransport N) (hQ : HasComparisonPowers N) (hS : HasSidedGenerators N)
    (hO : ∀ side side', HasApartHeldBy N (flatPower N side) (flatPower N side'))
    (hF : HasFlatRigidity N) : HasFlatEquality N := by
  intro L₀ L₁ G G' hG hG' c r a b hp h h' U V hU hU' hV hV' φ φ' hφ hφ'
  have hlaw := isLawfulData hC hL hA hasCarriers hR
  have hclosed := isLocalClosed hC hL hA hT hasCarriers hR
  have hΘ := ColumnRule.isLawful_theory hlaw
  have hE := ColumnRule.hasSmallValues_theory hlaw he hG
  have hE' := ColumnRule.hasSmallValues_theory hlaw he hG'
  have hAb : (ColumnRule.theory (obj N) (loc N) (rel N)).ColumnsAbsorb G :=
    ColumnRule.columnsAbsorb_theory hlaw hclosed hG
  have hAb' : (ColumnRule.theory (obj N) (loc N) (rel N)).ColumnsAbsorb G' :=
    ColumnRule.columnsAbsorb_theory hlaw hclosed hG'
  obtain ⟨hw, -⟩ := hp.isWindow
  have ha : a ∈ Icc a b := left_mem_Icc.2 hw.lt.le
  obtain ⟨side, hside⟩ := h.exists_side
  obtain ⟨side', hside'⟩ := h'.exists_side
  have below : ∀ {T : Canon.LinkCobordism L₀ L₁}, T.IsFine →
      (ColumnRule.theory (obj N) (loc N) (rel N)).HasSmallValues T → T.IsSliceAt a U.link →
      ∃ χ, Canon.HasEulerChar (T.below a) χ := by
    intro T hT₀ hE₀ hUT
    obtain ⟨X₀, hX₀⟩ := exists_drawnDiagram (left_mem_Icc.2 zero_le_one) hT₀.generic_zero
    obtain ⟨_, hv⟩ := hE₀ 1 1 one_pos 0 a X₀ U (hw.subset ha).1
      (fun _ => Icc_subset_Icc le_rfl (hw.subset ha).2) hX₀ hUT
    exact ColumnTheory.HasValueWithin.exists_hasEulerChar hv hT₀ T.hasEulerChar_below_zero
  obtain ⟨χ₀, hχ₀⟩ := below hG hE hU
  obtain ⟨χ₀', hχ₀'⟩ := below hG' hE' hU'
  obtain ⟨A₀, o, ρ, m₀, hρ, hdisc, hfit, hrim₀, hplain, hheld₀⟩ := exists_isHeld hC hL hp hU
  have hconv : Convex ℝ (Canon.roundDisc o ρ) := by
    obtain ⟨A, A', E, m, -, -, -, -, -, -, -, -, hag, -⟩ := hheld₀
    exact hag.1.convex
  -- the crossings in the disc
  have count : ∀ {T : Canon.LinkCobordism L₀ L₁}, T.IsFlatWindow c r a b → ∀ {τ : ℝ},
      τ ∈ Icc a b → ∀ {W : Canon.DrawnDiagram}, T.IsSliceAt τ W.link → ∀ {A : Drawn W.link}
        {m : ℕ}, A.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r →
        FitsDisc A.diagram (Canon.roundDisc o ρ) m → A.diagram.numCrossings = m :=
    fun hflat _ hτ _ hW _ _ hd hf => numCrossings_eq_of_isFlatWindow hflat hτ hW hconv hd hf
  have hstart : IsHeldBy N (flatPower N side) (flatPower N side') G c r a a A₀ o ρ m₀ 0 0
      (𝟙 (obj N U)) (𝟙 (obj N U)) := by
    obtain ⟨A, A', E, m, μ, f, f', α, α', htw, hfollow, hin, hag, hrimE, hf, hfp, hf', hfp',
      rest⟩ := hheld₀
    have hEn : E.numCrossings = m := by
      have := count h ha hU hdisc hfit
      have := hin.2.1
      omega
    exact ⟨A, A', E, m, μ, f, f', α, α', htw, hfollow, hin, hag, hrimE, hf,
      ⟨hEn, count h ha hU htw.chart_disc hag.2.2.2.2.2.2.1, hfp.isSidedNormal side⟩, hf',
      ⟨hEn, count h' ha hU' htw.chart_disc' (hag.trans htw.agree).2.2.2.2.2.2.1,
        hfp'.isSidedNormal side'⟩, rest⟩
  obtain ⟨δ, hδ, houter⟩ := hO side side' hG hG' hp
  refine ColumnTheory.eq_of_stretches hΘ hp hE hAb hE' hAb' hU hU' hV hV'
    (fun τ _ _ φ φ' => ∃ e e' k : ℤ,
      Canon.HasEulerChar (G.below τ) (χ₀ + (e + k)) ∧
      Canon.HasEulerChar (G'.below τ) (χ₀' + (e' + k)) ∧
      IsHeldBy N (flatPower N side) (flatPower N side') G c r a τ A₀ o ρ m₀ e e' φ φ')
    ⟨0, 0, 0, by simpa using hχ₀, by simpa using hχ₀', hstart⟩ ?_ hδ ?_ ?_ hφ hφ'
  · -- over a column of the disc
    intro s t has htb hcol hcol' X X' Y Y' hs hs' ψ ψ' hψ hψ' φ φ'
      ⟨e, e', k, hχ, hχ', hheld⟩
    have ht := hψ.isSliceAt_right
    have ht' := hψ'.isSliceAt_right
    have htab : t ∈ Icc a b := ⟨has.trans hcol.lt.le, htb⟩
    have value : ∀ {T : Canon.LinkCobordism L₀ L₁} {Z W : Canon.DrawnDiagram} {sd : Bool}
        {η : obj N Z ⟶ obj N W}, T.IsFine →
        (ColumnRule.theory (obj N) (loc N) (rel N)).HasSmallValues T →
        (ColumnRule.theory (obj N) (loc N) (rel N)).ColumnsAbsorb T →
        (∀ p ∈ T.columnPiece c r a b,
          if sd then ¬ IsLocalMaxOn (fun q : Canon.SpaceTime => q.2) T.carrier p
          else ¬ IsLocalMinOn (fun q : Canon.SpaceTime => q.2) T.carrier p) →
        T.IsColumn c r s t → T.IsSliceAt s Z.link → T.IsSliceAt t W.link →
        (ColumnRule.theory (obj N) (loc N) (rel N)).HasValue T s Z t W η →
        ∀ {χ : ℤ}, Canon.HasEulerChar (T.below s) χ →
          ∃ e₁, Canon.HasEulerChar (T.below t) (χ + e₁) ∧
            ∀ K : T.ColumnCut c r s t Z.drawing W.drawing,
              IsLocalBy (sidedNormal N sd) K s t e₁ η := by
      intro T Z W sd η hT₀ hE₀ hAb₀ hsd hc hZ hW hη χ hχ₁
      have step : ∀ K : T.ColumnCut c r s t Z.drawing W.drawing,
          ∃ e₁, Canon.HasEulerChar (T.below t) (χ + e₁) ∧
            IsLocalBy (sidedNormal N sd) K s t e₁ η := fun K => by
        obtain ⟨δ₁, hδ₁, hloc⟩ := exists_isLocalBy_sided hC hL hA hT hR hP hQ hS hT₀ hsd has htb
          hc hZ hW K
        obtain ⟨η₁, hη₁⟩ := hE₀ δ₁ 0 hδ₁ s t Z W hc.lt.le (fun _ => hc.subset) hZ hW
        obtain rfl : η = η₁ := hη.unique hΘ hE₀ hAb₀ hη₁
        obtain ⟨e₁, he₁, hl⟩ := hloc η hη₁
        exact ⟨e₁, he₁ χ hχ₁, hl⟩
      obtain ⟨K⟩ := hc.exists_columnCut hZ hW Z.drawing W.drawing
      obtain ⟨e₁, he₁, -⟩ := step K
      refine ⟨e₁, he₁, fun K' => ?_⟩
      obtain ⟨e₂, he₂, hl⟩ := step K'
      obtain rfl : e₂ = e₁ :=
        add_left_cancel (he₂.eulerCharacteristic_eq.symm.trans he₁.eulerCharacteristic_eq)
      exact hl
    obtain ⟨e₁, hχ₁, hloc⟩ := value hG hE hAb hside hcol hs ht hψ hχ
    obtain ⟨e₁', hχ₁', hloc'⟩ := value hG' hE' hAb' hside' hcol' hs' ht' hψ' hχ'
    refine ⟨e + e₁, e' + e₁', k, ?_, ?_, IsHeldBy.column hC hT hX hcol hcol' (hp.agreeOff _) has
      hs hs' ht ht' ?_ ?_ hloc hloc' hheld⟩
    · convert hχ₁ using 1
      ring
    · convert hχ₁' using 1
      ring
    · exact fun A B _ _ _ _ _ _ hd hag hf hg => ⟨hf.1, count h htab ht hd hag.2.2.2.2.2.2.1,
        IsSidedNormal.compose A.uncoloured hf.2.2 hg⟩
    · exact fun A B _ _ _ _ _ _ hd hag hf hg => ⟨hf.1, count h' htab ht' hd hag.2.2.2.2.2.2.1,
        IsSidedNormal.compose A.uncoloured hf.2.2 hg⟩
  · -- apart from the disc
    intro s t x r' j has htb hdisj hc hc' hsm hsm' hgen X X' hs hs' φ φ'
      ⟨e, e', k, hχ, hχ', hheld⟩
    obtain ⟨Y, Y', ψ, ψ', hψ, hψ', hnext⟩ :=
      houter has htb hdisj hc hc' hsm hsm' hgen hU hdisc hfit hplain hs hs' hheld
    refine ⟨Y, Y', ψ, ψ', hψ, hψ', e, e', k + j, ?_, ?_, hnext⟩
    · convert hc.hasEulerChar_below hG hχ using 1
      ring
    · convert hc'.hasEulerChar_below hG' hχ' using 1
      ring
  · -- at the last time
    rintro φ φ' ⟨e, e', k, hχ, hχ', hheld⟩
    obtain rfl : e = e' := add_right_cancel (hp.eq_of_hasEulerChar_below hχ₀ hχ fun χ hχ'' => by
      obtain rfl := hχ''.eulerCharacteristic_eq.symm.trans hχ₀'.eulerCharacteristic_eq
      exact hχ')
    refine IsHeldBy.eq hC hL hT hp hV (fun {E A A' m f γ F f'} _ hdisc' hrimE hrim hag hin hf hγ
      hhom hf' hFT hF' => ?_) hheld
    have hsF := (hf.2.2.compose A.uncoloured (hγ.isSidedNormal side)).of_isHomotopic hhom
    rw [add_zero] at hsF
    obtain ⟨p, hp₁, hFn⟩ := hsF.exists_isRootNormal hag.2.2.2.1 A'.uncoloured
    obtain ⟨q, hq₁, hf'n⟩ := hf'.2.2.exists_isRootNormal hag.2.2.2.1 A'.uncoloured
    obtain rfl : p = q := by omega
    exact hF h hU hV hρ hdisc hdisc' hfit hrim₀ hrimE hrim hag hin _ p F f' hFT hF' hFn hf'n

end FloerLinks.LocalMaps

end
