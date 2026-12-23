/-
Tangle maps held over an isotopy window are told by the power of their root value.
-/
import Canon.FoamCategories.Ball.Proofs.RigidDescending
import Canon.FoamCategories.Ball.Proofs.WindowHeld
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.Listing

/-!
# Rigidity over isotopy windows

Over an isotopy window the first tangle with the outside of the last slice is the first slice of a
column of the disc without critical points that ends at the last slice: the surface inside, pushed
along by a motion of the rim, next to the last slice at rest outside.  Its equivalence takes the
tangle maps of the pair to those of the last slice with itself, and this slice descends.

## Main definitions

* `FloerLinks.LocalMaps.HasSplicedWindows`: the column exists.

## Main results

* `FloerLinks.LocalMaps.isRigidAt_of_isLocalEquiv`: an equivalence onto a rigid slice makes a
  pair rigid.
* `FloerLinks.LocalMaps.isRigidAt_of_isIsotopyWindow`: **rigidity over isotopy windows.**
-/

noncomputable section

open CategoryTheory FoamCat Set Canon.LinkCobordism

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- Over an isotopy window a diagram with the inside of a drawing of the first slice and the
outside of one of the last, the ends on the rim following the surface and the crossings inside
having their ends in the open disc, draws the first slice of a column of the disc without critical
points that ends at the last slice, adapted with the drawing of that. -/
def HasSplicedWindows : Prop :=
  ∀ {L₀ L₁ : Canon.Link} {G : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ},
    G.IsFine → G.IsGenericOver a univ → G.IsGenericOver b univ → G.IsIsotopyWindow c r a b →
    ∀ {U V : Canon.DrawnDiagram}, G.IsSliceAt a U.link → G.IsSliceAt b V.link →
    ∀ {A₀ : Drawn U.link} {A : Drawn V.link} {E : GlFoam.DrawnDiagram} {o : ℝ × ℝ} {ρ : ℝ}
      {m₀ m : ℕ}, 0 < ρ → A₀.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r →
      A.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r →
      RimFollows G c r a b A₀ A →
      FitsDisc A₀.diagram (Canon.roundDisc o ρ) m₀ →
      (∀ x : Fin A₀.diagram.numCrossings, m₀ ≤ (x : ℕ) →
        FoamCat.corners A₀.diagram x ⊆ interior (Canon.roundDisc o ρ)) →
      TouchesRimAtEnds A₀.diagram (Canon.roundDisc o ρ) →
      TouchesRimAtEnds E (Canon.roundDisc o ρ) →
      TouchesRimAtEnds A.diagram (Canon.roundDisc o ρ) →
      AgreeOutside E A.diagram (Canon.roundDisc o ρ) m →
      SameInside A₀.diagram E (Canon.roundDisc o ρ) m₀ m →
        ∃ (H : Canon.DrawnDiagram) (T : Canon.LinkCobordism H.link V.link) (B : Drawn H.link)
          (K : T.ColumnCut c r 0 1 H.drawing V.drawing),
          T.IsFine ∧ (∀ p ∈ T.carrier, ¬ T.IsCriticalPoint p) ∧ T.IsColumn c r 0 1 ∧
          B.diagram = E ∧ SectionsAdapted K 0 1 B A o ρ m

variable {N : ℕ} {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ}
  {X Y : Canon.DrawnDiagram}

/-- **An equivalence onto a rigid slice makes the pair of adapted drawings rigid** in degree
zero. -/
theorem isRigidAt_of_isLocalEquiv (hC : HasComparisons N) (hT : HasTangleAlgebra N)
    (hcol : T.IsColumn c r a b) (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link)
    {K : T.ColumnCut c r a b X.drawing Y.drawing} {φ : obj N X ⟶ obj N Y}
    (hφ : IsLocalEquiv (K.start hcol hX) (K.finish hcol hY) φ) (h : IsRigidSlice N Y c r)
    {A : Drawn X.link} {B : Drawn Y.link} {o : ℝ × ℝ} {ρ : ℝ} {m : ℕ}
    (hAB : SectionsAdapted K a b A B o ρ m) :
    TangleMaps.IsRigidAt N A.diagram B.diagram (Canon.roundDisc o ρ) m ((1 - (N : ℤ)) * 0) := by
  have hBB : IsSelfAdapted c r B o ρ m := ⟨hAB.radius_pos, hAB.agree.symm.trans hAB.agree,
    hAB.rim', hAB.rim', hAB.chart_disc', hAB.chart_disc', fun i => i.elim, fun i => i.elim⟩
  obtain ⟨hloc, χ, hχ, hφχ, -⟩ := hφ
  obtain ⟨f₀, α, β, -, -, hα, hβ, ef⟩ := hloc A B o ρ m hAB
  obtain ⟨g, β', α', hg, ⟨q, -, -, hq⟩, hβ', hα', eg⟩ := hχ B A o ρ m (SectionsAdapted.symm hAB)
  obtain rfl := hC.unique X.drawing.generic hα hα'
  obtain rfl := hC.unique Y.drawing.generic hβ hβ'
  -- the map back has a left inverse
  have hepi : Epi (FoamKom.homMk (X := B.kom N) (Y := A.kom N) g) := by
    let i := comparisonIso hC X.drawing.generic (drawn X) A
    have hi : α = i.hom :=
      hC.unique X.drawing.generic hα (isComparison_comparisonIso hC X.drawing.generic _ _)
    have e : FoamKom.homMk (X := A.kom N) (Y := B.kom N) f₀ ≫ FoamKom.homMk g = 𝟙 _ := by
      subst hi
      rw [← cancel_epi i.hom, ← Category.assoc, ← ef, Category.assoc, ← eg, reassoc_of% hφχ,
        Category.comp_id]
    exact SplitEpi.epi ⟨FoamKom.homMk f₀, e⟩
  intro p f f' hf hf' hfn hfn'
  have key : ∀ {k : GradedChainMap N A.diagram B.diagram ((1 - (N : ℤ)) * 0)},
      TangleMaps.IsTangleMap (Canon.roundDisc o ρ) m k → TangleMaps.IsRootNormal p k →
      ∃ k' : GradedChainMap N B.diagram B.diagram ((1 - (N : ℤ)) * 0),
        TangleMaps.IsTangleMap (Canon.roundDisc o ρ) m k' ∧ TangleMaps.IsRootNormal (q + p) k' ∧
          FoamKom.IsHomotopic k' (FoamKom.compose g k) := fun hk hkn => by
    obtain ⟨k', hk', hh⟩ := exists_isTangleMap_of_eq
      (show (1 - (N : ℤ)) * 0 + (1 - (N : ℤ)) * 0 = (1 - (N : ℤ)) * 0 by ring)
      (hT.compose hAB.rim hg hk)
    exact ⟨k', hk', ((hq rfl).compose_isRootNormal A.uncoloured B.uncoloured hkn).of_isHomotopic
      B.uncoloured hh, hh⟩
  obtain ⟨k, hk, hkn, hkh⟩ := key hf hfn
  obtain ⟨k', hk', hkn', hkh'⟩ := key hf' hfn'
  have e := (FoamKom.homMk_eq_iff (X := B.kom N) (Y := B.kom N)).2
    ((hkh.symm.trans (h B o ρ m hBB (q + p) k k' hk hk' hkn hkn')).trans hkh')
  rw [FoamKom.homMk_compose (Y := A.kom N), FoamKom.homMk_compose (Y := A.kom N), cancel_epi] at e
  exact (FoamKom.homMk_eq_iff (X := A.kom N) (Y := B.kom N)).1 e

/-- **Over an isotopy window a diagram with the first inside and the last outside is rigid with
the last slice**, where descending slices are rigid. -/
theorem isRigidAt_of_isIsotopyWindow (hC : HasComparisons N) (hL : HasLocalComparisons N)
    (hA : HasAdaptedDrawings) (hT : HasTangleAlgebra N) (hR : HasMissedRigidity N)
    (hM : HasMoveEquivs N) (hS : HasSplicedWindows)
    (hdesc : ∀ {W : Canon.DrawnDiagram} {c : ℝ × ℝ} {r : ℝ} {n : ℕ},
      W.link.DescendingArcs c r n → IsRigidSlice N W c r)
    {G : Canon.LinkCobordism L₀ L₁} (hG : G.IsFine) (hga : G.IsGenericOver a univ)
    (hgb : G.IsGenericOver b univ) (hwin : G.IsIsotopyWindow c r a b)
    {U V : Canon.DrawnDiagram} (hU : G.IsSliceAt a U.link) (hV : G.IsSliceAt b V.link)
    {A₀ : Drawn U.link} {A : Drawn V.link} {E : GlFoam.DrawnDiagram} {o : ℝ × ℝ} {ρ : ℝ}
    {m₀ m : ℕ} (hρ : 0 < ρ) (hdisc₀ : A₀.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (hdisc : A.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (hfollow : RimFollows G c r a b A₀ A)
    (hfit : FitsDisc A₀.diagram (Canon.roundDisc o ρ) m₀)
    (hplain : ∀ x : Fin A₀.diagram.numCrossings, m₀ ≤ (x : ℕ) →
      FoamCat.corners A₀.diagram x ⊆ interior (Canon.roundDisc o ρ))
    (hrim₀ : TouchesRimAtEnds A₀.diagram (Canon.roundDisc o ρ))
    (hrimE : TouchesRimAtEnds E (Canon.roundDisc o ρ))
    (hrim : TouchesRimAtEnds A.diagram (Canon.roundDisc o ρ))
    (hag : AgreeOutside E A.diagram (Canon.roundDisc o ρ) m)
    (hin : SameInside A₀.diagram E (Canon.roundDisc o ρ) m₀ m) :
    TangleMaps.IsRigidAt N E A.diagram (Canon.roundDisc o ρ) m ((1 - (N : ℤ)) * 0) := by
  obtain ⟨H, S, B, K, hfine, hreg, hcol, rfl, hBA⟩ := hS hG hga hgb hwin hU hV hρ hdisc₀ hdisc
    hfollow hfit hplain hrim₀ hrimE hrim hag hin
  obtain ⟨δ, hδ, hloc⟩ :=
    exists_isLocalEquiv_of_isColumn hC hL hA hT hR hfine hcol S.slice_zero S.slice_one K
  obtain ⟨φ, hφ⟩ := hasSmallValues_equivTheory hC hL (isLawfulData hC hL hA hasCarriers hR) hM
    hfine hreg δ 0 hδ 0 1 H V zero_le_one (fun _ => le_rfl) S.slice_zero S.slice_one
  have hb : b ∈ Icc a b := right_mem_Icc.2 hwin.lt.le
  obtain ⟨n, ⟨arcs⟩⟩ := IsSteadilyDescendingOver.exists_descendingArcs hwin.descending_end hV
    hwin.radius_pos (fun p hp hpt => hwin.rim_transverse p hp (hpt.symm ▸ hb))
    (fun p hp q hq hpt => hwin.rim_injective p hp q hq (hpt.symm ▸ hb))
  exact isRigidAt_of_isLocalEquiv hC hT hcol S.slice_zero S.slice_one (hloc φ hφ) (hdesc arcs) hBA

end FloerLinks.LocalMaps

end
