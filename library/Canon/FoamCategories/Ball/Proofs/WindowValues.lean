/-
Fine surfaces that differ in one window have one value.
-/
import Canon.FoamCategories.Ball.Proofs.AdaptedDrawings
import Canon.FoamCategories.Ball.Proofs.LocalMapsCarriers
import Canon.FoamCategories.Ball.Proofs.LocalMapsLaws
import Canon.FoamCategories.Ball.Proofs.WindowHeld
import Canon.Lemmas.FloerLinks.MorseFlat.RimBounds
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.WindowStretch
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.PairStretch
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.WindowPairEuler
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.WindowSteps

/-!
# Window neighbours have one value

Over the time of a pair of isotopy or layered Morse windows the values of the two surfaces are
held outside the disc: over a column of the disc by the local maps of the two, and apart from it
by one map.  The Euler characteristics below change alike, so at the last time the two tangle maps
have one degree, and by rigidity they are homotopic.

## Main results

* `FloerLinks.LocalMaps.eq_of_windowStep`: fine neighbours have one value.
-/

noncomputable section

open CategoryTheory FoamCat Set Canon.LinkCobordism

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3

variable {N : ℕ} {L₀ L₁ : Canon.Link} {G G' : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ}
  {r a b s t : ℝ} {o : ℝ × ℝ} {ρ : ℝ} {m m₀ : ℕ} {U V X X' Y Y' : Canon.DrawnDiagram}
  {A₀ : Drawn U.link}

/-- A point off the open disc is at one place in twins. -/
theorem IsTwin.chart_symm_eq {L L' : Canon.Link} {A : Drawn L} {A' : Drawn L'}
    (h : IsTwin c r A A' o ρ m) (hr : 0 < r) {P : ℝ × ℝ} (hP : P ∉ Canon.openRoundDisc c r) :
    A'.chart (A.chart.symm P) = P := by
  rw [← h.eqOn (x := A.chart.symm P) fun hx => hP ?_, Homeomorph.apply_symm_apply]
  have hint : A.chart.symm P ∈ interior (Canon.roundDisc o ρ) :=
    (MorseFlat.mem_interior_iff_discFun h.radius_pos.ne').2 (sub_neg.2 hx)
  have := mem_image_of_mem A.chart hint
  rw [A.chart.image_interior, h.chart_disc, Homeomorph.apply_symm_apply] at this
  exact sub_neg.1 ((MorseFlat.mem_interior_iff_discFun hr.ne').1 this)

/-- The degree that is passed is one. -/
theorem hasLocalDegree_unique {T : Canon.LinkCobordism L₀ L₁} {d e e' : ℤ} {u v : ℝ}
    (h : T.HasLocalDegree d c r u v e) (h' : T.HasLocalDegree d c r u v e') : e = e' := by
  rcases h with ⟨h, he⟩ | ⟨⟨p, hp, hpc⟩, he⟩ <;>
    rcases h' with ⟨h', he'⟩ | ⟨⟨q, hq, hqc⟩, he'⟩
  exacts [he.trans he'.symm, absurd hqc (h q hq), absurd hpc (h' p hp), he.trans he'.symm]

/-- At the first time of a window the identity is held by a drawing of the slice. -/
theorem exists_isHeld (hC : HasComparisons N) (hL : HasLocalComparisons N)
    (hp : IsWindowPair G G' c r a b) (hU : G.IsSliceAt a U.link) :
    ∃ (A₀ : Drawn U.link) (o : ℝ × ℝ) (ρ : ℝ) (m₀ : ℕ),
      0 < ρ ∧ A₀.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r ∧
        FitsDisc A₀.diagram (Canon.roundDisc o ρ) m₀ ∧
        TouchesRimAtEnds A₀.diagram (Canon.roundDisc o ρ) ∧
        (∀ x : Fin A₀.diagram.numCrossings, m₀ ≤ (x : ℕ) →
          FoamCat.corners A₀.diagram x ⊆ interior (Canon.roundDisc o ρ)) ∧
        IsHeld N G c r a a A₀ o ρ m₀ 0 0 (𝟙 (obj N U)) (𝟙 (obj N U)) := by
  obtain ⟨hw, -⟩ := hp.isWindow
  obtain ⟨u, -, ⟨hcol, -⟩, -⟩ := hp.exists_stretches
  obtain ⟨W, hW⟩ :=
    exists_drawnDiagram (T := G) (hcol.subset (right_mem_Icc.2 hcol.lt.le)) hcol.generic_end
  obtain ⟨K⟩ := hcol.exists_columnCut hU hW U.drawing W.drawing
  obtain ⟨A₀, m₀, hfit, himg, hrim₀, hplain⟩ := exists_drawn_fitsDisc U.drawing.generic
    (Adapted.crossesRim_slice hcol (left_mem_Icc.2 hcol.lt.le) hU)
  have hself : AgreeOutside A₀.diagram A₀.diagram (Canon.roundDisc c r) m₀ :=
    Adapted.agreeOutside_self hcol.radius_pos A₀.uncoloured hfit
  obtain ⟨f, hf, hfp, hcmp⟩ := hL (K.start hcol hU) (A := A₀) (B := A₀)
    (⟨hcol.radius_pos, hself, hrim₀, hrim₀, himg, himg,
      fun _ => A₀.chart.apply_symm_apply _,
      fun _ => A₀.chart.toEquiv.image_symm_image _⟩ : SectionsAdapted K a a A₀ A₀ c r m₀)
  have hid : FoamKom.homMk f = 𝟙 (A₀.kom N) := hC.unique U.drawing.generic hcmp (.refl A₀)
  obtain ⟨α, hα⟩ := hC.exists_comparison U.drawing.generic (drawn U) A₀
  obtain ⟨n, e, he⟩ := hw.exists_isRimList (left_mem_Icc.2 hw.lt.le) hU
  have hrim : G.IsRimMotion c r a a e e := isRimMotion_refl fun j => ⟨by
      obtain ⟨i, u, hu, -⟩ := he.1 j
      exact hU.1.symm.subset (hu ▸ mem_iUnion.2 ⟨i, u, rfl⟩),
    le_antisymm (he.mem_roundDisc j) (not_lt.1 (he.notMem_openRoundDisc j))⟩
  exact ⟨A₀, c, r, m₀, hcol.radius_pos, himg, hfit, hrim₀, hplain, A₀, A₀, A₀.diagram,
    m₀, α, f, f, α, α,
    ⟨hcol.radius_pos, hself, hrim₀, hrim₀, himg, himg, eqOn_refl _ _⟩,
    ⟨n, e, e, he, he, hrim, fun _ => A₀.chart.apply_symm_apply _⟩,
    TangleMaps.sameInside_refl _ _ _, hself, hrim₀, hf, hfp, hf, hfp, hα, hα,
    by rw [hid, Category.id_comp, Category.comp_id],
    by rw [hid, Category.id_comp, Category.comp_id]⟩

/-- Pairs held with properties go on over a column of the disc, followed by morphisms that are
local by tangle maps whose composites keep the properties. -/
theorem IsHeldBy.column (hC : HasComparisons N) (hT : HasTangleAlgebra N) (hX : HasTwinExtensions)
    {P P' Q Q' : MapProperty N} (hG₀ : G.IsColumn c r s t) (hG₁ : G'.IsColumn c r s t)
    (hag : AgreeOff G G' c r (Icc s t)) (has : a ≤ s) (hs : G.IsSliceAt s X.link)
    (hs' : G'.IsSliceAt s X'.link) (ht : G.IsSliceAt t Y.link) (ht' : G'.IsSliceAt t Y'.link)
    {e e' e₁ e₁' : ℤ}
    (hP : ∀ (A : Drawn X.link) (B : Drawn Y.link) {E : GlFoam.DrawnDiagram} {m : ℕ} {d d' : ℤ}
      {f : GradedChainMap N E A.diagram d} {g : GradedChainMap N A.diagram B.diagram d'},
      B.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r →
      AgreeOutside A.diagram B.diagram (Canon.roundDisc o ρ) m →
      P m e f → Q m e₁ g → P m (e + e₁) (FoamKom.compose f g))
    (hP' : ∀ (A : Drawn X'.link) (B : Drawn Y'.link) {E : GlFoam.DrawnDiagram} {m : ℕ} {d d' : ℤ}
      {f : GradedChainMap N E A.diagram d} {g : GradedChainMap N A.diagram B.diagram d'},
      B.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r →
      AgreeOutside A.diagram B.diagram (Canon.roundDisc o ρ) m →
      P' m e' f → Q' m e₁' g → P' m (e' + e₁') (FoamKom.compose f g))
    {φ : obj N U ⟶ obj N X} {φ' : obj N U ⟶ obj N X'}
    {ψ : obj N X ⟶ obj N Y} {ψ' : obj N X' ⟶ obj N Y'}
    (hψ : ∀ K : G.ColumnCut c r s t X.drawing Y.drawing, IsLocalBy Q K s t e₁ ψ)
    (hψ' : ∀ K : G'.ColumnCut c r s t X'.drawing Y'.drawing, IsLocalBy Q' K s t e₁' ψ')
    (h : IsHeldBy N P P' G c r a s A₀ o ρ m₀ e e' φ φ') :
    IsHeldBy N P P' G c r a t A₀ o ρ m₀ (e + e₁) (e' + e₁') (φ ≫ ψ) (φ' ≫ ψ') := by
  obtain ⟨A, A', E, m, μ, f, f', α, α', htw, ⟨n, l₀, l, hl₀, hl, hrim, hch⟩, hin, hag₀, hrimE, hf,
    hfp, hf', hfp', hα, hα', hφ, hφ'⟩ := h
  obtain ⟨K, -, hn, hK⟩ := hG₀.exists_columnCut_of_rim hs ht X.drawing Y.drawing 0 hl
  obtain ⟨K'⟩ := hG₁.exists_columnCut hs' ht' X'.drawing Y'.drawing
  obtain ⟨B, B', hB, hB', htw'⟩ := hX hG₀ hG₁ hag hs hs' ht ht' K K' htw
  obtain ⟨f₁, α₁, β, hf₁, hfp₁, hα₁, hβ, h₁⟩ := hψ K A B o ρ m hB
  obtain ⟨f₁', α₁', β', hf₁', hfp₁', hα₁', hβ', h₁'⟩ := hψ' K' A' B' o ρ m hB'
  obtain rfl := hC.unique X.drawing.generic hα hα₁
  obtain rfl := hC.unique X'.drawing.generic hα' hα₁'
  obtain ⟨F, hF, hFp, eF⟩ := exists_recastBy P
    (show (1 - (N : ℤ)) * e + (1 - (N : ℤ)) * e₁ = (1 - (N : ℤ)) * (e + e₁) by ring) rfl
    (hT.compose htw.rim hf hf₁) (hP A B hB.chart_disc' hB.agree hfp hfp₁)
  obtain ⟨F', hF', hFp', eF'⟩ := exists_recastBy P'
    (show (1 - (N : ℤ)) * e' + (1 - (N : ℤ)) * e₁' = (1 - (N : ℤ)) * (e' + e₁') by ring) rfl
    (hT.compose htw.rim' hf' hf₁') (hP' A' B' hB'.chart_disc' hB'.agree hfp' hfp₁')
  subst hn
  refine ⟨B, B', E, m, μ, F, F', β, β', htw',
    ⟨_, l₀, fun j => Prod.map K.motion.spaceMap id (l j), hl₀, ?_, ?_, fun j => ?_⟩, hin,
    hag₀.trans hB.agree, hrimE, hF, hFp, hF', hFp', hβ, hβ', ?_, ?_⟩
  · have := K.isPiece'.isHoleList (Fin.castAdd K.numOutside 0)
    simp only [Canon.PictureRegion.map, Canon.PictureRegion.ofDisc, Canon.PictureRegion.hole_mk,
      Fin.append_left, Canon.PictureHole.map] at this
    rw [show l = K.hole (Fin.castAdd K.numOutside 0) from funext fun j => (hK j).symm]
    exact this
  · exact hrim.trans (K.motion.isRimMotion_of_keeps hs hG₀.lt.le
      (fun u y => ⟨K.motion.mem_openRoundDisc_iff u y, K.motion.mem_roundDisc_iff u y⟩)
      hl hl.notMem_openRoundDisc) has hG₀.lt.le
  · have := hB.end_eq ⟨Fin.castAdd K.numOutside 0, j⟩
    simp only [ColumnCut.holeAt, ColumnMotion.spaceAt_start, ColumnMotion.spaceAt_end,
      Prod.map_fst, id_eq] at this
    have hj := hK j
    rw [Fin.cast_eq_self] at hj
    rw [hj, ← hch j, Homeomorph.symm_apply_apply] at this
    exact this
  · rw [eF, FoamKom.homMk_compose (Y := A.kom N), Category.assoc, h₁, ← Category.assoc, hφ,
      Category.assoc]
  · rw [eF', FoamKom.homMk_compose (Y := A'.kom N), Category.assoc, h₁', ← Category.assoc, hφ',
      Category.assoc]

/-- Held pairs go on over a column of the disc, followed by local morphisms of the two. -/
theorem IsHeld.column (hC : HasComparisons N) (hT : HasTangleAlgebra N) (hX : HasTwinExtensions)
    (hG₀ : G.IsColumn c r s t) (hG₁ : G'.IsColumn c r s t) (hag : AgreeOff G G' c r (Icc s t))
    (has : a ≤ s) (hs : G.IsSliceAt s X.link) (hs' : G'.IsSliceAt s X'.link)
    (ht : G.IsSliceAt t Y.link) (ht' : G'.IsSliceAt t Y'.link)
    {e e' e₁ e₁' : ℤ} (he : e = 0 ∨ e₁ = 0) (he' : e' = 0 ∨ e₁' = 0)
    {φ : obj N U ⟶ obj N X} {φ' : obj N U ⟶ obj N X'}
    {ψ : obj N X ⟶ obj N Y} {ψ' : obj N X' ⟶ obj N Y'}
    (hψ : ∀ K : G.ColumnCut c r s t X.drawing Y.drawing,
      locS N (K.start hG₀ hs) (K.finish hG₀ ht) e₁ ψ)
    (hψ' : ∀ K : G'.ColumnCut c r s t X'.drawing Y'.drawing,
      locS N (K.start hG₁ hs') (K.finish hG₁ ht') e₁' ψ')
    (h : IsHeld N G c r a s A₀ o ρ m₀ e e' φ φ') :
    IsHeld N G c r a t A₀ o ρ m₀ (e + e₁) (e' + e₁') (φ ≫ ψ) (φ' ≫ ψ') :=
  IsHeldBy.column hC hT hX (Q := powerNormal N) (Q' := powerNormal N) hG₀ hG₁ hag has hs hs' ht ht'
    (fun A B _ _ _ _ _ _ _ _ hf hg => IsPowerNormal.compose A.uncoloured B.uncoloured he hf hg)
    (fun A B _ _ _ _ _ _ _ _ hf hg => IsPowerNormal.compose A.uncoloured B.uncoloured he' hf hg)
    hψ hψ' h

/-- At the last time of a window pairs held with properties to one link are equal, where the maps
with the properties, compared, are homotopic. -/
theorem IsHeldBy.eq (hC : HasComparisons N) (hL : HasLocalComparisons N)
    (hT : HasTangleAlgebra N) {P P' : MapProperty N} (hp : IsWindowPair G G' c r a b)
    (hV : G.IsSliceAt b V.link) {e : ℤ}
    (hend : ∀ {E : GlFoam.DrawnDiagram} {A A' : Drawn V.link} {m : ℕ}
      {f : GradedChainMap N E A.diagram ((1 - (N : ℤ)) * e)}
      {γ : GradedChainMap N A.diagram A'.diagram ((1 - (N : ℤ)) * 0)}
      {F f' : GradedChainMap N E A'.diagram ((1 - (N : ℤ)) * e)},
      RimFollows G c r a b A₀ A' → A'.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r →
      TouchesRimAtEnds E (Canon.roundDisc o ρ) →
      TouchesRimAtEnds A'.diagram (Canon.roundDisc o ρ) →
      AgreeOutside E A'.diagram (Canon.roundDisc o ρ) m →
      SameInside A₀.diagram E (Canon.roundDisc o ρ) m₀ m → P m e f → IsPowerNormal 0 γ →
      FoamKom.IsHomotopic F (FoamKom.compose f γ) → P' m e f' →
      TangleMaps.IsTangleMap (Canon.roundDisc o ρ) m F →
      TangleMaps.IsTangleMap (Canon.roundDisc o ρ) m f' → FoamKom.IsHomotopic F f')
    {φ φ' : obj N U ⟶ obj N V} (h : IsHeldBy N P P' G c r a b A₀ o ρ m₀ e e φ φ') : φ = φ' := by
  obtain ⟨A, A', E, m, μ, f, f', α, α', htw, hfollow, hin, hag, hrimE, hf, hfp, hf', hfp', hα, hα',
    hφ, hφ'⟩ := h
  -- the twins are compared by a tangle map
  obtain ⟨-, u, -, ⟨hcol, -⟩, -⟩ := hp.exists_stretches
  obtain ⟨W, hWs⟩ :=
    exists_drawnDiagram (T := G) (hcol.subset (left_mem_Icc.2 hcol.lt.le)) hcol.generic_start
  obtain ⟨K⟩ := hcol.exists_columnCut hWs hV W.drawing V.drawing
  have hsec : SectionsAdapted K b b A A' o ρ m := by
    refine ⟨htw.radius_pos, htw.agree, htw.rim, htw.rim', htw.chart_disc, htw.chart_disc',
      fun x => htw.chart_symm_eq hcol.radius_pos ?_, fun q => ?_⟩
    · change ((K.motion.spaceAt b (K.hole x.1 x.2).1 0, K.motion.spaceAt b (K.hole x.1 x.2).1 1) :
        ℝ × ℝ) ∉ _
      rw [K.motion.spaceAt_shadow, K.motion.planeAt_mem_openRoundDisc_iff]
      exact K.hole_notMem x.1 x.2
    · have key : ∀ P ∈ planeProj '' K.circleAt b q, A'.chart (A.chart.symm P) = P := by
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        refine htw.chart_symm_eq hcol.radius_pos ?_
        change ((K.motion.spaceAt b x 0, K.motion.spaceAt b x 1) : ℝ × ℝ) ∉ _
        rw [K.motion.spaceAt_shadow, K.motion.planeAt_mem_openRoundDisc_iff]
        obtain ⟨i, hi, hout⟩ := K.circle_spec q
        obtain ⟨u, rfl⟩ := hi ▸ hx
        exact fun hlt => hout u (le_of_lt (α := ℝ) hlt)
      rw [← image_comp]
      exact (image_congr key).trans (image_id' _)
  obtain ⟨γ, hγ, hγp, hcmp⟩ := hL (K.finish hcol hV) hsec
  obtain ⟨F, hF, -, eF⟩ := exists_recastBy (fun _ _ _ _ _ _ => True) (e₀ := e)
    (show (1 - (N : ℤ)) * e + (1 - (N : ℤ)) * 0 = (1 - (N : ℤ)) * e by ring) rfl
    (hT.compose htw.rim hf hγ) trivial
  have hend' := hend (f := f) (γ := γ) (F := F) (f' := f') ?_ htw.chart_disc' hrimE htw.rim'
    (hag.trans htw.agree) hin hfp hγp
    ((FoamKom.homMk_eq_iff (X := (⟨E⟩ : FoamKom N)) (Y := A'.kom N)).1 eF) hfp' hF hf'
  · have hh := (FoamKom.homMk_eq_iff (X := (⟨E⟩ : FoamKom N)) (Y := A'.kom N)).2 hend'
    obtain rfl : α' = α ≫ FoamKom.homMk γ := hC.unique V.drawing.generic hα' (hα.trans hcmp)
    let i := comparisonIso hC V.drawing.generic (drawn V) A'
    have hi : α ≫ FoamKom.homMk γ = i.hom := hC.unique V.drawing.generic hα'
      (isComparison_comparisonIso hC V.drawing.generic _ _)
    rw [← Iso.cancel_iso_hom_right φ φ' i, ← hi, hφ', ← hh, eF,
      FoamKom.homMk_compose (Y := A.kom N), ← Category.assoc, hφ, Category.assoc]
  obtain ⟨n, l₀, l, hl₀, hl, hrim, hch⟩ := hfollow
  refine ⟨n, l₀, l, hl₀, hl, hrim, fun j => ?_⟩
  rw [← A.chart.symm_apply_apply (A₀.chart.symm _), hch j]
  exact htw.chart_symm_eq hcol.radius_pos (hl.notMem_openRoundDisc j)

/-- At the last time of a window held morphisms of one degree to one link are equal. -/
theorem IsHeld.eq (hC : HasComparisons N) (hL : HasLocalComparisons N)
    (hT : HasTangleAlgebra N) (hW : HasHeldRigidity N) (hp : IsWindowPair G G' c r a b)
    (hG : G.IsFine) (hkind : G.IsIsotopyWindow c r a b ∨ G.IsLayeredWindow c r a b) {d e : ℤ}
    (hdeg : ∀ p ∈ G.columnPiece c r a b, G.IsCriticalPoint p →
      d = 1 ∧ (IsLocalMinOn (fun q : Canon.SpaceTime => q.2) G.carrier p ∨
          IsLocalMaxOn (fun q : Canon.SpaceTime => q.2) G.carrier p) ∨
        d = -1 ∧ ¬ IsLocalMinOn (fun q : Canon.SpaceTime => q.2) G.carrier p ∧
          ¬ IsLocalMaxOn (fun q : Canon.SpaceTime => q.2) G.carrier p)
    (he : G.HasLocalDegree d c r a b e) (hU : G.IsSliceAt a U.link) (hV : G.IsSliceAt b V.link)
    (hρ : 0 < ρ) (hdisc : A₀.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (hfit : FitsDisc A₀.diagram (Canon.roundDisc o ρ) m₀)
    (hplain : ∀ x : Fin A₀.diagram.numCrossings, m₀ ≤ (x : ℕ) →
      FoamCat.corners A₀.diagram x ⊆ interior (Canon.roundDisc o ρ))
    (hrim₀ : TouchesRimAtEnds A₀.diagram (Canon.roundDisc o ρ))
    {φ φ' : obj N U ⟶ obj N V} (h : IsHeld N G c r a b A₀ o ρ m₀ e e φ φ') : φ = φ' := by
  refine IsHeldBy.eq hC hL hT hp hV (fun {E A A' m f γ F f'} hfollow hdisc' hrimE hrim hag hin hf
    hγ hhom hf' hF hF' => ?_) h
  obtain ⟨p, hp₁, hfn, -⟩ := IsPowerNormal.compose A.uncoloured A'.uncoloured (.inr rfl) hf hγ
  obtain ⟨q, hq₁, hf'n, -⟩ := hf'
  obtain rfl : p = q := by omega
  exact hW hG hp.generic_start.1 hp.generic_end.1 hkind hdeg he hU hV hρ hdisc hdisc' hfollow hfit
    hplain hrim₀ hrimE hrim hag hin p F f' hF hF' (hfn.of_isHomotopic A'.uncoloured hhom) hf'n

/-- Values in a pair of windows with at most one critical point each are equal. -/
private theorem eq_of_kinds (hC : HasComparisons N) (hL : HasLocalComparisons N)
    (hA : HasAdaptedDrawings) (hT : HasTangleAlgebra N) (hR : HasMissedRigidity N)
    (he : ColumnRule.HasEventMaps (obj N) (loc N)) (hX : HasTwinExtensions)
    (hO : HasApartHeld N) (hW : HasHeldRigidity N) (hG : G.IsFine) (hG' : G'.IsFine)
    (hp : IsWindowPair G G' c r a b)
    (hkind : G.IsIsotopyWindow c r a b ∨ G.IsLayeredWindow c r a b) {d d' : ℤ}
    (hone : ∀ p ∈ G.columnPiece c r a b, ∀ q ∈ G.columnPiece c r a b, G.IsCriticalPoint p →
      G.IsCriticalPoint q → p = q)
    (hone' : ∀ p ∈ G'.columnPiece c r a b, ∀ q ∈ G'.columnPiece c r a b, G'.IsCriticalPoint p →
      G'.IsCriticalPoint q → p = q)
    (hdeg : ∀ p ∈ G.columnPiece c r a b, G.IsCriticalPoint p →
      d = 1 ∧ (IsLocalMinOn (fun q : Canon.SpaceTime => q.2) G.carrier p ∨
          IsLocalMaxOn (fun q : Canon.SpaceTime => q.2) G.carrier p) ∨
        d = -1 ∧ ¬ IsLocalMinOn (fun q : Canon.SpaceTime => q.2) G.carrier p ∧
          ¬ IsLocalMaxOn (fun q : Canon.SpaceTime => q.2) G.carrier p)
    (hdeg' : ∀ p ∈ G'.columnPiece c r a b, G'.IsCriticalPoint p →
      d' = 1 ∧ (IsLocalMinOn (fun q : Canon.SpaceTime => q.2) G'.carrier p ∨
          IsLocalMaxOn (fun q : Canon.SpaceTime => q.2) G'.carrier p) ∨
        d' = -1 ∧ ¬ IsLocalMinOn (fun q : Canon.SpaceTime => q.2) G'.carrier p ∧
          ¬ IsLocalMaxOn (fun q : Canon.SpaceTime => q.2) G'.carrier p)
    {χ₀ : ℤ} (hχ₀ : Canon.HasEulerChar (G.below a) χ₀)
    (hU : G.IsSliceAt a U.link) (hU' : G'.IsSliceAt a U.link) (hV : G.IsSliceAt b V.link)
    (hV' : G'.IsSliceAt b V.link) {φ φ' : obj N U ⟶ obj N V}
    (hφ : (ColumnRule.theory (obj N) (loc N) (rel N)).HasValue G a U b V φ)
    (hφ' : (ColumnRule.theory (obj N) (loc N) (rel N)).HasValue G' a U b V φ') : φ = φ' := by
  have hlaw := isLawfulData hC hL hA hasCarriers hR
  have hclosed := isLocalClosed hC hL hA hT hasCarriers hR
  have hΘ := ColumnRule.isLawful_theory hlaw
  have hE := ColumnRule.hasSmallValues_theory hlaw he hG
  have hE' := ColumnRule.hasSmallValues_theory hlaw he hG'
  have hAb : (ColumnRule.theory (obj N) (loc N) (rel N)).ColumnsAbsorb G :=
    ColumnRule.columnsAbsorb_theory hlaw hclosed hG
  have hAb' : (ColumnRule.theory (obj N) (loc N) (rel N)).ColumnsAbsorb G' :=
    ColumnRule.columnsAbsorb_theory hlaw hclosed hG'
  obtain ⟨A₀, o, ρ, m₀, hρ, hdisc, hfit, hrim₀, hplain, hheld₀⟩ := exists_isHeld hC hL hp hU
  obtain ⟨δ, hδ, houter⟩ := hO hG hG' hp
  refine ColumnTheory.eq_of_stretches hΘ hp hE hAb hE' hAb' hU hU' hV hV'
    (fun τ _ _ φ φ' => ∃ e e' k : ℤ, G.HasLocalDegree d c r a τ e ∧
      G'.HasLocalDegree d' c r a τ e' ∧
      (∀ χ, Canon.HasEulerChar (G.below a) χ →
        Canon.HasEulerChar (G.below τ) (χ + (e + k))) ∧
      (∀ χ, Canon.HasEulerChar (G'.below a) χ →
        Canon.HasEulerChar (G'.below τ) (χ + (e' + k))) ∧
      IsHeld N G c r a τ A₀ o ρ m₀ e e' φ φ')
    ⟨0, 0, 0, .inl ⟨fun p hp' hpc => (hp.generic_start.1.1 p
        ⟨hp'.1, le_antisymm hp'.2.2.2 hp'.2.2.1, mem_univ _⟩).1 hpc, rfl⟩,
      .inl ⟨fun p hp' hpc => (hp.generic_start.2.1 p
        ⟨hp'.1, le_antisymm hp'.2.2.2 hp'.2.2.1, mem_univ _⟩).1 hpc, rfl⟩,
      fun χ hχ => by simpa using hχ, fun χ hχ => by simpa using hχ, hheld₀⟩
    ?_ hδ ?_ ?_ hφ hφ'
  · -- over a column of the disc
    intro s t has htb hcol hcol' X X' Y Y' hs hs' ψ ψ' hψ hψ' φ φ'
      ⟨e, e', k, hk, hk', hχ, hχ', hheld⟩
    have ht := hψ.isSliceAt_right
    have ht' := hψ'.isSliceAt_right
    have hone₁ : ∀ p ∈ G.columnPiece c r s t, ∀ q ∈ G.columnPiece c r s t,
        G.IsCriticalPoint p → G.IsCriticalPoint q → p = q := fun p hp q hq =>
      hone p ⟨hp.1, hp.2.1, has.trans hp.2.2.1, hp.2.2.2.trans htb⟩
        q ⟨hq.1, hq.2.1, has.trans hq.2.2.1, hq.2.2.2.trans htb⟩
    have hone₁' : ∀ p ∈ G'.columnPiece c r s t, ∀ q ∈ G'.columnPiece c r s t,
        G'.IsCriticalPoint p → G'.IsCriticalPoint q → p = q := fun p hp q hq =>
      hone' p ⟨hp.1, hp.2.1, has.trans hp.2.2.1, hp.2.2.2.trans htb⟩
        q ⟨hq.1, hq.2.1, has.trans hq.2.2.1, hq.2.2.2.trans htb⟩
    obtain ⟨e₁, he₁, hχ₁⟩ := hcol.exists_hasLocalDegree hG hone₁
      fun p hp => hdeg p ⟨hp.1, hp.2.1, has.trans hp.2.2.1, hp.2.2.2.trans htb⟩
    obtain ⟨e₁', he₁', hχ₁'⟩ := hcol'.exists_hasLocalDegree hG' hone₁'
      fun p hp => hdeg' p ⟨hp.1, hp.2.1, has.trans hp.2.2.1, hp.2.2.2.trans htb⟩
    have hmid : ∀ p ∈ G.columnPiece c r a b, G.IsCriticalPoint p → p.2 ≠ s := fun p hp hpc hps =>
      (hcol.generic_start.1 p ⟨hp.1, hps, mem_univ _⟩).1 hpc
    have hmid' : ∀ p ∈ G'.columnPiece c r a b, G'.IsCriticalPoint p → p.2 ≠ s :=
      fun p hp hpc hps => (hcol'.generic_start.1 p ⟨hp.1, hps, mem_univ _⟩).1 hpc
    refine ⟨e + e₁, e' + e₁', k,
      hk.add he₁ hone hmid le_rfl has hcol.lt.le htb,
      hk'.add he₁' hone' hmid' le_rfl has hcol.lt.le htb, fun χ h => ?_, fun χ h => ?_, ?_⟩
    · convert hχ₁ _ (hχ χ h) using 1
      ring
    · convert hχ₁' _ (hχ' χ h) using 1
      ring
    refine hheld.column hC hT hX hcol hcol' (hp.agreeOff _) has hs hs' ht ht'
      (ColumnRule.eq_zero_or_of_hasLocalDegree hk he₁ hone hmid le_rfl has hcol.lt.le htb)
      (ColumnRule.eq_zero_or_of_hasLocalDegree hk' he₁' hone' hmid' le_rfl has hcol.lt.le htb)
      (fun K => ?_) fun K => ?_
    · obtain ⟨δ₁, hδ₁, hloc⟩ := ColumnRule.exists_locS_of_isColumn hlaw hclosed hG hcol hone₁
        (fun p hp => hdeg p ⟨hp.1, hp.2.1, has.trans hp.2.2.1, hp.2.2.2.trans htb⟩) hs ht K
      obtain ⟨ψ₁, hψ₁⟩ := hE δ₁ 0 hδ₁ s t X Y hcol.lt.le (fun _ => hcol.subset) hs ht
      obtain ⟨e₂, he₂, hl⟩ := hloc ψ₁ hψ₁
      obtain rfl := hasLocalDegree_unique he₁ he₂
      rwa [hψ.unique hΘ hE hAb hψ₁]
    · obtain ⟨δ₁, hδ₁, hloc⟩ := ColumnRule.exists_locS_of_isColumn hlaw hclosed hG' hcol' hone₁'
        (fun p hp => hdeg' p ⟨hp.1, hp.2.1, has.trans hp.2.2.1, hp.2.2.2.trans htb⟩) hs' ht' K
      obtain ⟨ψ₁, hψ₁⟩ := hE' δ₁ 0 hδ₁ s t X' Y' hcol'.lt.le (fun _ => hcol'.subset) hs' ht'
      obtain ⟨e₂, he₂, hl⟩ := hloc ψ₁ hψ₁
      obtain rfl := hasLocalDegree_unique he₁' he₂
      rwa [hψ'.unique hΘ hE' hAb' hψ₁]
  · -- apart from the disc
    intro s t x r' j has htb hdisj hc hc' hsm hsm' hgen X X' hs hs' φ φ'
      ⟨e, e', k, hk, hk', hχ, hχ', hheld⟩
    obtain ⟨Y, Y', ψ, ψ', hψ, hψ', hnext⟩ :=
      houter has htb hdisj hc hc' hsm hsm' hgen hU hdisc hfit hplain hs hs' hheld
    have hst : s ≤ t := hc.toIsColumn.lt.le
    refine ⟨Y, Y', ψ, ψ', hψ, hψ', e, e', k + j, ?_, ?_, fun χ h => ?_, fun χ h => ?_, hnext⟩
    · simpa using hk.add (e' := 0) (.inl ⟨fun p hp' hpc =>
        ((hgen p.2 hp'.2.2).1.1 p ⟨hp'.1, rfl, hp'.2.1⟩).1 hpc, rfl⟩) hone
        (fun p hp' hpc hps => ((hgen s ⟨le_rfl, hst⟩).1.1 p ⟨hp'.1, hps, hp'.2.1⟩).1 hpc)
        le_rfl has hst htb
    · simpa using hk'.add (e' := 0) (.inl ⟨fun p hp' hpc =>
        ((hgen p.2 hp'.2.2).2.1 p ⟨hp'.1, rfl, hp'.2.1⟩).1 hpc, rfl⟩) hone'
        (fun p hp' hpc hps => ((hgen s ⟨le_rfl, hst⟩).2.1 p ⟨hp'.1, hps, hp'.2.1⟩).1 hpc)
        le_rfl has hst htb
    · convert hc.hasEulerChar_below hG (hχ χ h) using 1
      ring
    · convert hc'.hasEulerChar_below hG' (hχ' χ h) using 1
      ring
  · -- at the last time
    rintro φ φ' ⟨e, e', k, hk, -, hχ, hχ', hheld⟩
    obtain rfl : e = e' :=
      add_right_cancel (hp.eq_of_hasEulerChar_below hχ₀ (hχ χ₀ hχ₀) hχ')
    exact hheld.eq hC hL hT hW hp hG hkind hdeg hk hU hV hρ hdisc hfit hplain hrim₀

/-- **Fine neighbours have one value**, given twin drawings along columns of the disc, held pairs
over columns apart, rigidity over windows and the value of flat windows. -/
theorem eq_of_windowStep (hC : HasComparisons N) (hL : HasLocalComparisons N)
    (hA : HasAdaptedDrawings) (hT : HasTangleAlgebra N) (hR : HasMissedRigidity N)
    (he : ColumnRule.HasEventMaps (obj N) (loc N)) (hX : HasTwinExtensions)
    (hO : HasApartHeld N) (hW : HasHeldRigidity N) (hF : HasFlatEquality N) :
    ∀ ⦃X Y : Canon.DrawnDiagram⦄ (G G' : Canon.LinkCobordism X.link Y.link), G.IsFine →
      G'.IsFine → WindowStep G G' →
        ∀ φ φ', (ColumnRule.theory (obj N) (loc N) (rel N)).HasValue G 0 X 1 Y φ →
          (ColumnRule.theory (obj N) (loc N) (rel N)).HasValue G' 0 X 1 Y φ' → φ = φ' := by
  intro X Y G G' hG hG' h φ φ' hφ hφ'
  have hlaw := isLawfulData hC hL hA hasCarriers hR
  have hclosed := isLocalClosed hC hL hA hT hasCarriers hR
  have hE := ColumnRule.hasSmallValues_theory hlaw he hG
  refine ColumnTheory.eq_of_windowStep (ColumnRule.isLawful_theory hlaw) hG hG' h hE
    (ColumnRule.columnsAbsorb_theory hlaw hclosed hG) (ColumnRule.hasSmallValues_theory hlaw he hG')
    (ColumnRule.columnsAbsorb_theory hlaw hclosed hG')
    (fun c r a b hp U V hU hU' hV hV' ψ ψ' hψ hψ' => ?_) hφ hφ'
  obtain ⟨hw, -⟩ := hp.isWindow
  have ha : a ∈ Icc a b := left_mem_Icc.2 hw.lt.le
  obtain ⟨χ₀, hχ₀⟩ : ∃ χ, Canon.HasEulerChar (G.below a) χ :=
    let ⟨_, hv⟩ := hE 1 1 one_pos 0 a X U (hw.subset ha).1
      (fun _ => Icc_subset_Icc le_rfl (hw.subset ha).2) G.slice_zero hU
    ColumnTheory.HasValueWithin.exists_hasEulerChar hv hG G.hasEulerChar_below_zero
  rcases hp.kind with ⟨k, k'⟩ | ⟨k, k'⟩ | ⟨k, k'⟩
  · exact eq_of_kinds (d := 0) (d' := 0) hC hL hA hT hR he hX hO hW hG hG' hp (.inl k)
      (fun p hp _ _ hpc => absurd hpc (k.regular p hp))
      (fun p hp _ _ hpc => absurd hpc (k'.regular p hp))
      (fun p hp hpc => absurd hpc (k.regular p hp)) (fun p hp hpc => absurd hpc (k'.regular p hp))
      hχ₀ hU hU' hV hV' hψ hψ'
  · obtain ⟨d, hone, hdeg⟩ := k.toIsMorseWindow.exists_degree
    obtain ⟨d', hone', hdeg'⟩ := k'.toIsMorseWindow.exists_degree
    exact eq_of_kinds hC hL hA hT hR he hX hO hW hG hG' hp (.inr k) hone hone' hdeg hdeg'
      hχ₀ hU hU' hV hV' hψ hψ'
  · exact hF hG hG' hp k k' hU hU' hV hV' hψ hψ'

end FloerLinks.LocalMaps

end
