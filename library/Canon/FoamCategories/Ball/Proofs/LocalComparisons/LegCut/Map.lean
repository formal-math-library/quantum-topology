/-
Cutting a leg inside a disc gives tangle maps there and back.
-/
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.LegCut.Foams
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.LegCut.Motion
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.LegCut.Shift

/-!
# The maps of a cut on a leg

The crossing segment at a corner is cut at a point of the leg near the corner.  In every completion
each resolution of the cut diagram is a subdivision of the moved resolution, so the moved straight
foam under that of the subdivision, and the reversed foams, are made of pieces that depend only on
the choices inside and form chain maps: the cut has tangle maps there and back, made of the traces
of the motion and of its reverse.

## Main results

* `FloerLinks.InnerMoves.exists_legCut_map`: **cuts on legs are tangle maps.**
-/

noncomputable section

open Set AffineMap GlFoam GlFoam.FoamBetween FoamCat

namespace FloerLinks.InnerMoves

open SmallMove TraceMatching TangleMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {A A' E E' : DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ}

/-- Equal choices exist. -/
theorem exists_sameChoices (hE : E.IsUncoloured) (hE' : E'.IsUncoloured)
    (hn : E'.numCrossings = E.numCrossings) (r : E.State) :
    ∃ r' : E'.State, SameChoices r r' :=
  ⟨fun d' => ⟨r (Fin.cast hn d'), by
    have := (r (Fin.cast hn d')).2
    simp only [DrawnDiagram.leftColour, DrawnDiagram.rightColour, show ∀ e, E.colour e = 1 from hE,
      show ∀ e, E'.colour e = 1 from hE'] at this ⊢
    omega⟩, fun d d' e => congrArg (fun x => (r x : ℕ)) (Fin.ext e)⟩

/-- Equal choices are equal choices outside and inside. -/
theorem sameChoices_iff (hn : E'.numCrossings = E.numCrossings) {r : E.State} {r' : E'.State} :
    SameChoices r r' ↔ SameOuter E E' m r r' ∧ innerState E m r = innerState E' m r' := by
  refine ⟨fun h => ⟨fun d d' e _ => h d d' e, funext fun i => ?_⟩, fun ⟨ho, hi⟩ d d' e => ?_⟩
  · by_cases hi : m + i < E.numCrossings
    · rw [innerState, dif_pos hi, innerState, dif_pos (hn ▸ hi)]
      exact h ⟨m + i, hi⟩ ⟨m + i, hn ▸ hi⟩ rfl
    · rw [innerState, dif_neg hi, innerState, dif_neg (hn ▸ hi)]
  · rcases le_or_gt m (d : ℕ) with hd | hd
    · rw [← innerState_sub E r hd, hi, e]
      exact innerState_sub E' r' (e ▸ hd)
    · exact ho d d' e hd

/-- A map that joins equal choices by single pieces is made of these pieces. -/
theorem isLocalMapWith_of_sameChoices (hn : E'.numCrossings = E.numCrossings)
    {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)} {F : GradedChainMap N E E' 0}
    (hne : ∀ x y, x ≠ y → tf x y = [])
    (h₀ : ∀ r r', ¬SameChoices r r' → F.component r r' = 0)
    (h₁ : ∀ r r', SameChoices r r' → ∃ W : FoamBetween (E.resolution r) (E'.resolution r'),
      (∃ T : LocalTerm N, T.coeff = 1 ∧ tf (innerState E m r) (innerState E m r) = [T] ∧
        T.IsRealizedBy U W) ∧ F.component r r' = StateSpace.foamMap N ℤ W) :
    IsLocalMapWith U m tf F := by
  refine fun r r' => ⟨fun hno => h₀ r r' fun h => hno ((sameChoices_iff hn).1 h).1, fun ho => ?_⟩
  by_cases er : SameChoices r r'
  · obtain ⟨W, ⟨T, hT, hL, hTW⟩, hcomp⟩ := h₁ r r' er
    rw [← ((sameChoices_iff hn).1 er).2]
    exact exists_realisation_of_singleton hL hTW (by rw [hcomp, hT, one_smul])
  · exact exists_realisation_of_empty
      (hne _ _ fun h => er ((sameChoices_iff hn).2 ⟨ho, h⟩)) (h₀ r r' er)

set_option maxHeartbeats 500000 in
-- the pieces and maps of all completions are built in one proof
open Classical in
/-- **Cuts on legs are tangle maps.**  For every point of the leg close enough to the corner, the
cut has a motion of the inner nodes, and tangle maps there and back made of the traces of that
motion and of its reverse. -/
theorem exists_legCut_map (hA : AgreeOutside A A U m) {c : Fin A.numCrossings}
    (hc : m ≤ (c : ℕ)) (k : Fin 8) (N : ℕ) :
    ∃ η > 0, ∀ A' v, IsLegCut A A' c k v → ‖v - A.node c k‖ < η → AgreeOutside A A' U m →
      ∃ (ψ χ : PlaneIsotopy) (f : GradedChainMap N A A' 0) (g : GradedChainMap N A' A 0),
        IsLegMotion A A' ψ ∧ χ.toFun 1 = (ψ.toFun 1).symm ∧
        IsTangleMap U m f ∧ IsMotionMap ψ f ∧ IsTangleMap U m g ∧ IsMotionMap χ g := by
  obtain ⟨hU, -, hint, hu, -, hf, -, -, -⟩ := id hA
  obtain ⟨η₀, hη₀, hfoams⟩ := exists_motionFoams hU
    (S := ⋃ r : A.State, innerSegments U (A.resolution r))
    (finite_iUnion fun r => (finite_range fun e => ((A.resolution r).tail e,
      (A.resolution r).head e, (A.resolution r).thickness e)).subset
      (by rintro _ ⟨e, -, -, rfl⟩; exact ⟨e, rfl⟩))
  obtain ⟨η, hη, hmotion⟩ := exists_legMotion hA hc k hη₀
  refine ⟨η, hη, fun A' v h hv hAA' => ?_⟩
  obtain ⟨ψ, hlow, hhigh, hfix, hnode, hmid, hcorner, hplain, hpiece⟩ := hmotion _ hv
  obtain ⟨-, -, -, -, hu', -, hf', -, -⟩ := id hAA'
  -- the tangle itself
  obtain ⟨hφ, -⟩ := exists_legShift hAA' hAA' (FoamCat.sameInside_refl A U m) hη₀ hfix hnode hmid
    hcorner hplain hpiece hc rfl rfl h
  have hn := h.numCrossings_eq
  have hr₀ : ∀ r₀ : A.State, ∃ r₀' : A'.State, SameChoices r₀ r₀' :=
    exists_sameChoices hu hu' hn
  choose next hnext using hr₀
  have hsub : ∀ r₀ : A.State, ∃ p,
      IsSubdivision (imageWeb (A.resolution r₀) (ψ.toFun 1) (hφ.image_segment r₀))
        (A'.resolution (next r₀)) p := fun r₀ =>
    h.exists_subdivision hu hu' _ r₀ _ (hnext r₀) _ hφ.node hφ.corner hφ.plain
  choose p hp using hsub
  -- the pieces
  let tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N) := fun x y =>
    if hx : x = y ∧ ∃ r₀ : A.State, innerState A m r₀ = x then
      [legTerm N U ψ (A.resolution hx.2.choose) (hp hx.2.choose)] else []
  let tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N) := fun y x =>
    if hx : y = x ∧ ∃ r₀ : A.State, innerState A m r₀ = y then
      [unlegTerm N U ψ (A.resolution hx.2.choose) (hp hx.2.choose)] else []
  set ψ' := concat ψ PlaneIsotopy.refl with hψ'
  set χ := concat PlaneIsotopy.refl (reverseIsotopy ψ) with hχ
  -- the maps in a completion
  have key : ∀ (E E' : DrawnDiagram) (m' : ℕ), AgreeOutside E E' U m' → SameInside A E U m m' →
      SameInside A' E' U m m' → ∃ (f : GradedChainMap N E E' 0) (g : GradedChainMap N E' E 0),
        IsMotionMap ψ' f ∧ IsMotionMap χ g ∧ IsLocalMapWith U m' tf f ∧
          IsLocalMapWith U m' tg g := by
    intro E E' m' hE hs hs'
    obtain ⟨c', hc', hcc, hcn, hcut⟩ := exists_legCut_lift hAA' h hc hE hs hs'
    obtain ⟨hsh, hmove⟩ := exists_legShift hAA' hE hs hη₀ hfix hnode hmid hcorner hplain hpiece
      hc' hcc hcn hcut
    obtain ⟨-, -, -, hEu, hEu', hEf, hEf', -, -⟩ := id hE
    have hEn := hcut.numCrossings_eq
    have clear : ∀ {X : DrawnDiagram} {n : ℕ}, FitsDisc X U n → ∀ s,
        IsClearOutside U (X.resolution s) := fun hX s =>
      isClearOutside_resolution hU.convex hint hX (hasClearSegments_of_strictConvex hU hX) s
    have hseg : ∀ r i, ∀ e, E.pieceAt r i = .inl e → E.IsPlain e := fun r i e he =>
      E.isPlain_of_present r (he ▸ E.pieceThickness_pieceAt r i)
    let P : ∀ (r : E.State) (r' : E'.State),
        FoamBetween (E.resolution r) (E'.resolution r') → Prop := fun r _ W =>
      IsTraceFoam ψ' W ∧ ∃ T : LocalTerm N, T.coeff = 1 ∧
        tf (innerState E m' r) (innerState E m' r) = [T] ∧ T.IsRealizedBy U W
    let Q : ∀ (r' : E'.State) (r : E.State),
        FoamBetween (E'.resolution r') (E.resolution r) → Prop := fun _ r W =>
      IsTraceFoam χ W ∧ ∃ T : LocalTerm N, T.coeff = 1 ∧
        tg (innerState E m' r) (innerState E m' r) = [T] ∧ T.IsRealizedBy U W
    obtain ⟨f, g, hf₀, hf₁, hg₀, hg₁⟩ := hsh.exists_maps (N := N) hcut hEu hEu' P Q
      fun r r' er => by
      obtain ⟨q, hq⟩ := hcut.exists_subdivision hEu hEu' _ r r' er (hsh.image_segment r) hsh.node
        hsh.corner hsh.plain
      have hx : innerState E m' r = innerState E m' r ∧
          ∃ r₀ : A.State, innerState A m r₀ = innerState E m' r :=
        ⟨rfl, exists_state_innerState hu hEu hs r⟩
      set r₀ := hx.2.choose with hr₀
      have hi : innerState A m r₀ = innerState E m' r := hx.2.choose_spec
      have hi' : innerState A' m (next r₀) = innerState E' m' r' := by
        rw [← ((sameChoices_iff hn).1 (hnext r₀)).2, hi, ((sameChoices_iff hEn).1 er).2]
      have hsame := innerSegments_resolution_congr hU.convex hint hu hEu hs hf hEf r₀ r
        fun i => congrFun hi i
      have hsame' := innerSegments_resolution_congr hU.convex hint hu' hEu' hs' hf' hEf' (next r₀)
        r' fun i => congrFun hi' i
      obtain ⟨W, W', hW, hW', hmaps⟩ := hfoams (E.resolution r) (E'.resolution r') ψ
        (hsh.image_segment r) q (clear hEf r) (clear hEf' r')
        (outerSegments_resolution_congr hE r r' ((sameChoices_iff hEn).1 er).1).symm
        (by rw [← hsame]; exact subset_iUnion (fun r => innerSegments U (A.resolution r)) r₀)
        (fun x hx hx' e he hall => by
          have hne : ∀ a b : Fin 3, a ≠ b → (⟨e a, by grind⟩ : (E.resolution r).SegmentsAt x) ≠
              ⟨e b, by grind⟩ := fun a b hab h => hab (he (congrArg Subtype.val h))
          obtain ⟨d, j, hj, rfl⟩ := exists_inner_of_three E r x (hne 0 1 (by decide))
            (hne 1 2 (by decide)) (hne 2 0 (by decide))
          rcases le_or_gt m' (d : ℕ) with hd | hd
          · exact hx' ((node_mem_interior_of_inner hU.convex hEf hd).1 j hj)
          · exact notMem_of_mem_interior hU.convex hint (hEf.2.2.1 d hd)
              (node_mem_interior d hj) hx)
        hlow hhigh (fun i => (hmove _ (hseg r i)).1) hfix
        (fun i u _ _ hu => (hmove _ (hseg r i)).2 u hu) (hsh.isRenaming hcut r) hq
      obtain ⟨hTW, hTW', hmap, hmap'⟩ := hmaps N (DrawnDiagram.isDualWeb_resolution E N r)
        (hsh.isDualWeb hq)
      have hfixψ : ∀ y ∉ interior U, ψ.toFun 1 y = y := fun y hy => hfix y hy 1
      obtain ⟨eT, eT'⟩ := legTerm_congr hU N ψ (hp r₀) hq (clear hf r₀) (clear hEf r)
        (isClearOutside_imageWeb hfixψ (clear hf r₀)) (isClearOutside_imageWeb hfixψ (clear hEf r))
        (clear hf' _) (clear hEf' r') hsame
        (by rw [innerSegments_imageWeb hfixψ, innerSegments_imageWeb hfixψ, hsame]) hsame'
      refine ⟨q, hq, W, W', ⟨hW, _, (legTerm_coeff (hp r₀)).1, dif_pos hx, ?_⟩,
        ⟨hW', _, (legTerm_coeff (hp r₀)).2, dif_pos hx, ?_⟩, hmap, hmap'⟩
      · exact eT ▸ hTW
      · exact eT' ▸ hTW'
    refine ⟨f, g, ⟨fun r r' ⟨d, d', e, hd⟩ => hf₀ r r' fun hsame => hd (hsame d d' e),
        fun r r' er => ?_⟩,
      ⟨fun r' r ⟨d, d', e, hd⟩ => hg₀ r' r fun hsame => hd (hsame d d' e), fun r' r er => ?_⟩,
      isLocalMapWith_of_sameChoices hEn (fun x y hxy => dif_neg fun hx => hxy hx.1) hf₀
        fun r r' er => ?_,
      isLocalMapWith_of_sameChoices hEn.symm (fun x y hxy => dif_neg fun hx => hxy hx.1) hg₀
        fun r' r er => ?_⟩
    · obtain ⟨W, hW, hcomp⟩ := hf₁ r r' er
      exact ⟨W, hW.1, hcomp⟩
    · obtain ⟨W, hW, hcomp⟩ := hg₁ r' r er
      exact ⟨W, hW.1, hcomp⟩
    · obtain ⟨W, hW, hcomp⟩ := hf₁ r r' er
      exact ⟨W, hW.2, hcomp⟩
    · obtain ⟨W, hW, hcomp⟩ := hg₁ r' r er
      refine ⟨W, ?_, hcomp⟩
      rw [((sameChoices_iff hEn.symm).1 er).2]
      exact hW.2
  obtain ⟨f, g, hfm, hgm, hfl, hgl⟩ :=
    key A A' m hAA' (FoamCat.sameInside_refl A U m) (FoamCat.sameInside_refl A' U m)
  have hone : ∀ x, ψ'.toFun 1 x = ψ.toFun 1 x := fun x => concat_one ψ _ x
  refine ⟨ψ', χ, f, g, ⟨fun d d' e j hj => (hone _).trans (hφ.node d d' e j hj),
    fun x hx => (hone _).trans (hplain x hx)⟩, Homeomorph.ext fun x => ?_,
    ⟨hAA', tf, hfl, fun F F' n hF hs hs' => ?_⟩, hfm,
    ⟨hAA'.symm, tg, hgl, fun F' F n hF hs' hs => ?_⟩, hgm⟩
  · rw [hχ, concat_one, reverseIsotopy_one]
    apply (ψ'.toFun 1).injective
    rw [Homeomorph.apply_symm_apply, hone]
    exact Homeomorph.apply_symm_apply _ _
  · obtain ⟨f', -, -, -, hf', -⟩ := key F F' n hF hs hs'
    exact ⟨f', hf'⟩
  · obtain ⟨-, g', -, -, -, hg'⟩ := key F F' n hF.symm hs hs'
    exact ⟨g', hg'⟩

end FloerLinks.InnerMoves

end
