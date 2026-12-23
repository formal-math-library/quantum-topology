/-
Maps of foam complexes that are linear over an outside, on labelled states.
-/
import Canon.Bridge.Proofs.KhRTwo.Carried
import Canon.Lemmas.FloerLinks.Sweep.StepMatrices

/-!
# Carried maps keep the outside

A map of foam complexes that commutes with the dots on matched segments and joins only states that
agree at matched crossings is carried by comparisons to a map of labelled states that keeps what
lies over them.

## Main definitions

* `KhRTwo.MatchesOver`: an outside matches all that lies over a part of the plane.

## Main results

* `KhRTwo.keepsOutside_carry`: the carried map keeps what lies over this part.
-/

noncomputable section

open FloerLinks FoamCat GlFoam Set
open Canon.LinkHomology

namespace KhRTwo

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {X Y : DrawnLink} {φ : ∀ i, X.diagram.Chain 2 ℤ i →+ MirrorChains X}
  {φ' : ∀ i, Y.diagram.Chain 2 ℤ i →+ MirrorChains Y} {d : ℤ}
  {O : Window.Outside X.diagram Y.diagram} {F : GradedChainMap 2 X.diagram Y.diagram d}

/-- The outside `O` matches what lies over the part `S` of the plane with what lies over its image
under `h`: crossings with crossings of the same sign, and every arc over a point there with the
arc over its image, by plain segments on them. -/
structure MatchesOver (O : Window.Outside X.diagram Y.diagram) (h : ℝ × ℝ → ℝ × ℝ)
    (S : Set (ℝ × ℝ)) : Prop where
  crossing : ∀ x x', (mirrorDrawn X).drawing.crossingPoint x ∈ S →
    (mirrorDrawn Y).drawing.crossingPoint x' = h ((mirrorDrawn X).drawing.crossingPoint x) →
      ∃ c c', IsAt X c x ∧ IsAt Y c' x' ∧ (c, c') ∈ O.crossings ∧
        (X.diagram.IsPositive c ↔ Y.diagram.IsPositive c')
  arc : ∀ y ∈ S, ∀ q q', IsOver (mirrorDrawn X) q y → IsOver (mirrorDrawn Y) q' (h y) →
    ∃ e e', X.diagram.IsPlain e ∧ Y.diagram.IsPlain e' ∧ (.inl e, .inl e') ∈ O.pieces ∧
      (∃ s ∈ Ioo (0 : ℝ) 1, IsOver (mirrorDrawn X) q
        (X.chart (AffineMap.lineMap (X.diagram.tail e) (X.diagram.head e) s))) ∧
      ∃ s ∈ Ioo (0 : ℝ) 1, IsOver (mirrorDrawn Y) q'
        (Y.chart (AffineMap.lineMap (Y.diagram.tail e') (Y.diagram.head e') s))

/-- A map that is linear over an outside commutes with the dots on matched segments. -/
theorem toFun_edgeDot (hF : Window.IsOutsideLinear O F) {e : Fin X.diagram.numEdges}
    {e' : Fin Y.diagram.numEdges} (he : (.inl e, .inl e') ∈ O.pieces) (i : ℤ)
    (x : X.diagram.Chain 2 ℤ i) :
    F.toFun i (edgeDot X.diagram e i x) = edgeDot Y.diagram e' i (F.toFun i x) := by
  funext r'
  show F.toFun i (edgeDot X.diagram e i x) r' =
    Window.pieceDot 2 Y.diagram r'.1 (.inl e') (F.toFun i x r')
  rw [Window.toFun_apply, Window.toFun_apply, map_sum]
  exact Finset.sum_congr rfl fun r _ =>
    (LinearMap.congr_fun ((hF r.1 r'.1).2 _ he) (x r)).symm

/-- The part of a chain in one resolution. -/
def chainAt (D : GlFoam.DrawnDiagram) {i : ℤ} (x : D.Chain 2 ℤ i)
    (r : {r : D.State // D.stateDegree r = i}) : D.Chain 2 ℤ i :=
  LinearMap.single (SymPoly 2 ℤ) (fun s : {r : D.State // D.stateDegree r = i} =>
    StateSpace 2 ℤ (D.resolution s.1)) r (x r)

/-- A chain is the sum of its parts. -/
theorem sum_chainAt (D : GlFoam.DrawnDiagram) {i : ℤ} (x : D.Chain 2 ℤ i) :
    ∑ r, chainAt D x r = x := by
  classical
  exact Finset.univ_sum_single x

/-- **The parts over a generator**: a chain over a labelled state has parts only in resolutions
that smooth the crossings in the same way, up to what the comparison forgets. -/
theorem IsComparison.apply_chainAt_ne_zero (h : IsComparison X φ) (hat : ∀ c, ∃ x, IsAt X c x)
    {i : ℤ} {x : X.diagram.Chain 2 ℤ i}
    {g : KhovanovGenerator (mirrorDrawn X).diagram.toUnorientedDiagram}
    (hx : φ i x = Pi.single g 1) {r : {r : X.diagram.State // X.diagram.stateDegree r = i}}
    (hr : φ i (chainAt X.diagram x r) ≠ 0) : φ i (chainAt X.diagram x r) g ≠ 0 := by
  classical
  obtain ⟨g', hg'⟩ := Function.ne_iff.1 hr
  suffices e : (Pi.single g 1 : MirrorChains X) g' = φ i (chainAt X.diagram x r) g' by
    by_cases hgg : g' = g
    · exact hgg ▸ hg'
    · exact absurd (e.symm.trans (Pi.single_eq_of_ne hgg _)) hg'
  rw [← hx]
  conv_lhs => rw [← sum_chainAt X.diagram x, map_sum, Finset.sum_apply]
  refine Finset.sum_eq_single r (fun s _ hs => ?_) fun hn => absurd (Finset.mem_univ _) hn
  by_contra hne
  refine hs (Subtype.ext (funext fun c => Fin.ext ?_))
  obtain ⟨z, hz⟩ := hat c
  have h₁ := (h.state i r (x r) g' hg' c z hz).symm.trans (h.state i s (x s) g' hne c z hz)
  have := Sweep.choice_le_one X.uncoloured s.1 c
  have := Sweep.choice_le_one X.uncoloured r.1 c
  by_cases hp : X.diagram.IsPositive c <;> simp only [hp, iff_true, iff_false] at h₁ <;> omega

/-- **Carried maps keep the outside.** -/
theorem keepsOutside_carry (h : IsComparison X φ) (h' : IsComparison Y φ')
    (hat : ∀ c, ∃ x, IsAt X c x) (hF : Window.IsOutsideLinear O F) {m : ℝ × ℝ → ℝ × ℝ}
    {S : Set (ℝ × ℝ)} (hO : MatchesOver O m S) :
    KeepsOutside (mirrorDrawn X) (mirrorDrawn Y) m S (carry h φ' F.toFun) where
  state v g' hv := by
    classical
    have hsum : v = ∑ g, v g • (Pi.single g 1 : MirrorChains X) := by
      funext g
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum, map_sum, Finset.sum_apply] at hv
    obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
    obtain ⟨x, -, hx⟩ := h.exists_apply_eq_single g
    rw [map_zsmul, Pi.smul_apply, ← hx, carry_apply h h'] at hg
    refine ⟨g, fun e => hg (by rw [e, zero_smul]), fun z z' hz hz' => ?_⟩
    replace hg := right_ne_zero_of_smul hg
    rw [← sum_chainAt X.diagram x, map_sum, map_sum, Finset.sum_apply] at hg
    obtain ⟨r, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
    have hr₀ : φ _ (chainAt X.diagram x r) ≠ 0 := fun e => hr <| by
      rw [h.apply_eq_apply h' (F.toFun _) (e.trans (map_zero _).symm), map_zero, map_zero]
      rfl
    have hrg := h.apply_chainAt_ne_zero hat hx hr₀
    rw [← sum_chainAt Y.diagram (F.toFun _ _), map_sum, Finset.sum_apply] at hr
    obtain ⟨r', -, hr'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
    have hcomp : F.component r.1 r'.1 ≠ 0 := fun e => hr' <| by
      have h0 : F.toFun _ (chainAt X.diagram x r) r' = 0 := by
        rw [Window.toFun_apply]
        refine Finset.sum_eq_zero fun s _ => ?_
        rcases eq_or_ne s r with rfl | hs
        · rw [e, LinearMap.zero_apply]
        · rw [chainAt, LinearMap.single_apply, Pi.single_eq_of_ne hs, map_zero]
      rw [chainAt, h0, map_zero, map_zero]
      rfl
    obtain ⟨c, c', hc, hc', hcc, hsign⟩ := hO.crossing z z' hz hz'
    have hsame : (r.1 c : ℕ) = r'.1 c' := by
      by_contra hne
      exact hcomp ((hF r.1 r'.1).1 fun hs => hne (hs _ hcc))
    rw [h.state _ r _ g hrg c z hc, h'.state _ r' _ g' hr' c' z' hc', hsame, hsign]
  dot y hy q q' hq hq' := by
    obtain ⟨e, e', he, he', hee, ⟨s, hs, hqs⟩, s', hs', hqs'⟩ := hO.arc y hy q q' hq hq'
    refine h.hom_ext fun i x => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, carry_apply h h',
      ← h.dot i e he s hs q hqs x, carry_apply h h', toFun_edgeDot hF hee]
    exact (h'.dot i e' he' s' hs' q' hqs' _).symm

end KhRTwo

end
