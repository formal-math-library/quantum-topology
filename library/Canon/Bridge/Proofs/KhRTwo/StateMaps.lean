/-
Maps of the state spaces of the resolutions of a drawn link to labelled states.
-/
import Canon.Bridge.Proofs.KhRTwo.StepSigns
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexAssembly

/-!
# Maps to labelled states

The coordinates at zero of the resolutions of a drawn link, with signs chosen along the cube, turn
the steps of the complex of foams into the differential of labelled states.

## Main definitions

* `KhRTwo.IsStateMap`: maps of the state spaces to labelled states that make up a comparison.

## Main results

* `KhRTwo.ArcDictionary.exists_stateSigns`: the signs.
* `KhRTwo.exists_isStateMap`: the maps.
-/

noncomputable section

open Canon.LinkHomology FoamCat FoamCat.KhRTwo FoamCat.Sl2 GlFoam GlFoam.DrawnDiagram
open FloerLinks.Window (dotMap)

namespace KhRTwo

set_option maxSynthPendingDepth 3

variable {X : DrawnLink} (A : ArcDictionary X)
  {κ : ∀ r, StateSpace 2 ℤ (X.diagram.resolution r) →+
    (((mirrorDrawn X).diagram.toUnorientedDiagram.Circle (mirrorState A.cross r) → Bool) → ℤ)}

/-- The sign of an edge of the cube. -/
def edgeSign {n : ℕ} (a : Fin n) (B : Finset (Fin n)) : ℤ :=
  (-1) ^ (B.filter fun b => a < b).card

/-- The signs of the edges change round a square. -/
theorem edgeSign_mul {n : ℕ} {a b : Fin n} (hab : a ≠ b) {B : Finset (Fin n)} (ha : a ∉ B)
    (hb : b ∉ B) : edgeSign a B * edgeSign b (insert a B) =
      -(edgeSign b B * edgeSign a (insert b B)) := by
  have below : ∀ {a b : Fin n}, a < b → edgeSign b (insert a B) = edgeSign b B := fun h => by
    rw [edgeSign, edgeSign, Finset.filter_insert, if_neg h.not_gt]
  have above : ∀ {a b : Fin n}, a < b → b ∉ B → edgeSign a (insert b B) = -edgeSign a B := by
    intro a b h hb
    have hm : b ∉ B.filter fun c => a < c := fun h => hb (Finset.mem_filter.1 h).1
    rw [edgeSign, edgeSign, Finset.filter_insert, if_pos h, Finset.card_insert_of_notMem hm,
      pow_succ, mul_neg_one]
  rcases hab.lt_or_gt with h | h
  · rw [below h, above h hb]; ring
  · rw [below h, above h ha]; ring

section Place

variable {X : Canon.DrawnDiagram} {B : Finset (Fin X.diagram.numCrossings)}

/-- The dot at a point is the variable of its circle. -/
theorem pointDot_place (q : MarkedPoint X.diagram.toUnorientedDiagram)
    (F : (X.diagram.toUnorientedDiagram.Circle B → Bool) → ℤ) :
    pointDot ℤ X.diagram q (place B F) = place B (labelVar (markedCircle q B) F) := by
  funext ⟨B', l⟩
  rw [pointDot_apply]
  by_cases h : B' = B
  · subst h
    rw [place_mk, place_mk, labelVar_apply]
    refine if_congr (by simp [isX]) (congrArg F (funext fun C => ?_)) rfl
    by_cases hC : C = markedCircle q B' <;> simp [isX, hC]
  · rw [place_of_ne _ h, place_of_ne _ h, ite_self]

/-- The degree of a labelling. -/
theorem bracketDegree_mk (l : X.diagram.Circle B → KhovanovLabel) :
    (⟨B, l⟩ : KhovanovGenerator X.diagram.toUnorientedDiagram).bracketDegree =
      Fintype.card (X.diagram.Circle B) - 2 * xCount (isX l) + B.card := by
  have h : ∀ C, (l C).degree = 1 - 2 * if isX l C = true then 1 else 0 := fun C => by
    unfold isX
    cases l C <;> rfl
  rw [KhovanovGenerator.bracketDegree, Finset.sum_congr rfl fun C _ => h C,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, xCount]
  simp

end Place

namespace ArcDictionary

/-- **Signs of the resolutions** that make the steps the edges of the cube with their signs. -/
theorem exists_stateSigns (hκ : ∀ r, IsReduction (A.circle r) (A.colour r) (κ r)) :
    ∃ μ : X.diagram.State → ℤ, (∀ r, μ r * μ r = 1) ∧
      ∀ c r r' (h : X.diagram.IsStepAt c r r') x,
        (μ r' * X.diagram.stepSign c r) • κ r' (StateSpace.foamMap 2 ℤ (X.diagram.stepFoam h) x) =
          (μ r * edgeSign (A.cross c) (mirrorState A.cross r)) •
            edgeLin ((mirrorDrawn X).diagram.toUnorientedDiagram.circleOf (mirrorState A.cross r))
              ((mirrorDrawn X).diagram.toUnorientedDiagram.circleOf (mirrorState A.cross r'))
              (.inl (A.cross c, 0)) (.inl (A.cross c, 2)) (κ r x) := by
  classical
  have hs : ∀ c r r', ∃ s : ℤˣ, ∀ (h : X.diagram.IsStepAt c r r') x,
      κ r' (StateSpace.foamMap 2 ℤ (X.diagram.stepFoam h) x) = (s : ℤ) •
        edgeLin ((mirrorDrawn X).diagram.toUnorientedDiagram.circleOf (mirrorState A.cross r))
          ((mirrorDrawn X).diagram.toUnorientedDiagram.circleOf (mirrorState A.cross r'))
          (.inl (A.cross c, 0)) (.inl (A.cross c, 2)) (κ r x) := by
    intro c r r'
    by_cases h : X.diagram.IsStepAt c r r'
    · obtain ⟨s, hs⟩ := A.exists_sign hκ h
      exact ⟨s, fun _ => hs⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose s hs using hs
  choose n hn using fun c (r : X.diagram.State) =>
    isLater_surjective X.uncoloured (Function.update (isLater r) c true)
  have hn' : ∀ {c r r'}, X.diagram.IsStepAt c r r' → n c r = r' := fun h =>
    isLater_injective X.uncoloured ((hn _ _).trans ((isStepAt_iff X.uncoloured).1 h).2.symm)
  have sq : ∀ s : ℤˣ, (s : ℤ) * s = 1 := fun s => by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hstep : ∀ c r, X.diagram.stepSign c r * X.diagram.stepSign c r = 1 := fun c r => sq _
  have hedge : ∀ {n : ℕ} (a : Fin n) B, edgeSign a B * edgeSign a B = 1 := fun a B => by
    rw [edgeSign, ← mul_pow]
    norm_num
  let u : Fin X.diagram.numCrossings → X.diagram.State → ℤ := fun c r => s c r (n c r) *
    X.diagram.stepSign c r * edgeSign (A.cross c) (mirrorState A.cross r)
  have hu : ∀ c r, u c r * u c r = 1 := fun c r => by
    simp only [u]
    linear_combination (X.diagram.stepSign c r * edgeSign (A.cross c) (mirrorState A.cross r)) ^ 2
      * sq (s c r (n c r)) + edgeSign (A.cross c) (mirrorState A.cross r) ^ 2 * hstep c r +
      hedge (A.cross c) (mirrorState A.cross r)
  have hsq : ∀ c d r r₁ r₂ r', c ≠ d → X.diagram.IsStepAt c r r₁ → X.diagram.IsStepAt d r₁ r' →
      X.diagram.IsStepAt d r r₂ → X.diagram.IsStepAt c r₂ r' →
        u c r * u d r₁ = u d r * u c r₂ := by
    intro c d r r₁ r₂ r' hcd h₁ h₃ h₂ h₃'
    have hf := fun r => surjective_circleOf (K := (mirrorDrawn X).diagram.toUnorientedDiagram)
      (mirrorState A.cross r)
    obtain ⟨x, hx⟩ := (hκ r).surjective (unit _)
    have hs' : (s d r₁ r' : ℤ) * s c r r₁ = s c r₂ r' * s d r r₂ := by
      have e := congrArg (κ r') (LinearMap.congr_fun (foamMap_stepFoam_comm 2 ℤ hcd h₁ h₃ h₂ h₃') x)
      simp only [LinearMap.comp_apply] at e
      rw [hs d r₁ r' h₃, hs c r r₁ h₁, hs c r₂ r' h₃', hs d r r₂ h₂, hx, map_smul, map_smul,
        smul_smul, smul_smul, ← edgeLin_comm (A.mergeOrSplit_step h₁) (A.mergeOrSplit_step h₃)
          (hf r) (hf r₁) (hf r') (A.mergeOrSplit_step h₂) (A.mergeOrSplit_step h₃') (hf r₂)] at e
      exact smul_left_injective ℤ (edgeLin_edgeLin_unit_ne_zero (A.mergeOrSplit_step h₁)
        (A.mergeOrSplit_step h₃) (hf r) (hf r₁) (hf r')) e
    have ht : X.diagram.stepSign c r * X.diagram.stepSign d r₁ =
        -(X.diagram.stepSign d r * X.diagram.stepSign c r₂) := by
      rw [X.diagram.stepSign_step h₁ d, X.diagram.stepSign_step h₂ c]
      rcases hcd.lt_or_gt with hl | hl
      · rw [if_pos hl, if_neg hl.not_gt]; ring
      · rw [if_neg hl.not_gt, if_pos hl]; ring
    have he := edgeSign_mul (A.cross.injective.ne hcd) (mirrorState_step (σ := A.cross) h₁).1
      (mirrorState_step (σ := A.cross) h₂).1
    rw [← (mirrorState_step h₁).2, ← (mirrorState_step h₂).2] at he
    simp only [u, hn' h₁, hn' h₂, hn' h₃, hn' h₃']
    linear_combination X.diagram.stepSign c r * X.diagram.stepSign d r₁ *
      edgeSign (A.cross c) (mirrorState A.cross r) * edgeSign (A.cross d) (mirrorState A.cross r₁) *
        hs' + s c r₂ r' * s d r r₂ * edgeSign (A.cross c) (mirrorState A.cross r) *
      edgeSign (A.cross d) (mirrorState A.cross r₁) * ht - s c r₂ r' * s d r r₂ *
        X.diagram.stepSign d r * X.diagram.stepSign c r₂ * he
  obtain ⟨μ, hμ, h⟩ := exists_potential X.uncoloured u hu hsq
  refine ⟨μ, hμ, fun c r r' hr x => ?_⟩
  have h := h c r r' hr
  simp only [u, hn' hr] at h
  rw [hs c r r' hr, smul_smul]
  congr 1
  linear_combination μ r' * edgeSign (A.cross c) (mirrorState A.cross r) * h -
    μ r' * X.diagram.stepSign c r * s c r r' * hedge (A.cross c) (mirrorState A.cross r) +
    μ r * edgeSign (A.cross c) (mirrorState A.cross r) * hμ r'

end ArcDictionary

/-- Maps of the state spaces of the resolutions to labelled states that make up a comparison. -/
structure IsStateMap (ρ : ∀ r, StateSpace 2 ℤ (X.diagram.resolution r) →+ MirrorChains X) :
    Prop where
  apply_eq_zero_iff : ∀ r x, ρ r x = 0 ↔ x ∈ nullPart 2 (X.diagram.resolution r)
  mem_range_iff : ∀ r z, z ∈ (ρ r).range ↔ ∀ g, z g ≠ 0 → g.state = mirrorState A.cross r
  comm : ∀ r x, khovanovDifferential ℤ (mirrorDrawn X).diagram (ρ r x) =
    ∑ r', ρ r' (X.diagram.transition 2 ℤ r r' x)
  degree : ∀ r j, ∀ x ∈ StateSpace.part 2 ℤ (X.diagram.resolution r) j, ∀ g, ρ r x g ≠ 0 →
    g.bracketDegree = g.state.card - j
  dot : ∀ r e e₀, X.diagram.pieceAt r e = .inl e₀ → ∀ x,
    ρ r (dotMap (X.diagram.isDualWeb_resolution 2 r).separate e x) =
      signedDot ℤ (mirrorDrawn X) (A.mark e₀) (ρ r x)

/-- **They exist.** -/
theorem exists_isStateMap : ∃ ρ, IsStateMap A ρ := by
  classical
  choose κ hκ using fun r => exists_isReduction (A.isCircleMap r) (A.isColouring r)
  obtain ⟨μ, hμ, h⟩ := A.exists_stateSigns hκ
  let ρ : ∀ r, StateSpace 2 ℤ (X.diagram.resolution r) →+ MirrorChains X := fun r =>
    (μ r • (place (mirrorState A.cross r))).toAddMonoidHom.comp (κ r)
  have hρ : ∀ r x, ρ r x = μ r • place (mirrorState A.cross r) (κ r x) := fun _ _ => rfl
  refine ⟨ρ, fun r x => ?_, fun r z => ?_, fun r x => ?_, fun r j x hx g hg => ?_,
    fun r e e₀ he x => ?_⟩
  · have hi : ∀ z : MirrorChains X, μ r • z = 0 ↔ z = 0 := fun z =>
      ⟨fun h => by rw [← one_smul ℤ z, ← hμ r, mul_smul, h, smul_zero],
        fun h => by rw [h, smul_zero]⟩
    rw [hρ, hi, ← (hκ r).apply_eq_zero_iff]
    refine ⟨fun h => funext fun ℓ => ?_, fun h => by rw [h, map_zero]⟩
    have := congrFun h ⟨mirrorState A.cross r, labelOf ℓ⟩
    rwa [place_mk, isX_labelOf] at this
  · constructor
    · rintro ⟨x, rfl⟩ g hg
      by_contra hne
      exact hg (by rw [hρ, Pi.smul_apply, place_of_ne _ hne, smul_zero])
    · intro hz
      obtain ⟨x, hx⟩ := (hκ r).surjective
        (μ r • fun ℓ => z ⟨mirrorState A.cross r, labelOf ℓ⟩)
      refine ⟨x, funext fun ⟨B, l⟩ => ?_⟩
      rw [hρ, hx, map_smul, smul_smul, hμ, one_smul]
      by_cases hB : B = mirrorState A.cross r
      · subst hB
        rw [place_mk, labelOf_isX]
      · rw [place_of_ne _ hB]
        by_contra h0
        exact hB (hz _ (Ne.symm h0))
  · let G : Fin X.diagram.numCrossings → Finset (Fin (mirrorDrawn X).diagram.numCrossings) →
        MirrorChains X := fun c B' => (μ r * edgeSign (A.cross c) (mirrorState A.cross r)) •
      place B' (edgeLin
        ((mirrorDrawn X).diagram.toUnorientedDiagram.circleOf (mirrorState A.cross r))
        ((mirrorDrawn X).diagram.toUnorientedDiagram.circleOf B')
        (.inl (A.cross c, 0)) (.inl (A.cross c, 2)) (κ r x))
    have left : khovanovDifferential ℤ (mirrorDrawn X).diagram (ρ r x) =
        ∑ c, if A.cross c ∉ mirrorState A.cross r then
          G c (insert (A.cross c) (mirrorState A.cross r)) else 0 := by
      rw [hρ, khovanovDifferential, map_smul, bracketDifferential_place (isPlanar_diagram _),
        ← Equiv.sum_comp A.cross, Finset.smul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [smul_ite, smul_zero, smul_smul]
      rfl
    have right : ∀ r', ρ r' (X.diagram.transition 2 ℤ r r' x) =
        ∑ c, if X.diagram.IsStepAt c r r' then G c (mirrorState A.cross r') else 0 := by
      intro r'
      rw [transition, LinearMap.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : X.diagram.IsStepAt c r r'
      · rw [dif_pos hc, if_pos hc, hρ, LinearMap.smul_apply, map_zsmul, ← map_smul, smul_smul,
          h c r r' hc, map_smul]
      · rw [dif_neg hc, if_neg hc, LinearMap.zero_apply, map_zero]
    rw [left, Finset.sum_congr rfl fun r' _ => right r', Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : A.cross c ∉ mirrorState A.cross r
    · obtain ⟨r', hr'⟩ := isLater_surjective X.uncoloured (Function.update (isLater r) c true)
      have hs : X.diagram.IsStepAt c r r' := (isStepAt_iff X.uncoloured).2
        ⟨by rwa [mem_mirrorState, Bool.not_eq_true] at hc, hr'⟩
      rw [if_pos hc, Finset.sum_eq_single r' (fun s _ hs' => if_neg fun hr => hs' ?_)
        fun h => absurd (Finset.mem_univ _) h, if_pos hs, (mirrorState_step hs).2]
      exact isLater_injective X.uncoloured
        (((isStepAt_iff X.uncoloured).1 hr).2.trans hr'.symm)
    · rw [if_neg hc, Finset.sum_eq_zero fun r' _ => if_neg fun h => hc (mirrorState_step h).1]
  · obtain ⟨B, l⟩ := g
    rw [hρ, Pi.smul_apply] at hg
    have hg := right_ne_zero_of_smul hg
    obtain rfl : B = mirrorState A.cross r := by
      by_contra hB
      exact hg (place_of_ne _ hB)
    rw [place_mk] at hg
    have := (hκ r).degree j x hx _ hg
    rw [bracketDegree_mk]
    linarith
  · have hp := X.diagram.isPlain_of_present r (he ▸ X.diagram.pieceThickness_pieceAt r e)
    have h1 : (X.diagram.resolution r).thickness e = 1 := (congrArg _ he).trans (by
      simp [hp, X.uncoloured e₀])
    rw [hρ, hρ, (hκ r).dot ⟨e, h1⟩, A.circle_of_plain r ⟨e, h1⟩ e₀ he,
      A.pigmentSign_colour r e e₀ he, Canon.LinkHomology.signedDot, LinearMap.smul_apply, map_smul,
      map_smul, pointDot_place, smul_comm]

end KhRTwo

end
