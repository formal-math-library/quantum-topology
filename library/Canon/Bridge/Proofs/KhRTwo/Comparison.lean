/-
The complex of foams of a drawn link is the complex of labelled states of its mirror image.
-/
import Canon.Bridge.Proofs.KhRTwo.Dictionary
import Canon.Bridge.Proofs.KhRTwo.StateMaps

/-!
# The comparison of the complexes

The maps of the resolutions of a drawn link to labelled states add up to a comparison of its
complex of `gl₂` foams at `x₁ = x₂ = 0` with the labelled states of its mirror image.

## Main definitions

* `KhRTwo.chainMap`: the sum of the maps.

## Main results

* `KhRTwo.exists_isComparison`: every drawn link has a comparison.
-/

noncomputable section

open Canon.LinkHomology FoamCat FoamCat.KhRTwo GlFoam GlFoam.DrawnDiagram
open FloerLinks.TraceMatching (state_eq_zero_or_one)
open FloerLinks.Window (dotMap pieceDot)

namespace KhRTwo

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- Multiples of an ideal in a finite product are made of those in the factors. -/
theorem mem_smul_top_pi {R ι : Type*} [CommRing R] [Fintype ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] {I : Ideal R} {x : ∀ i, M i} :
    x ∈ I • (⊤ : Submodule R (∀ i, M i)) ↔ ∀ i, x i ∈ I • (⊤ : Submodule R (M i)) := by
  classical
  refine ⟨fun h i => ?_, fun h => ?_⟩
  · have := Submodule.mem_map_of_mem (f := LinearMap.proj i) h
    rw [Submodule.map_smul''] at this
    exact Submodule.smul_mono le_rfl le_top this
  · rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun i _ => ?_
    have := Submodule.mem_map_of_mem (f := LinearMap.single R M i) (h i)
    rw [Submodule.map_smul''] at this
    exact Submodule.smul_mono le_rfl le_top this

/-- The dot on a piece that is a segment. -/
theorem pieceDot_of_pieceAt {D : GlFoam.DrawnDiagram} {r : D.State}
    {i : Fin (D.resolution r).numEdges} {x : D.Piece} (h : D.pieceAt r i = x) :
    pieceDot 2 D r x = dotMap (D.isDualWeb_resolution 2 r).separate i := by
  have h₀ : ∀ _ : DecidablePred fun j : Fin (D.resolution r).numEdges => D.pieceAt r j = x,
      Finset.univ.filter (fun j : Fin (D.resolution r).numEdges => D.pieceAt r j = x) = {i} :=
    fun _ => Finset.ext fun j => (Finset.mem_filter_univ _).trans
      (Iff.trans ⟨fun hj => D.pieceAt_injective r (hj.trans h.symm), fun hj => hj ▸ h⟩
        Finset.mem_singleton.symm)
  exact (congrArg (fun s => ∑ j ∈ s, dotMap (D.isDualWeb_resolution 2 r).separate j)
    (h₀ _)).trans (Finset.sum_singleton _ _)

/-- There is no transition between resolutions whose degrees are not successive. -/
theorem transition_eq_zero {D : GlFoam.DrawnDiagram} {r r' : D.State}
    (h : ¬D.stateDegree r' = D.stateDegree r + 1) : D.transition 2 ℤ r r' = 0 :=
  Finset.sum_eq_zero fun _ _ => dif_neg fun hs => h (D.stateDegree_step hs)

variable {X : DrawnLink} {A : ArcDictionary X}
  {ρ : ∀ r, StateSpace 2 ℤ (X.diagram.resolution r) →+ MirrorChains X}

/-- The sum of the maps of the resolutions of one degree. -/
def chainMap (ρ : ∀ r, StateSpace 2 ℤ (X.diagram.resolution r) →+ MirrorChains X) (i : ℤ) :
    X.diagram.Chain 2 ℤ i →+ MirrorChains X where
  toFun x := ∑ r : {r : X.diagram.State // X.diagram.stateDegree r = i}, ρ r.1 (x r)
  map_zero' := Finset.sum_eq_zero fun r _ => map_zero (ρ r.1)
  map_add' x y := (Finset.sum_congr rfl fun r _ => map_add (ρ r.1) (x r) (y r)).trans
    Finset.sum_add_distrib

/-- Its values. -/
theorem chainMap_apply (i : ℤ) (x : X.diagram.Chain 2 ℤ i) : chainMap ρ i x =
    ∑ r : {r : X.diagram.State // X.diagram.stateDegree r = i}, ρ r.1 (x r) :=
  rfl

/-! ### Degrees -/

section Degrees

variable (A)

include A

open Classical in
/-- The numbers of crossings of the mirror image of the two signs. -/
theorem numNegative_eq : ((mirrorDrawn X).diagram.numNegative : ℤ) =
    (∑ c, if X.diagram.IsPositive c then 1 else 0) ∧
      ((mirrorDrawn X).diagram.numPositive : ℤ) = ∑ c, if X.diagram.IsPositive c then 0 else 1 := by
  rw [Canon.LinkDiagram.numNegative, Canon.LinkDiagram.numPositive, ← Finset.sum_boole,
    ← Finset.sum_boole, ← Equiv.sum_comp A.cross, ← Equiv.sum_comp A.cross]
  exact ⟨Finset.sum_congr rfl fun c _ => if_congr
      (by rw [← Bool.not_eq_true, A.isPositive_cross, not_not]) rfl rfl,
    Finset.sum_congr rfl fun c _ =>
      (if_congr (A.isPositive_cross c) rfl rfl).trans (ite_not _ _ _)⟩

/-- The number of crossings in the state of a resolution. -/
theorem card_mirrorState (r : X.diagram.State) : ((mirrorState A.cross r).card : ℤ) =
    X.diagram.stateDegree r + (mirrorDrawn X).diagram.numNegative := by
  classical
  rw [(numNegative_eq A).1, stateDegree, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
    ← Finset.filter_univ_mem (mirrorState A.cross r), ← Finset.sum_boole, ← Equiv.sum_comp A.cross]
  refine Finset.sum_congr rfl fun c _ => ?_
  refine (if_congr mem_mirrorState_iff rfl rfl).trans ?_
  rw [DrawnDiagram.crossingSign]
  rcases state_eq_zero_or_one X.uncoloured (r := r) (c := c) with h | h <;>
    by_cases hc : X.diagram.IsPositive c <;> simp [h, hc]

/-- The power of `q` of a resolution. -/
theorem stateShift_eq (r : X.diagram.State) : X.diagram.stateShift 2 r =
    (mirrorDrawn X).diagram.numNegative - (mirrorDrawn X).diagram.numPositive -
      X.diagram.stateDegree r := by
  classical
  rw [(numNegative_eq A).1, (numNegative_eq A).2, stateDegree, stateShift, sub_neg_eq_add,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hl : X.diagram.leftColour c = 1 := X.uncoloured _
  have hr : X.diagram.rightColour c = 1 := X.uncoloured _
  have hb : X.diagram.baseShift 2 c = 1 := by simp [baseShift, hl, hr]
  rw [hb, DrawnDiagram.crossingSign]
  by_cases hc : X.diagram.IsPositive c <;> simp [hc]
  ring

end Degrees

namespace IsStateMap

variable (h : IsStateMap A ρ)
include h

/-- The value at a state of one resolution. -/
theorem apply_eq_zero {r : X.diagram.State} (x : StateSpace 2 ℤ (X.diagram.resolution r))
    {g : KhovanovGenerator (mirrorDrawn X).diagram.toUnorientedDiagram}
    (hg : g.state ≠ mirrorState A.cross r) : ρ r x g = 0 := by
  by_contra h0
  exact hg ((h.mem_range_iff r _).1 ⟨x, rfl⟩ g h0)

/-- The value of the sum at a state. -/
theorem chainMap_apply_apply (i : ℤ) (x : X.diagram.Chain 2 ℤ i)
    (r : {r : X.diagram.State // X.diagram.stateDegree r = i})
    {g : KhovanovGenerator (mirrorDrawn X).diagram.toUnorientedDiagram}
    (hg : g.state = mirrorState A.cross r.1) : chainMap ρ i x g = ρ r.1 (x r) g := by
  rw [chainMap_apply, Finset.sum_apply, Finset.sum_eq_single r]
  · exact fun s _ hs => h.apply_eq_zero _ fun hs' => hs
      (Subtype.ext (mirrorState_bijective.1 (hs'.symm.trans hg)))
  · exact fun hr => absurd (Finset.mem_univ _) hr

/-- Where the sum is not zero. -/
theorem exists_of_chainMap_ne_zero (i : ℤ) (x : X.diagram.Chain 2 ℤ i)
    {g : KhovanovGenerator (mirrorDrawn X).diagram.toUnorientedDiagram}
    (hg : chainMap ρ i x g ≠ 0) :
    ∃ r : {r : X.diagram.State // X.diagram.stateDegree r = i},
      g.state = mirrorState A.cross r.1 ∧ ρ r.1 (x r) g ≠ 0 := by
  rw [chainMap_apply, Finset.sum_apply] at hg
  obtain ⟨r, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
  exact ⟨r, by_contra fun hs => hr (h.apply_eq_zero _ hs), hr⟩

/-- The sum is a map of complexes. -/
theorem khovanovDifferential_chainMap (i : ℤ) (x : X.diagram.Chain 2 ℤ i) :
    khovanovDifferential ℤ (mirrorDrawn X).diagram (chainMap ρ i x) =
      chainMap ρ (i + 1) (X.diagram.differential 2 ℤ i (i + 1) x) := by
  have left : khovanovDifferential ℤ (mirrorDrawn X).diagram (chainMap ρ i x) =
      ∑ r : {r : X.diagram.State // X.diagram.stateDegree r = i},
        ∑ r', ρ r' (X.diagram.transition 2 ℤ r.1 r' (x r)) := by
    rw [chainMap_apply, map_sum]
    exact Finset.sum_congr rfl fun r _ => h.comm r.1 (x r)
  have right : ∀ r' : {r : X.diagram.State // X.diagram.stateDegree r = i + 1},
      ρ r'.1 (X.diagram.differential 2 ℤ i (i + 1) x r') =
        ∑ r : {r : X.diagram.State // X.diagram.stateDegree r = i},
          ρ r'.1 (X.diagram.transition 2 ℤ r.1 r'.1 (x r)) := fun r' => by
    rw [differential, LinearMap.pi_apply, LinearMap.sum_apply, map_sum]
    rfl
  rw [left, chainMap_apply, Finset.sum_congr rfl fun r' _ => right r', Finset.sum_comm]
  refine (Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun r' hr' =>
    Finset.sum_eq_zero fun r _ => ?_) fun _ => rfl).symm
  rw [transition_eq_zero fun hs => hr' ⟨⟨r', hs.trans (by rw [r.2])⟩, rfl⟩, LinearMap.zero_apply,
    map_zero]

end IsStateMap

/-- **The sum of the maps of the resolutions is a comparison.** -/
theorem IsStateMap.isComparison (h : IsStateMap A ρ) : IsComparison X (chainMap ρ) where
  apply_eq_zero_iff i x := by
    have key : x ∈ augmentationIdeal 2 ℤ • (⊤ : Submodule (SymPoly 2 ℤ) (X.diagram.Chain 2 ℤ i)) ↔
        ∀ r : {r : X.diagram.State // X.diagram.stateDegree r = i},
          x r ∈ nullPart 2 (X.diagram.resolution r.1) := mem_smul_top_pi
    rw [key]
    refine ⟨fun h0 r => (h.apply_eq_zero_iff r.1 _).1 (funext fun g => ?_), fun h0 =>
      Finset.sum_eq_zero fun r _ => (h.apply_eq_zero_iff r.1 _).2 (h0 r)⟩
    by_cases hg : g.state = mirrorState A.cross r.1
    · exact (h.chainMap_apply_apply i x r hg).symm.trans (congrFun h0 g)
    · exact h.apply_eq_zero _ hg
  mem_range_iff i z := by
    have hdeg : ∀ g : KhovanovGenerator (mirrorDrawn X).diagram.toUnorientedDiagram, ∀ r,
        g.state = mirrorState A.cross r → g.homologicalDegree = X.diagram.stateDegree r := by
      intro g r hg
      rw [KhovanovGenerator.homologicalDegree, KhovanovGenerator.bracketHeight, hg,
        card_mirrorState, add_sub_cancel_right]
    constructor
    · rintro ⟨x, rfl⟩ g hg
      by_contra h0
      obtain ⟨r, hr, -⟩ := h.exists_of_chainMap_ne_zero i x h0
      exact hg ((hdeg g r.1 hr).trans r.2)
    · intro hz
      have hx : ∀ r : {r : X.diagram.State // X.diagram.stateDegree r = i}, ∃ x, ρ r.1 x =
          fun g => if g.state = mirrorState A.cross r.1 then z g else 0 := fun r =>
        (h.mem_range_iff r.1 _).2 fun g hg => by_contra fun h' => hg (if_neg h')
      choose x hx using hx
      refine ⟨x, funext fun g => ?_⟩
      obtain ⟨r, hr⟩ := mirrorState_bijective (σ := A.cross).2 g.state
      by_cases hi : X.diagram.stateDegree r = i
      · exact (h.chainMap_apply_apply i x ⟨r, hi⟩ hr.symm).trans
          ((congrFun (hx ⟨r, hi⟩) g).trans (if_pos hr.symm))
      · rw [hz g fun h' => hi ((hdeg g r hr.symm).symm.trans h')]
        by_contra h0
        obtain ⟨r', hr', -⟩ := h.exists_of_chainMap_ne_zero i x h0
        exact hi ((congrArg _ (mirrorState_bijective.1 (hr.trans hr'))).trans r'.2)
  comm := h.khovanovDifferential_chainMap
  quantumDegree i j x hx g hg := by
    obtain ⟨r, hr, h0⟩ := h.exists_of_chainMap_ne_zero i x hg
    have := h.degree r.1 _ (x r) (hx r (Set.mem_univ r)) g h0
    rw [KhovanovGenerator.quantumDegree, this, hr, card_mirrorState, stateShift_eq A]
    ring
  state i r v g hg c x hx := by
    obtain ⟨r', hr', h0⟩ := h.exists_of_chainMap_ne_zero i _ hg
    obtain rfl : r' = r := by
      by_contra hne
      refine h0 ?_
      rw [LinearMap.single_apply, Pi.single_eq_of_ne hne, map_zero, Pi.zero_apply]
    rw [(A.isAt_iff c x).1 hx, hr', mem_mirrorState_iff]
  dot i e he s hs q hq x := by
    rw [A.signedDot_mark e he s hs q hq, chainMap_apply, chainMap_apply, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    obtain ⟨f, hf⟩ := exists_plain r.1 he
    rw [← h.dot r.1 f.1 e hf]
    exact congrArg (ρ r.1) (LinearMap.congr_fun (pieceDot_of_pieceAt hf) (x r))

/-- **Every drawn link has a comparison.** -/
theorem exists_isComparison (X : DrawnLink) : ∃ φ, IsComparison X φ := by
  obtain ⟨A⟩ := exists_arcDictionary X
  obtain ⟨ρ, h⟩ := exists_isStateMap A
  exact ⟨_, h.isComparison⟩

end KhRTwo

end
