import Canon.Kontsevich.LoopExpansion.Proofs.RingBase
import Canon.Lemmas.Jacobi.Wheeling.ModulePlumbing
import Canon.Lemmas.SkeinStructure.LoopExpansion.CabledKernel

/-!
# The element of a ring on its three places

For an associator with rational coefficients, the element of a ring round one strand times a bead
whose closure is the factor of the unknot, turned and joined, is the kernel up to rotations round
the ring.  A bead on its left side stays on the left edge when it is cabled.

## Main results

* `SkeinStructure.LoopExpansion.embedSites_component_kernel`: the kernel on other sites.
* `SkeinStructure.LoopExpansion.ringClass_ringElement_sub_mem`: the element on the three places.
* `SkeinStructure.LoopExpansion.pull_mul_pull_beadOn`: a bead on the cabled left side.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram StrandChord GradedCompletion Kontsevich Aarhus

section kernel

variable {k : Type*} [Field k] [CharZero k] {S T : Type} [DecidableEq S] [DecidableEq T]
  {κT : T → SiteKind} {κ : S → SiteKind}
  [Fact (∀ t, κT t = SiteKind.interval ∨ κT t = SiteKind.asterisk)]
  [Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)] {e : T → S}
  {r : S → Option T}

/-- The kernel of the Wheeling theorem on a larger set of sites. -/
theorem embedSites_component_kernel (h : Function.IsPartialInv e r)
    (hκ : ∀ t, κ (e t) = κT t) (z x : T) (hzx : z ≠ x) (hx : κT x = SiteKind.asterisk)
    (hzx' : e z ≠ e x) (hx' : κ (e x) = SiteKind.asterisk) (d : ℕ) :
    embedSites k κT κ h hκ
        (component (degreePart k κT) d (kernel k κT z x hzx hx)) =
      component (degreePart k κ) d (kernel k κ (e z) (e x) hzx' hx') := by
  rw [component_kernel, component_kernel, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [embedSites_mul, map_smul, embedSites_of, colourHom_apply, colourHom_apply,
    embedSites_union k κT κ h hκ x (Or.inl hx) (Or.inl hx'), stack_one_def, embedSites_of,
    of_iso (iso_embedSites_empty κ h), ← stack_one_def]
  refine congrArg (_ * ·) (congrArg (_ • ·) (of_iso (Iso.of_same (V := Empty)
    (L := Fin q.2 ⊕ Fin q.2) rfl (fun s => ?_) ..)))
  show (r s).elim [] (struts z x hzx q.2).legs = (struts (e z) (e x) hzx' q.2).legs s
  rcases hr : r s with _ | t
  · have hne : ∀ t, s ≠ e t := fun t ht => by
      rw [(h t s).2 ht.symm] at hr
      cases hr
    exact ((if_neg (hne z)).trans (if_neg (hne x))).symm
  · obtain rfl := (h t s).1 hr
    show (if t = z then _ else if t = x then _ else []) =
      if e t = e z then _ else if e t = e x then _ else []
    simp only [h.injective.eq_iff]

end kernel

section value

variable {Φ : CompletedChordAlgebra ℚ (Fin 3)}

local instance : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero

/-- The strand and the colour are plain. -/
local instance strandColourFact :
    Fact (∀ s : Fin 2, (![SiteKind.interval, SiteKind.asterisk] : Fin 2 → SiteKind) s =
        SiteKind.interval ∨ (![SiteKind.interval, SiteKind.asterisk] : Fin 2 → SiteKind) s =
      SiteKind.asterisk) :=
  ⟨fun s => by fin_cases s <;> simp⟩

/-- The place of the first site at `some 0`, of the second at `none`. -/
def besidePlace : Fin 2 → Option (Fin 1) := ![some 0, none]

/-- The two sites back. -/
def besidePlaceInv : Option (Fin 1) → Option (Fin 2)
  | none => some 1
  | some _ => some 0

/-- They are inverse to each other. -/
theorem isPartialInv_besidePlace : Function.IsPartialInv besidePlace besidePlaceInv := by
  unfold Function.IsPartialInv
  decide

/-- The kinds with the ring a circle. -/
def besideCircle : Option (Fin 1) → SiteKind
  | none => SiteKind.circle
  | some _ => SiteKind.interval

/-- The ring may be closed. -/
theorem closable_besideCircle (s : Option (Fin 1)) : besideCircle s = SiteKind.interval ∨
    (SiteKind.interval = SiteKind.interval ∧ besideCircle s = SiteKind.circle) := by
  cases s
  exacts [Or.inr ⟨rfl, rfl⟩, Or.inl rfl]

/-- The kinds agree. -/
theorem besideCircle_besidePlace (t : Fin 2) :
    besideCircle (besidePlace t) = ![SiteKind.interval, SiteKind.circle] t := by
  fin_cases t <;> rfl

/-- The three places, the sides on the second circle. -/
theorem isJoining_sides : IsJoining (fun _ : Fin 3 => SiteKind.interval)
    (fun _ : Fin 2 => SiteKind.circle) (![[0], [1, 2]] : Fin 2 → List (Fin 3)) :=
  ⟨⟨by decide, fun s s' h => by fin_cases s <;> fin_cases s' <;> simp_all, by decide⟩,
    fun _ => Or.inr ⟨fun _ _ => rfl, Or.inr rfl⟩⟩

/-- Closing the ring of the joined places is joining them to circles and opening the wire. -/
theorem closeStrands_join_threePlaces (z : TangleSpace ℚ (fun _ : Fin 3 => SiteKind.interval)) :
    closeStrands ℚ (fun _ : Option (Fin 1) => SiteKind.interval) besideCircle
        closable_besideCircle (TangleSpace.join ℚ _ _ threePlaces isJoining_threePlaces z) =
      embedSites ℚ ![SiteKind.interval, SiteKind.circle] besideCircle isPartialInv_besidePlace
        besideCircle_besidePlace (openCircle ℚ isOpening_wire
          (TangleSpace.join ℚ _ _ ![[0], [1, 2]] isJoining_sides z)) := by
  induction z using induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul c a ha => simp only [map_smul, ha]
  | hof D =>
    rw [TangleSpace.join_of, TangleSpace.join_of, openCircle_of, closeStrands_of, embedSites_of]
    refine of_iso (Iso.of_same (V := D.V) (L := D.L) rfl (fun s => ?_) ..)
    rcases s with _ | s <;> rfl

/-- The strand and the colour on the other indices. -/
theorem besideColour_besidePlace (t : Fin 2) :
    besideColour (Fin 1) (besidePlace t) = ![SiteKind.interval, SiteKind.asterisk] t := by
  fin_cases t <;> rfl

/-- Closing the symmetrised colour is symmetrising it onto the circle. -/
theorem closeStrands_colourToStrand_embedSites
    (y : TangleSpace ℚ ![SiteKind.interval, SiteKind.asterisk]) :
    closeStrands ℚ (fun _ : Option (Fin 1) => SiteKind.interval) besideCircle
        closable_besideCircle (colourToStrand (embedSites ℚ _ (besideColour (Fin 1))
          isPartialInv_besidePlace besideColour_besidePlace y)) =
      embedSites ℚ ![SiteKind.interval, SiteKind.circle] besideCircle isPartialInv_besidePlace
        besideCircle_besidePlace (symmetrizationAt ℚ (1 : Fin 2)
          ![SiteKind.interval, SiteKind.asterisk] ![SiteKind.interval, SiteKind.circle]
          (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => by fin_cases t <;> simp_all) y) := by
  induction y using induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul c a ha => simp only [map_smul, ha]
  | hof D =>
    rw [embedSites_of, colourToStrand, symmetrizationAt_of_eq, symmetrizationAt_of_eq, map_smul,
      map_smul, map_list_sum, map_list_sum, List.map_map, List.map_map]
    have hlegs : (D.embedSites isPartialInv_besidePlace).legs none = D.legs 1 := rfl
    rw [show (D.embedSites isPartialInv_besidePlace).numLegs none = D.numLegs 1 from rfl, hlegs]
    refine congrArg (_ • ·) (congrArg List.sum (List.map_congr_left fun q _ => ?_))
    show closeStrands ℚ _ besideCircle closable_besideCircle
        (of ℚ _ ((D.embedSites isPartialInv_besidePlace).setLegs none q)) =
      embedSites ℚ _ besideCircle isPartialInv_besidePlace besideCircle_besidePlace
        (of ℚ _ (D.setLegs 1 q))
    rw [closeStrands_of, embedSites_of]
    exact (of_iso (iso_embedSites_setLegs besideCircle D isPartialInv_besidePlace 1 q)).symm

/-- **The element on the three places is the kernel up to rotations round the ring.** -/
theorem ringClass_ringElement_sub_mem (hΦ : IsAssociator ℚ Φ)
    (h1 : component (ChordAlgebra.degreePart ℚ (Fin 3)) 1 Φ = 0)
    (hc : CompletedChordAlgebra.IsComulSquare ℂ
      (CompletedChordAlgebra.baseChange (algebraMap ℚ ℂ) Φ))
    {β : CompletedChordAlgebra ℚ (Fin 1)}
    (hβ : circleClosure ℚ β = Ring.inverse (ParenthesizedDiagram.humpValue Φ)) (d : ℕ) :
    ringClass (component (ChordAlgebra.degreePart ℚ (Fin 3)) d
        ((ringElement hΦ true).val * CompletedChordAlgebra.pull ℚ (beadOn (1 : Fin 3)) β)) -
      colourToStrand (component (degreePart ℚ (besideColour (Fin 1))) d
        (kernel ℚ (besideColour (Fin 1)) (some 0) none (Option.some_ne_none 0)
          (besideColour_none (Fin 1)))) ∈
      rotationDefects ℚ (fun _ : Option (Fin 1) => SiteKind.interval) none := by
  refine sub_mem_rotationDefects (x := none) closable_besideCircle rfl
    (fun s hs => by cases s; exacts [absurd rfl hs, rfl])
    (fun s => by cases s <;> simp [besideCircle]) ?_
  have hK : component (degreePart ℚ (besideColour (Fin 1))) d
      (kernel ℚ (besideColour (Fin 1)) (some 0) none (Option.some_ne_none 0)
        (besideColour_none (Fin 1))) =
      embedSites ℚ ![SiteKind.interval, SiteKind.asterisk] (besideColour (Fin 1))
        isPartialInv_besidePlace besideColour_besidePlace (component _ d
          (kernel ℚ ![SiteKind.interval, SiteKind.asterisk] 0 1 (by decide) rfl)) :=
    (embedSites_component_kernel
      (κT := (![SiteKind.interval, SiteKind.asterisk] : Fin 2 → SiteKind))
      isPartialInv_besidePlace besideColour_besidePlace 0 1 (by decide) rfl (Option.some_ne_none 0)
      (besideColour_none (Fin 1)) d).symm
  rw [ringClass, LinearMap.comp_apply, LinearMap.comp_apply, closeStrands_join_threePlaces, hK,
    closeStrands_colourToStrand_embedSites,
    ← openCircle_circleClass_hopfRing_rat hΦ h1 hc d, ← hβ]
  refine congrArg (embedSites ℚ ![SiteKind.interval, SiteKind.circle] besideCircle
    isPartialInv_besidePlace besideCircle_besidePlace) (congrArg (openCircle ℚ isOpening_wire) ?_)
  refine Eq.trans ?_ (congrArg (circleClass ℚ 2) (closures_component_mul_pull_beadOn ℚ
    (comp := (![0, 1, 1] : Fin 3 → Fin 2)) (o := ![[0], [1, 2]]) (by decide) (by decide) 1
    (CompletedChordAlgebra.glue ℚ (fun a : Fin 3 => (a, 0)) ![false, false, true]
      (ringElement hΦ true).val) β (ParenthesizedDiagram.hopfRing.combinatorialIntegral Φ)
    (combinatorialIntegral_hopfRing_apply hΦ) d))
  rw [circleClass_closures ⟨by decide, fun s s' h => by fin_cases s <;> fin_cases s' <;> simp_all,
    by decide⟩ (by decide) isJoining_sides]
  refine congrArg (TangleSpace.join ℚ _ _ _ isJoining_sides) ?_
  show reverseSites ℚ _ ![false, false, true] _ (strandClassHom ℚ (Fin 3) _) =
    strandClassHom ℚ (Fin 3) _
  rw [component_mul, component_mul, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_mul (strandClassHom ℚ (Fin 3)), map_mul (strandClassHom ℚ (Fin 3)),
    CompletedChordAlgebra.component_glue]
  have hb : strandClassHom ℚ (Fin 3) (component (ChordAlgebra.degreePart ℚ (Fin 3)) q.2
      (CompletedChordAlgebra.pull ℚ (beadOn (1 : Fin 3)) β)) ∈
        legsOnly ℚ (fun _ : Fin 3 => SiteKind.interval) {a | beadOn (1 : Fin 3) a ≠ none} :=
    strandClassHom_mem_legsOnly (CompletedChordAlgebra.supportedOn_pull _ β q.2)
  refine ((reverseSites_mul_of_mem_legsOnly _ (fun a ha h => ?_) hb _).2).trans
    (congrArg (· * _) (strandClass_glue _ _).symm)
  fin_cases a <;> simp_all [beadOn]

end value

section cabled

variable {Φ : CompletedChordAlgebra ℚ (Fin 3)} {ι T : Type} [Fintype ι] [DecidableEq ι] [Fintype T]
  [DecidableEq T]

omit [DecidableEq T] in
/-- A bead on the left side cabled is a bead on the left edge. -/
theorem pull_mul_pull_beadOn {k : Type*} [CommRing k] {cab : ι → Option (Fin 3)} {l : ι}
    (hl : ∀ s, cab s = some 1 ↔ s = l) (x : CompletedChordAlgebra k (Fin 3))
    (β : CompletedChordAlgebra k (Fin 1)) :
    CompletedChordAlgebra.pull k cab (x * CompletedChordAlgebra.pull k (beadOn (1 : Fin 3)) β) =
      CompletedChordAlgebra.pull k cab x * CompletedChordAlgebra.pull k (beadOn l) β := by
  rw [map_mul, CompletedChordAlgebra.pull_pull]
  refine congrArg (_ * ·)
    (congrArg (fun f => CompletedChordAlgebra.pull k f β) (funext fun s => ?_))
  show (cab s).bind (beadOn 1) = beadOn l s
  rcases hs : cab s with _ | a
  · rw [beadOn, if_neg fun e => by simp [(hl s).2 e] at hs]
    rfl
  · by_cases ha : a = 1
    · subst ha
      simp [beadOn, (hl s).1 hs]
    · have : s ≠ l := fun e => ha (Option.some.inj (hs.symm.trans ((hl s).2 e)))
      simp [beadOn, ha, this]

end cabled

end SkeinStructure.LoopExpansion

end
