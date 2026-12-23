/-
Maps of chains that carry dots along.
-/
import Canon.Bridge.Proofs.LevineZemke.PointOperator
import Canon.Other.Proofs.Lemmas.LinkHomology.Saddle.Move

/-!
# Maps that carry dots

Every generator is a product of dots on the generator of its state with all labels `1`.  So maps of
chains that carry each dot to the same operator are equal when they agree on those generators.

## Main results

* `Canon.LinkHomology.pointDot_single`: a dot on a generator;
* `Canon.LinkHomology.comp_pointDot_of_single`: a matrix that carries a dot;
* `Canon.LinkHomology.linearMap_ext_pointDot`: maps that carry dots, compared on the `1`s.
-/

noncomputable section

open Function

namespace Canon.LinkHomology

open UnorientedVirtualTangleDiagram

variable (R : Type*) [CommRing R]

/-- A dot sends a generator to the one with an `x` in place of the `1` on its circle, or to
zero. -/
theorem pointDot_single (D : LinkDiagram) (p : MarkedPoint D.toUnorientedDiagram)
    (g : KhovanovGenerator D.toUnorientedDiagram) :
    pointDot R D p (Pi.single g 1) = if g.label (markedCircle p g.state) = .one then
      Pi.single ⟨g.state, update g.label (markedCircle p g.state) .x⟩ 1 else 0 := by
  classical
  obtain ⟨B₀, x⟩ := g
  funext g'
  obtain ⟨B, y⟩ := g'
  rw [pointDot_apply]
  by_cases hB : B = B₀
  swap
  · split_ifs <;> simp [hB]
  subst hB
  by_cases hy : y (markedCircle p B) = .x <;> by_cases hx : x (markedCircle p B) = .one
  · rw [if_pos hy, if_pos hx, Pi.single_apply, Pi.single_apply]
    refine if_congr ?_ rfl rfl
    simp only [KhovanovGenerator.mk.injEq, heq_eq_eq, true_and]
    exact ⟨fun h => by rw [← h, update_idem, ← hy, update_eq_self],
      fun h => by rw [h, update_idem, ← hx, update_eq_self]⟩
  · rw [if_pos hy, if_neg hx, Pi.zero_apply, Pi.single_apply, if_neg]
    simp only [KhovanovGenerator.mk.injEq, heq_eq_eq, true_and]
    exact fun h => hx (h ▸ update_self _ _ _)
  · rw [if_neg hy, if_pos hx, Pi.single_apply, if_neg]
    simp only [KhovanovGenerator.mk.injEq, heq_eq_eq, true_and]
    exact fun h => hy (h ▸ update_self _ _ _)
  · rw [if_neg hy, if_neg hx, Pi.zero_apply]

variable {R} {D D' : LinkDiagram}

/-- A matrix that lets a dot slide through carries it from one point to the other. -/
theorem comp_pointDot_of_single (F : Chains R D →ₗ[R] Chains R D')
    {p : MarkedPoint D.toUnorientedDiagram} {p' : MarkedPoint D'.toUnorientedDiagram}
    (h : ∀ (g : KhovanovGenerator D.toUnorientedDiagram)
        (g' : KhovanovGenerator D'.toUnorientedDiagram),
      (if g.label (markedCircle p g.state) = .one then
        F (Pi.single (M := fun _ : KhovanovGenerator D.toUnorientedDiagram => R)
          ⟨g.state, update g.label (markedCircle p g.state) .x⟩ 1) g' else 0) =
      if g'.label (markedCircle p' g'.state) = .x then
        F (Pi.single (M := fun _ : KhovanovGenerator D.toUnorientedDiagram => R) g 1)
          ⟨g'.state, update g'.label (markedCircle p' g'.state) .one⟩ else 0) :
    F ∘ₗ pointDot R D p = pointDot R D' p' ∘ₗ F := by
  refine (Pi.basisFun R _).ext fun g => funext fun g' => ?_
  obtain ⟨B', y⟩ := g'
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Pi.basisFun_apply, pointDot_apply,
    pointDot_single R D p g]
  refine Eq.trans ?_ (h g ⟨B', y⟩)
  split_ifs
  · rfl
  · rw [map_zero]; rfl

/-- The generator of a state with all labels `1`. -/
def onesChain (R : Type*) [CommRing R] (D : LinkDiagram) (B : Finset (Fin D.numCrossings)) :
    Chains R D :=
  Pi.single ⟨B, fun _ => .one⟩ 1

/-- A dot squares to zero. -/
theorem pointDot_mul_self (D : LinkDiagram) (p : MarkedPoint D.toUnorientedDiagram) :
    pointDot R D p * pointDot R D p = 0 := by
  refine LinearMap.ext fun v => funext fun g => ?_
  obtain ⟨B, y⟩ := g
  simp [pointDot_apply, update_self]

/-- Maps that carry each dot to the same operator agree if they agree where all labels are
`1`. -/
theorem linearMap_ext_pointDot {M : Type*} [AddCommMonoid M] [Module R M]
    {F G : Chains R D →ₗ[R] M} (T : MarkedPoint D.toUnorientedDiagram → M →ₗ[R] M)
    (hF : ∀ p, F ∘ₗ pointDot R D p = T p ∘ₗ F) (hG : ∀ p, G ∘ₗ pointDot R D p = T p ∘ₗ G)
    (h : ∀ B, F (onesChain R D B) = G (onesChain R D B)) : F = G := by
  classical
  refine (Pi.basisFun R _).ext fun g => ?_
  rw [Pi.basisFun_apply]
  obtain ⟨B, x⟩ := g
  induction hn : (Finset.univ.filter fun c => x c = .x).card generalizing x with
  | zero =>
    have hx : x = fun _ => .one := funext fun c => by
      cases hc : x c
      · rfl
      · exact absurd (Finset.card_eq_zero.1 hn) (Finset.ne_empty_of_mem (a := c) (by simp [hc]))
    subst hx
    exact h B
  | succ n ih =>
    have hpos : 0 < (Finset.univ.filter fun c => x c = .x).card := by rw [hn]; exact n.succ_pos
    obtain ⟨c, hc⟩ := Finset.card_pos.1 hpos
    rw [Finset.mem_filter] at hc
    obtain ⟨p, rfl⟩ := D.toUnorientedDiagram.circleOf_surjective B c
    have hdot : pointDot R D p (Pi.single ⟨B, update x (markedCircle p B) .one⟩ 1) =
        Pi.single (⟨B, x⟩ : KhovanovGenerator D.toUnorientedDiagram) 1 := by
      rw [pointDot_single, if_pos (update_self _ _ _)]
      congr
      exact (update_idem ..).trans (update_eq_self_iff.2 hc.2.symm)
    have e := ih (update x (markedCircle p B) .one) (by
      have : (Finset.univ.filter fun c => update x (markedCircle p B) .one c = .x) =
          (Finset.univ.filter fun c => x c = .x).erase (markedCircle p B) := by
        ext c
        rcases eq_or_ne c (markedCircle p B) with rfl | hne <;> simp [*]
      rw [this, Finset.card_erase_of_mem, hn]
      · rfl
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hc.2⟩)
    rw [← hdot, ← LinearMap.comp_apply, ← LinearMap.comp_apply, hF, hG, LinearMap.comp_apply,
      LinearMap.comp_apply, e]

end Canon.LinkHomology

end
