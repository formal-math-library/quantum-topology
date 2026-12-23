/-
The edges of the Khovanov cube of a planar code as edge maps of cubes of circles.
-/
import Canon.Bridge.Proofs.LinkHomology.Generators
import Canon.Lemmas.FoamCategories.KhRTwo.EdgeMaps
import Canon.Lemmas.Khovanov.LeeCubePoints
import Canon.Lemmas.Lee.Canonical

/-!
# Edges of the Khovanov cube

The edges of the cube of resolutions of a planar code are edge maps between labellings of circles
that contain given points, the slots and the free circles.

## Main definitions

* `KhRTwo.isX`: the circles labelled `x`.

## Main results

* `KhRTwo.mergeOrSplit_circleOf`: an edge merges two circles or splits one.
* `KhRTwo.edgeCoeff_eq`: the coefficients of an edge.
-/

open Canon Canon.LinkHomology KhovanovB.CubeCommutes

namespace KhRTwo

variable {K : UnorientedDiagram} {a : Fin K.numCrossings} {B B' : Finset (Fin K.numCrossings)}

/-- Every circle of a state contains a point. -/
theorem surjective_circleOf (B : Finset (Fin K.numCrossings)) :
    Function.Surjective (K.circleOf B) :=
  Sum.rec (fun C => have ⟨x, _, hx⟩ := Finset.mem_image.1 C.2
    ⟨.inl x, congrArg Sum.inl (Subtype.ext hx)⟩) fun i => ⟨.inr i, rfl⟩

open Diagram.PD in
/-- A smoothing arc lies on one circle. -/
theorem circleThrough_smoothPartner (hK : K.IsPlanar) (B : Finset (Fin K.numCrossings))
    (x : Fin K.numCrossings × Fin 4) :
    K.circleThrough B (K.smoothPartner B x) = K.circleThrough B x := by
  let s : Fin K.numCrossings → Bool := fun c => decide (c ∈ B)
  have h := (congrArg _ (smooth_ofUnoriented K hK s x)).symm.trans
    ((dartCircle_ofUnoriented_eq_iff K hK s _ x).1 ((ofUnoriented K hK).dartCircle_smooth s x))
  rwa [show trueSet s = B from trueSet_decide_mem B] at h

open Diagram.PD in
/-- **An edge of the cube** of a planar code merges two circles or splits one. -/
theorem mergeOrSplit_circleOf (hK : K.IsPlanar) (ha : a ∉ B) :
    MergeOrSplit (K.circleOf B) (K.circleOf (insert a B)) (.inl (a, 0)) (.inl (a, 2)) := by
  let D := ofUnoriented K hK
  let s : Finset (Fin K.numCrossings) → Fin K.numCrossings → Bool := fun B c => decide (c ∈ B)
  let e : MarkedPoint K → D.Edge := Sum.elim D.edgeOf .inr
  have key : ∀ B x y, D.circleOf (s B) (e x) = D.circleOf (s B) (e y) ↔
      K.circleOf B x = K.circleOf B y := by
    intro B x y
    have h : ∀ x, circleToUnoriented K hK (s B) (D.circleOf (s B) (e x)) =
        K.circleOf (trueSet (s B)) x := by
      rintro (x | i)
      exacts [circleToUnoriented_dartCircle K hK _ x, rfl]
    have h' : K.circleOf (trueSet (s B)) x = K.circleOf (trueSet (s B)) y ↔
        K.circleOf B x = K.circleOf B y := by
      rw [show trueSet (s B) = B from trueSet_decide_mem B]
    exact (bijective_circleToUnoriented K hK _).injective.eq_iff.symm.trans
      ((Iff.of_eq (congrArg₂ _ (h x) (h y))).trans h')
  have hs : s (insert a B) = Function.update (s B) a true := funext fun c => by
    by_cases hc : c = a <;> simp [s, hc]
  have h := MergeOrSplit.comp e (p := .inl (a, 0)) (q := .inl (a, 2))
    (KhovanovB.mergeOrSplit_of_isPlanar D.isPlanar (s B) (s (insert a B)) a (decide_eq_false ha) hs)
  simpa only [MergeOrSplit, Refines, ne_eq, key] using h

/-- The circles labelled `x`. -/
def isX {C : Type*} (l : C → KhovanovLabel) (c : C) : Bool :=
  l c = .x

/-- **The coefficients of an edge** of the cube. -/
theorem edgeCoeff_eq
    (h : MergeOrSplit (K.circleOf B) (K.circleOf B') (.inl (a, 0)) (.inl (a, 2)))
    (l : K.Circle B → KhovanovLabel) (l' : K.Circle B' → KhovanovLabel) :
    KhovanovGenerator.edgeCoeff (0 : ℤ) 0 a ⟨B, l⟩ ⟨B', l'⟩ =
      edgeCoeff (K.circleOf B) (K.circleOf B') (.inl (a, 0)) (.inl (a, 2)) mulCoeff comulCoeff
        (isX l) (isX l') := by
  have hx : ∀ c c', isX l' c' = isX l c ↔ l c = l' c' := fun c c' => by
    unfold isX
    cases l c <;> cases l' c' <;> simp
  have hagree : KhovanovGenerator.AgreeAwayFrom a ⟨B, l⟩ ⟨B', l'⟩ ↔
      ∀ z, K.circleOf B z ≠ K.circleOf B (.inl (a, 0)) →
        K.circleOf B z ≠ K.circleOf B (.inl (a, 2)) →
          isX l' (K.circleOf B' z) = isX l (K.circleOf B z) := by
    constructor
    · rintro ⟨h₁, h₂⟩ (x | i) h0 h2
      · exact (hx _ _).2 (h₁ x h0 h2)
      · exact (hx _ _).2 (h₂ i)
    · intro H
      exact ⟨fun x h0 h2 => (hx _ _).1 (H (.inl x) h0 h2), fun i => (hx _ _).1
        (H (.inr i) (by simp [UnorientedDiagram.circleOf, UnorientedDiagram.circleThrough])
          (by simp [UnorientedDiagram.circleOf, UnorientedDiagram.circleThrough]))⟩
  have mul : ∀ u v w : KhovanovLabel,
      frobeniusMul (0 : ℤ) 0 u v w = mulCoeff (u = .x) (v = .x) (w = .x) := by
    intro u v w
    cases u <;> cases v <;> cases w <;> simp [frobeniusMul, mulCoeff]
  have comul : ∀ u v w : KhovanovLabel,
      frobeniusComul (0 : ℤ) 0 u v w = comulCoeff (u = .x) (v = .x) (w = .x) := by
    intro u v w
    cases u <;> cases v <;> cases w <;> simp [frobeniusComul, comulCoeff]
  simp only [KhovanovGenerator.edgeCoeff, edgeCoeff, hagree]
  by_cases he : K.circleOf B (.inl (a, 0)) = K.circleOf B (.inl (a, 2))
  · have h1 := (h.split he).1
    rw [if_pos he]
    exact if_congr Iff.rfl ((if_neg (not_not.2 he)).trans ((if_pos h1).trans (comul _ _ _))) rfl
  · rw [if_neg he]
    exact if_congr Iff.rfl ((if_pos he).trans (mul _ _ _)) rfl

/-- The labels of circles of which some are labelled `x`. -/
def labelOf {C : Type*} (ℓ : C → Bool) (c : C) : KhovanovLabel :=
  if ℓ c then .x else .one

/-- Labels are read back. -/
theorem isX_labelOf {C : Type*} (ℓ : C → Bool) : isX (labelOf ℓ) = ℓ := by
  funext c
  unfold isX labelOf
  cases ℓ c <;> simp

/-- Labels are made back. -/
theorem labelOf_isX {C : Type*} (l : C → KhovanovLabel) : labelOf (isX l) = l := by
  funext c
  unfold isX labelOf
  cases h : l c <;> simp [h]

/-- The chains of the labellings of the circles of one state. -/
noncomputable def place (B : Finset (Fin K.numCrossings)) :
    ((K.Circle B → Bool) → ℤ) →ₗ[ℤ] (KhovanovGenerator K → ℤ) :=
  Function.ExtendByZero.linearMap ℤ fun ℓ => ⟨B, labelOf ℓ⟩

/-- Generators of one state are labellings. -/
theorem mk_labelOf_injective (B : Finset (Fin K.numCrossings)) :
    Function.Injective fun ℓ : K.Circle B → Bool => (⟨B, labelOf ℓ⟩ : KhovanovGenerator K) :=
  fun ℓ ℓ' h => by
    have h' : labelOf ℓ = labelOf ℓ' := eq_of_heq (KhovanovGenerator.mk.inj h).2
    rw [← isX_labelOf ℓ, h', isX_labelOf]

/-- The coefficient of a labelling. -/
theorem place_mk (F : (K.Circle B → Bool) → ℤ) (l : K.Circle B → KhovanovLabel) :
    place B F ⟨B, l⟩ = F (isX l) := by
  conv_lhs => rw [← labelOf_isX l]
  exact (mk_labelOf_injective B).extend_apply F 0 (isX l)

/-- There are no labellings of other states. -/
theorem place_of_ne (F : (K.Circle B → Bool) → ℤ) {g : KhovanovGenerator K} (h : g.state ≠ B) :
    place B F g = 0 :=
  Function.extend_apply' _ _ _ fun ⟨_, hℓ⟩ => h (hℓ ▸ rfl)

/-- The chain of one labelling. -/
theorem place_single (ℓ : K.Circle B → Bool) :
    place B (Pi.single ℓ 1) = Pi.single (⟨B, labelOf ℓ⟩ : KhovanovGenerator K) 1 := by
  funext g
  by_cases h : g.state = B
  · obtain ⟨B', l⟩ := g
    subst h
    rw [place_mk, Pi.single_apply, Pi.single_apply]
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · rw [← h, labelOf_isX]
    · rw [eq_of_heq (KhovanovGenerator.mk.inj h).2, isX_labelOf]
  · rw [place_of_ne _ h, Pi.single_eq_of_ne]
    rintro rfl
    exact h rfl

open Classical in
/-- **The differential** on the labellings of one state is the signed sum of the edge maps. -/
theorem bracketDifferential_place (hK : K.IsPlanar) (F : (K.Circle B → Bool) → ℤ) :
    bracketDifferential ℤ K 0 0 (place B F) = ∑ a, if a ∉ B then
      ((-1 : ℤ) ^ (B.filter fun b => a < b).card) • place (insert a B) (FoamCat.Sl2.edgeLin
        (K.circleOf B) (K.circleOf (insert a B)) (.inl (a, 0)) (.inl (a, 2)) F) else 0 := by
  have key : (bracketDifferential ℤ K 0 0).comp (place B) = ∑ a, if a ∉ B then
      ((-1 : ℤ) ^ (B.filter fun b => a < b).card) • (place (insert a B)).comp (FoamCat.Sl2.edgeLin
        (K.circleOf B) (K.circleOf (insert a B)) (.inl (a, 0)) (.inl (a, 2))) else 0 := by
    refine (Pi.basisFun ℤ _).ext fun ℓ => funext fun g => ?_
    rw [Pi.basisFun_apply, LinearMap.comp_apply, place_single, bracketDifferential,
      Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.of_apply,
      LinearMap.sum_apply, Finset.sum_apply, KhovanovGenerator.differentialCoeff]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a ∉ B
    · rw [if_pos ha, LinearMap.smul_apply, Pi.smul_apply, LinearMap.comp_apply, smul_eq_mul]
      by_cases hg : g.state = insert a B
      · obtain ⟨B', l⟩ := g
        subst hg
        rw [if_pos ⟨ha, rfl⟩, place_mk, FoamCat.Sl2.edgeLin_single,
          edgeCoeff_eq (mergeOrSplit_circleOf hK ha), isX_labelOf]
      · rw [if_neg fun h => hg h.2, place_of_ne _ hg, mul_zero]
    · rw [if_neg ha, if_neg fun h => ha h.1]
      rfl
  refine (LinearMap.congr_fun key F).trans ?_
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> rfl

end KhRTwo
