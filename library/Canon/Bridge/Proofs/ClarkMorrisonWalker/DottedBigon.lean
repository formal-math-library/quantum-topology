/-
What does not vanish among the dotted entries of a second move.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ColourLifts
import Canon.Bridge.Proofs.ClarkMorrisonWalker.DressedSurfaces
import Canon.Bridge.Proofs.ClarkMorrisonWalker.RelabelledHoms
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.PlainValue
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.InducedMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.SecondMoveMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.RelabelBirthDeath

/-!
# The dotted entries of a second move

The plain functor followed by the passage to dotted combinations still forgets no value.  So only
zero kills the surface of a second move followed by the edge of the other new crossing, also
modulo the dotted relations, and this survives relabellings at both ends, whose entries are
isomorphisms.

## Main results

* `Canon.ClarkMorrisonWalker.localValue_eq_zero_of_dottedMap`;
* `Canon.ClarkMorrisonWalker.isIso_dottedMap_disorientedRelabelEntry`;
* `Canon.ClarkMorrisonWalker.eq_zero_of_smul_dottedMap_bigonHom`,
  `Canon.ClarkMorrisonWalker.eq_zero_of_smul_dottedMap_dressed`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- What the plain functor and the passage to dotted combinations send to zero has value zero. -/
theorem localValue_eq_zero_of_dottedMap {X Y : BarNatan.UndottedCob R 0} (z : X ⟶ Y)
    (hz : dottedMap ((plainFunctor R ω).map z) = 0) :
    BarNatan.localValue R X.smoothing Y.smoothing z.1 = 0 := by
  have key : ∀ (q : (DisorientedLocalCob.of (DisorientedSmoothing.ofCircles X.smoothing.Circle) :
        DisorientedLocalCob (dottedNeckRelations R ω)) ⟶
      DisorientedLocalCob.of (DisorientedSmoothing.ofCircles Y.smoothing.Circle)) x y,
      localCoeff (S := DisorientedSmoothing.ofCircles X.smoothing.Circle)
          (T := DisorientedSmoothing.ofCircles Y.smoothing.Circle) ω subset_rfl x y
          ((DisorientedLocalCob.toDottedRelations R ω).map q) =
        localCoeff (S := DisorientedSmoothing.ofCircles X.smoothing.Circle)
          (T := DisorientedSmoothing.ofCircles Y.smoothing.Circle) ω
          dottedNeckRelations_subset x y q := by
    intro q x y
    induction q using Quot.ind with | _ a => rfl
  refine LinearMap.ext fun a => funext fun y => ?_
  rw [← Finset.univ_sum_single a]
  simp only [_root_.map_sum, Finset.sum_apply, LinearMap.zero_apply, Pi.zero_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show Pi.single x (a x) = a x • Pi.single (M := fun _ => R) x (1 : R) by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, Pi.smul_apply,
    ← localCoeff_plainLocalHom (ω := ω) z.1, ← key,
    show (DisorientedLocalCob.toDottedRelations R ω).map
      (plainLocalHom R ω X.smoothing Y.smoothing z.1) = 0 from hz]
  simp

/-- The surface of a relabelling between a state and its copy is invertible. -/
theorem isIso_dottedMap_disorientedRelabelEntry {D D₁ : LinkDiagram} (M : D.Relabelling D₁)
    {B : Finset (Fin D.numCrossings)} {B₁ : Finset (Fin D₁.numCrossings)}
    (hB : B₁ = B.image M.crossing) :
    IsIso (dottedMap (LinkHomology.MovieStep.disorientedRelabelEntry R ω M B B₁)) := by
  have hB' : ∀ c, M.crossing c ∈ B₁ ↔ c ∈ B := fun c => by simp [hB]
  have e : dottedMap (stateHom R ω (isSeamPairing_crossingMate M.crossing B B₁)
        (alongMap M.point)) =
      _root_.ClarkMorrisonWalker.otherClass
        (DisorientedSurface.upperCylinder (stateRelabelling M hB')) :=
    congrArg _root_.ClarkMorrisonWalker.otherClass
      (Quotient.sound (isHomeomorphic_stateSurface_relabel M hB'))
  have hi : IsIso (dottedMap (stateHom R ω (isSeamPairing_crossingMate M.crossing B B₁)
      (alongMap M.point))) := by
    rw [e]
    exact ⟨_, _root_.ClarkMorrisonWalker.otherClass_upper_lower _,
      _root_.ClarkMorrisonWalker.otherClass_lower_upper _⟩
  rw [LinkHomology.MovieStep.disorientedRelabelEntry, if_pos hB, dottedMap_smul]
  obtain ⟨inv, h₁, h₂⟩ := hi
  have hs : (LinkHomology.MovieStep.relabelSign M.crossing B : R) *
      (LinkHomology.MovieStep.relabelSign M.crossing B : R) = 1 := by
    rw [LinkHomology.MovieStep.relabelSign, Int.cast_pow, ← mul_pow]
    simp
  refine ⟨(LinkHomology.MovieStep.relabelSign M.crossing B : R) • inv, ?_, ?_⟩
  · rw [Linear.smul_comp, Linear.comp_smul, smul_smul, hs, one_smul, h₁]
  · rw [Linear.smul_comp, Linear.comp_smul, smul_smul, hs, one_smul, h₂]

/-- The entries of a relabelling commute with the edges. -/
theorem disorientedRelabelEntry_comp_edgeMap {D D₁ : LinkDiagram} (M : D.Relabelling D₁)
    {B C : Finset (Fin D.numCrossings)} {B₁ C₁ : Finset (Fin D₁.numCrossings)}
    (hB : B₁ = B.image M.crossing) (hC : C₁ = C.image M.crossing) :
    LinkHomology.MovieStep.disorientedRelabelEntry R ω M B B₁ ≫ edgeMap ω D₁ B₁ C₁ =
      edgeMap ω D B C ≫ LinkHomology.MovieStep.disorientedRelabelEntry R ω M C C₁ := by
  obtain ⟨φ, hφ, -⟩ := LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel (R := R)
    (ω := ω) M (isSquareZero R ω D) (isSquareZero R ω D₁)
  have e := sum_mapEntry_comp_edgeMap φ B C₁
  rwa [Finset.sum_eq_single B₁, Finset.sum_eq_single C, hφ, hφ] at e
  · intro A _ hne
    rw [hφ, LinkHomology.MovieStep.disorientedRelabelEntry, if_neg, Limits.comp_zero]
    exact fun e => hne (Finset.image_injective M.crossing.injective (e.symm.trans hC))
  · exact fun hn => absurd (Finset.mem_univ C) hn
  · intro B' _ hne
    rw [hφ, LinkHomology.MovieStep.disorientedRelabelEntry, if_neg, Limits.zero_comp]
    exact fun e => hne (e.trans hB.symm)
  · exact fun hn => absurd (Finset.mem_univ _) hn

variable {D D' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar} (M : ReidemeisterTwoData D D')
  {κ : FormalComparison (plainFunctor R ω) hD} {κ' : FormalComparison (plainFunctor R ω) hD'}
  {k : PointColouring D} {k' : PointColouring D'}
  (h2 : ∀ c : R, 2 * c = 0 → c = 0) (hω : (ω : R) ^ 2 = -1)
  (hκ : ∀ B, κ.IsColouredAt k B) (hκ' : ∀ B, κ'.IsColouredAt k' B)
  (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
  (hk' : IsCanonicalColour D' (Finset.univ.filter fun c => D'.isPositive c = false) k')
  (hkeep : (ReidemeisterMove.two M).KeepsColours k k')

include h2 hω hκ hκ' hk hk' hkeep

omit h2 in
/-- Only zero kills the dotted surface into the resolution through followed by the edge there. -/
theorem eq_zero_of_smul_dottedMap_through (B : Finset (Fin D.numCrossings)) (c : R)
    (hc : c • dottedMap (bigonHom M B M.crossingB R ω ≫
      edgeMap ω D' _ (insert M.crossingA (insert M.crossingB (B.image M.old)))) = 0) :
    c = 0 := by
  obtain ⟨u, hu⟩ := FormalComparison.IsColouredAt.exists_unit_bigon (M := M) hω hk hk' hkeep
    (hκ B) (.inr rfl) (hκ' _) (eulerChar_bigonSurface M B (.inr rfl))
  have hcov : insert M.crossingB (B.image M.old) ⋖
      insert M.crossingA (insert M.crossingB (B.image M.old)) :=
    Finset.covBy_insert (by simp [M.old_ne_crossingA, M.crossingA_ne_crossingB])
  have := isIso_formalEntry_through (R := R) (hD := hD) (hD' := hD') M B
  set F := M.formalEntry R hD hD' B (insert M.crossingB (B.image M.old))
  set E := edgeMatrix R hD' (insert M.crossingB (B.image M.old))
    (insert M.crossingA (insert M.crossingB (B.image M.old)))
  have e₀ : dottedMap ((κ.iso B).inv ≫ ((plainFunctor R ω).map F ≫
      (plainFunctor R ω).map (c • E)) ≫ (κ'.iso _).hom) = 0 := by
    refine Eq.trans ?_ ((congrArg ((u : R) • ·) hc).trans (smul_zero _))
    rw [← Functor.map_comp, Linear.comp_smul, ← dottedMap_smul, ← dottedMap_smul]
    refine congrArg dottedMap ?_
    show κ.entry κ' (c • (F ≫ E)) = _
    rw [FormalComparison.entry_smul, FormalComparison.entry_comp κ κ' κ',
      κ'.entry_edgeMatrix, hu, Linear.smul_comp, smul_comm]
  rw [dottedMap_comp, dottedMap_comp, dottedMap_comp, Preadditive.IsIso.comp_left_eq_zero,
    Preadditive.IsIso.comp_right_eq_zero, Preadditive.IsIso.comp_left_eq_zero] at e₀
  exact eq_zero_of_smul_edgeEntry R hcov (localValue_eq_zero_of_dottedMap _ e₀)

/-- **Only zero kills the dotted surface of a second move at a new crossing followed by the edge
of the other.** -/
theorem eq_zero_of_smul_dottedMap_bigonHom (B : Finset (Fin D.numCrossings))
    {x : Fin D'.numCrossings} (hx : x = M.crossingA ∨ x = M.crossingB) (c : R)
    (hc : c • dottedMap (bigonHom M B x R ω ≫
      edgeMap ω D' _ (insert M.crossingA (insert M.crossingB (B.image M.old)))) = 0) :
    c = 0 := by
  rcases hx with rfl | rfl
  swap
  · exact eq_zero_of_smul_dottedMap_through M hω hκ hκ' hk hk' hkeep B c hc
  obtain ⟨φ, hφ, -⟩ := exists_moveMap_two_of_isColouredAt (h := isSquareZero R ω D)
    (h' := isSquareZero R ω D') M h2 hω hκ hκ' hk hk' hkeep
  obtain ⟨a, ha, -⟩ := exists_unit_of_isBigonEntry M B (.inl rfl) (hφ.2 B _)
  obtain ⟨b, hb, -⟩ := exists_unit_of_isBigonEntry M B (.inr rfl) (hφ.2 B _)
  have e := congrArg dottedMap ((isBigonSupported_of_isDisorientedMoveMap M hφ).add_eq_zero B)
  rw [ha, hb, Linear.smul_comp, Linear.smul_comp, dottedMap_add, dottedMap_smul, dottedMap_smul,
    dottedMap_zero] at e
  refine (b.mul_left_eq_zero (a := c)).1
    (eq_zero_of_smul_dottedMap_through M hω hκ hκ' hk hk' hkeep B _ ?_)
  have e' := congrArg (c • ·) e
  rw [smul_add, smul_comm c, hc, smul_zero, zero_add, smul_smul, smul_zero] at e'
  exact e'

/-- The same between relabellings at both ends. -/
theorem eq_zero_of_smul_dottedMap_dressed {D₀ D₁ : LinkDiagram} (P : D₀.Relabelling D)
    (N : D'.Relabelling D₁) {B₀ : Finset (Fin D₀.numCrossings)}
    (B : Finset (Fin D.numCrossings))
    (hB : B = B₀.image P.crossing) {x : Fin D'.numCrossings}
    (hx : x = M.crossingA ∨ x = M.crossingB) {B₁ C₁ : Finset (Fin D₁.numCrossings)}
    (hB₁ : B₁ = (insert x (B.image M.old)).image N.crossing)
    (hC₁ : C₁ = (insert M.crossingA (insert M.crossingB (B.image M.old))).image N.crossing)
    (c : R) (hc : c • (dottedMap (LinkHomology.MovieStep.disorientedRelabelEntry R ω P B₀ B ≫
        bigonHom M B x R ω ≫
          LinkHomology.MovieStep.disorientedRelabelEntry R ω N (insert x (B.image M.old)) B₁) ≫
      dottedMap (edgeMap ω D₁ B₁ C₁)) = 0) : c = 0 := by
  have := isIso_dottedMap_disorientedRelabelEntry (R := R) (ω := ω) P hB
  have := isIso_dottedMap_disorientedRelabelEntry (R := R) (ω := ω) N hC₁
  refine eq_zero_of_smul_dottedMap_bigonHom M h2 hω hκ hκ' hk hk' hkeep B hx c ?_
  rw [← dottedMap_comp, Category.assoc, Category.assoc,
    disorientedRelabelEntry_comp_edgeMap N hB₁ hC₁, ← Category.assoc (bigonHom M B x R ω),
    dottedMap_comp, dottedMap_comp, ← Linear.comp_smul, Preadditive.IsIso.comp_left_eq_zero,
    ← Linear.smul_comp, Preadditive.IsIso.comp_right_eq_zero] at hc
  exact hc

end Canon.ClarkMorrisonWalker

end
