import Canon.CobordismLow.Structured.Proofs.Frames.OverContractible
import Canon.CobordismSingularities.Structured.Proofs.Descent.Comparison

/-!
# Descent over a contractible set with a section

Let the orthogonal group act on a diagram `F` of spaces and let `π : P → X` be a principal
bundle.  The orbits over the base point of a point `p₀` are a copy of `F`, the action on the
simplices of the bundle being free and transitive over that point.  For a contractible set `T`
around it they include locally into the orbits over `T`, so a map out of the orbits is local over
`T` as soon as its composite with the pairing with `p₀` is.

## Main definitions

* `CobordismSingularities.Descent.intoPointOrbits`: `F` as the orbits over a point of the base.
* `CobordismSingularities.Descent.overPoint`: pairing with a point, into the part over a subset.

## Main results

* `CobordismSingularities.Descent.isIso_intoPointOrbits`: it is an isomorphism.
* `CobordismSingularities.Descent.isLocal_overMap_of_contractible`: the comparison over `T`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Set HigherCat
  HigherBord CobordismLow

noncomputable section

namespace CobordismSingularities.Descent

variable {N d : ℕ} {F : Local.Diagram N}
  [∀ i, ModObj (extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) (F.obj i)]
  [∀ (i j : Local.Index N) (f : i ⟶ j),
    IsModHom (extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) (F.map f)]
  {P X : Type} [TopologicalSpace P] [TopologicalSpace X]
  [MulAction (Matrix.orthogonalGroup (Fin d) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin d) ℝ) P] {π : C(P, X)}

variable (F) (π) in
/-- The diagram as the orbits over the base point of `p₀`: a simplex beside the constant one. -/
def intoPointOrbits (p₀ : P) :
    F ⟶ (orbitsOver (d := d) F π (extSub {π p₀})).toDiagram where
  app _ :=
    { app := fun l => ↾fun x =>
        ⟨Quot.mk _ (x, (ContinuousMap.const _ p₀ : (extComplex P).obj l)),
          x, _, rfl, fun _ => rfl⟩
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- **The orbits over a point of the base are the diagram**: a simplex over the point is moved
from the constant one by exactly one simplex of the group. -/
theorem isIso_intoPointOrbits (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin d) ℝ) π)
    (p₀ : P) : IsIso (intoPointOrbits (d := d) F π p₀) := by
  let G := extComplex (Matrix.orthogonalGroup (Fin d) ℝ)
  have : ∀ i, IsIso ((intoPointOrbits F π p₀).app i) := fun i => by
    have : ∀ l, IsIso (((intoPointOrbits F π p₀).app i).app l) := fun l => by
      let c : (extComplex P).obj l := ContinuousMap.const _ p₀
      refine (isIso_iff_bijective _).2 ⟨fun x y e => ?_, fun v => ?_⟩
      · obtain ⟨g, hg⟩ := PairOrbit.rel_of_mk_eq (congrArg Subtype.val e :
          Quot.mk (PairOrbit.Rel G F (extComplex P) i l) (x, c) =
            Quot.mk (PairOrbit.Rel G F (extComplex P) i l) (y, c))
        obtain ⟨hgy, hgc⟩ := Prod.ext_iff.1 hg
        have hc : c = smulApp G (extComplex P) g c := hgc
        obtain rfl : g = oneApp G l := smulApp_extSing_injective h l c
          (hc.symm.trans (oneApp_smulApp G (extComplex P) c).symm)
        exact (hgy.trans (oneApp_smulApp G (F.obj i) x)).symm
      · obtain ⟨_, x, u, rfl, hu⟩ := v
        let b : C(extSimplexTop.obj l.unop, P) := u
        obtain ⟨g, hg⟩ := exists_continuous_smul_eq h b (ContinuousMap.const _ p₀)
          fun s => (hu s : π (b s) = π p₀)
        exact ⟨smulApp G (F.obj i) g x, Subtype.ext (Quot.sound
          ⟨g, Prod.ext rfl (ContinuousMap.ext fun s => (hg s).symm)⟩).symm⟩
    exact NatIso.isIso_of_isIso_app ((intoPointOrbits (d := d) F π p₀).app i)
  exact NatIso.isIso_of_isIso_app (intoPointOrbits (d := d) F π p₀)

/-- The simplices at a point of a contractible set include in all its simplices by a weak
equivalence. -/
theorem isWeakEquivalence_extSub_point {T : Set X} [ContractibleSpace T] {x₀ : X} (hx : x₀ ∈ T) :
    IsWeakEquivalence (SSet.Subcomplex.homOfLE
      (show extSub {x₀} ≤ extSub T from fun _ _ hσ s => mem_of_eq_of_mem (hσ s) hx)) := by
  let incl : C(({x₀} : Set X), T) := ⟨fun x => ⟨x.1, mem_of_eq_of_mem x.2 hx⟩,
    continuous_subtype_val.subtype_mk _⟩
  let back : C(T, ({x₀} : Set X)) := ContinuousMap.const _ ⟨x₀, rfl⟩
  obtain ⟨y, hy⟩ := id_nullhomotopic T
  have hright : (incl.comp back).Homotopic (ContinuousMap.id T) := by
    have : incl.comp back = ContinuousMap.const T (⟨x₀, hx⟩ : T) := rfl
    rw [this]
    exact (ContinuousMap.homotopic_const_iff.2 (PathConnectedSpace.joined _ y)).trans hy.symm
  let e : ContinuousMap.HomotopyEquiv ({x₀} : Set X) T :=
    { toFun := incl
      invFun := back
      left_inv := by
        rw [show back.comp incl = ContinuousMap.id _ from
          ContinuousMap.ext fun x => Subtype.ext x.2.symm]
      right_inv := hright }
  have hsq : (subspaceSimplices ({x₀} : Set X)).hom ≫ SSet.Subcomplex.homOfLE
      (show extSub {x₀} ≤ extSub T from fun _ _ hσ s => mem_of_eq_of_mem (hσ s) hx) =
        extSing.map e.toFun ≫ (subspaceSimplices T).hom := rfl
  rw [← Iso.eq_inv_comp] at hsq
  rw [hsq]
  exact (isWeakEquivalence_of_isIso _).comp
    ((isWeakEquivalence_extSing_map e).comp (isWeakEquivalence_of_isIso _))

variable {B : Local.Diagram N} {φ : orbits (d := d) F P ⟶ B} {part : Set X → Local.Sub B}
  (hmaps : ∀ S, Local.Sub.MapsInto φ (orbitsOver F π (extSub S)) (part S))

/-- Pairing with a point over a subset, into the part over the subset. -/
def overPoint {T : Set X} {p₀ : P} (hp : π p₀ ∈ T) : F ⟶ (part T).toDiagram :=
  intoPointOrbits F π p₀ ≫ Local.Sub.homOfLE (orbitsOver_mono F π
    (show extSub {π p₀} ≤ extSub T from fun _ _ hσ s => mem_of_eq_of_mem (hσ s) hp)) ≫
      overMap hmaps T

/-- **Over a contractible set with a section** the map is local when its composites with the
pairings with the points onto whose orbits the bundle over the set retracts equivariantly are. -/
theorem isLocal_overMap_of_contractible
    (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin d) ℝ) π) {T : Set X}
    (hT : ContractibleSpace T) (hsec : ∃ s : T → P, Continuous s ∧ ∀ x, π (s x) = x)
    (hpoint : ∀ (p₀ : overSet π h.map_smul T)
      (ψ : C(overSet π h.map_smul T, Matrix.orthogonalGroup (Fin d) ℝ))
      (L : C(unitInterval × overSet π h.map_smul T, overSet π h.map_smul T)),
      (∀ (g : Matrix.orthogonalGroup (Fin d) ℝ) p, ψ (g • p) = g * ψ p) → ψ p₀ = 1 →
        (∀ t (g : Matrix.orthogonalGroup (Fin d) ℝ) p, L (t, g • p) = g • L (t, p)) →
          (∀ p, L (0, p) = p) → (∀ p, L (1, p) = ψ p • p₀) →
            Local.IsLocal (overPoint hmaps (p₀ := p₀.1) p₀.2)) :
    Local.IsLocal (overMap hmaps T) := by
  obtain ⟨s, hs, hsπ⟩ := hsec
  obtain ⟨p₀, ψ, L, hψ, h₁, hL, hL₀, hL₁⟩ := exists_retraction_of_contractible
    (overSet π h.map_smul T) h
    (fun p => (Iff.rfl : p ∈ overSet π h.map_smul T ↔ π p ∈ T)) hs hsπ
  have := isIso_intoPointOrbits (F := F) h p₀.1
  have := kanComplex_extSub T
  exact ((isLocal_orbitsOver F h _ (isWeakEquivalence_extSub_point (T := T) p₀.2))).of_comp_left
    ((Local.isLocal_of_isIso (intoPointOrbits F π p₀.1)).of_comp_left
      (hpoint p₀ ψ L hψ h₁ hL hL₀ hL₁))

end CobordismSingularities.Descent
