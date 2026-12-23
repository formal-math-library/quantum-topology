import Canon.Bridge.Proofs.DerivedGeometry.ClosedSupport.TorsionValues
import Canon.Bridge.Proofs.DerivedGeometry.ModuleZero
import Canon.Lemmas.DerivedGeometry.BaseChange.AffinePushforward
import Canon.Lemmas.DerivedGeometry.ClosedSupport.Sections
import Canon.Lemmas.DerivedGeometry.SmoothDescent.Bridge
import Canon.Lemmas.InfinityCat.MarkedDescent.Proofs.PointwiseLeftAdjoint

/-!
# The left adjoint of pullback to a closed subscheme, from the points

At a dg point `x` of `X_dR` the closed subscheme and its complement are cut out by finitely many
cycles of degree zero.  If on the slice under such a point the sections vanishing on the open
locus restrict essentially surjectively to the closed locus without change of mapping spaces,
pullback to the closed subscheme has a fully faithful left adjoint whose essential image is the
D-modules killed on the complement.

## Main results

* `DerivedGeometry.exists_isLeftAdjoint_of_pointwise`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat InfinityCat.MarkedPair
  MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry CommDGAlgCat

noncomputable section

namespace DerivedGeometry

open Prestack ClosedSupport MappingFamily

variable {k : Type u} [Field k] [CharZero k]

/-- **A closed immersion has a fully faithful left adjoint of pullback, given the step at each
point.** -/
theorem exists_isLeftAdjoint_of_pointwise
    (hpoint : ∀ (K : SSet.{u + 1}) [Quasicategory K] (v : K ⟶ DGAlgebra k),
      SSet.leftFibrations v → ∀ (A U : Set (K _⦋0⦌)),
        (∀ a b : K _⦋0⦌, SSet.Edge a b → a ∈ A → b ∈ A) →
        (∀ y ∈ A, ∀ p : (InfinityCat.fibre (moduleOneProj k) (v.app _ y) : SSet.{u + 1}) _⦋0⦌,
          p.1 ∈ vanishingValues (moduleOneProj k) v U y) →
        ∀ (x : K _⦋0⦌) (R : {R : CommDGAlgCat.{u} k // IsSemifree R}),
          v.app _ x = algebraVertex R → ∀ (r : ℕ) (c : Fin r → zeroCycles R.1),
          (∀ (y : K _⦋0⦌) (g : SSet.Edge x y) (S : {R : CommDGAlgCat.{u} k // IsSemifree R})
            (φ : R.1 ⟶ S.1), v.app _ g.edge = (algebraEdge φ).edge →
              (y ∈ A ↔ ∀ a, IsNilpotent
                (CommDGAlgCat.toZeroHomology S.1 (zeroCyclesMap φ (c a))))) →
          (∀ (y : K _⦋0⦌) (g : SSet.Edge x y) (S : {R : CommDGAlgCat.{u} k // IsSemifree R})
            (φ : R.1 ⟶ S.1), v.app _ g.edge = (algebraEdge φ).edge →
              (y ∈ U ↔ Ideal.span (Set.range fun a =>
                CommDGAlgCat.toZeroHomology S.1 (zeroCyclesMap φ (c a))) = ⊤)) →
          (∀ s : (sectionsOver (moduleOneProj k)
              (toBase (InfinityCat.fullSubcomplex K A).ι (altSlice.forget (const x : Δ[0] ⟶ K)) ≫
                altSlice.forget (const x : Δ[0] ⟶ K) ≫ v)) _⦋0⦌,
            ∃ t ∈ valuesIn (moduleOneProj k) (vanishingValues (moduleOneProj k) v U)
                (altSlice.forget (const x : Δ[0] ⟶ K)) (altSlice.forget _ ≫ v),
              ∃ e : SSet.Edge ((restriction (moduleOneProj k)
                  (toBase (InfinityCat.fullSubcomplex K A).ι (altSlice.forget (const x : Δ[0] ⟶ K)))
                  rfl).app _ t) s, IsInvertibleEdge e) ∧
          ∀ t ∈ valuesIn (moduleOneProj k) (vanishingValues (moduleOneProj k) v U)
              (altSlice.forget (const x : Δ[0] ⟶ K)) (altSlice.forget _ ≫ v), ∀ M,
            InfinityFoundations.IsHomotopyEquivalence
              (mapSpaceMap (restriction (moduleOneProj k)
                (toBase (InfinityCat.fullSubcomplex K A).ι (altSlice.forget (const x : Δ[0] ⟶ K)))
                rfl) t M))
    (X Z W : Prestack k) (i : Z ⟶ X) (j : W ⟶ X) (h : IsClosedImmersionWithComplement i j) :
    ∃ L : (DMod Z : SSet.{u + 1}) ⟶ DMod X,
      IsLeftAdjoint L (underlyingPullback (deRhamMap i)) ∧ InfinityCat.IsFullyFaithful L ∧
        essentialImage L = dmodKilledBy j := by
  obtain ⟨X₀, Z₀, W₀, eX, eZ, eW, i₀, j₀, hX, hZ, hW, hi, hj, _, _, _, hic, hjo, hrange⟩ := h
  have := quasicategory_dgAlgebra k
  have := quasicategory_dgPoints (deRham X)
  let K : SSet.{u + 1} := dgPoints (deRham X)
  let v : K ⟶ DGAlgebra k := dgPoints.algebra (deRham X)
  have hv : SSet.leftFibrations v :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (isPullback_dgPoints (deRham X)) (deRham X).2
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  obtain ⟨hfib, hzero⟩ := zero_modules hM exists_isPresentable_moduleCategory
    (fun R => isStableCategory_moduleCategory R) exists_adjunction_baseChange
  let A : Set (K _⦋0⦌) := pointLocus eX (Set.range i₀.left)
  let U : Set (K _⦋0⦌) := pointLocus eX (Set.range j₀.left)
  choose r c hc using fun x : K _⦋0⦌ => exists_locus_equations hX (U := Set.range j₀.left)
    hjo.base_open.isOpen_range x
  have hA : A = pointLocus eX (Set.range j₀.left)ᶜ := by
    rw [hrange, compl_compl]
  have hA' : ∀ (x y : K _⦋0⦌) (g : SSet.Edge x y)
      (S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : (algebraOf (v.app _ x)).1 ⟶ S.1),
      v.app _ g.edge = (algebraEdge φ).edge →
        (y ∈ A ↔ ∀ a, IsNilpotent
          (CommDGAlgCat.toZeroHomology S.1 (zeroCyclesMap φ (c x a)))) := fun x y g S φ hg =>
    (hA ▸ (hc x y g).1 : y ∈ A ↔ _).trans
      (edgeAlgebraMap_condition_iff (fun _ f => ∀ a, IsNilpotent (f a)) (g.map v) φ hg (c x))
  have hAP : ∀ y ∈ A, ∀ p : (InfinityCat.fibre (moduleOneProj k) (v.app _ y) : SSet.{u + 1}) _⦋0⦌,
      p.1 ∈ vanishingValues (moduleOneProj k) v U y := fun y hy p => by
    have hR : v.app _ y = algebraVertex (algebraOf (v.app _ y)) :=
      CoherentNerve.eq_vertexOf_obj _
    obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq (((SSet.Edge.id y).map v).ofEq hR hR)
    exact mem_vanishingValues_of_isNilpotent
      (openEquations_of_edge (openEquations_of_edgeAlgebraMap fun y' g => (hc y y' g).2) hv
        (SSet.Edge.id y) hφ.symm) hR hv ((hA' y y _ _ φ hφ.symm).1 hy) p
  have hext := fun x => hpoint K v hv A U (pointLocus_closed eX _) hAP x (algebraOf (v.app _ x))
    (CoherentNerve.eq_vertexOf_obj _) (r x) (c x) (hA' x)
    (openEquations_of_edgeAlgebraMap fun y g => (hc x y g).2)
  obtain ⟨L, hadj, hff, himg⟩ := exists_isLeftAdjoint_restriction_of_forall_slice hq
    (vanishingValues_coCartesian (v := v) (U := U) hq) (InfinityCat.fullSubcomplex K A)
    (fun x => (hext x).1) (fun x => (hext x).2)
  refine exists_isLeftAdjoint_of_sections hi hM hj
    (isEquivalence_locusMap_of_isClosedImmersion eX hi hX hZ)
    (isEquivalence_locusMap_of_isOpenImmersion eX hj hX hW) hfib hzero hadj hff
    (himg.trans (congrArg (InfinityCat.fullSubcomplex _) (Set.ext fun t => ?_)))
  refine (mem_valuesIn_vanishingValues_iff hq t).trans
    (forall_congr' fun b => imp_congr Iff.rfl ?_)
  rw [InfinityCat.MarkedPair.value_app_eq]

end DerivedGeometry

end
