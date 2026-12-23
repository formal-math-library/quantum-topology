import Canon.Bridge.Proofs.DerivedGeometry.ClosedSupport.Adjoint
import Canon.Bridge.Proofs.DerivedGeometry.ClosedSupport.KoszulStableSquare
import Canon.Bridge.Proofs.DerivedGeometry.ModuleSectionsStable
import Canon.Bridge.Proofs.InfinityCat.PrLLimits.Preimage
import Canon.Lemmas.DerivedGeometry.ClosedSupport.CellAcyclic
import Canon.Lemmas.InfinityCat.MarkedDescent.Proofs.SliceFrame

/-!
# The left adjoint of pullback to a closed subscheme

At a dg point cut by cycles `c` of degree zero the edge to the Koszul algebra of `c` ends in the
closed locus, the squares of Koszul algebras are pushouts, and transport to a Koszul algebra is
conservative on the modules killed on the open locus.  Universal arrows to the end of sections
over such an edge start at torsion modules and the squares of Koszul algebras are stable, so the
step at each point holds.

## Main results

* `DerivedGeometry.toZeroHomology_koszulIncl`: the classes of the cycles vanish.
* `DerivedGeometry.extend_and_fullyFaithfulOut_point`: the step at a point.
* `DerivedGeometry.exists_isLeftAdjoint_closedImmersion`: clause 1 of the closed support step.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat InfinityCat.MarkedPair
  MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry CommDGAlgCat CoherentNerve

attribute [local instance 2000] Preorder.smallCategory

noncomputable section

namespace DerivedGeometry

open Prestack ClosedSupport MappingFamily

/-- The classes of the cycles vanish over their Koszul algebra. -/
theorem toZeroHomology_koszulIncl {k : Type u} [CommRing k] [Algebra ℚ k]
    {R : CommDGAlgCat.{u} k} {r : ℕ} (f : Fin r → zeroCycles R) (a : Fin r) :
    CommDGAlgCat.toZeroHomology (koszulAlgebra f) (zeroCyclesMap (koszulIncl f) (f a)) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (exists_koszulGen f a)

variable {k : Type u} [Field k] [CharZero k]

/-- **The step at a point**: on the slice under a point cut by cycles of degree zero, the sections
vanishing on the open locus restrict essentially surjectively to the closed locus, without change
of mapping spaces. -/
theorem extend_and_fullyFaithfulOut_point (K : SSet.{u + 1}) [Quasicategory K]
    (v : K ⟶ DGAlgebra k) (hv : SSet.leftFibrations v) (A U : Set (K _⦋0⦌))
    (hclosed : ∀ a b : K _⦋0⦌, SSet.Edge a b → a ∈ A → b ∈ A)
    (hAP : ∀ y ∈ A, ∀ p : (InfinityCat.fibre (moduleOneProj k) (v.app _ y) : SSet.{u + 1}) _⦋0⦌,
      p.1 ∈ vanishingValues (moduleOneProj k) v U y)
    (x : K _⦋0⦌) (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (hx : v.app _ x = algebraVertex R) (r : ℕ) (c : Fin r → zeroCycles R.1)
    (hAeq : ∀ (y : K _⦋0⦌) (g : SSet.Edge x y) (S : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (φ : R.1 ⟶ S.1), v.app _ g.edge = (algebraEdge φ).edge →
        (y ∈ A ↔ ∀ a, IsNilpotent (CommDGAlgCat.toZeroHomology S.1 (zeroCyclesMap φ (c a)))))
    (hUeq : ∀ (y : K _⦋0⦌) (g : SSet.Edge x y) (S : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (φ : R.1 ⟶ S.1), v.app _ g.edge = (algebraEdge φ).edge →
        (y ∈ U ↔ Ideal.span (Set.range fun a =>
          CommDGAlgCat.toZeroHomology S.1 (zeroCyclesMap φ (c a))) = ⊤)) :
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
          rfl) t M) := by
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  have hpres := exists_isPresentable_moduleCategory (k := k)
  obtain ⟨hfib, -⟩ := zero_modules hM hpres
    (fun R => isStableCategory_moduleCategory R) exists_adjunction_baseChange
  have hF : ∀ {s t : (DGAlgebra k) _⦋0⦌} (f : SSet.Edge s t), ∃ F,
      IsAssociatedFunctor (moduleOneProj k) f F ∧
        PreservesColimitsOfShape (Λ[2, 0] : SSet.{u + 1}) F ∧
          PreservesColimitsOfShape natNerve.{u + 1} F := fun f =>
    let ⟨F, hF, hFc, _⟩ := exists_isAssociatedFunctor_moduleOne_field hpres f
    ⟨F, hF, hFc _ (small_horn_two 0), hFc _ small_natNerve⟩
  -- the edge from `x` to the Koszul algebra of the equations
  obtain ⟨g₁, hs, hvg, -⟩ := (isCoCartesianFibration_of_leftFibrations hv).2 x
    (algebraEdge (R := R) (S := koszulSemifree c) (koszulIncl c)).edge
    ((algebraEdge _).src_eq.trans hx.symm)
  let g : SSet.Edge x (K.δ 0 g₁) := SSet.Edge.mk g₁ hs rfl
  have hstart : ∀ (e : K _⦋1⦌),
      edgeStart ≫ SSet.yonedaEquiv.symm e = SSet.const (K.δ 1 e) := fun e => by
    rw [show edgeStart = stdSimplex.δ 1 from intervalZero_eq_δ,
      stdSimplex.δ_comp_yonedaEquiv_symm]
    exact SSet.yonedaEquiv.injective
      ((Equiv.apply_symm_apply _ _).trans (yonedaEquiv_const _).symm)
  have hcomp : ∀ (e : K _⦋1⦌),
      SSet.yonedaEquiv.symm e ≫ v = SSet.yonedaEquiv.symm (v.app _ e) := fun e =>
    SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  refine extend_and_fullyFaithfulOut_slice hq hv rfl hclosed
    (fun h' e he hqe hm => vanishingValues_coCartesian hq h' e he hqe hm)
    (fun s => ⟨hasColimitsOfShape_moduleOne hpres s (small_horn_two 0),
      hasColimitsOfShape_moduleOne hpres s small_natNerve⟩)
    hF
    (fun y => ⟨fun h' z hz hl => vanishingValues_colimit hq hfib
        (fun f => let ⟨F, h₁, h₂, _⟩ := hF f; ⟨F, h₁, h₂⟩) y h' z hz hl,
      fun h' z hz hl => vanishingValues_colimit hq hfib
        (fun f => let ⟨F, h₁, _, h₃⟩ := hF f; ⟨F, h₁, h₃⟩) y h' z hz hl⟩)
    hAP x (SSet.yonedaEquiv.symm g₁) ((hstart g₁).trans (congrArg SSet.const hs))
    ((yonedaEquiv_symm_app_one g₁).symm ▸ (hAeq _ g (koszulSemifree c) (koszulIncl c) hvg).2 fun a =>
      (toZeroHomology_koszulIncl c a).symm ▸ IsNilpotent.zero)
    (fun m => ?_) fun γ hγ => ?_
  · -- universal arrows start at torsion modules
    obtain ⟨a, e, z, he, hz, htor⟩ := exists_isUniversalArrow_torsion_koszul (R := R) c
      (γ := SSet.yonedaEquiv.symm g₁ ≫ v)
      ((hcomp g₁).trans (congrArg SSet.yonedaEquiv.symm hvg)) m
    refine ⟨a, fun b ⟨i⟩ => ?_, e, he⟩
    let ev := sectionsOverValue (moduleOneProj k) (SSet.yonedaEquiv.symm g₁ ≫ v)
      (stdSimplex.obj₀Equiv.symm 0)
    have h₀ : (SSet.yonedaEquiv.symm g₁).app _ (stdSimplex.obj₀Equiv.symm 0) = x :=
      (yonedaEquiv_symm_app_zero g₁).trans hs
    refine (sectionsOverValue_app_val (q := moduleOneProj k) _ b) ▸
      mem_vanishingValues_of_iso hq (congrArg (v.app _) h₀) (p := ev.app _ a) (p' := ev.app _ b)
        ⟨((hoFunctor.map ev).toFunctor.mapIso (X := hoObj a) (Y := hoObj b) i.symm :)⟩ (hz ▸ (mem_vanishingValues_moduleOne_iff hUeq hx hv z).2 htor)
  · -- the square of Koszul algebras over an edge out of `x`
    obtain ⟨g₂, rfl⟩ := SSet.yonedaEquiv.symm.surjective γ
    have hs₂ : K.δ 1 g₂ = x := (yonedaEquiv_const _).symm.trans
      ((congrArg SSet.yonedaEquiv ((hstart g₂).symm.trans hγ)).trans (yonedaEquiv_const _))
    let g' : SSet.Edge x (K.δ 0 g₂) := SSet.Edge.mk g₂ hs₂ rfl
    obtain ⟨S, hS⟩ := exists_algebraVertex_eq (v.app _ (K.δ 0 g₂))
    obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq ((g'.map v).ofEq hx hS.symm)
    refine ⟨strictSquare (koszulSquare (R := R) (R' := S) (f := c) φ fun _ => rfl), ?_, ?_,
      isColimitCocone_koszulSquare φ _, isStableSquare_koszulSquare c φ _,
      fun {y y'} α hy hα F hF' {p p'} l hp hp' hl => ?_⟩
    · exact (comp_strictSquare_eq_edgeMap ι₀ (show ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0) by decide)
        rfl rfl).trans ((congrArg edgeMap (squareOf_first _ _)).trans
          ((congrArg SSet.yonedaEquiv.symm hvg.symm).trans (hcomp g₁).symm))
    · exact (comp_strictSquare_eq_edgeMap (InfinityCat.endIncl 0 _)
        (show ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1) by decide) rfl rfl).trans
          ((congrArg edgeMap (squareOf_second _ _)).trans
            ((congrArg SSet.yonedaEquiv.symm hφ).trans (hcomp g₂).symm))
    obtain rfl : y = K.δ 0 g₂ := hy.trans (yonedaEquiv_symm_app_one g₂)
    exact isInvertibleEdge_of_mem_vanishingValues (c := fun a => zeroCyclesMap φ (c a))
      (openEquations_of_edge hUeq hv g' hφ.symm) hS.symm hv α
      (hα.trans ((congrArg SSet.yonedaEquiv ((comp_strictSquare_eq_edgeMap ι₁
        (show ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1) by decide) rfl rfl).trans
          (congrArg edgeMap (squareOf_fourth _ _)))).trans (Equiv.apply_symm_apply _ _)))
      hF' l hp hp' hl

/-- **A closed immersion has a fully faithful left adjoint of pullback of D-modules, whose image
is the D-modules killed on the complement.** -/
theorem exists_isLeftAdjoint_closedImmersion
    (X Z W : Prestack k) (i : Z ⟶ X) (j : W ⟶ X) (h : IsClosedImmersionWithComplement i j) :
    ∃ L : (DMod Z : SSet.{u + 1}) ⟶ DMod X,
      IsLeftAdjoint L (underlyingPullback (deRhamMap i)) ∧ InfinityCat.IsFullyFaithful L ∧
        essentialImage L = dmodKilledBy j :=
  exists_isLeftAdjoint_of_pointwise extend_and_fullyFaithfulOut_point X Z W i j h

end DerivedGeometry

end
