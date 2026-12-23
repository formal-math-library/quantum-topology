import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.InfinityCat.StableTriangulated
import Canon.Lemmas.CategoryTheory.Triangulated.FamilyGenerators
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.Assembly
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.CoherentBounds
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.CoherentSmallInputs
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.CompactSmooth
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.CoverPushforward
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.EvaluationHomology
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.Existence
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.HomologyElements
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.ChartIntersections
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.KernelGenerators
import Canon.Lemmas.DerivedGeometry.QCohSmall.Proofs.SmallSheaves
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.BasicOpen
import Canon.Lemmas.InfinityCat.HomotopyLocallySmall
import Canon.Lemmas.InfinityCat.SectionsSmall.LocallySmall
import Canon.Lemmas.FurtherNotions.LocallyFiniteScheme.Proofs.AffineOpens

/-!
# The theorem on ind-coherent sheaves, from a finite cover by charts

On a scheme almost of finite type with a finite cover by affine charts from which pushforwards are
fully faithful, preserve small colimits and are read at the intersections, quasi-coherent sheaves
have a t-structure and compact generators, and coherent sheaves are bounded, few, closed under
truncation and reach every homology class of a bounded below sheaf.  So, if mapping spaces of
quasi-coherent sheaves are small, all clauses of the theorem on ind-coherent sheaves hold.  Such a
cover exists when the diagonal is affine, and then mapping spaces are small by descent.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.4, 1.2.

## Main results

* `DerivedGeometry.exists_compact_generator_at`;
* `DerivedGeometry.Prestack.exists_compact_generators_qcoh_of_charts`;
* `DerivedGeometry.Prestack.indCoherentSheaves_tStructure_of_charts`;
* `DerivedGeometry.Prestack.indCoherentSheaves_tStructure_of_hasAffineDiagonal`.
-/

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
  MonoidalCategory CartesianMonoidalCategory SSet Simplicial Opposite InfinityFoundations
  InfinityCat
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- The algebra generates its modules and is compact. -/
theorem exists_compact_generator_at (v : (DGAlgebra k) _⦋0⦌)
    [HasShift (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) ℤ]
    [Preadditive (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))]
    [∀ n : ℤ, (shiftFunctor (hoFunctor.obj
      (underlying (modProj v) : SSet.{u + 1})) n).Additive]
    (φ : SuspensionIso (underlying (modProj v) : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) (1 : ℤ))) :
    ∃ (γ : Type u) (G : γ → hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})),
      (∀ a, factorsFiniteSums.{u} _ (G a)) ∧
      ∀ b, (∀ (a : γ) (n : ℤ) (f : (G a)⟦n⟧ ⟶ b), f = 0) → IsZero b := by
  obtain ⟨R, rfl⟩ : ∃ R, v = algebraVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero v⟩
  let : Preadditive (hoFunctor.obj (moduleCategory R)) := ‹_›
  exact ⟨PUnit, fun _ => hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift 0)),
    fun _ => factorsFiniteSums_shift_unit R 0,
    fun b hb => isZero_of_forall_hom_unit_eq_zero φ b fun n f => hb ⟨⟩ n f⟩

namespace Prestack

variable {Z : Prestack k} {κ : Type w} [Finite κ] {c : κ → AffineChart Z}
  {G : ∀ i, (underlying (modProj ((dgPoints.algebra Z).app _ (c i).1)) : SSet.{u + 1}) ⟶ QCoh Z}
  (hG : ∀ i, SSet.PreservesSmallColimits.{u} (G i))
  (adj : ∀ i, (hoFunctor.map (underlyingEvaluation Z (c i).1)).toFunctor ⊣
    (hoFunctor.map (G i)).toFunctor)
  [∀ i, (hoFunctor.map (G i)).toFunctor.Full] [∀ i, (hoFunctor.map (G i)).toFunctor.Faithful]
  (hread : ∀ (i : κ) {P Q : Set (Z.points _⦋0⦌)}
    (_ : IsZariskiOpen (animatedAlgebras.piZero k) Z.proj P)
    (hy : (c i).1.1.1 ∈ (InfinityCat.fullSubcomplex Z.points P).obj (op ⦋0⦌))
    (_ : IsStronglyInitial
      (X := (InfinityCat.fullSubcomplex Z.points P : SSet.{u + 1})) ⟨(c i).1.1.1, hy⟩)
    (_ : IsZariskiOpen (animatedAlgebras.piZero k) Z.proj Q)
    {z : (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
    (hz : z.1.1 ∈ (InfinityCat.fullSubcomplex Z.points Q).obj (op ⦋0⦌))
    (_ : IsStronglyInitial
      (X := (InfinityCat.fullSubcomplex Z.points Q : SSet.{u + 1})) ⟨z.1.1, hz⟩),
    ∃ (w : (dgPoints Z : SSet.{u + 1}) _⦋0⦌)
      (hw : w ∈ (InfinityCat.fullSubcomplex (dgPoints Z : SSet.{u + 1})
        {x | x.1.1 ∈ P ∩ Q}).obj (op ⦋0⦌)),
      IsStronglyInitial (X := (InfinityCat.fullSubcomplex (dgPoints Z : SSet.{u + 1})
        {x | x.1.1 ∈ P ∩ Q} : SSet.{u + 1})) ⟨w, hw⟩ ∧
      ∀ b n, (∀ a, ((valueTuple Z ((G i).app _ b) z).obj a).toDGModule.HomologyVanishes n) ↔
        ∀ a, ((valueTuple Z ((G i).app _ b) w).obj a).toDGModule.HomologyVanishes n)

section Generators

variable [HasShift (hoFunctor.obj (QCoh Z : SSet.{u + 1})) ℤ]
  [Preadditive (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [HasZeroObject (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (QCoh Z : SSet.{u + 1})) n).Additive]
  [Pretriangulated (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [CategoryTheory.IsTriangulated (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [HasCoproducts.{u} (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [∀ v : (DGAlgebra k) _⦋0⦌,
    HasShift (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) ℤ]
  [∀ v : (DGAlgebra k) _⦋0⦌, Preadditive (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))]
  [∀ v : (DGAlgebra k) _⦋0⦌, HasZeroObject (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))]
  [∀ (v : (DGAlgebra k) _⦋0⦌) (n : ℤ),
    (shiftFunctor (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) n).Additive]
  [∀ v : (DGAlgebra k) _⦋0⦌,
    Pretriangulated (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))]
  [∀ v : (DGAlgebra k) _⦋0⦌,
    CategoryTheory.IsTriangulated (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))]
  [∀ v : (DGAlgebra k) _⦋0⦌,
    HasCoproducts.{u} (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))]

include hG adj hread

/-- **Compact generators of quasi-coherent sheaves**, from a finite cover by charts. -/
theorem exists_compact_generators_qcoh_of_charts
    {ψ : SuspensionIso (QCoh Z : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj (QCoh Z : SSet.{u + 1})) (1 : ℤ))}
    (hdist : ∀ T : Triangle (hoFunctor.obj (QCoh Z : SSet.{u + 1})),
      T ∈ distTriang _ ↔ IsCofiberTriangle ψ T)
    (φ : ∀ v : (DGAlgebra k) _⦋0⦌, SuspensionIso (underlying (modProj v) : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) (1 : ℤ)))
    (hdist' : ∀ (v : (DGAlgebra k) _⦋0⦌)
      (T : Triangle (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))),
      T ∈ distTriang _ ↔ IsCofiberTriangle (φ v) T)
    (hzero : ∀ X, (∀ i,
      IsZero ((hoFunctor.map (underlyingEvaluation Z (c i).1)).toFunctor.obj X)) → IsZero X) :
    ∃ (γ : Type u) (E : γ → hoFunctor.obj (QCoh Z : SSet.{u + 1})),
      (∀ a, factorsFiniteSums.{u} _ (E a)) ∧
      ∀ X, (∀ (a : γ) (n : ℤ) (f : (E a)⟦n⟧ ⟶ X), f = 0) → IsZero X := by
  have hD := isStableCategory_qcoh Z
  have := hD.quasicategory
  have hM := fun v : (DGAlgebra k) _⦋0⦌ => isStableCategory_underlying_modProj (v := v)
  have := fun v => (hM v).quasicategory
  choose _ hex using fun i => exists_isTriangulated_of_preservesSmallColimits
    (preservesSmallColimits_underlyingEvaluation Z (c i).1)
    (hM ((dgPoints.algebra Z).app _ (c i).1)).exists_zero ψ (φ _) hD.exists_zero
    (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh Z) fun _ => inferInstance) hdist
    (hdist' _)
  have := hex
  let := fun i => (adj i).rightAdjointCommShift ℤ
  have : ∀ i, (hoFunctor.map (G i)).toFunctor.IsTriangulated := fun i =>
    have := (adj i).commShift_of_leftAdjoint ℤ
    (adj i).isTriangulated_rightAdjoint
  have : ∀ i (J : Type u), PreservesColimitsOfShape (Discrete J) (hoFunctor.map (G i)).toFunctor :=
    fun i => DiscreteDiagram.preservesCoproducts.{u, u + 1} (G i)
      (isCocomplete_underlying_modProj _) fun S hS =>
        (preservesSmallColimits_iff _).1 (hG i) _ fun _ => hS
  have := fun i => locallySmall_underlying_modProj ((dgPoints.algebra Z).app _ (c i).1)
  refine exists_compact_generators_of_family adj
    (fun i j M hM => PerfectStacks.isZero_restriction_pushforward (c := fun i => (c i).1)
      (fun i => (c i).2) hread adj i j M hM)
    (fun i => exists_compact_generator_at _ (φ _)) (fun i s => ?_) hzero
  obtain ⟨R, hR⟩ : ∃ R, (dgPoints.algebra Z).app _ (c i).1 = algebraVertex R :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  exact PerfectStacks.exists_kernel_generators hR (φ _) (hdist' _) s
    (fun j b => IsZero ((hoFunctor.map (underlyingEvaluation Z (c j).1)).toFunctor.obj
      ((hoFunctor.map (G i)).toFunctor.obj b))) fun j _ =>
    PerfectStacks.exists_torsion_criterion (c := fun i => (c i).1) (fun i => (c i).2) hread adj i j
      hR

end Generators

section Charts

include hG adj hread

/-- **The theorem on ind-coherent sheaves**, from a finite cover by charts: the clauses hold when
mapping spaces of quasi-coherent sheaves are small. -/
theorem indCoherentSheaves_tStructure_of_charts (hZ : IsSchemeAlmostFiniteType Z)
    (hf : HasSmallFillers.{u} (QCoh Z : SSet.{u + 1}))
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) Z.proj x) →
      ∃ i, Nonempty (Edge (c i).1.1.1 x)) :
    (∃ (j : coherentSheaves Z ⟶ (indCoherentSheaves Z : SSet.{u + 1}))
        (Ψ : (indCoherentSheaves Z : SSet.{u + 1}) ⟶ (QCoh Z : SSet.{u + 1})),
        InfinityCat.IsIndCompletion.{u} j ∧ SSet.PreservesSmallColimits.{u} Ψ ∧
          SSet.NatEquiv (j ≫ Ψ) (coherentSheavesIncl Z)) ∧
    ∀ (j : coherentSheaves Z ⟶ (indCoherentSheaves Z : SSet.{u + 1}))
      (Ψ : (indCoherentSheaves Z : SSet.{u + 1}) ⟶ (QCoh Z : SSet.{u + 1})),
      InfinityCat.IsIndCompletion.{u} j → SSet.PreservesSmallColimits.{u} Ψ →
      SSet.NatEquiv (j ≫ Ψ) (coherentSheavesIncl Z) →
      let P := {x | Ψ.app (op ⦋0⦌) x ∈ connectiveSheaves Z}
      let Q := InfinityCat.rightOrthogonal (indCoherentSheaves Z : SSet.{u + 1}) P
      let Q' := InfinityCat.rightOrthogonal (QCoh Z : SSet.{u + 1}) (connectiveSheaves Z)
      (∀ x, SSet.IsCardinalCompact.{u} Cardinal.aleph0 x ↔
        ∃ a, Nonempty (SSet.hoObj (j.app (op ⦋0⦌) a) ≅ SSet.hoObj x)) ∧
      InfinityCat.IsTStructure (indCoherentSheaves Z : SSet.{u + 1}) P Q ∧
      InfinityCat.IsTExact Ψ P Q (connectiveSheaves Z) Q' ∧
      InfinityCat.IsClosedUnderFilteredColimits.{u} (indCoherentSheaves Z : SSet.{u + 1}) Q ∧
      (∀ n : ℤ, InfinityCat.IsEquivalenceBetween Ψ
        (InfinityCat.coconnectiveUpTo (indCoherentSheaves Z : SSet.{u + 1}) Q (-n))
        (InfinityCat.coconnectiveUpTo (QCoh Z : SSet.{u + 1}) Q' (-n))) ∧
      (InfinityCat.IsEquivalence Ψ ↔ IsClassical Z ∧
        ∃ (X₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
          (e : (classicalPoints Z.obj).left ⟶
            nerve ((AlgebraicGeometry.Scheme.schemePoints (CommRingCat.of k)).obj X₀).Elements),
            IsUnderlyingScheme Z.obj X₀ e ∧ AlgebraicGeometry.Smooth X₀.hom) := by
  have hT := isEquivalence_toAnimated k
  have hbasic := exists_basicOpen (Y := Z) hT
  have hker := fun i j M hM => PerfectStacks.isZero_restriction_pushforward
    (c := fun i => (c i).1) (fun i => (c i).2) hread adj i j M hM
  obtain ⟨-, ι, g, hg⟩ := locallySmall_and_exists_small_coherentObjects
    (y := fun i => (c i).1) adj (fun i => (c i).2) hcov hker
  refine ⟨exists_indCoherentSheaves_extension hf g hg hZ, fun j Ψ hj hΨ hψ => ?_⟩
  obtain ⟨hC, hcC, hfC⟩ := stable_cocomplete_indCoherentSheaves hf g hg hZ.isAlmostFiniteType hj
  have hD := isStableCategory_qcoh Z
  have hcD := isCocomplete_qcoh Z
  have hev := preservesSmallColimits_underlyingEvaluation Z
  have hM := fun v : (DGAlgebra k) _⦋0⦌ => isStableCategory_underlying_modProj (v := v)
  have := hC.quasicategory
  have := hD.quasicategory
  have := fun v => (hM v).quasicategory
  obtain ⟨_, _, _, _, _, χ, _, hdistC⟩ := exists_isTriangulated_hoFunctor _ hC
  obtain ⟨_, _, _, _, _, ψ, _, hdist⟩ := exists_isTriangulated_hoFunctor _ hD
  choose _ _ _ _ _ φ htri hdist' using fun v => exists_isTriangulated_hoFunctor _ (hM v)
  have := htri
  have : LocallySmall.{u} (hoFunctor.obj (indCoherentSheaves Z : SSet.{u + 1})) :=
    locallySmall_hoFunctor hfC.locallySmall
  have : LocallySmall.{u} (hoFunctor.obj (QCoh Z : SSet.{u + 1})) :=
    locallySmall_hoFunctor hf.locallySmall
  have : HasCoproducts.{u} (hoFunctor.obj (indCoherentSheaves Z : SSet.{u + 1})) :=
    DiscreteDiagram.hasCoproducts.{u, u + 1} hcC
  have : HasCoproducts.{u} (hoFunctor.obj (QCoh Z : SSet.{u + 1})) :=
    DiscreteDiagram.hasCoproducts.{u, u + 1} hcD
  have : ∀ v : (DGAlgebra k) _⦋0⦌,
      HasCoproducts.{u} (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) := fun v =>
    DiscreteDiagram.hasCoproducts.{u, u + 1} (isCocomplete_underlying_modProj v)
  have hzero := isZero_of_isZero_evaluation hT (fun i => (c i).2) hcov
  choose _ hex using fun i => exists_isTriangulated_of_preservesSmallColimits (hev (c i).1)
    (hM ((dgPoints.algebra Z).app _ (c i).1)).exists_zero ψ (φ _) hD.exists_zero
    (hasColimitsOfShape_of_isCocomplete hcD fun _ => inferInstance) hdist (hdist' _)
  have := hex
  have : ∀ i (J : Type u), PreservesColimitsOfShape (Discrete J) (hoFunctor.map (G i)).toFunctor :=
    fun i => DiscreteDiagram.preservesCoproducts.{u, u + 1} (G i)
      (isCocomplete_underlying_modProj _) fun S hS =>
        (preservesSmallColimits_iff _).1 (hG i) _ fun _ => hS
  have := fun i => (adj i).right_adjoint_additive
  -- compact generators, and the values of compact sheaves at the charts
  obtain ⟨γ, E, hE, hgen⟩ :=
    exists_compact_generators_qcoh_of_charts hG adj hread hdist φ hdist' hzero
  have hcpt : ∀ X, factorsFiniteSums.{u} _ X → ∀ i, boundedBelowFiniteValues _
      ((hoFunctor.map (underlyingEvaluation Z (c i).1)).toFunctor.obj X) := fun X hX i =>
    boundedBelowFiniteValues_evaluation_of_compact hZ.isAlmostFiniteType (c i) (hdist' _) (adj i) hX
  -- the t-structure, detected by homology at the charts
  have hts := isTStructure_connectiveSheaves_of_overlaps hT hbasic hcov hdist φ hdist' hD hcD hev
    adj hzero fun i j => PerfectStacks.exists_overlap (c := fun i => (c i).1) (fun i => (c i).2)
      hread i j
  choose h hhom hh hsupp htest using fun i => exists_evaluationHomology (y := (c i).1) ψ hdist
    (φ _) (hdist' _) hD hcD (hM _) (isCocomplete_underlying_modProj _) (hev _)
  have := hhom
  obtain ⟨t, hconn, hcoconn, hle, hge⟩ := exists_tStructure_connectiveSheaves hdist hts
    (fun i => (c i).1) (mem_connectiveSheaves_of_charts hT hcov)
    (fun F => ⟨fun hF i => hF (c i), fun hF y a n hn =>
      homologyVanishes_of_charts hT hcov hbasic F n (fun i b => hF i b n hn) y a⟩) h hh
  have hne : (coherentObjects Z).Nonempty := by
    obtain ⟨z, hz⟩ := hD.exists_zero
    exact ⟨z, mem_coherentObjects_of_charts hT hcov hbasic fun i =>
      (homologyVanishes_and_isCoherent_of_isZeroVertex
        (isZeroVertex_app_of_preservesSmallColimits (hev (c i).1) (hM _).exists_zero hz)).2⟩
  refine indCoherentSheaves_clauses χ hdistC ψ hdist hC hD hcC hcD g hg hne hconn h hle hge hsupp
    (fun s hs => exists_coherent_truncation hdist hD (fun y _ => hev y) hconn hcoconn
      (fun F hF y hy => hF ⟨y, hy⟩) hs)
    (fun s hs => exists_bounds_of_coherent (fun i => (c i).2) hle hge hh hs)
    (fun s hs hs₀ _ => ?_)
    (fun Y m hY i y => exists_coherent_element hdist hT hZ.isAlmostFiniteType hcov hbasic hconn
      hcoconn (fun F hF i => hF (c i)) E hE hgen hcpt (h i) (hsupp i) Y m hY y)
    (isClassical_and_exists_smooth_of_compact (fun i => φ _) (fun i => hdist' _) adj hzero hker
      hD hcD hT hZ hcov hbasic hconn hcoconn fun F hF i => hF (c i))
    (fun hr s hs => isCardinalCompact_of_isClassical_of_smooth (fun i => φ _) (fun i => hdist' _)
      adj hzero hker hD hcD hT hZ hr hs)
    (fun hr Y hY => ?_) j Ψ hj hΨ hψ
  · obtain ⟨F, hF⟩ := exists_finite_elements_of_coherent (fun i => (c i).2) hle hge htest hs hs₀
    exact ⟨F, fun Y _ hY => hF Y hY⟩
  · -- over a classical scheme the compact generators are coherent
    refine hgen Y fun a n f => hY ((E a)⟦n⟧).as.as ?_ f
    exact mem_coherentObjects_of_charts hT hcov hbasic fun i =>
      coherentValues_evaluation_of_compact_of_isClassical φ hdist' hZ.isAlmostFiniteType hr.1 (c i).2
        (adj i) ((factorsFiniteSums.{u} _).le_shift n _ (hE a))

end Charts

/-- **The theorem on ind-coherent sheaves**, for a scheme almost of finite type with affine
diagonal. -/
theorem indCoherentSheaves_tStructure_of_hasAffineDiagonal (hZ : IsSchemeAlmostFiniteType Z)
    (hdiag : HasAffineDiagonal Z.proj) :
    (∃ (j : coherentSheaves Z ⟶ (indCoherentSheaves Z : SSet.{u + 1}))
        (Ψ : (indCoherentSheaves Z : SSet.{u + 1}) ⟶ (QCoh Z : SSet.{u + 1})),
        InfinityCat.IsIndCompletion.{u} j ∧ SSet.PreservesSmallColimits.{u} Ψ ∧
          SSet.NatEquiv (j ≫ Ψ) (coherentSheavesIncl Z)) ∧
    ∀ (j : coherentSheaves Z ⟶ (indCoherentSheaves Z : SSet.{u + 1}))
      (Ψ : (indCoherentSheaves Z : SSet.{u + 1}) ⟶ (QCoh Z : SSet.{u + 1})),
      InfinityCat.IsIndCompletion.{u} j → SSet.PreservesSmallColimits.{u} Ψ →
      SSet.NatEquiv (j ≫ Ψ) (coherentSheavesIncl Z) →
      let P := {x | Ψ.app (op ⦋0⦌) x ∈ connectiveSheaves Z}
      let Q := InfinityCat.rightOrthogonal (indCoherentSheaves Z : SSet.{u + 1}) P
      let Q' := InfinityCat.rightOrthogonal (QCoh Z : SSet.{u + 1}) (connectiveSheaves Z)
      (∀ x, SSet.IsCardinalCompact.{u} Cardinal.aleph0 x ↔
        ∃ a, Nonempty (SSet.hoObj (j.app (op ⦋0⦌) a) ≅ SSet.hoObj x)) ∧
      InfinityCat.IsTStructure (indCoherentSheaves Z : SSet.{u + 1}) P Q ∧
      InfinityCat.IsTExact Ψ P Q (connectiveSheaves Z) Q' ∧
      InfinityCat.IsClosedUnderFilteredColimits.{u} (indCoherentSheaves Z : SSet.{u + 1}) Q ∧
      (∀ n : ℤ, InfinityCat.IsEquivalenceBetween Ψ
        (InfinityCat.coconnectiveUpTo (indCoherentSheaves Z : SSet.{u + 1}) Q (-n))
        (InfinityCat.coconnectiveUpTo (QCoh Z : SSet.{u + 1}) Q' (-n))) ∧
      (InfinityCat.IsEquivalence Ψ ↔ IsClassical Z ∧
        ∃ (X₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
          (e : (classicalPoints Z.obj).left ⟶
            nerve ((AlgebraicGeometry.Scheme.schemePoints (CommRingCat.of k)).obj X₀).Elements),
            IsUnderlyingScheme Z.obj X₀ e ∧ AlgebraicGeometry.Smooth X₀.hom) := by
  obtain ⟨m, c, G, hc, hcov, hG, -, hadj, hfull, hfaith, -, hread⟩ :=
    PerfectStacks.exists_affine_charts (isEquivalence_toAnimated k) Z hdiag hZ.1.2
  have := hfull
  have := hfaith
  exact indCoherentSheaves_tStructure_of_charts (c := fun i => ⟨c i, hc i⟩) hG
    (fun i => (hadj i).some) hread hZ (hasSmallFillers_qcoh_of_isSchemeAlmostFiniteType hZ) hcov

end Prestack

end DerivedGeometry

end
