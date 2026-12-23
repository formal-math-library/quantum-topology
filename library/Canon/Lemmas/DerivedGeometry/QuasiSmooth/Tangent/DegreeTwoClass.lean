import Canon.DerivedGeometry.DG.DifferentialsMap
import Canon.DerivedGeometry.DG.SingularityLocus
import Canon.Lemmas.DerivedGeometry.DGModule.HomologyMap
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Tangent.ClassFunctional
import Canon.Lemmas.Lie.EnvelopingInjective
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Classes of degree two of an algebra with differentials of amplitude `[0, 1]`

When the linear complex of a semifree algebra is exact above degree one, with contractions, its
classes of degree two are the functionals on the generators of degree one that kill the linear
differential, modulo those that factor through it.  Two classes are related along a map of
algebras when their functionals agree along the map of linear complexes, modulo degree zero.

* `DerivedGeometry.degreeTwoClassEquiv`: the classes as functionals;
* `DerivedGeometry.isRelatedClass_iff`: related classes.
-/

universe u

open CategoryTheory DirectSum CommDGAlgCat

namespace DerivedGeometry

open DGModule SemifreeModule FreeGenerators DG

attribute [local instance] FreeGenerators.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A B : CommDGAlgCat.{u} k}
  (GA : FreeGenerators A) (GB : FreeGenerators B)

/-- A map to the algebra itself, as one to its restriction along the identity. -/
abbrev toValueModule {n : ℤ} (g : homCycles (differentials A) (DGModule.self A.obj) n) :
    homCycles (differentials A) (valueModule (𝟙 A)) n :=
  ⟨g.1, g.2⟩

/-! ### Functionals on the generators of degree one -/

/-- The functionals on the chains of degree one that kill the linear differential. -/
noncomputable abbrev degreeOneCocycles : Submodule A.zeroHomology
    (Module.Dual A.zeroHomology (GA.linearPiece 1)) :=
  LinearMap.ker (GA.linearDiff 1).dualMap

noncomputable instance : AddCommGroup (degreeOneCocycles GA) :=
  Submodule.addCommGroup _

/-- The functionals that factor through the linear differential. -/
noncomputable abbrev degreeOneCoboundaries : Submodule A.zeroHomology
    (Module.Dual A.zeroHomology (GA.linearPiece 1)) :=
  LinearMap.range (GA.linearDiff 0).dualMap

/-- The functionals that kill the linear differential, modulo those that factor through it. -/
abbrev DegreeOneClass : Type u :=
  degreeOneCocycles GA ⧸ (degreeOneCoboundaries GA).submoduleOf (degreeOneCocycles GA)

omit [Algebra ℚ k] in
theorem single_mem_linearPiece {d : ℕ} {i : GA.Index} (hi : GA.degree i = d) :
    Finsupp.single i (1 : A.zeroHomology) ∈ GA.linearPiece d :=
  Finsupp.single_mem_supported _ _ (hi : i ∈ {i | GA.degree i = d})

open scoped Classical in
/-- The values on the generators of a functional on a piece. -/
noncomputable def generatorValues {d : ℕ} (θ : Module.Dual A.zeroHomology (GA.linearPiece d))
    (i : GA.Index) : A.zeroHomology :=
  if hi : GA.degree i = d then θ ⟨_, single_mem_linearPiece GA hi⟩ else 0

omit [Algebra ℚ k] in
theorem linearCombination_generatorValues {d : ℕ}
    (θ : Module.Dual A.zeroHomology (GA.linearPiece d)) {z : GA.LinearModule}
    (hz : z ∈ GA.linearPiece d) :
    Finsupp.linearCombination A.zeroHomology (generatorValues GA θ) z = θ ⟨z, hz⟩ := by
  let res : GA.LinearModule →ₗ[A.zeroHomology] GA.linearPiece d :=
    Finsupp.restrictDom A.zeroHomology A.zeroHomology {i | GA.degree i = d}
  have hres : ∀ w : GA.linearPiece d, res w.1 = w :=
    LinearMap.congr_fun (Finsupp.restrictDom_comp_subtype {i | GA.degree i = d})
  rw [show θ ⟨z, hz⟩ = θ.comp res z from congrArg θ (hres ⟨z, hz⟩).symm, ← z.sum_single,
    map_finsuppSum, map_finsuppSum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : GA.degree i = d := by_contra fun h =>
    Finsupp.mem_support_iff.1 hi ((GA.mem_linearPiece).1 hz i h)
  show Finsupp.linearCombination A.zeroHomology (generatorValues GA θ) (Finsupp.single i (z i)) =
    θ.comp res (Finsupp.single i (z i))
  rw [Finsupp.linearCombination_single, ← Finsupp.smul_single_one i (z i), map_smul]
  refine congrArg (z i • ·) ?_
  rw [generatorValues, dif_pos hi]
  exact congrArg θ (hres ⟨_, single_mem_linearPiece GA hi⟩).symm

/-- The functional of a cycle of degree `-1`. -/
noncomputable def classFunctional
    (g : homCycles (differentials A) (DGModule.self A.obj) (-1)) : degreeOneCocycles GA :=
  ⟨(Finsupp.linearCombination A.zeroHomology (classValue GA GA g.1)).comp
      (GA.linearPiece 1).subtype, LinearMap.ext fun z => by
    show Finsupp.linearCombination A.zeroHomology (classValue GA GA g.1) (GA.linearD z.1) = 0
    rw [← z.1.sum_single, map_finsuppSum, map_finsuppSum]
    refine Finset.sum_eq_zero fun i _ => ?_
    show Finsupp.linearCombination A.zeroHomology _ (GA.linearD (Finsupp.single i (z.1 i))) = 0
    have h := evalValues_classValue_linearPart_d GA GA (𝟙 A) (toValueModule g) (GA.gen i)
    rw [evalValues_id] at h
    rw [GA.linearD_single, map_smul, h, smul_zero]⟩

omit [Algebra ℚ k] in
theorem classValue_add (g g' : (differentials A).carrier →+ B.obj.carrier) :
    classValue GA GB (g + g') = classValue GA GB g + classValue GA GB g' :=
  funext fun _ => map_add GB.classZero _ _

theorem classFunctional_apply (g : homCycles (differentials A) (DGModule.self A.obj) (-1))
    (z : GA.linearPiece 1) :
    (classFunctional GA g).1 z =
      Finsupp.linearCombination A.zeroHomology (classValue GA GA g.1) z.1 :=
  rfl

/-- The functional, as an additive map. -/
noncomputable def classFunctionalHom :
    homCycles (differentials A) (DGModule.self A.obj) (-1) →+ degreeOneCocycles GA :=
  AddMonoidHom.mk' (classFunctional GA) fun g g' => Subtype.ext <| LinearMap.ext fun z => by
    refine (congrArg (fun φ => Finsupp.linearCombination A.zeroHomology φ z.1)
      (classValue_add GA GA g.1 g'.1)).trans ?_
    rw [Finsupp.linearCombination_apply]
    simp only [Pi.add_apply, smul_add, Finsupp.sum_add]
    rfl

/-- The classes of a boundary of degree `-1`. -/
theorem classValue_eq_of_mem_boundaries {f : A ⟶ B}
    {g : (differentials A).carrier →+ (valueModule f).carrier}
    (hg : g ∈ homBoundaries (differentials A) (valueModule f) (-1)) :
    ∃ ψ : GA.Index → B.zeroHomology, ∀ i,
      classValue GA GB g i = evalValues GA f ψ (GA.linearPart (A.obj.d (GA.gen i))) := by
  obtain ⟨s, hs, rfl⟩ := hg
  refine ⟨-classValue GA GB s, fun i => ?_⟩
  rw [classValue_homD GA GB f hs, evalValues_neg,
    show ((-1 + 1 : ℤ).negOnePow : ℤ) = 1 by norm_num, one_smul]

theorem classFunctional_mem_coboundaries
    {g : homCycles (differentials A) (DGModule.self A.obj) (-1)}
    (hg : g.1 ∈ homBoundaries (differentials A) (DGModule.self A.obj) (-1)) :
    classFunctional GA g ∈
      (degreeOneCoboundaries GA).submoduleOf (degreeOneCocycles GA) := by
  obtain ⟨ψ, hψ⟩ := classValue_eq_of_mem_boundaries GA GA (f := 𝟙 A)
    (show (toValueModule g).1 ∈ homBoundaries _ (valueModule (𝟙 A)) _ from hg)
  refine ⟨(Finsupp.linearCombination A.zeroHomology ψ).comp (GA.linearPiece 0).subtype,
    LinearMap.ext fun z => ?_⟩
  show Finsupp.linearCombination A.zeroHomology ψ (GA.linearD z.1) = (classFunctional GA g).1 z
  rw [classFunctional_apply, ← z.1.sum_single, map_finsuppSum, map_finsuppSum, map_finsuppSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  show Finsupp.linearCombination A.zeroHomology ψ (GA.linearD (Finsupp.single i (z.1 i))) =
    Finsupp.linearCombination A.zeroHomology _ (Finsupp.single i (z.1 i))
  rw [GA.linearD_single, map_smul, Finsupp.linearCombination_single, hψ i, evalValues_id]

omit [Algebra ℚ k] in
theorem classZero_cycle (a : A.zeroCycles) : GA.classZero a.1 = A.toZeroHomology a :=
  congrArg A.toZeroHomology (Subtype.ext (decompose_of_mem_same _ a.2.1))

/-- The functional of a class of degree two, modulo degree zero. -/
noncomputable def degreeTwoClassHom [Fact (IsSemifree A)] :
    DegreeTwoClass A →ₗ[A.zeroHomology] DegreeOneClass GA where
  toFun := QuotientAddGroup.lift _
    (((degreeOneCoboundaries GA).submoduleOf
      (degreeOneCocycles GA)).mkQ.toAddMonoidHom.comp (classFunctionalHom GA))
    fun g hg => (Submodule.Quotient.mk_eq_zero _).2 (classFunctional_mem_coboundaries GA hg)
  map_add' := map_add _
  map_smul' c ξ := by
    obtain ⟨a, rfl⟩ := toZeroHomology_surjective c
    induction ξ using QuotientAddGroup.induction_on with
    | H g =>
      refine congrArg Submodule.Quotient.mk
        (Subtype.ext (LinearMap.ext fun z => ?_) :
          classFunctional GA _ = A.toZeroHomology a • classFunctional GA g)
      show Finsupp.linearCombination A.zeroHomology _ z.1 =
        A.toZeroHomology a • Finsupp.linearCombination A.zeroHomology (classValue GA GA g.1) z.1
      rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.smul_sum]
      refine Finsupp.sum_congr fun i _ => ?_
      rw [smul_comm]
      refine congrArg (z.1 i • ·) ((map_mul GA.classZero a.1 _).trans ?_)
      rw [classZero_cycle]
      rfl

theorem degreeTwoClassHom_homClass [Fact (IsSemifree A)]
    (g : homCycles (differentials A) (DGModule.self A.obj) (-1)) :
    degreeTwoClassHom GA (homClass g) = Submodule.Quotient.mk (classFunctional GA g) :=
  rfl

variable (hexact : Amplitude.IsExactAfterTensor GA)
  (hcontract : ∀ d, ∃ h : GA.linearPiece (d + 1) →ₗ[A.zeroHomology] GA.linearPiece (d + 2),
    ∀ z, GA.linearDiff (d + 1) (h (GA.linearDiff (d + 1) z)) = GA.linearDiff (d + 1) z)

include hexact hcontract in
/-- **Classes of degree two are functionals on the generators of degree one.** -/
theorem degreeTwoClassHom_bijective [Fact (IsSemifree A)] :
    Function.Bijective (degreeTwoClassHom GA) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun ξ hξ => ?_, fun Φ => ?_⟩
  · obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective ξ
    obtain ⟨θ, hθ⟩ := (Submodule.Quotient.mk_eq_zero _).1 hξ
    refine (QuotientAddGroup.eq_zero_iff _).2 ?_
    refine mem_homBoundaries_of_classValue GA GA (𝟙 A) hexact hcontract (toValueModule g)
      (generatorValues GA θ) fun i hi => ?_
    have h := LinearMap.congr_fun hθ ⟨_, single_mem_linearPiece GA hi⟩
    change θ (GA.linearDiff 0 _) = Finsupp.linearCombination A.zeroHomology
      (classValue GA GA g.1) (Finsupp.single i 1) at h
    rw [Finsupp.linearCombination_single, one_smul] at h
    rw [evalValues_id, show GA.linearPart (A.obj.d (GA.gen i)) =
      (GA.linearDiff 0 ⟨_, single_mem_linearPiece GA hi⟩).1 by
        rw [coe_linearDiff, GA.linearD_single, one_smul],
      linearCombination_generatorValues GA θ (Subtype.prop _)]
    exact h.symm
  · obtain ⟨Φ, rfl⟩ := Submodule.Quotient.mk_surjective _ Φ
    obtain ⟨g, hg⟩ := exists_homCycles_classValue GA GA (𝟙 A) hexact hcontract
      (generatorValues GA Φ.1) (fun i hi => dif_neg hi) fun i hi => by
        rw [evalValues_id, show GA.linearPart (A.obj.d (GA.gen i)) =
          (GA.linearDiff 1 ⟨_, single_mem_linearPiece GA hi⟩).1 by
            rw [coe_linearDiff, GA.linearD_single, one_smul],
          linearCombination_generatorValues GA Φ.1 (Subtype.prop _)]
        exact LinearMap.congr_fun (LinearMap.mem_ker.1 Φ.2) _
    refine ⟨homClass ⟨g.1, g.2⟩, congrArg Submodule.Quotient.mk
      (Subtype.ext (LinearMap.ext fun z => ?_) : classFunctional GA _ = Φ)⟩
    show Finsupp.linearCombination A.zeroHomology (classValue GA GA g.1) z.1 = Φ.1 z
    rw [hg, linearCombination_generatorValues GA Φ.1 z.2]

/-- The classes of degree two as functionals modulo degree zero. -/
noncomputable def degreeTwoClassEquiv [Fact (IsSemifree A)] :
    DegreeTwoClass A ≃ₗ[A.zeroHomology] DegreeOneClass GA :=
  LinearEquiv.ofBijective (degreeTwoClassHom GA) (degreeTwoClassHom_bijective GA hexact hcontract)

theorem degreeTwoClassEquiv_homClass [Fact (IsSemifree A)]
    (g : homCycles (differentials A) (DGModule.self A.obj) (-1)) :
    degreeTwoClassEquiv GA hexact hcontract (homClass g) =
      Submodule.Quotient.mk (classFunctional GA g) :=
  rfl

/-! ### Related classes -/

variable (f : A ⟶ B)

omit [Algebra ℚ k] in
theorem differentialsMap_smul_eq (a : A.obj.carrier) (w : (differentials A).carrier) :
    differentialsMap f (a • w) = f.hom.toAlgHom a • differentialsMap f w := by
  refine Subtype.ext ((map_mul (neighbourhoodHom f) _ _).trans
    (congrArg (fun z : (firstNeighbourhood B).obj.carrier => z * _) ?_))
  change DGQuotient.mk (tensor B B).obj (diagonalSquare B) (tensorMapLinear f f (tm a 1)) =
    DGQuotient.mk (tensor B B).obj (diagonalSquare B) (tm (f.hom.toAlgHom a) 1)
  rw [tensorMapLinear_tm, map_one]

omit [Algebra ℚ k] in
theorem d_differentialsMap (w : (differentials A).carrier) :
    (differentials B).d (differentialsMap f w) = differentialsMap f ((differentials A).d w) := by
  refine Subtype.ext ?_
  obtain ⟨t, ht⟩ := DGQuotient.mk_surjective w.1
  have h₁ : (firstNeighbourhood B).obj.d (neighbourhoodHom f w.1) =
      neighbourhoodHom f ((firstNeighbourhood A).obj.d w.1) :=
    ht ▸ congrArg (DGQuotient.mk (tensor B B).obj (diagonalSquare B))
      ((tensorMap f f).hom.map_d t).symm
  exact h₁

omit [Algebra ℚ k] in
/-- The map of differentials is a cycle of degree zero over the map of algebras. -/
theorem differentialsMap_mem_homCycles :
    differentialsMap f ∈
      homCycles (differentials A) ((differentials B).restrictScalars f.hom) 0 := by
  refine ⟨⟨fun {m w} hw => ?_, fun {e a} _ w => ?_⟩, ?_⟩
  · rw [add_zero]
    obtain ⟨t, ht, e⟩ := (hw : w.1 ∈ (firstNeighbourhood A).obj.deg m)
    exact ⟨_, (tensorMap f f).hom.map_mem ht, congrArg (neighbourhoodHom f) e⟩
  · rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
    exact differentialsMap_smul_eq f a w
  · change homD (differentials A) ((differentials B).restrictScalars f.hom) 0
      (differentialsMap f) = 0
    refine AddMonoidHom.ext fun w => ?_
    refine (homD_apply (differentials A) ((differentials B).restrictScalars f.hom) 0
      (differentialsMap f) w).trans ?_
    rw [Int.negOnePow_zero, Units.val_one, one_smul]
    exact sub_eq_zero.2 (d_differentialsMap f w)

variable (g : homCycles (differentials A) (DGModule.self A.obj) (-1))
  (g' : homCycles (differentials B) (DGModule.self B.obj) (-1))

omit [Algebra ℚ k] in
/-- A map over `B`, as one of the restrictions to `A`. -/
theorem mem_homCycles_restrictScalars :
    (g'.1 : ((differentials B).restrictScalars f.hom).carrier →+ (valueModule f).carrier) ∈
      homCycles ((differentials B).restrictScalars f.hom) (valueModule f) (-1) :=
  ⟨⟨g'.2.1.1, fun ha => g'.2.1.2 (f.hom.map_mem ha)⟩, g'.2.2⟩

/-- The difference `f ∘ g - g' ∘ Ω_f` of maps `Ω_A → B`. -/
noncomputable def relationDefect : (differentials A).carrier →+ (valueModule f).carrier :=
  (selfHom f.hom).toLinearMap.toAddMonoidHom.comp g.1 -
    (show ((differentials B).restrictScalars f.hom).carrier →+ (valueModule f).carrier from
      g'.1).comp (differentialsMap f)

omit [Algebra ℚ k] in
theorem relationDefect_mem_homCycles :
    relationDefect f g g' ∈ homCycles (differentials A) (valueModule f) (-1) :=
  sub_mem (comp_mem_homCycles (add_zero _) (mem_homCycles_of_hom (selfHom f.hom)) g.2)
    (comp_mem_homCycles (zero_add _) (mem_homCycles_restrictScalars f g')
      (differentialsMap_mem_homCycles f))

omit [Algebra ℚ k] in
theorem relationDefect_universalDerivation (a : A.obj.carrier) :
    relationDefect f g g' (universalDerivation A a) =
      f.hom.toAlgHom (show A.obj.carrier from g.1 (universalDerivation A a)) -
        (show B.obj.carrier from g'.1 (universalDerivation B (f.hom.toAlgHom a))) := by
  rw [← differentialsMap_universalDerivation f a]
  rfl

include GA in
/-- Maps of the same degree out of the differentials that agree on the universal derivation are
equal. -/
theorem eq_of_eq_universalDerivation {M : DGModule A.obj} {n : ℤ}
    {s t : (differentials A).carrier →+ M.carrier} (hs : s ∈ gradedHom (differentials A) M n)
    (ht : t ∈ gradedHom (differentials A) M n)
    (h : ∀ a, s (universalDerivation A a) = t (universalDerivation A a)) : s = t := by
  refine AddMonoidHom.ext fun w => ?_
  rw [← GA.combineD_coordinates w, Finsupp.linearCombination_apply, map_finsuppSum, map_finsuppSum]
  refine Finsupp.sum_congr fun i _ => ?_
  rw [map_smul_twist hs, map_smul_twist ht, h]

section Related

variable [Fact (IsSemifree A)] [Fact (IsSemifree B)]

omit [Algebra ℚ k] in
/-- The singular codifferential on linear functions. -/
theorem singularCodifferential_ι (η : DegreeTwoClass B) :
    singularCodifferential f (SymmetricAlgebra.ι _ _ η) =
      SymmetricAlgebra.ι _ _ (tangentClassMap f η) :=
  SymmetricAlgebra.lift_ι_apply _ η

omit [Algebra ℚ k] [Fact (IsSemifree B)] in
/-- The projection to the singularities of the source on linear functions. -/
theorem singularityProjection_ι (ξ : DegreeTwoClass A) :
    singularityProjection f (SymmetricAlgebra.ι _ _ ξ) =
      SymmetricAlgebra.ι _ _ (pullbackClass f ξ) := by
  let _ : Algebra A.zeroHomology (SingularityRingAlong f) :=
    ((algebraMap B.zeroHomology (SingularityRingAlong f)).comp
      (zeroHomologyMap f).toRingHom).toAlgebra
  exact SymmetricAlgebra.lift_ι_apply _ ξ

omit [Algebra ℚ k] in
/-- Classes are related exactly if they have the same image in the maps from the differentials of
`A` to `B`. -/
theorem isRelatedClass_iff_tangentClassMap {ξ : DegreeTwoClass A} {η : DegreeTwoClass B} :
    IsRelatedClass f ξ η ↔ tangentClassMap f η = pullbackClass f ξ := by
  rw [IsRelatedClass, singularCodifferential_ι, singularityProjection_ι]
  exact (SymmetricAlgebra.ι_injective _ _).eq_iff

omit [Algebra ℚ k] in
/-- Being related does not depend on the chosen cycles. -/
theorem isRelatedClass_homClass_iff :
    IsRelatedClass f (homClass g) (homClass g') ↔
      relationDefect f g g' ∈ homBoundaries (differentials A) (valueModule f) (-1) := by
  rw [isRelatedClass_iff_tangentClassMap, eq_comm]
  exact QuotientAddGroup.eq_iff_sub_mem.trans AddSubgroup.mem_addSubgroupOf

omit [Algebra ℚ k] in
/-- Related classes have cycles that agree on the universal derivation up to a boundary in the maps
from the differentials of `A` to `B`. -/
theorem exists_cycles_of_isRelatedClass {ξ : DegreeTwoClass A} {η : DegreeTwoClass B}
    (h : IsRelatedClass f ξ η) :
    ∃ (g : homCycles (differentials A) (DGModule.self A.obj) (-1))
      (g' : homCycles (differentials B) (DGModule.self B.obj) (-1)),
      homClass g = ξ ∧ homClass g' = η ∧
        ∃ e ∈ homBoundaries (differentials A) (valueModule f) (-1), ∀ a : A.obj.carrier,
          f.hom.toAlgHom (show A.obj.carrier from g.1 (universalDerivation A a)) =
            (show B.obj.carrier from g'.1 (universalDerivation B (f.hom.toAlgHom a))) +
              (show B.obj.carrier from e (universalDerivation A a)) := by
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective ξ
  obtain ⟨g', rfl⟩ := QuotientAddGroup.mk_surjective η
  refine ⟨g, g', rfl, rfl, _, (isRelatedClass_homClass_iff f g g').1 h, fun a => ?_⟩
  rw [relationDefect_universalDerivation]
  exact (add_sub_cancel _ _).symm

/-- Cycles that agree on the universal derivation up to a boundary have related classes. -/
theorem isRelatedClass_of_cycles {e : (differentials A).carrier →+ (valueModule f).carrier}
    (he : e ∈ homBoundaries (differentials A) (valueModule f) (-1))
    (h : ∀ a : A.obj.carrier,
      f.hom.toAlgHom (show A.obj.carrier from g.1 (universalDerivation A a)) =
        (show B.obj.carrier from g'.1 (universalDerivation B (f.hom.toAlgHom a))) +
          (show B.obj.carrier from e (universalDerivation A a))) :
    IsRelatedClass f (homClass g) (homClass g') := by
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree (Fact.out : IsSemifree A)
  have heq : relationDefect f g g' = e :=
    eq_of_eq_universalDerivation G (relationDefect_mem_homCycles f g g').1
      (homBoundaries_le_homCycles _ he).1 fun a => by
        rw [relationDefect_universalDerivation]
        exact sub_eq_iff_eq_add'.2 (h a)
  exact (isRelatedClass_homClass_iff f g g').2 (heq ▸ he)

end Related

/-- The values of a map from the differentials of `B`, after the map of differentials. -/
theorem classValue_comp_differentialsMap (i : GA.Index) :
    classValue GA GB (AddMonoidHom.comp g'.1 (differentialsMap f)) i =
      Finsupp.linearCombination B.zeroHomology (classValue GB GB g'.1)
        (GB.linearPart (f.hom.toAlgHom (GA.gen i))) := by
  rw [← evalValues_id]
  refine Eq.trans ?_ (classZero_apply_universalDerivation GB GB (𝟙 B) (toValueModule g').2.1 _)
  exact congrArg (fun w => GB.classZero (g'.1 w :)) (differentialsMap_universalDerivation f _)

/-- The classes of the values of the defect. -/
theorem classValue_relationDefect (i : GA.Index) :
    classValue GA GB (relationDefect f g g') i =
      mapZeroHomology f (classValue GA GA g.1 i) -
        Finsupp.linearCombination B.zeroHomology (classValue GB GB g'.1)
          (GB.linearPart (f.hom.toAlgHom (GA.gen i))) := by
  rw [← classValue_comp_differentialsMap]
  exact (map_sub GB.classZero _ _).trans (congrArg (· - _) (classZero_map GB GA f _))

include hexact hcontract in
/-- **Related classes in terms of functionals.** -/
theorem isRelatedClass_iff [Fact (IsSemifree A)] [Fact (IsSemifree B)] :
    IsRelatedClass f (homClass g) (homClass g') ↔
      ∃ ψ : GA.Index → B.zeroHomology, ∀ i, GA.degree i = 1 →
        mapZeroHomology f (classValue GA GA g.1 i) -
            Finsupp.linearCombination B.zeroHomology (classValue GB GB g'.1)
              (GB.linearPart (f.hom.toAlgHom (GA.gen i))) =
          evalValues GA f ψ (GA.linearPart (A.obj.d (GA.gen i))) := by
  rw [isRelatedClass_homClass_iff]
  simp only [← classValue_relationDefect GA GB f g g']
  refine ⟨fun h => ?_, fun ⟨ψ, hψ⟩ => mem_homBoundaries_of_classValue GA GB f hexact hcontract
    ⟨_, relationDefect_mem_homCycles f g g'⟩ ψ hψ⟩
  obtain ⟨ψ, hψ⟩ := classValue_eq_of_mem_boundaries GA GB h
  exact ⟨ψ, fun i _ => hψ i⟩

end DerivedGeometry
