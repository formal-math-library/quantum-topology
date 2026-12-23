import Canon.FoamCategories.Webster.Proofs.CapModules
import Canon.FoamCategories.Webster.Proofs.CupFirst.Kernel
import Canon.FoamCategories.Webster.Proofs.CupFirst.InducedProjective

/-!
# The bimodule of a cup at the first place is projective

Cut below at a triple, the bimodule of a cup at the first place consists of the diagrams from the
triple up to the box with the other strands beside it, modulo what is killed in one of them, and the
algebra above acts beside the box. Sorted by the shuffles of the two parts it is a sum of modules
of idempotents. So over the algebra above the bimodule is projective.

## Main statements

* `FloerLinks.Webster.CupFirst.projective_cupBimodule_zero`: the bimodule is projective.
* `FloerLinks.Webster.CupFirst.projective_cupBimodule_of_isLongestWord`: it is, for a cup of a
  weight and its dual along a reduced word of the longest element.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open KLR.StendhalTriple
open Canon.Stendhal (RedAlgebra redUnit redIdeal Triple toSeq_mul_redUnit redUnit_mul_toSeq
  cornerMap cornerMap_eq_zero_iff extParams)
open FloerLinks.Webster.Stendhal (insertBox frame boxLabels)
open FloerLinks.Webster.RedKLR
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} {w : List I} {l : ℕ}
  {lamPlus : Fin (l + 2) → I → ℕ} {ν : Multiset I} {μ g : I →₀ ℕ}
  [Fact (IsParameterPolynomials C Q)]

/-- The algebra above a cup on the classes of the bimodule. -/
local instance instModuleAbove : Module (TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l +
  1))) ν)
    ((TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν ⊗[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0)) ⧸
        capRelations C Q D w lamPlus 0 ν) :=
  Module.compHom _ (Algebra.TensorProduct.includeLeftRingHom :
    TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν →+*
      TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν ⊗[k]
        TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0))

omit [Fintype I] in
/-- Scalars of the field act alike. -/
local instance instIsScalarTowerAbove :
    IsScalarTower k (TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
      ((TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν ⊗[k]
        TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0)) ⧸
          capRelations C Q D w lamPlus 0 ν) :=
  ⟨fun c a m => by
    show ((c • a) ⊗ₜ[k] (1 : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0))) • m =
      c • (a ⊗ₜ[k] (1 : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0))) • m
    rw [← TensorProduct.smul_tmul', smul_assoc]⟩

variable (C Q D w lamPlus ν) in
/-- An element below, as a map of the classes over the algebra above. -/
def belowAction (z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0)) :
    ((TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν ⊗[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0)) ⧸
        capRelations C Q D w lamPlus 0 ν) →ₗ[TensorProductAlgebra Q
          (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν]
    (TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν ⊗[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0)) ⧸
        capRelations C Q D w lamPlus 0 ν where
  toFun m := ((1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) ⊗ₜ[k]
    TensorProductAlgebra.flip Q lamPlus z) • m
  map_add' m m' := smul_add _ _ _
  map_smul' a m := by
    show ((1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) ⊗ₜ[k]
        TensorProductAlgebra.flip Q lamPlus z) •
        ((a ⊗ₜ[k] (1 : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0))) • m) =
      (a ⊗ₜ[k] (1 : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0))) •
        (((1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) ⊗ₜ[k]
          TensorProductAlgebra.flip Q lamPlus z) • m)
    rw [smul_smul, smul_smul]
    refine congrArg (· • m)
      ((tmul_mul_tmul_eq _ _ _ _).trans (Eq.trans ?_ (tmul_mul_tmul_eq _ _ _ _).symm))
    rw [one_mul, mul_one, one_mul, mul_one]

omit [Fintype I] in
/-- An element below multiplies what stands below the caps. -/
theorem belowAction_frontClass
    (c z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0)) :
    belowAction C Q D w lamPlus ν c (frontClass C Q D w lamPlus ν z) =
      frontClass C Q D w lamPlus ν (z * c) := by
  refine congrArg Submodule.Quotient.mk ?_
  show ((1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) ⊗ₜ[k]
    TensorProductAlgebra.flip Q lamPlus c) * _ = _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => one_tmul_mul_capTensor c z 1

variable (hν : Finsupp.toMultiset μ = ν)
  (hg : Finsupp.toMultiset g = capContent C w lamPlus (0 : Fin (l + 1)))
  (hQ : IsParameterPolynomials C Q)

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The value at a triple below. -/
theorem belowValue_mul_e (r : RedAlgebra hQ.toOther lamPlus (μ + g))
    (S : Triple (μ + g) (l + 2)) :
    belowValue C Q w lamPlus hν hg hQ (r * Canon.KLR.e _ S.toSeq) =
      belowValue C Q w lamPlus hν hg hQ r *
        toBelow C Q w lamPlus 0 hν hg hQ (Canon.StendhalAlgebra.e _ _ S) := by
  show toBelow C Q w lamPlus 0 hν hg hQ _ = toBelow C Q w lamPlus 0 hν hg hQ _ * _
  rw [← map_mul, ← cornerValue_e, ← cornerValue_mul, mul_assoc, redUnit_mul_toSeq]

include hν hg hQ in
omit [Fintype I] in
/-- The classes in front give the whole bimodule. -/
theorem frontClass_surjective (hmod : HasCapModules C Q D w lamPlus 0 ν) :
    Function.Surjective (frontClass C Q D w lamPlus ν) := fun m => by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  choose z hz using fun t => (hmod (frontPlace t)).2 a
  refine ⟨∑ t, frontUnit hν hg hQ t * z t, ?_⟩
  have hsum : a = ∑ t, (TensorProductAlgebra.idem Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) t ⊗ₜ[k]
      (1 : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0))) * a := by
    rw [← Finset.sum_mul, ← TensorProduct.sum_tmul, TensorProductAlgebra.sum_idem]
    exact (one_mul a).symm
  rw [map_sum]
  conv_rhs => rw [hsum]
  rw [← Submodule.mkQ_apply, map_sum]
  exact Finset.sum_congr rfl fun t _ =>
    (frontClass_frontUnit_mul hν hg hQ t (z t)).trans ((Submodule.Quotient.eq _).2 (hz t)).symm

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The unit of triples above a diagram beside the box is the unit of the box beside it. -/
theorem redUnit_mul_boxJoin_rest
    (b : RedAlgebra hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ) :
    redUnit hQ.toOther lamPlus (μ + g) * boxJoin 0 lamPlus hQ.toOther μ g
        (1 ⊗ₜ (redUnit hQ.toOther _ μ * b * redUnit hQ.toOther _ μ)) =
      boxJoin 0 lamPlus hQ.toOther μ g (redUnit hQ.toOther _ g ⊗ₜ
        (redUnit hQ.toOther _ μ * b * redUnit hQ.toOther _ μ)) := by
  set u' := redUnit hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ with hu'
  have huu' : u' * u' = u' := (Canon.Stendhal.isIdempotentElem_redUnit _ _ _).eq
  rw [show ((1 : RedAlgebra hQ.toOther (boxLabels lamPlus (0 : Fin (l + 1))) g) ⊗ₜ[k]
      (u' * b * u')) = (1 * 1) ⊗ₜ[k] (u' * (u' * b * u')) by
      rw [one_mul, ← mul_assoc, ← mul_assoc, huu'],
    boxJoin_mul_tmul, ← mul_assoc, redUnit_mul_boxJoin_one, ← boxJoin_mul_tmul, mul_one,
    ← mul_assoc, ← mul_assoc, huu']

omit [Fintype I] in
/-- Below a diagram beside the box the algebra above acts. -/
theorem frontClass_restTop_mul
    (b : RedAlgebra hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ)
    (r : RedAlgebra hQ.toOther lamPlus (μ + g)) :
    frontClass C Q D w lamPlus ν (belowValue C Q w lamPlus hν hg hQ
        (boxJoin 0 lamPlus hQ.toOther μ g
          (1 ⊗ₜ (redUnit hQ.toOther _ μ * b * redUnit hQ.toOther _ μ)) * r)) =
      topValue Q lamPlus hν hQ b • frontClass C Q D w lamPlus ν
        (belowValue C Q w lamPlus hν hg hQ r) := by
  rw [belowValue, LinearMap.comp_apply, ← cornerValue_redUnit_mul, ← mul_assoc,
    redUnit_mul_boxJoin_rest hQ b,
    ← cornerValue_redUnit_boxJoin_mul, AlgHom.toLinearMap_apply, map_mul]
  exact (tmul_one_smul_frontClass hν hg hQ b _).symm

omit [Fintype I] in
/-- The units beside the box keep the classes. -/
theorem frontClass_boxJoin_redUnit_mul (r : RedAlgebra hQ.toOther lamPlus (μ + g)) :
    frontClass C Q D w lamPlus ν (belowValue C Q w lamPlus hν hg hQ
        (boxJoin 0 lamPlus hQ.toOther μ g
          (redUnit hQ.toOther _ g ⊗ₜ redUnit hQ.toOther _ μ) * r)) =
      frontClass C Q D w lamPlus ν (belowValue C Q w lamPlus hν hg hQ r) := by
  rw [belowValue, LinearMap.comp_apply, LinearMap.comp_apply, cornerValue_rest_mul,
    AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_mul,
    ← frontClass_sum_frontUnit_mul (D := D) hν hg hQ
      ((toBelow C Q w lamPlus 0 hν hg hQ) (cornerValue hQ.toOther lamPlus (μ + g) r)),
    ← restBelow_redUnit, restBelow_eq, (Canon.Stendhal.isIdempotentElem_redUnit _ _ μ).eq,
    (Canon.Stendhal.isIdempotentElem_redUnit _ _ μ).eq]
  rfl

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The values at the triples below add up to the value. -/
theorem sum_belowValue_mul_e (r : RedAlgebra hQ.toOther lamPlus (μ + g)) :
    ∑ S : Triple (μ + g) (l + 2), belowValue C Q w lamPlus hν hg hQ (r * Canon.KLR.e _ S.toSeq) =
      belowValue C Q w lamPlus hν hg hQ r := by
  rw [← map_sum, ← Finset.mul_sum,
    show (∑ S : Triple (μ + g) (l + 2), Canon.KLR.e (extParams hQ.toOther lamPlus) S.toSeq) =
      redUnit hQ.toOther lamPlus (μ + g) from rfl, belowValue, LinearMap.comp_apply,
    LinearMap.comp_apply]
  refine congrArg _ ?_
  rw [← mul_one (r * redUnit hQ.toOther lamPlus (μ + g)), cornerValue_mul,
    ← cornerValue_redUnit_mul (1 : RedAlgebra hQ.toOther lamPlus (μ + g)), mul_one,
    cornerValue_redUnit, mul_one]

omit [Fintype I] in
/-- **The bimodule of a cup at the first place is projective over the algebra above it.** -/
theorem projective_capQuotient (hmod : HasCapModules C Q D w lamPlus 0 ν) :
    Module.Projective (TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
      ((TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν ⊗[k]
        TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0)) ⧸
          capRelations C Q D w lamPlus 0 ν) := by
  have hQ : IsParameterPolynomials C Q := Fact.out
  set μ := Multiset.toFinsupp ν
  set g := Multiset.toFinsupp (capContent C w lamPlus (0 : Fin (l + 1)))
  have hν : Finsupp.toMultiset μ = ν := Multiset.toFinsupp_toMultiset ν
  have hg : Finsupp.toMultiset g = capContent C w lamPlus (0 : Fin (l + 1)) :=
    Multiset.toFinsupp_toMultiset _
  let s : Triple (μ + g) (l + 2) → Canon.KLR.Seq (embedContent (boxColour (0 : Fin (l + 1))) g 2 +
      embedContent (restColour (0 : Fin (l + 1))) μ l) := fun S =>
    ⟨S.toSeq.1, S.toSeq.2.trans (congrArg _ (embedContent_add (0 : Fin (l + 1)) μ g).symm)⟩
  have hs : ∀ S, Canon.KLR.weightCast (extParams hQ.toOther lamPlus)
      (embedContent_add (0 : Fin (l + 1)) μ g) (Canon.KLR.e _ (s S)) = Canon.KLR.e _ S.toSeq :=
    fun S => Canon.KLR.weightCast_e _ _ _
  refine projective_of_juxtaposedKilled hν hQ
    (frontClass C Q D w lamPlus ν ∘ₗ belowValue C Q w lamPlus hν hg hQ) ?_
    (fun b r => frontClass_restTop_mul hν hg hQ b r) s (fun S => keepsOrders_of_toSeq (S := S) rfl)
    (fun S r h => ?_) (fun r => ?_)
    fun S r => frontClass_eq_zero_iff hν hg hQ hmod (S := S) rfl r
  · exact ((frontClass_surjective hν hg hQ hmod).comp (toBelow_surjective hν hg hQ)).comp
      cornerValue_surjective
  · rw [LinearMap.comp_apply] at h
    rw [LinearMap.comp_apply, hs, belowValue_mul_e, ← belowAction_frontClass, h, map_zero]
  · rw [LinearMap.comp_apply, ← sum_belowValue_mul_e, map_sum]
    exact Finset.sum_congr rfl fun S _ => by rw [LinearMap.comp_apply, hs]

omit [Fintype I] in
/-- **The bimodule of a cup at the first place is projective over the algebra above it.** -/
theorem projective_cupBimodule_zero {j : Fin (l + 1)} (hj : (j : ℕ) = 0)
    (hmod : HasCapModules C Q D w lamPlus j ν) :
    Module.Projective (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν)
      (cupBimodule C Q D w lamPlus j ν).carrier := by
  obtain rfl : j = 0 := Fin.ext hj
  exact projective_capQuotient hmod

variable (C Q D w lamPlus ν) in
/-- For a reduced word of the longest element the bimodule of a cup of a weight and its dual at
the first place is projective over the algebra above it. -/
theorem projective_cupBimodule_of_isLongestWord [DecidableEq I] (hw : C.IsLongestWord w)
    {j : Fin (l + 1)} (hj : (j : ℕ) = 0)
    (hdual : lamPlus j.succ = dualWeight C w (lamPlus j.castSucc)) :
    Module.Projective (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν)
      (cupBimodule C Q D w lamPlus j ν).carrier := by
  obtain rfl : ‹DecidableEq I› = Classical.decEq I := Subsingleton.elim _ _
  exact projective_cupBimodule_zero hj (hasCapModules_of_isLongestWord C Q D w lamPlus j hw hdual ν)

end FloerLinks.Webster.CupFirst

end
