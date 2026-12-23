/-
Tests for the first page of the reduced spectral sequence of the cube of resolutions.
-/
import Canon.Khovanov.ReducedFirstPage
import Canon.Khovanov.Reduced.Sanity
import Canon.Khovanov.ReducedPants.Sanity
import Canon.Lemmas.Homology.DifferentialModule

/-!
# Tests for the first page of the reduced spectral sequence

* The first page is free on the labellings in which the marked circle carries `v₊`: the class of
  the basis vector of an enhanced state is zero exactly when its marked circle carries `v₋`, and
  the restriction to the other states is an isomorphism `pageEquiv` onto the chains of the reduced
  Khovanov complex of `Canon.Khovanov.Reduced`.
* Under this isomorphism the first differential is the differential of the reduced Khovanov
  complex; it squares to zero, and its homology, the second page, is the reduced Khovanov
  homology summed over all bidegrees.
* The coefficients of `d₁` between two labellings are the incidence numbers of the Khovanov
  differential, and on the marked circle these are the structure constants of `∇r` and `Δr`.
* Values for the round circle, for the two diagrams of the unknot with one crossing, where one
  edge merges the marked circle or splits it, for the Hopf link and for two circles.
-/

namespace KhovanovB

namespace ReducedFirstPageSanity

open Diagram ReducedSanity

open scoped DirectSum TensorProduct DualNumber

/-! ### Classes -/

/-- The class of a chain of the Khovanov complex in the reduced first page. -/
def mk (D : PD) (p : D.Edge) : (EnhancedState D → ℤ) →ₗ[ℤ] ReducedFirstPage D p :=
  (markedChains D p).mkQ

/-- Every element of the reduced first page is the class of a chain. -/
theorem mk_surjective (D : PD) (p : D.Edge) : Function.Surjective (mk D p) :=
  Submodule.mkQ_surjective _

/-- The class of a chain is zero exactly when the chain vanishes at every enhanced state whose
marked circle carries `v₊`. -/
theorem mk_eq_zero_iff (D : PD) (p : D.Edge) (f : EnhancedState D → ℤ) :
    mk D p f = 0 ↔ ∀ x : EnhancedState D, x.label (D.circleOf x.state p) = false → f x = 0 :=
  Submodule.Quotient.mk_eq_zero _

/-- The class of the basis vector of an enhanced state is zero exactly when the marked circle of
the state carries `v₋`: the factor of the marked circle is `V / ⟨v₋⟩`. -/
theorem mk_single_eq_zero_iff (D : PD) (p : D.Edge) (x : EnhancedState D) :
    mk D p (Pi.single x 1) = 0 ↔ x.label (D.circleOf x.state p) = true := by
  rw [mk_eq_zero_iff]
  constructor
  · intro h
    by_contra hx
    have h1 := h x (by simpa using hx)
    rw [Pi.single_eq_same] at h1
    exact one_ne_zero h1
  · intro h y hy
    rw [Pi.single_apply, if_neg]
    rintro rfl
    rw [h] at hy
    exact Bool.noConfusion hy

/-- The first differential on a class: the class of the Khovanov differential of the chain. -/
theorem reducedFirstDifferential_mk (D : PD) (p : D.Edge) (f : EnhancedState D → ℤ) :
    reducedFirstDifferential D p (mk D p f) = mk D p (differential ℤ D f) :=
  rfl

/-- The first differential squares to zero. -/
theorem reducedFirstDifferential_comp_self (D : PD) (p : D.Edge) :
    reducedFirstDifferential D p ∘ₗ reducedFirstDifferential D p = 0 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨f, rfl⟩ := mk_surjective D p x
  have h : differential ℤ D (differential ℤ D f) = 0 :=
    LinearMap.congr_fun (differential_comp_differential ℤ D.isPlanar) f
  rw [LinearMap.comp_apply, reducedFirstDifferential_mk, reducedFirstDifferential_mk, h, map_zero,
    LinearMap.zero_apply]

/-! ### The first page is the reduced Khovanov complex -/

/-- The chains in which the marked circle carries `v₋` are the chains whose restriction to the
enhanced states with marked circle labelled `v₊` is zero. -/
theorem markedChains_eq_ker (D : PD) (p : D.Edge) :
    markedChains D p = LinearMap.ker (restrict ℤ D p) := by
  ext f
  rw [LinearMap.mem_ker, restrict_eq_zero_iff]
  constructor
  · intro h x hx
    by_contra hx'
    exact hx (h x (by simpa using hx'))
  · intro h x hx
    by_contra hx'
    rw [h x hx'] at hx
    exact Bool.noConfusion hx

/-- The reduced first page is free on the enhanced states whose marked circle carries `v₊`: the
restriction of chains to these states induces an isomorphism onto the chains of the reduced
Khovanov complex. -/
noncomputable def pageEquiv (D : PD) (p : D.Edge) :
    ReducedFirstPage D p ≃ₗ[ℤ] (ReducedState D p → ℤ) :=
  (Submodule.quotEquivOfEq _ _ (markedChains_eq_ker D p)).trans
    ((restrict ℤ D p).quotKerEquivOfSurjective (restrict_surjective ℤ D p))

/-- The isomorphism on a class is the restriction. -/
theorem pageEquiv_mk (D : PD) (p : D.Edge) (f : EnhancedState D → ℤ) :
    pageEquiv D p (mk D p f) = restrict ℤ D p f :=
  rfl

/-- Link. Under `pageEquiv` the first differential of the reduced first page is the differential
of the reduced Khovanov complex of `Canon.Khovanov.Reduced`, the complex whose homology is
`KhovanovB.reducedHomology`. -/
theorem pageEquiv_reducedFirstDifferential (D : PD) (p : D.Edge) (x : ReducedFirstPage D p) :
    pageEquiv D p (reducedFirstDifferential D p x) =
      reducedDifferential ℤ D p (pageEquiv D p x) := by
  obtain ⟨f, rfl⟩ := mk_surjective D p x
  rw [reducedFirstDifferential_mk, pageEquiv_mk, pageEquiv_mk,
    reducedDifferential_restrict ℤ D.isPlanar p f]

/-- The class in the reduced first page of the basis vector of an enhanced state whose marked
circle carries `v₊`. -/
def cls {D : PD} {p : D.Edge} (x : ReducedState D p) : ReducedFirstPage D p :=
  mk D p (Pi.single x.1 1)

/-- The classes `cls x` correspond to the standard basis of the chains of the reduced complex. -/
theorem pageEquiv_cls {D : PD} {p : D.Edge} (x : ReducedState D p) :
    pageEquiv D p (cls x) = Pi.single x 1 := by
  funext y
  rw [cls, pageEquiv_mk]
  show (Pi.single x.1 (1 : ℤ) : EnhancedState D → ℤ) y.1 = _
  rw [Pi.single_apply, Pi.single_apply]
  exact if_congr Subtype.ext_iff.symm rfl rfl

/-- The classes `cls x` are not zero. -/
theorem cls_ne_zero {D : PD} {p : D.Edge} (x : ReducedState D p) : cls x ≠ 0 := by
  intro h
  have h1 := (mk_single_eq_zero_iff D p x.1).1 h
  rw [x.2] at h1
  exact Bool.noConfusion h1

/-- Formula. The first differential of the class of a labelling `x` whose marked circle carries
`v₊` is the sum, over the labellings `y` whose marked circle carries `v₊`, of the coefficient of
`y` in the Khovanov differential of `x`: the components in which the marked circle carries `v₋`
are dropped.  So along an edge that does not involve the marked circle the map is that of `∇` or
`Δ`, and along an edge that merges the marked circle or splits it only the terms of `∇` and `Δ`
with `v₊` on the marked circle are kept, which is how `∇r` and `Δr` arise from `∇` and `Δ`. -/
theorem reducedFirstDifferential_cls {D : PD} {p : D.Edge} (x : ReducedState D p) :
    reducedFirstDifferential D p (cls x) = ∑ y, differentialCoeff D y.1 x.1 • cls y := by
  apply (pageEquiv D p).injective
  rw [pageEquiv_reducedFirstDifferential, pageEquiv_cls, map_sum]
  funext z
  rw [reducedDifferential_apply, Finset.sum_apply,
    Finset.sum_eq_single x (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_mul])
      (fun h => absurd (Finset.mem_univ x) h),
    Finset.sum_eq_single z (fun b _ hb => by
      rw [map_smul, pageEquiv_cls, Pi.smul_apply, Pi.single_eq_of_ne hb.symm, smul_zero])
      (fun h => absurd (Finset.mem_univ z) h)]
  rw [Pi.single_eq_same, one_mul, map_smul, pageEquiv_cls, Pi.smul_apply, Pi.single_eq_same,
    smul_eq_mul, mul_one]
  rfl

/-- Value. The rank of the reduced first page is the number of the enhanced states whose marked
circle carries `v₊`: half of the rank of the unreduced first page at every vertex. -/
theorem finrank_reducedFirstPage (D : PD) (p : D.Edge) :
    Module.finrank ℤ (ReducedFirstPage D p) = Fintype.card (ReducedState D p) := by
  rw [(pageEquiv D p).finrank_eq, Module.finrank_pi]

/-- The second page. The homology of the reduced first page with its first differential is the
reduced Khovanov homology of the diagram, summed over all bidegrees.  For a diagram of the mirror
image of a link this is the second page of the spectral sequence of Kronheimer and Mrowka. -/
theorem nonempty_reducedHomology_linearEquiv (D : PD) (o : D.Orientation) (p : D.Edge) :
    Nonempty ((⨁ q : ℤ × ℤ, reducedHomology ℤ D o p q.1 q.2) ≃ₗ[ℤ]
      (↥(LinearMap.ker (reducedFirstDifferential D p)) ⧸
        (LinearMap.range (reducedFirstDifferential D p)).submoduleOf
          (LinearMap.ker (reducedFirstDifferential D p)))) := by
  obtain ⟨e⟩ := directSum_reducedHomology_linearEquiv ℤ D.isPlanar o p
  exact ⟨e.trans (DifferentialModule.homologyCongr (pageEquiv D p) (reducedFirstDifferential D p)
    (reducedDifferential ℤ D p) (pageEquiv_reducedFirstDifferential D p)).symm⟩

/-! ### The structure constants of `∇r` and `Δr` -/

/-- The basis vector of `V = ℤ[ε]` of a label: `v₊ = 1` for `false` and `v₋ = ε` for `true`. -/
noncomputable def labelVec (a : Bool) : ℤ[ε] :=
  if a then ε else 1

/-- Link. The matrix of `∇r` of `KhovanovB.reducedPants`, in the basis `v₊`, `v₋` of `V` and the
basis `[v₊]` of `V / ⟨v₋⟩`, consists of the structure constants of `∇` with `v₊` on the marked
circle before and after: `∇r (a ⊗ [v₊]) = mulCoeff a v₊ v₊ • [v₊]`.  These are the coefficients
of `d₁` in `reducedFirstDifferential_cls` along an edge that merges the marked circle with a
circle labelled `a`. -/
theorem reducedMul_labelVec (a : Bool) :
    (reducedPants ℤ).1 (labelVec a ⊗ₜ[ℤ] (ℤ ∙ (ε : ℤ[ε])).mkQ 1) =
      mulCoeff a false false • (ℤ ∙ (ε : ℤ[ε])).mkQ 1 := by
  cases a
  · rw [show mulCoeff false false false = 1 from by decide, one_smul]
    exact ReducedPantsSanity.reducedMul_generators.1
  · rw [show mulCoeff true false false = 0 from by decide, zero_smul]
    exact ReducedPantsSanity.reducedMul_generators.2.2

/-- Link. The matrix of `Δr` of `KhovanovB.reducedPants` consists of the structure constants of
`Δ` with `v₊` on the marked circle before and after:
`Δr [v₊] = ∑ b, comulCoeff v₊ b v₊ • (b ⊗ [v₊])`, which is `v₋ ⊗ [v₊]`.  These are the
coefficients of `d₁` in `reducedFirstDifferential_cls` along an edge that splits the marked
circle. -/
theorem reducedComul_labelVec :
    (reducedPants ℤ).2 ((ℤ ∙ (ε : ℤ[ε])).mkQ 1) =
      ∑ b : Bool, comulCoeff false b false • (labelVec b ⊗ₜ[ℤ] (ℤ ∙ (ε : ℤ[ε])).mkQ 1) := by
  rw [Fintype.sum_bool, show comulCoeff false true false = 1 from by decide,
    show comulCoeff false false false = 0 from by decide, one_smul, zero_smul, add_zero]
  exact ReducedPantsSanity.reducedComul_generators.1

/-! ### Values -/

/-- The first differential of a class `cls x` is the class `cls z` when `z` is the only labelling
with marked circle `v₊` that occurs in the Khovanov differential of `x`, with coefficient one. -/
theorem reducedFirstDifferential_cls_eq_cls {D : PD} {p : D.Edge} (x z : ReducedState D p)
    (h : ∀ y, reducedIncidence D p x y = if y = z then 1 else 0) :
    reducedFirstDifferential D p (cls x) = cls z := by
  rw [reducedFirstDifferential_cls, Finset.sum_eq_single z
    (fun b _ hb => by
      rw [show differentialCoeff D b.1 x.1 = reducedIncidence D p x b from rfl, h b, if_neg hb,
        zero_smul])
    (fun h' => absurd (Finset.mem_univ z) h'),
    show differentialCoeff D z.1 x.1 = reducedIncidence D p x z from rfl, h z, if_pos rfl,
    one_smul]

/-- The first differential of a class `cls x` is zero when no labelling with marked circle `v₊`
occurs in the Khovanov differential of `x`. -/
theorem reducedFirstDifferential_cls_eq_zero {D : PD} {p : D.Edge} (x : ReducedState D p)
    (h : ∀ y, reducedIncidence D p x y = 0) : reducedFirstDifferential D p (cls x) = 0 := by
  rw [reducedFirstDifferential_cls]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [show differentialCoeff D b.1 x.1 = reducedIncidence D p x b from rfl, h b, zero_smul]

/-- The coefficient of the basis vector of `y` in the Khovanov differential of the basis vector
of `x`. -/
theorem differential_single (D : PD) (x y : EnhancedState D) :
    differential ℤ D (Pi.single x 1) y = differentialCoeff D y x := by
  rw [differential_apply, Finset.sum_eq_single x
    (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_mul])
    (fun h => absurd (Finset.mem_univ x) h), Pi.single_eq_same, one_mul]
  rfl

/-- Value. For the round circle the reduced first page is `V / ⟨v₋⟩`, infinite cyclic, where the
unreduced first page `V` has rank two, and the first differential is zero. -/
theorem reducedFirstPage_unknot :
    Nonempty (ReducedFirstPage Example.unknot unknotArc ≃ₗ[ℤ] ℤ) ∧
      Module.finrank ℤ (EnhancedState Example.unknot → ℤ) = 2 ∧
      reducedFirstDifferential Example.unknot unknotArc = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have e := Fintype.equivFinOfCardEq card_reducedState_unknot
    exact ⟨(pageEquiv _ _).trans
      ((LinearEquiv.funCongrLeft ℤ ℤ e.symm).trans (LinearEquiv.funUnique (Fin 1) ℤ ℤ))⟩
  · rw [Module.finrank_pi]
    decide +kernel
  · refine LinearMap.ext fun x => (pageEquiv _ _).injective ?_
    rw [pageEquiv_reducedFirstDifferential,
      show reducedDifferential ℤ Example.unknot unknotArc = 0 from
        reducedDifferential_unlink ℤ 1 unknotArc]
    simp

set_option maxRecDepth 100000 in
/-- Value, a merge of the marked circle.  In the diagram of the unknot with one positive crossing
the 0-resolution has two circles and the 1-resolution one.  The first differential sends the
class of `v₊ ⊗ [v₊]` to the class of `[v₊]` and the class of `v₋ ⊗ [v₊]` to zero, as
`∇r (v₊ ⊗ [v₊]) = [v₊]` and `∇r (v₋ ⊗ [v₊]) = 0`; the reduced first page has rank `3`. -/
theorem reducedFirstDifferential_kink :
    reducedFirstDifferential Example.kink kinkArc (cls (kinkGen 0)) = cls (kinkGen 2) ∧
      reducedFirstDifferential Example.kink kinkArc (cls (kinkGen 1)) = 0 ∧
      reducedFirstDifferential Example.kink kinkArc (cls (kinkGen 2)) = 0 ∧
      Module.finrank ℤ (ReducedFirstPage Example.kink kinkArc) = 3 :=
  ⟨reducedFirstDifferential_cls_eq_cls _ _ (by decide +kernel),
    reducedFirstDifferential_cls_eq_zero _ (by decide +kernel),
    reducedFirstDifferential_cls_eq_zero _ (by decide +kernel),
    (finrank_reducedFirstPage _ _).trans card_reducedState_kink⟩

set_option maxRecDepth 100000 in
/-- Not the unreduced differential.  In the diagram of the unknot with one positive crossing the
Khovanov differential of `v₋ ⊗ v₊` is not zero: it is `∇ (v₋ ⊗ v₊) = v₋` on the merged circle.
Its class in the reduced first page is zero, in accordance with `∇r (v₋ ⊗ [v₊]) = 0`. -/
theorem differential_kink_ne_zero :
    differential ℤ Example.kink (Pi.single (kinkGen 1).1 1) ≠ 0 ∧
      mk Example.kink kinkArc (differential ℤ Example.kink (Pi.single (kinkGen 1).1 1)) = 0 := by
  constructor
  · intro h
    have h1 := congrFun h (gen Example.kink ![true] [((0 : Fin 1), (0 : ZMod 4))])
    rw [differential_single] at h1
    revert h1
    decide +kernel
  · exact reducedFirstDifferential_kink.2.1

set_option maxRecDepth 100000 in
/-- Value, a split of the marked circle.  In the diagram of the unknot with one negative crossing
the 0-resolution has one circle and the 1-resolution two.  The first differential sends the class
of `[v₊]` to the class of `v₋ ⊗ [v₊]`, as `Δr [v₊] = v₋ ⊗ [v₊]`, and this class is not zero; the
other term `v₊ ⊗ v₋` of `Δ v₊` occurs in the Khovanov differential and has the class zero. -/
theorem reducedFirstDifferential_kinkNeg :
    reducedFirstDifferential Example.kinkNeg kinkNegArc (cls (kinkNegGen 0)) =
        cls (kinkNegGen 2) ∧
      cls (kinkNegGen 2) ≠ 0 ∧
      differential ℤ Example.kinkNeg (Pi.single (kinkNegGen 0).1 1)
        (gen Example.kinkNeg ![true] [((0 : Fin 1), (0 : ZMod 4))]) = 1 ∧
      mk Example.kinkNeg kinkNegArc
        (Pi.single (gen Example.kinkNeg ![true] [((0 : Fin 1), (0 : ZMod 4))]) 1) = 0 := by
  refine ⟨reducedFirstDifferential_cls_eq_cls _ _ (by decide +kernel), cls_ne_zero _, ?_, ?_⟩
  · rw [differential_single]
    decide +kernel
  · rw [mk_single_eq_zero_iff]
    decide +kernel

/-! ### The homology of the first page -/

/-- The homology of the reduced first page with its first differential: the cycles modulo the
boundaries. -/
abbrev SecondPage (D : PD) (p : D.Edge) : Type :=
  ↥(LinearMap.ker (reducedFirstDifferential D p)) ⧸
    (LinearMap.range (reducedFirstDifferential D p)).submoduleOf
      (LinearMap.ker (reducedFirstDifferential D p))

/-- The homology of the reduced first page is infinite cyclic when the reduced Khovanov homology
of the diagram, summed over all bidegrees, is. -/
theorem secondPage_addEquiv_int_iff (D : PD) (o : D.Orientation) (p : D.Edge) :
    Nonempty (SecondPage D p ≃+ ℤ) ↔
      Nonempty ((⨁ q : ℤ × ℤ, reducedHomology ℤ D o p q.1 q.2) ≃+ ℤ) := by
  obtain ⟨e⟩ := nonempty_reducedHomology_linearEquiv D o p
  exact ⟨fun ⟨f⟩ => ⟨e.toAddEquiv.trans f⟩, fun ⟨f⟩ => ⟨e.symm.toAddEquiv.trans f⟩⟩

/-- Value. For the round circle and for the two diagrams of the unknot with one crossing the
homology of the reduced first page is infinite cyclic, as the reduced singular instanton homology
of the unknot is: the spectral sequence has nothing left to do. -/
theorem secondPage_unknot :
    Nonempty (SecondPage Example.unknot unknotArc ≃+ ℤ) ∧
      Nonempty (SecondPage Example.kink kinkArc ≃+ ℤ) ∧
      Nonempty (SecondPage Example.kinkNeg kinkNegArc ≃+ ℤ) :=
  ⟨(secondPage_addEquiv_int_iff _ (Example.unlinkOrientation 1 fun _ => true) _).2
      (reducedHomology_unknot_int _),
    (secondPage_addEquiv_int_iff _ _ _).2 reducedHomology_kink_int,
    (secondPage_addEquiv_int_iff _ _ _).2 reducedHomology_kinkNeg_int⟩

/-- Value. For the Hopf link and for two disjoint circles the homology of the reduced first page
is not infinite cyclic. -/
theorem secondPage_not_int :
    ¬ Nonempty (SecondPage Example.hopf hopfArc ≃+ ℤ) ∧
      ¬ Nonempty (SecondPage (Example.unlink 2) unlinkTwoArc ≃+ ℤ) :=
  ⟨fun h => reducedHomology_hopf_not_int ((secondPage_addEquiv_int_iff _ _ _).1 h),
    fun h => reducedHomology_unlinkTwo_not_int (Example.unlinkOrientation 2 fun _ => true)
      ((secondPage_addEquiv_int_iff _ _ _).1 h)⟩

set_option maxRecDepth 100000 in
/-- Value. For the Hopf link the reduced first page has rank `6`: the two resolutions with two
circles contribute `V ⊗ V / ⟨v₋⟩` of rank `2` each and the two resolutions with one circle
contribute `V / ⟨v₋⟩` of rank `1` each, where the unreduced first page has rank `12`.  The first
differential is not zero. -/
theorem reducedFirstPage_hopf :
    Module.finrank ℤ (ReducedFirstPage Example.hopf hopfArc) = 6 ∧
      Module.finrank ℤ (EnhancedState Example.hopf → ℤ) = 12 ∧
      reducedFirstDifferential Example.hopf hopfArc (cls (hopfGen 2)) = cls (hopfGen 5) ∧
      reducedFirstDifferential Example.hopf hopfArc ≠ 0 := by
  have h : reducedFirstDifferential Example.hopf hopfArc (cls (hopfGen 2)) = cls (hopfGen 5) :=
    reducedFirstDifferential_cls_eq_cls _ _ (by decide +kernel)
  refine ⟨(finrank_reducedFirstPage _ _).trans card_reducedState_hopf, ?_, h, fun h0 => ?_⟩
  · rw [Module.finrank_pi]
    decide +kernel
  · rw [h0, LinearMap.zero_apply] at h
    exact cls_ne_zero _ h.symm

end ReducedFirstPageSanity

end KhovanovB
