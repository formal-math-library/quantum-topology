/-
Standard forms and blocks on the annulus.
-/
import Canon.Lemmas.ConformalNet.Dual.AnnulusAdjunction
import Canon.Lemmas.ConformalNet.Dual.CircleSplit
import Canon.Lemmas.VonNeumann.SpatialTensor.Centre

/-!
# Standard forms and blocks on the annulus

The data that identify a corner of the fusion of the annulus with the standard space of the outer
arc: standard forms of the arcs on the vacuum circle, Haag duality for the inner arc with the
gluing arcs, and the blocks of a finite net, on which both arcs act as one.

## Main results

* `ConformalNet.Net.CircleRep.IsVacuum.exists_standardForm_affine`: standard forms of the arcs.
* `ConformalNet.Net.IsCoevaluation.exists_left_eq_of_commute`: what commutes with the inner arc
  and the gluing arcs is an element of the outer arc.
* `ConformalNet.Net.IsCoevaluation.mul_eq_zero_of_left_eq_zero`: a block is faithful.
-/

open Set VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

namespace Net

variable {A T : Net}

namespace CentralFamily

variable (P : CentralFamily A)

/-- Below the projection of an irreducible summand the centre of an algebra is scalar. -/
theorem exists_mul_proj_eq_smul (hirr : P.summand.IsIrreducible) (I : Interval)
    (z : (A.alg I).space →L[ℂ] (A.alg I).space) (hz : z ∈ (A.alg I).alg)
    (hz' : z ∈ (A.alg I).alg.commutant) :
    ∃ k : ℂ, z * (P.proj I : (A.alg I).space →L[ℂ] (A.alg I).space) =
      k • (P.proj I : (A.alg I).space →L[ℂ] (A.alg I).space) := by
  have hcomm : ∀ y : (A.alg I).Elements, y * ⟨z, hz⟩ = ⟨z, hz⟩ * y := fun y =>
    Subtype.ext (mem_commutant_iff.1 hz' _ y.2)
  have hc : (P.projection I ⟨z, hz⟩).1 ∈ (P.summand.alg I).alg.commutant :=
    mem_commutant_iff.2 fun g hg => by
      obtain ⟨y, hy⟩ := P.projection_surjective I ⟨g, hg⟩
      have h := congrArg (P.projection I) (hcomm y)
      rw [_root_.map_mul, _root_.map_mul, hy] at h
      exact congrArg Subtype.val h
  obtain ⟨k, hk⟩ := (hirr I).inter_commutant.subset ⟨(P.projection I ⟨z, hz⟩).2, hc⟩
  refine ⟨k, congrArg Subtype.val (show (⟨z, hz⟩ : (A.alg I).Elements) * P.proj I =
    k • P.proj I from ?_)⟩
  rw [← P.extend_projection, show P.projection I ⟨z, hz⟩ = k • P.projection I (P.proj I) from
    Subtype.ext (hk.symm.trans (by
      rw [P.projection_proj]
      exact Algebra.algebraMap_eq_smul_one k)),
    _root_.map_smul, P.extend_projection]
  exact congrArg (k • ·) (P.isStarProjection I).isIdempotentElem.eq

end CentralFamily

namespace CircleRep

variable {C : CircleRep A}

/-- **A standard form of any arc on the vacuum circle**, through the affine map onto the upper
half: the arc acts as the upper half from the left and as the lower one from the right. -/
theorem IsVacuum.exists_standardForm_affine (hC : C.IsVacuum) (I : Interval) :
    ∃ (S : StandardForm (A.alg I).alg) (U : S.space ≃ₗᵢ[ℂ] C.space),
      (∀ x v, U (S.rep x v) =
        C.act upperHalf upperHalf_length (A.map (Interval.affine I upperHalf) x) (U v)) ∧
      ∀ x v, U ((S.right x).unop v) = C.act lowerHalf lowerHalf_length
        (A.map (toLowerHalf.comp (Interval.affine I upperHalf)) x) (U v) := by
  obtain ⟨S, U, hU, hR⟩ := hC
  let φ := A.normalMapHom _ (Interval.isPreserving_affine I upperHalf)
  have hφ : Function.Bijective φ.toStarAlgHom :=
    ⟨A.map_injective _, fun y => ⟨A.map (Interval.affine upperHalf I) y, by
      show A.map _ (A.map _ y) = y
      rw [← A.map_comp, Interval.affine_comp_affine_self, A.map_id]⟩⟩
  refine ⟨S.pullback φ hφ, U, fun x v => hU _ _, fun x v => (hR _ _).trans ?_⟩
  exact congrArg (fun y => C.act lowerHalf lowerHalf_length y (U v)) (A.map_comp _ _ x).symm

end CircleRep

variable {τ : TensorProduct A A.reverse T}

namespace IsCoevaluation

variable {s : BicolouredNet trivial T} (hs : IsCoevaluation τ.swap s) (hA : A.IsConformal)
  (C : CircleRep A)

/-- The first factor acts as the inner arc. -/
theorem annulusBimodule_left_leftFactor (x : (A.alg innerArc).Elements) :
    (annulusBimodule hs hA C).left (leftFactor _ x) =
      C.act innerArc separated_innerArc_outerArc.left_length x :=
  C.pairRep_left hA separated_innerArc_outerArc _ _ x

/-- The second factor acts as the outer arc. -/
theorem annulusBimodule_left_rightFactor (x : (A.alg outerArc).Elements) :
    (annulusBimodule hs hA C).left (rightFactor _ x) =
      C.act outerArc separated_innerArc_outerArc.right_length x :=
  C.pairRep_right hA separated_innerArc_outerArc _ _ x

/-- **The two arcs see the same blocks.** -/
theorem annulusBimodule_left_proj (P : CentralFamily A) :
    (annulusBimodule hs hA C).left (leftFactor _ (P.proj innerArc)) =
      (annulusBimodule hs hA C).left (rightFactor _ (P.proj outerArc)) := by
  rw [annulusBimodule_left_leftFactor, annulusBimodule_left_rightFactor, C.act_proj P,
    C.act_proj P]

variable {C}

/-- **Haag duality.** What commutes with the inner arc and with the gluing arcs is an element of
the outer arc. -/
theorem exists_left_eq_of_commute (hC : C.IsVacuum) (q : C.space →L[ℂ] C.space)
    (hq : ∀ y, q ∘L ((annulusBimodule hs hA C).right y).unop =
      ((annulusBimodule hs hA C).right y).unop ∘L q)
    (hq' : ∀ x, q ∘L (annulusBimodule hs hA C).left (leftFactor _ x) =
      (annulusBimodule hs hA C).left (leftFactor _ x) ∘L q) :
    ∃ x, (annulusBimodule hs hA C).left (rightFactor _ x) = q := by
  have hi := separated_innerArc_outerArc.left_length
  have ho := separated_innerArc_outerArc.right_length
  have hb := isBlack_gluingBlack.separated
  have hmem := (mem_rightCommutant_annulusBimodule hs hA C (by norm_num) (by norm_num) q).2
    (Bimodule.mem_rightCommutant.2 hq)
  have hB : q ∈ (C.algebra gluingBlack hb.right_length).commutant :=
    mem_commutant_iff.2 fun g hg =>
      mem_commutant_iff.1 hmem g (subset_generated _ (Or.inl hg))
  have hW : q ∈ (C.algebra gluingBlack.reverse hb.left_length).commutant :=
    mem_commutant_iff.2 fun g hg => mem_commutant_iff.1 hmem g <| subset_generated _ <| Or.inr <| by
      rw [C.algebra_translate hb.left_length (K := ⟨7 / 3, -1 / 3 + 4, by norm_num⟩) (by norm_num)
        (by norm_num [gluingBlack, Interval.reverse])
        (by norm_num [gluingBlack, Interval.reverse])]
      exact hg
  have hI : q ∈ (C.algebra innerArc hi).commutant := mem_commutant_iff.2 fun g hg => by
    obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 hg
    rw [← annulusBimodule_left_leftFactor hs hA C x]
    exact (hq' x).symm
  let J : Interval := ⟨-5 / 3, 5 / 3, by norm_num⟩
  let J' : Interval := ⟨-1 / 3, 5 / 3, by norm_num⟩
  have hJ : J.hi - J.lo < 4 := by norm_num [J]
  have hJ' : J'.hi - J'.lo < 4 := by norm_num [J']
  have hgen : ∀ {R R₁ R₂ : VonNeumannAlgebra C.space},
      R = generated ((R₁ : Set (C.space →L[ℂ] C.space)) ∪ R₂) →
      q ∈ R₁.commutant → q ∈ R₂.commutant → q ∈ R.commutant := by
    rintro R R₁ R₂ rfl h₁ h₂
    refine mem_commutant_generated_iff.2 fun g hg => ?_
    rcases hg with hg | hg
    exacts [⟨mem_commutant_iff.1 h₁ g hg, mem_commutant_iff.1 h₁ _ (star_mem hg)⟩,
      ⟨mem_commutant_iff.1 h₂ g hg, mem_commutant_iff.1 h₂ _ (star_mem hg)⟩]
  have hJ'q : q ∈ (C.algebra J' hJ').commutant := by
    refine hgen (C.algebra_eq_generated hA J' hJ' (m := 1 / 3) (by norm_num [J'])
      (by norm_num [J']) hi hb.right_length) hI hB
  have hJq : q ∈ (C.algebra J hJ).commutant := by
    refine hgen (C.algebra_eq_generated hA J hJ (m := -1 / 3) (by norm_num [J])
      (by norm_num [J]) (by norm_num [J, Interval.initial]) hJ') ?_ hJ'q
    convert hW using 3
    ext <;> norm_num [J, Interval.initial, gluingBlack, Interval.reverse]
  rw [hC.commutant_algebra hA hJ ho rfl (by norm_num [J, outerArc])] at hJq
  obtain ⟨x, hx⟩ := IsNormalMap.mem_range.1 hJq
  exact ⟨x, (annulusBimodule_left_rightFactor hs hA C x).trans hx⟩

/-- **A block is faithful.** A central element that acts as zero kills the block. -/
theorem mul_eq_zero_of_left_eq_zero (hC : C.IsVacuum) {P : CentralFamily A}
    (hirr : P.summand.IsIrreducible)
    {c : (spatialTensor (A.alg innerArc).alg (A.alg outerArc).alg).toStarSubalgebra}
    (hc : ∀ y, Commute y c) (h0 : (annulusBimodule hs hA C).left c = 0) :
    c * (leftFactor _ (P.proj innerArc) * rightFactor _ (P.proj outerArc)) = 0 := by
  set e := leftFactor (A.alg outerArc).alg (P.proj innerArc) *
    rightFactor (A.alg innerArc).alg (P.proj outerArc) with he
  have hcoe : (e : HilbertTensor (A.alg innerArc).space (A.alg outerArc).space →L[ℂ] _) =
      HilbertTensor.map (P.proj innerArc).1 (P.proj outerArc).1 :=
    (HilbertTensor.map_eq_mul _ _).symm
  obtain ⟨k, hk⟩ := exists_mul_map_eq_smul c.2
    (mem_commutant_iff.2 fun g hg => congrArg Subtype.val (hc ⟨g, hg⟩).eq)
    (P.isStarProjection_coe innerArc) (P.exists_mul_proj_eq_smul hirr innerArc)
    (P.exists_mul_proj_eq_smul hirr outerArc)
  have hce : c * e = k • e := Subtype.ext <| by
    show (c : HilbertTensor (A.alg innerArc).space (A.alg outerArc).space →L[ℂ] _) * e.1 = k • e.1
    rw [hcoe]
    exact hk
  by_cases hk0 : k = 0
  · rw [hce, hk0, zero_smul]
  have hp : (annulusBimodule hs hA C).left e = 0 := by
    have h := congrArg (annulusBimodule hs hA C).left hce
    rw [_root_.map_mul, h0, zero_mul, _root_.map_smul] at h
    exact (smul_eq_zero.1 h.symm).resolve_left hk0
  have hproj : C.projAct P = 0 := by
    rw [he, _root_.map_mul, annulusBimodule_left_leftFactor,
      annulusBimodule_left_rightFactor, C.act_proj P, C.act_proj P] at hp
    exact (C.isStarProjection_projAct P).isIdempotentElem.eq.symm.trans hp
  have hz : P.proj innerArc = 0 := by
    refine hC.act_injective hA innerArc separated_innerArc_outerArc.left_length ?_
    rw [C.act_proj P, hproj, _root_.map_zero]
  refine Subtype.ext ?_
  show (c : HilbertTensor (A.alg innerArc).space (A.alg outerArc).space →L[ℂ] _) * e.1 = 0
  rw [hcoe, hz]
  refine HilbertTensor.ext fun u v => ?_
  rw [mul_apply_eq_comp, HilbertTensor.map_tensorVector, zero_apply]
  show c.1 (tensorVector (0 : (A.alg innerArc).space) _) = 0
  simp [tensorVector, UniformSpace.Completion.coe_zero]

end IsCoevaluation

namespace IsEvaluation

variable {r : BicolouredNet T trivial} {s : BicolouredNet trivial T} (hr : IsEvaluation τ r)
  (hs : IsCoevaluation τ.swap s) (hA : A.IsConformal) {C : CircleRep A}

end IsEvaluation

end Net

end ConformalNet
