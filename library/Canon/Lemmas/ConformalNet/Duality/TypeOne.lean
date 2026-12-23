import Canon.ConformalNet.Adjunction
import Canon.Lemmas.ConformalNet.Duality.Centre
import Canon.Lemmas.ConformalNet.Dual.Constant
import Canon.Lemmas.ConformalNet.TensorUnit
import Canon.Lemmas.ConformalNet.TrivialEnds
import Canon.Lemmas.VonNeumann.ConnesFusion.TensorProduct
import Canon.Lemmas.VonNeumann.FiniteFactor.TracialForm
import Canon.Lemmas.VonNeumann.TensorFiniteCommutant
import Canon.Lemmas.VonNeumann.TransposeBimodule.Basic

/-!
# Adjunctions of defects between trivial nets

A fusion over the trivial net acts on the tensor product of two vacuum sectors, one defect on each
side. If it also has a nonzero dualisable sector from the identity, then it has a representation
with finite-dimensional commutant, and a defect of factors on one side must be of type I.

## Main results

* `ConformalNet.BicolouredNet.Fusion.exists_tensorRep`: the action on a tensor product.
* `ConformalNet.BicolouredNet.Adjunction.isTypeI`: a defect of factors with an adjoint and a
  dualisable unit is of type I.
* `ConformalNet.BicolouredNet.exists_constantDefect`: any algebra with a standard form is a defect
  between trivial nets.
-/

open VonNeumannAlgebra HilbertTensor

noncomputable section

namespace VonNeumannAlgebra.Bimodule

universe u

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}

/-- The left action of the conjugate bimodule has a finite-dimensional commutant when the right
action of the bimodule has one. -/
theorem finiteDimensional_commutant_conjugate (X : Bimodule M N) (j : X.space ≃ₗᵢ⋆[ℂ] X.space)
    (hj : ∀ v, j (j v) = v) [FiniteDimensional ℂ X.rightCommutant.toStarSubalgebra] :
    FiniteDimensional ℂ (IsNormalMap.range (X.conjugate j hj).left
      (X.conjugate j hj).left_normal).commutant.toStarSubalgebra := by
  let W := X.rightCommutant.toStarSubalgebra.toSubalgebra.toSubmodule
  have : FiniteDimensional ℂ W := ‹FiniteDimensional ℂ X.rightCommutant.toStarSubalgebra›
  let ℓ : (IsNormalMap.range (X.conjugate j hj).left
      (X.conjugate j hj).left_normal).commutant.toStarSubalgebra →ₗ[ℂ] (X.space →L[ℂ] X.space) :=
    { toFun := fun c => transpose j c.1
      map_add' := fun c c' => map_add (transpose j) c.1 c'.1
      map_smul' := fun a c => map_smul (transpose j) a c.1 }
  refine FiniteDimensional.of_injective (ℓ.codRestrict W fun c => ?_) fun c c' h => ?_
  · let a : X.space →L[ℂ] X.space := c.1
    refine mem_rightCommutant.2 fun y => ?_
    have h : a * transpose j (X.right y).unop = transpose j (X.right y).unop * a :=
      (mem_commutant_iff.1 c.2 _ ⟨y, rfl⟩).symm
    have h' := transpose_comm hj h
    rwa [transpose_transpose hj] at h'
  · let a : X.space →L[ℂ] X.space := c.1
    let a' : X.space →L[ℂ] X.space := c'.1
    have h1 : transpose j a = transpose j a' := congrArg Subtype.val h
    have h2 : a = a' := by rw [← transpose_transpose hj a, h1, transpose_transpose hj]
    exact Subtype.ext h2

end VonNeumannAlgebra.Bimodule

namespace ConformalNet

open BiInterval (standard isUpper_standard isUpper_leftPart isUpper_rightPart)

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- An algebra that an oriented bijection identifies with all operators on a Hilbert space is
isomorphic to them. -/
theorem IsOrientedHom.nonempty_starAlgEquiv {M N : VonNeumannAlgCat.{0}} {p : Prop}
    {φ : M.Elements →ₗ[ℂ] N.Elements} (hφ : IsOrientedHom p φ) (hb : Function.Bijective φ)
    {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (g : N.alg.toStarSubalgebra ≃⋆ₐ[ℂ] (X →L[ℂ] X)) :
    Nonempty (M.alg.toStarSubalgebra ≃⋆ₐ[ℂ] (X →L[ℂ] X)) := by
  by_cases hp : p
  · exact ⟨StarAlgEquiv.ofBijective (compHom g.toStarAlgHom φ hφ hp) (g.bijective.comp hb)⟩
  · obtain ⟨j, hj⟩ := exists_conjugation X
    refine ⟨StarAlgEquiv.ofBijective ((transposeHom hj).comp (opHom g.toStarAlgHom φ hφ hp))
      (Function.Bijective.comp (g := transpose j) ?_ (g.bijective.comp hb))⟩
    exact Function.bijective_iff_has_inverse.2
      ⟨transpose j, transpose_transpose hj, transpose_transpose hj⟩

/-- An oriented bijection from a factor has a factor as its target. -/
theorem IsOrientedHom.isFactor {M N : VonNeumannAlgCat.{0}} {p : Prop}
    {φ : M.Elements →ₗ[ℂ] N.Elements} (hφ : IsOrientedHom p φ) (hb : Function.Bijective φ)
    (hM : M.alg.IsFactor) : N.alg.IsFactor := by
  refine isFactor_iff_isFactorB.2 fun z hz hz' => ?_
  obtain ⟨w, hw⟩ := hb.2 ⟨z, hz⟩
  have hc : ∀ y, φ w * y = y * φ w := fun y => by
    rw [hw]
    exact Subtype.ext (mem_commutant_iff.1 hz' _ y.2).symm
  obtain ⟨c, hc⟩ := isFactor_iff_isFactorB.1 hM _ w.2 (mem_commutant_iff.2 fun x hx =>
    congrArg Subtype.val (hb.1 (by
      by_cases hp : p
      · rw [hφ.map_mul hp, hφ.map_mul hp, hc]
      · rw [hφ.map_mul_rev hp, hφ.map_mul_rev hp, hc]) : ⟨x, hx⟩ * w = w * ⟨x, hx⟩))
  have hz : φ w = c • 1 := by rw [(Subtype.ext hc : w = c • 1), map_smul, hφ.map_one]
  exact ⟨c, congrArg Subtype.val (hw.symm.trans hz)⟩

namespace BicolouredNet

/-- The factors among the algebras of a defect between trivial nets are of type I as soon as one of
the algebras is. -/
theorem IsDefect.isTypeI {D : BicolouredNet Net.trivial Net.trivial} (hD : D.IsDefect)
    {I J : BiInterval} (hI : (D.alg I).alg.IsFactor) (hJ : (D.alg J).alg.IsTypeI) :
    (D.alg I).alg.IsTypeI := by
  have hb : ∀ {I J : BiInterval} (f : BiInterval.Emb I J), Function.Bijective (D.map f) := fun f =>
    ⟨D.map_injective f, hD.surjective_map_of_trivial f⟩
  have hl : max I.lo J.lo < 0 := max_lt I.lo_neg J.lo_neg
  have hr : 0 < min I.hi J.hi := lt_min I.hi_pos J.hi_pos
  let K : BiInterval := ⟨⟨max I.lo J.lo, min I.hi J.hi, hl.trans hr⟩, hl, hr, I.positive⟩
  let f : BiInterval.Emb K I := BiInterval.Emb.incl (le_max_left _ _) (min_le_left _ _)
  let g : BiInterval.Emb K J := BiInterval.Emb.incl (le_max_right _ _) (min_le_right _ _)
  obtain ⟨-, X, _, _, _, ⟨θ⟩⟩ := hJ
  obtain ⟨κ⟩ := (D.map_oriented g).nonempty_starAlgEquiv (hb g) θ
  exact ⟨hI, X, _, _, _, ⟨(StarAlgEquiv.ofBijective
    ((D.map_oriented f).toNormalStarAlgHom rfl).toStarAlgHom (hb f)).symm.trans κ⟩⟩

/-- **A fusion over the trivial net acts on the tensor product of two vacuum sectors**, one defect
on each side. -/
theorem Fusion.exists_tensorRep {A B : Net} {D : BicolouredNet A Net.trivial}
    {E : BicolouredNet Net.trivial B} {F : BicolouredNet A B} (φ : Fusion D E F) :
    ∃ (H : Sector D D) (K : Sector E E) (σ : (F.alg standard).Elements →⋆ₐ[ℂ]
        (HilbertTensor K.space H.space →L[ℂ] HilbertTensor K.space H.space)),
      (H.IsVacuum ∧ K.IsVacuum) ∧ Function.Injective σ ∧ IsNormalMap (fun x => σ x) ∧
        (∀ x, σ (φ.left standard x) = rightAmp (H.upper _ isUpper_leftPart x)) ∧
          ∀ y, σ (φ.right standard y) = leftAmp (K.upper _ isUpper_rightPart y) := by
  obtain ⟨H, K, hH, hK, G, π, hπi, hπn, hπl, hπr⟩ := φ.realised
  have : Nontrivial (Net.trivial.alg gluingInterval).space := TensorUnit.nontrivial_scalarAlgebra
  obtain ⟨v, hv⟩ := IsScalar.exists_norm_eq_one G.std
  obtain ⟨e, he, -⟩ := IsScalar.exists_fusionEquiv TensorUnit.isScalar_scalarAlgebra G.product hv
  let e' : G.space ≃ₗᵢ[ℂ] HilbertTensor K.space H.space := e.trans (HilbertTensor.comm _ _)
  have he' : ∀ ξ η, e' (G.product.tmul ξ η) = tensorVector η (ξ.1 v) := fun ξ η =>
    (congrArg (HilbertTensor.comm _ _) (he ξ η)).trans (HilbertTensor.comm_tensorVector _ _)
  have key : ∀ {T T'}, T = e'.symm.conjStarAlgEquiv T' → e'.conjStarAlgEquiv T = T' := fun h => by
    subst h
    exact e'.conjStarAlgEquiv.apply_symm_apply _
  refine ⟨H, K, e'.conjStarAlgEquiv.toStarAlgHom.comp π, ⟨hH, hK⟩,
    (EquivLike.injective e'.conjStarAlgEquiv).comp hπi,
    (isNormalMap_conjRep (IsNormalMap.range π hπn) e').comp (IsNormalMap.toRange π hπn),
    fun x => key (G.actsOnFirst_unique (Sector.upper_comp_mem_boundedVectors G x) (hπl x) ?_),
    fun y => key (G.actsOnSecond_unique (hπr y) ?_)⟩
  · intro ξ ξ' η h
    refine e'.injective ((e'.apply_symm_apply _).trans ?_)
    refine ((congrArg (rightAmp _) (he' ξ η)).trans ?_).trans (he' ξ' η).symm
    refine (rightAmp_tensorVector _ _ _).trans (congrArg (tensorVector η) ?_)
    exact congrArg (fun T : G.std.space →L[ℂ] H.space => T v) h.symm
  · intro ξ η
    refine e'.injective ((e'.apply_symm_apply _).trans ?_)
    exact ((congrArg (leftAmp _) (he' ξ η)).trans (leftAmp_tensorVector _ _ _)).trans
      (he' ξ _).symm

variable {D E F : BicolouredNet Net.trivial Net.trivial}

/-- A dualisable sector from the identity to a fusion over the trivial net makes the factors of the
second defect factors of type I. -/
theorem Fusion.isTypeI (φ : Fusion D E F) {U : Sector (identity Net.trivial) F}
    (hU : U.IsDualizable) [Nontrivial U.space] (hE : (E.alg standard.rightPart).alg.IsFactor) :
    (E.alg standard.rightPart).alg.IsTypeI := by
  obtain ⟨H, K, σ, ⟨-, hK⟩, hσi, hσn, hσl, hσr⟩ := φ.exists_tensorRep
  obtain ⟨j, hj⟩ := exists_conjugation U.space
  have := hU.finiteDimensional_rightCommutant
  have := U.toBimodule.finiteDimensional_commutant_conjugate j hj
  have : Nontrivial (U.toBimodule.conjugate j hj).space := ‹Nontrivial U.space›
  refine hE.isTypeI_of_finiteDimensional_commutant (φ.right standard) (K.upper _ isUpper_rightPart)
    (K.upper_normal _ _) (fun x y h => E.map_injective _ (hK.left_injective
      ((K.upper_incl isUpper_rightPart isUpper_standard
        (by norm_num [standard, BiInterval.rightPart]) le_rfl x).trans
        (h.trans (K.upper_incl isUpper_rightPart isUpper_standard _ _ y).symm))))
    σ hσn hσi hσr (fun z => ?_) (U.toBimodule.conjugate j hj).left
    (U.toBimodule.conjugate j hj).left_normal
  refine ⟨IsNormalMap.range (H.upper _ isUpper_leftPart) (H.upper_normal _ _),
    IsNormalMap.apply_mem_of_generators ((φ.generate standard).2 (subset_generated _)) σ hσn _ ?_ z⟩
  rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
  · exact ⟨φ.left standard x, rfl, (hσl x).symm ▸ rightAmp_mem_spatialTensor ⟨x, rfl⟩⟩
  · exact ⟨φ.right standard y, rfl, (hσr y).symm ▸ leftAmp_mem_spatialTensor ⟨y, rfl⟩⟩

/-- **The factors of a defect between trivial nets that has an adjoint and a dualisable unit are of
type I.** -/
theorem Adjunction.isTypeI (a : Adjunction D E) (hD : D.IsDefect) (ha : a.unit.IsDualizable)
    (hf : ∀ I, (D.alg I).alg.IsFactor) (I : BiInterval) : (D.alg I).alg.IsTypeI := by
  refine hD.isTypeI (J := standard.rightPart) (hf I) ?_
  rcases subsingleton_or_nontrivial a.unit.space with h | h
  · have h1 : (1 : (D.alg standard.rightPart).Elements) = 0 :=
      a.unit_right_ne_zero hD (fun y => Commute.one_left y)
        (ContinuousLinearMap.ext fun v => Subsingleton.elim (α := a.unit.space) _ _)
    have := subsingleton_of_zero_eq_one (congrArg Subtype.val h1.symm)
    exact ⟨hf _, _, _, _, _, ⟨StarAlgEquiv.ofBijective
      (D.alg standard.rightPart).alg.toStarSubalgebra.subtype
      ⟨Subtype.val_injective, fun x => ⟨0, Subsingleton.elim _ _⟩⟩⟩⟩
  · exact a.fusionGF.isTypeI ha (hf _)

/-- **An algebra with a standard form is a constant defect between trivial nets.** -/
theorem exists_constantDefect (M : VonNeumannAlgCat.{0}) (S : StandardForm M.alg) :
    ∃ (D : BicolouredNet Net.trivial Net.trivial) (θ : ∀ I, M.Elements →ₗ[ℂ] (D.alg I).Elements),
      D.IsDefect ∧ ∀ I, IsOrientedHom (I.positive = true) (θ I) ∧ Function.Bijective (θ I) := by
  obtain ⟨D, θ, θ', hθ, hθ', h₁, h₂, hmap⟩ := exists_constant M
  have hb : ∀ I, Function.Bijective (θ' I) := fun I => Function.bijective_iff_has_inverse.2
    ⟨θ I, h₂ I, h₁ I⟩
  refine ⟨D, θ, isDefect_of_surjective (fun I hI => S.pullback ((hθ' I).toNormalStarAlgHom hI)
    (hb I)) fun {I J} f y => ⟨θ I (θ' J y), (hmap f _).trans (h₂ J y)⟩,
    fun I => ⟨hθ I, Function.bijective_iff_has_inverse.2 ⟨θ' I, h₁ I, h₂ I⟩⟩⟩

end BicolouredNet

end ConformalNet
