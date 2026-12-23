import Canon.Lemmas.Export.Invariant.KinkField
import Canon.Lemmas.Export.Invariant.WeylCrossing
import Canon.Lemmas.Tilting.General.WeylWeights

/-!
# The two kinks of a Weyl module at every value of a weight-lattice root

The partial traces against `K_{2ρ}` of the crossing of a Weyl module and of its inverse are
multiplication by `s` to the power of plus and minus `L * (x, x + 2ρ)`. This holds over `ℤ[T, T⁻¹]`
because it does over `ℚ(X)`, and passes to every ring.

## Main results

* `Export.IsBaseChangeAlong.partialTraceRight`, `Export.IsBaseChangeAlong.of_inverse`: partial
  traces and inverses of base changes.
* `Export.exists_kinks_weylCrossing_laurent`: the two kinks of a Weyl module.
-/

noncomputable section

open TensorProduct Module QuantumGroup QuantumGroup.RestrictedUq

namespace Export

section Calculus

variable {B₀ B : Type*} [CommRing B₀] [CommRing B] {φ : B₀ →+* B} {ι κ : Type*} [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ] {V₀ V W₀ W : Type*} [AddCommGroup V₀] [Module B₀ V₀]
  [AddCommGroup V] [Module B V] [AddCommGroup W₀] [Module B₀ W₀] [AddCommGroup W] [Module B W]
  {b₀ : Basis ι B₀ V₀} {b : Basis ι B V} {c₀ : Basis κ B₀ W₀} {c : Basis κ B W}

/-- The partial trace commutes with base change. -/
theorem IsBaseChangeAlong.partialTraceRight [Module.Free B₀ V₀] [Module.Finite B₀ V₀]
    [Module.Free B₀ W₀] [Module.Finite B₀ W₀] [Module.Free B V] [Module.Finite B V]
    [Module.Free B W] [Module.Finite B W] {X₀ : Module.End B₀ (V₀ ⊗[B₀] W₀)}
    {X : Module.End B (V ⊗[B] W)}
    (h : LinearMap.IsBaseChangeAlong φ (b₀.tensorProduct c₀) (b₀.tensorProduct c₀)
      (b.tensorProduct c) (b.tensorProduct c) X₀ X) :
    LinearMap.IsBaseChangeAlong φ b₀ b₀ b b (YangBaxter.partialTraceRight B₀ V₀ W₀ X₀)
      (YangBaxter.partialTraceRight B V W X) := by
  unfold LinearMap.IsBaseChangeAlong at *
  ext i i'
  rw [Matrix.map_apply, YangBaxter.toMatrix_partialTraceRight b c,
    YangBaxter.toMatrix_partialTraceRight b₀ c₀, map_sum]
  exact Finset.sum_congr rfl fun j _ => congrFun (congrFun h (i, j)) (i', j)

omit [DecidableEq κ] in
/-- A scalar multiple of the identity is a base change of one. -/
theorem IsBaseChangeAlong.smul_one (a : B₀) :
    LinearMap.IsBaseChangeAlong φ b₀ b₀ b b (a • (1 : Module.End B₀ V₀))
      (φ a • (1 : Module.End B V)) := by
  unfold LinearMap.IsBaseChangeAlong
  rw [map_smul, map_smul, show LinearMap.toMatrix b b (1 : Module.End B V) = 1 from
    LinearMap.toMatrix_id b, show LinearMap.toMatrix b₀ b₀ (1 : Module.End B₀ V₀) = 1 from
    LinearMap.toMatrix_id b₀]
  ext i j
  by_cases hij : i = j <;> simp [hij]

omit [DecidableEq κ] in
/-- An inverse is a base change of the inverse. -/
theorem IsBaseChangeAlong.of_inverse {f₀ g₀ : Module.End B₀ V₀} {f g : Module.End B V}
    (hf : LinearMap.IsBaseChangeAlong φ b₀ b₀ b b f₀ f) (h₀ : f₀ * g₀ = 1) (h : g * f = 1) :
    LinearMap.IsBaseChangeAlong φ b₀ b₀ b b g₀ g := by
  let g' := (LinearMap.toMatrixAlgEquiv b).symm ((LinearMap.toMatrixAlgEquiv b₀ g₀).map φ)
  have hg' : LinearMap.IsBaseChangeAlong φ b₀ b₀ b b g₀ g' :=
    (LinearMap.toMatrixAlgEquiv b).apply_symm_apply _
  have hfg : f * g' = 1 := (hf.comp hg').eq (by
    rw [← Module.End.mul_eq_comp, h₀]
    exact LinearMap.isBaseChangeAlong_id φ b₀ b)
  rwa [left_inv_eq_right_inv h hfg]

end Calculus

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The exponent `L * (x, x + 2ρ)` of the twist. -/
def twistExponent (C : CartanDatum I) (x : I → ℤ) : ℤ :=
  rootExponent C x x + 2 * rootExponent C x C.rho

/-- The two roots in `ℚ(X)` give the same twist. -/
theorem genericRoot_zpow_twistExponent (hC : C.IsFiniteType) (x : I → ℤ) :
    genericRoot C ^ twistExponent C x =
      genericIndexRoot C ^ (C.scaledWeightForm x x + 2 * C.scaledWeightForm x C.rho) := by
  rw [twistExponent, zpow_add, zpow_add, genericRoot_zpow_rootExponent hC, mul_comm (2 : ℤ),
    mul_comm (2 : ℤ) (C.scaledWeightForm x C.rho), zpow_mul, zpow_mul,
    genericRoot_zpow_rootExponent hC]

/-- **The kinks of a Weyl module over `ℤ[T, T⁻¹]`.** -/
theorem exists_kinks_weylCrossing_laurent (hC : C.IsFiniteType) (x : I → ℤ) {ι : Type*} [Fintype ι]
    [DecidableEq ι]
    (b : Basis ι (laurentSubalgebra ℤ ℚ) (Tilting.WeylModule.IntegralForm C x))
    {w : List I} (hw : C.IsLongestWord w)
    [Module.Free (LaurentPolynomial ℤ) (∀ _ : Unit, Tilting.WeylModule C (LaurentPolynomial ℤ)
      (rootUnit ^ C.formDenominator) x)]
    [Module.Finite (LaurentPolynomial ℤ) (∀ _ : Unit, Tilting.WeylModule C (LaurentPolynomial ℤ)
      (rootUnit ^ C.formDenominator) x)] :
    ∃ d, weylCrossing C (fun _ : Unit => x) _ (rootUnit ^ C.formDenominator) rootUnit w * d = 1 ∧
      d * weylCrossing C (fun _ : Unit => x) _ (rootUnit ^ C.formDenominator) rootUnit w = 1 ∧
      YangBaxter.partialTraceRight (LaurentPolynomial ℤ) _ _
          (weylCrossing C (fun _ : Unit => x) _ (rootUnit ^ C.formDenominator) rootUnit w ∘ₗ
            LinearMap.lTensor _ (weylAction C (fun _ : Unit => x) _ (rootUnit ^ C.formDenominator)
              (K (RootDatum.rootLattice C) _ (rootUnit ^ C.formDenominator) C.twoRho))) =
        ((rootUnit ^ twistExponent C x : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) • 1 ∧
      YangBaxter.partialTraceRight (LaurentPolynomial ℤ) _ _
          (d ∘ₗ LinearMap.lTensor _ (weylAction C (fun _ : Unit => x) _
            (rootUnit ^ C.formDenominator)
              (K (RootDatum.rootLattice C) _ (rootUnit ^ C.formDenominator) C.twoRho))) =
        ((rootUnit ^ (-twistExponent C x) : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) • 1 := by
  classical
  let g : Unit → I → ℤ := fun _ => x
  let bb : ∀ j : Unit, Basis ι (laurentSubalgebra ℤ ℚ) (Tilting.WeylModule.IntegralForm C (g j)) :=
    fun _ => b
  let ζ₀ := (rootUnit : (LaurentPolynomial ℤ)ˣ) ^ C.formDenominator
  let φ := rootEval (genericRoot C)
  let q := genericIndexRoot C ^ C.index
  have hinj : Function.Injective φ := rootEval_genericRoot_injective hC
  have hζ : Units.map (φ : LaurentPolynomial ℤ →* RatFunc ℚ) ζ₀ = q := by
    rw [map_pow, map_rootUnit, ← genericIndexRoot_zpow_index]
  let eq := Fintype.equivFin (Σ _ : Unit, ι)
  let b₀ := (piBasis (LaurentPolynomial ℤ) ζ₀ g bb).reindex eq
  let bK := (piBasis (RatFunc ℚ) q g bb).reindex eq
  let e := bK.equivFun
  let ρ₀ := weylAction C g (LaurentPolynomial ℤ) ζ₀
  let ρK := weylAction C g (RatFunc ℚ) q
  let ρ := (e.conjAlgEquiv (RatFunc ℚ)).toAlgHom.comp ρK
  have he : Hopf.IsRepHom ρK ρ e.toLinearMap := fun a => LinearMap.ext fun v => by
    show e (ρK a v) = e (ρK a (e.symm (e v)))
    rw [e.symm_apply_apply]
  have he' : Hopf.IsRepHom ρ ρK e.symm.toLinearMap := fun a => LinearMap.ext fun v =>
    e.symm_apply_apply (ρK a (e.symm v))
  have hρ : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      LinearMap.toMatrixAlgEquiv (Pi.basisFun (RatFunc ℚ) _) (ρ (ofLusztigForm _ _ q u)) =
        (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (ofLusztigForm _ _ ζ₀ u))).map φ := by
    intro u
    have hb : bK.map e = Pi.basisFun (RatFunc ℚ) _ := Basis.eq_of_apply_eq fun i => by
      funext j
      rw [Basis.map_apply, Basis.equivFun_self, Pi.basisFun_apply, Pi.single_apply]
      exact ite_congr (propext eq_comm) (fun _ => rfl) fun _ => rfl
    rw [← hb, toMatrixAlgEquiv_map bK e (he _), toMatrixAlgEquiv_reindex, toMatrixAlgEquiv_reindex,
      toMatrixAlgEquiv_weylAction bb φ hζ]
    rfl
  have hρ₀ : IsTypeOne ρ₀ := isTypeOne_weylAction _ _
  have hρ₁ : IsTypeOne ρ := isTypeOne_of_baseChange hζ hρ hρ₀
  obtain ⟨⟨N, hN⟩, hf⟩ := exists_bound_weylAction bb hC
  have hc : LinearMap.IsBaseChangeAlong φ (b₀.tensorProduct b₀) (b₀.tensorProduct b₀)
      ((Pi.basisFun (RatFunc ℚ) _).tensorProduct (Pi.basisFun (RatFunc ℚ) _))
      ((Pi.basisFun (RatFunc ℚ) _).tensorProduct (Pi.basisFun (RatFunc ℚ) _))
      (weylCrossing C g _ ζ₀ rootUnit w) (braiding C (genericIndexRoot C) ρ ρ w) := by
    rw [← crossingMap_eq_braiding (genericIndexRoot C) ρ ρ hw, weylCrossing]
    refine isBaseChangeAlong_crossingMap hζ hρ hρ hρ₀ hρ₀ hN hN hf hf (fun y z => ?_)
      (fun i => by rw [map_pow, hζ]) w
    rw [map_val_zpow, map_rootUnit, genericRoot_zpow_rootExponent hC]
  -- the generator of maximal weight
  have hv₀ : e (fun _ : Unit => Tilting.WeylModule.highestWeightVector C (RatFunc ℚ) q x) ∈
      weightSpace ρ x := by
    refine map_weightSpace_le he x ⟨_, ?_, rfl⟩
    intro i
    refine ⟨funext fun _ => ?_, fun t => funext fun _ => ?_⟩
    · exact (Tilting.WeylModule.highestWeightVector_mem_weightSpace C (RatFunc ℚ) q x i).1
    · exact (Tilting.WeylModule.highestWeightVector_mem_weightSpace C (RatFunc ℚ) q x i).2 t
  have hgen : ∀ v, ∃ a, ρ a
      (e (fun _ : Unit => Tilting.WeylModule.highestWeightVector C (RatFunc ℚ) q x)) = v := by
    intro v
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1
      ((Tilting.WeylModule.span_highestWeightVector C (RatFunc ℚ) q x).ge
        (Submodule.mem_top (x := e.symm v ())))
    refine ⟨a, ?_⟩
    refine (LinearMap.congr_fun (he a) _).symm.trans (e.eq_symm_apply.1 ?_)
    exact funext fun _ => ha
  have hmax : ∀ y : I → ℤ, weightSpace ρ y ≠ ⊥ →
      y - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → y = x := by
    intro y hy hyx
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hy
    have hv' := map_weightSpace_le he' y ⟨v, hv, rfl⟩
    have hne : weightSpace (Tilting.WeylModule.action C (RatFunc ℚ) q x) y ≠ ⊥ := by
      intro hbot
      have h : e.symm v () ∈ weightSpace (Tilting.WeylModule.action C (RatFunc ℚ) q x) y :=
        fun i => ⟨congrFun (hv' i).1 (), fun t => congrFun ((hv' i).2 t) ()⟩
      rw [hbot, Submodule.mem_bot] at h
      exact hv0 (e.symm.map_eq_zero_iff.1 (funext fun _ => h))
    have h := hC.eq_zero_of_mem_closure_of_neg_mem hyx
      (by rw [neg_sub]; exact Tilting.WeylModule.sub_mem_closure_of_weightSpace_ne_bot C q hne)
    exact sub_eq_zero.1 h
  have hu : IsUnit (weylCrossing C g _ ζ₀ rootUnit w) :=
    (Module.End.isUnit_iff _).2 (bijective_weylCrossing bb hC rfl w)
  refine ⟨hu.unit⁻¹.val, hu.mul_val_inv, hu.val_inv_mul, ?_⟩
  let d := (LinearMap.toMatrixAlgEquiv
    ((Pi.basisFun (RatFunc ℚ) (Fin (Fintype.card (Σ _ : Unit, ι)))).tensorProduct
      (Pi.basisFun (RatFunc ℚ) _))).symm
    ((LinearMap.toMatrixAlgEquiv (b₀.tensorProduct b₀) (hu.unit⁻¹).val).map φ)
  have hd : LinearMap.IsBaseChangeAlong φ (b₀.tensorProduct b₀) (b₀.tensorProduct b₀)
      ((Pi.basisFun (RatFunc ℚ) _).tensorProduct (Pi.basisFun (RatFunc ℚ) _))
      ((Pi.basisFun (RatFunc ℚ) _).tensorProduct (Pi.basisFun (RatFunc ℚ) _))
      (hu.unit⁻¹).val d :=
    (LinearMap.toMatrixAlgEquiv _).apply_symm_apply _
  have hdc : d ∘ₗ braiding C (genericIndexRoot C) ρ ρ w = LinearMap.id :=
    (hd.comp hc).eq (by
      rw [← Module.End.mul_eq_comp, hu.val_inv_mul]
      exact LinearMap.isBaseChangeAlong_id φ _ _)
  obtain ⟨hpos, hneg⟩ := exists_kinks_of_cyclic C (genericIndexRoot C) hC ρ hρ₁ hv₀ hgen hmax hw d
    hdc
  have hK : LinearMap.IsBaseChangeAlong φ b₀ b₀ (Pi.basisFun (RatFunc ℚ) _)
      (Pi.basisFun (RatFunc ℚ) _) (ρ₀ (K (RootDatum.rootLattice C) _ ζ₀ C.twoRho))
      (ρ (K (RootDatum.rootLattice C) _ q C.twoRho)) :=
    hρ ⟨_, Algebra.subset_adjoin (Or.inr ⟨C.twoRho, rfl⟩)⟩
  have hK' := (LinearMap.isBaseChangeAlong_id φ b₀ (Pi.basisFun (RatFunc ℚ)
    (Fin (Fintype.card (Σ _ : Unit, ι))))).tensorMap hK
  constructor
  · refine (IsBaseChangeAlong.partialTraceRight (hc.comp hK')).eq_of_injective hinj ?_
    rw [show TensorProduct.map LinearMap.id _ = LinearMap.lTensor _ _ from rfl, hpos,
      ← genericRoot_zpow_twistExponent hC, ← map_rootUnit (genericRoot C), ← map_val_zpow]
    exact IsBaseChangeAlong.smul_one _
  · refine (IsBaseChangeAlong.partialTraceRight (hd.comp hK')).eq_of_injective hinj ?_
    rw [show TensorProduct.map LinearMap.id _ = LinearMap.lTensor _ _ from rfl, hneg,
      zpow_neg (genericIndexRoot C), ← genericRoot_zpow_twistExponent hC,
      ← map_rootUnit (genericRoot C), ← zpow_neg (Units.map _ rootUnit), ← map_val_zpow]
    exact IsBaseChangeAlong.smul_one _

end Export
