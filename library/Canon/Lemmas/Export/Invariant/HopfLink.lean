import Canon.Lemmas.Export.Invariant.ColouredQuantumTrace
import Canon.Lemmas.Export.Invariant.PairingExponent
import Canon.Lemmas.RootSystem.WeylDimensionFormula
import Canon.Lemmas.Tilting.Character.Weyl
import Canon.Lemmas.Tilting.Character.WeylModuleTrace
import Canon.Lemmas.Tilting.Linkage.CentralMaximal
import Canon.Lemmas.Tilting.Modular.CharacterAt
import Canon.Lemmas.Verlinde.RankOneCharacter

/-!
# The coloured invariant of the Hopf link

Let `C` be a Cartan datum of finite type.  A strand coloured by the Weyl module of highest weight
`x` that runs once around a strand of the colour `y` multiplies the quantum trace by the value of
the character of `x` at `y + ρ`, that is by the sum of the powers `s ^ (2 L (ν, y + ρ))` over the
weights `ν` of the Weyl module, with multiplicities.  Over the field of rational functions this is
the action of a central element on a highest weight vector; the values over any ring follow by base
change.  So the Hopf link with two colours has the value that Weyl's character formula gives, a
quotient of two alternating sums over the Weyl group.

## Main definitions

* `Export.characterValue`: the value of a Weyl character at a weight.
* `Export.alternantValue`: the value of a Weyl alternant at a weight.

## Main results

* `Export.isBraidQuantumTrace_one_strand`: one strand has the quantum dimension of its colour.
* `Export.IsBraidQuantumTrace.split`: a further strand away from the others.
* `Export.IsBraidQuantumTrace.ring`: a further strand around the last one.
* `Export.isColouredBraidInvariant_unlink`: the unlink with two colours.
* `Export.isColouredBraidInvariant_hopf`: the Hopf link with two colours.
* `Export.alternantValue_mul_hopf`: its value as a quotient of alternating sums.
* `Export.characterValue_rho_mul_qWeylProduct`: Weyl's formula for the quantum dimension.
* `Export.isColouredBraidInvariant_hopf_typeA_one`: in type `A₁` the colours `m` and `n` give the
  quantum integer of `(m + 1) (n + 1)`.
* `Export.isColouredBraidInvariant_hopf_typeA_two`: the vector modules in type `A₂`.
-/

noncomputable section

open TensorProduct Module QuantumGroup QuantumGroup.RestrictedUq YangBaxter

universe u

namespace Export

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

section Field

variable {F : Type u} [Field F] [Algebra ℚ F] (s : Fˣ)

/-- A ring coloured by one Weyl module around a strand coloured by another acts on it as a
scalar. -/
theorem partialTraceRight_doubleBraiding (hC : C.IsFiniteType) {w : List I}
    (hw : C.IsLongestWord w) {x y : I → ℤ} (hx : C.IsDominant x) (hy : C.IsDominant y) :
    partialTraceRight F _ _ (Tilting.doubleBraiding C s w (Tilting.weylObj C s hC hy)
        (Tilting.weylObj C s hC hx) ∘ₗ LinearMap.lTensor _ ((Tilting.weylObj C s hC hx).ρ
          (K (RootDatum.rootLattice C) F (s ^ C.index) C.twoRho))) =
      (∑ᶠ ν : I → ℤ, ((C.weylCharacter x).coeff ν : F) *
        ((s ^ (2 * C.scaledWeightForm ν (y + C.rho)) : Fˣ) : F)) • 1 := by
  classical
  set W := Tilting.weylObj C s hC hx with hW
  set M := Tilting.weylObj C s hC hy with hM
  have hW₁ : IsTypeOne W.ρ := Tilting.isTypeOne_weylObj C s hC hx
  have hM₁ : IsTypeOne M.ρ := Tilting.isTypeOne_weylObj C s hC hy
  have h : partialTraceRight F _ _ (Tilting.doubleBraiding C s w M W ∘ₗ LinearMap.lTensor _
      (W.ρ (K (RootDatum.rootLattice C) F (s ^ C.index) C.twoRho))) =
      (Tilting.centralOperator C s hC w W M).1 := by
    refine LinearMap.ext fun m => ?_
    let b := Module.finBasis F W.V
    rw [Tilting.centralOperator_apply C s hC hw hW₁ hM₁ b,
      ← Module.End.mul_eq_comp, ← partialTraceRight_lTensor_mul_comm,
      partialTraceRight_apply_eq_sum b]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Module.End.mul_apply, ← LinearMap.comp_apply (LinearMap.lTensor _ _)
      (LinearMap.lTensor _ _), ← LinearMap.lTensor_comp]
    rfl
  have hmax : ∀ z : I → ℤ, weightSpace M.ρ z ≠ ⊥ →
      z - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → z = y := by
    intro z hz hzy
    have hne : weightSpace (Tilting.WeylModule.action C F (s ^ C.index) y) z ≠ ⊥ := fun hbot =>
      hz (by rw [hM, ← Tilting.map_weightSpace_weylObjEquiv, hbot, Submodule.map_bot])
    exact sub_eq_zero.1 (hC.eq_zero_of_mem_closure_of_neg_mem hzy
      (by rw [neg_sub]; exact Tilting.WeylModule.sub_mem_closure_of_weightSpace_ne_bot C _ hne))
  have hv := map_weightSpace_le (Tilting.isRepHom_weylObjEquiv C s hC hy) y
    ⟨_, Tilting.WeylModule.highestWeightVector_mem_weightSpace C F (s ^ C.index) y, rfl⟩
  have hval := Tilting.centralOperator_apply_of_maximal C s hC hw hW₁ hM₁ hv hmax
  have hfin := Tilting.finite_weylModule C hC (s ^ C.index) hx
  have hdim (ν : I → ℤ) :
      (finrank F (weightSpace W.ρ ν) : F) = ((C.weylCharacter x).coeff ν : F) := by
    rw [hW, Tilting.finrank_weightSpace_weylObj,
      ← Tilting.character_weylModule C (s ^ C.index) hC hx, RestrictedUq.coeff_character,
      Int.cast_natCast]
  simp only [hdim] at hval
  rw [h]
  refine LinearMap.ext fun m => ?_
  obtain ⟨m, rfl⟩ := (Tilting.weylObjEquiv C s hC hy).surjective m
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1
    ((Tilting.WeylModule.span_highestWeightVector C F (s ^ C.index) y).ge
      (Submodule.mem_top (x := m)))
  rw [show Tilting.weylObjEquiv C s hC hy (a • _) = M.ρ a (Tilting.weylObjEquiv C s hC hy _) from
    LinearMap.congr_fun (Tilting.isRepHom_weylObjEquiv C s hC hy a) _]
  refine (LinearMap.congr_fun ((Tilting.centralOperator C s hC w W M).2 a) _).trans ?_
  exact (congrArg (M.ρ a) hval).trans (map_smul _ _ _)

/-- A ring of colour `j'` around a strand of colour `j`, in the product of the Weyl modules. -/
theorem partialTraceRight_braiding_comp_braiding {J : Type*} [Fintype J] [DecidableEq J]
    {g : J → I → ℤ} (hC : C.IsFiniteType) {w : List I} (hw : C.IsLongestWord w)
    (hg : ∀ j, C.IsDominant (g j)) (j j' : J)
    [Module.Finite F (∀ j, Tilting.WeylModule C F (s ^ C.index) (g j))] :
    partialTraceRight F _ _ ((braiding C s (weylAction C g F (s ^ C.index))
          (weylAction C g F (s ^ C.index)) w ∘ₗ braiding C s (weylAction C g F (s ^ C.index))
          (weylAction C g F (s ^ C.index)) w) ∘ₗ
        LinearMap.lTensor _ (weylPivot C g F (s ^ C.index) j')) * weylPivot C g F (s ^ C.index) j =
      (∑ᶠ ν : I → ℤ, ((C.weylCharacter (g j')).coeff ν : F) *
        ((s ^ (2 * C.scaledWeightForm ν (g j + C.rho)) : Fˣ) : F)) •
          weylPivot C g F (s ^ C.index) j := by
  let M (i : J) := Tilting.weylObj C s hC (hg i)
  let e (i : J) := Tilting.weylObjEquiv C s hC (hg i)
  let f (i : J) : (M i).V →ₗ[F] ∀ j, Tilting.WeylModule C F (s ^ C.index) (g j) :=
    LinearMap.single F _ i ∘ₗ (e i).symm.toLinearMap
  let h (i : J) : (∀ j, Tilting.WeylModule C F (s ^ C.index) (g j)) →ₗ[F] (M i).V :=
    (e i).toLinearMap ∘ₗ LinearMap.proj i
  have hhf (i : J) : h i ∘ₗ f i = LinearMap.id := LinearMap.ext fun v => by simp [f, h]
  have hf (i : J) : Hopf.IsRepHom (M i).ρ (weylAction C g F (s ^ C.index)) (f i) := by
    intro a
    refine LinearMap.ext fun v => funext fun l => ?_
    obtain ⟨v, rfl⟩ := (e i).surjective v
    have he : (M i).ρ a (e i v) = e i (Tilting.WeylModule.action C F (s ^ C.index) (g i) a v) :=
      (LinearMap.congr_fun (Tilting.isRepHom_weylObjEquiv C s hC (hg i) a) v).symm
    simp only [f, LinearMap.comp_apply, he, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.single_apply, weylAction, piAction_apply]
    obtain rfl | hl := eq_or_ne l i
    · simp
    · simp [hl]
  have hM (i : J) : IsTypeOne (M i).ρ := Tilting.isTypeOne_weylObj C s hC (hg i)
  have hP : IsTypeOne (weylAction C g F (s ^ C.index)) := isTypeOne_weylAction F _
  have hpivot (i : J) : weylPivot C g F (s ^ C.index) i =
      f i ∘ₗ (M i).ρ (K (RootDatum.rootLattice C) F (s ^ C.index) C.twoRho) ∘ₗ h i := by
    refine LinearMap.ext fun v => ?_
    have he : (M i).ρ (K (RootDatum.rootLattice C) F (s ^ C.index) C.twoRho) (e i (v i)) =
        e i (Tilting.WeylModule.action C F (s ^ C.index) (g i)
          (K (RootDatum.rootLattice C) F (s ^ C.index) C.twoRho) (v i)) :=
      (LinearMap.congr_fun (Tilting.isRepHom_weylObjEquiv C s hC (hg i) _) (v i)).symm
    simp [f, h, he, weylPivot]
  rw [hpivot, hpivot]
  refine partialTraceRight_retract (hhf j) (hhf j') ?_ _ _
    (partialTraceRight_doubleBraiding C s hC hw (hg j') (hg j))
  rw [Tilting.doubleBraiding, LinearMap.comp_assoc,
    braiding_naturality C s (hM j) (hM j') hP hP w (hf j) (hf j'), ← LinearMap.comp_assoc,
    braiding_naturality C s (hM j') (hM j) hP hP w (hf j') (hf j), LinearMap.comp_assoc]

end Field

section Ring

variable {B B' : Type*} [CommRing B] [CommRing B']

/-- The value at the point `ν ↦ s ^ (2 L (ν, y))` of the Weyl character of `x`. -/
def characterValue (s : Bˣ) (x y : I → ℤ) : B :=
  (C.weylCharacter x).coeff.sum fun ν m => (m : B) * ((s ^ (2 * pairingExponent C ν y) : Bˣ) : B)

theorem characterValue_eq_finsum (s : Bˣ) (x y : I → ℤ) : characterValue C s x y =
    ∑ᶠ ν : I → ℤ, ((C.weylCharacter x).coeff ν : B) *
      ((s ^ (2 * pairingExponent C ν y) : Bˣ) : B) :=
  (finsum_eq_sum_of_support_subset (s := (C.weylCharacter x).coeff.support) _ fun ν hν =>
    Finsupp.mem_support_iff.2 fun h => hν (by simp [h])).symm

theorem map_characterValue (φ : B →+* B') (s : Bˣ) (x y : I → ℤ) :
    φ (characterValue C s x y) = characterValue C (Units.map (φ : B →* B') s) x y := by
  rw [characterValue, map_finsuppSum, characterValue]
  exact Finsupp.sum_congr fun ν _ => by rw [map_mul, map_intCast, map_val_zpow]

/-- The value at the point `ν ↦ s ^ (2 L (ν, y))` of the Weyl alternant of `x`. -/
def alternantValue (s : Bˣ) (x y : I → ℤ) : B :=
  ∑ᶠ w : C.weylGroup, ((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : B) *
    ((s ^ (2 * pairingExponent C ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) x) y) : Bˣ) : B)

variable {C}

theorem genericRoot_zpow_pairingExponent (hC : C.IsFiniteType) (x y : I → ℤ) :
    genericRoot C ^ pairingExponent C x y = genericIndexRoot C ^ C.scaledWeightForm x y :=
  genericRoot_zpow_rootExponent hC x y

/-- Weyl's character formula at a point. -/
theorem alternantValue_rho_mul_characterValue (hC : C.IsFiniteType) (s : Bˣ) (x y : I → ℤ) :
    alternantValue C s C.rho y * characterValue C s x y = alternantValue C s (x + C.rho) y := by
  have := hC.finite_weylGroup
  let f : (I → ℤ) →+ ℤ := AddMonoidHom.mk' (fun ν => 2 * pairingExponent C ν y) fun ν ν' => by
    rw [pairingExponent_add_left hC, mul_add]
  let E : AddMonoidAlgebra ℤ (I → ℤ) →ₐ[ℤ] B := AddMonoidAlgebra.lift ℤ B (I → ℤ)
    ((Units.coeHom B).comp ((zpowersHom Bˣ s).comp (AddMonoidHom.toMultiplicative f)))
  have hE (ν : I → ℤ) (m : ℤ) : E (.single ν m) =
      (m : B) * ((s ^ (2 * pairingExponent C ν y) : Bˣ) : B) := by
    rw [AddMonoidAlgebra.lift_single, zsmul_eq_mul]
    rfl
  have hA (x : I → ℤ) : E (C.weylAlternant x) = alternantValue C s x y := by
    rw [CartanDatum.weylAlternant, map_finsum E (Set.toFinite _), alternantValue]
    exact finsum_congr fun w => hE _ _
  have hχ : E (C.weylCharacter x) = characterValue C s x y := by
    rw [AddMonoidAlgebra.lift_apply]
    exact Finsupp.sum_congr fun ν _ => zsmul_eq_mul _ _
  rw [← hA, ← hA, ← hχ, ← map_mul, hC.weylAlternant_rho_mul_weylCharacter]

/-- The values of the alternants are symmetric. -/
theorem alternantValue_comm (s : Bˣ) (x y : I → ℤ) :
    alternantValue C s x y = alternantValue C s y x := by
  rw [alternantValue, alternantValue]
  refine finsum_eq_of_bijective (fun w => w⁻¹) (Equiv.inv _).bijective fun w => ?_
  have h := pairingExponent_apply_apply (w⁻¹).2 ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) x) y
  rw [← h, pairingExponent_comm, Subgroup.coe_inv, map_inv, Int.units_inv_eq_self]
  congr 5
  exact LinearEquiv.symm_apply_apply _ _

variable {J : Type*} [Fintype J] [DecidableEq J] {g : J → I → ℤ}
  {ι : J → Type*} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
  (b : ∀ j, Basis (ι j) (laurentSubalgebra ℤ ℚ) (Tilting.WeylModule.IntegralForm C (g j)))

omit [DecidableEq I] [Fintype J] in
theorem weylPivot_eq (ζ : Bˣ) (j : J) :
    weylPivot C g B ζ j =
      (LinearMap.single B (fun i => Tilting.WeylModule C B ζ (g i)) j ∘ₗ LinearMap.proj j) ∘ₗ
        weylAction C g B ζ (K (RootDatum.rootLattice C) B ζ C.twoRho) :=
  rfl

omit [DecidableEq I] in
/-- The map of a place is a base change. -/
theorem isBaseChangeAlong_weylPivot {φ : B →+* B'} {ζ : Bˣ} {ζ' : B'ˣ}
    (hζ : Units.map (φ : B →* B') ζ = ζ') (j : J) :
    LinearMap.IsBaseChangeAlong φ (piBasis B ζ g b) (piBasis B ζ g b) (piBasis B' ζ' g b)
      (piBasis B' ζ' g b) (weylPivot C g B ζ j) (weylPivot C g B' ζ' j) := by
  have hproj : LinearMap.IsBaseChangeAlong φ (piBasis B ζ g b) (piBasis B ζ g b)
      (piBasis B' ζ' g b) (piBasis B' ζ' g b)
      (LinearMap.single B (fun i => Tilting.WeylModule C B ζ (g i)) j ∘ₗ LinearMap.proj j)
      (LinearMap.single B' (fun i => Tilting.WeylModule C B' ζ' (g i)) j ∘ₗ LinearMap.proj j) := by
    unfold LinearMap.IsBaseChangeAlong
    ext ⟨l, a⟩ ⟨l', a'⟩
    simp only [Matrix.map_apply, LinearMap.toMatrix_apply, piBasis, Pi.basis_repr, Pi.basis_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply]
    obtain rfl | hl := eq_or_ne l' j
    · obtain rfl | hl' := eq_or_ne l l'
      · simp [Finsupp.single_apply, apply_ite φ]
      · simp [hl']
    · simp [hl.symm]
  rw [weylPivot_eq, weylPivot_eq]
  exact hproj.comp (show LinearMap.IsBaseChangeAlong φ _ _ _ _ _ _ from
    toMatrixAlgEquiv_weylAction b φ hζ ⟨_, Algebra.subset_adjoin (Or.inr ⟨C.twoRho, rfl⟩)⟩)

/-- The closure of a ring around a strand is a base change. -/
theorem isBaseChangeAlong_ring {ζ s : Bˣ} [Module.Free B (∀ j, Tilting.WeylModule C B ζ (g j))]
    [Module.Finite B (∀ j, Tilting.WeylModule C B ζ (g j))]
    [Module.Free (LaurentPolynomial ℤ)
      (∀ j, Tilting.WeylModule C (LaurentPolynomial ℤ) (rootUnit ^ C.formDenominator) (g j))]
    [Module.Finite (LaurentPolynomial ℤ)
      (∀ j, Tilting.WeylModule C (LaurentPolynomial ℤ) (rootUnit ^ C.formDenominator) (g j))]
    (hC : C.IsFiniteType) (hs : s ^ C.formDenominator = ζ) (w : List I) (j j' : J) :
    LinearMap.IsBaseChangeAlong (rootEval s) (piBasis _ (rootUnit ^ C.formDenominator) g b)
      (piBasis _ (rootUnit ^ C.formDenominator) g b) (piBasis B ζ g b) (piBasis B ζ g b)
      (partialTraceRight _ _ _ ((weylCrossing C g _ (rootUnit ^ C.formDenominator) rootUnit w ∘ₗ
        weylCrossing C g _ (rootUnit ^ C.formDenominator) rootUnit w) ∘ₗ
          LinearMap.lTensor _ (weylPivot C g _ (rootUnit ^ C.formDenominator) j')) *
            weylPivot C g _ (rootUnit ^ C.formDenominator) j)
      (partialTraceRight _ _ _ ((weylCrossing C g B ζ s w ∘ₗ weylCrossing C g B ζ s w) ∘ₗ
        LinearMap.lTensor _ (weylPivot C g B ζ j')) * weylPivot C g B ζ j) := by
  have hζ : Units.map (rootEval s : LaurentPolynomial ℤ →* B) (rootUnit ^ C.formDenominator) =
      ζ := by
    rw [map_pow, map_rootUnit, hs]
  have hc := isBaseChangeAlong_weylCrossing b hC hs w
  exact (IsBaseChangeAlong.partialTraceRight ((hc.comp hc).comp
    ((LinearMap.isBaseChangeAlong_id (rootEval s) _ _).tensorMap
      (isBaseChangeAlong_weylPivot b hζ j')))).comp (isBaseChangeAlong_weylPivot b hζ j)

/-- A scalar multiple of the map of a place is a base change. -/
theorem isBaseChangeAlong_characterValue_smul {ζ s : Bˣ} (hs : s ^ C.formDenominator = ζ)
    (x y : I → ℤ) (j : J) :
    LinearMap.IsBaseChangeAlong (rootEval s) (piBasis _ (rootUnit ^ C.formDenominator) g b)
      (piBasis _ (rootUnit ^ C.formDenominator) g b) (piBasis B ζ g b) (piBasis B ζ g b)
      (characterValue C rootUnit x y • weylPivot C g _ (rootUnit ^ C.formDenominator) j)
      (characterValue C s x y • weylPivot C g B ζ j) := by
  have hζ : Units.map (rootEval s : LaurentPolynomial ℤ →* B) (rootUnit ^ C.formDenominator) =
      ζ := by
    rw [map_pow, map_rootUnit, hs]
  have h := (IsBaseChangeAlong.smul_one (φ := rootEval s)
    (b₀ := piBasis _ (rootUnit ^ C.formDenominator) g b) (b := piBasis B ζ g b)
    (characterValue C rootUnit x y)).comp (isBaseChangeAlong_weylPivot b hζ j)
  rwa [map_characterValue, map_rootUnit, LinearMap.smul_comp, LinearMap.smul_comp,
    Module.End.one_eq_id, Module.End.one_eq_id, LinearMap.id_comp, LinearMap.id_comp] at h

/-- A ring of colour `j'` around a strand of colour `j` multiplies by the value of the character of
`g j'` at `g j + ρ`. -/
theorem partialTraceRight_weylCrossing_comp_weylCrossing {ζ s : Bˣ}
    [Module.Free B (∀ j, Tilting.WeylModule C B ζ (g j))]
    [Module.Finite B (∀ j, Tilting.WeylModule C B ζ (g j))] (hC : C.IsFiniteType)
    (hg : ∀ j i, 0 ≤ g j i) (hs : s ^ C.formDenominator = ζ) {w : List I} (hw : C.IsLongestWord w)
    (j j' : J) :
    partialTraceRight B _ _ ((weylCrossing C g B ζ s w ∘ₗ weylCrossing C g B ζ s w) ∘ₗ
        LinearMap.lTensor _ (weylPivot C g B ζ j')) * weylPivot C g B ζ j =
      characterValue C s (g j') (g j + C.rho) • weylPivot C g B ζ j := by
  obtain ⟨n, ⟨b⟩⟩ := exists_latticeBases hC hg
  obtain ⟨hfree₀, hfin₀⟩ := free_finite_weylProduct (g := g) (B := LaurentPolynomial ℤ)
    (ζ := rootUnit ^ C.formDenominator) hC hg
  obtain ⟨hfreeK, hfinK⟩ := free_finite_weylProduct (g := g) (B := RatFunc ℚ)
    (ζ := genericIndexRoot C ^ C.index) hC hg
  have hK := (genericIndexRoot_zpow_index (C := C)).symm
  refine (isBaseChangeAlong_ring b hC hs w j j').eq ?_
  rw [(isBaseChangeAlong_ring b hC hK w j j').eq_of_injective (rootEval_genericRoot_injective hC)
    (f₀' := characterValue C rootUnit (g j') (g j + C.rho) • weylPivot C g _ _ j) ?_]
  · exact isBaseChangeAlong_characterValue_smul b hs _ _ j
  · have h : characterValue C (genericRoot C) (g j') (g j + C.rho) =
        ∑ᶠ ν : I → ℤ, ((C.weylCharacter (g j')).coeff ν : RatFunc ℚ) *
          ((genericIndexRoot C ^ (2 * C.scaledWeightForm ν (g j + C.rho)) : (RatFunc ℚ)ˣ) :
            RatFunc ℚ) :=
      (characterValue_eq_finsum ..).trans <| finsum_congr fun ν => by
        rw [mul_comm 2, zpow_mul, genericRoot_zpow_pairingExponent hC, ← zpow_mul, mul_comm 2]
    rw [weylCrossing_genericRoot hC hw,
      partialTraceRight_braiding_comp_braiding C (genericIndexRoot C) hC hw hg, ← h]
    exact isBaseChangeAlong_characterValue_smul b hK _ _ j

/-- The trace commutes with base change. -/
theorem IsBaseChangeAlong.trace {M₀ M κ : Type*} [AddCommGroup M₀] [Module B M₀] [AddCommGroup M]
    [Module B' M] [Fintype κ] [DecidableEq κ] {φ : B →+* B'} {b₀ : Basis κ B M₀} {b : Basis κ B' M}
    {f₀ : Module.End B M₀} {f : Module.End B' M}
    (h : LinearMap.IsBaseChangeAlong φ b₀ b₀ b b f₀ f) :
    LinearMap.trace B' M f = φ (LinearMap.trace B M₀ f₀) := by
  rw [LinearMap.trace_eq_matrix_trace B' b, LinearMap.trace_eq_matrix_trace B b₀,
    show LinearMap.toMatrix b b f = _ from h, Matrix.trace, Matrix.trace, map_sum]
  rfl

/-- The quantum dimension of a Weyl module. -/
theorem trace_weylPivot {ζ s : Bˣ} (hC : C.IsFiniteType) (hg : ∀ j i, 0 ≤ g j i)
    (hs : s ^ C.formDenominator = ζ) (j : J) :
    LinearMap.trace B _ (weylPivot C g B ζ j) = characterValue C s (g j) C.rho := by
  obtain ⟨n, ⟨b⟩⟩ := exists_latticeBases hC hg
  have hB := IsBaseChangeAlong.trace (isBaseChangeAlong_weylPivot b
    (φ := rootEval s) (ζ := rootUnit ^ C.formDenominator) (by rw [map_pow, map_rootUnit, hs]) j)
  have hK := IsBaseChangeAlong.trace (isBaseChangeAlong_weylPivot b (φ := rootEval (genericRoot C))
    (ζ := rootUnit ^ C.formDenominator) (ζ' := genericIndexRoot C ^ C.index)
    (by rw [map_pow, map_rootUnit, genericIndexRoot_zpow_index]) j)
  have hdom : C.IsDominant (g j) := hg j
  have hfin := Tilting.finite_weylModule C hC (genericIndexRoot C ^ C.index) hdom
  have hfinK := (free_finite_weylProduct (g := g) (B := RatFunc ℚ)
    (ζ := genericIndexRoot C ^ C.index) hC hg).2
  have hval : characterValue C (genericRoot C) (g j) C.rho =
      ∑ᶠ ν : I → ℤ, ((C.weylCharacter (g j)).coeff ν : RatFunc ℚ) *
        (((genericIndexRoot C ^ C.index) ^ C.weight ν C.twoRho : (RatFunc ℚ)ˣ) : RatFunc ℚ) :=
    (characterValue_eq_finsum ..).trans <| finsum_congr fun ν => by
      rw [mul_comm 2, zpow_mul, genericRoot_zpow_pairingExponent hC, ← zpow_mul, ← zpow_mul,
        Tilting.index_mul_weight_twoRho hC, mul_comm 2]
  rw [weylPivot, LinearMap.trace_comp_comm', LinearMap.comp_assoc, LinearMap.proj_comp_single_same,
    LinearMap.comp_id, Tilting.trace_K_weylModule_of_character_eq C _ hC hdom
      (Tilting.character_weylModule C _ hC hdom), ← hval] at hK
  have hφ := map_characterValue C (rootEval (genericRoot C)) rootUnit (g j) C.rho
  rw [map_rootUnit] at hφ
  have h := rootEval_genericRoot_injective hC (hφ.trans hK)
  rw [hB, ← h, map_characterValue, map_rootUnit]

end Ring

section Trace

variable {C} {J : Type*} [Fintype J] [DecidableEq J] {g : J → I → ℤ} {k : Type*} [CommRing k]
  {ζ s : kˣ}

/-- Adding a last strand and a power of the last generator to a braid multiplies the quantum trace
by the scalar by which that strand acts on the one before it. -/
theorem IsBraidQuantumTrace.inclSucc_mul_zpow
    [Module.Free k (∀ j, Tilting.WeylModule C k ζ (g j))]
    [Module.Finite k (∀ j, Tilting.WeylModule C k ζ (g j))] (hC : C.IsFiniteType)
    (hg : ∀ j i, 0 ≤ g j i) {n : ℕ} {β : Braid.BraidGroup (n + 1)} {col : Fin (n + 1 + 1) → J}
    {x : k} (hx : IsBraidQuantumTrace C s (fun j => Tilting.WeylModule.action C k ζ (g j)) β
      (fun i => col i.castSucc) x) (m : ℤ)
    (hcol : ∀ p, col (Braid.BraidGroup.toPerm (n + 1 + 1) (Braid.BraidGroup.inclSucc (n + 1) β *
      Braid.BraidGroup.σ (n := n + 1 + 1) (Fin.last n) ^ m) p) = col p) {θ : k}
    (hθ : ∀ w, C.IsLongestWord w → ∀ u : (Module.End k ((∀ i, Tilting.WeylModule C k ζ (g i)) ⊗[k]
        (∀ i, Tilting.WeylModule C k ζ (g i))))ˣ, u.val = weylCrossing C g k ζ s w →
      partialTraceRight k _ _ ((u ^ m).val ∘ₗ
          LinearMap.lTensor _ (weylPivot C g k ζ (col (Fin.last (n + 1))))) *
            weylPivot C g k ζ (col (Fin.last n).castSucc) =
        θ • weylPivot C g k ζ (col (Fin.last n).castSucc)) :
    IsBraidQuantumTrace C s (fun j => Tilting.WeylModule.action C k ζ (g j))
      (Braid.BraidGroup.inclSucc (n + 1) β *
        Braid.BraidGroup.σ (n := n + 1 + 1) (Fin.last n) ^ m) col (θ * x) := by
  refine ⟨hx.1, hcol, hC, fun v hv => ?_⟩
  obtain ⟨ψ', hψ'⟩ := exists_braidHom_weylCrossing hC hg hx.1 hv (n + 1 + 1)
  obtain ⟨ψ, hψ⟩ := exists_braidHom_weylCrossing hC hg hx.1 hv (n + 1)
  obtain ⟨u, hu⟩ := isUnit_weylCrossing hC hg hx.1 v
  have h := trace_inclSucc_mul_zpow hψ hψ' β col m hu (hθ v hv u hu)
  rw [← crossing_eq_weylCrossing] at hψ hψ'
  refine ⟨(hx.2.2.2 v hv).1, fun L hL => ?_⟩
  rw [wordOperator_eq (hx.2.2.2 v hv).1 hψ' L, hL, hx.eq_trace hv hψ]
  convert h.symm using 6 <;>
    · unfold ColouredBraid.pivot weylPivot
      congr!

/-- **A ring around the last strand.** A last strand that runs once around the one before it
multiplies the quantum trace by a value of its character. -/
theorem IsBraidQuantumTrace.ring [Module.Free k (∀ j, Tilting.WeylModule C k ζ (g j))]
    [Module.Finite k (∀ j, Tilting.WeylModule C k ζ (g j))] (hC : C.IsFiniteType)
    (hg : ∀ j i, 0 ≤ g j i) {n : ℕ} {β : Braid.BraidGroup (n + 1)} {col : Fin (n + 1 + 1) → J}
    {x : k} (hx : IsBraidQuantumTrace C s (fun j => Tilting.WeylModule.action C k ζ (g j)) β
      (fun i => col i.castSucc) x) :
    IsBraidQuantumTrace C s (fun j => Tilting.WeylModule.action C k ζ (g j))
      (Braid.BraidGroup.inclSucc (n + 1) β *
        Braid.BraidGroup.σ (n := n + 1 + 1) (Fin.last n) ^ (2 : ℤ)) col
      (characterValue C s (g (col (Fin.last (n + 1)))) (g (col (Fin.last n).castSucc) + C.rho) * x)
    := by
  refine hx.inclSucc_mul_zpow hC hg 2 (fun p => ?_) fun w hw u hu => ?_
  · rw [map_mul, map_zpow, Braid.BraidGroup.toPerm_σ,
      show Braid.BraidGroup.adjSwap (n + 1 + 1) (Fin.last n) ^ (2 : ℤ) = 1 by
        rw [zpow_ofNat, pow_two]; exact Equiv.swap_mul_self _ _, mul_one]
    induction p using Fin.lastCases with
    | last => rw [Braid.BraidGroup.toPerm_inclSucc_last]
    | cast i => rw [Braid.BraidGroup.toPerm_inclSucc_castSucc]; exact hx.2.1 i
  · rw [zpow_ofNat, pow_two, Units.val_mul, hu]
    exact partialTraceRight_weylCrossing_comp_weylCrossing hC hg hx.1 hw _ _

/-- **A split strand.** A last strand away from the others multiplies the quantum trace by the
quantum dimension of its colour. -/
theorem IsBraidQuantumTrace.split [Module.Free k (∀ j, Tilting.WeylModule C k ζ (g j))]
    [Module.Finite k (∀ j, Tilting.WeylModule C k ζ (g j))] (hC : C.IsFiniteType)
    (hg : ∀ j i, 0 ≤ g j i) {n : ℕ} {β : Braid.BraidGroup (n + 1)} {col : Fin (n + 1 + 1) → J}
    {x : k} (hx : IsBraidQuantumTrace C s (fun j => Tilting.WeylModule.action C k ζ (g j)) β
      (fun i => col i.castSucc) x) :
    IsBraidQuantumTrace C s (fun j => Tilting.WeylModule.action C k ζ (g j))
      (Braid.BraidGroup.inclSucc (n + 1) β) col
      (characterValue C s (g (col (Fin.last (n + 1)))) C.rho * x) := by
  rw [← mul_one (Braid.BraidGroup.inclSucc (n + 1) β),
    ← zpow_zero (Braid.BraidGroup.σ (n := n + 1 + 1) (Fin.last n))]
  refine hx.inclSucc_mul_zpow hC hg 0 (fun p => ?_) fun w hw u hu => ?_
  · rw [zpow_zero, mul_one]
    induction p using Fin.lastCases with
    | last => rw [Braid.BraidGroup.toPerm_inclSucc_last]
    | cast i => rw [Braid.BraidGroup.toPerm_inclSucc_castSucc]; exact hx.2.1 i
  · rw [zpow_zero, Units.val_one, Module.End.one_eq_id, LinearMap.id_comp, LinearMap.lTensor,
      partialTraceRight_map, trace_weylPivot hC hg hx.1, smul_mul_assoc, ← Module.End.one_eq_id,
      one_mul]

omit [DecidableEq J] in
/-- The quantum trace of one strand is the quantum dimension of its colour. -/
theorem isBraidQuantumTrace_one_strand [Module.Free k (∀ j, Tilting.WeylModule C k ζ (g j))]
    [Module.Finite k (∀ j, Tilting.WeylModule C k ζ (g j))] (hC : C.IsFiniteType)
    (hg : ∀ j i, 0 ≤ g j i) (hs : s ^ C.formDenominator = ζ) (col : Fin 1 → J) :
    IsBraidQuantumTrace C s (fun j => Tilting.WeylModule.action C k ζ (g j)) 1 col
      (characterValue C s (g (col 0)) C.rho) := by
  classical
  obtain ⟨x, hx⟩ := exists_isBraidQuantumTrace hC hg hs 1 col fun p => by simp
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  obtain ⟨φ, hφ⟩ := exists_braidHom_weylCrossing hC hg hs hw 1
  have h := hx.eq_trace hw (φ := φ) fun i => i.elim0
  have hP : ColouredBraid.pivot C (fun j => Tilting.WeylModule.action C k ζ (g j)) (col 0) =
      weylPivot C g k ζ (col 0) := by
    unfold ColouredBraid.pivot weylPivot
    congr!
  let e := PiTensorProduct.subsingletonEquiv (R := k)
    (s := fun _ : Fin 1 => ∀ j, Tilting.WeylModule C k ζ (g j)) 0
  have he : e.conj (PiTensorProduct.map fun p => ColouredBraid.pivot C
      (fun j => Tilting.WeylModule.action C k ζ (g j)) (col p)) = weylPivot C g k ζ (col 0) := by
    refine LinearMap.ext fun v => ?_
    rw [LinearEquiv.conj_apply_apply, PiTensorProduct.subsingletonEquiv_symm_apply',
      PiTensorProduct.map_tprod, PiTensorProduct.subsingletonEquiv_apply_tprod, hP]
  rw [map_one, Units.val_one, one_mul, ← LinearMap.trace_conj' _ e, he,
    trace_weylPivot hC hg hs] at h
  exact h ▸ hx

/-- Two strands without crossings. -/
theorem isColouredBraidInvariant_unlink (hC : C.IsFiniteType) (hs : s ^ C.formDenominator = ζ)
    {x y : I → ℤ} (hx : C.IsDominant x) (hy : C.IsDominant y) :
    IsColouredBraidInvariant C ζ s (1 : Braid.BraidGroup 2) ![x, y]
      (characterValue C s y C.rho * characterValue C s x C.rho) := by
  have hl : ∀ c : Set.range ![x, y], ∀ i, 0 ≤ (c : I → ℤ) i := by
    rintro ⟨_, p, rfl⟩
    fin_cases p
    exacts [hx, hy]
  have := ColouredBraid.free_weylModules hC (k := k) ζ hl
  have := ColouredBraid.finite_weylModules hC (k := k) ζ hl
  have := Fintype.ofFinite (Set.range ![x, y])
  classical
  refine ⟨hC, hl, ?_⟩
  have h := (isBraidQuantumTrace_one_strand (g := fun c : Set.range ![x, y] => (c : I → ℤ)) hC hl
    hs fun i => Set.rangeFactorization ![x, y] i.castSucc).split hC hl
  rw [map_one] at h
  exact h

/-- **Weyl's formula for the quantum dimension.** -/
theorem characterValue_rho_mul_qWeylProduct {F : Type*} [Field F] {ζ s : Fˣ} (hC : C.IsFiniteType)
    (hs : s ^ C.formDenominator = ζ) (x : I → ℤ) :
    characterValue C s x C.rho * C.qWeylProduct ζ C.rho = C.qWeylProduct ζ (x + C.rho) := by
  rw [← C.finsum_coeff_weylCharacter_mul_qWeylProduct ζ hC, characterValue_eq_finsum]
  refine congrArg (· * _) (finsum_congr fun ν => ?_)
  have h : 2 * pairingExponent C ν C.rho = C.formDenominator * C.weight ν C.twoRho := by
    refine mul_left_cancel₀ (C.index_ne_zero hC) ?_
    rw [mul_left_comm, index_mul_pairingExponent hC, mul_left_comm C.index,
      Tilting.index_mul_weight_twoRho hC, mul_left_comm]
  rw [h, zpow_mul, zpow_natCast, hs]

/-- **The Hopf link, by Weyl's formula.** The product with the denominator is the alternating sum of
the powers `s ^ (2 L (w (x + ρ), y + ρ))`. -/
theorem alternantValue_mul_hopf (hC : C.IsFiniteType) (s : kˣ) (x y : I → ℤ) :
    alternantValue C s C.rho C.rho *
        (characterValue C s y (x + C.rho) * characterValue C s x C.rho) =
      alternantValue C s (x + C.rho) (y + C.rho) := by
  rw [mul_left_comm, alternantValue_rho_mul_characterValue hC, alternantValue_comm,
    mul_comm, alternantValue_rho_mul_characterValue hC, alternantValue_comm]

omit [Fintype J] [DecidableEq J] in
/-- **The Hopf link.** The closure of `σ ^ 2` on two strands of the colours `x`, `y`. -/
theorem isColouredBraidInvariant_hopf (hC : C.IsFiniteType) (hs : s ^ C.formDenominator = ζ)
    {x y : I → ℤ} (hx : C.IsDominant x) (hy : C.IsDominant y) :
    IsColouredBraidInvariant C ζ s (Braid.BraidGroup.σ (n := 2) 0 ^ 2) ![x, y]
      (characterValue C s y (x + C.rho) * characterValue C s x C.rho) := by
  have hl : ∀ c : Set.range ![x, y], ∀ i, 0 ≤ (c : I → ℤ) i := by
    rintro ⟨_, p, rfl⟩
    fin_cases p
    exacts [hx, hy]
  have := ColouredBraid.free_weylModules hC (k := k) ζ hl
  have := ColouredBraid.finite_weylModules hC (k := k) ζ hl
  have := Fintype.ofFinite (Set.range ![x, y])
  classical
  refine ⟨hC, hl, ?_⟩
  have h := (isBraidQuantumTrace_one_strand (g := fun c : Set.range ![x, y] => (c : I → ℤ)) hC hl
    hs fun i => Set.rangeFactorization ![x, y] i.castSucc).ring hC hl
  rw [map_one, one_mul] at h
  exact h

end Trace

section Examples

open QuantumGroup.CartanDatum

variable {k : Type*} [CommRing k] {ζ s : kˣ}

/-- The quantum integers are multiplicative along the powers of the parameter. -/
theorem qInt_mul_qInt_zpow (v : kˣ) (m : ℤ) (n : ℕ) :
    qInt v m * qInt (v ^ m) n = qInt v (m * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, qInt_add_one, mul_add, mul_left_comm, ih, mul_add, mul_one, qInt_add,
      ← zpow_mul, mul_neg, mul_comm (qInt v m)]

theorem characterValue_typeA_one (hs : s ^ 2 = ζ) (n : ℕ) (y : Fin 1 → ℤ) :
    characterValue (typeA 1) s (fun _ => (n : ℤ)) y = qInt (ζ ^ y 0) (n + 1) := by
  have hL (x : Fin 1 → ℤ) : pairingExponent (typeA 1) x y = x 0 * y 0 := by
    rw [pairingExponent, formDenominator_typeA, Verlinde.TypeA1.index_eq,
      Verlinde.TypeA1.scaledWeightForm_eq]
    exact Int.mul_ediv_cancel_left _ two_ne_zero
  rw [characterValue, Verlinde.TypeA1.sum_coeff_weylCharacter, ← Nat.cast_succ, qInt_natCast]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hL, ← hs, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
  congr 2
  push_cast
  ring

/-- **The Hopf link in type `A₁`.** -/
theorem isColouredBraidInvariant_hopf_typeA_one (hs : s ^ 2 = ζ) (m n : ℕ) :
    IsColouredBraidInvariant (typeA 1) ζ s (Braid.BraidGroup.σ (n := 2) 0 ^ 2)
      ![fun _ => m, fun _ => n] (qInt ζ ((m + 1) * (n + 1))) := by
  have h := isColouredBraidInvariant_hopf (C := typeA 1) (ζ := ζ) (s := s) (isFiniteType_typeA 1)
    (by rw [formDenominator_typeA]; exact hs) (x := fun _ => m) (y := fun _ => n)
    (fun _ => Int.natCast_nonneg m) fun _ => Int.natCast_nonneg n
  rw [characterValue_typeA_one hs, characterValue_typeA_one hs, Pi.add_apply, CartanDatum.rho,
    zpow_one, mul_comm, ← Nat.cast_succ n, qInt_mul_qInt_zpow] at h
  exact_mod_cast h

theorem characterValue_typeA_two (y : Fin 2 → ℤ) :
    characterValue (typeA 2) s ![1, 0] y = ((s ^ (2 * (2 * y 0 + y 1)) : kˣ) : k) +
      ((s ^ (2 * (y 1 - y 0)) : kˣ) : k) + ((s ^ (-2 * (y 0 + 2 * y 1)) : kˣ) : k) := by
  have hL (x : Fin 2 → ℤ) : pairingExponent (typeA 2) x y =
      2 * x 0 * y 0 + x 0 * y 1 + x 1 * y 0 + 2 * x 1 * y 1 := by
    have hc : (typeA 2).cartan = !![2, -1; -1, 2] := by decide
    have hd : ∀ i, (typeA 2).d i = 1 := fun _ => rfl
    rw [pairingExponent, formDenominator_typeA, index_typeA]
    refine (Int.mul_ediv_cancel_left _ (by decide)).trans ?_
    simp [scaledWeightForm_eq_sum, hc, hd, Matrix.adjugate_fin_two]
    ring
  rw [characterValue, weylCharacter_fundamental_of_typeA2 _ (by decide)]
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single]
  rw [Finsupp.sum_add_index' (by simp) (by simp [add_mul]),
    Finsupp.sum_add_index' (by simp) (by simp [add_mul]), Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  simp only [hL, Int.cast_one, one_mul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;> refine val_zpow_congr s ?_ <;>
    simp <;> ring

/-- **The Hopf link in type `A₂`**, with both strands coloured by the vector module. -/
theorem isColouredBraidInvariant_hopf_typeA_two (hs : s ^ 3 = ζ) :
    IsColouredBraidInvariant (typeA 2) ζ s (Braid.BraidGroup.σ (n := 2) 0 ^ 2)
      ![![1, 0], ![1, 0]] ((((s ^ (10 : ℤ) : kˣ) : k) + ((s ^ (-2 : ℤ) : kˣ) : k) +
        ((s ^ (-8 : ℤ) : kˣ) : k)) * qInt ζ 3) := by
  have h := isColouredBraidInvariant_hopf (C := typeA 2) (ζ := ζ) (s := s) (isFiniteType_typeA 2)
    (by rw [formDenominator_typeA]; exact hs) (x := ![1, 0]) (y := ![1, 0]) (by decide) (by decide)
  rw [characterValue_typeA_two, characterValue_typeA_two] at h
  have h3 : qInt ζ 3 = ((s ^ (6 : ℤ) : kˣ) : k) + 1 + ((s ^ (-6 : ℤ) : kˣ) : k) := by
    rw [show (3 : ℤ) = (3 : ℕ) from rfl, qInt_natCast, ← hs, ← zpow_natCast]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ← zpow_mul]
    norm_num
  rw [h3]
  simpa [CartanDatum.rho] using h

end Examples

end Export
