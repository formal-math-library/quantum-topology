import Canon.AlgebraicGeometry.Motivic.WeightTwo
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Topology.Sheaves.SheafCondition.Sites
import Mathlib.Tactic.LinearCombination

universe u

open AlgebraicGeometry TopologicalSpace Order Additive TensorProduct

namespace AlgebraicGeometry.Scheme.WeightTwoSanity

/-- The whole of an irreducible space is its unique codimension-0 subvariety: `X ∈ X(0)`. -/
theorem univ_mem_codim_zero (X : Type*) [TopologicalSpace X] [IrreducibleSpace X] :
    (⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩ : IrreducibleCloseds X) ∈
      IrreducibleCloseds.codim X 0 := by
  show coheight _ = ((0 : ℕ) : ℕ∞)
  rw [Nat.cast_zero, Order.coheight_eq_zero]
  exact fun b _ => SetLike.le_def.2 fun x _ => Set.mem_univ x

attribute [local instance] specializationOrder in
/-- In a sober space, `Y ∈ X(k)` iff the generic point of `Y` has coheight `k` (the indexing of
`Scheme.ord` and `Scheme.tameSymbol`). -/
theorem mem_codim_iff_coheight_genericPoint {X : Type*} [TopologicalSpace X] [QuasiSober X]
    [T0Space X] (k : ℕ) (Y : IrreducibleCloseds X) :
    Y ∈ IrreducibleCloseds.codim X k ↔ coheight (irreducibleSetEquivPoints Y) = k := by
  show coheight Y = (k : ℕ∞) ↔ _
  rw [Order.coheight_orderIso]

variable {X : Scheme.{u}} [IsIntegral X]
  {hX : ∀ z : X, coheight z = 1 → IsDiscreteValuationRing (X.presheaf.stalk z)}

section Noetherian

variable [IsNoetherian X]

open Classical in
/-- For a function `f = a` regular at `W ⊆ Y`, the `W`-coefficient of `div f` is the order
`ord_W a = ℓ(O_{Y,W}/(a)) ≥ 0` (zeros count positively). -/
theorem div_single_of_regular (C : X.WeightTwoMotivicComplex hX) (y : {z : X // coheight z = 1})
    (w : {w : X // coheight w = 2}) (h : y.1 ⤳ w.1) (a : X.presheaf.stalk w.1)
    (f : (X.codimOneResidueField hX y)ˣ)
    (hf : (f : X.codimOneResidueField hX y) = X.residueOfSpecializes hX h a) :
    Ring.ordMonoidWithZeroHom (X.presheaf.stalk w.1 ⧸ RingHom.ker (X.residueOfSpecializes hX h))
        (Ideal.Quotient.mk _ a) =
      WithZero.exp (C.div (DFinsupp.single y (ofMul f)) w) := by
  simpa only [map_one, mul_one] using
    C.div_single y w h f a 1 (by rw [map_one]; exact one_ne_zero) (by rw [map_one, mul_one, hf])

open Classical in
/-- The `W`-coefficient of `div f` does not depend on the representation `f = a/b = (ac)/(bc)`:
it is `ord_W a / ord_W b = ord_W (ac) / ord_W (bc)` (in `ℤᵐ⁰`, orders finite). -/
theorem div_single_eq_ord_div (C : X.WeightTwoMotivicComplex hX) (y : {z : X // coheight z = 1})
    (w : {w : X // coheight w = 2}) (h : y.1 ⤳ w.1) (f : (X.codimOneResidueField hX y)ˣ)
    (a b c : X.presheaf.stalk w.1) (hb : X.residueOfSpecializes hX h b ≠ 0)
    (hc : X.residueOfSpecializes hX h c ≠ 0)
    (hf : (f : X.codimOneResidueField hX y) * X.residueOfSpecializes hX h b =
      X.residueOfSpecializes hX h a)
    (hbt : Ring.ord (X.presheaf.stalk w.1 ⧸ RingHom.ker (X.residueOfSpecializes hX h))
      (Ideal.Quotient.mk _ b) ≠ ⊤)
    (hct : Ring.ord (X.presheaf.stalk w.1 ⧸ RingHom.ker (X.residueOfSpecializes hX h))
      (Ideal.Quotient.mk _ c) ≠ ⊤) :
    letI R := X.presheaf.stalk w.1 ⧸ RingHom.ker (X.residueOfSpecializes hX h)
    WithZero.exp (C.div (DFinsupp.single y (ofMul f)) w) =
        Ring.ordMonoidWithZeroHom R (Ideal.Quotient.mk _ a) /
          Ring.ordMonoidWithZeroHom R (Ideal.Quotient.mk _ b) ∧
      Ring.ordMonoidWithZeroHom R (Ideal.Quotient.mk _ (a * c)) /
          Ring.ordMonoidWithZeroHom R (Ideal.Quotient.mk _ (b * c)) =
        Ring.ordMonoidWithZeroHom R (Ideal.Quotient.mk _ a) /
          Ring.ordMonoidWithZeroHom R (Ideal.Quotient.mk _ b) := by
  have hne : ∀ x : X.presheaf.stalk w.1, X.residueOfSpecializes hX h x ≠ 0 →
      Ring.ord (X.presheaf.stalk w.1 ⧸ RingHom.ker (X.residueOfSpecializes hX h))
        (Ideal.Quotient.mk _ x) ≠ ⊤ →
      Ring.ordMonoidWithZeroHom _
        (Ideal.Quotient.mk (RingHom.ker (X.residueOfSpecializes hX h)) x) ≠ 0 := by
    intro x hx ht
    have hx0 : Ideal.Quotient.mk (RingHom.ker (X.residueOfSpecializes hX h)) x ≠ 0 := by
      rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker]
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 ht
    rw [Ring.ordMonoidWithZeroHom_eq_coe _ (mem_nonZeroDivisors_of_ne_zero hx0) hn.symm]
    exact WithZero.coe_ne_zero
  refine ⟨?_, ?_⟩
  · rw [eq_div_iff (hne b hb hbt)]
    exact (C.div_single y w h f a b hb hf).symm
  · simp only [map_mul]
    rw [mul_div_mul_right _ _ (hne c hc hct)]

/-- `Γ(X;2)` ends in degree 4 with `⊕_{W ∈ X(2)} ℤ`: if `X(2) = ∅`, then `H⁴(X, ℚ_M(2)) = 0`. -/
theorem cohomology_four_subsingleton [IsEmpty {w : X // coheight w = 2}]
    (C : X.WeightTwoMotivicComplex hX) : Subsingleton (C.cohomology 4) := by
  have h : ∀ t : ℚ ⊗[ℤ] ({w : X // coheight w = 2} →₀ ℤ), t = 0 := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul q m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
    | add s t hs ht => rw [hs, ht, add_zero]
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range C.d₃) a
  obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range C.d₃) b
  rw [h a, h b]

/-- `Res` is determined: any two realisations of `Γ(X;2)` have the same `Res`. -/
theorem res_unique (C C' : X.WeightTwoMotivicComplex hX) : C.res = C'.res :=
  AddMonoidHom.ext fun t => DFinsupp.ext fun y => by rw [C.res_apply, C'.res_apply]

/-- `Γ(X;2)` starts in degree 1 (`B₂` in degree 1): `H⁰(X, ℚ_M(2)) = 0`. -/
theorem cohomology_zero_subsingleton (C : X.WeightTwoMotivicComplex hX) :
    Subsingleton (C.cohomology 0) :=
  inferInstanceAs (Subsingleton PUnit)

omit [IsNoetherian X] in
/-- The first differential is `δ ⊗ ℚ`: `d₁(1 ⊗ {x}) = δ{x}`. -/
theorem d₁_one_tmul (b : BlochGroup X.functionField) :
    WeightTwoMotivicComplex.d₁ (X := X) ((1 : ℚ) ⊗ₜ b) =
      TensorProduct.comm ℤ _ ℚ (BlochGroup.delta b) := by
  simp only [WeightTwoMotivicComplex.d₁, LinearMap.liftBaseChange_tmul, one_smul]
  rfl

/-- The second differential is `Res ⊗ ℚ`. -/
theorem d₂_tmul (C : X.WeightTwoMotivicComplex hX) (q : ℚ)
    (t : AddCommGroup.ExteriorSquare (Additive X.functionFieldˣ)) :
    C.d₂ (q ⊗ₜ t) = q ⊗ₜ C.res t := by
  simp only [WeightTwoMotivicComplex.d₂, LinearMap.baseChange_tmul,
    AddMonoidHom.coe_toIntLinearMap]

omit [IsNoetherian X] in
open Classical CategoryTheory Opposite in
/-- Each term of `Γ(2)` has zero sections over `∅` (as a sheaf must): the two skyscrapers at the
generic point are sheaves, and no codimension-one or -two point lies in `∅`. -/
theorem subsingleton_presheaf_obj_bot :
    Subsingleton ((WeightTwoMotivicComplex.blochPresheaf X).obj (op ⊥)) ∧
      Subsingleton ((WeightTwoMotivicComplex.wedgePresheaf X).obj (op ⊥)) ∧
      Subsingleton ((WeightTwoMotivicComplex.residuePresheaf X hX).obj (op ⊥)) ∧
      Subsingleton ((WeightTwoMotivicComplex.divisorPresheaf X).obj (op ⊥)) := by
  have key : ∀ M : ModuleCat.{u} ℚ, Limits.IsTerminal M → Subsingleton M := fun M ht =>
    ⟨fun a b => by
      have e := ht.hom_ext (𝟙 M) 0
      have ha := congrArg (fun f => f.hom a) e
      have hb := congrArg (fun f => f.hom b) e
      simp only [ModuleCat.hom_id, LinearMap.id_apply, ModuleCat.hom_zero,
        LinearMap.zero_apply] at ha hb
      rw [ha, hb]⟩
  have h1 : IsEmpty {y : {z : X // coheight z = 1} // y.1 ∈ (⊥ : X.Opens)} :=
    ⟨fun y => y.2⟩
  have h2 : IsEmpty {w : {w : X // coheight w = 2} // w.1 ∈ (⊥ : X.Opens)} :=
    ⟨fun w => w.2⟩
  refine ⟨key _ (TopCat.Sheaf.isTerminalOfEmpty ⟨_, skyscraperPresheaf_isSheaf _ _⟩),
    key _ (TopCat.Sheaf.isTerminalOfEmpty ⟨_, skyscraperPresheaf_isSheaf _ _⟩),
    ⟨fun a b => ?_⟩, ⟨fun a b => ?_⟩⟩
  · have h0 : ∀ x : ℚ ⊗[ℤ] WeightTwoMotivicComplex.residueSumOn X hX ⊥, x = 0 := fun x => by
      induction x using TensorProduct.induction_on with
      | zero => rfl
      | tmul q m => rw [show m = 0 from DFinsupp.ext isEmptyElim, TensorProduct.tmul_zero]
      | add s t hs ht => rw [hs, ht, add_zero]
    exact (h0 a).trans (h0 b).symm
  · have h0 : ∀ x : ℚ ⊗[ℤ] WeightTwoMotivicComplex.divisorSumOn X ⊥, x = 0 := fun x => by
      induction x using TensorProduct.induction_on with
      | zero => rfl
      | tmul q m => rw [show m = 0 from Finsupp.ext isEmptyElim, TensorProduct.tmul_zero]
      | add s t hs ht => rw [hs, ht, add_zero]
    exact (h0 a).trans (h0 b).symm

open Classical CategoryTheory Opposite in
/-- Global sections of `Γ(2)` in degrees 2 → 3 give `Res ⊗ ℚ`: the restriction to `⊤` is a
bijection `⊕_{Y ∈ X(1)} Q(Y)* ≅ ⊕_{Y ∩ X ≠ ∅} Q(Y)*`, under which `presheafD₂` over `X` (whose
sections are `Λ²Q(X)* ⊗ ℚ`, `η ∈ X`) is `d₂`. -/
theorem presheafD₂_app_top (C : X.WeightTwoMotivicComplex hX) :
    Function.Bijective (WeightTwoMotivicComplex.residueSumRestrict X hX ⊤) ∧
      eqToHom ((skyscraperPresheaf_obj (genericPoint X)
          (ModuleCat.of ℚ (ℚ ⊗[ℤ] AddCommGroup.ExteriorSquare (Additive X.functionFieldˣ)))
          (op ⊤)).trans (if_pos (Opens.mem_top (genericPoint X)))).symm ≫
        C.presheafD₂.app (op ⊤) =
      ModuleCat.ofHom ((AddMonoidHom.toIntLinearMap (M := X.residueSum hX)
        (M₂ := WeightTwoMotivicComplex.residueSumOn X hX ⊤)
        (WeightTwoMotivicComplex.residueSumRestrict X hX ⊤)).baseChange ℚ ∘ₗ C.d₂) := by
  let e : {z : X // coheight z = 1} → {y : {z : X // coheight z = 1} // y.1 ∈ (⊤ : X.Opens)} :=
    fun y => ⟨y, Opens.mem_top _⟩
  refine ⟨⟨fun s t h => DFinsupp.ext fun y => DFunLike.congr_fun h (e y),
    fun s => ⟨DFinsupp.comapDomain e (fun _ _ h => congrArg Subtype.val h) s,
      DFinsupp.ext fun _ => rfl⟩⟩, ?_⟩
  rw [WeightTwoMotivicComplex.presheafD₂]
  dsimp only
  rw [dif_pos (Opens.mem_top (genericPoint X))]
  refine (eqToHom_trans_assoc _ _ _).trans ((Category.id_comp _).trans ?_)
  exact ModuleCat.hom_ext (TensorProduct.AlgebraTensorModule.curry_injective
    (LinearMap.ext_ring (LinearMap.ext fun _ => rfl)))

open Classical CategoryTheory Opposite in
/-- Global sections of `Γ(2)` in degrees 3 → 4 give `div ⊗ ℚ`: the restriction to `⊤` is a
bijection `⊕_{W ∈ X(2)} ℤ ≅ ⊕_{W ∈ X} ℤ`, and under the two global-section bijections
`presheafD₃` over `X` is `d₃`. -/
theorem presheafD₃_app_top (C : X.WeightTwoMotivicComplex hX) :
    Function.Bijective (WeightTwoMotivicComplex.divisorSumRestrict X ⊤) ∧
      (C.presheafD₃.app (op ⊤)).hom ∘ₗ (AddMonoidHom.toIntLinearMap (M := X.residueSum hX)
          (M₂ := WeightTwoMotivicComplex.residueSumOn X hX ⊤)
          (WeightTwoMotivicComplex.residueSumRestrict X hX ⊤)).baseChange ℚ =
        (WeightTwoMotivicComplex.divisorSumRestrict X ⊤).baseChange ℚ ∘ₗ C.d₃ := by
  let e : {w : X // coheight w = 2} → {w : {w : X // coheight w = 2} // w.1 ∈ (⊤ : X.Opens)} :=
    fun w => ⟨w, Opens.mem_top _⟩
  refine ⟨⟨fun s t h => Finsupp.ext fun w => DFunLike.congr_fun h (e w),
    fun s => ⟨Finsupp.comapDomain e s
      (Set.injOn_of_injective fun _ _ h => congrArg Subtype.val h), Finsupp.ext fun _ => rfl⟩⟩,
    ?_⟩
  have key : ∀ s : X.residueSum hX,
      DFinsupp.sumAddHom (fun y : {y : {z : X // coheight z = 1} // y.1 ∈ (⊤ : X.Opens)} =>
          (WeightTwoMotivicComplex.divisorSumRestrict X ⊤).toAddMonoidHom.comp
            (C.div.comp (DFinsupp.singleAddHom
              (fun y => Additive (X.codimOneResidueField hX y)ˣ) y.1)))
          (WeightTwoMotivicComplex.residueSumRestrict X hX ⊤ s) =
        WeightTwoMotivicComplex.divisorSumRestrict X ⊤ (C.div s) := fun s => by
    refine DFunLike.congr_fun (DFinsupp.addHom_ext
      (f := (DFinsupp.sumAddHom _).comp (WeightTwoMotivicComplex.residueSumRestrict X hX ⊤))
      (g := (WeightTwoMotivicComplex.divisorSumRestrict X ⊤).toAddMonoidHom.comp C.div)
      fun y f => ?_) s
    simp only [AddMonoidHom.comp_apply, WeightTwoMotivicComplex.residueSumRestrict,
      AddMonoidHom.mk'_apply]
    erw [DFinsupp.comapDomain_single _ _ (⟨y, trivial⟩ : {y : {z : X // coheight z = 1} //
      y.1 ∈ (⊤ : X.Opens)}), DFinsupp.sumAddHom_single]
    rfl
  refine TensorProduct.AlgebraTensorModule.curry_injective (LinearMap.ext_ring
    (LinearMap.ext fun s => ?_))
  exact congrArg (TensorProduct.tmul ℤ (1 : ℚ)) (key s)

end Noetherian

/-- `w ∈ H²(X, ℤ_M(2))` iff the tame symbol of `w` is trivial along every prime divisor. -/
theorem mem_weightTwoMotivicH2_iff (w : MilnorK2 X.functionField) :
    w ∈ X.weightTwoMotivicH2 hX ↔
      ∀ y : {z : X // coheight z = 1},
        (@codimOneValuation X _ y.1 (hX y.1 y.2)).tameSymbolK2 w = 0 := by
  rw [weightTwoMotivicH2, AddMonoidHom.mem_ker, funext_iff]
  rfl

/-- `Spec K` of a field has no codimension-one points. -/
theorem isEmpty_codimOne_spec_field (K : Type u) [Field K] :
    IsEmpty {z : Spec (.of K) // coheight z = 1} :=
  ⟨fun z => by
    have h := z.2
    rw [Order.coheight_eq_zero.2 fun b _ => le_of_eq (Subsingleton.elim b z.1)] at h
    exact zero_ne_one h⟩

/-- For `X = Spec K` (no prime divisors), `H³(X, ℚ_M(2)) = 0`: the degree-3 term of `Γ(X;2)` is
`⊕_{Y ∈ X(1)} = 0`. -/
theorem cohomology_three_subsingleton_spec_field (K : Type u) [Field K]
    (hK : ∀ z : Spec (.of K), coheight z = 1 →
      IsDiscreteValuationRing ((Spec (.of K)).presheaf.stalk z))
    (C : (Spec (.of K)).WeightTwoMotivicComplex hK) : Subsingleton (C.cohomology 3) := by
  have := isEmpty_codimOne_spec_field K
  have h : ∀ t : ℚ ⊗[ℤ] (Spec (.of K)).residueSum hK, t = 0 := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul q m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
    | add s t hs ht => rw [hs, ht, add_zero]
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ b
  rw [Subtype.ext (h a.1 ▸ h b.1 ▸ rfl : a.1 = b.1)]

/-- For `X = Spec K` (no prime divisors), `H²(X, ℤ_M(2)) = K₂(Q(X))`. -/
theorem weightTwoMotivicH2_spec_field (K : Type u) [Field K]
    (hK : ∀ z : Spec (.of K), coheight z = 1 →
      IsDiscreteValuationRing ((Spec (.of K)).presheaf.stalk z)) :
    (Spec (.of K)).weightTwoMotivicH2 hK = ⊤ := by
  have h0 : ∀ z : Spec (.of K), coheight z ≠ 1 := fun z hz =>
    (isEmpty_codimOne_spec_field K).false ⟨z, hz⟩
  refine eq_top_iff.2 fun w _ => ?_
  rw [weightTwoMotivicH2, AddMonoidHom.mem_ker]
  funext y
  exact (h0 y.1 y.2).elim

/-- In `H²(Spec K, ℚ_M(2))` the 2-torsion class `{-1, -1}` dies: `1 ⊗ {-1, -1} = 0`. -/
theorem one_tmul_symbol_neg_one_eq_zero (K : Type u) [Field K]
    (hK : ∀ z : Spec (.of K), coheight z = 1 →
      IsDiscreteValuationRing ((Spec (.of K)).presheaf.stalk z)) :
    ((1 : ℚ) ⊗ₜ[ℤ] (⟨MilnorK2.symbol (ofMul (-1)) (ofMul (-1)),
      weightTwoMotivicH2_spec_field K hK ▸ AddSubgroup.mem_top _⟩ :
        (Spec (.of K)).weightTwoMotivicH2 hK) : (Spec (.of K)).weightTwoMotivicH2Rat hK) = 0 := by
  set x : (Spec (.of K)).weightTwoMotivicH2 hK := ⟨_, _⟩
  have h2 : (2 : ℤ) • x = 0 := Subtype.ext <| by
    show (2 : ℤ) • MilnorK2.symbol (ofMul (-1 : (Spec (.of K)).functionFieldˣ)) (ofMul (-1)) = 0
    rw [← AddMonoidHom.map_zsmul, ← ofMul_zpow]
    simp
  rw [show (1 : ℚ) = (2 : ℤ) • (1 / 2 : ℚ) by norm_num, TensorProduct.smul_tmul, h2,
    TensorProduct.tmul_zero]

/-- `d log` kills symbols with a constant entry: `d log {c, f} = 0` for `c ∈ k*`
(`d c = 0`); the class lies in `H²` of `Spec K`. -/
theorem weightTwoMotivicH2_dlog_symbol_algebraMap (K : Type u) [Field K]
    (hK : ∀ z : Spec (.of K), coheight z = 1 →
      IsDiscreteValuationRing ((Spec (.of K)).presheaf.stalk z))
    (k : Type*) [Field k] [Algebra k (Spec (.of K)).functionField] (c : kˣ)
    (f : (Spec (.of K)).functionFieldˣ) :
    weightTwoMotivicH2.dlog _ hK k ⟨MilnorK2.symbol
      (ofMul (Units.map (algebraMap k (Spec (.of K)).functionField).toMonoidHom c)) (ofMul f),
      weightTwoMotivicH2_spec_field K hK ▸ AddSubgroup.mem_top _⟩ = 0 := by
  have hc : KaehlerDifferential.dlog k (Spec (.of K)).functionField
      (ofMul (Units.map (algebraMap k (Spec (.of K)).functionField).toMonoidHom c)) = 0 := by
    simp [KaehlerDifferential.dlog, Derivation.map_algebraMap]
  show exteriorPower.ιMulti _ 2 ![_, _] = 0
  exact (exteriorPower.ιMulti _ 2).map_coord_zero (0 : Fin 2) hc

/-- `H²(X, ℚ_M(2))` is a `ℚ`-vector space (the `⊗ ℚ` is taken). -/
theorem weightTwoMotivicH2Rat_module : Nonempty (Module ℚ (X.weightTwoMotivicH2Rat hX)) :=
  ⟨inferInstance⟩

/-- `d log` on `H²` is the regulator `{f, g} ↦ d log f ∧ d log g` of the underlying class. -/
theorem weightTwoMotivicH2_dlog_apply (k : Type*) [Field k] [Algebra k X.functionField]
    (w : X.weightTwoMotivicH2 hX) :
    weightTwoMotivicH2.dlog X hX k w = MilnorK2.regulator k X.functionField w := rfl

end AlgebraicGeometry.Scheme.WeightTwoSanity

namespace AlgebraicGeometry.Scheme.WeightTwoSanity

section General

variable (X : Scheme.{u}) [IsIntegral X]
  (hX : ∀ z : X, coheight z = 1 → IsDiscreteValuationRing (X.presheaf.stalk z))

open Classical in
/-- `Γ(X;2)` for an integral scheme with finitely many prime divisors and no codimension-two
points: `Res` is the tame symbol (finitely supported since `X(1)` is finite) and `div = 0`. -/
noncomputable def ofFiniteCodimOne [IsNoetherian X] [Finite {z : X // coheight z = 1}]
    (h2 : IsEmpty {w : X // coheight w = 2}) : X.WeightTwoMotivicComplex hX :=
  letI := Fintype.ofFinite {z : X // coheight z = 1}
  { res := AddMonoidHom.mk' (fun t => DFinsupp.equivFunOnFintype.symm (X.tameSymbol hX t))
      fun s t => DFinsupp.ext fun y => by
        show X.tameSymbol hX (s + t) y = X.tameSymbol hX s y + X.tameSymbol hX t y
        rw [map_add, Pi.add_apply]
    res_apply := fun _ _ => rfl
    div := 0
    div_single := fun _ w => h2.elim w
    div_single_of_not := fun _ w => h2.elim w }

end General

section DVR

variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- Every point of `Spec R`, `R` a DVR, has codimension at most one. -/
theorem coheight_le_one_of_dvr (z : Spec (.of R)) : coheight z ≤ 1 := by
  have : z.asIdeal.IsPrime := z.isPrime
  have h := z.asIdeal.height_le_ringKrullDim_of_isPrime
  rw [IsDiscreteValuationRing.ringKrullDim_eq_one, idealHeight_eq_coheight] at h
  exact_mod_cast h

/-- A codimension-one point of `Spec R` is the closed point: its prime is `𝔪`. -/
theorem asIdeal_eq_maximalIdeal_of_dvr (z : Spec (.of R)) (hz : coheight z = 1) :
    z.asIdeal = IsLocalRing.maximalIdeal R := by
  have hne : z.asIdeal ≠ ⊥ :=
    Ideal.ne_bot_of_height_eq_one (by rw [idealHeight_eq_coheight, hz])
  exact IsLocalRing.eq_maximalIdeal (z.isPrime.isMaximal hne)

/-- The stalk of `Spec R` at a codimension-one point is a DVR (it is `R_𝔪 ≅ R`). -/
theorem stalk_isDVR (z : Spec (.of R)) (hz : coheight z = 1) :
    IsDiscreteValuationRing ((Spec (.of R)).presheaf.stalk z) := by
  have : z.asIdeal.IsPrime := z.isPrime
  let : Algebra R ((Spec (.of R)).presheaf.stalk z) := StructureSheaf.stalkAlgebra R z
  have : IsLocalization.AtPrime ((Spec (.of R)).presheaf.stalk z) z.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk (CommRingCat.of R) z
  have hne : z.asIdeal ≠ ⊥ :=
    Ideal.ne_bot_of_height_eq_one (by rw [idealHeight_eq_coheight, hz])
  exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hne _

instance finite_codimOne_of_dvr : Finite {z : Spec (.of R) // coheight z = 1} :=
  have : Subsingleton {z : Spec (.of R) // coheight z = 1} :=
    ⟨fun a b => Subtype.ext <| PrimeSpectrum.ext <| by
      rw [asIdeal_eq_maximalIdeal_of_dvr R a.1 a.2, asIdeal_eq_maximalIdeal_of_dvr R b.1 b.2]⟩
  Finite.of_subsingleton

/-- `Spec R`, `R` a DVR, has no codimension-two points. -/
theorem isEmpty_codimTwo_of_dvr : IsEmpty {w : Spec (.of R) // coheight w = 2} :=
  ⟨fun w => by
    have h := coheight_le_one_of_dvr R w.1
    rw [w.2] at h
    exact absurd h (by decide)⟩

end DVR

/-- The weight-two motivic complex of the formal disc `Spec ℚ⟦t⟧`:
`B₂(ℚ((t))) --δ--> Λ²ℚ((t))* --Res--> ℚ* --> 0`, `Res` the tame symbol at `t = 0`, `div = 0`
(Fock–Goncharov, Cluster ensembles, §6.4, eq. (96), for `X` the spectrum of a DVR). -/
noncomputable def discQ :
    (Spec (.of (PowerSeries ℚ))).WeightTwoMotivicComplex (stalk_isDVR (PowerSeries ℚ)) :=
  ofFiniteCodimOne _ _ (isEmpty_codimTwo_of_dvr (PowerSeries ℚ))

/-- `Res` on `Γ(Spec ℚ⟦t⟧;2)` is the tame symbol at the closed point `t = 0`. -/
theorem discQ_res_apply (t) (y) :
    discQ.res t y = (Spec (.of (PowerSeries ℚ))).tameSymbol (stalk_isDVR (PowerSeries ℚ)) t y :=
  discQ.res_apply t y

/-- The tame symbol of `ϖ ∧ 2` for `v(ϖ) = e⁻¹` (a uniformiser) is `2⁻¹ = (-1)^{1·0} ϖ⁰ 2⁻¹`. -/
theorem tameSymbol_wedge_two {K : Type*} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ)))
    (T : Kˣ) (h2 : (2 : K) ≠ 0) (hT : v T = WithZero.exp (-1 : ℤ)) (hv2 : v 2 = 1) :
    ((toMul (v.tameSymbol (AddCommGroup.ExteriorSquare.wedge (ofMul T) (ofMul (Units.mk0 2 h2)))) :
      (IsLocalRing.ResidueField v.valuationSubring)ˣ) :
        IsLocalRing.ResidueField v.valuationSubring) = 2⁻¹ := by
  have hoT : v.ordUnits (ofMul T) = 1 := by
    simp [Valuation.ordUnits, hT]
  have ho2 : v.ordUnits (ofMul (Units.mk0 2 h2)) = 0 := by
    simp [Valuation.ordUnits, hv2]
  have haux : ((toMul (v.tameSymbolAux (ofMul T) (ofMul (Units.mk0 2 h2))) : Kˣ) : K) = 2⁻¹ := by
    simp [Valuation.tameSymbolAux, hoT, ho2]
  show ((v.valuationSubring.unitGroupToResidueFieldUnits ⟨_, _⟩ :
    (IsLocalRing.ResidueField v.valuationSubring)ˣ) :
      IsLocalRing.ResidueField v.valuationSubring) = _
  rw [ValuationSubring.coe_unitGroupToResidueFieldUnits_apply]
  refine eq_inv_of_mul_eq_one_left ?_
  show IsLocalRing.residue _ ((v.valuationSubring.unitGroupMulEquiv ⟨_, _⟩ : v.valuationSubringˣ) :
    v.valuationSubring) * IsLocalRing.residue _ 2 = 1
  rw [← map_mul, ← map_one (IsLocalRing.residue v.valuationSubring)]
  congr 1
  refine Subtype.ext ?_
  show ((toMul (v.tameSymbolAux (ofMul T) (ofMul (Units.mk0 2 h2))) : Kˣ) : K) * 2 = 1
  rw [haux, inv_mul_cancel₀ h2]

/-- The spectrum of a DVR has a codimension-one point (its closed point). -/
theorem nonempty_codimOne_of_dvr (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] : Nonempty {z : Spec (.of R) // coheight z = 1} := by
  refine ⟨⟨⟨IsLocalRing.maximalIdeal R, inferInstance⟩,
    (idealHeight_eq_coheight (.of R) _).symm.trans ?_⟩⟩
  have h := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := R)
  rw [IsDiscreteValuationRing.ringKrullDim_eq_one] at h
  exact_mod_cast h

/-- `v_z(s) = e⁻¹` when `s` generates the maximal ideal of the DVR `O_{X,z}`. -/
theorem codimOneValuation_algebraMap_of_span {X : Scheme.{u}} [IsIntegral X] (z : X)
    [IsDiscreteValuationRing (X.presheaf.stalk z)] (s : X.presheaf.stalk z)
    (hs : IsLocalRing.maximalIdeal (X.presheaf.stalk z) = Ideal.span {s}) :
    X.codimOneValuation z (algebraMap _ X.functionField s) = WithZero.exp (-1 : ℤ) := by
  rw [codimOneValuation, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  refine IsDedekindDomain.HeightOneSpectrum.intValuation_singleton _ ?_ hs
  rintro rfl
  rw [Ideal.span_singleton_eq_bot.2 rfl] at hs
  exact IsDiscreteValuationRing.not_a_field _ hs

/-- `v_z(u) = 1` for a unit `u` of `O_{X,z}`. -/
theorem codimOneValuation_algebraMap_of_isUnit {X : Scheme.{u}} [IsIntegral X] (z : X)
    [IsDiscreteValuationRing (X.presheaf.stalk z)] (s : X.presheaf.stalk z) (hs : IsUnit s) :
    X.codimOneValuation z (algebraMap _ X.functionField s) = 1 := by
  rw [codimOneValuation, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff_mem_primeCompl]
  exact fun h => (IsLocalRing.maximalIdeal.isMaximal _).ne_top (Ideal.eq_top_of_isUnit_mem _ h hs)

/-- At the closed point of `Spec ℚ⟦t⟧` the germ of `t` generates the maximal ideal of the stalk. -/
theorem maximalIdeal_stalk_eq_span_t (y : {z : Spec (.of (PowerSeries ℚ)) // coheight z = 1}) :
    IsLocalRing.maximalIdeal ((Spec (.of (PowerSeries ℚ))).presheaf.stalk y.1) =
      Ideal.span {(StructureSheaf.toStalk (PowerSeries ℚ) y.1 PowerSeries.X :
        (Spec (.of (PowerSeries ℚ))).presheaf.stalk y.1)} := by
  have : y.1.asIdeal.IsPrime := y.1.isPrime
  let : Algebra (PowerSeries ℚ) ((Spec (.of (PowerSeries ℚ))).presheaf.stalk y.1) :=
    StructureSheaf.stalkAlgebra (PowerSeries ℚ) y.1
  have : IsLocalization.AtPrime ((Spec (.of (PowerSeries ℚ))).presheaf.stalk y.1) y.1.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk (CommRingCat.of (PowerSeries ℚ)) y.1
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal y.1.asIdeal,
    asIdeal_eq_maximalIdeal_of_dvr _ y.1 y.2, PowerSeries.maximalIdeal_eq_span_X,
    Ideal.map_span, Set.image_singleton]
  rfl

/-- The coordinate `t ∈ ℚ((t))*`, the image of the germ of `t` at the closed point `y`. -/
noncomputable def discT (y : {z : Spec (.of (PowerSeries ℚ)) // coheight z = 1}) :
    (Spec (.of (PowerSeries ℚ))).functionFieldˣ :=
  Units.mk0 (algebraMap ((Spec (.of (PowerSeries ℚ))).presheaf.stalk y.1) _
    (StructureSheaf.toStalk (PowerSeries ℚ) y.1 PowerSeries.X)) fun h => by
    have := @codimOneValuation_algebraMap_of_span _ _ y.1 (stalk_isDVR _ y.1 y.2) _
      (maximalIdeal_stalk_eq_span_t y)
    rw [h, map_zero] at this
    exact WithZero.zero_ne_coe this

/-- `2` is a unit at the closed point of `Spec ℚ⟦t⟧`: `v(2) = 1`. -/
theorem codimOneValuation_two (y : {z : Spec (.of (PowerSeries ℚ)) // coheight z = 1}) :
    @codimOneValuation _ _ y.1 (stalk_isDVR _ y.1 y.2) 2 = 1 := by
  have hu : IsUnit (StructureSheaf.toStalk (PowerSeries ℚ) y.1 2 :
      (Spec (.of (PowerSeries ℚ))).presheaf.stalk y.1) := by
    refine IsUnit.map _ ?_
    rw [PowerSeries.isUnit_iff_constantCoeff, map_ofNat]
    exact isUnit_iff_ne_zero.2 two_ne_zero
  have := @codimOneValuation_algebraMap_of_isUnit _ _ y.1 (stalk_isDVR _ y.1 y.2) _ hu
  rwa [show algebraMap ((Spec (.of (PowerSeries ℚ))).presheaf.stalk y.1)
    (Spec (.of (PowerSeries ℚ))).functionField (StructureSheaf.toStalk (PowerSeries ℚ) y.1 2) = 2
      from map_ofNat ((algebraMap ((Spec (.of (PowerSeries ℚ))).presheaf.stalk y.1)
        (Spec (.of (PowerSeries ℚ))).functionField).comp
          (StructureSheaf.toStalk (PowerSeries ℚ) y.1).hom) 2] at this

/-- `2 ≠ 0` in `ℚ((t))`. -/
theorem two_ne_zero_functionField : (2 : (Spec (.of (PowerSeries ℚ))).functionField) ≠ 0 := by
  obtain ⟨y⟩ := nonempty_codimOne_of_dvr (PowerSeries ℚ)
  intro h
  have := codimOneValuation_two y
  rw [h, map_zero] at this
  exact zero_ne_one this

/-- `Res(t ∧ 2) = 2⁻¹` at the closed point of `Spec ℚ⟦t⟧` (`Res(t ∧ u) = ū⁻¹` for the unit
`u = 2`). -/
theorem discQ_res_wedge_t_two (y : {z : Spec (.of (PowerSeries ℚ)) // coheight z = 1}) :
    ((toMul (discQ.res (AddCommGroup.ExteriorSquare.wedge (ofMul (discT y))
      (ofMul (Units.mk0 2 two_ne_zero_functionField))) y) :
        ((Spec (.of (PowerSeries ℚ))).codimOneResidueField (stalk_isDVR _) y)ˣ) :
        (Spec (.of (PowerSeries ℚ))).codimOneResidueField (stalk_isDVR _) y) = 2⁻¹ :=
  tameSymbol_wedge_two _ _ _
    (@codimOneValuation_algebraMap_of_span _ _ y.1 (stalk_isDVR _ y.1 y.2) _
      (maximalIdeal_stalk_eq_span_t y))
    (codimOneValuation_two y)

/-- `H²(X, ℤ_M(2))` is a proper subgroup of `K₂(Q(X))` for `X = Spec ℚ⟦t⟧`: `{t, 2}` has tame
symbol `2⁻¹ ≠ 1` at `t = 0`. -/
theorem symbol_t_two_not_mem_weightTwoMotivicH2
    (y : {z : Spec (.of (PowerSeries ℚ)) // coheight z = 1}) :
    MilnorK2.symbol (ofMul (discT y)) (ofMul (Units.mk0 2 two_ne_zero_functionField)) ∉
      (Spec (.of (PowerSeries ℚ))).weightTwoMotivicH2 (stalk_isDVR _) := by
  intro h
  have h1 := congrArg (fun x => ((toMul x : ((Spec (.of (PowerSeries ℚ))).codimOneResidueField
    (stalk_isDVR _) y)ˣ) : (Spec (.of (PowerSeries ℚ))).codimOneResidueField (stalk_isDVR _) y))
    (congrFun h y)
  have h2 := discQ_res_wedge_t_two y
  change _ = _ at h1
  erw [h2] at h1
  have h3 : (2 : (Spec (.of (PowerSeries ℚ))).codimOneResidueField (stalk_isDVR _) y) = 1 := by
    simpa using h1
  exact one_ne_zero (by linear_combination h3 :
    (1 : (Spec (.of (PowerSeries ℚ))).codimOneResidueField (stalk_isDVR _) y) = 0)

end AlgebraicGeometry.Scheme.WeightTwoSanity
