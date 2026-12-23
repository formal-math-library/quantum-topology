import Canon.Lemmas.Checks.QuantumAffine.Transfer.YangBaxterSeries
import Canon.Lemmas.GarsideBaxter.Transfer.NodeSystemOfPair
import Canon.Lemmas.GarsideBaxter.Transfer.SeriesIntertwiner

/-!
# The Yang–Baxter equation of the universal R-matrix

The operators of the universal R-matrix on two of the three factors of `(V ⊗ M) ⊗ W` satisfy
`R₁₂ R₁₃ R₂₃ = R₂₃ R₁₃ R₁₂`.  On weight vectors the Cartan parts are scalars, whose product is the
same on both sides up to the powers of `q` by which the torus acts in the middle factor, and the
rest is the equation of the quasi-R-matrix.

## Main definitions

* `Checks.QuantumAffine.firstPair`, `outerPair`, `lastPair`: operators on two of three factors.

## Main statements

* `Checks.QuantumAffine.yangBaxter`
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine GarsideBaxter
  GarsideBaxter.Transfer
open _root_.QuantumAffine
open scoped ModuleCat

namespace Checks.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
variable (V : Type*) [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V] (M W : TypeOneModule C q)

/-- The action of the triple product on `(V ⊗ M) ⊗ W`. -/
noncomputable def tripleEnd : TripleProduct C q →ₐ[ℂ] End ℂ ((V ⊗[ℂ] M) ⊗[ℂ] W) :=
  (Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)).comp
    (Algebra.TensorProduct.map (pairEnd V M) W.loopEnd)

variable {V M W}

/-- The action of a tensor. -/
theorem tripleEnd_triple (a : borel C q) (b c : QuantumLoop C q) (v : V) (u : M) (w : W) :
    tripleEnd V M W (triple a b c) ((v ⊗ₜ u) ⊗ₜ w) =
      ((a • v) ⊗ₜ M.loopEnd b u) ⊗ₜ W.loopEnd c w := by
  change (pairEnd V M (a ⊗ₜ b) (v ⊗ₜ u)) ⊗ₜ W.loopEnd c w = _
  rw [pairEnd_tmul]

/-- An operator on the first two factors. -/
noncomputable def firstPair : End ℂ (V ⊗[ℂ] M) →ₗ[ℂ] End ℂ ((V ⊗[ℂ] M) ⊗[ℂ] W) :=
  LinearMap.rTensorHom W

/-- An operator on the outer factors. -/
noncomputable def outerPair : End ℂ (V ⊗[ℂ] W) →ₗ[ℂ] End ℂ ((V ⊗[ℂ] M) ⊗[ℂ] W) :=
  (TensorProduct.rightComm ℂ V W M).conj.toLinearMap ∘ₗ LinearMap.rTensorHom M

/-- An operator on the last two factors. -/
noncomputable def lastPair :
    End ℂ (Borel.restrict C q M ⊗[ℂ] W) →ₗ[ℂ] End ℂ ((V ⊗[ℂ] M) ⊗[ℂ] W) :=
  (TensorProduct.assoc ℂ V M W).symm.conj.toLinearMap ∘ₗ LinearMap.lTensorHom V ∘ₗ
    (TensorProduct.congr (Baxter.toRestrict M) (.refl ℂ W)).symm.conj.toLinearMap

/-- An element of `U_q(𝔟) ⊗ U_q` on two of the factors. -/
theorem pair_pairEnd (x : borel C q ⊗[ℂ] QuantumLoop C q) :
    firstPair (pairEnd V M x) = tripleEnd V M W (firstLeg C q x) ∧
      outerPair (pairEnd V W x) = tripleEnd V M W (outerLeg C q x) ∧
        lastPair (pairEnd (Borel.restrict C q M) W x) = tripleEnd V M W (lastLeg C q x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, and_self]
  | tmul a b =>
    refine ⟨TensorProduct.ext_threefold fun v u w => ?_,
      TensorProduct.ext_threefold fun v u w => ?_, TensorProduct.ext_threefold fun v u w => ?_⟩
    · rw [firstLeg_tmul, tripleEnd_triple, map_one]
      exact congrArg (· ⊗ₜ[ℂ] w) (pairEnd_tmul a b v u)
    · rw [outerLeg_tmul, tripleEnd_triple, map_one]
      exact congrArg (fun t => TensorProduct.rightComm ℂ V W M (t ⊗ₜ[ℂ] u)) (pairEnd_tmul a b v w)
    · rw [lastLeg_tmul, tripleEnd_triple, one_smul]
      exact congrArg (fun t => (TensorProduct.assoc ℂ V M W).symm (v ⊗ₜ[ℂ]
        (TensorProduct.congr (Baxter.toRestrict M) (.refl ℂ W)).symm t))
          (pairEnd_tmul a b (Baxter.toRestrict M u) w)
  | add x y hx hy =>
    simp only [map_add]
    rw [hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2]
    exact ⟨rfl, rfl, rfl⟩

section Weights

variable (V M W) in
/-- The sums of tensors of weight vectors of weights `y`, `z` and `x`. -/
def weightTensors (y z x : I → ℤ) : Submodule ℂ ((V ⊗[ℂ] M) ⊗[ℂ] W) :=
  Submodule.span ℂ {t | ∃ v ∈ Borel.weightSpace C q V (Borel.weightCharacter C q y),
    ∃ u ∈ weightSpace C q M z, ∃ w ∈ weightSpace C q W x, t = (v ⊗ₜ u) ⊗ₜ w}

variable {y z x : I → ℤ} {t : (V ⊗[ℂ] M) ⊗[ℂ] W} (ht : t ∈ weightTensors V M W y z x)
include ht

/-- Elements of weights `μ`, `ν` and `κ` shift the weights. -/
theorem tripleEnd_mem {μ ν κ : I → ℤ} {a : borel C q} {b c : QuantumLoop C q}
    (ha : (a : QuantumLoop C q) ∈ adWeight C (qPow C q) (GarsideBaxter.Borel.loopK C q) μ)
    (hb : b ∈ adWeight C (qPow C q) (GarsideBaxter.Borel.loopK C q) ν)
    (hc : c ∈ adWeight C (qPow C q) (GarsideBaxter.Borel.loopK C q) κ) :
    tripleEnd V M W (triple a b c) t ∈
      weightTensors V M W (y + C.toWeight μ) (z + C.toWeight ν) (x + C.toWeight κ) := by
  refine (Submodule.span_le (p := (weightTensors V M W (y + C.toWeight μ) (z + C.toWeight ν)
    (x + C.toWeight κ)).comap (tripleEnd V M W (triple a b c)))).2 ?_ ht
  rintro _ ⟨v, hv, u, hu, w, hw, rfl⟩
  refine Submodule.subset_span ⟨_, smul_mem_weightSpace_add ha hv, _, loopEnd_mem_weightSpace hb hu,
    _, loopEnd_mem_weightSpace hc hw, tripleEnd_triple a b c v u w⟩

/-- The torus in the middle factor. -/
theorem tripleEnd_torus (μ : I → ℤ) :
    tripleEnd V M W (triple 1 (torus C q μ) 1) t = ((q ^ C.form μ z : ℂˣ) : ℂ) • t := by
  refine LinearMap.eqOn_span (f := tripleEnd V M W (triple 1 (torus C q μ) 1))
    (g := ((q ^ C.form μ z : ℂˣ) : ℂ) • LinearMap.id) ?_ ht
  rintro _ ⟨v, hv, u, hu, w, hw, rfl⟩
  rw [tripleEnd_triple, show M.loopEnd (torus C q _ : QuantumLoop C q) u = _ from
    Loop.torus_smul hu _, one_smul, map_one]
  simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul']

/-- The components of a raising intertwiner shift the weights. -/
theorem tripleEnd_leg_mem {e₀ : borel C q} {f₀ : QuantumLoop C q}
    {Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q} (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ)
    (β : Option I → ℕ) :
    tripleEnd V M W (firstLeg C q (Θ β)) t ∈ weightTensors V M W
        (y + C.toWeight (degreeRoot C β)) (z - C.toWeight (degreeRoot C β)) x ∧
      tripleEnd V M W (outerLeg C q (Θ β)) t ∈ weightTensors V M W
        (y + C.toWeight (degreeRoot C β)) z (x - C.toWeight (degreeRoot C β)) ∧
      tripleEnd V M W (lastLeg C q (Θ β)) t ∈ weightTensors V M W
        y (z + C.toWeight (degreeRoot C β)) (x - C.toWeight (degreeRoot C β)) := by
  have hp := rMatrix_nodePair hΘ
  have h1 : (1 : QuantumLoop C q) ∈
      adWeight C (qPow C q) (GarsideBaxter.Borel.loopK C q) (0 : I → ℤ) := by
    simp [mem_adWeight, C.toWeight_zero]
  have h := mem_span_tmul hΘ β
  generalize Θ β = X at h ⊢
  induction h using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hX
    have ha := mem_adWeight_of_mem_raisingSpan hp ha
    have hb := mem_adWeight_of_mem_loweringSpan hp hb
    have h1' := tripleEnd_mem ht ha hb h1
    have h2' := tripleEnd_mem ht ha h1 hb
    have h3' := tripleEnd_mem (a := 1) ht h1 ha hb
    simp only [C.toWeight_neg, C.toWeight_zero, add_zero, ← sub_eq_add_neg] at h1' h2' h3'
    exact ⟨h1', h2', h3'⟩
  | zero => simp only [map_zero, LinearMap.zero_apply, zero_mem, and_self]
  | add X Y _ _ hX hY =>
    simp only [map_add, LinearMap.add_apply]
    exact ⟨add_mem hX.1 hY.1, add_mem hX.2.1 hY.2.1, add_mem hX.2.2 hY.2.2⟩
  | smul r X _ hX =>
    simp only [map_smul, LinearMap.smul_apply]
    exact ⟨Submodule.smul_mem _ r hX.1, Submodule.smul_mem _ r hX.2.1,
      Submodule.smul_mem _ r hX.2.2⟩

end Weights

/-- Operators that agree on the weight vectors are equal. -/
theorem ext_weightTensors
    (hV : ⨆ y : I → ℤ, Borel.weightSpace C q V (Borel.weightCharacter C q y) = ⊤)
    {f g : End ℂ ((V ⊗[ℂ] M) ⊗[ℂ] W)}
    (h : ∀ y z x, ∀ t ∈ weightTensors V M W y z x, f t = g t) : f = g := by
  refine TensorProduct.ext_threefold fun v u w => ?_
  refine LinearMap.congr_fun (ext_of_iSup_eq_top hV
    (f := f ∘ₗ (TensorProduct.mk ℂ _ _).flip w ∘ₗ (TensorProduct.mk ℂ _ _).flip u)
    (g := g ∘ₗ (TensorProduct.mk ℂ _ _).flip w ∘ₗ (TensorProduct.mk ℂ _ _).flip u)
    fun y v hv => ?_) v
  refine LinearMap.congr_fun (ext_of_iSup_eq_top M.typeOne.2
    (f := f ∘ₗ (TensorProduct.mk ℂ _ _).flip w ∘ₗ TensorProduct.mk ℂ _ _ v)
    (g := g ∘ₗ (TensorProduct.mk ℂ _ _).flip w ∘ₗ TensorProduct.mk ℂ _ _ v)
    fun z u hu => ?_) u
  exact LinearMap.congr_fun (ext_of_iSup_eq_top W.typeOne.2
    (f := f ∘ₗ TensorProduct.mk ℂ _ _ (v ⊗ₜ u)) (g := g ∘ₗ TensorProduct.mk ℂ _ _ (v ⊗ₜ u))
    fun x w hw => h y z x _ (Submodule.subset_span ⟨v, hv, u, hu, w, hw, rfl⟩)) w

/-- The weight spaces of a restriction span it. -/
theorem iSup_weightSpace_restrict (M : TypeOneModule C q) :
    ⨆ y : I → ℤ, Borel.weightSpace C q (Borel.restrict C q M) (Borel.weightCharacter C q y) =
      ⊤ := by
  simp_rw [Baxter.weightSpace_restrict, ← Submodule.map_iSup]
  rw [M.typeOne.2, Submodule.map_top, LinearEquiv.range]

section RMatrix

variable {h : ℂ} {R : ∀ V : ModuleCat.{0} (borel C q),
    (⨆ y : I → ℤ, Borel.weightSpace C q V (Borel.weightCharacter C q y)) = ⊤ →
      ∀ W : TypeOneModule C q, (Option I → ℕ) → End ℂ (V ⊗[ℂ] W)}
  {V : ModuleCat.{0} (borel C q)} {M W : TypeOneModule C q}

/-- Two operators that agree up to a factor on two of the factors. -/
theorem pair_apply_eq_smul {y z x : I → ℤ} {t : (V ⊗[ℂ] M) ⊗[ℂ] W}
    (ht : t ∈ weightTensors V M W y z x) (c : ℂ) :
    (∀ {f g : End ℂ (V ⊗[ℂ] M)},
      (∀ v ∈ Borel.weightSpace C q V (Borel.weightCharacter C q y), ∀ u ∈ weightSpace C q M z,
        f (v ⊗ₜ u) = c • g (v ⊗ₜ u)) → firstPair f t = c • firstPair g t) ∧
    (∀ {f g : End ℂ (V ⊗[ℂ] W)},
      (∀ v ∈ Borel.weightSpace C q V (Borel.weightCharacter C q y), ∀ w ∈ weightSpace C q W x,
        f (v ⊗ₜ w) = c • g (v ⊗ₜ w)) → outerPair f t = c • outerPair g t) ∧
    ∀ {f g : End ℂ (Borel.restrict C q M ⊗[ℂ] W)},
      (∀ u ∈ Borel.weightSpace C q (Borel.restrict C q M) (Borel.weightCharacter C q z),
        ∀ w ∈ weightSpace C q W x, f (u ⊗ₜ w) = c • g (u ⊗ₜ w)) →
          lastPair f t = c • lastPair g t := by
  refine ⟨fun {f g} h => LinearMap.eqOn_span (g := c • firstPair g) ?_ ht,
    fun {f g} h => LinearMap.eqOn_span (g := c • outerPair g) ?_ ht,
    fun {f g} h => LinearMap.eqOn_span (g := c • lastPair g) ?_ ht⟩
  · rintro _ ⟨v, hv, u, hu, w, hw, rfl⟩
    change f (v ⊗ₜ u) ⊗ₜ[ℂ] w = c • (g (v ⊗ₜ u) ⊗ₜ[ℂ] w)
    rw [h v hv u hu, TensorProduct.smul_tmul']
  · rintro _ ⟨v, hv, u, hu, w, hw, rfl⟩
    change TensorProduct.rightComm ℂ V W M (f (v ⊗ₜ w) ⊗ₜ[ℂ] u) =
      c • TensorProduct.rightComm ℂ V W M (g (v ⊗ₜ w) ⊗ₜ[ℂ] u)
    rw [h v hv w hw, ← TensorProduct.smul_tmul', map_smul]
  · rintro _ ⟨v, hv, u, hu, w, hw, rfl⟩
    have hu' : Baxter.toRestrict M u ∈
        Borel.weightSpace C q (Borel.restrict C q M) (Borel.weightCharacter C q z) := by
      rw [Baxter.weightSpace_restrict]
      exact ⟨u, hu, rfl⟩
    change (TensorProduct.assoc ℂ V M W).symm (v ⊗ₜ[ℂ]
        (TensorProduct.congr (Baxter.toRestrict M) (.refl ℂ W)).symm
          (f (Baxter.toRestrict M u ⊗ₜ w))) =
      c • (TensorProduct.assoc ℂ V M W).symm (v ⊗ₜ[ℂ]
        (TensorProduct.congr (Baxter.toRestrict M) (.refl ℂ W)).symm
          (g (Baxter.toRestrict M u ⊗ₜ w)))
    rw [h _ hu' w hw, map_smul, TensorProduct.tmul_smul, map_smul]

variable {e₀ : borel C q} {f₀ : QuantumLoop C q}
  {Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q}

/-- The R-matrix on two of the factors of weight vectors. -/
theorem pair_rMatrix (hf : ∀ (V : ModuleCat.{0} (borel C q)) hV (W : TypeOneModule C q)
      (β : Option I → ℕ) (y z : I → ℤ), ∀ v ∈ Borel.weightSpace C q V (Borel.weightCharacter C q y),
      ∀ w ∈ weightSpace C q W z, R V hV W β (v ⊗ₜ w) =
        Complex.exp (-h * (weightPairing C y z : ℂ)) • pairEnd V W (Θ β) (v ⊗ₜ w))
    (hV : (⨆ y : I → ℤ, Borel.weightSpace C q V (Borel.weightCharacter C q y)) = ⊤)
    {y z x : I → ℤ} {t : (V ⊗[ℂ] M) ⊗[ℂ] W} (ht : t ∈ weightTensors V M W y z x)
    (β : Option I → ℕ) :
    firstPair (R V hV M β) t = Complex.exp (-h * (weightPairing C y z : ℂ)) •
        tripleEnd V M W (firstLeg C q (Θ β)) t ∧
      outerPair (R V hV W β) t = Complex.exp (-h * (weightPairing C y x : ℂ)) •
        tripleEnd V M W (outerLeg C q (Θ β)) t ∧
      lastPair (R _ (iSup_weightSpace_restrict M) W β) t =
        Complex.exp (-h * (weightPairing C z x : ℂ)) •
          tripleEnd V M W (lastLeg C q (Θ β)) t := by
  rw [← (pair_pairEnd _).1, ← (pair_pairEnd _).2.1, ← (pair_pairEnd _).2.2]
  exact ⟨(pair_apply_eq_smul ht _).1 (hf V hV M β y z),
    (pair_apply_eq_smul ht _).2.1 (hf V hV W β y x),
    (pair_apply_eq_smul ht _).2.2 (hf _ (iSup_weightSpace_restrict M) W β z x)⟩

/-- **The Yang–Baxter equation** `R₁₂ R₁₃ R₂₃ = R₂₃ R₁₃ R₁₂` of the universal R-matrix on
`(V ⊗ M) ⊗ W`, by degrees. -/
theorem yangBaxter (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
    (hR : IsRMatrixFamily C q h R)
    (hV : (⨆ y : I → ℤ, Borel.weightSpace C q V (Borel.weightCharacter C q y)) = ⊤)
    (m n : Option I → ℕ) :
    ∑ β ∈ Finset.Iic (m ⊓ n), firstPair (R V hV M (m - β)) * outerPair (R V hV W β) *
        lastPair (R _ (iSup_weightSpace_restrict M) W (n - β)) =
      ∑ β ∈ Finset.Iic (m ⊓ n), lastPair (R _ (iSup_weightSpace_restrict M) W (n - β)) *
        outerPair (R V hV W β) * firstPair (R V hV M (m - β)) := by
  obtain ⟨hh, Θ, ⟨e₀, f₀, hp, h0, hd, hi⟩, hf⟩ := hR
  have hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ := ⟨hp, h0, hd, fun β o => (hi β o).1⟩
  have hf' : ∀ (V : ModuleCat.{0} (borel C q)) hV (W : TypeOneModule C q) (β : Option I → ℕ)
      (y z : I → ℤ), ∀ v ∈ Borel.weightSpace C q V (Borel.weightCharacter C q y),
      ∀ w ∈ weightSpace C q W z, R V hV W β (v ⊗ₜ w) =
        Complex.exp (-h * (weightPairing C y z : ℂ)) • pairEnd V W (Θ β) (v ⊗ₜ w) :=
    fun V hV W β y z v hv w hw => by
      rw [hf V hV W β y v hv w, cartanFactor_apply_of_mem hq h y W hw, tmul_smul, map_smul]
      rfl
  have key := congrArg (tripleEnd V M W) (sum_firstLeg_mul hΘ
    ((isNodeSystem_of_isNodeZeroPair hC hind hq hp).detectsLowering hq) m n)
  refine ext_weightTensors hV fun y z x t ht => ?_
  have hsubl : ∀ y y' z, weightPairing C (y - y') z = weightPairing C y z - weightPairing C y' z :=
    fun y y' z => eq_sub_of_add_eq (by rw [← weightPairing_add_left, sub_add_cancel])
  have hsubr : ∀ y z z', weightPairing C y (z - z') = weightPairing C y z - weightPairing C y z' :=
    fun y z z' => eq_sub_of_add_eq (by rw [← weightPairing_add_right, sub_add_cancel])
  have hnegl : ∀ y z, weightPairing C (-y) z = -weightPairing C y z := fun y z => by
    rw [neg_eq_zero_sub, hsubl, ← sub_self y, hsubl, sub_self, zero_sub]
  have hsymm : ∀ y μ, weightPairing C y (C.toWeight μ) = weightPairing C (C.toWeight μ) y :=
    fun y μ => by rw [weightPairing_toWeight_right hC, weightPairing_toWeight hC]
  have hK := fun μ {y z x t} (ht : t ∈ weightTensors V M W y z x) =>
    (tripleEnd_torus ht μ).trans (congrArg (· • t)
      (show _ = Complex.exp (h * (weightPairing C (C.toWeight μ) z : ℂ)) by
        rw [weightPairing_toWeight hC, Rat.cast_intCast, mul_comm, Complex.exp_int_mul, hh,
          Units.val_zpow_eq_zpow_val, CartanDatum.form]
        congr 2
        funext i
        ring))
  have hleft : ∀ α β γ, (firstPair (R V hV M α) * outerPair (R V hV W β) *
      lastPair (R _ (iSup_weightSpace_restrict M) W γ) : End ℂ ((V ⊗[ℂ] M) ⊗[ℂ] W)) t =
        Complex.exp (-h * (weightPairing C y z + weightPairing C y x + weightPairing C z x : ℚ)) •
          tripleEnd V M W (firstLeg C q (Θ α) * (outerLeg C q (Θ β) *
            triple 1 (torus C q (-degreeRoot C β)) 1) * lastLeg C q (Θ γ)) t := fun α β γ => by
    have h1 := (tripleEnd_leg_mem ht hΘ γ).2.2
    have h2 := (tripleEnd_leg_mem h1 hΘ β).2.1
    simp only [map_mul, End.mul_apply]
    rw [(pair_rMatrix hf' hV ht γ).2.2, map_smul, map_smul, (pair_rMatrix hf' hV h1 β).2.1,
      map_smul, (pair_rMatrix hf' hV h2 α).1, hK _ h1, map_smul, map_smul,
      smul_smul, smul_smul, smul_smul]
    rw [C.toWeight_neg, hnegl, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    refine congrArg (Complex.exp · • _) ?_
    simp only [weightPairing_add_left, weightPairing_add_right, hsubr, Rat.cast_add, Rat.cast_sub,
      Rat.cast_neg]
    ring
  have hright : ∀ α β γ, (lastPair (R _ (iSup_weightSpace_restrict M) W γ) *
      outerPair (R V hV W β) * firstPair (R V hV M α) : End ℂ ((V ⊗[ℂ] M) ⊗[ℂ] W)) t =
        Complex.exp (-h * (weightPairing C y z + weightPairing C y x + weightPairing C z x : ℚ)) •
          tripleEnd V M W (lastLeg C q (Θ γ) * (outerLeg C q (Θ β) *
            triple 1 (torus C q (degreeRoot C β)) 1) * firstLeg C q (Θ α)) t := fun α β γ => by
    have h1 := (tripleEnd_leg_mem ht hΘ α).1
    have h2 := (tripleEnd_leg_mem h1 hΘ β).2.1
    simp only [map_mul, End.mul_apply]
    rw [(pair_rMatrix hf' hV ht α).1, map_smul, map_smul, (pair_rMatrix hf' hV h1 β).2.1,
      map_smul, (pair_rMatrix hf' hV h2 γ).2.2, hK _ h1, map_smul, map_smul,
      smul_smul, smul_smul, smul_smul]
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    refine congrArg (Complex.exp · • _) ?_
    simp only [weightPairing_add_left, hsubl, hsubr, Rat.cast_add, Rat.cast_sub,
      hsymm _ (degreeRoot C β)]
    ring
  rw [LinearMap.sum_apply, LinearMap.sum_apply, Finset.sum_congr rfl fun β _ => hleft _ β _,
    Finset.sum_congr rfl fun β _ => hright _ β _, ← Finset.smul_sum, ← Finset.smul_sum]
  rw [map_sum, map_sum] at key
  rw [← LinearMap.sum_apply, ← LinearMap.sum_apply, key]

end RMatrix

end Checks.QuantumAffine
