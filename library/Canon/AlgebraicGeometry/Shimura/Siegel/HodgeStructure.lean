import Canon.LinearAlgebra.SymplecticGroup.Similitude
import Canon.AlgebraicGeometry.HodgeStructure.Basic
import Canon.AlgebraicGeometry.AbelianVariety.ComplexTorus
import Canon.AlgebraicGeometry.AbelianVariety.ExponentialMap
import Canon.AlgebraicGeometry.Shimura.SiegelModular

noncomputable section

universe u

open CategoryTheory MonoidalCategory TensorProduct AlgebraicGeometry TopologicalSpace Opposite
open LinearMap (BilinForm GeneralLinearGroup)
open LinearMap.BilinForm (similitudeGroup)

local notation "𝔸f" => IsDedekindDomain.FiniteAdeleRing ℤ ℚ

namespace LinearMap.BilinForm

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A submodule `W` is totally isotropic for `ψ` if `ψ(W, W) = 0`: `W ⊆ W^⊥`.
See more: clay-harmonic-analysis-trace-formula, p.315, prose.
See more: milne-intro-shimura-varieties, p. 67, prose.
Catalogue: nt-def-totally-isotropic-subspace. -/
def IsTotallyIsotropic (ψ : BilinForm R M) (W : Submodule R M) : Prop := W ≤ ψ.orthogonal W

section BaseChange

variable {V A B : Type*} [AddCommGroup V] [Module R V] [CommRing A] [Algebra R A] [CommRing B]
  [Algebra R B]

/-- Base change of endomorphisms along `f : A → B`: `g ↦ g_B`, `g_B(b ⊗ v) = b · (f ⊗ 1)(g(1 ⊗ v))`
on `B ⊗_R V`, the map `End_A(V_A) → End_B(V_B)` of the functor of points of `End(V)`. Auxiliary.
See more: clay-harmonic-analysis-trace-formula, p.316, prose.
See more: milne-intro-shimura-varieties, p. 69, prose.
Catalogue: nt-con-shimura-datum-of-a-symplectic-space-siegel-shimura-datum. -/
def endBaseChange (f : A →ₐ[R] B) : Module.End A (A ⊗[R] V) →* Module.End B (B ⊗[R] V) :=
  have hF (a : A) (y : A ⊗[R] V) :
      f.toLinearMap.rTensor V (a • y) = f a • f.toLinearMap.rTensor V y := by
    induction y using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero]
    | tmul a' v => simp only [smul_tmul', smul_eq_mul, rTensor_tmul, AlgHom.toLinearMap_apply,
        map_mul]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  have nat (g : Module.End A (A ⊗[R] V)) (x : A ⊗[R] V) :
      ((f.toLinearMap.rTensor V ∘ₗ g.restrictScalars R ∘ₗ TensorProduct.mk R A V 1).liftBaseChange
        B) (f.toLinearMap.rTensor V x) = f.toLinearMap.rTensor V (g x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a v =>
      have e : a ⊗ₜ[R] v = a • ((1 : A) ⊗ₜ[R] v) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [LinearMap.rTensor_tmul, LinearMap.liftBaseChange_tmul, e, map_smul, hF]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  { toFun g :=
      (f.toLinearMap.rTensor V ∘ₗ g.restrictScalars R ∘ₗ TensorProduct.mk R A V 1).liftBaseChange B
    map_one' := by
      ext v
      simp only [AlgebraTensorModule.curry_apply, curry_apply, coe_restrictScalars,
        liftBaseChange_tmul, coe_comp, Function.comp_apply, mk_apply, Module.End.one_apply,
        rTensor_tmul, AlgHom.toLinearMap_apply, map_one, one_smul]
    map_mul' g h := by
      ext v
      simp only [AlgebraTensorModule.curry_apply, curry_apply, coe_restrictScalars,
        liftBaseChange_tmul, coe_comp, Function.comp_apply, mk_apply, Module.End.mul_apply,
        one_smul, nat] }

/-- `GSp(ψ)(A) → GSp(ψ)(B)`, `(g, ν) ↦ (g_B, f(ν))`: the maps of the functor of points
`A ↦ GSp(ψ_A)` of the group scheme `G(ψ) = GSp(ψ)` over `R` along `f : A → B`.
See more: clay-harmonic-analysis-trace-formula, p.316, prose.
See more: milne-intro-shimura-varieties, p. 69, prose.
Catalogue: nt-con-shimura-datum-of-a-symplectic-space-siegel-shimura-datum. -/
def similitudeGroup.baseChangeMap (ψ : BilinForm R V) (f : A →ₐ[R] B) :
    similitudeGroup (ψ.baseChange A) →* similitudeGroup (ψ.baseChange B) :=
  have hψ (x y : A ⊗[R] V) : ψ.baseChange B (f.toLinearMap.rTensor V x)
      (f.toLinearMap.rTensor V y) = f (ψ.baseChange A x y) := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
    | tmul a v =>
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add y y' hy hy' => simp only [map_add, hy, hy']
      | tmul b w => simp only [rTensor_tmul, AlgHom.toLinearMap_apply, baseChange_tmul, map_smul,
          map_mul]
  have hsim (g : similitudeGroup (ψ.baseChange A)) (x y : B ⊗[R] V) :
      ψ.baseChange B (endBaseChange f (g.1.1 : Module.End A (A ⊗[R] V)) x)
        (endBaseChange f (g.1.1 : Module.End A (A ⊗[R] V)) y) =
        f g.1.2 * ψ.baseChange B x y := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply, mul_zero]
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx', mul_add]
    | tmul b v =>
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero, mul_zero]
      | add y y' hy hy' => simp only [map_add, hy, hy', mul_add]
      | tmul b' w =>
        change ψ.baseChange B (b • _) (b' • _) = _
        simp only [coe_comp, coe_restrictScalars, Function.comp_apply, mk_apply, map_smul,
          smul_apply, hψ, g.2 _ _, baseChange_tmul, mul_one, Algebra.mul_smul_comm, smul_eq_mul]
        congr 1
        ring
  (((Units.map (endBaseChange f)).prodMap (Units.map (f : A →* B))).comp
    (similitudeGroup _).subtype).codRestrict _ fun g => hsim g

end BaseChange

variable {M : Type*} [AddCommGroup M] [Module ℝ M] (ψ : BilinForm ℝ M)

/-- `h_J : ℂˣ → GSp(ψ)(ℝ)`, `h_J(a + bi) = (a + bJ, a² + b²)`, for `J² = -1` preserving `ψ`.
See more: clay-harmonic-analysis-trace-formula, p.316, prose.
See more: milne-intro-shimura-varieties, p. 69, prose.
Catalogue: nt-con-shimura-datum-of-a-symplectic-space-siegel-shimura-datum. -/
def siegelHodgeHom {J : Module.End ℝ M} (hJ : J * J = -1) (hψ : ∀ u v, ψ (J u) (J v) = ψ u v) :
    ℂˣ →* similitudeGroup ψ :=
  have key (x y : ℂ) : (x.re • 1 + x.im • J) * (y.re • 1 + y.im • J) = (x * y).re • 1 +
      (x * y).im • J := by
    simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hJ, Complex.mul_re,
      Complex.mul_im, sub_smul, add_smul, smul_neg]
    abel
  have one : ((1 : ℂ).re • 1 + (1 : ℂ).im • J : Module.End ℝ M) = 1 := by
    simp only [Complex.one_re, one_smul, Complex.one_im, zero_smul, add_zero]
  { toFun z := ⟨(⟨(z : ℂ).re • 1 + (z : ℂ).im • J, (z⁻¹ : ℂ).re • 1 + (z⁻¹ : ℂ).im • J,
        by rw [key, mul_inv_cancel₀ z.ne_zero, one], by rw [key, inv_mul_cancel₀ z.ne_zero, one]⟩,
      Units.mk0 (Complex.normSq z)
        (by simp only [ne_eq, map_eq_zero, Units.ne_zero, not_false_eq_true])), by
      intro u v
      have hanti : ψ (J u) v = -ψ u (J v) := by
        have h := hψ u (J v)
        rw [← Module.End.mul_apply J J, hJ] at h
        simp only [LinearMap.neg_apply, Module.End.one_apply, map_neg] at h
        linarith
      simp only [Units.val_mk0, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
        map_add, map_smul, smul_eq_mul, hψ, hanti, Complex.normSq_apply]
      ring⟩
    map_one' := Subtype.ext (Prod.ext (Units.ext one) (Units.ext (by
      simp only [Units.val_one, map_one, Units.mk0_one, OneMemClass.coe_one, Prod.snd_one])))
    map_mul' z w := Subtype.ext (Prod.ext (Units.ext (key z w).symm) (Units.ext (by
      simp only [Units.val_mul, map_mul, Units.mk0_mul, Units.val_mk0, Complex.inv_re,
        Complex.inv_im, MulMemClass.mk_mul_mk, Prod.mk_mul_mk]))) }

/-- The Siegel domain `X(ψ)`: the `h_J` for `J ∈ X = X⁺ ⊔ X⁻` (`ψ_J` definite), a
`GSp(ψ)(ℝ)`-conjugacy class when `ψ` is symplectic; `(G(ψ), X(ψ))` is the Siegel Shimura datum.
See more: clay-harmonic-analysis-trace-formula, p.316, prose.
See more: milne-intro-shimura-varieties, p. 69, prose.
Catalogue: nt-con-shimura-datum-of-a-symplectic-space-siegel-shimura-datum. -/
def siegelDomain : Set (ℂˣ →* similitudeGroup ψ) :=
  {h | ∃ (J : Module.End ℝ M) (hJ : J * J = -1) (hψ : ∀ u v, ψ (J u) (J v) = ψ u v),
    J ∈ definiteComplexStructures ψ ∧ h = siegelHodgeHom ψ hJ hψ}

/-- `X(ψ)⁺`: the `h_J` for `J ∈ X⁺` (`ψ(u, Ju) > 0`), of the connected datum `(S(ψ), X(ψ)⁺)`.
See more: clay-harmonic-analysis-trace-formula, p.316, prose.
See more: milne-intro-shimura-varieties, p. 69, prose.
Catalogue: nt-con-shimura-datum-of-a-symplectic-space-siegel-shimura-datum. -/
def siegelDomainPlus : Set (ℂˣ →* similitudeGroup ψ) :=
  {h | ∃ (J : Module.End ℝ M) (hJ : J * J = -1) (hψ : ∀ u v, ψ (J u) (J v) = ψ u v),
    J ∈ posComplexStructures ψ ∧ h = siegelHodgeHom ψ hJ hψ}

/-- The conjugation action of `GSp(ψ)(ℝ)` on `X(ψ)`, `γ · h = γ h γ⁻¹`: for `γ = (g, ν)`,
`γ h_J γ⁻¹ = h_{gJg⁻¹}`, and `gJg⁻¹` lies in `X⁺` or `X⁻` as `J` does when `ν > 0`, in the other
when `ν < 0`.
See more: clay-harmonic-analysis-trace-formula, p.316, prose.
See more: milne-intro-shimura-varieties, p. 69, prose.
Catalogue: nt-con-shimura-datum-of-a-symplectic-space-siegel-shimura-datum. -/
instance siegelDomain.instMulAction : MulAction (similitudeGroup ψ) (siegelDomain ψ) where
  smul γ h := ⟨(MulAut.conj γ).toMonoidHom.comp h.1, by
    obtain ⟨J, hJ, hψ, hX, hh⟩ := h.2
    let g : Module.End ℝ M := γ.1.1
    let g' : Module.End ℝ M := (γ⁻¹ : similitudeGroup ψ).1.1
    have hgg' : g * g' = 1 := Units.mul_inv γ.1.1
    have hg'g : g' * g = 1 := Units.inv_mul γ.1.1
    have hγ : ∀ u v, ψ (g u) (g v) = γ.1.2 * ψ u v := γ.2
    have hγ' : ∀ u v, ψ (g' u) (g' v) = (γ⁻¹ : similitudeGroup ψ).1.2 * ψ u v := (γ⁻¹).2
    have hν : ((γ⁻¹ : similitudeGroup ψ).1.2 : ℝ) * γ.1.2 = 1 := Units.inv_mul γ.1.2
    have hu (u : M) : g (g' u) = u := by rw [← Module.End.mul_apply, hgg', Module.End.one_apply]
    have hJ' : (g * J * g') * (g * J * g') = -1 := by
      have e : g * J * g' * (g * J * g') = g * (J * (g' * g) * J) * g' := by
        simp only [mul_assoc]
      rw [e, hg'g, mul_one, hJ, mul_neg_one, neg_mul, hgg']
    have hψ' : ∀ u v, ψ ((g * J * g') u) ((g * J * g') v) = ψ u v := by
      intro u v
      simp only [Module.End.mul_apply]
      rw [hγ, hψ, hγ', ← mul_assoc, mul_comm (γ.1.2 : ℝ), hν, one_mul]
    have hdef : ∀ u, ψ u ((g * J * g') u) = γ.1.2 * ψ (g' u) (J (g' u)) := by
      intro u
      have e := hγ (g' u) (J (g' u))
      rwa [hu] at e
    have hne : ∀ u : M, u ≠ 0 → g' u ≠ 0 := fun u hu0 h0 => hu0 (by rw [← hu u, h0, map_zero])
    refine ⟨g * J * g', hJ', hψ', ?_, ?_⟩
    · rcases hX with ⟨-, -, hp⟩ | ⟨-, -, hn⟩ <;>
        rcases lt_or_gt_of_ne γ.1.2.ne_zero with hν0 | hν0
      · exact Or.inr ⟨hJ', hψ', fun u hu0 => by
          rw [hdef]; exact mul_neg_of_neg_of_pos hν0 (hp _ (hne u hu0))⟩
      · exact Or.inl ⟨hJ', hψ', fun u hu0 => by
          rw [hdef]; exact mul_pos hν0 (hp _ (hne u hu0))⟩
      · exact Or.inl ⟨hJ', hψ', fun u hu0 => by
          rw [hdef]; exact mul_pos_of_neg_of_neg hν0 (hn _ (hne u hu0))⟩
      · exact Or.inr ⟨hJ', hψ', fun u hu0 => by
          rw [hdef]; exact mul_neg_of_pos_of_neg hν0 (hn _ (hne u hu0))⟩
    · rw [hh]
      refine MonoidHom.ext fun z => Subtype.ext (Prod.ext (Units.ext ?_) (mul_inv_cancel_comm _ _))
      change g * ((z : ℂ).re • 1 + (z : ℂ).im • J) * g' = (z : ℂ).re • 1 + (z : ℂ).im • (g * J * g')
      rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_one,
        hgg']⟩
  one_smul h := Subtype.ext (MonoidHom.ext fun z => by
    change (MulAut.conj 1) (h.1 z) = h.1 z
    simp only [MulAut.conj_apply, one_mul, inv_one, mul_one])
  mul_smul γ δ h := Subtype.ext (MonoidHom.ext fun z => by
    change (MulAut.conj (γ * δ)) (h.1 z) = MulAut.conj γ (MulAut.conj δ (h.1 z))
    simp only [MulAut.conj_apply, mul_inv_rev, mul_assoc])

end LinearMap.BilinForm

namespace SiegelModularVariety

variable {V : Type} [AddCommGroup V] [Module ℚ V] (ψ : BilinForm ℚ V)

/-- The `ℚ`-group `G(ψ) = GSp(ψ)` of the Siegel datum as a functor of points,
`A ↦ GSp(ψ_A)` (`similitudeGroup (ψ.baseChange A)`), with the base-change maps.
See more: clay-harmonic-analysis-trace-formula, p.316, prose.
See more: milne-intro-shimura-varieties, p. 69, prose.
Catalogue: nt-con-shimura-datum-of-a-symplectic-space-siegel-shimura-datum. -/
def similitudeFunctor : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} where
  obj A := GrpCat.of (similitudeGroup (ψ.baseChange A))
  map f := GrpCat.ofHom (similitudeGroup.baseChangeMap ψ f.hom)
  map_id A := by
    ext g x
    · simp only [similitudeGroup.baseChangeMap, BilinForm.endBaseChange, CommAlgCat.hom_id,
        AlgHom.toLinearMap_id, LinearMap.rTensor_id, LinearMap.id_comp, ConcreteCategory.hom_ofHom,
        MonoidHom.codRestrict_apply, MonoidHom.coe_comp, MonoidHom.coe_prodMap,
        Subgroup.coe_subtype, Function.comp_apply, Prod.map_fst, Units.coe_map, MonoidHom.coe_mk,
        OneHom.coe_mk, AlgebraTensorModule.curry_apply, curry_apply, LinearMap.coe_restrictScalars,
        LinearMap.liftBaseChange_tmul, LinearMap.coe_comp, mk_apply, one_smul, GrpCat.hom_id,
        MonoidHom.id_apply]
    · rfl
  map_comp f f' := by
    ext g x
    · simp only [similitudeGroup.baseChangeMap, BilinForm.endBaseChange, CommAlgCat.hom_comp,
        AlgHom.comp_toLinearMap, ConcreteCategory.hom_ofHom, MonoidHom.codRestrict_apply,
        MonoidHom.coe_comp, MonoidHom.coe_prodMap, Subgroup.coe_subtype, Function.comp_apply,
        Prod.map_fst, Units.coe_map, MonoidHom.coe_mk, OneHom.coe_mk,
        AlgebraTensorModule.curry_apply, curry_apply, LinearMap.coe_restrictScalars,
        LinearMap.liftBaseChange_tmul, LinearMap.coe_comp, mk_apply, LinearMap.rTensor_comp_apply,
        one_smul, GrpCat.hom_comp]
    · rfl

/-- `G(ℚ) → G(ℝ)`, the map of `G(ψ)` along `ℚ → ℝ`.
See more: clay-harmonic-analysis-trace-formula, p.316, prose.
See more: milne-intro-shimura-varieties, p. 69, prose.
Catalogue: nt-con-shimura-datum-of-a-symplectic-space-siegel-shimura-datum. -/
def similitudeFunctor.toReal :
    (similitudeFunctor ψ).obj (.of ℚ ℚ) →* similitudeGroup (ψ.baseChange ℝ) :=
  ((similitudeFunctor ψ).map (CommAlgCat.ofHom (Algebra.ofId ℚ ℝ))).hom

/-- The action of `G(ℚ)` on `X(ψ_ℝ)` by conjugation through `G(ℚ) → G(ℝ)`, the action in
`Sh_K(G(ψ), X(ψ))(ℂ) = G(ℚ)\X × G(𝔸_f)/K` (`ShimuraDatum.ComplexPoints`).
See more: clay-harmonic-analysis-trace-formula, p.316, prose.
See more: milne-intro-shimura-varieties, p. 69, prose.
Catalogue: nt-con-shimura-datum-of-a-symplectic-space-siegel-shimura-datum. -/
instance instMulActionSiegelDomain :
    MulAction ((similitudeFunctor ψ).obj (.of ℚ ℚ)) (ψ.baseChange ℝ).siegelDomain :=
  MulAction.compHom _ (similitudeFunctor.toReal ψ)

/-- A triple `((W, h), s, ηK)` of `H_K`: a rational Hodge structure of type `{(-1,0),(0,-1)}`,
`s` with `±s` a polarization, and a `K`-orbit `{η ∘ k}` of `η : V(𝔸_f) ≅ W(𝔸_f)`, `s ∘ η = cψ`.
See more: clay-harmonic-analysis-trace-formula, p.316, prose.
See more: milne-intro-shimura-varieties, p. 70, prose.
Catalogue: nt-def-the-moduli-set-h-k-of-polarized-rational-hodge-structures-wi. -/
structure HodgeTriple (K : Subgroup (similitudeGroup (ψ.baseChange 𝔸f))) where
  /-- The rational Hodge structure `(W, h)`. -/
  W : RationalHodgeStructure.{0}
  /-- `(W, h)` has type `{(-1,0),(0,-1)}`. -/
  type_subset : W.hodge.type ⊆ {(-1, 0), (0, -1)}
  /-- The form `s`. -/
  s : BilinForm ℚ W
  /-- `s` or `-s` polarizes `(W, h)`. -/
  isPolarization : W.hodge.IsPolarization (-1) s ∨ W.hodge.IsPolarization (-1) (-s)
  /-- The class `ηK`. -/
  level : Set (𝔸f ⊗[ℚ] V ≃ₗ[𝔸f] 𝔸f ⊗[ℚ] W)
  /-- `ηK = {η ∘ k | k ∈ K}` with `s(ηx, ηy) = c ψ(x, y)`, `c ∈ 𝔸_f^×`. -/
  level_eq : ∃ η : 𝔸f ⊗[ℚ] V ≃ₗ[𝔸f] 𝔸f ⊗[ℚ] W, (∃ c : 𝔸fˣ,
    ∀ x y, s.baseChange 𝔸f (η x) (η y) = c * ψ.baseChange 𝔸f x y) ∧
    level = {η' | ∃ k ∈ K, η' = (k : similitudeGroup _).1.1.toLinearEquiv.trans η}

variable {ψ} {K : Subgroup (similitudeGroup (ψ.baseChange 𝔸f))}

/-- An isomorphism of triples: `b : (W, h) ≅ (W', h')` of Hodge structures with `s' ∘ b = c s`,
`c ∈ ℚ^×`, and `b ∘ ηK = η'K`.
See more: clay-harmonic-analysis-trace-formula, p.316, prose.
See more: milne-intro-shimura-varieties, p. 70, prose.
Catalogue: nt-def-the-moduli-set-h-k-of-polarized-rational-hodge-structures-wi. -/
def HodgeTriple.Iso (T T' : HodgeTriple ψ K) : Prop :=
  ∃ b : T.W ≃ₗ[ℚ] T'.W,
    (∀ pq x, x ∈ T.W.hodge.component pq ↔ b.baseChange ℚ ℂ _ _ x ∈ T'.W.hodge.component pq) ∧
    (∃ c : ℚˣ, ∀ x y, T'.s (b x) (b y) = c * T.s x y) ∧
    ∀ η ∈ T.level, η.trans (b.baseChange ℚ 𝔸f _ _) ∈ T'.level

variable (ψ K) in
/-- `H_K`: the set of isomorphism classes of triples `((W, h), s, ηK)`.
See more: clay-harmonic-analysis-trace-formula, p.316, prose.
See more: milne-intro-shimura-varieties, p. 70, prose.
Catalogue: nt-def-the-moduli-set-h-k-of-polarized-rational-hodge-structures-wi. -/
def HodgeModuli : Type 1 := Quot (HodgeTriple.Iso (ψ := ψ) (K := K))

end SiegelModularVariety

namespace ComplexTorus

/-- The integral Hodge structure of weight `-1` on `H₁(V/Λ, ℤ) = Λ`: with `e : ℂ ⊗ Λ → V`,
`z ⊗ λ ↦ zλ`, `V^{0,-1} = ker e`, `V^{-1,0} = {x | e(x̄) = 0}`, other `V^{p,q} = 0`.
See more: clay-harmonic-analysis-trace-formula, p. 319, prose.
See more: milne-intro-shimura-varieties, p. 73, prose.
Catalogue: nt-con-integral-hodge-structure-on-h-1-of-a-complex-torus. -/
def hodgeStructureH1 (X : ComplexTorus.{u}) : HodgeStructure ℤ X.L :=
  let a : ℂ ⊗[ℤ] X.L →ₗ[ℂ] X.V := X.L.subtype.liftBaseChange ℂ
  let c := TensorProduct.complexConj ℤ X.L
  have hc (z : ℂ) (x) : c (z • x) = starRingEnd ℂ z • c x := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero]
    | tmul w v =>
      simp only [c, complexConj, smul_tmul', smul_eq_mul, map_tmul, AlgEquiv.toLinearMap_apply,
        AlgEquiv.coe_restrictScalars, Complex.conjAe_coe, map_mul, LinearMap.id_coe, id_eq]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  have hcc (x) : c (c x) = x := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul w v =>
      simp only [c, complexConj, map_tmul, AlgEquiv.toLinearMap_apply,
        AlgEquiv.coe_restrictScalars, Complex.conjAe_coe, LinearMap.id_coe, id_eq,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hc1 (v : X.L) : c (1 ⊗ₜ v) = 1 ⊗ₜ v := by
    simp only [c, complexConj, map_tmul, AlgEquiv.toLinearMap_apply, map_one, LinearMap.id_coe,
      id_eq]
  let P : Submodule ℂ (ℂ ⊗[ℤ] X.L) :=
    { carrier := {x | a (c x) = 0}
      add_mem' := fun hx hy => by simp_all only [Set.mem_ofPred_eq, map_add, add_zero]
      zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]
      smul_mem' := fun z x hx => by
        simp only [Set.mem_ofPred_eq] at hx ⊢
        rw [hc, map_smul, hx, smul_zero] }
  have hdisj : Disjoint P (LinearMap.ker a) := by
    obtain ⟨⟨r, e, he, hL⟩, -⟩ := X.isFull
    let bL := (Module.Basis.span (he.restrict_scalars' ℤ)).map (LinearEquiv.ofEq _ _ hL)
    let B := Algebra.TensorProduct.basis ℂ bL
    have hae (j) : a (B j) = e j := by
      simp only [B, bL, a, Algebra.TensorProduct.basis_apply, Module.Basis.map_apply,
        Module.Basis.span_apply, LinearMap.liftBaseChange_tmul, Submodule.subtype_apply,
        LinearEquiv.coe_ofEq_apply, one_smul]
    have hce (j) : c (B j) = B j := by rw [Algebra.TensorProduct.basis_apply, hc1]
    rw [Submodule.disjoint_def]
    intro x hx hx'
    obtain ⟨k, rfl⟩ : ∃ k : Fin r → ℂ, x = ∑ j, k j • B j := ⟨B.repr x, (B.sum_repr x).symm⟩
    have h1 : a (∑ j, k j • B j) = ∑ j, k j • e j := by simp only [map_sum, map_smul, hae]
    have h2 : a (c (∑ j, k j • B j)) = ∑ j, starRingEnd ℂ (k j) • e j := by
      simp only [map_sum, hc, hce, map_smul, hae]
    have hx1 : ∑ j, k j • e j = 0 := h1 ▸ hx'
    have hx2 : ∑ j, starRingEnd ℂ (k j) • e j = 0 := h2 ▸ hx
    have hre := Fintype.linearIndependent_iff.1 he (fun j => 2 * (k j).re) (by
      simp only [← Complex.coe_smul, ← Complex.add_conj, add_smul, Finset.sum_add_distrib, hx1,
        hx2, add_zero])
    have him := Fintype.linearIndependent_iff.1 he (fun j => 2 * (k j).im) (by
      have h3 : Complex.I • ∑ j, ((2 * (k j).im : ℝ) : ℂ) • e j = 0 := by
        simp only [Finset.smul_sum, smul_smul, mul_comm Complex.I, ← Complex.sub_conj, sub_smul,
          Finset.sum_sub_distrib, hx1, hx2, sub_zero]
      simpa only [smul_eq_zero, Complex.I_ne_zero, false_or, Complex.coe_smul] using h3)
    have hk (j) : k j = 0 := Complex.ext
      (by simpa only [Complex.zero_re, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] using hre j)
      (by simpa only [Complex.zero_im, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] using him j)
    simp only [hk, zero_smul, Finset.sum_const_zero]
  have hreal (w : X.V) : ∃ u, a u = w ∧ c u = u := by
    have hw : w ∈ Submodule.span ℝ (X.L : Set X.V) := X.isFull.2 ▸ Submodule.mem_top
    induction hw using Submodule.span_induction with
    | mem w hw =>
      exact ⟨1 ⊗ₜ ⟨w, hw⟩, by simp only [a, LinearMap.liftBaseChange_tmul,
        Submodule.subtype_apply, one_smul], hc1 _⟩
    | zero => exact ⟨0, map_zero _, map_zero _⟩
    | add w w' _ _ hw hw' =>
      obtain ⟨u, hu, hu'⟩ := hw
      obtain ⟨v, hv, hv'⟩ := hw'
      exact ⟨u + v, by rw [map_add, hu, hv], by rw [map_add, hu', hv']⟩
    | smul t w _ hw =>
      obtain ⟨u, hu, hu'⟩ := hw
      exact ⟨(t : ℂ) • u, by rw [map_smul, hu, Complex.coe_smul], by
        rw [hc, hu', Complex.conj_ofReal]⟩
  have hsup : P ⊔ LinearMap.ker a = ⊤ := by
    refine eq_top_iff.2 fun x _ => Submodule.mem_sup.2 ?_
    obtain ⟨u, hu, hcu⟩ := hreal (a x)
    obtain ⟨v, hv, hcv⟩ := hreal (Complex.I • a x)
    refine ⟨(1 / 2 : ℂ) • (u - Complex.I • v), ?_, x - (1 / 2 : ℂ) • (u - Complex.I • v), ?_,
      add_sub_cancel _ _⟩
    · show a (c _) = 0
      rw [hc, map_sub, hc, hcu, hcv, Complex.conj_I, map_smul, map_sub, map_smul, hu, hv,
        neg_smul, sub_neg_eq_add, smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel,
        smul_zero]
    · rw [LinearMap.mem_ker, map_sub, map_smul, map_sub, map_smul, hu, hv, smul_smul,
        Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, ← two_smul ℂ (a x), smul_smul]
      norm_num
  { component := fun pq => if pq = (-1, 0) then P else if pq = (0, -1) then LinearMap.ker a else ⊥
    isInternal := by
      rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
      refine ⟨fun i => ?_, eq_top_iff.2 (hsup ▸ sup_le
        (le_iSup_of_le (-1, 0) (by simp only [Int.reduceNeg, ↓reduceIte, Std.le_refl]))
        (le_iSup_of_le (0, -1) (by simp only [Int.reduceNeg, Prod.mk.injEq, zero_eq_neg,
          one_ne_zero, neg_eq_zero, and_self, ↓reduceIte, Std.le_refl])))⟩
      by_cases h1 : i = (-1, 0)
      · subst h1
        dsimp only
        rw [if_pos rfl]
        refine hdisj.mono_right (iSup₂_le fun j hj => ?_)
        rw [if_neg hj]
        split_ifs <;> first | exact le_rfl | exact bot_le
      by_cases h2 : i = (0, -1)
      · subst h2
        dsimp only
        rw [if_neg (by norm_num), if_pos rfl]
        refine hdisj.symm.mono_right (iSup₂_le fun j hj => ?_)
        split_ifs <;> first | exact le_rfl | exact bot_le
      · simp only [h1, h2, if_false, disjoint_bot_left]
    conj_mem := fun p q x hx => by
      by_cases h1 : (p, q) = (-1, 0)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
        simp only [↓reduceIte] at hx
        rw [if_neg (by norm_num), if_pos rfl]
        exact hx
      by_cases h2 : (p, q) = (0, -1)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
        rw [if_neg (by norm_num), if_pos rfl] at hx
        rw [if_pos rfl]
        show a (c (c x)) = 0
        rw [hcc]
        exact hx
      · rw [if_neg h1, if_neg h2, Submodule.mem_bot] at hx
        rw [hx, map_zero]
        exact zero_mem _ }

end ComplexTorus

namespace AlgebraicGeometry

open MonObj

/-- The exponential uniformization of a complex abelian variety `A`: the exponential map
`exp : Tgt₀A → A(ℂ)`, a surjective homomorphism whose kernel `Λ` is a full lattice.
See more: clay-harmonic-analysis-trace-formula, p. 319, prose (paragraph beginning 'Conversely, ...'
after Theorem 6.7).
Catalogue: nt-con-exponential-uniformization-of-an-abelian-variety. -/
structure ExponentialUniformization (A : Over (Spec (.of ℂ))) [GrpObj A] [IsCommMonObj A]
    [IsAbelianVariety A] where
  /-- The tangent space `Tgt₀A`, with a norm to carry its topology. -/
  Lie : Type
  [normedAddCommGroup : NormedAddCommGroup Lie]
  [normedSpace : NormedSpace ℂ Lie]
  [finiteDimensional : FiniteDimensional ℂ Lie]
  /-- The vectors of `Lie` are the tangent vectors of `A` at `0`. -/
  tangent : Lie ≃+ Additive (tangentSpace A)
  /-- Their scalar multiples are the same. -/
  tangent_smul (c : ℂ) (v : Lie) : (tangent (c • v)).toMul = c • (tangent v).toMul
  /-- The exponential map `Tgt₀A → A(ℂ)`. -/
  exp : Lie →+ Additive (𝟙_ (Over (Spec (.of ℂ))) ⟶ A)
  /-- The differential of `exp` at `0` is the identity of `Tgt₀A`. -/
  isExponentialMap : IsExponentialMap (fun v => (tangent v).toMul) exp
  /-- `exp` is surjective. -/
  exp_surjective : Function.Surjective exp
  /-- `Λ = ker exp` is a full lattice in `Tgt₀A`. -/
  isFull : (AddSubgroup.toIntSubmodule exp.ker).IsFullRealLattice

namespace ExponentialUniformization

attribute [instance] normedAddCommGroup normedSpace finiteDimensional

variable {A : Over (Spec (.of ℂ))} [GrpObj A] [IsCommMonObj A] [IsAbelianVariety A]

/-- The complex torus `(Tgt₀A)/Λ` of the uniformization.
See more: clay-harmonic-analysis-trace-formula, p. 319, prose (paragraph beginning 'Conversely, ...'
after Theorem 6.7).
Catalogue: nt-con-exponential-uniformization-of-an-abelian-variety. -/
def torus (E : ExponentialUniformization A) : ComplexTorus.{0} :=
  ⟨E.Lie, AddSubgroup.toIntSubmodule E.exp.ker, E.isFull⟩

/-- The map `(Tgt₀A)/Λ → A(ℂ)` induced by `exp` (an isomorphism by `exp_surjective`).
See more: clay-harmonic-analysis-trace-formula, p. 319, prose (paragraph beginning 'Conversely, ...'
after Theorem 6.7).
Catalogue: nt-con-exponential-uniformization-of-an-abelian-variety. -/
def torusHom (E : ExponentialUniformization A) :
    E.torus →+ Additive (𝟙_ (Over (Spec (.of ℂ))) ⟶ A) :=
  QuotientAddGroup.lift _ E.exp fun _ hx => hx

end ExponentialUniformization

end AlgebraicGeometry

/-- A polarization of a variation of integral Hodge structures `(F, (h_s))`: a pairing
`ψ : F × F → ℤ`, given on stalks (`ψ_U(x, y) : s ↦ ψ_s(x_s, y_s)` locally constant, a section of
`ℤ_S`), with each `ψ_s` a polarization of `(F_s, h_s)` in its weight `n(s)`.
See more: clay-harmonic-analysis-trace-formula, §14, unnumbered, 'Review of local systems and
families of abelian varieties'.
See more: milne-intro-shimura-varieties, p. 122, unnumbered
Catalogue: nt-def-polarization-of-a-variation-of-hodge-structures. -/
structure VariationOfIntegralHodgeStructure.Polarization {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℂ E H}
    [I.Boundaryless] {S : TopCat.{0}} [ChartedSpace H S] [IsManifold I ⊤ S]
    (F : VariationOfIntegralHodgeStructure I S) where
  /-- The pairing `ψ_s` on the stalk `F_s`. -/
  form : ∀ s, BilinForm ℤ (F.sheaf.presheaf.stalk s)
  /-- For sections `x, y` over `U`, `s ↦ ψ_s(x_s, y_s)` is locally constant on `U`. -/
  isLocallyConstant : ∀ (U : Opens S) (x y : F.sheaf.presheaf.obj (op U)),
    IsLocallyConstant fun s : U => form s ((F.sheaf.presheaf.germ U s s.2).hom x)
      ((F.sheaf.presheaf.germ U s s.2).hom y)
  /-- `ψ_s` polarizes `(F_s, h_s)`. -/
  isPolarization : ∀ s, (F.hodge s).IsPolarization (F.weight s) (form s)
