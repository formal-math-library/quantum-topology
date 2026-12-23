import Canon.Lemmas.BandInsulator.LatticeMultiplier
import Canon.Lemmas.BandInsulator.TwistFrame

/-!
# Operators with Bloch symbols over a symmetry

A symmetry moves and conjugates lattice functions. Following it by a multiplier gives the operator
with a given matrix symbol over the symmetry; every semilinear operator with a Bloch symbol is one
of these, and they compose by the cocycle rule.

## Main definitions

* `AltlandZirnbauer.LatticeSymmetry.twistOp`: the motion of lattice functions by a symmetry.
* `AltlandZirnbauer.LatticeSymmetry.symbolOp`: the operator of a symbol over a symmetry.

## Main results

* `AltlandZirnbauer.LatticeSymmetry.hasBlochSymbol_symbolOp`: its symbol.
* `AltlandZirnbauer.LatticeSymmetry.exists_eq_symbolOp`: operators with symbols are of this form.
-/

noncomputable section

open KTheory MeasureTheory
open scoped InnerProductSpace Matrix

namespace AltlandZirnbauer.LatticeSymmetry

open FreeFermion (cj cjVec)

variable {d : ℕ} (σ : LatticeSymmetry d) {m m' m'' : ℕ}

/-- Whether a symmetry is antiunitary. -/
def anti (g : σ.sym) : Bool := decide (σ.antiunitary g = -1)

/-- Conjugation of scalars by a symmetry. -/
lemma signConj_anti (g : σ.sym) (z : ℂ) :
    signConj (σ.antiunitary g) z = bif σ.anti g then (starRingEnd ℂ) z else z := by
  rcases Int.units_eq_one_or (σ.antiunitary g) with e | e <;> simp [signConj, anti, e]

/-- The matrix form of a semilinear map on euclidean spaces. -/
def symbolMap (K : Matrix (Fin m') (Fin m) ℂ) (b : Bool) (v : EuclideanSpace ℂ (Fin m)) :
    EuclideanSpace ℂ (Fin m') :=
  WithLp.toLp 2 (K *ᵥ cjVec b v.ofLp)

/-- Conjugation of a value by a symmetry. -/
def conjValue (g : σ.sym) (v : EuclideanSpace ℂ (Fin m)) : EuclideanSpace ℂ (Fin m) :=
  WithLp.toLp 2 (cjVec (σ.anti g) v.ofLp)

/-- A component of a conjugated value. -/
lemma conjValue_apply (g : σ.sym) (v : EuclideanSpace ℂ (Fin m)) (i : Fin m) :
    σ.conjValue g v i = signConj (σ.antiunitary g) (v i) := by
  rw [signConj_anti]
  cases h : σ.anti g <;> simp [conjValue, h, cjVec]

/-- Conjugation keeps norms. -/
lemma norm_conjValue (g : σ.sym) (v : EuclideanSpace ℂ (Fin m)) : ‖σ.conjValue g v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [σ.conjValue_apply, signConj_anti]
  cases σ.anti g <;> simp

/-- A lattice function moved and conjugated by a symmetry. -/
def twistOp (g : σ.sym) (f : σ.LatticeSpace m) : σ.LatticeSpace m :=
  ⟨fun l => σ.conjValue g ((f : σ.translations → EuclideanSpace ℂ (Fin m))
      (σ.conjTranslation g⁻¹ l)), by
    let e : σ.translations ≃ σ.translations :=
      ⟨σ.conjTranslation g⁻¹, σ.conjTranslation g,
        fun l => by rw [conjTranslation_conjTranslation, mul_inv_cancel, conjTranslation_one],
        fun l => by rw [conjTranslation_conjTranslation, inv_mul_cancel, conjTranslation_one]⟩
    refine memℓp_gen ((((lp.memℓp f).summable (by norm_num)).comp_injective e.injective).congr
      fun l => ?_)
    simp only [Function.comp_apply, σ.norm_conjValue]
    rfl⟩

/-- The value of a moved lattice function. -/
lemma twistOp_apply (g : σ.sym) (f : σ.LatticeSpace m) (l : σ.translations) :
    (σ.twistOp g f : σ.translations → EuclideanSpace ℂ (Fin m)) l =
      σ.conjValue g ((f : σ.translations → EuclideanSpace ℂ (Fin m)) (σ.conjTranslation g⁻¹ l)) :=
  rfl

/-- A component of a moved lattice function. -/
lemma component_twistOp (g : σ.sym) (f : σ.LatticeSpace m) (i : Fin m) (l : σ.translations) :
    (σ.component i (σ.twistOp g f) : σ.translations → ℂ) l =
      signConj (σ.antiunitary g)
        ((σ.component i f : σ.translations → ℂ) (σ.conjTranslation g⁻¹ l)) :=
  σ.conjValue_apply g _ i

/-- Motion is additive. -/
lemma twistOp_add (g : σ.sym) (f f' : σ.LatticeSpace m) :
    σ.twistOp g (f + f') = σ.twistOp g f + σ.twistOp g f' := by
  refine σ.ext_component fun i => lp.ext (funext fun l => ?_)
  simp [component_twistOp]

/-- Motion is semilinear. -/
lemma twistOp_smul (g : σ.sym) (c : ℂ) (f : σ.LatticeSpace m) :
    σ.twistOp g (c • f) = signConj (σ.antiunitary g) c • σ.twistOp g f := by
  refine σ.ext_component fun i => lp.ext (funext fun l => ?_)
  simp [component_twistOp]

/-- Motion keeps norms. -/
lemma norm_twistOp (g : σ.sym) (f : σ.LatticeSpace m) : ‖σ.twistOp g f‖ = ‖f‖ := by
  let e : σ.translations ≃ σ.translations :=
    ⟨σ.conjTranslation g⁻¹, σ.conjTranslation g,
      fun l => by rw [conjTranslation_conjTranslation, mul_inv_cancel, conjTranslation_one],
      fun l => by rw [conjTranslation_conjTranslation, inv_mul_cancel, conjTranslation_one]⟩
  rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
  congr 1
  simp only [twistOp_apply, σ.norm_conjValue]
  exact e.tsum_eq (fun l => ‖(f : σ.translations → EuclideanSpace ℂ (Fin m)) l‖ ^ _)

/-- Motions compose. -/
lemma twistOp_twistOp (g h : σ.sym) (f : σ.LatticeSpace m) :
    σ.twistOp g (σ.twistOp h f) = σ.twistOp (g * h) f := by
  refine σ.ext_component fun i => lp.ext (funext fun l => ?_)
  rw [component_twistOp, component_twistOp, component_twistOp, map_mul, mul_inv_rev,
    conjTranslation_conjTranslation]
  rcases Int.units_eq_one_or (σ.antiunitary g) with e | e <;>
    rcases Int.units_eq_one_or (σ.antiunitary h) with e' | e' <;> simp [e, e', signConj]

/-- A translation does not move lattice functions. -/
lemma twistOp_translation (n : σ.translations) (f : σ.LatticeSpace m) :
    σ.twistOp (n : σ.sym) f = f := by
  refine σ.ext_component fun i => lp.ext (funext fun l => ?_)
  have h : σ.conjTranslation (n : σ.sym)⁻¹ l = l := by
    have hc : n⁻¹ * l = l * n⁻¹ := σ.basis.symm.injective (by simp [mul_comm])
    refine Subtype.ext ?_
    have h₁ : (n : σ.sym)⁻¹ * l = l * (n : σ.sym)⁻¹ := congrArg Subtype.val hc
    simp [conjTranslation, h₁]
  simp [component_twistOp, h, σ.antiunitary_translation n n.2, signConj]

/-- The unit does not move lattice functions. -/
lemma twistOp_one (f : σ.LatticeSpace m) : σ.twistOp 1 f = f :=
  σ.twistOp_translation 1 f

/-- Motion is continuous. -/
lemma continuous_twistOp (g : σ.sym) : Continuous (σ.twistOp g : σ.LatticeSpace m → _) := by
  refine (AddMonoidHomClass.isometry_of_norm
    (AddMonoidHom.mk' (σ.twistOp g) (σ.twistOp_add g)) fun f => ?_).continuous
  exact σ.norm_twistOp g f

/-- The moved function supported at a point. -/
lemma twistOp_point (g : σ.sym) (n : σ.translations) (v : EuclideanSpace ℂ (Fin m)) :
    σ.twistOp g (σ.point n v) = σ.point (σ.conjTranslation g n) (σ.conjValue g v) := by
  classical
  refine lp.ext (funext fun l => ?_)
  rw [twistOp_apply]
  simp only [point, lp.single_apply]
  by_cases h : l = σ.conjTranslation g n
  · subst h
    simp [conjTranslation_conjTranslation, conjTranslation_one]
  · have h' : σ.conjTranslation g⁻¹ l ≠ n := fun e => h (by
      rw [← e, conjTranslation_conjTranslation, mul_inv_cancel, conjTranslation_one])
    simp only [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']
    ext i
    simp [σ.conjValue_apply]

/-- A symbol moved and conjugated by a symmetry. -/
def twistSymbol (g : σ.sym) (K : C(σ.Torus, Matrix (Fin m') (Fin m) ℂ)) :
    C(σ.Torus, Matrix (Fin m') (Fin m) ℂ) :=
  ⟨fun χ => cj (σ.anti g) (K (σ.momentumAct g⁻¹ χ)),
    (FreeFermion.continuous_cj _).comp (K.continuous.comp (σ.momentumAct g⁻¹).continuous)⟩

/-- Motion past a multiplier. -/
lemma twistOp_mulOp (g : σ.sym) (K : C(σ.Torus, Matrix (Fin m') (Fin m) ℂ))
    (f : σ.LatticeSpace m) :
    σ.twistOp g (σ.mulOp K f) = σ.mulOp (σ.twistSymbol g K) (σ.twistOp g f) := by
  let A : σ.LatticeSpace m →+ σ.LatticeSpace m' :=
    AddMonoidHom.mk' (fun f => σ.twistOp g (σ.mulOp K f))
      fun a b => by rw [map_add, twistOp_add]
  let B : σ.LatticeSpace m →+ σ.LatticeSpace m' :=
    AddMonoidHom.mk' (fun f => σ.mulOp (σ.twistSymbol g K) (σ.twistOp g f))
      fun a b => by rw [twistOp_add, map_add]
  refine DFunLike.congr_fun (σ.eq_of_eq_point A B
    ((σ.continuous_twistOp g).comp (σ.mulOp K).continuous)
    ((σ.mulOp _).continuous.comp (σ.continuous_twistOp g)) fun n v => ?_) f
  refine σ.ext_component fun i => lp.ext (funext fun l => ?_)
  show (σ.component i (σ.twistOp g (σ.mulOp K (σ.point n v))) : σ.translations → ℂ) l =
    (σ.component i (σ.mulOp _ (σ.twistOp g (σ.point n v))) : σ.translations → ℂ) l
  rw [component_twistOp, twistOp_point, component_mulOp, component_mulOp]
  simp only [component_point, map_smul, scalarOp_single, lp.coeFn_sum, Finset.sum_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, σ.conjValue_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← σ.coefficients_twistFun, ← σ.twistFun_charFun]
  refine congrArg (_ * ·) (congrArg (fun w => (σ.coefficients w : σ.translations → ℂ) l) ?_)
  ext χ
  simp only [twistFun_apply, ContinuousMap.mul_apply, map_mul, entry_apply, twistSymbol,
    ContinuousMap.coe_mk]
  rw [signConj_anti]
  cases σ.anti g <;> simp [FreeFermion.cj]

/-- The operator of a matrix symbol over a symmetry. -/
def symbolOp (g : σ.sym) (K : C(σ.Torus, Matrix (Fin m') (Fin m) ℂ)) (f : σ.LatticeSpace m) :
    σ.LatticeSpace m' :=
  σ.mulOp (K.comp (σ.momentumAct g⁻¹)) (σ.twistOp g f)

/-- The operator is additive. -/
lemma symbolOp_add (g : σ.sym) (K : C(σ.Torus, Matrix (Fin m') (Fin m) ℂ))
    (f f' : σ.LatticeSpace m) :
    σ.symbolOp g K (f + f') = σ.symbolOp g K f + σ.symbolOp g K f' := by
  simp only [symbolOp, twistOp_add, map_add]

/-- The operator is semilinear. -/
lemma symbolOp_smul (g : σ.sym) (K : C(σ.Torus, Matrix (Fin m') (Fin m) ℂ)) (c : ℂ)
    (f : σ.LatticeSpace m) :
    σ.symbolOp g K (c • f) = signConj (σ.antiunitary g) c • σ.symbolOp g K f := by
  simp only [symbolOp, twistOp_smul, map_smul]

/-- The operator is continuous. -/
lemma continuous_symbolOp (g : σ.sym) (K : C(σ.Torus, Matrix (Fin m') (Fin m) ℂ)) :
    Continuous (σ.symbolOp g K) :=
  (σ.mulOp _).continuous.comp (σ.continuous_twistOp g)

/-- Over a translation the operator is the multiplier. -/
lemma symbolOp_translation (n : σ.translations) (K : C(σ.Torus, Matrix (Fin m') (Fin m) ℂ))
    (f : σ.LatticeSpace m) : σ.symbolOp (n : σ.sym) K f = σ.mulOp K f := by
  rw [symbolOp, twistOp_translation]
  congr 2
  exact ContinuousMap.ext fun χ => congrArg K
    (σ.momentumAct_translation (n : σ.sym)⁻¹ (inv_mem n.2) χ)

/-- Over the unit the operator is the multiplier. -/
lemma symbolOp_one (K : C(σ.Torus, Matrix (Fin m') (Fin m) ℂ)) (f : σ.LatticeSpace m) :
    σ.symbolOp 1 K f = σ.mulOp K f :=
  σ.symbolOp_translation 1 K f

/-- Operators of symbols compose by the cocycle rule. -/
lemma symbolOp_comp (g h : σ.sym) (K : C(σ.Torus, Matrix (Fin m'') (Fin m') ℂ))
    (L : C(σ.Torus, Matrix (Fin m') (Fin m) ℂ)) (M : C(σ.Torus, Matrix (Fin m'') (Fin m) ℂ))
    (hM : ∀ χ, M χ = K (σ.momentumAct h χ) * cj (σ.anti g) (L χ)) (f : σ.LatticeSpace m) :
    σ.symbolOp g K (σ.symbolOp h L f) = σ.symbolOp (g * h) M f := by
  simp only [symbolOp, σ.twistOp_mulOp, σ.twistOp_twistOp, ← ContinuousLinearMap.comp_apply]
  refine DFunLike.congr_fun (σ.mulOp_comp _ _ _ fun χ => ?_) _
  simp only [ContinuousMap.comp_apply, twistSymbol, ContinuousMap.coe_mk, hM, mul_inv_rev,
    ← σ.momentumAct_mul, ← mul_assoc, mul_inv_cancel, one_mul]

/-- The Fourier coefficients determine a continuous vector-valued function. -/
lemma eq_of_fourierCoefficient_eq {F F' : σ.Torus → EuclideanSpace ℂ (Fin m)} (hF : Continuous F)
    (hF' : Continuous F') (h : ∀ l, σ.fourierCoefficient F l = σ.fourierCoefficient F' l)
    (χ : σ.Torus) : F χ = F' χ := by
  ext i
  let w : C(σ.Torus, ℂ) := ⟨fun χ => F χ i, (PiLp.continuous_apply 2 _ i).comp hF⟩
  let w' : C(σ.Torus, ℂ) := ⟨fun χ => F' χ i, (PiLp.continuous_apply 2 _ i).comp hF'⟩
  have e : σ.coefficients w = σ.coefficients w' := lp.ext (funext fun l => by
    rw [← σ.fourierCoefficient_apply ⟨F, hF⟩ w i (fun _ => rfl) l,
      ← σ.fourierCoefficient_apply ⟨F', hF'⟩ w' i (fun _ => rfl) l]
    exact congrArg (fun u : EuclideanSpace ℂ (Fin m) => u i) (h l))
  exact DFunLike.congr_fun (σ.coefficients_injective e) χ

/-- The operator of a symbol on a function supported at a point. -/
lemma symbolOp_point (g : σ.sym) (K : C(σ.Torus, Matrix (Fin m') (Fin m) ℂ))
    (n : σ.translations) (v : EuclideanSpace ℂ (Fin m)) (l : σ.translations) :
    (σ.symbolOp g K (σ.point n v) : σ.translations → EuclideanSpace ℂ (Fin m')) l =
      σ.fourierCoefficient (fun χ => symbolMap (K (σ.momentumAct g⁻¹ χ)) (σ.anti g)
        (((σ.momentumAct g⁻¹ χ n : Circle) : ℂ) • v)) l := by
  rw [symbolOp, twistOp_point, mulOp_point]
  refine congrArg (fun F => σ.fourierCoefficient F l) (funext fun χ => ?_)
  have e := DFunLike.congr_fun (σ.twistFun_charFun g n) χ
  simp only [twistFun_apply, charFun_apply] at e
  rw [← e]
  simp only [ContinuousMap.comp_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, symbolMap,
    conjValue, WithLp.ofLp_smul, signConj_anti]
  congr 2
  funext i
  cases σ.anti g <;> simp [cjVec]

/-- The symbol map is continuous. -/
lemma continuous_symbolMap {K : σ.Torus → Matrix (Fin m') (Fin m) ℂ} (hK : Continuous K)
    (b : Bool) :
    Continuous fun p : σ.Torus × EuclideanSpace ℂ (Fin m) => symbolMap (K p.1) b p.2 := by
  refine (PiLp.continuous_toLp 2 fun _ : Fin m' => ℂ).comp
    ((hK.comp continuous_fst).matrix_mulVec ?_)
  have h : Continuous fun p : σ.Torus × EuclideanSpace ℂ (Fin m) => p.2.ofLp :=
    (PiLp.continuous_ofLp 2 fun _ : Fin m => ℂ).comp continuous_snd
  cases b
  · exact h
  · exact continuous_star.comp h

/-- The symbol map is additive. -/
lemma symbolMap_add (K : Matrix (Fin m') (Fin m) ℂ) (g : σ.sym) (v w : EuclideanSpace ℂ (Fin m)) :
    symbolMap K (σ.anti g) (v + w) = symbolMap K (σ.anti g) v + symbolMap K (σ.anti g) w := by
  cases σ.anti g <;> simp [symbolMap, cjVec, Matrix.mulVec_add]

/-- The symbol map is linear or conjugate-linear with the symmetry. -/
lemma symbolMap_smul (K : Matrix (Fin m') (Fin m) ℂ) (g : σ.sym) (z : ℂ)
    (v : EuclideanSpace ℂ (Fin m)) :
    symbolMap K (σ.anti g) (z • v) =
      signConj (σ.antiunitary g) z • symbolMap K (σ.anti g) v := by
  rw [signConj_anti]
  cases σ.anti g <;> simp [symbolMap, cjVec, Matrix.mulVec_smul]

/-- The operator of a symbol has that symbol. -/
theorem hasBlochSymbol_symbolOp (g : σ.sym) (K : C(σ.Torus, Matrix (Fin m') (Fin m) ℂ)) :
    σ.HasBlochSymbol g (σ.symbolOp g K) fun χ v => symbolMap (K χ) (σ.anti g) v :=
  ⟨σ.continuous_symbolMap K.continuous _, σ.symbolOp_point g K, σ.continuous_symbolOp g K,
    σ.symbolOp_add g K, σ.symbolOp_smul g K, fun χ v w => σ.symbolMap_add (K χ) g v w,
    fun χ z v => σ.symbolMap_smul (K χ) g z v⟩

/-- A semilinear continuous operator with a symbol is the operator of a matrix symbol, which is
its symbol. -/
theorem exists_eq_symbolOp (g : σ.sym) {A : σ.LatticeSpace m → σ.LatticeSpace m'}
    (hadd : ∀ f f', A (f + f') = A f + A f')
    (hsmul : ∀ (c : ℂ) f, A (c • f) = signConj (σ.antiunitary g) c • A f) (hc : Continuous A)
    {U : σ.Torus → EuclideanSpace ℂ (Fin m) → EuclideanSpace ℂ (Fin m')}
    (hU : σ.HasBlochSymbol g A U) :
    ∃ K, A = σ.symbolOp g K ∧ ∀ χ v, U χ v = symbolMap (K χ) (σ.anti g) v := by
  classical
  obtain ⟨hUc, hUA, -⟩ := hU
  let K : C(σ.Torus, Matrix (Fin m') (Fin m) ℂ) :=
    ⟨fun χ => Matrix.of fun i j => U χ (EuclideanSpace.single j (1 : ℂ)) i,
      continuous_matrix fun i j => (PiLp.continuous_apply 2 _ i).comp
        (hUc.comp (continuous_id.prodMk continuous_const))⟩
  have one_eq : ∀ χ : σ.Torus, ((σ.momentumAct g⁻¹ χ (1 : σ.translations) : Circle) : ℂ) = 1 :=
    fun χ => by
      have h : σ.momentumAct g⁻¹ χ (1 : σ.translations) = 1 :=
        MonoidHom.map_one (σ.momentumAct g⁻¹ χ : σ.translations →* Circle)
      rw [h, Circle.coe_one]
  have hbasis : ∀ (χ : σ.Torus) (j : Fin m),
      symbolMap (K χ) (σ.anti g) (EuclideanSpace.single j 1) =
        U χ (EuclideanSpace.single j 1) := fun χ j => by
    ext i
    simp only [symbolMap]
    have e : cjVec (σ.anti g) (EuclideanSpace.single j (1 : ℂ)).ofLp = Pi.single j 1 := by
      funext k
      cases σ.anti g <;> simp [cjVec, Pi.single_apply, apply_ite]
    rw [e, Matrix.mulVec_single_one]
    rfl
  have h1 : ∀ v, A (σ.point 1 v) = σ.symbolOp g K (σ.point 1 v) := fun v => by
    have hsum : σ.point 1 v = ∑ j, v j • σ.point 1 (EuclideanSpace.single j (1 : ℂ)) := by
      refine σ.ext_component fun i => ?_
      simp [component_point]
    have hA0 : A 0 = 0 := by simpa using hsmul 0 0
    let A' : σ.LatticeSpace m →+ σ.LatticeSpace m' := AddMonoidHom.mk' A hadd
    let B' : σ.LatticeSpace m →+ σ.LatticeSpace m' :=
      AddMonoidHom.mk' (σ.symbolOp g K) (σ.symbolOp_add g K)
    show A' (σ.point 1 v) = B' (σ.point 1 v)
    rw [hsum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    show A (_ • _) = σ.symbolOp g K (_ • _)
    rw [hsmul, σ.symbolOp_smul]
    refine congrArg _ (lp.ext (funext fun l => ?_))
    rw [hUA, σ.symbolOp_point]
    simp only [one_eq, one_smul, hbasis]
  have hval : ∀ χ v, U χ v = symbolMap (K χ) (σ.anti g) v := fun χ v => by
    let F : σ.Torus → EuclideanSpace ℂ (Fin m') := fun χ => U (σ.momentumAct g⁻¹ χ) v
    let F' : σ.Torus → EuclideanSpace ℂ (Fin m') :=
      fun χ => symbolMap (K (σ.momentumAct g⁻¹ χ)) (σ.anti g) v
    have hl : ∀ l, σ.fourierCoefficient F l = σ.fourierCoefficient F' l := fun l => by
      have hF : F = fun χ => U (σ.momentumAct g⁻¹ χ)
          (((σ.momentumAct g⁻¹ χ (1 : σ.translations) : Circle) : ℂ) • v) :=
        funext fun χ => by rw [one_eq, one_smul]
      have hF' : F' = fun χ => symbolMap (K (σ.momentumAct g⁻¹ χ)) (σ.anti g)
          (((σ.momentumAct g⁻¹ χ (1 : σ.translations) : Circle) : ℂ) • v) :=
        funext fun χ => by rw [one_eq, one_smul]
      rw [hF, hF', ← hUA, ← σ.symbolOp_point, h1 v]
    have e : F (σ.momentumAct g χ) = F' (σ.momentumAct g χ) := σ.eq_of_fourierCoefficient_eq
      (hUc.comp ((σ.momentumAct g⁻¹).continuous.prodMk continuous_const))
      ((σ.continuous_symbolMap K.continuous _).comp
        ((σ.momentumAct g⁻¹).continuous.prodMk continuous_const)) hl _
    simp only [F, F', ← σ.momentumAct_mul, inv_mul_cancel, σ.momentumAct_one] at e
    exact e
  refine ⟨K, ?_, hval⟩
  refine congrArg DFunLike.coe (σ.eq_of_eq_point (AddMonoidHom.mk' A hadd)
    (AddMonoidHom.mk' (σ.symbolOp g K) (σ.symbolOp_add g K)) hc
    (σ.continuous_symbolOp g K) fun n v => lp.ext (funext fun l => ?_))
  show (A _ : σ.translations → EuclideanSpace ℂ (Fin m')) l =
    (σ.symbolOp g K _ : σ.translations → EuclideanSpace ℂ (Fin m')) l
  rw [hUA, σ.symbolOp_point]
  simp only [hval]

/-- An operator determines its symbol. -/
theorem symbolOp_injective (g : σ.sym) :
    Function.Injective (σ.symbolOp g :
      C(σ.Torus, Matrix (Fin m') (Fin m) ℂ) → σ.LatticeSpace m → σ.LatticeSpace m') := by
  intro K L h
  have h' : σ.mulOp (K.comp (σ.momentumAct g⁻¹)) = σ.mulOp (L.comp (σ.momentumAct g⁻¹)) := by
    refine ContinuousLinearMap.ext fun f => ?_
    have e := congrFun h (σ.twistOp g⁻¹ f)
    simpa [symbolOp, twistOp_twistOp, twistOp_one] using e
  refine ContinuousMap.ext fun χ => ?_
  have e := DFunLike.congr_fun (σ.mulOp_injective h') (σ.momentumAct g χ)
  simpa [← σ.momentumAct_mul, σ.momentumAct_one] using e

end AltlandZirnbauer.LatticeSymmetry

end
