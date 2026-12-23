import Canon.AlgebraicTopology.CharacteristicClass.Pontryagin

open CategoryTheory Opposite Bundle TopPair TensorProduct

local notation:max "ℂ^" n:max => EuclideanSpace ℂ (Fin n)
local notation:max "ℝ^" n:max => EuclideanSpace ℝ (Fin n)

namespace CharacteristicClassPontryaginSanity

/-- The complexification of `ℝ` is `ℂ`, as a complex vector space.
Catalogue: ht-con-complexification. -/
theorem complexification_real : Nonempty ((ℂ ⊗[ℝ] ℝ) ≃ₗ[ℂ] ℂ) :=
  ⟨TensorProduct.AlgebraTensorModule.rid ℝ ℂ ℂ⟩

/-- Multiplication by `i` on `V ⊗ ℂ` is `J(x, y) = (−y, x)` on `V ⊕ V`.
Catalogue: ht-con-complexification-of-a-vector-bundle. -/
theorem reIm_I_smul (V : Type) [AddCommGroup V] [Module ℝ V] (w : ℂ ⊗[ℝ] V) :
    Complexification.reIm V (Complex.I • w) =
      (-(Complexification.reIm V w).2, (Complexification.reIm V w).1) := by
  induction w using TensorProduct.induction_on with
  | zero =>
    simp only [smul_zero, map_zero, Prod.snd_zero, Prod.fst_zero, neg_zero]
    rfl
  | tmul z v =>
    rw [TensorProduct.smul_tmul']
    simp only [Complexification.reIm, smul_eq_mul, LinearMap.prod_apply, LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.prod_apply, Function.comp_apply, LinearMap.rTensor_tmul,
      Complex.reLm_coe, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_sub,
      lid_tmul, neg_smul, Complex.imLm_coe, Complex.mul_im, zero_add]
  | add x y hx hy =>
    rw [smul_add, map_add, map_add, hx, hy]
    refine Prod.ext ?_ ?_ <;>
      simp only [Prod.mk_add_mk, Prod.fst_add, Prod.snd_add, neg_add_rev]
    abel

/-- `V ⊗ ℂ → V ⊕ V`, `x + iy ↦ (x, y)`, is bijective, with inverse `(x, y) ↦ 1 ⊗ x + i ⊗ y`.
Catalogue: ht-con-complexification-of-a-vector-bundle. -/
theorem reIm_bijective (V : Type) [AddCommGroup V] [Module ℝ V] :
    Function.Bijective (Complexification.reIm V) := by
  let g : V × V →ₗ[ℝ] ℂ ⊗[ℝ] V :=
    (TensorProduct.mk ℝ ℂ V 1).coprod (TensorProduct.mk ℝ ℂ V Complex.I)
  have hleft : ∀ w, g (Complexification.reIm V w) = w := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul z v =>
      have h1 : Complexification.reIm V (z ⊗ₜ v) = (z.re • v, z.im • v) := by
        simp only [Complexification.reIm, LinearMap.prod_apply, LinearMap.coe_comp,
          LinearEquiv.coe_coe, Function.prod_apply, Function.comp_apply, LinearMap.rTensor_tmul,
          Complex.reLm_coe, lid_tmul, Complex.imLm_coe]
      rw [h1]
      simp only [g, LinearMap.coprod_apply, TensorProduct.mk_apply]
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', ← TensorProduct.add_tmul]
      congr 1
      apply Complex.ext <;> simp only [Complex.real_smul, mul_one, Complex.re_add_im]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hright : ∀ p, Complexification.reIm V (g p) = p := by
    rintro ⟨x, y⟩
    simp only [g, Complexification.reIm, LinearMap.coprod_apply, TensorProduct.mk_apply,
      LinearMap.prod_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.prod_apply,
      Function.comp_apply, map_add, LinearMap.rTensor_tmul, Complex.reLm_coe, Complex.one_re,
      Complex.I_re, zero_tmul, add_zero, lid_tmul, one_smul, Complex.imLm_coe, Complex.one_im,
      Complex.I_im, zero_add, map_zero, Prod.mk_add_mk]
  exact ⟨fun a b h => by rw [← hleft a, ← hleft b, h], fun p => ⟨g p, hright p⟩⟩

/-- A fibre of `ξ ⊗ ℂ` has complex dimension the real dimension of the fibre of `ξ`.
Catalogue: ht-con-complexification-of-a-vector-bundle. -/
theorem finrank_complexification {B : Type} (F : Type) (E : B → Type) [∀ b, AddCommGroup (E b)]
    [∀ b, Module ℝ (E b)] (b : B) :
    Module.finrank ℂ (Complexification F E b) = Module.finrank ℝ (E b) :=
  Module.finrank_baseChange

/-- `E(ξ ⊗ ℂ) → E(ξ ⊕ ξ)`, `⟨b, x + iy⟩ ↦ ⟨b, (x, y)⟩`, is an embedding onto all of `E(ξ ⊕ ξ)`:
`(ξ ⊗ ℂ)_ℝ` and `ξ ⊕ ξ` have homeomorphic total spaces.
Catalogue: ht-con-complexification-of-a-vector-bundle. -/
theorem isEmbedding_toWhitneySum {B : Type} (F F' : Type) (E : B → Type)
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [TopologicalSpace (TotalSpace F E)] :
    Topology.IsEmbedding (Complexification.toWhitneySum (F := F) (E := E) (F' := F')) ∧
      Function.Surjective (Complexification.toWhitneySum (F := F) (E := E) (F' := F')) := by
  refine ⟨⟨⟨rfl⟩, ?_⟩, ?_⟩
  · rintro ⟨b, w⟩ ⟨b', w'⟩ h
    have hb : b = b' := congrArg TotalSpace.proj h
    subst hb
    have h' : Complexification.reIm (E b) w = Complexification.reIm (E b) w' :=
      (TotalSpace.mk_inj (F := F × F) (b := b)).1 h
    exact congrArg (TotalSpace.mk b) ((reIm_bijective (E b)).1 h')
  · rintro ⟨b, p⟩
    obtain ⟨w, hw⟩ := (reIm_bijective (E b)).2 p
    exact ⟨⟨b, w⟩, congrArg (TotalSpace.mk b) hw⟩

/-- `εⁿ ⊗ ℂ ≅ εⁿ_ℂ`. The complexification of the trivial real `n`-plane bundle `B × ℝⁿ` has
a global `ℂ`-linear trivialisation, `⟨b, x + iy⟩ ↦ (b, x + iy)`: it is isomorphic over `B` to the
trivial complex `n`-plane bundle `B × ℂⁿ`.
Catalogue: ht-con-complexification-of-a-vector-bundle. -/
theorem complexification_trivial (B : Type) [TopologicalSpace B] (n : ℕ) :
    ∃ e : Trivialization ℂ^n (π ℂ^n (Complexification ℝ^n (Trivial B ℝ^n))),
      e.baseSet = Set.univ ∧ e.IsLinear ℂ := by
  let σ : (ℝ^n × ℝ^n) ≃ₗ[ℝ] ℂ^n :=
    { toFun := fun p => WithLp.toLp 2 (fun i => (⟨p.1 i, p.2 i⟩ : ℂ))
      invFun := fun z => (WithLp.toLp 2 (fun i => (z i).re), WithLp.toLp 2 (fun i => (z i).im))
      map_add' := fun p q => by
        ext i
        apply Complex.ext <;>
          simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, Complex.add_re, Complex.add_im]
      map_smul' := fun r p => by
        ext i
        apply Complex.ext <;>
          simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul,
            RingHom.id_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      left_inv := fun p => by ext i <;> rfl
      right_inv := fun z => by ext i; simp only [Complex.eta] }
  let φr : (ℂ ⊗[ℝ] ℝ^n) ≃ₗ[ℝ] ℂ^n :=
    (LinearEquiv.ofBijective (Complexification.reIm ℝ^n) (reIm_bijective ℝ^n)).trans σ
  let φ : (ℂ ⊗[ℝ] ℝ^n) ≃ₗ[ℂ] ℂ^n :=
    { φr with
      map_smul' := fun z w => by
        induction w using TensorProduct.induction_on with
        | zero =>
          simp only [smul_zero, AddHom.toFun_eq_coe, map_zero, RingHom.id_apply]
        | tmul z' v =>
          rw [TensorProduct.smul_tmul']
          change σ (Complexification.reIm ℝ^n ((z * z') ⊗ₜ v)) =
            z • σ (Complexification.reIm ℝ^n (z' ⊗ₜ v))
          ext i
          apply Complex.ext <;>
          · simp only [Complexification.reIm, LinearMap.prod_apply, LinearMap.coe_comp,
              LinearEquiv.coe_coe, Function.prod_apply, Function.comp_apply,
              LinearMap.rTensor_tmul, Complex.reLm_coe, Complex.mul_re, lid_tmul,
              Complex.imLm_coe, Complex.mul_im, LinearEquiv.coe_mk, LinearMap.coe_mk,
              AddHom.coe_mk, PiLp.smul_apply, smul_eq_mul, σ]
            ring
        | add x y hx hy =>
          change φr (z • (x + y)) = z • φr (x + y)
          rw [smul_add, map_add, map_add, smul_add]
          exact congrArg₂ (· + ·) hx hy }
  have hφ : ∀ w, φ w = σ (Complexification.reIm ℝ^n w) := fun w => rfl
  have hφs : ∀ z, Complexification.reIm ℝ^n (φ.symm z) = σ.symm z := fun z => by
    apply σ.injective
    rw [σ.apply_symm_apply, ← hφ, φ.apply_symm_apply]
  let Φ : TotalSpace ℂ^n (Complexification ℝ^n (Trivial B ℝ^n)) → (B × ℝ^n) × (B × ℝ^n) :=
    fun x => ((x.proj, (Complexification.reIm ℝ^n x.snd).1),
      (x.proj, (Complexification.reIm ℝ^n x.snd).2))
  have hΦ : Topology.IsInducing Φ :=
    (((Trivial.homeomorphProd B ℝ^n).prodCongr (Trivial.homeomorphProd B ℝ^n)).isInducing.comp
      (⟨rfl⟩ : Topology.IsInducing
        fun p : TotalSpace (ℝ^n × ℝ^n) (Trivial B ℝ^n ×ᵇ Trivial B ℝ^n) =>
          ((⟨p.1, p.2.1⟩ : TotalSpace ℝ^n (Trivial B ℝ^n)),
            (⟨p.1, p.2.2⟩ : TotalSpace ℝ^n (Trivial B ℝ^n))))).comp
      (⟨rfl⟩ : Topology.IsInducing (Complexification.toWhitneySum (F := ℝ^n)
        (E := Trivial B ℝ^n) (F' := ℂ^n)))
  have hσ : Continuous σ := LinearMap.continuous_of_finiteDimensional σ.toLinearMap
  have hσs : Continuous σ.symm := LinearMap.continuous_of_finiteDimensional σ.symm.toLinearMap
  let h : TotalSpace ℂ^n (Complexification ℝ^n (Trivial B ℝ^n)) ≃ₜ B × ℂ^n :=
    { toFun := fun x => (x.proj, φ x.snd)
      invFun := fun p => ⟨p.1, φ.symm p.2⟩
      left_inv := fun ⟨b, w⟩ => congrArg (TotalSpace.mk b) (φ.symm_apply_apply w)
      right_inv := fun p => by simp only [LinearEquiv.apply_symm_apply, Prod.mk.eta]
      continuous_toFun := by
        have : (fun x : TotalSpace ℂ^n (Complexification ℝ^n (Trivial B ℝ^n)) =>
            (x.proj, φ x.snd)) = (fun q : (B × ℝ^n) × (B × ℝ^n) => (q.1.1, σ (q.1.2, q.2.2))) ∘ Φ :=
          rfl
        rw [this]
        exact (continuous_fst.fst.prodMk (hσ.comp (continuous_fst.snd.prodMk
          continuous_snd.snd))).comp hΦ.continuous
      continuous_invFun := by
        rw [hΦ.continuous_iff]
        have : Φ ∘ (fun p : B × ℂ^n =>
            (⟨p.1, φ.symm p.2⟩ : TotalSpace ℂ^n (Complexification ℝ^n (Trivial B ℝ^n))))
            = fun p => ((p.1, (σ.symm p.2).1), (p.1, (σ.symm p.2).2)) := by
          funext p
          simp only [Φ, Function.comp_apply, hφs]
        rw [this]
        exact (continuous_fst.prodMk (continuous_fst.comp (hσs.comp continuous_snd))).prodMk
          (continuous_fst.prodMk (continuous_snd.comp (hσs.comp continuous_snd))) }
  refine ⟨{ toOpenPartialHomeomorph := h.toOpenPartialHomeomorph
            baseSet := Set.univ
            open_baseSet := isOpen_univ
            source_eq := rfl
            target_eq := Set.univ_prod_univ.symm
            proj_toFun := fun _ _ => rfl }, rfl, ⟨fun b _ => ?_⟩⟩
  exact φ.toLinearMap.isLinear

variable {T : OrdinaryCohomologyWithCup.{0} ℤ} (c : ChernClasses T) {B : Type} [TopologicalSpace B]

/-- `pᵢ(ξ) = 0` for `2i > n`, the rank of `ξ`.
Catalogue: ht-def-pontryagin-class. -/
theorem pontryaginClass_eq_zero_of_lt (i n : ℕ) (h : n < 2 * i) (E : B → Type)
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [TopologicalSpace (TotalSpace ℝ^n E)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle ℝ^n E] [VectorBundle ℝ ℝ^n E]
    [FiberBundle ℂ^n (Complexification ℝ^n E)] [VectorBundle ℂ ℂ^n (Complexification ℝ^n E)] :
    c.pontryaginClass i n E = 0 := by
  rw [ChernClasses.pontryaginClass, c.chernClass_of_lt _ _ h, smul_zero]

/-- Milnor–Stasheff's sign: `p₁(ξ) = −c₂(ξ ⊗ ℂ)`.
Catalogue: ht-def-pontryagin-class. -/
theorem pontryaginClass_one (n : ℕ) (E : B → Type) [∀ b, AddCommGroup (E b)]
    [∀ b, Module ℝ (E b)] [TopologicalSpace (TotalSpace ℝ^n E)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle ℝ^n E] [VectorBundle ℝ ℝ^n E] [FiberBundle ℂ^n (Complexification ℝ^n E)]
    [VectorBundle ℂ ℂ^n (Complexification ℝ^n E)] :
    c.pontryaginClass 1 n E = -c.chernClass (2 * 1) n (Complexification ℝ^n E) := by
  simp only [Nat.reduceMul, Nat.cast_ofNat, Functor.comp_obj, Functor.op_obj,
    ChernClasses.pontryaginClass, Int.reduceNeg, pow_one, neg_smul, one_smul]

/-- The sign alternates: `p₂(ξ) = +c₄(ξ ⊗ ℂ)`.
Catalogue: ht-def-pontryagin-class. -/
theorem pontryaginClass_two (n : ℕ) (E : B → Type) [∀ b, AddCommGroup (E b)]
    [∀ b, Module ℝ (E b)] [TopologicalSpace (TotalSpace ℝ^n E)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle ℝ^n E] [VectorBundle ℝ ℝ^n E] [FiberBundle ℂ^n (Complexification ℝ^n E)]
    [VectorBundle ℂ ℂ^n (Complexification ℝ^n E)] :
    c.pontryaginClass 2 n E = c.chernClass (2 * 2) n (Complexification ℝ^n E) := by
  simp only [Nat.reduceMul, Nat.cast_ofNat, Functor.comp_obj, Functor.op_obj,
    ChernClasses.pontryaginClass, Int.reduceNeg, even_two, Even.neg_pow, one_pow, one_smul]

end CharacteristicClassPontryaginSanity
