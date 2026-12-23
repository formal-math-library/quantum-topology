import Canon.NumberTheory.Automorphic.AutomorphicRepresentation

/-!
# Characters as automorphic representations

A unitary character `χ ψ` of `G(𝔸) = G(F_∞) × G(𝔸^∞)`, with `χ` smooth and `ψ` locally constant,
gives a one-dimensional module over the global Hecke algebra, on which a distribution and a function
act by their integrals against the character, and a one-dimensional `(𝔤, K_∞) × G(𝔸^∞)`-module. If
`χ ψ` is trivial on `G(F)` and on `A_G`, then it is square-integrable on the quotient, which has
finite volume, and spans a subrepresentation there that is isomorphic to this module. For `G = GL_1`
these are the idèle class characters.

## Main results

* `ComplementaryLemmas.isSubrepresentationOf_of_scalar`: one-dimensional subrepresentations.
* `ComplementaryLemmas.isSubquotientOf_of_isSubrepresentationOf`: a subrepresentation is a subquotient.
* `ComplementaryLemmas.characterHeckeRep`, `ComplementaryLemmas.heckeAction_characterFunction`: the module of a
  character over the global Hecke algebra, which acts on the character in the same way.
* `ComplementaryLemmas.characterGK`, `ComplementaryLemmas.isSubrepresentationOf_characterGK`: the
  `(𝔤, K_∞) × G(𝔸^∞)`-module of a character occurs in the square-integrable functions.
-/

open MeasureTheory TensorProduct AutomorphicRepresentation
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas

section General

variable {ι V M : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]

/-- A subrepresentation is a subquotient. -/
theorem isSubquotientOf_of_isSubrepresentationOf {π : ι → Module.End ℂ V} {ρ : ι → M → M}
    {L : Submodule ℂ M} (h : IsSubrepresentationOf π ρ L) : IsSubquotientOf π ρ L := by
  obtain ⟨W, hW, e, hL, he⟩ := h
  have h0 : (⊥ : Submodule ℂ M).comap W.subtype = ⊥ := by
    rw [Submodule.comap_bot, Submodule.ker_subtype]
  refine ⟨⊥, W, hW, e.trans (Submodule.quotEquivOfEqBot _ h0).symm, bot_le, hL, fun i w => ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    LinearEquiv.symm_symm, Submodule.quotEquivOfEqBot_apply_mk, he,
    Submodule.quotEquivOfEqBot_symm_apply]

/-- A one-dimensional representation by scalars is isomorphic to the line of a non-zero vector on
which the action is by the same scalars. -/
theorem isSubrepresentationOf_of_scalar (e : V ≃ₗ[ℂ] ℂ) {π : ι → Module.End ℂ V} {ρ : ι → M → M}
    {c : ι → ℂ} (hπ : ∀ i, π i = c i • 1) {m : M} (hm : m ≠ 0)
    (hρ : ∀ i (z : ℂ), ρ i (z • m) = c i • z • m) {L : Submodule ℂ M} (hL : m ∈ L) :
    IsSubrepresentationOf π ρ L := by
  have hW : ∀ i, ∀ w ∈ ℂ ∙ m, ρ i w = c i • w := fun i w hw => by
    obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.1 hw
    exact hρ i z
  refine ⟨ℂ ∙ m, fun i w hw => ?_, e.trans (LinearEquiv.toSpanNonzeroSingleton ℂ M m hm),
    (Submodule.span_singleton_le_iff_mem _ _).2 hL, fun i w => ?_⟩
  · rw [hW i w hw]
    exact Submodule.smul_mem _ _ hw
  · rw [hπ, LinearMap.smul_apply, Module.End.one_apply, map_smul, LinearEquiv.apply_symm_apply]
    exact Subtype.ext (hW i w w.2).symm

/-- A module on which some element acts by a non-zero scalar is nondegenerate. -/
theorem isNondegenerate_of_smul {act : ι → V → V} {i : ι} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ v, act i v = c • v) : Module.IsNondegenerate act :=
  eq_top_iff.2 fun v _ => AddSubmonoid.subset_closure
    ⟨(i, c⁻¹ • v), (h _).trans (smul_inv_smul₀ hc v)⟩

end General

/-- A measurable function of absolute value at most one that is invariant under `Γ` and `A` is
square-integrable on the quotient when that has finite volume. -/
theorem mem_automorphicL2_of_norm_le_one {G : Type*} [Group G] [MeasurableSpace G]
    (Γ A : Subgroup G) (μ : Measure (Quotient (QuotientGroup.rightRel (Γ ⊔ A))))
    [IsFiniteMeasure μ] {φ : G → ℂ}
    (hm : Measurable φ) (hΓ : ∀ γ ∈ Γ, ∀ g, φ (γ * g) = φ g) (hA : ∀ a ∈ A, ∀ g, φ (a * g) = φ g)
    (h1 : ∀ g, ‖φ g‖ ≤ 1) : φ ∈ automorphicL2 Γ A μ :=
  ⟨hm, hΓ, fun a g => (hA a a.2 g).trans (one_mul _).symm, fun _ => 1, memLp_const 1, h1⟩

section Finite

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] (χ : G →* Circle) (hχ : IsLocallyConstant χ)

include hχ in
/-- The integral against a character takes convolution to multiplication. -/
theorem integral_heckeConvolution_mul_character (f h : smoothCompactSupport G) :
    ∫ g, heckeConvolution μ f.1 h.1 g * χ g ∂μ =
      (∫ x, f.1 x * χ x ∂μ) * ∫ x, h.1 x * χ x ∂μ := by
  have hχ' : Continuous fun g => (χ g : ℂ) := continuous_subtype_val.comp hχ.continuous
  have hF : Continuous (Function.uncurry fun (g x : G) => f.1 x * h.1 (x⁻¹ * g) * χ g) :=
    ((f.2.1.continuous.comp continuous_snd).mul (h.2.1.continuous.comp
      (continuous_snd.inv.mul continuous_fst))).mul (hχ'.comp continuous_fst)
  have hS : HasCompactSupport
      (Function.uncurry fun (g x : G) => f.1 x * h.1 (x⁻¹ * g) * χ g) := by
    have hK : IsCompact ((fun p : G × G => (p.1 * p.2, p.1)) '' (tsupport f.1 ×ˢ tsupport h.1)) :=
      (f.2.2.isCompact.prod h.2.2.isCompact).image
        ((continuous_fst.mul continuous_snd).prodMk continuous_fst)
    refine HasCompactSupport.of_support_subset_isCompact hK fun p hp => ?_
    have h1 : f.1 p.2 * h.1 (p.2⁻¹ * p.1) ≠ 0 := left_ne_zero_of_mul hp
    exact ⟨(p.2, p.2⁻¹ * p.1), ⟨subset_tsupport _ (left_ne_zero_of_mul h1),
      subset_tsupport _ (right_ne_zero_of_mul h1)⟩, Prod.ext (mul_inv_cancel_left _ _) rfl⟩
  calc ∫ g, heckeConvolution μ f.1 h.1 g * χ g ∂μ
      = ∫ g, ∫ x, f.1 x * h.1 (x⁻¹ * g) * χ g ∂μ ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
        exact (integral_mul_const _ _).symm
    _ = ∫ x, ∫ g, f.1 x * h.1 (x⁻¹ * g) * χ g ∂μ ∂μ :=
        integral_integral_swap_of_hasCompactSupport hF hS
    _ = ∫ x, (f.1 x * χ x) * ∫ g, h.1 g * χ g ∂μ ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only
        rw [← integral_mul_left_eq_self (fun g => h.1 g * (χ g : ℂ)) x⁻¹, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
        have h2 : (χ x : ℂ) * χ (x⁻¹ * g) = χ g := by
          rw [← Circle.coe_mul, ← map_mul, mul_inv_cancel_left]
        simp only
        linear_combination -(f.1 x * h.1 (x⁻¹ * g)) * h2
    _ = _ := integral_mul_const _ _

omit [IsTopologicalGroup G] in
include hχ in
/-- The product of a test function and a character is integrable. -/
theorem integrable_mul_character (f : smoothCompactSupport G) :
    Integrable (fun x => f.1 x * χ x) μ :=
  (f.2.1.continuous.mul (continuous_subtype_val.comp hχ.continuous)).integrable_of_hasCompactSupport
    f.2.2.mul_right

/-- The module of a character `χ` of `G` over `C_c^∞(G)`: `f` acts on `ℂ` by `∫ f χ`. -/
def characterHecke : HeckeRepresentation μ ℂ where
  act :=
    { toFun := fun f => (∫ x, f.1 x * χ x ∂μ) • 1
      map_add' := fun f h => by
        rw [← add_smul, ← integral_add (integrable_mul_character μ χ hχ f)
          (integrable_mul_character μ χ hχ h)]
        simp only [Submodule.coe_add, Pi.add_apply, add_mul]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, smul_smul, ← integral_const_mul]
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc] }
  map_conv f h _ := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, integral_heckeConvolution_mul_character μ χ hχ,
      smul_mul_smul, mul_one]

/-- The module of a character that is trivial on a compact open subgroup is admissible. -/
theorem isAdmissible_characterHecke {K : Subgroup G} (hc : IsCompact (K : Set G))
    (ho : IsOpen (K : Set G)) (hK : ∀ k ∈ K, χ k = 1) : (characterHecke μ χ hχ).IsAdmissible := by
  have h0 : (μ.real K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ENNReal.toReal_ne_zero.2
    ⟨ho.measure_ne_zero μ ⟨1, K.one_mem⟩, hc.measure_ne_top⟩)
  have h1 : ∫ x, (K.heckeIndicator hc ho).1 x * χ x ∂μ = μ.real K := by
    have h2 : (fun x => (K.heckeIndicator hc ho).1 x * (χ x : ℂ)) =
        (K : Set G).indicator fun _ => 1 := funext fun x => by
      by_cases hx : x ∈ K
      · simp [Subgroup.heckeIndicator, hx, hK x hx]
      · simp [Subgroup.heckeIndicator, hx]
    rw [h2, integral_indicator_const _ ho.measurableSet, Complex.real_smul, mul_one]
  exact ⟨isNondegenerate_of_smul (i := K.heckeIndicator hc ho) h0 fun v =>
    congrArg (· • v) h1, fun _ _ _ => inferInstance⟩

end Finite

section Archimedean

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {Ginf : Type*} [Group Ginf] [TopologicalSpace Ginf]
  [ChartedSpace H Ginf] [LieGroup 𝓜 ∞ Ginf] (Kinf : Subgroup Ginf) [CompactSpace Kinf]
  (χ : Ginf →* Circle) (hχ : (fun x => (χ x : ℂ)) ∈ smoothComplexFunctions 𝓜 Ginf)

include hχ in
/-- A translate of a character is a multiple of it. -/
theorem translate_character (x : Ginf) :
    smoothComplexFunctions.translate x ⟨_, hχ⟩ = (χ x : ℂ) • ⟨_, hχ⟩ :=
  Subtype.ext <| funext fun y => by
    change ((χ (x * y) : Circle) : ℂ) = χ x * χ y
    rw [map_mul, Circle.coe_mul]

/-- The module of a smooth character `χ` of `G(F_∞)` over the archimedean Hecke algebra: a
distribution `S` acts on `ℂ` by `S(χ)`. -/
def characterArchimedean : ArchimedeanHeckeRepresentation 𝓜 Ginf Kinf ℂ where
  act :=
    { toFun := fun S => S.1 ⟨_, hχ⟩ • 1
      map_add' := fun _ _ => add_smul _ _ _
      map_smul' := fun c S => mul_smul c (S.1 _) (1 : Module.End ℂ ℂ) }
  map_mul S T := by
    have h : (⟨_, T.2.2 ⟨_, hχ⟩⟩ : smoothComplexFunctions 𝓜 Ginf) = T.1 ⟨_, hχ⟩ • ⟨_, hχ⟩ :=
      Subtype.ext <| funext fun x => by
        simp only [translate_character, map_smul, smul_eq_mul]
        exact mul_comm _ _
    change S.1 ⟨_, T.2.2 ⟨_, hχ⟩⟩ • (1 : Module.End ℂ ℂ) = (S.1 _ • 1) * (T.1 _ • 1)
    rw [h, map_smul, smul_mul_smul, mul_one, smul_eq_mul, mul_comm]

end Archimedean

section Function

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {Ginf : Type*} [Group Ginf] [TopologicalSpace Ginf]
  [ChartedSpace H Ginf] [MeasurableSpace Ginf] [BorelSpace Ginf] {Gfin : Type*} [Group Gfin]
  [TopologicalSpace Gfin] [MeasurableSpace Gfin] [BorelSpace Gfin]

/-- The character `χ ψ` as a function on `G(F_∞) × G(𝔸^∞)`. -/
def characterFunction {Ginf Gfin : Type*} [Group Ginf] [Group Gfin] (χ : Ginf →* Circle)
    (ψ : Gfin →* Circle) (g : Ginf × Gfin) : ℂ := χ g.1 * ψ g.2

theorem characterFunction_ne_zero {Ginf Gfin : Type*} [Group Ginf] [Group Gfin] (χ : Ginf →* Circle)
    (ψ : Gfin →* Circle) : characterFunction χ ψ ≠ 0 := fun h => by
  simpa [characterFunction] using congrFun h 1

/-- A unitary character of `G(𝔸)` that is trivial on `G(F)` and on `A_G` is square-integrable on the
quotient. -/
theorem characterFunction_mem_automorphicL2 {χ : Ginf →* Circle} {ψ : Gfin →* Circle}
    (hχ : (fun x => (χ x : ℂ)) ∈ smoothComplexFunctions 𝓜 Ginf) (hψ : IsLocallyConstant ψ)
    {Γ : Subgroup (Ginf × Gfin)} {A : Subgroup Ginf} (hΓ : ∀ γ ∈ Γ, χ γ.1 * ψ γ.2 = 1)
    (hA : ∀ a ∈ A, χ a = 1) (μ : Measure (Quotient (QuotientGroup.rightRel (Γ ⊔ A.prod ⊥))))
    [IsFiniteMeasure μ] : characterFunction χ ψ ∈ automorphicL2 Γ (A.prod ⊥) μ := by
  refine mem_automorphicL2_of_norm_le_one Γ (A.prod ⊥) μ ?_ (fun γ hγ g => ?_)
    (fun a ha g => ?_) fun g => ?_
  · have h1 : Continuous fun x => (χ x : ℂ) := ContMDiff.continuous (I := 𝓜) hχ
    have h2 : Continuous fun x => (ψ x : ℂ) := continuous_subtype_val.comp hψ.continuous
    exact (h1.measurable.comp measurable_fst).mul (h2.measurable.comp measurable_snd)
  · change ((χ (γ.1 * g.1) : Circle) : ℂ) * ψ (γ.2 * g.2) = χ g.1 * ψ g.2
    rw [← Circle.coe_mul, map_mul, map_mul, mul_mul_mul_comm, hΓ γ hγ, one_mul, Circle.coe_mul]
  · obtain ⟨ha, h1 : a.2 = 1⟩ := ha
    change ((χ (a.1 * g.1) : Circle) : ℂ) * ψ (a.2 * g.2) = χ g.1 * ψ g.2
    rw [h1, one_mul, map_mul, hA _ ha, one_mul]
  · rw [characterFunction, ← Circle.coe_mul, Circle.norm_coe]

end Function

section Global

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {Ginf : Type*} [Group Ginf] [TopologicalSpace Ginf]
  [ChartedSpace H Ginf] [LieGroup 𝓜 ∞ Ginf] (Kinf : Subgroup Ginf) [CompactSpace Kinf]
  {Gfin : Type*} [Group Gfin] [TopologicalSpace Gfin] [IsTopologicalGroup Gfin] [MeasureSpace Gfin]
  [BorelSpace Gfin] [(volume : Measure Gfin).IsHaarMeasure]
  (χ : Ginf →* Circle) (hχ : (fun x => (χ x : ℂ)) ∈ smoothComplexFunctions 𝓜 Ginf)
  (ψ : Gfin →* Circle) (hψ : IsLocallyConstant ψ)

/-- The module over the global Hecke algebra of the character `χ ψ` of `G(F_∞) × G(𝔸^∞)`. -/
def characterHeckeRep : GlobalHeckeRepresentation 𝓜 Ginf Gfin Kinf ℂ ℂ where
  inf := characterArchimedean Kinf χ hχ
  fin := characterHecke volume ψ hψ

omit [IsTopologicalGroup Gfin] [BorelSpace Gfin] [(volume : Measure Gfin).IsHaarMeasure] in
/-- The global Hecke algebra acts on the function `χ ψ` as on the module of `χ ψ`. -/
theorem heckeAction_characterFunction
    (p : archimedeanHeckeAlgebra 𝓜 Ginf Kinf × smoothCompactSupport Gfin) (z : ℂ) :
    heckeAction 𝓜 Ginf Gfin Kinf p (z • characterFunction χ ψ) =
      (p.1.1 ⟨_, hχ⟩ * ∫ h, p.2.1 h * ψ h) • z • characterFunction χ ψ := by
  funext x
  have hs : ∀ h : Gfin, (fun y => (z • characterFunction χ ψ) (y, x.2 * h)) =
      ((z * ψ (x.2 * h)) • (⟨_, hχ⟩ : smoothComplexFunctions 𝓜 Ginf)).1 := fun h =>
    funext fun y => by
      change z * (χ y * ψ (x.2 * h)) = z * ψ (x.2 * h) * χ y
      ring
  have hR : ((p.1.1 ⟨_, hχ⟩ * ∫ h, p.2.1 h * ψ h) • z • characterFunction χ ψ) x =
      ∫ h, p.1.1 ⟨_, hχ⟩ * (z * (χ x.1 * ψ x.2)) * (p.2.1 h * ψ h) := by
    rw [integral_const_mul]
    change _ * _ * (z * (χ x.1 * ψ x.2)) = _
    ring
  rw [hR]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  have hm : (fun y => (z • characterFunction χ ψ) (y, x.2 * h)) ∈
      smoothComplexFunctions 𝓜 Ginf := by
    rw [hs h]
    exact Subtype.property _
  have he : (⟨_, hm⟩ : smoothComplexFunctions 𝓜 Ginf) = (z * ψ (x.2 * h)) • ⟨_, hχ⟩ :=
    Subtype.ext (hs h)
  simp only
  rw [dif_pos hm, he, map_smul, translate_character χ hχ, map_smul, map_smul, map_mul,
    Circle.coe_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- The global Hecke algebra acts on the module of `χ ψ` by scalars. -/
theorem characterHeckeRep_act (S : archimedeanHeckeAlgebra 𝓜 Ginf Kinf)
    (f : smoothCompactSupport Gfin) : (characterHeckeRep Kinf χ hχ ψ hψ).act (S ⊗ₜ f) =
      (S.1 ⟨_, hχ⟩ * ∫ h, f.1 h * ψ h) • 1 := by
  refine TensorProduct.ext' fun u v => ?_
  change (S.1 ⟨_, hχ⟩ • u) ⊗ₜ[ℂ] ((∫ h, f.1 h * ψ h) • v) =
    (S.1 ⟨_, hχ⟩ * ∫ h, f.1 h * ψ h) • (u ⊗ₜ[ℂ] v)
  rw [smul_tmul_smul]

end Global

section GK

attribute [local instance] LieRing.ofAssociativeRing

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {𝓜 : ModelWithCorners ℝ E H} {Ginf : Type*} [Group Ginf]
  [TopologicalSpace Ginf] [ChartedSpace H Ginf] [LieGroup 𝓜 ∞ Ginf]
  (D : LieGroup.LieAlgebraDatum 𝓜 Ginf) (χ : Ginf →* Circle)
  (hχ : (fun x => (χ x : ℂ)) ∈ smoothComplexFunctions 𝓜 Ginf)

/-- The derivative `dχ : 𝔤 → ℂ` of a smooth character `χ`. -/
def characterDeriv : GroupLieAlgebra 𝓜 Ginf →ₗ[ℝ] ℂ where
  toFun X := (D.deriv X ⟨_, hχ⟩).1 1
  map_add' X Y := by rw [map_add]; rfl
  map_smul' c X := by rw [map_smul]; rfl

/-- The derivative of a character `χ` along `g exp tX` is `χ(g) dχ(X)`. -/
theorem hasDerivAt_character (X : GroupLieAlgebra 𝓜 Ginf) (g : Ginf) :
    HasDerivAt (fun t : ℝ => (χ (g * D.exp (t • X)) : ℂ)) (χ g * characterDeriv D χ hχ X) 0 := by
  refine ((D.hasDerivAt X ⟨_, hχ⟩ 1).const_mul (χ g : ℂ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => ?_)
  change ((χ (g * D.exp (t • X)) : Circle) : ℂ) = χ g * χ (1 * D.exp (t • X))
  rw [one_mul, map_mul, Circle.coe_mul]

/-- The right-invariant derivation of `X` multiplies a character `χ` by `dχ(X)`. -/
theorem deriv_character (X : GroupLieAlgebra 𝓜 Ginf) :
    D.deriv X ⟨_, hχ⟩ = characterDeriv D χ hχ X • ⟨_, hχ⟩ :=
  Subtype.ext <| funext fun g => ((D.hasDerivAt X ⟨_, hχ⟩ g).unique
    (hasDerivAt_character D χ hχ X g)).trans (mul_comm _ _)

/-- The derivative of a character vanishes on brackets. -/
theorem characterDeriv_lie (X Y : GroupLieAlgebra 𝓜 Ginf) : characterDeriv D χ hχ ⁅X, Y⁆ = 0 := by
  change (D.deriv ⁅X, Y⁆ ⟨_, hχ⟩).1 1 = 0
  rw [LieHom.map_lie]
  change (D.deriv X (D.deriv Y ⟨_, hχ⟩) - D.deriv Y (D.deriv X ⟨_, hχ⟩)).1 1 = 0
  rw [deriv_character, map_smul, deriv_character, map_smul, deriv_character, smul_comm, sub_self]
  rfl

/-- The derivative of a character is invariant under conjugation. -/
theorem characterDeriv_eq_of_conj {X Y : GroupLieAlgebra 𝓜 Ginf} {k : Ginf}
    (h : ∀ t : ℝ, D.exp (t • Y) = k * D.exp (t • X) * k⁻¹) :
    characterDeriv D χ hχ Y = characterDeriv D χ hχ X := by
  refine (D.hasDerivAt Y ⟨_, hχ⟩ 1).unique ((D.hasDerivAt X ⟨_, hχ⟩ 1).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => ?_))
  change ((χ (1 * D.exp (t • Y)) : Circle) : ℂ) = χ (1 * D.exp (t • X))
  rw [h, one_mul, one_mul, map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]

variable (Kinf : Subgroup Ginf) {Ad : Representation ℝ Kinf (GroupLieAlgebra 𝓜 Ginf)}
  {𝔨 : LieSubalgebra ℝ (GroupLieAlgebra 𝓜 Ginf)} {expK : 𝔨 → Kinf}

/-- The `(𝔤, K_∞)`-module of a smooth character `χ` of `G(F_∞)`. -/
def characterGK (hexp : ∀ (X : 𝔨) (t : ℝ),
      ((expK (t • X) : Kinf) : Ginf) = D.exp (t • (X : GroupLieAlgebra 𝓜 Ginf)))
    (hAd : ∀ (k : Kinf) (X : GroupLieAlgebra 𝓜 Ginf) (t : ℝ),
      D.exp (t • Ad k X) = (k : Ginf) * D.exp (t • X) * (k : Ginf)⁻¹) :
    GKModule (GroupLieAlgebra 𝓜 Ginf) Kinf Ad 𝔨 expK ℂ where
  lie :=
    { toFun := fun X => characterDeriv D χ hχ X • 1
      map_add' := fun X Y => by rw [map_add, add_smul]
      map_smul' := fun c X => by rw [map_smul, smul_assoc, RingHom.id_apply] }
  map_lie X Y := by
    change characterDeriv D χ hχ ⁅X, Y⁆ • (1 : Module.End ℂ ℂ) =
      (characterDeriv D χ hχ X • 1) * (characterDeriv D χ hχ Y • 1) -
        (characterDeriv D χ hχ Y • 1) * (characterDeriv D χ hχ X • 1)
    rw [characterDeriv_lie, smul_mul_smul, smul_mul_smul, mul_comm, sub_self, zero_smul]
  rep :=
    { toFun := fun k => (χ k : ℂ) • 1
      map_one' := by simp
      map_mul' := fun k l => by
        rw [Subgroup.coe_mul, map_mul, Circle.coe_mul, smul_mul_smul, mul_one] }
  continuous_apply v ℓ := by
    have h : Continuous fun k : Kinf => (χ k : ℂ) :=
      (ContMDiff.continuous (I := 𝓜) hχ).comp continuous_subtype_val
    refine (h.mul_const (ℓ v)).congr fun k => ?_
    exact (map_smul ℓ (χ k : ℂ) v).symm
  exists_decomposition := by
    obtain ⟨W, h0, h1⟩ : ∃ W : ℕ → Submodule ℂ ℂ, W 0 = ⊤ ∧ ∀ i ≠ 0, W i = ⊥ :=
      ⟨fun i => if i = 0 then ⊤ else ⊥, if_pos rfl, fun i hi => if_neg hi⟩
    refine ⟨W, fun i => ?_, top_unique (h0 ▸ le_iSup W 0), fun i => ⟨inferInstance, fun k => ?_⟩⟩
    · rcases eq_or_ne i 0 with rfl | hi
      · exact disjoint_bot_right.mono_right (iSup₂_le fun j hj => (h1 j hj).le)
      · exact h1 i hi ▸ disjoint_bot_left
    · rcases eq_or_ne i 0 with rfl | hi
      · exact h0 ▸ fun _ _ => Submodule.mem_top
      · exact h1 i hi ▸ bot_le
  hasDerivAt X v ℓ := by
    have h := (D.hasDerivAt X ⟨_, hχ⟩ 1).mul_const (ℓ v)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    · exact (map_smul ℓ (characterDeriv D χ hχ X) v).symm
    · change ℓ ((χ (expK (t • X)) : ℂ) • v) = χ (1 * D.exp (t • X)) * ℓ v
      rw [map_smul, hexp, one_mul, smul_eq_mul]
  conj_eq k X := by
    change ((χ k : ℂ) • (1 : Module.End ℂ ℂ)) * (characterDeriv D χ hχ X • 1) *
      ((χ (k⁻¹ : Kinf) : ℂ) • 1) = characterDeriv D χ hχ (Ad k X) • 1
    rw [characterDeriv_eq_of_conj D χ hχ (hAd k X), smul_mul_smul, smul_mul_smul, mul_one, mul_one,
      mul_right_comm, ← Circle.coe_mul, ← map_mul, Subgroup.coe_inv, mul_inv_cancel, map_one,
      Circle.coe_one, one_mul]

variable {Gfin : Type*} [Group Gfin] (ψ : Gfin →* Circle)

/-- The scalars by which `𝔤`, `K_∞` and `G(𝔸^∞)` act on the module of `χ ψ`. -/
def characterScalar : GroupLieAlgebra 𝓜 Ginf ⊕ Kinf ⊕ Gfin → ℂ
  | .inl X => characterDeriv D χ hχ X
  | .inr (.inl k) => χ k
  | .inr (.inr y) => ψ y

/-- A character as a one-dimensional representation. -/
def characterRep : Representation ℂ Gfin ℂ where
  toFun y := (ψ y : ℂ) • 1
  map_one' := by simp
  map_mul' x y := by rw [map_mul, Circle.coe_mul, smul_mul_smul, mul_one]

/-- A locally constant character is an admissible representation. -/
theorem isAdmissible_characterRep [TopologicalSpace Gfin] (hG : Subgroup.CompactOpenBasis Gfin)
    (hψ : IsLocallyConstant ψ) : (characterRep ψ).IsAdmissible := by
  refine ⟨⟨hG, fun v => ⟨ψ.ker, hψ.isOpen_fiber 1, fun k hk => ?_⟩⟩, fun _ _ _ => inferInstance⟩
  change (ψ k : ℂ) • v = v
  rw [MonoidHom.mem_ker.1 hk, Circle.coe_one, one_smul]

/-- `𝔤`, `K_∞` and `G(𝔸^∞)` act by scalars on the module of `χ ψ`. -/
theorem gkTensorAction_characterGK (hexp : ∀ (X : 𝔨) (t : ℝ),
      ((expK (t • X) : Kinf) : Ginf) = D.exp (t • (X : GroupLieAlgebra 𝓜 Ginf)))
    (hAd : ∀ (k : Kinf) (X : GroupLieAlgebra 𝓜 Ginf) (t : ℝ),
      D.exp (t • Ad k X) = (k : Ginf) * D.exp (t • X) * (k : Ginf)⁻¹)
    (i : GroupLieAlgebra 𝓜 Ginf ⊕ Kinf ⊕ Gfin) :
    gkTensorAction (characterGK D χ hχ Kinf hexp hAd) (characterRep ψ) i =
      characterScalar D χ hχ Kinf ψ i • 1 := by
  rcases i with X | k | y
  · exact TensorProduct.ext' fun u v => (smul_tmul' (characterDeriv D χ hχ X) u v).symm
  · exact TensorProduct.ext' fun u v => (smul_tmul' (χ k : ℂ) u v).symm
  · exact TensorProduct.ext' fun u v => tmul_smul (ψ y : ℂ) u v

/-- `𝔤`, `K_∞` and `G(𝔸^∞)` act on the function `χ ψ` as on its module. -/
theorem gkAction_characterFunction (i : GroupLieAlgebra 𝓜 Ginf ⊕ Kinf ⊕ Gfin) (z : ℂ) :
    gkAction 𝓜 Ginf Kinf D i (z • characterFunction χ ψ) =
      characterScalar D χ hχ Kinf ψ i • z • characterFunction χ ψ := by
  funext x
  rcases i with X | k | y
  · have h := ((hasDerivAt_character D χ hχ X x.1).mul_const (ψ x.2 : ℂ)).const_mul z
    refine h.deriv.trans ?_
    change z * (χ x.1 * characterDeriv D χ hχ X * ψ x.2) =
      characterDeriv D χ hχ X * (z * (χ x.1 * ψ x.2))
    ring
  · change z * ((χ (x.1 * k) : Circle) * ψ (x.2 * 1)) = χ k * (z * (χ x.1 * ψ x.2))
    rw [map_mul, Circle.coe_mul, mul_one]
    ring
  · change z * ((χ (x.1 * 1) : Circle) * ψ (x.2 * y)) = ψ y * (z * (χ x.1 * ψ x.2))
    rw [map_mul ψ, Circle.coe_mul, mul_one]
    ring

variable [TopologicalSpace Gfin] [MeasurableSpace Gfin] [BorelSpace Gfin] [MeasurableSpace Ginf]
  [BorelSpace Ginf]

/-- A unitary character of `G(𝔸)` that is trivial on `G(F)` and on `A_G` spans a subrepresentation
of the smooth square-integrable functions on the quotient that is isomorphic to its module. -/
theorem isSubrepresentationOf_characterGK (hψ : IsLocallyConstant ψ) (hexp : ∀ (X : 𝔨) (t : ℝ),
      ((expK (t • X) : Kinf) : Ginf) = D.exp (t • (X : GroupLieAlgebra 𝓜 Ginf)))
    (hAd : ∀ (k : Kinf) (X : GroupLieAlgebra 𝓜 Ginf) (t : ℝ),
      D.exp (t • Ad k X) = (k : Ginf) * D.exp (t • X) * (k : Ginf)⁻¹)
    {Γ : Subgroup (Ginf × Gfin)} {A : Subgroup Ginf} (hΓ : ∀ γ ∈ Γ, χ γ.1 * ψ γ.2 = 1)
    (hA : ∀ a ∈ A, χ a = 1) (μ : Measure (Quotient (QuotientGroup.rightRel (Γ ⊔ A.prod ⊥))))
    [IsFiniteMeasure μ] : IsSubrepresentationOf
      (gkTensorAction (characterGK D χ hχ Kinf hexp hAd) (characterRep ψ)) (gkAction 𝓜 Ginf Kinf D)
      (automorphicL2 Γ (A.prod ⊥) μ ⊓ smoothInfFunctions 𝓜 Ginf Gfin) := by
  refine isSubrepresentationOf_of_scalar (TensorProduct.lid ℂ ℂ)
    (gkTensorAction_characterGK D χ hχ Kinf ψ hexp hAd) (characterFunction_ne_zero χ ψ)
    (gkAction_characterFunction D χ hχ Kinf ψ)
    ⟨characterFunction_mem_automorphicL2 hχ hψ hΓ hA μ, fun y => ?_⟩
  refine cast (congrArg (· ∈ smoothComplexFunctions 𝓜 Ginf) (funext fun x => ?_))
    (Submodule.smul_mem (smoothComplexFunctions 𝓜 Ginf) (ψ y : ℂ) hχ)
  exact mul_comm _ _

end GK

end ComplementaryLemmas
