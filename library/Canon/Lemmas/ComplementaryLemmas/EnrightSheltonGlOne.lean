import Canon.RepresentationTheory.Categorification.ParabolicO
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Localization.Equivalence

/-!
# The Enright–Shelton equivalence for `gl_1`

Removing the only column of the pyramid `[1]`, of height `n = 1`, turns the block `O_1` of `gl_1`
into the block of `gl_0`: the modules of the first are those on which `gl_1` acts by one fixed
character, the second consists of the finite-dimensional vector spaces. The equivalence is the
restriction of scalars along `U(gl_0) → U(gl_1)`, and the same functor on each term of a complex
gives the equivalence of the derived categories. The functor `f_•` vanishes on both blocks.
-/

namespace ComplementaryLemmas.EnrightSheltonGlOne

open CategoryTheory UniversalEnvelopingAlgebra

open scoped ModuleCat

attribute [local instance 100] LieRing.ofAssociativeRing

section Verma

/-- `U(L)` over `ℚ`. -/
abbrev UL (L : Type) [LieRing L] [LieAlgebra ℚ L] := UniversalEnvelopingAlgebra ℚ L

variable {L : Type} [LieRing L] [LieAlgebra ℚ L]

/-- `ℚ` as a `U(L)`-module through a character `φ`. -/
noncomputable abbrev charModule (L : Type) [LieRing L] [LieAlgebra ℚ L] (φ : (UL L) →ₐ[ℚ] ℚ) :
    ModuleCat.{0} (UL L) :=
  (ModuleCat.restrictScalars φ.toRingHom).obj (ModuleCat.of ℚ ℚ)

/-- If every vector is a multiple of one vector, the finite-quotient kernel vanishes. -/
theorem finiteQuotientKernel_eq_bot {M : Type} [AddCommGroup M] [Module (UL L) M] [Module ℚ M]
    [IsScalarTower ℚ (UL L) M] (𝔭 : LieSubalgebra ℚ L) (q₁ : M)
    (h : ∀ m : M, ∃ c : ℚ, m = algebraMap ℚ (UL L) c • q₁) : finiteQuotientKernel M 𝔭 = ⊥ := by
  refine le_bot_iff.mp (sInf_le ?_)
  intro q
  refine ⟨⊤, Submodule.mem_top, ?_, fun _ _ _ _ => Submodule.mem_top⟩
  have e : (⊤ : Submodule ℚ (M ⧸ (⊥ : Submodule (UL L) M))) =
      ℚ ∙ (Submodule.Quotient.mk q₁ : M ⧸ (⊥ : Submodule (UL L) M)) := by
    refine (eq_top_iff.mpr fun q _ => ?_).symm
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨c, rfl⟩ := h m
    rw [Submodule.Quotient.mk_smul, algebraMap_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  rw [e]
  infer_instance

variable (𝔟 : LieSubalgebra ℚ L) (χ : LieAlgebra.LieCharacter ℚ 𝔟) (φ : (UL L) →ₐ[ℚ] ℚ)
  (hφ : ∀ x : 𝔟, φ (ι ℚ (x : L)) = χ x)

include hφ in
theorem verma_span_le_ker : Submodule.span (UL L)
    (Set.range fun x : 𝔟 ↦ ι ℚ (x : L) - algebraMap ℚ _ (χ x)) ≤ RingHom.ker φ.toRingHom := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, rfl⟩
  change φ (_ - _) = 0
  rw [map_sub, AlgHom.commutes, hφ, Algebra.algebraMap_self, RingHom.id_apply, sub_self]

include hφ in
/-- The character `[u] ↦ φ(u)` on the Verma module, `U(L)`-linear. -/
noncomputable def vermaChar : inducedCharacterModule 𝔟 χ →ₗ[(UL L)] charModule L φ :=
  Submodule.liftQ _ (LinearMap.toSpanSingleton (UL L) (charModule L φ) (show ℚ from 1)) <| by
    intro y hy
    have := verma_span_le_ker 𝔟 χ φ hφ hy
    change φ y * 1 = 0
    rw [show φ y = 0 from this, zero_mul]

theorem vermaChar_mk (u : (UL L)) :
    vermaChar 𝔟 χ φ hφ (Submodule.Quotient.mk u) = (show charModule L φ from φ u) := by
  change φ u * 1 = φ u
  rw [mul_one]

include hφ in
/-- When `𝔟` is all of `L`, `[u] = φ(u) [1]` in the Verma module. -/
theorem verma_mk_eq (htot : ∀ x : L, x ∈ 𝔟) (u : (UL L)) :
    (Submodule.Quotient.mk u : inducedCharacterModule 𝔟 χ) =
      algebraMap ℚ (UL L) (φ u) • Submodule.Quotient.mk 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, mkAlgHom ℚ L t = u := RingCon.mkₐ_surjective _ u
  induction t using TensorAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
      ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  | ι x =>
    change (Submodule.Quotient.mk (ι ℚ x) : inducedCharacterModule 𝔟 χ) =
      algebraMap ℚ (UL L) (φ (ι ℚ x)) • _
    have hx := hφ ⟨x, htot x⟩
    change φ (ι ℚ x) = _ at hx
    rw [hx, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.eq]
    exact Submodule.subset_span ⟨⟨x, htot x⟩, rfl⟩
  | mul a b ha hb =>
    rw [map_mul, map_mul, ← smul_eq_mul, Submodule.Quotient.mk_smul, hb, smul_smul,
      ← Algebra.commutes, ← smul_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, ha,
      smul_smul, ← map_mul, mul_comm]
  | add a b ha hb =>
    rw [map_add, map_add, Submodule.Quotient.mk_add, ha, hb, map_add, add_smul]

/-- When `𝔟` is all of `L`: `Q_𝔭 M(χ) ≅ ℚ_φ`. -/
noncomputable def bernsteinVermaIso (htot : ∀ x : L, x ∈ 𝔟) (𝔭 : LieSubalgebra ℚ L) :
    (bernsteinFunctor 𝔭).obj (ModuleCat.of (UL L) (inducedCharacterModule 𝔟 χ)) ≅
      charModule L φ := by
  have hb := finiteQuotientKernel_eq_bot (M := ModuleCat.of (UL L) (inducedCharacterModule 𝔟 χ)) 𝔭
    (Submodule.Quotient.mk 1) fun m => by
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ m
      exact ⟨φ u, verma_mk_eq 𝔟 χ φ hφ htot u⟩
  have hinj : Function.Injective (vermaChar 𝔟 χ φ hφ) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro m hm
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    rw [LinearMap.mem_ker, vermaChar_mk] at hm
    rw [Submodule.mem_bot, verma_mk_eq 𝔟 χ φ hφ htot u]
    change algebraMap ℚ (UL L) (φ u) • _ = _
    rw [show φ u = 0 from hm, map_zero, zero_smul]
  refine LinearEquiv.toModuleIso (LinearEquiv.ofBijective ((vermaChar 𝔟 χ φ hφ).comp
    (Submodule.quotEquivOfEqBot _ hb).toLinearMap) ⟨?_, fun c => ?_⟩)
  · exact fun x y hxy => (Submodule.quotEquivOfEqBot _ hb).injective (hinj hxy)
  · refine ⟨(Submodule.quotEquivOfEqBot _ hb).symm
      (Submodule.Quotient.mk (algebraMap ℚ (UL L) c)), ?_⟩
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.apply_symm_apply, vermaChar_mk]
    exact φ.commutes c

end Verma

section Blocks

/-- The Lie algebra `gl_N` over the rational numbers. -/
abbrev gl (N : ℕ) := Matrix (Fin N) (Fin N) ℚ

/-- The enveloping algebra of `gl_N`. -/
abbrev 𝒰 (N : ℕ) := UniversalEnvelopingAlgebra ℚ (gl N)

theorem mem_glParabolic_one (π : List ℕ) (x : gl 1) : x ∈ glParabolic ℚ 1 π := by
  change Matrix.BlockTriangular _ _
  intro i j h
  rw [Subsingleton.elim i j] at h
  exact absurd h (lt_irrefl _)

theorem mem_glCartan_one (x : gl 1) : x ∈ glCartan ℚ 1 := by
  refine (LieSubalgebra.mem_inf _ _ _).mpr ⟨mem_glParabolic_one _ x, ?_⟩
  change Matrix.BlockTriangular _ _
  intro i j h
  rw [Subsingleton.elim i j] at h
  exact absurd h (lt_irrefl _)

theorem mem_gl_zero (𝔟 : LieSubalgebra ℚ (gl 0)) (x : gl 0) : x ∈ 𝔟 :=
  Subsingleton.elim 0 x ▸ 𝔟.zero_mem

theorem gl_one_eq (x : gl 1) : x = x 0 0 • (1 : gl 1) := by
  ext i j
  fin_cases i
  fin_cases j
  simp

/-- A Borel character of `gl_1` as a character of `gl_1` itself. -/
def glOneChar (χ : LieAlgebra.LieCharacter ℚ (glParabolic ℚ 1 (List.replicate 1 1))) :
    (gl 1) →ₗ⁅ℚ⁆ ℚ where
  toFun x := χ ⟨x, mem_glParabolic_one _ x⟩
  map_add' x y := map_add χ ⟨x, mem_glParabolic_one _ x⟩ ⟨y, mem_glParabolic_one _ y⟩
  map_smul' c x := map_smul χ c ⟨x, mem_glParabolic_one _ x⟩
  map_lie' {x y} := χ.map_lie ⟨x, mem_glParabolic_one _ x⟩ ⟨y, mem_glParabolic_one _ y⟩

/-- The algebra character of `U(gl_1)` extending a Borel character. -/
noncomputable def glOnePhi (χ : LieAlgebra.LieCharacter ℚ (glParabolic ℚ 1 (List.replicate 1 1))) :
    (𝒰 1) →ₐ[ℚ] ℚ :=
  lift ℚ (glOneChar χ)

theorem glOnePhi_ι (χ : LieAlgebra.LieCharacter ℚ (glParabolic ℚ 1 (List.replicate 1 1)))
    (x : glParabolic ℚ 1 (List.replicate 1 1)) : glOnePhi χ (ι ℚ (x : gl 1)) = χ x := by
  simp only [glOnePhi, lift_ι_apply]
  rfl

/-- The augmentation of `U(gl_0) = ℚ`. -/
noncomputable def eps0 : (𝒰 0) →ₐ[ℚ] ℚ := lift ℚ 0

theorem eps0_ι {𝔟 : LieSubalgebra ℚ (gl 0)} (χ : LieAlgebra.LieCharacter ℚ 𝔟) (x : 𝔟) :
    eps0 (ι ℚ (x : gl 0)) = χ x := by
  rw [Subsingleton.elim x 0]
  simp [eps0]

theorem algebraMap_eps0 (z : 𝒰 0) : algebraMap ℚ (𝒰 0) (eps0 z) = z := by
  have : (Algebra.ofId ℚ (𝒰 0)).comp eps0 = AlgHom.id ℚ _ :=
    UniversalEnvelopingAlgebra.hom_ext ℚ (LieHom.ext fun x => by
      rw [Subsingleton.elim x 0]
      simp)
  exact congrArg (fun f : (𝒰 0) →ₐ[ℚ] (𝒰 0) => f z) this

/-- The weight of the `gl_1` block `O_1`. -/
def w1 : ℕ → ℤ := fun i => if h : i < 1 then ((default : Fin 1 → Fin 1) ⟨i, h⟩ : ℤ) + 1 else 0

/-- The Borel character of the central character of `O_1` for `gl_1`. -/
noncomputable def chi1 : LieAlgebra.LieCharacter ℚ (glParabolic ℚ 1 (List.replicate 1 1)) :=
  extendCharacter (glCartan ℚ 1) _ inf_le_left (glWeight ℚ 1 w1)

/-- `φ₁ : U(gl_1) → ℚ`, the central character of `O_1`. -/
noncomputable def phi1 : (𝒰 1) →ₐ[ℚ] ℚ := glOnePhi chi1

/-- `U(gl_0) → U(gl_1)` through the augmentation. -/
noncomputable def psi : (𝒰 0) →ₐ[ℚ] (𝒰 1) := (Algebra.ofId ℚ _).comp eps0

/-- `U(gl_1) → U(gl_0)` through `φ₁`. -/
noncomputable def chiHom : (𝒰 1) →ₐ[ℚ] (𝒰 0) := (Algebra.ofId ℚ _).comp phi1

theorem psi_chiHom (u : 𝒰 1) : psi (chiHom u) = algebraMap ℚ _ (phi1 u) := by
  simp [psi, chiHom]

theorem chiHom_psi (z : 𝒰 0) : chiHom (psi z) = z := by
  simp [psi, chiHom, algebraMap_eps0]

theorem ι_one_comm (u : 𝒰 1) : u * ι ℚ (1 : gl 1) = ι ℚ (1 : gl 1) * u := by
  obtain ⟨t, rfl⟩ : ∃ t, mkAlgHom ℚ (gl 1) t = u := RingCon.mkₐ_surjective _ u
  induction t using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes, Algebra.commutes]
  | ι x =>
    change ι ℚ x * _ = _ * ι ℚ x
    rw [gl_one_eq x, map_smul, smul_mul_assoc, mul_smul_comm]
  | mul a b ha hb => rw [map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | add a b ha hb => rw [map_add, add_mul, mul_add, ha, hb]

/-- The truncation ideal of `O_1` for `gl_1` is the central character of `M(w₁)`. -/
theorem mem_truncation_one :
    (⟨ι ℚ (1 : gl 1) - algebraMap ℚ _ (phi1 (ι ℚ 1)), Subalgebra.mem_center_iff.mpr fun b => by
      rw [mul_sub, sub_mul, ι_one_comm, Algebra.commutes]⟩ : Subalgebra.center ℚ (𝒰 1)) ∈
      glTruncationIdeal ℚ 1 1 := by
  refine Submodule.mem_iInf _ |>.mpr fun a => ?_
  obtain rfl : a = default := Subsingleton.elim _ _
  change (_ : 𝒰 1) • (Submodule.Quotient.mk 1 : inducedCharacterModule _ chi1) = 0
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
  have := glOnePhi_ι chi1 ⟨1, mem_glParabolic_one _ 1⟩
  change phi1 _ = _ at this
  rw [this]
  exact Submodule.subset_span ⟨⟨1, mem_glParabolic_one _ 1⟩, rfl⟩

theorem pow_smul_of_smul {M : Type} [AddCommGroup M] [Module (𝒰 1) M] (z : 𝒰 1) (r : ℚ) (m : M)
    (h : z • m = algebraMap ℚ (𝒰 1) r • m) (n : ℕ) :
    z ^ n • m = algebraMap ℚ (𝒰 1) (r ^ n) • m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_smul, h, smul_smul, ← Algebra.commutes, ← smul_smul, ih, smul_smul,
      ← map_mul, pow_succ, mul_comm]

/-- On a module of the `gl_1` block `O_1` (or zero), `U(gl_1)` acts through `φ₁`. -/
theorem smul_eq_phi1 (M : ModuleCat.{0} (𝒰 1))
    (hM : glBlock ℚ 1 [1] (glTruncationIdeal ℚ 1 1) M ∨ Limits.IsZero M) (u : 𝒰 1) (m : M) :
    u • m = algebraMap ℚ (𝒰 1) (phi1 u) • m := by
  rcases hM with ⟨⟨⟨_, hwt, _⟩, _⟩, hprim⟩ | hM
  swap
  · have := ModuleCat.isZero_iff_subsingleton.mp hM
    exact Subsingleton.elim _ _
  have hA : ∀ m : M, ι ℚ (1 : gl 1) • m = algebraMap ℚ (𝒰 1) (phi1 (ι ℚ 1)) • m := by
    intro m
    have hm : m ∈ Submodule.span ℚ _ := hwt ▸ Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨μ, hμ⟩ := Set.mem_iUnion.mp hx
      have h1 := hμ ⟨1, mem_glCartan_one 1⟩
      rw [← algebraMap_smul (𝒰 1)] at h1
      obtain ⟨n, hn⟩ : x ∈ primaryComponent (glTruncationIdeal ℚ 1 1) M :=
        hprim ▸ Submodule.mem_top
      have hz := hn _ (Ideal.pow_mem_pow mem_truncation_one n)
      rw [SubmonoidClass.coe_pow] at hz
      change (ι ℚ (1 : gl 1) - algebraMap ℚ (𝒰 1) (phi1 (ι ℚ 1))) ^ n • x = 0 at hz
      rw [pow_smul_of_smul _ (μ ⟨1, mem_glCartan_one 1⟩ - phi1 (ι ℚ 1)) x
        (by rw [sub_smul, h1, map_sub, sub_smul]), algebraMap_smul, smul_eq_zero] at hz
      rcases hz with hz | rfl
      · rw [← sub_eq_zero.mp (pow_eq_zero_iff'.mp hz).1]
        exact h1
      · simp
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add, smul_add, hx, hy]
    | smul a x _ hx => rw [smul_comm, hx, smul_comm]
  obtain ⟨t, rfl⟩ : ∃ t, mkAlgHom ℚ (gl 1) t = u := RingCon.mkₐ_surjective _ u
  induction t using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply]
  | ι x =>
    change ι ℚ x • m = algebraMap ℚ (𝒰 1) (phi1 (ι ℚ x)) • m
    have hx : ι ℚ x = algebraMap ℚ (𝒰 1) (x 0 0) * ι ℚ (1 : gl 1) := by
      conv_lhs => rw [gl_one_eq x]
      rw [map_smul, Algebra.smul_def]
    rw [hx, mul_smul, hA, smul_smul, map_mul phi1, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply, map_mul]
  | mul a b ha hb =>
    rw [map_mul, mul_smul, hb, smul_smul, ← Algebra.commutes, ← smul_smul, ha, smul_smul,
      map_mul phi1, map_mul (algebraMap ℚ (𝒰 1)), Algebra.commutes]
  | add a b ha hb => rw [map_add, add_smul, ha, hb, map_add, map_add, add_smul]

/-- Restriction along a ring map along which every scalar is realised preserves finiteness. -/
theorem finite_restrictScalars {R S : Type} [Ring R] [Ring S] (f : R →+* S) (N : ModuleCat.{0} S)
    [Module.Finite S N] (h : ∀ s : S, ∃ r : R, ∀ x : N, s • x = f r • x) :
    Module.Finite R ((ModuleCat.restrictScalars f).obj N) := by
  obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := S) (M := N)
  refine ⟨⟨T, Submodule.eq_top_iff'.mpr fun x => ?_⟩⟩
  have hx : (x : N) ∈ Submodule.span S (T : Set N) := by rw [hT]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul s y _ hy =>
    obtain ⟨r, hr⟩ := h s
    have e : s • y = (r • y : (ModuleCat.restrictScalars f).obj N) := hr y
    convert Submodule.smul_mem _ r hy using 1
    exact e

/-- Every `U(gl_0)`-module is locally finite. -/
theorem locallyFinite_zero (M : ModuleCat.{0} (𝒰 0)) (𝔭 : LieSubalgebra ℚ (gl 0)) :
    IsLocallyFinite M 𝔭 := fun m => ⟨ℚ ∙ m, Submodule.mem_span_singleton_self m, inferInstance,
  fun x _ v _ => by rw [Subsingleton.elim x 0, map_zero, zero_smul]; exact Submodule.zero_mem _⟩

/-- The `gl_0` block `O_1`: every finitely generated `U(gl_0)`-module. -/
theorem mem_block_zero (M : ModuleCat.{0} (𝒰 0)) [Module.Finite (𝒰 0) M] :
    glBlock ℚ 0 ([1].eraseIdx 0) (glTruncationIdeal ℚ 0 1) M := by
  refine ⟨⟨⟨inferInstance, ?_, locallyFinite_zero M _⟩, locallyFinite_zero M _⟩, ?_⟩
  · refine eq_top_iff.mpr fun m _ => Submodule.subset_span (Set.mem_iUnion.mpr ⟨0, fun h => ?_⟩)
    rw [Subsingleton.elim (h : gl 0) 0, map_zero, zero_smul, LinearMap.zero_apply, zero_smul]
  · refine eq_top_iff.mpr fun m _ => ⟨1, fun z hz => ?_⟩
    rw [pow_one] at hz
    have hz' := Submodule.mem_iInf _ |>.mp hz default
    change ((z : 𝒰 0) • Submodule.Quotient.mk 1 : inducedCharacterModule _ _) = 0 at hz'
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one] at hz'
    have h0 := congrArg (vermaChar _ _ eps0 (eps0_ι _)) hz'
    rw [vermaChar_mk, map_zero] at h0
    rw [← algebraMap_eps0 (z : 𝒰 0), show eps0 (z : 𝒰 0) = 0 from h0, map_zero, zero_smul]

/-- `Res_χ` on `U(gl_0)`-modules: `U(gl_1)` acts through `φ₁`. -/
theorem resChi_smul (N : ModuleCat.{0} (𝒰 0)) (u : 𝒰 1)
    (n : (ModuleCat.restrictScalars chiHom.toRingHom).obj N) : u • n = phi1 u • n := by
  rw [← algebraMap_smul (𝒰 1) (phi1 u) n]
  change chiHom u • (n : N) = chiHom (algebraMap ℚ _ (phi1 u)) • (n : N)
  rw [AlgHom.commutes]
  rfl

/-- `Res_χ` sends the `gl_0` block into the `gl_1` block. -/
theorem mem_block_one (N : ModuleCat.{0} (𝒰 0))
    (hN : glBlock ℚ 0 ([1].eraseIdx 0) (glTruncationIdeal ℚ 0 1) N) :
    glBlock ℚ 1 [1] (glTruncationIdeal ℚ 1 1)
      ((ModuleCat.restrictScalars chiHom.toRingHom).obj N) := by
  have : Module.Finite (𝒰 0) N := hN.1.1.1
  have hlf : ∀ 𝔭 : LieSubalgebra ℚ (gl 1),
      IsLocallyFinite ((ModuleCat.restrictScalars chiHom.toRingHom).obj N) 𝔭 := fun 𝔭 m =>
    ⟨ℚ ∙ m, Submodule.mem_span_singleton_self m, inferInstance, fun x _ v hv => by
      rw [resChi_smul]
      exact Submodule.smul_mem _ _ hv⟩
  refine ⟨⟨⟨finite_restrictScalars _ N fun z => ⟨algebraMap ℚ _ (eps0 z), fun x => ?_⟩, ?_,
    hlf _⟩, hlf _⟩, ?_⟩
  · change z • x = chiHom (algebraMap ℚ _ (eps0 z)) • x
    rw [AlgHom.commutes, algebraMap_eps0]
  · refine eq_top_iff.mpr fun m _ => Submodule.subset_span (Set.mem_iUnion.mpr
      ⟨(glOneChar chi1 : (gl 1) →ₗ[ℚ] ℚ) ∘ₗ (glCartan ℚ 1).incl.toLinearMap, fun h => ?_⟩)
    rw [resChi_smul]
    congr 1
    simp [phi1, glOnePhi]
  · refine eq_top_iff.mpr fun m _ => ⟨1, fun z hz => ?_⟩
    rw [pow_one] at hz
    have hz' := Submodule.mem_iInf _ |>.mp hz default
    change ((z : 𝒰 1) • Submodule.Quotient.mk 1 : inducedCharacterModule _ _) = 0 at hz'
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one] at hz'
    have h0 : phi1 (z : 𝒰 1) = 0 :=
      verma_span_le_ker _ chi1 phi1 (glOnePhi_ι chi1) ((Submodule.Quotient.mk_eq_zero _).mp hz')
    rw [resChi_smul, h0, zero_smul]

/-- `Res_ψ` sends the `gl_1` block into the `gl_0` block. -/
theorem mem_block_zero_of_one (M : ModuleCat.{0} (𝒰 1))
    (hM : glBlock ℚ 1 [1] (glTruncationIdeal ℚ 1 1) M) :
    glBlock ℚ 0 ([1].eraseIdx 0) (glTruncationIdeal ℚ 0 1)
      ((ModuleCat.restrictScalars psi.toRingHom).obj M) := by
  have : Module.Finite (𝒰 1) M := hM.1.1.1
  have : Module.Finite (𝒰 0) ((ModuleCat.restrictScalars psi.toRingHom).obj M) :=
    finite_restrictScalars _ M fun u => ⟨algebraMap ℚ _ (phi1 u), fun x => by
      change u • x = psi (algebraMap ℚ _ (phi1 u)) • x
      rw [AlgHom.commutes]
      exact smul_eq_phi1 M (Or.inl hM) u x⟩
  exact mem_block_zero _

/-- `Res_χ Res_ψ M ≅ M` on the `gl_1` block (and on zero). -/
noncomputable def resChiPsiEquiv (M : ModuleCat.{0} (𝒰 1))
    (hM : glBlock ℚ 1 [1] (glTruncationIdeal ℚ 1 1) M ∨ Limits.IsZero M) :
    (ModuleCat.restrictScalars chiHom.toRingHom).obj
      ((ModuleCat.restrictScalars psi.toRingHom).obj M) ≃ₗ[𝒰 1] M :=
    { toFun := fun m => (m : M)
      invFun := fun m => m
      map_add' := fun _ _ => rfl
      map_smul' := fun u m => by
        rw [RingHom.id_apply, ModuleCat.restrictScalars.smul_def,
          ModuleCat.restrictScalars.smul_def]
        have e : psi.toRingHom (chiHom.toRingHom u) = algebraMap ℚ _ (phi1 u) := psi_chiHom u
        rw [e]
        exact (smul_eq_phi1 M hM u m).symm
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- `Res_ψ Res_χ N ≅ N`. -/
noncomputable def resPsiChiEquiv (N : ModuleCat.{0} (𝒰 0)) :
    (ModuleCat.restrictScalars psi.toRingHom).obj
      ((ModuleCat.restrictScalars chiHom.toRingHom).obj N) ≃ₗ[𝒰 0] N :=
    { toFun := fun m => (m : N)
      invFun := fun m => m
      map_add' := fun _ _ => rfl
      map_smul' := fun z m => by
        rw [RingHom.id_apply, ModuleCat.restrictScalars.smul_def,
          ModuleCat.restrictScalars.smul_def]
        have e : chiHom.toRingHom (psi.toRingHom z) = z := chiHom_psi z
        rw [e]
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- `Res_χ Res_ψ M ≅ M` on the `gl_1` block (and on zero). -/
noncomputable def resChiPsiIso (M : ModuleCat.{0} (𝒰 1))
    (hM : glBlock ℚ 1 [1] (glTruncationIdeal ℚ 1 1) M ∨ Limits.IsZero M) :
    (ModuleCat.restrictScalars chiHom.toRingHom).obj
      ((ModuleCat.restrictScalars psi.toRingHom).obj M) ≅ M :=
  (resChiPsiEquiv M hM).toModuleIso

/-- `Res_ψ Res_χ N ≅ N`. -/
noncomputable def resPsiChiIso (N : ModuleCat.{0} (𝒰 0)) :
    (ModuleCat.restrictScalars psi.toRingHom).obj
      ((ModuleCat.restrictScalars chiHom.toRingHom).obj N) ≅ N :=
  (resPsiChiEquiv N).toModuleIso

/-- The block `O^{[1]}_1` of `gl_1`. -/
abbrev P1 := glBlock ℚ 1 [1] (glTruncationIdeal ℚ 1 1)

/-- The block `O^{[]}_1` of `gl_0`. -/
abbrev P0 := glBlock ℚ 0 ([1].eraseIdx 0) (glTruncationIdeal ℚ 0 1)

/-- `Res_ψ`. -/
noncomputable abbrev resPsi := ModuleCat.restrictScalars.{0} psi.toRingHom

/-- `Res_χ`. -/
noncomputable abbrev resChi := ModuleCat.restrictScalars.{0} chiHom.toRingHom

/-- The block functor `O^{[1]}_1 → O^{[]}_1`. -/
noncomputable def blockFunctor : P1.FullSubcategory ⥤ P0.FullSubcategory :=
  P0.lift (P1.ι ⋙ resPsi) fun M => mem_block_zero_of_one M.obj M.property

/-- The inverse block functor. -/
noncomputable def blockInverse : P0.FullSubcategory ⥤ P1.FullSubcategory :=
  P1.lift (P0.ι ⋙ resChi) fun N => mem_block_one N.obj N.property

/-- The block equivalence `O^{[1]}_1(gl_1) ≌ O^{[]}_1(gl_0)`. -/
noncomputable def blockEquiv : P1.FullSubcategory ≌ P0.FullSubcategory :=
  CategoryTheory.Equivalence.mk blockFunctor blockInverse
    (NatIso.ofComponents (fun M => P1.isoMk (resChiPsiIso M.obj (Or.inl M.property)).symm)
      fun _ => by ext; rfl)
    (NatIso.ofComponents (fun N => P0.isoMk (resPsiChiIso N.obj)) fun _ => by ext; rfl)

/-- `Res_ψ ℚ_φ ≅ ℚ_ε` for any character `φ` of `U(gl_1)`. -/
noncomputable def charEquiv (φ : (𝒰 1) →ₐ[ℚ] ℚ) :
    resPsi.obj (charModule (gl 1) φ) ≃ₗ[𝒰 0] charModule (gl 0) eps0 :=
  { toFun := fun c => (c : ℚ)
    invFun := fun c => (c : ℚ)
    map_add' := fun _ _ => rfl
    map_smul' := fun z c => by
      rw [RingHom.id_apply, ModuleCat.restrictScalars.smul_def,
        ModuleCat.restrictScalars.smul_def]
      have e : φ.toRingHom (psi.toRingHom z) = eps0.toRingHom z := by
        change φ (psi z) = eps0 z
        simp [psi]
      rw [e]
      rfl
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- `Res_ψ M^{[1]}(a) ≅ M^{[]}(b)`: both are `ℚ`, `U(gl_0)` acting through `ε`. -/
noncomputable def vermaIso (a b : ℕ → ℤ) :
    resPsi.obj (glParabolicVerma ℚ 1 [1] a) ≅ glParabolicVerma ℚ 0 ([1].eraseIdx 0) b :=
  resPsi.mapIso (bernsteinVermaIso _ _ (glOnePhi _) (glOnePhi_ι _) (mem_glParabolic_one _) _) ≪≫
    (charEquiv _).toModuleIso ≪≫
      (bernsteinVermaIso _ _ eps0 (eps0_ι _) (mem_gl_zero _) _).symm

open Limits in
/-- Where `f_•` vanishes on both blocks, every equivalence of the blocks commutes with it. -/
theorem commutesWithFBullet_of_isZero {K : Type} [Field K] {N N' n : ℕ}
    {P : ObjectProperty (ModuleCat.{0} (UniversalEnvelopingAlgebra K (Matrix (Fin N) (Fin N) K)))}
    {P' : ObjectProperty
      (ModuleCat.{0} (UniversalEnvelopingAlgebra K (Matrix (Fin N') (Fin N') K)))}
    (ζ : P.FullSubcategory ⥤ P'.FullSubcategory) [ζ.IsEquivalence]
    (h : ∀ M : P.FullSubcategory, IsZero ((fBullet K N n).obj M.obj))
    (h' : ∀ M : P'.FullSubcategory, IsZero ((fBullet K N' n).obj M.obj)) :
    CommutesWithFBullet K n ζ := by
  have h0 (M : P.FullSubcategory) (hM : P ((fBullet K N n).obj M.obj)) :
      IsZero (ζ.obj ⟨_, hM⟩).obj :=
    P'.ι.map_isZero (ζ.map_isZero (IsZero.of_full_of_faithful_of_isZero P.ι _ (h M)))
  exact ⟨fun M hM => (h0 M hM).iso (h' _), fun M M' g hM _ => (h0 M hM).eq_of_src _ _,
    fun M hM => (h0 M hM).eq_of_src _ _⟩

open TensorProduct in
/-- The vector representation of `gl_0` is zero, so `f_•` vanishes. -/
theorem isZero_fBullet_zero {K : Type} [Field K] (n : ℕ)
    (M : ModuleCat.{0} (UniversalEnvelopingAlgebra K (Matrix (Fin 0) (Fin 0) K))) :
    Limits.IsZero ((fBullet K 0 n).obj M) := by
  have : Subsingleton (glNaturalModule K 0) := inferInstanceAs (Subsingleton (Fin 0 → K))
  have h : Subsingleton (glNaturalModule K 0 ⊗[K] M) := inferInstance
  exact ModuleCat.isZero_iff_subsingleton.2 ⟨fun a b => Subtype.ext (h.elim a.1 b.1)⟩

open TensorProduct in
/-- On `V ⊗ M`, for `M` in the block `O_1` of `gl_1`, the identity matrix acts by another number than
on `M`, so `f_•` vanishes on this block. -/
theorem isZero_fBullet_one (M : ModuleCat.{0} (𝒰 1)) (hM : P1 M) :
    Limits.IsZero ((fBullet ℚ 1 1).obj M) := by
  let r : ℚ := phi1 (ι ℚ 1)
  have hV (v : glNaturalModule ℚ 1) : ι ℚ (1 : gl 1) • v = v := by
    have h : lift ℚ (AlgHom.toLieHom (Matrix.toLinAlgEquiv' :
        Matrix (Fin 1) (Fin 1) ℚ ≃ₐ[ℚ] ((Fin 1 → ℚ) →ₗ[ℚ] Fin 1 → ℚ)).toAlgHom)
        (ι ℚ (1 : gl 1)) = 1 := by
      rw [lift_ι_apply]
      exact map_one Matrix.toLinAlgEquiv'
    exact congrArg (fun g : Module.End ℚ (Fin 1 → ℚ) => g v) h
  have hM1 (m : M) : ι ℚ (1 : gl 1) • m = r • m :=
    (smul_eq_phi1 M (.inl hM) _ m).trans (algebraMap_smul (𝒰 1) r m)
  have hact (t : glNaturalModule ℚ 1 ⊗[ℚ] M) :
      Bialgebra.tensorAction ℚ (glNaturalModule ℚ 1) M (ι ℚ (1 : gl 1)) t = (1 + r) • t := by
    change Module.endTensorEndAlgHom (R := ℚ) (S := ℚ) (A := ℚ) (Algebra.TensorProduct.map
      (Algebra.lsmul ℚ ℚ (glNaturalModule ℚ 1)) (Algebra.lsmul ℚ ℚ M)
        (Bialgebra.comulAlgHom ℚ _ (ι ℚ (1 : gl 1)))) t = _
    rw [show Bialgebra.comulAlgHom ℚ _ (ι ℚ (1 : gl 1)) =
      ι ℚ (1 : gl 1) ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] ι ℚ (1 : gl 1) from lift_ι_apply ℚ _ _]
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, hx, hy, smul_add]
    | tmul v m =>
      simp only [map_add, Algebra.TensorProduct.map_tmul, LinearMap.add_apply, map_one, hV, hM1,
        Module.endTensorEndAlgHom_apply, AlgebraTensorModule.map_tmul, Algebra.lsmul_coe,
        Module.End.one_apply, tmul_smul, add_smul, one_smul]
  refine ModuleCat.isZero_iff_subsingleton.2 (subsingleton_of_forall_eq 0 fun a => ?_)
  obtain ⟨t, n, hn⟩ := a
  have h1 : (ι ℚ (1 : gl 1) - algebraMap ℚ (𝒰 1) r) • t = t := by
    have h : Bialgebra.tensorAction ℚ (glNaturalModule ℚ 1) M (ι ℚ (1 : gl 1) - algebraMap ℚ _ r)
        (show glNaturalModule ℚ 1 ⊗[ℚ] M from t) = t := by
      rw [map_sub, LinearMap.sub_apply, hact, AlgHom.commutes, Module.algebraMap_end_apply,
        ← sub_smul, add_sub_cancel_right, one_smul]
    exact h
  have h := hn _ (Ideal.pow_mem_pow mem_truncation_one n)
  rw [SubmonoidClass.coe_pow] at h
  change (ι ℚ (1 : gl 1) - algebraMap ℚ (𝒰 1) r) ^ n • t = 0 at h
  rw [pow_smul_of_smul _ 1 t (by rw [h1, map_one, one_smul]), one_pow, map_one, one_smul] at h
  exact Subtype.ext h

end Blocks

section Derived

open ModuleCat (BoundedDerived boundedComplexesIn derivedW)

noncomputable instance : resPsi.PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun S hS =>
    (ShortComplex.moduleCat_exact_iff _).2 ((ShortComplex.moduleCat_exact_iff S).1 hS)

noncomputable instance : resChi.PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun S hS =>
    (ShortComplex.moduleCat_exact_iff _).2 ((ShortComplex.moduleCat_exact_iff S).1 hS)

/-- `Res_ψ` on bounded complexes in the blocks. -/
noncomputable def cxPsi :
    (boundedComplexesIn P1).FullSubcategory ⥤ (boundedComplexesIn P0).FullSubcategory :=
  (boundedComplexesIn P0).lift
    ((boundedComplexesIn P1).ι ⋙ resPsi.mapHomologicalComplex _) fun C => by
      obtain ⟨h1, a, b, h2⟩ := C.property
      exact ⟨fun i => (h1 i).imp (mem_block_zero_of_one _) resPsi.map_isZero,
        a, b, fun i hi => resPsi.map_isZero (h2 i hi)⟩

/-- `Res_χ` on bounded complexes in the blocks. -/
noncomputable def cxChi :
    (boundedComplexesIn P0).FullSubcategory ⥤ (boundedComplexesIn P1).FullSubcategory :=
  (boundedComplexesIn P1).lift
    ((boundedComplexesIn P0).ι ⋙ resChi.mapHomologicalComplex _) fun C => by
      obtain ⟨h1, a, b, h2⟩ := C.property
      exact ⟨fun i => (h1 i).imp (mem_block_one _) resChi.map_isZero,
        a, b, fun i hi => resChi.map_isZero (h2 i hi)⟩

/-- `Res_χ Res_ψ ≅ id` on bounded complexes. -/
noncomputable def cxUnit : cxPsi ⋙ cxChi ≅ 𝟭 _ :=
  NatIso.ofComponents (fun C => (boundedComplexesIn P1).isoMk
    (HomologicalComplex.Hom.isoOfComponents (fun i => resChiPsiIso (C.obj.X i) (C.property.1 i))
      fun _ _ _ => by ext; rfl)) fun _ => by ext; rfl

/-- `Res_ψ Res_χ ≅ id` on bounded complexes. -/
noncomputable def cxCounit : cxChi ⋙ cxPsi ≅ 𝟭 _ :=
  NatIso.ofComponents (fun C => (boundedComplexesIn P0).isoMk
    (HomologicalComplex.Hom.isoOfComponents (fun i => resPsiChiIso (C.obj.X i))
      fun _ _ _ => by ext; rfl)) fun _ => by ext; rfl

theorem cxPsi_inverts : (derivedW P1).IsInvertedBy (cxPsi ⋙ (derivedW P0).Q) := fun _ _ f hf => by
  have : QuasiIso ((boundedComplexesIn P1).ι.map f) := hf
  exact (derivedW P0).Q_inverts _ (show QuasiIso ((resPsi.mapHomologicalComplex _).map
    ((boundedComplexesIn P1).ι.map f)) from inferInstance)

theorem cxChi_inverts : (derivedW P0).IsInvertedBy (cxChi ⋙ (derivedW P1).Q) := fun _ _ f hf => by
  have : QuasiIso ((boundedComplexesIn P0).ι.map f) := hf
  exact (derivedW P1).Q_inverts _ (show QuasiIso ((resChi.mapHomologicalComplex _).map
    ((boundedComplexesIn P0).ι.map f)) from inferInstance)

/-- The induced equivalence `D^b(O^{[1]}_1(gl_1)) ≌ D^b(O^{[]}_1(gl_0))`. -/
noncomputable def derivedEquiv : BoundedDerived P1 ≌ BoundedDerived P0 :=
  Localization.equivalence (derivedW P1).Q (derivedW P1) (derivedW P0).Q (derivedW P0)
    (cxPsi ⋙ (derivedW P0).Q) (Localization.lift _ cxPsi_inverts (derivedW P1).Q)
    (cxChi ⋙ (derivedW P1).Q) (Localization.lift _ cxChi_inverts (derivedW P0).Q)
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft cxPsi (Localization.fac _ cxChi_inverts _) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight cxUnit _ ≪≫
      Functor.leftUnitor _)
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft cxChi (Localization.fac _ cxPsi_inverts _) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight cxCounit _ ≪≫
      Functor.leftUnitor _)

/-- The Enright–Shelton equivalence that removes the only column of the pyramid `[1]` of `gl_1`. The
equivalence of blocks restricts scalars along `ℚ = U(gl_0) → U(gl_1)`, its inverse along the central
character `U(gl_1) → ℚ`; the parabolic Verma modules on both sides have dimension one. -/
noncomputable def enrightSheltonGlOne : EnrightSheltonEquivalence.{0} ℚ 1 0 [1] 0 1 where
  hcol := rfl
  hN := rfl
  blockEquiv := blockEquiv
  linear := ⟨fun {M N} f r => by
    ext m
    change algebraMap ℚ (𝒰 1) r • (f.hom m : N.obj) =
      psi (algebraMap ℚ (𝒰 0) r) • (f.hom m : N.obj)
    rw [AlgHom.commutes]⟩
  verma a _ _ _ := ⟨P0.isoMk (vermaIso a _)⟩
  translation := commutesWithFBullet_of_isZero _ (fun M => isZero_fBullet_one M.obj M.property)
    fun M => isZero_fBullet_zero 1 M.obj
  equiv := derivedEquiv
  equiv_complex := ⟨Functor.isoWhiskerLeft ((boundedComplexesIn P1).lift
    ((ComplementaryLemmas.boundedComplexes P1).ι ⋙ P1.ι.mapHomologicalComplex _) _)
      (Localization.Lifting.iso (derivedW P1).Q (derivedW P1) (cxPsi ⋙ (derivedW P0).Q)
        (Localization.lift _ cxPsi_inverts (derivedW P1).Q))⟩

end Derived

end ComplementaryLemmas.EnrightSheltonGlOne
