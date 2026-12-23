import Canon.Algebra.Homology.ProjectiveResolution
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Finiteness.Prod

universe u

open CategoryTheory Limits

namespace ResolutionSanity

/-- `2 • x = 0` in `ℤ/2`. -/
private theorem two_zsmul_zmod_two (x : ZMod 2) : (2 : ℤ) • x = 0 := by
  fin_cases x <;> decide

/-- `ℤ/2` is not a projective `ℤ`-module (a projective `ℤ`-module embeds in a free one). -/
private theorem not_projective_zmod_two : ¬ Module.Projective ℤ (ZMod 2) := by
  intro h
  obtain ⟨s, hs⟩ := h.out
  have h2 : (2 : ℤ) • s 1 = 0 := by
    rw [← s.map_smul, two_zsmul_zmod_two, map_zero]
  have hs1 : s 1 = 0 := by
    ext a
    have h3 : (2 : ℤ) * s 1 a = 0 := by
      simpa using DFunLike.congr_fun h2 a
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    omega
  have h1 := hs 1
  rw [hs1, map_zero] at h1
  exact absurd h1 (by decide)

/-- Non-instance: the complex with `ℤ/2` in degree `1` and `0` elsewhere is not a projective
chain complex of abelian groups. -/
theorem not_isDegreewiseProjective_single_one_zmod_two :
    ¬ ChainComplex.IsDegreewiseProjective
      ((HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 1).obj
        (ModuleCat.of ℤ (ZMod 2))) := by
  intro h
  exact not_projective_zmod_two ((IsProjective.iff_projective (ZMod 2)).2
    (Projective.of_iso (HomologicalComplex.singleObjXSelf _ 1 _) (h 1)))

/-- The complex with `ℤ` in degree `1` and `0` elsewhere is a projective chain complex, although
it is not a projective object of the category of chain complexes (it is not split exact). -/
theorem isDegreewiseProjective_single_one_int :
    ChainComplex.IsDegreewiseProjective
      ((HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 1).obj
        (ModuleCat.of ℤ ℤ)) := by
  intro n
  by_cases hn : n = 1
  · subst hn
    exact Projective.of_iso (HomologicalComplex.singleObjXSelf _ 1 _).symm inferInstance
  · exact (HomologicalComplex.isZero_single_obj_X _ 1 _ n hn).projective

/-- For complexes of `R`-modules, a projective chain complex is one whose every term is a
projective `R`-module. -/
theorem isDegreewiseProjective_iff_module {R : Type u} [Ring R]
    (K : ChainComplex (ModuleCat.{u} R) ℕ) :
    K.IsDegreewiseProjective ↔ ∀ n, Module.Projective R (K.X n) :=
  forall_congr' fun n => (IsProjective.iff_projective (K.X n)).symm

/-- Over a field every module `M` has the length-0 projective resolution
`0 → M → M → 0`. -/
theorem exists_projectiveResolution_length_zero_of_field (K : Type u) [Field K]
    (M : ModuleCat.{u} K) :
    ∃ P : ProjectiveResolution M, IsIso (P.π.f 0) ∧ ∀ n, IsZero (P.complex.X (n + 1)) :=
  ⟨ProjectiveResolution.self M,
    by change IsIso (𝟙 (((ChainComplex.single₀ (ModuleCat.{u} K)).obj M).X 0)); infer_instance,
    fun n => HomologicalComplex.isZero_single_obj_X _ 0 M (n + 1) (by simp)⟩

/-- A module has a free resolution of length `0` (augmentation an isomorphism) exactly when it is
free. -/
theorem exists_freeResolution_length_zero_iff {R : Type u} [Ring R] (M : ModuleCat.{u} R) :
    (∃ F : ModuleCat.FreeResolution M, IsIso (F.π.f 0)) ↔ Module.Free R M := by
  constructor
  · rintro ⟨F, hF⟩
    have := F.free 0
    exact Module.Free.of_equiv
      (asIso (F.π.f 0) ≪≫ HomologicalComplex.singleObjXSelf _ 0 M).toLinearEquiv
  · intro h
    refine ⟨{ ProjectiveResolution.self M with free := fun n => ?_ }, ?_⟩
    · cases n with
      | zero =>
        exact Module.Free.of_equiv (HomologicalComplex.singleObjXSelf _ 0 M).symm.toLinearEquiv
      | succ n =>
        have : Subsingleton ((ProjectiveResolution.self M).complex.X (n + 1)) :=
          ModuleCat.isZero_iff_subsingleton.1
            (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 M (n + 1) (by simp))
        exact Module.Free.of_subsingleton _ _
    · change IsIso (𝟙 (((ChainComplex.single₀ (ModuleCat.{u} R)).obj M).X 0))
      infer_instance

/-- The augmentation `F₀ → M` of a free resolution is surjective. -/
theorem surjective_freeResolution_π_f_zero {R : Type u} [Ring R] {M : ModuleCat.{u} R}
    (F : ModuleCat.FreeResolution M) : Function.Surjective (F.π.f 0) :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

/-- The terms of Hatcher's resolution of `ℤ/2`: `ℤ` in degrees `0` and `1`, zero above. -/
def zmodTwoResX : ℕ → ModuleCat.{0} ℤ
  | 0 => ModuleCat.of ℤ ℤ
  | 1 => ModuleCat.of ℤ ℤ
  | _ + 2 => ModuleCat.of ℤ PUnit

/-- The differentials: multiplication by `2` from degree `1` to degree `0`, zero above. -/
def zmodTwoResD : ∀ n : ℕ, zmodTwoResX (n + 1) ⟶ zmodTwoResX n
  | 0 => ModuleCat.ofHom ((2 : ℤ) • LinearMap.id)
  | _ + 1 => 0

/-- The chain complex `⋯ → 0 → ℤ --×2--> ℤ`. -/
def zmodTwoResComplex : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  ChainComplex.of zmodTwoResX zmodTwoResD fun n => by cases n <;> exact Limits.zero_comp

theorem zmodTwoResComplex_free (n : ℕ) : Module.Free ℤ (zmodTwoResComplex.X n) :=
  match n with
  | 0 => Module.Free.self ℤ
  | 1 => Module.Free.self ℤ
  | _ + 2 => Module.Free.of_subsingleton ℤ PUnit

/-- The augmentation `ℤ → ℤ/2`, reduction mod `2`. -/
def zmodTwoResAug : zmodTwoResComplex.X 0 ⟶ ModuleCat.of ℤ (ZMod 2) :=
  ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap

theorem zmodTwoRes_d_comp_aug : zmodTwoResComplex.d 1 0 ≫ zmodTwoResAug = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun (x : ℤ) => ?_)
  change ((2 * x : ℤ) : ZMod 2) = 0
  push_cast
  rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]

/-- The augmentation as a chain map to `ℤ/2` concentrated in degree `0`. -/
noncomputable def zmodTwoResπ :
    zmodTwoResComplex ⟶ (ChainComplex.single₀ (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ (ZMod 2)) :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨zmodTwoResAug, zmodTwoRes_d_comp_aug⟩

/-- `ℤ --×2--> ℤ → ℤ/2 → 0` is exact, and the terms above degree `1` vanish. -/
instance zmodTwoResπ_quasiIso : QuasiIso zmodTwoResπ := ⟨fun n => by
  cases n with
  | zero =>
    rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
    · refine ⟨?_, ?_⟩
      · rw [ShortComplex.moduleCat_exact_iff]
        intro (x : ℤ) hx
        obtain ⟨y, hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).1 hx
        exact ⟨y, hy.symm⟩
      · refine (ModuleCat.epi_iff_surjective _).2 fun (y : ZMod 2) => ?_
        obtain ⟨x, hx⟩ := ZMod.intCast_surjective (n := 2) y
        exact ⟨x, hx⟩
    all_goals rfl
  | succ n =>
    rw [quasiIsoAt_iff_exactAt']
    · rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
        ShortComplex.moduleCat_exact_iff]
      match n with
      | 0 =>
        intro (x : ℤ) hx
        have hx' : (2 : ℤ) * x = 0 := hx
        have hx0 : (x : ℤ) = 0 := by omega
        exact ⟨0, by rw [map_zero]; exact hx0.symm⟩
      | n + 1 => exact fun x _ => ⟨0, Subsingleton.elim (α := PUnit) _ _⟩
    · exact ChainComplex.exactAt_succ_single_obj _ _⟩

/-- Hatcher's free resolution `0 → ℤ --×2--> ℤ → ℤ/2 → 0` of `ℤ/2` (Hatcher, Algebraic Topology,
§3.1, p. 193, at `n = 2`). -/
noncomputable def zmodTwoResolution : ModuleCat.FreeResolution (ModuleCat.of ℤ (ZMod 2)) where
  complex := zmodTwoResComplex
  projective n := by
    have := zmodTwoResComplex_free n
    infer_instance
  π := zmodTwoResπ
  free := zmodTwoResComplex_free

/-- At `ℤ/2`: the abelian group `ℤ/2` has a free resolution of length `1`,
`0 → F₁ → F₀ → ℤ/2 → 0` (Hatcher p. 193). -/
theorem exists_freeResolution_zmod_two_length_one :
    ∃ F : ModuleCat.FreeResolution (ModuleCat.of ℤ (ZMod 2)),
      ∀ n, IsZero (F.complex.X (n + 2)) :=
  ⟨zmodTwoResolution, fun _ =>
    @ModuleCat.isZero_of_subsingleton _ _ _ (inferInstanceAs (Subsingleton PUnit))⟩

/-- `H⁰(F; G) = 0` for every free resolution `F` and every `G`: `Hom(-, G)` is left exact. The
dual of the deleted resolution would give `Hom(M, G)` here instead. -/
theorem cohomology_zero_isZero {R : Type u} [Ring R] {M : ModuleCat.{u} R}
    (F : ModuleCat.FreeResolution M) (G : ModuleCat.{u} R) : IsZero (F.cohomology G 0) := by
  rw [ModuleCat.FreeResolution.cohomology, ← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ 0 (0 + 1) 2 (ComplexShape.prev_eq' _ rfl)
      (ComplexShape.next_eq' _ rfl), ShortComplex.ab_exact_iff]
  intro (φ : F.complex.X 0 ⟶ G) (hφ : F.complex.d 1 0 ≫ φ = 0)
  exact ⟨F.isColimitCokernelCofork.desc (CokernelCofork.ofπ φ hφ),
    F.isColimitCokernelCofork.fac (CokernelCofork.ofπ φ hφ) WalkingParallelPair.one⟩

/-- `H¹(F; ℤ/2) ≅ ℤ/2 ≠ 0` for Hatcher's resolution `F` of `ℤ/2` by `ℤ --×2--> ℤ`: it is
`Hom(ℤ, ℤ/2)` at `F₁*`, since `×2` dualises to `0`. Homology at index `n` instead of `n + 1` would
give `Ker f₁* / Im f₀* = 0` here. -/
theorem not_isZero_cohomology_one_zmodTwoResolution :
    ¬ IsZero (zmodTwoResolution.cohomology (ModuleCat.of ℤ (ZMod 2)) 1) := by
  rw [ModuleCat.FreeResolution.cohomology, ← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ 1 (1 + 1) 3 (ComplexShape.prev_eq' _ rfl)
      (ComplexShape.next_eq' _ rfl), ShortComplex.ab_exact_iff]
  intro h
  have hz : IsZero (zmodTwoResComplex.X 2) :=
    @ModuleCat.isZero_of_subsingleton _ _ _ (inferInstanceAs (Subsingleton PUnit))
  obtain ⟨y, hy⟩ := h (zmodTwoResAug : zmodTwoResComplex.X 1 ⟶ _) (hz.eq_of_src _ _)
  let f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ZMod 2) := y
  have h1 : f.hom ((2 : ℤ) • (1 : ℤ)) = ((1 : ℤ) : ZMod 2) :=
    congrArg (fun φ : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ZMod 2) => φ.hom 1) hy
  rw [f.hom.map_smul] at h1
  revert h1
  generalize f.hom 1 = z
  fin_cases z <;> decide

/-- Degenerate case: `H^n(F; 0) = 0` for every free resolution `F` and every `n`. -/
theorem cohomology_isZero_of_isZero {R : Type u} [Ring R] {M : ModuleCat.{u} R}
    (F : ModuleCat.FreeResolution M) {G : ModuleCat.{u} R} (hG : IsZero G) (n : ℕ) :
    IsZero (F.cohomology G n) := by
  unfold ModuleCat.FreeResolution.cohomology ModuleCat.FreeResolution.dualComplex
  apply ShortComplex.isZero_homology_of_isZero_X₂
  have : Subsingleton (F.complex.X n ⟶ G) := ⟨fun a b => hG.eq_of_tgt a b⟩
  exact AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of (F.complex.X n ⟶ G))

/-- Test (existence part): every abelian group has an injective resolution. -/
theorem nonempty_injectiveResolution_int (M : ModuleCat.{0} ℤ) :
    Nonempty (InjectiveResolution M) :=
  ⟨InjectiveResolution.of M⟩

/-- A field has homological dimension `0`. -/
theorem ringHomologicalDim_field (K : Type u) [Field K] : ringHomologicalDim K = 0 := by
  apply le_antisymm
  · refine iSup₂_le fun M _ => ?_
    have h := (projectiveDimension_le_iff M 0).2
      ((projective_iff_hasProjectiveDimensionLE_zero (X := M)).1 inferInstance)
    simpa using h
  · refine le_iSup₂_of_le (ModuleCat.of K K) (inferInstanceAs (Module.Finite K K)) ?_
    refine ((projectiveDimension_eq_zero_iff _).2 ⟨inferInstance, fun h => ?_⟩).ge
    have : Subsingleton K := ModuleCat.isZero_iff_subsingleton.1 h
    exact one_ne_zero (Subsingleton.elim (1 : K) 0)

/-- Non-instance of dimension `0`: `ℤ` has homological dimension at least `1`, since `ℤ/2` is
finitely generated and not projective. -/
theorem one_le_ringHomologicalDim_int : (1 : WithBot ℕ∞) ≤ ringHomologicalDim ℤ := by
  have hfin : Module.Finite ℤ (ZMod 2) :=
    Module.Finite.of_surjective (Algebra.linearMap ℤ (ZMod 2)) ZMod.intCast_surjective
  refine le_iSup₂_of_le (ModuleCat.of ℤ (ZMod 2)) hfin ?_
  have h := (projectiveDimension_ge_iff (ModuleCat.of ℤ (ZMod 2)) 1).2 fun h =>
    not_projective_zmod_two ((IsProjective.iff_projective (ZMod 2)).2
      ((projective_iff_hasProjectiveDimensionLT_one (X := ModuleCat.of ℤ (ZMod 2))).2 h))
  simpa using h

/-- Degenerate case: the zero ring has homological dimension `⊥`. -/
theorem ringHomologicalDim_punit : ringHomologicalDim PUnit.{u + 1} = ⊥ := by
  refine le_bot_iff.1 (iSup₂_le fun M _ => ?_)
  have := Module.subsingleton PUnit.{u + 1} M
  exact ((projectiveDimension_eq_bot_iff M).2 (ModuleCat.isZero_of_subsingleton M)).le

/-- Every principal ideal domain is a Dedekind domain. -/
theorem isDedekindDomain_of_isPrincipalIdealRing (R : Type u) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] : IsDedekindDomain R :=
  inferInstance

/-- A polynomial ring `k[x₁, …, x_n]` is Cohen–Macaulay: it is free of rank one over itself. -/
theorem isFiniteFreeOverPolynomial_mvPolynomial (k : Type u) [CommRing k] (n : ℕ) :
    Algebra.IsFiniteFreeOverPolynomial k (MvPolynomial (Fin n) k) :=
  ⟨n, AlgHom.id k _, Function.injective_id, Module.Free.self _, Module.Finite.self _⟩

/-- Degenerate case: the zero ring is not Cohen–Macaulay over `ℤ` (it contains no polynomial
subring). -/
theorem not_isFiniteFreeOverPolynomial_punit :
    ¬ Algebra.IsFiniteFreeOverPolynomial ℤ PUnit.{1} := by
  rintro ⟨n, f, hf, -⟩
  exact zero_ne_one (hf (Subsingleton.elim (f 0) (f 1)))

/-- Non-instance: `ℤ × ℤ/2` is not Cohen–Macaulay over `ℤ`. It is a finitely generated module over
the polynomial subring `ℤ`, but it has torsion, so it is not free over any polynomial subring. -/
theorem not_isFiniteFreeOverPolynomial_int_prod_zmod_two :
    ¬ Algebra.IsFiniteFreeOverPolynomial ℤ (ℤ × ZMod 2) := by
  rintro ⟨n, f, hf, hfree, -⟩
  let _ : Module (MvPolynomial (Fin n) ℤ) (ℤ × ZMod 2) := Module.compHom _ f.toRingHom
  have : Module.Free (MvPolynomial (Fin n) ℤ) (ℤ × ZMod 2) := hfree
  have h2 : (2 : MvPolynomial (Fin n) ℤ) ≠ 0 := by
    intro h
    have h' : f 2 = f 0 := by rw [h]
    rw [map_ofNat, map_zero] at h'
    exact absurd (congrArg Prod.fst h') (by decide)
  have hsmul : (2 : MvPolynomial (Fin n) ℤ) • ((0, 1) : ℤ × ZMod 2) = 0 := by
    change f.toRingHom 2 * ((0, 1) : ℤ × ZMod 2) = 0
    rw [map_ofNat]
    decide
  rw [smul_eq_zero_iff_right h2] at hsmul
  exact absurd (congrArg Prod.snd hsmul) (by decide)

open Polynomial in
/-- `X ^ k = expand 2 p + expand 2 q * X ^ 3` for some `p, q`, when `k ≥ 2`. -/
private theorem exists_X_pow_eq_expand_add_expand_mul (k : ℕ) (hk : 2 ≤ k) :
    ∃ p q : ℤ[X], (X : ℤ[X]) ^ k = expand ℤ 2 p + expand ℤ 2 q * X ^ 3 := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · exact ⟨X ^ m, 0, by simp [pow_mul]⟩
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    exact ⟨0, X ^ j, by simp only [map_zero, map_pow, expand_X]; ring⟩

open Polynomial in
/-- Test, algebraic form at `n = 2`: `H*(CP^∞/CP¹; ℤ)` sits in `H*(CP^∞; ℤ) = ℤ[x]` as
`ℤ ⊕ x²ℤ[x]`, the subring generated by the `x^k` with `k ≥ 2`. It is Cohen–Macaulay: free over
`ℤ[x²]` with basis `1, x³`. -/
theorem isFiniteFreeOverPolynomial_adjoin_X_pow_Ici_two :
    Algebra.IsFiniteFreeOverPolynomial ℤ
      (Algebra.adjoin ℤ ((fun k : ℕ => (X : ℤ[X]) ^ k) '' Set.Ici 2)) := by
  set A := Algebra.adjoin ℤ ((fun k : ℕ => (X : ℤ[X]) ^ k) '' Set.Ici 2)
  have hmem : ∀ k, 2 ≤ k → (X : ℤ[X]) ^ k ∈ A := fun k hk =>
    Algebra.subset_adjoin ⟨k, hk, rfl⟩
  let u := MvPolynomial.uniqueAlgEquiv ℤ (Fin 1)
  let f : MvPolynomial (Fin 1) ℤ →ₐ[ℤ] A :=
    (Polynomial.aeval (⟨X ^ 2, hmem 2 le_rfl⟩ : A)).comp u.toAlgHom
  have hf : ∀ s, ((f s : A) : ℤ[X]) = expand ℤ 2 (u s) := fun s => by
    change A.val (Polynomial.aeval _ (u s)) = _
    rw [← Polynomial.aeval_algHom_apply]
    rfl
  have hinj : Function.Injective f := fun a b h => by
    have h' := congrArg (fun x : A => (x : ℤ[X])) h
    simp only [hf] at h'
    exact u.injective (expand_injective two_pos h')
  refine ⟨1, f, hinj, ?_⟩
  let _ : Module (MvPolynomial (Fin 1) ℤ) A := Module.compHom A f.toRingHom
  let x3 : A := ⟨X ^ 3, hmem 3 (by norm_num)⟩
  let φ := LinearMap.coprod (LinearMap.toSpanSingleton (MvPolynomial (Fin 1) ℤ) A 1)
    (LinearMap.toSpanSingleton (MvPolynomial (Fin 1) ℤ) A x3)
  have hφ : ∀ p q, ((φ (p, q) : A) : ℤ[X]) = expand ℤ 2 (u p) + expand ℤ 2 (u q) * X ^ 3 :=
    fun p q => by
      change ((f p * 1 + f q * x3 : A) : ℤ[X]) = _
      simp only [Subalgebra.coe_add, Subalgebra.coe_mul, hf, mul_one]
      rfl
  have hsurj : Function.Surjective φ := by
    rintro ⟨a, ha⟩
    obtain ⟨p, q, hpq⟩ : ∃ p q : ℤ[X], a = expand ℤ 2 p + expand ℤ 2 q * X ^ 3 := by
      induction ha using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨k, hk, rfl⟩ := hx
        exact exists_X_pow_eq_expand_add_expand_mul k hk
      | algebraMap r => exact ⟨C r, 0, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨p, q, rfl⟩ := hx
        obtain ⟨p', q', rfl⟩ := hy
        exact ⟨p + p', q + q', by simp only [map_add]; ring⟩
      | mul x y _ _ hx hy =>
        obtain ⟨p, q, rfl⟩ := hx
        obtain ⟨p', q', rfl⟩ := hy
        exact ⟨p * p' + X ^ 3 * q * q', p * q' + q * p', by
          simp only [map_add, map_mul, map_pow, expand_X]; ring⟩
    refine ⟨(u.symm p, u.symm q), Subtype.ext ?_⟩
    rw [hφ, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    exact hpq.symm
  have hinjφ : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun x h => ?_
    obtain ⟨p, q⟩ := x
    have h' := congrArg (fun x : A => (x : ℤ[X])) h
    simp only [hφ, ZeroMemClass.coe_zero] at h'
    have hp : u p = 0 := by
      ext i
      have := congrArg (fun r : ℤ[X] => r.coeff (2 * i)) h'
      simp only [coeff_add, coeff_mul_X_pow', coeff_expand two_pos, coeff_zero] at this
      rw [if_pos (dvd_mul_right 2 i), Nat.mul_div_cancel_left i two_pos] at this
      split_ifs at this <;> first | omega | simpa using this
    have hq : u q = 0 := by
      ext i
      have := congrArg (fun r : ℤ[X] => r.coeff (2 * i + 3)) h'
      simp only [coeff_add, coeff_mul_X_pow', coeff_expand two_pos, coeff_zero] at this
      rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel, if_pos (dvd_mul_right 2 i),
        Nat.mul_div_cancel_left i two_pos] at this
      simpa using this
    simp [u.injective.eq_iff.mp (hp.trans (map_zero u).symm),
      u.injective.eq_iff.mp (hq.trans (map_zero u).symm)]
  exact ⟨Module.Free.of_equiv (LinearEquiv.ofBijective φ ⟨hinjφ, hsurj⟩),
    Module.Finite.of_surjective φ hsurj⟩

/-- Agreement (Davis–Kirk, Definition 2.15(1)): a chain complex `P` of `R`-modules with an
augmentation `ε : P₀ → M` underlies a Mathlib `ProjectiveResolution M` exactly when every `P_n` is
a projective `R`-module and `⋯ → P₂ → P₁ → P₀ → M → 0` is exact.
Catalogue: ht-def-projective-resolution. -/
theorem projectiveResolution_agreement {R : Type u} [Ring R] {M : ModuleCat.{u} R}
    (P : ChainComplex (ModuleCat.{u} R) ℕ) (ε : P.X 0 ⟶ M) (hε : P.d 1 0 ≫ ε = 0) :
    (∃ Q : ProjectiveResolution M, ∃ e : Q.complex ≅ P,
        Q.π = e.hom ≫ (ChainComplex.toSingle₀Equiv P M).symm ⟨ε, hε⟩) ↔
      (∀ n, Module.Projective R (P.X n)) ∧ Function.Surjective ε ∧
        LinearMap.range (P.d 1 0).hom = LinearMap.ker ε.hom ∧
        ∀ n, LinearMap.range (P.d (n + 2) (n + 1)).hom = LinearMap.ker (P.d (n + 1) n).hom := by
  set π := (ChainComplex.toSingle₀Equiv P M).symm ⟨ε, hε⟩ with hπ
  have hπ0 : π.f 0 = ε := ChainComplex.toSingle₀Equiv_symm_apply_f_zero ε hε
  have h0 : QuasiIsoAt π 0 ↔
      Function.Surjective ε ∧ LinearMap.range (P.d 1 0).hom = LinearMap.ker ε.hom := by
    rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _
      (P.shape 0 0 (by simp)) rfl rfl, ShortComplex.moduleCat_exact_iff_range_eq_ker,
      ModuleCat.epi_iff_surjective]
    change LinearMap.range (P.d 1 0).hom = LinearMap.ker (π.f 0).hom ∧
      Function.Surjective (π.f 0) ↔ _
    rw [hπ0, and_comm]
    exact Iff.rfl
  have hs (n : ℕ) : QuasiIsoAt π (n + 1) ↔
      LinearMap.range (P.d (n + 2) (n + 1)).hom = LinearMap.ker (P.d (n + 1) n).hom := by
    rw [quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _),
      HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff_range_eq_ker]
    rfl
  have key : QuasiIso π ↔ Function.Surjective ε ∧
      LinearMap.range (P.d 1 0).hom = LinearMap.ker ε.hom ∧
      ∀ n, LinearMap.range (P.d (n + 2) (n + 1)).hom = LinearMap.ker (P.d (n + 1) n).hom := by
    rw [quasiIso_iff]
    constructor
    · intro h
      exact ⟨(h0.1 (h 0)).1, (h0.1 (h 0)).2, fun n => (hs n).1 (h (n + 1))⟩
    · rintro ⟨h1, h2, h3⟩ (_ | n)
      · exact h0.2 ⟨h1, h2⟩
      · exact (hs n).2 (h3 n)
  constructor
  · rintro ⟨Q, e, hQ⟩
    have : QuasiIso (e.hom ≫ π) := by
      rw [← hQ]
      infer_instance
    exact ⟨fun n => (IsProjective.iff_projective (P.X n)).2
      (Projective.of_iso (HomologicalComplex.Hom.isoApp e n) (Q.projective n)),
      key.1 ((quasiIso_iff_comp_left e.hom π).1 this)⟩
  · rintro ⟨hp, hk⟩
    have : QuasiIso π := key.2 hk
    exact ⟨{ complex := P
             projective := fun n => (IsProjective.iff_projective (P.X n)).1 (hp n)
             π := π }, Iso.refl _, (Category.id_comp π).symm⟩

/-- Agreement (Davis–Kirk, Definition 2.16): the deleted resolution `P.complex` of a projective
resolution of `M` (the complex `⋯ → P₁ → P₀ → 0` with `M` dropped) has homology zero in every
degree `q ≠ 0` and homology isomorphic to `M` in degree `0`.
Catalogue: ht-def-deleted-projective-resolution. -/
theorem projectiveResolution_complex_agreement {R : Type u} [Ring R] {M : ModuleCat.{u} R}
    (P : ProjectiveResolution M) :
    (∀ q, q ≠ 0 → IsZero (P.complex.homology q)) ∧ Nonempty (P.complex.homology 0 ≅ M) := by
  refine ⟨fun q hq => ?_,
    ⟨isoOfQuasiIsoAt P.π 0 ≪≫ HomologicalComplex.singleObjHomologySelfIso _ 0 M⟩⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
  exact (P.complex_exactAt_succ n).isZero_homology

/-- Agreement (Davis–Kirk, Definition 2.15(2)): a cochain complex `I` of `R`-modules with a
coaugmentation `η : M → I⁰` underlies a Mathlib `InjectiveResolution M` exactly when every `I^n`
is an injective `R`-module and `0 → M → I⁰ → I¹ → I² → ⋯` is exact.
Catalogue: ht-def-injective-resolution. -/
theorem injectiveResolution_agreement {R : Type u} [Ring R] {M : ModuleCat.{u} R}
    (I : CochainComplex (ModuleCat.{u} R) ℕ) (η : M ⟶ I.X 0) (hη : η ≫ I.d 0 1 = 0) :
    (∃ J : InjectiveResolution M, ∃ e : J.cocomplex ≅ I,
        J.ι ≫ e.hom = (CochainComplex.fromSingle₀Equiv I M).symm ⟨η, hη⟩) ↔
      (∀ n, Module.Injective R (I.X n)) ∧ Function.Injective η ∧
        LinearMap.range η.hom = LinearMap.ker (I.d 0 1).hom ∧
        ∀ n, LinearMap.range (I.d n (n + 1)).hom = LinearMap.ker (I.d (n + 1) (n + 2)).hom := by
  set ι := (CochainComplex.fromSingle₀Equiv I M).symm ⟨η, hη⟩ with hι
  have hι0 : ι.f 0 = η := CochainComplex.fromSingle₀Equiv_symm_apply_f_zero η hη
  have h0 : QuasiIsoAt ι 0 ↔
      Function.Injective η ∧ LinearMap.range η.hom = LinearMap.ker (I.d 0 1).hom := by
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros _
      rfl rfl (I.shape 0 0 (by simp)), ShortComplex.moduleCat_exact_iff_range_eq_ker,
      ModuleCat.mono_iff_injective]
    change LinearMap.range (ι.f 0).hom = LinearMap.ker (I.d 0 1).hom ∧
      Function.Injective (ι.f 0) ↔ _
    rw [hι0, and_comm]
    exact Iff.rfl
  have hs (n : ℕ) : QuasiIsoAt ι (n + 1) ↔
      LinearMap.range (I.d n (n + 1)).hom = LinearMap.ker (I.d (n + 1) (n + 2)).hom := by
    rw [quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ _),
      HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff_range_eq_ker]
    rfl
  have key : QuasiIso ι ↔ Function.Injective η ∧
      LinearMap.range η.hom = LinearMap.ker (I.d 0 1).hom ∧
      ∀ n, LinearMap.range (I.d n (n + 1)).hom = LinearMap.ker (I.d (n + 1) (n + 2)).hom := by
    rw [quasiIso_iff]
    constructor
    · intro h
      exact ⟨(h0.1 (h 0)).1, (h0.1 (h 0)).2, fun n => (hs n).1 (h (n + 1))⟩
    · rintro ⟨h1, h2, h3⟩ (_ | n)
      · exact h0.2 ⟨h1, h2⟩
      · exact (hs n).2 (h3 n)
  constructor
  · rintro ⟨J, e, hJ⟩
    have : QuasiIso (J.ι ≫ e.hom) := inferInstance
    rw [hJ] at this
    exact ⟨fun n => (Module.injective_iff_injective_object R (I.X n)).2
      (Injective.of_iso (HomologicalComplex.Hom.isoApp e n) (J.injective n)), key.1 this⟩
  · rintro ⟨hi, hk⟩
    have : QuasiIso ι := key.2 hk
    exact ⟨{ cocomplex := I
             injective := fun n => (Module.injective_iff_injective_object R (I.X n)).1 (hi n)
             ι := ι }, Iso.refl _, Category.comp_id ι⟩

/-- Example (Davis–Kirk, p. 37): the principal ideal domain `ℤ` is a Dedekind
domain, while `ℤ × ℤ`, which has zero divisors, is not, as the source's requirement of a
commutative domain demands (`ℤ × ℤ` does satisfy the homological length-`1` condition, being a
product of principal ideal domains, so the domain clause is what excludes it).
Catalogue: ht-def-dedekind-domain. -/
theorem isDedekindDomain_agreement : IsDedekindDomain ℤ ∧ ¬ IsDedekindDomain (ℤ × ℤ) := by
  refine ⟨inferInstance, fun h => ?_⟩
  have hmul : ((1, 0) : ℤ × ℤ) * (0, 1) = 0 := by simp
  exact mul_ne_zero (M₀ := ℤ × ℤ) (a := (1, 0)) (b := (0, 1)) (by simp) (by simp) hmul

end ResolutionSanity
