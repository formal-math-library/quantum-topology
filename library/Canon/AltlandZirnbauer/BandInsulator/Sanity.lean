import Canon.AltlandZirnbauer.BandInsulator
import Canon.AltlandZirnbauer.Crystalline
import Canon.KTheory.TwistedBundle.Sanity
import Canon.Lemmas.AltlandZirnbauer.LatticeIsometry
import Canon.Lemmas.BandInsulator.ClassGroups
import Canon.Lemmas.BandInsulator.ChernBand
import Canon.Lemmas.BandInsulator.FiniteRange
import Canon.Lemmas.BandInsulator.InvariantMomenta
import Canon.Lemmas.BandInsulator.LowValues
import Canon.Lemmas.BandInsulator.NoFixedVector
import Canon.Lemmas.BandInsulator.PermutedLattice
import Canon.Lemmas.BandInsulator.PointHomotopy
import Canon.Lemmas.BandInsulator.ReducedKaroubi
import Canon.Lemmas.BandInsulator.SymbolUnique
import Canon.Lemmas.BandInsulator.TopologicalIso
import Canon.Lemmas.BandInsulator.Trivialisation
import Canon.Lemmas.BandInsulator.UniformGap
import Canon.Lemmas.FurtherTheory.BandInsulator.Flattening
import Canon.Lemmas.FurtherTheory.BandInsulator.Locality
import Canon.Lemmas.FurtherTheory.BandInsulator.MovingSystem
import Canon.Lemmas.FurtherTheory.BandInsulator.StableEquivalence
import Canon.Lemmas.FurtherTheory.BandInsulator.PhaseLevels
import Canon.Lemmas.FurtherTheory.BandInsulator.RelativePhases
import Canon.Lemmas.FurtherTheory.BandInsulator.SiteDefect
import Canon.Lemmas.FreeFermion.Table
import Canon.Lemmas.LinearAlgebra.RangeDet
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant
import Mathlib.GroupTheory.Index
import Mathlib.Topology.Algebra.PontryaginDual
import Canon.Lemmas.BandInsulator.TorusPhases
import Canon.Lemmas.Supplements.BandInsulator.LineValues
import Canon.Lemmas.Supplements.BandInsulator.RealMasses

/-!
# Tests for band insulators

Characters of a lattice, products of a lattice with a finite group, free systems with constant
Hamiltonians and their Bloch transforms, and invariants of phases in dimension zero.
-/

noncomputable section

open KTheory MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace AltlandZirnbauer.BandSanity

/-! ### The torus -/

section Torus

variable {N : Type} [Group N] {d : ℕ} (b : Multiplicative (Fin d → ℤ) ≃* N)

/-- The integer coordinates of an element. -/
abbrev coord (n : N) (j : Fin d) : ℤ := (b.symm n).toAdd j

theorem ofAngles_val (k : Fin d → ℝ) (n : N) :
    ((BrillouinTorus.ofAngles b k n : Circle) : ℂ) =
      ∏ j, Complex.exp (2 * Real.pi * Complex.I * (coord b n j : ℂ) * (k j : ℂ)) := by
  show ((Circle.exp (2 * Real.pi * ∑ j, k j * (coord b n j : ℝ)) : Circle) : ℂ) = _
  rw [Circle.coe_exp, ← Complex.exp_sum]
  refine congrArg _ ?_
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem ofAngles_periodic (k : Fin d → ℝ) (m : Fin d → ℤ) :
    BrillouinTorus.ofAngles b (fun j => k j + m j) = BrillouinTorus.ofAngles b k := by
  refine DFunLike.ext _ _ fun n => Circle.ext ?_
  rw [ofAngles_val, ofAngles_val]
  refine Finset.prod_congr rfl fun j _ => ?_
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨coord b n j * m j, ?_⟩
  push_cast
  ring

/-- At half of a reciprocal basis vector the character has value `-1` on that basis vector. -/
theorem ofAngles_half (j : Fin d) :
    ((BrillouinTorus.ofAngles b (Pi.single j (1 / 2))
      (b (Multiplicative.ofAdd (Pi.single j 1))) : Circle) : ℂ) = -1 := by
  rw [ofAngles_val, Finset.prod_eq_single j ?_ (fun h => absurd (Finset.mem_univ j) h)]
  · simp [coord, show (2 : ℂ) * Real.pi * Complex.I * (2 : ℂ)⁻¹ = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I]
  · intro i _ hi
    simp [coord, hi]

theorem torus_t2 : T2Space (BrillouinTorus N) :=
  T2Space.of_injective_continuous (f := fun χ : BrillouinTorus N => (χ : N → Circle))
    (fun _ _ h => DFunLike.coe_injective h) continuous_induced_dom

theorem torus_compact : CompactSpace (BrillouinTorus N) := by
  have hi : Topology.IsInducing fun χ : BrillouinTorus N => (χ : N → Circle) := ⟨rfl⟩
  have hr : Set.range (fun χ : BrillouinTorus N => (χ : N → Circle)) =
      ⋂ (m : N) (n : N), {f : N → Circle | f (m * n) = f m * f n} := by
    ext f
    simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨χ, rfl⟩ m n
      exact MonoidHom.map_mul (χ : N →* Circle) m n
    · exact fun h => ⟨MonoidHom.mk' f h, rfl⟩
  have hc : IsClosed (Set.range fun χ : BrillouinTorus N => (χ : N → Circle)) := by
    rw [hr]
    exact isClosed_iInter fun m => isClosed_iInter fun n =>
      isClosed_eq (continuous_apply _) ((continuous_apply m).mul (continuous_apply n))
  refine ⟨hi.isCompact_iff.2 ?_⟩
  rw [Set.image_univ]
  exact hc.isCompact

/-- A character of a lattice is the product of the powers of its values at a basis. -/
theorem torus_apply_eq_prod (χ : BrillouinTorus N) (n : N) :
    χ n = ∏ j, χ (b (.ofAdd (Pi.single j 1))) ^ coord b n j := by
  have h : b.symm n = ∏ j, .ofAdd (Pi.single j 1) ^ coord b n j :=
    Multiplicative.toAdd.injective (funext fun i => by simp [coord, Pi.single_apply])
  let φ : Multiplicative (Fin d → ℤ) →* Circle := MonoidHom.comp χ b.toMonoidHom
  calc χ n = φ (b.symm n) := congrArg χ (b.apply_symm_apply n).symm
    _ = _ := by rw [h, map_prod]; exact Finset.prod_congr rfl fun j _ => map_zpow φ _ _

/-- Angles give characters with any values at a basis. -/
theorem exists_ofAngles_basis (z : Fin d → Circle) :
    ∃ k, ∀ j, BrillouinTorus.ofAngles b k (b (.ofAdd (Pi.single j 1))) = z j := by
  choose k hk using fun j => Circle.exp_surjective (z j)
  refine ⟨fun j => k j / (2 * Real.pi), fun i => (congrArg Circle.exp ?_).trans (hk i)⟩
  have h : 2 * Real.pi * ∑ j, k j / (2 * Real.pi) * ((Pi.single i 1 : Fin d → ℤ) j : ℝ) = k i := by
    simp [Pi.single_apply]
    field_simp
  simpa using h

/-- The Brillouin torus of a lattice of rank `d` is a product of `d` circles, by the values of a
character at a basis. -/
theorem exists_torus_homeomorph_circles : ∃ e : BrillouinTorus N ≃ₜ (Fin d → Circle),
    ∀ χ j, e χ j = χ (b (.ofAdd (Pi.single j 1))) := by
  have := torus_compact (N := N)
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
    (fun χ j => χ (b (.ofAdd (Pi.single j 1)))) ⟨fun χ ψ h => DFunLike.ext _ _ fun n => ?_,
      fun z => ?_⟩) (continuous_pi fun _ => BrillouinTorus.continuous_value _), fun _ _ => rfl⟩
  · rw [torus_apply_eq_prod b χ, torus_apply_eq_prod b ψ]
    exact Finset.prod_congr rfl fun j _ => congrArg (· ^ coord b n j) (congrFun h j)
  · obtain ⟨k, hk⟩ := exists_ofAngles_basis b z
    exact ⟨_, funext hk⟩

/-- For a discrete group the Brillouin torus is Mathlib's Pontryagin dual. -/
def torusDualHomeomorph [TopologicalSpace N] [DiscreteTopology N] :
    BrillouinTorus N ≃ₜ PontryaginDual N where
  toFun χ := (⟨(χ : N →* Circle), continuous_of_discreteTopology⟩ : N →ₜ* Circle)
  invFun φ := ((φ : N →ₜ* Circle).toMonoidHom : N →* Circle)
  left_inv χ := rfl
  right_inv φ := rfl
  continuous_toFun := (ContinuousMonoidHom.isInducing_toContinuousMap N Circle).continuous_iff.2 <|
    ContinuousMap.continuous_of_continuous_uncurry _ <|
      continuous_prod_of_discrete_right.2 fun n => (BrillouinTorus.eval n).continuous
  continuous_invFun := by
    refine continuous_induced_rng.2 (continuous_pi fun n => ?_)
    have h : Continuous fun φ : PontryaginDual N => (φ : N →ₜ* Circle).toContinuousMap n :=
      (ContinuousEvalConst.continuous_eval_const (F := C(N, Circle)) n).comp
        (ContinuousMonoidHom.isInducing_toContinuousMap N Circle).continuous
    exact h

theorem integral_exp_int (m : ℤ) :
    ∫ t in Set.Icc (0 : ℝ) 1, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) =
      if m = 0 then 1 else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  split_ifs with h
  · simp [h]
  · rw [integral_exp_mul_complex (by simp [h, Real.pi_ne_zero])]
    have h₁ : Complex.exp (2 * Real.pi * Complex.I * (m : ℂ)) = 1 := by
      rw [mul_comm _ (m : ℂ)]
      exact Complex.exp_int_mul_two_pi_mul_I m
    simp [h₁]

theorem integral_cube (m : Fin d → ℤ) :
    ∫ k in Set.Icc (0 : Fin d → ℝ) 1,
        ∏ j, Complex.exp (2 * Real.pi * Complex.I * (m j : ℂ) * (k j : ℂ)) =
      if m = 0 then 1 else 0 := by
  rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod
      (f := fun j (t : ℝ) => Complex.exp (2 * Real.pi * Complex.I * (m j : ℂ) * (t : ℂ)))]
  simp only [Pi.zero_apply, Pi.one_apply, integral_exp_int]
  split_ifs with h
  · simp [h]
  · obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

theorem integral_characters [DecidableEq N] (a l : N) :
    ∫ k in Set.Icc (0 : Fin d → ℝ) 1, (((BrillouinTorus.ofAngles b k l : Circle)⁻¹ : Circle) : ℂ) *
        ((BrillouinTorus.ofAngles b k a : Circle) : ℂ) = if l = a then 1 else 0 := by
  have h : ∀ k : Fin d → ℝ, (((BrillouinTorus.ofAngles b k l : Circle)⁻¹ : Circle) : ℂ) *
      ((BrillouinTorus.ofAngles b k a : Circle) : ℂ) =
      ∏ j, Complex.exp (2 * Real.pi * Complex.I * ((coord b a j - coord b l j : ℤ) : ℂ) *
        (k j : ℂ)) := fun k => by
    rw [Circle.coe_inv, ofAngles_val, ofAngles_val, ← Finset.prod_inv_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Complex.exp_neg, ← Complex.exp_add]
    push_cast
    ring_nf
  simp only [h]
  rw [integral_cube]
  refine if_congr ⟨fun h₁ => b.symm.injective ?_, fun h₁ => ?_⟩ rfl rfl
  · refine Multiplicative.toAdd.injective (funext fun j => ?_)
    have := congrFun h₁ j
    exact (sub_eq_zero.1 this).symm
  · subst h₁
    exact funext fun j => sub_self _

end Torus

/-! ### Laws of lattice symmetries -/

section Laws

variable {d : ℕ} (σ : LatticeSymmetry d)

theorem translations_finite_quotient : Finite (σ.sym ⧸ σ.translations) := by
  have := σ.finiteIndex
  infer_instance

theorem translations_free (n : σ.translations) (k : ℕ) (hk : k ≠ 0) (h : n ^ k = 1) : n = 1 := by
  refine σ.basis.symm.injective (Multiplicative.toAdd.injective (funext fun j => ?_))
  have h₁ := congrArg (fun x => (Multiplicative.toAdd x) j) (congrArg σ.basis.symm h)
  simpa [hk] using h₁

theorem translations_comm (m n : σ.translations) : m * n = n * m :=
  σ.basis.symm.injective (by simp [mul_comm])

theorem infinite_sym (h : d ≠ 0) : Infinite σ.sym := by
  have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero h⟩⟩
  have : Infinite σ.translations :=
    Infinite.of_injective (fun m : Fin d → ℤ => σ.basis (Multiplicative.ofAdd m)) fun a b hab =>
      Multiplicative.ofAdd.injective (σ.basis.injective hab)
  exact Infinite.of_injective (Subtype.val : σ.translations → σ.sym) Subtype.val_injective

theorem splitting_injective : Function.Injective σ.splitting := fun m n h =>
  Subtype.ext <| by rw [← σ.rightHom_splitting m, ← σ.rightHom_splitting n, h]

theorem splitting_commutes_circle (n : σ.translations) (z : Circle) :
    σ.splitting n * σ.extension.ext.inl z * (σ.splitting n)⁻¹ = σ.extension.ext.inl z := by
  rw [σ.extension.conj_inl, σ.rightHom_splitting, σ.antiunitary_translation _ n.2, signAct,
    Units.val_one, zpow_one]

theorem splitting_normal (e : σ.extension.carrier) (n : σ.translations) :
    ∃ m : σ.translations, e * σ.splitting n * e⁻¹ = σ.splitting m ∧
      (m : σ.sym) = σ.extension.ext.rightHom e * n * (σ.extension.ext.rightHom e)⁻¹ :=
  ⟨_, σ.conj_splitting e n, rfl⟩

theorem translation_signs (n : σ.translations) :
    σ.antiunitary n = 1 ∧ σ.hamiltonian n = 1 :=
  ⟨σ.antiunitary_translation n n.2, σ.hamiltonian_translation n n.2⟩

/-- The conjugated character takes at `g n g⁻¹` the value at `n`, up to the sign of `g`. -/
theorem momentumAct_conjugate (g : σ.sym) (χ : σ.Torus) (n : σ.translations) :
    (σ.antiunitary g = 1 → σ.momentumAct g χ (σ.conjTranslation g n) = χ n) ∧
    (σ.antiunitary g = -1 → σ.momentumAct g χ (σ.conjTranslation g n) = (χ n)⁻¹) := by
  have h : σ.conjTranslation g⁻¹ (σ.conjTranslation g n) = n :=
    Subtype.ext (by simp [LatticeSymmetry.conjTranslation, mul_assoc])
  constructor <;> intro hφ <;> simp [LatticeSymmetry.momentumAct_apply, h, hφ, signAct]

theorem twist_signs (g : σ.sym) : σ.twist.antilinearSign g = σ.antiunitary g ∧
    σ.twist.paritySign g = σ.hamiltonian g := ⟨rfl, rfl⟩

/-- In a twisted bundle of the torus a translation acts on the fibre over `χ` by its value. -/
theorem twist_translation (E : TwistedBundle σ.twist) (n : σ.translations) (χ : σ.twist.space)
    (h : χ = σ.momentumAct (σ.extension.ext.rightHom (σ.splitting n)) χ) (v : E.bundle.E χ) :
    E.op (σ.splitting n) h v = ((BrillouinTorus.eval n χ : Circle) : ℂ) • v :=
  E.op_lift n h v

end Laws

/-! ### Fourier coefficients -/

section Symbols

variable {d : ℕ} (σ : LatticeSymmetry d) {m : ℕ}

open Classical in
theorem fourierCoefficient_character (a l : σ.translations) (v : EuclideanSpace ℂ (Fin m)) :
    σ.fourierCoefficient (fun χ => ((χ a : Circle) : ℂ) • v) l = if l = a then v else 0 := by
  simp only [LatticeSymmetry.fourierCoefficient, smul_smul]
  rw [integral_smul_const, integral_characters σ.basis a l]
  split_ifs <;> simp

theorem point_self (n : σ.translations) (v : EuclideanSpace ℂ (Fin m)) :
    (σ.point n v : σ.translations → EuclideanSpace ℂ (Fin m)) n = v := by
  simp [LatticeSymmetry.point]

open Classical in
theorem point_apply (n l : σ.translations) (v : EuclideanSpace ℂ (Fin m)) :
    (σ.point n v : σ.translations → EuclideanSpace ℂ (Fin m)) l = if l = n then v else 0 := by
  simp [LatticeSymmetry.point, Pi.single_apply]

theorem continuous_eval (n : σ.translations) :
    Continuous fun χ : σ.Torus => ((χ n : Circle) : ℂ) :=
  continuous_subtype_val.comp (BrillouinTorus.eval n).continuous

/-- The symbol of the identity is the identity, that of a translation is its character. -/
theorem translation_symbol (a : σ.translations) (A : σ.LatticeSpace m →L[ℂ] σ.LatticeSpace m)
    (hA : ∀ n v, A (σ.point n v) = σ.point (a * n) v) :
    σ.HasBlochSymbol 1 A fun χ v => ((χ a : Circle) : ℂ) • v := by
  classical
  refine ⟨((continuous_eval σ a).comp continuous_fst).smul continuous_snd, fun n v l => ?_,
    A.continuous, map_add A, fun z f => by simp [signConj], fun χ v w => smul_add _ v w,
    fun χ z v => by simp [signConj, smul_comm z]⟩
  simp only [inv_one, σ.momentumAct_one, smul_smul]
  rw [hA, point_apply, show (fun χ : σ.Torus => (((χ a : Circle) : ℂ) * ((χ n : Circle) : ℂ)) • v)
    = fun χ : σ.Torus => ((χ (a * n) : Circle) : ℂ) • v from funext fun χ => by
      rw [show χ (a * n) = χ a * χ n from MonoidHom.map_mul (χ : σ.translations →* Circle) a n,
        Circle.coe_mul], fourierCoefficient_character]

/-- A constant symbol gives the pointwise action. -/
theorem constant_symbol {m' : ℕ} (L : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m'))
    (A : σ.LatticeSpace m →L[ℂ] σ.LatticeSpace m') (hA : ∀ n v, A (σ.point n v) = σ.point n (L v)) :
    σ.HasBlochSymbol 1 A fun _ => L := by
  classical
  refine ⟨L.continuous.comp continuous_snd, fun n v l => ?_, A.continuous, map_add A,
    fun z f => by simp [signConj], fun _ => map_add L, fun _ z v => by simp [signConj]⟩
  simp only [inv_one, σ.momentumAct_one, map_smul]
  rw [hA, point_apply, fourierCoefficient_character]

/-- An operator with a symbol has bounded matrix coefficients. -/
theorem symbol_bounded {m' : ℕ} {g : σ.sym} {A : σ.LatticeSpace m → σ.LatticeSpace m'}
    {U : σ.Torus → EuclideanSpace ℂ (Fin m) → EuclideanSpace ℂ (Fin m')}
    (h : σ.HasBlochSymbol g A U) :
    ∃ C : ℝ, ∀ (n l : σ.translations) (v : EuclideanSpace ℂ (Fin m)), ‖v‖ ≤ 1 →
      ‖(A (σ.point n v) : σ.translations → EuclideanSpace ℂ (Fin m')) l‖ ≤ C := by
  have := torus_compact (N := σ.translations)
  obtain ⟨C, hC⟩ := (isCompact_univ.prod (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin m)) 1)
    ).exists_bound_of_continuousOn h.1.continuousOn
  refine ⟨C, fun n l v hv => ?_⟩
  rw [h.2 n v l, LatticeSymmetry.fourierCoefficient]
  refine (norm_setIntegral_le_of_norm_le_const (C := C) ?_ fun k _ => ?_).trans ?_
  · exact isCompact_Icc.measure_lt_top
  · rw [norm_smul, Circle.norm_coe, one_mul]
    refine hC (_, _) ⟨trivial, ?_⟩
    rw [mem_closedBall_zero_iff, norm_smul, Circle.norm_coe, one_mul]
    exact hv
  · simp [measureReal_def, Real.volume_Icc_pi]

end Symbols

/-- A linear map at every site keeps lattice functions square-summable. -/
theorem memℓp_onSites {d : ℕ} {σ : LatticeSymmetry d} {m m' : ℕ}
    (L : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m'))
    (f : σ.LatticeSpace m) : Memℓp (fun l => L ((f : _ → EuclideanSpace ℂ (Fin m)) l)) 2 := by
  refine memℓp_gen ?_
  refine Summable.of_nonneg_of_le (fun l => by positivity) (fun l => ?_)
    (((lp.memℓp f).summable (by norm_num)).mul_left (‖L‖ ^ (2 : ENNReal).toReal))
  rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  exact Real.rpow_le_rpow (norm_nonneg _) (L.le_opNorm _) (by norm_num)

/-! ### Products of a lattice with a finite group -/

section Product

/-- The translations of the product with a finite group. -/
abbrev productTranslations (d : ℕ) (A : Type) [Group A] :
    Subgroup (Multiplicative (Fin d → ℤ) × A) :=
  (MonoidHom.snd (Multiplicative (Fin d → ℤ)) A).ker

/-- The product of the lattice with a finite group, twisted by an extension of the latter. -/
abbrev product (d : ℕ) {A : Type} [Group A] [Finite A] (φ c : A →* ℤˣ) (τ : TwistedExtension φ) :
    LatticeSymmetry d where
  sym := Multiplicative (Fin d → ℤ) × A
  antiunitary := φ.comp (MonoidHom.snd _ _)
  hamiltonian := c.comp (MonoidHom.snd _ _)
  translations := productTranslations d A
  normal := MonoidHom.normal_ker _
  finiteIndex := Subgroup.finiteIndex_ker _
  basis :=
    { toFun := fun n => ⟨(n, 1), rfl⟩
      invFun := fun g => g.1.1
      left_inv := fun n => rfl
      right_inv := fun g => Subtype.ext (Prod.ext rfl g.2.symm)
      map_mul' := fun m n => Subtype.ext (Prod.ext rfl (one_mul 1).symm) }
  antiunitary_translation n hn := by
    show φ n.2 = 1
    rw [show n.2 = 1 from hn, map_one]
  hamiltonian_translation n hn := by
    show c n.2 = 1
    rw [show n.2 = 1 from hn, map_one]
  extension :=
    { carrier := Multiplicative (Fin d → ℤ) × τ.carrier
      ext :=
        { inl := (MonoidHom.inr (Multiplicative (Fin d → ℤ)) τ.carrier).comp τ.ext.inl
          rightHom := (MonoidHom.id (Multiplicative (Fin d → ℤ))).prodMap τ.ext.rightHom
          inl_injective := fun z w h => τ.ext.inl_injective (congrArg Prod.snd h)
          range_inl_eq_ker_rightHom := by
            ext ⟨n, e⟩
            constructor
            · rintro ⟨z, hz⟩
              obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hz
              exact Prod.ext rfl (τ.ext.rightHom_inl z)
            · intro h
              obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
              obtain ⟨z, hz⟩ : e ∈ τ.ext.inl.range := by
                rw [τ.ext.range_inl_eq_ker_rightHom]
                exact h₂
              exact ⟨z, Prod.ext h₁.symm hz⟩
          rightHom_surjective := fun g => by
            obtain ⟨e, he⟩ := τ.ext.rightHom_surjective g.2
            exact ⟨(g.1, e), Prod.ext rfl he⟩ }
      conj_inl := fun e z => by
        refine Prod.ext ?_ (τ.conj_inl e.2 z)
        show e.1 * 1 * e.1⁻¹ = 1
        simp }
  splitting :=
    { toFun := fun n => (n.1.1, 1)
      map_one' := rfl
      map_mul' := fun m n => Prod.ext rfl (one_mul 1).symm }
  rightHom_splitting n := Prod.ext rfl ((map_one τ.ext.rightHom).trans n.2.symm)
  conj_splitting e n := by
    refine Prod.ext rfl ?_
    show e.2 * 1 * e.2⁻¹ = 1
    simp

variable {d : ℕ} {A : Type} [Group A] [Finite A] {φ c : A →* ℤˣ} {τ : TwistedExtension φ}

theorem product_conj (g : (product d φ c τ).sym) (n : (product d φ c τ).translations) :
    (product d φ c τ).conjTranslation g n = n := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · show g.1 * n.1.1 * g.1⁻¹ = n.1.1
    rw [mul_comm g.1, mul_inv_cancel_right]
  · show g.2 * n.1.2 * g.2⁻¹ = n.1.2
    rw [show n.1.2 = 1 from n.2]
    simp

/-- Antiunitary elements invert characters, the others fix them. -/
theorem product_momentumAct (g : (product d φ c τ).sym) (χ : (product d φ c τ).Torus)
    (n : (product d φ c τ).translations) :
    (product d φ c τ).momentumAct g χ n = signAct (φ g.2) (χ n) := by
  rw [LatticeSymmetry.momentumAct_apply, product_conj]
  rfl

theorem product_momentumAct_antiunitary (g : (product d φ c τ).sym) (hg : φ g.2 = -1)
    (k : Fin d → ℝ) :
    (product d φ c τ).momentumAct g (BrillouinTorus.ofAngles (product d φ c τ).basis k) =
      BrillouinTorus.ofAngles (product d φ c τ).basis (-k) := by
  refine DFunLike.ext _ _ fun n => ?_
  rw [product_momentumAct, hg]
  show (BrillouinTorus.ofAngles (product d φ c τ).basis k n) ^ (-1 : ℤ) = _
  rw [zpow_neg_one]
  show (Circle.exp _)⁻¹ = Circle.exp _
  rw [← Circle.exp_neg]
  simp [Finset.sum_neg_distrib]

end Product

/-! ### Free systems -/

section Free

variable {d : ℕ} {A : Type} [Group A] [Finite A] {φ : A →* ℤˣ} (c : A →* ℤˣ)
  (τ : TwistedExtension φ)

/-- A finite-dimensional representation of a twisted extension of the point group. -/
structure SiteRep (τ : TwistedExtension φ) (m : ℕ) where
  hom : τ.carrier →* (EuclideanSpace ℂ (Fin m) →L[ℝ] EuclideanSpace ℂ (Fin m))
  hom_inl : ∀ z v, hom (τ.ext.inl z) v = (z : ℂ) • v
  hom_inner : ∀ e v w, ⟪hom e v, hom e w⟫_ℂ = signConj (φ (τ.ext.rightHom e)) ⟪v, w⟫_ℂ
  hom_smul : ∀ e (a : ℂ) v, hom e (a • v) = signConj (φ (τ.ext.rightHom e)) a • hom e v

variable {τ} {m : ℕ} (ρ : SiteRep τ m)

omit [Finite A] in
theorem site_norm (e : τ.carrier) (v : EuclideanSpace ℂ (Fin m)) : ‖ρ.hom e v‖ = ‖v‖ := by
  have h : ⟪ρ.hom e v, ρ.hom e v⟫_ℂ = ⟪v, v⟫_ℂ := by
    rw [ρ.hom_inner, inner_self_eq_norm_sq_to_K]
    rcases Int.units_eq_one_or (φ (τ.ext.rightHom e)) with h | h <;> simp [h, signConj]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h₁ : ‖ρ.hom e v‖ ^ 2 = ‖v‖ ^ 2 := Complex.ofReal_injective (by push_cast; exact h)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h₁

theorem memℓp_shift (n : (product d φ c τ).translations)
    (e : τ.carrier) (f : (product d φ c τ).LatticeSpace m) :
    Memℓp (fun l => ρ.hom e ((f : _ → EuclideanSpace ℂ (Fin m)) (n⁻¹ * l))) 2 := by
  refine memℓp_gen ?_
  simp only [site_norm]
  exact (lp.memℓp f).summable (by norm_num) |>.comp_injective (mul_right_injective n⁻¹)

/-- Translation of a lattice function by `n` with the site action of `e`. -/
def shiftOp (n : (product d φ c τ).translations) (e : τ.carrier) :
    (product d φ c τ).LatticeSpace m →L[ℝ] (product d φ c τ).LatticeSpace m :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨_, memℓp_shift c ρ n e f⟩
      map_add' := fun f g => lp.ext (funext fun l => map_add (ρ.hom e) _ _)
      map_smul' := fun a f => lp.ext (funext fun l => map_smul (ρ.hom e) a _) }
    1 fun f => by
      rw [one_mul]
      refine le_of_eq ?_
      rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
      congr 1
      show ∑' l, ‖ρ.hom e _‖ ^ _ = _
      simp only [site_norm]
      exact (Equiv.mulLeft n⁻¹).tsum_eq fun l => ‖(f : _ → EuclideanSpace ℂ (Fin m)) l‖ ^ _

theorem shiftOp_apply (n : (product d φ c τ).translations) (e : τ.carrier)
    (f : (product d φ c τ).LatticeSpace m) (l : (product d φ c τ).translations) :
    (shiftOp c ρ n e f : _ → EuclideanSpace ℂ (Fin m)) l =
      ρ.hom e ((f : _ → EuclideanSpace ℂ (Fin m)) (n⁻¹ * l)) := rfl

theorem shiftOp_point (n a : (product d φ c τ).translations) (e : τ.carrier)
    (v : EuclideanSpace ℂ (Fin m)) :
    shiftOp c ρ n e ((product d φ c τ).point a v) =
      (product d φ c τ).point (n * a) (ρ.hom e v) := by
  classical
  refine lp.ext (funext fun l => ?_)
  rw [shiftOp_apply, point_apply, point_apply, apply_ite (ρ.hom e), map_zero]
  by_cases h : n⁻¹ * l = a
  · rw [if_pos h, if_pos (inv_mul_eq_iff_eq_mul.1 h)]
  · rw [if_neg h, if_neg (mt inv_mul_eq_iff_eq_mul.2 h)]

/-- The translation below an element of the extended product. -/
def shiftPart (e : (product d φ c τ).extension.carrier) : (product d φ c τ).translations :=
  ⟨(e.1, 1), rfl⟩

/-- The symbol of an element of the extended product. -/
def siteSymbol (e : (product d φ c τ).extension.carrier) (ψ : (product d φ c τ).Torus)
    (v : EuclideanSpace ℂ (Fin m)) : EuclideanSpace ℂ (Fin m) :=
  (signAct (φ (τ.ext.rightHom e.2)) (ψ (shiftPart c e)) : ℂ) • ρ.hom e.2 v

theorem site_symbol (e : (product d φ c τ).extension.carrier) :
    (product d φ c τ).HasBlochSymbol ((product d φ c τ).extension.ext.rightHom e)
      (shiftOp c ρ (shiftPart c e) e.2) (siteSymbol c ρ e) := by
  classical
  refine ⟨((continuous_subtype_val.comp ((BrillouinTorus.eval (shiftPart c e)).continuous.zpow
    (φ (τ.ext.rightHom e.2) : ℤ))).comp continuous_fst).smul
      ((ρ.hom e.2).continuous.comp continuous_snd), fun a v l => ?_,
    (shiftOp c ρ (shiftPart c e) e.2).continuous, map_add _, fun z f => lp.ext (funext fun l => ?_),
    fun χ v w => by simp [siteSymbol, smul_add], fun χ z v => ?_⟩
  rotate_left
  · show ρ.hom e.2 _ = _
    exact ρ.hom_smul _ _ _
  · show _ • ρ.hom e.2 _ = _ • (_ • ρ.hom e.2 v)
    rw [ρ.hom_smul, smul_comm]
    rfl
  have h : ∀ χ : (product d φ c τ).Torus,
      siteSymbol c ρ e
        ((product d φ c τ).momentumAct ((product d φ c τ).extension.ext.rightHom e)⁻¹ χ)
        ((((product d φ c τ).momentumAct ((product d φ c τ).extension.ext.rightHom e)⁻¹ χ a :
          Circle) : ℂ) • v) =
      ((χ (shiftPart c e * a) : Circle) : ℂ) • ρ.hom e.2 v := fun χ => by
    rw [siteSymbol, ρ.hom_smul, smul_smul, product_momentumAct, product_momentumAct,
      show χ (shiftPart c e * a) = χ (shiftPart c e) * χ a from
        MonoidHom.map_mul (χ : _ →* Circle) _ _,
      show φ (((product d φ c τ).extension.ext.rightHom e)⁻¹).2 = φ (τ.ext.rightHom e.2) from
        (map_inv φ _).trans (Int.units_inv_eq_self _)]
    refine congrArg (· • _) ?_
    rcases Int.units_eq_one_or (φ (τ.ext.rightHom e.2)) with h | h <;>
      simp [h, signAct, signConj, ← Circle.coe_inv_eq_conj]
  simp only [h]
  rw [shiftOp_point, point_apply, fourierCoefficient_character]

/-- The free system of a site representation. -/
def free : LatticeSystem (product d φ c τ) where
  space := (product d φ c τ).LatticeSpace m
  rep :=
    { toFun := fun e => shiftOp c ρ (shiftPart c e) e.2
      map_one' := by
        refine ContinuousLinearMap.ext fun f => lp.ext (funext fun l => ?_)
        rw [shiftOp_apply]
        show ρ.hom 1 _ = _
        rw [map_one, show shiftPart c (1 : (product d φ c τ).extension.carrier) = 1 from rfl]
        simp
        rfl
      map_mul' := fun e e' => by
        refine ContinuousLinearMap.ext fun f => lp.ext (funext fun l => ?_)
        show ρ.hom (e.2 * e'.2) _ = ρ.hom e.2 (ρ.hom e'.2 _)
        rw [map_mul]
        refine congrArg (fun x => ρ.hom e.2 (ρ.hom e'.2 x)) (congrArg _ ?_)
        rw [show shiftPart c (e * e') = shiftPart c e * shiftPart c e' from
          Subtype.ext (Prod.ext rfl (one_mul 1).symm), mul_inv_rev, mul_assoc] }
  rep_inl z f := lp.ext (funext fun l => by
    show ρ.hom (τ.ext.inl z) _ = (z : ℂ) • _
    rw [ρ.hom_inl, show shiftPart c ((product d φ c τ).extension.ext.inl z) = 1 from rfl]
    simp)
  rep_inner e f g := by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    show ∑' l, ⟪ρ.hom e.2 _, ρ.hom e.2 _⟫_ℂ = signConj (φ (τ.ext.rightHom e.2)) _
    simp only [ρ.hom_inner]
    refine ((Equiv.mulLeft (shiftPart c e)⁻¹).tsum_eq
      fun l => signConj (φ (τ.ext.rightHom e.2))
        ⟪(f : _ → EuclideanSpace ℂ (Fin m)) l, (g : _ → EuclideanSpace ℂ (Fin m)) l⟫_ℂ).trans ?_
    rcases Int.units_eq_one_or (φ (τ.ext.rightHom e.2)) with h | h <;>
      simp [h, signConj, Complex.conj_tsum]
  rank := m
  proj := ContinuousMap.const _ (ContinuousLinearMap.id ℂ _)
  proj_isProjection _ := ⟨rfl, fun _ _ => rfl⟩
  projOp := ContinuousLinearMap.id ℂ _
  projOp_symbol := constant_symbol _ (ContinuousLinearMap.id ℂ _) _ fun _ _ => rfl
  frame := LinearIsometry.id
  frame_range f := ⟨fun _ => rfl, fun _ => ⟨f, rfl⟩⟩
  frame_translation n l f := by
    show ρ.hom 1 _ = _
    rw [map_one, show shiftPart c ((product d φ c τ).splitting n) = n from
      Subtype.ext (Prod.ext rfl n.2.symm)]
    rfl
  rep_symbol e := by
    refine ⟨siteSymbol c ρ e, ?_⟩
    convert site_symbol c ρ e using 1
    funext f
    show shiftOp c ρ _ _ (Function.invFun id f) = _
    rw [Function.leftInverse_invFun Function.injective_id |>.eq_rightInverse
      (g₁ := Function.invFun id) (g₂ := id) fun _ => rfl]
    rfl

theorem free_isFree : (free (d := d) c ρ).IsFree :=
  ⟨_, ContinuousMap.const _ (ContinuousLinearMap.id ℂ _), fun _ => ⟨fun _ _ => rfl, rfl⟩⟩

theorem free_inFrame (B : (free (d := d) c ρ).space → (free (d := d) c ρ).space) :
    (free c ρ).inFrame B = B := funext fun f => congrArg B
  (Function.leftInverse_invFun (f := fun x : (free (d := d) c ρ).space => x)
    (fun _ _ h => h) f)

end Free

/-! ### Laws of systems and Hamiltonians -/

section SystemLaws

variable {d : ℕ} {σ : LatticeSymmetry d} (S : LatticeSystem σ)

theorem rep_norm (e : σ.extension.carrier) (v : S.space) : ‖S.rep e v‖ = ‖v‖ := by
  have h : ⟪S.rep e v, S.rep e v⟫_ℂ = ⟪v, v⟫_ℂ := by
    rw [S.rep_inner, inner_self_eq_norm_sq_to_K]
    rcases Int.units_eq_one_or (σ.antiunitary (σ.extension.ext.rightHom e)) with h | h <;>
      simp [h, signConj]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h₁ : ‖S.rep e v‖ ^ 2 = ‖v‖ ^ 2 := Complex.ofReal_injective (by push_cast; exact h)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h₁

theorem rep_phase (v : S.space) :
    S.rep (σ.extension.ext.inl ⟨Complex.I, by simp [Submonoid.unitSphere]⟩) v = Complex.I • v :=
  S.rep_inl _ v

/-- An antiunitary element anticommutes with `I`. -/
theorem rep_antiunitary (e : σ.extension.carrier)
    (he : σ.antiunitary (σ.extension.ext.rightHom e) = -1) (v : S.space) :
    S.rep e (Complex.I • v) = -(Complex.I • S.rep e v) := by
  let z : Circle := ⟨Complex.I, by simp [Submonoid.unitSphere]⟩
  have h : e * σ.extension.ext.inl z = σ.extension.ext.inl z⁻¹ * e := by
    rw [← mul_inv_eq_iff_eq_mul, σ.extension.conj_inl, he, signAct]
    simp
  have h₁ := congrArg (fun f : S.space →L[ℝ] S.space => f v)
    ((map_mul S.rep e (σ.extension.ext.inl z)).symm.trans
      ((congrArg S.rep h).trans (map_mul S.rep _ e)))
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, S.rep_inl,
    Circle.coe_inv] at h₁
  simpa [z, Complex.inv_I] using h₁

theorem proj_orthogonal (χ : σ.Torus) (v w : EuclideanSpace ℂ (Fin S.rank)) :
    ⟪S.proj χ v, w - S.proj χ w⟫_ℂ = 0 := by
  obtain ⟨h₁, h₂⟩ := S.proj_isProjection χ
  have h₃ : ⟪S.proj χ v, w⟫_ℂ = ⟪v, S.proj χ w⟫_ℂ := h₂ v w
  have h₄ : ⟪S.proj χ v, S.proj χ w⟫_ℂ = ⟪v, S.proj χ (S.proj χ w)⟫_ℂ := h₂ v _
  rw [inner_sub_right, h₃, h₄, show S.proj χ (S.proj χ w) = S.proj χ w from
    DFunLike.congr_fun h₁ w, sub_self]

theorem projOp_frame (v : S.space) : S.projOp (S.frame v) = S.frame v :=
  (S.frame_range _).1 ⟨v, rfl⟩

/-- Translating the vector of a point function gives the translated point function. -/
theorem frame_translate_point (n a : σ.translations) (v : S.space)
    (w : EuclideanSpace ℂ (Fin S.rank)) (h : S.frame v = σ.point a w) :
    S.frame (S.rep (σ.splitting n) v) = σ.point (n * a) w := by
  classical
  refine lp.ext (funext fun l => ?_)
  rw [S.frame_translation, h, point_apply, point_apply]
  by_cases h₁ : n⁻¹ * l = a
  · rw [if_pos h₁, if_pos (inv_mul_eq_iff_eq_mul.1 h₁)]
  · rw [if_neg h₁, if_neg (mt inv_mul_eq_iff_eq_mul.2 h₁)]

/-- With the identity as projection the frame is onto the lattice functions. -/
theorem frame_surjective (hS : ∀ χ, S.proj χ = ContinuousLinearMap.id ℂ _) :
    Function.Surjective S.frame := by
  classical
  have h : ∀ n v, S.projOp (σ.point n v) = σ.point n v := fun n v => by
    refine lp.ext (funext fun l => ?_)
    rw [S.projOp_symbol.2 n v l, point_apply]
    simp only [inv_one, σ.momentumAct_one, hS _, ContinuousLinearMap.id_apply]
    exact fourierCoefficient_character σ n l v
  intro f
  refine (S.frame_range f).2 ?_
  have hs := lp.hasSum_single (p := 2) (by norm_num) f
  refine (hs.mapL S.projOp).unique ?_
  exact hs.congr_fun fun n => h n _

/-- **A free system is `ℓ²(Π) ⊗ ℂ^N` as a representation of the translations.** -/
theorem isFree_lattice_functions (hS : S.IsFree) :
    ∃ (N : ℕ) (e : S.space ≃ₗᵢ[ℂ] σ.LatticeSpace N), ∀ (n l : σ.translations) (v : S.space),
      (e (S.rep (σ.splitting n) v) : σ.translations → EuclideanSpace ℂ (Fin N)) l =
        (e v : σ.translations → EuclideanSpace ℂ (Fin N)) (n⁻¹ * l) := by
  obtain ⟨N, ⟨T⟩⟩ := hS.exists_trivialisation
  obtain ⟨S', -, hproj, rfl, e, he⟩ := S.exists_isFree_of_frame T.W T.left T.right
  refine ⟨S'.rank, e.trans (LinearIsometryEquiv.ofSurjective S'.frame (frame_surjective S' hproj)),
    fun n l v => ?_⟩
  show (S'.frame (e (S.rep (σ.splitting n) v)) : σ.translations → _) l =
    (S'.frame (e v) : σ.translations → _) (n⁻¹ * l)
  rw [he, S'.frame_translation]

theorem rep_has_symbol (e : σ.extension.carrier) :
    ∃ U, σ.HasBlochSymbol (σ.extension.ext.rightHom e) (S.inFrame (S.rep e)) U :=
  S.rep_symbol e

variable {S} (H : S.Hamiltonian)

theorem hamiltonian_expectation_real (v : S.space) : (⟪H.op v, v⟫_ℂ).im = 0 :=
  Complex.conj_eq_iff_im.1 <| (inner_conj_symm _ _).trans (H.isSymmetric v v).symm

theorem hamiltonian_no_zero_mode (v : S.space) (h : H.op v = 0) : v = 0 :=
  (ContinuousLinearMap.isUnit_iff_bijective.1 H.isUnit).1 (h.trans (map_zero _).symm)

theorem hamiltonian_range (w : S.space) : ∃ v, H.op v = w :=
  (ContinuousLinearMap.isUnit_iff_bijective.1 H.isUnit).2 w

/-- A Hamiltonian commutes with translations. -/
theorem hamiltonian_translation_invariant (n : σ.translations) (v : S.space) :
    S.rep (σ.splitting n) (H.op v) = H.op (S.rep (σ.splitting n) v) := by
  rw [H.rep_comm, σ.rightHom_splitting, σ.hamiltonian_translation _ n.2]
  simp

/-- A Hamiltonian anticommutes with the elements on which `c` is `-1`. -/
theorem hamiltonian_odd (e : σ.extension.carrier)
    (he : σ.hamiltonian (σ.extension.ext.rightHom e) = -1) (v : S.space) :
    S.rep e (H.op v) = -H.op (S.rep e v) := by
  rw [H.rep_comm, he]
  simp

theorem hamiltonian_has_symbol : ∃ U, σ.HasBlochSymbol 1 (S.inFrame H.op) U :=
  let ⟨_, hU⟩ := H.symbol; ⟨_, hU⟩

/-- A Hamiltonian has a gap: it is bounded below by a positive multiple of the norm. -/
theorem hamiltonian_gap : ∃ ε > 0, ∀ v, ε * ‖v‖ ≤ ‖H.op v‖ := by
  let e := ContinuousLinearEquiv.unitsEquiv ℂ S.space H.isUnit.unit
  refine ⟨(‖(e.symm : S.space →L[ℂ] S.space)‖ + 1)⁻¹, by positivity, fun v => ?_⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  calc ‖v‖ = ‖e.symm (e v)‖ := by rw [e.symm_apply_apply]
    _ ≤ ‖(e.symm : S.space →L[ℂ] S.space)‖ * ‖e v‖ :=
        (e.symm : S.space →L[ℂ] S.space).le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

/-- A path of Hamiltonians keeps one gap throughout, so homotopies do not close the gap. -/
theorem path_gap : ∀ {d : ℕ} {σ : LatticeSymmetry d} {S : LatticeSystem σ}
    (a : unitInterval → S.Hamiltonian), Continuous (fun t => (a t).op) →
      ∃ α : ℝ, 0 < α ∧ ∀ t v, α * ‖v‖ ≤ ‖(a t).op v‖ :=
  fun {_} {σ} {S} a ha => by
  have hc : Continuous fun t => Ring.inverse (a t).op := continuous_iff_continuousAt.2 fun t => by
    obtain ⟨u, hu⟩ := (a t).isUnit
    have h₁ := NormedRing.inverse_continuousAt u
    rw [hu] at h₁
    exact ContinuousAt.comp (f := fun t => (a t).op) h₁ ha.continuousAt
  obtain ⟨C, hC⟩ := (isCompact_range hc.norm).bddAbove
  have hC₀ : 0 ≤ C := (norm_nonneg (Ring.inverse (a 0).op)).trans (hC ⟨0, rfl⟩)
  refine ⟨(C + 1)⁻¹, by positivity, fun t v => ?_⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  have hK : Ring.inverse (a t).op ((a t).op v) = v :=
    DFunLike.congr_fun (Ring.inverse_mul_cancel _ (a t).isUnit) v
  calc ‖v‖ = ‖Ring.inverse (a t).op ((a t).op v)‖ := by rw [hK]
    _ ≤ ‖Ring.inverse (a t).op‖ * ‖(a t).op v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (C + 1) * ‖(a t).op v‖ := by gcongr; linarith [hC ⟨t, rfl⟩]

end SystemLaws

/-! ### Constant Hamiltonians and their Bloch transforms -/

section Constant

variable {d : ℕ} {A : Type} [Group A] [Finite A] {φ : A →* ℤˣ} (c : A →* ℤˣ)
  {τ : TwistedExtension φ} {m : ℕ} (ρ : SiteRep τ m)

/-- An involution of one site compatible with the symmetry. -/
structure SiteFlat where
  op : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)
  op_op : ∀ v, op (op v) = v
  symm : ∀ v w, ⟪op v, w⟫_ℂ = ⟪v, op w⟫_ℂ
  hom_op : ∀ e v, ρ.hom e (op v) = ((c (τ.ext.rightHom e) : ℤ) : ℂ) • op (ρ.hom e v)

variable {c ρ}

/-- The opposite involution. -/
def SiteFlat.neg (h : SiteFlat c ρ) : SiteFlat c ρ where
  op := -h.op
  op_op v := by simp [h.op_op]
  symm v w := by simp [h.symm]
  hom_op e v := by simp [h.hom_op]

/-- The flat Hamiltonian acting by the same involution on every site. -/
def SiteFlat.latticeOp (h : SiteFlat c ρ) :
    (product d φ c τ).LatticeSpace m →L[ℂ] (product d φ c τ).LatticeSpace m :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨_, memℓp_onSites h.op f⟩
      map_add' := fun f g => lp.ext (funext fun l => map_add h.op _ _)
      map_smul' := fun a f => lp.ext (funext fun l => map_smul h.op a _) }
    1 fun f => by
      rw [one_mul]
      refine le_of_eq ?_
      rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
      congr 1
      refine tsum_congr fun l => congrArg (· ^ _) ?_
      show ‖h.op _‖ = _
      rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), h.symm, h.op_op]

theorem latticeOp_apply (h : SiteFlat c ρ) (f : (product d φ c τ).LatticeSpace m)
    (l : (product d φ c τ).translations) :
    (h.latticeOp f : _ → EuclideanSpace ℂ (Fin m)) l =
      h.op ((f : _ → EuclideanSpace ℂ (Fin m)) l) := rfl

theorem latticeOp_point (h : SiteFlat c ρ) (n : (product d φ c τ).translations)
    (v : EuclideanSpace ℂ (Fin m)) :
    h.latticeOp ((product d φ c τ).point n v) = (product d φ c τ).point n (h.op v) := by
  classical
  refine lp.ext (funext fun l => ?_)
  rw [latticeOp_apply, point_apply, point_apply, apply_ite h.op, map_zero]

theorem latticeOp_symm (h : SiteFlat c ρ) (f g : (product d φ c τ).LatticeSpace m) :
    ⟪h.latticeOp f, g⟫_ℂ = ⟪f, h.latticeOp g⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  exact tsum_congr fun l => h.symm _ _

/-- The flat Hamiltonian of a site involution. -/
def SiteFlat.hamiltonian (h : SiteFlat c ρ) : (free (d := d) c ρ).Hamiltonian where
  op := h.latticeOp
  isSymmetric f g := latticeOp_symm h f g
  isUnit := ContinuousLinearMap.isUnit_iff_bijective.2 (Function.Involutive.bijective fun f =>
    lp.ext (funext fun l => h.op_op _))
  rep_comm e f := lp.ext (funext fun l => h.hom_op e.2 _)
  symbol := ⟨ContinuousMap.const _ h.op, by
    rw [free_inFrame]
    exact constant_symbol _ h.op _ fun n v => latticeOp_point h n v⟩

theorem ofLp_inducing {X : Type} [TopologicalSpace X] (n : ℕ) :
    Topology.IsInducing fun p : Bundle.TotalSpace ℂ
      (Bundle.ComplexVectorBundle.trivial n : Bundle.ComplexVectorBundle X).E =>
      (p.proj, (EuclideanSpace.equiv (Fin n) ℂ).symm (p.snd : Fin n → ℂ)) :=
  ((Homeomorph.refl X).prodCongr
      (EuclideanSpace.equiv (Fin n) ℂ).symm.toHomeomorph).isInducing.comp
    ((Bundle.Trivial.isInducing_toProd X (Fin n → ℂ)).comp (Topology.IsInducing.induced
      fun p : Bundle.TotalSpace ℂ
          (Bundle.ComplexVectorBundle.trivial n : Bundle.ComplexVectorBundle X).E =>
        (⟨p.1, p.2⟩ : Bundle.TotalSpace (Fin n → ℂ) (Bundle.Trivial X (Fin n → ℂ)))))

theorem siteSymbol_mul (e e' : (product d φ c τ).extension.carrier)
    (χ : (product d φ c τ).Torus) (v : EuclideanSpace ℂ (Fin m)) :
    siteSymbol c ρ (e * e') χ v = siteSymbol c ρ e
      ((product d φ c τ).momentumAct ((product d φ c τ).extension.ext.rightHom e') χ)
      (siteSymbol c ρ e' χ v) := by
  simp only [siteSymbol, ρ.hom_smul, smul_smul]
  rw [product_momentumAct, show shiftPart c (e * e') = shiftPart c e * shiftPart c e' from
      Subtype.ext (Prod.ext rfl (one_mul 1).symm),
    show χ (shiftPart c e * shiftPart c e') = χ (shiftPart c e) * χ (shiftPart c e') from
      MonoidHom.map_mul (χ : _ →* Circle) _ _]
  show _ • ρ.hom (e.2 * e'.2) v = _ • ρ.hom e.2 (ρ.hom e'.2 v)
  rw [map_mul]
  refine congrArg (· • _) ?_
  show (signAct (φ (τ.ext.rightHom (e.2 * e'.2))) _ : ℂ) = _
  rw [map_mul, map_mul, show φ (((product d φ c τ).extension.ext.rightHom e').2) =
    φ (τ.ext.rightHom e'.2) from rfl]
  generalize χ (shiftPart c e) = a
  generalize χ (shiftPart c e') = b
  rcases Int.units_eq_one_or (φ (τ.ext.rightHom e.2)) with h | h <;>
    rcases Int.units_eq_one_or (φ (τ.ext.rightHom e'.2)) with h' | h' <;>
    simp [h, h', signAct, signConj, ← Circle.coe_inv_eq_conj] <;> ring

theorem siteSymbol_inl (z : Circle) (χ : (product d φ c τ).Torus)
    (v : EuclideanSpace ℂ (Fin m)) :
    siteSymbol c ρ ((product d φ c τ).extension.ext.inl z) χ v = (z : ℂ) • v := by
  have h : χ 1 = 1 := MonoidHom.map_one (χ : _ →* Circle)
  rw [siteSymbol, show shiftPart c ((product d φ c τ).extension.ext.inl z) = 1 from rfl, h]
  show _ • ρ.hom (τ.ext.inl z) v = _
  rw [ρ.hom_inl]
  simp [signAct]

theorem siteSymbol_translation (n : (product d φ c τ).translations)
    (χ : (product d φ c τ).Torus) (v : EuclideanSpace ℂ (Fin m)) :
    siteSymbol c ρ ((product d φ c τ).splitting n) χ v = ((χ n : Circle) : ℂ) • v := by
  rw [siteSymbol, show shiftPart c ((product d φ c τ).splitting n) = n from
    Subtype.ext (Prod.ext rfl n.2.symm)]
  show _ • ρ.hom 1 v = _
  rw [map_one, show φ (τ.ext.rightHom ((product d φ c τ).splitting n).2) = 1 from
    (congrArg φ (map_one _)).trans (map_one φ)]
  simp [signAct]

theorem siteSymbol_add (e : (product d φ c τ).extension.carrier) (χ : (product d φ c τ).Torus)
    (v w : EuclideanSpace ℂ (Fin m)) :
    siteSymbol c ρ e χ (v + w) = siteSymbol c ρ e χ v + siteSymbol c ρ e χ w := by
  rw [siteSymbol, map_add, smul_add]
  rfl

theorem siteSymbol_smul (e : (product d φ c τ).extension.carrier) (χ : (product d φ c τ).Torus)
    (a : ℂ) (v : EuclideanSpace ℂ (Fin m)) :
    siteSymbol c ρ e χ (a • v) = signConj (φ (τ.ext.rightHom e.2)) a • siteSymbol c ρ e χ v := by
  rw [siteSymbol, ρ.hom_smul, smul_comm]
  rfl

/-- The symbol on column vectors. -/
def blochMap (e : (product d φ c τ).extension.carrier) (χ : (product d φ c τ).Torus) :
    (Fin m → ℂ) →ₛₗ[signConj (φ (τ.ext.rightHom e.2))] (Fin m → ℂ) where
  toFun v := EuclideanSpace.equiv (Fin m) ℂ
    (siteSymbol c ρ e χ ((EuclideanSpace.equiv (Fin m) ℂ).symm v))
  map_add' v w := by rw [map_add, siteSymbol_add, map_add]
  map_smul' a v := by rw [map_smul, siteSymbol_smul, map_smul]

variable (d c ρ)

/-- The Bloch bundle of a free system. -/
def blochBundle : TwistedBundle (product d φ c τ).twist where
  bundle := Bundle.ComplexVectorBundle.trivial m
  op e {x y} _ := blochMap (ρ := ρ) e x
  op_mul e e' {x y z} h h' h'' (v : Fin m → ℂ) := by
    subst h
    show EuclideanSpace.equiv (Fin m) ℂ _ =
      EuclideanSpace.equiv (Fin m) ℂ (siteSymbol c ρ e _
        ((EuclideanSpace.equiv (Fin m) ℂ).symm (EuclideanSpace.equiv (Fin m) ℂ _)))
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact congrArg _ (siteSymbol_mul e e' x _)
  op_inl z {x} _ (v : Fin m → ℂ) := by
    show EuclideanSpace.equiv (Fin m) ℂ (siteSymbol c ρ _ _ _) = (z : ℂ) • v
    refine (congrArg _ (siteSymbol_inl z x _)).trans ?_
    rw [map_smul, ContinuousLinearEquiv.apply_symm_apply]
  op_lift n {x} _ (v : Fin m → ℂ) := by
    refine (congrArg (EuclideanSpace.equiv (Fin m) ℂ) (siteSymbol_translation n x _)).trans ?_
    simp
    rfl
  continuous_op e := by
    have hi := ofLp_inducing (X := (product d φ c τ).Torus) m
    refine hi.continuous_iff.2 ((((product d φ c τ).momentumAct
      ((product d φ c τ).extension.ext.rightHom e)).continuous.comp
        (continuous_fst.comp hi.continuous)).prodMk ?_)
    refine ((site_symbol c ρ e).1.comp hi.continuous).congr fun p => ?_
    exact ((EuclideanSpace.equiv (Fin m) ℂ).symm_apply_apply _).symm

variable {d c ρ}

/-- A site involution on column vectors. -/
def SiteFlat.coordOp (h : SiteFlat c ρ) : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ) where
  toFun v := EuclideanSpace.equiv (Fin m) ℂ (h.op ((EuclideanSpace.equiv (Fin m) ℂ).symm v))
  map_add' v w := by rw [map_add, map_add, map_add]
  map_smul' a v := by rw [map_smul, map_smul, map_smul]; rfl

omit [Finite A] in
theorem symm_coordOp (h : SiteFlat c ρ) (v : Fin m → ℂ) :
    (EuclideanSpace.equiv (Fin m) ℂ).symm (h.coordOp v) =
      h.op ((EuclideanSpace.equiv (Fin m) ℂ).symm v) :=
  (EuclideanSpace.equiv (Fin m) ℂ).symm_apply_apply _

omit [Finite A] in
theorem coordOp_coordOp (h : SiteFlat c ρ) (v : Fin m → ℂ) : h.coordOp (h.coordOp v) = v :=
  (EuclideanSpace.equiv (Fin m) ℂ).symm.injective <| by
    rw [symm_coordOp, symm_coordOp, h.op_op]

theorem siteSymbol_op (h : SiteFlat c ρ) (e : (product d φ c τ).extension.carrier)
    (χ : (product d φ c τ).Torus) (u : EuclideanSpace ℂ (Fin m)) :
    siteSymbol c ρ e χ (h.op u) =
      ((c (τ.ext.rightHom e.2) : ℤ) : ℂ) • h.op (siteSymbol c ρ e χ u) := by
  rw [siteSymbol, h.hom_op, smul_comm, ← map_smul h.op]
  rfl

theorem blochMap_coordOp (h : SiteFlat c ρ) (e : (product d φ c τ).extension.carrier)
    (χ : (product d φ c τ).Torus) (v : Fin m → ℂ) :
    blochMap (ρ := ρ) e χ (h.coordOp v) =
      ((c (τ.ext.rightHom e.2) : ℤ) : ℂ) • h.coordOp (blochMap (ρ := ρ) e χ v) := by
  refine (EuclideanSpace.equiv (Fin m) ℂ).symm.injective ?_
  rw [map_smul, symm_coordOp]
  show (EuclideanSpace.equiv (Fin m) ℂ).symm (EuclideanSpace.equiv (Fin m) ℂ
      (siteSymbol c ρ e χ ((EuclideanSpace.equiv (Fin m) ℂ).symm (h.coordOp v)))) =
    _ • h.op ((EuclideanSpace.equiv (Fin m) ℂ).symm (EuclideanSpace.equiv (Fin m) ℂ _))
  rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply,
    symm_coordOp, siteSymbol_op]
  rfl

/-- The gradation of the Bloch bundle by a site involution. -/
def SiteFlat.gradation (h : SiteFlat c ρ) : (blochBundle d c ρ).Gradation where
  toFun _ := h.coordOp
  toFun_toFun _ v := coordOp_coordOp h v
  continuous_toFun := by
    have hi := ofLp_inducing (X := (product d φ c τ).Torus) m
    refine hi.continuous_iff.2 ((continuous_fst.comp hi.continuous).prodMk ?_)
    refine (h.op.continuous.comp (continuous_snd.comp hi.continuous)).congr fun p => ?_
    exact (symm_coordOp h _).symm
  op_toFun e {x y} _ v := blochMap_coordOp h e x v

/-- The identification of the Bloch bundle with the range of the projection. -/
def blochFrame (χ : (product d φ c τ).twist.space) :
    (blochBundle d c ρ).bundle.E χ →ₗ[ℂ] EuclideanSpace ℂ (Fin m) :=
  (EuclideanSpace.equiv (Fin m) ℂ).symm.toLinearMap

theorem re_inner_self_pos {w : EuclideanSpace ℂ (Fin m)} (hw : w ≠ 0) : 0 < (⟪w, w⟫_ℂ).re := by
  rw [inner_self_eq_norm_sq_to_K]
  have : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.2 hw) 2
  exact_mod_cast this

theorem free_isBlochFrame :
    (free (d := d) c ρ).IsBlochFrame (blochBundle d c ρ) blochFrame := by
  refine ⟨fun χ => ⟨(EuclideanSpace.equiv (Fin m) ℂ).symm.injective, ?_⟩, ?_, fun e => ?_⟩
  · refine Set.ext fun w => ⟨fun _ => ⟨w, rfl⟩, fun _ => ⟨(EuclideanSpace.equiv (Fin m) ℂ) w, ?_⟩⟩
    exact (EuclideanSpace.equiv (Fin m) ℂ).symm_apply_apply w
  · refine ⟨ofLp_inducing m, fun p q hpq => ?_⟩
    obtain ⟨p, v⟩ := p
    obtain ⟨q, w⟩ := q
    obtain ⟨rfl, h₂⟩ := Prod.ext_iff.1 hpq
    exact congrArg _ ((EuclideanSpace.equiv (Fin m) ℂ).symm.injective h₂)
  · refine ⟨siteSymbol c ρ e, ?_, fun χ (v : Fin m → ℂ) => ?_⟩
    · rw [free_inFrame]
      exact site_symbol c ρ e
    · exact ((EuclideanSpace.equiv (Fin m) ℂ).symm_apply_apply _).symm

theorem free_isSignOf (h : SiteFlat c ρ) :
    (free (d := d) c ρ).IsSignOf (blochBundle d c ρ) blochFrame h.hamiltonian h.gradation := by
  refine ⟨fun _ => h.op, ?_, fun χ (v : Fin m → ℂ) => ⟨fun (w : Fin m → ℂ) hw => ?_, fun hv => ?_⟩⟩
  · rw [free_inFrame]
    exact constant_symbol _ h.op _ fun n v => latticeOp_point h n v
  · show (EuclideanSpace.equiv (Fin m) ℂ).symm (h.coordOp w) =
      h.op ((EuclideanSpace.equiv (Fin m) ℂ).symm (h.coordOp v))
    rw [symm_coordOp, symm_coordOp]
    exact congrArg h.op hw
  · show 0 < (⟪(EuclideanSpace.equiv (Fin m) ℂ).symm v,
      h.op ((EuclideanSpace.equiv (Fin m) ℂ).symm (h.coordOp v))⟫_ℂ).re
    rw [symm_coordOp, h.op_op]
    exact re_inner_self_pos fun h₀ =>
      hv ((EuclideanSpace.equiv (Fin m) ℂ).symm.injective (h₀.trans (map_zero _).symm))

/-- The pair of two site involutions. -/
def flatPair (h k : SiteFlat c ρ) : InsulatorPair (product d φ c τ) :=
  ⟨free c ρ, free_isFree c ρ, h.hamiltonian, k.hamiltonian⟩

/-- The system of one site involution. -/
def flatSystem (h : SiteFlat c ρ) : GappedSystem (product d φ c τ) :=
  ⟨free c ρ, h.hamiltonian⟩

/-- The Bloch transform of a flat pair is the trivial bundle graded by the two involutions. -/
theorem flatPair_isBlochTransform (h k : SiteFlat c ρ) :
    (flatPair (d := d) h k).IsBlochTransform
      ⟨blochBundle d c ρ, h.gradation, k.gradation⟩ :=
  ⟨blochFrame, free_isBlochFrame, free_isSignOf h, free_isSignOf k⟩

/-- The Bloch transform of a flat system is the trivial bundle graded by the involution. -/
theorem flatSystem_isBlochTransform (h : SiteFlat c ρ) :
    (flatSystem (d := d) h).IsBlochTransform (.ofGradation h.gradation) :=
  ⟨blochFrame, free_isBlochFrame, free_isSignOf h⟩

theorem continuous_ofAngles (σ : LatticeSymmetry d) :
    Continuous fun k => BrillouinTorus.ofAngles σ.basis k :=
  continuous_induced_rng.2 <| continuous_pi fun _ => Circle.exp.continuous.comp
    (continuous_const.mul (continuous_finsetSum _ fun j _ =>
      (continuous_apply j).mul continuous_const))

/-- The opposite gradation is not the sign of the Hamiltonian. -/
theorem opposite_not_isSignOf (h : SiteFlat c ρ) (hm : m ≠ 0) :
    ¬ (free (d := d) c ρ).IsSignOf (blochBundle d c ρ) blochFrame h.hamiltonian
      h.neg.gradation := by
  classical
  rintro ⟨U, hU, hs⟩
  change (product d φ c τ).Torus → EuclideanSpace ℂ (Fin m) → EuclideanSpace ℂ (Fin m) at U
  let w : EuclideanSpace ℂ (Fin m) := EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hm⟩ 1
  have hw : ⟪w, w⟫_ℂ = 1 := by simp [w, inner_self_eq_norm_sq_to_K]
  have hw₀ : w ≠ 0 := fun h₀ => by
    rw [h₀, inner_zero_left] at hw
    exact zero_ne_one hw
  have hpos : ∀ χ : (product d φ c τ).Torus, 0 < (⟪w, U χ (-h.op w)⟫_ℂ).re := fun χ => by
    let v : Fin m → ℂ := EuclideanSpace.equiv (Fin m) ℂ w
    have hv : v ≠ 0 := fun h₀ =>
      hw₀ ((EuclideanSpace.equiv (Fin m) ℂ).injective (h₀.trans (map_zero _).symm))
    have h₁ : 0 < (⟪(EuclideanSpace.equiv (Fin m) ℂ).symm v,
        U χ ((EuclideanSpace.equiv (Fin m) ℂ).symm (h.neg.coordOp v))⟫_ℂ).re := (hs χ v).2 hv
    rwa [symm_coordOp, ContinuousLinearEquiv.symm_apply_apply] at h₁
  have h₁ := hU.2 1 (-h.op w) 1
  rw [free_inFrame] at h₁
  change (h.latticeOp ((product d φ c τ).point 1 (-h.op w)) : _ → EuclideanSpace ℂ (Fin m)) 1 = _
    at h₁
  rw [latticeOp_point, point_self, map_neg, h.op_op] at h₁
  simp only [LatticeSymmetry.fourierCoefficient] at h₁
  have hone : ∀ χ : (product d φ c τ).Torus, χ 1 = 1 := fun χ =>
    MonoidHom.map_one (χ : _ →* Circle)
  simp only [inv_one, LatticeSymmetry.momentumAct_one, hone, Circle.coe_one] at h₁
  have hc : Continuous fun k : Fin d → ℝ =>
      U (BrillouinTorus.ofAngles (product d φ c τ).basis k) (-h.op w) :=
    hU.1.comp ((continuous_ofAngles _).prodMk continuous_const)
  replace h₁ : -w = ∫ k in Set.Icc (0 : Fin d → ℝ) 1,
      U (BrillouinTorus.ofAngles (product d φ c τ).basis k) (-h.op w) :=
    h₁.trans (by congr 1; funext k; exact (one_smul ℂ _).trans (congrArg (U _) (one_smul ℂ _)))
  have hint : IntegrableOn (fun k : Fin d → ℝ =>
      U (BrillouinTorus.ofAngles (product d φ c τ).basis k) (-h.op w)) (Set.Icc 0 1) :=
    hc.continuousOn.integrableOn_compact isCompact_Icc
  have h₂ : (⟪w, -w⟫_ℂ).re = ∫ k in Set.Icc (0 : Fin d → ℝ) 1,
      (⟪w, U (BrillouinTorus.ofAngles (product d φ c τ).basis k) (-h.op w)⟫_ℂ).re := by
    rw [h₁, ← integral_inner hint w]
    exact (integral_re (hint.const_inner (𝕜 := ℂ) w)).symm
  rw [inner_neg_right, hw] at h₂
  have h₃ := setIntegral_nonneg (μ := volume) (measurableSet_Icc (a := (0 : Fin d → ℝ)) (b := 1))
    fun k _ => (hpos (BrillouinTorus.ofAngles (product d φ c τ).basis k)).le
  rw [← h₂] at h₃
  norm_num at h₃

end Constant

/-- **A Bloch frame is continuous**: it turns continuous sections of the bundle into continuous
fields of bands, so a momentum space bundle carries the topology of the bands. -/
theorem blochFrame_continuous : ∀ {d : ℕ} {σ : LatticeSymmetry d} (S : LatticeSystem σ)
    (E : TwistedBundle σ.twist)
    (ψ : ∀ χ : σ.twist.space, E.bundle.E χ →ₗ[ℂ] EuclideanSpace ℂ (Fin S.rank)),
    S.IsBlochFrame E ψ → Continuous fun p : Bundle.TotalSpace ℂ E.bundle.E =>
      ψ p.proj p.snd :=
  fun _ _ _ h => continuous_snd.comp h.2.1.continuous

/-! ### Examples -/

section Examples

open TwistedSanity (splitExtension signAut)

/-- A phase times the action of the group element. -/
def splitHom {A : Type} [Group A] {φ : A →* ℤˣ} {m : ℕ}
    (u : A →* (EuclideanSpace ℂ (Fin m) →L[ℝ] EuclideanSpace ℂ (Fin m)))
    (hs : ∀ a (z : ℂ) v, u a (z • v) = signConj (φ a) z • u a v) :
    Circle ⋊[signAut φ] A →* (EuclideanSpace ℂ (Fin m) →L[ℝ] EuclideanSpace ℂ (Fin m)) where
  toFun e := (e.left : ℂ) • u e.right
  map_one' := by
    rw [SemidirectProduct.one_right, map_one, SemidirectProduct.one_left, Circle.coe_one,
      one_smul]
  map_mul' e e' := by
    refine ContinuousLinearMap.ext fun v => ?_
    show ((e * e').left : ℂ) • u (e * e').right v =
      (e.left : ℂ) • u e.right ((e'.left : ℂ) • u e'.right v)
    rw [hs, smul_smul, SemidirectProduct.mul_right, map_mul, SemidirectProduct.mul_left,
      Circle.coe_mul]
    refine congrArg (· • _) (congrArg _ ?_)
    show ((signAct (φ e.right) e'.left : Circle) : ℂ) = _
    rcases Int.units_eq_one_or (φ e.right) with h | h <;>
      simp [h, signAct, signConj, ← Circle.coe_inv_eq_conj]

theorem splitHom_apply {A : Type} [Group A] {φ : A →* ℤˣ} {m : ℕ}
    (u : A →* (EuclideanSpace ℂ (Fin m) →L[ℝ] EuclideanSpace ℂ (Fin m)))
    (hs : ∀ a (z : ℂ) v, u a (z • v) = signConj (φ a) z • u a v)
    (e : Circle ⋊[signAut φ] A) (v : EuclideanSpace ℂ (Fin m)) :
    splitHom u hs e v = (e.left : ℂ) • u e.right v := rfl

theorem splitHom_inner {A : Type} [Group A] {φ : A →* ℤˣ} {m : ℕ}
    (u : A →* (EuclideanSpace ℂ (Fin m) →L[ℝ] EuclideanSpace ℂ (Fin m)))
    (hs : ∀ a (z : ℂ) v, u a (z • v) = signConj (φ a) z • u a v)
    (hi : ∀ a v w, ⟪u a v, u a w⟫_ℂ = signConj (φ a) ⟪v, w⟫_ℂ)
    (e : Circle ⋊[signAut φ] A) (v w : EuclideanSpace ℂ (Fin m)) :
    ⟪splitHom u hs e v, splitHom u hs e w⟫_ℂ = signConj (φ e.right) ⟪v, w⟫_ℂ := by
  rw [splitHom_apply, splitHom_apply, inner_smul_left, inner_smul_right, hi, ← mul_assoc,
    ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul]

theorem splitHom_smul {A : Type} [Group A] {φ : A →* ℤˣ} {m : ℕ}
    (u : A →* (EuclideanSpace ℂ (Fin m) →L[ℝ] EuclideanSpace ℂ (Fin m)))
    (hs : ∀ a (z : ℂ) v, u a (z • v) = signConj (φ a) z • u a v)
    (e : Circle ⋊[signAut φ] A) (a : ℂ) (v : EuclideanSpace ℂ (Fin m)) :
    splitHom u hs e (a • v) = signConj (φ e.right) a • splitHom u hs e v := by
  rw [splitHom_apply, splitHom_apply, hs, smul_comm]

/-- A site representation of a split extension. -/
def splitSite {A : Type} [Group A] {φ : A →* ℤˣ} {m : ℕ}
    (u : A →* (EuclideanSpace ℂ (Fin m) →L[ℝ] EuclideanSpace ℂ (Fin m)))
    (hs : ∀ a (z : ℂ) v, u a (z • v) = signConj (φ a) z • u a v)
    (hi : ∀ a v w, ⟪u a v, u a w⟫_ℂ = signConj (φ a) ⟪v, w⟫_ℂ) :
    SiteRep (splitExtension φ) m where
  hom := splitHom u hs
  hom_inl z v := by
    show (z : ℂ) • u 1 v = (z : ℂ) • v
    rw [map_one]
    rfl
  hom_inner := splitHom_inner u hs hi
  hom_smul := splitHom_smul u hs

/-- The homomorphism of the signs given by an involution. -/
def signHom {M : Type} [Monoid M] (t : M) (ht : t * t = 1) : ℤˣ →* M where
  toFun s := if s = 1 then 1 else t
  map_one' := if_pos rfl
  map_mul' a b := by
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
      simp [ht]

/-- A group acting trivially and linearly on every site. -/
def trivialSite {A : Type} [Group A] (φ : A →* ℤˣ) (hφ : ∀ a, φ a = 1) (m : ℕ) :
    SiteRep (splitExtension φ) m :=
  splitSite 1 (fun a z v => by simp [hφ, signConj]) fun a v w => by simp [hφ, signConj]

/-- No bands. -/
def noSite {A : Type} [Group A] {φ : A →* ℤˣ} : SiteRep (splitExtension φ) 0 :=
  splitSite 1 (fun _ _ _ => Subsingleton.elim _ _) fun a v w => by
    rw [Subsingleton.elim v 0, Subsingleton.elim w 0]
    simp

/-- The identity as a site involution, for a symmetry with `c = 1`. -/
def idFlat {A : Type} [Group A] [Finite A] {φ c : A →* ℤˣ} {τ : TwistedExtension φ} {m : ℕ}
    (ρ : SiteRep τ m) (hc : ∀ a, c a = 1) : SiteFlat c ρ where
  op := ContinuousLinearMap.id ℂ _
  op_op _ := rfl
  symm _ _ := rfl
  hom_op e v := by simp [hc]

/-- The symmetry of class A: translations only. -/
abbrev classA (d : ℕ) : LatticeSymmetry d :=
  product d (1 : PUnit.{1} →* ℤˣ) 1 (splitExtension 1)

/-- One band of class A. -/
abbrev bandA : SiteRep (splitExtension (1 : PUnit.{1} →* ℤˣ)) 1 := trivialSite 1 (fun _ => rfl) 1

/-- The empty band, filled. -/
abbrev emptyBand : SiteFlat (1 : PUnit.{1} →* ℤˣ) bandA := idFlat bandA fun _ => rfl

/-- Occupied against empty. -/
def levelPair (d : ℕ) : InsulatorPair (classA d) := flatPair emptyBand.neg emptyBand

/-- A single band of class A. -/
def oneBand (d : ℕ) : GappedSystem (classA d) := flatSystem emptyBand

/-- Coordinatewise conjugation. -/
def conjVec (m : ℕ) : EuclideanSpace ℂ (Fin m) →L[ℝ] EuclideanSpace ℂ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun i => conj (v i)
      map_add' := fun v w => by ext i; simp
      map_smul' := fun a v => by ext i; simp }

theorem conjVec_conjVec (m : ℕ) (v : EuclideanSpace ℂ (Fin m)) :
    conjVec m (conjVec m v) = v := by
  ext i
  simp [conjVec]

/-- Time reversal acting on every site by conjugation: class AI. -/
def realSite (m : ℕ) : SiteRep (splitExtension (MonoidHom.id ℤˣ)) m :=
  splitSite (signHom (conjVec m) (ContinuousLinearMap.ext fun v => conjVec_conjVec m v))
    (fun a z v => by
      rcases Int.units_eq_one_or a with rfl | rfl
      · simp [signConj]
      · ext i
        simp [signHom, signConj, conjVec])
    fun a v w => by
      rcases Int.units_eq_one_or a with rfl | rfl
      · simp [signConj]
      · simp [signHom, signConj, conjVec, PiLp.inner_apply, map_sum]

/-- The band of class AI with time reversal. -/
def realBand (d : ℕ) : GappedSystem (product d (MonoidHom.id ℤˣ) 1 (splitExtension _)) :=
  flatSystem (idFlat (realSite 1) fun _ => rfl)

/-- An element over time reversal reverses momentum. -/
theorem realBand_momentum (d : ℕ) (k : Fin d → ℝ) :
    (product d (MonoidHom.id ℤˣ) 1 (splitExtension _)).momentumAct (1, -1)
        (BrillouinTorus.ofAngles (product d (MonoidHom.id ℤˣ) 1 (splitExtension _)).basis k) =
      BrillouinTorus.ofAngles (product d (MonoidHom.id ℤˣ) 1 (splitExtension _)).basis (-k) :=
  product_momentumAct_antiunitary _ rfl k

/-- A chiral symmetry that acts trivially admits no Hamiltonian. -/
theorem chiral_trivial_no_hamiltonian (d : ℕ) {m : ℕ} (hm : m ≠ 0)
    (H : (free (d := d) (MonoidHom.id ℤˣ)
      (trivialSite (1 : ℤˣ →* ℤˣ) (fun _ => rfl) m)).Hamiltonian) : False := by
  classical
  let ρ := trivialSite (1 : ℤˣ →* ℤˣ) (fun _ => rfl) m
  let σ := product d (1 : ℤˣ →* ℤˣ) (MonoidHom.id ℤˣ) (splitExtension 1)
  let w : EuclideanSpace ℂ (Fin m) := EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hm⟩ 1
  let e : (splitExtension (1 : ℤˣ →* ℤˣ)).carrier :=
    (SemidirectProduct.inr (-1 : ℤˣ) : Circle ⋊[signAut (1 : ℤˣ →* ℤˣ)] ℤˣ)
  have hfix : ∀ f : σ.LatticeSpace m, shiftOp (d := d) (MonoidHom.id ℤˣ) ρ 1 e f = f := fun f =>
    lp.ext (funext fun l => by
      refine (shiftOp_apply (MonoidHom.id ℤˣ) ρ 1 e f l).trans ?_
      show ((1 : Circle) : ℂ) • ((f : _ → EuclideanSpace ℂ (Fin m)) ((1 : _)⁻¹ * l)) = _
      simp)
  have h₁ := hamiltonian_odd H ((1, e)) rfl (σ.point 1 w)
  replace h₁ : H.op (σ.point 1 w) = -H.op (σ.point 1 w) :=
    (hfix _).symm.trans (h₁.trans (congrArg (fun f => -H.op f) (hfix _)))
  have h₂ : H.op (σ.point 1 w) = 0 := by
    refine (smul_eq_zero.1 (?_ : (2 : ℂ) • H.op (σ.point 1 w) = 0)).resolve_left two_ne_zero
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.1 h₁
  have h₃ : w = 0 := (point_self σ 1 w).symm.trans
    (congrArg (fun f : σ.LatticeSpace m => (f : _ → EuclideanSpace ℂ (Fin m)) 1)
      (hamiltonian_no_zero_mode H _ h₂))
  simpa [w] using congrFun (congrArg WithLp.ofLp h₃) ⟨0, Nat.pos_of_ne_zero hm⟩

/-- The swap of two coordinates. -/
def swapTwo : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[v 1, v 0]
      map_add' := fun v w => by ext i; fin_cases i <;> simp
      map_smul' := fun a v => by ext i; fin_cases i <;> simp }

/-- A chiral symmetry exchanging the two sublattices. -/
def sublatticeSite : SiteRep (splitExtension (1 : ℤˣ →* ℤˣ)) 2 :=
  splitSite (signHom (swapTwo.restrictScalars ℝ) (ContinuousLinearMap.ext fun v => by
      ext i
      fin_cases i <;> simp [swapTwo]))
    (fun a z v => by
      rcases Int.units_eq_one_or a with rfl | rfl <;> simp [signHom, signConj])
    fun a v w => by
      rcases Int.units_eq_one_or a with rfl | rfl
      · simp [signConj]
      · simp [signHom, signConj, swapTwo, PiLp.inner_apply, Fin.sum_univ_two, add_comm]

/-- Opposite signs on two levels. -/
def diagTwo : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[v 0, -v 1]
      map_add' := fun v w => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun a v => by ext i; fin_cases i <;> simp }

/-- The staggered potential, a Hamiltonian of class AIII. -/
def staggered : SiteFlat (MonoidHom.id ℤˣ) sublatticeSite where
  op := diagTwo
  op_op v := by ext i; fin_cases i <;> simp [diagTwo]
  symm v w := by simp [diagTwo, PiLp.inner_apply, Fin.sum_univ_two]
  hom_op := fun (e : Circle ⋊[signAut (1 : ℤˣ →* ℤˣ)] ℤˣ) v => by
    show (e.left : ℂ) • signHom (swapTwo.restrictScalars ℝ) _ e.right !₂[v 0, -v 1] =
      ((e.right : ℤ) : ℂ) • !₂[((e.left : ℂ) • signHom (swapTwo.restrictScalars ℝ) _ e.right v) 0,
        -((e.left : ℂ) • signHom (swapTwo.restrictScalars ℝ) _ e.right v) 1]
    rcases Int.units_eq_one_or e.right with h | h <;> ext i <;> fin_cases i <;>
      simp [h, signHom, swapTwo]

/-- A gapped system of class AIII. -/
def chiralBand (d : ℕ) :
    GappedSystem (product d (1 : ℤˣ →* ℤˣ) (MonoidHom.id ℤˣ) (splitExtension 1)) :=
  flatSystem staggered

/-- The system with no states, in one ambient band. -/
def zeroSystem {d : ℕ} (σ : LatticeSymmetry d) : LatticeSystem σ where
  space := EuclideanSpace ℂ (Fin 0)
  rep := 1
  rep_inl z v := Subsingleton.elim _ _
  rep_inner e v w := by
    rw [Subsingleton.elim v 0]
    simp
  rank := 1
  proj := ContinuousMap.const _ 0
  proj_isProjection _ := ⟨ContinuousLinearMap.zero_comp _, fun v w => by simp⟩
  projOp := 0
  projOp_symbol := ⟨continuous_const, fun n v l => by simp [LatticeSymmetry.fourierCoefficient],
    ContinuousLinearMap.continuous _, map_add _, fun z f => by simp, fun _ _ _ => by simp,
    fun _ _ _ => by simp⟩
  frame :=
    { toLinearMap := 0
      norm_map' := fun v => by rw [Subsingleton.elim v 0]; simp }
  frame_range f := ⟨fun ⟨v, hv⟩ => by rw [← hv]; rfl, fun hf => ⟨0, by rw [← hf]; rfl⟩⟩
  frame_translation n l v := rfl
  rep_symbol e := ⟨fun _ _ => 0, continuous_const, fun n v l => by
      simp [LatticeSymmetry.fourierCoefficient],
    continuous_const, fun _ _ => by simp, fun _ _ => by simp, fun _ _ _ => by simp,
    fun _ _ _ => by simp⟩

/-- The empty bundle is trivial. -/
theorem zeroSystem_isFree {d : ℕ} (σ : LatticeSymmetry d) : (zeroSystem σ).IsFree :=
  ⟨0, ContinuousMap.const _ 0, fun χ => ⟨fun v w => by
      rw [Subsingleton.elim v 0, Subsingleton.elim w 0]; simp, by
    ext v
    exact ⟨fun ⟨_, h⟩ => ⟨0, h⟩, fun ⟨_, h⟩ => ⟨0, h⟩⟩⟩⟩

/-- The phase by which a lift of class A acts at a momentum: that of the translation times that
of the circle. -/
def phaseA {d : ℕ} (e : (classA d).twist.extension.carrier) : C((classA d).twist.space, ℂ) :=
  ⟨fun χ => ((classA d).twist.scalar (⟨(e.1, 1), rfl⟩ : (classA d).translations) χ : ℂ) *
      (e.2.left : ℂ),
    (continuous_subtype_val.comp ((classA d).twist.scalar _).continuous).mul continuous_const⟩

/-- A field of projections as a band of class A. -/
def bandOfA {d n : ℕ} (P : C((classA d).twist.space, Matrix (Fin n) (Fin n) ℂ))
    (hP : ∀ χ, (P χ).IsHermitian) (hP₂ : ∀ χ, P χ * P χ = P χ) :
    BandFrame (classA d).twist (Fin n) :=
  have hact : ∀ (e : (classA d).twist.extension.carrier) (χ : (classA d).twist.space),
      (classA d).twist.liftAct e χ = χ := fun e χ =>
    DFunLike.ext (F := (classA d).Torus) _ _ fun m =>
      (product_momentumAct _ χ m).trans (by rw [MonoidHom.one_apply]; exact zpow_one _)
  have hflag : ∀ e, (classA d).twist.antiFlag e = false := fun e => by
    show decide ((1 : ℤˣ) = -1) = false
    decide
  have hU : ∀ (e : (classA d).twist.extension.carrier) (χ : (classA d).twist.space),
      star (phaseA e χ) * phaseA e χ = 1 := fun e χ => by
    show star (((_ : Circle) : ℂ) * ((_ : Circle) : ℂ)) *
      (((_ : Circle) : ℂ) * ((_ : Circle) : ℂ)) = 1
    rw [← Circle.coe_mul, Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul,
      inv_mul_cancel, Circle.coe_one]
  { P := P
    U := fun e => ⟨fun χ => phaseA e χ • P χ, (phaseA e).continuous.smul P.continuous⟩
    herm := hP
    idem := hP₂
    proj_mul := fun e χ => by
      show P ((classA d).twist.liftAct e χ) * (phaseA e χ • P χ) = phaseA e χ • P χ
      rw [hact, Matrix.mul_smul, hP₂]
    mul_proj := fun e χ => by
      show (phaseA e χ • P χ) * FreeFermion.cj _ (P χ) = phaseA e χ • P χ
      rw [hflag, FreeFermion.cj_false, Matrix.smul_mul, hP₂]
    isometry := fun e χ => by
      show (phaseA e χ • P χ).conjTranspose * (phaseA e χ • P χ) = FreeFermion.cj _ (P χ)
      rw [hflag, FreeFermion.cj_false, Matrix.conjTranspose_smul, (hP χ).eq, Matrix.smul_mul,
        Matrix.mul_smul, hP₂, smul_smul, hU, one_smul]
    mul := fun e e' χ => by
      show phaseA (e * e') χ • P χ = (phaseA e ((classA d).twist.liftAct e' χ) •
        P ((classA d).twist.liftAct e' χ)) * FreeFermion.cj _ (phaseA e' χ • P χ)
      rw [hact, hflag, FreeFermion.cj_false, Matrix.smul_mul, Matrix.mul_smul, hP₂, smul_smul]
      congr 1
      show ((classA d).twist.scalar (⟨(e.1 * e'.1, 1), rfl⟩ : (classA d).translations) χ : ℂ) *
          ((e.2.left * signAct 1 e'.2.left : Circle) : ℂ) = _
      rw [show (classA d).twist.scalar (⟨(e.1 * e'.1, 1), rfl⟩ : (classA d).translations) χ =
          (classA d).twist.scalar (⟨(e.1, 1), rfl⟩ : (classA d).translations) χ *
            (classA d).twist.scalar (⟨(e'.1, 1), rfl⟩ : (classA d).translations) χ from
        (classA d).twist.scalar_mul (⟨(e.1, 1), rfl⟩ : (classA d).translations)
          (⟨(e'.1, 1), rfl⟩ : (classA d).translations) χ,
        Circle.coe_mul, Circle.coe_mul, signAct, Units.val_one, zpow_one]
      show _ = (_ * (e.2.left : ℂ)) * (_ * (e'.2.left : ℂ))
      ring
    inl := fun z χ => by
      show phaseA ((classA d).twist.extension.ext.inl z) χ • P χ = (z : ℂ) • P χ
      congr 1
      show ((classA d).twist.scalar (1 : (classA d).translations) χ : ℂ) * (z : ℂ) = (z : ℂ)
      rw [show (classA d).twist.scalar (1 : (classA d).translations) χ = 1 from
        MonoidHom.map_one (χ : (classA d).translations →* Circle), Circle.coe_one, one_mul]
    lift := fun k χ => by
      show phaseA ((classA d).twist.lift k) χ • P χ = ((classA d).twist.scalar k χ : ℂ) • P χ
      congr 1
      show ((classA d).twist.scalar (⟨(k.1.1, 1), rfl⟩ : (classA d).translations) χ : ℂ) *
        ((1 : Circle) : ℂ) = _
      rw [Circle.coe_one, mul_one]
      exact congrArg (fun j => ((classA d).twist.scalar j χ : ℂ))
        (Subtype.ext (Prod.ext rfl k.2.symm)) }

/-- A line that turns with the momentum of a chain, as a projection. -/
def turningLine : C((classA 1).Torus, Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨fun χ => !![2⁻¹, 2⁻¹ * (starRingEnd ℂ) (χ ((classA 1).basisVector 0) : ℂ);
      2⁻¹ * (χ ((classA 1).basisVector 0) : ℂ), 2⁻¹],
    continuous_matrix fun i j => by
      have h : Continuous fun χ : (classA 1).Torus => (χ ((classA 1).basisVector 0) : ℂ) :=
        continuous_subtype_val.comp (BrillouinTorus.continuous_value _)
      fin_cases i <;> fin_cases j <;> simp <;> fun_prop⟩

/-- The turning projection is Hermitian. -/
theorem turningLine_isHermitian (χ : (classA 1).Torus) : (turningLine χ).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by fin_cases i <;> fin_cases j <;> simp [turningLine]

/-- The turning projection is a projection. -/
theorem turningLine_mul_self (χ : (classA 1).Torus) :
    turningLine χ * turningLine χ = turningLine χ := by
  have hz : (χ ((classA 1).basisVector 0) : ℂ) *
      (starRingEnd ℂ) (χ ((classA 1).basisVector 0) : ℂ) = 1 := by
    rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turningLine, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination 4⁻¹ * hz
  · ring
  · ring
  · linear_combination 4⁻¹ * hz

/-- A projection that varies with the momentum can be onto a trivial line, with a gapped
Hamiltonian. -/
theorem exists_free_hamiltonian_nonconstant : ∃ (d : ℕ) (σ : LatticeSymmetry d)
    (S : LatticeSystem σ), S.IsFree ∧ ∃ _ : S.Hamiltonian, ∃ χ χ', S.proj χ ≠ S.proj χ' := by
  let B := bandOfA turningLine turningLine_isHermitian turningLine_mul_self
  let r : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  have hr : r * r = 2⁻¹ := by
    simp only [r, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    norm_num
  let u : (classA 1).Torus → EuclideanSpace ℂ (Fin 2) := fun χ =>
    WithLp.toLp 2 ![r, r * (χ ((classA 1).basisVector 0) : ℂ)]
  have hu : Continuous u := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    have h : Continuous fun χ : (classA 1).Torus => (χ ((classA 1).basisVector 0) : ℂ) :=
      continuous_subtype_val.comp (BrillouinTorus.continuous_value _)
    fin_cases i <;> simp <;> fun_prop
  let ψ : C((classA 1).Torus, EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    ⟨fun χ => (EuclideanSpace.proj (0 : Fin 1)).smulRight (u χ),
      (ContinuousLinearMap.smulRightL ℂ _ _ (EuclideanSpace.proj (0 : Fin 1))).continuous.comp hu⟩
  have hψ : ∀ χ v, ψ χ v = v 0 • u χ := fun χ v => rfl
  have hz : ∀ χ : (classA 1).Torus, (χ ((classA 1).basisVector 0) : ℂ) *
      (starRingEnd ℂ) (χ ((classA 1).basisVector 0) : ℂ) = 1 := fun χ => by
    rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  have hr' : (starRingEnd ℂ) r = r := Complex.conj_ofReal _
  have key : ∀ χ, (∀ v w, ⟪ψ χ v, ψ χ w⟫_ℂ = ⟪v, w⟫_ℂ) ∧
      Set.range (ψ χ) = Set.range (B.projMap χ) := fun χ => by
    refine ⟨fun v w => ?_, ?_⟩
    · rw [hψ, hψ]
      simp [u, PiLp.inner_apply, Fin.sum_univ_two, hr']
      linear_combination (w 0 * (starRingEnd ℂ) (v 0)) * (r * r * hz χ + 2 * hr)
    · ext y
      constructor
      · rintro ⟨v, rfl⟩
        refine ⟨ψ χ v, ?_⟩
        show WithLp.toLp 2 (Matrix.mulVec (turningLine χ) (v 0 • u χ).ofLp) = v 0 • u χ
        ext i
        fin_cases i <;> simp [u, turningLine, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · linear_combination (2⁻¹ * r * v 0) * hz χ
        · ring
      · rintro ⟨v, rfl⟩
        refine ⟨EuclideanSpace.single 0 (r * (v 0) + r *
          (starRingEnd ℂ) (χ ((classA 1).basisVector 0) : ℂ) * v 1), ?_⟩
        show ψ χ _ = WithLp.toLp 2 (Matrix.mulVec (turningLine χ) v.ofLp)
        rw [hψ]
        ext i
        fin_cases i <;> simp [u, turningLine, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · linear_combination
            (v 0 + (starRingEnd ℂ) (χ ((classA 1).basisVector 0) : ℂ) * v 1) * hr
        · linear_combination ((χ ((classA 1).basisVector 0) : ℂ) * v 0 + v 1) * hr +
            r * r * v 1 * hz χ
  have hh : B.IsGapped fun χ => B.P χ :=
    { odd := ⟨B.P.continuous, B.idem, B.idem, fun e χ => by
        rw [B.mul_proj, B.proj_mul, show (classA 1).twist.parity e = 1 from rfl,
          FreeFermion.sgn, Units.val_one, Int.cast_one, one_smul]⟩
      herm := B.herm
      unit := fun χ => by simp }
  refine ⟨1, classA 1, B.latticeSystem, ⟨1, ψ, key⟩,
    (BandFrame.crystallineSystem hh).hamiltonian, ?_⟩
  · let χ₀ : (classA 1).Torus := BrillouinTorus.ofAngles (classA 1).basis 0
    let χ₁ : (classA 1).Torus := BrillouinTorus.ofAngles (classA 1).basis fun _ => 2⁻¹
    refine ⟨χ₀, χ₁, fun h => ?_⟩
    have h₁ := congrArg (fun f : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) =>
      (f (EuclideanSpace.single 0 1)) 1) (show B.projMap χ₀ = B.projMap χ₁ from h)
    have e₀ : (χ₀ ((classA 1).basisVector 0) : ℂ) = 1 := by
      simp [χ₀, BrillouinTorus.ofAngles, LatticeSymmetry.basisVector]
      rfl
    have e₁ : (χ₁ ((classA 1).basisVector 0) : ℂ) = -1 := by
      show ((Circle.exp (2 * Real.pi * ∑ j : Fin 1, (2⁻¹ : ℝ) *
        ((((classA 1).basis.symm ((classA 1).basisVector 0)).toAdd j : ℤ) : ℝ)) : Circle) : ℂ) = -1
      simp [LatticeSymmetry.basisVector, Circle.coe_exp]
      rw [show (2 : ℂ) * Real.pi * 2⁻¹ * Complex.I = Real.pi * Complex.I by ring,
        Complex.exp_pi_mul_I]
    change (Matrix.mulVec (turningLine χ₀) (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)).ofLp) 1 =
      (Matrix.mulVec (turningLine χ₁) (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)).ofLp) 1 at h₁
    simp [turningLine, Matrix.mulVec, dotProduct] at h₁
    rw [e₀, e₁] at h₁
    norm_num at h₁

/-- **Free is more than standard**: a projection that varies with the momentum can be onto a
trivial line. -/
theorem exists_free_nonconstant : ∃ (d : ℕ) (σ : LatticeSymmetry d) (S : LatticeSystem σ),
    S.IsFree ∧ ∃ χ χ', S.proj χ ≠ S.proj χ' :=
  let ⟨d, σ, S, hS, _, h⟩ := exists_free_hamiltonian_nonconstant
  ⟨d, σ, S, hS, h⟩

/-- The turning line as a gapped system, its Hamiltonian the identity on the line. -/
def turningBand : GappedSystem (classA 1) :=
  let B := bandOfA turningLine turningLine_isHermitian turningLine_mul_self
  BandFrame.crystallineSystem (B := B) (h := fun χ => B.P χ)
    { odd := ⟨B.P.continuous, B.idem, B.idem, fun e χ => by
        rw [B.mul_proj, B.proj_mul, show (classA 1).twist.parity e = 1 from rfl,
          FreeFermion.sgn, Units.val_one, Int.cast_one, one_smul]⟩
      herm := B.herm
      unit := fun χ => by simp }

/-- **The fibre over a momentum is read by the symbol at that momentum, not at the opposite one**:
on the turning band the symbol of the Hamiltonian at `-k` kills the fibre over `k = 1/4`, and the
band has a Bloch transform, whose gradation is strictly positive against the symbol at `k`. -/
theorem exists_blochTransform_momentum_sign : ∃ (d : ℕ) (σ : LatticeSymmetry d)
    (P : GappedSystem σ) (k : Fin d → ℝ),
    (∃ v, P.system.proj (BrillouinTorus.ofAngles σ.basis k) v ≠ 0) ∧
    (∀ U, σ.HasBlochSymbol 1 (P.system.inFrame P.hamiltonian.op) U → ∀ v,
      U (BrillouinTorus.ofAngles σ.basis (-k))
        (P.system.proj (BrillouinTorus.ofAngles σ.basis k) v) = 0) ∧
    ∃ T, P.IsBlochTransform T := by
  refine ⟨1, classA 1, turningBand, fun _ => 4⁻¹, ?_, fun U hU v => ?_,
    ⟨_, turningBand.isBlochTransform_bandGraded⟩⟩
  all_goals
    have hz : ((BrillouinTorus.ofAngles (classA 1).basis (fun _ : Fin 1 => (4⁻¹ : ℝ))
        ((classA 1).basisVector 0) : Circle) : ℂ) = Complex.I := by
      show ((Circle.exp (2 * Real.pi * ∑ j : Fin 1, (4⁻¹ : ℝ) *
        ((((classA 1).basis.symm ((classA 1).basisVector 0)).toAdd j : ℤ) : ℝ)) : Circle) : ℂ) = _
      simp [LatticeSymmetry.basisVector, Circle.coe_exp]
      rw [show (2 : ℂ) * Real.pi * 4⁻¹ * Complex.I = Real.pi / 2 * Complex.I by ring,
        Complex.exp_pi_div_two_mul_I]
  · refine ⟨(EuclideanSpace.single (0 : Fin 2) (1 : ℂ) : EuclideanSpace ℂ (Fin 2)), fun h => ?_⟩
    have h₁ := congrArg (fun w : EuclideanSpace ℂ (Fin 2) => w 0) h
    change (Matrix.mulVec (turningLine _) (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)).ofLp) 0 = 0
      at h₁
    simp [turningLine, Matrix.mulVec, dotProduct] at h₁
  · have hw : ((BrillouinTorus.ofAngles (classA 1).basis (-fun _ : Fin 1 => (4⁻¹ : ℝ))
        ((classA 1).basisVector 0) : Circle) : ℂ) = -Complex.I := by
      show ((Circle.exp (2 * Real.pi * ∑ j : Fin 1, (-(4⁻¹ : ℝ)) *
        ((((classA 1).basis.symm ((classA 1).basisVector 0)).toAdd j : ℤ) : ℝ)) : Circle) : ℂ) = _
      simp [LatticeSymmetry.basisVector, Circle.coe_exp]
      rw [show (2 : ℂ) * Real.pi * 4⁻¹ * Complex.I = Real.pi / 2 * Complex.I by ring,
        Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    rw [turningBand.hamiltonian.symbol_op_eq hU]
    show WithLp.toLp 2 (Matrix.mulVec (turningBand.hamiltonian.field _)
      (WithLp.toLp 2 (Matrix.mulVec (turningLine _) v.ofLp)).ofLp) = _
    rw [show turningBand.hamiltonian.field _ = turningLine _ from
      BandFrame.field_hamiltonianOf _ _ _]
    show WithLp.toLp 2 (Matrix.mulVec (turningLine _) (Matrix.mulVec (turningLine _) v.ofLp)) = _
    have e : turningLine (BrillouinTorus.ofAngles (classA 1).basis (-fun _ : Fin 1 => (4⁻¹ : ℝ))) *
        turningLine (BrillouinTorus.ofAngles (classA 1).basis fun _ : Fin 1 => (4⁻¹ : ℝ)) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [turningLine, Matrix.mul_apply, Fin.sum_univ_two, hz, hw] <;> ring_nf <;>
          simp [Complex.I_sq]
    exact ((congrArg (WithLp.toLp 2) (Matrix.mulVec_mulVec (v.ofLp : Fin 2 → ℂ) _ _)).trans
      (congrArg (fun A => WithLp.toLp 2 (Matrix.mulVec A (v.ofLp : Fin 2 → ℂ))) e)).trans
        (congrArg (WithLp.toLp 2) (Matrix.zero_mulVec _))

/-- A field of projections of Chern number one on the torus of class A in two dimensions. -/
def chernField : C((classA 2).Torus, Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨fun χ => ChernBand.proj (χ ((classA 2).basisVector 0), χ ((classA 2).basisVector 1)),
    ChernBand.continuous_proj.comp ((BrillouinTorus.continuous_value _).prodMk
      (BrillouinTorus.continuous_value _))⟩

/-- **A gapped system need not be free**: here the band of a Chern insulator. -/
theorem exists_gapped_not_free :
    ∃ (d : ℕ) (σ : LatticeSymmetry d) (P : GappedSystem σ), ¬ P.system.IsFree := by
  let B := bandOfA chernField (fun _ => ChernBand.proj_herm _) fun _ => ChernBand.proj_idem _
  have hh : B.IsGapped fun χ => B.P χ :=
    { odd := ⟨B.P.continuous, B.idem, B.idem, fun e χ => by
        rw [B.mul_proj, B.proj_mul, show (classA 2).twist.parity e = 1 from rfl,
          FreeFermion.sgn, Units.val_one, Int.cast_one, one_smul]⟩
      herm := B.herm
      unit := fun χ => by simp }
  refine ⟨2, classA 2, BandFrame.crystallineSystem hh, fun hfree => ?_⟩
  obtain ⟨N, ⟨T⟩⟩ := hfree.exists_trivialisation
  let pt : Circle × Circle → (classA 2).Torus := fun p => (classA 2).torusEquiv
    ![(AddCircle.homeomorphCircle one_ne_zero).symm p.1,
      (AddCircle.homeomorphCircle one_ne_zero).symm p.2]
  have hpt : Continuous pt := (classA 2).torusEquiv.continuous.comp (continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop)
  have hval : ∀ p, chernField (pt p) = ChernBand.proj p := fun p => by
    show ChernBand.proj ((classA 2).ofPoint _ _, (classA 2).ofPoint _ _) = _
    rw [(classA 2).ofPoint_basisVector, (classA 2).ofPoint_basisVector]
    simp [← AddCircle.homeomorphCircle_apply]
  exact ChernBand.not_exists_isometry (fun p => T.W (pt p)) (T.W.continuous.comp hpt)
    (fun p => T.left _) fun p => (T.right _).trans ((B.latticeSystem_projMatrix _).trans (hval p))

/-- **The pairs of Hamiltonians live on free systems**: the system of a Chern insulator belongs to
no pair, although it has a gapped Hamiltonian, which could be taken twice. -/
theorem exists_system_without_pair :
    ∃ (d : ℕ) (σ : LatticeSymmetry d) (P : GappedSystem σ),
      ∀ Q : InsulatorPair σ, Q.system ≠ P.system := by
  obtain ⟨d, σ, P, h⟩ := exists_gapped_not_free
  exact ⟨d, σ, P, fun Q hQ => h (hQ ▸ Q.isFree)⟩

/-- An operator with unbounded matrix coefficients. -/
def weightedOp (f : (classA 1).LatticeSpace 1) : (classA 1).LatticeSpace 1 :=
  (classA 1).point 1 (EuclideanSpace.single 0
    ((∑' l : (classA 1).translations,
      ((coord (classA 1).basis l 0 : ℤ) : ℝ) *
        ‖(f : _ → EuclideanSpace ℂ (Fin 1)) l‖ : ℝ) : ℂ))

/-- An operator with unbounded coefficients has no continuous symbol. -/
theorem weightedOp_no_symbol : ¬ ∃ U, (classA 1).HasBlochSymbol 1 weightedOp U := by
  classical
  rintro ⟨U, hU⟩
  obtain ⟨C, hC⟩ := symbol_bounded (classA 1) hU
  obtain ⟨N, hN⟩ := exists_nat_gt C
  have h := hC ((classA 1).basis (Multiplicative.ofAdd fun _ => (N : ℤ))) 1
    (EuclideanSpace.single 0 1) (by simp)
  rw [weightedOp, point_self, PiLp.norm_single, tsum_eq_single
    ((classA 1).basis (Multiplicative.ofAdd fun _ => (N : ℤ))) ?_] at h
  · simp [point_self, coord] at h
    linarith
  · intro l hl
    rw [point_apply, if_neg hl]
    simp

variable {d : ℕ} {σ : LatticeSymmetry d}

theorem homotopic_refl (P : InsulatorPair σ) : P.Homotopic P :=
  ⟨P.system, P.isFree, fun _ => P.first, fun _ => P.second, continuous_const, continuous_const,
    rfl, rfl⟩

theorem gapped_homotopic_refl (P : GappedSystem σ) : P.Homotopic P :=
  ⟨P.system, fun _ => P.hamiltonian, continuous_const, rfl, rfl⟩

theorem mk_homotopic {P Q : InsulatorPair σ} (h : P.Homotopic Q) :
    TopologicalPhases.mk P = TopologicalPhases.mk Q := by
  have h₁ : (QuotientAddGroup.mk (FreeAbelianGroup.of P - .of Q) : TopologicalPhases σ) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2
      (AddSubgroup.subset_closure (Or.inl (Or.inl ⟨P, Q, h, rfl⟩)))
  exact sub_eq_zero.1 h₁

theorem mk_sum {P Q R : InsulatorPair σ} (h : P.IsDirectSum Q R) :
    TopologicalPhases.mk P = TopologicalPhases.mk Q + TopologicalPhases.mk R := by
  have h₁ : (QuotientAddGroup.mk (FreeAbelianGroup.of P - .of Q - .of R) : TopologicalPhases σ) =
      0 := (QuotientAddGroup.eq_zero_iff _).2
      (AddSubgroup.subset_closure (Or.inl (Or.inr ⟨P, Q, R, h, rfl⟩)))
  exact sub_eq_zero.1 ((sub_sub _ _ _).symm.trans h₁)

theorem mk_equal (P : InsulatorPair σ) (h : P.first = P.second) :
    TopologicalPhases.mk P = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure (Or.inr ⟨P, h, rfl⟩))

variable {A : Type} [Group A] [Finite A] {φ c : A →* ℤˣ} {m : ℕ}
  {ρ : SiteRep (splitExtension φ) m}

/-- No bands add nothing. -/
def emptyFlat : SiteFlat c (noSite : SiteRep (splitExtension φ) 0) where
  op := ContinuousLinearMap.id ℂ _
  op_op _ := rfl
  symm _ _ := rfl
  hom_op _ _ := Subsingleton.elim _ _

instance : Subsingleton ((product d φ c (splitExtension φ)).LatticeSpace 0) :=
  ⟨fun _ _ => lp.ext (funext fun _ => Subsingleton.elim _ _)⟩

/-- A space is its sum with the space of no bands. -/
def appendEmpty : (product d φ c (splitExtension φ)).LatticeSpace m ≃ₗᵢ[ℂ]
    WithLp 2 ((product d φ c (splitExtension φ)).LatticeSpace m ×
      (product d φ c (splitExtension φ)).LatticeSpace 0) where
  toFun f := WithLp.toLp 2 (f, 0)
  invFun p := p.fst
  map_add' f g := by rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero]
  map_smul' a f := by rw [RingHom.id_apply, ← WithLp.toLp_smul, Prod.smul_mk, smul_zero]
  left_inv _ := rfl
  right_inv p := WithLp.ofLp_injective 2 (Prod.ext rfl (Subsingleton.elim _ _))
  norm_map' f := by
    show ‖WithLp.toLp 2 (f, (0 : (product d φ c (splitExtension φ)).LatticeSpace 0))‖ = ‖f‖
    simp

theorem appendEmpty_isSumMap : (free (d := d) c ρ).IsSumMap (free c ρ) (free c noSite)
    appendEmpty := by
  have h₀ : Subsingleton (EuclideanSpace ℂ (Fin (free (d := d) c (noSite (φ := φ))).rank)) :=
    inferInstanceAs (Subsingleton (EuclideanSpace ℂ (Fin 0)))
  have h₁ : Subsingleton ((product d φ c (splitExtension φ)).LatticeSpace
      (free (d := d) c (noSite (φ := φ))).rank) :=
    ⟨fun f f' => lp.ext (funext fun _ => Subsingleton.elim _ _)⟩
  refine ⟨fun g v => ?_, ⟨fun _ => ContinuousLinearMap.id ℂ _, ?_⟩,
    ⟨fun _ _ => 0, continuous_const, fun n v l => Subsingleton.elim _ _,
      continuous_of_const fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _,
      fun _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _,
      fun _ _ _ => Subsingleton.elim _ _⟩⟩
  · exact congrArg (WithLp.toLp 2) (Prod.ext rfl (Subsingleton.elim _ _))
  · show (product d φ c (splitExtension φ)).HasBlochSymbol 1
      ((free c ρ).inFrame fun v => v) _
    rw [free_inFrame]
    exact constant_symbol _ (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _) fun _ _ => rfl

theorem flatPair_isDirectSum (h k : SiteFlat c ρ) :
    (flatPair (d := d) h k).IsDirectSum (flatPair h k) (flatPair emptyFlat emptyFlat) :=
  ⟨appendEmpty, appendEmpty_isSumMap,
    fun _ => congrArg (WithLp.toLp 2) (Prod.ext rfl (Subsingleton.elim _ _)),
    fun _ => congrArg (WithLp.toLp 2) (Prod.ext rfl (Subsingleton.elim _ _))⟩

theorem flatSystem_isDirectSum (h : SiteFlat c ρ) :
    (flatSystem (d := d) h).IsDirectSum (flatSystem h) (flatSystem emptyFlat) :=
  ⟨appendEmpty, appendEmpty_isSumMap,
    fun _ => congrArg (WithLp.toLp 2) (Prod.ext rfl (Subsingleton.elim _ _))⟩

/-- The sign of a reflection as its scalar on every site. -/
def signSite : SiteRep (splitExtension (1 : ℤˣ →* ℤˣ)) 1 :=
  splitSite (signHom (-1) (ContinuousLinearMap.ext fun v => neg_neg v))
    (fun a z v => by
      rcases Int.units_eq_one_or a with rfl | rfl <;> simp [signHom, signConj])
    fun a v w => by
      rcases Int.units_eq_one_or a with rfl | rfl <;> simp [signHom, signConj]

/-- An odd band is no sum of an even band and no bands, the two differing only as
representations of the reflection. -/
theorem signBand_not_isDirectSum :
    ¬ (flatSystem (d := d) (idFlat (c := 1) signSite fun _ => rfl)).IsDirectSum
      (flatSystem (idFlat (c := 1) (trivialSite 1 (fun _ => rfl) 1) fun _ => rfl))
      (flatSystem emptyFlat) := fun ⟨e, ⟨hrep, _⟩, _⟩ => by
  classical
  let σ := product d (1 : ℤˣ →* ℤˣ) 1 (splitExtension 1)
  let v : σ.LatticeSpace 1 := σ.point 1 (EuclideanSpace.single 0 1)
  let g : σ.extension.carrier := (1, SemidirectProduct.inr (-1))
  have h := hrep g v
  have hone : ∀ l : σ.translations, (shiftPart 1 g)⁻¹ * l = l := fun l => by
    rw [show shiftPart 1 g = 1 from rfl, inv_one, one_mul]
  have hn : (free (d := d) 1 signSite).rep g v = -v := lp.ext (funext fun l => by
    show signSite.hom (SemidirectProduct.inr (-1))
      ((v : σ.translations → EuclideanSpace ℂ (Fin 1)) ((shiftPart 1 g)⁻¹ * l)) = _
    rw [hone]
    show ((1 : Circle) : ℂ) • (-((v : σ.translations → EuclideanSpace ℂ (Fin 1)) l)) = _
    rw [Circle.coe_one, one_smul]
    rfl)
  let w : σ.LatticeSpace 1 := (e v).fst
  have h₂ : ((free (d := d) (1 : ℤˣ →* ℤˣ) (trivialSite 1 (fun _ => rfl) 1)).rep g
      (e v).fst : σ.LatticeSpace 1) = (e v).fst := lp.ext (funext fun l => by
    show (trivialSite (1 : ℤˣ →* ℤˣ) (fun _ => rfl) 1).hom (SemidirectProduct.inr (-1))
      ((w : σ.translations → EuclideanSpace ℂ (Fin 1)) ((shiftPart 1 g)⁻¹ * l)) = _
    rw [hone]
    show ((1 : Circle) : ℂ) • (w : σ.translations → EuclideanSpace ℂ (Fin 1)) l = _
    rw [Circle.coe_one, one_smul])
  have h₃ : e (-v) = -(e v) := map_neg e v
  have h₄ := congrArg WithLp.fst ((congrArg e hn).symm.trans h)
  rw [h₃, WithLp.toLp_fst] at h₄
  have h₅ : (e v).fst = 0 := by
    have : -(e v).fst = (e v).fst := (WithLp.neg_fst _).symm.trans (h₄.trans h₂)
    refine ((smul_eq_zero (R := ℂ) (r := 2)).1 ?_).resolve_left two_ne_zero
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.1 this.symm
  have h₆ : v = 0 := e.injective ((WithLp.ofLp_injective 2
    (Prod.ext h₅ (@Subsingleton.elim _ (inferInstanceAs (Subsingleton (σ.LatticeSpace 0))) _ _) :
      (e v).ofLp = 0)).trans (map_zero e).symm)
  have h₇ := congrArg (fun f : σ.LatticeSpace 1 =>
    ((f : σ.translations → EuclideanSpace ℂ (Fin 1)) 1) 0) h₆
  simp [v, LatticeSymmetry.point] at h₇

end Examples

/-! ### Invariants in dimension zero -/

section PointInvariants

variable {σ : LatticeSymmetry 0}

theorem translation_eq_one (n : σ.translations) : n = 1 :=
  σ.basis.symm.injective (Subsingleton.elim _ _)

/-- The value at the only translation. -/
def atOne (σ : LatticeSymmetry 0) (m : ℕ) : σ.LatticeSpace m →ₗ[ℂ] EuclideanSpace ℂ (Fin m) where
  toFun f := (f : σ.translations → EuclideanSpace ℂ (Fin m)) 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem atOne_injective (m : ℕ) : Function.Injective (atOne σ m) := fun f g h =>
  lp.ext (funext fun n => by rw [translation_eq_one n]; exact h)

theorem point_space (S : LatticeSystem σ) : FiniteDimensional ℂ S.space :=
  FiniteDimensional.of_injective ((atOne σ S.rank).comp S.frame.toLinearMap)
    ((atOne_injective _).comp S.frame.injective)

theorem det_real {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (f : V →L[ℂ] V) (hf : (f : V →ₗ[ℂ] V).IsSymmetric) : (f.det : ℂ).im = 0 := by
  let b := stdOrthonormalBasis ℂ V
  have hH := (LinearMap.isHermitian_toMatrix_iff b).2 hf
  have h₁ : f.det = (LinearMap.toMatrix b.toBasis b.toBasis (f : V →ₗ[ℂ] V)).det :=
    (LinearMap.det_toMatrix _ _).symm
  have h₂ := congrArg Matrix.det hH.eq
  rw [Matrix.det_conjTranspose, ← h₁] at h₂
  exact Complex.conj_eq_iff_im.1 h₂

theorem det_re_ne_zero {S : LatticeSystem σ} (H : S.Hamiltonian) : (H.op.det : ℂ).re ≠ 0 := by
  have := point_space S
  intro h
  exact (LinearMap.isUnit_det _ ((Module.End.isUnit_iff _).2
    (ContinuousLinearMap.isUnit_iff_bijective.1 H.isUnit))).ne_zero
    (Complex.ext h (det_real _ H.isSymmetric))

/-- The product of the determinants of the two Hamiltonians. -/
def pairDet (P : InsulatorPair σ) : ℝ := P.first.op.det.re * P.second.op.det.re

theorem pairDet_homotopic {P Q : InsulatorPair σ} (h : P.Homotopic Q) :
    (pairDet P < 0 ↔ pairDet Q < 0) := by
  obtain ⟨S, hS, a, b, ha, hb, rfl, rfl⟩ := h
  have := point_space S
  let f : unitInterval → ℝ := fun t => (a t).op.det.re * (b t).op.det.re
  have hf : Continuous f :=
    (Complex.continuous_re.comp (ContinuousLinearMap.continuous_det.comp ha)).mul
      (Complex.continuous_re.comp (ContinuousLinearMap.continuous_det.comp hb))
  have hne : ∀ t, f t ≠ 0 := fun t => mul_ne_zero (det_re_ne_zero _) (det_re_ne_zero _)
  show f 0 < 0 ↔ f 1 < 0
  constructor <;> intro h₀ <;> by_contra h₁ <;> push Not at h₁
  · obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hf ⟨0, h₀.le⟩ ⟨1, h₁⟩
    exact hne t ht
  · obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hf ⟨1, h₀.le⟩ ⟨0, h₁⟩
    exact hne t ht

theorem det_sum {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ F] [FiniteDimensional ℂ G]
    (e : E ≃ₗᵢ[ℂ] WithLp 2 (F × G)) (f : E →L[ℂ] E) (g : F →L[ℂ] F) (k : G →L[ℂ] G)
    (h : ∀ v, e (f v) = WithLp.toLp 2 (g (e v).fst, k (e v).snd)) :
    f.det = g.det * k.det := by
  let e' : E ≃ₗ[ℂ] F × G := e.toLinearEquiv.trans (WithLp.linearEquiv 2 ℂ (F × G))
  have h₁ : (e'.toLinearMap ∘ₗ (f : E →ₗ[ℂ] E) ∘ₗ e'.symm.toLinearMap) =
      LinearMap.prodMap (g : F →ₗ[ℂ] F) (k : G →ₗ[ℂ] G) := by
    refine LinearMap.ext fun w => ?_
    have := h (e'.symm w)
    have hw : e (e'.symm w) = WithLp.toLp 2 w := by simp [e']
    rw [hw] at this
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.prodMap_apply]
    show WithLp.ofLp (e (f (e'.symm w))) = _
    rw [this]
    rfl
  have h₂ := congrArg LinearMap.det h₁
  rw [LinearMap.det_conj, LinearMap.det_prodMap] at h₂
  exact h₂

/-- A continuous path of Hamiltonians keeps the sign of the determinant. -/
theorem det_sign_path {S : LatticeSystem σ} (a : unitInterval → S.Hamiltonian)
    (ha : Continuous fun t => (a t).op) :
    ((a 0).op.det.re < 0 ↔ (a 1).op.det.re < 0) := by
  have := point_space S
  let f : unitInterval → ℝ := fun t => (a t).op.det.re
  have hf : Continuous f := Complex.continuous_re.comp (ContinuousLinearMap.continuous_det.comp ha)
  show f 0 < 0 ↔ f 1 < 0
  constructor <;> intro h₀ <;> by_contra h₁ <;> push Not at h₁
  · obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hf ⟨0, h₀.le⟩ ⟨1, h₁⟩
    exact det_re_ne_zero (a t) ht
  · obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hf ⟨1, h₀.le⟩ ⟨0, h₁⟩
    exact det_re_ne_zero (a t) ht

/-- Homotopic pairs in dimension zero have second Hamiltonians with the same sign of determinant. -/
theorem insulator_homotopic_second_det :
    ∀ {σ : LatticeSymmetry 0} (P Q : InsulatorPair σ), P.Homotopic Q →
      (P.second.op.det.re < 0 ↔ Q.second.op.det.re < 0) := by
  rintro σ _ _ ⟨S, h, a, b, -, hb, rfl, rfl⟩
  exact det_sign_path b hb

/-- Homotopic gapped systems in dimension zero have the same sign of determinant. -/
theorem gapped_homotopic_det :
    ∀ {σ : LatticeSymmetry 0} (P Q : GappedSystem σ), P.Homotopic Q →
      (P.hamiltonian.op.det.re < 0 ↔ Q.hamiltonian.op.det.re < 0) := by
  rintro σ _ _ ⟨S, a, ha, rfl, rfl⟩
  exact det_sign_path a ha

/-- A sum of pairs with empty second bands has an empty second band. -/
theorem insulator_sum_empty :
    ∀ {d : ℕ} {σ : LatticeSymmetry d} (P Q R : InsulatorPair σ), P.IsDirectSum Q R →
      (∀ v, Q.second.op v = v) → (∀ v, R.second.op v = v) → ∀ v, P.second.op v = v := by
  rintro d σ P Q R ⟨e, -, -, h⟩ hQ hR v
  refine e.injective ((h v).trans ?_)
  rw [hQ, hR]
  rfl

/-- A sum of gapped systems with no occupied states has no occupied states. -/
theorem gapped_sum_empty :
    ∀ {d : ℕ} {σ : LatticeSymmetry d} (P Q R : GappedSystem σ), P.IsDirectSum Q R →
      (∀ v, Q.hamiltonian.op v = v) → (∀ v, R.hamiltonian.op v = v) →
        ∀ v, P.hamiltonian.op v = v := by
  rintro d σ P Q R ⟨e, -, h⟩ hQ hR v
  refine e.injective ((h v).trans ?_)
  rw [hQ, hR]
  rfl

/-- A symmetry that fixes both summands of a sum of gapped systems fixes the sum. -/
theorem gapped_sum_invariant :
    ∀ {d : ℕ} {σ : LatticeSymmetry d} (P Q R : GappedSystem σ), P.IsDirectSum Q R →
      ∀ g, (∀ v, Q.system.rep g v = v) → (∀ v, R.system.rep g v = v) →
        ∀ v, P.system.rep g v = v := by
  rintro d σ P Q R ⟨e, ⟨h, -⟩, -⟩ g hQ hR v
  refine e.injective ((h g v).trans ?_)
  rw [hQ, hR]
  rfl

/-- A symmetry that fixes both summands of a sum of pairs fixes the sum. -/
theorem insulator_sum_invariant :
    ∀ {d : ℕ} {σ : LatticeSymmetry d} (P Q R : InsulatorPair σ), P.IsDirectSum Q R →
      ∀ g, (∀ v, Q.system.rep g v = v) → (∀ v, R.system.rep g v = v) →
        ∀ v, P.system.rep g v = v := by
  rintro d σ P Q R ⟨e, ⟨h, -⟩, -⟩ g hQ hR v
  refine e.injective ((h g v).trans ?_)
  rw [hQ, hR]
  rfl

/-- A pair with equal Hamiltonians is the zero phase. -/
theorem insulator_equal_eq_zero :
    ∀ {d : ℕ} {σ : LatticeSymmetry d} (P : InsulatorPair σ),
      P.first = P.second → TopologicalPhases.mk P = 0 :=
  fun P h => mk_equal P h

/-- The parity of the number of levels crossing zero between the two Hamiltonians. -/
def parity : TopologicalPhases σ →+ ZMod 2 :=
  QuotientAddGroup.lift (insulatorRelations σ)
    (FreeAbelianGroup.lift fun P => if pairDet P < 0 then 1 else 0) <| by
    rw [insulatorRelations, AddSubgroup.closure_le]
    rintro a ((⟨P, Q, h, rfl⟩ | ⟨P, Q, R, h, rfl⟩) | ⟨P, h, rfl⟩) <;>
      simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, FreeAbelianGroup.lift_apply_of]
    · simp only [pairDet_homotopic h, sub_self]
    · obtain ⟨e, -, h₁, h₂⟩ := h
      have := point_space Q.system
      have := point_space R.system
      have h₀ : pairDet P = pairDet Q * pairDet R := by
        rw [pairDet, pairDet, pairDet, det_sum e _ _ _ h₁, det_sum e _ _ _ h₂, Complex.mul_re,
          Complex.mul_re, det_real _ Q.first.isSymmetric, det_real _ Q.second.isSymmetric]
        ring
      have hQ : pairDet Q ≠ 0 := mul_ne_zero (det_re_ne_zero _) (det_re_ne_zero _)
      have hR : pairDet R ≠ 0 := mul_ne_zero (det_re_ne_zero _) (det_re_ne_zero _)
      rw [h₀]
      rcases hQ.lt_or_gt with hQ | hQ <;> rcases hR.lt_or_gt with hR | hR <;>
        simp [mul_neg_iff, hQ, hR, hQ.not_gt, hR.not_gt]
    · rw [if_neg]
      rw [pairDet, h]
      exact not_lt.2 (mul_self_nonneg _)

theorem parity_mk (P : InsulatorPair σ) :
    parity (TopologicalPhases.mk P) = if pairDet P < 0 then 1 else 0 := by
  show FreeAbelianGroup.lift _ (FreeAbelianGroup.of P) = _
  rw [FreeAbelianGroup.lift_apply_of]

/-- In dimension zero the parity of the levels that cross zero is additive on phases: it is a
homomorphism with value `1` on the pairs whose determinants have opposite signs. -/
theorem exists_parity : ∀ {σ : LatticeSymmetry 0}, ∃ f : TopologicalPhases σ →+ ZMod 2,
    ∀ P : InsulatorPair σ, f (TopologicalPhases.mk P) =
      if P.first.op.det.re * P.second.op.det.re < 0 then 1 else 0 :=
  ⟨parity, parity_mk⟩

theorem classA_translation_eq_one (n : (classA 0).translations) : n = 1 :=
  translation_eq_one n

theorem finrank_latticeSpace {σ : LatticeSymmetry 0} (m : ℕ) :
    Module.finrank ℂ (σ.LatticeSpace m) = m := by
  classical
  let e : σ.LatticeSpace m ≃ₗ[ℂ] EuclideanSpace ℂ (Fin m) :=
    LinearEquiv.ofBijective (atOne _ m) ⟨atOne_injective m, fun v =>
      ⟨σ.point 1 v, point_self _ 1 v⟩⟩
  rw [e.finrank_eq, finrank_euclideanSpace_fin]

/-- Occupied against empty is a non-zero phase. -/
theorem levelPair_ne_zero : TopologicalPhases.mk (levelPair 0) ≠ 0 := fun h => by
  have h₁ := congrArg parity h
  rw [map_zero, parity_mk, if_pos] at h₁
  · exact one_ne_zero h₁
  · have hn : (levelPair 0).first.op = -1 := ContinuousLinearMap.ext fun f =>
      lp.ext (funext fun l => rfl)
    have hp : (levelPair 0).second.op = 1 := ContinuousLinearMap.ext fun f =>
      lp.ext (funext fun l => rfl)
    show (levelPair 0).first.op.det.re * (levelPair 0).second.op.det.re < 0
    rw [hn, hp]
    show (LinearMap.det (-1 : (classA 0).LatticeSpace 1 →ₗ[ℂ] (classA 0).LatticeSpace 1)).re *
      (LinearMap.det (1 : (classA 0).LatticeSpace 1 →ₗ[ℂ] (classA 0).LatticeSpace 1)).re < 0
    rw [← neg_one_smul ℂ (1 : (classA 0).LatticeSpace 1 →ₗ[ℂ] (classA 0).LatticeSpace 1),
      LinearMap.det_smul, finrank_latticeSpace]
    simp

/-- Occupied against empty is not homotopic to empty against empty. -/
theorem levelPair_not_homotopic :
    ¬ (levelPair 0).Homotopic (flatPair emptyBand emptyBand) := fun h =>
  levelPair_ne_zero ((mk_homotopic h).trans (mk_equal _ rfl))

theorem levelPair_not_isDirectSum :
    ¬ (levelPair 0).IsDirectSum (levelPair 0) (levelPair 0) := fun h => by
  have h₁ := mk_sum h
  exact levelPair_ne_zero (by simpa using h₁)

theorem odd_even {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (η : V →ₗ[ℂ] V) (hη : ∀ v, η (η v) = v) (q : V ≃ₗ[ℂ] V) (h : ∀ v, q (η v) = -η (q v)) :
    Even (Module.finrank ℂ V) := by
  have h₁ : q.toLinearMap ∘ₗ η = (-1 : ℂ) • (η ∘ₗ q.toLinearMap) :=
    LinearMap.ext fun v => by simp [h]
  have h₂ := congrArg LinearMap.det h₁
  rw [LinearMap.det_smul, LinearMap.det_comp, LinearMap.det_comp] at h₂
  have h₃ : LinearMap.det η ≠ 0 := by
    have : LinearMap.det η * LinearMap.det η = 1 := by
      rw [← LinearMap.det_comp, show η ∘ₗ η = LinearMap.id from LinearMap.ext hη, LinearMap.det_id]
    exact left_ne_zero_of_mul_eq_one this
  have h₄ : LinearMap.det q.toLinearMap ≠ 0 := q.isUnit_det'.ne_zero
  have h₅ : (-1 : ℂ) ^ Module.finrank ℂ V = 1 := by
    refine mul_right_cancel₀ (mul_ne_zero h₃ h₄) ?_
    rw [one_mul, ← h₂, mul_comm]
  exact (neg_one_pow_eq_one_iff_even (by norm_num)).1 h₅

theorem finrank_bloch {P : GappedSystem σ} {T : GradedTwistedBundle σ.twist (.trivial _)}
    (h : P.IsBlochTransform T) (χ : σ.twist.space) :
    Module.finrank ℂ (T.toTwistedBundle.bundle.E χ) = Module.finrank ℂ P.system.space := by
  classical
  obtain ⟨ψ, ⟨hψ, -, -⟩, -⟩ := h
  have hone : ∀ χ' : σ.Torus, χ' 1 = 1 := fun χ' =>
    MonoidHom.map_one (χ' : σ.translations →* Circle)
  have hχ : ∀ χ' : σ.Torus, χ' = χ := fun χ' => DFunLike.ext (F := σ.Torus) χ' χ fun n => by
    rw [translation_eq_one n]
    exact (hone χ').trans (hone χ).symm
  have hpt : ∀ f : σ.LatticeSpace P.system.rank, f = σ.point 1 (atOne σ _ f) := fun f =>
    atOne_injective _ (point_self σ 1 _).symm
  have hP : ∀ f : σ.LatticeSpace P.system.rank,
      atOne σ _ (P.system.projOp f) = P.system.proj χ (atOne σ _ f) := fun f => by
    conv_lhs => rw [hpt f]
    show (P.system.projOp (σ.point 1 (atOne σ _ f)) : σ.translations → _) 1 = _
    rw [P.system.projOp_symbol.2, LatticeSymmetry.fourierCoefficient]
    simp only [hχ _, inv_one, setIntegral_const]
    simp [measureReal_def, Real.volume_Icc_pi]
  let F := (atOne σ P.system.rank).comp P.system.frame.toLinearMap
  have hF : LinearMap.range F =
      LinearMap.range (P.system.proj χ :
        EuclideanSpace ℂ (Fin P.system.rank) →ₗ[ℂ] EuclideanSpace ℂ (Fin P.system.rank)) := by
    ext w
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨atOne σ _ (P.system.frame v), ?_⟩
      show P.system.proj χ _ = _
      rw [← hP, projOp_frame]
      rfl
    · rintro ⟨u, rfl⟩
      have h₁ : P.system.projOp (σ.point 1 (P.system.proj χ u)) =
          σ.point 1 (P.system.proj χ u) := atOne_injective _ <| by
        rw [hP, show atOne σ _ (σ.point 1 (P.system.proj χ u)) = P.system.proj χ u from
          point_self σ 1 _]
        exact DFunLike.congr_fun (P.system.proj_isProjection χ).1 u
      obtain ⟨v, hv⟩ := (P.system.frame_range _).2 h₁
      exact ⟨v, (congrArg (atOne σ _) hv).trans (point_self σ 1 _)⟩
  have hE : LinearMap.range (ψ χ) =
      LinearMap.range (P.system.proj χ :
        EuclideanSpace ℂ (Fin P.system.rank) →ₗ[ℂ] EuclideanSpace ℂ (Fin P.system.rank)) :=
    SetLike.coe_injective (hψ χ).2
  rw [← LinearMap.finrank_range_of_inj (hψ χ).1,
    ← LinearMap.finrank_range_of_inj (f := F) ((atOne_injective _).comp P.system.frame.injective),
    hE, hF]

theorem oneBand_not_isDirectSum :
    ¬ (oneBand 0).IsDirectSum (oneBand 0) (oneBand 0) := fun ⟨e, _⟩ => by
  have h := (e.toLinearEquiv.trans (WithLp.linearEquiv 2 ℂ _)).finrank_eq
  change Module.finrank ℂ ((classA 0).LatticeSpace 1) =
    Module.finrank ℂ ((classA 0).LatticeSpace 1 × (classA 0).LatticeSpace 1) at h
  have := point_space (oneBand 0).system
  have : Module.Finite ℂ ((classA 0).LatticeSpace 1) := this
  rw [Module.finrank_prod, finrank_latticeSpace] at h
  exact absurd h (by decide)

/-- The gradation of the identity Hamiltonian is positive on the Bloch bundle. -/
theorem sign_of_identity {S : LatticeSystem σ} {E : TwistedBundle σ.twist}
    {ψ : ∀ χ : σ.twist.space, E.bundle.E χ →ₗ[ℂ] EuclideanSpace ℂ (Fin S.rank)}
    {H : S.Hamiltonian} {η : E.Gradation} (hH : ∀ v, H.op v = v) (hψ : S.IsBlochFrame E ψ)
    (h : S.IsSignOf E ψ H η) (χ : σ.twist.space) (v : E.bundle.E χ) (hv : v ≠ 0) :
    0 < (⟪ψ χ v, ψ χ (η.toFun χ v)⟫_ℂ).re := by
  classical
  obtain ⟨U, hU, hs⟩ := h
  have hone : ∀ χ' : σ.Torus, χ' 1 = 1 := fun χ' =>
    MonoidHom.map_one (χ' : σ.translations →* Circle)
  have hχ : ∀ χ' : σ.Torus, χ' = χ := fun χ' => DFunLike.ext (F := σ.Torus) χ' χ fun n => by
    rw [translation_eq_one n]
    exact (hone χ').trans (hone χ).symm
  have hframe : ∀ f, S.inFrame H.op f = S.projOp f := fun f => by
    show S.frame (H.op (Function.invFun S.frame (S.projOp f))) = _
    rw [hH]
    refine Function.invFun_eq ((S.frame_range _).2 ?_)
    refine atOne_injective _ ?_
    have hP : ∀ x, atOne σ _ (S.projOp x) = S.proj χ (atOne σ _ x) := fun x => by
      conv_lhs => rw [show x = σ.point 1 (atOne σ _ x) from
        atOne_injective _ (point_self σ 1 _).symm]
      show (S.projOp (σ.point 1 (atOne σ _ x)) : σ.translations → _) 1 = _
      rw [S.projOp_symbol.2, LatticeSymmetry.fourierCoefficient]
      simp only [hχ _, inv_one, setIntegral_const]
      simp [measureReal_def, Real.volume_Icc_pi]
    rw [hP, hP]
    exact DFunLike.congr_fun (S.proj_isProjection χ).1 _
  have key : ∀ (χ' : σ.Torus) w, U χ' w = S.proj χ' w := fun χ' w => by
    have hχ' : ∀ χ'' : σ.Torus, χ'' = χ' := fun χ'' => (hχ χ'').trans (hχ χ').symm
    have h₁ := hU.2 1 w 1
    rw [hframe, S.projOp_symbol.2 1 w 1, LatticeSymmetry.fourierCoefficient,
      LatticeSymmetry.fourierCoefficient] at h₁
    simp only [hχ' _, inv_one, setIntegral_const, hone χ', Circle.coe_one, one_smul] at h₁
    simpa [measureReal_def, Real.volume_Icc_pi] using h₁.symm
  obtain ⟨u, hu⟩ : ψ χ (η.toFun χ v) ∈ Set.range (S.proj χ) := (hψ.1 χ).2 ▸ ⟨_, rfl⟩
  have h₂ := (hs χ v).2 hv
  have h₃ : U χ (ψ χ (η.toFun χ v)) = ψ χ (η.toFun χ v) := by
    refine (key χ _).trans ?_
    rw [← hu]
    exact DFunLike.congr_fun (S.proj_isProjection χ).1 u
  exact lt_of_lt_of_eq h₂ (congrArg (fun x => (⟪ψ χ v, x⟫_ℂ).re) h₃)

/-- The graded Bloch bundle of the identity Hamiltonian has no negative part. -/
theorem blochTransform_identity {P : GappedSystem σ}
    {T : GradedTwistedBundle σ.twist (.trivial _)} (hP : ∀ v, P.hamiltonian.op v = v)
    (h : P.IsBlochTransform T) (χ : σ.twist.space) (v : T.toTwistedBundle.bundle.E χ)
    (hv : v ≠ 0) : T.grading.toFun χ v ≠ -v := fun he => by
  obtain ⟨ψ, hψ, hs⟩ := h
  have h₁ := sign_of_identity hP hψ hs χ v hv
  rw [he, map_neg, inner_neg_right, Complex.neg_re] at h₁
  exact absurd (inner_self_nonneg (𝕜 := ℂ) (x := ψ χ v)) (not_le.2 (by simpa using h₁))

end PointInvariants

/-! ### Two levels -/

section TwoLevels

open TwistedSanity (splitExtension)

variable {d : ℕ}

/-- Two bands of class A. -/
abbrev bandsTwo : SiteRep (splitExtension (1 : PUnit.{1} →* ℤˣ)) 2 := trivialSite 1 (fun _ => rfl) 2

/-- One filled and one empty level, mixed by the angle `θ`. -/
def rotatedLevels (θ : ℝ) : SiteFlat (1 : PUnit.{1} →* ℤˣ) bandsTwo where
  op := (Real.cos θ : ℂ) • diagTwo + (Real.sin θ : ℂ) • swapTwo
  op_op v := by
    have h : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq θ
    ext i
    fin_cases i <;> simp [diagTwo, swapTwo] <;> push_cast at h <;>
      first
      | linear_combination (v 0) * h
      | linear_combination (v 1) * h
  symm v w := by
    simp [diagTwo, swapTwo, PiLp.inner_apply, Fin.sum_univ_two, Complex.conj_ofReal,
      ← Complex.cos_conj, ← Complex.sin_conj]
    ring
  hom_op := fun (e : Circle ⋊[TwistedSanity.signAut (1 : PUnit.{1} →* ℤˣ)] PUnit.{1}) v => by
    show (e.left : ℂ) • ((Real.cos θ : ℂ) • diagTwo + (Real.sin θ : ℂ) • swapTwo) v =
      (((1 : ℤˣ) : ℤ) : ℂ) •
        ((Real.cos θ : ℂ) • diagTwo + (Real.sin θ : ℂ) • swapTwo) ((e.left : ℂ) • v)
    rw [map_smul, Units.val_one, Int.cast_one, one_smul]

/-- The level `i` of two. -/
def pickLevel (i : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 1) :=
  (EuclideanSpace.proj i).smulRight (EuclideanSpace.single 0 1)

/-- A single level placed at `i` of two. -/
def placeLevel (i : Fin 2) : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single i 1)

variable {σ : LatticeSymmetry d} {m m' : ℕ}

/-- A linear map applied at every site. -/
def onSites (L : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m')) :
    σ.LatticeSpace m →ₗ[ℂ] σ.LatticeSpace m' where
  toFun f := ⟨_, memℓp_onSites L f⟩
  map_add' _ _ := lp.ext (funext fun _ => map_add L _ _)
  map_smul' a _ := lp.ext (funext fun _ => map_smul L a _)

theorem onSites_point (L : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m'))
    (n : σ.translations) (v : EuclideanSpace ℂ (Fin m)) :
    onSites L (σ.point n v) = σ.point n (L v) := by
  classical
  refine lp.ext (funext fun l => ?_)
  show L _ = _
  rw [point_apply, point_apply, apply_ite L, map_zero]

/-- A bounded map acting at every site is bounded. -/
theorem norm_onSites_le (L : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m'))
    (f : σ.LatticeSpace m) : ‖onSites L f‖ ≤ ‖L‖ * ‖f‖ := by
  calc ‖onSites L f‖ ≤ ‖((‖L‖ : ℝ) : ℂ) • f‖ := lp.norm_mono (by norm_num) fun l => by
        show ‖L _‖ ≤
          ‖((‖L‖ : ℝ) : ℂ) • (f : σ.translations → EuclideanSpace ℂ (Fin m)) l‖
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg L)]
        exact L.le_opNorm _
    _ = ‖L‖ * ‖f‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg L)]

/-- Functions with two levels are pairs of functions with one. -/
def levelsEquiv : (classA d).LatticeSpace 2 ≃ₗ[ℂ]
    WithLp 2 ((classA d).LatticeSpace 1 × (classA d).LatticeSpace 1) where
  toFun f := WithLp.toLp 2 (onSites (pickLevel 0) f, onSites (pickLevel 1) f)
  map_add' f g := by rw [map_add, map_add, ← WithLp.toLp_add, Prod.mk_add_mk]
  map_smul' a f := by rw [map_smul, map_smul, RingHom.id_apply, ← WithLp.toLp_smul, Prod.smul_mk]
  invFun p := onSites (placeLevel 0) p.fst + onSites (placeLevel 1) p.snd
  left_inv f := lp.ext (funext fun l => by
    show placeLevel 0 (pickLevel 0 _) + placeLevel 1 (pickLevel 1 _) = _
    ext i
    fin_cases i <;> simp [placeLevel, pickLevel])
  right_inv p := by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;> refine lp.ext (funext fun l => ?_)
    · show pickLevel 0 (placeLevel 0 _ + placeLevel 1 _) = _
      ext i
      simp [Fin.fin_one_eq_zero i, placeLevel, pickLevel]
    · show pickLevel 1 (placeLevel 0 _ + placeLevel 1 _) = _
      ext i
      simp [Fin.fin_one_eq_zero i, placeLevel, pickLevel]

/-- The splitting into levels is isometric. -/
def levelsSum : (classA d).LatticeSpace 2 ≃ₗᵢ[ℂ]
    WithLp 2 ((classA d).LatticeSpace 1 × (classA d).LatticeSpace 1) :=
  levelsEquiv.isometryOfInner fun _ _ => by
    rw [WithLp.prod_inner_apply, lp.inner_eq_tsum, lp.inner_eq_tsum, lp.inner_eq_tsum,
      ← Summable.tsum_add (lp.summable_inner _ _) (lp.summable_inner _ _)]
    refine tsum_congr fun _ => ?_
    show ⟪pickLevel 0 _, pickLevel 0 _⟫_ℂ + ⟪pickLevel 1 _, pickLevel 1 _⟫_ℂ = _
    simp [pickLevel, PiLp.inner_apply, Fin.sum_univ_two]

theorem levelsSum_isSumMap :
    (free (d := d) 1 bandsTwo).IsSumMap (free 1 bandA) (free 1 bandA) levelsSum := by
  refine ⟨fun g f => ?_, ⟨fun _ => pickLevel 0, ?_⟩, ⟨fun _ => pickLevel 1, ?_⟩⟩
  · refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_) <;> refine lp.ext (funext fun l => ?_)
    · exact map_smul (pickLevel 0) _ _
    · exact map_smul (pickLevel 1) _ _
  · have h := constant_symbol (classA d) (pickLevel 0)
      ((onSites (pickLevel 0)).mkContinuous _ (norm_onSites_le _)) (onSites_point (pickLevel 0))
    replace h : (classA d).HasBlochSymbol 1 ⇑(onSites (σ := classA d) (pickLevel 0))
      fun _ => ⇑(pickLevel 0) := h
    rw [show ⇑(onSites (σ := classA d) (pickLevel 0)) = fun f => onSites (pickLevel 0)
        (Function.invFun (fun x : (classA d).LatticeSpace 2 => x) f) from funext fun f => by
      rw [Function.leftInverse_invFun (f := fun x : (classA d).LatticeSpace 2 => x)
        (fun _ _ h => h) f]] at h
    exact h
  · have h := constant_symbol (classA d) (pickLevel 1)
      ((onSites (pickLevel 1)).mkContinuous _ (norm_onSites_le _)) (onSites_point (pickLevel 1))
    replace h : (classA d).HasBlochSymbol 1 ⇑(onSites (σ := classA d) (pickLevel 1))
      fun _ => ⇑(pickLevel 1) := h
    rw [show ⇑(onSites (σ := classA d) (pickLevel 1)) = fun f => onSites (pickLevel 1)
        (Function.invFun (fun x : (classA d).LatticeSpace 2 => x) f) from funext fun f => by
      rw [Function.leftInverse_invFun (f := fun x : (classA d).LatticeSpace 2 => x)
        (fun _ _ h => h) f]] at h
    exact h

/-- One filled and one empty level are the sum of the two single bands. -/
theorem levels_isDirectSum :
    (flatSystem (d := d) (rotatedLevels 0)).IsDirectSum (oneBand d) (flatSystem emptyBand.neg) :=
  ⟨levelsSum, levelsSum_isSumMap, fun f => by
    refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_) <;> refine lp.ext (funext fun l => ?_)
    · show pickLevel 0 ((rotatedLevels 0).op _) = pickLevel 0 _
      simp [rotatedLevels, pickLevel, diagTwo]
    · show pickLevel 1 ((rotatedLevels 0).op _) = -(pickLevel 1 _)
      simp [rotatedLevels, pickLevel, diagTwo]⟩

/-- They are not the sum of two empty bands. -/
theorem levels_not_isDirectSum :
    ¬ (flatSystem (d := d) (rotatedLevels 0)).IsDirectSum (oneBand d) (oneBand d) := fun h => by
  classical
  have h₁ := gapped_sum_empty _ _ _ h (fun _ => rfl) (fun _ => rfl)
    ((classA d).point 1 (EuclideanSpace.single 1 1))
  have h₂ := congrArg (fun f : (classA d).LatticeSpace 2 =>
    ((f : _ → EuclideanSpace ℂ (Fin 2)) 1) 1) h₁
  change ((rotatedLevels 0).op
    (((classA d).point 1 (EuclideanSpace.single 1 1) : _ → EuclideanSpace ℂ (Fin 2)) 1)) 1 = _ at h₂
  rw [point_self] at h₂
  simp [rotatedLevels, diagTwo] at h₂
  norm_num at h₂

/-- The pair of two levels is the sum of an unchanged band and a band that changes. -/
theorem levelsPair_isDirectSum :
    (flatPair (d := d) (rotatedLevels 0) (idFlat bandsTwo fun _ => rfl)).IsDirectSum
      (flatPair emptyBand emptyBand) (levelPair d) :=
  ⟨levelsSum, levelsSum_isSumMap, fun f => by
    refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_) <;> refine lp.ext (funext fun l => ?_)
    · show pickLevel 0 ((rotatedLevels 0).op _) = pickLevel 0 _
      simp [rotatedLevels, pickLevel, diagTwo]
    · show pickLevel 1 ((rotatedLevels 0).op _) = -(pickLevel 1 _)
      simp [rotatedLevels, pickLevel, diagTwo],
    fun f => congrArg (WithLp.toLp 2) (Prod.ext rfl rfl)⟩

theorem rotatedLevels_latticeOp (θ : ℝ) :
    (rotatedLevels θ).latticeOp (d := d) = (Real.cos θ : ℂ) • (rotatedLevels 0).latticeOp +
      (Real.sin θ : ℂ) • (rotatedLevels (Real.pi / 2)).latticeOp :=
  ContinuousLinearMap.ext fun f => lp.ext (funext fun l => by
    show (rotatedLevels θ).op _ =
      (Real.cos θ : ℂ) • (rotatedLevels 0).op _ +
        (Real.sin θ : ℂ) • (rotatedLevels (Real.pi / 2)).op _
    simp [rotatedLevels])

theorem continuous_rotatedLevels (θ : ℝ) :
    Continuous fun t : unitInterval =>
      (rotatedLevels (θ * t)).latticeOp (d := d) := by
  rw [show (fun t : unitInterval => (rotatedLevels (θ * t)).latticeOp (d := d)) = _ from
    funext fun t => rotatedLevels_latticeOp _]
  fun_prop

theorem rotatedLevels_pi_ne :
    (rotatedLevels 0).hamiltonian.op ≠
      ((rotatedLevels Real.pi).hamiltonian (d := d)).op := fun h => by
  classical
  have h₂ := congrArg (fun A : (classA d).LatticeSpace 2 →L[ℂ] (classA d).LatticeSpace 2 =>
    (A ((classA d).point 1 (EuclideanSpace.single 0 1)) : _ → EuclideanSpace ℂ (Fin 2)) 1 0) h
  change ((rotatedLevels 0).op
    (((classA d).point 1 (EuclideanSpace.single 0 1) : _ → EuclideanSpace ℂ (Fin 2)) 1)) 0 =
    ((rotatedLevels Real.pi).op
    (((classA d).point 1 (EuclideanSpace.single 0 1) : _ → EuclideanSpace ℂ (Fin 2)) 1)) 0 at h₂
  rw [point_self] at h₂
  simp [rotatedLevels, diagTwo] at h₂
  norm_num at h₂

/-- Turning the levels deforms a Hamiltonian into its negative, a different one. -/
theorem levels_homotopic :
    (flatSystem (d := d) (rotatedLevels 0)).Homotopic (flatSystem (rotatedLevels Real.pi)) ∧
      (rotatedLevels 0).hamiltonian.op ≠ ((rotatedLevels Real.pi).hamiltonian (d := d)).op :=
  ⟨⟨free 1 bandsTwo, fun t => (rotatedLevels (Real.pi * t)).hamiltonian,
    continuous_rotatedLevels _, by simp [flatSystem], by simp [flatSystem]⟩, rotatedLevels_pi_ne⟩

/-- Turning the levels deforms a pair, keeping the second Hamiltonian. -/
theorem levelsPair_homotopic :
    (flatPair (d := d) (rotatedLevels 0) (idFlat bandsTwo fun _ => rfl)).Homotopic
      (flatPair (rotatedLevels Real.pi) (idFlat bandsTwo fun _ => rfl)) :=
  ⟨free 1 bandsTwo, free_isFree _ _, fun t => (rotatedLevels (Real.pi * t)).hamiltonian,
    fun _ => (idFlat bandsTwo fun _ => rfl).hamiltonian, continuous_rotatedLevels _,
    continuous_const, by simp [flatPair], by simp [flatPair]⟩

/-- A filled band is not deformed into an empty one. -/
theorem oneBand_not_homotopic :
    ¬ (flatSystem (d := 0) emptyBand.neg).Homotopic (oneBand 0) := fun h => by
  have h₁ := gapped_homotopic_det _ _ h
  have hn : (flatSystem (d := 0) emptyBand.neg).hamiltonian.op = -1 :=
    ContinuousLinearMap.ext fun f => lp.ext (funext fun l => rfl)
  have hp : (oneBand 0).hamiltonian.op = 1 :=
    ContinuousLinearMap.ext fun f => lp.ext (funext fun l => rfl)
  rw [hn, hp] at h₁
  change ((LinearMap.det (-1 : (classA 0).LatticeSpace 1 →ₗ[ℂ] (classA 0).LatticeSpace 1)).re < 0 ↔
    (LinearMap.det (1 : (classA 0).LatticeSpace 1 →ₗ[ℂ] (classA 0).LatticeSpace 1)).re < 0) at h₁
  rw [← neg_one_smul ℂ (1 : (classA 0).LatticeSpace 1 →ₗ[ℂ] (classA 0).LatticeSpace 1),
    LinearMap.det_smul, finrank_latticeSpace] at h₁
  norm_num at h₁

/-- The integers with parity as `φ` and every element a translation are no lattice symmetry. -/
theorem parity_not_latticeSymmetry :
    ¬ ∃ (σ : LatticeSymmetry 1) (f : σ.sym ≃* Multiplicative ℤ),
      (∀ g, σ.antiunitary g = zpowersHom ℤˣ (-1) (f g)) ∧ σ.translations = ⊤ := by
  rintro ⟨σ, f, hφ, ht⟩
  have h := σ.antiunitary_translation (f.symm (Multiplicative.ofAdd 1)) (ht ▸ Subgroup.mem_top _)
  rw [hφ, f.apply_symm_apply] at h
  simp at h

/-- The pair graded by the second Hamiltonian has no negative part where that is the identity. -/
theorem pair_blochTransform_identity :
    ∀ {σ : LatticeSymmetry 0} {P : InsulatorPair σ} {T : GradationTriple σ.twist},
      (∀ v, P.second.op v = v) → P.IsBlochTransform T →
        ∀ (χ : σ.twist.space) (v : T.toTwistedBundle.bundle.E χ), v ≠ 0 →
          T.second.toFun χ v ≠ -v := by
  intro σ P T hP h χ v hv he
  obtain ⟨ψ, hψ, -, hs⟩ := h
  have h₁ := sign_of_identity hP hψ hs χ v hv
  rw [he, map_neg, inner_neg_right, Complex.neg_re] at h₁
  exact absurd (inner_self_nonneg (𝕜 := ℂ) (x := ψ χ v)) (not_le.2 (by simpa using h₁))

/-- **Equal Hamiltonians have equal signs**: both gradations of such a pair are the same. -/
theorem pair_equal_gradations : ∀ {d : ℕ} {σ : LatticeSymmetry d} {P : InsulatorPair σ}
    {T : GradationTriple σ.twist}, P.first = P.second → P.IsBlochTransform T →
      ∀ (χ : σ.twist.space) (v : T.toTwistedBundle.bundle.E χ),
        T.first.toFun χ v = T.second.toFun χ v := by
  intro d σ P T hP h χ v
  obtain ⟨ψ, hψ, h₁, h₂⟩ := h
  obtain ⟨f, hf, hfψ⟩ := hψ.exists_isoMap
  rw [hP] at h₁
  exact (f χ).injective ((h₁.apply_eq hf hfψ χ v).trans (h₂.apply_eq hf hfψ χ v).symm)

end TwoLevels

/-! ### Symmetry groups that move sites -/

section Moving

variable {d : ℕ} {σ : LatticeSymmetry d}

/-- **The point group is finite**: some power of every symmetry is a translation, and a momentum
has finitely many images. -/
theorem point_group_torsion : ∀ {d : ℕ} (σ : LatticeSymmetry d) (g : σ.sym),
    (∃ k : ℕ, 0 < k ∧ g ^ k ∈ σ.translations) ∧
      ∀ χ : σ.Torus, (Set.range fun h => σ.momentumAct h χ).Finite :=
  fun σ g => ⟨σ.exists_pow_mem_translations g, σ.finite_range_momentumAct⟩

/-- **A point group moves momenta** without any antiunitary element: here the cyclic permutations
of the axes of the cubic lattice. -/
theorem exists_momentumAct_moving : ∃ (d : ℕ) (σ : LatticeSymmetry d) (g : σ.sym) (χ : σ.Torus),
    σ.antiunitary g = 1 ∧ σ.momentumAct g χ ≠ χ := by
  by_contra h
  push Not at h
  refine PermutedLattice.momentumAct_rot_ne_inv (ContinuousMap.ext fun χ => ?_)
  exact (h _ _ _ χ rfl).trans (h _ _ _ χ rfl).symm

/-- **An extension need not split**: time reversal of square `-1` on a chain. -/
theorem exists_extension_not_split : ∃ (d : ℕ) (σ : LatticeSymmetry d),
    ¬ ∃ s : σ.sym →* σ.extension.carrier, ∀ g, σ.extension.ext.rightHom (s g) = g := by
  refine ⟨1, product 1 (MonoidHom.id ℤˣ) 1 TwistedSanity.kramersPairing.extension, ?_⟩
  rintro ⟨s, hs⟩
  have hb : (s (1, -1)).2.base = -1 := congrArg Prod.snd (hs (1, -1))
  have h₁ : s (1, -1) * s (1, -1) = 1 := by
    rw [← map_mul, show ((1, -1) : Multiplicative (Fin 1 → ℤ) × ℤˣ) * (1, -1) = 1 from
      Prod.ext (one_mul 1) (by decide), map_one]
  have h₂ := congrArg (fun e : Multiplicative (Fin 1 → ℤ) ×
    TwistedSanity.kramersPairing.Carrier => ((e.2.phase : Circle) : ℂ)) h₁
  obtain ⟨q, hq⟩ : ∃ q : TwistedSanity.kramersPairing.Carrier, q = (s (1, -1)).2 := ⟨_, rfl⟩
  replace hb : q.base = -1 := hq ▸ hb
  replace h₂ : (((q * q).phase : Circle) : ℂ) = 1 := hq ▸ h₂
  rw [TwistedSanity.Pairing.mul_phase, hb] at h₂
  simp [TwistedSanity.kramersPairing, signAct] at h₂
  simp [signCircle] at h₂
  norm_num at h₂

/-- **An element with the constant symbol `1` moves the site `n` to `g n g⁻¹`.** -/
theorem symbol_identity_moves (g : σ.sym) (hg : σ.antiunitary g = 1) {m : ℕ}
    (A : σ.LatticeSpace m → σ.LatticeSpace m) (h : σ.HasBlochSymbol g A fun _ v => v)
    (n : σ.translations) (v : EuclideanSpace ℂ (Fin m)) :
    A (σ.point n v) = σ.point (σ.conjTranslation g n) v := by
  classical
  refine lp.ext (funext fun l => ?_)
  rw [h.2 n v l, point_apply]
  simp only [σ.momentumAct_apply, map_inv, hg, inv_one, inv_inv, signAct, Units.val_one, zpow_one]
  rw [fourierCoefficient_character]

/-- **The element and its inverse are told apart**: the permutation of the axes has the constant
symbol `1` over itself and moves a site otherwise than its inverse would. -/
theorem exists_symbol_moving : ∃ (d : ℕ) (σ : LatticeSymmetry d) (g : σ.sym)
    (A : σ.LatticeSpace 1 → σ.LatticeSpace 1) (n : σ.translations) (v : EuclideanSpace ℂ (Fin 1)),
    σ.HasBlochSymbol g A (fun _ w => w) ∧ σ.antiunitary g = 1 ∧
      A (σ.point n v) ≠ σ.point (σ.conjTranslation g⁻¹ n) v := by
  classical
  refine ⟨3, PermutedLattice.symmetry, PermutedLattice.rot, _, PermutedLattice.axis,
    EuclideanSpace.single 0 1, PermutedLattice.exists_symbol_rot, rfl, fun h => ?_⟩
  rw [symbol_identity_moves _ rfl _ PermutedLattice.exists_symbol_rot] at h
  have h₁ := congrArg (fun f : PermutedLattice.symmetry.LatticeSpace 1 =>
    (f : PermutedLattice.symmetry.translations → EuclideanSpace ℂ (Fin 1))
      (PermutedLattice.symmetry.conjTranslation PermutedLattice.rot PermutedLattice.axis)) h
  simp only [point_self, point_apply, if_neg PermutedLattice.conjTranslation_rot_ne_inv] at h₁
  simpa using congrArg (fun w : EuclideanSpace ℂ (Fin 1) => w 0) h₁

/-- The permutation has no symbol over its inverse. -/
theorem rot_no_symbol_inverse : ¬ ∃ U, PermutedLattice.symmetry.HasBlochSymbol PermutedLattice.rot⁻¹
    (PermutedLattice.symmetry.twistOp PermutedLattice.rot :
      PermutedLattice.symmetry.LatticeSpace 1 → PermutedLattice.symmetry.LatticeSpace 1) U :=
  PermutedLattice.not_exists_symbol_rot_inv

/-- **In every dimension the fibre over `χ` has the rank of the projection at `χ`.** -/
theorem finrank_fibre_eq_proj {P : GappedSystem σ}
    {T : GradedTwistedBundle σ.twist (.trivial _)} (h : P.IsBlochTransform T) (χ : σ.twist.space) :
    Module.finrank ℂ (T.toTwistedBundle.bundle.E χ) =
      Module.finrank ℂ (LinearMap.range (P.system.proj χ).toLinearMap) := by
  obtain ⟨ψ, ⟨hψ, -, -⟩, -⟩ := h
  rw [← LinearMap.finrank_range_of_inj (hψ χ).1]
  exact congrArg (fun V : Submodule ℂ (EuclideanSpace ℂ (Fin P.system.rank)) => Module.finrank ℂ V)
    (SetLike.coe_injective (hψ χ).2)

/-- **Kitaev's reality condition**: every pair has a Bloch transform, and there a symmetry that is
antiunitary, reverses the energy and fixes the translations, as complex conjugation of Majorana
modes does, carries the fibre over `χ` to that over `χ⁻¹` and anticommutes with both signs. -/
theorem blochTransform_reality (P : InsulatorPair σ) : ∃ T, P.IsBlochTransform T ∧
    ∀ e : σ.extension.carrier, σ.antiunitary (σ.extension.ext.rightHom e) = -1 →
      σ.hamiltonian (σ.extension.ext.rightHom e) = -1 →
      (∀ n, σ.conjTranslation (σ.extension.ext.rightHom e)⁻¹ n = n) →
      ∀ (χ y : σ.twist.space) (hy : y = σ.twist.act (σ.extension.ext.rightHom e) χ)
        (v : T.toTwistedBundle.bundle.E χ),
        (∀ n, DFunLike.coe (F := σ.Torus) y n = (DFunLike.coe (F := σ.Torus) χ n)⁻¹) ∧
        T.toTwistedBundle.op e hy (T.first.toFun χ v) =
          -T.first.toFun y (T.toTwistedBundle.op e hy v) ∧
        T.toTwistedBundle.op e hy (T.second.toFun χ v) =
          -T.second.toFun y (T.toTwistedBundle.op e hy v) := by
  refine ⟨_, P.isBlochTransform_bandTriple, fun e hφ hc hn χ y hy v => ?_⟩
  have hsign : ((σ.twist.paritySign (σ.twist.extension.ext.rightHom e) : ℤ) : ℂ) = -1 := by
    rw [show σ.twist.paritySign (σ.twist.extension.ext.rightHom e) = -1 from hc]
    simp
  refine ⟨fun n => ?_, ?_, ?_⟩
  · subst hy
    refine (σ.momentumAct_apply _ χ n).trans ?_
    rw [hφ, hn]
    simp [signAct]
  · rw [P.bandTriple.first.op_toFun e hy v, hsign, neg_one_smul]
  · rw [P.bandTriple.second.op_toFun e hy v, hsign, neg_one_smul]

/-- **An operator has one symbol.** -/
theorem symbol_unique : ∀ {d : ℕ} (σ : LatticeSymmetry d) {m m' : ℕ} {g : σ.sym}
    {A : σ.LatticeSpace m → σ.LatticeSpace m'}
    {U U' : σ.Torus → EuclideanSpace ℂ (Fin m) → EuclideanSpace ℂ (Fin m')},
    σ.HasBlochSymbol g A U → σ.HasBlochSymbol g A U' → U = U' :=
  fun _ _ _ _ _ _ _ h h' => h.unique h'

/-- **The symbol determines the operator**: two lattice operators with one symbol over one
symmetry are equal on all square-summable functions, not only at single sites. -/
theorem symbol_determines_op : ∀ {d : ℕ} (σ : LatticeSymmetry d) {m m' : ℕ} {g : σ.sym}
    {A A' : σ.LatticeSpace m → σ.LatticeSpace m'}
    {U : σ.Torus → EuclideanSpace ℂ (Fin m) → EuclideanSpace ℂ (Fin m')},
    σ.HasBlochSymbol g A U → σ.HasBlochSymbol g A' U → A = A' :=
  fun σ _ _ _ _ _ _ h h' => funext fun f => DFunLike.congr_fun (σ.eq_of_eq_point
    (AddMonoidHom.mk' _ h.op_add) (AddMonoidHom.mk' _ h'.op_add) h.continuous_op h'.continuous_op
    fun n v => lp.ext (funext fun l => (h.apply_point n v l).trans (h'.apply_point n v l).symm)) f

/-- **Symbols compose**: the outer one is read at the moved momentum. -/
theorem symbol_comp {g h : σ.sym} {m : ℕ} {A B : σ.LatticeSpace m → σ.LatticeSpace m}
    {U V : σ.Torus → EuclideanSpace ℂ (Fin m) → EuclideanSpace ℂ (Fin m)}
    (hA : ∀ f f', A (f + f') = A f + A f')
    (hA' : ∀ (c : ℂ) f, A (c • f) = signConj (σ.antiunitary g) c • A f) (hAc : Continuous A)
    (hB : ∀ f f', B (f + f') = B f + B f')
    (hB' : ∀ (c : ℂ) f, B (c • f) = signConj (σ.antiunitary h) c • B f) (hBc : Continuous B)
    (hU : σ.HasBlochSymbol g A U) (hV : σ.HasBlochSymbol h B V) :
    σ.HasBlochSymbol (g * h) (fun f => A (B f)) fun χ v => U (σ.momentumAct h χ) (V χ v) :=
  hU.comp hA hA' hAc hB hB' hBc hV

/-- **Local means finite range or better**: a translation-invariant hopping to finitely many
neighbours has a continuous symbol, the trigonometric polynomial of the hoppings. -/
theorem finite_range_symbol [DecidableEq σ.translations] {m : ℕ} (F : Finset σ.translations)
    (L : σ.translations → (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)))
    (A : σ.LatticeSpace m →L[ℂ] σ.LatticeSpace m)
    (hA : ∀ n v l, (A (σ.point n v) : σ.translations → EuclideanSpace ℂ (Fin m)) l =
      if l * n⁻¹ ∈ F then L (l * n⁻¹) v else 0) :
    ∃ U : C(σ.Torus, EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)),
      σ.HasBlochSymbol 1 A fun χ => U χ :=
  ⟨⟨fun χ => ∑ a ∈ F, ((χ a : Circle) : ℂ) • L a, continuous_finsetSum _ fun a _ =>
      (continuous_subtype_val.comp (BrillouinTorus.continuous_value a)).smul continuous_const⟩, by
    have hA' : ∀ n v l, (A (σ.point n v) : σ.translations → EuclideanSpace ℂ (Fin m)) l =
        @ite _ (l * n⁻¹ ∈ F) (Classical.propDecidable _) (L (l * n⁻¹) v) 0 := fun n v l => by
      rw [hA n v l]; congr
    convert σ.hasBlochSymbol_of_finiteRange F L A (fun n v l => by rw [hA' n v l]; congr)
      using 2 with χ
    funext v
    simp⟩

/-- **The twist grades by `c`**: the identity is a gradation only of the zero bundle if some
element reverses the energy. -/
theorem identity_not_gradation : ∀ {d : ℕ} (σ : LatticeSymmetry d) (g : σ.sym),
    σ.hamiltonian g = -1 → ∀ (E : TwistedBundle σ.twist) (η : E.Gradation),
      (∀ χ v, η.toFun χ v = v) → ∀ (χ : σ.twist.space) (v : E.bundle.E χ), v = 0 := by
  intro d σ g hg E η hη χ v
  obtain ⟨e, he₀⟩ := σ.twist.extension.ext.rightHom_surjective (show σ.twist.sym from g)
  have h := η.op_toFun e (x := χ) rfl v
  rw [hη, hη, show σ.twist.paritySign (σ.twist.extension.ext.rightHom e) = -1 from
    (congrArg (fun x => σ.twist.paritySign x) he₀).trans hg] at h
  push_cast at h
  rw [neg_one_smul] at h
  have h₀ : E.op e (x := χ) rfl v = 0 := by
    have h₂ : (2 : ℂ) • E.op e (x := χ) rfl v = 0 := by
      rw [two_smul]
      nth_rw 1 [h]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h₂).resolve_left two_ne_zero
  have key : ∀ (f : σ.twist.extension.carrier), f = σ.twist.extension.ext.inl 1 →
      ∀ (hf : χ = σ.twist.act (σ.twist.extension.ext.rightHom f) χ), E.op f hf v = v := by
    rintro _ rfl hf
    rw [E.op_inl, Circle.coe_one, one_smul]
  have he : χ = σ.twist.act (σ.twist.extension.ext.rightHom (e⁻¹ * e)) χ := by
    rw [inv_mul_cancel, map_one, σ.twist.act_one]
  have h' : χ = σ.twist.act (σ.twist.extension.ext.rightHom e⁻¹)
      (σ.twist.act (σ.twist.extension.ext.rightHom e) χ) := by
    rw [← σ.twist.act_mul, ← map_mul]
    exact he
  exact ((key _ (by rw [inv_mul_cancel, map_one]) he).symm.trans
    (E.op_mul e⁻¹ e rfl h' he v)).trans (by rw [h₀, map_zero])

/-- **A lifted translation acts on the fibre over `χ` by `χ(n)`.** -/
theorem translation_bloch : ∀ {d : ℕ} {σ : LatticeSymmetry d} (S : LatticeSystem σ),
    (∀ χ, S.proj χ = ContinuousLinearMap.id ℂ _) → ∀ n : σ.translations,
      σ.HasBlochSymbol 1 (S.inFrame (S.rep (σ.splitting n)))
        fun χ v => ((χ n : Circle) : ℂ) • v := by
  classical
  intro d σ S hS n
  obtain ⟨U, hU⟩ := S.rep_symbol (σ.splitting n)
  refine ⟨(continuous_subtype_val.comp ((BrillouinTorus.continuous_value n).comp
    continuous_fst)).smul continuous_snd, fun a v l => ?_, hU.continuous_op, hU.op_add,
    fun z f => ?_, fun χ v w => smul_add _ v w, fun χ z v => by simp [signConj, smul_comm z]⟩
  rotate_left
  · refine (hU.op_smul z f).trans ?_
    rw [σ.rightHom_splitting, σ.antiunitary_translation n n.2, map_one]
    rfl
  obtain ⟨w, hw⟩ := frame_surjective S hS (σ.point a v)
  have hp : S.projOp (σ.point a v) = σ.point a v := hw ▸ projOp_frame S w
  show (S.frame (S.rep (σ.splitting n) (Function.invFun S.frame (S.projOp (σ.point a v)))) :
    σ.translations → EuclideanSpace ℂ (Fin S.rank)) l = _
  rw [hp, ← hw, Function.leftInverse_invFun S.frame.injective w, S.frame_translation, hw,
    point_apply]
  simp only [inv_one, σ.momentumAct_one, smul_smul, ← Circle.coe_mul]
  rw [show (fun χ : σ.Torus => ((χ n * χ a : Circle) : ℂ) • v) =
      fun χ : σ.Torus => ((χ (n * a) : Circle) : ℂ) • v from funext fun χ =>
    congrArg (fun z : Circle => (z : ℂ) • v)
      (MonoidHom.map_mul (χ : σ.translations →* Circle) n a).symm,
    fourierCoefficient_character]
  refine if_congr ?_ rfl rfl
  rw [inv_mul_eq_iff_eq_mul]

/-- No state is fixed by all translations. -/
theorem no_fixed_state (S : LatticeSystem σ) (hd : 0 < d) (v : S.space)
    (hv : ∀ n : σ.translations, S.rep (σ.splitting n) v = v) : v = 0 :=
  S.eq_zero_of_translation_fixed hd v hv

/-- **One gap `α` along a homotopy**: joining gapped systems through Hamiltonians is the same as
joining them with a common two-sided bound. -/
theorem homotopic_iff_gap (P Q : GappedSystem σ) :
    P.Homotopic Q ↔ ∃ (S : LatticeSystem σ) (a : unitInterval → S.Hamiltonian),
      Continuous (fun t => (a t).op) ∧
      (∃ α : ℝ, 0 < α ∧
        ∀ t v, α * ‖v‖ ^ 2 ≤ ‖(a t).op v‖ ^ 2 ∧ ‖(a t).op v‖ ^ 2 ≤ α⁻¹ * ‖v‖ ^ 2) ∧
      P = ⟨S, a 0⟩ ∧ Q = ⟨S, a 1⟩ :=
  GappedSystem.homotopic_iff_exists_gap P Q

/-- The same for pairs. -/
theorem pair_homotopic_iff_gap (P Q : InsulatorPair σ) :
    P.Homotopic Q ↔ ∃ (S : LatticeSystem σ) (h : S.IsFree) (a b : unitInterval → S.Hamiltonian),
      Continuous (fun t => (a t).op) ∧ Continuous (fun t => (b t).op) ∧
      (∃ α : ℝ, 0 < α ∧ ∀ t v,
        (α * ‖v‖ ^ 2 ≤ ‖(a t).op v‖ ^ 2 ∧ ‖(a t).op v‖ ^ 2 ≤ α⁻¹ * ‖v‖ ^ 2) ∧
          α * ‖v‖ ^ 2 ≤ ‖(b t).op v‖ ^ 2 ∧ ‖(b t).op v‖ ^ 2 ≤ α⁻¹ * ‖v‖ ^ 2) ∧
      P = ⟨S, h, a 0, b 0⟩ ∧ Q = ⟨S, h, a 1, b 1⟩ :=
  InsulatorPair.homotopic_iff_exists_gap P Q

/-- **A free pair may have a projection that varies**, so freeness is no condition on the
embedding. -/
theorem exists_pair_nonconstant : ∃ (d : ℕ) (σ : LatticeSymmetry d) (P : InsulatorPair σ)
    (χ χ' : σ.Torus), P.system.proj χ ≠ P.system.proj χ' := by
  obtain ⟨d, σ, S, hS, H, h⟩ := exists_free_hamiltonian_nonconstant
  exact ⟨d, σ, ⟨S, hS, H, H⟩, h⟩

/-- Combinations of Hamiltonians have continuous symbols. -/
theorem exists_symbol_combination (S : LatticeSystem σ) (H K : S.Hamiltonian) (r t : ℂ) :
    ∃ U : C(σ.Torus, EuclideanSpace ℂ (Fin S.rank) →L[ℂ] EuclideanSpace ℂ (Fin S.rank)),
      σ.HasBlochSymbol 1 (S.inFrame (r • H.op + t • K.op)) fun χ => U χ := by
  obtain ⟨U, hU⟩ := H.symbol
  obtain ⟨V, hV⟩ := K.symbol
  have hA : S.inFrame (r • H.op + t • K.op) =
      fun f => r • S.inFrame H.op f + t • S.inFrame K.op f := funext fun f => by
    simp only [LatticeSystem.inFrame, Pi.add_apply, Pi.smul_apply, map_add, map_smul]
  refine ⟨r • U + t • V, (r • U + t • V).continuous.fst'.clm_apply continuous_snd, fun n v l => ?_,
    hA ▸ (hU.continuous_op.const_smul r).add (hV.continuous_op.const_smul t), fun f f' => ?_,
    fun z f => ?_, fun χ => map_add ((r • U + t • V) χ),
    fun χ z v => by simp [signConj, smul_comm z]⟩
  rotate_left
  · rw [hA]
    show r • S.inFrame H.op (f + f') + t • S.inFrame K.op (f + f') = _
    rw [hU.op_add, hV.op_add, smul_add, smul_add, add_add_add_comm]
  · rw [hA]
    show r • S.inFrame H.op (z • f) + t • S.inFrame K.op (z • f) = _
    rw [hU.op_smul, hV.op_smul, smul_add, smul_comm r, smul_comm t]
  have e : (S.inFrame (r • H.op + t • K.op) (σ.point n v) :
      σ.translations → EuclideanSpace ℂ (Fin S.rank)) l =
      r • (S.inFrame H.op (σ.point n v) : σ.translations → EuclideanSpace ℂ (Fin S.rank)) l +
        t • (S.inFrame K.op (σ.point n v) : σ.translations → EuclideanSpace ℂ (Fin S.rank)) l := by
    simp only [LatticeSystem.inFrame,
      map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply]
  have hint : ∀ W : C(σ.Torus, EuclideanSpace ℂ (Fin S.rank) →L[ℂ] EuclideanSpace ℂ (Fin S.rank)),
      IntegrableOn (fun k => (((BrillouinTorus.ofAngles σ.basis k l : Circle)⁻¹ : Circle) : ℂ) •
        W (BrillouinTorus.ofAngles σ.basis k)
          (((BrillouinTorus.ofAngles σ.basis k n : Circle) : ℂ) • v))
        (Set.Icc (0 : Fin d → ℝ) 1) := fun W => by
    refine ContinuousOn.integrableOn_compact isCompact_Icc (Continuous.continuousOn ?_)
    have hk := continuous_ofAngles σ
    exact (continuous_subtype_val.comp ((BrillouinTorus.continuous_value l).comp hk).inv).smul
      ((W.continuous.comp hk).clm_apply ((continuous_subtype_val.comp
        ((BrillouinTorus.continuous_value n).comp hk)).smul continuous_const))
  rw [e, hU.2, hV.2]
  simp only [inv_one, σ.momentumAct_one, LatticeSymmetry.fourierCoefficient]
  rw [← integral_smul, ← integral_smul]
  refine (integral_add ((hint U).smul r) ((hint V).smul t)).symm.trans ?_
  refine setIntegral_congr_fun measurableSet_Icc fun k _ => ?_
  simp [smul_comm r, smul_comm t, smul_add]

/-- **A system has one graded Bloch bundle**: any two are isomorphic, by linear maps of the fibres
that are continuous with their inverses and commute with the gradations and the symmetries. -/
theorem exists_blochTransform_equiv : ∀ {d : ℕ} {σ : LatticeSymmetry d} {P : GappedSystem σ}
    {T T' : GradedTwistedBundle σ.twist (.trivial _)},
    P.IsBlochTransform T → P.IsBlochTransform T' →
      ∃ f : ∀ χ, T.bundle.E χ ≃ₗ[ℂ] T'.bundle.E χ,
        Continuous (fun p : Bundle.TotalSpace ℂ T.bundle.E =>
          (⟨p.proj, f p.proj p.snd⟩ : Bundle.TotalSpace ℂ T'.bundle.E)) ∧
        Continuous (fun p : Bundle.TotalSpace ℂ T'.bundle.E =>
          (⟨p.proj, (f p.proj).symm p.snd⟩ : Bundle.TotalSpace ℂ T.bundle.E)) ∧
        (∀ χ v, f χ (T.grading.toFun χ v) = T'.grading.toFun χ (f χ v)) ∧
        ∀ (e : σ.twist.extension.carrier) {χ χ' : σ.twist.space}
          (h : χ' = σ.twist.act (σ.twist.extension.ext.rightHom e) χ) (v : T.bundle.E χ),
          f χ' (T.op e h v) = T'.op e h (f χ v) := by
  intro d σ P T T' h h'
  obtain ⟨f, hf, hg⟩ := (P.iso_of_isBlochTransform h).trans (P.iso_of_isBlochTransform h').symm
  exact ⟨f, hf.continuous, hf.continuous_symm, hg, hf.map_op⟩

/-- **Trivial pairs vanish**: two Hamiltonians with all levels empty differ by a deformation. -/
theorem positive_pair_eq_zero : ∀ {σ : LatticeSymmetry 0} (P : InsulatorPair σ),
    (∀ v, v ≠ 0 → 0 < (⟪v, P.first.op v⟫_ℂ).re) → (∀ v, v ≠ 0 → 0 < (⟪v, P.second.op v⟫_ℂ).re) →
      TopologicalPhases.mk P = 0 := by
  intro σ P h₁ h₂
  have := point_space P.system
  have hu : ∀ t : unitInterval, IsUnit
      (((1 - t : ℝ) : ℂ) • P.first.op + ((t : ℝ) : ℂ) • P.second.op) := fun t => by
    have hinj : Function.Injective
        (((1 - t : ℝ) : ℂ) • P.first.op + ((t : ℝ) : ℂ) • P.second.op).toLinearMap := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => by_contra fun hne => ?_
      have e := congrArg (fun w => (⟪v, w⟫_ℂ).re) hv
      simp [inner_add_right, inner_smul_right, -Complex.coe_smul] at e
      rcases eq_or_lt_of_le t.2.1 with ht | ht
      · rw [← ht] at e
        simp at e
        linarith [h₁ v hne]
      · nlinarith [h₁ v hne, h₂ v hne, t.2.2]
    exact ContinuousLinearMap.isUnit_iff_bijective.2
      ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  let a : unitInterval → P.system.Hamiltonian := fun t =>
    { op := ((1 - t : ℝ) : ℂ) • P.first.op + ((t : ℝ) : ℂ) • P.second.op
      isSymmetric := fun v w => by
        simp [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, -Complex.coe_smul]
        rw [show ⟪P.first.op v, w⟫_ℂ = ⟪v, P.first.op w⟫_ℂ from P.first.isSymmetric v w,
          show ⟪P.second.op v, w⟫_ℂ = ⟪v, P.second.op w⟫_ℂ from P.second.isSymmetric v w]
      isUnit := hu t
      rep_comm := fun e v => by
        have hs : ∀ (r : ℝ) (w : P.system.space),
            P.system.rep e ((r : ℂ) • w) = (r : ℂ) • P.system.rep e w := fun r w => by
          rw [Complex.coe_smul, map_smul, Complex.coe_smul]
        simp only [add_apply, smul_apply, map_add, hs,
          P.first.rep_comm, P.second.rep_comm, smul_add, smul_comm ((_ : ℝ) : ℂ)]
      symbol := exists_symbol_combination P.system P.first P.second _ _ }
  have ha : Continuous fun t => (a t).op :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)).smul
      continuous_const).add
      ((Complex.continuous_ofReal.comp continuous_subtype_val).smul continuous_const)
  have e₀ : a 0 = P.first := by
    cases hF : P.first
    simp [a, hF]
  have e₁ : a 1 = P.second := by
    cases hF : P.second
    simp [a, hF]
  rw [mk_homotopic (Q := ⟨P.system, P.isFree, P.second, P.second⟩)
    ⟨P.system, P.isFree, a, fun _ => P.second, ha, continuous_const,
      by rw [e₀], by rw [e₁]⟩]
  exact mk_equal _ rfl

/-- **Class AII over a point**: the phases are the integers, the number of Kramers doublets. -/
theorem phases_AII_point (σ : LatticeSymmetry 0) (h : σ.IsProductWithClass (.real .AII)) :
    Nonempty (TopologicalPhases σ ≃+ ℤ) :=
  σ.topologicalPhases_AII_point h

/-- **Class D over a point**: the parity. -/
theorem phases_D_point (σ : LatticeSymmetry 0) (h : σ.IsProductWithClass (.real .D)) :
    Nonempty (TopologicalPhases σ ≃+ ZMod 2) :=
  σ.topologicalPhases_D_point h

/-- **Class BDI on the line**: the Majorana chains give the integers. -/
theorem phases_BDI_line (σ : LatticeSymmetry 1) (h : σ.IsProductWithClass (.real .BDI)) :
    Nonempty (TopologicalPhases σ ≃+ ℤ × ZMod 2) :=
  σ.topologicalPhases_BDI_line h

end Moving

/-! ### A value of the groups -/

section Values

attribute [local instance 2000] ZMod.commRing CommRing.toRing CommSemiring.toSemiring
  CommRing.toCommSemiring

open FreeFermion in
/-- Insulators of class A on the line: the phases, and the K-group of the circle, are `ℤ`, the
number of filled bands. -/
theorem topologicalPhases_line : ∀ σ : LatticeSymmetry 1, σ.IsProductWithClass .A →
    Nonempty (TopologicalPhases σ ≃+ ℤ) ∧ Nonempty (KaroubiK σ.twist ≃+ ℤ) := by
  intro σ h
  obtain ⟨Φ, -⟩ := TopologicalPhases.exists_addEquiv_karoubiK (σ := σ)
  obtain ⟨-, ⟨b⟩, -⟩ := LatticeSymmetry.karoubiK_classGroups_complex h (s := 0) rfl
  let G := fun j : Fin 2 => higherK ((0 : ZMod 2) - ((j : ℕ) : ZMod 2)).val PUnit.{1} ∅
  obtain ⟨e₀⟩ : Nonempty (G 0 ≃+ ℤ) :=
    (nonempty_higherK_point _).elim fun e => ((pointPhases_complexClass _).1 rfl).map e.trans
  have h₁ : Subsingleton (G 1) :=
    (nonempty_higherK_point _).elim fun e =>
      have := (pointPhases_complexClass
        (((((0 : ZMod 2) - (((1 : Fin 2) : ℕ) : ZMod 2)).val : ℕ)) : ZMod 2)).2 rfl
      e.toEquiv.subsingleton
  let ev : ((j : Fin 2) → Fin (Nat.choose 1 j) → G j) ≃+ ℤ :=
    { toFun := fun f => e₀ (f 0 ⟨0, Nat.one_pos⟩)
      invFun := fun n j => Fin.cases (motive := fun j => Fin (Nat.choose 1 j) → G j)
        (fun _ => e₀.symm n) (fun i _ => (Fin.fin_one_eq_zero i ▸ 0)) j
      left_inv := fun f => funext fun j => funext fun k => by
        fin_cases j
        · have hk : k = ⟨0, Nat.one_pos⟩ := Fin.fin_one_eq_zero _
          subst hk
          exact e₀.symm_apply_apply _
        · exact h₁.elim _ _
      right_inv := fun n => e₀.apply_symm_apply n
      map_add' := fun f g => map_add e₀ _ _ }
  exact ⟨⟨(Φ.trans b).trans ev⟩, ⟨b.trans ev⟩⟩

end Values

/-! ### Hopping between neighbours -/

section Hopping

open TwistedSanity (splitExtension)

variable {d m : ℕ} (σ : LatticeSymmetry d)

theorem memℓp_moved (a : σ.translations) (f : σ.LatticeSpace m) :
    Memℓp (fun l => (f : _ → EuclideanSpace ℂ (Fin m)) (a⁻¹ * l)) 2 :=
  memℓp_gen (((lp.memℓp f).summable (by norm_num)).comp_injective (mul_right_injective a⁻¹))

/-- A translation of lattice functions. -/
def moveOp (a : σ.translations) : σ.LatticeSpace m →L[ℂ] σ.LatticeSpace m :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨_, memℓp_moved σ a f⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun f => by
      rw [one_mul]
      refine le_of_eq ?_
      rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
      congr 1
      exact (Equiv.mulLeft a⁻¹).tsum_eq fun l => ‖(f : _ → EuclideanSpace ℂ (Fin m)) l‖ ^ _

theorem moveOp_apply (a : σ.translations) (f : σ.LatticeSpace m) (l : σ.translations) :
    (moveOp σ a f : _ → EuclideanSpace ℂ (Fin m)) l =
      (f : _ → EuclideanSpace ℂ (Fin m)) (a⁻¹ * l) := rfl

theorem norm_moveOp_le (a : σ.translations) : ‖moveOp (m := m) σ a‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem inner_moveOp (a : σ.translations) (f g : σ.LatticeSpace m) :
    ⟪moveOp σ a f, g⟫_ℂ = ⟪f, moveOp σ a⁻¹ g⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  simp only [moveOp_apply, inv_inv]
  refine (Equiv.mulLeft a).tsum_eq (fun l => ⟪(f : _ → EuclideanSpace ℂ (Fin m)) (a⁻¹ * l),
    (g : _ → EuclideanSpace ℂ (Fin m)) l⟫_ℂ) |>.symm.trans (tsum_congr fun l => ?_)
  simp [Equiv.coe_mulLeft]

/-- Three times the identity and the two hoppings to the neighbours along `a`. -/
def hopOp (a : σ.translations) : σ.LatticeSpace m →L[ℂ] σ.LatticeSpace m :=
  (3 : ℂ) • ContinuousLinearMap.id ℂ _ + (moveOp σ a + moveOp σ a⁻¹)

theorem hopOp_isUnit (a : σ.translations) : IsUnit (hopOp (m := m) σ a) := by
  have h : ‖(-(3 : ℂ)⁻¹) • (moveOp σ a + moveOp σ a⁻¹ : σ.LatticeSpace m →L[ℂ] _)‖ < 1 := by
    rw [norm_smul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add (norm_moveOp_le σ a) (norm_moveOp_le σ a⁻¹)))
      (norm_nonneg _)) ?_
    norm_num
  have h₁ := isUnit_one_sub_of_norm_lt_one h
  have e : hopOp (m := m) σ a = algebraMap ℂ _ (3 : ℂ) *
      (1 - (-(3 : ℂ)⁻¹) • (moveOp σ a + moveOp σ a⁻¹)) := by
    rw [hopOp, Algebra.algebraMap_eq_smul_one, smul_one_mul, smul_sub, smul_smul,
      show (3 : ℂ) * -(3 : ℂ)⁻¹ = -1 by norm_num, neg_one_smul, sub_neg_eq_add]
    rfl
  rw [e]
  exact ((IsUnit.mk0 (3 : ℂ) three_ne_zero).map _).mul h₁

open Classical in
theorem hopOp_point (a n l : σ.translations) (v : EuclideanSpace ℂ (Fin m)) :
    (hopOp σ a (σ.point n v) : _ → EuclideanSpace ℂ (Fin m)) l =
      (if l = n then (3 : ℂ) • v else 0) + ((if l = a * n then v else 0) +
        (if l = a⁻¹ * n then v else 0)) := by
  show (3 : ℂ) • (σ.point n v : _ → EuclideanSpace ℂ (Fin m)) l +
    ((σ.point n v : _ → EuclideanSpace ℂ (Fin m)) (a⁻¹ * l) +
      (σ.point n v : _ → EuclideanSpace ℂ (Fin m)) ((a⁻¹)⁻¹ * l)) = _
  simp only [point_apply, smul_ite, smul_zero, inv_inv]
  congr 2
  · exact if_congr inv_mul_eq_iff_eq_mul rfl rfl
  · exact if_congr ⟨fun h => by rw [← h, inv_mul_cancel_left],
      fun h => by rw [h, mul_inv_cancel_left]⟩ rfl rfl



/-- The translation by one step of a chain. -/
abbrev step : (classA 1).translations := (classA 1).basis (Multiplicative.ofAdd fun _ => 1)

theorem step_ne_one : step ≠ 1 := fun h => by
  have h₁ := congrArg (fun x => ((classA 1).basis.symm x).toAdd 0) h
  rw [step, MulEquiv.symm_apply_apply, map_one] at h₁
  exact one_ne_zero h₁

/-- **A chain with hopping to nearest neighbours is an admissible Hamiltonian**: a real-space
matrix of range one, invariant under translations, with the symbol `3 + χ(a) + χ(a)⁻¹`. -/
def hoppingChain : (free (d := 1) 1 bandA).Hamiltonian where
  op := hopOp (classA 1) step
  isSymmetric f g := by
    let f' : (classA 1).LatticeSpace 1 := f
    let g' : (classA 1).LatticeSpace 1 := g
    show ⟪(3 : ℂ) • f' + (moveOp _ step f' + moveOp _ step⁻¹ f'), g'⟫_ℂ =
      ⟪f', (3 : ℂ) • g' + (moveOp _ step g' + moveOp _ step⁻¹ g')⟫_ℂ
    rw [inner_add_left, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
      inner_smul_right, inner_moveOp, inner_moveOp, inv_inv, map_ofNat,
      add_comm (⟪f', moveOp _ step⁻¹ g'⟫_ℂ)]
  isUnit := hopOp_isUnit _ _
  rep_comm := fun e (f : (classA 1).LatticeSpace 1) => lp.ext (funext fun l => by
    show bandA.hom e.2 ((3 : ℂ) • (f : _ → EuclideanSpace ℂ (Fin 1)) _ + (_ + _)) =
      (((1 : ℤˣ) : ℤ) : ℂ) • ((3 : ℂ) • bandA.hom e.2 _ + (bandA.hom e.2 _ + bandA.hom e.2 _))
    rw [map_add, map_add, bandA.hom_smul]
    simp only [Units.val_one, Int.cast_one, one_smul, inv_inv]
    congr 1
    refine congrArg₂ (· + ·) ?_ ?_ <;>
      refine congrArg (fun x => bandA.hom e.2 ((f : _ → EuclideanSpace ℂ (Fin 1)) x)) ?_ <;>
      simp only [inv_inv, ← mul_assoc] <;> exact congrArg (· * l) (mul_comm _ _))
  symbol := by
    classical
    obtain ⟨U, hU⟩ : ∃ U : C((classA 1).Torus, EuclideanSpace ℂ (Fin 1) →L[ℂ]
        EuclideanSpace ℂ (Fin 1)), ∀ χ v, U χ v = ∑ x ∈ ({1, step, step⁻¹} : Finset _),
          ((χ x : Circle) : ℂ) • ((if x = 1 then (3 : ℂ) else 1) •
            ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 1))) v := by
      refine ⟨⟨fun χ => ∑ x ∈ ({1, step, step⁻¹} : Finset _), ((χ x : Circle) : ℂ) •
        ((if x = 1 then (3 : ℂ) else 1) • ContinuousLinearMap.id ℂ _), ?_⟩,
        fun χ v => by simp only [ContinuousMap.coe_mk, sum_apply, smul_apply]⟩
      exact continuous_finsetSum _ fun x _ => (continuous_eval (classA 1) x).smul continuous_const
    refine ⟨U, ?_⟩
    rw [free_inFrame]
    have h := LatticeSymmetry.hasBlochSymbol_of_finiteRange (σ := classA 1)
      ({1, step, step⁻¹} : Finset _)
      (fun x =>
        (if x = 1 then (3 : ℂ) else 1) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 1)))
      (hopOp (classA 1) step) fun n v l => ?_
    · exact (congrArg (LatticeSymmetry.HasBlochSymbol (classA 1) 1 ⇑(hopOp (classA 1) step))
        (funext fun χ => funext fun v => (hU χ v).symm)).mp h
    · rw [hopOp_point]
      have h1 : step ≠ 1 := step_ne_one
      have h2 : step⁻¹ ≠ 1 := fun h => h1 (inv_eq_one.1 h)
      have h3 : step⁻¹ ≠ step := fun h => by
        have h' := congrArg (fun x => ((classA 1).basis.symm x).toAdd 0) h
        simp [step] at h'
      have e₀ : ∀ x, l = x * n ↔ l * n⁻¹ = x := fun x =>
        (eq_comm.trans eq_mul_inv_iff_mul_eq.symm).trans eq_comm
      by_cases hx : l * n⁻¹ = 1
      · rw [if_pos (mul_inv_eq_one.1 hx), if_neg (fun h => h1 (((e₀ _).1 h).symm.trans hx)),
          if_neg (fun h => h2 (((e₀ _).1 h).symm.trans hx)), hx]
        simp
      · rw [if_neg fun h => hx (mul_inv_eq_one.2 h)]
        by_cases hy : l * n⁻¹ = step
        · rw [if_pos ((e₀ _).2 hy), if_neg (fun h => h3 (((e₀ _).1 h).symm.trans hy)), hy]
          simp [h1]
        · rw [if_neg (fun h => hy ((e₀ _).1 h))]
          by_cases hz : l * n⁻¹ = step⁻¹
          · rw [if_pos ((e₀ _).2 hz), hz]
            simp [h2]
          · rw [if_neg (fun h => hz ((e₀ _).1 h))]
            simp [hx, hy, hz]

/-- **Hopping leaves the site**: some Hamiltonian couples two different sites, so locality is
more than acting on each site alone. -/
theorem exists_offsite_hamiltonian : ∃ (d : ℕ) (σ : LatticeSymmetry d) (S : LatticeSystem σ)
    (H : S.Hamiltonian) (n l : σ.translations) (v : EuclideanSpace ℂ (Fin S.rank)),
    n ≠ l ∧ (S.inFrame H.op (σ.point n v) : _ → EuclideanSpace ℂ (Fin S.rank)) l ≠ 0 := by
  classical
  refine ⟨1, classA 1, free 1 bandA, hoppingChain, 1, step,
    (EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 1)),
    fun h => step_ne_one h.symm, ?_⟩
  rw [free_inFrame]
  show (hopOp (classA 1) step ((classA 1).point 1 (EuclideanSpace.single 0 1)) :
    _ → EuclideanSpace ℂ (Fin 1)) step ≠ 0
  rw [hopOp_point, if_neg step_ne_one, if_pos (mul_one step).symm, if_neg fun h => ?_]
  · simp
  · have h' := congrArg (fun x => ((classA 1).basis.symm x).toAdd 0) h
    simp [step] at h'

end Hopping

/-! ### Flattening and the inverse phase -/

section Deformation

/-- The square of the hopping chain is not the identity: its band has width four. -/
theorem exists_hoppingChain_sq_ne : ∃ v : (free 1 bandA).space,
    hoppingChain.op (hoppingChain.op v) ≠ v := by
  classical
  let w : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 1
  let f : (classA 1).LatticeSpace 1 := (classA 1).point 1 w
  refine ⟨f, fun h => ?_⟩
  change hopOp (classA 1) step (hopOp (classA 1) step f) = f at h
  have h₁ := congrArg (fun g : (classA 1).LatticeSpace 1 =>
    (g : _ → EuclideanSpace ℂ (Fin 1)) 1 0) h
  have hap : ∀ (g : (classA 1).LatticeSpace 1) l,
      (hopOp (classA 1) step g : _ → EuclideanSpace ℂ (Fin 1)) l 0 =
        3 * (g : _ → EuclideanSpace ℂ (Fin 1)) l 0 +
          ((g : _ → EuclideanSpace ℂ (Fin 1)) (step⁻¹ * l) 0 +
            (g : _ → EuclideanSpace ℂ (Fin 1)) (step⁻¹⁻¹ * l) 0) := fun _ _ => rfl
  have s2 : step * step ≠ 1 := fun h' => by
    have h'' := congrArg (fun x => ((classA 1).basis.symm x).toAdd 0) h'
    simp [step] at h''
  simp only [hap, f, point_apply, mul_one, inv_inv] at h₁
  have e : ((fun _ => (1 : ℤ)) : Fin 1 → ℤ) ≠ 0 := fun h' => one_ne_zero (congrFun h' 0)
  simp [w, s2, e, ← mul_inv_rev] at h₁
  norm_num at h₁

/-- **A gapped system need not be flattened**: the chain with hopping has a band of width four. -/
theorem exists_system_not_flat : ∃ (d : ℕ) (σ : LatticeSymmetry d) (P : GappedSystem σ)
    (v : P.system.space), P.hamiltonian.op (P.hamiltonian.op v) ≠ v :=
  ⟨1, classA 1, ⟨free 1 bandA, hoppingChain⟩, exists_hoppingChain_sq_ne⟩

/-- **Nor need the two Hamiltonians of a pair be flattened.** -/
theorem exists_pair_not_flat : ∃ (d : ℕ) (σ : LatticeSymmetry d) (P : InsulatorPair σ)
    (v w : P.system.space),
    P.first.op (P.first.op v) ≠ v ∧ P.second.op (P.second.op w) ≠ w :=
  have ⟨v, h⟩ := exists_hoppingChain_sq_ne
  ⟨1, classA 1, ⟨free 1 bandA, free_isFree 1 bandA, hoppingChain, hoppingChain⟩, v, v, h, h⟩

/-- **Two Hamiltonians on one system need not commute**: levels in two bases a right angle
apart. -/
theorem exists_pair_not_commuting : ∃ (d : ℕ) (σ : LatticeSymmetry d) (P : InsulatorPair σ)
    (v : P.system.space), P.first.op (P.second.op v) ≠ P.second.op (P.first.op v) := by
  classical
  let f : (classA 1).LatticeSpace 2 := (classA 1).point 1 (EuclideanSpace.single 0 1)
  refine ⟨1, classA 1, flatPair (rotatedLevels 0) (rotatedLevels (Real.pi / 2)), f, fun h => ?_⟩
  have h₁ := congrArg (fun g : (classA 1).LatticeSpace 2 =>
    (g : _ → EuclideanSpace ℂ (Fin 2)) 1 1) h
  change ((rotatedLevels 0).op ((rotatedLevels (Real.pi / 2)).op
    ((f : _ → EuclideanSpace ℂ (Fin 2)) 1))) 1 = ((rotatedLevels (Real.pi / 2)).op
    ((rotatedLevels 0).op ((f : _ → EuclideanSpace ℂ (Fin 2)) 1))) 1 at h₁
  rw [show (f : _ → EuclideanSpace ℂ (Fin 2)) 1 = EuclideanSpace.single 0 1 from
    point_self _ _ _] at h₁
  simp [rotatedLevels, diagTwo, swapTwo] at h₁
  norm_num at h₁

/-- **The exchanged pair is the inverse phase**, whatever the two Hamiltonians. -/
theorem phase_swap : ∀ {d : ℕ} {σ : LatticeSymmetry d} (P : InsulatorPair σ),
    TopologicalPhases.mk P + TopologicalPhases.mk ⟨P.system, P.isFree, P.second, P.first⟩ = 0 :=
  fun P => FurtherTheory.BandInsulator.phases_mk_add_mk_swap P

end Deformation

section Cancellation

open TwistedSanity (splitExtension)

/-! ### Flattened systems of a point -/

/-- `n` levels of class A on a site. -/
abbrev levelsSite (n : ℕ) : SiteRep (splitExtension (1 : PUnit.{1} →* ℤˣ)) n :=
  trivialSite 1 (fun _ => rfl) n

/-- The site involution with a given occupied subspace. -/
def occupied {n : ℕ} (N : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    SiteFlat (1 : PUnit.{1} →* ℤˣ) (levelsSite n) where
  op := Nᗮ.reflection.toContinuousLinearEquiv.toContinuousLinearMap
  op_op v := Nᗮ.reflection_reflection v
  symm v w := by
    show ⟪Nᗮ.reflection v, w⟫_ℂ = ⟪v, Nᗮ.reflection w⟫_ℂ
    rw [← Nᗮ.reflection.inner_map_map v, Submodule.reflection_reflection]
  hom_op := fun (e : Circle ⋊[TwistedSanity.signAut (1 : PUnit.{1} →* ℤˣ)] PUnit.{1}) v => by
    show (e.left : ℂ) • Nᗮ.reflection v =
      (((1 : ℤˣ) : ℤ) : ℂ) • Nᗮ.reflection ((e.left : ℂ) • v)
    rw [map_smul, Units.val_one, Int.cast_one, one_smul]

theorem mem_iff_reflection_eq_neg {n : ℕ} (N : Submodule ℂ (EuclideanSpace ℂ (Fin n)))
    (v : EuclideanSpace ℂ (Fin n)) : Nᗮ.reflection v = -v ↔ v ∈ N := by
  rw [Submodule.reflection_orthogonal_apply, neg_inj, Submodule.reflection_eq_self_iff]

/-- **The classifying space of flattened class A systems of a point is the Grassmannian**: the
Hamiltonians on `n` levels that square to one correspond to the subspaces, by the occupied
states. -/
theorem exists_flat_equiv_grassmannian : ∀ n : ℕ,
    ∃ Φ : {H : (free (d := 0) (1 : PUnit.{1} →* ℤˣ) (levelsSite n)).Hamiltonian //
        ∀ f, H.op (H.op f) = f} ≃ Submodule ℂ (EuclideanSpace ℂ (Fin n)),
      ∀ H v, v ∈ Φ H ↔ H.1.op ((classA 0).point 1 v) = -(classA 0).point 1 v := by
  classical
  intro n
  let L : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] (classA 0).LatticeSpace n :=
    (LinearEquiv.ofBijective (atOne (classA 0) n) ⟨atOne_injective n, fun v =>
      ⟨(classA 0).point 1 v, point_self _ 1 v⟩⟩).symm.toLinearMap
  have hL : ∀ v, L v = (classA 0).point 1 v := fun v =>
    atOne_injective n ((LinearEquiv.ofBijective (atOne (classA 0) n) _).apply_symm_apply v
      |>.trans (point_self _ 1 v).symm)
  have hL' : ∀ f, L (atOne (classA 0) n f) = f := fun f =>
    (LinearEquiv.ofBijective (atOne (classA 0) n) _).symm_apply_apply f
  have hin : ∀ v w, ⟪L v, L w⟫_ℂ = ⟪v, w⟫_ℂ := fun v w => by
    rw [lp.inner_eq_tsum, tsum_eq_single (1 : (classA 0).translations)
      fun b hb => absurd (classA_translation_eq_one b) hb, hL, hL, point_self, point_self]
  let E : (free (d := 0) (1 : PUnit.{1} →* ℤˣ) (levelsSite n)).Hamiltonian →
      Submodule ℂ (EuclideanSpace ℂ (Fin n)) := fun H =>
    LinearMap.eqLocus (H.op.toLinearMap.comp L) (-L)
  have hE : ∀ H v, v ∈ E H ↔ H.op (L v) = -L v := fun H v => Iff.rfl
  refine ⟨⟨fun H => E H.1, fun N => ⟨(occupied N).hamiltonian, fun f => lp.ext (funext fun l =>
    (occupied N).op_op _)⟩, fun H => ?_, fun N => ?_⟩, fun H v => by rw [← hL]; rfl⟩
  · refine Subtype.ext (FurtherTheory.BandInsulator.hamiltonian_ext
      (ContinuousLinearMap.ext fun f => ?_))
    obtain ⟨H, hH⟩ := H
    let N := E H
    let K : (classA 0).LatticeSpace n →L[ℂ] (classA 0).LatticeSpace n := H.op
    have hKK : ∀ g, K (K g) = g := hH
    have hKs : ∀ g h, ⟪K g, h⟫_ℂ = ⟪g, K h⟫_ℂ := fun g h => H.isSymmetric g h
    have hKE : ∀ w, w ∈ N ↔ K (L w) = -L w := hE H
    let v : EuclideanSpace ℂ (Fin n) := atOne (classA 0) n f
    let T : EuclideanSpace ℂ (Fin n) := atOne (classA 0) n (K f)
    have hT : L T = K (L v) := (hL' (K f)).trans (congrArg K (hL' f).symm)
    have ha : v - T ∈ N := (hKE _).2 (by
      rw [map_sub, map_sub, hT, hKK]
      exact (neg_sub _ _).symm)
    have hb : v + T ∈ Nᗮ := (Submodule.mem_orthogonal _ _).2 fun w hw => by
      have e : ⟪L w, K (L v)⟫_ℂ = -⟪L w, L v⟫_ℂ := by
        rw [← hKs, (hKE w).1 hw, inner_neg_left]
      rw [inner_add_right, ← hin, ← hin, hT, e, add_neg_cancel]
    have e₁ : Nᗮ.reflection (v - T) = -(v - T) := (mem_iff_reflection_eq_neg N _).2 ha
    have e₂ : Nᗮ.reflection (v + T) = v + T := (Nᗮ.reflection_eq_self_iff _).2 hb
    refine atOne_injective n (?_ : Nᗮ.reflection v = T)
    rw [show v = (2 : ℂ)⁻¹ • ((v - T) + (v + T)) by module, map_smul, map_add, e₁, e₂]
    module
  · refine SetLike.ext fun v => (hE _ v).trans ?_
    rw [hL, ← mem_iff_reflection_eq_neg N v]
    have e : (occupied N).hamiltonian.op ((classA 0).point 1 v) =
        L (Nᗮ.reflection v) := (latticeOp_point (occupied N) 1 v).trans (hL _).symm
    rw [e, ← hL, ← map_neg]
    exact (Function.LeftInverse.injective (g := atOne (classA 0) n) fun x =>
      (congrArg (atOne (classA 0) n) (hL x)).trans (point_self _ 1 x)).eq_iff

/-! ### Cancellation -/

open FurtherTheory.BandInsulator in
/-- **Spectral flattening**: every gapped system is deformed, along the segment and without closing
the gap, into one with spectrum `±1` on the same system. -/
theorem crystallineSystem_flattening : ∀ {d : ℕ} {σ : LatticeSymmetry d} (P : GappedSystem σ),
    ∃ F : P.system.Hamiltonian, (∀ v, F.op (F.op v) = v) ∧
      (∀ v, F.op (P.hamiltonian.op v) = P.hamiltonian.op (F.op v)) ∧
      (∀ t : unitInterval,
        IsUnit ((1 - (t : ℝ) : ℂ) • P.hamiltonian.op + ((t : ℝ) : ℂ) • F.op)) ∧
      P.Homotopic ⟨P.system, F⟩ :=
  fun P => exists_flattening P

open FurtherTheory.BandInsulator in
/-- **Every gapped system cancels against its negative** in twisted K-theory: on the same space,
with the opposite Hamiltonian and an element over `g` acting with the sign `φ g * c g`. -/
theorem crystallineSystem_cancel : ∀ {d : ℕ} {σ : LatticeSymmetry d} (P : GappedSystem σ),
    ∃ (Q R : GappedSystem σ) (u : P.system.space ≃ₗᵢ[ℂ] Q.system.space),
      (∀ v, Q.hamiltonian.op (u v) = -u (P.hamiltonian.op v)) ∧
      (∀ e v, Q.system.rep e (u v) =
        (((σ.antiunitary (σ.extension.ext.rightHom e) *
          σ.hamiltonian (σ.extension.ext.rightHom e) : ℤˣ) : ℤ) : ℂ) • u (P.system.rep e v)) ∧
      R.IsDirectSum P Q ∧ ∀ T, R.IsBlochTransform T → KaroubiK.ofGraded T = 0 := by
  intro d σ P
  obtain ⟨κ, hκ, -⟩ := PhasesModOdd.exists_toKaroubiK (σ := σ)
  have h₁ : (1 : ℝ) ^ 2 + 0 ^ 2 = 1 := by norm_num
  have hR := isDirectSum_turned P.hamiltonian h₁
  refine ⟨⟨_, negated P.hamiltonian⟩, _, LinearIsometryEquiv.refl ℂ _, fun _ => rfl,
    fun e v => (Int.cast_smul_eq_zsmul ℂ _ _).symm, hR, fun T hT => ?_⟩
  rw [← hκ _ T hT, PhasesModOdd.mk_of_isDirectSum hR, mk_add_mk_negated, map_zero]

open FurtherTheory.BandInsulator in
/-- **`H ⊕ -H` forgets `H`**: any two such sums on one system are homotopic to one system. -/
theorem sum_negative_forgets : ∀ {d : ℕ} {σ : LatticeSymmetry d} (S : LatticeSystem σ)
    (H H' : S.Hamiltonian), ∃ Q Q' R R' R₀ : GappedSystem σ,
      R.IsDirectSum ⟨S, H⟩ Q ∧ R'.IsDirectSum ⟨S, H'⟩ Q' ∧
      R.Homotopic R₀ ∧ R'.Homotopic R₀ :=
  fun S H H' => ⟨⟨_, negated H⟩, ⟨_, negated H'⟩,
    ⟨double S, turned H (a := 1) (b := 0) (by norm_num)⟩,
    ⟨double S, turned H' (a := 1) (b := 0) (by norm_num)⟩,
    ⟨double S, turned H (a := 0) (b := 1) (by norm_num)⟩,
    isDirectSum_turned H _, isDirectSum_turned H' _, homotopic_turned H H _ _,
    homotopic_turned H' H _ _⟩

open FurtherTheory.BandInsulator in
/-- **Every pair of insulators cancels against the pair of negative Hamiltonians**, whatever the
Hamiltonians: `X` against `-X`. -/
theorem insulatorPair_cancel : ∀ {d : ℕ} {σ : LatticeSymmetry d} (P : InsulatorPair σ),
    ∃ (Q : InsulatorPair σ) (u : P.system.space ≃ₗᵢ[ℂ] Q.system.space),
      (∀ v, Q.first.op (u v) = -u (P.first.op v)) ∧
      (∀ v, Q.second.op (u v) = -u (P.second.op v)) ∧
      TopologicalPhases.mk P + TopologicalPhases.mk Q = 0 :=
  fun P => ⟨negatedPair P, LinearIsometryEquiv.refl ℂ _, fun _ => rfl, fun _ => rfl,
    mk_add_mk_negatedPair P⟩

open FurtherTheory.BandInsulator in
/-- **Homotopic systems have one phase.** -/
theorem phase_homotopic : ∀ {d : ℕ} {σ : LatticeSymmetry d} (P Q : GappedSystem σ),
    P.Homotopic Q → PhaseGroup.mk P = PhaseGroup.mk Q :=
  fun _ _ => phase_mk_eq_of_homotopic

/-- The class of a formal sum of systems is the sum of their phases. -/
theorem phase_formal_sum : ∀ {d : ℕ} {σ : LatticeSymmetry d}
    (a : FreeAbelianGroup (GappedSystem σ)),
      (QuotientAddGroup.mk a : PhaseGroup σ) =
        FreeAbelianGroup.lift PhaseGroup.mk a := by
  intro d σ a
  exact DFunLike.congr_fun (FreeAbelianGroup.lift_ext (QuotientAddGroup.mk' _ :
    FreeAbelianGroup (GappedSystem σ) →+ PhaseGroup σ) _ fun P =>
      (FreeAbelianGroup.lift_apply_of (PhaseGroup.mk (σ := σ)) P).symm) a

open FurtherTheory.BandInsulator in
/-- **Stable equivalence**: two systems have one phase exactly if a homotopy joins them after
augmentation by a common system. -/
theorem phase_eq_iff : ∀ {d : ℕ} {σ : LatticeSymmetry d} (P Q : GappedSystem σ),
    PhaseGroup.mk P = PhaseGroup.mk Q ↔ ∃ Y A B : GappedSystem σ,
      A.IsDirectSum P Y ∧ B.IsDirectSum Q Y ∧ A.Homotopic B :=
  fun _ _ => phase_mk_eq_mk_iff

open FurtherTheory.BandInsulator in
/-- **Isomorphic systems have one phase**: an isometry between their spaces with a continuous Bloch
symbol carries the representation and the Hamiltonian of one to those of the other. -/
theorem phase_eq_of_equiv : ∀ {d : ℕ} {σ : LatticeSymmetry d} (P Q : GappedSystem σ)
    (u : P.system.space ≃ₗᵢ[ℂ] Q.system.space),
    (∀ g v, u (P.system.rep g v) = Q.system.rep g (u v)) →
    (∀ v, u (P.hamiltonian.op v) = Q.hamiltonian.op (u v)) →
    (∃ U, σ.HasBlochSymbol 1
      (fun f => Q.system.frame (u (Function.invFun P.system.frame (P.system.projOp f)))) U) →
    PhaseGroup.mk P = PhaseGroup.mk Q :=
  fun _ _ => phase_mk_eq_of_equiv

open FurtherTheory.BandInsulator in
/-- **A path may move the representation** together with the Hamiltonian: its ends have one phase,
so fixing the representation along a homotopy loses nothing. -/
theorem phase_eq_of_moving : ∀ {d : ℕ} {σ : LatticeSymmetry d} (S : LatticeSystem σ)
    (r : unitInterval → Representation S), (∀ e, Continuous fun t => (r t).rep e) →
    ∀ A : unitInterval → S.space →L[ℂ] S.space, Continuous A →
    ∀ H : ∀ t, (r t).system.Hamiltonian, (∀ t, (H t).op = A t) →
    PhaseGroup.mk ⟨(r 0).system, H 0⟩ = PhaseGroup.mk ⟨(r 1).system, H 1⟩ :=
  fun _ _ hr _ hA H hH => phase_mk_eq_of_moving hr hA H hH

open FurtherTheory.BandInsulator in
/-- **The phases are the differences of systems**: one phase relative to another. -/
theorem exists_phase_sub : ∀ {d : ℕ} {σ : LatticeSymmetry d} (a : PhaseGroup σ),
    ∃ P Q : GappedSystem σ, a = PhaseGroup.mk P - PhaseGroup.mk Q :=
  fun a => exists_eq_phase_sub a

open FurtherTheory.BandInsulator in
/-- **Only the empty system has phase zero**: trivial systems are forgotten by the reduction. -/
theorem phase_eq_zero_iff : ∀ {d : ℕ} {σ : LatticeSymmetry d} (P : GappedSystem σ),
    PhaseGroup.mk P = 0 ↔ ∀ v : P.system.space, v = 0 :=
  fun _ => phase_mk_eq_zero_iff.trans
    ⟨fun _ v => Subsingleton.elim v 0, fun h => ⟨fun v w => (h v).trans (h w).symm⟩⟩

/-- In dimension zero there is one momentum. -/
theorem momentum_unique (χ χ' : (classA 0).twist.space) : χ = χ' :=
  DFunLike.ext (F := (classA 0).Torus) χ χ' fun n => by
    rw [translation_eq_one n]
    exact (MonoidHom.map_one (χ : _ →* Circle)).trans (MonoidHom.map_one (χ' : _ →* Circle)).symm

open FurtherTheory.BandInsulator in
/-- **Without symmetry over one momentum a phase is a pair of integers**: two systems have one phase
exactly if they agree in the numbers of levels above and below zero. -/
theorem exists_phase_addEquiv_levels : ∃ Φ : PhaseGroup (classA 0) ≃+ ℤ × ℤ,
    ∀ (P : GappedSystem (classA 0)) (T : GradedTwistedBundle (classA 0).twist (.trivial _))
      (χ : (classA 0).twist.space), P.IsBlochTransform T → Φ (PhaseGroup.mk P) =
        ((Module.finrank ℂ (Module.End.eigenspace (T.grading.toFun χ) 1) : ℤ),
          (Module.finrank ℂ (Module.End.eigenspace (T.grading.toFun χ) (-1)) : ℤ)) := by
  have : Subsingleton (classA 0).sym := ⟨fun a b => Prod.ext (Subsingleton.elim _ _) rfl⟩
  let χ₀ : (classA 0).twist.space := BrillouinTorus.ofAngles (classA 0).basis 0
  refine ⟨AddEquiv.ofBijective (phaseLevels χ₀) (bijective_phaseLevels χ₀), fun P T χ hT => ?_⟩
  obtain rfl := momentum_unique χ χ₀
  exact phaseLevels_of_isBlochTransform hT χ₀

open FurtherTheory.BandInsulator in
/-- **A pair of Hamiltonians gives the difference of their phases**, and if no symmetry reverses the
sign of the Hamiltonian, the group of topological phases consists of these relative phases. -/
theorem exists_relative_phases : ∀ {d : ℕ} (σ : LatticeSymmetry d),
    ∃ f : TopologicalPhases σ →+ PhaseGroup σ,
      (∀ P : InsulatorPair σ, f (TopologicalPhases.mk P) =
        PhaseGroup.mk ⟨P.system, P.first⟩ - PhaseGroup.mk ⟨P.system, P.second⟩) ∧
      ((∀ g, σ.hamiltonian g = 1) → Function.Injective f) :=
  fun σ => ⟨relativePhase σ, relativePhase_mk, injective_relativePhase⟩

open FurtherTheory.BandInsulator in
/-- **The integer of insulators at a point**: the number of filled levels is additive on phases and
identifies the relative phases, the differences of two Hamiltonians on one system, with `ℤ`. -/
theorem exists_filled_levels : ∃ (f : TopologicalPhases (classA 0) →+ PhaseGroup (classA 0))
    (N : PhaseGroup (classA 0) →+ ℤ), Function.Bijective (N.comp f) ∧
      (∀ P : InsulatorPair (classA 0), f (TopologicalPhases.mk P) =
        PhaseGroup.mk ⟨P.system, P.first⟩ - PhaseGroup.mk ⟨P.system, P.second⟩) ∧
      ∀ (P : GappedSystem (classA 0)) (T : GradedTwistedBundle (classA 0).twist (.trivial _))
        (χ : (classA 0).twist.space), P.IsBlochTransform T → N (PhaseGroup.mk P) =
          (Module.finrank ℂ (Module.End.eigenspace (T.grading.toFun χ) (-1)) : ℤ) := by
  have : Subsingleton (classA 0).sym := ⟨fun a b => Prod.ext (Subsingleton.elim _ _) rfl⟩
  let χ₀ : (classA 0).twist.space := BrillouinTorus.ofAngles (classA 0).basis 0
  let N : PhaseGroup (classA 0) →+ ℤ := (AddMonoidHom.snd ℤ ℤ).comp (phaseLevels χ₀)
  have hN : ∀ (P : GappedSystem (classA 0))
      (T : GradedTwistedBundle (classA 0).twist (.trivial _)) (χ : (classA 0).twist.space),
      P.IsBlochTransform T → N (PhaseGroup.mk P) =
        (Module.finrank ℂ (Module.End.eigenspace (T.grading.toFun χ) (-1)) : ℤ) :=
    fun P T χ hT => by
      obtain rfl := momentum_unique χ χ₀
      exact congrArg Prod.snd (phaseLevels_of_isBlochTransform hT χ₀)
  refine ⟨relativePhase _, N, ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun n => ?_⟩,
    relativePhase_mk, hN⟩
  · refine injective_relativePhase (fun _ => rfl) ((bijective_phaseLevels χ₀).injective ?_)
    have h := phaseLevels_relativePhase χ₀ x
    have h2 : (phaseLevels χ₀ (relativePhase _ x)).2 = 0 := hx
    rw [h2, add_zero] at h
    rw [map_zero, map_zero]
    exact Prod.ext h h2
  · refine ⟨n • TopologicalPhases.mk (levelPair 0), ?_⟩
    have h1 := hN _ _ χ₀ (flatSystem_isBlochTransform (d := 0) emptyBand.neg)
    have h2 := hN _ _ χ₀ (flatSystem_isBlochTransform (d := 0) emptyBand)
    have h3 : N (relativePhase _ (TopologicalPhases.mk (levelPair 0))) = 1 := by
      rw [relativePhase_mk, map_sub]
      refine (congrArg₂ (· - ·) h1 h2).trans ?_
      have e1 : Module.End.eigenspace ((emptyBand.neg.gradation (d := 0)).toFun χ₀) (-1) = ⊤ :=
        eq_top_iff.2 fun v _ => Module.End.mem_eigenspace_iff.2 (by rw [neg_one_smul]; rfl)
      have e2 : Module.End.eigenspace ((emptyBand.gradation (d := 0)).toFun χ₀) (-1) = ⊥ := by
        refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
        have h : v = (-1 : ℂ) • v := Module.End.mem_eigenspace_iff.1 hv
        have h' : (2 : ℂ) • v = 0 := by
          rw [← sub_eq_zero.2 h]
          module
        exact (smul_eq_zero.1 h').resolve_left two_ne_zero
      rw [e1, e2, finrank_top, finrank_bot]
      show ((Module.finrank ℂ (Fin 1 → ℂ) : ℕ) : ℤ) - _ = 1
      simp
    show N (relativePhase _ (n • TopologicalPhases.mk (levelPair 0))) = n
    rw [map_zsmul, map_zsmul, h3, zsmul_one, Int.cast_id]

/-! ### Real-space Hamiltonians -/

open FurtherTheory.BandInsulator in
/-- On sites with an on-site symmetry every element carries the state of one cell to one cell. -/
theorem free_site_finite {d : ℕ} {A : Type} [Group A] [Finite A] {φ c : A →* ℤˣ}
    {τ : TwistedExtension φ} {m : ℕ} (ρ : SiteRep τ m)
    (e : (product d φ c τ).extension.carrier) (x : EuclideanSpace ℂ (Fin m)) :
    IsFiniteState ((free (d := d) c ρ).frame
      ((free (d := d) c ρ).rep e ((free (d := d) c ρ).toSpace ((product d φ c τ).point 1 x)))) := by
  have h : (free (d := d) c ρ).toSpace ((product d φ c τ).point 1 x) =
      (product d φ c τ).point 1 x := (free (d := d) c ρ).toSpace_frame _
  rw [h]
  show IsFiniteState (shiftOp c ρ (shiftPart c e) e.2 ((product d φ c τ).point 1 x))
  rw [shiftOp_point]
  exact isFiniteState_point _ _

open FurtherTheory.BandInsulator in
/-- **Local Hamiltonians in real space are Hamiltonians, and suffice**: on sites with an on-site
symmetry, a bounded symmetric admissible gapped operator of finite range is a Hamiltonian, and
every Hamiltonian is deformed into one of finite range without closing the gap. -/
theorem finite_range_both_ways : ∀ {d : ℕ} {A : Type} [Group A] [Finite A] {φ : A →* ℤˣ}
    (c : A →* ℤˣ) {τ : TwistedExtension φ} {m : ℕ} (ρ : SiteRep τ m),
    (∀ X : (free (d := d) c ρ).space →L[ℂ] (free (d := d) c ρ).space,
      (∀ v w, ⟪X v, w⟫_ℂ = ⟪v, X w⟫_ℂ) → IsUnit X →
      (∀ e v, (free (d := d) c ρ).rep e (X v) =
        (((product d φ c τ).hamiltonian ((product d φ c τ).extension.ext.rightHom e) : ℤ) : ℂ) •
          X ((free (d := d) c ρ).rep e v)) →
      (∃ F : Finset (product d φ c τ).translations, ∀ n v l, l * n⁻¹ ∉ F →
        lp.evalCLM ℂ (fun _ : (product d φ c τ).translations => EuclideanSpace ℂ (Fin m)) 2 l
          (X ((product d φ c τ).point n v)) = 0) →
      ∃ H : (free (d := d) c ρ).Hamiltonian, H.op = X) ∧
    ∀ H : (free (d := d) c ρ).Hamiltonian, ∃ H' : (free (d := d) c ρ).Hamiltonian,
      (∃ F : Finset (product d φ c τ).translations, ∀ n v l, l * n⁻¹ ∉ F →
        lp.evalCLM ℂ (fun _ : (product d φ c τ).translations => EuclideanSpace ℂ (Fin m)) 2 l
          (H'.op ((product d φ c τ).point n v)) = 0) ∧
      (⟨free c ρ, H⟩ : GappedSystem (product d φ c τ)).Homotopic ⟨free c ρ, H'⟩ := by
  intro d A _ _ φ c τ m ρ
  have hid : ∀ f, (free (d := d) c ρ).toSpace f = f := fun f =>
    (free (d := d) c ρ).toSpace_frame f
  refine ⟨fun X hs hu hc ⟨F, hF⟩ => exists_hamiltonian_of_finiteRange (fun _ => rfl) X hs hu hc
    ⟨F, fun n x l hl => ?_⟩, fun H => ?_⟩
  · rw [hid]
    exact hF n x l hl
  · obtain ⟨H', ⟨F, hF⟩, hh⟩ :=
      exists_homotopic_finiteRange (fun _ => rfl) (free_site_finite ρ) H
    refine ⟨H', ⟨F, fun n x l hl => ?_⟩, hh⟩
    have := hF n x l hl
    rwa [hid] at this

/-- **The reference of a pair is no fixed trivial insulator**: its energies may be negative. -/
theorem exists_pair_negative_reference : ∃ (d : ℕ) (σ : LatticeSymmetry d) (P : InsulatorPair σ)
    (v : P.system.space), (⟪P.second.op v, v⟫_ℂ).re < 0 := by
  refine ⟨0, classA 0, flatPair emptyBand emptyBand.neg,
    (classA 0).point 1 (EuclideanSpace.single 0 1), ?_⟩
  show (⟪emptyBand.neg.latticeOp ((classA 0).point 1 (EuclideanSpace.single 0 1)),
    (classA 0).point 1 (EuclideanSpace.single 0 1)⟫_ℂ).re < 0
  rw [latticeOp_point, lp.inner_eq_tsum, tsum_eq_single (1 : (classA 0).translations)
    fun b hb => absurd (classA_translation_eq_one b) hb, point_self, point_self]
  simp [SiteFlat.neg, idFlat]

end Cancellation

/-! ### Majorana modes on a lattice -/

section Majorana

open TwistedSanity (splitExtension signAut)

variable {d m : ℕ}

/-- The symmetry of class D: translations and one conjugation that reverses the energy. -/
abbrev classD (d : ℕ) : LatticeSymmetry d :=
  product d (MonoidHom.id ℤˣ) (MonoidHom.id ℤˣ) (splitExtension (MonoidHom.id ℤˣ))

/-- `m` Majorana modes in every cell: the modes are the fixed vectors of the conjugation. -/
abbrev majoranaModes (d m : ℕ) : LatticeSystem (classD d) :=
  free (MonoidHom.id ℤˣ) (realSite m)

/-- The matrix element of `X` from the mode `j` in the cell `n` to the mode `i` in the cell `l`. -/
def matrixElement (X : (classD d).LatticeSpace m →L[ℂ] (classD d).LatticeSpace m)
    (n : (classD d).translations) (j : Fin m) (l : (classD d).translations) (i : Fin m) : ℂ :=
  (X ((classD d).point n (EuclideanSpace.single j 1)) :
    (classD d).translations → EuclideanSpace ℂ (Fin m)) l i

theorem apply_point_eq_sum (X : (classD d).LatticeSpace m →L[ℂ] (classD d).LatticeSpace m)
    (n l : (classD d).translations) (v : EuclideanSpace ℂ (Fin m)) (i : Fin m) :
    (X ((classD d).point n v) : _ → EuclideanSpace ℂ (Fin m)) l i =
      ∑ j, v j * matrixElement X n j l i := by
  classical
  have hv : v = ∑ j, v j • EuclideanSpace.single j (1 : ℂ) := by
    ext k
    simp [Pi.single_apply]
  have hp : (classD d).point n v =
      ∑ j, v j • (classD d).point n (EuclideanSpace.single j (1 : ℂ)) := by
    refine lp.ext (funext fun k => ?_)
    rw [lp.coeFn_sum, Finset.sum_apply, point_apply]
    simp only [lp.coeFn_smul, Pi.smul_apply, point_apply, smul_ite, smul_zero]
    split_ifs
    · exact hv
    · simp
  rw [hp, map_sum, lp.coeFn_sum, Finset.sum_apply]
  simp [matrixElement, map_smul, Finset.sum_apply]

theorem realSite_apply (e : (splitExtension (MonoidHom.id ℤˣ)).carrier)
    (v : EuclideanSpace ℂ (Fin m)) (i : Fin m) :
    (realSite m).hom e v i = ((e : Circle ⋊[signAut (MonoidHom.id ℤˣ)] ℤˣ).left : ℂ) *
      signConj (e : Circle ⋊[signAut (MonoidHom.id ℤˣ)] ℤˣ).right (v i) := by
  show ((e : Circle ⋊[signAut (MonoidHom.id ℤˣ)] ℤˣ).left : ℂ) •
    signHom (conjVec m) _ (e : Circle ⋊[signAut (MonoidHom.id ℤˣ)] ℤˣ).right v i = _
  rcases Int.units_eq_one_or (e : Circle ⋊[signAut (MonoidHom.id ℤˣ)] ℤˣ).right with h | h <;>
    simp [h, signHom, signConj, conjVec]

theorem inner_point_right (f : (classD d).LatticeSpace m) (l : (classD d).translations)
    (v : EuclideanSpace ℂ (Fin m)) :
    ⟪f, (classD d).point l v⟫_ℂ = ⟪(f : _ → EuclideanSpace ℂ (Fin m)) l, v⟫_ℂ := by
  rw [lp.inner_eq_tsum, tsum_eq_single l fun b hb => by
    rw [point_apply, if_neg hb, inner_zero_right], point_self]

theorem inner_point_left (f : (classD d).LatticeSpace m) (l : (classD d).translations)
    (v : EuclideanSpace ℂ (Fin m)) :
    ⟪(classD d).point l v, f⟫_ℂ = ⟪v, (f : _ → EuclideanSpace ℂ (Fin m)) l⟫_ℂ := by
  rw [← inner_conj_symm, inner_point_right, inner_conj_symm]

theorem shift_entry (n l : (classD d).translations)
    (e : (splitExtension (MonoidHom.id ℤˣ)).carrier) (f : (classD d).LatticeSpace m) (i : Fin m) :
    (shiftOp (MonoidHom.id ℤˣ) (realSite m) n e f : _ → EuclideanSpace ℂ (Fin m)) l i =
      ((e : Circle ⋊[signAut (MonoidHom.id ℤˣ)] ℤˣ).left : ℂ) *
        signConj (e : Circle ⋊[signAut (MonoidHom.id ℤˣ)] ℤˣ).right
          ((f : _ → EuclideanSpace ℂ (Fin m)) (n⁻¹ * l) i) :=
  realSite_apply e _ i

/-- **Kitaev's Majorana Hamiltonians are given back**: on `m` Majorana modes in every cell an
operator of finite range is an admissible Hamiltonian exactly if it is invertible, invariant
under translations and `i` times a real skew-symmetric matrix. -/
theorem majorana_hamiltonian_iff
    (X : (classD d).LatticeSpace m →L[ℂ] (classD d).LatticeSpace m)
    (hr : ∃ F : Finset (classD d).translations,
      ∀ n j l, l * n⁻¹ ∉ F → ∀ i, matrixElement X n j l i = 0) :
    (∃ H : (majoranaModes d m).Hamiltonian, H.op = X) ↔
      IsUnit X ∧ ∀ n j l i, matrixElement X n j l i = matrixElement X 1 j (l * n⁻¹) i ∧
        conj (matrixElement X n j l i) = -matrixElement X n j l i ∧
        matrixElement X l i n j = -matrixElement X n j l i := by
  classical
  constructor
  · rintro ⟨H, hH⟩
    let c : (splitExtension (MonoidHom.id ℤˣ)).carrier :=
      (SemidirectProduct.inr (-1 : ℤˣ) : Circle ⋊[signAut (MonoidHom.id ℤˣ)] ℤˣ)
    have hodd : ∀ f, shiftOp (MonoidHom.id ℤˣ) (realSite m) 1 c (X f) =
        -X (shiftOp (MonoidHom.id ℤˣ) (realSite m) 1 c f) := fun f => by
      subst hH
      exact hamiltonian_odd H (1, c) rfl f
    have hinv : ∀ n f, shiftOp (MonoidHom.id ℤˣ) (realSite m) n 1 (X f) =
        X (shiftOp (MonoidHom.id ℤˣ) (realSite m) n 1 f) := fun n f => by
      subst hH
      have hn : shiftPart (MonoidHom.id ℤˣ) ((classD d).splitting n) = n :=
        Subtype.ext (Prod.ext rfl n.2.symm)
      have h := hamiltonian_translation_invariant H n f
      have hrep : ∀ g : (classD d).LatticeSpace m,
          (majoranaModes d m).rep ((classD d).splitting n) g =
            shiftOp (MonoidHom.id ℤˣ) (realSite m) n 1 g := fun g => by
        show shiftOp (MonoidHom.id ℤˣ) (realSite m)
          (shiftPart (MonoidHom.id ℤˣ) ((classD d).splitting n)) 1 g = _
        rw [hn]
      exact (hrep _).symm.trans (h.trans (congrArg H.op (hrep f)))
    have hsymm : ∀ v w, ⟪X v, w⟫_ℂ = ⟪v, X w⟫_ℂ := by
      subst hH
      exact H.isSymmetric
    refine ⟨hH ▸ H.isUnit, fun n j l i => ?_⟩
    have hconj : ∀ n l j i, conj (matrixElement X n j l i) = -matrixElement X n j l i := by
      intro n l j i
      have hfix : shiftOp (MonoidHom.id ℤˣ) (realSite m) 1 c
          ((classD d).point n (EuclideanSpace.single j 1)) =
            (classD d).point n (EuclideanSpace.single j 1) := by
        rw [shiftOp_point, one_mul]
        refine congrArg _ (PiLp.ext fun k => ?_)
        rw [realSite_apply]
        simp [c, signConj, apply_ite conj]
      have h := congrArg (fun f : (classD d).LatticeSpace m =>
        (f : _ → EuclideanSpace ℂ (Fin m)) l i)
        ((hodd ((classD d).point n (EuclideanSpace.single j 1))).trans
          (congrArg (fun f => -X f) hfix))
      have hl := shift_entry 1 l c (X ((classD d).point n (EuclideanSpace.single j 1))) i
      simpa [matrixElement, c, signConj] using hl.symm.trans h
    refine ⟨?_, hconj n l j i, ?_⟩
    · have h := congrArg (fun f : (classD d).LatticeSpace m =>
        (f : _ → EuclideanSpace ℂ (Fin m)) l i)
        ((hinv n ((classD d).point 1 (EuclideanSpace.single j 1))).trans
          (congrArg X (shiftOp_point (MonoidHom.id ℤˣ) (realSite m) n 1 1
            (EuclideanSpace.single j 1))))
      have hl := shift_entry n l 1 (X ((classD d).point 1 (EuclideanSpace.single j 1))) i
      rw [translations_comm (classD d) l n⁻¹]
      rw [show (SemidirectProduct.left (1 : (splitExtension (MonoidHom.id ℤˣ)).carrier) : Circle)
        = 1 from rfl, show (SemidirectProduct.right
          (1 : (splitExtension (MonoidHom.id ℤˣ)).carrier) : ℤˣ) = 1 from rfl] at hl
      simpa [matrixElement, signConj] using (h.symm.trans hl :)
    · rw [← hconj n l j i]
      have h := hsymm ((classD d).point n (EuclideanSpace.single j 1))
        ((classD d).point l (EuclideanSpace.single i 1))
      rw [inner_point_right, inner_point_left, EuclideanSpace.inner_single_right,
        EuclideanSpace.inner_single_left] at h
      simpa [matrixElement] using h.symm
  · rintro ⟨hu, hX⟩
    obtain ⟨F, hF⟩ := hr
    have hsymm : ∀ v w : (classD d).LatticeSpace m, ⟪X v, w⟫_ℂ = ⟪v, X w⟫_ℂ := by
      have hpp : ∀ n v l w, ⟪X ((classD d).point n v), (classD d).point l w⟫_ℂ =
          ⟪(classD d).point n v, X ((classD d).point l w)⟫_ℂ := fun n v l w => by
        rw [inner_point_right, inner_point_left, PiLp.inner_apply, PiLp.inner_apply]
        simp only [RCLike.inner_apply, apply_point_eq_sum, map_sum, map_mul, Finset.mul_sum,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [(hX n j l i).2.1, (hX n j l i).2.2]
        ring
      intro v w
      have h₁ : ∀ l u, ⟪X v, (classD d).point l u⟫_ℂ = ⟪v, X ((classD d).point l u)⟫_ℂ :=
        fun l u => by
          have := (classD d).eq_of_eq_point
            (AddMonoidHom.mk' (fun f => ⟪X f, (classD d).point l u⟫_ℂ)
              fun f g => by simp [inner_add_left])
            (AddMonoidHom.mk' (fun f => ⟪f, X ((classD d).point l u)⟫_ℂ)
              fun f g => by simp [inner_add_left])
            (X.continuous.inner continuous_const) (continuous_id.inner continuous_const)
            fun n x => hpp n x l u
          exact DFunLike.congr_fun this v
      exact DFunLike.congr_fun ((classD d).eq_of_eq_point
        (AddMonoidHom.mk' (fun f => ⟪X v, f⟫_ℂ) fun f g => inner_add_right _ _ _)
        (AddMonoidHom.mk' (fun f => ⟪v, X f⟫_ℂ) fun f g => by simp [inner_add_right])
        (continuous_const.inner continuous_id) (continuous_const.inner X.continuous)
        fun l u => h₁ l u) w
    have hc : ∀ (e : (classD d).extension.carrier) (f : (classD d).LatticeSpace m),
        shiftOp (MonoidHom.id ℤˣ) (realSite m) (shiftPart (MonoidHom.id ℤˣ) e) e.2 (X f) =
          (((classD d).hamiltonian ((classD d).extension.ext.rightHom e) : ℤ) : ℂ) •
            X (shiftOp (MonoidHom.id ℤˣ) (realSite m) (shiftPart (MonoidHom.id ℤˣ) e) e.2 f) := by
      intro e f
      let T := shiftOp (MonoidHom.id ℤˣ) (realSite m) (shiftPart (MonoidHom.id ℤˣ) e) e.2
      let s : ℂ := (((classD d).hamiltonian ((classD d).extension.ext.rightHom e) : ℤ) : ℂ)
      refine DFunLike.congr_fun ((classD d).eq_of_eq_point
        (AddMonoidHom.mk' (fun g => T (X g)) fun g h => by simp only [map_add])
        (AddMonoidHom.mk' (fun g => s • X (T g)) fun g h => by simp only [map_add, smul_add])
        (T.continuous.comp X.continuous) ((X.continuous.comp T.continuous).const_smul s)
        fun a x => ?_) f
      refine lp.ext (funext fun l => PiLp.ext fun i => ?_)
      show (T (X ((classD d).point a x)) : _ → EuclideanSpace ℂ (Fin m)) l i =
        s * (X (T ((classD d).point a x)) : _ → EuclideanSpace ℂ (Fin m)) l i
      rw [shiftOp_point, shift_entry, apply_point_eq_sum, apply_point_eq_sum, map_sum,
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [realSite_apply, (hX (shiftPart _ e * a) j l i).1, (hX a j _ i).1, map_mul]
      have hg : (shiftPart (MonoidHom.id ℤˣ) e)⁻¹ * l * a⁻¹ =
          l * (shiftPart (MonoidHom.id ℤˣ) e * a)⁻¹ := by
        rw [translations_comm (classD d) _ l, mul_assoc, mul_inv_rev,
          translations_comm (classD d) a⁻¹]
      rw [hg]
      show _ = (((e.2 : Circle ⋊[signAut (MonoidHom.id ℤˣ)] ℤˣ).right : ℤ) : ℂ) * _
      rcases Int.units_eq_one_or (e.2 : Circle ⋊[signAut (MonoidHom.id ℤˣ)] ℤˣ).right with h | h
      · simp [h, signConj]
        ring
      · simp [h, signConj, (hX 1 j _ i).2.1]
        ring
    refine (finite_range_both_ways (MonoidHom.id ℤˣ) (realSite m)).1 X hsymm hu hc
      ⟨F, fun n v l hl => PiLp.ext fun i => ?_⟩
    show (X ((classD d).point n v) : _ → EuclideanSpace ℂ (Fin m)) l i = 0
    rw [apply_point_eq_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [hF n j l hl i, mul_zero]

end Majorana

/-! ### Phases on the vectors fixed by a finite group -/

section FixedVectors

open ContinuousLinearMap (rangeDet groupMean)

variable {σ : LatticeSymmetry 0} {A : Type} [Group A] [Fintype A] (ι : A →* σ.extension.carrier)

/-- The determinant of the product of the two Hamiltonians on the real space of the vectors fixed
by a finite group of symmetries. -/
def fixedDet (P : InsulatorPair σ) : ℝ :=
  rangeDet (groupMean (P.system.rep.comp ι)) ((P.second.op * P.first.op).restrictScalars ℝ)

theorem point_space_real (S : LatticeSystem σ) : FiniteDimensional ℝ S.space :=
  have := point_space S
  FiniteDimensional.complexToReal S.space

theorem groupMean_commute_hamiltonian {S : LatticeSystem σ} (H K : S.Hamiltonian) :
    Commute (groupMean (S.rep.comp ι)) ((K.op * H.op).restrictScalars ℝ) :=
  ContinuousLinearMap.groupMean_commute fun a => ContinuousLinearMap.ext fun v => by
    show S.rep (ι a) (K.op (H.op v)) = K.op (H.op (S.rep (ι a) v))
    rw [K.rep_comm, H.rep_comm, map_smul, smul_smul]
    rcases Int.units_eq_one_or (σ.hamiltonian (σ.extension.ext.rightHom (ι a))) with h | h <;>
      simp [h]

theorem hamiltonian_mul_injective {S : LatticeSystem σ} (H K : S.Hamiltonian) :
    Function.Injective ((K.op * H.op).restrictScalars ℝ) :=
  (ContinuousLinearMap.isUnit_iff_bijective.1 (K.isUnit.mul H.isUnit)).1

theorem fixedDet_ne_zero (P : InsulatorPair σ) : fixedDet ι P ≠ 0 :=
  have := point_space_real P.system
  ContinuousLinearMap.rangeDet_ne_zero (ContinuousLinearMap.groupMean_isIdempotentElem _)
    (groupMean_commute_hamiltonian ι _ _) (hamiltonian_mul_injective _ _)

theorem fixedDet_homotopic {P Q : InsulatorPair σ} (h : P.Homotopic Q) :
    fixedDet ι P < 0 ↔ fixedDet ι Q < 0 := by
  obtain ⟨S, hS, a, b, ha, hb, rfl, rfl⟩ := h
  have := point_space_real S
  let f : unitInterval → S.space →L[ℝ] S.space := fun t =>
    ((b t).op * (a t).op).restrictScalars ℝ
  have hf : Continuous f :=
    (ContinuousLinearMap.continuous_restrictScalars ℝ).comp (hb.mul ha)
  exact ContinuousLinearMap.rangeDet_path (f := f)
    (ContinuousLinearMap.groupMean_isIdempotentElem (S.rep.comp ι)) hf
    (fun t => groupMean_commute_hamiltonian ι (a t) (b t))
    fun t => hamiltonian_mul_injective (a t) (b t)

theorem fixedDet_sum {P Q R : InsulatorPair σ} (h : P.IsDirectSum Q R) :
    fixedDet ι P = fixedDet ι Q * fixedDet ι R := by
  obtain ⟨e, ⟨he, -⟩, h₁, h₂⟩ := h
  have := point_space_real Q.system
  have := point_space_real R.system
  refine ContinuousLinearMap.rangeDet_prod
    ((e.toLinearEquiv.trans (WithLp.linearEquiv 2 ℂ _)).restrictScalars ℝ) (fun v => ?_) fun v => ?_
  · have h : ∀ (T : LatticeSystem σ) (v : T.space), groupMean (T.rep.comp ι) v =
        (Fintype.card A : ℝ)⁻¹ • ∑ a, T.rep (ι a) v := fun T v => by
      rw [groupMean, smul_apply, sum_apply]
      rfl
    rw [h, h, h, map_smul, map_sum]
    refine (congrArg _ (Finset.sum_congr rfl fun a _ => congrArg WithLp.ofLp (he (ι a) v))).trans ?_
    exact Prod.ext (congrArg ((Fintype.card A : ℝ)⁻¹ • ·) Prod.fst_sum)
      (congrArg ((Fintype.card A : ℝ)⁻¹ • ·) Prod.snd_sum)
  · show WithLp.ofLp (e (P.second.op (P.first.op v))) = _
    rw [h₂, h₁]
    rfl

theorem fixedDet_equal {P : InsulatorPair σ} (h : P.first = P.second) : 0 ≤ fixedDet ι P := by
  have := point_space_real P.system
  refine ContinuousLinearMap.rangeDet_nonneg (ContinuousLinearMap.groupMean_isIdempotentElem _)
    (groupMean_commute_hamiltonian ι _ _) fun r hr v hv => ?_
  rw [h] at hv
  replace hv : P.second.op (P.second.op v) + (r : ℂ) • v = 0 := hv
  have h₁ := congrArg (fun w => (⟪v, w⟫_ℂ).re) hv
  have h₂ : ⟪v, P.second.op (P.second.op v)⟫_ℂ = ⟪P.second.op v, P.second.op v⟫_ℂ :=
    (P.second.isSymmetric _ _).symm
  have h₃ : ∀ w : P.system.space, (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := fun w =>
    inner_self_eq_norm_sq (𝕜 := ℂ) w
  simp only [inner_add_right, h₂, inner_smul_right, inner_zero_right, Complex.add_re,
    Complex.re_ofReal_mul, h₃, Complex.zero_re] at h₁
  refine hamiltonian_no_zero_mode P.second v (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_))
  exact ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (mul_nonneg hr (sq_nonneg _))).1 h₁).1

/-- The parity of the levels that cross zero on the vectors fixed by a finite group. -/
def fixedParity : TopologicalPhases σ →+ ZMod 2 :=
  QuotientAddGroup.lift (insulatorRelations σ)
    (FreeAbelianGroup.lift fun P => if fixedDet ι P < 0 then 1 else 0) <| by
    rw [insulatorRelations, AddSubgroup.closure_le]
    rintro a ((⟨P, Q, h, rfl⟩ | ⟨P, Q, R, h, rfl⟩) | ⟨P, h, rfl⟩) <;>
      simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, FreeAbelianGroup.lift_apply_of]
    · simp only [fixedDet_homotopic ι h, sub_self]
    · rw [fixedDet_sum ι h]
      rcases (fixedDet_ne_zero ι Q).lt_or_gt with hQ | hQ <;>
        rcases (fixedDet_ne_zero ι R).lt_or_gt with hR | hR <;>
        simp [mul_neg_iff, hQ, hR, hQ.not_gt, hR.not_gt]
    · rw [if_neg (fixedDet_equal ι h).not_gt]

theorem fixedParity_mk (P : InsulatorPair σ) :
    fixedParity ι (TopologicalPhases.mk P) = if fixedDet ι P < 0 then 1 else 0 := by
  show FreeAbelianGroup.lift _ (FreeAbelianGroup.of P) = _
  rw [FreeAbelianGroup.lift_apply_of]

end FixedVectors

/-! ### Time reversal with a chiral symmetry -/

section RealChiral

open TwistedSanity (splitExtension signAut)

/-- Conjugation by the first sign and opposite signs on two levels by the second. -/
def signsTwo (a : ℤˣ × ℤˣ) : EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[signConj a.1 (v 0), ((a.2 : ℤ) : ℂ) * signConj a.1 (v 1)]
      map_add' := fun v w => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun r v => by
        ext i
        rcases Int.units_eq_one_or a.1 with h | h <;> fin_cases i <;> simp [h, signConj] <;> ring }

theorem signsTwo_apply (a : ℤˣ × ℤˣ) (v : EuclideanSpace ℂ (Fin 2)) :
    signsTwo a v = !₂[signConj a.1 (v 0), ((a.2 : ℤ) : ℂ) * signConj a.1 (v 1)] := rfl

/-- Time reversal and a chiral symmetry on two levels. -/
def realChiralSite : SiteRep (splitExtension (MonoidHom.fst ℤˣ ℤˣ)) 2 :=
  splitSite
    { toFun := signsTwo
      map_one' := by ext v i; fin_cases i <;> simp [signsTwo_apply, signConj]
      map_mul' := fun a b => by
        ext v i
        rcases Int.units_eq_one_or a.1 with h | h <;>
          rcases Int.units_eq_one_or b.1 with h' | h' <;>
          fin_cases i <;> simp [signsTwo_apply, h, h', signConj, mul_assoc] }
    (fun a z v => by
      ext i
      fin_cases i <;> simp [signsTwo_apply, mul_left_comm])
    fun a v w => by
      rcases Int.units_eq_one_or a.1 with h | h <;> rcases Int.units_eq_one_or a.2 with h' | h' <;>
        simp [signsTwo_apply, h, h', signConj, PiLp.inner_apply, Fin.sum_univ_two]

theorem realChiralSite_apply (e : Circle ⋊[signAut (MonoidHom.fst ℤˣ ℤˣ)] (ℤˣ × ℤˣ))
    (v : EuclideanSpace ℂ (Fin 2)) :
    realChiralSite.hom e v = (e.left : ℂ) •
      !₂[signConj e.right.1 (v 0), ((e.right.2 : ℤ) : ℂ) * signConj e.right.1 (v 1)] := rfl

/-- Hopping between the two levels. -/
def hopTwo : SiteFlat (MonoidHom.snd ℤˣ ℤˣ) realChiralSite where
  op := swapTwo
  op_op v := by ext i; fin_cases i <;> simp [swapTwo]
  symm v w := by simp [swapTwo, PiLp.inner_apply, Fin.sum_univ_two, add_comm]
  hom_op := fun (e : Circle ⋊[signAut (MonoidHom.fst ℤˣ ℤˣ)] (ℤˣ × ℤˣ)) v => by
    rw [realChiralSite_apply, realChiralSite_apply]
    show _ = ((e.right.2 : ℤ) : ℂ) • _
    rcases Int.units_eq_one_or e.right.2 with h | h <;> ext i <;> fin_cases i <;>
      simp [h, swapTwo]

/-- The chiral symmetry on the sites. -/
def chiralFlat : SiteFlat 1 realChiralSite where
  op := diagTwo
  op_op v := by ext i; fin_cases i <;> simp [diagTwo]
  symm v w := by simp [diagTwo, PiLp.inner_apply, Fin.sum_univ_two]
  hom_op := fun (e : Circle ⋊[signAut (MonoidHom.fst ℤˣ ℤˣ)] (ℤˣ × ℤˣ)) v => by
    rw [realChiralSite_apply, realChiralSite_apply]
    ext i
    fin_cases i <;> simp [diagTwo]

variable {A : Type} [Group A] [Finite A] {φ c : A →* ℤˣ} {m d : ℕ}
  {ρ : SiteRep (splitExtension φ) m}

/-- An involution of the sites as an isometry of lattice functions. -/
def SiteFlat.isometry (q : SiteFlat 1 ρ) :
    (product d φ c (splitExtension φ)).LatticeSpace m ≃ₗᵢ[ℂ]
      (product d φ c (splitExtension φ)).LatticeSpace m where
  toFun f := q.latticeOp (d := d) f
  invFun f := q.latticeOp (d := d) f
  map_add' f g := map_add (q.latticeOp (d := d)) f g
  map_smul' a f := map_smul (q.latticeOp (d := d)) a f
  left_inv f := lp.ext (funext fun l => q.op_op _)
  right_inv f := lp.ext (funext fun l => q.op_op _)
  norm_map' f := by
    have h : ⟪q.latticeOp (d := d) f, q.latticeOp (d := d) f⟫_ℂ = ⟪f, f⟫_ℂ :=
      (latticeOp_symm q f _).trans (congrArg _ (lp.ext (funext fun l => q.op_op _)))
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (Complex.ofReal_injective (by
      push_cast; exact h))

/-- An involution of the sites that commutes with the symmetry carries one Hamiltonian to another
of the same phase. -/
theorem phase_eq_of_involution (q : SiteFlat 1 ρ) {h k : SiteFlat c ρ}
    (hk : ∀ v, q.op (k.op v) = h.op (q.op v)) :
    PhaseGroup.mk (flatSystem (d := d) k) = PhaseGroup.mk (flatSystem h) := by
  refine FurtherTheory.BandInsulator.phase_mk_eq_of_equiv (q.isometry (c := c))
    (fun g v => lp.ext (funext fun l => ?_)) (fun v => lp.ext (funext fun l => hk _))
    ⟨fun _ => q.op, ?_⟩
  · have := q.hom_op g.2
    simp only [MonoidHom.one_apply, Units.val_one, Int.cast_one, one_smul] at this
    exact (this _).symm
  · have h := constant_symbol (σ := product d φ c (splitExtension φ)) q.op (q.latticeOp (d := d))
      fun n v => latticeOp_point q n v
    exact (congrArg (fun B => (product d φ c (splitExtension φ)).HasBlochSymbol 1 B _)
      (free_inFrame (d := d) c ρ (q.isometry (c := c)))).mpr h

/-- The symmetry of a point with time reversal and a chiral symmetry. -/
abbrev signsSymmetry : LatticeSymmetry 0 :=
  product 0 (MonoidHom.fst ℤˣ ℤˣ) (MonoidHom.snd ℤˣ ℤˣ) (splitExtension (MonoidHom.fst ℤˣ ℤˣ))

/-- Two levels at a point with time reversal and a chiral symmetry. -/
abbrev signsSystem : LatticeSystem signsSymmetry := free _ realChiralSite

/-- The two signs as elements of the extended group. -/
def signsLift : ℤˣ × ℤˣ →* signsSymmetry.extension.carrier :=
  (MonoidHom.inr (Multiplicative (Fin 0 → ℤ))
    (Circle ⋊[signAut (MonoidHom.fst ℤˣ ℤˣ)] (ℤˣ × ℤˣ))).comp SemidirectProduct.inr

theorem sum_signsTwo (v : EuclideanSpace ℂ (Fin 2)) :
    ∑ a, signsTwo a v = (4 * (v 0).re : ℝ) • EuclideanSpace.single 0 1 := by
  have h : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
  ext i
  rw [Fintype.sum_prod_type, h, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
    Finset.sum_pair (by decide)]
  fin_cases i
  · refine Complex.ext ?_ ?_
    · simp [signsTwo_apply, signConj]
      ring
    · simp [signsTwo_apply, signConj]
  · simp [signsTwo_apply, signConj]

/-- The value at the only site, as a real-linear map. -/
def siteValue : signsSystem.space →ₗ[ℝ] EuclideanSpace ℂ (Fin 2) :=
  (atOne signsSymmetry 2).restrictScalars ℝ

theorem siteValue_rep (a : ℤˣ × ℤˣ) (f : signsSymmetry.LatticeSpace 2) :
    siteValue (signsSystem.rep (signsLift a) f) = signsTwo a (siteValue f) := by
  show ((1 : Circle) : ℂ) • signsTwo a _ = _
  rw [Circle.coe_one, one_smul]
  exact congrArg (fun l => signsTwo a ((f : _ → EuclideanSpace ℂ (Fin 2)) l))
    (translation_eq_one _)

/-- The mean over the two signs is the real part of the first coordinate. -/
theorem siteValue_groupMean (f : signsSystem.space) :
    siteValue (ContinuousLinearMap.groupMean (signsSystem.rep.comp signsLift) f) =
      (siteValue f 0).re • EuclideanSpace.single 0 1 := by
  rw [ContinuousLinearMap.groupMean, smul_apply, sum_apply, map_smul, map_sum]
  refine (congrArg _ ((Finset.sum_congr rfl fun a _ => siteValue_rep a f).trans
    (sum_signsTwo _))).trans ?_
  rw [smul_smul]
  congr 1
  simp

/-- **A relative phase is not the difference of two phases** when a symmetry reverses the sign of
the Hamiltonian: it carries one Hamiltonian to the other, while no path joins them. -/
theorem exists_equal_phases_ne_zero : ∃ (σ : LatticeSymmetry 0) (P : InsulatorPair σ),
    PhaseGroup.mk ⟨P.system, P.first⟩ = PhaseGroup.mk ⟨P.system, P.second⟩ ∧
      TopologicalPhases.mk P ≠ 0 := by
  refine ⟨signsSymmetry, flatPair hopTwo hopTwo.neg, phase_eq_of_involution chiralFlat fun v => ?_,
    fun h => ?_⟩
  · ext i
    fin_cases i <;> simp [chiralFlat, hopTwo, SiteFlat.neg, diagTwo, swapTwo]
  · have h₁ := congrArg (fixedParity signsLift) h
    rw [map_zero, fixedParity_mk, if_pos] at h₁
    · exact one_ne_zero h₁
    · have := point_space_real signsSystem
      have h₂ : ((flatPair (d := 0) hopTwo hopTwo.neg).second.op *
          (flatPair (d := 0) hopTwo hopTwo.neg).first.op).restrictScalars ℝ = -1 :=
        ContinuousLinearMap.ext fun g => lp.ext (funext fun l => congrArg Neg.neg (hopTwo.op_op _))
      let u : signsSystem.space := signsSymmetry.point 1 (EuclideanSpace.single 0 1)
      have hu : siteValue u = EuclideanSpace.single 0 1 := point_self _ _ _
      rw [fixedDet, h₂]
      refine (ContinuousLinearMap.rangeDet_neg_one (u := u)
        (f := Complex.reLm ∘ₗ (EuclideanSpace.projₗ 0).restrictScalars ℝ ∘ₗ siteValue)
        ?_ fun g => ?_).trans_lt neg_one_lt_zero
      · show (siteValue u 0).re = 1
        rw [hu]
        simp
      · refine atOne_injective 2 ((siteValue_groupMean g).trans ?_)
        refine Eq.trans ?_ (map_smul siteValue _ _).symm
        rw [hu]
        rfl

end RealChiral

/-! ### Crystals and disorder -/

section Disorder

/-- **Every lattice symmetry is that of a crystal**: the group acts on Euclidean space by
isometries, with finite kernel and discrete cocompact image, and its translations by the vectors
of a lattice. -/
theorem exists_isometry : ∀ {d : ℕ} (σ : LatticeSymmetry d),
    ∃ (f : σ.sym →* (EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)))
      (V : σ.translations → EuclideanSpace ℝ (Fin d)),
      Finite f.ker ∧ (∀ R : ℝ, {φ ∈ Set.range f | dist (φ 0) 0 ≤ R}.Finite) ∧
        (∃ R : ℝ, ∀ x, ∃ g, dist x (f g 0) ≤ R) ∧
        (∀ (n : σ.translations) x, f n x = x + V n) ∧
        LinearIndependent ℝ fun j => V (σ.basis (Multiplicative.ofAdd (Pi.single j 1))) := by
  intro d σ
  have := σ.normal
  have := σ.finiteIndex
  obtain ⟨f, V, hV, hb⟩ := FurtherTheory.LatticeAction.exists_isometry σ.basis
  exact ⟨f, V, FurtherTheory.LatticeAction.finite_ker hV hb,
    FurtherTheory.LatticeAction.finite_range hV hb, FurtherTheory.LatticeAction.exists_near hV hb,
    hV, hb⟩

open FurtherTheory.BandInsulator in
/-- **The energies of a crystal are infinitely degenerate** in positive dimension: an eigenspace of
finite dimension is zero. -/
theorem energy_infinite_multiplicity : ∀ {d : ℕ} {σ : LatticeSymmetry d} (P : GappedSystem σ)
    (z : ℂ), 0 < d → FiniteDimensional ℂ
      (Module.End.eigenspace (P.hamiltonian.op : P.system.space →ₗ[ℂ] P.system.space) z) →
    ∀ v, P.hamiltonian.op v = z • v → v = 0 := fun P z hd _ _ hv =>
  (Submodule.mem_bot ℂ).1
    (eigenspace_eq_bot hd P.hamiltonian z ▸ Module.End.mem_eigenspace_iff.2 hv)

open FurtherTheory.BandInsulator in
/-- **A disordered system is not crystalline**: the operator that changes the sign of a lattice
function at one site is symmetric, squares to the identity and couples no two sites, but in positive
dimension it is the Hamiltonian of no crystalline system, with any symmetries and any identification
of the spaces. -/
theorem exists_defect_not_crystalline : ∀ {d : ℕ} (σ : LatticeSymmetry d), 0 < d →
    ∃ X : σ.LatticeSpace 1 →L[ℂ] σ.LatticeSpace 1,
      (X : σ.LatticeSpace 1 →ₗ[ℂ] σ.LatticeSpace 1).IsSymmetric ∧ (∀ f, X (X f) = f) ∧
      (∀ n v, ∃ w, X (σ.point n v) = σ.point n w) ∧
      ∀ (τ : LatticeSymmetry d) (P : GappedSystem τ)
        (u : σ.LatticeSpace 1 ≃ₗ[ℂ] P.system.space), ∃ f, u (X f) ≠ P.hamiltonian.op (u f) := by
  classical
  intro d σ hd
  refine ⟨siteDefect σ 1 1, isSymmetric_siteDefect 1, siteDefect_siteDefect 1,
    fun n v => ⟨if n = 1 then -v else v, lp.ext (funext fun l => ?_)⟩,
    fun τ P u => exists_siteDefect_ne σ one_pos 1 hd P.hamiltonian u⟩
  rw [siteDefect_apply, point_apply, point_apply]
  by_cases h : l = n
  · subst h
    simp
  · simp [h]

end Disorder

end AltlandZirnbauer.BandSanity

namespace Supplements.BandSanity

open AltlandZirnbauer AltlandZirnbauer.BandSanity
open TwistedSanity (splitExtension signAut)

/-! ### The torus of characters -/

/-- **The Brillouin torus is a torus**: the values at a basis of the translations identify it with a
product of circles. -/
theorem exists_torus_homeomorph : ∀ {d : ℕ} (σ : LatticeSymmetry d),
    ∃ Φ : σ.Torus ≃ₜ (Fin d → Circle),
      ∀ χ j, Φ χ j = χ (σ.basis (Multiplicative.ofAdd (Pi.single j 1))) :=
  fun σ => ⟨σ.circlesEquiv, σ.circlesEquiv_apply⟩

/-- **The Brillouin torus is Mathlib's Pontryagin dual** of the discrete group: it has the same
characters and the same topology. -/
theorem exists_torus_homeomorph_pontryaginDual :
    ∀ {N : Type} [Group N] [TopologicalSpace N] [DiscreteTopology N],
      ∃ Φ : BrillouinTorus N ≃ₜ PontryaginDual N, ∀ χ n, Φ χ n = χ n :=
  ⟨torusDualHomeomorph, fun _ _ => rfl⟩

/-! ### The square of an odd automorphism -/

section OddAutomorphisms

variable {A : Type} [Group A] [Finite A] {φ c : A →* ℤˣ} {m d : ℕ}
  {ρ : SiteRep (splitExtension φ) m}

/-- An involution of the sites that commutes with the symmetry and anticommutes with a Hamiltonian
gives one of the graded bundle. -/
theorem isOddMap_of_involution (q : SiteFlat 1 ρ) (h : SiteFlat c ρ)
    (hq : ∀ v, q.op (h.op v) = -h.op (q.op v)) :
    TwistedSanity.IsContinuous (blochBundle d c ρ) (fun _ => q.coordOp) ∧
      TwistedSanity.IsOddMap (.ofGradation (h.gradation (d := d))) (fun _ => q.coordOp) ∧
      TwistedSanity.MeetsAction (blochBundle d c ρ) 1 fun _ => q.coordOp := by
  have hi := ofLp_inducing (X := (product d φ c (splitExtension φ)).Torus) m
  refine ⟨hi.continuous_iff.2 ((continuous_fst.comp hi.continuous).prodMk
      ((q.op.continuous.comp (continuous_snd.comp hi.continuous)).congr fun p =>
        (symm_coordOp q _).symm)), fun x (v : Fin m → ℂ) => ?_,
    fun e {x y} hxy (v : Fin m → ℂ) => blochMap_coordOp (d := d) q (show _ from e) x v⟩
  refine (EuclideanSpace.equiv (Fin m) ℂ).symm.injective ?_
  show (EuclideanSpace.equiv (Fin m) ℂ).symm (q.coordOp (h.coordOp v)) =
    (EuclideanSpace.equiv (Fin m) ℂ).symm (-h.coordOp (q.coordOp v))
  rw [map_neg, symm_coordOp, symm_coordOp, symm_coordOp, symm_coordOp, hq]

/-- The pairing of two modes. -/
def pairTwo : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[-Complex.I * v 1, Complex.I * v 0]
      map_add' := fun v w => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun a v => by ext i; fin_cases i <;> simp [mul_left_comm] }

theorem pairTwo_apply (v : EuclideanSpace ℂ (Fin 2)) :
    pairTwo v = !₂[-Complex.I * v 1, Complex.I * v 0] := rfl

/-- Two Majorana modes in every cell, paired with each other. -/
def pairedModes : SiteFlat (MonoidHom.id ℤˣ) (realSite 2) where
  op := pairTwo
  op_op v := by ext i; fin_cases i <;> simp [pairTwo_apply, ← mul_assoc]
  symm v w := by
    simp [pairTwo_apply, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  hom_op e v := by
    ext i
    rw [realSite_apply]
    show _ = (((e : Circle ⋊[signAut (MonoidHom.id ℤˣ)] ℤˣ).right : ℤ) : ℂ) * _
    rcases Int.units_eq_one_or (e : Circle ⋊[signAut (MonoidHom.id ℤˣ)] ℤˣ).right with h | h <;>
      fin_cases i <;> simp [h, pairTwo_apply, realSite_apply, signConj] <;> ring

/-- The exchange of the two modes. -/
def exchangedModes : SiteFlat 1 (realSite 2) where
  op := swapTwo
  op_op v := by ext i; fin_cases i <;> simp [swapTwo]
  symm v w := by simp [swapTwo, PiLp.inner_apply, Fin.sum_univ_two, add_comm]
  hom_op e v := by
    ext i
    rw [realSite_apply]
    fin_cases i <;> simp [swapTwo, realSite_apply]

theorem swapTwo_pairTwo (v : EuclideanSpace ℂ (Fin 2)) :
    swapTwo (pairTwo v) = -pairTwo (swapTwo v) := by
  ext i
  fin_cases i <;> simp [swapTwo, pairTwo_apply]

end OddAutomorphisms

/-! ### Counting the levels of a phase -/

section Levels

variable {σ : LatticeSymmetry 0}

/-- The number of levels of a formal difference of systems at a point. -/
def levelNumber : PhaseGroup σ →+ ℤ :=
  QuotientAddGroup.lift _
    (FreeAbelianGroup.lift fun P : GappedSystem σ => (Module.finrank ℂ P.system.space : ℤ)) <| by
    rw [AddSubgroup.closure_le]
    rintro a (⟨P, Q, ⟨S, b, -, rfl, rfl⟩, rfl⟩ | ⟨P, Q, R, ⟨e, -, -⟩, rfl⟩) <;>
      simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, FreeAbelianGroup.lift_apply_of]
    · exact sub_self _
    · have := point_space Q.system
      have := point_space R.system
      rw [(e.toLinearEquiv.trans (WithLp.linearEquiv 2 ℂ _)).finrank_eq, Module.finrank_prod]
      push_cast
      ring

/-- The parity of the number of filled levels at a point: whether the determinant of the Hamiltonian
is negative. -/
def filledParity : PhaseGroup σ →+ ZMod 2 :=
  QuotientAddGroup.lift _
    (FreeAbelianGroup.lift fun P : GappedSystem σ =>
      if P.hamiltonian.op.det.re < 0 then (1 : ZMod 2) else 0) <| by
    rw [AddSubgroup.closure_le]
    rintro a (⟨P, Q, h, rfl⟩ | ⟨P, Q, R, ⟨e, -, h⟩, rfl⟩) <;>
      simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, FreeAbelianGroup.lift_apply_of]
    · simp only [gapped_homotopic_det P Q h, sub_self]
    · have := point_space Q.system
      have := point_space R.system
      have hQ : Q.hamiltonian.op.det.re ≠ 0 := det_re_ne_zero _
      have hR : R.hamiltonian.op.det.re ≠ 0 := det_re_ne_zero _
      have h₀ : P.hamiltonian.op.det.re = Q.hamiltonian.op.det.re * R.hamiltonian.op.det.re := by
        rw [det_sum e _ _ _ h, Complex.mul_re, det_real _ Q.hamiltonian.isSymmetric, zero_mul,
          sub_zero]
      rw [h₀]
      rcases hQ.lt_or_gt with hQ | hQ <;> rcases hR.lt_or_gt with hR | hR <;>
        simp [mul_neg_iff, hQ, hR, hQ.not_gt, hR.not_gt]

/-- **The phase of a system has as many levels as the system.** -/
theorem phase_levelNumber : ∀ {σ : LatticeSymmetry 0} (P : GappedSystem σ),
    levelNumber (PhaseGroup.mk P) = Module.finrank ℂ P.system.space :=
  fun P => FreeAbelianGroup.lift_apply_of _ P

/-- **The phase of a system has the filled levels of the system**, up to an even number. -/
theorem phase_filledParity : ∀ {σ : LatticeSymmetry 0} (P : GappedSystem σ),
    filledParity (PhaseGroup.mk P) = if P.hamiltonian.op.det.re < 0 then 1 else 0 :=
  fun P => FreeAbelianGroup.lift_apply_of _ P

/-- **Homotopies at a point**: without symmetry two Hamiltonians are homotopic exactly if they have
equally many negative eigenvalues. -/
theorem homotopic_iff_negative_levels : ∀ {σ : LatticeSymmetry 0} [Subsingleton σ.sym]
    {S : LatticeSystem σ} (H K : S.Hamiltonian), (GappedSystem.mk S H).Homotopic ⟨S, K⟩ ↔
      Module.finrank ℂ ↥(⨆ μ : Set.Iio (0 : ℝ),
          Module.End.eigenspace (H.op : S.space →ₗ[ℂ] S.space) ((μ : ℝ) : ℂ)) =
        Module.finrank ℂ ↥(⨆ μ : Set.Iio (0 : ℝ),
          Module.End.eigenspace (K.op : S.space →ₗ[ℂ] S.space) ((μ : ℝ) : ℂ)) :=
  fun _ _ => GappedSystem.homotopic_iff_finrank_eq

end Levels

/-! ### Relative phases of the classes BDI and D -/

open FreeFermion Matrix in
/-- **The two phases of a mass**: with `n` modes in each direction at a point and the symmetries of
the class BDI the gapped Hamiltonians are the invertible real matrices.  The relative phase of two
is zero exactly if their determinants have one sign, though as systems all have one phase, up to
isomorphism. -/
theorem masses_two_phases : ∀ {σ : LatticeSymmetry 0}, σ.IsProductWithClass (.real .BDI) → ∀ n : ℕ,
    ∃ (S : LatticeSystem σ) (hS : S.IsFree) (e : S.space ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n ⊕ Fin n))
      (H : GL (Fin n) ℝ ≃ S.Hamiltonian),
      (∀ m v, e ((H m).op v) = .toLp 2 (fromBlocks 0 ((m : Matrix (Fin n) (Fin n) ℝ).map (↑))
        ((m : Matrix (Fin n) (Fin n) ℝ)ᵀ.map (↑)) 0 *ᵥ (e v).ofLp)) ∧
      (∀ m m', TopologicalPhases.mk ⟨S, hS, H m, H m'⟩ = 0 ↔ 0 < ((m * m').det : ℝ)) ∧
      ∀ m m', PhaseGroup.mk ⟨S, H m⟩ = PhaseGroup.mk ⟨S, H m'⟩ :=
  exists_real_masses

open FreeFermion in
/-- **A chain of Majorana modes** has two invariants modulo two, the strong one of the line and that
of a single cell. -/
theorem topologicalPhases_majorana_chain : ∀ σ : LatticeSymmetry 1,
    σ.IsProductWithClass (.real .D) → Nonempty (TopologicalPhases σ ≃+ ZMod 2 × ZMod 2) :=
  topologicalPhases_D_line

/-- **The universal invariant**: a function of gapped systems that is constant under homotopies and
adds under direct sums is a homomorphism on phases, in one way. -/
theorem existsUnique_phaseHom : ∀ {d : ℕ} {σ : LatticeSymmetry d} {G : Type} [AddCommGroup G]
    (ν : GappedSystem σ → G), (∀ P Q, P.Homotopic Q → ν P = ν Q) →
      (∀ P Q R, P.IsDirectSum Q R → ν P = ν Q + ν R) →
        ∃! f : PhaseGroup σ →+ G, ∀ P, f (PhaseGroup.mk P) = ν P := by
  intro d σ G _ ν h₁ h₂
  refine ⟨QuotientAddGroup.lift _ (FreeAbelianGroup.lift ν) ?_,
    fun P => FreeAbelianGroup.lift_apply_of _ P, fun f hf => ?_⟩
  · rw [AddSubgroup.closure_le]
    rintro a (⟨P, Q, h, rfl⟩ | ⟨P, Q, R, h, rfl⟩) <;>
      simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, FreeAbelianGroup.lift_apply_of]
    · rw [h₁ P Q h, sub_self]
    · rw [h₂ P Q R h]
      abel
  · refine QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ fun P => ?_)
    exact (hf P).trans (FreeAbelianGroup.lift_apply_of _ P).symm

end Supplements.BandSanity

end
