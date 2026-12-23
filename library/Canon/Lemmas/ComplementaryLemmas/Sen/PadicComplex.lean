import Canon.Lemmas.ComplementaryLemmas.TateSen.CyclotomicGroup
import Canon.NumberTheory.PAdicHodge.FieldOfNorms
import Mathlib.FieldTheory.Normal.Basic

/-!
# The Galois action on `ℂ_p`

The Galois group of `ℚ_p` acts on the completion `ℂ_p` of an algebraic closure, continuously, and
its cyclotomic character takes all values in `ℤ_p^×`.
-/

open Filter Topology

namespace ComplementaryLemmas.Sen

variable (p : ℕ) [hp : Fact p.Prime]

/-- Galois automorphisms of the algebraic closure of `ℚ_p` are isometries. -/
theorem isometry_gal (g : Gal(PadicAlgCl p/ℚ_[p])) : Isometry (g : PadicAlgCl p → PadicAlgCl p) :=
  AddMonoidHomClass.isometry_of_norm g fun x => by
    rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq]
    simp only [spectralNorm, minpoly.algEquiv_eq]

/-- The Galois group acts on the algebraic closure of `ℚ_p` by uniformly continuous maps. -/
theorem uniformContinuousConstSMul_gal :
    UniformContinuousConstSMul Gal(PadicAlgCl p/ℚ_[p]) (PadicAlgCl p) :=
  ⟨fun g => (isometry_gal p g).uniformContinuous⟩

attribute [local instance] uniformContinuousConstSMul_gal

/-- The action of the Galois group of `ℚ_p` on `ℂ_p`, by continuity. -/
@[reducible] noncomputable def galoisAction : MulSemiringAction Gal(PadicAlgCl p/ℚ_[p]) ℂ_[p] :=
  { (inferInstance : DistribMulAction Gal(PadicAlgCl p/ℚ_[p]) ℂ_[p]) with
    smul_one := fun g => by
      rw [← UniformSpace.Completion.coe_one, ← UniformSpace.Completion.coe_smul, smul_one]
    smul_mul := fun g x y => by
      refine UniformSpace.Completion.induction_on₂ x y
        (isClosed_eq ((continuous_const_smul g).comp continuous_mul)
          (((continuous_const_smul g).comp continuous_fst).mul
            ((continuous_const_smul g).comp continuous_snd))) fun a b => ?_
      rw [← UniformSpace.Completion.coe_mul, ← UniformSpace.Completion.coe_smul,
        ← UniformSpace.Completion.coe_smul, ← UniformSpace.Completion.coe_smul, smul_mul',
        UniformSpace.Completion.coe_mul] }

attribute [local instance] galoisAction

variable {p}

/-- The action on `ℂ_p` extends the one on the algebraic closure. -/
theorem smul_coe (g : Gal(PadicAlgCl p/ℚ_[p])) (x : PadicAlgCl p) :
    g • (x : ℂ_[p]) = ((g x : PadicAlgCl p) : ℂ_[p]) :=
  (UniformSpace.Completion.coe_smul g x).symm

/-- The Galois group acts on `ℂ_p` by isometries. -/
theorem norm_smul_eq (g : Gal(PadicAlgCl p/ℚ_[p])) (x : ℂ_[p]) : ‖g • x‖ = ‖x‖ := by
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq (continuous_norm.comp (continuous_const_smul g)) continuous_norm) fun a => ?_
  rw [smul_coe, PadicComplex.norm_extends, PadicComplex.norm_extends]
  simpa using (isometry_gal p g).norm_map_of_map_zero (map_zero g) a

variable (p)

/-- The Galois group acts `ℚ_p`-linearly on `ℂ_p`. -/
theorem smulCommClass_padicComplex : SMulCommClass Gal(PadicAlgCl p/ℚ_[p]) ℚ_[p] ℂ_[p] where
  smul_comm g c x := by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul',
      IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p], ← PadicComplex.coe_eq, smul_coe,
      AlgEquiv.commutes]

/-- The Galois group acts continuously on `ℂ_p`. -/
theorem continuousSMul_padicComplex : ContinuousSMul Gal(PadicAlgCl p/ℚ_[p]) ℂ_[p] := by
  refine ⟨continuous_iff_continuousAt.2 fun ⟨g, x⟩ => Metric.continuousAt_iff'.2 fun ε hε => ?_⟩
  obtain ⟨y, hy⟩ := (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p)).exists_dist_lt x hε
  have hy : ‖x - (y : ℂ_[p])‖ < ε := by rwa [← dist_eq_norm]
  have hg : ∀ᶠ h in 𝓝 g, h y = g y := by
    have := IntermediateField.adjoin.finiteDimensional (K := ℚ_[p]) (x := y)
      (Algebra.IsIntegral.isIntegral y)
    have h1 : ∀ᶠ h in 𝓝 (1 : Gal(PadicAlgCl p/ℚ_[p])),
        h ∈ (IntermediateField.adjoin ℚ_[p] {y}).fixingSubgroup :=
      (IntermediateField.fixingSubgroup_isOpen _).mem_nhds (one_mem _)
    have h2 : Tendsto (fun h => g⁻¹ * h) (𝓝 g) (𝓝 1) := by
      simpa using (continuous_const_mul g⁻¹).tendsto g
    filter_upwards [h2.eventually h1] with h hh
    have := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hh y
      (IntermediateField.mem_adjoin_simple_self _ y)
    rw [← mul_inv_cancel_left g h]
    exact congrArg g this
  filter_upwards [(continuous_fst.tendsto (g, x)).eventually hg,
    (continuous_snd.tendsto (g, x)).eventually (Metric.ball_mem_nhds x hε)] with ⟨h, z⟩ hh hz
  have hz : ‖z - x‖ < ε := by rwa [← dist_eq_norm]
  have hy' : ‖(y : ℂ_[p]) - x‖ < ε := by rwa [norm_sub_rev]
  have key : h • z - g • x = h • (z - x) + (h • (x - (y : ℂ_[p])) + g • ((y : ℂ_[p]) - x)) := by
    simp only [smul_sub, smul_coe, (show h y = g y from hh)]
    abel
  rw [dist_eq_norm, key]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_
    ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_))) <;> rwa [norm_smul_eq]

variable {p}

/-- Automorphisms of a normal extension of `ℚ_p` extend to the algebraic closure. -/
theorem exists_gal_eq (F : IntermediateField ℚ_[p] (PadicAlgCl p)) [Normal ℚ_[p] F]
    (g : Gal(F/ℚ_[p])) : ∃ σ : Gal(PadicAlgCl p/ℚ_[p]), ∀ x : F, σ (x : PadicAlgCl p) = g x :=
  ⟨g.liftNormal _, fun x => g.liftNormal_commutes _ x⟩

/-- The cyclotomic character of the Galois group of `ℚ_p` takes all values in `ℤ_p^×`. -/
theorem exists_galHom_eq (u : ℤ_[p]ˣ) :
    ∃ σ : Gal(PadicAlgCl p/ℚ_[p]), cyclotomicCharacter.galHom p ℚ_[p] (PadicAlgCl p) σ = u := by
  obtain ⟨g, hg⟩ := TateSen.surjective_character p u
  have : Normal ℚ_[p] (IntermediateField.adjoin ℚ_[p]
      {x : PadicAlgCl p | ∃ n ∈ Set.range (p ^ · : ℕ → ℕ), n ≠ 0 ∧ x ^ n = 1}) :=
    (inferInstance : IsGalois ℚ_[p] (TateSen.CyclotomicTower p)).to_normal
  obtain ⟨σ, hσ⟩ := exists_gal_eq _ g
  refine ⟨σ, Units.ext (PadicInt.ext_of_toZModPow.1 fun n => ?_)⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := TateSen.exists_primitiveRoot p (TateSen.CyclotomicTower p) n
  have h1 := congrArg Subtype.val (TateSen.character_spec g hζ.pow_eq_one)
  have h2 := cyclotomicCharacter.spec p
    (MulSemiringAction.toRingAut Gal(PadicAlgCl p/ℚ_[p]) (PadicAlgCl p) σ) (ζ.1 : PadicAlgCl p)
      (n := n) (congrArg Subtype.val hζ.pow_eq_one)
  have hζ' : IsPrimitiveRoot (ζ.1 : PadicAlgCl p) (p ^ n) := hζ.map_of_injective (f :=
    (IntermediateField.adjoin ℚ_[p] {x : PadicAlgCl p | ∃ n ∈ Set.range (p ^ · : ℕ → ℕ),
      n ≠ 0 ∧ x ^ n = 1}).val) Subtype.val_injective
  rw [hg] at h1
  exact ZMod.val_injective _ (hζ'.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    (h2.symm.trans ((hσ ζ).trans h1)))

end ComplementaryLemmas.Sen
