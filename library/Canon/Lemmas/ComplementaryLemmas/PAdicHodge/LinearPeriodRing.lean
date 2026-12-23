import Canon.NumberTheory.PAdicHodge.DeRhamPeriodRing.Invariants
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Power series over an algebraic closure of `ℚ_p`

For `K = ℚ_p`, the group `G_K` acts on `K̄[[t]]` by `σ(Σ aₙ tⁿ) = Σ σ(aₙ) χ(σ)ⁿ tⁿ`, `χ` the
cyclotomic character, as it acts on the elements `Σ aₙ tⁿ` of `B_dR⁺`. With the product topology
`K̄[[t]]` is a topological ring on which `G_K` acts continuously, and its invariants under
`H_K = Gal(K̄/K_∞)` contain `K_∞[[t]]`, on which it induces the product topology of the valuation
topology of `K_∞`.
-/

noncomputable section

namespace ComplementaryLemmas.LinearPeriodRing

open IntermediateField
open scoped PowerSeries.WithPiTopology

variable (p : ℕ) [Fact p.Prime]

/-- The absolute Galois group of `ℚ_p`. -/
abbrev G : Type := Gal(PadicAlgCl p/ℚ_[p])

/-- The cyclotomic character of `ℚ_p`, with values in `K̄`. -/
def chi : G p →* PadicAlgCl p :=
  ((algebraMap ℚ_[p] (PadicAlgCl p)).comp PadicInt.Coe.ringHom).toMonoidHom.comp
    ((Units.coeHom ℤ_[p]).comp ((cyclotomicCharacter (PadicAlgCl p) p).comp
      (MulSemiringAction.toRingAut (G p) (PadicAlgCl p))))

variable {p}

/-- The cyclotomic character has values in `ℚ_p`. -/
theorem apply_chi (σ τ : G p) : σ (chi p τ) = chi p τ := σ.commutes _

/-- The cyclotomic character is continuous. -/
theorem continuous_chi : Continuous (chi p) :=
  (continuous_algebraMap ℚ_[p] (PadicAlgCl p)).comp ((continuous_subtype_val (p := fun x : ℚ_[p] =>
    ‖x‖ ≤ 1)).comp ((Units.continuous_val (M := ℤ_[p])).comp
      (cyclotomicCharacter.continuous p ℚ_[p] (PadicAlgCl p))))

/-- The Galois group acts by isometries. -/
theorem norm_apply (σ : G p) (x : PadicAlgCl p) : ‖σ x‖ = ‖x‖ :=
  (spectralNorm_eq_of_equiv σ x).symm

/-- The Galois group acts continuously on `K̄` with its valuation topology. -/
theorem continuous_apply : Continuous fun q : G p × PadicAlgCl p => q.1 q.2 := by
  refine continuous_iff_continuousAt.mpr fun ⟨σ₀, x₀⟩ => Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h1 : ∀ᶠ σ : G p in nhds σ₀, σ x₀ = σ₀ x₀ := by
    have h := stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) x₀
    refine Filter.mem_of_superset (((h.preimage (continuous_const_mul σ₀⁻¹)).mem_nhds ?_)) ?_
    · simp
    · intro σ hσ
      have h2 : (σ₀⁻¹ * σ) x₀ = x₀ := hσ
      rw [AlgEquiv.mul_apply] at h2
      have h3 := congrArg σ₀ h2
      rwa [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at h3
  have h2 : ∀ᶠ x in nhds x₀, dist x x₀ < ε := Metric.ball_mem_nhds x₀ hε
  rw [nhds_prod_eq]
  filter_upwards [h1.prod_mk h2] with ⟨σ, x⟩ ⟨hσ, hx⟩
  have hσ' : σ x₀ = σ₀ x₀ := hσ
  change dist (σ x) (σ₀ x₀) < ε
  rw [← hσ', dist_eq_norm, ← map_sub, norm_apply, ← dist_eq_norm]
  exact hx

/-- The automorphism `Σ aₙ tⁿ ↦ Σ σ(aₙ) χ(σ)ⁿ tⁿ` of `K̄[[t]]`. -/
def act (σ : G p) : PowerSeries (PadicAlgCl p) →+* PowerSeries (PadicAlgCl p) :=
  (PowerSeries.rescale (chi p σ)).comp (PowerSeries.map (σ : PadicAlgCl p →+* PadicAlgCl p))

theorem coeff_act (σ : G p) (f : PowerSeries (PadicAlgCl p)) (n : ℕ) :
    PowerSeries.coeff n (act σ f) = chi p σ ^ n * σ (PowerSeries.coeff n f) := by
  simp [act]

theorem act_one : act (1 : G p) = RingHom.id _ := RingHom.ext fun f => PowerSeries.ext fun n => by
  simp [coeff_act]

theorem act_mul (σ τ : G p) : act (σ * τ) = (act σ).comp (act τ) :=
  RingHom.ext fun f => PowerSeries.ext fun n => by
    rw [RingHom.comp_apply, coeff_act, coeff_act, coeff_act, map_mul, map_mul, map_pow, apply_chi,
      AlgEquiv.mul_apply, mul_pow, mul_assoc]

variable (p) in
/-- The ring `K̄[[t]]` for `K = ℚ_p`, with the action of `G_K` described above. -/
def Series : Type := PowerSeries (PadicAlgCl p)

instance : CommRing (Series p) := inferInstanceAs (CommRing (PowerSeries (PadicAlgCl p)))
instance : TopologicalSpace (Series p) :=
  inferInstanceAs (TopologicalSpace (PowerSeries (PadicAlgCl p)))
instance : IsTopologicalRing (Series p) :=
  inferInstanceAs (IsTopologicalRing (PowerSeries (PadicAlgCl p)))

instance : MulSemiringAction (G p) (Series p) where
  smul σ f := act σ f
  one_smul f := DFunLike.congr_fun act_one f
  mul_smul σ τ f := DFunLike.congr_fun (act_mul σ τ) f
  smul_zero σ := map_zero (act σ)
  smul_add σ := map_add (act σ)
  smul_one σ := map_one (act σ)
  smul_mul σ := map_mul (act σ)

theorem continuous_act : Continuous fun q : G p × PowerSeries (PadicAlgCl p) => act q.1 q.2 := by
  refine continuous_pi fun d => ?_
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = Finsupp.single () n := ⟨d (), Finsupp.unique_ext (by simp)⟩
  have h : (fun q : G p × PowerSeries (PadicAlgCl p) =>
      chi p q.1 ^ n * q.1 (PowerSeries.coeff n q.2)) =
        fun q => PowerSeries.coeff n (act q.1 q.2) :=
    funext fun q => (coeff_act q.1 q.2 n).symm
  change Continuous fun q : G p × PowerSeries (PadicAlgCl p) => PowerSeries.coeff n (act q.1 q.2)
  rw [← h]
  exact ((continuous_chi.comp continuous_fst).pow n).mul (continuous_apply.comp
    (continuous_fst.prodMk ((PowerSeries.WithPiTopology.continuous_coeff _ n).comp continuous_snd)))

instance : ContinuousSMul (G p) (Series p) := ⟨continuous_act⟩

variable (p) in
/-- The field `K_∞ ⊆ K̄` for `K = ℚ_p`. -/
abbrev Kinf : IntermediateField ℚ_[p] (PadicAlgCl p) := pPowCyclotomic p ℚ_[p] (PadicAlgCl p)

/-- `χ(σ) = 1` for `σ` in `H_K = Gal(K̄/K_∞)`. -/
theorem chi_eq_one {σ : G p} (hσ : σ ∈ (Kinf p).fixingSubgroup) :
    chi p σ = 1 := by
  have h0 (i : ℕ) : HasEnoughRootsOfUnity (PadicAlgCl p) (p ^ i) :=
    inferInstanceAs (HasEnoughRootsOfUnity (AlgebraicClosure ℚ_[p]) (p ^ i))
  have h : cyclotomicCharacter (PadicAlgCl p) p (MulSemiringAction.toRingAut _ _ σ) = 1 := by
    refine Units.ext (PadicInt.ext_of_toZModPow.mp fun n => ?_)
    rw [cyclotomicCharacter.toZModPow, Units.val_one, map_one]
    refine (modularCyclotomicCharacter.unique _ _ _ fun t ht => ?_).symm
    have h1 : (t : PadicAlgCl p) ^ p ^ n = 1 := by
      rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).mp ht, Units.val_one]
    have h2 : σ (t : PadicAlgCl p) = t :=
      (mem_fixingSubgroup_iff _ _).mp hσ _ (subset_adjoin _ _ ⟨n, h1⟩)
    change σ (t : PadicAlgCl p) = _
    rw [h2, ZMod.val_one_eq_one_mod]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using h1
    · rw [Nat.mod_eq_of_lt (Nat.one_lt_pow hn.ne' (Fact.out : p.Prime).one_lt), pow_one]
  change algebraMap ℚ_[p] (PadicAlgCl p) (((cyclotomicCharacter (PadicAlgCl p) p
    (MulSemiringAction.toRingAut _ _ σ) : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) = 1
  rw [h, Units.val_one, PadicInt.coe_one, map_one]

/-- `G_K` maps `K_∞` into itself. -/
theorem apply_mem (σ : G p) {x : PadicAlgCl p} (hx : x ∈ Kinf p) :
    σ x ∈ Kinf p := by
  have h : σ x ∈ (Kinf p).map (σ : G p).toAlgHom := ⟨x, hx, rfl⟩
  rw [Kinf, pPowCyclotomic, adjoin_map] at h
  refine adjoin.mono _ _ _ ?_ h
  rintro _ ⟨y, ⟨n, hn⟩, rfl⟩
  exact ⟨n, by rw [← map_pow, hn, map_one]⟩

variable (p) in
/-- The inclusion of `K_∞[[t]]` in the invariants of `K̄[[t]]` under `H_K`. -/
def incl : PowerSeries (Kinf p) →+*
    FixedPoints.cyclotomicSubring p ℚ_[p] (PadicAlgCl p) (Series p) :=
  (PowerSeries.map (algebraMap (Kinf p) (PadicAlgCl p))).codRestrict
    _ fun f σ => PowerSeries.ext fun n => by
      change PowerSeries.coeff n (act (σ : G p) _) = _
      rw [coeff_act, chi_eq_one σ.2, one_pow, one_mul, PowerSeries.coeff_map]
      exact (mem_fixingSubgroup_iff _ _).mp σ.2 _ (PowerSeries.coeff n f).2

/-- `σ(Σ aₙ tⁿ) = Σ χ(σ)ⁿ σ(aₙ) tⁿ`. -/
theorem coeff_smul_incl (σ : G p) (f : PowerSeries (Kinf p))
    (n : ℕ) : PowerSeries.coeff n ((σ • (incl p f : Series p) : Series p) :
      PowerSeries (PadicAlgCl p)) = chi p σ ^ n * σ (PowerSeries.coeff n f : Kinf p) :=
  (coeff_act σ _ n).trans (congrArg (fun x => _ * σ x) (PowerSeries.coeff_map _ _ _))

/-- `K_∞[[t]]` is stable under `Γ_K = G_K/H_K`. -/
instance : IsInvariantSubring (G p ⧸ (Kinf p).fixingSubgroup)
    (incl p).range where
  smul_mem γ x hx := by
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective γ
    obtain ⟨f, rfl⟩ := hx
    refine ⟨PowerSeries.mk fun n => ⟨chi p σ ^ n * σ (PowerSeries.coeff n f : Kinf p),
      mul_mem (pow_mem ((Kinf p).algebraMap_mem _) n) (apply_mem σ (PowerSeries.coeff n f).2)⟩, ?_⟩
    refine Subtype.ext (PowerSeries.ext fun n => ?_)
    refine Eq.trans ?_ (coeff_smul_incl σ f n).symm
    exact (PowerSeries.coeff_map _ _ _).trans (by rw [PowerSeries.coeff_mk]; rfl)

/-- The topology of `K̄[[t]]` induces on `K_∞[[t]]` the product topology of the valuation topology
of `K_∞`. -/
theorem isInducing_incl : Topology.IsInducing (incl p) :=
  Topology.IsInducing.subtypeVal.of_comp_iff.mp
    (Topology.IsInducing.piMap fun _ => Topology.IsInducing.subtypeVal)

/-- `t` is not invertible in `K̄[[t]]`. -/
theorem incl_X_mul_ne_one (y : FixedPoints.cyclotomicSubring p ℚ_[p] (PadicAlgCl p) (Series p)) :
    incl p PowerSeries.X * y ≠ 1 := fun h => by
  let z : PowerSeries (PadicAlgCl p) := (y : Series p)
  have h1 : PowerSeries.map (algebraMap (Kinf p) (PadicAlgCl p)) PowerSeries.X * z = 1 :=
    congrArg Subtype.val h
  simpa using congrArg (PowerSeries.constantCoeff (R := PadicAlgCl p)) h1

end ComplementaryLemmas.LinearPeriodRing
