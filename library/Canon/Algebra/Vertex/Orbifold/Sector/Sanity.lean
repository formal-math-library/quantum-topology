import Canon.Algebra.Vertex.Orbifold.Sector
import Mathlib.Algebra.Lie.OfAssociative
import Canon.Algebra.Vertex.FreeField.Basic.Sanity
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.GroupTheory.GroupAction.CardCommute
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Order.Interval.Set.Infinite

open scoped ContDiff Real Manifold

namespace SectorSanity

/-- `-1 ∈ ℤˣ` acts on the plane `ℝ²` as `x ↦ -x`.
Catalogue: qt-def-orbifold. -/
lemma neg_one_smul_plane (x : ℝ × ℝ) : (-1 : ℤˣ) • x = -x := by
  rw [Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul]

/-- On the plane, `-x = x` only at the origin.
Catalogue: qt-def-orbifold. -/
lemma eq_zero_of_neg_eq {x : ℝ × ℝ} (h : -x = x) : x = 0 := by
  simp only [Prod.ext_iff, Prod.fst_neg, Prod.snd_neg, Prod.fst_zero, Prod.snd_zero] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- The cone `ℝ²/ℤ₂` (`ℤ₂ = ℤˣ` acting by `x ↦ -x`) is a smooth orbifold quotient.
Catalogue: qt-def-orbifold. -/
theorem isOrbifoldAction_cone : MulAction.IsOrbifoldAction 𝓘(ℝ, ℝ × ℝ) ℤˣ (ℝ × ℝ) where
  isManifold := inferInstance
  contMDiff_smul g := contMDiff_iff_contDiff.2 (contDiff_const_smul (g : ℤ))
  properlyDiscontinuous := inferInstance

/-- The cone `ℝ²/ℤ₂` has exactly one singular point, the image of the origin.
Catalogue: qt-def-orbifold. -/
theorem orbifoldSingularLocus_cone :
    MulAction.orbifoldSingularLocus ℤˣ (ℝ × ℝ) = {Quotient.mk (MulAction.orbitRel ℤˣ _) 0} := by
  have hker : (-1 : ℤˣ) ∉ (MulAction.toPermHom ℤˣ (ℝ × ℝ)).ker := fun h => by
    have := congrArg (· ((1 : ℝ), (0 : ℝ))) (MonoidHom.mem_ker.1 h)
    simp only [MulAction.toPermHom_apply, MulAction.toPerm_apply, neg_one_smul_plane,
      Equiv.Perm.coe_one, id_eq] at this
    exact one_ne_zero (congrArg Prod.fst (eq_zero_of_neg_eq this))
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hks : (MulAction.toPermHom ℤˣ (ℝ × ℝ)).ker ≤ MulAction.stabilizer ℤˣ x := fun v hv =>
      MulAction.mem_stabilizer_iff.2 (by simpa using congrArg (· x) (MonoidHom.mem_ker.1 hv))
    obtain ⟨⟨u, hu⟩, hu1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 fun hb =>
      hx (le_antisymm (hb.le.trans bot_le) hks)
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact absurd rfl hu1
    · rw [MulAction.mem_stabilizer_iff, neg_one_smul_plane] at hu
      rw [Set.mem_singleton_iff, eq_zero_of_neg_eq hu]
  · rintro rfl
    refine ⟨0, fun h => hker ?_, rfl⟩
    rw [← h, MulAction.mem_stabilizer_iff, smul_zero]

/-- A point modulo any group (here `ℤ₂` acting trivially) is a point, not a singular point:
the singular locus is empty even though every isotropy group is the whole group.
Catalogue: qt-def-orbifold. -/
theorem orbifoldSingularLocus_punit : MulAction.orbifoldSingularLocus ℤˣ PUnit.{1} = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun q ⟨x, hx, _⟩ => hx ?_
  ext u
  exact ⟨fun _ => MonoidHom.mem_ker.2 (Equiv.ext fun _ => Subsingleton.elim _ _),
    fun _ => Subsingleton.elim _ _⟩

/-- The multiplicative group `ℝˣ` acting on the line is not a discrete symmetry group: the action
is not properly discontinuous, so `ℝ/ℝˣ` is not an orbifold.
Catalogue: qt-def-orbifold. -/
theorem not_isOrbifoldAction_units_real : ¬ MulAction.IsOrbifoldAction 𝓘(ℝ, ℝ) ℝˣ ℝ := by
  intro h
  have hfin := h.properlyDiscontinuous.finite_disjoint_inter_image
    (isCompact_Icc (a := (1 : ℝ)) (b := 2)) (isCompact_Icc (a := (1 : ℝ)) (b := 2))
  refine Set.Icc_infinite (show (1 : ℝ) < 2 by norm_num) ((hfin.image Units.val).subset ?_)
  intro t ht
  have ht0 : t ≠ 0 := by linarith [ht.1]
  refine ⟨Units.mk0 t ht0, ⟨t, ⟨1, ⟨le_refl _, by norm_num⟩, ?_⟩, ht⟩, rfl⟩
  simp [Units.smul_def]

/-- The untwisted sector: `1`-twisted strings are exactly the ordinary closed strings, the
`2π`-periodic maps.
Catalogue: qt-def-twisted-sector. -/
theorem mem_twistedLoops_one_iff {G M : Type*} [Group G] [MulAction G M] [TopologicalSpace M]
    (x : C(ℝ, M)) : x ∈ Orbifold.twistedLoops (1 : G) ↔ Function.Periodic x (2 * π) := by
  simp [Orbifold.twistedLoops, Function.Periodic]

/-- The string `σ ↦ 2^{σ/2π}` on the line, twisted by `2 ∈ ℝˣ`.
Catalogue: qt-def-twisted-sector. -/
noncomputable def expLoop : C(ℝ, ℝ) := ⟨fun σ => Real.exp (σ * Real.log 2 / (2 * π)), by fun_prop⟩

/-- `x(σ) = 2^{σ/2π}` satisfies `x(σ + 2π) = 2 x(σ)`: it lies in the `2`-twisted sector of `ℝ`
under `ℝˣ`, and not in the `2⁻¹`-twisted one (the twist is `x(σ + 2π) = g x(σ)`, not `g⁻¹`).
Catalogue: qt-def-twisted-sector. -/
theorem expLoop_mem_twistedLoops :
    expLoop ∈ Orbifold.twistedLoops (Units.mk0 (2 : ℝ) two_ne_zero) ∧
      expLoop ∉ Orbifold.twistedLoops (Units.mk0 (2 : ℝ) two_ne_zero)⁻¹ := by
  have hπ : (2 * π) ≠ 0 := by positivity
  have hmem : expLoop ∈ Orbifold.twistedLoops (Units.mk0 (2 : ℝ) two_ne_zero) := by
    intro σ
    simp only [expLoop, ContinuousMap.coe_mk, Units.smul_def, Units.val_mk0, smul_eq_mul]
    rw [show (σ + 2 * π) * Real.log 2 / (2 * π) = σ * Real.log 2 / (2 * π) + Real.log 2 by
      field_simp, Real.exp_add, Real.exp_log two_pos, mul_comm]
  refine ⟨hmem, fun h => ?_⟩
  have h1 := h 0
  rw [hmem 0] at h1
  simp only [expLoop, ContinuousMap.coe_mk, zero_mul, zero_div, Real.exp_zero, Units.smul_def,
    Units.val_inv_eq_inv_val, Units.val_mk0, smul_eq_mul, mul_one] at h1
  norm_num at h1

/-- Consistency on the torus: a doubly twisted configuration passing through a point with trivial
isotropy has commuting monodromies, `gh = hg`.
Catalogue: qt-con-dhvw-orbifold-partition-function. -/
theorem commute_of_mem_twistedTorusMaps {G M : Type*} [Group G] [MulAction G M]
    [TopologicalSpace M] {g h : G} {x : C(ℝ × ℝ, M)} (hx : x ∈ Orbifold.twistedTorusMaps g h)
    (hfree : MulAction.stabilizer G (x (0, 0)) = ⊥) : Commute g h := by
  have e1 := (hx 0 (0 + 2 * π)).1
  have e3 := (hx (0 + 2 * π) 0).2
  rw [(hx 0 0).2] at e1
  rw [(hx 0 0).1, e1, smul_smul, smul_smul] at e3
  have hmem : (h * g)⁻¹ * (g * h) ∈ MulAction.stabilizer G (x (0, 0)) := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, e3, ← mul_smul, inv_mul_cancel, one_smul]
  rw [hfree, Subgroup.mem_bot, inv_mul_eq_one] at hmem
  exact hmem.symm

/-- With trivial monodromies the torus configurations are the doubly `2π`-periodic maps.
Catalogue: qt-con-dhvw-orbifold-partition-function. -/
theorem mem_twistedTorusMaps_one_one_iff {G M : Type*} [Group G] [MulAction G M]
    [TopologicalSpace M] (x : C(ℝ × ℝ, M)) : x ∈ Orbifold.twistedTorusMaps (1 : G) 1 ↔
      ∀ σ σ', x (σ + 2 * π, σ') = x (σ, σ') ∧ x (σ, σ' + 2 * π) = x (σ, σ') := by
  simp [Orbifold.twistedTorusMaps]

/-- The sign representation of `ℤˣ = {±1}` on `ℝ`, `U_u y = u y`.
Catalogue: qt-def-orbifold-spectrum-for-a-point-particle. -/
def sectorSignRep : Representation ℝ ℤˣ ℝ where
  toFun u := ((u : ℤ) : ℝ) • LinearMap.id
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_comm]

/-- A particle on `ℝ/ℤ₂` (`x ↦ -x`) whose internal state is odd (`U_{-1} = -1`): the
wave function `ψ(x) = x` is in the spectrum, `ψ(-x) = U_{-1} ψ(x)`.
Catalogue: qt-def-orbifold-spectrum-for-a-point-particle. -/
theorem id_mem_pointParticleSpectrum_sign :
    (id : ℝ → ℝ) ∈ Orbifold.pointParticleSpectrum ℝ sectorSignRep := by
  intro u
  funext x
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [sectorSignRep, Units.smul_def]

/-- With the odd internal state the constant wave function is not in the spectrum: the spectrum is
not the plain `G`-invariant functions, and not all of `H₀`.
Catalogue: qt-def-orbifold-spectrum-for-a-point-particle. -/
theorem const_not_mem_pointParticleSpectrum_sign :
    (fun _ : ℝ => (1 : ℝ)) ∉ Orbifold.pointParticleSpectrum ℝ sectorSignRep := by
  intro h
  have := congrFun (h (-1)) 0
  norm_num [sectorSignRep] at this

/-- Without internal quantum numbers (`U` trivial) the spectrum on `ℝ/ℤ₂` is the even wave
functions: `x ↦ x²` is in it, `x ↦ x` is not.
Catalogue: qt-def-orbifold-spectrum-for-a-point-particle. -/
theorem pointParticleSpectrum_trivial :
    (fun x : ℝ => x ^ 2) ∈ Orbifold.pointParticleSpectrum ℝ (Representation.trivial ℝ ℤˣ ℝ) ∧
      (id : ℝ → ℝ) ∉ Orbifold.pointParticleSpectrum ℝ (Representation.trivial ℝ ℤˣ ℝ) := by
  refine ⟨fun u => ?_, fun h => ?_⟩
  · funext x
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp [Units.smul_def]
  · have := congrFun (h (-1)) 1
    norm_num [Units.smul_def] at this

section TraceSeries

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G W : Type*} [Group G] [AddCommGroup W] [Module ℂ W] {c cbar : ℂ}
  {ρ : Representation ℂ G W} {sector : G → Submodule ℂ W}
  {V : VirasoroAlgebra × VirasoroAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W} {g h : G}

/-- A zero weight space contributes nothing to the trace series.
Catalogue: qt-con-orbifold-conformal-field-theory. -/
lemma weightTrace_eq_zero {μ ν : ℂ} (hP : Orbifold.weightSpace sector V g μ ν = ⊥) :
    Orbifold.weightTrace ρ sector V g h μ ν = 0 := by
  unfold Orbifold.weightTrace
  split_ifs with hi
  · have : Subsingleton (Orbifold.weightSpace sector V g μ ν) := by rw [hP]; infer_instance
    rw [Subsingleton.elim ((ρ h).restrict hi) 0, map_zero]
  · rfl

/-- On a weight space where `h` acts trivially, the trace of `h` is its dimension.
Catalogue: qt-con-orbifold-conformal-field-theory. -/
lemma weightTrace_eq_finrank {μ ν : ℂ} [FiniteDimensional ℂ (Orbifold.weightSpace sector V g μ ν)]
    (hid : ∀ x ∈ Orbifold.weightSpace sector V g μ ν, ρ h x = x) :
    Orbifold.weightTrace ρ sector V g h μ ν =
      Module.finrank ℂ (Orbifold.weightSpace sector V g μ ν) := by
  have hi : ∀ x ∈ Orbifold.weightSpace sector V g μ ν,
      ρ h x ∈ Orbifold.weightSpace sector V g μ ν := fun x hx => (hid x hx).symm ▸ hx
  rw [Orbifold.weightTrace, dif_pos hi, show (ρ h).restrict hi = LinearMap.id from
    LinearMap.ext fun x => Subtype.ext (hid x x.2), LinearMap.trace_id]

omit [Group G] in
/-- If the Virasoro action vanishes on `H_g`, its weight `(0, 0)` space is all of `H_g`.
Catalogue: qt-con-orbifold-conformal-field-theory. -/
lemma weightSpace_zero_of_vanish (hV : ∀ x, ∀ w ∈ sector g, V x w = 0) :
    Orbifold.weightSpace sector V g 0 0 = sector g := by
  refine le_antisymm (inf_le_left.trans inf_le_left) fun w hw => ?_
  simp [Orbifold.weightSpace, Submodule.mem_inf, hw, hV _ w hw]

omit [Group G] in
/-- If the Virasoro action vanishes on `H_g`, its other weight spaces are zero.
Catalogue: qt-con-orbifold-conformal-field-theory. -/
lemma weightSpace_eq_bot_of_vanish (hV : ∀ x, ∀ w ∈ sector g, V x w = 0) (p : ℂ × ℂ)
    (hp : p ≠ (0, 0)) : Orbifold.weightSpace sector V g p.1 p.2 = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun w hw => ?_
  simp only [Orbifold.weightSpace, Submodule.mem_inf, Module.End.mem_eigenspace_iff] at hw
  obtain ⟨⟨hw1, hμ⟩, hν⟩ := hw
  rw [hV _ w hw1] at hμ hν
  by_contra hw0
  exact hp (Prod.ext ((smul_eq_zero.1 hμ.symm).resolve_right hw0)
    ((smul_eq_zero.1 hν.symm).resolve_right hw0))

/-- A trace series supported at weight `(0, 0)` sums to its `(0, 0)` term.
Catalogue: qt-con-orbifold-conformal-field-theory. -/
lemma hasSum_torusTerm_of_forall_ne (τ : UpperHalfPlane)
    (h0 : ∀ p : ℂ × ℂ, p ≠ (0, 0) → Orbifold.weightTrace ρ sector V g h p.1 p.2 = 0) :
    HasSum (Orbifold.torusTerm ρ sector V c cbar g h τ)
      (Orbifold.torusTerm ρ sector V c cbar g h τ (0, 0)) :=
  hasSum_single _ fun p hp => by simp [Orbifold.torusTerm, h0 p hp]

/-- At `c = c̄ = 0`, if the Virasoro action vanishes on `H_g` and `h` acts trivially on it, then
`Z(g, h)(τ) = dim H_g` for every `τ`.
Catalogue: qt-con-orbifold-conformal-field-theory. -/
lemma torusFunction_of_vanish [FiniteDimensional ℂ (sector g)]
    (hV : ∀ x, ∀ w ∈ sector g, V x w = 0) (hρ : ∀ w ∈ sector g, ρ h w = w)
    (τ : UpperHalfPlane) :
    Orbifold.torusFunction ρ sector V 0 0 g h τ = Module.finrank ℂ (sector g) := by
  have hz := weightSpace_zero_of_vanish hV
  have : FiniteDimensional ℂ (Orbifold.weightSpace sector V g 0 0) := by rw [hz]; infer_instance
  rw [Orbifold.torusFunction, (hasSum_torusTerm_of_forall_ne τ fun p hp =>
    weightTrace_eq_zero (weightSpace_eq_bot_of_vanish hV p hp)).tsum_eq]
  dsimp only [Orbifold.torusTerm]
  rw [weightTrace_eq_finrank fun w hw => hρ w (hz ▸ hw), hz]
  simp

end TraceSeries

section Model

attribute [local instance 100] LieRing.ofAssociativeRing

open Complex

variable {G H W : Type*} [Group G] [DecidableEq G] [AddCommGroup H] [Module ℂ H]
  [AddCommGroup W] [Module ℂ W] {c cbar : ℂ}
  {L : VirasoroAlgebra × VirasoroAlgebra →ₗ⁅ℂ⁆ Module.End ℂ H} {U : Representation ℂ G H}

/-- An orbifold model `C/G` forces `G` to be a conformal symmetry of `C`: `U_g` commutes with the
Virasoro action of `C`.
Catalogue: qt-con-orbifold-conformal-field-theory. -/
theorem Model.commute_symmetry (C : Orbifold.Model c cbar L U W) (g : G)
    (x : VirasoroAlgebra × VirasoroAlgebra) : Commute (U g) (L x) := by
  rw [commute_iff_eq]
  refine LinearMap.ext fun v => C.untwisted.injective (Subtype.ext ?_)
  simp only [Module.End.mul_apply, C.untwisted_symm, C.untwisted_virasoro]
  exact LinearMap.congr_fun (C.commute_virasoro g x) _

/-- The `G`-invariant states of `C` are states of `C/G`: `Inv_G(H) ⊆ W^G` through the untwisted
sector.
Catalogue: qt-con-orbifold-conformal-field-theory. -/
theorem Model.untwisted_mem_hilbertSpace [Finite G] (C : Orbifold.Model c cbar L U W) {v : H}
    (hv : v ∈ U.invariants) : (C.untwisted v : W) ∈ C.toTwistedSectors.hilbertSpace := by
  intro g
  rw [← C.untwisted_symm, hv g]

/-- The orbifold by the trivial group is the theory itself: every state of `C/1` comes from `C`.
Catalogue: qt-con-orbifold-conformal-field-theory. -/
theorem Model.untwisted_surjective_of_subsingleton [Subsingleton G]
    (C : Orbifold.Model c cbar L U W) (w : W) : ∃ v, (C.untwisted v : W) = w := by
  have hw : w ∈ C.sector 1 := by
    have htop := C.isInternal.submodule_iSup_eq_top
    have h1 : ⨆ g, C.sector g = C.sector 1 :=
      le_antisymm (iSup_le fun g => by rw [Subsingleton.elim g 1]) (le_iSup C.sector 1)
    rw [h1] at htop
    rw [htop]
    trivial
  exact ⟨C.untwisted.symm ⟨w, hw⟩, by simp⟩

/-- Modular invariance excludes the untwisted-only structure: for the trivial theory (`H = ℂ`, zero
Virasoro action, `c = c̄ = 0`) with `ℤ₂ = ℤˣ` acting trivially, every orbifold model has a nonzero
twisted sector `H_{-1}`. With `H_{-1} = 0` (`W = H`, `W^G = Inv_G(H)`) the transformation `S`
would send `Z(1, -1) = 1` to `Z(-1, 1) = 0`.
Catalogue: qt-con-orbifold-conformal-field-theory. -/
theorem Model.sector_neg_one_ne_bot
    (C : Orbifold.Model 0 0 (0 : VirasoroAlgebra × VirasoroAlgebra →ₗ⁅ℂ⁆ Module.End ℂ ℂ)
      (Representation.trivial ℂ ℤˣ ℂ) W) : C.sector (-1) ≠ ⊥ := by
  intro hbot
  have hmem : ∀ w ∈ C.sector 1, ∃ v, (C.untwisted v : W) = w :=
    fun w hw => ⟨C.untwisted.symm ⟨w, hw⟩, by simp⟩
  have hV1 : ∀ x, ∀ w ∈ C.sector 1, C.virasoro x w = 0 := by
    intro x w hw
    obtain ⟨v, rfl⟩ := hmem w hw
    rw [← C.untwisted_virasoro]
    simp
  have hρ1 : ∀ w ∈ C.sector 1, C.ρ (-1) w = w := by
    intro w hw
    obtain ⟨v, rfl⟩ := hmem w hw
    rw [← C.untwisted_symm]
    simp
  have hVm : ∀ x, ∀ w ∈ C.sector (-1), C.virasoro x w = 0 := by
    intro x w hw
    rw [hbot, Submodule.mem_bot] at hw
    rw [hw, map_zero]
  have hρm : ∀ w ∈ C.sector (-1), C.ρ 1 w = w := fun w _ => by simp
  have : FiniteDimensional ℂ (C.sector 1) := LinearEquiv.finiteDimensional C.untwisted
  have : FiniteDimensional ℂ (C.sector (-1)) := by rw [hbot]; infer_instance
  have hS := C.transformsUnder ModularGroup.S 1 (-1) (Commute.all _ _) UpperHalfPlane.I
  have hrel : Orbifold.modularRelabel ModularGroup.S ((1 : ℤˣ), -1) = (-1, 1) := by
    simp [Orbifold.modularRelabel, ModularGroup.coe_S]
  rw [hrel, torusFunction_of_vanish hV1 hρ1, torusFunction_of_vanish hVm hρm, hbot, finrank_bot,
    ← C.untwisted.finrank_eq, Module.finrank_self] at hS
  simp at hS

/-- The sectors `H_1 = ℂ × 0` and `H_{-1} = 0 × ℂ` of a two-sector model on `ℂ × ℂ`.
Catalogue: qt-con-orbifold-conformal-field-theory. -/
def trivialSector (u : ℤˣ) : Submodule ℂ (ℂ × ℂ) :=
  if u = 1 then LinearMap.range (LinearMap.inl ℂ ℂ ℂ) else LinearMap.range (LinearMap.inr ℂ ℂ ℂ)

/-- Both sectors are one-dimensional.
Catalogue: qt-con-orbifold-conformal-field-theory. -/
lemma finrank_trivialSector (u : ℤˣ) : Module.finrank ℂ (trivialSector u) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [trivialSector, if_pos rfl, LinearMap.finrank_range_of_inj LinearMap.inl_injective,
      Module.finrank_self]
  · rw [trivialSector, if_neg (by decide), LinearMap.finrank_range_of_inj LinearMap.inr_injective,
      Module.finrank_self]

/-- The orbifold `C/ℤ₂` of the trivial theory `C` (`H = ℂ`, `c = c̄ = 0`) by `ℤ₂ = ℤˣ` acting
trivially: `W = H_1 ⊕ H_{-1} = ℂ ⊕ ℂ`, every twisted torus function is `Z(g, h) = 1`, which is
modular invariant, and `W^G = ℂ²`. By `Model.sector_neg_one_ne_bot` the twisted sector cannot be
dropped.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5, p. 57, prose; §5.3.2, eq. (5.48).
Catalogue: qt-con-orbifold-conformal-field-theory. -/
noncomputable def trivialOrbifoldModel :
    Orbifold.Model 0 0 (0 : VirasoroAlgebra × VirasoroAlgebra →ₗ⁅ℂ⁆ Module.End ℂ ℂ)
      (Representation.trivial ℂ ℤˣ ℂ) (ℂ × ℂ) where
  ρ := Representation.trivial ℂ ℤˣ (ℂ × ℂ)
  sector := trivialSector
  isInternal := by
    rw [DirectSum.isInternal_submodule_iff_isCompl trivialSector (i := 1) (j := -1)
      (by decide) (Set.ext fun u => by rcases Int.units_eq_one_or u with rfl | rfl <;> simp)]
    simp only [trivialSector, if_neg (show (-1 : ℤˣ) ≠ 1 by decide), ↓reduceIte]
    exact LinearMap.isCompl_range_inl_inr
  map_sector g h := by
    rw [mul_inv_cancel_comm]
    simp
  central_charge := by simp
  virasoro := 0
  virasoro_central_charge := by simp
  commute_virasoro g x := by simp
  mem_sector_virasoro g x w _ := by simp
  finiteDimensional_weightSpace _ _ _ := inferInstance
  iSup_weightSpace g := le_antisymm (iSup_le fun _ => inf_le_left.trans inf_le_left)
    (le_iSup_of_le (0, 0) (weightSpace_zero_of_vanish (by simp)).ge)
  summable_torusTerm g h _ τ := (hasSum_torusTerm_of_forall_ne τ fun p hp =>
    weightTrace_eq_zero (weightSpace_eq_bot_of_vanish (by simp) p hp)).summable
  transformsUnder M g h _ τ := by
    rw [torusFunction_of_vanish (by simp) (by simp), torusFunction_of_vanish (by simp) (by simp),
      finrank_trivialSector, finrank_trivialSector]
    simp
  untwisted := (LinearEquiv.ofInjective (LinearMap.inl ℂ ℂ ℂ) LinearMap.inl_injective).trans
    (LinearEquiv.ofEq _ _ (by rw [trivialSector, if_pos rfl]))
  untwisted_symm g v := by simp
  untwisted_virasoro x v := by simp

end Model

/-- With every twisted partition function equal to `1` the orbifold partition function counts the
conjugacy classes: `|G|⁻¹ #{gh = hg} = #Cl(G)`.
Catalogue: qt-con-dhvw-orbifold-partition-function. -/
theorem partitionFunction_const_one (G : Type*) [Group G] [Finite G] :
    Orbifold.partitionFunction (fun _ : {p : G × G // Commute p.1 p.2} => (1 : ℚ)) =
      Nat.card (ConjClasses G) := by
  classical
  have : Fintype {p : G × G // Commute p.1 p.2} := Fintype.ofFinite _
  have hG : (Nat.card G : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [Orbifold.partitionFunction, finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, card_comm_eq_card_conjClasses_mul_card, smul_eq_mul,
    nsmul_eq_mul, mul_one]
  push_cast
  field_simp

/-- The dihedral group `D₃ ≅ S₃` (18 commuting pairs, order 6): with `Z(g, h) = 1` the orbifold
partition function is `18 / 6 = 3`.
Catalogue: qt-con-dhvw-orbifold-partition-function. -/
theorem partitionFunction_dihedral_three :
    Orbifold.partitionFunction
      (fun _ : {p : DihedralGroup 3 × DihedralGroup 3 // Commute p.1 p.2} => (1 : ℚ)) = 3 := by
  classical
  have : Fintype {p : DihedralGroup 3 × DihedralGroup 3 // Commute p.1 p.2} := Fintype.ofFinite _
  rw [Orbifold.partitionFunction, finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, DihedralGroup.card_commute_odd (by decide), DihedralGroup.nat_card]
  norm_num

/-- For the trivial group the orbifold partition function is the original one, `Z = Z(1, 1)`.
Catalogue: qt-con-dhvw-orbifold-partition-function. -/
theorem partitionFunction_subsingleton {G R : Type*} [Group G] [Subsingleton G] [AddCommGroup R]
    [Module ℚ R] (Z : {p : G × G // Commute p.1 p.2} → R) :
    Orbifold.partitionFunction Z = Z ⟨(1, 1), Commute.refl 1⟩ := by
  have : Finite G := Finite.of_subsingleton
  rw [Orbifold.partitionFunction, finsum_eq_single Z ⟨(1, 1), Commute.refl 1⟩
    fun p hp => absurd (Subsingleton.elim p _) hp, Nat.card_eq_one_iff_unique.2
    ⟨inferInstance, ⟨1⟩⟩]
  simp

noncomputable section Ising

open MajoranaFermion FermionSector TensorProduct

/-- `(-1)^F (a · v) = involute(a) · (-1)^F v` on a fermion sector.
Catalogue: qt-con-orbifold-conformal-field-theory. -/
lemma parity_smul (s : FermionSector) (a : ModeAlgebra s) (v : SectorSpace s) :
    parity s (a • v) = CliffordAlgebra.involute a • parity s v := by
  induction v using Submodule.Quotient.induction_on with
  | _ x =>
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul]
    change Submodule.Quotient.mk (CliffordAlgebra.involute (a * x)) =
      CliffordAlgebra.involute a • Submodule.Quotient.mk (CliffordAlgebra.involute x)
    rw [map_mul, ← Submodule.Quotient.mk_smul, smul_eq_mul]

/-- `(-1)^F` is an involution of each fermion sector.
Catalogue: qt-con-orbifold-conformal-field-theory. -/
lemma parity_mul_self (s : FermionSector) : parity s * parity s = 1 := by
  refine LinearMap.ext fun v => ?_
  induction v using Submodule.Quotient.induction_on with
  | _ x =>
    change Submodule.Quotient.mk (CliffordAlgebra.involute (CliffordAlgebra.involute x)) = _
    rw [CliffordAlgebra.involute_involute]
    rfl

/-- The bilinears of `L_m` are even: `(-1)^F` commutes with each term of `L_m`.
Catalogue: qt-con-orbifold-conformal-field-theory. -/
lemma parity_virasoroTerm (s : FermionSector) (m k : ℤ) (v : SectorSpace s) :
    parity s (virasoroTerm s m k v) = virasoroTerm s m k (parity s v) := by
  simp only [virasoroTerm, LinearMap.smul_apply, DistribSMul.toLinearMap_apply, map_smul,
    parity_smul, map_sub, map_mul, mode, CliffordAlgebra.involute_ι, neg_mul_neg,
    AlgHom.commutes]

/-- `(-1)^F` commutes with the fermionic Virasoro modes: the fermion parity is a conformal
symmetry of the Majorana fermion in both sectors.
Catalogue: qt-con-orbifold-conformal-field-theory. -/
lemma parity_comm_virasoroMode (s : FermionSector) (m : ℤ) :
    parity s * virasoroMode s m = virasoroMode s m * parity s := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨R, hR⟩ := exists_virasoroTerm_eq_zero s m v
  have hR' : ∀ k : ℤ, R < k.natAbs → virasoroTerm s m k (parity s v) = 0 := fun k hk => by
    rw [← parity_virasoroTerm, hR k hk, map_zero]
  simp only [Module.End.mul_apply, virasoroMode_apply s m v hR,
    virasoroMode_apply s m _ hR', map_add, virasoroPartialSum, LinearMap.coe_sum,
    Finset.sum_apply, map_sum, parity_virasoroTerm, LinearMap.smul_apply, map_smul,
    Module.End.one_apply]

/-- The representation of `ℤˣ = {±1}` in which `-1` acts by an involution `P`.
Catalogue: qt-con-orbifold-conformal-field-theory. -/
def involutionRep {V : Type*} [AddCommGroup V] [Module ℂ V] (P : Module.End ℂ V)
    (hP : P * P = 1) : Representation ℂ ℤˣ V where
  toFun u := if u = 1 then 1 else P
  map_one' := if_pos rfl
  map_mul' a b := by
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
      simp [hP]

/-- Each element of `ℤˣ` acts by `1` or by the involution.
Catalogue: qt-con-orbifold-conformal-field-theory. -/
lemma involutionRep_apply {V : Type*} [AddCommGroup V] [Module ℂ V] (P : Module.End ℂ V)
    (hP : P * P = 1) (u : ℤˣ) : involutionRep P hP u = if u = 1 then 1 else P := rfl

/-- The total fermion parity `(-1)^F ⊗ (-1)^F̄` on `H_s ⊗ H̄_s`.
Catalogue: qt-con-orbifold-conformal-field-theory. -/
def totalParity (s : FermionSector) : Module.End ℂ (SectorSpace s ⊗[ℂ] SectorSpace s) :=
  TensorProduct.map (parity s) (parity s)

/-- The total fermion parity is an involution.
Catalogue: qt-con-orbifold-conformal-field-theory. -/
lemma totalParity_mul_self (s : FermionSector) : totalParity s * totalParity s = 1 := by
  rw [totalParity, ← TensorProduct.map_mul, parity_mul_self, Module.End.one_eq_id,
    TensorProduct.map_id]
  rfl

/-- The Virasoro modes of the nonchiral Majorana fermion on `H_s ⊗ H̄_s`: `L_n ⊗ 1`
(`b = false`) and `1 ⊗ L̄_n` (`b = true`).
Catalogue: qt-con-orbifold-conformal-field-theory. -/
def fermionVirasoro (s : FermionSector) (b : Bool) (n : ℤ) :
    Module.End ℂ (SectorSpace s ⊗[ℂ] SectorSpace s) :=
  cond b ((virasoroMode s n).lTensor _) ((virasoroMode s n).rTensor _)

/-- The total fermion parity commutes with both chiral Virasoro actions.
Catalogue: qt-con-orbifold-conformal-field-theory. -/
lemma totalParity_comm_fermionVirasoro (s : FermionSector) (b : Bool) (n : ℤ) :
    Commute (totalParity s) (fermionVirasoro s b n) := by
  have h (x : SectorSpace s) : parity s (virasoroMode s n x) = virasoroMode s n (parity s x) :=
    LinearMap.congr_fun (parity_comm_virasoroMode s n) x
  refine TensorProduct.ext' fun x y => ?_
  cases b <;>
    simp only [fermionVirasoro, totalParity, cond_false, cond_true, Module.End.mul_apply,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.map_tmul, h]

/-- The sectors of the Ising orbifold inside `W = (H_NS ⊗ H̄_NS) × (H_R ⊗ H̄_R)`: the untwisted
sector `H_1 = H_NS ⊗ H̄_NS` and the `(-1)^F`-twisted sector `H_{-1} = H_R ⊗ H̄_R`.
Catalogue: qt-con-orbifold-conformal-field-theory. -/
def isingSector (u : ℤˣ) : Submodule ℂ
    ((SectorSpace neveuSchwarz ⊗[ℂ] SectorSpace neveuSchwarz) ×
      (SectorSpace ramond ⊗[ℂ] SectorSpace ramond)) :=
  if u = 1 then LinearMap.ker (LinearMap.snd ℂ _ _) else LinearMap.ker (LinearMap.fst ℂ _ _)

/-- An involution preserving a submodule maps it onto itself.
Catalogue: qt-con-orbifold-conformal-field-theory. -/
lemma map_eq_of_mul_self {V : Type*} [AddCommGroup V] [Module ℂ V] {f : Module.End ℂ V}
    (hf : f * f = 1) {S : Submodule ℂ V} (hS : ∀ x ∈ S, f x ∈ S) : S.map f = S := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 hS) fun x hx => ⟨f x, hS x hx, ?_⟩
  rw [← Module.End.mul_apply, hf, Module.End.one_apply]

end Ising

end SectorSanity

