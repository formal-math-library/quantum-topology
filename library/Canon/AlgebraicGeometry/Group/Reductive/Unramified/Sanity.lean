import Canon.AlgebraicGeometry.Group.Reductive.Unramified
import Canon.AlgebraicGeometry.Group.Reductive.Split.Sanity
import Canon.AlgebraicGeometry.FarguesFontaine.BeilinsonDrinfeld.Schubert.Sanity
import Canon.NumberTheory.Automorphic.LGroup
import Canon.AlgebraicGeometry.FlagVariety.Bruhat
import Mathlib.LinearAlgebra.Complex.Module

universe u

open CategoryTheory TensorProduct
open AlgebraicGeometry.AffineGroupScheme AlgebraicGeometry.AffineGroupScheme.Example
open AlgebraicGeometry.AffineGroupScheme.ReductiveExample
open AlgebraicGeometry.AffineGroupScheme.TorusExample
open AlgebraicGeometry.AffineGroupScheme.SplitExample

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.UnramifiedExample

section Torus

open AlgebraicGroup Complex

/-- The unit `1 ⊗ i ∈ (ℝ ⊗_ℝ ℂ)ˣ`. -/
def iUnit : (ℝ ⊗[ℝ] ℂ)ˣ :=
  Units.map (Algebra.TensorProduct.includeRight : ℂ →ₐ[ℝ] ℝ ⊗[ℝ] ℂ).toMonoidHom
    (Units.mk0 I I_ne_zero)

/-- The unit `r ⊗ 1 ∈ (ℝ ⊗_ℝ ℂ)ˣ` for `r ∈ ℝˣ`. -/
def constUnit (r : ℝˣ) : (ℝ ⊗[ℝ] ℂ)ˣ :=
  Units.map (Algebra.TensorProduct.includeLeft : ℝ →ₐ[ℝ] ℝ ⊗[ℝ] ℂ).toMonoidHom r

/-- Non-instance: for `ℤ` with trivial `Gal(ℂ/ℝ)`-action (the torus `𝔾_m`), no `ℝ`-point sends
the generator to `1 ⊗ i`: complex conjugation moves `i` (`n ↦ (1 ⊗ i)ⁿ` is a point of
`Hom(X, (R ⊗ E)ˣ)`, not of `T_X(ℝ)`). Catches the Galois action on the coefficients `R ⊗_F E`
forgotten (the points of `Hom(X, Res_{E/F} 𝔾_m)`).
Catalogue: nt-con-classification-of-tori-by-galois-modules. -/
theorem apply_ofAdd_one_ne_iUnit
    (φ : Multiplicative (Rep.of (Representation.trivial ℤ (ℂ ≃ₐ[ℝ] ℂ) ℤ)) →*
      ((CommAlgCat.of ℝ ℝ) ⊗[ℝ] ℂ)ˣ)
    (hφ : φ ∈ equivariantPoints ℂ (Rep.of (Representation.trivial ℤ (ℂ ≃ₐ[ℝ] ℂ) ℤ))
      (.of ℝ ℝ)) :
    φ (.ofAdd (1 : ℤ)) ≠ iUnit := fun he => by
  have h1 : iUnit = Units.map (Algebra.TensorProduct.map (AlgHom.id ℝ ℝ) conjAe.toAlgHom :
      ℝ ⊗[ℝ] ℂ →* ℝ ⊗[ℝ] ℂ) iUnit := by
    have := hφ conjAe (1 : ℤ)
    rw [Rep.of_ρ, Representation.trivial_apply, he] at this
    exact this
  have h2 := congrArg (fun u : (ℝ ⊗[ℝ] ℂ)ˣ => (Algebra.TensorProduct.lid ℝ ℂ u.val).im) h1
  norm_num [iUnit, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.lid_tmul] at h2

/-- For `ℤ` with trivial action, `n ↦ (r ⊗ 1)ⁿ` (`r ∈ ℝˣ`) is an `ℝ`-point: `𝔾_m(ℝ) ⊆
T_ℤ(ℝ)`. Catches an equivariance condition with the wrong variance or an inverse.
Catalogue: nt-con-classification-of-tori-by-galois-modules. -/
theorem zpowersHom_constUnit_mem (r : ℝˣ) :
    (zpowersHom ((CommAlgCat.of ℝ ℝ) ⊗[ℝ] ℂ)ˣ (constUnit r) :
      Multiplicative (Rep.of (Representation.trivial ℤ (ℂ ≃ₐ[ℝ] ℂ) ℤ)) →* _) ∈
      equivariantPoints ℂ (Rep.of (Representation.trivial ℤ (ℂ ≃ₐ[ℝ] ℂ) ℤ)) (.of ℝ ℝ) :=
  fun σ x => by
    change constUnit r ^ (x : ℤ) = Units.map (Algebra.TensorProduct.map (AlgHom.id ℝ ℝ)
      σ.toAlgHom : ℝ ⊗[ℝ] ℂ →* ℝ ⊗[ℝ] ℂ) (constUnit r ^ (x : ℤ))
    rw [map_zpow]
    refine congrArg (· ^ (x : ℤ)) (Units.ext ?_)
    simp [constUnit, Algebra.TensorProduct.map_tmul]

/-- For `ℤ` with complex conjugation acting by `-1` (the norm-one torus `U(1)`),
`n ↦ (1 ⊗ i)ⁿ` is an `ℝ`-point: `i ∈ U(1)(ℝ)`, since `conj i = i⁻¹`. Catches the action `ρ` on
`X` ignored (every `T_X` collapsed to the split torus `Hom(X, 𝔾_m)`, which excludes `1 ⊗ i`).
Catalogue: nt-con-classification-of-tori-by-galois-modules. -/
theorem zpowersHom_iUnit_mem_of_conjAe_eq_neg (ρ : _root_.Representation ℤ (ℂ ≃ₐ[ℝ] ℂ) ℤ)
    (hρ : ρ conjAe = -LinearMap.id) :
    (zpowersHom ((CommAlgCat.of ℝ ℝ) ⊗[ℝ] ℂ)ˣ iUnit : Multiplicative (Rep.of ρ) →* _) ∈
      equivariantPoints ℂ (Rep.of ρ) (.of ℝ ℝ) := by
  intro σ x
  change iUnit ^ (ρ σ x) = Units.map (Algebra.TensorProduct.map (AlgHom.id ℝ ℝ) σ.toAlgHom :
      ℝ ⊗[ℝ] ℂ →* ℝ ⊗[ℝ] ℂ) (iUnit ^ (x : ℤ))
  rw [map_zpow]
  rcases real_algHom_eq_id_or_conj σ.toAlgHom with h | h
  · have hσ : σ = 1 := AlgEquiv.ext fun z => DFunLike.congr_fun h z
    subst hσ
    rw [map_one, Module.End.one_apply]
    congr 1
  · have hσ : σ = conjAe := AlgEquiv.ext fun z => DFunLike.congr_fun h z
    subst hσ
    rw [hρ, LinearMap.neg_apply, LinearMap.id_apply, zpow_neg, ← inv_zpow]
    congr 1
    refine Units.ext ?_
    simp [iUnit, Algebra.TensorProduct.map_tmul, Units.val_inv_eq_inv_val]

/-- Degenerate: for `E = F` (the split case, `Aut_F(F) = 1`) every homomorphism
`X → (R ⊗_F F)ˣ` is a point, for any lattice `(X, ρ)` and any `R`. Catches an equivariance
condition that fails for the identity automorphism (an inverse, a twist or an extra condition).
Catalogue: nt-con-classification-of-tori-by-galois-modules. -/
theorem equivariantPoints_self_eq_top {F X : Type u} [Field F] [AddCommGroup X]
    (ρ : _root_.Representation ℤ (F ≃ₐ[F] F) X) (R : CommAlgCat.{u} F) :
    equivariantPoints F (Rep.of ρ) R = ⊤ := by
  refine (Subgroup.eq_top_iff' _).2 fun φ σ x => ?_
  have hσ : σ = 1 := AlgEquiv.ext fun a => σ.commutes a
  have hσ' : (σ : F →ₐ[F] F) = AlgHom.id F F := AlgHom.ext fun a => σ.commutes a
  rw [hσ', Algebra.TensorProduct.map_id, hσ, Rep.of_ρ, map_one, Module.End.one_apply]
  exact Units.ext rfl

end Torus

section Coweights

open BeilinsonDrinfeldSchubertSanity

/-- `ℤˣ` acting on `ℤ` by sign. -/
def signRep : _root_.Representation ℤ ℤˣ ℤ where
  toFun u := (u : ℤ) • LinearMap.id
  map_one' := by rw [Units.val_one, one_smul]; rfl
  map_mul' u v := LinearMap.ext fun n => by
    simp only [Units.val_mul, LinearMap.smul_apply, LinearMap.id_apply, Module.End.mul_apply,
      smul_eq_mul]
    ring

/-- `⟨α, a ⊗ 1⟩ = a` for the simple root `α` of `PGL₂`. -/
theorem rid_pairing_pgl2 (a : ℝ) : AlgebraTensorModule.rid ℤ ℝ ℝ
    ((pgl2Datum.toLinearMap (pgl2Datum.root 0)).baseChange ℝ (a ⊗ₜ[ℤ] (1 : ℤ))) = a := by
  simp [LinearMap.baseChange_tmul, AlgebraTensorModule.rid_tmul, rootDatumSL2,
    RootPairing.flip_toLinearMap, RootPairing.flip_root, corootSL2_apply]

/-- The simple coroot of `PGL₂` is `a ↦ 2a` under `ℝ ⊗ ℤ ≅ ℝ`. -/
theorem rid_coroot_pgl2 : AlgebraTensorModule.rid ℤ ℝ ℝ ((1 : ℝ) ⊗ₜ[ℤ] pgl2Datum.coroot 0) = 2 := by
  simp [AlgebraTensorModule.rid_tmul, rootDatumSL2, RootPairing.flip_coroot, rootSL2_apply]

/-- The trivial action of `ℤˣ` on `ℤ` fixes everything. -/
theorem mem_realInvariants_trivial (v : ℝ ⊗[ℤ] ℤ) :
    v ∈ (Representation.trivial ℤ ℤˣ ℤ).realInvariants :=
  (Representation.mem_invariants ((Representation.trivial ℤ ℤˣ ℤ).baseChange ℝ) v).2 fun σ => by
    rw [Representation.baseChange_apply]
    simp [Representation.trivial, LinearMap.baseChange_one]

/-- Non-instance: for `ℤˣ` acting on `ℤ` by sign, `1 ⊗ 1 ∉ U` (`U = 0`). Catches the invariance
condition dropped (`U = X_*(T)_ℝ`).
Catalogue: nt-def-the-real-vector-space-u-and-its-dominant-cone-u. -/
theorem one_tmul_notMem_realInvariants_signRep :
    (1 : ℝ) ⊗ₜ[ℤ] (1 : ℤ) ∉ signRep.realInvariants := fun h => by
  have h1 := (Representation.mem_invariants (signRep.baseChange ℝ) _).1 h (-1)
  rw [Representation.baseChange_apply] at h1
  have h2 := congrArg (AlgebraTensorModule.rid ℤ ℝ ℝ) h1
  norm_num [signRep, LinearMap.baseChange_tmul, AlgebraTensorModule.rid_tmul] at h2

/-- `1 ⊗ 1` (the fundamental coweight `α^∨/2`) lies in `U⁺` for `PGL₂` with trivial action.
Catches a dominance test with the wrong sign.
Catalogue: nt-def-the-real-vector-space-u-and-its-dominant-cone-u. -/
theorem one_tmul_mem_dominantInvariantCone :
    (1 : ℝ) ⊗ₜ[ℤ] (1 : ℤ) ∈ pgl2Base.dominantInvariantCone (Representation.trivial ℤ ℤˣ ℤ) :=
  ⟨mem_realInvariants_trivial _, fun i hi => by
    obtain rfl : i = 0 := Finset.mem_singleton.1 hi
    rw [rid_pairing_pgl2]
    exact zero_le_one⟩

/-- Non-instance: `-1 ⊗ 1` is invariant but not dominant. Catches a cone without the dominance
condition, or with the wrong sign.
Catalogue: nt-def-the-real-vector-space-u-and-its-dominant-cone-u. -/
theorem neg_one_tmul_notMem_dominantInvariantCone :
    (-1 : ℝ) ⊗ₜ[ℤ] (1 : ℤ) ∉ pgl2Base.dominantInvariantCone (Representation.trivial ℤ ℤˣ ℤ) :=
  fun h => by
    have h1 := h.2 0 (Finset.mem_singleton_self 0)
    rw [rid_pairing_pgl2] at h1
    norm_num at h1

/-- Every element of the cone on the simple coroot of `PGL₂` is `≥ 0` in `ℝ ⊗ ℤ ≅ ℝ`. -/
theorem rid_nonneg_of_mem_hull {x : ℝ ⊗[ℤ] ℤ} (hx : x ∈ PointedCone.hull ℝ
    ((fun i => (1 : ℝ) ⊗ₜ[ℤ] pgl2Datum.coroot i) '' (pgl2Base.support : Set (Fin 2)))) :
    0 ≤ AlgebraTensorModule.rid ℤ ℝ ℝ x := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, hi, rfl⟩ := hy
    obtain rfl : i = 0 := Finset.mem_singleton.1 (Finset.mem_coe.1 hi)
    rw [rid_coroot_pgl2]
    exact zero_le_two
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact add_nonneg hy hz
  | smul a y _ hy =>
    change 0 ≤ AlgebraTensorModule.rid ℤ ℝ ℝ ((a : ℝ) • y)
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg a.2 hy

/-- `0 ∈ U⁺`. -/
theorem zero_mem_dominantInvariantCone :
    (0 : ℝ ⊗[ℤ] ℤ) ∈ pgl2Base.dominantInvariantCone (Representation.trivial ℤ ℤˣ ℤ) :=
  ⟨Submodule.zero_mem _, fun i _ => by simp⟩

/-- `0 ⪯ 1 ⊗ 1` for `PGL₂`: `1 ⊗ 1 = ½ α^∨` is a nonnegative REAL combination of the
simple coroot. Catches integral coefficients (the order on `X_*(T)`, where `0 ≰ ω^∨`).
Catalogue: nt-not-dominance-order-on-coweights. -/
theorem relativeDominanceLE_zero_one :
    pgl2Base.RelativeDominanceLE (Representation.trivial ℤ ℤˣ ℤ) 0 ((1 : ℝ) ⊗ₜ[ℤ] (1 : ℤ)) := by
  have hc : (1 : ℝ) ⊗ₜ[ℤ] (1 : ℤ) = (1 / 2 : ℝ) • ((1 : ℝ) ⊗ₜ[ℤ] pgl2Datum.coroot 0) := by
    apply (AlgebraTensorModule.rid ℤ ℝ ℝ).injective
    rw [map_smul, rid_coroot_pgl2]
    norm_num [AlgebraTensorModule.rid_tmul]
  refine ⟨zero_mem_dominantInvariantCone, one_tmul_mem_dominantInvariantCone, ?_⟩
  rw [sub_zero, hc]
  exact Submodule.smul_mem _ (⟨1 / 2, by norm_num⟩ : {c : ℝ // 0 ≤ c})
    (Submodule.subset_span ⟨0, Finset.mem_singleton_self 0, rfl⟩)

/-- Non-instance: `1 ⊗ 1 ⋠ 0`. Catches the order reversed (`ν' - ν` in the cone).
Catalogue: nt-not-dominance-order-on-coweights. -/
theorem not_relativeDominanceLE_one_zero :
    ¬ pgl2Base.RelativeDominanceLE (Representation.trivial ℤ ℤˣ ℤ) ((1 : ℝ) ⊗ₜ[ℤ] (1 : ℤ)) 0 :=
  fun h => by
    have h1 := rid_nonneg_of_mem_hull h.2.2
    norm_num [AlgebraTensorModule.rid_tmul] at h1

/-- Non-instance: `-1 ⊗ 1 ⋠ 0`, though `0 - (-1 ⊗ 1) = ½ α^∨`: `-1 ⊗ 1 ∉ U⁺`. Catches the order
defined on all of `X_*(T)_ℝ` instead of `U⁺`.
Catalogue: nt-not-dominance-order-on-coweights. -/
theorem not_relativeDominanceLE_neg_one_zero :
    ¬ pgl2Base.RelativeDominanceLE (Representation.trivial ℤ ℤˣ ℤ) ((-1 : ℝ) ⊗ₜ[ℤ] (1 : ℤ)) 0 :=
  fun h => neg_one_tmul_notMem_dominantInvariantCone h.1

end Coweights

section RelativePosition

open FlagVariety

variable {G : Type*} [Group G]

/-- `inv(gK, g'K) = K g⁻¹g' K`, whatever the representatives. -/
theorem relativePosition_mk (K : Subgroup G) (g g' : G) :
    relativePosition (B := K) (g : G ⧸ K) (g' : G ⧸ K) = DoubleCoset.mk K K (g⁻¹ * g') := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K g
  obtain ⟨k', hk'⟩ := QuotientGroup.mk_out_eq_mul K g'
  unfold relativePosition
  rw [hk, hk']
  exact ((DoubleCoset.eq _ _ _ _).2 ⟨(k : G)⁻¹, K.inv_mem k.2, k', k'.2, by group⟩).symm

/-- Degenerate: a point is in relative position `K·1·K` to itself. Catches a basepoint convention
giving the class of `g²` or `g⁻²` on the diagonal.
Catalogue: nt-not-relative-position-cartan-iwahori-invariant. -/
theorem relativePosition_self (K : Subgroup G) (x : G ⧸ K) :
    relativePosition (B := K) x x = DoubleCoset.mk K K 1 :=
  congrArg (DoubleCoset.mk K K) (inv_mul_cancel _)

/-- Characterisation: the relative position is invariant under the diagonal action of `G`,
`inv(hx, hy) = inv(x, y)`. Catches a formula not invariant under left translation (the
right-coset order `K g g'⁻¹ K`, or a class depending on `g` or `g'` alone).
Catalogue: nt-not-relative-position-cartan-iwahori-invariant. -/
theorem relativePosition_smul (K : Subgroup G) (h : G) (x y : G ⧸ K) :
    relativePosition (B := K) (h • x) (h • y) = relativePosition (B := K) x y := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    induction y using QuotientGroup.induction_on with
    | H g' =>
      rw [MulAction.Quotient.smul_coe, MulAction.Quotient.smul_coe, relativePosition_mk,
        relativePosition_mk, smul_eq_mul, smul_eq_mul, mul_inv_rev, mul_assoc,
        inv_mul_cancel_left]

/-- In `Multiplicative ℤ` with `K = ⊥`, `inv(1, t) = t`, not `t⁻¹` (`t = ofAdd 1`): the
source's `g⁻¹g'`. Catches the opposite order `g'⁻¹g`.
Catalogue: nt-not-relative-position-cartan-iwahori-invariant. -/
theorem relativePosition_bot_ne_inv :
    relativePosition (B := (⊥ : Subgroup (Multiplicative ℤ))) (QuotientGroup.mk 1)
      (QuotientGroup.mk (Multiplicative.ofAdd 1)) ≠
        DoubleCoset.mk ⊥ ⊥ (Multiplicative.ofAdd (-1)) := by
  rw [relativePosition_mk]
  intro h
  obtain ⟨a, ha, c, hc, e⟩ := (DoubleCoset.eq _ _ _ _).1 h
  rw [Subgroup.mem_bot] at ha hc
  subst ha hc
  exact absurd (congrArg Multiplicative.toAdd e) (by simp)

end RelativePosition

end AlgebraicGeometry.AffineGroupScheme.UnramifiedExample
