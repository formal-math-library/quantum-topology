import Canon.AlgebraicTopology.TQFT.OpenClosed.Equivariant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Trace

open TensorProduct

noncomputable section

namespace EquivariantOpenClosedSanity

/-- The character `g ↦ gⁿ` of `ℚˣ` acting on `ℚ`. -/
def charRep (n : ℤ) : Representation ℚ ℚˣ ℚ where
  toFun g := ((g : ℚ) ^ n) • LinearMap.id
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_zpow]; ring

/-- `(x, y) ↦ x y` on `ℚ` is a perfect pairing. -/
lemma mul_isPerfPair : (LinearMap.mul ℚ ℚ).IsPerfPair :=
  .of_injective (fun x y h => by simpa using LinearMap.congr_fun h 1)
    (fun x y h => by simpa using LinearMap.congr_fun h 1)

/-- `(x, y) ↦ id (x y)` on `ℚ` is a perfect pairing. -/
lemma mul_id_isPerfPair : ((LinearMap.mul ℚ ℚ).compr₂ (LinearMap.id : ℚ →ₗ[ℚ] ℚ)).IsPerfPair :=
  .of_injective (fun x y h => by simpa using LinearMap.congr_fun h 1)
    (fun x y h => by simpa using LinearMap.congr_fun h 1)

/-- The one-dimensional brane model described in the module docstring. -/
abbrev lineModel : EquivariantOpenClosedAlgebra.{0} ℚ ℚˣ ℤ where
  O _ _ := ℚ
  mul _ _ _ := LinearMap.mul ℚ ℚ
  one _ := 1
  mul_assoc _ _ _ _ x y z := by simp [_root_.mul_assoc]
  one_mul _ _ x := by simp
  mul_one _ _ x := by simp
  trace _ := LinearMap.id
  finite _ := inferInstance
  nondegenerate _ := ⟨fun x hx => by simpa using hx 1, fun y hy => by simpa using hy 1⟩
  hasPerfectPairing :=
    ⟨fun _ _ => mul_id_isPerfPair, fun _ _ x y => by simp [OpenSectorAlgebra.pairing, mul_comm]⟩
  ρ a b := charRep (b - a)
  ρ_mul a b c g x y := by
    simp only [charRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.mul_apply', smul_eq_mul]
    rw [show c - a = (b - a) + (c - b) by ring, zpow_add₀ g.ne_zero]
    ring
  trace_ρ a g x := by simp [charRep]
  C _ := ℚ
  closedPairing _ := LinearMap.mul ℚ ℚ
  closedPairing_isPerfPair _ := mul_isPerfPair
  ι g a := ((g : ℚ) ^ a) • LinearMap.id

/-- In `ℚ ⊗[ℚ] ℚ`, `x ⊗ y = (x y) ⊗ 1`. -/
lemma tmul_eq_mul_tmul_one (x y : ℚ) : x ⊗ₜ[ℚ] y = (x * y) ⊗ₜ[ℚ] (1 : ℚ) :=
  calc x ⊗ₜ[ℚ] y = x ⊗ₜ[ℚ] (y • (1 : ℚ)) := by rw [smul_eq_mul, mul_one]
    _ = (y • x) ⊗ₜ[ℚ] (1 : ℚ) := (TensorProduct.smul_tmul _ _ _).symm
    _ = _ := by rw [smul_eq_mul, mul_comm]

/-- In `ℚ ⊗[ℚ] ℚ`, `Σᵢ fᵢ ⊗ gᵢ = (Σᵢ fᵢ gᵢ) ⊗ 1`. -/
lemma sum_tmul_eq {n : ℕ} (f g : Fin n → ℚ) :
    ∑ i, f i ⊗ₜ[ℚ] g i = (∑ i, f i * g i) ⊗ₜ[ℚ] (1 : ℚ) := by
  rw [TensorProduct.sum_tmul]
  exact Finset.sum_congr rfl fun i _ => tmul_eq_mul_tmul_one _ _

/-- Characterisation: the dual basis is dual, `θ_b(x ψ^i) = i`-th coordinate of `x ∈ O_bd`.
Catalogue: qt-con-the-equivariant-two-open-strings-reorganization-map. -/
theorem pairing_dualVec {K G B₀ : Type} [Field K] [Group G]
    (X : EquivariantOpenClosedAlgebra.{0} K G B₀) (b d : B₀) (x : X.O b d)
    (i : Fin (Module.finrank K (X.O b d))) :
    X.pairing b d x (X.dualVec b d i) = (Module.finBasis K (X.O b d)).repr x i := by
  have : (X.pairing b d).IsPerfPair := X.hasPerfectPairing.isPerfPair b d
  rw [EquivariantOpenClosedAlgebra.dualVec, LinearMap.apply_toPerfPair_flip,
    Module.Basis.coord_apply]

/-- An element of `O_cb` is its expansion in the dual basis, `y = Σᵢ θ_b(ξ_i y) ξ^i`. -/
lemma sum_pairing_smul_dualVec {K G B₀ : Type} [Field K] [Group G]
    (X : EquivariantOpenClosedAlgebra.{0} K G B₀) (b c : B₀) (y : X.O c b) :
    ∑ i, X.pairing b c (Module.finBasis K (X.O b c) i) y • X.dualVec b c i = y := by
  have : (X.pairing b c).IsPerfPair := X.hasPerfectPairing.isPerfPair b c
  apply (LinearMap.IsPerfPair.bijective_right (X.pairing b c)).injective
  refine (Module.finBasis K (X.O b c)).ext fun j => ?_
  simp [pairing_dualVec, Finsupp.single_apply]

/-- The pairing `θ_a(x y)` on `O_ab ⊗ O_ba` is `G`-invariant. -/
lemma pairing_ρ {K G B₀ : Type} [Field K] [Group G]
    (X : EquivariantOpenClosedAlgebra.{0} K G B₀) (a b : B₀) (g : G) (x : X.O a b)
    (y : X.O b a) : X.pairing a b (X.ρ a b g x) (X.ρ b a g y) = X.pairing a b x y := by
  simp only [OpenSectorAlgebra.pairing, LinearMap.compr₂_apply]
  rw [← X.ρ_mul, X.trace_ρ]

/-- Characterisation: `ρ_g` fixes the unit, `ρ_g(1_a) = 1_a` (forced by multiplicativity).
Catalogue: qt-con-the-boundary-to-bulk-map-iota-g-from-an-open-string-becoming. -/
theorem ρ_one {K G B₀ : Type} [Field K] [Group G] (X : EquivariantOpenClosedAlgebra.{0} K G B₀)
    (a : B₀) (g : G) : X.ρ a a g (X.one a) = X.one a := by
  have e : X.ρ a a g (X.ρ a a g⁻¹ (X.one a)) = X.one a := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have h := X.ρ_mul a a a g (X.one a) (X.ρ a a g⁻¹ (X.one a))
  rw [X.one_mul, e, X.mul_one] at h
  exact h.symm

/-- In the line model, `Σᵢ ψ_i ψ^i = 1` over the dual bases of `O_bd`, `O_db`. -/
lemma lineModel_sum_basis_mul_dualVec (b d : ℤ) :
    ∑ i, (Module.finBasis ℚ (lineModel.O b d) i : ℚ) * (lineModel.dualVec b d i : ℚ) = 1 := by
  have h : ∀ i, (Module.finBasis ℚ (lineModel.O b d) i : ℚ) * (lineModel.dualVec b d i : ℚ) = 1 :=
    fun i => by
      have := pairing_dualVec lineModel b d (Module.finBasis ℚ (lineModel.O b d) i) i
      simpa [OpenSectorAlgebra.pairing] using this
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, _root_.mul_one]
  exact_mod_cast Module.finrank_self ℚ

/-- Characterisation (7.25): `⟨φ, ι^g(ψ)⟩_C = θ_a(ι_{g⁻¹,a}(φ) ψ)` for `φ ∈ C_{g⁻¹}`.
Catalogue: qt-con-the-boundary-to-bulk-map-iota-g-from-an-open-string-becoming. -/
theorem closedPairing_boundaryToBulk {K G B₀ : Type} [Field K] [Group G]
    (X : EquivariantOpenClosedAlgebra.{0} K G B₀) (g : G) (a : B₀) (φ : X.C g⁻¹)
    (ψ : X.O a a) :
    X.closedPairing g φ (X.boundaryToBulk g a ψ) = X.trace a (X.mul a a a (X.ι g⁻¹ a φ) ψ) := by
  have := X.closedPairing_isPerfPair g
  simp [EquivariantOpenClosedAlgebra.boundaryToBulk, OpenSectorAlgebra.pairing]

/-- Characterisation (7.25), uniqueness: `ι^g` is the only linear map `O_aa → C_g` with
`⟨φ, f(ψ)⟩_C = θ_a(ι_{g⁻¹,a}(φ) ψ)` for all `φ ∈ C_{g⁻¹}`.
Catalogue: qt-con-the-boundary-to-bulk-map-iota-g-from-an-open-string-becoming. -/
theorem boundaryToBulk_unique {K G B₀ : Type} [Field K] [Group G]
    (X : EquivariantOpenClosedAlgebra.{0} K G B₀) (g : G) (a : B₀) (f : X.O a a →ₗ[K] X.C g)
    (hf : ∀ (φ : X.C g⁻¹) (ψ : X.O a a),
      X.closedPairing g φ (f ψ) = X.trace a (X.mul a a a (X.ι g⁻¹ a φ) ψ)) :
    f = X.boundaryToBulk g a := by
  have := X.closedPairing_isPerfPair g
  refine LinearMap.ext fun ψ => ?_
  apply (LinearMap.IsPerfPair.bijective_right (X.closedPairing g)).injective
  refine LinearMap.ext fun φ => ?_
  simp only [LinearMap.flip_apply]
  rw [hf, closedPairing_boundaryToBulk]

/-- `ι` commutes with transport of the twisted sector along `g = g'`. -/
lemma ι_cast {K G B₀ : Type} [Field K] [Group G] (X : EquivariantOpenClosedAlgebra.{0} K G B₀)
    {g g' : G} (h : g = g') (a : B₀) (φ : X.C g) :
    X.ι g' a (cast (congrArg X.C h) φ) = X.ι g a φ := by
  subst h
  rfl

/-- Degenerate (`g = 1`, no holonomy): `⟨φ, ι^1(ψ)⟩_C = θ_a(ι_{1,a}(φ) ψ)` for `φ ∈ C_1`,
transported to `C_{1⁻¹}` along `inv_one`.
Catalogue: qt-con-the-boundary-to-bulk-map-iota-g-from-an-open-string-becoming. -/
theorem boundaryToBulk_one {K G B₀ : Type} [Field K] [Group G]
    (X : EquivariantOpenClosedAlgebra.{0} K G B₀) (a : B₀) (φ : X.C 1) (ψ : X.O a a) :
    X.closedPairing 1 (cast (congrArg X.C inv_one.symm) φ) (X.boundaryToBulk 1 a ψ) =
      X.trace a (X.mul a a a (X.ι 1 a φ) ψ) := by
  rw [closedPairing_boundaryToBulk, ι_cast X inv_one.symm]

/-- Agreement: with trivial holonomy `ι^1` is the open-to-closed map `ι^a` of an
`OpenClosedTransition` (2.10). If `e : C ≃ C_1` carries `ι_a` to `ι_{1,a}` and `θ_C(φ χ)` to
`⟨φ, χ⟩_C`, then `e ∘ ι^a = ι^1`; for trivial `G` this is the whole boundary-to-bulk map.
Catalogue: qt-con-the-boundary-to-bulk-map-iota-g-from-an-open-string-becoming. -/
theorem boundaryToBulk_one_eq_openToClosed {K G B₀ : Type} [Field K] [Group G]
    (X : EquivariantOpenClosedAlgebra.{0} K G B₀) (C : ClosedStringAlgebra.{0} K)
    (T : OpenClosedTransition C X.toOpenSectorAlgebra) (e : C.carrier ≃ₗ[K] X.C 1)
    (hι : ∀ (a : B₀) (φ : C.carrier), X.ι 1 a (e φ) = T.closedToOpen a φ)
    (hform : ∀ φ χ : C.carrier,
      X.closedPairing 1 (cast (congrArg X.C inv_one.symm) (e φ)) (e χ) = C.form (φ * χ))
    (a : B₀) (ψ : X.O a a) :
    e (T.openToClosed a ψ) = X.boundaryToBulk 1 a ψ := by
  have := X.closedPairing_isPerfPair 1
  apply (LinearMap.IsPerfPair.bijective_right (X.closedPairing 1)).injective
  refine LinearMap.ext fun φ' => ?_
  obtain ⟨φ, rfl⟩ : ∃ φ, cast (congrArg X.C inv_one.symm) (e φ) = φ' :=
    ⟨e.symm (cast (congrArg X.C inv_one) φ'), by simp⟩
  simp only [LinearMap.flip_apply]
  rw [hform, boundaryToBulk_one, hι, mul_comm φ, T.adjoint]
  simpa [OpenSectorAlgebra.pairing] using X.hasPerfectPairing.symm a a ψ (T.closedToOpen a φ)

/-- Closing the unit of the brane `W_a` with holonomy `g` gives its character at `g⁻¹`,
`ι^g(1_a) = g^{-a}`.
Catalogue: qt-con-the-boundary-to-bulk-map-iota-g-from-an-open-string-becoming. -/
theorem lineModel_boundaryToBulk_one (g : ℚˣ) (a : ℤ) :
    (lineModel.boundaryToBulk g a 1 : ℚ) = ((g : ℚ) ^ a)⁻¹ := by
  have h := closedPairing_boundaryToBulk lineModel g a 1 1
  simpa using h

/-- Agreement: with trivial holonomy `h = 1` the map is the non-equivariant module action
`φ ⊗ ψ ↦ ι_{g,a}(φ) ψ` (left action through the brane `a`).
Catalogue: qt-con-the-equivariant-bulk-to-boundary-closed-string-acts-on-open. -/
theorem bulkToBoundaryAction_one {K G B₀ : Type} [Field K] [Group G]
    (X : EquivariantOpenClosedAlgebra.{0} K G B₀) (g : G) (a b : B₀) (φ : X.C g)
    (ψ : X.O a b) :
    X.bulkToBoundaryAction g 1 a b (φ ⊗ₜ ψ) = X.mul a a b (X.ι g a φ) ψ := by
  simp [EquivariantOpenClosedAlgebra.bulkToBoundaryAction]

/-- In the line model, `φ ⊗ ψ ↦ h^{b-a} gᵃ φ ψ`; e.g. `g = 2`, `h = 3`, `a = 1`, `b = 2`
sends `1 ⊗ 1` to `6`.
Catalogue: qt-con-the-equivariant-bulk-to-boundary-closed-string-acts-on-open. -/
theorem lineModel_bulkToBoundaryAction (g h : ℚˣ) (a b : ℤ) (φ ψ : ℚ) :
    (lineModel.bulkToBoundaryAction g h a b (φ ⊗ₜ ψ) : ℚ) =
      (h : ℚ) ^ (b - a) * ((g : ℚ) ^ a * φ * ψ) := by
  simp [EquivariantOpenClosedAlgebra.bulkToBoundaryAction, charRep]

/-- Degenerate: if `O_bd = 0` there is no dual basis and the reorganisation map is zero.
Catalogue: qt-con-the-equivariant-two-open-strings-reorganization-map. -/
theorem openReorganization_eq_zero {K G B₀ : Type} [Field K] [Group G]
    (X : EquivariantOpenClosedAlgebra.{0} K G B₀) (ga gb gc : G) (a b c d : B₀)
    (h : Module.finrank K (X.O b d) = 0) : X.openReorganization ga gb gc a b c d = 0 := by
  have : IsEmpty (Fin (Module.finrank K (X.O b d))) := by rw [h]; exact Fin.isEmpty'
  simp [EquivariantOpenClosedAlgebra.openReorganization]

/-- In the line model,
`ψ ⊗ ψ' ↦ (g_a^{b-a} g_c^{d-c} (g_b g_a⁻¹)^{b-d} ψ ψ') ⊗ 1`.
Catalogue: qt-con-the-equivariant-two-open-strings-reorganization-map. -/
theorem lineModel_openReorganization (ga gb gc : ℚˣ) (a b c d : ℤ) (x y : ℚ) :
    lineModel.openReorganization ga gb gc a b c d (x ⊗ₜ y) =
      ((ga : ℚ) ^ (b - a) * (gc : ℚ) ^ (d - c) * ((gb * ga⁻¹ : ℚˣ) : ℚ) ^ (b - d) * x * y)
        ⊗ₜ[ℚ] (1 : ℚ) := by
  simp only [EquivariantOpenClosedAlgebra.openReorganization, LinearMap.sum_apply,
    TensorProduct.map_tmul]
  refine (sum_tmul_eq _ _).trans ?_
  congr 1
  have := lineModel_sum_basis_mul_dualVec b d
  calc _ = (ga : ℚ) ^ (b - a) * (gc : ℚ) ^ (d - c) * ((gb * ga⁻¹ : ℚˣ) : ℚ) ^ (b - d) * x * y *
        ∑ i, (Module.finBasis ℚ (lineModel.O b d) i : ℚ) * (lineModel.dualVec b d i : ℚ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.mul_apply', charRep,
          MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
        ring
    _ = _ := by rw [this, _root_.mul_one]

/-- Non-instance of the untwisted formula: with `g_a = 2`, `g_b = g_c = 1` and labels
`a = c = d = 0`, `b = 1`, the holonomy `g_b g_a⁻¹` on `ψ^i` cancels `ρ_{g_a}` on `ψ`:
`1 ⊗ 1 ↦ 1 ⊗ 1` (not `2 ⊗ 1`).
Catalogue: qt-con-the-equivariant-two-open-strings-reorganization-map. -/
theorem lineModel_openReorganization_cancel :
    lineModel.openReorganization (Units.mk0 2 two_ne_zero) 1 1 0 1 0 0 ((1 : ℚ) ⊗ₜ (1 : ℚ)) =
      (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ) := by
  rw [lineModel_openReorganization]
  congr 1
  norm_num

/-- Degenerate (`g₁ = g₂ = 1`, no holonomy): `ψ ↦ Σᵢ ψ ξ^i ⊗ ξ_i`.
Catalogue: qt-con-the-dual-equivariant-open-string-splitting-map-o-ac-o-ab-ten. -/
theorem openSplitting_one {K G B₀ : Type} [Field K] [Group G]
    (X : EquivariantOpenClosedAlgebra.{0} K G B₀) (a b c : B₀) (ψ : X.O a c) :
    X.openSplitting 1 1 a b c ψ =
      ∑ i, X.mul a c b ψ (X.dualVec b c i) ⊗ₜ Module.finBasis K (X.O b c) i := by
  simp [EquivariantOpenClosedAlgebra.openSplitting]

/-- Characterisation: the splitting map is dual to the joining map `O_cb ⊗ O_ba → O_ca`,
`y ⊗ x ↦ ρ_{g₂⁻¹}(y) ρ_{g₁⁻¹}(x)` (the p. 84 form `ψ ⊗ ψ' ↦ ρ_{g_a}(ψ) ρ_{g_b}(ψ')` with
`g_a = g₂⁻¹`, `g_b = g₁⁻¹`), for the pairings `θ_a(u x) θ_b(v y)` on
`(O_ab ⊗ O_bc) × (O_ba × O_cb)` and `θ_a(ψ χ)` on `O_ac × O_ca`.
Catalogue: qt-con-the-dual-equivariant-open-string-splitting-map-o-ac-o-ab-ten. -/
theorem openSplitting_dual {K G B₀ : Type} [Field K] [Group G]
    (X : EquivariantOpenClosedAlgebra.{0} K G B₀) (g₁ g₂ : G) (a b c : B₀) (ψ : X.O a c)
    (x : X.O b a) (y : X.O c b) :
    TensorProduct.lid K K
        (TensorProduct.map ((X.pairing a b).flip x) ((X.pairing b c).flip y)
          (X.openSplitting g₁ g₂ a b c ψ)) =
      X.pairing a c ψ (X.mul c b a (X.ρ c b g₂⁻¹ y) (X.ρ b a g₁⁻¹ x)) := by
  obtain ⟨x, rfl⟩ : ∃ x', x = X.ρ b a g₁ x' := ⟨X.ρ b a g₁⁻¹ x, by simp⟩
  obtain ⟨y, rfl⟩ : ∃ y', y = X.ρ c b g₂ y' := ⟨X.ρ c b g₂⁻¹ y, by simp⟩
  simp only [Representation.inv_self_apply, EquivariantOpenClosedAlgebra.openSplitting,
    LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
    map_sum, TensorProduct.map_tmul, TensorProduct.lid_tmul, smul_eq_mul, pairing_ρ]
  conv_rhs => rw [← sum_pairing_smul_dualVec X b c y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [OpenSectorAlgebra.pairing, LinearMap.compr₂_apply]
  rw [X.mul_assoc, mul_comm]

/-- In the line model, `ψ ↦ (g₁^{b-a} g₂^{c-b} ψ) ⊗ 1`; the holonomy `g₁` acts on the
`O_ab` factor and `g₂` on the `O_bc` factor.
Catalogue: qt-con-the-dual-equivariant-open-string-splitting-map-o-ac-o-ab-ten. -/
theorem lineModel_openSplitting (g₁ g₂ : ℚˣ) (a b c : ℤ) (x : ℚ) :
    lineModel.openSplitting g₁ g₂ a b c x =
      ((g₁ : ℚ) ^ (b - a) * (g₂ : ℚ) ^ (c - b) * x) ⊗ₜ[ℚ] (1 : ℚ) := by
  simp only [EquivariantOpenClosedAlgebra.openSplitting, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
  refine (sum_tmul_eq _ _).trans ?_
  congr 1
  have := lineModel_sum_basis_mul_dualVec b c
  calc _ = (g₁ : ℚ) ^ (b - a) * (g₂ : ℚ) ^ (c - b) * x *
        ∑ i, (Module.finBasis ℚ (lineModel.O b c) i : ℚ) * (lineModel.dualVec b c i : ℚ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [LinearMap.mul_apply', charRep, MonoidHom.coe_mk, OneHom.coe_mk,
          LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
        ring
    _ = _ := by rw [this, _root_.mul_one]

/-- `g ↦ diag(1, g)`, the representation trivial ⊕ sign of `ℤˣ ≅ ℤ/2` on `ℚ²`, as a
monoid homomorphism `ℤˣ →* M₂(ℚ)`. -/
def signMat : ℤˣ →* Matrix (Fin 2) (Fin 2) ℚ where
  toFun g := Matrix.diagonal fun i => if i = 0 then 1 else ((g : ℤ) : ℚ)
  map_one' := by
    show Matrix.diagonal _ = 1
    rw [← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i => by split_ifs <;> simp)
  map_mul' g h := by
    show Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i => by split_ifs <;> simp)

/-- `tr(diag(1, g)) = 1 + g`, the character of trivial ⊕ sign. -/
lemma trace_signMat (g : ℤˣ) : Matrix.trace (signMat g) = 1 + ((g : ℤ) : ℚ) := by
  show Matrix.trace (Matrix.diagonal _) = _
  simp [Fin.sum_univ_two]

/-- The `G`-action `u_a` on the Chan–Paton space `W_a = ℚ²` of the brane `a`: trivial ⊕
sign on `W_true`, trivial on `W_false`. -/
def braneRep : Bool → ℤˣ →* Matrix (Fin 2) (Fin 2) ℚ
  | true => signMat
  | false => 1

/-- `u_a(g⁻¹) (u_a(g) z) = z`. -/
lemma braneRep_inv_mul (a : Bool) (g : ℤˣ) (z : Matrix (Fin 2) (Fin 2) ℚ) :
    braneRep a g⁻¹ * (braneRep a g * z) = z := by
  rw [← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]

/-- The change-of-trivialisation action `ρ_g(ψ) = u_a(g) ψ u_b(g)⁻¹` of `ℤˣ` on
`O_ab = M₂(ℚ)` (7.19). -/
def conjRep (a b : Bool) : Representation ℚ ℤˣ (Matrix (Fin 2) (Fin 2) ℚ) where
  toFun g := LinearMap.mulLeft ℚ (braneRep a g) ∘ₗ LinearMap.mulRight ℚ (braneRep b g⁻¹)
  map_one' := LinearMap.ext fun x => by simp
  map_mul' g h := LinearMap.ext fun x => by simp [Matrix.mul_assoc, mul_inv_rev]

/-- `ρ_g(ψ) = u_a(g) ψ u_b(g)⁻¹`, unfolded. -/
lemma conjRep_apply (a b : Bool) (g : ℤˣ) (x : Matrix (Fin 2) (Fin 2) ℚ) :
    conjRep a b g x = braneRep a g * (x * braneRep b g⁻¹) := rfl

/-- The trace form `(x, y) ↦ tr(x y)` on `M₂(ℚ)` is nondegenerate (Mathlib only). -/
lemma matTrace_nondegenerate :
    ((LinearMap.mul ℚ (Matrix (Fin 2) (Fin 2) ℚ)).compr₂
      (Matrix.traceLinearMap (Fin 2) ℚ ℚ)).Nondegenerate := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · rw [Matrix.ext_iff_trace_mul_right]
    intro z; simpa using hx z
  · rw [Matrix.ext_iff_trace_mul_left]
    intro z; simpa using hy z

/-- The trace pairing on `M₂(ℚ)` is perfect (Mathlib only). -/
lemma matTrace_isPerfPair :
    ((LinearMap.mul ℚ (Matrix (Fin 2) (Fin 2) ℚ)).compr₂
      (Matrix.traceLinearMap (Fin 2) ℚ ℚ)).IsPerfPair :=
  .of_injective ((injective_iff_map_eq_zero _).2 fun x hx =>
      matTrace_nondegenerate.1 x fun y => by simpa using LinearMap.congr_fun hx y)
    ((injective_iff_map_eq_zero _).2 fun y hy =>
      matTrace_nondegenerate.2 y fun x => by simpa using LinearMap.congr_fun hy x)

/-- Model (Moore–Segal §7.5, Theorem 8 / eq. 7.28 over the point, `G = ℤ/2 ≅ ℤˣ`): the two
`ℤ/2`-equivariant bundles `W_true = ℚ²` (trivial ⊕ sign, `u_true(g) = diag(1, g)`) and
`W_false = ℚ²` (trivial) on `X = pt` as D-branes; `O_ab = M₂(ℚ)` with the matrix product and
`θ_a = tr`; `ρ_g(ψ) = u_a(g) ψ u_b(g)⁻¹`; `C_g = ℚ` with `⟨φ, χ⟩_C = φ χ`; `ι_{g,a}(φ) = φ u_a(g)`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §7.5, Theorem 8,
eq. 7.28, p. 62 (`X = G/H` with `H = G`, `V = W_a`); §A.4, unnumbered (fig. 48(ii)), p. 85.
Catalogue: qt-con-the-boundary-to-bulk-map-iota-g-from-an-open-string-becoming. -/
abbrev signModel : EquivariantOpenClosedAlgebra.{0} ℚ ℤˣ Bool where
  O _ _ := Matrix (Fin 2) (Fin 2) ℚ
  mul _ _ _ := LinearMap.mul ℚ (Matrix (Fin 2) (Fin 2) ℚ)
  one _ := 1
  mul_assoc _ _ _ _ x y z := Matrix.mul_assoc x y z
  one_mul _ _ x := Matrix.one_mul x
  mul_one _ _ x := Matrix.mul_one x
  trace _ := Matrix.traceLinearMap (Fin 2) ℚ ℚ
  finite _ := inferInstance
  nondegenerate _ := matTrace_nondegenerate
  hasPerfectPairing :=
    ⟨fun _ _ => matTrace_isPerfPair, fun _ _ x y => by
      show Matrix.trace (x * y) = Matrix.trace (y * x)
      exact Matrix.trace_mul_comm x y⟩
  ρ a b := conjRep a b
  ρ_mul a b c g x y := by
    simp only [LinearMap.mul_apply', conjRep_apply, Matrix.mul_assoc, braneRep_inv_mul]
  trace_ρ a g x := by
    simp only [conjRep_apply, Matrix.traceLinearMap_apply]
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one,
      Matrix.mul_one]
  C _ := ℚ
  closedPairing _ := LinearMap.mul ℚ ℚ
  closedPairing_isPerfPair _ := mul_isPerfPair
  ι g a := (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight (braneRep a g)

/-- Every open sector `O_ab = M₂(ℚ)` of the model has rank four (rank-two rule). -/
theorem finrank_signModel_O (a b : Bool) : Module.finrank ℚ (signModel.O a b) = 4 := by
  show Module.finrank ℚ (Matrix (Fin 2) (Fin 2) ℚ) = 4
  simp [Module.finrank_matrix]

/-- Between the two branes the action is one-sided, `ρ_g(ψ) = diag(1, g) ψ` on
`O_{true,false}` — the two ends of the open string carry different trivialisations (7.19). -/
theorem signModel_ρ_true_false (g : ℤˣ) (x : Matrix (Fin 2) (Fin 2) ℚ) :
    signModel.ρ true false g x = signMat g * x := by
  simp [conjRep_apply, braneRep]

/-- Closing the unit `1_a` with holonomy `g` gives the character of the brane's bundle,
`ι^g(1_a) = Tr_{W_a}(u_a(g⁻¹))` (7.25 with `ψ = 1_a`).
Catalogue: qt-con-the-boundary-to-bulk-map-iota-g-from-an-open-string-becoming. -/
theorem signModel_boundaryToBulk_one (g : ℤˣ) (a : Bool) :
    (signModel.boundaryToBulk g a 1 : ℚ) = Matrix.trace (braneRep a g⁻¹) := by
  have h := closedPairing_boundaryToBulk signModel g a 1 1
  simpa using h

/-- On the brane `true` (trivial ⊕ sign) the closed unit is `ι^{-1}(1) = 1 - 1 = 0`.
Catalogue: qt-con-the-boundary-to-bulk-map-iota-g-from-an-open-string-becoming. -/
theorem signModel_boundaryToBulk_one_true_neg :
    (signModel.boundaryToBulk (-1) true 1 : ℚ) = 0 := by
  rw [signModel_boundaryToBulk_one]
  norm_num [braneRep, trace_signMat]

/-- On the brane `true` with trivial holonomy, `ι^1(1) = dim W_true = 2`.
Catalogue: qt-con-the-boundary-to-bulk-map-iota-g-from-an-open-string-becoming. -/
theorem signModel_boundaryToBulk_one_true_one :
    (signModel.boundaryToBulk 1 true 1 : ℚ) = 2 := by
  rw [signModel_boundaryToBulk_one]
  norm_num [braneRep, trace_signMat]

/-- On the trivial brane `false`, `ι^g(1) = dim W_false = 2` for every holonomy `g`.
Catalogue: qt-con-the-boundary-to-bulk-map-iota-g-from-an-open-string-becoming. -/
theorem signModel_boundaryToBulk_one_false (g : ℤˣ) :
    (signModel.boundaryToBulk g false 1 : ℚ) = 2 := by
  rw [signModel_boundaryToBulk_one]
  norm_num [braneRep, Matrix.trace_one]

end EquivariantOpenClosedSanity

