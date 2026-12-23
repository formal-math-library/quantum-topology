/-
Tests for the form of Atiyah, Bott and Goldman relative to the boundary.
-/
import Canon.Geometry.Manifold.FlatConnection.AtiyahBottGoldmanForm
import Canon.Geometry.Manifold.QuasiHamiltonian.Sanity
import Canon.Geometry.Orbifold.Topological.Sanity
import Canon.Goldman.ParabolicPairing.Sanity
import Canon.Geometry.Orbifold.SymplecticAtlas.Sanity
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Quaternion
import Canon.Lemmas.Goldman.Parabolic.ConeOrbifold
import Canon.Lemmas.Goldman.Parabolic.PillowcaseForm
import Canon.Lemmas.Goldman.Parabolic.PositiveCharacters
import Canon.Lemmas.Goldman.Parabolic.RelativeFundamentalClass
import Mathlib.Analysis.Quaternion

/-!
# Tests for the form of Atiyah, Bott and Goldman

On the plane of characters of the torus with values in `ℝˣ` the form is `ds ∧ dt`; fixing the
holonomy of a generator of the infinite cyclic group leaves a point; a constant map to classes does not carry the form.
For the sphere with four holes and the quaternions the form on the pillowcase comes from boundary
terms, and the cone `ℝ² / ±1` of the torus is an orbifold carrying the form.
-/

namespace Goldman.AtiyahBottGoldmanSanity

open Goldman.ParabolicPairingSanity LieGroup LieGroup.QuasiHamiltonianSanity
open scoped Manifold ContDiff commutatorElement Quaternion

noncomputable section

/-- `Ad` of `ℝˣ` is trivial. -/
theorem adRepresentation_real (g : ℝˣ) (X : GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) :
    LieGroup.adRepresentation 𝓘(ℝ, ℝ) ℝˣ g X = X := by
  show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝˣ => g * x * g⁻¹) 1 X = X
  rw [show (fun x : ℝˣ => g * x * g⁻¹) = id from funext fun x => mul_inv_cancel_comm g x,
    mfderiv_id]
  rfl

/-- The unit `exp t`. -/
def expReal (t : ℝ) : ℝˣ :=
  Units.mk0 (Real.exp t) (Real.exp_ne_zero t)

/-- A smooth exponential has the differential of its exponent as velocity. -/
theorem velocity_expReal {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {π : Type}
    [Group π] (hol : F → π →* ℝˣ) (γ : π) (L : F →L[ℝ] ℝ)
    (h : ∀ p, hol p γ = expReal (L p)) (p v : F) :
    @id ℝ (holonomyVelocity 𝓘(ℝ, ℝ) 𝓘(ℝ, F) hol p v γ) = L v := by
  have e : (fun q => hol q γ) = fun q => expReal (L q) := funext h
  have hd : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) (fun q => expReal (L q)) p (Real.exp (L p) • L) := by
    refine ⟨?_, ?_⟩
    · rw [Units.isOpenEmbedding_val.isInducing.continuousAt_iff]
      exact (Real.continuous_exp.comp L.continuous).continuousAt
    have hf : HasFDerivAt (fun q : F => Real.exp (L q)) (Real.exp (L p) • L) p := L.hasFDerivAt.exp
    exact hf.hasFDerivWithinAt
  show @id ℝ (rightMaurerCartan 𝓘(ℝ, ℝ) (hol p γ)
    (fun i => mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) (fun q => hol q γ) p (![v] i))) = _
  rw [show (fun i => mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) (fun q => hol q γ) p (![v] i)) =
      ![mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) (fun q => hol q γ) p v] from funext fun i => by fin_cases i; rfl]
  refine (rightMaurerCartan_units (hol p γ) _).trans ?_
  rw [e, hd.mfderiv, h]
  show Real.exp (L p) * L v * (Real.exp (L p))⁻¹ = _
  field_simp

theorem contMDiff_expReal {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : F →L[ℝ] ℝ) :
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ fun q => expReal (L q) :=
  ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    (Real.contDiff_exp.comp L.contDiff).contMDiff

/-- The linear form of the loop `γ` of the torus. -/
def torusExponent (γ : Multiplicative (ℤ × ℤ)) : ℝ × ℝ →L[ℝ] ℝ :=
  ((γ.toAdd.1 : ℤ) : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    ((γ.toAdd.2 : ℤ) : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The character `(a, b) ↦ exp (a s + b t)` of the torus at `(s, t)`. -/
def torusCharacter (p : ℝ × ℝ) : Multiplicative (ℤ × ℤ) →* ℝˣ where
  toFun γ := expReal (torusExponent γ p)
  map_one' := Units.ext (by simp [expReal, torusExponent])
  map_mul' γ δ := Units.ext (by simp [expReal, torusExponent, ← Real.exp_add]; ring_nf)

/-- The loop `(1, 0)` of the torus. -/
def torusA (_ : Fin 1) : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))

/-- The loop `(0, 1)` of the torus. -/
def torusB (_ : Fin 1) : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))

/-- The two loops present the group of the torus with the relation `⁅a, b⁆ = 1`. -/
theorem isPresentedBySurfaceRelation_torus :
    Surface.IsPresentedBySurfaceRelation torusA torusB fun j : Fin 0 => j.elim0 := by
  let F := FreeGroup ((Fin 1 ⊕ Fin 1) ⊕ Fin 0)
  let x : F := FreeGroup.of (Sum.inl (Sum.inl 0))
  let y : F := FreeGroup.of (Sum.inl (Sum.inr 0))
  let f : F →* Multiplicative (ℤ × ℤ) :=
    FreeGroup.lift (Sum.elim (Sum.elim torusA torusB) fun j : Fin 0 => j.elim0)
  have hx : f x = torusA 0 := FreeGroup.lift_apply_of
  have hy : f y = torusB 0 := FreeGroup.lift_apply_of
  constructor
  · intro γ
    refine ⟨x ^ γ.toAdd.1 * y ^ γ.toAdd.2, ?_⟩
    show f _ = γ
    rw [map_mul, map_zpow, map_zpow, hx, hy]
    exact Multiplicative.toAdd.injective (by ext <;> simp [torusA, torusB])
  · set N : Subgroup F := Subgroup.normalClosure {⁅x, y⁆}
    have hN : N ≤ f.ker := Subgroup.normalClosure_le_normal (by
      simp [MonoidHom.mem_ker, commutatorElement_def, mul_comm (f y)])
    let q := QuotientGroup.mk' N
    have hc : Commute (q x) (q y) := by
      refine commutatorElement_eq_one_iff_commute.1 ?_
      rw [← map_commutatorElement]
      exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)
    let back : Multiplicative (ℤ × ℤ) →* F ⧸ N :=
      { toFun := fun γ => q x ^ γ.toAdd.1 * q y ^ γ.toAdd.2
        map_one' := by simp
        map_mul' := fun γ δ => by
          simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
          exact ((hc.symm.zpow_zpow γ.toAdd.2 δ.toAdd.1).symm.mul_mul_mul_comm _ _) }
    have hb : back.comp f = q := by
      refine FreeGroup.ext_hom _ _ fun i => ?_
      rcases i with (i | i) | i
      · fin_cases i
        simp [back, f, torusA, x]
      · fin_cases i
        simp [back, f, torusB, y]
      · exact i.elim0
    have hker : f.ker = N := le_antisymm (fun w hw => by
      refine (QuotientGroup.eq_one_iff w).1 ?_
      show q w = 1
      rw [← hb]
      show back (f w) = 1
      rw [MonoidHom.mem_ker.1 hw, map_one]) hN
    simpa [f, N, x, y, List.ofFn_succ] using hker

/-- The chain of the relation of the torus. -/
def torusChain : Multiplicative (ℤ × ℤ) × Multiplicative (ℤ × ℤ) →₀ ℤ :=
  relatorChain torusA torusB fun j : Fin 0 => j.elim0

/-- The velocity of the characters of the torus. -/
theorem velocity_torus (p v : ℝ × ℝ) (γ : Multiplicative (ℤ × ℤ)) :
    @id ℝ (holonomyVelocity 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) torusCharacter p v γ) =
      (γ.toAdd.1 : ℤ) * v.1 + (γ.toAdd.2 : ℤ) * v.2 :=
  (velocity_expReal torusCharacter γ (torusExponent γ) (fun _ => rfl) p v).trans
    (by simp [torusExponent])

/-- The cochain of the velocity `v`. -/
def torusCochain (v : ℝ × ℝ) (γ : Multiplicative (ℤ × ℤ)) : GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ :=
  show ℝ from (γ.toAdd.1 : ℤ) * v.1 + (γ.toAdd.2 : ℤ) * v.2

/-- The zero vector has velocity zero. -/
theorem velocity_zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {π : Type} [Group π]
    (hol : F → π →* ℝˣ) (p : F) (γ : π) :
    holonomyVelocity 𝓘(ℝ, ℝ) 𝓘(ℝ, F) hol p 0 γ = 0 :=
  (Manifold.pullback 𝓘(ℝ, F) 𝓘(ℝ, ℝ) (fun q => hol q γ) (rightMaurerCartan 𝓘(ℝ, ℝ)) p).map_coord_zero
    (0 : Fin 1) rfl

/-- The pairing of two velocities of the torus is their area. -/
theorem pairing_torus (p v w : ℝ × ℝ) (ξ : Fin 0 → GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) :
    parabolicCupPairing 𝓘(ℝ, ℝ) realProduct (torusCharacter p) torusChain
      (fun j : Fin 0 => j.elim0) ξ (holonomyVelocity 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) torusCharacter p v)
      (holonomyVelocity 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) torusCharacter p w) = v.1 * w.2 - w.1 * v.2 := by
  have hv : ∀ (u : ℝ × ℝ), holonomyVelocity 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) torusCharacter p u =
      torusCochain u := fun u =>
    funext (velocity_torus p u)
  rw [hv, hv]
  simp only [parabolicCupPairing, cupPairing_eq, torusChain, torusA, torusB, relatorChain, map_sub, map_sum,
    fanChain]
  simp only [map_add, Finsupp.linearCombination_single, adRepresentation_real]
  simp [List.ofFn_succ, realProduct, torusCochain]
  erw [Fin.sum_univ_four]
  simp
  show (0 : ℝ) * w.1 + v.1 * w.2 + (v.1 + v.2) * -w.1 + v.2 * -w.2 -
    (v.1 * -w.1 + v.2 * -w.2 + 2 * (0 * 0)) = _
  ring

/-- An additive cochain on the torus is the velocity of a vector. -/
theorem cocycle_torus {U : Multiplicative (ℤ × ℤ) → ℝ} (h : ∀ γ δ, U (γ * δ) = U γ + U δ)
    (γ : Multiplicative (ℤ × ℤ)) : U γ = (γ.toAdd.1 : ℤ) * U (.ofAdd (1, 0)) +
      (γ.toAdd.2 : ℤ) * U (.ofAdd (0, 1)) := by
  let f : ℤ × ℤ →+ ℝ := AddMonoidHom.mk' (fun a => U (.ofAdd a)) fun a b => h _ _
  obtain ⟨⟨m, n⟩, rfl⟩ := Multiplicative.ofAdd.surjective γ
  show f (m, n) = m * f (1, 0) + n * f (0, 1)
  rw [show ((m, n) : ℤ × ℤ) = m • (1, 0) + n • (0, 1) by simp, map_add, map_zsmul, map_zsmul,
    zsmul_eq_mul, zsmul_eq_mul]

/-- On the characters of the torus the form is `ds ∧ dt`. -/
theorem isAtiyahBottGoldmanForm_torus :
    IsAtiyahBottGoldmanForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) realForm torusA torusB
      (fun j : Fin 0 => j.elim0) torusChain torusCharacter fun _ => planeArea := by
  refine ⟨⟨isPresentedBySurfaceRelation_torus, by simp [torusChain]⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun γ => contMDiff_expReal (torusExponent γ), fun p v => ?_⟩
    refine ⟨fun γ δ => ?_, fun j => j.elim0⟩
    rw [adRepresentation_real]
    have key : ∀ A B C : ℝ, A = ((γ * δ).toAdd.1 : ℤ) * (@id (ℝ × ℝ) v).1 +
        ((γ * δ).toAdd.2 : ℤ) * (@id (ℝ × ℝ) v).2 →
        B = (γ.toAdd.1 : ℤ) * (@id (ℝ × ℝ) v).1 + (γ.toAdd.2 : ℤ) * (@id (ℝ × ℝ) v).2 →
        C = (δ.toAdd.1 : ℤ) * (@id (ℝ × ℝ) v).1 + (δ.toAdd.2 : ℤ) * (@id (ℝ × ℝ) v).2 →
        A = B + C := by
      rintro _ _ _ rfl rfl rfl
      simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, Int.cast_add]
      ring
    exact key _ _ _ (velocity_torus p v _) (velocity_torus p v _) (velocity_torus p v _)
  · intro p v z h
    have h' : ∀ γ, @id ℝ (holonomyVelocity 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) torusCharacter p v γ) = 0 :=
      fun γ => by
        refine (h γ).trans ?_
        rw [adRepresentation_real, sub_self]
        rfl
    have h₁ := (velocity_torus p v (.ofAdd (1, 0))).symm.trans (h' _)
    have h₂ := (velocity_torus p v (.ofAdd (0, 1))).symm.trans (h' _)
    simp at h₁ h₂
    exact Prod.ext h₁ h₂
  · intro p U hU
    refine ⟨((@id ℝ (U (.ofAdd (1, 0)))), (@id ℝ (U (.ofAdd (0, 1))))), 0, fun γ => ?_⟩
    rw [adRepresentation_real, sub_self, add_zero]
    refine Eq.trans ?_ (velocity_torus p _ γ).symm
    exact cocycle_torus (U := fun δ => @id ℝ (U δ))
      (fun a b => (hU.1 a b).trans (by rw [adRepresentation_real]; rfl)) γ
  · intro p v w ξ _
    exact (planeArea_apply _ _).trans (pairing_torus p v w ξ).symm

/-- With the opposite orientation it is not the form of the torus. -/
theorem not_isAtiyahBottGoldmanForm_torus_neg :
    ¬ IsAtiyahBottGoldmanForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) realForm torusA torusB
      (fun j : Fin 0 => j.elim0) torusChain torusCharacter fun _ => -planeArea := fun h => by
  have h' := (h.apply_eq 0 (1, 0) (0, 1) (fun j => j.elim0) fun j => j.elim0).trans
    (pairing_torus 0 (1, 0) (0, 1) _)
  change -(planeArea ![((1 : ℝ), (0 : ℝ)), (0, 1)]) = _ at h'
  rw [planeArea_apply] at h'
  norm_num at h'

/-- The two boundary loops of the annulus in its infinite cyclic group. -/
def annulusLoops (j : Fin 2) : Multiplicative ℤ :=
  ![Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1)] j

/-- The two loops present the group of the annulus with the relation `ℓ₁ ℓ₂ = 1`. -/
theorem isPresentedBySurfaceRelation_annulus :
    Surface.IsPresentedBySurfaceRelation (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0)
      annulusLoops := by
  let F := FreeGroup ((Fin 0 ⊕ Fin 0) ⊕ Fin 2)
  let x : F := FreeGroup.of (Sum.inr 0)
  let y : F := FreeGroup.of (Sum.inr 1)
  let f : F →* Multiplicative ℤ := FreeGroup.lift
    (Sum.elim (Sum.elim (fun i : Fin 0 => i.elim0) fun i : Fin 0 => i.elim0) annulusLoops)
  have hx : f x = Multiplicative.ofAdd 1 := FreeGroup.lift_apply_of
  have hy : f y = Multiplicative.ofAdd (-1) := FreeGroup.lift_apply_of
  constructor
  · intro γ
    refine ⟨x ^ γ.toAdd, ?_⟩
    show f _ = γ
    rw [map_zpow, hx, ← ofAdd_zsmul]
    simp
  · set N : Subgroup F := Subgroup.normalClosure {x * y}
    have hN : N ≤ f.ker := Subgroup.normalClosure_le_normal (by
      simp [MonoidHom.mem_ker, hx, hy])
    let q := QuotientGroup.mk' N
    have hq : q y = (q x)⁻¹ := eq_inv_of_mul_eq_one_right (by
      rw [← map_mul]
      exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl))
    let back : Multiplicative ℤ →* F ⧸ N := zpowersHom _ (q x)
    have hb : back.comp f = q := by
      refine FreeGroup.ext_hom _ _ fun i => ?_
      rcases i with (i | i) | i
      · exact i.elim0
      · exact i.elim0
      · fin_cases i
        · show back (f x) = q x
          rw [hx]
          simp [back]
        · show back (f y) = q y
          rw [hy, hq]
          simp [back]
    have hker : f.ker = N := le_antisymm (fun w hw => by
      refine (QuotientGroup.eq_one_iff w).1 ?_
      show q w = 1
      rw [← hb]
      show back (f w) = 1
      rw [MonoidHom.mem_ker.1 hw, map_one]) hN
    simpa [f, N, x, y, List.ofFn_succ] using hker

/-- The chain of the relation of the annulus. -/
def annulusChain : Multiplicative ℤ × Multiplicative ℤ →₀ ℤ :=
  relatorChain (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) annulusLoops

/-- With the boundary holonomies of the annulus fixed a point is left. -/
theorem isAtiyahBottGoldmanForm_point (u : ℝˣ) :
    IsAtiyahBottGoldmanForm 𝓘(ℝ, ℝ) (𝓡 0) realForm (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) annulusLoops annulusChain
      (fun _ : EuclideanSpace ℝ (Fin 0) => zpowersHom ℝˣ u) 0 := by
  refine ⟨⟨isPresentedBySurfaceRelation_annulus, by simp [annulusChain]⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ => contMDiff_const, fun w v => ?_⟩
    have h0 : v = 0 := Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _
    subst h0
    refine ⟨fun γ δ => ?_, fun j => ⟨0, ?_⟩⟩ <;> simp [velocity_zero]
  · intro _ _ _ _
    exact Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _
  · intro w U hU
    refine ⟨0, 0, fun γ => ?_⟩
    rw [adRepresentation_real, sub_self, add_zero]
    obtain ⟨ξ, hξ⟩ := hU.2 0
    rw [adRepresentation_real, sub_self] at hξ
    let f : ℤ →+ ℝ := AddMonoidHom.mk' (fun a => @id ℝ (U (.ofAdd a))) fun a b =>
      (hU.1 (.ofAdd a) (.ofAdd b)).trans (by rw [adRepresentation_real]; rfl)
    obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective γ
    have hn : f n = 0 := by
      rw [show n = n • (1 : ℤ) by simp, map_zsmul, show f 1 = 0 from hξ, smul_zero]
    exact (show U (.ofAdd n) = (0 : ℝ) from hn).trans (velocity_zero _ _ _).symm
  · intro w v v' ξ _
    have h0 : v' = 0 := Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _
    subst h0
    simp [parabolicCupPairing, cupPairing_eq, velocity_zero]
    symm
    simp [Finsupp.linearCombination_apply]

/-- Moving the holonomy along a boundary loop is not parabolic. -/
theorem not_isAtiyahBottGoldmanForm_boundary (m : OrthogonalStructure 𝓘(ℝ, ℝ) ℝˣ) :
    ¬ IsAtiyahBottGoldmanForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) m (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) annulusLoops annulusChain
      (fun s : ℝ => zpowersHom ℝˣ (expReal s)) 0 := fun h => by
  obtain ⟨ξ, hξ⟩ := (h.isFamily.2 (0 : ℝ) (1 : ℝ)).2 0
  rw [adRepresentation_real, sub_self, show annulusLoops 0 = Multiplicative.ofAdd 1 from rfl] at hξ
  have h' := (velocity_expReal (fun s : ℝ => zpowersHom ℝˣ (expReal s)) (Multiplicative.ofAdd 1)
    (ContinuousLinearMap.id ℝ ℝ) (fun p => by simp) 0 1).symm.trans hξ
  exact one_ne_zero (show (1 : ℝ) = 0 from h')

/-- Directions that leave the holonomies fixed are not allowed. -/
theorem not_isAtiyahBottGoldmanForm_constant :
    ∀ (m : OrthogonalStructure 𝓘(ℝ, ℝ) ℝˣ) (ℓ : Fin 2 → Multiplicative ℤ)
      (z : Multiplicative ℤ × Multiplicative ℤ →₀ ℤ),
      ¬ IsAtiyahBottGoldmanForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) m (fun i : Fin 0 => i.elim0)
        (fun i : Fin 0 => i.elim0) ℓ z (fun _ : ℝ => (1 : Multiplicative ℤ →* ℝˣ)) 0 :=
    fun m ℓ z h => by
  refine one_ne_zero (show (1 : ℝ) = 0 from h.eq_zero_of_coboundary (0 : ℝ) (1 : ℝ) 0 fun γ => ?_)
  simp [holonomyVelocity, Manifold.pullback, mfderiv_const]
  all_goals rfl

/-- Every class must be reached: one character of the torus is not the moduli space. -/
theorem not_isAtiyahBottGoldmanForm_single :
    ∀ (m : OrthogonalStructure 𝓘(ℝ, ℝ) ℝˣ) (a b : Fin 1 → Multiplicative (ℤ × ℤ))
      (z : Multiplicative (ℤ × ℤ) × Multiplicative (ℤ × ℤ) →₀ ℤ),
    ¬ IsAtiyahBottGoldmanForm 𝓘(ℝ, ℝ) (𝓡 0) m a b (fun j : Fin 0 => j.elim0) z
      (fun _ : EuclideanSpace ℝ (Fin 0) => (1 : Multiplicative (ℤ × ℤ) →* ℝˣ)) 0 := fun _ _ _ _ h => by
  obtain ⟨v, z, hv⟩ := h.exists_velocity 0 fstClass
    ⟨fun γ δ => by
      rw [adRepresentation_real]
      show ((((γ * δ).toAdd).1 : ℤ) : ℝ) = (γ.toAdd.1 : ℤ) + (δ.toAdd.1 : ℤ)
      simp, fun j => j.elim0⟩
  have h' := hv (.ofAdd (1, 0))
  rw [adRepresentation_real, sub_self, add_zero] at h'
  rw [show v = 0 from Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _] at h'
  rw [velocity_zero] at h'
  have h1 : ((1 : ℤ) : ℝ) = 0 := h'
  simp at h1

/-- The derivative of `x ↦ x |x|` is `2 |x|`. -/
theorem hasDerivAt_mul_abs (x : ℝ) : HasDerivAt (fun y : ℝ => y * |y|) (2 * |x|) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · refine ((hasDerivAt_id x).mul (hasDerivAt_abs_neg hx)).congr_deriv ?_
    simp [abs_of_neg hx]
    ring
  · rw [abs_zero, mul_zero, hasDerivAt_iff_tendsto_slope]
    refine Filter.Tendsto.congr' ?_ ((continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).mono_left
      nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [slope_def_field, mul_comm y, sub_zero, zero_mul, sub_zero, mul_div_cancel_right₀ _ hy]
  · refine ((hasDerivAt_id x).mul (hasDerivAt_abs_pos hx)).congr_deriv ?_
    simp [abs_of_pos hx]
    ring

/-- A shear of the plane that is differentiable once but not twice. -/
def shear (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, p.2 + p.1 * |p.1|)

/-- The shear is area preserving and differentiable, but holonomies have to vary smoothly: it
does not give the form of the torus. -/
theorem not_isAtiyahBottGoldmanForm_shear :
    ¬ IsAtiyahBottGoldmanForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) realForm torusA torusB
      (fun j : Fin 0 => j.elim0) torusChain (fun p => torusCharacter (shear p))
      fun _ => planeArea := fun h => by
  have hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × ℝ => ((torusCharacter (shear p) (.ofAdd (0, 1)) : ℝˣ) : ℝ)) :=
    Units.contMDiff_val.comp (h.isFamily.1 (.ofAdd (0, 1)))
  have he : ∀ p : ℝ × ℝ, ((torusCharacter (shear p) (.ofAdd (0, 1)) : ℝˣ) : ℝ) =
      Real.exp (p.2 + p.1 * |p.1|) := fun p => by
    simp [torusCharacter, expReal, torusExponent, shear]
  have hg : ContDiff ℝ ∞ fun x : ℝ => x * |x| := by
    have h1 := ((contMDiff_iff_contDiff.1 hc).comp
      (contDiff_id.prodMk (contDiff_const (c := (0 : ℝ))))).log fun x => by
        simp only [Function.comp_apply, he]
        exact Real.exp_ne_zero _
    simpa [Function.comp_def, he] using h1
  have hd : deriv (fun x : ℝ => x * |x|) = fun x => 2 * |x| :=
    funext fun x => (hasDerivAt_mul_abs x).deriv
  have h2 : DifferentiableAt ℝ (fun x : ℝ => 2 * |x|) 0 :=
    hd ▸ ((contDiff_infty_iff_deriv.1 hg).2.differentiable (by simp)) 0
  exact not_differentiableAt_abs_zero (by simpa using h2.const_mul (1 / 2))

/-! ### The plane of characters as an orbifold -/

open TopologicalSpace TopologicalOrbifold TopologicalOrbifoldSanity SymplecticAtlasSanity

attribute [local instance] rotationAction rotationTopAction

/-- Velocities may be computed on an open set of coordinates. -/
theorem velocity_expReal_opens {m : ℕ} (U : Opens (EuclideanSpace ℝ (Fin m))) {π : Type}
    [Group π] (hol : U → π →* ℝˣ) (γ : π) (L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
    (h : ∀ p, hol p γ = expReal (L p.1)) (p : U) (v : EuclideanSpace ℝ (Fin m)) :
    @id ℝ (holonomyVelocity 𝓘(ℝ, ℝ) (𝓡 m) hol p v γ) = L v := by
  let hol' : EuclideanSpace ℝ (Fin m) → Multiplicative ℤ →* ℝˣ := fun q => zpowersHom ℝˣ (expReal (L q))
  have e : (fun q => hol q γ) = (fun q => expReal (L q)) ∘ Subtype.val := funext h
  have hd : mfderiv (𝓡 m) 𝓘(ℝ, ℝ) (fun q => hol q γ) p v =
      mfderiv (𝓡 m) 𝓘(ℝ, ℝ) (fun q => expReal (L q)) p.1 v := by
    rw [e]
    refine (DFunLike.congr_fun (mfderiv_comp p (g := fun q => expReal (L q))
      ((contMDiff_expReal L).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞) (U := U)).mdifferentiableAt (by simp))) v).trans ?_
    rw [Manifold.mfderiv_opens_subtype_val]
    rfl
  refine Eq.trans ?_ (velocity_expReal hol' (Multiplicative.ofAdd 1) L (fun q => by simp [hol']) p.1 v)
  show @id ℝ (rightMaurerCartan 𝓘(ℝ, ℝ) (hol p γ)
      (fun i => mfderiv (𝓡 m) 𝓘(ℝ, ℝ) (fun q => hol q γ) p (![v] i))) =
    @id ℝ (rightMaurerCartan 𝓘(ℝ, ℝ) (hol' p.1 (Multiplicative.ofAdd 1))
      (fun i => mfderiv (𝓡 m) 𝓘(ℝ, ℝ) (fun q => hol' q (Multiplicative.ofAdd 1)) p.1 (![v] i)))
  rw [show (fun i => mfderiv (𝓡 m) 𝓘(ℝ, ℝ) (fun q => hol q γ) p (![v] i)) =
      fun _ => mfderiv (𝓡 m) 𝓘(ℝ, ℝ) (fun q => expReal (L q)) p.1 v from
    funext fun i => by fin_cases i; exact hd, h, show (fun q => hol' q (Multiplicative.ofAdd 1)) = fun q => expReal (L q) from
    funext fun q => by simp [hol'], show hol' p.1 (Multiplicative.ofAdd 1) = expReal (L p.1) by
    simp [hol']]
  rfl

/-- The coordinates `(v₀, v₁)` as a pair. -/
def pairMap : Plane →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (0 : Fin 2)).prod (EuclideanSpace.proj 1)

/-- The class of the character with coordinates `v`. -/
def coneClass : ConeSpace 1 → CharacterVariety.HomConj (Multiplicative (ℤ × ℤ)) ℝˣ :=
  Quotient.lift (fun v : (⊤ : Opens Plane) =>
      CharacterVariety.HomConj.mk (torusCharacter (pairMap v.1))) fun v w h => by
    obtain ⟨ζ, rfl⟩ := h
    have hζ : ζ = 1 := Subsingleton.elim _ _
    rw [hζ]
    simp

/-- The classes of the characters of the plane, in the moduli space of the closed torus. -/
def coneModuli (q : ConeSpace 1) :
    FlatConnection.boundaryHolonomyModuli (fun j : Fin 0 => (j.elim0 : Multiplicative (ℤ × ℤ)))
      (fun j : Fin 0 => (j.elim0 : ConjClasses ℝˣ)) :=
  ⟨coneClass q, by
    induction q using Quotient.inductionOn with
    | _ v => exact ⟨_, rfl, fun j => j.elim0⟩⟩

/-- Different points of the plane give different classes. -/
theorem injective_coneModuli : Function.Injective coneModuli := by
  intro q q' h
  induction q using Quotient.inductionOn with
  | _ v =>
  induction q' using Quotient.inductionOn with
  | _ w =>
  obtain ⟨γ, hγ⟩ := (Quotient.exact (congrArg Subtype.val h) :
    CharacterVariety.IsHomConj (Multiplicative (ℤ × ℤ)) ℝˣ (torusCharacter (pairMap v.1))
      (torusCharacter (pairMap w.1)))
  have hc : ∀ δ, torusExponent δ (pairMap w.1) = torusExponent δ (pairMap v.1) := fun δ => by
    have h1 : torusCharacter (pairMap w.1) δ = γ * torusCharacter (pairMap v.1) δ * γ⁻¹ :=
      DFunLike.congr_fun hγ δ
    rw [mul_inv_cancel_comm] at h1
    exact Real.exp_injective (congrArg Units.val h1)
  have h0 := hc (.ofAdd (1, 0))
  have h1 := hc (.ofAdd (0, 1))
  simp [torusExponent, pairMap] at h0 h1
  refine congrArg (Quotient.mk _) (Subtype.ext (PiLp.ext fun i => ?_))
  fin_cases i
  · exact h0.symm
  · exact h1.symm

/-- The classes of the characters of the plane are the open part of the moduli space where both
holonomies are positive, and the parametrisation is a homeomorphism onto it. -/
theorem isOpenEmbedding_coneModuli :
    letI := homConjTopology (Multiplicative (ℤ × ℤ)) ℝˣ
    Topology.IsOpenEmbedding coneModuli := by
  let r : ℝ × ℝ → (⊤ : Opens Plane) := fun p => ⟨WithLp.toLp 2 ![p.1, p.2], trivial⟩
  let hol : ConeSpace 1 → Multiplicative (ℤ × ℤ) →* ℝˣ :=
    Quotient.lift (fun v : (⊤ : Opens Plane) => torusCharacter (pairMap v.1)) fun v w h => by
      obtain ⟨ζ, rfl⟩ := h
      rw [show ζ = 1 from Subsingleton.elim _ _]
      simp
  refine isOpenEmbedding_positiveCharacters injective_coneModuli hol
    (fun q => Quotient.inductionOn q fun _ => rfl) (fun γ => ?_)
    (fun q γ => Quotient.inductionOn q fun _ => Real.exp_pos _)
    (fun p => Quotient.mk _ (r p)) (continuous_quotient_mk'.comp (by fun_prop)) fun p => ⟨?_, ?_⟩
  · refine isQuotientMap_quotient_mk'.continuous_iff.2 ?_
    exact (contMDiff_expReal (torusExponent γ)).continuous.comp
      (pairMap.continuous.comp continuous_subtype_val)
  all_goals simp [hol, r, torusCharacter, expReal, torusExponent, pairMap]

/-- The plane of characters of the torus, as an orbifold, carries the form. -/
theorem isAtiyahBottGoldmanAtlas_torus :
    IsAtiyahBottGoldmanAtlas 𝓘(ℝ, ℝ) (coneAtlas 1) realForm torusA torusB
      (fun j : Fin 0 => j.elim0) torusChain coneModuli := by
  refine ⟨isOpenEmbedding_coneModuli, ?_⟩
  rintro c (rfl : c = cone 1)
  refine ⟨fun w => torusCharacter (pairMap w.1), fun w => rfl, ?_⟩
  have hv : ∀ (p : (cone 1).cover) (v : Plane) (γ : Multiplicative (ℤ × ℤ)),
      holonomyVelocity 𝓘(ℝ, ℝ) (𝓡 2) (fun w : (cone 1).cover => torusCharacter (pairMap w.1)) p v γ =
        holonomyVelocity 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) torusCharacter (pairMap p.1) (pairMap v) γ :=
    fun p v γ => (velocity_expReal_opens _ _ γ ((torusExponent γ).comp pairMap) (fun _ => rfl) p v).trans
      (velocity_expReal torusCharacter γ (torusExponent γ) (fun _ => rfl) (pairMap p.1) (pairMap v)).symm
  have hT := isAtiyahBottGoldmanForm_torus
  refine ⟨hT.isSurfaceData, ⟨fun γ => ((hT.isFamily.1 γ).comp
      (pairMap.contMDiff.comp contMDiff_subtype_val)), fun p v => ?_⟩, fun p v z h => ?_,
    fun p U hU => ?_, fun p v v' ξ hξ => ?_⟩
  · refine ⟨fun γ δ => ?_, fun j => j.elim0⟩
    exact ((hv p v _).trans ((hT.isFamily.2 (pairMap p.1) (pairMap v)).1 γ δ)).trans
      (congrArg₂ (· + ·) (hv p v γ).symm (congrArg _ (hv p v δ).symm))
  · have h0 := hT.eq_zero_of_coboundary (pairMap p.1) (pairMap v) z fun γ => (hv p v γ).symm.trans (h γ)
    exact PiLp.ext fun i => by
      fin_cases i
      · exact congrArg Prod.fst h0
      · exact congrArg Prod.snd h0
  · obtain ⟨u, z, hu⟩ := hT.exists_velocity (pairMap p.1) U hU
    refine ⟨(WithLp.toLp 2 ![(@id (ℝ × ℝ) u).1, (@id (ℝ × ℝ) u).2] : Plane), z, fun γ => ?_⟩
    refine (hu γ).trans (congrArg₂ (· + ·) ?_ rfl)
    refine Eq.trans ?_ (hv p _ γ).symm
    exact congrArg (fun t => holonomyVelocity 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) torusCharacter (pairMap p.1) t γ)
      (Prod.ext (by simp [pairMap]; rfl) (by simp [pairMap]; rfl))
  · refine Eq.trans ?_ ((hT.apply_eq (pairMap p.1) (pairMap v) (pairMap v') ξ fun j => j.elim0).trans
      (congrArg₂ (parabolicCupPairing _ realProduct _ torusChain _ ξ) (funext (hv p v)).symm
        (funext (hv p v')).symm))
    show SymplecticAtlasSanity.planeArea _ = LieGroup.planeArea _
    exact (SymplecticAtlasSanity.planeArea_apply _ _).trans
      (LieGroup.planeArea_apply (pairMap v) (pairMap v')).symm

/-- The map to the moduli space matters: nothing of dimension two carries the form over one
class. -/
theorem not_isAtiyahBottGoldmanAtlas_of_trivial :
    ∀ {X : Type} [TopologicalSpace X] [Nonempty X] (A : SymplecticOrbifoldAtlas 2 X)
      (m : OrthogonalStructure 𝓘(ℝ, ℝ) ℝˣ) (a b : Fin 1 → Multiplicative (ℤ × ℤ))
      (z : Multiplicative (ℤ × ℤ) × Multiplicative (ℤ × ℤ) →₀ ℤ)
      {C : Fin 0 → ConjClasses ℝˣ}
      (e : X → FlatConnection.boundaryHolonomyModuli
        (fun j : Fin 0 => (j.elim0 : Multiplicative (ℤ × ℤ))) C),
      (∀ x, (e x).1 = CharacterVariety.HomConj.mk (1 : Multiplicative (ℤ × ℤ) →* ℝˣ)) →
      ¬ IsAtiyahBottGoldmanAtlas 𝓘(ℝ, ℝ) A m a b (fun j : Fin 0 => j.elim0) z e := by
  intro X _ _ A m a b z C e he1 h
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨c, hc, hx⟩ := A.exists_mem_domain x
  obtain ⟨w, -⟩ := (range_proj c).ge hx
  obtain ⟨hol, he, hf⟩ := h.exists_holonomy c hc
  have hh : hol = fun _ => 1 := funext fun w => by
    obtain ⟨γ, hγ⟩ := (Quotient.exact ((he w).trans (he1 _)) :
      CharacterVariety.IsHomConj (Multiplicative (ℤ × ℤ)) ℝˣ (hol w) 1)
    refine MonoidHom.ext fun δ => ?_
    have h2 : (1 : ℝˣ) = γ * hol w δ * γ⁻¹ := DFunLike.congr_fun hγ δ
    rw [mul_inv_cancel_comm] at h2
    exact h2.symm
  subst hh
  have h1 := hf.eq_zero_of_coboundary w (EuclideanSpace.single 0 1) 0 fun γ => by
    rw [adRepresentation_real, sub_self]
    simp [holonomyVelocity, Manifold.pullback, mfderiv_const]
    rfl
  have h2 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) = 0 := h1
  simp at h2

/-- The plane without a strip, a pair of disjoint half-planes. -/
def slitPlane : Opens Plane :=
  ⟨{v | 1 < |v 0|}, isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous.abs⟩

/-- An orbifold must lie in the moduli space: two half-planes slid over one another, so that some
classes are reached twice, carry no such structure. -/
theorem not_isAtiyahBottGoldmanAtlas_folded :
    ∀ (A : SymplecticOrbifoldAtlas 2 slitPlane) (m : OrthogonalStructure 𝓘(ℝ, ℝ) ℝˣ)
      (a b : Fin 1 → Multiplicative (ℤ × ℤ))
      (z : Multiplicative (ℤ × ℤ) × Multiplicative (ℤ × ℤ) →₀ ℤ) {C : Fin 0 → ConjClasses ℝˣ}
      (e : slitPlane → FlatConnection.boundaryHolonomyModuli
        (fun j : Fin 0 => (j.elim0 : Multiplicative (ℤ × ℤ))) C),
      (∀ x y : slitPlane, x.1 0 = 2 → y.1 0 = -4 → x.1 1 = y.1 1 → e x = e y) →
      ¬ IsAtiyahBottGoldmanAtlas 𝓘(ℝ, ℝ) A m a b (fun j : Fin 0 => j.elim0) z e := by
  intro A m a b z C e he h
  let _ := homConjTopology (Multiplicative (ℤ × ℤ)) ℝˣ
  have h1 := congrArg (fun v : slitPlane => v.1 0) <| h.isOpenEmbedding.injective <| he
    ⟨WithLp.toLp 2 ![2, 0], by simp [slitPlane]⟩ ⟨WithLp.toLp 2 ![-4, 0], by simp [slitPlane]⟩
    rfl rfl rfl
  norm_num at h1

/-- The value on the torus: with the generators `a = (1, 0)`, `b = (0, 1)` and the product of the
reals, the form is `u a · u' b - u' a · u b` on velocities `u`, `u'`. -/
theorem isAtiyahBottGoldmanAtlas_area :
    ∀ (m : OrthogonalStructure 𝓘(ℝ, ℝ) ℝˣ), (∀ X Y : ℝ, m.form X Y = X * Y) →
    ∀ {X : Type} [TopologicalSpace X] (A : SymplecticOrbifoldAtlas 2 X)
      (z : Multiplicative (ℤ × ℤ) × Multiplicative (ℤ × ℤ) →₀ ℤ)
      {C : Fin 0 → ConjClasses ℝˣ}
      (e : X → FlatConnection.boundaryHolonomyModuli
        (fun j : Fin 0 => (j.elim0 : Multiplicative (ℤ × ℤ))) C),
      IsAtiyahBottGoldmanAtlas 𝓘(ℝ, ℝ) A m (fun _ : Fin 1 => Multiplicative.ofAdd (1, 0))
        (fun _ : Fin 1 => Multiplicative.ofAdd (0, 1)) (fun j : Fin 0 => j.elim0) z e →
      ∀ c (hc : c ∈ A.charts), ∃ hol : c.cover → Multiplicative (ℤ × ℤ) →* ℝˣ,
        (∀ w, CharacterVariety.HomConj.mk (hol w) = (e (c.proj w)).1) ∧
        ∀ w (v v' : EuclideanSpace ℝ (Fin 2)), (A.form c hc).toFun w ![v, v'] =
          @id ℝ (holonomyVelocity 𝓘(ℝ, ℝ) (𝓡 2) hol w v (.ofAdd (1, 0))) *
              @id ℝ (holonomyVelocity 𝓘(ℝ, ℝ) (𝓡 2) hol w v' (.ofAdd (0, 1))) -
            @id ℝ (holonomyVelocity 𝓘(ℝ, ℝ) (𝓡 2) hol w v' (.ofAdd (1, 0))) *
              @id ℝ (holonomyVelocity 𝓘(ℝ, ℝ) (𝓡 2) hol w v (.ofAdd (0, 1))) := by
  intro m hm X _ A z C e h c hc
  obtain ⟨hol, he, hf⟩ := h.exists_holonomy c hc
  refine ⟨hol, he, fun w v v' => ?_⟩
  refine (hf.apply_eq w v v' (fun j => j.elim0) fun j => j.elim0).trans ?_
  have hcoc : ∀ u : EuclideanSpace ℝ (Fin 2), ∀ γ δ,
      @id ℝ (holonomyVelocity 𝓘(ℝ, ℝ) (𝓡 2) hol w u (γ * δ)) =
        @id ℝ (holonomyVelocity 𝓘(ℝ, ℝ) (𝓡 2) hol w u γ) +
          @id ℝ (holonomyVelocity 𝓘(ℝ, ℝ) (𝓡 2) hol w u δ) := fun u γ δ => by
    refine ((hf.isFamily.2 w u).1 γ δ).trans ?_
    rw [adRepresentation_real]
    rfl
  have hval : ∀ (u : EuclideanSpace ℝ (Fin 2)) γ,
      @id ℝ (holonomyVelocity 𝓘(ℝ, ℝ) (𝓡 2) hol w u γ) =
        (γ.toAdd.1 : ℤ) * @id ℝ (holonomyVelocity 𝓘(ℝ, ℝ) (𝓡 2) hol w u (.ofAdd (1, 0))) +
          (γ.toAdd.2 : ℤ) * @id ℝ (holonomyVelocity 𝓘(ℝ, ℝ) (𝓡 2) hol w u (.ofAdd (0, 1))) :=
    fun u => cocycle_torus (U := fun δ => @id ℝ (holonomyVelocity 𝓘(ℝ, ℝ) (𝓡 2) hol w u δ))
      (hcoc u)
  set va : ℝ := @id ℝ (holonomyVelocity 𝓘(ℝ, ℝ) (𝓡 2) hol w v (.ofAdd (1, 0)))
  set vb : ℝ := @id ℝ (holonomyVelocity 𝓘(ℝ, ℝ) (𝓡 2) hol w v (.ofAdd (0, 1)))
  set wa : ℝ := @id ℝ (holonomyVelocity 𝓘(ℝ, ℝ) (𝓡 2) hol w v' (.ofAdd (1, 0)))
  set wb : ℝ := @id ℝ (holonomyVelocity 𝓘(ℝ, ℝ) (𝓡 2) hol w v' (.ofAdd (0, 1)))
  rw [show holonomyVelocity 𝓘(ℝ, ℝ) (𝓡 2) hol w v = torusCochain (va, vb) from funext (hval v),
    show holonomyVelocity 𝓘(ℝ, ℝ) (𝓡 2) hol w v' = torusCochain (wa, wb) from funext (hval v')]
  have hB : (m.form : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ)) = realProduct :=
    LinearMap.ext fun X => LinearMap.ext fun Y => hm X Y
  rw [hB]
  have hz : Finsupp.linearCombination ℤ (fun ab : Multiplicative (ℤ × ℤ) × Multiplicative (ℤ × ℤ) =>
      realProduct (torusCochain (va, vb) ab.1) (LieGroup.adRepresentation 𝓘(ℝ, ℝ) ℝˣ (hol w ab.1)
        (torusCochain (wa, wb) ab.2))) (z - relatorChain (fun _ : Fin 1 => Multiplicative.ofAdd (1, 0))
          (fun _ : Fin 1 => Multiplicative.ofAdd (0, 1)) fun j : Fin 0 => j.elim0) = 0 := by
    refine linearCombination_eq_zero_of_mem_boundaries₂ (f := fun γ δ =>
      (realProduct (torusCochain (va, vb) γ) (LieGroup.adRepresentation 𝓘(ℝ, ℝ) ℝˣ (hol w γ)
        (torusCochain (wa, wb) δ)) : ℝ)) (fun γ δ η => ?_) hf.isSurfaceData.2
    simp only [adRepresentation_real]
    simp [realProduct, torusCochain]
    show (_ : ℝ) * _ + _ * _ = _ * _ + _ * _
    ring
  rw [map_sub, sub_eq_zero] at hz
  simp only [parabolicCupPairing, cupPairing_eq, hz]
  simp only [relatorChain, map_sub, map_sum, fanChain]
  simp only [map_add, Finsupp.linearCombination_single, adRepresentation_real]
  simp [List.ofFn_succ, realProduct, torusCochain]
  erw [Fin.sum_univ_four]
  simp
  show (0 : ℝ) * wa + va * wb + (va + vb) * -wa + vb * -wb -
    (va * -wa + vb * -wb + 2 * (0 * 0)) = _
  ring

/-- The surface data matter: the loops `(2, 0)` and `(0, 1)` do not generate the group of the
torus, so nothing carries the form for them. -/
theorem not_isAtiyahBottGoldmanAtlas_double :
    ∀ {X : Type} [TopologicalSpace X] [Nonempty X] (A : SymplecticOrbifoldAtlas 2 X)
      (m : OrthogonalStructure 𝓘(ℝ, ℝ) ℝˣ)
      (z : Multiplicative (ℤ × ℤ) × Multiplicative (ℤ × ℤ) →₀ ℤ)
      {C : Fin 0 → ConjClasses ℝˣ}
      (e : X → FlatConnection.boundaryHolonomyModuli
        (fun j : Fin 0 => (j.elim0 : Multiplicative (ℤ × ℤ))) C),
      ¬ IsAtiyahBottGoldmanAtlas 𝓘(ℝ, ℝ) A m (fun _ : Fin 1 => Multiplicative.ofAdd (2, 0))
        (fun _ : Fin 1 => Multiplicative.ofAdd (0, 1)) (fun j : Fin 0 => j.elim0) z e := by
  intro X _ _ A m z C e h
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨c, hc, hx⟩ := A.exists_mem_domain x
  obtain ⟨v, -⟩ := (range_proj c).ge hx
  obtain ⟨hol, -, hf⟩ := h.exists_holonomy c hc
  obtain ⟨w, hw⟩ := hf.isSurfaceData.1.1 (Multiplicative.ofAdd (1, 0))
  let parity : Multiplicative (ℤ × ℤ) →* Multiplicative (ZMod 2) :=
    ((Int.castAddHom (ZMod 2)).comp (AddMonoidHom.fst ℤ ℤ)).toMultiplicative
  have h0 : parity.comp (FreeGroup.lift (Sum.elim (Sum.elim
      (fun _ : Fin 1 => Multiplicative.ofAdd ((2 : ℤ), (0 : ℤ)))
      (fun _ : Fin 1 => Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))))
      (fun j : Fin 0 => j.elim0))) = 1 := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    rcases i with (i | i) | i
    · simp [parity]
      decide
    · simp [parity]
    · exact i.elim0
  have h1 := DFunLike.congr_fun h0 w
  rw [MonoidHom.comp_apply, hw] at h1
  simp [parity] at h1

/-- A family of holonomies carries one form only. -/
theorem eq_of_isAtiyahBottGoldmanForm {E H G F K W π : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [TopologicalSpace W]
    [ChartedSpace K W] [Group π] {g r : ℕ} {a b : Fin g → π} {ℓ : Fin r → π} {z : π × π →₀ ℤ}
    {m : OrthogonalStructure I G} {hol : W → π →* G}
    {β β' : (w : W) → TangentSpace J w [⋀^Fin 2]→L[ℝ] ℝ}
    (h : IsAtiyahBottGoldmanForm I J m a b ℓ z hol β)
    (h' : IsAtiyahBottGoldmanForm I J m a b ℓ z hol β') : β = β' := by
  funext w
  refine ContinuousAlternatingMap.ext fun v => ?_
  choose ξ hξ using (h.isFamily.2 w (v 0)).2
  rw [show v = ![v 0, v 1] from funext fun i => by fin_cases i <;> rfl]
  exact (h.apply_eq w (v 0) (v 1) ξ hξ).trans (h'.apply_eq w (v 0) (v 1) ξ hξ).symm

section Surface

variable {E H G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G]
  [Group G] [LieGroup I ∞ G] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type}
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} {W : Type} [TopologicalSpace W]
  [ChartedSpace K W] {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] {o : Manifold.Orientation (𝓡∂ 2) S} {x : S}
  {g r : ℕ} {a b : Fin g → FundamentalGroup.Concat S x}
  {ℓ : Fin r → FundamentalGroup.Concat S x}
  {z z' : FundamentalGroup.Concat S x × FundamentalGroup.Concat S x →₀ ℤ}
  {m : OrthogonalStructure I G} {hol : W → FundamentalGroup.Concat S x →* G}
  {β : (w : W) → TangentSpace J w [⋀^Fin 2]→L[ℝ] ℝ}

/-- On a connected surface the chain of the form is a cycle of the relative fundamental class. -/
theorem isRelativeFundamentalGroupCycle_of_isAtiyahBottGoldmanForm [ConnectedSpace S]
    (h : Surface.IsStandardGeneratorSystem o x a b ℓ)
    (hf : IsAtiyahBottGoldmanForm I J m a b ℓ z hol β) :
    IsRelativeFundamentalGroupCycle o x ℓ z :=
  h.isRelativeFundamentalGroupCycle_iff.2 hf.isSurfaceData.2

/-- Every cycle of the relative fundamental class gives the same form. -/
theorem isAtiyahBottGoldmanForm_of_isRelativeFundamentalGroupCycle
    (h : Surface.IsStandardGeneratorSystem o x a b ℓ)
    (hf : IsAtiyahBottGoldmanForm I J m a b ℓ z hol β)
    (hz' : IsRelativeFundamentalGroupCycle o x ℓ z') :
    IsAtiyahBottGoldmanForm I J m a b ℓ z' hol β := by
  refine ⟨⟨hf.isSurfaceData.1, h.sub_relatorChain_mem_boundaries₂ hz'⟩, hf.isFamily,
    hf.eq_zero_of_coboundary, hf.exists_velocity, fun w v v' ξ hξ => ?_⟩
  have := hz'.isCompactConnected.2
  rw [hf.apply_eq w v v' ξ hξ]
  have hB := fun (k : G) X Y => m.adjoint_invariant k X Y
  exact (h.parabolicCupPairing_eq I (h.isRelativeFundamentalGroupCycle_iff.2 hf.isSurfaceData.2)
    m.form hB (hol w) (hf.isFamily.2 w v).1 (hf.isFamily.2 w v').1 ξ).trans
    (h.parabolicCupPairing_eq I hz' m.form hB (hol w) (hf.isFamily.2 w v).1
      (hf.isFamily.2 w v').1 ξ).symm

end Surface

section Quaternions

open scoped Quaternion

/-- The quaternion `i`. -/
def imaginaryUnit : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

/-- The unit `i` of the quaternions. -/
def quaternionI : ℍ[ℝ]ˣ where
  val := imaginaryUnit
  inv := -imaginaryUnit
  val_inv := by
    have h : imaginaryUnit.re = 0 ∧ imaginaryUnit.imI = 1 ∧ imaginaryUnit.imJ = 0 ∧
      imaginaryUnit.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
    ext <;> simp [h]
  inv_val := by
    have h : imaginaryUnit.re = 0 ∧ imaginaryUnit.imI = 1 ∧ imaginaryUnit.imJ = 0 ∧
      imaginaryUnit.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
    ext <;> simp [h]

/-- The point has no velocities. -/
theorem velocity_point {π : Type} [Group π] (hol : EuclideanSpace ℝ (Fin 0) → π →* ℍ[ℝ]ˣ)
    (w : EuclideanSpace ℝ (Fin 0)) (v : TangentSpace (𝓡 0) w) (γ : π) :
    holonomyVelocity 𝓘(ℝ, ℍ[ℝ]) (𝓡 0) hol w v γ = 0 := by
  have hv : (![v] : Fin 1 → TangentSpace (𝓡 0) w) = 0 :=
    funext fun _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _
  show @id ℍ[ℝ] (Manifold.pullback (𝓡 0) 𝓘(ℝ, ℍ[ℝ]) _ _ w ![v]) = 0
  rw [hv]
  exact ContinuousAlternatingMap.map_zero _

/-- For the non-abelian group `ℍˣ` a circle whose boundary holonomy is fixed at `i` leaves a
point: a cocycle for `Ad` that is a coboundary on the loop is one on every element, as the
elements on which it agrees with the coboundary form a subgroup. -/
theorem isAtiyahBottGoldmanForm_quaternion_point (m : OrthogonalStructure 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ) :
    IsAtiyahBottGoldmanForm 𝓘(ℝ, ℍ[ℝ]) (𝓡 0) m (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) annulusLoops annulusChain
      (fun _ : EuclideanSpace ℝ (Fin 0) => zpowersHom ℍ[ℝ]ˣ quaternionI) 0 := by
  refine ⟨⟨isPresentedBySurfaceRelation_annulus, by simp [annulusChain]⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ => contMDiff_const, fun w v => ⟨fun γ δ => ?_, fun j => ⟨0, ?_⟩⟩⟩ <;>
      simp [velocity_point]
  · intro _ _ _ _
    exact Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _
  · intro w U hU
    obtain ⟨ξ, hξ⟩ := hU.2 0
    set φ := zpowersHom ℍ[ℝ]ˣ quaternionI
    set A := LieGroup.adRepresentation 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ
    have hA : ∀ a b X, A (φ (a * b)) X = A (φ a) (A (φ b) X) := fun a b X => by
      rw [map_mul, map_mul, Module.End.mul_apply]
    let agree : Subgroup (Multiplicative ℤ) :=
      { carrier := {γ | U γ = ξ - A (φ γ) ξ}
        mul_mem' := fun {a b} ha hb => by
          show U (a * b) = _
          rw [hU.1, show U a = _ from ha, show U b = _ from hb, map_sub, hA]
          abel
        one_mem' := by
          show U 1 = _
          have h := hU.1 1 1
          rw [mul_one, map_one, map_one, Module.End.one_apply] at h
          rw [map_one, map_one, Module.End.one_apply, sub_self]
          exact left_eq_add.1 h
        inv_mem' := fun {a} ha => by
          show U a⁻¹ = _
          have h := hU.1 a⁻¹ a
          rw [show U a = _ from ha, map_sub, ← hA, inv_mul_cancel] at h
          have h1 : U (1 : Multiplicative ℤ) = 0 := by
            have h' := hU.1 1 1
            rw [mul_one, map_one, map_one, Module.End.one_apply] at h'
            exact left_eq_add.1 h'
          rw [h1, map_one φ, map_one A, Module.End.one_apply] at h
          refine (eq_neg_of_add_eq_zero_left h.symm).trans ?_
          abel }
    have hall : ∀ γ, γ ∈ agree := fun γ => by
      obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective γ
      rw [show Multiplicative.ofAdd n = Multiplicative.ofAdd (1 : ℤ) ^ n by
        rw [← ofAdd_zsmul]; simp]
      exact agree.zpow_mem hξ n
    refine ⟨0, ξ, fun γ => (hall γ).trans ?_⟩
    rw [velocity_point, zero_add]
  · intro w v v' ξ _
    simp [parabolicCupPairing, cupPairing_eq, velocity_point]
    symm
    simp [Finsupp.linearCombination_apply]

/-! ### The annulus -/

/-- The Euclidean space of dimension zero. -/
abbrev Point : Type := EuclideanSpace ℝ (Fin 0)

/-- On a point every form of positive degree is zero. -/
theorem pointForm_eq {k : ℕ} (α β : Point [⋀^Fin (k + 1)]→L[ℝ] ℝ) : α = β := by
  ext v
  rw [α.map_coord_zero 0 (Subsingleton.elim _ _), β.map_coord_zero 0 (Subsingleton.elim _ _)]

/-- The symplectic form of a point. -/
def pointSymplecticForm : SymplecticForm (𝓡 0) (⊤ : Opens Point) where
  toFun _ := (0 : Point [⋀^Fin 2]→L[ℝ] ℝ)
  contDiffWithinAt _ := contDiffWithinAt_const.congr (fun _ _ => pointForm_eq _ 0) (pointForm_eq _ 0)
  closed _ := pointForm_eq _ _
  nondegenerate _ _ _ := Subsingleton.elim (α := Point) _ _

/-- The chart of a point. -/
def pointChart : Chart 0 Point :=
  letI : MulAction PUnit.{1} (⊤ : Opens Point) :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  { domain := ⊤
    Γ := PUnit
    cover := ⊤
    continuousConstSMul := ⟨fun _ => continuous_id⟩
    φ :=
      { toFun := fun y => Quotient.mk _ ⟨y.1, trivial⟩
        invFun := Quotient.lift (fun v => (⟨v.1, trivial⟩ : (⊤ : Opens Point))) fun v w h => by
          obtain ⟨γ, rfl⟩ := h
          rfl
        left_inv := fun _ => rfl
        right_inv := fun q => Quotient.inductionOn q fun _ => rfl
        continuous_toFun := continuous_quotient_mk'.comp (continuous_subtype_val.subtype_mk _)
        continuous_invFun := continuous_quot_lift _ (continuous_subtype_val.subtype_mk _) } }

/-- A point as a symplectic orbifold. -/
def pointAtlas : SymplecticOrbifoldAtlas 0 Point where
  t2Space := inferInstance
  charts := {pointChart}
  exists_mem_domain _ := ⟨pointChart, rfl, trivial⟩
  form c hc :=
    (show c = pointChart from hc) ▸ (pointSymplecticForm : SymplecticForm (𝓡 0) pointChart.cover)
  contMDiff_smul := by
    rintro c rfl γ
    exact contMDiff_id
  pullback_smul := by
    rintro c rfl γ
    exact funext fun _ => pointForm_eq _ _
  compatible := by
    rintro c rfl d rfl x hx -
    refine ⟨pointChart, rfl, hx, Transition.refl _, Transition.refl _, ?_, ?_⟩ <;>
      refine ⟨contMDiff_id, fun v => ?_, funext fun _ => pointForm_eq _ _⟩ <;>
      exact ⟨fun a b _ => Subsingleton.elim (α := Point) a b,
        fun b => ⟨0, Subsingleton.elim (α := Point) _ b⟩⟩

/-- The classes of `i` and `i⁻¹` at the two boundary circles. -/
def annulusClasses (j : Fin 2) : ConjClasses ℍ[ℝ]ˣ :=
  ConjClasses.mk (zpowersHom ℍ[ℝ]ˣ quaternionI (annulusLoops j))

/-- With both boundary holonomies fixed the annulus has one class only, so the point is the whole
moduli space. -/
theorem isOpenEmbedding_annulusPoint :
    letI := homConjTopology (Multiplicative ℤ) ℍ[ℝ]ˣ
    Topology.IsOpenEmbedding fun _ : Point =>
      (⟨CharacterVariety.HomConj.mk (zpowersHom ℍ[ℝ]ˣ quaternionI), _, rfl, fun _ => rfl⟩ :
        FlatConnection.boundaryHolonomyModuli annulusLoops annulusClasses) := by
  let _ := homConjTopology (Multiplicative ℤ) ℍ[ℝ]ˣ
  have hone : ∀ q : FlatConnection.boundaryHolonomyModuli annulusLoops annulusClasses,
      q.1 = CharacterVariety.HomConj.mk (zpowersHom ℍ[ℝ]ˣ quaternionI) := by
    rintro ⟨q, φ, rfl, hφ⟩
    obtain ⟨c, hc⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 (hφ 0))
    refine Quotient.sound ⟨c, MonoidHom.ext fun γ => ?_⟩
    have e : zpowersHom ℍ[ℝ]ˣ quaternionI = (MulAut.conj c).toMonoidHom.comp φ := by
      refine MonoidHom.ext_mint ?_
      simpa [annulusLoops] using hc.symm
    exact DFunLike.congr_fun e γ
  refine .of_continuous_injective_isOpenMap continuous_const
    (fun _ _ _ => Subsingleton.elim _ _) fun U _ => ?_
  have : Subsingleton (FlatConnection.boundaryHolonomyModuli annulusLoops annulusClasses) :=
    ⟨fun p q => Subtype.ext ((hone p).trans (hone q).symm)⟩
  exact isOpen_discrete _

/-- For the non-abelian group `ℍˣ` the annulus with both boundary holonomies fixed has a point
as moduli space, and it carries the form of the surface with boundary. -/
theorem isAtiyahBottGoldmanAtlas_annulus :
    IsAtiyahBottGoldmanAtlas 𝓘(ℝ, ℍ[ℝ]) pointAtlas quatForm (fun i : Fin 0 => i.elim0)
      (fun i : Fin 0 => i.elim0) annulusLoops annulusChain
      fun _ : Point => (⟨CharacterVariety.HomConj.mk (zpowersHom ℍ[ℝ]ˣ quaternionI),
        _, rfl, fun _ => rfl⟩ :
          FlatConnection.boundaryHolonomyModuli annulusLoops annulusClasses) := by
  refine ⟨?_, ?_⟩
  · let _ := homConjTopology (Multiplicative ℤ) ℍ[ℝ]ˣ
    exact isOpenEmbedding_annulusPoint
  rintro c (rfl : c = pointChart)
  have hv : ∀ (w : pointChart.cover) (v : TangentSpace (𝓡 0) w) (γ : Multiplicative ℤ),
      holonomyVelocity 𝓘(ℝ, ℍ[ℝ]) (𝓡 0)
        (fun _ : pointChart.cover => zpowersHom ℍ[ℝ]ˣ quaternionI) w v γ = 0 := fun w v γ =>
    (Manifold.pullback (𝓡 0) 𝓘(ℝ, ℍ[ℝ])
      (fun _ : pointChart.cover => zpowersHom ℍ[ℝ]ˣ quaternionI γ)
      (rightMaurerCartan 𝓘(ℝ, ℍ[ℝ])) w).map_coord_zero (0 : Fin 1)
      (Subsingleton.elim (α := Point) _ _)
  refine ⟨fun _ => zpowersHom ℍ[ℝ]ˣ quaternionI, fun _ => rfl,
    (isAtiyahBottGoldmanForm_quaternion_point quatForm).isSurfaceData, ⟨fun _ => contMDiff_const, fun w v => ⟨fun γ δ => ?_, fun j => ⟨0, ?_⟩⟩⟩,
    fun _ _ _ _ => Subsingleton.elim (α := Point) _ _, fun w U hU => ?_, fun w v v' ξ _ => ?_⟩
  · simp [hv]
  · simp [hv]
  · obtain ⟨v, z, h⟩ := (isAtiyahBottGoldmanForm_quaternion_point quatForm).exists_velocity
      0 U hU
    refine ⟨0, z, fun γ => ?_⟩
    refine (h γ).trans ?_
    rw [velocity_point, hv]
  · refine ((ContinuousAlternatingMap.map_coord_zero _ (0 : Fin 2)
      (Subsingleton.elim (α := Point) _ _))).trans ?_
    simp [parabolicCupPairing, cupPairing_eq, hv]
    symm
    simp [Finsupp.linearCombination_apply]

/-- For some invariant form on `ℍˣ` the annulus with holonomy `i` round it leaves a point. -/
theorem exists_isAtiyahBottGoldmanForm_quaternion_annulus :
    ∃ m : OrthogonalStructure 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ,
      IsAtiyahBottGoldmanForm 𝓘(ℝ, ℍ[ℝ]) (𝓡 0) m (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) annulusLoops annulusChain
        (fun _ : EuclideanSpace ℝ (Fin 0) => zpowersHom ℍ[ℝ]ˣ quaternionI) 0 :=
  ⟨quatForm, isAtiyahBottGoldmanForm_quaternion_point quatForm⟩

end Quaternions

/-! ### A non-abelian group, boundary terms and an orbifold point -/

/-- On the sphere with four holes, with holonomy in the class of the quaternion `i` round every
hole, the form of the pillowcase is `-(B (k, k) / 2) da ∧ db` for every invariant form `B`. -/
theorem exists_isAtiyahBottGoldmanForm_pillowcase :
    ∀ {Γ : Type} [Group Γ] {a b : Fin 0 → Γ} {c : Fin 4 → Γ},
      Surface.IsPresentedBySurfaceRelation a b c →
      ∀ m : OrthogonalStructure 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ,
        ∃ hol : Pillowcase.regularSet → Γ →* ℍ[ℝ]ˣ,
          (∀ w j, hol w (c j) = Pillowcase.loopUnit (Pillowcase.angle w.1 j)) ∧
          IsAtiyahBottGoldmanForm 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ × ℝ) m a b c (relatorChain a b c) hol
            fun _ => (-(1 / 2) * m.form (Pillowcase.tangentVector 0 1 0)
              (Pillowcase.tangentVector 0 1 0)) • LieGroup.planeArea := by
  intro Γ _ a b c h m
  exact Pillowcase.exists_isAtiyahBottGoldmanForm h m

/-- For the torus and `ℝ ⋊ ℤˣ` the classes of pairs of translations are an orbifold carrying the
form, the area, with a group of order two fixing a point. -/
theorem exists_isAtiyahBottGoldmanAtlas_orbifold :
    ∃ (m : OrthogonalStructure FlipGroup.model FlipGroup.Flip) (π : Type) (_ : Group π)
      (a b : Fin 1 → π) (c : Fin 0 → π) (X : Type) (_ : TopologicalSpace X)
      (A : SymplecticOrbifoldAtlas 2 X) (C : Fin 0 → ConjClasses FlipGroup.Flip)
      (e : X → FlatConnection.boundaryHolonomyModuli c C),
      IsAtiyahBottGoldmanAtlas FlipGroup.model A m a b c (relatorChain a b c) e ∧
      (∃ d ∈ A.charts, Nat.card d.Γ = 2 ∧ ∃ v : d.cover, ∀ γ : d.Γ, γ • v = v) ∧
      ∀ d (hd : d ∈ A.charts) w (v v' : EuclideanSpace ℝ (Fin 2)),
        (A.form d hd).toFun w ![v, v'] = v 0 * v' 1 - v' 0 * v 1 :=
  exists_isAtiyahBottGoldmanAtlas_cone_area

end

end Goldman.AtiyahBottGoldmanSanity
