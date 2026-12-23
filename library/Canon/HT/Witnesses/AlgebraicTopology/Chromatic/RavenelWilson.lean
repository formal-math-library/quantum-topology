import Canon.AlgebraicTopology.Chromatic.RavenelWilson

noncomputable section

universe w

namespace HT.Witnesses.AlgebraicTopology.Chromatic.RavenelWilson

open DieudonneRing

section General

variable (p : ℕ) [Fact p.Prime] (κ : Type w) [Field κ] [CharP κ p] [PerfectRing κ p]

/-- The height-one Dieudonné module: `W(κ)` with `F = φ`, `V = pφ⁻¹` (a type synonym). -/
def HeightOne : Type w := WittVector p κ

instance : AddCommGroup (HeightOne p κ) := inferInstanceAs (AddCommGroup (WittVector p κ))

instance : Module (WittVector p κ) (HeightOne p κ) :=
  inferInstanceAs (Module (WittVector p κ) (WittVector p κ))

/-- The action of `D_κ` on `W(κ)` with `λ` by multiplication, `F = φ` and `V = pφ⁻¹`. -/
def heightOneAction : DieudonneRing p κ →+* Module.End ℤ (WittVector p κ) :=
  let φ : WittVector p κ ≃+* WittVector p κ := WittVector.frobeniusEquiv p κ
  let Φ (ψ : WittVector p κ ≃+* WittVector p κ) : Module.End ℤ (WittVector p κ) :=
    ψ.toAddEquiv.toIntLinearEquiv.toLinearMap
  have hφ (c : WittVector p κ) : WittVector.frobenius c = φ c := rfl
  lift (Algebra.lmul ℤ (WittVector p κ)).toRingHom (Φ φ)
    ((p : Module.End ℤ (WittVector p κ)) * Φ φ.symm)
    (LinearMap.ext fun x : WittVector p κ => by
      show φ (p • φ.symm x) = p • x
      rw [map_nsmul, RingEquiv.apply_symm_apply])
    (LinearMap.ext fun x : WittVector p κ => by
      show p • φ.symm (φ x) = p • x
      rw [RingEquiv.symm_apply_apply])
    (fun c => LinearMap.ext fun x : WittVector p κ => by
      show φ (c * x) = WittVector.frobenius c * φ x
      rw [map_mul, hφ])
    (fun c => LinearMap.ext fun x : WittVector p κ => by
      show c * (p • φ.symm x) = p • φ.symm (WittVector.frobenius c * x)
      rw [hφ, map_mul, RingEquiv.symm_apply_apply, mul_smul_comm])

instance : Module (DieudonneRing p κ) (HeightOne p κ) :=
  Module.compHom (WittVector p κ) (heightOneAction p κ)

variable {p κ}

/-- A Witt vector as an element of the height-one Dieudonné module. -/
def heightOneOf (c : WittVector p κ) : HeightOne p κ := c

theorem heightOne_ι_smul (c : WittVector p κ) (y : HeightOne p κ) : ι c • y = c • y := by
  show heightOneAction p κ (ι c) y = c • y
  rw [heightOneAction, lift_ι_apply]
  rfl

theorem heightOne_V_smul (y : HeightOne p κ) :
    V p κ • y = p • (WittVector.frobeniusEquiv p κ).symm (y : WittVector p κ) := by
  show heightOneAction p κ (V p κ) y = _
  rw [heightOneAction, lift_V_apply]
  rfl

theorem heightOne_F_smul (y : HeightOne p κ) :
    F p κ • y = WittVector.frobenius (y : WittVector p κ) := by
  show heightOneAction p κ (F p κ) y = _
  rw [heightOneAction, lift_F_apply]
  rfl

variable {M : Type*} [AddCommGroup M] [Module (WittVector p κ) M] [Module (DieudonneRing p κ) M]

/-- The Verschiebung of `⋀¹ M ≅ M`: `V` transported along `oneEquiv`. -/
def extVerschOne (hc : ∀ (c : WittVector p κ) (y : M), ι c • y = c • y) :
    ExteriorVerschiebung p κ M 1 where
  compat := hc
  toAddMonoidHom := AddMonoidHom.mk' (fun z => (exteriorPower.oneEquiv _ M).symm
      (V p κ • exteriorPower.oneEquiv _ M z)) fun a b => by
    rw [map_add, smul_add, map_add]
  map_smul c z := by
    simp only [AddMonoidHom.mk'_apply, LinearEquiv.map_smul]
    rw [← hc, ← mul_smul, V_mul_ι, mul_smul, hc, LinearEquiv.map_smul]
  map_ιMulti y := by
    simp only [AddMonoidHom.mk'_apply, exteriorPower.oneEquiv_ιMulti,
      exteriorPower.oneEquiv_symm_apply]
    congr 1
    funext i
    rw [Subsingleton.elim i 0]

/-- The `D_κ`-module structure on `⋀¹ M ≅ M`: `F`, `V` transported along `oneEquiv`. -/
def extDieudonneOne (hc : ∀ (c : WittVector p κ) (y : M), ι c • y = c • y) :
    ExteriorDieudonne p κ M 1 where
  toExteriorVerschiebung := extVerschOne hc
  frobenius := AddMonoidHom.mk' (fun z => (exteriorPower.oneEquiv _ M).symm
      (F p κ • exteriorPower.oneEquiv _ M z)) fun a b => by
    rw [map_add, smul_add, map_add]
  frobenius_smul c z := by
    simp only [AddMonoidHom.mk'_apply, LinearEquiv.map_smul]
    rw [← hc, ← mul_smul, F_mul_ι, mul_smul, hc, LinearEquiv.map_smul]
  pow_smul_frobenius_ιMulti y := by
    simp only [Nat.sub_self, pow_zero, one_smul, AddMonoidHom.mk'_apply,
      exteriorPower.oneEquiv_ιMulti, exteriorPower.oneEquiv_symm_apply]
    congr 1
    funext i
    rw [Subsingleton.elim i 0]
  frobenius_toAddMonoidHom z := by
    show (exteriorPower.oneEquiv _ M).symm (F p κ • exteriorPower.oneEquiv _ M
      ((exteriorPower.oneEquiv _ M).symm (V p κ • exteriorPower.oneEquiv _ M z))) = _
    rw [LinearEquiv.apply_symm_apply, ← mul_smul, F_mul_V, Nat.cast_smul_eq_nsmul, map_nsmul,
      LinearEquiv.symm_apply_apply, Nat.cast_smul_eq_nsmul]
  toAddMonoidHom_frobenius z := by
    show (exteriorPower.oneEquiv _ M).symm (V p κ • exteriorPower.oneEquiv _ M
      ((exteriorPower.oneEquiv _ M).symm (F p κ • exteriorPower.oneEquiv _ M z))) = _
    rw [LinearEquiv.apply_symm_apply, ← mul_smul, V_mul_F, Nat.cast_smul_eq_nsmul, map_nsmul,
      LinearEquiv.symm_apply_apply, Nat.cast_smul_eq_nsmul]

end General

/-- The Verschiebung `V = pφ⁻¹` on `⋀¹ M`, `M` the height-one Dieudonné module over `𝔽₂` (the
source's `M` at `n = 1`, `Fx = x`, `Vx = 2x`), `d = 1`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, p. 55-56, prose. -/
def heightOneExteriorVerschiebung :
    ExteriorVerschiebung 2 (ZMod 2) (HeightOne 2 (ZMod 2)) 1 :=
  extVerschOne heightOne_ι_smul

/-- The `D_κ`-module `⋀¹ M` (`F = φ`, `V = pφ⁻¹`), `M` the height-one Dieudonné module over `𝔽₂`
(the source's `M` at `n = 1`), `d = 1`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, p. 81-82, prose. -/
def heightOneExteriorDieudonne : ExteriorDieudonne 2 (ZMod 2) (HeightOne 2 (ZMod 2)) 1 :=
  extDieudonneOne heightOne_ι_smul

/-- Non-degeneracy: `V` on `⋀¹ M` is not zero (it sends the generator `x` to `2x`, and
`W(𝔽₂) = ℤ₂` has no `2`-torsion). -/
theorem heightOneExteriorVerschiebung_ιMulti_one :
    exteriorPower.oneEquiv _ _ (heightOneExteriorVerschiebung.toAddMonoidHom
      (exteriorPower.ιMulti _ 1 fun _ => heightOneOf (1 : WittVector 2 (ZMod 2)))) =
      heightOneOf (2 : WittVector 2 (ZMod 2)) := by
  rw [heightOneExteriorVerschiebung.map_ιMulti, exteriorPower.oneEquiv_ιMulti, heightOne_V_smul]
  show (2 : ℕ) • (WittVector.frobeniusEquiv 2 (ZMod 2)).symm 1 = (2 : WittVector 2 (ZMod 2))
  rw [map_one, nsmul_eq_mul, Nat.cast_ofNat, mul_one]

end HT.Witnesses.AlgebraicTopology.Chromatic.RavenelWilson
