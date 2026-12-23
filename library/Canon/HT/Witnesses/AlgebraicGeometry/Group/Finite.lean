import Canon.AlgebraicGeometry.Group.Finite
import Canon.AlgebraicGeometry.Group.Finite.Sanity
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section

universe u

open CategoryTheory WithConv TensorProduct FiniteCommGroupScheme MonoidAlgebra

namespace HT.Witnesses.AlgebraicGeometry.Group.Finite

variable {k : Type u} [Field k]

/-- The sign character `a ↦ (-1)^a` of `ℤ/2`. -/
def sgn (k : Type u) [Field k] : AddChar (ZMod 2) k := AddChar.zmodChar 2 (ζ := (-1 : k)) (by simp)

/-- The character `χ_g : h ↦ (-1)^{gh}` of `ℤ/2`. -/
def chi (k : Type u) [Field k] (g : Multiplicative (ZMod 2)) : Multiplicative (ZMod 2) →* k :=
  ((sgn k).compAddMonoidHom (AddMonoidHom.mulLeft g.toAdd)).toMonoidHom

theorem chi_apply (g h : Multiplicative (ZMod 2)) : chi k g h = sgn k (g.toAdd * h.toAdd) := rfl

theorem chi_mul (g g' h : Multiplicative (ZMod 2)) : chi k (g * g') h = chi k g h * chi k g' h := by
  simp only [chi_apply, toAdd_mul, add_mul, AddChar.map_add_eq_mul]

theorem chi_comm (g h : Multiplicative (ZMod 2)) : chi k g h = chi k h g := by
  simp only [chi_apply, mul_comm]

theorem chi_inv (g h : Multiplicative (ZMod 2)) : chi k g⁻¹ h = chi k g h⁻¹ := by
  simp only [chi_apply, toAdd_inv, neg_mul, mul_neg]

/-- The representing algebra `k[ℤ/2]` of `µ₂`. -/
abbrev H2 (k : Type u) [Field k] := MonoidAlgebra k (Multiplicative (ZMod 2))

/-- Evaluation at the character `χ_g`, a `k`-point of `Spec k[ℤ/2]`. -/
def ev (g : Multiplicative (ZMod 2)) : H2 k →ₐ[k] k := MonoidAlgebra.lift k k _ (chi k g)

theorem ev_single (g h : Multiplicative (ZMod 2)) (c : k) :
    ev g (single h c) = c * chi k g h := by
  simp [ev, lift_single]

/-- The characters as elements of the convolution algebra `A(N)*`. -/
def evConv (k : Type u) [Field k] :
    Multiplicative (ZMod 2) →* WithConv (H2 k →ₗ[k] k) where
  toFun g := toConv (ev g).toLinearMap
  map_one' := by
    ext h
    simp [ev_single, chi_apply]
  map_mul' g g' := by
    ext h
    simp [ev_single, chi_mul]

/-- The sign pairing `k[ℤ/2] → k[ℤ/2]*` as an algebra map to the convolution algebra. -/
def pairAlg (k : Type u) [Field k] : H2 k →ₐ[k] WithConv (H2 k →ₗ[k] k) :=
  MonoidAlgebra.lift k _ _ (evConv k)

theorem pairAlg_single (g : Multiplicative (ZMod 2)) (c : k) :
    pairAlg k (single g c) = c • toConv (ev g).toLinearMap := by
  simp [pairAlg, lift_single, evConv]

theorem sgn_one : sgn k 1 = -1 := by
  have : ZMod.val (1 : ZMod 2) = 1 := rfl
  rw [sgn, AddChar.zmodChar_apply, this, pow_one]

/-- The nontrivial element `σ` of `ℤ/2`. -/
abbrev sigma : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

/-- The character table `k[ℤ/2] → k^{ℤ/2}`, `x ↦ (χ_h(x))_h`. -/
def table (k : Type u) [Field k] : H2 k →ₐ[k] (Multiplicative (ZMod 2) → k) :=
  AlgHom.pi fun h => ev h

/-- The coordinate `v ↦ v_h` of `k^{ℤ/2}`. -/
def coord (k : Type u) [Field k] (h : Multiplicative (ZMod 2)) :
    (Multiplicative (ZMod 2) → k) →ₗ[k] k :=
  LinearMap.proj h

/-- The inverse of the character table, `v ↦ ½ ((v₁ + v_σ) · 1 + (v₁ - v_σ) · σ)`. -/
def untable (k : Type u) [Field k] : (Multiplicative (ZMod 2) → k) →ₗ[k] H2 k :=
  (2 : k)⁻¹ • (lsingle 1 ∘ₗ (coord k 1 + coord k sigma) +
    lsingle sigma ∘ₗ (coord k 1 - coord k sigma))

theorem table_single (g : Multiplicative (ZMod 2)) :
    table k (single g 1) = fun h => chi k h g := by
  ext h
  simp [table, ev_single]

theorem untable_apply (v : Multiplicative (ZMod 2) → k) : untable k v =
    single 1 ((2 : k)⁻¹ * (v 1 + v sigma)) + single sigma ((2 : k)⁻¹ * (v 1 - v sigma)) := by
  simp [untable, coord, smul_add, smul_sub, smul_single, smul_eq_mul, mul_add, mul_sub,
    single_add, single_sub]

theorem untable_table (h2 : (2 : k) ≠ 0) (x : H2 k) : untable k (table k x) = x := by
  suffices H : untable k ∘ₗ (table k).toLinearMap = LinearMap.id from congr($H x)
  ext g : 2
  suffices H : ∀ a : ZMod 2, untable k (table k (single (Multiplicative.ofAdd a) 1)) =
      single (Multiplicative.ofAdd a) 1 from H g.toAdd
  intro a
  rw [table_single, untable_apply]
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl
  · simp only [chi_apply, toAdd_ofAdd, toAdd_one, mul_zero, AddChar.map_zero_eq_one,
      one_add_one_eq_two, inv_mul_cancel₀ h2, sub_self, mul_zero, single_zero, add_zero]
    rfl
  · simp only [chi_apply, toAdd_ofAdd, toAdd_one, AddChar.map_zero_eq_one, sgn_one,
      mul_one]
    rw [add_neg_cancel, sub_neg_eq_add, one_add_one_eq_two, inv_mul_cancel₀ h2, mul_zero,
      single_zero, zero_add]

theorem table_injective (h2 : (2 : k) ≠ 0) : Function.Injective (table k) :=
  Function.LeftInverse.injective (untable_table h2)

theorem finrank_H2 : Module.finrank k (H2 k) = 2 :=
  FiniteCommGroupScheme.finrank_muN (k := k) 2

theorem table_bijective (h2 : (2 : k) ≠ 0) : Function.Bijective (table k) := by
  refine ⟨table_injective h2, ?_⟩
  have hdim : Module.finrank k (H2 k) = Module.finrank k (Multiplicative (ZMod 2) → k) := by
    rw [finrank_H2, Module.finrank_fintype_fun_eq_card]
    simp
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := (table k).toLinearMap)).mp (table_injective h2)

/-- The character table as an algebra isomorphism `k[ℤ/2] ≅ k × k`. -/
def tableEquiv (h2 : (2 : k) ≠ 0) : H2 k ≃ₐ[k] (Multiplicative (ZMod 2) → k) :=
  AlgEquiv.ofBijective (table k) (table_bijective h2)

/-- `k[ℤ/2]` is an étale `k`-algebra when `2 ≠ 0` in `k`. -/
theorem etale_H2 (h2 : (2 : k) ≠ 0) : Algebra.Etale k (H2 k) :=
  Algebra.Etale.of_equiv (tableEquiv h2).symm

/-- The sign pairing `k[ℤ/2] → k[ℤ/2]*`, `⟨g, h⟩ = (-1)^{gh}`. -/
def pairLin (k : Type u) [Field k] : H2 k →ₗ[k] Module.Dual k (H2 k) :=
  (WithConv.linearEquiv k _).toLinearMap ∘ₗ (pairAlg k).toLinearMap

theorem pairLin_single (g : Multiplicative (ZMod 2)) (c : k) :
    pairLin k (single g c) = c • (ev g).toLinearMap := by
  simp [pairLin, pairAlg_single]

theorem pairLin_apply_single (x : H2 k) (h : Multiplicative (ZMod 2)) :
    pairLin k x (single h 1) = table k x h := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, Pi.add_apply, hx, hy]
  | single g c => simp [pairLin_single, table, ev_single, chi_comm]

theorem pairLin_injective (h2 : (2 : k) ≠ 0) : Function.Injective (pairLin k) := fun x y hxy =>
  table_injective h2 (funext fun h => by rw [← pairLin_apply_single, ← pairLin_apply_single, hxy])

theorem pairLin_mul (x y : H2 k) :
    toConv (pairLin k (x * y)) = toConv (pairLin k x) * toConv (pairLin k y) := by
  simp [pairLin]

theorem pairLin_one : toConv (pairLin k 1) = 1 := by
  simp [pairLin]

theorem pairLin_comul (x : H2 k) : dualDistrib k (H2 k) (H2 k)
    (map (pairLin k) (pairLin k) (Coalgebra.comul (R := k) x)) =
      pairLin k x ∘ₗ LinearMap.mul' k (H2 k) := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    refine TensorProduct.ext' fun a b => ?_
    simp [pairLin_single, TensorProduct.dualDistrib_apply]
  | add x y hx hy => simp only [map_add, LinearMap.add_comp, hx, hy]
  | smul c x hx => simp only [map_smul, LinearMap.smul_comp, hx]

theorem pairLin_counit (x : H2 k) : Coalgebra.counit (R := k) x = pairLin k x 1 := by
  induction x using MonoidAlgebra.induction_on with
  | of g => simp [pairLin_single]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | smul c x hx => simp only [map_smul, LinearMap.smul_apply, hx]

theorem pairLin_antipode (x : H2 k) :
    pairLin k (HopfAlgebra.antipode k x) = pairLin k x ∘ₗ HopfAlgebra.antipode k := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    ext h
    simp [pairLin_single, ev_single, antipode_single, chi_inv]
  | add x y hx hy => simp only [map_add, LinearMap.add_comp, hx, hy]
  | smul c x hx => simp only [map_smul, LinearMap.smul_comp, hx]

/-- `µ₂ = Spec k[ℤ/2]`. -/
abbrev muTwo (k : Type u) [Field k] : FiniteCommGroupScheme k := muN k 2

/-- The Cartier self-duality `D(µ₂) ≅ µ₂` of `µ₂` over a field with `2 ≠ 0`, by the sign
pairing `⟨g, h⟩ = (-1)^{gh}` (the Cartier dual of `µ₂` is `ℤ/2`, and `ℤ/2 ≅ µ₂` as `-1 ≠ 1`). -/
def cartierDualMuTwo (h2 : (2 : k) ≠ 0) : (muTwo k).CartierDual where
  dual := muTwo k
  pairing := LinearMap.linearEquivOfInjective (pairLin k) (pairLin_injective h2)
    Subspace.dual_finrank_eq.symm
  pairing_mul := pairLin_mul
  pairing_one := pairLin_one
  dualDistrib_comul := pairLin_comul
  counit_eq := pairLin_counit
  pairing_antipode := pairLin_antipode

section MuP

variable (p : ℕ) [Fact p.Prime]

/-- The representing algebra `𝔽_p[ℤ/p]` of `µ_p` over `𝔽_p`. -/
abbrev Hp := MonoidAlgebra (ZMod p) (Multiplicative (ZMod p))

theorem pow_char_Hp (x : Hp p) : x ^ p = algebraMap (ZMod p) (Hp p) (Coalgebra.counit x) := by
  have : CharP (Hp p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (Hp p)).injective p
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [zero_pow (Fact.out : p.Prime).ne_zero]
  | add x y hx hy => rw [add_pow_char, hx, hy, map_add, map_add]
  | single g c =>
    have hg : g ^ p = 1 := by
      rw [← ofAdd_toAdd (g ^ p), toAdd_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero]
    rw [single_pow, hg, ZMod.pow_card]
    simp [CommSemiring.counit_apply]

/-- `𝔽_p[ℤ/p]` is local: `x^p = ε(x)`, so `x` is a unit when `ε(x) ≠ 0` and nilpotent otherwise. -/
theorem isLocalRing_Hp : IsLocalRing (Hp p) := by
  have hp := (Fact.out : p.Prime).ne_zero
  have unit_of : ∀ x : Hp p, Coalgebra.counit (R := ZMod p) x ≠ 0 → IsUnit x := fun x hx =>
    (isUnit_pow_iff hp).mp (pow_char_Hp p x ▸ (Ne.isUnit hx).map _)
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
  by_cases hx : Coalgebra.counit (R := ZMod p) x = 0
  · right
    refine unit_of _ ?_
    rw [map_sub, hx, sub_zero]
    simp
  · exact .inl (unit_of x hx)

end MuP

section Pad

variable (A : Type u) [CommRing A] [Bialgebra k A]

/-- `A → (A ⊗ k) ⊗ (k ⊗ k)`, `x ↦ (x ⊗ 1) ⊗ (1 ⊗ 1)`. -/
def padTo : A →ₐc[k] (A ⊗[k] k) ⊗[k] (k ⊗[k] k) :=
  (Bialgebra.TensorProduct.map (Bialgebra.TensorProduct.rid k k A).symm.toBialgHom
    (Bialgebra.TensorProduct.lid k k).symm.toBialgHom).comp
      (Bialgebra.TensorProduct.rid k k A).symm.toBialgHom

/-- `(A ⊗ k) ⊗ (k ⊗ k) → A`, `(x ⊗ a) ⊗ (b ⊗ c) ↦ a b c x`. -/
def padFrom : (A ⊗[k] k) ⊗[k] (k ⊗[k] k) →ₐc[k] A :=
  (Bialgebra.TensorProduct.rid k k A).toBialgHom.comp
    (Bialgebra.TensorProduct.map (Bialgebra.TensorProduct.rid k k A).toBialgHom
      (Bialgebra.TensorProduct.lid k k).toBialgHom)

variable {A}

theorem padTo_apply (x : A) :
    padTo (k := k) A x = (x ⊗ₜ[k] (1 : k)) ⊗ₜ[k] ((1 : k) ⊗ₜ[k] (1 : k)) := by
  simp [padTo, Bialgebra.TensorProduct.map_tmul, Bialgebra.TensorProduct.rid_symm_apply,
    Bialgebra.TensorProduct.lid_symm_apply]

theorem padFrom_tmul (x : A) (a b c : k) :
    padFrom (k := k) A ((x ⊗ₜ[k] a) ⊗ₜ[k] (b ⊗ₜ[k] c)) = (a * (b * c)) • x := by
  simp [padFrom, Bialgebra.TensorProduct.map_tmul, Bialgebra.TensorProduct.rid_tmul,
    Bialgebra.TensorProduct.lid_tmul, smul_smul, mul_comm]

theorem pad_tmul (x : A) (a b c : k) : (x ⊗ₜ[k] a) ⊗ₜ[k] (b ⊗ₜ[k] c) =
    (a * (b * c)) • ((x ⊗ₜ[k] (1 : k)) ⊗ₜ[k] ((1 : k) ⊗ₜ[k] (1 : k))) := by
  have ha : x ⊗ₜ[k] a = a • (x ⊗ₜ[k] (1 : k)) := by
    rw [← TensorProduct.tmul_smul, smul_eq_mul, mul_one]
  have hbc : b ⊗ₜ[k] c = (b * c) • ((1 : k) ⊗ₜ[k] (1 : k)) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, mul_comm, ← smul_eq_mul c b,
      TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  rw [ha, hbc, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul, mul_comm]
  exact (TensorProduct.smul_tmul' _ _ _).symm

theorem padTo_padFrom (t : (A ⊗[k] k) ⊗[k] (k ⊗[k] k)) :
    padTo (k := k) A (padFrom (k := k) A t) = t := by
  have L : (padTo (k := k) A).toLinearMap ∘ₗ (padFrom (k := k) A).toLinearMap = LinearMap.id :=
    TensorProduct.ext_fourfold' fun x a b c => by
      change padTo (k := k) A (padFrom (k := k) A _) = _
      rw [padFrom_tmul, map_smul, padTo_apply, pad_tmul x a b c]
      rfl
  exact congr($L t)

variable (A) in
/-- The unit isomorphism `A ≅ (A ⊗ k) ⊗ (k ⊗ k)` of bialgebras. -/
def padEquiv : A ≃ₐc[k] (A ⊗[k] k) ⊗[k] (k ⊗[k] k) :=
  BialgEquiv.ofBialgHom (padTo (k := k) A) (padFrom (k := k) A)
    (BialgHom.ext fun t => padTo_padFrom t)
    (BialgHom.ext fun x => by
      rw [BialgHom.comp_apply, padTo_apply, padFrom_tmul]
      simp)

end Pad

section F3

theorem two_ne_zero_F3 : (2 : ZMod 3) ≠ 0 := by decide

/-- `µ₂ = Spec 𝔽₃[ℤ/2]` over `𝔽₃`, a commutative finite group scheme of order `2`: étale, with
étale Cartier dual (`µ₂ ≅ ℤ/2` as `-1 ∈ 𝔽₃`). -/
def muTwoF3 : FiniteCommGroupScheme (ZMod 3) := muN (ZMod 3) 2

/-- `µ₃ = Spec 𝔽₃[ℤ/3]` over `𝔽₃`, the infinitesimal (connected) group scheme of order `3`. -/
def muThreeF3 : FiniteCommGroupScheme (ZMod 3) := muN (ZMod 3) 3

/-- `µ₆ = µ₂ × µ₃ = Spec (𝔽₃[ℤ/2] ⊗ 𝔽₃[ℤ/3])` over `𝔽₃`, of order `6`. -/
def muSixF3 : FiniteCommGroupScheme (ZMod 3) :=
  ⟨(muN (ZMod 3) 2).carrier ⊗[ZMod 3] (muN (ZMod 3) 3).carrier⟩

theorem muTwoF3_isEtale : muTwoF3.IsEtale := etale_H2 two_ne_zero_F3

theorem muThreeF3_isInfinitesimal : muThreeF3.IsInfinitesimal := isLocalRing_Hp 3

/-- The Cartier self-duality `D(µ₂) ≅ µ₂` over `𝔽₃`, by the sign pairing `⟨g, h⟩ = (-1)^{gh}`. -/
def cartierDualMuTwoF3 : muTwoF3.CartierDual := cartierDualMuTwo two_ne_zero_F3

/-- The connected-étale decomposition `µ₆ ≅ µ₂ × µ₃` over `𝔽₃`: étale part `µ₂`, infinitesimal
part `µ₃` (both non-trivial). -/
def connectedEtaleMuSixF3 : muSixF3.ConnectedEtaleDecomposition where
  etale := muTwoF3
  infinitesimal := muThreeF3
  isEtale := muTwoF3_isEtale
  isInfinitesimal := muThreeF3_isInfinitesimal
  equiv := BialgEquiv.refl (ZMod 3) _

/-- `µ₂` over `𝔽₃` is of type `uu`: étale with an étale Cartier dual. -/
theorem muTwoF3_isOfType : muTwoF3.IsOfType true true :=
  ⟨muTwoF3_isEtale, cartierDualMuTwoF3, muTwoF3_isEtale⟩

/-- The four-part decomposition of `µ₂` over `𝔽₃` (order prime to `3`): `N_uu = µ₂`, and the
parts `N_ul, N_lu, N_ll` are trivial. -/
def fourPartMuTwoF3 : muTwoF3.FourPartDecomposition where
  part e d := cond (e && d) muTwoF3 (trivial (ZMod 3))
  isOfType e d := by
    cases e <;> cases d
    · exact trivial_isOfType false false
    · exact trivial_isOfType false true
    · exact trivial_isOfType true false
    · exact muTwoF3_isOfType
  equiv := padEquiv (muN (ZMod 3) 2).carrier

end F3

end HT.Witnesses.AlgebraicGeometry.Group.Finite
