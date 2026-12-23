import Canon.Algebra.Vertex.FreeField.Basic
import Canon.LinearAlgebra.QuadraticForm.Space
import Canon.NumberTheory.ModularForms.EichlerShimura.Period
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

noncomputable section

open Complex ComplexConjugate Matrix
open scoped UpperHalfPlane

namespace ToroidalModel

/-- The background of the `d`-dimensional toroidal (Gaussian) model: `d` scalars `φ^μ` identified
modulo `2πΛ` (2.39), a non-linear σ-model on `ℝ^d/2πΛ`, for a rank-`d` lattice `Λ ⊂ ℝ^d` (the
`ℤ`-span of an `ℝ`-basis) and a constant antisymmetric `B_{μν}` (2.40), the metric being `δ_{μν}`.
In `d = 1` antisymmetry forces `B = 0`; `d = 0` is the trivial theory.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §2.2.2, eq. (2.39)-(2.40), pdf pp. 27-28.
Catalogue: qt-def-toroidal-gaussian-conformal-field-theory. -/
structure Background (d : ℕ) where
  /-- The lattice `Λ` of periods.
  See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §2.2.2, eq. (2.39)-(2.40), pdf pp. 27-28.
  Catalogue: qt-def-toroidal-gaussian-conformal-field-theory. -/
  lattice : Submodule ℤ (Fin d → ℝ)
  /-- `Λ` has rank `d`: it is the `ℤ`-span of a basis of `ℝ^d`.
  See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §2.2.2, eq. (2.39)-(2.40), pdf pp. 27-28.
  Catalogue: qt-def-toroidal-gaussian-conformal-field-theory. -/
  exists_basis : ∃ b : Module.Basis (Fin d) ℝ (Fin d → ℝ), lattice = Submodule.span ℤ (Set.range b)
  /-- The background field `B_{μν}`.
  See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §2.2.2, eq. (2.39)-(2.40), pdf pp. 27-28.
  Catalogue: qt-def-toroidal-gaussian-conformal-field-theory. -/
  bField : Matrix (Fin d) (Fin d) ℝ
  /-- `B` is antisymmetric.
  See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §2.2.2, eq. (2.39)-(2.40), pdf pp. 27-28.
  Catalogue: qt-def-toroidal-gaussian-conformal-field-theory. -/
  bField_antisymm : bFieldᵀ = -bField

/-- The momenta `(p, p̄) = (k + ½(1 + B)·w, k - ½(1 - B)·w)` (2.48) of the momentum `k ∈ Λ*` and the
winding `w ∈ Λ`, as a linear map `ℝ^d × ℝ^d → ℝ^{d,d}`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §2.2.2, eq. (2.48), pdf p. 29.
Catalogue: qt-con-narain-lattice. -/
def momentumMap {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) :
    (Fin d → ℝ) × (Fin d → ℝ) →ₗ[ℝ] (Fin d ⊕ Fin d → ℝ) where
  toFun x := Sum.elim (x.1 + (2 : ℝ)⁻¹ • (x.2 + B *ᵥ x.2)) (x.1 - (2 : ℝ)⁻¹ • (x.2 - B *ᵥ x.2))
  map_add' x y := by ext (i | i) <;> simp [mulVec_add] <;> ring
  map_smul' c x := by ext (i | i) <;> simp [mulVec_smul] <;> ring

/-- `ℝ^{d,d}`: the momentum space with the Lorentzian form `p² - p̄²` of signature `(d, d)`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §2.2.2, eq. (2.48), pdf p. 29.
Catalogue: qt-con-narain-lattice. -/
def lorentzianSpace (d : ℕ) : QuadraticSpace ℝ (Fin d ⊕ Fin d → ℝ) :=
  QuadraticSpace.ofForm (QuadraticMap.weightedSumSquares ℝ (Sum.elim 1 (-1))) <| by
    have h : ∀ x, (∀ y, QuadraticMap.polar (QuadraticMap.weightedSumSquares ℝ
        (Sum.elim 1 (-1) : Fin d ⊕ Fin d → ℝ)) x y = 0) → x = 0 := by
      intro x hx; funext i
      have := hx (Pi.single i 1)
      simp only [QuadraticMap.polar, QuadraticMap.weightedSumSquares_apply, smul_eq_mul,
        ← Finset.sum_sub_distrib] at this
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)] at this
      rcases i with i | i <;> simp at this ⊢ <;> ring_nf at this <;> linarith
    exact ⟨fun x hx => h x hx, fun y hy => h y fun x => by rw [QuadraticMap.polar_comm]; exact hy x⟩

/-- The Narain lattice `Γ_{d,d}` (2.48): the momenta `(k + ½(1 + B)·w, k - ½(1 - B)·w)`, `k ∈ Λ*`
the dual lattice for the dot product, `w ∈ Λ`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §2.2.2, eq. (2.48), pdf p. 29.
Catalogue: qt-con-narain-lattice. -/
def Background.narainLattice {d : ℕ} (X : Background d) : Submodule ℤ (Fin d ⊕ Fin d → ℝ) :=
  ((LinearMap.BilinForm.dualSubmodule (dotProductBilin ℝ ℝ : LinearMap.BilinForm ℝ (Fin d → ℝ))
    X.lattice).prod X.lattice).map ((momentumMap X.bField).restrictScalars ℤ)

/-- The state space of the toroidal model: the oscillator states on `|p, p̄⟩` with `(p, p̄)` in the
Narain lattice, inside the free-boson space `ToroidalModel.StateSpace d`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §2.2.2, eq. (2.39)-(2.40), pdf pp. 27-28.
Catalogue: qt-def-toroidal-gaussian-conformal-field-theory. -/
def Background.states {d : ℕ} (X : Background d) : Submodule ℂ (StateSpace d) :=
  Finsupp.supported (Fock d) ℂ (X.narainLattice : Set (Fin d ⊕ Fin d → ℝ))

/-- The `U(1)^d` currents: the coefficient of `z^{-n-1}` in `∂φ^μ(z)` (`i = inl μ`), resp. of
`z̄^{-n-1}` in `∂̄φ^μ(z̄)` (`i = inr μ`), namely `-i α^μ_n`, so `∂φ^μ(z) ∂φ^ν(w) ~ -δ^{μν}/(z-w)²`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §2.2.2, eq. (2.43), pdf p. 28.
Catalogue: qt-def-u-1-d-currents-of-the-toroidal-gaussian-model. -/
def current {d : ℕ} (i : Fin d ⊕ Fin d) (n : ℤ) : Module.End ℂ (StateSpace d) := (-I) • alpha i n

/-- The covering space `X = O(d,d)/(O(d) × O(d))` of the toroidal moduli, as the Grassmannian of
`d`-planes in `ℝ^{d,d}` on which `p² - p̄²` is positive definite; `X` of `d = 0` is a point.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §2.3.1, eqs. (2.58)-(2.59),
pdf p. 32 (printed p. 20).
Catalogue: qt-con-narain-moduli-space-covering-space. -/
def narainCovering (d : ℕ) : Set (Submodule ℝ (Fin d ⊕ Fin d → ℝ)) :=
  {W | Module.finrank ℝ W = d ∧ ∀ v ∈ W, v ≠ 0 → 0 < (lorentzianSpace d).form v}

/-- The background `Λ = ℤ^d`, `B = 0`, whose Narain lattice is the standard `Γ^{d,d}`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §2.3.1, unnumbered, pdf p. 32 (printed p. 20).
Catalogue: qt-con-narain-moduli-space. -/
def Background.standard (d : ℕ) : Background d :=
  ⟨Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin d))), ⟨_, rfl⟩, 0, by simp⟩

/-- The discrete group `O(d,d;ℤ)`: the isometries of `ℝ^{d,d}` mapping `Γ^{d,d}` onto itself.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §2.3.1, unnumbered, pdf p. 32 (printed p. 20).
Catalogue: qt-con-narain-moduli-space. -/
def narainDualityGroup (d : ℕ) : Subgroup (LinearMap.GeneralLinearGroup ℝ (Fin d ⊕ Fin d → ℝ)) where
  carrier := {g | ∀ v, (lorentzianSpace d).form (g.val v) = (lorentzianSpace d).form v ∧
    (g.val v ∈ (Background.standard d).narainLattice ↔ v ∈ (Background.standard d).narainLattice)}
  mul_mem' {g h} hg hh v := ⟨(hg (h.val v)).1.trans (hh v).1, (hg (h.val v)).2.trans (hh v).2⟩
  one_mem' _ := ⟨rfl, Iff.rfl⟩
  inv_mem' {g} hg v := by
    have e : g.val (g⁻¹.val v) = v := DFunLike.congr_fun g.mul_inv v
    have := hg (g⁻¹.val v)
    rw [e] at this
    exact ⟨this.1.symm, this.2.symm⟩

/-- The Narain moduli space `T^d = X/O(d,d;ℤ)` of toroidal compactifications.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §2.3.1, unnumbered, pdf p. 32 (printed p. 20).
Catalogue: qt-con-narain-moduli-space. -/
def NarainModuliSpace (d : ℕ) : Type :=
  Quot fun W W' : narainCovering d => ∃ g ∈ narainDualityGroup d, W.1.map g.val = W'.1

/-- The complex structure `τ = ω₁/ω₂ ∈ ℍ` of the torus `ℂ/(ℤω₁ + ℤω₂)`, `ℝ² ≅ ℂ`: the library's
period coordinate `UpperHalfPlane.coordinate` at the basis `x = 1`, for `(ω₁, ω₂)` in the period
domain `UpperHalfPlane.periodDomain` (`Im(ω₁/ω₂) > 0`).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §2.3.2, eq. (2.61), pdf p. 33 (printed p. 21).
Catalogue: qt-def-complex-structure-and-complexified-kahler-modulus-of-t-2. -/
def complexStructureModulus (ω : Fin 2 → ℂ) (h : 0 < (ω 0 / ω 1).im) : ℍ :=
  UpperHalfPlane.coordinate 1 (by simp) ⟨(ω 0, ω 1), by
    have h1 : ω 1 ≠ 0 := fun h1 => by simp [h1] at h
    rw [Complex.div_im, ← sub_div] at h
    have := (div_pos_iff_of_pos_right (Complex.normSq_pos.2 h1)).1 h
    change (ω 0).re * (ω 1).im - (ω 0).im * (ω 1).re < 0
    linarith⟩

/-- The complexified Kähler modulus `σ = ½(B + i)g ∈ ℍ`, `B_{μν} = B ε_{μν}`, and
`g = |ω₂|² Im(ω₁/ω₂) = |det(ω₁, ω₂)|` the area of the period parallelogram.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §2.3.2, eq. (2.61), pdf p. 33 (printed p. 21).
Catalogue: qt-def-complex-structure-and-complexified-kahler-modulus-of-t-2. -/
def kahlerModulus (ω : Fin 2 → ℂ) (h : 0 < (ω 0 / ω 1).im) (B : ℝ) : ℍ :=
  UpperHalfPlane.mk (((B : ℂ) + I) * ((normSq (ω 1) * (ω 0 / ω 1).im / 2 : ℝ) : ℂ)) <| by
    have h1 : ω 1 ≠ 0 := fun h1 => by simp [h1] at h
    simpa [Complex.mul_im] using half_pos (mul_pos (normSq_pos.2 h1) h)

/-- The parity `z ↦ -z̄` of `ℍ`: Mathlib's anti-holomorphic involution `UpperHalfPlane.J • ·`,
`J = !![-1, 0; 0, 1] ∈ GL(2, ℝ)` (`UpperHalfPlane.coe_J_smul`).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §2.3.2, eq. (2.67), pdf p. 34 (printed p. 22).
Catalogue: qt-con-free-generation-of-o-2-2-z-by-s-st-u-v. -/
def parity : Equiv.Perm ℍ := MulAction.toPerm UpperHalfPlane.J

/-- The parity transformation `V : (σ, τ) ↦ (-σ̄, -τ̄)`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §2.3.2, eq. (2.67), pdf p. 34 (printed p. 22).
Catalogue: qt-con-free-generation-of-o-2-2-z-by-s-st-u-v. -/
def parityV : Equiv.Perm (ℍ × ℍ) := parity.prodCongr parity

/-- The duality group of the two-torus acting on `(σ, τ)`: generated by `S : τ ↦ -1/τ`,
`ST : τ ↦ -1/(τ + 1)`, `U : (σ, τ) ↦ (τ, σ)` and `V`; the source calls it `O(2,2;ℤ)` and says
⸢freely generated⸣, but the relations `S² = 1`, `U² = V² = 1` hold (it acts through `O(2,2;ℤ)/ℤ₂`).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §2.3.2, eq. (2.67), pdf p. 34 (printed p. 22).
Catalogue: qt-con-free-generation-of-o-2-2-z-by-s-st-u-v. -/
def twoTorusDualityGroup : Subgroup (Equiv.Perm (ℍ × ℍ)) :=
  Subgroup.closure {(Equiv.refl ℍ).prodCongr (MulAction.toPerm ModularGroup.S),
    (Equiv.refl ℍ).prodCongr (MulAction.toPerm (ModularGroup.S * ModularGroup.T)),
    Equiv.prodComm ℍ ℍ, parityV}

/-- The Lorentzian lattice `Γ^{2,2}(σ, τ) ⊂ ℂ ⊕ ℂ` (form `|p|² - |p̄|²`) of (2.66):
`(2 Im σ Im τ)^{-1/2} (ℤ(1, 1) ⊕ ℤ(σ, σ̄) ⊕ ℤ(τ, τ) ⊕ ℤ(στ, σ̄τ))`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §2.3.2, eq. (2.66), pdf p. 34 (printed p. 22).
Catalogue: qt-con-narain-lattice-gamma-2-2. -/
def gammaTwoTwo (σ τ : ℍ) : Submodule ℤ (ℂ × ℂ) :=
  Submodule.span ℤ ((((√(2 * σ.im * τ.im))⁻¹ : ℝ) • ·) '' {(1, 1), ((σ : ℂ), conj (σ : ℂ)),
    ((τ : ℂ), (τ : ℂ)), ((σ : ℂ) * τ, conj (σ : ℂ) * τ)})

/-- The moduli space of `d = 2` toroidal models (elliptic-curve CFTs), `(ℍ × ℍ)/⟨S, ST, U, V⟩`,
represented by `(F × F)/⟨U, V⟩` for `F` the modular fundamental domain.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §2.3.2, unnumbered, pdf p. 34 (printed p. 22).
Catalogue: qt-con-moduli-space-of-elliptic-curve-cfts-t-duality-moduli-space-o. -/
def TwoTorusModuliSpace : Type := MulAction.orbitRel.Quotient twoTorusDualityGroup (ℍ × ℍ)

end ToroidalModel
