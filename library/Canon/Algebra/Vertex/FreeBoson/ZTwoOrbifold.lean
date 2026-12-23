import Canon.Algebra.Vertex.FreeBoson.Basic
import Canon.Algebra.Vertex.Orbifold.Modular
import Canon.RingTheory.EuclideanDomain.Gcd
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

noncomputable section

open Complex MvPolynomial
open scoped Real UpperHalfPlane

namespace FreeBoson.ZTwoOrbifold

/-- The operator multiplying the sector `(n, m)` by `(-1)^{f(n, m)}`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.1.1, eq. (6.23)-(6.25), p. 95.
Catalogue: qt-con-the-three-z-2-projection-operators-pi-1-pi-2-pi-3-at-the-sel. -/
def sectorSign (f : ℤ × ℤ → ℤ) : Module.End ℂ StateSpace :=
  Finsupp.lsum ℂ fun nm => ((-1 : ℂ) ^ (f nm).natAbs) • Finsupp.lsingle nm

/-- The projections `Π₁, Π₂, Π₃` (indices `0, 1, 2`) at `R = √2`: `Π₁ : φ ↦ -φ` is charge
conjugation, `Π₃ : φ ↦ φ + πR` the half-period shift (`(-1)^n` on `V_{nm}`), `Π₂ = Π₁Π₃`. The source's
⸢mod 2π⸣ is read as the period `2πR` of `FreeBoson.compactify`, so `√2 π = πR` is half a period.
The maps are read on the full field, not on a chiral half: `chargeConj` negates `(n, m)` and the
oscillators of both chiralities, and `Π₃` is `(-1)^n` on `V_{nm}`. Acting on the left movers alone
would instead give `(n, m) ↦ (-m, -n)` and `(-1)^{n+m}`; the full-field reading is chosen here.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.1.1, eq. (6.23)-(6.25), p. 95.
Catalogue: qt-con-the-three-z-2-projection-operators-pi-1-pi-2-pi-3-at-the-sel. -/
def projection : Fin 3 → Module.End ℂ StateSpace :=
  ![chargeConj, chargeConj * sectorSign Prod.fst, sectorSign Prod.fst]

/-- The untwisted sector: the `Π₁`-even states of the gaussian model (at every radius; the state
space does not depend on `R`).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.1.2, p. 96.
Catalogue: qt-def-untwisted-sector-of-an-orbifold. -/
def untwistedSector : Submodule ℂ StateSpace := LinearMap.ker (projection 0 - 1)

/-- The fixed points of the `ℤ₂` twist `φ ↦ -φ` on the circle `ℝ / 2πRℤ`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.1.2, eq. (6.33), p. 97.
Catalogue: qt-def-the-two-fixed-points-of-the-z-2-twist-on-the-circle. -/
def twistFixedPoints (R : ℝ) : Set (AddCircle (2 * π * R)) := Function.fixedPoints Neg.neg

/-- The two fixed points `0` and `πR`: the fixed points of the reflections `φ ↦ -φ` and
`φ ↦ -φ + 2πR (mod 4πR)`, the two conjugacy classes of reflections; `σ_{i+1}` sits at
`fixedPoint R i`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.1.2, eq. (6.33), p. 97.
Catalogue: qt-def-the-two-fixed-points-of-the-z-2-twist-on-the-circle. -/
def fixedPoint (R : ℝ) (i : Fin 2) : AddCircle (2 * π * R) := ((i : ℝ) * π * R : ℝ)

/-- The `(L₀, L̄₀)`-weights of the oscillator modes `a_{-(k+o)}` (`Sum.inl k`), `ā_{-(k+o)}`
(`Sum.inr k`): `o = 1` untwisted, `o = 1/2` twisted.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.1.2, eq. (6.27), p. 96.
Catalogue: qt-def-z2-orbifold-twist-fields. -/
def modeWeight (o : ℝ) : ℕ ⊕ ℕ → ℝ × ℝ :=
  Sum.elim (fun k => ((k : ℝ) + o, 0)) (fun k => (0, (k : ℝ) + o))

/-- The twisted sectors: one Fock space of half-integer modes over each fixed point.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.1.2, eq. (6.27), p. 96.
Catalogue: qt-def-z2-orbifold-twist-fields. -/
abbrev TwistedStateSpace : Type := Fin 2 →₀ Fock

/-- The half-integer modes of one chirality on the twisted sectors, `n ↦ a_{n+1/2}`: for `n < 0`
multiplication by `osc (-n-1)`; for `n ≥ 0` `(n + 1/2) ∂/∂(osc n)`, so `[a_r, a_s] = r δ_{r+s,0}`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.1.2, eq. (6.27), p. 96.
Catalogue: qt-def-z2-orbifold-twist-fields. -/
def twistedOscillatorMode (osc : ℕ → ℕ ⊕ ℕ) (n : ℤ) : Module.End ℂ TwistedStateSpace :=
  if n < 0 then Finsupp.mapRange.linearMap (LinearMap.mulLeft ℂ (X (osc ((-n).toNat - 1))))
  else Finsupp.mapRange.linearMap (((n : ℂ) + 1 / 2) • (pderiv (osc n.toNat)).toLinearMap)

/-- The modes `a_{n+1/2}` of `J = i∂φ` on the twisted sectors, where `φ` is antiperiodic.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.1.2, eq. (6.27), p. 96.
Catalogue: qt-def-z2-orbifold-twist-fields. -/
def twistedMode : ℤ → Module.End ℂ TwistedStateSpace := twistedOscillatorMode Sum.inl

/-- The modes `ā_{n+1/2}` of `J̄ = i∂̄φ̄` on the twisted sectors.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.1.2, eq. (6.27), p. 96.
Catalogue: qt-def-z2-orbifold-twist-fields. -/
def twistedModeBar : ℤ → Module.End ℂ TwistedStateSpace := twistedOscillatorMode Sum.inr

/-- `Π₁ : φ ↦ -φ` on the twisted sectors: `(-1)^N`, `N` the oscillator number, so every mode is odd
and the ground states `σ_i` are even.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.1.2, eq. (6.27)-(6.28), p. 96.
Catalogue: qt-def-z2-orbifold-twist-fields. -/
def twistedParity : Module.End ℂ TwistedStateSpace :=
  Finsupp.mapRange.linearMap (aeval fun i => -X i : Fock →ₐ[ℂ] Fock).toLinearMap

/-- `v` has conformal weight `w`: in every sector it is weighted homogeneous of weight
`w - (1/16, 1/16)`, the twisted ground-state weight being `(1/16, 1/16)`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.1.2, eq. (6.27), p. 96.
Catalogue: qt-def-z2-orbifold-twist-fields. -/
def HasTwistedWeight (v : TwistedStateSpace) (w : ℝ × ℝ) : Prop :=
  ∀ i, (v i).IsWeightedHomogeneous (modeWeight (1 / 2)) (w - (1 / 16, 1 / 16))

/-- The twist field `σ_{i+1}`: the ground state of the sector over `fixedPoint R i`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.1.2, eq. (6.27), p. 96.
Catalogue: qt-def-z2-orbifold-twist-fields. -/
def twistField (i : Fin 2) : TwistedStateSpace := Finsupp.single i 1

/-- The partner `τ_{i+1} = a_{-1/2} ā_{-1/2} σ_{i+1}`, the leading term of `∂φ ∂̄φ̄ · σ_{i+1}`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.1.2, eq. (6.27), p. 96.
Catalogue: qt-def-z2-orbifold-twist-fields. -/
def twistPartner (i : Fin 2) : TwistedStateSpace :=
  Finsupp.single i (X (Sum.inl 0) * X (Sum.inr 0))

/-- The coefficient `c_{n,m}` with which the field `V⁺_{nm}` of norm one (`vertexStatePlus`) occurs
in the operator product (6.34) of two twist fields, up to a sign: `c_{0,0} = 1` for the unit field
and `c_{n,m} = √2 · 4^{-h_{nm} - h̄_{nm}}` for `(n, m) ≠ 0`. The value recorded for (6.35) is
`2 · 16^{-h_{nm} - h̄_{nm}}`; that number is the square of this coefficient, the weight of the
channel `V⁺_{nm}` in the four-point function of twist fields. Which of the fields `V⁺_{nm}` occur in
which of the products `σ_i σ_j`, and with which sign, is not part of this definition.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.1.2, eq. (6.35), p. 97.
Catalogue: qt-def-numerical-coefficients-c-n-m-in-the-twist-field-operator-pro. -/
def opeCoeff (R : ℝ) (nm : ℤ × ℤ) : ℝ :=
  if nm = 0 then 1 else √2 * 4 ^ (-((conformalWeight R nm).1 + (conformalWeight R nm).2))

/-- The two generators of (6.36) on untwisted ⊕ twisted states:
`(σ₁, σ₂, V_{nm}) ↦ (-σ₁, σ₂, (-1)^m V_{nm})` and `(σ₁, σ₂, V_{nm}) ↦ (σ₂, σ₁, (-1)^n V_{nm})`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.1.2, eq. (6.36), p. 97.
Catalogue: qt-def-dihedral-group-d-4-symmetry-of-the-z2-orbifold-line. -/
def d4Generator : Fin 2 → Module.End ℂ (StateSpace × TwistedStateSpace) :=
  ![(sectorSign Prod.snd).prodMap
      (Finsupp.lsum ℂ fun i => (if i = 0 then (-1 : ℂ) else 1) • Finsupp.lsingle i),
    (sectorSign Prod.fst).prodMap (Finsupp.lmapDomain Fock ℂ Fin.rev)]

/-- The global symmetry group `D₄`: the group of invertible operators generated by `d4Generator`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.1.2, eq. (6.36), p. 97.
Catalogue: qt-def-dihedral-group-d-4-symmetry-of-the-z2-orbifold-line. -/
def d4Symmetry : Subgroup (Module.End ℂ (StateSpace × TwistedStateSpace))ˣ :=
  Subgroup.closure {u | (u : Module.End ℂ _) ∈ Set.range d4Generator}

/-- `q^{w₁} q̄^{w₂}` for `q = e^{2πiτ}`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.1.2, eq. (6.28)-(6.29), p. 96.
Catalogue: qt-con-orbifold-partition-function-as-a-sum-over-twisted-sectors. -/
def qWeight (τ : ℂ) (w : ℝ × ℝ) : ℂ :=
  cexp (2 * π * I * τ * w.1) * starRingEnd ℂ (cexp (2 * π * I * τ * w.2))

/-- `Tr ε^N q^{L₀ - 1/24} q̄^{L̄₀ - 1/24}` over the oscillator states of moding `o` on a ground
state of weight `(e, e)`, `N` the oscillator number.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.1.2, eq. (6.28)-(6.29), p. 96.
Catalogue: qt-con-orbifold-partition-function-as-a-sum-over-twisted-sectors. -/
def oscillatorTrace (o e : ℝ) (ε : ℂ) (τ : ℂ) : ℂ :=
  ∑' d : ℕ ⊕ ℕ →₀ ℕ, ε ^ d.degree *
    qWeight τ (Finsupp.weight (modeWeight o) d + (e - 1 / 24, e - 1 / 24))

/-- The blocks `Z^{gh}` (`g` the sector, `h` the inserted `Π₁^h`): `Z^{++} = Z_R`,
`Z^{+-} = Tr_{untw} Π₁ q^{L₀-1/24} q̄^{L̄₀-1/24}` (only the sector `(0, 0)` contributes), and
`Z^{-±} = Tr_{tw} Π₁^h …` over both fixed points, the ground states `σ_i` being `Π₁`-even.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.1.2, eq. (6.28)-(6.29), p. 96.
Catalogue: qt-con-orbifold-partition-function-as-a-sum-over-twisted-sectors. -/
def block (R : ℝ) (g h : Multiplicative (ZMod 2)) (τ : ℍ) : ℂ :=
  if g = 1 then
    (if h = 1 then FreeBoson.partitionFunction R τ else oscillatorTrace 1 0 (-1) τ)
  else 2 * oscillatorTrace (1 / 2) (1 / 16) ((-1) ^ (Multiplicative.toAdd h).val) τ

/-- `Z^{orb}_{ℤ₂} = ½ (Z^{++} + Z^{+-} + Z^{-+} + Z^{--})`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.1.2, eq. (6.28)-(6.29), p. 96.
Catalogue: qt-con-orbifold-partition-function-as-a-sum-over-twisted-sectors. -/
def partitionFunction (R : ℝ) (τ : ℍ) : ℂ :=
  (1 / 2) * (block R 1 1 τ + block R 1 (.ofAdd 1) τ + block R (.ofAdd 1) 1 τ +
    block R (.ofAdd 1) (.ofAdd 1) τ)

/-- `Z_twist = Z^{orb}_{ℤ₂} - ½ Z_R`, the sum of the three twisted blocks with weight `½`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.1.2, eq. (6.28)-(6.29), p. 96.
Catalogue: qt-con-orbifold-partition-function-as-a-sum-over-twisted-sectors. -/
def twistContribution (R : ℝ) (τ : ℍ) : ℂ :=
  (1 / 2) * (block R 1 (.ofAdd 1) τ + block R (.ofAdd 1) 1 τ + block R (.ofAdd 1) (.ofAdd 1) τ)

end FreeBoson.ZTwoOrbifold

namespace Orbifold

/-- The triangular lattice `Λ = ℤ + ℤω ⊆ ℂ = ℝ²`, `ω = e^{2πi/3} = (-1 + i√3)/2` being
`Complex.eisensteinOmega`; its additive group is that of `Complex.eisensteinIntegers = ℤ[ω]`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.1.5, unnumbered (p. 65).
Catalogue: qt-con-z-manifold-t-z-orbifold. -/
def eisensteinLattice : Submodule ℤ ℂ := Submodule.span ℤ {1, eisensteinOmega}

/-- The torus `T² = ℂ/Λ` with its `ℤ₃` isometry.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.1.5, unnumbered (p. 65).
Catalogue: qt-con-z-manifold-t-z-orbifold. -/
abbrev EisensteinTorus : Type := ℂ ⧸ eisensteinLattice.toAddSubgroup

/-- The order-three rotation `z ↦ ωz` of `T²`, well defined since `ω · Λ ⊆ Λ` (`ω² = -1 - ω`).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.1.5, unnumbered (p. 65).
Catalogue: qt-con-z-manifold-t-z-orbifold. -/
def torusRotation : EisensteinTorus →+ EisensteinTorus :=
  QuotientAddGroup.map _ _ (AddMonoidHom.mulLeft eisensteinOmega) fun y hy => by
    have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hω : eisensteinOmega ^ 2 = -1 - eisensteinOmega := by
      unfold eisensteinOmega; linear_combination (I ^ 2 / 4) * h3 + (3 / 4) * I_sq
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hy
    refine Submodule.mem_span_pair.mpr ⟨-b, a - b, ?_⟩
    simp only [AddMonoidHom.coe_mulLeft, zsmul_eq_mul, Int.cast_neg, Int.cast_sub]
    rw [← sub_eq_zero]
    ring_nf
    rw [hω]
    ring

/-- The diagonal `ℤ₃` action on `T² × T² × T²`: `k ∈ ZMod 3` rotates every factor by `ω^k`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.1.5, unnumbered (p. 65).
Catalogue: qt-con-z-manifold-t-z-orbifold. -/
instance instMulActionTorusCube :
    MulAction (Multiplicative (ZMod 3)) (Fin 3 → EisensteinTorus) where
  smul g z i := torusRotation^[(Multiplicative.toAdd g).val] (z i)
  one_smul _ := rfl
  mul_smul g h z := funext fun i => by
    have hper : Function.IsPeriodicPt torusRotation 3 (z i) := by
      induction z i using QuotientAddGroup.induction_on with
      | H c =>
        have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
          rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
        have hω : eisensteinOmega ^ 2 = -1 - eisensteinOmega := by
          unfold eisensteinOmega; linear_combination (I ^ 2 / 4) * h3 + (3 / 4) * I_sq
        change QuotientAddGroup.mk (eisensteinOmega * (eisensteinOmega * (eisensteinOmega * c))) =
          (QuotientAddGroup.mk c : EisensteinTorus)
        congr 1
        linear_combination (eisensteinOmega - 1) * c * hω
    change torusRotation^[(Multiplicative.toAdd g + Multiplicative.toAdd h).val] (z i) =
      torusRotation^[(Multiplicative.toAdd g).val]
        (torusRotation^[(Multiplicative.toAdd h).val] (z i))
    rw [ZMod.val_add, hper.iterate_mod_apply, Function.iterate_add_apply]

/-- `z ~ ω^k z + λ` (`λ ∈ Λ³`): the diagonal `ℤ₃` rotation and the lattice translations on `ℂ³`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.1.5, unnumbered (p. 65).
Catalogue: qt-con-z-manifold-t-z-orbifold. -/
def zManifoldRel (z w : Fin 3 → ℂ) : Prop :=
  ∃ k : ℕ, ∃ l : Fin 3 → ℂ, (∀ i, l i ∈ eisensteinLattice) ∧ w = eisensteinOmega ^ k • z + l

/-- The Z-manifold `(T² × T² × T²)/ℤ₃`, `T² = ℂ/Λ`, with the quotient topology from `ℂ³`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.1.5, unnumbered (p. 65).
Catalogue: qt-con-z-manifold-t-z-orbifold. -/
def ZManifold : Type := Quot zManifoldRel

/-- The quotient topology on the Z-manifold.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.1.5, unnumbered (p. 65).
Catalogue: qt-con-z-manifold-t-z-orbifold. -/
instance : TopologicalSpace ZManifold := inferInstanceAs (TopologicalSpace (Quot _))

/-- The point of the Z-manifold represented by `z ∈ ℂ³`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.1.5, unnumbered (p. 65).
Catalogue: qt-con-z-manifold-t-z-orbifold. -/
def ZManifold.mk (z : Fin 3 → ℂ) : ZManifold := Quot.mk _ z

end Orbifold
