import Canon.AlgebraicTopology.Chromatic.MoravaStabilizer.Basic
import Canon.NumberTheory.Padics.Fracture
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.Topology.Algebra.Constructions

noncomputable section

open CategoryTheory

namespace PadicInt

variable (p : ℕ) [Fact p.Prime]

/-- The principal units `U = 1 + pℤ_p` (`p` odd), `U = 1 + 4ℤ₂` (`p = 2`): the `ℤ_p` factor of
`ℤ_pˣ ≅ μ × ℤ_p`.
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, §4.2, p. 30.
Catalogue: ht-def-splitting-zp-zp-and-the-topological-generator. -/
def principalUnits : Subgroup ℤ_[p]ˣ :=
  (Units.map (toZModPow (if p = 2 then 2 else 1) : ℤ_[p] →+* _).toMonoidHom).ker

/-- The splitting `μ × U → ℤ_pˣ`, `(ζ, u) ↦ ζu`, with `μ` the torsion subgroup of `ℤ_pˣ`.
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, §4.2, p. 30.
Catalogue: ht-def-splitting-zp-zp-and-the-topological-generator. -/
def unitsSplitting : CommGroup.torsion ℤ_[p]ˣ × principalUnits p →* ℤ_[p]ˣ :=
  (CommGroup.torsion ℤ_[p]ˣ).subtype.coprod (principalUnits p).subtype

/-- `ψ` is a topological generator of the `ℤ_p` factor: `⟨ψ⟩` is dense in `U`.
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, §4.2, p. 30.
Catalogue: ht-def-splitting-zp-zp-and-the-topological-generator. -/
def IsTopologicalGenerator (ψ : ℤ_[p]ˣ) : Prop :=
  closure (Subgroup.zpowers ψ : Set ℤ_[p]ˣ) = (principalUnits p : Set ℤ_[p]ˣ)

end PadicInt

namespace FormalGroup

variable (p : ℕ) [Fact p.Prime] (n : ℕ)

local notation "W" => WittVector p (GaloisField p n)
local notation "K" => FractionRing (WittVector p (GaloisField p n))

/-- The reduced norm `Nrd = det ∘ ρ : O_{Dₙ} → W`, `ρ` the action on `Wⁿ` of the matrix model:
`Nrd(ω(w)) = w·σw⋯σⁿ⁻¹w`, `Nrd(ξ) = (-1)ⁿ⁻¹p`.
See more: Barthel et al., Chromatic structures in stable homotopy theory, Definition 3.16.
Catalogue: ht-def-determinant-of-the-morava-stabilizer-group. -/
def hondaReducedNorm : hondaMaximalOrder p n →* W :=
  Matrix.detMonoidHom.comp (hondaMaximalOrder p n).subtype.toMonoidHom

/-- The determinants `det : Sₙ → ℤ_pˣ` and `det : 𝔾ₙ → ℤ_pˣ`, `det(f, σ) = det f`, together with
the identification `Sₙ ≅ O_{Dₙ}ˣ` through which `det` is the reduced norm. The identification is
additive on two and on three terms; the three-term law is the one that applies at `(p, n) = (2, 1)`,
where a sum of two units of `𝔽₂` is `0` and the two-term law is vacuous.
See more: Barthel et al., Chromatic structures in stable homotopy theory, Definition 3.16.
Catalogue: ht-def-determinant-of-the-morava-stabilizer-group. -/
structure MoravaStabilizer.DeterminantModel (h : (FGL.honda p n).toFormalGroup.HasHeight p n) where
  /-- The identification `Sₙ = Aut(Γₙ) ≅ O_{Dₙ}ˣ`. -/
  toUnits : SmallMoravaStabilizer p n ≃* (hondaMaximalOrder p n)ˣ
  /-- It is additive: `e(x) = Γₙ(f(x), g(x))` goes to `f + g`. -/
  toUnits_add (f g e : SmallMoravaStabilizer p n)
    (he : FormalGroup.Iso.hom e.hom = (FGL.honda p n).toFormalGroup.toPowerSeries.subst
      ![FormalGroup.Iso.hom f.hom, FormalGroup.Iso.hom g.hom]) :
    (toUnits e : hondaMaximalOrder p n) = toUnits f + toUnits g
  /-- It is additive on three terms: `e(x) = Γₙ(Γₙ(f(x), g(x)), k(x))` goes to `f + g + k`. -/
  toUnits_add_three (f g k e : SmallMoravaStabilizer p n)
    (he : FormalGroup.Iso.hom e.hom = (FGL.honda p n).toFormalGroup.toPowerSeries.subst
      ![(FGL.honda p n).toFormalGroup.toPowerSeries.subst
          ![FormalGroup.Iso.hom f.hom, FormalGroup.Iso.hom g.hom],
        FormalGroup.Iso.hom k.hom]) :
    (toUnits e : hondaMaximalOrder p n) = toUnits f + toUnits g + toUnits k
  /-- `det` on `Sₙ`. -/
  detSmall : SmallMoravaStabilizer p n →* ℤ_[p]ˣ
  /-- On `Sₙ`, `det` is the reduced norm, read in `ℤ_p = W(𝔽_p) ⊆ W`. -/
  detSmall_eq (f : SmallMoravaStabilizer p n) :
    WittVector.map (algebraMap (ZMod p) (GaloisField p n)) ((WittVector.equiv p).symm (detSmall f))
      = hondaReducedNorm p n (toUnits f)
  /-- `det` on `𝔾ₙ`. -/
  det : MoravaStabilizer p n h →* ℤ_[p]ˣ
  /-- `det (f, σ) = det f`: on `𝔾ₙ`, `det` is `det` of the `Sₙ`-component. -/
  det_eq (g : MoravaStabilizer p n h) (f : SmallMoravaStabilizer p n)
    (hf : FormalGroup.Iso.hom f.hom = FormalGroup.Iso.hom (FG.Hom.iso g.hom)) : det g = detSmall f

/-- An extension of `F₀ ≤ Sₙ` to `𝔾ₙ`: `F ≤ 𝔾ₙ` with `F ∩ Sₙ = F₀` and `F → Gal` onto, i.e.
`1 → F₀ → F → Gal → 1` maps to `1 → Sₙ → 𝔾ₙ → Gal → 1` (`F₀` is then normal in `F`).
See more: Barthel et al., Chromatic structures in stable homotopy theory, Definition 3.13.
Catalogue: ht-def-extension-of-a-finite-subgroup-of-sn-to-gn. -/
def MoravaStabilizer.IsExtension {h : (FGL.honda p n).toFormalGroup.HasHeight p n}
    (F₀ : Subgroup (SmallMoravaStabilizer p n)) (F : Subgroup (MoravaStabilizer p n h)) : Prop :=
  (∀ g : MoravaStabilizer p n h, FG.Hom.ringHom g.hom = RingHom.id _ →
    (g ∈ F ↔ ∃ f ∈ F₀, FormalGroup.Iso.hom f.hom = FormalGroup.Iso.hom (FG.Hom.iso g.hom))) ∧
  ∀ σ : GaloisField p n →+* GaloisField p n, ∃ g ∈ F, FG.Hom.ringHom g.hom = σ

/-- The model `Dₙˣ/⟨ξⁿ⟩ ≅ 𝔾ₙ` of the big Morava stabilizer group (`ξⁿ = p`).
See more: Barthel et al., Chromatic structures in stable homotopy theory, Notation 5.15(3).
Catalogue: ht-con-finite-subgroups-t24-g48-g48-c2-v4-g12-c4-c8-of-s2-and-g2-at. -/
abbrev hondaStabilizerModel : Type :=
  (hondaDivisionAlgebra p n)ˣ ⧸ Subgroup.normalClosure {x : (hondaDivisionAlgebra p n)ˣ |
    ((x : hondaDivisionAlgebra p n) : Matrix (Fin n) (Fin n) K) =
      (algebraMap W K).mapMatrix (hondaUniformizer p n ^ n)}

namespace MoravaStabilizer.DeterminantModel

variable {p n} {h : (FGL.honda p n).toFormalGroup.HasHeight p n}

/-- `ζₙ : 𝔾ₙ → ℤ_pˣ/μ (≅ ℤ_p)`, `det` followed by the quotient by the torsion `μ`.
See more: Barthel et al., Chromatic structures in stable homotopy theory, (3.17).
Catalogue: ht-def-the-homomorphism-n-gn-zp. -/
def reducedDeterminant (D : DeterminantModel p n h) :
    MoravaStabilizer p n h →* ℤ_[p]ˣ ⧸ CommGroup.torsion ℤ_[p]ˣ :=
  (QuotientGroup.mk' _).comp D.det

/-- `𝔾ₙ¹ = ker ζₙ`.
See more: Barthel et al., Chromatic structures in stable homotopy theory, p. 22.
Catalogue: ht-def-the-subgroups-g1n-and-s1n. -/
def normOneSubgroup (D : DeterminantModel p n h) : Subgroup (MoravaStabilizer p n h) :=
  D.reducedDeterminant.ker

/-- `𝕊ₙ¹ = Sₙ ∩ 𝔾ₙ¹`, the kernel of `ζₙ` on `Sₙ`.
See more: Barthel et al., Chromatic structures in stable homotopy theory, p. 22.
Catalogue: ht-def-the-subgroups-g1n-and-s1n. -/
def smallNormOneSubgroup (D : DeterminantModel p n h) : Subgroup (SmallMoravaStabilizer p n) :=
  ((QuotientGroup.mk' (CommGroup.torsion ℤ_[p]ˣ)).comp D.detSmall).ker

/-- `χₙ : 𝔾ₙ → (ℤ/4)ˣ ≅ ℤ/2` at `p = 2`, `det` mod `4`, valued in `ℤˣ = {±1}`.
See more: Barthel et al., Chromatic structures in stable homotopy theory, (3.18).
Catalogue: ht-def-the-homomorphism-n-gn-z-2-and-its-bockstein-p-2. -/
def detCharacter {m : ℕ} {h₂ : (FGL.honda 2 m).toFormalGroup.HasHeight 2 m}
    (D : DeterminantModel 2 m h₂) : MoravaStabilizer 2 m h₂ →* ℤˣ :=
  ZMod.χ₄.toUnitHom.comp
    ((Units.map (PadicInt.toZModPow 2 : ℤ_[2] →+* ZMod 4).toMonoidHom).comp D.det)

end MoravaStabilizer.DeterminantModel

local notation "W₂" => WittVector 2 (GaloisField 2 2)
local notation "K₂" => FractionRing (WittVector 2 (GaloisField 2 2))
local notation "φ₂" => RingHom.mapMatrix (algebraMap W₂ K₂)

/-- A frame of `O_{D₂}` at `p = 2`: `ζ ∈ 𝔽₄` primitive of order 3 and `i ∈ O_{D₂}` with `i² = -1`,
`ij = -ji` for `j = ω i ω⁻¹`, `ω` the Teichmüller lift of `ζ`; `⟨ω, i⟩ ≅ T₂₄`.
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, Notation 5.15(3).
Catalogue: ht-con-finite-subgroups-t24-g48-g48-c2-v4-g12-c4-c8-of-s2-and-g2-at. -/
structure HondaQuaternionFrame where
  /-- `ζ ∈ 𝔽₄`, `ζ² + ζ + 1 = 0`. -/
  zeta : GaloisField 2 2
  zeta_sq_add : zeta ^ 2 + zeta + 1 = 0
  /-- The element `i` of order four. -/
  i : Matrix (Fin 2) (Fin 2) W₂
  i_mem : i ∈ hondaMaximalOrder 2 2
  i_mul_self : i * i = -1
  /-- `ij = -ji` for `j = ω i ω²`. -/
  i_mul_j : let ω := hondaFrobeniusDiag 2 2 (WittVector.teichmuller 2 zeta)
    i * (ω * i * ω ^ 2) = -(ω * i * ω ^ 2 * i)

/-- `C₂ = ⟨-1⟩ ⊆ S₂`.
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, Notation 5.15(3).
Catalogue: ht-con-finite-subgroups-t24-g48-g48-c2-v4-g12-c4-c8-of-s2-and-g2-at. -/
def heightTwoC2 : Subgroup (hondaMaximalOrder 2 2)ˣ := Subgroup.zpowers (-1)

/-- `V₄ = C₂ × Gal = ⟨-1, ξ⟩ ⊆ 𝔾₂`.
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, Notation 5.15(3).
Catalogue: ht-con-finite-subgroups-t24-g48-g48-c2-v4-g12-c4-c8-of-s2-and-g2-at. -/
def heightTwoV4 : Subgroup (hondaStabilizerModel 2 2) :=
  (Subgroup.closure {x : (hondaDivisionAlgebra 2 2)ˣ |
    ((x : hondaDivisionAlgebra 2 2) : Matrix _ _ K₂) ∈ φ₂ '' {-1, hondaUniformizer 2 2}}).map
      (QuotientGroup.mk' _)

namespace HondaQuaternionFrame

variable (Q : HondaQuaternionFrame)

/-- `ω = ω(ζ̃)`, the Teichmüller lift of `ζ ∈ 𝔽₄ˣ` in `O_{D₂}`.
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, Notation 5.15(3).
Catalogue: ht-con-finite-subgroups-t24-g48-g48-c2-v4-g12-c4-c8-of-s2-and-g2-at. -/
def omega : Matrix (Fin 2) (Fin 2) W₂ := hondaFrobeniusDiag 2 2 (WittVector.teichmuller 2 Q.zeta)

/-- `T₂₄ = ⟨ω, i⟩ ⊆ S₂`.
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, Notation 5.15(3).
Catalogue: ht-con-finite-subgroups-t24-g48-g48-c2-v4-g12-c4-c8-of-s2-and-g2-at. -/
def binaryTetrahedral : Subgroup (hondaMaximalOrder 2 2)ˣ :=
  Subgroup.closure {x | ((x : hondaMaximalOrder 2 2) : Matrix _ _ W₂) ∈ ({Q.omega, Q.i} : Set _)}

/-- `C₄ = ⟨i⟩ ⊆ S₂`.
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, Notation 5.15(3).
Catalogue: ht-con-finite-subgroups-t24-g48-g48-c2-v4-g12-c4-c8-of-s2-and-g2-at. -/
def c4 : Subgroup (hondaMaximalOrder 2 2)ˣ :=
  Subgroup.closure {x | ((x : hondaMaximalOrder 2 2) : Matrix _ _ W₂) = Q.i}

/-- `G₄₈ = ⟨ω, 1 + i⟩ ⊆ D₂ˣ/⟨ξ²⟩ ≅ 𝔾₂`, the extension of `T₂₄` to `𝔾₂`.
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, Notation 5.15(3).
Catalogue: ht-con-finite-subgroups-t24-g48-g48-c2-v4-g12-c4-c8-of-s2-and-g2-at. -/
def g48 : Subgroup (hondaStabilizerModel 2 2) :=
  (Subgroup.closure {x : (hondaDivisionAlgebra 2 2)ˣ |
    ((x : hondaDivisionAlgebra 2 2) : Matrix _ _ K₂) ∈ φ₂ '' {Q.omega, 1 + Q.i}}).map
      (QuotientGroup.mk' _)

/-- `C₈ = ⟨1 + i⟩ ⊆ 𝔾₂`, the extension of `C₄`.
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, Notation 5.15(3).
Catalogue: ht-con-finite-subgroups-t24-g48-g48-c2-v4-g12-c4-c8-of-s2-and-g2-at. -/
def c8 : Subgroup (hondaStabilizerModel 2 2) :=
  (Subgroup.closure {x : (hondaDivisionAlgebra 2 2)ˣ |
    ((x : hondaDivisionAlgebra 2 2) : Matrix _ _ K₂) = φ₂ (1 + Q.i)}).map (QuotientGroup.mk' _)

/-- `G₁₂ = (C₂ × 𝔽₄ˣ) ⋊ Gal = ⟨-1, ω, ξ⟩ ⊆ 𝔾₂`.
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, Notation 5.15(3).
Catalogue: ht-con-finite-subgroups-t24-g48-g48-c2-v4-g12-c4-c8-of-s2-and-g2-at. -/
def g12 : Subgroup (hondaStabilizerModel 2 2) :=
  (Subgroup.closure {x : (hondaDivisionAlgebra 2 2)ˣ | ((x : hondaDivisionAlgebra 2 2) :
    Matrix _ _ K₂) ∈ φ₂ '' {-1, Q.omega, hondaUniformizer 2 2}}).map (QuotientGroup.mk' _)

/-- `G₄₈' = π G₄₈ π⁻¹` for `π = 1 + 2ω`: generated by the `y` with `yπ = πω` and
`yπ = π(1 + i)`.
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, Notation 5.15(3).
Catalogue: ht-con-finite-subgroups-t24-g48-g48-c2-v4-g12-c4-c8-of-s2-and-g2-at. -/
def g48' : Subgroup (hondaStabilizerModel 2 2) :=
  (Subgroup.closure {x : (hondaDivisionAlgebra 2 2)ˣ |
    ((x : hondaDivisionAlgebra 2 2) : Matrix _ _ K₂) ∈
      φ₂ '' {y | ∃ g ∈ ({Q.omega, 1 + Q.i} : Set _),
        y * (1 + 2 * Q.omega) = (1 + 2 * Q.omega) * g}}).map (QuotientGroup.mk' _)

end HondaQuaternionFrame

end FormalGroup
