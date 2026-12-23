import Canon.AlgebraicTopology.AdamsSpectralSequence.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

open CategoryTheory
open scoped lp

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.AdamsSpectralSequence.Basic

open CoordinateFree

/-- The standard Hilbert basis of `ℓ²(ℕ)`. -/
abbrev stdBasis : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ) := default

/-- `ℝ^∞`: finitely supported sequences, the span of the standard basis of `ℓ²(ℕ)`. -/
abbrev RInf : Type := Submodule.span ℝ (Set.range (stdBasis : ℕ → ℓ²(ℕ, ℝ)))

/-- `ℝ^∞` is a universe: it has dimension `ℵ₀`. -/
instance isUniverse_rInf : IsUniverse RInf :=
  ⟨by
    have hli := stdBasis.orthonormal.linearIndependent
    exact (rank_span hli).trans ((Cardinal.mk_range_eq _ hli.injective).trans Cardinal.mk_nat)⟩

/-- The indexing set of all finite-dimensional subspaces of `ℝ^∞`. -/
abbrev univR : IndexingSet RInf := IndexingSet.univ

/-- The weak equivalences of LMS spectra over `ℝ^∞`. -/
def weq : MorphismProperty (Spectrum.{0, 0} univR) :=
  fun _ _ f => Spectrum.IsWeakEquivalence f

/-- The stable homotopy category `ho S_{ℝ^∞}`, as the localization at the weak equivalences. -/
abbrev HoS : Type 1 := weq.Localization

/-- The localization functor `L : S_{ℝ^∞} ⥤ ho S_{ℝ^∞}`. -/
abbrev L : Spectrum.{0, 0} univR ⥤ HoS := weq.Q

/-- `L` is a localization at the weak equivalences. -/
theorem L_isLocalization : L.IsLocalization weq := inferInstance

section Towers

open Limits Pretriangulated ZeroObject

/-- The homotopy category `K(Ab)` of cochain complexes of abelian groups. -/
abbrev KAb : Type 1 := HomotopyCategory AddCommGrpCat.{0} (ComplexShape.up ℤ)

/-- `ℤ` as a cochain complex concentrated in degree `0`. -/
def zeeC : CochainComplex AddCommGrpCat.{0} ℤ :=
  (HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.up ℤ) 0).obj (AddCommGrpCat.of ℤ)

/-- `ℤ` (in degree `0`) as an object of `K(Ab)`. -/
def zee : KAb := (HomotopyCategory.quotient _ _).obj zeeC

/-- Multiplication by `2` on `ℤ`. -/
def two : zeeC ⟶ zeeC := 2 • 𝟙 zeeC

/-- The mapping-cone triangle `ℤ →² ℤ → cone(2) → ℤ[1]` in `K(Ab)`. -/
abbrev twoTriangle : Triangle KAb := CochainComplex.mappingCone.triangleh two

/-- The mod `2` Bockstein tower `⋯ →² ℤ →² ℤ →² ⋯`, `Y_s = ℤ`, `a = 2`, `K_s = cone(2) ≃ ℤ/2`.
Catalogue: ht-con-exact-couple-construction-of-a-spectral-sequence-from-a-free-2 (uncited). -/
def bocksteinTower : TriangleTower KAb where
  Y _ := zee
  K _ := twoTriangle.obj₃
  a _ _ _ := twoTriangle.mor₁
  b _ := twoTriangle.mor₂
  c _ _ _ := twoTriangle.mor₃
  distinguished _ _ _ := HomotopyCategory.mappingCone_triangleh_distinguished two

/-- The mod `2` Bockstein exact couple: the couple of `bocksteinTower` under `π_* = [ℤ, -]`,
`D^{s,n} = π_{-n}(ℤ)`, `E^{s,n} = π_{-n}(ℤ/2)`, `i = 2`, `j` reduction, `k` the Bockstein.
Catalogue: ht-con-exact-couple-construction-of-a-spectral-sequence-from-a-free-2 (uncited). -/
def bocksteinCouple : ExactCouple.{0} :=
  bocksteinTower.exactCouple (preadditiveCoyoneda.obj (Opposite.op zee))

/-- `Y_s` of the free resolution of `ℤ`: `Y_s = M_{-s}`, `ℤ` for `s ≥ 0` and `0` for `s < 0`. -/
def resY : ℤ → KAb
  | .ofNat _ => zee
  | .negSucc _ => 0

/-- The cofibres: the single cell `ℤ[1]` at `s = -1`, `0` elsewhere. -/
def resK : ℤ → KAb
  | .negSucc 0 => zee⟦(1 : ℤ)⟧
  | _ => 0

/-- The tower maps: `𝟙` in filtrations `s ≥ 0`, `0` otherwise. -/
def resA : ∀ s₀ s₁ : ℤ, s₀ + 1 = s₁ → (resY s₁ ⟶ resY s₀)
  | .ofNat _, .ofNat _, _ => 𝟙 zee
  | _, _, _ => 0

/-- The connecting maps: `𝟙 : ℤ[1] → ℤ[1]` at `s = -1`, `0` elsewhere. -/
def resC : ∀ s₀ s₁ : ℤ, s₀ + 1 = s₁ → (resK s₀ ⟶ (resY s₁)⟦(1 : ℤ)⟧)
  | .negSucc 0, .ofNat 0, _ => 𝟙 _
  | _, _, _ => 0

/-- The cells: one cell at `s = -1`, none elsewhere. -/
def resBasis : ℤ → Type
  | .negSucc 0 => PUnit
  | _ => PEmpty

/-- The cell inclusions `ℤ[1] → K_s`. -/
def resCell : ∀ (s : ℤ) (_ : resBasis s), zee⟦(1 : ℤ)⟧ ⟶ resK s
  | .negSucc 0, _ => 𝟙 _
  | .negSucc (_ + 1), e => e.elim
  | .ofNat _, e => e.elim

/-- The free resolution tower of the free module `ℤ` over `ℤ` in `K(Ab)`: `M_p = ℤ` for `p ≤ 0`,
the cofibre of `M_0 → M_1` the cell `ℤ[1]`, and `M_p = 0` for `p ≥ 1`.
Catalogue: ht-con-exact-couple-construction-of-a-spectral-sequence-from-a-free-2 (uncited). -/
def freeResolutionZ : FreeResolutionTower.{0} zee zee where
  Y := resY
  K := resK
  a := resA
  b _ := 0
  c := resC
  distinguished s₀ s₁ h := by
    rcases s₀ with m | (_ | m)
    · obtain rfl : s₁ = Int.ofNat (m + 1) := by rw [← h]; rfl
      exact contractible_distinguished zee
    · obtain rfl : s₁ = Int.ofNat 0 := by rw [← h]; rfl
      exact contractible_distinguished₂ zee
    · obtain rfl : s₁ = Int.negSucc m := by rw [← h]; rfl
      have h0 : (𝟙 (0 : KAb)) = 0 := (isZero_zero KAb).eq_of_src _ _
      have := contractible_distinguished (0 : KAb)
      rw [contractibleTriangle, h0] at this
      exact this
  base := Iso.refl _
  isIso_of_nonneg s₀ s₁ h hs := by
    rcases s₀ with m | m
    · obtain rfl : s₁ = Int.ofNat (m + 1) := by rw [← h]; rfl
      exact (inferInstance : IsIso (𝟙 zee))
    · exact absurd hs (not_le.2 (Int.negSucc_lt_zero m))
  basis := resBasis
  degree _ _ := 1
  cell := resCell
  isCoproduct s hs := by
    rcases s with m | (_ | m)
    · exact absurd hs (not_lt.2 (Int.natCast_nonneg m))
    · exact Cofan.IsColimit.mk _ (fun t => t.inj PUnit.unit)
        (fun t j => by cases j; exact Category.id_comp _)
        (fun t m hm => (Category.id_comp m).symm.trans (hm PUnit.unit))
    · exact Cofan.IsColimit.mk _ (fun _ => 0) (fun _ j => j.elim)
        (fun _ _ _ => (isZero_zero KAb).eq_of_src _ _)
  homotopy_zero s₀ s₁ h n f hs := by
    rcases s₀ with m | m
    · exact absurd hs (not_lt.2 (Int.natCast_nonneg m))
    · exact (isZero_zero KAb).eq_of_tgt _ _

end Towers

end HT.Witnesses.AlgebraicTopology.AdamsSpectralSequence.Basic
