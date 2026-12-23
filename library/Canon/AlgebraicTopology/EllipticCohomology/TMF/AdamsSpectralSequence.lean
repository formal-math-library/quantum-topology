import Mathlib.CategoryTheory.Shift.ShiftedHom
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Canon.AlgebraicTopology.EllipticCohomology.TMF.AdamsSpectralSequence.FiniteComplex
import Canon.AlgebraicTopology.EllipticCohomology.TMF.AdamsSpectralSequence.HomotopyRing
import Canon.AlgebraicTopology.SteenrodAlgebra.Subalgebra
import Canon.AlgebraicTopology.Spectrum.SModule.Localization

universe u v w

open CategoryTheory Opposite MonoidalCategory

noncomputable section

namespace Subalgebra

variable {k : Type u} {R : Type v} [CommRing k] [Ring R] [Algebra k R]

/-- The grading of `A//B` induced by a grading `𝒜` of `A`: the image of `𝒜 n` in
cohomological degree `n ≥ 0`, and `0` in degree `n < 0`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 4, prose.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Remark 1.16.
Catalogue: ht-con-double-of-a-1, ht-con-lawson-naumann-equivalence-tmf1-3-bp-2. -/
def hopfQuotientGrading (B : Subalgebra k R) (ε : R →ₐ[k] k) (𝒜 : ℕ → Submodule k R) (n : ℤ) :
    AddSubgroup (B.HopfQuotient ε) :=
  if 0 ≤ n then (𝒜 n.toNat).toAddSubgroup.map (B.hopfQuotientIdeal ε).mkQ.toAddMonoidHom else ⊥

end Subalgebra

namespace SteenrodAlgebra

/-- The `A(2)`-module `A(2)//E(2) = A(2) ⊗_{E(2)} 𝔽₂`, the *double* of `A(1)`. It is 8-dimensional,
in degrees `0, 2, 4, 6, 6, 8, 10, 12`, and `Sq^{2i}` acts on it as `Sqⁱ` acts on `A(1)`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 4, prose.
Catalogue: ht-con-double-of-a-1. -/
abbrev DoubleAOne : Type :=
  Subalgebra.HopfQuotient (A := finiteSubalgebra 2 2)
    ((exteriorSubalgebra 2 2).comap (finiteSubalgebra 2 2).val)
    ((augmentation 2).comp (finiteSubalgebra 2 2).val)

/-- The grading `A(2)ⁿ = A(2) ∩ Aⁿ` of `A(2)`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 4, prose.
Catalogue: ht-con-double-of-a-1. -/
def aTwoGrading (n : ℕ) : Submodule (ZMod 2) (finiteSubalgebra 2 2) :=
  (homogeneous 2 n).comap (finiteSubalgebra 2 2).val.toLinearMap

/-- The grading of `A(2)//E(2)` induced by that of `A(2)`, as a map `ℤ → AddSubgroup DoubleAOne`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 4, prose.
Catalogue: ht-con-double-of-a-1. -/
def DoubleAOne.grading : ℤ → AddSubgroup DoubleAOne :=
  (Subalgebra.hopfQuotientGrading (R := finiteSubalgebra 2 2)
    ((exteriorSubalgebra 2 2).comap (finiteSubalgebra 2 2).val)
    ((augmentation 2).comp (finiteSubalgebra 2 2).val) aTwoGrading :)

/-- The `ℤ`-grading given by an `ℕ`-grading `𝒜` of `R`: `𝒜 n` in degree `n ≥ 0` and `0`
in degree `n < 0`. For `R = B ⊂ A` and `𝒜 n = B ∩ Aⁿ` it grades `B` as a module over itself.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 4, prose.
Catalogue: ht-con-the-3-local-spectrum-psi-s-u-nu-e-4-u-nu-e-8. -/
def cohomologicalGrading {k : Type u} {R : Type v} [CommRing k] [Ring R] [Algebra k R]
    (𝒜 : ℕ → Submodule k R) (n : ℤ) : AddSubgroup R :=
  if 0 ≤ n then (𝒜 n.toNat).toAddSubgroup else ⊥

/-- Mod `p` cohomology of spectra, `C` being the stable homotopy category with the sphere
spectrum `𝟙_ C`. It is given by the Eilenberg–MacLane spectrum `H = H𝔽_p`, whose homotopy is `𝔽_p`
in degree `0`, and by the Steenrod operations: each `a ∈ Aⁿ` gives a map `H → Σⁿ H`. This respects
sums and products, and different `a` give different maps. So `A` acts on `Hⁿ(X; 𝔽_p) = [X, Σⁿ H]`.
That `a ↦ (H → Σⁿ H)` is onto `[H, Σⁿ H]`, as for spectra, is not asked.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 4, prose.
Catalogue: ht-con-double-of-a-1, ht-con-the-3-local-spectrum-psi-s-u-nu-e-4-u-nu-e-8. -/
structure SpectrumCohomology (p : ℕ) [Fact p.Prime] (C : Type u) [Category.{v} C] [Preadditive C]
    [HasShift C ℤ] [MonoidalCategory C] where
  /-- The Eilenberg–MacLane spectrum `H = H𝔽_p`. -/
  H : C
  /-- The unit `S → H`, a generator of `π₀ H = 𝔽_p`. -/
  unit : 𝟙_ C ⟶ H
  homotopy_eq_zero (k : ℤ) (hk : k ≠ 0) (f : (𝟙_ C)⟦k⟧ ⟶ H) : f = 0
  homotopy_zero (f : 𝟙_ C ⟶ H) : ∃ m : ℕ, f = m • unit
  p_smul_unit : p • unit = 0
  unit_ne_zero : unit ≠ 0
  /-- The Steenrod operation `a ∈ Aⁿ` as a map `H → Σⁿ H`. -/
  operation (n : ℕ) : homogeneous p n →+ ShiftedHom H H (n : ℤ)
  operation_injective (n : ℕ) : Function.Injective (operation n)
  operation_one (a : homogeneous p 0) (ha : (a : SteenrodAlgebra p) = 1) :
    operation 0 a = ShiftedHom.mk₀ _ Nat.cast_zero (𝟙 H)
  /-- The operation `ab` is `b` followed by `a`. -/
  operation_mul {m n k : ℕ} (h : m + n = k) (a : homogeneous p m) (b : homogeneous p n)
    (c : homogeneous p k) (hc : (c : SteenrodAlgebra p) = a * b) :
    operation k c = (operation n b).comp (operation m a) (by exact_mod_cast h)

namespace SpectrumCohomology

variable {p : ℕ} [Fact p.Prime] {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [MonoidalCategory C] (S : SpectrumCohomology.{u, v} p C)

/-- The mod `p` cohomology `Hⁿ(X; 𝔽_p) = [X, Σⁿ H]` of a spectrum `X`, `n ∈ ℤ`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 4, prose.
Catalogue: ht-con-double-of-a-1, ht-con-the-3-local-spectrum-psi-s-u-nu-e-4-u-nu-e-8. -/
abbrev cohomology (X : C) (n : ℤ) : Type v := ShiftedHom X S.H n

variable {S} in
/-- The action `Hⁿ(X; 𝔽_p) → Hᵐ(X; 𝔽_p)`, `m = k + n`, of a Steenrod operation `a ∈ Aᵏ`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 4, prose.
Catalogue: ht-con-double-of-a-1, ht-con-the-3-local-spectrum-psi-s-u-nu-e-4-u-nu-e-8. -/
def act {X : C} {k : ℕ} (a : homogeneous p k) {n m : ℤ} (h : k + n = m) (x : S.cohomology X n) :
    S.cohomology X m :=
  x.comp (S.operation k a) h

/-- A realisation of a graded `B`-module `M`, `B ⊂ A`. It is a `p`-local spectrum `X` (each
`q` prime to `p` acts invertibly on `[Y, X]`) with `H^*(X; 𝔽_p) ≅ M` as graded `B`-modules.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 4, prose.
Catalogue: ht-con-double-of-a-1, ht-con-the-3-local-spectrum-psi-s-u-nu-e-4-u-nu-e-8. -/
structure Realization (B : Subalgebra (ZMod p) (SteenrodAlgebra p)) (M : Type w)
    [AddCommGroup M] [Module B M] (𝓜 : ℤ → AddSubgroup M) where
  /-- The spectrum `X`. -/
  obj : C
  /-- The identification `Hⁿ(X; 𝔽_p) ≅ Mⁿ`. -/
  iso (n : ℤ) : S.cohomology obj n ≃+ 𝓜 n
  iso_act {k : ℕ} (b : B) (hb : (b : SteenrodAlgebra p) ∈ homogeneous p k) {n m : ℤ}
    (h : k + n = m) (x : S.cohomology obj n) : (iso m (act ⟨b, hb⟩ h x) : M) = b • (iso n x : M)
  isLocal (Y : C) (q : ℕ) : q.Coprime p → Function.Bijective fun f : Y ⟶ obj => q • f

section Finite

variable [Limits.HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A realisation `X` of a graded `B`-module by a finite `p`-local spectrum: `X` is the
localisation at `p` of a finite complex whose cells have the dimensions in `l`, the last cell first.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 4, prose.
Catalogue: ht-con-double-of-a-1, ht-con-the-3-local-spectrum-psi-s-u-nu-e-4-u-nu-e-8. -/
structure FiniteRealization (l : List ℤ) (B : Subalgebra (ZMod p) (SteenrodAlgebra p)) (M : Type w)
    [AddCommGroup M] [Module B M] (𝓜 : ℤ → AddSubgroup M) extends S.Realization B M 𝓜 where
  /-- A finite complex `F`. -/
  complex : C
  hasCells : ComplementaryLemmas.HasCells l complex
  /-- The localisation `F → F_(p) = X`. -/
  localization : complex ⟶ obj
  isLocalization : ComplementaryLemmas.IsLocalizationAt p localization

/-- The spectrum `Φ = Φ(A(1))`, the double of `A(1)` (`DA(1)` elsewhere): a finite 2-local spectrum
with 8 cells, of dimensions `0, 2, 4, 6, 6, 8, 10, 12`, and `H^*(Φ) ≅ A(2)//E(2)` as graded
`A(2)`-modules.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 4, prose.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Remark 1.16.
Catalogue: ht-con-double-of-a-1. -/
abbrev DoubleAOneSpectrum (S : SpectrumCohomology.{u, v} 2 C) :=
  S.FiniteRealization [12, 10, 8, 6, 6, 4, 2, 0] (finiteSubalgebra 2 2) DoubleAOne DoubleAOne.grading

/-- The 3-local spectrum `Ψ = S ∪_ν e⁴ ∪_ν e⁸`: a finite 3-local spectrum with cells in dimensions
`0, 4, 8` and `H^*(Ψ; 𝔽₃) ≅ P(0) = ⟨P¹⟩` as graded `P(0)`-modules (`P¹` detects `ν`).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 4, prose.
Catalogue: ht-con-the-3-local-spectrum-psi-s-u-nu-e-4-u-nu-e-8. -/
abbrev PsiSpectrum (S : SpectrumCohomology.{u, v} 3 C) :=
  S.FiniteRealization [8, 4, 0] (reducedPowerSubalgebra 3 0) (reducedPowerSubalgebra 3 0)
    (cohomologicalGrading (R := reducedPowerSubalgebra 3 0)
      fun n => (homogeneous 3 n).comap (reducedPowerSubalgebra 3 0).val.toLinearMap)

end Finite

/-- The Lawson–Naumann map `ι' : tmf → tmf₁(3)` of ring spectra with `tmf₁(3) ≃ BP⟨2⟩`, localised
at 2. Here `tmf` is connective of finite type with `H^*(tmf) ≅ A//A(2)`, and `BP⟨2⟩` has
`H^*(BP⟨2⟩) ≅ A//E(2)`, both as graded `A`-modules. The homotopy ring of `tmf₁(3)` is the polynomial
ring `ℤ_(2)[v₁, v₂]` with `|v₁| = 2` and `|v₂| = 6`. Of the `E_∞` structures on `tmf` and `tmf₁(3)`
the commutative multiplications in the stable homotopy category are kept.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Remark 1.16.
Catalogue: ht-con-lawson-naumann-equivalence-tmf1-3-bp-2. -/
structure LawsonNaumann [BraidedCategory C] [∀ X : C, (tensorRight X).CommShift ℤ]
    (S : SpectrumCohomology.{u, v} 2 C) where
  /-- `tmf`, with `H^*(tmf) ≅ A//A(2)`. -/
  tmf : S.Realization ⊤ ((finiteSubalgebra 2 2).HopfQuotient (augmentation 2))
    ((finiteSubalgebra 2 2).hopfQuotientGrading (augmentation 2) (homogeneous 2))
  tmf_finiteType : ComplementaryLemmas.IsConnectiveFiniteType 2 tmf.obj
  [tmfMonObj : MonObj tmf.obj]
  [tmfIsComm : IsCommMonObj tmf.obj]
  /-- The ring spectrum `tmf₁(3)`. -/
  tmfOneThree : C
  [monObj : MonObj tmfOneThree]
  [isComm : IsCommMonObj tmfOneThree]
  /-- The map `ι' : tmf → tmf₁(3)`. -/
  ι : tmf.obj ⟶ tmfOneThree
  [isMonHom : IsMonHom ι]
  /-- `BP⟨2⟩`, with `H^*(BP⟨2⟩) ≅ A//E(2)`. -/
  bp : S.Realization ⊤ ((exteriorSubalgebra 2 2).HopfQuotient (augmentation 2))
    ((exteriorSubalgebra 2 2).hopfQuotientGrading (augmentation 2) (homogeneous 2))
  /-- The equivalence `tmf₁(3) ≃ BP⟨2⟩`. -/
  equiv : tmfOneThree ≅ bp.obj
  /-- The ring isomorphism `π_*(tmf₁(3)) ≅ ℤ_(2)[v₁, v₂]`. -/
  homotopy : ComplementaryLemmas.HomotopyRingIso tmfOneThree fun n =>
    (MvPolynomial.weightedHomogeneousSubmodule (Localization.AtPrime (Ideal.span {((2 : ℕ) : ℤ)}))
      (![2, 6] : Fin 2 → ℤ) n).toAddSubgroup

end SpectrumCohomology

/-- The generators `Sq^{2^j}` of `A(2)`, namely `Sq¹, Sq², Sq⁴` for `j = 0, 1, 2`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 10-11, prose and displayed formulas.
Catalogue: ht-con-tmf-2-tmf-eta-tmf-nu-and-their-adams-spectral-sequences. -/
def aTwoSq (j : Fin 3) : finiteSubalgebra 2 2 :=
  ⟨power 2 (2 ^ (j : ℕ)), by
    unfold finiteSubalgebra
    fin_cases j
    · exact Algebra.subset_adjoin (Set.mem_insert_iff.2 (Or.inl
        (RingQuot.mkAlgHom_rel (ZMod 2) (AdemRel.bockstein_two rfl)).symm))
    · exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨0, by
        simp only [powerGenerator, ↓reduceIte, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
          zero_add, pow_one]⟩)
    · exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨1, by
        simp only [powerGenerator, ↓reduceIte, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.mod_succ,
          Nat.reduceAdd, Nat.reducePow]⟩)⟩

/-- For generators `g 0, g 1, g 2` of an augmented algebra `ε : R → 𝔽₂`, the left ideal
generated by the `g k`, `k ≠ j`, and by `a·g j` for `a` in the augmentation ideal.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 10-11, prose and displayed formulas.
Catalogue: ht-con-tmf-2-tmf-eta-tmf-nu-and-their-adams-spectral-sequences. -/
def minimalModuleIdeal {R : Type v} [Ring R] [Algebra (ZMod 2) R] (g : Fin 3 → R)
    (ε : R →ₐ[ZMod 2] ZMod 2) (j : Fin 3) : Submodule R R :=
  Submodule.span R ({x | ∃ k, k ≠ j ∧ x = g k} ∪ {x | ∃ a, ε a = 0 ∧ x = a * g j})

/-- The minimal `A(2)`-module `M_i = 𝔽₂{1, Sq^i}`, `i = 2^j`, with `Sq^i` nonzero on the class in
degree `0`. `M₁`, `M₂`, `M₄` are `H^*` of `C₂`, `C_η`, `C_ν`; `Ext_{A(2)}(M_i, 𝔽₂)` is an `E₂`-term.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 10-11, prose and displayed formulas.
Catalogue: ht-con-tmf-2-tmf-eta-tmf-nu-and-their-adams-spectral-sequences. -/
abbrev MinimalModule (j : Fin 3) : Type :=
  finiteSubalgebra 2 2 ⧸ minimalModuleIdeal (R := finiteSubalgebra 2 2) aTwoSq
    ((augmentation 2).comp (finiteSubalgebra 2 2).val) j

end SteenrodAlgebra

namespace CategoryTheory.Pretriangulated

variable {C : Type u} [Category.{v} C] [Limits.HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {X Y : C}

/-- The connecting map `C_f → X[1]` of the chosen cofibre triangle `X → Y → C_f → X[1]` on `f`
(`cofiber`, `cofiberπ` of `Spectrum.SModule.Localization`).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 10-11, prose and displayed formulas.
Catalogue: ht-con-tmf-2-tmf-eta-tmf-nu-and-their-adams-spectral-sequences. -/
def cofiberδ (f : X ⟶ Y) : cofiber f ⟶ X⟦(1 : ℤ)⟧ :=
  (distinguished_cocone_triangle f).choose_spec.choose_spec.choose

/-- The quotient `X/f = X ∧ C_f` of `X` by a map `f : Y → 𝕊`. With `X = tmf` and `f = 2, η, ν`
(`Y = 𝕊, 𝕊[1], 𝕊[3]`; `2 = (2 : ℕ) • 𝟙`) it is the `tmf`-module `tmf/2`, `tmf/η`, `tmf/ν`. Its
Adams spectral sequence is `AdamsResolution.page` of `X/f`, with `E₂ = Ext_{A(2)}(M_i, 𝔽₂)`.
For `Y = unitSphere C n` it is `X ⊗ C_f`, while `quotientBy f X` is the cofibre of
`f ▷ X ≫ λ_ X`. The two agree up to isomorphism when `X ⊗ −` is exact and `C` is braided; that
comparison is not made here.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 10-11, prose and displayed formulas.
Catalogue: ht-con-tmf-2-tmf-eta-tmf-nu-and-their-adams-spectral-sequences. -/
def smashCofiber [MonoidalCategory C] (X : C) {Y : C} (f : Y ⟶ 𝟙_ C) : C := X ⊗ cofiber f

end CategoryTheory.Pretriangulated

end
