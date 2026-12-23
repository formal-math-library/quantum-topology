import Canon.AlgebraicGeometry.Perverse.Basic
import Canon.CategoryTheory.Triangulated.SpectralObject.SpectralSequence
import Mathlib.Algebra.Homology.SpectralObject.SpectralSequence
import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
import Mathlib.CategoryTheory.Subobject.Limits
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.CategoryTheory.Triangulated.TStructure.SpectralObject

open CategoryTheory Limits Pretriangulated ComposableArrows ZeroObject

namespace CategoryTheory

namespace Triangulated

variable {C : Type*} [Category* C] [HasShift C ℤ]

/-- The `r`-th power `η^r : K ⟶ K⟦2r⟧` of a degree-two class `η : K ⟶ K⟦2⟧` (the cup product
with a relatively ample class): `η^0` is the identification `K ≅ K⟦0⟧` and
`η^{r+1} = η^r⟦2⟧ ∘ η` followed by `K⟦2r⟧⟦2⟧ ≅ K⟦2r+2⟧`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, equation (18), §3.3.2.
Catalogue: rt-con-primitive-decomposition-perverse-cohomology-sheaves-f-q-x-n. -/
noncomputable def lefschetzPower {K : C} (η : K ⟶ K⟦(2 : ℤ)⟧) : (r : ℕ) → (K ⟶ K⟦2 * (r : ℤ)⟧)
  | 0 => (shiftFunctorZero' C (2 * ((0 : ℕ) : ℤ))
      (by simp only [Nat.cast_zero, mul_zero])).inv.app K
  | r + 1 => η ≫ (lefschetzPower η r)⟦(2 : ℤ)⟧' ≫
      (shiftFunctorAdd' C (2 * (r : ℤ)) 2 (2 * ((r + 1 : ℕ) : ℤ)) (by push_cast; omega)).inv.app K

end Triangulated

namespace Triangulated.TStructure

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)
  {A : Type*} [Category* A] [Abelian A] (H : C ⥤ A) [H.ShiftSequence ℤ]

/-- The perverse filtration `P^p H^j(Y, K) := Im{H^j(Y, pτ≤-p K) → H^j(Y, K)}` on the cohomology
`H^j(Y, K) = (H.shift j).obj K` of `K`, for the t-structure `t` (decreasing in `p`).
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §2.4, unnumbered.
Catalogue: rt-con-perverse-filtration. -/
noncomputable def perverseFiltration (K : C) (p j : ℤ) : Subobject ((H.shift j).obj K) :=
  imageSubobject ((H.shift j).map ((t.truncLEι (-p)).app K))

/-- The perverse (Leray) filtration on `H(X)` for `f : X → Y` proper, `X` nonsingular of dimension
`n`: `P^p H(X)` is the image of `H(Y, pτ≤-p f_*Q_X[n]) → H(Y, f_*Q_X[n])`; in degree `j` it is a
subobject of `H^j(Y, f_*Q_X[n]) = H^{n+j}(X)`. Here `fStar` is `f_*`, `QX` is `Q_X`, `t` the
perverse t-structure on `D_Y` and `H` is `H^*(Y, -)`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, Theorem 3.3.1.(4), display.
Catalogue: rt-con-perverse-leray-filtration. -/
noncomputable def perverseLerayFiltration {DX : Type*} [Category* DX] (fStar : DX ⥤ C) (QX : DX)
    (n : ℕ) (p j : ℤ) : Subobject ((H.shift j).obj ((fStar.obj QX)⟦(n : ℤ)⟧)) :=
  t.perverseFiltration H ((fStar.obj QX)⟦(n : ℤ)⟧) p j

variable [IsTriangulated C]

/-- Verdier's spectral object of `K` for `t` and `H` in the abelian category `A`:
`H^n(a ≤ b) = H^n(Y, pτ≥a pτ<b K)`, with the connecting maps of the long exact cohomology
sequences of the triangles `pτ[a,b) K → pτ[a,c) K → pτ[b,c) K →`; it is Canon's
`Triangulated.SpectralObject.mapHomologicalFunctor` applied to Mathlib's `t.spectralObject K`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §1.5, item 7.
Catalogue: rt-con-perverse-leray-spectral-sequence-perverse-filtration. -/
noncomputable def perverseSpectralObject [H.IsHomological] (K : C) :
    Abelian.SpectralObject A EInt :=
  (t.spectralObject K).mapHomologicalFunctor H

/-- The perverse spectral sequence of `K`, attached to the perverse filtration: the E₂
cohomological spectral sequence of `perverseSpectralObject`, whose
`E_2^{l,m}` is `H^{l+m}(Y, pτ≥m pτ<m+1 K) = H^{l+m}(Y, pH^m(K)[-m])`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §1.5, item 7.
Catalogue: rt-con-perverse-leray-spectral-sequence-perverse-filtration. -/
noncomputable def perverseSpectralSequence [H.IsHomological] (K : C) :
    E₂CohomologicalSpectralSequence A :=
  (t.perverseSpectralObject H K).E₂SpectralSequence

variable {t}

/-- The action `η^r : pH^j(K) ⟶ pH^k(K)`, `k = j + 2r`, of the `r`-th power of `η : K ⟶ K⟦2⟧` on
perverse cohomology: `pH^j(η^r) : pH^j(K) ⟶ pH^j(K⟦2r⟧)` followed by `pH^j(K⟦2r⟧) ≅ pH^k(K)`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, equation (18), §3.3.2.
Catalogue: rt-con-primitive-decomposition-perverse-cohomology-sheaves-f-q-x-n. -/
noncomputable def lefschetzHomology {K : C} (η : K ⟶ K⟦(2 : ℤ)⟧) (r : ℕ) (j k : ℤ)
    (h : 2 * (r : ℤ) + j = k) : (t.homology j).obj K ⟶ (t.homology k).obj K :=
  (t.homology j).map (lefschetzPower η r) ≫ (t.heart.fullyFaithfulι.preimageIso
    (X := (t.homology j).obj (K⟦2 * (r : ℤ)⟧)) (Y := (t.homology k).obj K)
    ((t.truncGELE 0 0).mapIso ((shiftFunctorAdd' C (2 * (r : ℤ)) j k h).app K).symm)).hom

variable (t)

/-- The heart of `t` contains a zero object, so that subobjects in the heart, such as those of
`pH^k(K)`, have a bottom element and the disjointness and direct-sum decomposition (18) of
`pH^{±i}(K)` into the summands `η^r P^{-i-2r}` can be stated.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, equation (18), §3.3.2.
Catalogue: rt-con-primitive-decomposition-perverse-cohomology-sheaves-f-q-x-n. -/
instance heart_containsZero : t.heart.ContainsZero :=
  ⟨⟨0, isZero_zero C, (t.mem_heart_iff 0).2 ⟨inferInstance, inferInstance⟩⟩⟩

variable [HasKernels t.heart.FullSubcategory]

/-- The primitive part `P^{-i} := Ker{η^{i+1} : pH^{-i}(K) ⟶ pH^{i+2}(K)}`, `i ≥ 0`, for
`K = f_*Q_X[n]` and `η` the hyperplane class.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, equation (18), §3.3.2.
Catalogue: rt-con-primitive-decomposition-perverse-cohomology-sheaves-f-q-x-n. -/
noncomputable def primitivePart {K : C} (η : K ⟶ K⟦(2 : ℤ)⟧) (i : ℕ) :
    Subobject ((t.homology (-(i : ℤ))).obj K) :=
  kernelSubobject (lefschetzHomology (t := t) η (i + 1) (-(i : ℤ)) (i + 2) (by push_cast; omega))

/-- The summand `η^r P^{-m} ⊆ pH^k(K)`, `k = 2r - m`, of the primitive decomposition: the image of
`P^{-m} ↪ pH^{-m}(K) ⟶ pH^k(K)` under `η^r`. The decompositions (18) are
`pH^{-i} = ⊕_r η^r P^{-i-2r}` (`m = i + 2r`) and `pH^i = ⊕_r η^{i+r} P^{-i-2r}`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, equation (18), §3.3.2.
Catalogue: rt-con-primitive-decomposition-perverse-cohomology-sheaves-f-q-x-n. -/
noncomputable def primitiveSummand [HasImages t.heart.FullSubcategory] {K : C}
    (η : K ⟶ K⟦(2 : ℤ)⟧) (m r : ℕ) (k : ℤ) (h : 2 * (r : ℤ) + -(m : ℤ) = k) :
    Subobject ((t.homology k).obj K) :=
  imageSubobject ((t.primitivePart η m).arrow ≫ lefschetzHomology η r (-(m : ℤ)) k h)

end Triangulated.TStructure

end CategoryTheory
