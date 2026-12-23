import Canon.AlgebraicGeometry.Perverse.Basic
import Canon.AlgebraicGeometry.Perverse.Decomposition
import Canon.AlgebraicGeometry.Perverse.Purity
import Mathlib.CategoryTheory.Simple
import Mathlib.Data.Int.ConditionallyCompleteOrder

universe w v u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace CategoryTheory

namespace Pseudofunctor

variable (D : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{v, w}) {S : Scheme.{u}}

/-- The support of `K`: the complement of the union of the open subschemes `U ⊆ S` with
`K|_U = j_U^* K = 0`. It is contained in every closed subset off which `K` vanishes, and is the
smallest such when `D` glues vanishing along open covers (as étale `Q̄_ℓ`-sheaves do). For a
geometrically simple perverse sheaf `K = i_* j_{!*} L[dim Z]` (`Z` irreducible closed, `L` an
irreducible local system on a dense open of `Z`) it is `Z`; `support 0 = ∅`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.2, unnumbered (prose
preceding Théorème 7.2.1).
Catalogue: nt-def-support-of-a-simple-perverse-sheaf. -/
def support (K : D.obj ⟨op S⟩) : Set S :=
  (⋃ (U : S.Opens) (_ : IsZero ((D.map U.ι.op.toLoc).toFunctor.obj K)), (U : Set S))ᶜ

variable [Preadditive (D.obj ⟨op S⟩)] [HasZeroObject (D.obj ⟨op S⟩)]
  [HasShift (D.obj ⟨op S⟩) ℤ] [∀ n : ℤ, (shiftFunctor (D.obj ⟨op S⟩) n).Additive]
  [Pretriangulated (D.obj ⟨op S⟩)] [IsTriangulated (D.obj ⟨op S⟩)]
  (t : Triangulated.TStructure (D.obj ⟨op S⟩))

/-- `occ(Z)`: the set of degrees `n` such that some simple summand of the perverse
cohomology `ᵖH^n(K)` (a simple object `B` of the heart with a split monomorphism
`B ⟶ ᵖH^n(K)`) has support `Z`. For `K = f_*Q̄` Poincaré duality makes it symmetric about
`dim M`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, p. 115, unnumbered (introduced
in the proof of Théorème 7.3.1).
Catalogue: nt-def-occ-z-set-of-occurrence-degrees-of-z-as-a-support. -/
def occurrenceDegrees (K : D.obj ⟨op S⟩) (Z : Set S) : Set ℤ :=
  {n | ∃ (B : t.heart.FullSubcategory) (i : B ⟶ (t.homology n).obj K),
    Simple B ∧ IsSplitMono i ∧ D.support B.obj = Z}

/-- `amp(Z) := max occ(Z) − min occ(Z)`, written `sSup − sInf` in `ℤ`; the source requires
`occ(Z)` nonempty (and it is finite for bounded `K`); for empty `occ(Z)` the value is `0`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, p. 116, unnumbered.
Catalogue: nt-def-amp-z-amplitude-of-occurrence-of-z-as-a-support. -/
noncomputable def occurrenceAmplitude (K : D.obj ⟨op S⟩) (Z : Set S) : ℤ :=
  sSup (D.occurrenceDegrees t K Z) - sInf (D.occurrenceDegrees t K Z)

/-- The decomposition of `K` by support (§7.4.5): a finite index set `A` (`ι`), injectively
labelling the `Z_α` that occur as supports (`occ(Z_α) ≠ ∅`, and only these); for each `n` a
direct-sum decomposition `ᵖH^n(K) ≅ ⊕_α K^n_α` (a bilimit bicone) in which every irreducible
direct summand of `K^n_α` has support `Z_α`; the `K^n_α` vanish for `n ∉ [lo, hi]`; and the
standing assumption `K_α ≠ 0`, i.e. some `K^n_α ≠ 0`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.4.5.
Catalogue: nt-con-decomposition-of-f-q-by-support-in-the-setting-of-the-delta. -/
structure SupportDecomposition (K : D.obj ⟨op S⟩) where
  /-- The finite index set `A`. -/
  ι : Type
  [fintype : Fintype ι]
  /-- The closed subsets `Z_α`. -/
  supp : ι → Set S
  supp_injective : Function.Injective supp
  /-- The `Z_α` are exactly the `Z` with `occ(Z) ≠ ∅`. -/
  mem_range_supp_iff (Z : Set S) : Z ∈ Set.range supp ↔ (D.occurrenceDegrees t K Z).Nonempty
  /-- The pieces `K^n_α` in the heart. -/
  piece : ι → ℤ → t.heart.FullSubcategory
  /-- The direct sum `⊕_α K^n_α`. -/
  bicone (n : ℤ) : Limits.Bicone fun α => piece α n
  /-- The bicone on the `K^n_α` is a bilimit. -/
  isBilimit (n : ℤ) : (bicone n).IsBilimit
  /-- `⊕_α K^n_α ≅ ᵖH^n(K)`. -/
  ptIso (n : ℤ) : (bicone n).pt ≅ (t.homology n).obj K
  /-- Every irreducible direct summand of `K^n_α` has support `Z_α`. -/
  support_eq (α : ι) (n : ℤ) (B : t.heart.FullSubcategory) (i : B ⟶ piece α n) :
    Simple B → IsSplitMono i → D.support B.obj = supp α
  /-- The lower degree bound. -/
  lo : ℤ
  /-- The upper degree bound. -/
  hi : ℤ
  isZero_piece (α : ι) (n : ℤ) : n ∉ Set.Icc lo hi → IsZero (piece α n)
  /-- `K_α ≠ 0`. -/
  exists_not_isZero (α : ι) : ∃ n, ¬IsZero (piece α n)

namespace SupportDecomposition

attribute [instance] fintype

variable {D t} {K : D.obj ⟨op S⟩} (A : D.SupportDecomposition t K)

/-- The shifted piece `K^n_α[-n] ∈ D(S)`, concentrated in perverse degree `n`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.4.5.
Catalogue: nt-con-decomposition-of-f-q-by-support-in-the-setting-of-the-delta. -/
def shiftedPiece (α : A.ι) (n : ℤ) : D.obj ⟨op S⟩ :=
  (A.piece α n).obj⟦-n⟧

/-- `K_α := ⊕_{n ∈ ℤ} K^n_α[-n]`, a finite biproduct over `n ∈ [lo, hi]`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.4.5.
Catalogue: nt-con-decomposition-of-f-q-by-support-in-the-setting-of-the-delta. -/
noncomputable def total (α : A.ι) : D.obj ⟨op S⟩ :=
  ⨁ fun n : Finset.Icc A.lo A.hi => A.shiftedPiece α n

end SupportDecomposition

end Pseudofunctor

namespace Triangulated.TStructure

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)
  {A : Type*} [Category* A] [Abelian A] (H : C ⥤ A) [H.ShiftSequence ℤ]

/-- Ngô's filtration `F^m H^r(S, K) := Im(H^r(S, ᵖτ≤(r−m) K) → H^r(S, K))`, decreasing in `m`,
with `F^m/F^{m+1} = E_∞^{m, r−m}` for the perverse truncation spectral sequence
`E_2^{m,n} = H^m(S, ᵖH^n(K)) ⇒ H^{m+n}(S, K)` (`t.perverseSpectralSequence H K`). In the
source `S` is strictly henselian, `K = f_!Q̄` and `H^r(S, f_!Q̄) = H^r_c(M_s)`. It is de
Cataldo–Migliorini's `P^{m−r}` in degree `r`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.6.3, unnumbered.
Catalogue: nt-con-perverse-truncation-spectral-sequence-over-a-henselian-base. -/
noncomputable def perverseFiltrationBaseDegree (K : C) (m r : ℤ) : Subobject ((H.shift r).obj K) :=
  t.perverseFiltration H K (m - r) r

end Triangulated.TStructure

end CategoryTheory
