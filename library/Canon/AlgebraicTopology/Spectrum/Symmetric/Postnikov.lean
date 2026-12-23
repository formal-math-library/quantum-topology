import Canon.AlgebraicTopology.Spectrum.Symmetric.StableHomotopyCategory
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.AlgebraicTopology.SimplicialCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.CategoryTheory.Shift.ShiftedHom
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.Data.ZMod.Basic

open CategoryTheory Limits Pretriangulated

universe w v v' u u'

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] (π : ℤ → C ⥤ AddCommGrpCat.{w})

/-- The `n`-th *Postnikov section* of `X`, for homotopy-group functors `π`: a morphism `p : X → P`
with `P` `(n+1)`-coconnected (`π_k P = 0` for `k > n`) that is the unit of the left adjoint to the
inclusion of the `(n+1)`-coconnected objects. So for every `(n+1)`-coconnected `Y`, the map
`g ↦ g ∘ p`, `C(P, Y) → C(X, Y)`, is a bijection.
See more: Schwede, Symmetric spectra, Theorem 8.3.
Catalogue: ht-def-postnikov-section. -/
def IsPostnikovSection (n : ℤ) {X P : C} (p : X ⟶ P) : Prop :=
  (∀ k, n < k → IsZero ((π k).obj P)) ∧
    ∀ Y : C, (∀ k, n < k → IsZero ((π k).obj Y)) → Function.Bijective fun g : P ⟶ Y => p ≫ g

end CategoryTheory

namespace SymmetricSpectrum.HomotopySetting

variable {C : Type u} [Category.{v} C] (S : HomotopySetting.{w} C) {D : Type u'} [Category.{v'} D]
  (L : C ⥤ D) [L.IsLocalization S.stableEquivalence]

/-- The `n`-th Postnikov section `p_n : X → P_nX` of a spectrum in `SHC` (a localisation `L` at the
stable equivalences): `P_nX` is `(n+1)`-coconnected for the true homotopy groups `π_k`, and `p_n`
is the unit of the left adjoint to the inclusion `SHC^{≤n} → SHC`.
See more: Schwede, Symmetric spectra, Theorem 8.3.
Catalogue: ht-def-postnikov-section. -/
abbrev IsPostnikovSection (n : ℤ) {X P : D} (p : X ⟶ P) : Prop :=
  CategoryTheory.IsPostnikovSection (fun k => S.trueHomotopyLift L k) n p

end SymmetricSpectrum.HomotopySetting

namespace CategoryTheory.SimplicialCategory

variable {𝒜 : Type u} [Category.{v} 𝒜] [SimplicialCategory 𝒜] (IsConnective : 𝒜 → Prop)

/-- A *connective cover* of `A`, for a class `IsConnective` of connective objects (Lurie: connective
`E_k`-algebras over `R` in `Alg_R^(k)`), in a fibrant simplicial category (every mapping space
`Map(X, Y)` a Kan complex, as in an ∞-category). It is a morphism `φ : A₀ → A` with `A₀`
connective such that, for every connective `A'`, composition with `φ` is a homotopy equivalence of
mapping spaces `Map(A', A₀) → Map(A', A)`: a map with a homotopy inverse, homotopies being maps
`K × Δ[1] → L` (an equivalence relation on maps into a Kan complex).
See more: Lurie, Higher Algebra, Definition 7.1.3.11.
Catalogue: ht-def-connective-cover. -/
def IsConnectiveCover [∀ X Y : 𝒜, SSet.KanComplex (sHom X Y)] {A₀ A : 𝒜} (φ : A₀ ⟶ A) : Prop :=
  IsConnective A₀ ∧ ∀ A' : 𝒜, IsConnective A' →
    ∃ ψ : sHom A' A ⟶ sHom A' A₀,
      Nonempty (SSet.Homotopy (eHomWhiskerLeft SSet A' φ ≫ ψ) (𝟙 _)) ∧
        Nonempty (SSet.Homotopy (ψ ≫ eHomWhiskerLeft SSet A' φ) (𝟙 _))

end CategoryTheory.SimplicialCategory

namespace AddCommGrpCat

/-- The coefficient sequence `ℤ/m --m--> ℤ/m² → ℤ/m` of the mod-`m` Bockstein: the first map is
multiplication by `m` (`a ↦ m·a`), the second the reduction `ℤ/m² → ℤ/m`. For `m = 0` it is
`ℤ --0--> ℤ --id--> ℤ`, which is not exact.
Original citation: Hatcher, Algebraic Topology, §3.E.
See more: Møller, From singular chains to Alexander Duality, Ch. 5 §1; Cohen, Bundles, Manifolds, and
Homotopy; Cohen, Bundles, Homotopy, and Manifolds.
Catalogue: ht-def-bockstein-homomorphism. -/
def modBocksteinExtension (m : ℕ) : ShortComplex AddCommGrpCat.{0} where
  X₁ := AddCommGrpCat.of (ZMod m)
  X₂ := AddCommGrpCat.of (ZMod (m ^ 2))
  X₃ := AddCommGrpCat.of (ZMod m)
  f := AddCommGrpCat.ofHom (ZMod.lift m ⟨zmultiplesHom _ (m : ZMod (m ^ 2)), by
    rw [zmultiplesHom_apply, zsmul_eq_mul, Int.cast_natCast, ← Nat.cast_mul, ← sq,
      ZMod.natCast_self]⟩)
  g := AddCommGrpCat.ofHom (ZMod.castHom (dvd_pow_self m two_ne_zero) (ZMod m)).toAddMonoidHom
  zero := by
    ext x
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
    change ZMod.castHom (dvd_pow_self m two_ne_zero) (ZMod m)
      (ZMod.lift m ⟨zmultiplesHom _ (m : ZMod (m ^ 2)), _⟩ (k : ZMod m)) = 0
    rw [ZMod.lift_coe]
    change ZMod.castHom (dvd_pow_self m two_ne_zero) (ZMod m)
      (zmultiplesHom _ (m : ZMod (m ^ 2)) k) = 0
    rw [zmultiplesHom_apply, map_zsmul, map_natCast, ZMod.natCast_self, smul_zero]

end AddCommGrpCat

namespace CategoryTheory.Pretriangulated

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The `n`-th *k-invariant* `k_n : P_{n-1}X → Σ^{n+1}H(π_nX)` of `X`, given the Postnikov sections
`p : X → P_nX` and `p' : X → P_{n-1}X`. It is a morphism `k` such that, for some
`i : ΣⁿH(π_nX) → P_nX` and `j : P_nX → P_{n-1}X` with `j ∘ p = p'`, `π_n(i)` is `π_n(p)` after
the identification `e : π_n(ΣⁿH(π_nX)) ≅ π_nX`, and
`ΣⁿH(π_nX) → P_nX → P_{n-1}X → Σ^{n+1}H(π_nX)` is distinguished (8.6). The target is
`(ΣⁿH(π_nX))⟦1⟧`.
See more: Schwede, Symmetric spectra, §8, unnumbered (triangle (8.6)).
Catalogue: ht-def-k-invariant-2. -/
def IsKInvariant (π : ℤ → C ⥤ AddCommGrpCat.{w}) (H : AddCommGrpCat.{w} ⥤ C) (n : ℤ) {X P P' : C}
    (e : (π n).obj ((H.obj ((π n).obj X))⟦n⟧) ≅ (π n).obj X) (p : X ⟶ P) (p' : X ⟶ P')
    (k : P' ⟶ ((H.obj ((π n).obj X))⟦n⟧)⟦(1 : ℤ)⟧) : Prop :=
  IsPostnikovSection π n p ∧ IsPostnikovSection π (n - 1) p' ∧
    ∃ (i : (H.obj ((π n).obj X))⟦n⟧ ⟶ P) (j : P ⟶ P'), p ≫ j = p' ∧
      (π n).map i = e.hom ≫ (π n).map p ∧ Triangle.mk i j k ∈ distTriang C

/-- The Bockstein morphism `δ : HC → Σ HA` of a sequence `s : A → B → C` of abelian groups, for an
Eilenberg–MacLane functor `H`: a morphism together with the law that
`HA → HB → HC → ΣHA` is distinguished. Lemma 5.27 gives it for an extension.
Original citation: Hatcher, Algebraic Topology, §3.E.
See more: Møller, From singular chains to Alexander Duality, Ch. 5 §1; Cohen, Bundles, Manifolds, and
Homotopy; Cohen, Bundles, Homotopy, and Manifolds.
Catalogue: ht-def-bockstein-homomorphism. -/
structure BocksteinMorphism (H : AddCommGrpCat.{w} ⥤ C) (s : ShortComplex AddCommGrpCat.{w}) where
  /-- The morphism `δ : HC → Σ HA`. -/
  δ : H.obj s.X₃ ⟶ (H.obj s.X₁)⟦(1 : ℤ)⟧
  /-- `HA → HB → HC → ΣHA` is a distinguished triangle. -/
  distinguished : Triangle.mk (H.map s.f) (H.map s.g) δ ∈ distTriang C

/-- The mod-`m` *Bockstein homomorphism* `β : H^n(X; ℤ/m) → H^{n'}(X; ℤ/m)`, `n' = n + 1`, where
`H^n(X; A) = C(X, HA⟦n⟧)`. It is `β(x) = δ⟦n⟧ ∘ x` for the Bockstein morphism `δ` of
`ℤ/m --m--> ℤ/m² → ℤ/m` (Mathlib's sign-free `ShiftedHom.comp`).
Original citation: Hatcher, Algebraic Topology, §3.E.
See more: Møller, From singular chains to Alexander Duality, Ch. 5 §1; Rognes, Spectral Sequences;
Cohen, Bundles, Homotopy, and Manifolds.
Catalogue: ht-def-bockstein-homomorphism. -/
noncomputable def modBockstein {H : AddCommGrpCat.{0} ⥤ C} {m : ℕ}
    (β : BocksteinMorphism H (AddCommGrpCat.modBocksteinExtension m)) {n n' : ℤ} (h : n + 1 = n')
    {X : C} (x : ShiftedHom X (H.obj (AddCommGrpCat.modBocksteinExtension m).X₃) n) :
    ShiftedHom X (H.obj (AddCommGrpCat.modBocksteinExtension m).X₁) n' :=
  x.comp β.δ (by omega)

end CategoryTheory.Pretriangulated
