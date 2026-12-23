import Canon.AlgebraicTopology.Spectrum.Symmetric.SimplicialEnrichment
import Canon.AlgebraicTopology.Spectrum.Symmetric.SmashProduct
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

universe u v w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace SSet.SymmetricSpectrum

open Simplicial

/-- The universal bimorphism `i : (X, Y) → X ∧ Y`, typed as a `Bimorphism`.
`(smash X Y, smashι X Y)` is a chosen universal pair, and only the case of symmetric spectra of
simplicial sets is rendered (not spectra of spaces). Not claimed: corepresentability for all
`X, Y`.
See more: Schwede, Symmetric spectra, §5.1(A), eq. (5.2).
Catalogue: ht-def-smash-product-of-symmetric-spectra. -/
noncomputable abbrev smashι (X Y : SymmetricSpectrum.{u}) [(bimorphisms X Y).IsCorepresentable] :
    Bimorphism X Y (smash X Y) :=
  smashBimorphism X Y

/-- The associativity isomorphism `α_{X,Y,Z} : (X ∧ Y) ∧ Z ≅ X ∧ (Y ∧ Z)`: it intertwines the two
trimorphisms `i_{p+q,r} ∘ (i_{p,q} ∧ Z_r)` and `i_{p,q+r} ∘ (X_p ∧ i_{q,r})` out of
`X_p ∧ Y_q ∧ Z_r`.
See more: Schwede, Symmetric spectra, §5.2, First and Second constructions (unnumbered).
Catalogue: ht-con-associativity-isomorphism-symmetric-monoidal-structure. -/
structure SmashAssociator (X Y Z : SymmetricSpectrum.{u}) [(bimorphisms X Y).IsCorepresentable]
    [(bimorphisms (smash X Y) Z).IsCorepresentable] [(bimorphisms Y Z).IsCorepresentable]
    [(bimorphisms X (smash Y Z)).IsCorepresentable] where
  iso : smash (smash X Y) Z ≅ smash X (smash Y Z)
  comm (p q r : ℕ) : (α_ (X.X p) (Y.X q) (Z.X r)).inv ≫ ((smashι X Y).b p q (p + q) rfl ▷ Z.X r) ≫
      (smashι (smash X Y) Z).b (p + q) r (p + q + r) rfl ≫ Hom.app iso.hom (p + q + r) =
    (X.X p ◁ (smashι Y Z).b q r (q + r) rfl) ≫
      (smashι X (smash Y Z)).b p (q + r) (p + q + r) (Nat.add_assoc p q r).symm

/-- The `(p, q)`-component `X_p ∧ Y_q → Y_q ∧ X_p → (Y ∧ X)_{q+p} → (Y ∧ X)_{p+q}` of the symmetry
isomorphism: the twist, then `i_{q,p}`, then the block permutation `χ_{q,p}`.
See more: Schwede, Symmetric spectra, §5.2, First and Second constructions, eq. (5.7)-(5.8).
Catalogue: ht-con-symmetry-isomorphism-braiding-for-the-smash-product. -/
noncomputable def smashTwistComponent (X Y : SymmetricSpectrum.{u})
    [(bimorphisms Y X).IsCorepresentable] (p q k : ℕ) (h : p + q = k) :
    X.X p ⊗ Y.X q ⟶ (smash Y X).X k :=
  lift (snd _ _) (fst _ _) ≫ (smashι Y X).b q p k ((Nat.add_comm q p).trans h) ≫
    ((smash Y X).act k (Equiv.Perm.blockShuffleTo q p k ((Nat.add_comm q p).trans h))).hom

/-- The symmetry isomorphism (braiding) `τ_{X,Y} : X ∧ Y → Y ∧ X`, the map whose restriction along
`i_{p,q}` is `smashTwistComponent`; `τ_{Y,X}` is its inverse. Distinct from the twist of symmetric
sequences (`SymmetricSequence.twist`).
See more: Schwede, Symmetric spectra, §5.2, First and Second constructions, eq. (5.7)-(5.8).
Catalogue: ht-con-symmetry-isomorphism-braiding-for-the-smash-product. -/
structure SmashBraiding (X Y : SymmetricSpectrum.{u}) [(bimorphisms X Y).IsCorepresentable]
    [(bimorphisms Y X).IsCorepresentable] where
  hom : smash X Y ⟶ smash Y X
  comm (p q k : ℕ) (h : p + q = k) :
    (smashι X Y).b p q k h ≫ Hom.app hom k = smashTwistComponent X Y p q k h

/-- The right unit convention `X ∧ S = X`: an isomorphism `X ∧ S ≅ X` under which the universal
bimorphism becomes the iterated structure map, `i_{p,q}(x, s) ↦ σ^q(x, s)` for `s` a non-base
simplex of `S^q` (the basepoint goes to the basepoint since `i` is a bimorphism).
The print's strict `X ∧ S = X` is rendered by this isomorphism, not by an equality: the unit is up
to `iso`, and a statement that uses `X ∧ S = X` must insert `iso.hom`. Not claimed: existence.
See more: Schwede, Symmetric spectra, Construction 5.6, conventions (Right unit)/(Left unit).
Catalogue: ht-con-strict-unit-conventions-for-the-sphere-spectrum-in-the-smash. -/
structure SmashRightUnitor (X : SymmetricSpectrum.{u})
    [(bimorphisms X sphereSpectrum.{u}).IsCorepresentable] where
  iso : smash X sphereSpectrum.{u} ≅ X
  comm (p q : ℕ) (k : SimplexCategoryᵒᵖ) (x : (X.X p).obj k) (v : OpenCube.{u} q k) :
    (Hom.app iso.hom (p + q)).app k (((smashι X sphereSpectrum.{u}).b p q (p + q) rfl).app k
      ⟨x, some v⟩) = iterStructureMap X.σ p k q x v.1

/-- The left unit convention `S ∧ X = X`: an isomorphism `S ∧ X ≅ X` under which the universal
bimorphism becomes `i_{q,p}(s, x) ↦ χ_{p,q} · σ^q(x, s)` (twist `S^q` past `X_p`, apply `σ^q`,
reshuffle by `χ_{p,q}`) for `s` a non-base simplex of `S^q`.
See more: Schwede, Symmetric spectra, Construction 5.6, conventions (Right unit)/(Left unit).
Catalogue: ht-con-strict-unit-conventions-for-the-sphere-spectrum-in-the-smash. -/
structure SmashLeftUnitor (X : SymmetricSpectrum.{u})
    [(bimorphisms sphereSpectrum.{u} X).IsCorepresentable] where
  iso : smash sphereSpectrum.{u} X ≅ X
  comm (p q : ℕ) (k : SimplexCategoryᵒᵖ) (x : (X.X p).obj k) (v : OpenCube.{u} q k) :
    (Hom.app iso.hom (p + q)).app k (((smashι sphereSpectrum.{u} X).b q p (p + q)
      (Nat.add_comm q p)).app k ⟨some v, x⟩) =
      (X.act (p + q) (Equiv.Perm.blockShuffle p q)).hom.app k (iterStructureMap X.σ p k q x v.1)

/-- The function spectrum `Hom_S(X, Y)`: a symmetric spectrum `F` with an evaluation bimorphism
`ev : (F, X) → Y` (a map `F ∧ X → Y`) through which every bimorphism `(Z, X) → Y` factors by a
unique map `Z → F`, so `Sp^Σ(Z, Hom_S(X, Y)) ≅ Bimor((Z, X), Y) ≅ Sp^Σ(Z ∧ X, Y)`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 2.2.9.
See more: Schwede, Symmetric spectra, Example 3.38.
Catalogue: ht-def-function-spectrum-2. -/
structure FunctionSpectrum (X Y : SymmetricSpectrum.{u}) where
  obj : SymmetricSpectrum.{u}
  ev : Bimorphism obj X Y
  lift {Z : SymmetricSpectrum.{u}} : Bimorphism Z X Y → (Z ⟶ obj)
  fac {Z : SymmetricSpectrum.{u}} (b : Bimorphism Z X Y) (p q k : ℕ) (h : p + q = k) :
    (Hom.app (lift b) p ▷ X.X q) ≫ ev.b p q k h = b.b p q k h
  uniq {Z : SymmetricSpectrum.{u}} (b : Bimorphism Z X Y) (f : Z ⟶ obj)
    (hf : ∀ p q k h, (Hom.app f p ▷ X.X q) ≫ ev.b p q k h = b.b p q k h) : f = lift b

/-- The explicit level `Map_{Sp^Σ}(X ∧ FₙS⁰, Y)` of the function spectrum (`S⁰ = Ev₀ S`), to which
`Hom_S(X, Y)ₙ` is naturally isomorphic; `Σₙ` acts through `FₙS⁰ = S ⊗ Σ[n]₊`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Remark 2.2.12.
Catalogue: ht-con-explicit-description-of-the-function-spectrum-via-mapping-sp. -/
noncomputable def functionSpectrumLevel (X Y : SymmetricSpectrum.{u}) (n : ℕ)
    [toSymmetricSequence.{u}.IsRightAdjoint]
    [(bimorphisms X ((free n).obj ((ev 0).obj sphereSpectrum.{u}))).IsCorepresentable] :
    PointedSSet.{u} :=
  mappingSpace (smash X ((free n).obj ((ev 0).obj sphereSpectrum.{u}))) Y

/-- The `(p, q)`-component `X_{n+p} ∧ Y_{m+q} → (X ∧ Y)_{n+p+m+q} → (X ∧ Y)_{n+m+p+q}` of the
interchange `ξ^{n,m} : shⁿX ∧ shᵐY → sh^{n+m}(X ∧ Y)`: `i_{n+p,m+q}`, then the block permutation
`1_n + χ_{p,m} + 1_q`. Levels are named `a = n + p`, `b = m + q`, `k = a + b`.
See more: Schwede, Symmetric spectra, §5.3, eq. (5.15).
Catalogue: ht-con-interchange-morphism-between-shift-and-smash-product. -/
noncomputable def shiftSmashInterchange (X Y : SymmetricSpectrum.{u})
    [(bimorphisms X Y).IsCorepresentable] (n m p q a b k : ℕ) (ha : n + p = a) (hb : m + q = b)
    (hk : a + b = k) : X.X a ⊗ Y.X b ⟶ (smash X Y).X k :=
  (smashι X Y).b a b k hk ≫
    ((smash X Y).act k ((finCongr (by omega : n + (p + m + q) = k)).permCongr
      (Equiv.Perm.blockSum n (p + m + q)
        (1, Equiv.Perm.blockSum (p + m) q (Equiv.Perm.blockShuffle p m, 1))))).hom

/-- The left-bottom path `(S¹ ∧ Xₚ) ∧ Y_q → (sh X)ₚ ∧ Y_q → (sh(X ∧ Y))_{p+q}` of the square
(5.17): `λ_X ∧ Id` (`(x, t) ↦ χ_{p,1} · σ(x, t)`), then `ξ^{1,0}`. The square commutes when this
equals `shiftSmashSquareRight`. The source vertex is the cartesian product `(Xₚ ⊗ Δ[1]) ⊗ Y_q`,
not a quotient, with the circle coordinate to the right of `Xₚ` (the print's `S¹ ∧ Xₚ`).
See more: Schwede, Symmetric spectra, §5.3, eq. (5.17).
Catalogue: ht-con-the-commuting-square-expressing-the-shift-of-a-smash-product. -/
noncomputable def shiftSmashSquareLeft (X Y : SymmetricSpectrum.{u})
    [(bimorphisms X Y).IsCorepresentable] (p q : ℕ) :
    (X.X p ⊗ Δ[1]) ⊗ Y.X q ⟶ (smash X Y).X (p + q + 1) :=
  ((X.σ p ≫ (X.act (p + 1) (Equiv.Perm.blockShuffle p 1)).hom) ▷ Y.X q) ≫
    shiftSmashInterchange X Y 1 0 p q (p + 1) q (p + q + 1) (by omega) (by omega) (by omega)

/-- The top-right path `(S¹ ∧ Xₚ) ∧ Y_q → Xₚ ∧ (S¹ ∧ Y_q) → Xₚ ∧ (sh Y)_q → (sh(X ∧ Y))_{p+q}` of
the square (5.17): the twist, `Id ∧ λ_Y` (`(y, t) ↦ χ_{q,1} · σ(y, t)`), then `ξ^{0,1}`.
The point `((x, t), y)` stands for `(t ∧ x) ∧ y`; the target `(X ∧ Y)_{p+q+1}` is `sh(X ∧ Y)_{p+q}`.
Not claimed: the corners and edges of (5.17) as morphisms of spectra.
See more: Schwede, Symmetric spectra, §5.3, eq. (5.17).
Catalogue: ht-con-the-commuting-square-expressing-the-shift-of-a-smash-product. -/
noncomputable def shiftSmashSquareRight (X Y : SymmetricSpectrum.{u})
    [(bimorphisms X Y).IsCorepresentable] (p q : ℕ) :
    (X.X p ⊗ Δ[1]) ⊗ Y.X q ⟶ (smash X Y).X (p + q + 1) :=
  lift (fst _ _ ≫ fst _ _) (lift (snd _ _) (fst _ _ ≫ snd _ _) ≫ Y.σ q ≫
      (Y.act (q + 1) (Equiv.Perm.blockShuffle q 1)).hom) ≫
    shiftSmashInterchange X Y 0 1 p q p (q + 1) (p + q + 1) (by omega) (by omega) (by omega)

end SSet.SymmetricSpectrum

namespace CategoryTheory.MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The `n`-fold tensor (smash) power `X^(n)`, parenthesised to the right:
`X^(0) = 𝟙`, `X^(1) = X`, `X^(n+2) = X ⊗ X^(n+1)`.
See more: Schwede, Symmetric spectra, Remark 5.12.
Catalogue: ht-con-permutation-action-of-n-on-an-n-fold-tensor-smash-power-in-a. -/
def rightTensorPow (X : C) : ℕ → C
  | 0 => 𝟙_ C
  | 1 => X
  | n + 2 => X ⊗ rightTensorPow X (n + 1)

/-- The action `tᵢ = X^(i) ⊗ τ_{X,X} ⊗ X^(n-2-i)` of the adjacent transposition `(i, i+1)`
(`0`-indexed, `i + 1 < n`) on `X^(n)`, through the associators of the right parenthesisation.
Index `i` is the print's `t_{i+1}`. The bracketing (`rightTensorPow`) is ours: Exercise E.I.19
brackets to the left. With only a braiding this is a braid generator (`β`, not `β⁻¹`).
See more: Schwede, Symmetric spectra, Remark 5.12.
Catalogue: ht-con-permutation-action-of-n-on-an-n-fold-tensor-smash-power-in-a. -/
def rightTensorPowSwap [BraidedCategory C] (X : C) :
    (n i : ℕ) → i + 1 < n → (rightTensorPow X n ⟶ rightTensorPow X n)
  | 0, _, h => absurd h (by omega)
  | 1, _, h => absurd h (by omega)
  | 2, 0, _ => (β_ X X).hom
  | n + 3, 0, _ => (α_ X X (rightTensorPow X (n + 1))).inv ≫ ((β_ X X).hom ▷ _) ≫ (α_ X X _).hom
  | n + 2, i + 1, h => X ◁ rightTensorPowSwap X (n + 1) i (by omega)

/-- The permutation action of `Σn` on `X^(n)` in a symmetric monoidal category: a left action by
automorphisms in which each adjacent transposition `(i, i+1)` acts by `tᵢ` (`rightTensorPowSwap`).
Choices: right-nested `X^(n)`, `X^(0) = 𝟙`; `0`-indexed (index `i` is the print's `t_{i+1}`); a
left action (`Aut`'s `f * g` is `g ≫ f`). Not claimed: existence for `n ≥ 2` (proved here only for
`n ≤ 1`; uniqueness is proved for every `n`).
See more: Schwede, Symmetric spectra, Remark 5.12.
Catalogue: ht-con-permutation-action-of-n-on-an-n-fold-tensor-smash-power-in-a. -/
structure TensorPowPermAction [SymmetricCategory C] (X : C) (n : ℕ) where
  act : Equiv.Perm (Fin n) →* Aut (rightTensorPow X n)
  act_swap (i : ℕ) (h : i + 1 < n) :
    (act (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, h⟩)).hom = rightTensorPowSwap X n i h

end CategoryTheory.MonoidalCategory
