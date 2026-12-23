import Canon.AlgebraicTopology.Spectrum.Symmetric.Enriched.Basic
import Canon.AlgebraicTopology.Spectrum.Symmetric.SmashProduct

universe v u

open CategoryTheory Limits MonoidalCategory Simplicial

namespace Equiv.Perm

/-- A permutation `γ ∈ Σ_{m+n}` is an `(m, n)`-shuffle when its restrictions to `{0, …, m-1}` and to
`{m, …, m+n-1}` are both monotone (the shuffles are right coset representatives of `Σₘ × Σₙ`).
See more: Schwede, Symmetric spectra, Example 3.27, unnumbered (before eq. (3.30)).
Catalogue: ht-con-shuffle-indexed-sequential-subspectra-of-a-twisted-smash-pro. -/
def IsShuffle (m n : ℕ) (γ : Perm (Fin (m + n))) : Prop :=
  StrictMono (fun i : Fin m => γ (Fin.castAdd n i)) ∧
    StrictMono (fun j : Fin n => γ (Fin.natAdd m j))

end Equiv.Perm

namespace CategoryTheory.SimplicialCategory.SymmetricSpectrum

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [HasZeroMorphisms C]

/-- A bimorphism `b : (X, A) → Z` (`X, Z ∈ SpC`, `A ∈ Sp_sS`): `Σₚ × Σ_q`-equivariant based
`b_{p,q} : Xₚ ∧ A_q → Z_{p+q}` (indexed by `k = p + q`, read as `A_q ⟶ C(Xₚ, Z_k)` sending the
basepoint to `0`) satisfying the bilinearity diagram (1.6):
`b_{p,q+1} ∘ (X ∧ σ) = σ ∘ (b_{p,q} ∧ S¹)` and
`σ ∘ (b_{p,q} ∧ S¹) = (1 × χ_{1,q}) ∘ b_{p+1,q} ∘ (σ ∧ A) ∘ (X ∧ twist)`.
See more: Schwede, Symmetric spectra, §1, unnumbered (before Example 1.8, equation 1.6).
Catalogue: ht-def-bimorphism-3. -/
structure Bimorphism (X : SymmetricSpectrum C) (A : SSet.SymmetricSpectrum.{v})
    (Z : SymmetricSpectrum C) where
  b : ∀ p q k, p + q = k → (A.X q ⟶ (X.X p ⟶[SSet.{v}] Z.X k))
  base : ∀ p q k h, A.base q ≫ b p q k h = eHomEquiv SSet.{v} 0
  equivariant : ∀ p q k (h : p + q = k) γ τ j (a : (A.X q).obj j),
    (toLevel C j).map (X.act p γ).hom ≫
        levelHom (C := C) ((b p q k h).app j ((A.act q τ).hom.app j a)) =
      levelHom (C := C) ((b p q k h).app j a) ≫
        (toLevel C j).map (Z.act k ((finCongr h).permCongr (Equiv.Perm.blockSum p q (γ, τ)))).hom
  σ_right : ∀ p q j (a : (A.X q).obj j) (t : (Δ[1] : SSet.{v}).obj j),
    levelHom (C := C) ((b p (q + 1) (p + q + 1) rfl).app j ((A.σ q).app j ⟨a, t⟩)) =
      levelHom (C := C) ((b p q (p + q) rfl).app j a) ≫ levelHom (C := C) ((Z.σ (p + q)).app j t)
  σ_left : ∀ p q j (a : (A.X q).obj j) (t : (Δ[1] : SSet.{v}).obj j),
    levelHom (C := C) ((b p q (p + q) rfl).app j a) ≫ levelHom (C := C) ((Z.σ (p + q)).app j t) =
      levelHom (C := C) ((X.σ p).app j t) ≫
        levelHom (C := C) ((b (p + 1) q (p + q + 1) (Nat.add_right_comm p 1 q)).app j a) ≫
          (toLevel C j).map (Z.act (p + q + 1) (Equiv.Perm.blockSum p (q + 1)
            (1, Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q)))).hom

/-- A smash product of `X ∈ SpC` and `A ∈ Sp_sS`: a pair `(X ∧ A, i)` of a spectrum in `C` and a
universal bimorphism `i : (X, A) → X ∧ A`, i.e. `SpC(X ∧ A, Z) → Bimor((X, A), Z)`, `f ↦ fi`, is
bijective for every `Z` (every bimorphism factors through `i` by exactly one morphism).
See more: Schwede, Symmetric spectra, §1, unnumbered (equation 1.7, with explicit coequalizer
construction).
Catalogue: ht-def-smash-product-of-spectra-3. -/
structure SmashProduct (X : SymmetricSpectrum C) (A : SSet.SymmetricSpectrum.{v}) where
  pt : SymmetricSpectrum C
  ι : Bimorphism X A pt
  universal : ∀ (Z : SymmetricSpectrum C) (β : Bimorphism X A Z), ∃! f : pt ⟶ Z,
    ∀ p q k h j (a : (A.X q).obj j), levelHom (C := C) ((ι.b p q k h).app j a) ≫
      (toLevel C j).map (Hom.app f k) = levelHom (C := C) ((β.b p q k h).app j a)

/-- The data of a morphism `L ⊳ₘ A → Z` out of the left twisted smash product of a `Σₘ`-object `L`
of `C` and `A ∈ Sp_sS`: `Σₘ × Σₙ`-equivariant based `fₙ : L ∧ Aₙ → Z_{m+n}` (read as
`Aₙ ⟶ C(L, Z_{m+n})`, basepoint to `0`) with `f_{n+1} ∘ (L ∧ σ) = σ ∘ (fₙ ∧ S¹)`: the restrictions
to the generating summands `L ∧ Aₙ` of `(L ⊳ₘ A)_{m+n} = Σ⁺_{m+n} ∧_{Σₘ×Σₙ} L ∧ Aₙ`.
See more: Schwede, Symmetric spectra, Example 1.5.
Catalogue: ht-con-twisted-smash-product. -/
structure LeftTwistedPairing (m : ℕ) (L : Action C (Equiv.Perm (Fin m)))
    (A : SSet.SymmetricSpectrum.{v}) (Z : SymmetricSpectrum C) where
  f : ∀ n, A.X n ⟶ (L.V ⟶[SSet.{v}] Z.X (m + n))
  base : ∀ n, A.base n ≫ f n = eHomEquiv SSet.{v} 0
  equivariant : ∀ n γ τ j (a : (A.X n).obj j),
    (toLevel C j).map (L.ρ γ) ≫ levelHom (C := C) ((f n).app j ((A.act n τ).hom.app j a)) =
      levelHom (C := C) ((f n).app j a) ≫
        (toLevel C j).map (Z.act (m + n) (Equiv.Perm.blockSum m n (γ, τ))).hom
  σ : ∀ n j (a : (A.X n).obj j) (t : (Δ[1] : SSet.{v}).obj j),
    levelHom (C := C) ((f (n + 1)).app j ((A.σ n).app j ⟨a, t⟩)) =
      levelHom (C := C) ((f n).app j a) ≫ levelHom (C := C) ((Z.σ (m + n)).app j t)

/-- The left twisted smash product `L ⊳ₘ A ∈ SpC` of a `Σₘ`-object `L` of `C` and `A ∈ Sp_sS`
(trivial below level `m`, `(L ⊳ₘ A)_{m+n} = Σ⁺_{m+n} ∧_{Σₘ×Σₙ} L ∧ Aₙ`, structure maps induced by
`L ∧ σ`), given with its universal pairing: maps `L ⊳ₘ A → Z` are exactly the pairings into `Z`.
For `C` the based simplicial sets this is Schwede's `L ⊳ₘ X` of Example 3.27.
See more: Schwede, Symmetric spectra, Example 1.5.
Catalogue: ht-con-twisted-smash-product. -/
structure LeftTwistedSmash (m : ℕ) (L : Action C (Equiv.Perm (Fin m)))
    (A : SSet.SymmetricSpectrum.{v}) where
  pt : SymmetricSpectrum C
  ι : LeftTwistedPairing m L A pt
  universal : ∀ (Z : SymmetricSpectrum C) (β : LeftTwistedPairing m L A Z), ∃! g : pt ⟶ Z,
    ∀ n j (a : (A.X n).obj j), levelHom (C := C) ((ι.f n).app j a) ≫
      (toLevel C j).map (Hom.app g (m + n)) = levelHom (C := C) ((β.f n).app j a)

/-- The data of a morphism `X ⊲ₘ L → Z` out of the right twisted smash product of `X ∈ SpC` and a
based `Σₘ`-simplicial set `L`: `Σₙ × Σₘ`-equivariant based `fₙ : Xₙ ∧ L → Z_{n+m}` (indexed by
`k = n + m`, read as `L ⟶ C(Xₙ, Z_k)`) with `σ ∘ (fₙ ∧ S¹) = (1 × χ_{1,m}) ∘ f_{n+1} ∘ (σ ∧ L) ∘
(X ∧ twist)`, the structure map of `X ⊲ₘ L` moving `S¹` past `L`.
See more: Schwede, Symmetric spectra, Example 1.5.
Catalogue: ht-con-twisted-smash-product. -/
structure RightTwistedPairing (m : ℕ) (X : SymmetricSpectrum C)
    (L : Action PointedSSet.{v} (Equiv.Perm (Fin m))) (Z : SymmetricSpectrum C) where
  f : ∀ n k, n + m = k → (L.V.right ⟶ (X.X n ⟶[SSet.{v}] Z.X k))
  base : ∀ n k h, L.V.hom ≫ f n k h = eHomEquiv SSet.{v} 0
  equivariant : ∀ n k (h : n + m = k) γ τ j (l : L.V.right.obj j),
    (toLevel C j).map (X.act n γ).hom ≫
        levelHom (C := C) ((f n k h).app j ((CommaMorphism.right (L.ρ τ)).app j l)) =
      levelHom (C := C) ((f n k h).app j l) ≫
        (toLevel C j).map (Z.act k ((finCongr h).permCongr (Equiv.Perm.blockSum n m (γ, τ)))).hom
  σ : ∀ n j (l : L.V.right.obj j) (t : (Δ[1] : SSet.{v}).obj j),
    levelHom (C := C) ((f n (n + m) rfl).app j l) ≫ levelHom (C := C) ((Z.σ (n + m)).app j t) =
      levelHom (C := C) ((X.σ n).app j t) ≫
        levelHom (C := C) ((f (n + 1) (n + m + 1) (Nat.add_right_comm n 1 m)).app j l) ≫
          (toLevel C j).map (Z.act (n + m + 1) (Equiv.Perm.blockSum n (m + 1)
            (1, Equiv.Perm.blockShuffleTo 1 m (m + 1) (Nat.add_comm 1 m)))).hom

/-- The right twisted smash product `X ⊲ₘ L ∈ SpC` of `X ∈ SpC` and a based `Σₘ`-simplicial set `L`
(trivial below level `m`, `(X ⊲ₘ L)_{n+m} = Σ⁺_{n+m} ∧_{Σₙ×Σₘ} Xₙ ∧ L`), given with its universal
pairing; `X ⊲₁ S⁰` is the induction `⊳X`, left adjoint to `sh`.
See more: Schwede, Symmetric spectra, Example 1.5.
Catalogue: ht-con-twisted-smash-product. -/
structure RightTwistedSmash (m : ℕ) (X : SymmetricSpectrum C)
    (L : Action PointedSSet.{v} (Equiv.Perm (Fin m))) where
  pt : SymmetricSpectrum C
  ι : RightTwistedPairing m X L pt
  universal : ∀ (Z : SymmetricSpectrum C) (β : RightTwistedPairing m X L Z), ∃! g : pt ⟶ Z,
    ∀ n k h j (l : L.V.right.obj j), levelHom (C := C) ((ι.f n k h).app j l) ≫
      (toLevel C j).map (Hom.app g k) = levelHom (C := C) ((β.f n k h).app j l)

/-- The level-`(m + n)` inclusion of the shuffle-indexed sequential subspectrum `L ⊳ₘᶠ A ⊆ L ⊳ₘ A`
of an order-preserving injection `f : m → ω` (`f ∈ Oₘ`, `ω = ℕ` counted from `0`): the maps
`L ∧ Aₙ → χ(f)·(Σₘ×Σₙ)⁺ ∧_{Σₘ×Σₙ} (L ∧ Aₙ) ⊆ (L ⊳ₘ A)_{m+n}`, i.e. the universal pairing followed by
the action of an `(m, n)`-shuffle `χ(f)` agreeing with `f` on `m`. There is exactly one such shuffle
when `Im f ⊆ m + n` and none otherwise, where the level is the point (the empty set of inclusions).
See more: Schwede, Symmetric spectra, Example 3.27, unnumbered (before eq. (3.30)).
Catalogue: ht-con-shuffle-indexed-sequential-subspectra-of-a-twisted-smash-pro. -/
def shuffleSummand {m : ℕ} {L : Action C (Equiv.Perm (Fin m))} {A : SSet.SymmetricSpectrum.{v}}
    (P : LeftTwistedSmash m L A) (f : Fin m ↪o ℕ) (n : ℕ) :
    Set (A.X n ⟶ (L.V ⟶[SSet.{v}] P.pt.X (m + n))) :=
  {i | ∃ γ : Equiv.Perm (Fin (m + n)), γ.IsShuffle m n ∧ (∀ r, (γ (Fin.castAdd n r) : ℕ) = f r) ∧
    i = P.ι.f n ≫ eHomWhiskerLeft SSet.{v} L.V (P.pt.act (m + n) γ).hom}

end CategoryTheory.SimplicialCategory.SymmetricSpectrum
