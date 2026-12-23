import Canon.AlgebraicTopology.Spectrum.ModuleSpectrum.TorResolution

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits

namespace ModuleSpectrum.HomotopyData

variable {RMod : Type u₁} {LMod : Type u₂} {Sp : Type u₃} [Category.{v₁} RMod]
  [Category.{v₂} LMod] [Category.{v₃} Sp] [Preadditive RMod] [Preadditive LMod] [Preadditive Sp]
  [HasShift RMod ℤ] [HasShift LMod ℤ] [HasShift Sp ℤ] [∀ n : ℤ, (shiftFunctor Sp n).Additive]
  (D : HomotopyData RMod LMod Sp)

/-- A left `R`-module `M` is free if it is isomorphic to a coproduct of copies of `R`, the
coproduct taken in `hLMod_R`.
See more: Lurie, Higher Algebra, Definition 7.2.2.1.
Catalogue: ht-def-free-module-3. -/
def IsFree (M : LMod) : Prop :=
  ∃ (ι : Type v₂) (c : Cofan fun _ : ι => D.unitLeft), Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ M)

/-- A free left `R`-module `M` is finitely generated: it is isomorphic to a finite coproduct
`R ⊕ ⋯ ⊕ R` (`n` copies, `n ≥ 0`) of copies of `R`.
See more: Lurie, Higher Algebra, Definition 7.2.2.1.
Catalogue: ht-def-free-module-3. -/
def IsFinitelyGeneratedFree (M : LMod) : Prop :=
  ∃ (n : ℕ) (c : Cofan fun _ : Fin n => D.unitLeft), Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ M)

/-- A left `R`-module `P` is projective: a projective object of `LMod^cn_R`. Read through HA
Proposition 7.2.2.6 (2): `P` is connective (`π_n P = [R[n], P] = 0` for `n < 0`) and
`Ext^1(P, Q) = [P, Q[1]] = 0` for every connective left `R`-module `Q`.
See more: Lurie, Higher Algebra, Definition 7.2.2.4.
Catalogue: ht-def-projective-module-3. -/
def IsProjective (P : LMod) : Prop :=
  (∀ n : ℤ, n < 0 → Subsingleton (D.unitLeft⟦n⟧ ⟶ P)) ∧
    ∀ Q : LMod, (∀ n : ℤ, n < 0 → Subsingleton (D.unitLeft⟦n⟧ ⟶ Q)) →
      Subsingleton (P ⟶ Q⟦(1 : ℤ)⟧)

/-- A dual of the left `R`-module `M`: a right `R`-module `M^∨` with a bijection
`π_0 Map(M, N) ≃ π_0(M^∨ ⊗_R N)`, natural in the left module `N`; that is,
`Ω^∞(M^∨ ⊗_R -)` is the functor corepresented by `M`, read on homotopy categories.
See more: Lurie, Higher Algebra, section 7.2.4, unnumbered (p. 1264, following Proposition 7.2.4.4).
See more: Lurie, Higher Algebra, p. 1264, prose (following Proposition 7.2.4.4).
Catalogue: ht-def-dual-module-2. -/
structure DualModule (M : LMod) where
  /-- The dual `M^∨`, a right `R`-module. -/
  dual : RMod
  /-- `[M, N] ≃ [𝕊, M^∨ ⊗_R N]`. -/
  homEquiv (N : LMod) : (M ⟶ N) ≃ (D.sphere ⟶ (D.tensor.obj dual).obj N)
  /-- The bijection is natural in `N`. -/
  homEquiv_naturality {N N' : LMod} (g : M ⟶ N) (f : N ⟶ N') :
    homEquiv N' (g ≫ f) = homEquiv N g ≫ (D.tensor.obj dual).map f

/-- A left `R`-module `M` has Tor-amplitude `≤ n`: for every discrete right `R`-module `N`
(`π_i N = [R[i], N] = 0` for `i ≠ 0`), `π_i(N ⊗_R M) = 0` for every `i > n`.
See more: Lurie, Higher Algebra, Definition 7.2.4.21.
Catalogue: ht-def-tor-amplitude. -/
def HasTorAmplitudeLE (n : ℤ) (M : LMod) : Prop :=
  ∀ N : RMod, (∀ i : ℤ, i ≠ 0 → Subsingleton (D.unitRight⟦i⟧ ⟶ N)) →
    ∀ i : ℤ, n < i → Subsingleton (D.sphere⟦i⟧ ⟶ (D.tensor.obj N).obj M)

/-- A left `R`-module `M` has finite Tor-amplitude: it has Tor-amplitude `≤ n` for some integer `n`.
See more: Lurie, Higher Algebra, Definition 7.2.4.21.
Catalogue: ht-def-tor-amplitude. -/
def HasFiniteTorAmplitude (M : LMod) : Prop :=
  ∃ n : ℤ, D.HasTorAmplitudeLE n M

end ModuleSpectrum.HomotopyData
