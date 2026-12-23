import Canon.AlgebraicTopology.Spectrum.EInfinityRing.OperadOverL

universe u v w

open CategoryTheory OnePoint

noncomputable section

local notation "𝕊" t:max => OnePoint (EuclideanSpace ℝ (Fin t))

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

namespace Prespectrum

variable {A : IndexingSet U}

/-- The *evaluation* `ev_k : X^K → X` at a point `k` of an unpointed space `K`: `f ↦ f k` at
each level (restriction along `{k} → K`). For `K = S^t`, `k = ∞` it is the augmentation
`E^{S^t} → E` of Rezk §18.1.
See more: Rezk, Notes on the Hopkins–Miller theorem, §18.1, unnumbered.
Catalogue: ht-con-dual-numbers-algebra. -/
def evalCotensor (X : Prespectrum.{u, w} A) {K : Type} [TopologicalSpace K] (k : K) :
    X.cotensor K ⟶ X where
  map V := ⟨fun f : C(K, X.space V) => f k,
    (continuous_eval_const k : Continuous fun f : C(K, X.space V) => f k)⟩
  map_base _ := rfl
  map_structureMap _ _ _ _ := rfl

/-- The *constant maps* `c : X → X^K`, `x ↦ (k ↦ x)` at each level (restriction along `K → *`);
for `K = S^t` it is the unit `E → E^{S^t}` making `E^{S^t}` an algebra over and under `E`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §18.1, unnumbered.
Catalogue: ht-con-dual-numbers-algebra. -/
def constCotensor (X : Prespectrum.{u, w} A) (K : Type) [TopologicalSpace K] :
    X ⟶ X.cotensor K where
  map V := (ContinuousMap.const' : C(X.space V, C(K, X.space V)))
  map_base _ := rfl
  map_structureMap _ _ _ _ := rfl

end Prespectrum

end CoordinateFree

namespace ComplementaryLemmas.OperadMonad

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {C : OperadOverL.{u, w} U} (T : OperadMonad.{u, v, w} C)

/-- The *`C`-algebra `E^{S^t}` over `E`* (`t ≥ 0`), for a `C`-algebra `E`: a `C`-algebra whose
underlying prespectrum is identified with `F(Σ^∞S^t₊, E)`, `(E^{S^t})_V = map(S^t, E_V)`, with
the pointwise structure: every evaluation `ev_s : E^{S^t} → E`, `s ∈ S^t`, is a map of
`C`-algebras, and a map of spectra `g : Y → E^{S^t}` out of a `C`-algebra is a map of
`C`-algebras once every `ev_s ∘ g` is. Its homotopy is the dual numbers `E_*[ε]/ε²`, `|ε| = -t`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §18.1, unnumbered.
Catalogue: ht-con-dual-numbers-algebra. -/
structure SphereCotensor (E : T.toMonad.Algebra) (t : ℕ) where
  /-- The `C`-algebra `E^{S^t}`. -/
  alg : T.toMonad.Algebra
  /-- The identification of the underlying prespectrum with `map(S^t, E_V)`. -/
  iso : alg.A.obj ≅ E.A.obj.cotensor (𝕊 t)
  /-- The evaluation `ev_s : E^{S^t} → E` at `s ∈ S^t`, a map of `C`-algebras. -/
  eval : 𝕊 t → (alg ⟶ E)
  /-- `ev_s` is evaluation at `s` on the underlying prespectra. -/
  eval_f : ∀ s, (eval s).f.hom = iso.hom ≫ E.A.obj.evalCotensor s
  /-- A map of spectra `g : Y → E^{S^t}` is a map of `C`-algebras once every `ev_s ∘ g` is. -/
  lift : ∀ (Y : T.toMonad.Algebra) (g : Y.A ⟶ alg.A),
    (∀ s, ∃ φ : Y ⟶ E, φ.f = g ≫ (eval s).f) → ∃ ψ : Y ⟶ alg, ψ.f = g

namespace SphereCotensor

variable {T} {E : T.toMonad.Algebra} {t : ℕ} (P : T.SphereCotensor E t)

/-- The *augmentation* `E^{S^t} → E`: evaluation at the basepoint `∞ ∈ S^t` (restriction along
`* → S^t`), a map of `C`-algebras, making `E^{S^t}` a `C`-algebra over `E`. Its fibre is
`F(S^t, E) = Σ^{-t}E`, the square-zero summand `E_{*+t}ε`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §18.1, unnumbered.
Catalogue: ht-con-dual-numbers-algebra. -/
def aug : P.alg ⟶ E :=
  P.eval ∞

/-- A *lift* of a map of `C`-algebras `f : Y → E` through the augmentation `E^{S^t} → E`: a map
of `C`-algebras `g : Y → E^{S^t}` with `aug ∘ g = f`. By adjunction these are the based maps
`(S^t, ∞) → (C-alg(Y, E), f)`, whose homotopy classes form `π_t(C-alg(Y, E), f)`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §18.1, unnumbered.
Catalogue: ht-con-dual-numbers-algebra. -/
abbrev Lift {Y : T.toMonad.Algebra} (f : Y ⟶ E) : Type _ :=
  {g : Y ⟶ P.alg // g ≫ P.aug = f}

end SphereCotensor

end ComplementaryLemmas.OperadMonad
