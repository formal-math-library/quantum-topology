import Canon.Topology.VectorBundle.Complex

universe u

open CategoryTheory Opposite Bundle TopPair

/-- The product `X × (Y, A) = (X × Y, X × A)` of a space with a pair, `X × A` embedded by
`id × (A ↪ Y)`.
See more: May, A concise course in algebraic topology, Ch. 24 §3, unnumbered, prose (p. 210).
Catalogue: ht-con-k-x-module-product-on-k-t-via-the-thom-diagonal. -/
abbrev TopPair.prodLeft (X : TopCat.{u}) (P : TopPair.{u}) : TopPair.{u} :=
  TopPair.of (A := TopCat.of (X × P.snd)) (X := TopCat.of (X × P.fst))
    (TopCat.ofHom ((ContinuousMap.id X).prodMap P.map.hom))
    (Topology.IsEmbedding.id.prodMap P.isEmbedding_map)

/-- The projection `X × (Y, A) → (Y, A)` onto the pair.
See more: May, A concise course in algebraic topology, Ch. 24 §3, unnumbered, prose (p. 210).
Catalogue: ht-con-k-x-module-product-on-k-t-via-the-thom-diagonal. -/
def TopPair.prodLeftSnd (X : TopCat.{u}) (P : TopPair.{u}) : TopPair.prodLeft X P ⟶ P :=
  TopPair.ofHom (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩) (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩)
    (by ext; rfl)

/-- A *relative external product* on a multiplicative cohomology theory `T`: biadditive maps
`Aᵏ(X) × Aⁿ(Y, B) → Aᵐ(X × Y, X × B)`, `k + n = m`, natural in maps of pairs, unital
(`1 × y = pr₂* y`), associative (`(Δ_X × id)*(x × (x' × y)) = (x · x') × y`) and compatible with
the absolute product (`(x × y)|X×Y = pr₁*x · pr₂*(y|Y)`). For complex K-theory of compact spaces
it is the external tensor product of bundles.
See more: May, A concise course in algebraic topology, Ch. 24 §3, unnumbered, prose (p. 210).
Catalogue: ht-con-k-x-module-product-on-k-t-via-the-thom-diagonal. -/
structure MultiplicativeCohomologyTheory.RelCross (T : MultiplicativeCohomologyTheory.{u}) where
  /-- The external product `Aᵏ(X) × Aⁿ(Y, B) → Aᵐ(X × Y, X × B)`. -/
  cross (X : TopCat.{u}) (P : TopPair.{u}) {k n m : ℤ} (h : k + n = m) :
    (incl.op ⋙ T.A k).obj (op X) →+ (T.A n).obj (op P) →+ (T.A m).obj (op (prodLeft X P))
  /-- Naturality in the pair: `(id × g)*(x × y) = x × g*y`. -/
  map_cross (X : TopCat.{u}) {P Q : TopPair.{u}} (g : P ⟶ Q) {k n m : ℤ} (h : k + n = m) (x y) :
    ((T.A m).map (TopPair.ofHom (TopCat.ofHom ((ContinuousMap.id X).prodMap (Hom.fst g).hom))
        (TopCat.ofHom ((ContinuousMap.id X).prodMap (Hom.snd g).hom)) (by
          ext z
          exact Prod.ext rfl (Hom.w_apply g z.2)) : prodLeft X P ⟶ prodLeft X Q).op).hom
        (cross X Q h x y) = cross X P h x (((T.A n).map g.op).hom y)
  /-- `1 × y = pr₂* y`. -/
  one_cross (X : TopCat.{u}) (P : TopPair.{u}) {n : ℤ} (h : 0 + n = n) (y : (T.A n).obj (op P)) :
    cross X P h (T.one X) y = ((T.A n).map (prodLeftSnd X P).op).hom y
  /-- `(Δ_X × id)*(x × (x' × y)) = (x · x') × y`, pulled back along
  `X × (Y, B) → X × (X × (Y, B))`, `(z, w) ↦ (z, (z, w))`. -/
  mul_cross (X : TopCat.{u}) (P : TopPair.{u}) {k k' n kk' k'n m : ℤ} (h₁ : k + k' = kk')
      (h₂ : kk' + n = m) (h₃ : k' + n = k'n) (h₄ : k + k'n = m) (x x' y) :
    ((T.A m).map (TopPair.ofHom
        (TopCat.ofHom ⟨fun p => (p.1, p), continuous_fst.prodMk continuous_id⟩)
        (TopCat.ofHom ⟨fun p => (p.1, p), continuous_fst.prodMk continuous_id⟩) (by ext; rfl) :
          prodLeft X P ⟶ prodLeft X (prodLeft X P)).op).hom
        (cross X (prodLeft X P) h₄ x (cross X P h₃ x' y)) =
      cross X P h₂ (T.mul X h₁ x x') y
  /-- `(x × y)|X×Y = pr₁* x · pr₂*(y|Y)`, restriction along `(X × Y, ∅) → (X × Y, X × B)`. -/
  cross_restrict (X : TopCat.{u}) (P : TopPair.{u}) {k n m : ℤ} (h : k + n = m) (x y) :
    ((T.A m).map (TopPair.j (prodLeft X P)).op).hom (cross X P h x y) =
      T.mul (prodLeft X P).fst h
        (((incl.op ⋙ T.A k).map (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩ :
          (prodLeft X P).fst ⟶ X).op).hom x)
        (((incl.op ⋙ T.A n).map (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩ :
          (prodLeft X P).fst ⟶ P.fst).op).hom (((T.A n).map (TopPair.j P).op).hom y))

namespace Bundle

variable {B : Type u} [TopologicalSpace B] (F : Type u) [NormedAddCommGroup F] (E : B → Type u)
  [∀ b, AddCommMonoid (E b)] [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E]

/-- The *Thom diagonal* of pairs `Δ : (E, E₀) → X × (E, E₀)`, `e ↦ (π e, e)`. On Thom spaces it
induces `Bundle.thomDiagonal : Tξ → X₊ ∧ Tξ` of `Canon.AlgebraicTopology.ThomSpace.Basic` (the map
of bundles `E → X × E` covering the diagonal, with `K̃(X₊ ∧ Tξ) ≅ K⁰(X × (E, E₀))`). It needs only
a fibre bundle with a zero in each fibre.
See more: May, A concise course in algebraic topology, Ch. 24 §3, unnumbered, prose (p. 210).
Catalogue: ht-con-k-x-module-product-on-k-t-via-the-thom-diagonal. -/
def thomDiagonalPair : thomPair F E ⟶ prodLeft (TopCat.of B) (thomPair F E) :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun e => (e.proj, e), (FiberBundle.continuous_proj F E).prodMk continuous_id⟩)
    (TopCat.ofHom ⟨fun a => (a.1.proj, a),
      ((FiberBundle.continuous_proj F E).comp continuous_subtype_val).prodMk continuous_id⟩)
    (by ext; rfl)

/-- The *`K(X)`-module product on `K̃(Tξ)`*: `x · y = Δ*(x × y)` for `x ∈ Kᵏ(X)` and
`y ∈ Kⁿ(E, E₀) = K̃ⁿ(Tξ)`, the external product followed by the Thom diagonal. The source's product
is the case `k = n = m = 0`. It makes `K̃(Tξ)` a `K(X)`-module: `1 · y = y` by `one_cross`, and
`(x · x') · y = x · (x' · y)` by `mul_cross` and `map_cross`.
See more: May, A concise course in algebraic topology, Ch. 24 §3, unnumbered, prose (p. 210).
Catalogue: ht-con-k-x-module-product-on-k-t-via-the-thom-diagonal. -/
noncomputable def thomSMul {T : MultiplicativeCohomologyTheory.{u}} (R : T.RelCross) {k n m : ℤ}
    (h : k + n = m) : (incl.op ⋙ T.A k).obj (op (TopCat.of B)) →+
      (T.A n).obj (op (thomPair F E)) →+ (T.A m).obj (op (thomPair F E)) :=
  (R.cross (TopCat.of B) (thomPair F E) h).compr₂ ((T.A m).map (thomDiagonalPair F E).op).hom

end Bundle
