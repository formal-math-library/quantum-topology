import Canon.AlgebraicGeometry.Perfectoid.VSheaf.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Diagonal

universe u v w

open CategoryTheory Opposite Limits Topology

namespace AlgebraicGeometry.Perfectoid.PerfdData

variable {C : Type u} [Category.{v} C] (P : PerfdData.{u, v, w} C)

/-- A map `f : G → F` is quasicompact: for every quasicompact perfectoid space `X` with a map
`X → F`, the fibre product `G ×_F X` is quasicompact.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 17.4.2.
Catalogue: nt-def-closed-immersion. -/
def IsQuasiCompactMap {G F : Cᵒᵖ ⥤ Type v} (f : G ⟶ F) : Prop :=
  ∀ (X : C) (s : yoneda.obj X ⟶ F), P.IsQuasiCompact (yoneda.obj X) →
    P.IsQuasiCompact (pullback f s)

/-- A map `f : G → F` is quasiseparated: its diagonal `G → G ×_F G` is quasicompact.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 17.4.7.
Catalogue: nt-def-partially-proper-morphism-2. -/
def IsQuasiSeparatedMap {G F : Cᵒᵖ ⥤ Type v} (f : G ⟶ F) : Prop :=
  P.IsQuasiCompactMap (pullback.diagonal f)

/-- For presentations `y : h_Y ↠ G` and `x : h_X ↠ F`, the map `φ : |G| → |F|` is the map `|f|`
induced by `f : G → F`: whenever `a : W → Y` and `b : W → X` satisfy `f ∘ y ∘ a = x ∘ b`, `φ`
sends the image of `|a|(w)` to the image of `|b|(w)`, for every point `w ∈ |W|`.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 17.4.2.
Catalogue: nt-def-closed-immersion. -/
def IsUnderlyingMap {G F : Cᵒᵖ ⥤ Type v} (f : G ⟶ F) {Y X : C} (y : yoneda.obj Y ⟶ G)
    (x : yoneda.obj X ⟶ F) (φ : P.UnderlyingSpace y → P.UnderlyingSpace x) : Prop :=
  ∀ (W : C) (w : P.space.obj W) (a : W ⟶ Y) (b : W ⟶ X), (y ≫ f).app (op W) a = x.app (op W) b →
    φ (Quot.mk _ (P.space.map a w)) = Quot.mk _ (P.space.map b w)

/-- A map `f : G → F` of small v-sheaves is a closed immersion: it is quasicompact, injective,
and `|f| : |G| → |F|` is a closed embedding of topological spaces (computed through some
presentations of `G` and `F`).
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 17.4.2.
Catalogue: nt-def-closed-immersion. -/
structure IsClosedImmersion {G F : Cᵒᵖ ⥤ Type v} (f : G ⟶ F) : Prop where
  /-- `f` is quasicompact. -/
  quasiCompact : P.IsQuasiCompactMap f
  /-- `f` is injective: `G(T) → F(T)` is injective for every perfectoid `T`. -/
  injective : ∀ T : Cᵒᵖ, Function.Injective (f.app T)
  /-- `|f| : |G| → |F|` is a closed embedding. -/
  isClosedEmbedding : ∃ (Y : C) (y : yoneda.obj Y ⟶ G) (X : C) (x : yoneda.obj X ⟶ F),
    Presheaf.IsLocallySurjective P.vTopology y ∧ Presheaf.IsLocallySurjective P.vTopology x ∧
    ∃ φ : P.UnderlyingSpace y → P.UnderlyingSpace x, P.IsUnderlyingMap f y x φ ∧
      IsClosedEmbedding φ

/-- A map `f : G → F` of small v-sheaves is separated: its diagonal `Δ_f : G → G ×_F G` is a
closed immersion.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 17.4.3.
Catalogue: nt-def-separated-morphism. -/
def IsSeparated {G F : Cᵒᵖ ⥤ Type v} (f : G ⟶ F) : Prop :=
  P.IsClosedImmersion (pullback.diagonal f)

/-- A map `f : G → F` of small v-sheaves is universally closed: for every small v-sheaf `F'`
with a map `g : F' → F` (presented by `x : h_X ↠ F'`), the base change `|G ×_F F'| → |F'|` is a
closed map.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 17.4.5.
Catalogue: nt-def-proper-morphism-2. -/
def IsUniversallyClosed {G F : Cᵒᵖ ⥤ Type v} (f : G ⟶ F) : Prop :=
  ∀ (F' : Cᵒᵖ ⥤ Type v) (g : F' ⟶ F), Presheaf.IsSheaf P.vTopology F' →
    ∀ (X : C) (x : yoneda.obj X ⟶ F'), Presheaf.IsLocallySurjective P.vTopology x →
      ∃ (Y : C) (y : yoneda.obj Y ⟶ pullback f g), Presheaf.IsLocallySurjective P.vTopology y ∧
        ∃ φ : P.UnderlyingSpace y → P.UnderlyingSpace x,
          P.IsUnderlyingMap (pullback.snd f g) y x φ ∧ IsClosedMap φ

/-- A map `f : G → F` of small v-sheaves is proper: it is quasicompact, separated and universally
closed.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 17.4.5.
Catalogue: nt-def-proper-morphism-2. -/
structure IsProper {G F : Cᵒᵖ ⥤ Type v} (f : G ⟶ F) : Prop where
  /-- `f` is quasicompact. -/
  quasiCompact : P.IsQuasiCompactMap f
  /-- `f` is separated. -/
  separated : P.IsSeparated f
  /-- `f` is universally closed. -/
  universallyClosed : P.IsUniversallyClosed f

/-- For every affinoid perfectoid space `X = Spa(R, R⁺)`, the map `X° = Spa(R, R°) → X`: `X°` is
affinoid, `𝒪(X) → 𝒪(X°)` is an isomorphism (the same `R`), `|X°| → |X|` is an embedding, and `X°`
is the least affinoid over `X` with global sections `R` (`minimal`), which determines `X° → X` up to
isomorphism over `X` in `Perf`. `PerfdData` records no topology on `𝒪(X)`, so `R°` cannot be
formed and the map is data.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 17.4.7.
Catalogue: nt-def-partially-proper-morphism-2. -/
structure PowerBoundedLocus where
  /-- The affinoid perfectoid space `X° = Spa(R, R°)`. -/
  obj : C → C
  /-- The map `Spa(R, R°) → Spa(R, R⁺)`. -/
  ι : ∀ X : C, obj X ⟶ X
  /-- `Spa(R, R°)` is affinoid when `Spa(R, R⁺)` is. -/
  isAffinoid {X : C} : P.IsAffinoid X → P.IsAffinoid (obj X)
  /-- `𝒪(X) → 𝒪(X°)` is an isomorphism: both have global sections `R`. -/
  isIso_ring (X : C) : IsIso (P.ring.map (ι X).op)
  /-- `|Spa(R, R°)| → |Spa(R, R⁺)|` is the inclusion of a subspace. -/
  isEmbedding (X : C) : IsEmbedding (P.space.map (ι X))
  /-- Minimality: for affinoid `X = Spa(R, R⁺)`, every map `g : Y → X` from an affinoid `Y` with
  `𝒪(X) → 𝒪(Y)` an isomorphism is passed through by `Spa(R, R°) → X`. In `Perf` such a `Y` is
  `Spa(R, S⁺)` with `R⁺ ⊆ S⁺ ⊆ R°` (a continuous bijection of complete Tate rings is open, by the
  open mapping theorem, so `S° = R°`, and `S⁺ ⊆ S°`), and `Spa(R, R°) ⊆ Spa(R, S⁺)`. This excludes
  the identity family `X° = X` whenever `R⁺ ≠ R°`.
  See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 17.4.7 (`X°`),
  with the open mapping theorem for complete Tate rings. -/
  minimal {X Y : C} (g : Y ⟶ X) : P.IsAffinoid X → P.IsAffinoid Y →
    IsIso (P.ring.map g.op) → ∃ h : obj X ⟶ Y, h ≫ g = ι X

namespace PowerBoundedLocus

variable {P} (L : P.PowerBoundedLocus)

/-- A map `f : G → F` of small v-sheaves is partially proper: `f` is quasiseparated and, for
every affinoid perfectoid `X = Spa(R, R⁺)`, every `a : Spa(R, R°) → G` and `b : Spa(R, R⁺) → F`
with `f ∘ a = b ∘ ι` have a unique lift `c : Spa(R, R⁺) → G` with `c ∘ ι = a` and `f ∘ c = b`.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 17.4.7.
Catalogue: nt-def-partially-proper-morphism-2. -/
structure IsPartiallyProper {G F : Cᵒᵖ ⥤ Type v} (f : G ⟶ F) : Prop where
  /-- `f` is quasiseparated. -/
  quasiSeparated : P.IsQuasiSeparatedMap f
  /-- The unique lifting property along `Spa(R, R°) → Spa(R, R⁺)`. -/
  existsUnique_lift : ∀ X : C, P.IsAffinoid X → ∀ (a : G.obj (op (L.obj X))) (b : F.obj (op X)),
    f.app _ a = F.map (L.ι X).op b →
      ∃! c : G.obj (op X), G.map (L.ι X).op c = a ∧ f.app _ c = b

end PowerBoundedLocus

end AlgebraicGeometry.Perfectoid.PerfdData
