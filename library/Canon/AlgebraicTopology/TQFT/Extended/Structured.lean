import Canon.Geometry.Manifold.Bordism.TwoDimensionalComparison
import Canon.AlgebraicTopology.TQFT.Extended.Basic

open CategoryTheory
open MonoidalCategory Functor.LaxMonoidal
open ClosedOrientedManifold Set Topology

noncomputable section

universe u v w

/-- A 1-dimensional oriented TFT with values in the symmetric monoidal category `D`: a monoidal
functor `Z : (Bord₁^or, ⊔, ∅) ⥤ D` (closed oriented 0-manifolds, classes of oriented 1-bordisms)
which is symmetric: `Z` of a twist cobordism `Y ⊔ Y' → Y' ⊔ Y` is the braiding of `D`.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §8, prose.
Catalogue: qt-def-topological-quantum-field-theory-1-dimensional. -/
structure OneDimensionalTFT
    {B : OrientedBordismCategory.{u} 0}
    (U : DisjointUnionMonoidal B) (E : Type w)
    [Category.{v} E] [MonoidalCategory E]
    [SymmetricCategory E] where
  /-- The functor `Z`. -/
  toFunctor : U.Cob ⥤ E
  /-- The monoidal structure of `Z`. -/
  [monoidal : toFunctor.Monoidal]
  map_twist : ∀ (P Q : U.Cob)
    (t : Cobordism (P ⊗ Q : U.Cob) (Q ⊗ P : U.Cob)), U.IsTwist t →
      μ toFunctor P Q ≫ toFunctor.map t.toClass =
        (β_ (toFunctor.obj P) (toFunctor.obj Q)).hom ≫ μ toFunctor Q P

attribute [instance]
  OneDimensionalTFT.monoidal

namespace ClosedOrientedManifold

open Manifold
open scoped ContDiff

local notation "𝓑" d:max =>
  ModelWithCorners.prod (𝓡 d) (𝓡∂ 1)
local notation "𝓠" d:max =>
  modelWithCornersEuclideanQuadrant d

variable {n : ℕ}
variable {Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} n}

/-- The maps `inM : M → P` and `inN : N → P` exhibit `P` as the composite of `M : Y₀ → Y₁` and
`N : Y₁ → Y₂`. The conditions are those that `Cobordism.IsGluing` imposes on a pair of maps, so
`IsGluing` says that some pair satisfies `IsGluingAlong`. The pair is kept as data here, since the
horizontal gluing of bordisms with corners depends on which one is chosen.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §I.1, unnumbered.
See more: Schommer-Pries, The classification of two-dimensional extended TFTs (thesis), §3.1.2.
Catalogue: qt-def-extended-topological-field-theory. -/
def Cobordism.IsGluingAlong
    (M : Cobordism Y₀ Y₁) (N : Cobordism Y₁ Y₂)
    (P : Cobordism Y₀ Y₂) (inM : M.W → P.W)
    (inN : N.W → P.W) : Prop :=
  ContMDiff (𝓑 n) (𝓑 n) ∞ inM ∧
  IsClosedEmbedding inM ∧
  (∀ q, Function.Injective (mfderiv (𝓑 n) (𝓑 n) inM q)) ∧
  ContMDiff (𝓑 n) (𝓑 n) ∞ inN ∧
  IsClosedEmbedding inN ∧
  (∀ q, Function.Injective (mfderiv (𝓑 n) (𝓑 n) inN q)) ∧
  M.orientation.IsPreservedBy P.orientation inM ∧
  N.orientation.IsPreservedBy P.orientation inN ∧
  range inM ∪ range inN = univ ∧
  range inM ∩ range inN = range (inM ∘ M.inclOut) ∧
  inM ∘ M.inclOut = inN ∘ N.inclIn ∧
  inM ∘ M.inclIn = P.inclIn ∧
  inN ∘ N.inclOut = P.inclOut

/-- The bordism with corners `F : M ⇒ M` is the product `M × I`: there is a diffeomorphism
`M × [0, 1] ≅ F` which restricts to `g₀` on the bottom `M × 0`, to `g₁` on the top `M × 1`, and to
`fᵢ` on the side `Yᵢ × [0, 1]`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §I.1, unnumbered.
See more: Schommer-Pries, The classification of two-dimensional extended TFTs (thesis), §3.1.2.
Catalogue: qt-def-extended-topological-field-theory. -/
def TwoBordism.IsProduct
    {M : Cobordism Y₀ Y₁} (F : TwoBordism M M) : Prop :=
  ∃ cyl : Diffeomorph ((𝓑 n).prod (𝓡∂ 1)) (𝓠 (n + 2)) (M.W × unitInterval) F.S ∞,
    (∀ q, cyl (q, 0) = F.g₀ q ∧ cyl (q, 1) = F.g₁ q) ∧
    (∀ z t, cyl (M.inclIn z, t) = F.f₀ (z, t)) ∧
    ∀ z t, cyl (M.inclOut z, t) = F.f₁ (z, t)

/-- `V = W ⊔ W'` along the given maps `k : W → V`, `k' : W' → V`, over `Z₀ = Y₀ ⊔ Y₀'` (along `a`,
`a'`) and `Z₁ = Y₁ ⊔ Y₁'` (along `b`, `b'`): the conditions of `Cobordism.IsDisjointUnion` for
these `k`, `k'` (so `IsDisjointUnion` is `∃ k k', IsDisjointUnionAlong k k'`). The embeddings are
kept as data, as the value of a disjoint union of bordisms with corners is relative to them.
See more: Lurie, On the classification of topological field theories, Definition 1.2.6.
Catalogue: qt-def-2-extended-topological-field-theory. -/
def Cobordism.IsDisjointUnionAlong
    {A₀ A₁ B₀ B₁ : ClosedOrientedManifold.{u} n}
    (P : Cobordism B₀ B₁) (M : Cobordism Y₀ Y₁) (N : Cobordism A₀ A₁)
    (srcM : Y₀ → B₀) (srcN : A₀ → B₀)
    (tgtM : Y₁ → B₁) (tgtN : A₁ → B₁)
    (inM : M.W → P.W) (inN : N.W → P.W) : Prop :=
  IsSmoothEmbedding (𝓑 n) (𝓑 n) ∞ inM ∧
  IsSmoothEmbedding (𝓑 n) (𝓑 n) ∞ inN ∧
  M.orientation.IsPreservedBy P.orientation inM ∧
  N.orientation.IsPreservedBy P.orientation inN ∧
  IsCompl (range inM) (range inN) ∧
  inM ∘ M.inclIn = P.inclIn ∘ srcM ∧
  inN ∘ N.inclIn = P.inclIn ∘ srcN ∧
  inM ∘ M.inclOut = P.inclOut ∘ tgtM ∧
  inN ∘ N.inclOut = P.inclOut ∘ tgtN

/-- `T = S ⊔ S'` for bordisms with corners `S : W₀ ⇒ W₁` over `Y₀ → Y₁`, `S' : W₀' ⇒ W₁'` over
`Y₀' → Y₁'` and `T : V₀ ⇒ V₁` over `Z₀ → Z₁`, where `Z₀ = Y₀ ⊔ Y₀'` along `a`, `a'`,
`Z₁ = Y₁ ⊔ Y₁'` along `b`, `b'`, and `Vᵢ = Wᵢ ⊔ Wᵢ'` along the given `kᵢ`, `kᵢ'`
(`Cobordism.IsDisjointUnionAlong`): smooth embeddings `j`, `j'` of `S`, `S'` into `T` with
complementary images that restrict to `k₀`, `k₀'` along `g₀`, to `k₁`, `k₁'` along `g₁`, to `a × I`,
`a' × I` along `f₀` and to `b × I`, `b' × I` along `f₁`.
See more: Lurie, On the classification of topological field theories, Definition 1.2.6.
Catalogue: qt-def-2-extended-topological-field-theory. -/
def TwoBordism.IsDisjointUnion
    {A₀ A₁ B₀ B₁ : ClosedOrientedManifold.{u} n}
    {M₀ M₁ : Cobordism Y₀ Y₁} {N₀ N₁ : Cobordism A₀ A₁}
    {P₀ P₁ : Cobordism B₀ B₁}
    (F : TwoBordism M₀ M₁) (G : TwoBordism N₀ N₁) (H : TwoBordism P₀ P₁)
    (srcM : Y₀ → B₀) (srcN : A₀ → B₀)
    (tgtM : Y₁ → B₁) (tgtN : A₁ → B₁)
    (botM : M₀.W → P₀.W) (botN : N₀.W → P₀.W)
    (topM : M₁.W → P₁.W) (topN : N₁.W → P₁.W) : Prop :=
  ∃ inF : F.S → H.S, ∃ inG : G.S → H.S,
    IsSmoothEmbedding (𝓠 (n + 2)) (𝓠 (n + 2)) ∞ inF ∧
    IsSmoothEmbedding (𝓠 (n + 2)) (𝓠 (n + 2)) ∞ inG ∧
    IsCompl (range inF) (range inG) ∧
    P₀.IsDisjointUnionAlong M₀ N₀ srcM srcN tgtM tgtN botM botN ∧
    P₁.IsDisjointUnionAlong M₁ N₁ srcM srcN tgtM tgtN topM topN ∧
    inF ∘ F.g₀ = H.g₀ ∘ botM ∧
    inG ∘ G.g₀ = H.g₀ ∘ botN ∧
    inF ∘ F.g₁ = H.g₁ ∘ topM ∧
    inG ∘ G.g₁ = H.g₁ ∘ topN ∧
    inF ∘ F.f₀ = H.f₀ ∘ Prod.map srcM id ∧
    inG ∘ G.f₀ = H.f₀ ∘ Prod.map srcN id ∧
    inF ∘ F.f₁ = H.f₁ ∘ Prod.map tgtM id ∧
    inG ∘ G.f₁ = H.f₁ ∘ Prod.map tgtN id

/-- The oriented bordism with corners `H : M₀ ⇒ M₂` is the vertical composite of `F : M₀ ⇒ M₁` and
`G : M₁ ⇒ M₂`, glued along `M₁` so that orientations match. The two maps into `H` are as in
`TwoBordism.IsVerticalGluing`, and in addition they preserve the orientations.
This addition is needed: reversing the orientation on a closed component of `H` leaves the
underlying `TwoBordism` as it was, so a gluing law stated with `TwoBordism.IsVerticalGluing` alone
would force `H` and the reversed bordism to have equal values.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §I.1, unnumbered.
See more: Schommer-Pries, The classification of two-dimensional extended TFTs (thesis), §3.1.2.
Catalogue: qt-def-extended-topological-field-theory. -/
def OrientedTwoBordism.IsVerticalGluing
    {M₀ M₁ M₂ : Cobordism Y₀ Y₁}
    (F : OrientedTwoBordism M₀ M₁) (G : OrientedTwoBordism M₁ M₂)
    (H : OrientedTwoBordism M₀ M₂) : Prop :=
  ∃ inF : F.S → H.S, ∃ inG : G.S → H.S,
    F.orientation.IsPreservedBy H.orientation inF ∧
    G.orientation.IsPreservedBy H.orientation inG ∧
    ContMDiff (𝓠 (n + 2)) (𝓠 (n + 2)) ∞ inF ∧
    IsClosedEmbedding inF ∧
    (∀ q, Function.Injective (mfderiv (𝓠 (n + 2)) (𝓠 (n + 2)) inF q)) ∧
    ContMDiff (𝓠 (n + 2)) (𝓠 (n + 2)) ∞ inG ∧
    IsClosedEmbedding inG ∧
    (∀ q, Function.Injective (mfderiv (𝓠 (n + 2)) (𝓠 (n + 2)) inG q)) ∧
    range inF ∪ range inG = univ ∧
    range inF ∩ range inG = range (inF ∘ F.g₁) ∧
    inF ∘ F.g₁ = inG ∘ G.g₀ ∧
    inF ∘ F.g₀ = H.g₀ ∧
    inG ∘ G.g₁ = H.g₁ ∧
    ∃ mid : unitInterval, ∃ lower upper : unitInterval → unitInterval,
      Continuous lower ∧ StrictMono lower ∧ lower 0 = 0 ∧ lower 1 = mid ∧
      Continuous upper ∧ StrictMono upper ∧ upper 0 = mid ∧ upper 1 = 1 ∧
      inF ∘ F.f₀ = H.f₀ ∘ Prod.map id lower ∧
      inG ∘ G.f₀ = H.f₀ ∘ Prod.map id upper ∧
      inF ∘ F.f₁ = H.f₁ ∘ Prod.map id lower ∧
      inG ∘ G.f₁ = H.f₁ ∘ Prod.map id upper

/-- The oriented bordism with corners `H : P₀ ⇒ P₁` is the horizontal composite of `F : M₀ ⇒ M₁`
and `G : N₀ ⇒ N₁`, glued along `Y₁ × I` so that orientations match. The gluing is relative to the
embeddings `botM`, `botN`, `topM`, `topN` along which the 1-bordisms are glued. The two maps into
`H` are as in `TwoBordism.IsHorizontalGluing`, and in addition they preserve the orientations.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §I.1, unnumbered.
See more: Schommer-Pries, The classification of two-dimensional extended TFTs (thesis), §3.1.2.
Catalogue: qt-def-extended-topological-field-theory. -/
def OrientedTwoBordism.IsHorizontalGluing
    {M₀ M₁ : Cobordism Y₀ Y₁} {N₀ N₁ : Cobordism Y₁ Y₂}
    {P₀ P₁ : Cobordism Y₀ Y₂}
    (F : OrientedTwoBordism M₀ M₁) (G : OrientedTwoBordism N₀ N₁)
    (H : OrientedTwoBordism P₀ P₁)
    (botM : M₀.W → P₀.W) (botN : N₀.W → P₀.W)
    (topM : M₁.W → P₁.W) (topN : N₁.W → P₁.W) : Prop :=
  ∃ inF : F.S → H.S, ∃ inG : G.S → H.S,
    F.orientation.IsPreservedBy H.orientation inF ∧
    G.orientation.IsPreservedBy H.orientation inG ∧
    ContMDiff (𝓠 (n + 2)) (𝓠 (n + 2)) ∞ inF ∧
    IsClosedEmbedding inF ∧
    (∀ q, Function.Injective (mfderiv (𝓠 (n + 2)) (𝓠 (n + 2)) inF q)) ∧
    ContMDiff (𝓠 (n + 2)) (𝓠 (n + 2)) ∞ inG ∧
    IsClosedEmbedding inG ∧
    (∀ q, Function.Injective (mfderiv (𝓠 (n + 2)) (𝓠 (n + 2)) inG q)) ∧
    range inF ∪ range inG = univ ∧
    range inF ∩ range inG = range (inF ∘ F.f₁) ∧
    inF ∘ F.f₁ = inG ∘ G.f₀ ∧
    inF ∘ F.f₀ = H.f₀ ∧
    inG ∘ G.f₁ = H.f₁ ∧
    H.g₀ ∘ botM = inF ∘ F.g₀ ∧
    H.g₀ ∘ botN = inG ∘ G.g₀ ∧
    H.g₁ ∘ topM = inF ∘ F.g₁ ∧
    H.g₁ ∘ topN = inG ∘ G.g₁

/-- `T = S ⊔ S'` for oriented bordisms with corners, along the given embeddings `kᵢ`, `kᵢ'`
exhibiting `Vᵢ = Wᵢ ⊔ Wᵢ'`: the conditions of `TwoBordism.IsDisjointUnion` for embeddings `j`, `j'`
of `S`, `S'` into `T` that moreover carry the orientations of `S`, `S'` to that of `T`.
See more: Lurie, On the classification of topological field theories, Definition 1.2.6.
Catalogue: qt-def-2-extended-topological-field-theory. -/
def OrientedTwoBordism.IsDisjointUnion
    {A₀ A₁ B₀ B₁ : ClosedOrientedManifold.{u} n}
    {M₀ M₁ : Cobordism Y₀ Y₁} {N₀ N₁ : Cobordism A₀ A₁}
    {P₀ P₁ : Cobordism B₀ B₁}
    (F : OrientedTwoBordism M₀ M₁) (G : OrientedTwoBordism N₀ N₁)
    (H : OrientedTwoBordism P₀ P₁)
    (srcM : Y₀ → B₀) (srcN : A₀ → B₀)
    (tgtM : Y₁ → B₁) (tgtN : A₁ → B₁)
    (botM : M₀.W → P₀.W) (botN : N₀.W → P₀.W)
    (topM : M₁.W → P₁.W) (topN : N₁.W → P₁.W) : Prop :=
  ∃ inF : F.S → H.S, ∃ inG : G.S → H.S,
    F.orientation.IsPreservedBy H.orientation inF ∧
    G.orientation.IsPreservedBy H.orientation inG ∧
    IsSmoothEmbedding (𝓠 (n + 2)) (𝓠 (n + 2)) ∞ inF ∧
    IsSmoothEmbedding (𝓠 (n + 2)) (𝓠 (n + 2)) ∞ inG ∧
    IsCompl (range inF) (range inG) ∧
    P₀.IsDisjointUnionAlong M₀ N₀ srcM srcN tgtM tgtN botM botN ∧
    P₁.IsDisjointUnionAlong M₁ N₁ srcM srcN tgtM tgtN topM topN ∧
    inF ∘ F.g₀ = H.g₀ ∘ botM ∧
    inG ∘ G.g₀ = H.g₀ ∘ botN ∧
    inF ∘ F.g₁ = H.g₁ ∘ topM ∧
    inG ∘ G.g₁ = H.g₁ ∘ topN ∧
    inF ∘ F.f₀ = H.f₀ ∘ Prod.map srcM id ∧
    inG ∘ G.f₀ = H.f₀ ∘ Prod.map srcN id ∧
    inF ∘ F.f₁ = H.f₁ ∘ Prod.map tgtM id ∧
    inG ∘ G.f₁ = H.f₁ ∘ Prod.map tgtN id

/-- The diffeomorphism `F : Y × [0, 1] ≅ C` exhibits `C : Y → Y` as the cylinder on `Y`: `F`
restricts to `inclIn` on `Y × 0` and to `inclOut` on `Y × 1` (`Cobordism.IsMappingCylinderFun`
at `id`, with the diffeomorphism kept as data).
See more: Lurie, On the classification of topological field theories, Definition 1.2.6.
Catalogue: qt-def-2-extended-topological-field-theory. -/
def Cobordism.IsCylinderVia
    {A : ClosedOrientedManifold.{u} n} (K : Cobordism A A)
    (cyl : Diffeomorph (𝓑 n) (𝓑 n) (A × unitInterval) K.W ∞) : Prop :=
  (∀ q, cyl (q, 0) = K.inclIn q) ∧
  ∀ q, cyl (q, 1) = K.inclOut q

/-- `S : W ⇒ W'` is the cylinder of the map `φ : W → W'`: a diffeomorphism `W × [0, 1] ≅ S`
restricting to `g₀` on `W × 0`, to `g₁ ∘ φ` on `W × 1`, and to `fᵢ` on the ends `Yᵢ × [0, 1]`
(`TwoBordism.IsProduct` is the case `W' = W`, `φ = id`).
See more: Lurie, On the classification of topological field theories, Definition 1.2.6.
Catalogue: qt-def-2-extended-topological-field-theory. -/
def TwoBordism.IsCylinderAlong
    {M N : Cobordism Y₀ Y₁} (F : TwoBordism M N)
    (h : M.W → N.W) : Prop :=
  ∃ cyl : Diffeomorph ((𝓑 n).prod (𝓡∂ 1)) (𝓠 (n + 2)) (M.W × unitInterval) F.S ∞,
    (∀ q, cyl (q, 0) = F.g₀ q ∧ cyl (q, 1) = F.g₁ (h q)) ∧
    (∀ z t, cyl (M.inclIn z, t) = F.f₀ (z, t)) ∧
    ∀ z t, cyl (M.inclOut z, t) = F.f₁ (z, t)

/-- `W : Y₀ → Y₁` is glued from the cylinder `C` (trivialized by `F`) and `W` itself along `j₁`,
`j₂` in collar-standard form: there are a collar `c : Y₀ × [0, 1] → W` of the incoming end and
increasing `σ : [0, 1] → [0, ½]`, `ρ : [0, 1] → [½, 1]`, `ρ` the identity near `1`, with
`j₁ ∘ F = c ∘ (id × σ)`, `j₂ ∘ c = c ∘ (id × ρ)`, and `j₂` the identity off the collar. The collar
is a smooth closed embedding with injective differentials which starts at the incoming end; its
inner end `c (Y₀ × 1)` may lie inside `W`.
See more: Lurie, On the classification of topological field theories, Definition 1.2.6.
Catalogue: qt-def-2-extended-topological-field-theory. -/
def Cobordism.IsLeftCollarGluing
    (K : Cobordism Y₀ Y₀) (M : Cobordism Y₀ Y₁)
    (cyl : Diffeomorph (𝓑 n) (𝓑 n) (Y₀ × unitInterval) K.W ∞)
    (inK : K.W → M.W) (inM : M.W → M.W) : Prop :=
  ∃ collar : Y₀ × unitInterval → M.W, ∃ lower upper : unitInterval → unitInterval,
    (ContMDiff (𝓑 n) (𝓑 n) ∞ collar ∧
      IsClosedEmbedding collar ∧
      ∀ q, Function.Injective (mfderiv (𝓑 n) (𝓑 n) collar q)) ∧
    (∀ q, collar (q, 0) = M.inclIn q) ∧
    Continuous lower ∧ StrictMono lower ∧ lower 0 = 0 ∧ (lower 1 : ℝ) = 1 / 2 ∧
    Continuous upper ∧ StrictMono upper ∧ (upper 0 : ℝ) = 1 / 2 ∧ upper 1 = 1 ∧
    (∃ mid : unitInterval, mid < 1 ∧ ∀ t, mid ≤ t → upper t = t) ∧
    inK ∘ cyl = collar ∘ Prod.map id lower ∧
    inM ∘ collar = collar ∘ Prod.map id upper ∧
    ∀ q ∉ range collar, inM q = q

/-- `W : Y₀ → Y₁` is glued from `W` itself and the cylinder `C` (trivialized by `F`) along `j₁`,
`j₂` in collar-standard form: there are a collar `c : Y₁ × [0, 1] → W` of the outgoing end
(`c (y, 1) = inclOut y`) and increasing `σ : [0, 1] → [½, 1]`, `ρ : [0, 1] → [0, ½]`, `ρ` the
identity near `0`, with `j₂ ∘ F = c ∘ (id × σ)`, `j₁ ∘ c = c ∘ (id × ρ)`, and `j₁` the identity
off the collar. The collar is a smooth closed embedding with injective differentials which stops
at the outgoing end; its inner end `c (Y₁ × 0)` may lie inside `W`.
See more: Lurie, On the classification of topological field theories, Definition 1.2.6.
Catalogue: qt-def-2-extended-topological-field-theory. -/
def Cobordism.IsRightCollarGluing
    (M : Cobordism Y₀ Y₁) (K : Cobordism Y₁ Y₁)
    (cyl : Diffeomorph (𝓑 n) (𝓑 n) (Y₁ × unitInterval) K.W ∞)
    (inM : M.W → M.W) (inK : K.W → M.W) : Prop :=
  ∃ collar : Y₁ × unitInterval → M.W, ∃ upper lower : unitInterval → unitInterval,
    (ContMDiff (𝓑 n) (𝓑 n) ∞ collar ∧
      IsClosedEmbedding collar ∧
      ∀ q, Function.Injective (mfderiv (𝓑 n) (𝓑 n) collar q)) ∧
    (∀ q, collar (q, 1) = M.inclOut q) ∧
    Continuous upper ∧ StrictMono upper ∧ (upper 0 : ℝ) = 1 / 2 ∧ upper 1 = 1 ∧
    Continuous lower ∧ StrictMono lower ∧ lower 0 = 0 ∧ (lower 1 : ℝ) = 1 / 2 ∧
    (∃ mid : unitInterval, 0 < mid ∧ ∀ t, t ≤ mid → lower t = t) ∧
    inK ∘ cyl = collar ∘ Prod.map id upper ∧
    inM ∘ collar = collar ∘ Prod.map id lower ∧
    ∀ q ∉ range collar, inM q = q

/-- The chart-free type of trivializations `Y × [0, 1] ≅ C` of a cobordism `C : Y → Y`, for use
outside this namespace.
See more: Lurie, On the classification of topological field theories, Definition 1.2.6.
Catalogue: qt-def-2-extended-topological-field-theory. -/
abbrev Cobordism.Trivialization
    {A : ClosedOrientedManifold.{u} n} (K : Cobordism A A) : Type u :=
  Diffeomorph (𝓑 n) (𝓑 n) (A × unitInterval) K.W ∞

/-- The type of diffeomorphisms `W ≅ W'` of the total spaces of two cobordisms, for use outside
this namespace.
See more: Lurie, On the classification of topological field theories, Definition 1.2.6.
Catalogue: qt-def-2-extended-topological-field-theory. -/
abbrev Cobordism.TotalDiffeomorph (M N : Cobordism Y₀ Y₁) : Type u :=
  Diffeomorph (𝓑 n) (𝓑 n) M.W N.W ∞

end ClosedOrientedManifold

open scoped Bicategory in
/-- A 2-extended TFT of dimension `n + 2` over the field `k`: values in
`Vect₂(k)` of closed `n`-manifolds, bordisms and classes of bordisms with corners, compatible
with both kinds of gluing and symmetric monoidal: `Z(Y ⊔ Y')` is a tensor product `Z(Y) ⊠ Z(Y')` through a
chosen functor, symmetric (reading `Y ⊔ Y'` as `Y' ⊔ Y` swaps the factors), `Z(W ⊔ W')` is
`Z(W) ⊠ Z(W')` through these by a chosen isomorphism depending on the embeddings of `W`, `W'`
(`Cobordism.IsDisjointUnionAlong`), `Z[S ⊔ S']` is `Z[S] ⊠ Z[S']` through these isomorphisms at the
embeddings of the faces (`OrientedTwoBordism.IsDisjointUnion`), and `Z(∅) ≃ Vect_k` `k`-linearly.
Coherence: the gluing isomorphisms are associative over triple gluings inside one total space; a
cylinder `C` trivialized by `F : Y × [0, 1] ≅ C` has a chosen `Z(C) ≅ 𝟙`, natural along cylinders
of diffeomorphisms, with left and right unit laws for the collar-standard gluings of `C` and `W`
into `W` (`Cobordism.IsLeftCollarGluing`, `Cobordism.IsRightCollarGluing`); `mapTensor` and
`mapGluing` interchange; the tensor functors carry a chosen associativity isomorphism over triple
unions inside one total space, chosen unit isomorphisms for `Y ⊔ ∅ = Y` along `id` with the
triangle law and the pentagon law over fourfold unions, and a chosen involutive symmetry with the
hexagon law; `mapTensor` is compatible with associativity, units, symmetry and `mapCylinder`.
Not claimed: unit laws for other gluings of a cylinder; the tensor functors of two decompositions
of one manifold. Still wider than Definition 1.2.6. Lean `n` is Lurie's `n − 2`. The structure lists
these laws on representatives; it is not a symmetric monoidal 2-functor out of a bicategory
`Cob₂(n)`, which the library does not build.
The field `k` lives
in the universe of the morphisms of the values, so that `Vect_k` has nonzero objects.
See more: Lurie, On the classification of topological field theories, Definition 1.2.6.
See more: Lurie, On the classification of topological field theories, Definition Sketch 1.2.2.
Catalogue: qt-def-2-extended-topological-field-theory. -/
structure TwoExtendedTFT (k : Type v)
    [Field k] (n : ℕ) where
  /-- `Z(Y)`. -/
  obj (M : ClosedOrientedManifold.{u} n) : Vect2.{v, v} k
  /-- `Z(W)`. -/
  map : ∀ {M N : ClosedOrientedManifold.{u} n}, Cobordism M N → (obj M ⟶ obj N)
  /-- `Z[S]`. -/
  map₂ : ∀ {M N : ClosedOrientedManifold.{u} n} {A B : Cobordism M N},
    OrientedTwoBordismClass A B → (map A ⟶ map B)
  /-- The gluing isomorphism `Z(W) ≅ Z(W₁) ≫ Z(W₂)` of the gluing along `j₁`, `j₂`. -/
  mapGluing : ∀ {M N P : ClosedOrientedManifold.{u} n} {A : Cobordism M N}
    {B : Cobordism N P} {W : Cobordism M P} (i : A.W → W.W) (j : B.W → W.W),
    A.IsGluingAlong B W i j → (map W ≅ map A ≫ map B)
  /-- Associativity of the gluing isomorphisms: `W` glued from `W₁₂`, `W₃` and from `W₁`, `W₂₃`,
  `W₁₂` glued from `W₁`, `W₂` and `W₂₃` from `W₂`, `W₃`, by embeddings commuting in `W`. -/
  mapGluing_assoc : ∀ {M N P Q : ClosedOrientedManifold.{u} n} {A : Cobordism M N}
    {B : Cobordism N P} {C : Cobordism P Q} {AB : Cobordism M P}
    {BC : Cobordism N Q} {W : Cobordism M Q} (i : A.W → AB.W) (i' : B.W → AB.W)
    (j : AB.W → W.W) (j' : C.W → W.W) (r : B.W → BC.W) (r' : C.W → BC.W)
    (s : A.W → W.W) (s' : BC.W → W.W) (hi : A.IsGluingAlong B AB i i')
    (hj : AB.IsGluingAlong C W j j') (hr : B.IsGluingAlong C BC r r')
    (hs : A.IsGluingAlong BC W s s'),
    j ∘ i = s → j ∘ i' = s' ∘ r → j' = s' ∘ r' →
      (mapGluing j j' hj).hom ≫
          (mapGluing i i' hi).hom ▷ map C ≫ (Bicategory.associator _ _ _).hom =
        (mapGluing s s' hs).hom ≫ map A ◁ (mapGluing r r' hr).hom
  /-- The chosen isomorphism `Z(C) ≅ 𝟙` for the cylinder `C` trivialized by `F`. -/
  mapCylinder : ∀ {M : ClosedOrientedManifold.{u} n} (C : Cobordism M M) (T : C.Trivialization),
    C.IsCylinderVia T → (map C ≅ 𝟙 (obj M))
  /-- Naturality of `mapCylinder`: for `φ : C ≅ C'` and the cylinder `S : C ⇒ C'` of `φ`,
  `Z[S]` carries the isomorphism of `F` to that of `φ ∘ F`. -/
  mapCylinder_natural : ∀ {M : ClosedOrientedManifold.{u} n} {C D : Cobordism M M}
    (T : C.Trivialization) (φ : C.TotalDiffeomorph D) (hT : C.IsCylinderVia T)
    (hD : D.IsCylinderVia (T.trans φ)) (S : OrientedTwoBordism C D),
    S.toTwoBordism.IsCylinderAlong φ →
      map₂ S.toClass ≫ (mapCylinder D (T.trans φ) hD).hom = (mapCylinder C T hT).hom
  /-- Left unit law, for the collar-standard gluings of a cylinder `C` and `W` into `W`. -/
  mapCylinder_leftUnit : ∀ {M N : ClosedOrientedManifold.{u} n} (C : Cobordism M M)
    (W : Cobordism M N) (T : C.Trivialization) (hT : C.IsCylinderVia T) (i : C.W → W.W)
    (j : W.W → W.W) (h : C.IsGluingAlong W W i j), C.IsLeftCollarGluing W T i j →
      (mapGluing i j h).hom ≫
        (mapCylinder C T hT).hom ▷ map W ≫ (Bicategory.leftUnitor (map W)).hom = 𝟙 _
  /-- Right unit law, for the collar-standard gluings of `W` and a cylinder `C` into `W`. -/
  mapCylinder_rightUnit : ∀ {M N : ClosedOrientedManifold.{u} n} (W : Cobordism M N)
    (C : Cobordism N N) (T : C.Trivialization) (hT : C.IsCylinderVia T) (i : W.W → W.W)
    (j : C.W → W.W) (h : W.IsGluingAlong C W i j), W.IsRightCollarGluing C T i j →
      (mapGluing i j h).hom ≫
        map W ◁ (mapCylinder C T hT).hom ≫ (Bicategory.rightUnitor (map W)).hom = 𝟙 _
  map₂_product : ∀ {M N : ClosedOrientedManifold.{u} n} {A : Cobordism M N}
    (S : OrientedTwoBordism A A), S.toTwoBordism.IsProduct → map₂ S.toClass = 𝟙 (map A)
  map₂_verticalGluing : ∀ {M N : ClosedOrientedManifold.{u} n} {A B C : Cobordism M N}
    (S : OrientedTwoBordism A B) (T : OrientedTwoBordism B C) (R : OrientedTwoBordism A C),
    S.IsVerticalGluing T R → map₂ R.toClass = map₂ S.toClass ≫ map₂ T.toClass
  map₂_horizontalGluing : ∀ {M N P : ClosedOrientedManifold.{u} n} {A A' : Cobordism M N}
    {B B' : Cobordism N P} {V V' : Cobordism M P} (S : OrientedTwoBordism A A')
    (T : OrientedTwoBordism B B') (R : OrientedTwoBordism V V') (i : A.W → V.W)
    (j : B.W → V.W) (i' : A'.W → V'.W) (j' : B'.W → V'.W)
    (h : A.IsGluingAlong B V i j) (h' : A'.IsGluingAlong B' V' i' j'),
    S.IsHorizontalGluing T R i j i' j' →
      map₂ R.toClass ≫ (mapGluing i' j' h').hom =
        (mapGluing i j h).hom ≫ (map₂ S.toClass ▷ map B ≫ map A' ◁ map₂ T.toClass)
  /-- The functor `Z(Y) × Z(Y') ⥤ Z(Y ⊔ Y')`. -/
  tensor : ∀ {M N P : ClosedOrientedManifold.{u} n} (i : M → P) (j : N → P),
    IsDisjointUnion i j → (obj M).carrier × (obj N).carrier ⥤ (obj P).carrier
  isTensorProduct : ∀ {M N P : ClosedOrientedManifold.{u} n} (i : M → P) (j : N → P)
    (h : IsDisjointUnion i j), (tensor i j h).IsTensorProduct k
  tensor_swap : ∀ {M N P : ClosedOrientedManifold.{u} n} (i : M → P) (j : N → P)
    (h : IsDisjointUnion i j) (h' : IsDisjointUnion j i),
    Nonempty (tensor i j h ≅ CategoryTheory.Prod.swap _ _ ⋙ tensor j i h')
  /-- The isomorphism `⊠ ⋙ Z(V) ≅ (Z(W) × Z(W')) ⋙ ⊠` exhibiting `Z(W ⊔ W')` as `Z(W) ⊠ Z(W')`,
  for `V = W ⊔ W'` along the embeddings `k`, `k'`. -/
  mapTensor : ∀ {M N M' N' P Q : ClosedOrientedManifold.{u} n} (A : Cobordism M N)
    (A' : Cobordism M' N') (V : Cobordism P Q) (src : M → P) (src' : M' → P) (tgt : N → Q)
    (tgt' : N' → Q) (i : A.W → V.W) (i' : A'.W → V.W) (hsrc : IsDisjointUnion src src')
    (htgt : IsDisjointUnion tgt tgt'), V.IsDisjointUnionAlong A A' src src' tgt tgt' i i' →
    (tensor src src' hsrc ⋙ (map V).toFunctor ≅
      (map A).toFunctor.prod (map A').toFunctor ⋙ tensor tgt tgt' htgt)
  map₂_tensor : ∀ {M N M' N' P Q : ClosedOrientedManifold.{u} n} {A B : Cobordism M N}
    {A' B' : Cobordism M' N'} {V W : Cobordism P Q} (S : OrientedTwoBordism A B)
    (S' : OrientedTwoBordism A' B') (T : OrientedTwoBordism V W) (src : M → P)
    (src' : M' → P) (tgt : N → Q) (tgt' : N' → Q) (i : A.W → V.W) (i' : A'.W → V.W)
    (j : B.W → W.W) (j' : B'.W → W.W) (hsrc : IsDisjointUnion src src')
    (htgt : IsDisjointUnion tgt tgt')
    (hi : V.IsDisjointUnionAlong A A' src src' tgt tgt' i i')
    (hj : W.IsDisjointUnionAlong B B' src src' tgt tgt' j j'),
    S.IsDisjointUnion S' T src src' tgt tgt' i i' j j' →
      Functor.whiskerLeft (tensor src src' hsrc)
          (map₂ T.toClass : (map V).toFunctor ⟶ (map W).toFunctor) ≫
        (mapTensor B B' W src src' tgt tgt' j j' hsrc htgt hj).hom =
      (mapTensor A A' V src src' tgt tgt' i i' hsrc htgt hi).hom ≫ Functor.whiskerRight
        (NatTrans.prod (map₂ S.toClass : (map A).toFunctor ⟶ (map B).toFunctor)
          (map₂ S'.toClass : (map A').toFunctor ⟶ (map B').toFunctor)) (tensor tgt tgt' htgt)
  unit : ∀ E : ClosedOrientedManifold.{u} n, IsEmpty E →
    ∃ e : (obj E).carrier ≌ ModuleCat.{v} k, e.functor.IsCocontinuousLinear k
  /-- Interchange of `mapTensor` and `mapGluing`: `V = W ⊔ W'` glued from `V₁ = W₁ ⊔ W₁'` and
  `V₂ = W₂ ⊔ W₂'`, `W` from `W₁`, `W₂`, `W'` from `W₁'`, `W₂'`, by embeddings commuting in `V`. -/
  mapTensor_mapGluing : ∀ {M N P M' N' P' K₀ K₁ K₂ : ClosedOrientedManifold.{u} n}
    {A : Cobordism M N} {B : Cobordism N P} {W : Cobordism M P}
    {A' : Cobordism M' N'} {B' : Cobordism N' P'} {W' : Cobordism M' P'}
    {U : Cobordism K₀ K₁} {U' : Cobordism K₁ K₂} {V : Cobordism K₀ K₂}
    (x₀ : M → K₀) (y₀ : M' → K₀) (x₁ : N → K₁) (y₁ : N' → K₁) (x₂ : P → K₂) (y₂ : P' → K₂)
    (h₀ : IsDisjointUnion x₀ y₀) (h₁ : IsDisjointUnion x₁ y₁) (h₂ : IsDisjointUnion x₂ y₂)
    (i : A.W → W.W) (j : B.W → W.W) (i' : A'.W → W'.W) (j' : B'.W → W'.W)
    (l : U.W → V.W) (l' : U'.W → V.W) (r : A.W → U.W) (r' : A'.W → U.W)
    (s : B.W → U'.W) (s' : B'.W → U'.W) (t : W.W → V.W) (t' : W'.W → V.W)
    (h : A.IsGluingAlong B W i j) (h' : A'.IsGluingAlong B' W' i' j')
    (hl : U.IsGluingAlong U' V l l') (hr : U.IsDisjointUnionAlong A A' x₀ y₀ x₁ y₁ r r')
    (hs : U'.IsDisjointUnionAlong B B' x₁ y₁ x₂ y₂ s s')
    (ht : V.IsDisjointUnionAlong W W' x₀ y₀ x₂ y₂ t t'),
    l ∘ r = t ∘ i → l ∘ r' = t' ∘ i' → l' ∘ s = t ∘ j → l' ∘ s' = t' ∘ j' →
      Functor.whiskerLeft (tensor x₀ y₀ h₀)
          ((mapGluing l l' hl).hom : (map V).toFunctor ⟶ (map U).toFunctor ⋙ (map U').toFunctor) ≫
        Functor.whiskerRight (mapTensor A A' U x₀ y₀ x₁ y₁ r r' h₀ h₁ hr).hom
          (map U').toFunctor ≫
        Functor.whiskerLeft ((map A).toFunctor.prod (map A').toFunctor)
          (mapTensor B B' U' x₁ y₁ x₂ y₂ s s' h₁ h₂ hs).hom =
      (mapTensor W W' V x₀ y₀ x₂ y₂ t t' h₀ h₂ ht).hom ≫ Functor.whiskerRight
        (NatTrans.prod
          ((mapGluing i j h).hom : (map W).toFunctor ⟶ (map A).toFunctor ⋙ (map B).toFunctor)
          ((mapGluing i' j' h').hom :
            (map W').toFunctor ⟶ (map A').toFunctor ⋙ (map B').toFunctor)) (tensor x₂ y₂ h₂)
  /-- The chosen associativity isomorphism `(X ⊠ X') ⊠ X'' ≅ X ⊠ (X' ⊠ X'')` in `Z(Y ⊔ Y' ⊔ Y'')`,
  for `Y ⊔ Y'` (along `p`, `p'`) and `Y' ⊔ Y''` (along `r'`, `r''`) embedded in one `Y₁₂₃`. -/
  tensorAssoc : ∀ {L M N LM MN K : ClosedOrientedManifold.{u} n} (p : L → LM)
    (p' : M → LM) (q : LM → K) (q' : N → K) (r : M → MN) (r' : N → MN)
    (s : L → K) (s' : MN → K) (hp : IsDisjointUnion p p') (hq : IsDisjointUnion q q')
    (hr : IsDisjointUnion r r') (hs : IsDisjointUnion s s'),
    q ∘ p = s → q ∘ p' = s' ∘ r → q' = s' ∘ r' →
      ((tensor p p' hp).prod (𝟭 _) ⋙ tensor q q' hq ≅
        (CategoryTheory.prod.associativity _ _ _).functor ⋙ (𝟭 _).prod (tensor r r' hr) ⋙
          tensor s s' hs)
  /-- The chosen equivalence `Z(∅) ≃ Vect_k`. -/
  unitEquiv (O : ClosedOrientedManifold.{u} n) (hO : IsEmpty O) :
    (obj O).carrier ≌ ModuleCat.{v} k
  unitEquiv_isCocontinuousLinear (O : ClosedOrientedManifold.{u} n) (hO : IsEmpty O) :
    (unitEquiv O hO).functor.IsCocontinuousLinear k
  /-- The chosen unit isomorphism `X ⊠ 𝟏 ≅ X` in `Z(Y ⊔ ∅) = Z(Y)`, the union along `id`. -/
  tensorRightUnit : ∀ {M O : ClosedOrientedManifold.{u} n} (hO : IsEmpty O) (j : O → M)
    (h : IsDisjointUnion id j),
    (𝟭 _).prod' ((Functor.const _).obj ((unitEquiv O hO).inverse.obj (ModuleCat.of k k))) ⋙
      tensor id j h ≅ 𝟭 _
  /-- The chosen unit isomorphism `𝟏 ⊠ X ≅ X` in `Z(∅ ⊔ Y) = Z(Y)`, the union along `id`. -/
  tensorLeftUnit : ∀ {M O : ClosedOrientedManifold.{u} n} (hO : IsEmpty O) (j : O → M)
    (h : IsDisjointUnion j id),
    ((Functor.const _).obj ((unitEquiv O hO).inverse.obj (ModuleCat.of k k))).prod' (𝟭 _) ⋙
      tensor j id h ≅ 𝟭 _
  /-- The triangle law of `tensorAssoc` with the unit isomorphisms, for `Y ⊔ ∅ ⊔ Y'`. -/
  tensorAssoc_unit : ∀ {M E N K : ClosedOrientedManifold.{u} n} (hE : IsEmpty E)
    (p : E → M) (q : M → K) (q' : N → K) (r : E → N) (hp : IsDisjointUnion id p)
    (hq : IsDisjointUnion q q') (hr : IsDisjointUnion r id) (e : q ∘ p = q' ∘ r)
    (x : (obj M).carrier) (y : (obj N).carrier),
    (tensorAssoc id p q q' r id q q' hp hq hr hq rfl e rfl).hom.app
        ((x, (unitEquiv E hE).inverse.obj (ModuleCat.of k k)), y) ≫
      (tensor q q' hq).map (X := (x, (tensor r id hr).obj
        ((unitEquiv E hE).inverse.obj (ModuleCat.of k k), y))) (Y := (x, y))
        (𝟙 x, (tensorLeftUnit hE r hr).hom.app y) =
    (tensor q q' hq).map (X := ((tensor id p hp).obj
        (x, (unitEquiv E hE).inverse.obj (ModuleCat.of k k)), y)) (Y := (x, y))
        ((tensorRightUnit hE p hp).hom.app x, 𝟙 y)
  /-- The chosen symmetry isomorphism `X ⊠ X' ≅ X' ⊠ X` in `Z(Y ⊔ Y')`. -/
  tensorSwap : ∀ {M N P : ClosedOrientedManifold.{u} n} (i : M → P) (j : N → P)
    (h : IsDisjointUnion i j) (h' : IsDisjointUnion j i),
    tensor i j h ≅ CategoryTheory.Prod.swap _ _ ⋙ tensor j i h'
  /-- The symmetry is involutive. -/
  tensorSwap_symm : ∀ {M N P : ClosedOrientedManifold.{u} n} (i : M → P) (j : N → P)
    (h : IsDisjointUnion i j) (h' : IsDisjointUnion j i) (x : (obj M).carrier)
    (y : (obj N).carrier),
    (tensorSwap i j h h').hom.app (x, y) ≫ (tensorSwap j i h' h).hom.app (y, x) = 𝟙 _
  /-- The hexagon law, for `Y`, `Y'`, `Y''` embedded in one `Y₁₂₃` through `Y ⊔ Y'` (along `p`,
  `p'`), `Y' ⊔ Y''` (along `r'`, `r''`) and `Y ⊔ Y''` (along `t`, `t''`). -/
  tensorSwap_hexagon : ∀ {L M N LM MN LN K : ClosedOrientedManifold.{u} n}
    (p : L → LM) (p' : M → LM) (q : LM → K) (q' : N → K) (r : M → MN)
    (r' : N → MN) (s : L → K) (s' : MN → K) (t : L → LN) (t' : N → LN)
    (v : M → K) (v' : LN → K) (hp : IsDisjointUnion p p') (hp' : IsDisjointUnion p' p)
    (hq : IsDisjointUnion q q') (hr : IsDisjointUnion r r') (hs : IsDisjointUnion s s')
    (hs' : IsDisjointUnion s' s) (ht : IsDisjointUnion t t') (ht' : IsDisjointUnion t' t)
    (hv : IsDisjointUnion v v') (e₁ : q ∘ p = s) (e₂ : q ∘ p' = s' ∘ r) (e₃ : q' = s' ∘ r')
    (f₁ : s' ∘ r = v) (f₂ : s' ∘ r' = v' ∘ t') (f₃ : s = v' ∘ t) (g₁ : q ∘ p' = v)
    (g₂ : q ∘ p = v' ∘ t) (g₃ : q' = v' ∘ t') (x : (obj L).carrier) (y : (obj M).carrier)
    (z : (obj N).carrier),
    (tensorAssoc p p' q q' r r' s s' hp hq hr hs e₁ e₂ e₃).hom.app ((x, y), z) ≫
        (tensorSwap s s' hs hs').hom.app (x, (tensor r r' hr).obj (y, z)) ≫
          (tensorAssoc r r' s' s t' t v v' hr hs' ht' hv f₁ f₂ f₃).hom.app ((y, z), x) =
      (tensor q q' hq).map (X := ((tensor p p' hp).obj (x, y), z))
          (Y := ((tensor p' p hp').obj (y, x), z))
          ((tensorSwap p p' hp hp').hom.app (x, y), 𝟙 z) ≫
        (tensorAssoc p' p q q' t t' v v' hp' hq ht hv g₁ g₂ g₃).hom.app ((y, x), z) ≫
          (tensor v v' hv).map (X := (y, (tensor t t' ht).obj (x, z)))
            (Y := (y, (tensor t' t ht').obj (z, x)))
            (𝟙 y, (tensorSwap t t' ht ht').hom.app (x, z))
  /-- `mapTensor` is compatible with the symmetry: `V = W ⊔ W'` read as `W' ⊔ W`. -/
  mapTensor_tensorSwap : ∀ {M N M' N' P Q : ClosedOrientedManifold.{u} n}
    (A : Cobordism M N) (A' : Cobordism M' N') (V : Cobordism P Q) (src : M → P)
    (src' : M' → P) (tgt : N → Q) (tgt' : N' → Q) (i : A.W → V.W) (i' : A'.W → V.W)
    (hsrc : IsDisjointUnion src src') (hsrc' : IsDisjointUnion src' src)
    (htgt : IsDisjointUnion tgt tgt') (htgt' : IsDisjointUnion tgt' tgt)
    (hV : V.IsDisjointUnionAlong A A' src src' tgt tgt' i i')
    (hV' : V.IsDisjointUnionAlong A' A src' src tgt' tgt i' i) (x : (obj M).carrier)
    (y : (obj M').carrier),
    (map V).toFunctor.map ((tensorSwap src src' hsrc hsrc').hom.app (x, y)) ≫
        (mapTensor A' A V src' src tgt' tgt i' i hsrc' htgt' hV').hom.app (y, x) =
      (mapTensor A A' V src src' tgt tgt' i i' hsrc htgt hV).hom.app (x, y) ≫
        (tensorSwap tgt tgt' htgt htgt').hom.app
          ((map A).toFunctor.obj x, (map A').toFunctor.obj y)
  /-- The pentagon law, for `A`, `B`, `C`, `D` embedded in one `ABCD` through the unions `AB`,
  `BC`, `CD`, `ABC` and `BCD`, by embeddings that commute. -/
  tensorAssoc_pentagon : ∀ {M₁ M₂ M₃ M₄ M₁₂ M₂₃ M₃₄ M₁₂₃ M₂₃₄ K : ClosedOrientedManifold.{u} n}
    (i₁ : M₁ → M₁₂) (i₂ : M₂ → M₁₂) (j₂ : M₂ → M₂₃) (j₃ : M₃ → M₂₃)
    (l₃ : M₃ → M₃₄) (l₄ : M₄ → M₃₄)
    (p₁₂ : M₁₂ → M₁₂₃) (p₃ : M₃ → M₁₂₃) (p₁ : M₁ → M₁₂₃) (p₂₃ : M₂₃ → M₁₂₃)
    (q₂₃ : M₂₃ → M₂₃₄) (q₄ : M₄ → M₂₃₄) (q₂ : M₂ → M₂₃₄) (q₃₄ : M₃₄ → M₂₃₄)
    (t₁₂₃ : M₁₂₃ → K) (t₄ : M₄ → K) (t₁ : M₁ → K) (t₂₃₄ : M₂₃₄ → K)
    (t₁₂ : M₁₂ → K) (t₃₄ : M₃₄ → K)
    (hi : IsDisjointUnion i₁ i₂) (hj : IsDisjointUnion j₂ j₃) (hl : IsDisjointUnion l₃ l₄)
    (hp : IsDisjointUnion p₁₂ p₃) (hp' : IsDisjointUnion p₁ p₂₃)
    (hq : IsDisjointUnion q₂₃ q₄) (hq' : IsDisjointUnion q₂ q₃₄)
    (ht : IsDisjointUnion t₁₂₃ t₄) (ht' : IsDisjointUnion t₁ t₂₃₄)
    (ht'' : IsDisjointUnion t₁₂ t₃₄)
    (e₁ : p₁₂ ∘ i₁ = p₁) (e₂ : p₁₂ ∘ i₂ = p₂₃ ∘ j₂) (e₃ : p₃ = p₂₃ ∘ j₃)
    (f₁ : t₁₂₃ ∘ p₁ = t₁) (f₂ : t₁₂₃ ∘ p₂₃ = t₂₃₄ ∘ q₂₃) (f₃ : t₄ = t₂₃₄ ∘ q₄)
    (g₁ : q₂₃ ∘ j₂ = q₂) (g₂ : q₂₃ ∘ j₃ = q₃₄ ∘ l₃) (g₃ : q₄ = q₃₄ ∘ l₄)
    (r₁ : t₁₂₃ ∘ p₁₂ = t₁₂) (r₂ : t₁₂₃ ∘ p₃ = t₃₄ ∘ l₃) (r₃ : t₄ = t₃₄ ∘ l₄)
    (s₁ : t₁₂ ∘ i₁ = t₁) (s₂ : t₁₂ ∘ i₂ = t₂₃₄ ∘ q₂) (s₃ : t₃₄ = t₂₃₄ ∘ q₃₄)
    (w : (obj M₁).carrier) (x : (obj M₂).carrier) (y : (obj M₃).carrier)
    (z : (obj M₄).carrier),
    (tensor t₁₂₃ t₄ ht).map
        (X := ((tensor p₁₂ p₃ hp).obj ((tensor i₁ i₂ hi).obj (w, x), y), z))
        (Y := ((tensor p₁ p₂₃ hp').obj (w, (tensor j₂ j₃ hj).obj (x, y)), z))
        ((tensorAssoc i₁ i₂ p₁₂ p₃ j₂ j₃ p₁ p₂₃ hi hp hj hp' e₁ e₂ e₃).hom.app ((w, x), y),
          𝟙 z) ≫
      (tensorAssoc p₁ p₂₃ t₁₂₃ t₄ q₂₃ q₄ t₁ t₂₃₄ hp' ht hq ht' f₁ f₂ f₃).hom.app
        ((w, (tensor j₂ j₃ hj).obj (x, y)), z) ≫
      (tensor t₁ t₂₃₄ ht').map
        (X := (w, (tensor q₂₃ q₄ hq).obj ((tensor j₂ j₃ hj).obj (x, y), z)))
        (Y := (w, (tensor q₂ q₃₄ hq').obj (x, (tensor l₃ l₄ hl).obj (y, z))))
        (𝟙 w, (tensorAssoc j₂ j₃ q₂₃ q₄ l₃ l₄ q₂ q₃₄ hj hq hl hq' g₁ g₂ g₃).hom.app
          ((x, y), z)) =
    (tensorAssoc p₁₂ p₃ t₁₂₃ t₄ l₃ l₄ t₁₂ t₃₄ hp ht hl ht'' r₁ r₂ r₃).hom.app
        (((tensor i₁ i₂ hi).obj (w, x), y), z) ≫
      (tensorAssoc i₁ i₂ t₁₂ t₃₄ q₂ q₃₄ t₁ t₂₃₄ hi ht'' hq' ht' s₁ s₂ s₃).hom.app
        ((w, x), (tensor l₃ l₄ hl).obj (y, z))
  /-- `mapTensor` is compatible with the associativity isomorphisms: `V = (W ⊔ W') ⊔ W''` read as
  `W ⊔ (W' ⊔ W'')`, by embeddings commuting in `V`. -/
  mapTensor_tensorAssoc : ∀ {L₀ M₀ N₀ LM₀ MN₀ K₀ L₁ M₁ N₁ LM₁ MN₁ K₁ :
      ClosedOrientedManifold.{u} n} {A : Cobordism L₀ L₁} {B : Cobordism M₀ M₁}
    {C : Cobordism N₀ N₁} {AB : Cobordism LM₀ LM₁} {BC : Cobordism MN₀ MN₁}
    {V : Cobordism K₀ K₁} (p : L₀ → LM₀) (p' : M₀ → LM₀) (q : LM₀ → K₀) (q' : N₀ → K₀)
    (r : M₀ → MN₀) (r' : N₀ → MN₀) (s : L₀ → K₀) (s' : MN₀ → K₀) (P : L₁ → LM₁) (P' : M₁ → LM₁)
    (Q : LM₁ → K₁) (Q' : N₁ → K₁) (R : M₁ → MN₁) (R' : N₁ → MN₁) (S : L₁ → K₁)
    (S' : MN₁ → K₁) (i : A.W → AB.W) (i' : B.W → AB.W) (l : AB.W → V.W)
    (l' : C.W → V.W) (j : B.W → BC.W) (j' : C.W → BC.W) (m : A.W → V.W)
    (m' : BC.W → V.W) (hp : IsDisjointUnion p p') (hq : IsDisjointUnion q q')
    (hr : IsDisjointUnion r r') (hs : IsDisjointUnion s s') (hP : IsDisjointUnion P P')
    (hQ : IsDisjointUnion Q Q') (hR : IsDisjointUnion R R') (hS : IsDisjointUnion S S')
    (e₁ : q ∘ p = s) (e₂ : q ∘ p' = s' ∘ r) (e₃ : q' = s' ∘ r') (f₁ : Q ∘ P = S)
    (f₂ : Q ∘ P' = S' ∘ R) (f₃ : Q' = S' ∘ R')
    (hi : AB.IsDisjointUnionAlong A B p p' P P' i i')
    (hl : V.IsDisjointUnionAlong AB C q q' Q Q' l l')
    (hj : BC.IsDisjointUnionAlong B C r r' R R' j j')
    (hm : V.IsDisjointUnionAlong A BC s s' S S' m m'),
    l ∘ i = m → l ∘ i' = m' ∘ j → l' = m' ∘ j' →
    ∀ (x : (obj L₀).carrier) (y : (obj M₀).carrier) (z : (obj N₀).carrier),
      (mapTensor AB C V q q' Q Q' l l' hq hQ hl).hom.app
          ((tensor p p' hp).obj (x, y), z) ≫
        (tensor Q Q' hQ).map
          (X := ((map AB).toFunctor.obj ((tensor p p' hp).obj (x, y)),
            (map C).toFunctor.obj z))
          (Y := ((tensor P P' hP).obj ((map A).toFunctor.obj x, (map B).toFunctor.obj y),
            (map C).toFunctor.obj z))
          ((mapTensor A B AB p p' P P' i i' hp hP hi).hom.app (x, y), 𝟙 _) ≫
        (tensorAssoc P P' Q Q' R R' S S' hP hQ hR hS f₁ f₂ f₃).hom.app
          (((map A).toFunctor.obj x, (map B).toFunctor.obj y), (map C).toFunctor.obj z) =
      (map V).toFunctor.map
          ((tensorAssoc p p' q q' r r' s s' hp hq hr hs e₁ e₂ e₃).hom.app ((x, y), z)) ≫
        (mapTensor A BC V s s' S S' m m' hs hS hm).hom.app
          (x, (tensor r r' hr).obj (y, z)) ≫
        (tensor S S' hS).map
          (X := ((map A).toFunctor.obj x,
            (map BC).toFunctor.obj ((tensor r r' hr).obj (y, z))))
          (Y := ((map A).toFunctor.obj x,
            (tensor R R' hR).obj ((map B).toFunctor.obj y, (map C).toFunctor.obj z)))
          (𝟙 _, (mapTensor B C BC r r' R R' j j' hr hR hj).hom.app (y, z))
  /-- `mapTensor` is compatible with the right unit isomorphisms: `W = W ⊔ C` along `id` for a
  cylinder `C` on an empty manifold, whose value is the identity through `mapCylinder`. -/
  mapTensor_tensorRightUnit : ∀ {M N O : ClosedOrientedManifold.{u} n} (hO : IsEmpty O)
    (W : Cobordism M N) (C : Cobordism O O) (T : C.Trivialization) (hT : C.IsCylinderVia T)
    (i : O → M) (j : O → N) (l : C.W → W.W) (hi : IsDisjointUnion id i)
    (hj : IsDisjointUnion id j) (hW : W.IsDisjointUnionAlong W C id i id j id l)
    (x : (obj M).carrier),
    (mapTensor W C W id i id j id l hi hj hW).hom.app
        (x, (unitEquiv O hO).inverse.obj (ModuleCat.of k k)) ≫
      (tensor id j hj).map
        (X := ((map W).toFunctor.obj x,
          (map C).toFunctor.obj ((unitEquiv O hO).inverse.obj (ModuleCat.of k k))))
        (Y := ((map W).toFunctor.obj x, (unitEquiv O hO).inverse.obj (ModuleCat.of k k)))
        (𝟙 _, ((mapCylinder C T hT).hom : (map C).toFunctor ⟶ 𝟭 _).app _) ≫
      (tensorRightUnit hO j hj).hom.app ((map W).toFunctor.obj x) =
    (map W).toFunctor.map ((tensorRightUnit hO i hi).hom.app x)
  /-- `mapTensor` is compatible with the left unit isomorphisms: `W = C ⊔ W` along `id`. -/
  mapTensor_tensorLeftUnit : ∀ {M N O : ClosedOrientedManifold.{u} n} (hO : IsEmpty O)
    (W : Cobordism M N) (C : Cobordism O O) (T : C.Trivialization) (hT : C.IsCylinderVia T)
    (i : O → M) (j : O → N) (l : C.W → W.W) (hi : IsDisjointUnion i id)
    (hj : IsDisjointUnion j id) (hW : W.IsDisjointUnionAlong C W i id j id l id)
    (x : (obj M).carrier),
    (mapTensor C W W i id j id l id hi hj hW).hom.app
        ((unitEquiv O hO).inverse.obj (ModuleCat.of k k), x) ≫
      (tensor j id hj).map
        (X := ((map C).toFunctor.obj ((unitEquiv O hO).inverse.obj (ModuleCat.of k k)),
          (map W).toFunctor.obj x))
        (Y := ((unitEquiv O hO).inverse.obj (ModuleCat.of k k), (map W).toFunctor.obj x))
        (((mapCylinder C T hT).hom : (map C).toFunctor ⟶ 𝟭 _).app _, 𝟙 _) ≫
      (tensorLeftUnit hO j hj).hom.app ((map W).toFunctor.obj x) =
    (map W).toFunctor.map ((tensorLeftUnit hO i hi).hom.app x)
  /-- `mapTensor` is compatible with `mapCylinder`: a cylinder that is the union of two. -/
  mapTensor_mapCylinder : ∀ {M N P : ClosedOrientedManifold.{u} n} (C : Cobordism M M)
    (D : Cobordism N N) (V : Cobordism P P) (F : C.Trivialization) (G : D.Trivialization)
    (H : V.Trivialization) (hF : C.IsCylinderVia F) (hG : D.IsCylinderVia G)
    (hH : V.IsCylinderVia H) (a : M → P) (b : N → P) (i : C.W → V.W) (j : D.W → V.W)
    (hab : IsDisjointUnion a b) (hV : V.IsDisjointUnionAlong C D a b a b i j),
    i ∘ F = H ∘ Prod.map a id → j ∘ G = H ∘ Prod.map b id →
    ∀ (x : (obj M).carrier) (y : (obj N).carrier),
      (mapTensor C D V a b a b i j hab hab hV).hom.app (x, y) ≫
          (tensor a b hab).map (X := ((map C).toFunctor.obj x, (map D).toFunctor.obj y))
            (Y := (x, y))
            (((mapCylinder C F hF).hom : (map C).toFunctor ⟶ 𝟭 _).app x,
              ((mapCylinder D G hG).hom : (map D).toFunctor ⟶ 𝟭 _).app y) =
        ((mapCylinder V H hH).hom : (map V).toFunctor ⟶ 𝟭 _).app ((tensor a b hab).obj (x, y))

namespace CategoryTheory.Vect2

/-- A tensor product `C ⊠ D` of cocomplete `k`-linear categories: an object of `Vect₂(k)` with a
`k`-bilinear `⊠ : C × D ⥤ C ⊠ D` through which, for every cocomplete `k`-linear `E`, `k`-bilinear
functors `C × D ⥤ E` are cocontinuous `k`-linear functors `C ⊠ D ⥤ E`
(`Functor.IsTensorProduct`). Unique up to equivalence; existence is not asserted.
See more: Lurie, On the classification of topological field theories, Remark 1.2.7.
Catalogue: qt-con-tensor-product-of-cocomplete-k-linear-categories. -/
structure TensorProduct {K : Type u} [Field K] (A B : Vect2.{u, v} K) where
  /-- The category `C ⊠ D`. -/
  obj : Vect2.{u, v} K
  /-- The universal bilinear functor `⊠`. -/
  functor : A.carrier × B.carrier ⥤ obj.carrier
  isTensorProduct : functor.IsTensorProduct K

end CategoryTheory.Vect2
