import Canon.Geometry.Manifold.Bordism.SmoothCob.Monoidal
import Canon.AlgebraicTopology.TQFT.PushPull
import Canon.AlgebraicTopology.TQFT.PushPull.RiemannianBordism
import Canon.AlgebraicTopology.TQFT.Segal.Basic
import Canon.AlgebraicTopology.TQFT.Reflection.Wick

open Set CategoryTheory MonoidalCategory Manifold
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

universe u w

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

variable {n : ℕ}

namespace RiemannianCobordism

variable {Y₀ Y₁ : RiemannianClosedManifold.{u} n}

/-- `W ≈ W'`: an orientation-preserving isometry `W → W'` compatible with both ends.
See more: Freed, The cobordism hypothesis, p. 9, prose, unnumbered; generalized p. 10, prose.
Catalogue: qt-def-riemannian-bordism-category. -/
def Isometric (W W' : RiemannianCobordism Y₀ Y₁) : Prop :=
  ∃ φ : Diffeomorph (𝓑 n) (𝓑 n) W.W W'.W ∞, W.orientation.IsPreservedBy W'.orientation φ ∧
    φ ∘ W.inclIn = W'.inclIn ∧ φ ∘ W.inclOut = W'.inclOut ∧ ∀ x v v',
      W'.metric.inner (φ x) (mfderiv (𝓑 n) (𝓑 n) φ x v) (mfderiv (𝓑 n) (𝓑 n) φ x v') =
        W.metric.inner x v v'

/-- `W` has metric product collars: smooth injective `c₀`, `c₁` from `Yᵢ × [0, 1]`, starting at
the ends, pulling the metric back to `g_{Yᵢ} + ε² dt²` (so that bordisms glue smoothly).
See more: Freed, The cobordism hypothesis, p. 9, prose, unnumbered; generalized p. 10, prose.
Catalogue: qt-def-riemannian-bordism-category. -/
def IsCollared (W : RiemannianCobordism Y₀ Y₁) : Prop :=
  ∃ (ε : ℝ) (c₀ : Y₀.carrier × unitInterval → W.W) (c₁ : Y₁.carrier × unitInterval → W.W), 0 < ε ∧
    ContMDiff (𝓑 n) (𝓑 n) ∞ c₀ ∧ ContMDiff (𝓑 n) (𝓑 n) ∞ c₁ ∧ Function.Injective c₀ ∧
    Function.Injective c₁ ∧ (∀ y, c₀ (y, 0) = W.inclIn y) ∧ (∀ y, c₁ (y, 0) = W.inclOut y) ∧
    (∀ p v v', W.metric.inner (c₀ p) (mfderiv (𝓑 n) (𝓑 n) c₀ p v) (mfderiv (𝓑 n) (𝓑 n) c₀ p v') =
      Y₀.metric.inner p.1 v.1 v'.1 + ε ^ 2 * ⟪v.2, v'.2⟫_ℝ) ∧
    ∀ p v v', W.metric.inner (c₁ p) (mfderiv (𝓑 n) (𝓑 n) c₁ p v) (mfderiv (𝓑 n) (𝓑 n) c₁ p v') =
      Y₁.metric.inner p.1 v.1 v'.1 + ε ^ 2 * ⟪v.2, v'.2⟫_ℝ

end RiemannianCobordism

/-- A morphism `Y₀ → Y₁` of `Bord^Riem⟨n, n+1⟩`: a collared Riemannian bordism up to `Isometric`.
See more: Freed, The cobordism hypothesis, p. 9, prose, unnumbered; generalized p. 10, prose.
Catalogue: qt-def-riemannian-bordism-category. -/
def RiemannianCobordismClass (Y₀ Y₁ : RiemannianClosedManifold.{u} n) :=
  Quot fun W W' : {W : RiemannianCobordism Y₀ Y₁ // W.IsCollared} => W.1.Isometric W'.1

/-- The Riemannian bordism category `Bord^Riem⟨n, n+1⟩` (objects `RiemannianClosedManifold n`):
composition of classes, each composite the class of a collared isometric gluing, associative. It
has no identities (a semicategory): composing with any bordism adds length.
See more: Freed, The cobordism hypothesis, p. 9, prose, unnumbered; generalized p. 10, prose.
Catalogue: qt-def-riemannian-bordism-category. -/
structure RiemannianBordismCategory (n : ℕ) where
  /-- Composition, `W₁` then `W₂`. -/
  comp : ∀ {Y₀ Y₁ Y₂ : RiemannianClosedManifold.{u} n},
    RiemannianCobordismClass Y₀ Y₁ → RiemannianCobordismClass Y₁ Y₂ → RiemannianCobordismClass Y₀ Y₂
  exists_isGluing : ∀ {Y₀ Y₁ Y₂ : RiemannianClosedManifold.{u} n}
    (W₁ : {W : RiemannianCobordism Y₀ Y₁ // W.IsCollared})
    (W₂ : {W : RiemannianCobordism Y₁ Y₂ // W.IsCollared}),
    ∃ W, W₁.1.IsGluing W₂.1 W.1 ∧ comp (Quot.mk _ W₁) (Quot.mk _ W₂) = Quot.mk _ W
  assoc : ∀ {Y₀ Y₁ Y₂ Y₃ : RiemannianClosedManifold.{u} n} (f : RiemannianCobordismClass Y₀ Y₁)
    (g : RiemannianCobordismClass Y₁ Y₂) (h : RiemannianCobordismClass Y₂ Y₃),
    comp (comp f g) h = comp f (comp g h)

/-- `Z = Y ⊔ Y'` along `i`, `i'` as Riemannian manifolds: `IsDisjointUnion`, `i`, `i'` isometric.
See more: Freed, The cobordism hypothesis, equation (3.4), p. 9.
Catalogue: qt-def-riemannian-quantum-field-theory-as-a-symmetric-monoidal-func. -/
def RiemannianClosedManifold.IsDisjointUnion {Y Y' Z : RiemannianClosedManifold.{u} n}
    (i : Y.carrier → Z.carrier) (i' : Y'.carrier → Z.carrier) : Prop :=
  ClosedOrientedManifold.IsDisjointUnion (Y := Y.toClosedOrientedManifold)
    (Y' := Y'.toClosedOrientedManifold) (Z := Z.toClosedOrientedManifold) i i' ∧
  (∀ y v v', Z.metric.inner (i y) (mfderiv (𝓡 n) (𝓡 n) i y v) (mfderiv (𝓡 n) (𝓡 n) i y v') =
    Y.metric.inner y v v') ∧
  ∀ y v v', Z.metric.inner (i' y) (mfderiv (𝓡 n) (𝓡 n) i' y v) (mfderiv (𝓡 n) (𝓡 n) i' y v') =
    Y'.metric.inner y v v'

/-- `V = W ⊔ W'` over `Z₀ = Y₀ ⊔ Y₀'` (along `a`, `a'`) and `Z₁ = Y₁ ⊔ Y₁'` (along `b`, `b'`):
isometric orientation-preserving embeddings, complementary images, compatible with the ends.
See more: Freed, The cobordism hypothesis, equation (3.4), p. 9.
Catalogue: qt-def-riemannian-quantum-field-theory-as-a-symmetric-monoidal-func. -/
def RiemannianCobordism.IsDisjointUnion {Y₀ Y₁ Y₀' Y₁' Z₀ Z₁ : RiemannianClosedManifold.{u} n}
    (V : RiemannianCobordism Z₀ Z₁) (W : RiemannianCobordism Y₀ Y₁)
    (W' : RiemannianCobordism Y₀' Y₁') (a : Y₀.carrier → Z₀.carrier) (a' : Y₀'.carrier → Z₀.carrier)
    (b : Y₁.carrier → Z₁.carrier) (b' : Y₁'.carrier → Z₁.carrier) : Prop :=
  ∃ (k : W.W → V.W) (k' : W'.W → V.W), IsSmoothEmbedding (𝓑 n) (𝓑 n) ∞ k ∧
    IsSmoothEmbedding (𝓑 n) (𝓑 n) ∞ k' ∧ W.orientation.IsPreservedBy V.orientation k ∧
    W'.orientation.IsPreservedBy V.orientation k' ∧ IsCompl (range k) (range k') ∧
    k ∘ W.inclIn = V.inclIn ∘ a ∧ k' ∘ W'.inclIn = V.inclIn ∘ a' ∧ k ∘ W.inclOut = V.inclOut ∘ b ∧
    k' ∘ W'.inclOut = V.inclOut ∘ b' ∧
    (∀ x v v', V.metric.inner (k x) (mfderiv (𝓑 n) (𝓑 n) k x v) (mfderiv (𝓑 n) (𝓑 n) k x v') =
      W.metric.inner x v v') ∧
    ∀ x v v', V.metric.inner (k' x) (mfderiv (𝓑 n) (𝓑 n) k' x v) (mfderiv (𝓑 n) (𝓑 n) k' x v') =
      W'.metric.inner x v v'

open RiemannianClosedManifold (IsDisjointUnion) in
/-- An `(n+1)`-dimensional (Riemannian) QFT, a homomorphism `F : Bord^Riem⟨n, n+1⟩ → Hilb`: Hilbert
spaces `F(Y)`, bounded maps `F(X)` (not contractions: `F(circle of length τ) = Tr e^{-τH/ℏ}`),
`F(X₁ then X₂) = F(X₂) ∘ F(X₁)`, a unitary `F(Z) ≅ F(Y) ⊗ F(Y')` for each isometric `Z = Y ⊔ Y'`,
natural in disjoint unions of bordisms, symmetric (swapping the summands is the braiding) and
associative (the associator), and `F(∅) ≅ ℂ`, unital for `Y = Y ⊔ ∅` and `Y = ∅ ⊔ Y` (the unitors),
with `F(∅ → ∅) = id` (an empty bordism acts as the identity of `F(∅) ≅ ℂ`).
See more: Freed, The cobordism hypothesis, equation (3.4), p. 9; equation (3.5), p. 10.
See more: Freed–Hopkins–Teleman, Consistent orientation of moduli spaces, §1, unnumbered.
Catalogue: qt-def-riemannian-quantum-field-theory-as-a-symmetric-monoidal-func. -/
structure RiemannianQFT (B : RiemannianBordismCategory.{u} n) where
  /-- The state space `F(Y)`. -/
  space : RiemannianClosedManifold.{u} n → Hil.{w}
  /-- The map `F(X)` of a bordism class. -/
  map : ∀ {Y₀ Y₁}, RiemannianCobordismClass Y₀ Y₁ → (space Y₀ →L[ℂ] space Y₁)
  map_comp : ∀ {Y₀ Y₁ Y₂} (f : RiemannianCobordismClass Y₀ Y₁) (g : RiemannianCobordismClass Y₁ Y₂),
    map (B.comp f g) = (map g).comp (map f)
  /-- The unitary `F(Y ⊔ Y') ≅ F(Y) ⊗ F(Y')`. -/
  tensorIso : ∀ {Y Y' Z : RiemannianClosedManifold.{u} n} {i : Y.carrier → Z.carrier}
    {i' : Y'.carrier → Z.carrier}, IsDisjointUnion i i' →
    (space Z ≃ₗᵢ[ℂ] (space Y ⊗ space Y' : Hil.{w}))
  /-- The unitary `F(∅) ≅ ℂ`. -/
  unitIso : ∀ Y : RiemannianClosedManifold.{u} n, IsEmpty Y.carrier →
    (space Y ≃ₗᵢ[ℂ] (𝟙_ Hil.{w} : Hil.{w}))
  /-- `F(∅ → ∅) = id`: an empty collared bordism `E` commutes with the unitaries `F(∅) ≅ ℂ`. -/
  unitIso_map : ∀ {Y₀ Y₁ : RiemannianClosedManifold.{u} n} (hY₀ : IsEmpty Y₀.carrier)
    (hY₁ : IsEmpty Y₁.carrier) (E : {E : RiemannianCobordism Y₀ Y₁ // E.IsCollared}),
    IsEmpty E.1.W → ∀ z, unitIso Y₁ hY₁ (map (Quot.mk _ E) z) = unitIso Y₀ hY₀ z
  map_tensor : ∀ {Y₀ Y₁ Y₀' Y₁' Z₀ Z₁ : RiemannianClosedManifold.{u} n} {a a' b b'}
    (h₀ : IsDisjointUnion a a') (h₁ : IsDisjointUnion b b')
    (V : {V : RiemannianCobordism Z₀ Z₁ // V.IsCollared}) (W : {W : RiemannianCobordism Y₀ Y₁ //
    W.IsCollared}) (W' : {W : RiemannianCobordism Y₀' Y₁' // W.IsCollared}),
    V.1.IsDisjointUnion W.1 W'.1 a a' b b' →
    ∀ z, tensorIso h₁ (map (Quot.mk _ V) z) =
      Hil.tensorHomL (map (Quot.mk _ W)) (map (Quot.mk _ W')) (tensorIso h₀ z)
  tensorIso_comm : ∀ {Y Y' Z : RiemannianClosedManifold.{u} n} {i : Y.carrier → Z.carrier}
    {i' : Y'.carrier → Z.carrier} (h : IsDisjointUnion i i') (h' : IsDisjointUnion i' i) z,
    tensorIso h' z = Hil.braidingEquiv _ _ (tensorIso h z)
  /-- `Z = (Y ⊔ Y') ⊔ Y''` (through `W`) and `Z = Y ⊔ (Y' ⊔ Y'')` (through `V`) with the same
  summands: the two unitaries to `F(Y) ⊗ F(Y') ⊗ F(Y'')` differ by the associator. -/
  tensorIso_assoc : ∀ {Y Y' Y'' W V Z : RiemannianClosedManifold.{u} n} {j : Y.carrier → W.carrier}
    {j' : Y'.carrier → W.carrier} {k : W.carrier → Z.carrier} {k'' : Y''.carrier → Z.carrier}
    {l' : Y'.carrier → V.carrier} {l'' : Y''.carrier → V.carrier} {m : Y.carrier → Z.carrier}
    {m' : V.carrier → Z.carrier} (hW : IsDisjointUnion j j') (hZ : IsDisjointUnion k k'')
    (hV : IsDisjointUnion l' l'') (hZ' : IsDisjointUnion m m'), k ∘ j = m → k ∘ j' = m' ∘ l' →
      k'' = m' ∘ l'' → ∀ z, Hil.associatorEquiv _ _ _
        (Hil.tensorHomL (tensorIso hW).toLinearIsometry.toContinuousLinearMap
          (ContinuousLinearMap.id ℂ _) (tensorIso hZ z)) =
        Hil.tensorHomL (ContinuousLinearMap.id ℂ _)
          (tensorIso hV).toLinearIsometry.toContinuousLinearMap (tensorIso hZ' z)
  /-- For `Y = Y ⊔ E`, `E` empty: `tensorIso = (id ⊗ unitIso⁻¹) ∘ ρ⁻¹` (the right unitor). -/
  tensorIso_unit_right : ∀ {Y E : RiemannianClosedManifold.{u} n} {i' : E.carrier → Y.carrier}
    (h : IsDisjointUnion id i') (hE : IsEmpty E.carrier) y, tensorIso h y =
      Hil.tensorHomL (ContinuousLinearMap.id ℂ _)
        (unitIso E hE).symm.toLinearIsometry.toContinuousLinearMap
        ((Hil.rightUnitorEquiv _).symm y)
  /-- For `Y = E ⊔ Y`, `E` empty: `tensorIso = (unitIso⁻¹ ⊗ id) ∘ λ⁻¹` (the left unitor). -/
  tensorIso_unit_left : ∀ {Y E : RiemannianClosedManifold.{u} n} {i : E.carrier → Y.carrier}
    (h : IsDisjointUnion i id) (hE : IsEmpty E.carrier) y, tensorIso h y =
      Hil.tensorHomL (unitIso E hE).symm.toLinearIsometry.toContinuousLinearMap
        (ContinuousLinearMap.id ℂ _) ((Hil.leftUnitorEquiv _).symm y)

/-- The evaluation `ev_M : M̄ ⊔ M → ∅` in `SmoothCob n` (that is `Cob(n + 1)`): the class of the
cylinder `M × [0, 1]`, all of its boundary incoming, `M × 0` the summand `M` and `M × 1` the
summand `M̄`.
Despite the prefix `DisjointUnionMonoidal` of its name, the declaration binds no such
structure; it speaks of `SmoothCob n`.
See more: Lurie, On the classification of topological field theories, Remark 1.1.7(b).
See more: Lurie, On the classification of topological field theories, Remark 1.1.7.
Catalogue: qt-def-evaluation-map-duality. -/
def ClosedOrientedManifold.DisjointUnionMonoidal.IsEvaluation (M : ClosedOrientedManifold.{u} n)
    (f : (SmoothCob.mk ({ M with orientation := M.orientation.neg } : ClosedOrientedManifold.{u} n)
      ⊗ SmoothCob.mk M : SmoothCob.{u} n) ⟶ 𝟙_ (SmoothCob.{u} n)) : Prop :=
  ∃ W : Cobordism _ _, W.toClass = f ∧ ∃ F : Diffeomorph (𝓑 n) (𝓑 n) (M × unitInterval) W.W ∞,
    ∀ y, F (y, 0) = W.inclIn (Sum.inr y) ∧ F (y, 1) = W.inclIn (Sum.inl y)

namespace ComplementaryLemmas

open ClosedOrientedManifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- A closed oriented `n`-manifold with a smooth map to `X`. -/
structure MappedManifold (n : ℕ) (I : ModelWithCorners ℝ E H) (X : Type*) [TopologicalSpace X]
    [ChartedSpace H X] where
  /-- The manifold `Y`. -/
  toManifold : ClosedOrientedManifold.{u} n
  /-- The map `Y → X`. -/
  map : C^∞⟮𝓡 n, toManifold; I, X⟯

/-- The manifold `C` is the disjoint union of `A` and `B` along `i` and `i'`, and its map to `X`
restricts to those of `A` and `B`. -/
def MappedManifold.IsDisjointUnion {A B C : MappedManifold.{u} n I X}
    (i : A.toManifold → C.toManifold) (i' : B.toManifold → C.toManifold) : Prop :=
  ClosedOrientedManifold.IsDisjointUnion i i' ∧ C.map ∘ i = A.map ∧ C.map ∘ i' = B.map

/-- A bordism from `A` to `B` with a smooth map to `X` that restricts to the maps of `A` and `B`. -/
structure MappedCobordism (A B : MappedManifold.{u} n I X) extends
    Cobordism A.toManifold B.toManifold where
  /-- The map to `X`. -/
  map : C^∞⟮𝓑 n, W; I, X⟯
  map_comp_inclIn : map ∘ inclIn = A.map
  map_comp_inclOut : map ∘ inclOut = B.map

namespace MappedCobordism

variable {A B C D A' B' : MappedManifold.{u} n I X}

/-- An orientation-preserving diffeomorphism from `P` to `Q` keeps the ends and the maps to `X`. -/
def Diffeomorphic (P Q : MappedCobordism A B) : Prop :=
  ∃ φ : Diffeomorph (𝓑 n) (𝓑 n) P.W Q.W ∞, P.orientation.IsPreservedBy Q.orientation φ ∧
    φ ∘ P.inclIn = Q.inclIn ∧ φ ∘ P.inclOut = Q.inclOut ∧ Q.map ∘ φ = P.map

/-- `P` is the cylinder `A × [0, 1]`, with the map to `X` constant along `[0, 1]`. -/
def IsCylinder (P : MappedCobordism A A) : Prop :=
  ∃ φ : Diffeomorph (𝓑 n) (𝓑 n) (A.toManifold × unitInterval) P.W ∞,
    (∀ y, φ (y, 0) = P.inclIn y ∧ φ (y, 1) = P.inclOut y) ∧ ∀ y t, P.map (φ (y, t)) = A.map y

/-- `R` is glued from `P` and `Q`, and its map to `X` restricts to those of `P` and `Q`. -/
def IsGluing (P : MappedCobordism A B) (Q : MappedCobordism B C) (R : MappedCobordism A C) :
    Prop :=
  ∃ j₁ j₂, P.IsGluedVia Q.toCobordism R.toCobordism j₁ j₂ ∧ R.map ∘ j₁ = P.map ∧
    R.map ∘ j₂ = Q.map

/-- `R` is the disjoint union of `P` and `Q`, whose ends lie in those of `R` along `a`, `a'`, `b`
and `b'`, and its map to `X` restricts to those of `P` and `Q`. -/
def IsDisjointUnion (R : MappedCobordism C D) (P : MappedCobordism A B)
    (Q : MappedCobordism A' B') (a : A.toManifold → C.toManifold)
    (a' : A'.toManifold → C.toManifold) (b : B.toManifold → D.toManifold)
    (b' : B'.toManifold → D.toManifold) : Prop :=
  ∃ (k : P.W → R.W) (k' : Q.W → R.W), IsSmoothEmbedding (𝓑 n) (𝓑 n) ∞ k ∧
    IsSmoothEmbedding (𝓑 n) (𝓑 n) ∞ k' ∧ P.orientation.IsPreservedBy R.orientation k ∧
    Q.orientation.IsPreservedBy R.orientation k' ∧ IsCompl (range k) (range k') ∧
    k ∘ P.inclIn = R.inclIn ∘ a ∧ k' ∘ Q.inclIn = R.inclIn ∘ a' ∧
    k ∘ P.inclOut = R.inclOut ∘ b ∧ k' ∘ Q.inclOut = R.inclOut ∘ b' ∧
    R.map ∘ k = P.map ∧ R.map ∘ k' = Q.map

end MappedCobordism

end ComplementaryLemmas

open ComplementaryLemmas in
/-- A functorial field theory in dimension `n + 1` whose bordisms carry smooth maps to a target
manifold `X` (a sigma model): a symmetric monoidal functor from these bordisms to Hilbert spaces.

* A closed manifold `A` with a map to `X` has a Hilbert space `space A`, and a bordism `P` from `A`
  to `B` has a bounded map `amplitude P`.  It depends on the diffeomorphism class of `P` only, is
  the identity for a cylinder along which the map to `X` does not change, and is multiplicative
  when bordisms are glued.
* The space of a disjoint union is the tensor product, by `tensorIso`, and that of the empty
  manifold is `ℂ`, by `unitIso`.  These unitaries commute with the amplitudes of disjoint unions of
  bordisms and of the empty bordism, with exchanging and regrouping the summands, and with leaving
  out an empty one.

So a closed bordism with a map to `X` has a number as its partition function.

See more: grady-pavlov-extended-field-theories-local p.2 -/
structure SigmaModelFieldTheory (n : ℕ) {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (X : Type*) [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] where
  /-- The state space of a closed manifold with a map to `X`. -/
  space : MappedManifold.{u} n I X → Hil.{u}
  /-- The amplitude of a bordism with a map to `X`. -/
  amplitude : ∀ {A B : MappedManifold.{u} n I X}, MappedCobordism A B → (space A →L[ℂ] space B)
  amplitude_congr : ∀ {A B : MappedManifold.{u} n I X} {P Q : MappedCobordism A B},
    P.Diffeomorphic Q → amplitude P = amplitude Q
  amplitude_cylinder : ∀ {A : MappedManifold.{u} n I X} {P : MappedCobordism A A}, P.IsCylinder →
    amplitude P = ContinuousLinearMap.id ℂ _
  amplitude_glue : ∀ {A B C : MappedManifold.{u} n I X} {P : MappedCobordism A B}
    {Q : MappedCobordism B C} {R : MappedCobordism A C}, P.IsGluing Q R →
      amplitude R = (amplitude Q).comp (amplitude P)
  /-- The unitary `H(A ⊔ B) ≅ H(A) ⊗ H(B)`. -/
  tensorIso : ∀ {A B C : MappedManifold.{u} n I X} {i : A.toManifold → C.toManifold}
    {i' : B.toManifold → C.toManifold}, MappedManifold.IsDisjointUnion i i' →
      (space C ≃ₗᵢ[ℂ] (space A ⊗ space B : Hil.{u}))
  /-- The unitary `H(∅) ≅ ℂ`. -/
  unitIso : ∀ A : MappedManifold.{u} n I X, IsEmpty A.toManifold →
    (space A ≃ₗᵢ[ℂ] (𝟙_ Hil.{u} : Hil.{u}))
  /-- The amplitude of a disjoint union of bordisms is the tensor product of the amplitudes. -/
  amplitude_tensor : ∀ {A B A' B' C D : MappedManifold.{u} n I X} {a a' b b'}
    (h₀ : MappedManifold.IsDisjointUnion a a') (h₁ : MappedManifold.IsDisjointUnion b b')
    {R : MappedCobordism C D} {P : MappedCobordism A B} {Q : MappedCobordism A' B'},
    R.IsDisjointUnion P Q a a' b b' → ∀ z, tensorIso h₁ (amplitude R z) =
      Hil.tensorHomL (amplitude P) (amplitude Q) (tensorIso h₀ z)
  /-- The amplitude of the empty bordism is the identity of `ℂ`. -/
  amplitude_empty : ∀ {A B : MappedManifold.{u} n I X} (hA : IsEmpty A.toManifold)
    (hB : IsEmpty B.toManifold) {P : MappedCobordism A B}, IsEmpty P.W →
    ∀ z, unitIso B hB (amplitude P z) = unitIso A hA z
  /-- Exchanging the summands is the symmetry of the tensor product. -/
  tensorIso_comm : ∀ {A B C : MappedManifold.{u} n I X} {i : A.toManifold → C.toManifold}
    {i' : B.toManifold → C.toManifold} (h : MappedManifold.IsDisjointUnion i i')
    (h' : MappedManifold.IsDisjointUnion i' i) z,
    tensorIso h' z = Hil.braidingEquiv _ _ (tensorIso h z)
  /-- For `F = D ⊔ C`, `D = A ⊔ B`, and `F = A ⊔ G`, `G = B ⊔ C`, with the same embeddings of `A`,
  `B` and `C`, the two unitaries differ by the associator of the tensor product. -/
  tensorIso_assoc : ∀ {A B C D G F : MappedManifold.{u} n I X} {j : A.toManifold → D.toManifold}
    {j' : B.toManifold → D.toManifold} {k : D.toManifold → F.toManifold}
    {k' : C.toManifold → F.toManifold} {l : B.toManifold → G.toManifold}
    {l' : C.toManifold → G.toManifold} {m : A.toManifold → F.toManifold}
    {m' : G.toManifold → F.toManifold} (hD : MappedManifold.IsDisjointUnion j j')
    (hF : MappedManifold.IsDisjointUnion k k') (hG : MappedManifold.IsDisjointUnion l l')
    (hF' : MappedManifold.IsDisjointUnion m m'), k ∘ j = m → k ∘ j' = m' ∘ l → k' = m' ∘ l' →
      ∀ z, Hil.associatorEquiv _ _ _
        (Hil.tensorHomL (tensorIso hD).toLinearIsometry.toContinuousLinearMap
          (ContinuousLinearMap.id ℂ _) (tensorIso hF z)) =
        Hil.tensorHomL (ContinuousLinearMap.id ℂ _)
          (tensorIso hG).toLinearIsometry.toContinuousLinearMap (tensorIso hF' z)
  /-- For `A = A ⊔ B` with `B` empty, the unitary is the right unitor of the tensor product. -/
  tensorIso_unit : ∀ {A B : MappedManifold.{u} n I X} {i' : B.toManifold → A.toManifold}
    (h : MappedManifold.IsDisjointUnion id i') (hB : IsEmpty B.toManifold) z, tensorIso h z =
      Hil.tensorHomL (ContinuousLinearMap.id ℂ _)
        (unitIso B hB).symm.toLinearIsometry.toContinuousLinearMap
        ((Hil.rightUnitorEquiv _).symm z)

/-- `X : Y₀ → Y₁` is a line segment of length `t > 0`: a smooth injective unit-speed `τ : X → ℝ`
onto `[0, t]`, `0` on the incoming and `t` on the outgoing end.
See more: Dijkgraaf, A geometrical approach to two-dimensional CFT (thesis), §3.2, p. 29, prose.
Catalogue: qt-con-quantum-mechanics-as-a-0-1-dimensional-functorial-field-theo. -/
def RiemannianCobordism.IsSegment {Y₀ Y₁ : RiemannianClosedManifold.{u} 0}
    (X : RiemannianCobordism Y₀ Y₁) (t : ℝ) : Prop :=
  0 < t ∧ ∃ τ : X.W → ℝ, ContMDiff (𝓑 0) 𝓘(ℝ) ∞ τ ∧ Function.Injective τ ∧ range τ = Icc 0 t ∧
    (∀ y, τ (X.inclIn y) = 0) ∧ (∀ y, τ (X.inclOut y) = t) ∧
    ∀ x v, X.metric.inner x v v = (@id ℝ (mfderiv (𝓑 0) 𝓘(ℝ) τ x v)) ^ 2

open Classical in
/-- Quantum mechanics as a `0+1`-dimensional field theory `F` on `Bord^Riem⟨0, 1⟩`: the evolution
operator `Φ_t = F(X)` on `H = F(pt)` for a segment `X : pt → pt` of length `t` (segments of one
length are isometric rel ends); `0` when there is none: for `t ≤ 0`, and for every `t` unless `pt`
is a single point (junk value).
See more: Dijkgraaf, A geometrical approach to two-dimensional CFT (thesis), §3.2, p. 29, prose.
Catalogue: qt-con-quantum-mechanics-as-a-0-1-dimensional-functorial-field-theo. -/
def RiemannianQFT.evolution {B : RiemannianBordismCategory.{u} 0} (F : RiemannianQFT.{u, w} B)
    (pt : RiemannianClosedManifold.{u} 0) (t : ℝ) : F.space pt →L[ℂ] F.space pt :=
  if h : ∃ X : {X : RiemannianCobordism pt pt // X.IsCollared}, X.1.IsSegment t then
    F.map (Quot.mk _ h.choose) else 0

/-- The vacuum expectation value `⟨Ω, U_{t_k} O_k ⋯ U_{t_1} O_1 U_{t_0} Ω⟩` of the insertions
`O_1, …, O_k` (here `O 0, …, O (k-1)`) separated by the evolutions `U_t = e^{-itH/ℏ}`.
See more: Freed, The cobordism hypothesis, equation (3.2), p. 8 (Figure 6, p. 9).
Catalogue: qt-con-vacuum-expectation-value-n-point-function-in-quantum-mechani. -/
def QuantumMechanicalSystem.vacuumExpectation {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (Q : QuantumMechanicalSystem H) (Ω : H) {k : ℕ} (O : Fin k → H →L[ℂ] H)
    (t : Fin (k + 1) → ℝ) : ℂ :=
  ⟪Ω, ((List.ofFn fun i : Fin k => (Q.evolution (t i.succ) : H →L[ℂ] H) * O i).reverse.prod *
    (Q.evolution (t 0) : H →L[ℂ] H)) Ω⟫_ℂ

/-- Operator insertion (3.6) at a finite radius: `X'` is a bordism with small balls removed, its
incoming end `Z = S ⊔ Y₀`, `S` the spheres; `v ∈ V = F(S)` gives `F(X')(v ⊗ -) : F(Y₀) → F(Y₁)`.
See more: Freed, The cobordism hypothesis, p. 10, prose; equation (3.6).
Catalogue: qt-con-local-operator-insertion-in-a-topological-field-theory. -/
def RiemannianQFT.insertion {B : RiemannianBordismCategory.{u} n} (F : RiemannianQFT.{u, w} B)
    {S Y₀ Z Y₁ : RiemannianClosedManifold.{u} n} {i : S.carrier → Z.carrier}
    {i' : Y₀.carrier → Z.carrier} (hZ : RiemannianClosedManifold.IsDisjointUnion i i')
    (X' : RiemannianCobordismClass Z Y₁) : F.space S →L[ℂ] F.space Y₀ →L[ℂ] F.space Y₁ :=
  ContinuousLinearMap.compL ℂ (F.space Y₀) _ (F.space Y₁)
    (F.map X' ∘L (F.tensorIso hZ).symm.toLinearIsometry.toContinuousLinearMap) ∘L
      Hil.tmulL (F.space S) (F.space Y₀)

/-- The Planck length `ℓ_P = √(ℏ G / c³)` of Planck's constant `ℏ`, Newton's constant `G` and the
speed of light `c`; `ℏ c / ℓ_P = √(ℏ c⁵ / G)` is the Planck energy.
See more: Dijkgraaf, A geometrical approach to two-dimensional CFT (thesis), p. 1, prose, eq. (1.1).
Catalogue: qt-def-planck-length. -/
def planckLength (ℏ G c : ℝ) : ℝ :=
  √(ℏ * G / c ^ 3)
