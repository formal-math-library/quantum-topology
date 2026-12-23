import Canon.AlgebraicTopology.SimplicialSpace.Rezk.MappingSpace
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Basic

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open MonoidalClosed.FunctorCategory

namespace SSet

/-- `E(m) = discnerve I[m]`: the discrete nerve of the codiscrete groupoid `I[m]` on
`{0, …, m}`, functorial in `[m]`; `E = E(1)`.
See more: Rezk, A model for the homotopy theory of homotopy theory, §14, unnumbered (p. 32, prose).
Catalogue: ht-not-e-m-discnerve-i-m. -/
def codiscreteSpace : SimplexCategory ⥤ SimplicialObject SSet.{u} :=
  codiscreteSimplex ⋙ discreteSpace

/-- The alternating word `xyxy⋯` of length `k + 1`, a `k`-simplex of the nerve of `I[1]`.
See more: Rezk, A model for the homotopy theory of homotopy theory, §11, unnumbered (before
Proposition 11.1).
Catalogue: ht-con-filtration-e-k-of-e-discnerve-i-1. -/
def alternatingWord (k : ℕ) : (codiscreteSimplex.{u}.obj ⦋1⦌) _⦋k⦌ :=
  Codiscrete.equivFun.symm fun j => ULift.up ⟨j.val % 2, Nat.mod_lt _ two_pos⟩

/-- `E(k) ⊆ E`: the smallest subobject of `E = discnerve I[1]` containing the alternating word of
length `k + 1`; `F(1) ≈ E(1) ⊆ E(2) ⊆ ⋯ ⊆ E`.
See more: Rezk, A model for the homotopy theory of homotopy theory, §11, unnumbered (before
Proposition 11.1).
Catalogue: ht-con-filtration-e-k-of-e-discnerve-i-1. -/
def isoFiltration (k : ℕ) : (codiscreteSimplex.{u}.obj ⦋1⦌).Subcomplex :=
  Subcomplex.ofSimplex (alternatingWord k)

/-- `σ_k : F(k) ⟶ E`, the map classifying the alternating word `xyx⋯` of length `k + 1`.
See more: Rezk, A model for the homotopy theory of homotopy theory, §11.7, unnumbered (before
Lemma 11.10).
Catalogue: ht-con-the-subobject-h-k-f-k. -/
def alternatingMap (k : ℕ) :
    representableSpace.obj ⦋k⦌ ⟶ discreteSpace.obj (codiscreteSimplex.{u}.obj ⦋1⦌) :=
  discreteSpace.map (yonedaEquiv.symm (alternatingWord k))

namespace stdSimplex

/-- `H(k) ⊆ F(k)`: the largest subobject of `F(k)` not containing the point `d₀ι`, the face
`{1, …, k}`. It is Mathlib's horn `Λ[k, 0]` (for `k ≥ 1`, `A ≤ Λ[k, 0] ↔ ¬ face {0}ᶜ ≤ A`; at
`k = 0` both are `⊥`), so it is defined as that horn.
See more: Rezk, A model for the homotopy theory of homotopy theory, §11.7, unnumbered (before
Lemma 11.10).
Catalogue: ht-con-the-subobject-h-k-f-k. -/
abbrev rezkH (k : ℕ) : (Δ[k] : SSet.{u}).Subcomplex :=
  Λ[k, 0]

/-- `C(k) ⊆ F(k)`: the largest subobject of `F(k)` not containing the point `d₀d₀ι`, the face
`{2, …, k}`.
See more: Rezk, A model for the homotopy theory of homotopy theory, §11.7, unnumbered (before
Lemma 11.10).
Catalogue: ht-con-the-subobject-c-k-f-k-and-the-decomposition-h-k-c-k-d-1-f-k. -/
def rezkC (k : ℕ) : (Δ[k] : SSet.{u}).Subcomplex :=
  sSup {A | ¬ face {0, 1}ᶜ ≤ A}

end stdSimplex

end SSet

namespace CategoryTheory.SimplicialObject

open SSet

/-- The mapping space `Map_sS(X, W) = (W^X)_0 = ((ihom X).obj W).obj (op ⦋0⦌)` of simplicial
spaces, for the pointwise cartesian closed structure (Rezk §2: `Map_sS(X, W) ≈ (W^X)_0`). Named so
that downstream code never re-synthesises `MonoidalClosed SSet` (at `SSet.{0}` a fresh synthesis
finds an instance not definitionally equal to the one used here).
See more: Rezk, A model for the homotopy theory of homotopy theory, §11.7, unnumbered (before
Lemma 11.10).
Catalogue: ht-def-the-hoequiv-subspace-of-a-mapping-space-map-ss-x-w. -/
noncomputable def functionComplex (X W : SimplicialObject SSet.{u}) : SSet.{u} :=
  ((ihom X).obj W).obj (op ⦋0⦌)

/-- `f^* : Map_sS(B, W) ⟶ Map_sS(A, W)`, restriction along `f : A ⟶ B` (`γ^*` for `γ : F(1) ⟶ X`).
See more: Rezk, A model for the homotopy theory of homotopy theory, §11.7, unnumbered (before
Lemma 11.10).
Catalogue: ht-def-the-hoequiv-subspace-of-a-mapping-space-map-ss-x-w. -/
noncomputable def functionComplex.pre {A B : SimplicialObject SSet.{u}} (f : A ⟶ B)
    (W : SimplicialObject SSet.{u}) : functionComplex B W ⟶ functionComplex A W :=
  ((MonoidalClosed.pre f).app W).app (op ⦋0⦌)

/-- `Map_sS(F(k), W) ⟶ W_k`: evaluation at the top simplex `ι` of `F(k)`, the map of Rezk's
`Map_sS(F(k), W) ≈ W_k`.
See more: Rezk, A model for the homotopy theory of homotopy theory, §11.7, unnumbered (before
Lemma 11.10).
Catalogue: ht-def-the-hoequiv-subspace-of-a-mapping-space-map-ss-x-w. -/
noncomputable def mapSpaceEval (W : SimplicialObject SSet.{u}) (k : ℕ) :
    functionComplex (representableSpace.{u}.obj ⦋k⦌) W ⟶ W.obj (op ⦋k⦌) :=
  lift (SSet.const (by exact SSet.yonedaEquiv (X := Δ[k]) (n := ⦋k⦌) (𝟙 _)) :
      _ ⟶ (representableSpace.{u}.obj ⦋k⦌).obj (op ⦋k⦌))
      (((ihom _).obj W).map (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0).op) ≫
    ((ihom.ev _).app W).app (op ⦋k⦌)

/-- `Map_sS(X, W)_hoequiv`: the simplices `x` of `Map_sS(X, W)` with `γ^* x ∈ W_hoequiv ⊆ W_1`
for every `γ : F(1) ⟶ X`.
See more: Rezk, A model for the homotopy theory of homotopy theory, §11.7, unnumbered (before
Lemma 11.10).
Catalogue: ht-def-the-hoequiv-subspace-of-a-mapping-space-map-ss-x-w. -/
noncomputable def hoEquivFunctionComplex (X W : SimplicialObject SSet.{u}) :
    (functionComplex X W).Subcomplex :=
  ⨅ γ : representableSpace.{u}.obj ⦋1⦌ ⟶ X,
    W.hoEquivSpace.preimage (functionComplex.pre γ W ≫ mapSpaceEval W 1)

/-- A categorical homotopy from `f` to `g`: a map `H : U × E ⟶ V` restricting to `f` along
`i₀ : F(0) ⟶ E` (the object `x`) and to `g` along `i₁` (the object `y`).
See more: Rezk, A model for the homotopy theory of homotopy theory, §13.1, unnumbered.
Catalogue: ht-def-categorical-homotopy-between-maps-of-segal-spaces. -/
structure CategoricalHomotopy {U V : SimplicialObject SSet.{u}} (f g : U ⟶ V) where
  /-- The map `H : U × E ⟶ V`. -/
  hom : U ⊗ codiscreteSpace.obj ⦋1⦌ ⟶ V
  /-- `H ∘ (1 × i₀) = f`. -/
  hom_zero : U ◁ codiscreteSpace.map (SimplexCategory.δ 1) ≫ hom = fst _ _ ≫ f
  /-- `H ∘ (1 × i₁) = g`. -/
  hom_one : U ◁ codiscreteSpace.map (SimplexCategory.δ 0) ≫ hom = fst _ _ ≫ g

/-- `g : U ⟶ V` is a categorical equivalence: there are `f, h : V ⟶ U` and categorical
homotopies `gf ∼ 1_V` and `hg ∼ 1_U`.
See more: Rezk, A model for the homotopy theory of homotopy theory, §13.3, unnumbered.
Catalogue: ht-def-categorical-equivalence-of-segal-spaces. -/
def IsCategoricalEquivalence {U V : SimplicialObject SSet.{u}} (g : U ⟶ V) : Prop :=
  ∃ f h : V ⟶ U, Nonempty (CategoricalHomotopy (f ≫ g) (𝟙 V)) ∧
    Nonempty (CategoricalHomotopy (g ≫ h) (𝟙 U))

/-- The map `map_U(x, x') ⟶ map_V(fx, fx')` induced by `f : U ⟶ V` on mapping spaces.
See more: Rezk, A model for the homotopy theory of homotopy theory, §7.4, unnumbered.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 1.11.
Catalogue: ht-def-dwyer-kan-equivalence-2. -/
def mappingSpaceMap {U V : SimplicialObject SSet.{u}} (f : U ⟶ V) (x x' : (U _⦋0⦌) _⦋0⦌) :
    (U.mappingSpace x x' : SSet.{u}) ⟶
      V.mappingSpace ((f.app _).app _ x) ((f.app _).app _ x') :=
  Subcomplex.lift ((U.mappingSpace x x').ι ≫ f.app (op ⦋1⦌)) (by
    have key : ∀ y : (U _⦋0⦌) _⦋0⦌, Subcomplex.ofSimplex y ≤
        (Subcomplex.ofSimplex ((f.app _).app _ y)).preimage (f.app _) := fun y => by
      rw [← Subcomplex.image_le_iff, Subcomplex.image_ofSimplex]
    rw [← Subcomplex.image_eq_range, Subcomplex.image_le_iff]
    simp only [mappingSpace, Subcomplex.preimage_min, ← Subcomplex.preimage_comp,
      SimplicialObject.δ, ← f.naturality]
    simp only [Subcomplex.preimage_comp]
    exact inf_le_inf (fun n σ h => key x n h) (fun n σ h => key x' n h))

/-- `f : U ⟶ V` is a Dwyer–Kan equivalence: every `map_U(x, x') ⟶ map_V(fx, fx')` is a weak
equivalence, and `Ho f` is an equivalence: every object `y` of `V` admits a homotopy equivalence
`fx ⟶ y` (essential surjectivity, which with the first condition is the equivalence of `Ho f`).
See more: Rezk, A model for the homotopy theory of homotopy theory, §7.4, unnumbered.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 1.11.
Catalogue: ht-def-dwyer-kan-equivalence-2. -/
def IsDwyerKanEquivalenceSSet {U V : SimplicialObject SSet.{u}} (f : U ⟶ V) : Prop :=
  (∀ x x' : (U _⦋0⦌) _⦋0⦌, SSet.IsWeakEquivalence (mappingSpaceMap f x x')) ∧
    ∀ y : (V _⦋0⦌) _⦋0⦌, ∃ (x : (U _⦋0⦌) _⦋0⦌)
      (g : (V.mappingSpace ((f.app _).app _ x) y : SSet.{u}) _⦋0⦌), V.IsHomotopyEquivalence g

variable {A B : SimplicialObject SSet.{u}} (f : A ⟶ B)

/-- `W` is `f`-local: `W` is Reedy fibrant and the map `f^*` of function complexes `Map_sS(-, W)`
given by precomposition with `f` is a weak equivalence of spaces.
See more: Rezk, A model for the homotopy theory of homotopy theory, Proposition 9.1(2).
Catalogue: ht-def-local-object-bousfield-localization-2. -/
def IsLocal (W : SimplicialObject SSet.{u}) : Prop :=
  W.IsReedyFibrantSpace ∧ SSet.IsWeakEquivalence (functionComplex.pre f W)

/-- `g : X ⟶ Y` is an `f`-local weak equivalence: `g^* : Map_sS(Y, W) ⟶ Map_sS(X, W)` is a weak
equivalence for every `f`-local `W`.
See more: Rezk, A model for the homotopy theory of homotopy theory, Proposition 9.1(3).
Catalogue: ht-def-local-equivalence-bousfield-localization. -/
def localWeakEquivalences : MorphismProperty (SimplicialObject SSet.{u}) := fun _ _ g =>
  ∀ W, IsLocal f W → SSet.IsWeakEquivalence (functionComplex.pre g W)

/-- The `f`-local fibrations: the maps with the right lifting property against every
cofibration (monomorphism) that is an `f`-local weak equivalence.
See more: Rezk, A model for the homotopy theory of homotopy theory, §9, unnumbered (in the proof of
Proposition 9.1).
Catalogue: ht-def-fibration-in-a-bousfield-localization-of-a-model-category. -/
def localFibrations : MorphismProperty (SimplicialObject SSet.{u}) :=
  (MorphismProperty.monomorphisms _ ⊓ localWeakEquivalences f).rlp

/-- The map `g = ∐ᵢ φ_i ⊔ x : ∐ᵢ G(i) ⊔ F(0) ⟶ ∐ᵢ F(i) ⊔ E` at which the Reedy structure is
localized to give the complete Segal space model structure.
See more: Rezk, A model for the homotopy theory of homotopy theory, §12, unnumbered.
Catalogue: ht-con-model-category-of-complete-segal-spaces-rezk. -/
noncomputable def completeSegalMap :
    (∐ fun i : ℕ => segalCoreSpace.{u} i) ⨿ codiscreteSpace.obj ⦋0⦌ ⟶
      (∐ fun i : ℕ => representableSpace.obj ⦋i⦌) ⨿ codiscreteSpace.obj ⦋1⦌ :=
  coprod.map (Limits.Sigma.map fun i => segalCoreSpaceι i)
    (codiscreteSpace.map (SimplexCategory.δ 1))

/-- The complete Segal space model structure: cofibrations the monomorphisms, weak equivalences
the `g`-local weak equivalences and fibrations the `g`-local fibrations, `g = completeSegalMap`.
See more: Rezk, A model for the homotopy theory of homotopy theory, §12, unnumbered.
Catalogue: ht-con-model-category-of-complete-segal-spaces-rezk. -/
noncomputable def completeSegalModel : MorphismProperty (SimplicialObject SSet.{u}) ×
    MorphismProperty (SimplicialObject SSet.{u}) × MorphismProperty (SimplicialObject SSet.{u}) :=
  (MorphismProperty.monomorphisms _, localWeakEquivalences completeSegalMap,
    localFibrations completeSegalMap)

end CategoryTheory.SimplicialObject
