import Canon.AlgebraicTopology.Quasicategory.Complicial.HigherSaturated
import Canon.AlgebraicTopology.Quasicategory.Complicial.Saturated
import Canon.AlgebraicTopology.Quasicategory.Operad.Correspondence
import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Hybrid
import Canon.AlgebraicTopology.SimplicialSpace.SmoothDCategory.Multiple
import Canon.AlgebraicTopology.Theta.Enrichment.Generators
import Canon.CategoryTheory.Globular.Basic
import Canon.Topology.Stratified.Tangential

universe u

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

namespace CategoryTheory

namespace GlobularSet

variable {n : ℕ}

/-- `f` is `k`-bijective: `X_m → Y_m` is a bijection for every `m ≤ k` (for `k ≥ n`: an iso).
Original citation: Schommer-Pries, The classification of two-dimensional extended topological field theories.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.60.
Catalogue: qt-def-k-bijective-map-of-globular-sets. -/
def kBijective (k : ℕ) : MorphismProperty (GlobularSet n) := fun _ _ f =>
  ∀ (m : ℕ) (hm : m ≤ n), m ≤ k → Function.Bijective (f.app (op ⟨m, hm⟩))

/-- `f` is `k`-injective: bijective on `m`-cells for `m < k` (`(k - 1)`-bijective, vacuous for
`k = 0`) and injective on `k`-cells.
Original citation: Schommer-Pries, The classification of two-dimensional extended topological field theories.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.60.
Catalogue: qt-def-k-injective-map-of-globular-sets. -/
def kInjective (k : ℕ) (hk : k ≤ n) : MorphismProperty (GlobularSet n) := fun _ _ f =>
  (∀ (m : ℕ) (hm : m ≤ n), m < k → Function.Bijective (f.app (op ⟨m, hm⟩))) ∧
    Function.Injective (f.app (op ⟨k, hk⟩))

/-- `f` is `k`-surjective: bijective on `m`-cells for `m < k` (`(k - 1)`-bijective, vacuous for
`k = 0`) and surjective on `k`-cells.
Original citation: Schommer-Pries, The classification of two-dimensional extended topological field theories.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.60.
Catalogue: qt-def-k-surjective-map-of-globular-sets. -/
def kSurjective (k : ℕ) (hk : k ≤ n) : MorphismProperty (GlobularSet n) := fun _ _ f =>
  (∀ (m : ℕ) (hm : m ≤ n), m < k → Function.Bijective (f.app (op ⟨m, hm⟩))) ∧
    Function.Surjective (f.app (op ⟨k, hk⟩))

end GlobularSet

/-- A monad `T` preserves a class `P` of maps if `T f ∈ P` whenever `f ∈ P` (any category).
Original citation: Schommer-Pries, The classification of two-dimensional extended topological field theories.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 139, prose.
Catalogue: qt-def-a-monad-preserving-a-class-of-maps. -/
def Monad.PreservesMorphismProperty {C : Type*} [Category C] (T : Monad C)
    (P : MorphismProperty C) : Prop :=
  ∀ ⦃X Y : C⦄ (f : X ⟶ Y), P f → P (T.map f)

namespace NFoldSimplicialObject

variable {n : ℕ}

variable (n) in
/-- Pointed maps whose underlying map is a levelwise weak equivalence.
See more: Ayala–Francis, The cobordism hypothesis, §5.1, equation (21), p. 30.
Catalogue: qt-def-pointed-self-enrichment-of-pointed-n-k-categories-via-smash. -/
abbrev pointedWeakEquivalences :
    MorphismProperty (Under (⊤_ (NFoldSimplicialObject n DeltaGenerated.{u}))) :=
  (levelwiseWeakEquivalences n).inverseImage (Under.forget _)

/-- A pointed n-fold space is well-pointed if its base point is levelwise a cofibration (strict smash products of well-pointed objects are homotopy smash products).
See more: Ayala–Francis, The cobordism hypothesis, §5.1, equation (21), p. 30.
Catalogue: qt-def-pointed-self-enrichment-of-pointed-n-k-categories-via-smash. -/
def IsWellPointed (K : Under (⊤_ (NFoldSimplicialObject n DeltaGenerated.{u}))) : Prop :=
  DeltaGenerated.cofibrations.functorCategory _ K.hom

end NFoldSimplicialObject

namespace Theta

variable (n : ℕ)

/-- Cisinski's generators of the `J`-anodyne extensions for Ara's maps: stage `0` is the Segal maps
of Segal coverings, the sources `D_k → J_{k+1}` of the free-living invertible cells and `{ε} → J`
pushout-product any monomorphism; stage `k + 1` is `∂J → J` pushout-product stage `k`.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered.
Catalogue: qt-con-n-quasicategory-ara. -/
def quasicategoryAnodyne (k : ℕ) : MorphismProperty ((Theta (n + 1))ᵒᵖ ⥤ Type) :=
  Nat.rec (MorphismProperty.ofHoms (fun sq : {sq : Square (Theta (n + 1)) // IsSegalCovering sq} ↦
        segalMap sq.1) ⊔
      MorphismProperty.ofHoms (fun k : {k : ℕ // k ≤ n} ↦
        yonedaEquiv.symm (invertibleCellSource k.1 n k.2)) ⊔
      MorphismProperty.ofHoms (fun p : Bool × Σ (A B : (Theta (n + 1))ᵒᵖ ⥤ Type),
        {i : A ⟶ B // Mono i} ↦ pushoutProduct (intervalMap n fun _ : PUnit ↦ p.1) p.2.2.2.1))
    (fun _ P ↦ MorphismProperty.ofHoms (fun p : Σ (A B : (Theta (n + 1))ᵒᵖ ⥤ Type),
        {i : A ⟶ B // P i} ↦ pushoutProduct (intervalMap n id) p.2.2.1)) k

/-- Ara's `(n + 1)`-quasicategory (`QCat_{n+1}`): a `Θ_{n+1}`-set extending along every generator
of the `J`-anodyne extensions, i.e. fibrant in Ara's model structure. The weak equivalences of that
structure are generated by the Segal maps and, for `k ≤ n`, the maps `J_{k+1} → D_k` from the
free-living invertible `(k + 1)`-cell to the `k`-cell. The latter are no monomorphisms, but their
sections `D_k → J_{k+1}` are, and generate the same weak equivalences.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered.
Catalogue: qt-con-n-quasicategory-ara. -/
def IsQuasicategory (X : (Theta (n + 1))ᵒᵖ ⥤ Type) : Prop :=
  ∀ (k : ℕ) ⦃A B : (Theta (n + 1))ᵒᵖ ⥤ Type⦄ (j : A ⟶ B), quasicategoryAnodyne n k j →
    ∀ f : A ⟶ X, ∃ g : B ⟶ X, j ≫ g = f

end Theta

end CategoryTheory

/-- An *`n`-complicial set*, a model of an (∞,n)-category (`Comp_n`): a saturated complicial set in
which every simplex of dimension `> n` is thin. The source names Verity's weak complicial sets and
does not ask for saturation, which is added here: without it the choice of the thin equivalences is
part of the object, and one (∞,n)-category has several inequivalent models.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered.
Original citation: Riehl, Verity, Elements of ∞-Category Theory.
See more: Ozornova–Rovelli, Model structures for (∞,n)-categories, arXiv:1809.10621, Definition 1.21;
Riehl–Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853, Definition 6.1.6.
Catalogue: qt-con-weak-complicial-set. -/
def SSet.Stratified.IsNComplicial (n : ℕ) (X : SSet.Stratified.{u}) : Prop :=
  X.IsComplicial ∧ X.IsSaturated ∧ X.IsNTrivial n

namespace SSet

open MonoidalClosed CartesianMonoidalCategory

/-- The homotopy pullback `A ×_C C^{Δ¹} ×_C B` of `r : A → C ← B : b`.
See more: Ayala–Francis, The cobordism hypothesis, Definition 3.4.
Catalogue: qt-def-stable-tangential-structure. -/
noncomputable abbrev homotopyPullback {A B C : SSet.{u}} (r : A ⟶ C) (b : B ⟶ C) : SSet.{u} :=
  pullback (r ⊗ₘ b) (pathFibration C)

/-- The comparison map from the corner of a commutative square to the homotopy pullback, with the
constant path.
See more: Ayala–Francis, The cobordism hypothesis, Definition 3.4.
Catalogue: qt-def-stable-tangential-structure. -/
noncomputable def toHomotopyPullback {P A B C : SSet.{u}} {t : P ⟶ A} {l : P ⟶ B} {r : A ⟶ C}
    {b : B ⟶ C} (w : t ≫ r = l ≫ b) : P ⟶ homotopyPullback r b :=
  pullback.lift (lift t l) (curry (snd Δ[1] P ≫ t ≫ r)) (by
    have h (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
        curry (snd Δ[1] P ≫ t ≫ r) ≫ lift (const v) (𝟙 _) ≫ (ihom.ev Δ[1]).app C = t ≫ r := by
      simp only [← Category.assoc, comp_lift, comp_const, Category.comp_id]
      rw [← Category.id_comp (curry _), ← lift_whiskerLeft, Category.assoc,
        whiskerLeft_curry_ihom_ev_app]
      simp only [Category.assoc, lift_snd_assoc, Category.id_comp]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, tensorHom_fst, lift_fst_assoc, pathFibration, lift_fst, h]
    · simp only [Category.assoc, tensorHom_snd, lift_snd_assoc, pathFibration, lift_snd, h]
      exact w.symm)

end SSet

namespace TangentialStructure

variable (τ : TangentialStructure)

/-- Postcomposition `C(z, x) → C(z, y)` with a vertex `f` of `C(x, y)`.
See more: Ayala–Francis, The cobordism hypothesis, Definition 3.4.
Catalogue: qt-def-stable-tangential-structure. -/
noncomputable def postcomp {C : Type} [EnrichedCategory SSet.{0} C] (z : C) {x y : C}
    (f : (x ⟶[SSet.{0}] y) _⦋0⦌) : (z ⟶[SSet.{0}] x) ⟶ (z ⟶[SSet.{0}] y) :=
  (ρ_ _).inv ≫ (_ ◁ SSet.const f) ≫ eComp SSet.{0} z x y

/-- A vertex `f ∈ τ(x, y)` is Cartesian over `Vectinj`: for every `z` the square
`τ(z, x) → τ(z, y)` over `Vectinj(z, x) → Vectinj(z, y)` is homotopy Cartesian.
See more: Ayala–Francis, The cobordism hypothesis, Definition 3.4.
Catalogue: qt-def-stable-tangential-structure. -/
def IsCartesianMorphism {x y : τ.carrier} (f : (x ⟶[SSet.{0}] y) _⦋0⦌) : Prop :=
  ∀ z : τ.carrier, SSet.IsWeakEquivalence (SSet.toHomotopyPullback (t := postcomp z f)
    (l := τ.toVectInj.map z x) (r := τ.toVectInj.map z y)
    (b := postcomp _ ((τ.toVectInj.map x y).app _ f)) (by
      simp only [postcomp, Category.assoc, EnrichedFunctor.map_comp, MonoidalCategory.tensorHom_def,
        whisker_exchange_assoc, rightUnitor_inv_naturality_assoc, ← SSet.const_comp,
        MonoidalCategory.whiskerLeft_comp]))

/-- `τ` is stable: `τ → Vectinj` is a Cartesian fibration — every `e : v → τ(y)` has a Cartesian
lift `f : x → y` with `v ≃ τ(x)` (`u`, injective between equal dimensions) and `f ∘ u ≃ e`.
See more: Ayala–Francis, The cobordism hypothesis, Definition 3.4.
Catalogue: qt-def-stable-tangential-structure. -/
def IsStable : Prop :=
  ∀ (y : τ.carrier) (v : VectInj.Simplicial) (e : (v ⟶[SSet.{0}] τ.toVectInj.obj y) _⦋0⦌),
    ∃ (x : τ.carrier) (f : (x ⟶[SSet.{0}] y) _⦋0⦌)
      (u : (v ⟶[SSet.{0}] τ.toVectInj.obj x) _⦋0⦌), τ.IsCartesianMorphism f ∧
      VectInj.dim (τ.toVectInj.obj x) = VectInj.dim v ∧
      ∃ σ : (v ⟶[SSet.{0}] τ.toVectInj.obj y) _⦋1⦌,
        (v ⟶[SSet.{0}] τ.toVectInj.obj y).δ 1 σ =
            (postcomp v ((τ.toVectInj.map x y).app _ f)).app _ u ∧
          (v ⟶[SSet.{0}] τ.toVectInj.obj y).δ 0 σ = e

end TangentialStructure
