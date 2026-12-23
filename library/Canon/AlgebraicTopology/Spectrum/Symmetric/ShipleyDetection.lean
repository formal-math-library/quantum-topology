import Canon.AlgebraicTopology.Spectrum.Symmetric.LevelEquivalence
import Canon.AlgebraicTopology.HomotopyColimit.InjectionMonoid
import Canon.AlgebraicTopology.Spectrum.Symmetric.TopologicalModel
import Mathlib.Algebra.Ring.NegOnePow

open CategoryTheory unitInterval

noncomputable section

universe w v u

local notation "𝓘" => InducedCategory FinInjOmega FinInjOmega.fin

namespace SymmetricSpectrum.HomotopySetting

variable {C : Type u} [Category.{v} C]

/-- Shift and induction over a homotopy setting `S`: the shift `sh`, its left adjoint `◁`
(induction), `λ_X : S¹ ∧ X → sh X`, the identification `◁(S¹ ∧ X) ≅ S¹ ∧ ◁X`, with the laws that
the adjoint `λ̂_X : S¹ ∧ ◁X → X` of `λ_X` is a stable equivalence and that Ω-spectra are semistable.
See more: Schwede, Symmetric spectra, Exercise E.I.31, opening definition.
Catalogue: ht-con-induction-isomorphism-1-k-x-k-x. -/
structure ShiftSetting (S : HomotopySetting.{w} C) where
  /-- The shift `sh`. -/
  shift : C ⥤ C
  /-- The induction functor `◁`. -/
  induction : C ⥤ C
  /-- `◁ ⊣ sh`. -/
  adj : induction ⊣ shift
  /-- `λ_X : S¹ ∧ X → sh X`. -/
  lambda : S.susp ⟶ shift
  /-- `◁(S¹ ∧ X) ≅ S¹ ∧ ◁X`. -/
  inductionSusp : S.susp ⋙ induction ≅ induction ⋙ S.susp
  /-- `λ̂_X` is a stable equivalence. -/
  stableEquivalence_lambdaHat (X : C) :
    S.stableEquivalence (inductionSusp.inv.app X ≫ (adj.homEquiv _ _).symm (lambda.app X))
  /-- An Ω-spectrum is semistable: `λ_X` is a `π̂_*`-isomorphism. -/
  isIso_naive_lambda {X : C} (k : ℤ) : S.IsOmegaSpectrum X → IsIso ((S.naive k).map (lambda.app X))

/-- The relation on endofunctors: a natural transformation `F ⟶ G` all of whose components are
stable equivalences.
See more: Schwede, Symmetric spectra, §8.5, unnumbered (opening definition).
Catalogue: ht-def-detection-functor. -/
def NaturalStableEquivalence (S : HomotopySetting.{w} C) (F G : C ⥤ C) : Prop :=
  ∃ τ : F ⟶ G, ∀ X, S.stableEquivalence (τ.app X)

namespace ShiftSetting

variable {S : HomotopySetting.{w} C} (T : ShiftSetting S)

/-- `λ̂_X : S¹ ∧ ◁X → X`: `S¹ ∧ ◁X ≅ ◁(S¹ ∧ X)` followed by the adjoint of `λ_X`.
See more: Schwede, Symmetric spectra, Exercise E.I.31, opening definition.
Catalogue: ht-con-induction-isomorphism-1-k-x-k-x. -/
def lambdaHat (X : C) : (T.induction ⋙ S.susp).obj X ⟶ X :=
  T.inductionSusp.inv.app X ≫ (T.adj.homEquiv _ _).symm (T.lambda.app X)

/-- The induction isomorphism `◁ : π_{1+k} X ≅ π_k(◁X)`, `◁x = (S¹ ∧ −)⁻¹((λ̂_X)_*⁻¹ x)`: the
triangle of `◁`, `(λ̂_X)_*` and `S¹ ∧ −` commutes.
See more: Schwede, Symmetric spectra, Exercise E.I.31, opening definition.
Catalogue: ht-con-induction-isomorphism-1-k-x-k-x. -/
def inductionIso (k : ℤ) (X : C) :
    (S.trueHomotopy (1 + k)).obj X ≅ (S.trueHomotopy k).obj (T.induction.obj X) :=
  haveI : IsIso ((S.trueHomotopy (1 + k)).map (T.lambdaHat X)) :=
    S.isIso_naive (1 + k) _ (S.stableEquivalence_Q _ (T.stableEquivalence_lambdaHat X))
      (S.isOmegaSpectrum_Q _) (S.isOmegaSpectrum_Q _)
  (asIso ((S.trueHomotopy (1 + k)).map (T.lambdaHat X))).symm ≪≫
    (S.suspIso k (T.induction.obj X)).symm

/-- The shift homomorphism `sh! : π_{k+1}(sh X) → π_k X`, `sh!(x) = (-1)^{k+1} ε_*(◁x)`, `ε` the
counit `◁(sh X) → X`.
See more: Schwede, Symmetric spectra, Exercise E.I.34, opening definition (E.I.35).
Catalogue: ht-con-shift-homomorphism-sh-on-true-homotopy-groups. -/
def shiftHom (k : ℤ) (X : C) :
    (S.trueHomotopy (k + 1)).obj (T.shift.obj X) ⟶ (S.trueHomotopy k).obj X :=
  ((k + 1).negOnePow : ℤ) • (eqToHom (by rw [add_comm]) ≫
    (T.inductionIso k (T.shift.obj X)).hom ≫ (S.trueHomotopy k).map (T.adj.counit.app X))

/-- `X` is semistable: `λ_X : S¹ ∧ X → sh X` is a `π̂_*`-isomorphism.
See more: Schwede, Symmetric spectra, §8.5, unnumbered (opening definition).
Catalogue: ht-def-detection-functor, ht-def-semistable-symmetric-spectrum. -/
def IsSemistable (X : C) : Prop := ∀ k : ℤ, IsIso ((S.naive k).map (T.lambda.app X))

/-- A detection functor: an endofunctor `D` with semistable values, linked to the identity by a
finite zig-zag of natural transformations whose components are stable equivalences.
See more: Schwede, Symmetric spectra, §8.5, unnumbered (opening definition).
Catalogue: ht-def-detection-functor. -/
def IsDetectionFunctor (D : C ⥤ C) : Prop :=
  (∀ X, T.IsSemistable (D.obj X)) ∧ Relation.EqvGen S.NaturalStableEquivalence D (𝟭 C)

end ShiftSetting

end SymmetricSpectrum.HomotopySetting

namespace FinInjOmega

/-- The standard inclusion `ι : n → n + m` of `I`, `i ↦ i`.
See more: Schwede, Symmetric spectra, §8.5, unnumbered (the I-diagram DX underlying Shipley's
detection functor).
Catalogue: ht-con-the-i-diagram-of-spectra-dx-underlying-shipley-s-detection-f. -/
def stdIncl (n m : ℕ) : @Quiver.Hom 𝓘 _ n (n + m) :=
  InducedCategory.homMk (show FinInjOmega.fin n ⟶ .fin (n + m) from Fin.castAddEmb m)

/-- A permutation `γ ∈ Σₙ = I(n, n)` as a morphism of `I`.
See more: Schwede, Symmetric spectra, §8.5, unnumbered (the I-diagram DX underlying Shipley's
detection functor).
Catalogue: ht-con-the-i-diagram-of-spectra-dx-underlying-shipley-s-detection-f. -/
def permHom {n : ℕ} (γ : Equiv.Perm (Fin n)) : @Quiver.Hom 𝓘 _ n n :=
  InducedCategory.homMk (show FinInjOmega.fin n ⟶ .fin n from γ.toEmbedding)

end FinInjOmega

namespace SSet

open Simplicial MonoidalCategory in
/-- The point of the realisation `|K|` at a vertex `x ∈ K₀`: the image of the point `|Δ[0]|` under
`|x| : |Δ[0]| → |K|`.
See more: Schwede, Symmetric spectra, §8.5, unnumbered (the I-diagram DX underlying Shipley's
detection functor).
Catalogue: ht-con-the-i-diagram-of-spectra-dx-underlying-shipley-s-detection-f. -/
def realizationVertex {K : SSet.{u}} (x : K _⦋0⦌) : SSet.toTop.obj K :=
  (SSet.toTop.map (SSet.yonedaEquiv.symm x)).hom ((SSet.toTopSimplex.inv.app ⦋0⦌).hom default)

open Simplicial MonoidalCategory in
/-- The loop coordinate of `|Δ[1]|`: `|Δ[1]| ≅ Δ¹ ≅ I`, the vertex `0` going to `0`.
See more: Schwede, Symmetric spectra, §8.5, unnumbered (the I-diagram DX underlying Shipley's
detection functor).
Catalogue: ht-con-the-i-diagram-of-spectra-dx-underlying-shipley-s-detection-f. -/
def realizationInterval : SSet.toTop.{u}.obj Δ[1] → I :=
  fun q => stdSimplexHomeomorphUnitInterval ((SSet.toTopSimplex.hom.app ⦋1⦌).hom q).down

end SSet

namespace SymmetricSpectrum

/-- Level `k` of a symmetric spectrum of spaces, as a functor to `TopCat`.
See more: Schwede, Symmetric spectra, Definition 8.51.
Catalogue: ht-def-shipley-s-detection-functor-d. -/
def levelTop (k : ℕ) : SymmetricSpectrum.{u} ⥤ TopCat.{u} where
  obj X := TopCat.of (X.X k)
  map f := TopCat.ofHom (Hom.app f k)

/-- `Ωⁿ Y` at level `k` read as maps `Iⁿ → Y_k`, given an identification of each level `(ΩY)_k`
with the loops in `Y_k`: `z(v₁, …, vₙ₊₁) = (z(v₁, …, vₙ))(vₙ₊₁)`, the last coordinate that of the
innermost loop.
See more: Schwede, Symmetric spectra, §8.5, unnumbered (the I-diagram DX underlying Shipley's
detection functor).
Catalogue: ht-con-the-i-diagram-of-spectra-dx-underlying-shipley-s-detection-f. -/
def loopEval (loop : SymmetricSpectrum.{u} ⥤ SymmetricSpectrum.{u})
    (loopLevel : ∀ (Y : SymmetricSpectrum.{u}) (k : ℕ),
      (loop.obj Y).X k ≃ Path (Y.base k) (Y.base k)) :
    ∀ (n : ℕ) {Y : SymmetricSpectrum.{u}} {k : ℕ}, ((iterPre loop n).obj Y).X k →
      (Fin n → I) → Y.X k
  | 0, _, _, z, _ => z
  | n + 1, Y, k, z, v =>
    loopLevel Y k (loopEval loop loopLevel n (Y := loop.obj Y) z (Fin.init v)) (v (Fin.last n))

open Simplicial MonoidalCategory in
/-- The `I`-diagram `DX : I → Sp^T`, `(DX)(n) ≅ Ωⁿ(Σ^∞|Xₙ|)` naturally in `X`; `ι_*` for
`ι : n → n + m` is `Ωⁿ` of the map `Σ^∞|Xₙ| → Ωᵐ Σ^∞|X_{n+m}|` freely generated by `σ̃ᵐ`, and
`γ ∈ Σₙ` acts by conjugation (the loop coordinates and `Xₙ`). As every injection is `γ ∘ ι`, these
laws pin `DX` on morphisms. `Ω` is pinned levelwise: `(ΩY)_k` is the space of loops in `Y_k` (with
a topology constrained by the fields below), with base, `Σₖ`-action, structure maps and maps of
spectra acting pointwise along the loop; `γ` permutes the loop coordinates, `Ωⁿ Ωᵐ ≅ Ω^{n+m}`
concatenates them. At level `0`, `Σ^∞|Xₙ|` is `|Xₙ|` with `|γ|`, naturally in `X`, and `σ̃ᵐ` is
`σ̃` iterated, `σ̃(x)(t) = |σ|(x, t)`. Every level of
`Σ^∞|Xₙ|` is pinned: `σ : (Σ^∞|Xₙ|)ₖ × S¹ → (Σ^∞|Xₙ|)ₖ₊₁` is a quotient map, injective on the pairs
`(x, t)` with `x` not the basepoint and `t ≠ ∞`, so `(Σ^∞|Xₙ|)ₖ₊₁ ≅ (Σ^∞|Xₙ|)ₖ ∧ S¹` and
`(Σ^∞|Xₙ|)ₖ ≅ |Xₙ| ∧ Sᵏ`; equivariance and commuting with `σ` then pin the `Σₖ`-actions, `Σ^∞|f|`,
`Σ^∞|γ|` and `σ̃ᵐ` at every level.
See more: Schwede, Symmetric spectra, §8.5, unnumbered (the I-diagram DX underlying Shipley's
detection functor).
Catalogue: ht-con-the-i-diagram-of-spectra-dx-underlying-shipley-s-detection-f. -/
structure DetectionDiagram where
  /-- `Ω` on symmetric spectra of spaces. -/
  loop : SymmetricSpectrum.{u} ⥤ SymmetricSpectrum.{u}
  /-- A point of `(ΩY)_k` is a loop in `Y_k` at the basepoint. -/
  loopLevel (Y : SymmetricSpectrum.{u}) (k : ℕ) : (loop.obj Y).X k ≃ Path (Y.base k) (Y.base k)
  /-- The topology of `(ΩY)_k` is finer than the compact-open topology. -/
  continuous_loopLevel (Y : SymmetricSpectrum.{u}) (k : ℕ) : Continuous (loopLevel Y k)
  /-- The inverse is continuous out of the `k`-ified compact-open topology, so `(ΩY)_k` is
  homeomorphic to the `k`-ification of the compact-open loop space. -/
  continuous_loopLevel_symm (Y : SymmetricSpectrum.{u}) (k : ℕ) :
    @Continuous _ _ (TopologicalSpace.compactlyGenerated.{u} (Path (Y.base k) (Y.base k))) _
      (loopLevel Y k).symm
  /-- The basepoint of `(ΩY)_k` is the constant loop. -/
  loopLevel_base (Y : SymmetricSpectrum.{u}) (k : ℕ) :
    loopLevel Y k ((loop.obj Y).base k) = Path.refl _
  /-- `Σₖ` acts on `(ΩY)_k` pointwise along the loop. -/
  loopLevel_act (Y : SymmetricSpectrum.{u}) (k : ℕ) (γ : Equiv.Perm (Fin k)) (z) (s : I) :
    loopLevel Y k ((loop.obj Y).act k γ z) s = Y.act k γ (loopLevel Y k z s)
  /-- The structure map of `ΩY` is `σ` applied pointwise along the loop. -/
  loopLevel_σ (Y : SymmetricSpectrum.{u}) (k : ℕ) (z) (t : OnePoint.sphere 1) (s : I) :
    loopLevel Y (k + 1) ((loop.obj Y).σ k z t) s = Y.σ k (loopLevel Y k z s) t
  /-- `Ωf` is `f` applied pointwise along the loop. -/
  loopLevel_map {Y Y' : SymmetricSpectrum.{u}} (f : Y ⟶ Y') (k : ℕ) (z) (s : I) :
    loopLevel Y' k (Hom.app (loop.map f) k z) s = Hom.app f k (loopLevel Y k z s)
  /-- `γ ∈ Σₙ` permuting the loop coordinates of `Ωⁿ`. -/
  loopAct (n : ℕ) (γ : Equiv.Perm (Fin n)) : iterPre loop n ⟶ iterPre loop n
  /-- `(γ · z)(v) = z(γ⁻¹ · v)`, where `(γ⁻¹ · v)ᵢ = v_{γ(i)}`. -/
  loopEval_loopAct (n : ℕ) (γ : Equiv.Perm (Fin n)) (Y : SymmetricSpectrum.{u}) (k : ℕ) (z)
    (v : Fin n → I) : loopEval loop loopLevel n (Hom.app ((loopAct n γ).app Y) k z) v =
      loopEval loop loopLevel n z (v ∘ γ)
  /-- `Ωⁿ Ωᵐ ≅ Ω^{n+m}`. -/
  loopAdd (n m : ℕ) : iterPre loop m ⋙ iterPre loop n ≅ iterPre loop (n + m)
  /-- The `n` outer loop coordinates come first, the `m` inner ones last. -/
  loopEval_loopAdd (n m : ℕ) (Y : SymmetricSpectrum.{u}) (k : ℕ) (z) (v : Fin (n + m) → I) :
    loopEval loop loopLevel (n + m) (Hom.app ((loopAdd n m).hom.app Y) k z) v =
      loopEval loop loopLevel m (loopEval loop loopLevel n z fun i => v (Fin.castAdd m i))
        fun j => v (Fin.natAdd n j)
  /-- `X ↦ Σ^∞|Xₙ|`. -/
  suspLevel (n : ℕ) : SSet.SymmetricSpectrum.{u} ⥤ SymmetricSpectrum.{u}
  /-- Level `0` of `Σ^∞|Xₙ|` is `|Xₙ|`. -/
  suspLevelZero (n : ℕ) (X : SSet.SymmetricSpectrum.{u}) :
    ((suspLevel n).obj X).X 0 ≃ₜ SSet.toTop.obj (X.X n)
  /-- The basepoint of `|Xₙ|` is the realisation of the base vertex. -/
  suspLevelZero_base (n : ℕ) (X : SSet.SymmetricSpectrum.{u}) :
    suspLevelZero n X (((suspLevel n).obj X).base 0) =
      SSet.realizationVertex ((X.base n).app (Opposite.op ⦋0⦌) PUnit.unit)
  /-- At level `0`, `Σ^∞|f|` is `|fₙ|`. -/
  suspLevelZero_map (n : ℕ) {X X' : SSet.SymmetricSpectrum.{u}} (f : X ⟶ X') (z) :
    suspLevelZero n X' (Hom.app ((suspLevel n).map f) 0 z) =
      (SSet.toTop.map (SSet.SymmetricSpectrum.Hom.app f n)).hom (suspLevelZero n X z)
  /-- `σ` of `Σ^∞|Xₙ|` identifies no pair `(x, t)` with `x` off the basepoint and `t ≠ ∞` with any
  other pair. -/
  suspLevel_σ_injective (n : ℕ) (X : SSet.SymmetricSpectrum.{u}) (k : ℕ)
    (x x' : ((suspLevel n).obj X).X k) (t t' : OnePoint.sphere 1) :
    x ≠ ((suspLevel n).obj X).base k → t ≠ OnePoint.infty →
      ((suspLevel n).obj X).σ k x t = ((suspLevel n).obj X).σ k x' t' → x = x' ∧ t = t'
  /-- `σ : (Σ^∞|Xₙ|)ₖ × S¹ → (Σ^∞|Xₙ|)ₖ₊₁` is a quotient map (in particular surjective). -/
  isQuotientMap_suspLevel_σ (n : ℕ) (X : SSet.SymmetricSpectrum.{u}) (k : ℕ) :
    Topology.IsQuotientMap fun p : ((suspLevel n).obj X).X k × OnePoint.sphere 1 =>
      ((suspLevel n).obj X).σ k p.1 p.2
  /-- `Σ^∞|γ|` for the action of `γ ∈ Σₙ` on `Xₙ`. -/
  suspLevelAct (n : ℕ) (γ : Equiv.Perm (Fin n)) : suspLevel n ⟶ suspLevel n
  /-- At level `0`, `Σ^∞|γ|` is `|γ|`. -/
  suspLevelZero_act (n : ℕ) (γ : Equiv.Perm (Fin n)) (X : SSet.SymmetricSpectrum.{u}) (z) :
    suspLevelZero n X (Hom.app ((suspLevelAct n γ).app X) 0 z) =
      (SSet.toTop.map (X.act n γ).hom).hom (suspLevelZero n X z)
  /-- `Σ^∞|Xₙ| → Ωᵐ Σ^∞|X_{n+m}|`, freely generated by the adjoint `σ̃ᵐ` of `σᵐ` of `|X|`. -/
  freeStructure (n m : ℕ) : suspLevel n ⟶ suspLevel (n + m) ⋙ iterPre loop m
  /-- At level `0`, `σ̃⁰` is the identity. -/
  freeStructure_zero (n : ℕ) (X : SSet.SymmetricSpectrum.{u}) (z) :
    Hom.app ((freeStructure n 0).app X) 0 z = z
  /-- At level `0`, `σ̃(x)(t) = |σ|(x, t)`, for `(x, t)` the image of a point of `|Xₙ × Δ[1]|`. -/
  freeStructure_one (n : ℕ) (X : SSet.SymmetricSpectrum.{u}) (p : SSet.toTop.obj (X.X n ⊗ Δ[1])) :
    suspLevelZero (n + 1) X (loopLevel _ 0 (Hom.app ((freeStructure n 1).app X) 0
      ((suspLevelZero n X).symm ((SSet.toTop.map (CartesianMonoidalCategory.fst _ _)).hom p)))
        (SSet.realizationInterval ((SSet.toTop.map (CartesianMonoidalCategory.snd _ _)).hom p))) =
      (SSet.toTop.map (X.σ n)).hom p
  /-- At level `0`, `σ̃^{m+1}(x)(v) = σ̃(σ̃ᵐ(x)(v₁, …, vₘ))(vₘ₊₁)`. -/
  freeStructure_succ (n m : ℕ) (X : SSet.SymmetricSpectrum.{u}) (z) (v : Fin (m + 1) → I) :
    loopEval loop loopLevel (m + 1) (Hom.app ((freeStructure n (m + 1)).app X) 0 z) v =
      loopLevel _ 0 (Hom.app ((freeStructure (n + m) 1).app X) 0
        (loopEval loop loopLevel m (Hom.app ((freeStructure n m).app X) 0 z) (Fin.init v)))
          (v (Fin.last m))
  /-- `X ↦ DX`. -/
  diagram : SSet.SymmetricSpectrum.{u} ⥤ 𝓘 ⥤ SymmetricSpectrum.{u}
  /-- `(DX)(n) ≅ Ωⁿ Σ^∞|Xₙ|`, naturally in `X`. -/
  objIso (n : ℕ) : diagram ⋙ (evaluation _ _).obj n ≅ suspLevel n ⋙ iterPre loop n
  /-- `ι_* = Ωⁿ(σ̃ᵐ)`. -/
  map_stdIncl (X : SSet.SymmetricSpectrum.{u}) (n m : ℕ) :
    (diagram.obj X).map (FinInjOmega.stdIncl n m) = (objIso n).hom.app X ≫
      (iterPre loop n).map ((freeStructure n m).app X) ≫ (loopAdd n m).hom.app _ ≫
        (objIso (n + m)).inv.app X
  /-- `γ_*` is conjugation: `γ` on the loop coordinates and on `Xₙ`. -/
  map_perm (X : SSet.SymmetricSpectrum.{u}) (n : ℕ) (γ : Equiv.Perm (Fin n)) :
    (diagram.obj X).map (FinInjOmega.permHom γ) = (objIso n).hom.app X ≫ (loopAct n γ).app _ ≫
      (iterPre loop n).map ((suspLevelAct n γ).app X) ≫ (objIso n).inv.app X

/-- The coend insertion `F(j)ₖ × |B((j↓I)ᵒᵖ)| → hocolim_I F(−)ₖ` at `j ∈ I`.
See more: Schwede, Symmetric spectra, Definition 8.51.
Catalogue: ht-def-shipley-s-detection-functor-d. -/
def hocolimIncl (F : 𝓘 ⥤ SymmetricSpectrum.{u}) (k : ℕ) (j : 𝓘) :
    (F.obj j).X k × SSet.toTop.obj (SSet.uliftFunctor.{u, 0}.obj (nerve (Under j)ᵒᵖ)) →
      TopCat.hocolim.{0, u} (F ⋙ levelTop k) :=
  (Limits.coend.ι (((Under.mapFunctor 𝓘 ⋙ Cat.opFunctor ⋙ nerveFunctor) ⋙
    (SSet.uliftFunctor.{u, 0} ⋙ SSet.toTop.{u})) ⋙ (MonoidalCategory.curriedTensor TopCat).flip ⋙
      (Functor.whiskeringLeft _ _ _).obj (F ⋙ levelTop k)) j).hom

/-- The basepoint copy `|B(I)| ⊂ hocolim_I F(−)ₖ`: the points `((F j).base k, w)` of the coend.
See more: Schwede, Symmetric spectra, Definition 8.51.
Catalogue: ht-def-shipley-s-detection-functor-d. -/
def hocolimBaseCopy (F : 𝓘 ⥤ SymmetricSpectrum.{u}) (k : ℕ) :
    Set (TopCat.hocolim.{0, u} (F ⋙ levelTop k)) :=
  {x | ∃ j w, x = hocolimIncl F k j ((F.obj j).base k, w)}

/-- The homotopy colimit `hocolim_I F` of `I`-diagrams of symmetric spectra of spaces: in level
`k` the quotient of the `k`-ification of the Bousfield–Kan homotopy colimit `TopCat.hocolim` of
`F(−)ₖ` (formed with `k`-products, as for compactly generated spaces) collapsing exactly the
basepoint copy to the basepoint (the reduced homotopy colimit). On the image of the coend insertion
`F(j)ₖ × |B((j↓I)ᵒᵖ)| → hocolim_I F(−)ₖ` at each `j` (these images cover the level), the
`Σₖ`-action and the structure map of `hocolim_I F` are those of `F(j)`, and `hocolim_I τ` is `τ_j`.
See more: Schwede, Symmetric spectra, Definition 8.51.
Catalogue: ht-def-shipley-s-detection-functor-d. -/
structure DiagramHocolim where
  /-- `F ↦ hocolim_I F`. -/
  hocolim : (𝓘 ⥤ SymmetricSpectrum.{u}) ⥤ SymmetricSpectrum.{u}
  /-- The collapse `hocolim_I F(−)ₖ → (hocolim_I F)ₖ`. -/
  collapse (F : 𝓘 ⥤ SymmetricSpectrum.{u}) (k : ℕ) :
    TopCat.hocolim.{0, u} (F ⋙ levelTop k) → (hocolim.obj F).X k
  /-- It is a quotient map out of the `k`-ification of `TopCat.hocolim`. -/
  isQuotientMap_collapse (F : 𝓘 ⥤ SymmetricSpectrum.{u}) (k : ℕ) :
    @Topology.IsQuotientMap _ _
      (TopologicalSpace.compactlyGenerated.{u} (TopCat.hocolim.{0, u} (F ⋙ levelTop k))) _
      (collapse F k)
  /-- It identifies two points only if both lie in the basepoint copy. -/
  collapse_eq_iff (F : 𝓘 ⥤ SymmetricSpectrum.{u}) (k : ℕ) (x y) :
    collapse F k x = collapse F k y ↔
      x = y ∨ x ∈ hocolimBaseCopy F k ∧ y ∈ hocolimBaseCopy F k
  /-- The basepoint copy goes to the basepoint. -/
  collapse_of_mem_baseCopy (F : 𝓘 ⥤ SymmetricSpectrum.{u}) (k : ℕ) (x)
    (hx : x ∈ hocolimBaseCopy F k) : collapse F k x = (hocolim.obj F).base k
  /-- `σ(ι_j(x, w), t) = ι_j(σ(x, t), w)`. -/
  σ_collapse_hocolimIncl (F : 𝓘 ⥤ SymmetricSpectrum.{u}) (k : ℕ) (j : 𝓘) (x : (F.obj j).X k) (w)
    (t : OnePoint.sphere 1) :
    (hocolim.obj F).σ k (collapse F k (hocolimIncl F k j (x, w))) t =
      collapse F (k + 1) (hocolimIncl F (k + 1) j ((F.obj j).σ k x t, w))
  /-- `γ · ι_j(x, w) = ι_j(γ · x, w)` for `γ ∈ Σₖ`. -/
  act_collapse_hocolimIncl (F : 𝓘 ⥤ SymmetricSpectrum.{u}) (k : ℕ) (γ : Equiv.Perm (Fin k))
    (j : 𝓘) (x : (F.obj j).X k) (w) :
    (hocolim.obj F).act k γ (collapse F k (hocolimIncl F k j (x, w))) =
      collapse F k (hocolimIncl F k j ((F.obj j).act k γ x, w))
  /-- `(hocolim_I τ)(ι_j(x, w)) = ι_j(τ_j(x), w)`. -/
  app_map_collapse_hocolimIncl {F G : 𝓘 ⥤ SymmetricSpectrum.{u}} (τ : F ⟶ G) (k : ℕ) (j : 𝓘)
    (x : (F.obj j).X k) (w) :
    Hom.app (hocolim.map τ) k (collapse F k (hocolimIncl F k j (x, w))) =
      collapse G k (hocolimIncl G k j (Hom.app (τ.app j) k x, w))

/-- Shipley's detection functor `DX = hocolim_I DX` on symmetric spectra of simplicial sets.
See more: Schwede, Symmetric spectra, Definition 8.51.
Catalogue: ht-def-shipley-s-detection-functor-d. -/
def DetectionDiagram.detection (P : DetectionDiagram.{u}) (H : DiagramHocolim.{u}) :
    SSet.SymmetricSpectrum.{u} ⥤ SymmetricSpectrum.{u} :=
  P.diagram ⋙ H.hocolim

/-- Shipley's detection functor on symmetric spectra of spaces, `DY = D(SY)`: the singular
functor `S = singFunctor` followed by `D`, an endofunctor of `Sp^T`.
See more: Schwede, Symmetric spectra, Definition 8.51.
Catalogue: ht-def-shipley-s-detection-functor-d. -/
def DetectionDiagram.detectionTop (P : DetectionDiagram.{u}) (H : DiagramHocolim.{u}) :
    SymmetricSpectrum.{u} ⥤ SymmetricSpectrum.{u} :=
  singFunctor ⋙ P.detection H

end SymmetricSpectrum
