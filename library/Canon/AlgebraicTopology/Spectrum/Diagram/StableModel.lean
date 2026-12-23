import Canon.AlgebraicTopology.ModelCategory.Transferred
import Canon.AlgebraicTopology.Spectrum.Diagram.StableEquivalence
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

open CategoryTheory Limits HomotopicalAlgebra OnePoint unitInterval

noncomputable section

universe u

/-- `f ∧ g : X ∧ Y → X' ∧ Y'`, `x ∧ y ↦ f x ∧ g y`, for based `f`, `g`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 9.3.
Catalogue: ht-con-the-set-k-of-generating-acyclic-q-cofibrations-for-the-stabl. -/
def SmashProduct.map {X X' Y Y' : Type*} {x₀ : X} {y₀ : Y} {x₀' : X'} {y₀' : Y'} (f : X → X')
    (g : Y → Y') (hf : f x₀ = x₀') (hg : g y₀ = y₀') :
    SmashProduct x₀ y₀ → SmashProduct x₀' y₀' :=
  Quot.map (Prod.map f g) fun _ _ h =>
    ⟨h.1.imp (fun e => (congrArg f e).trans hf) fun e => (congrArg g e).trans hg,
      h.2.imp (fun e => (congrArg f e).trans hf) fun e => (congrArg g e).trans hg⟩

namespace MatrixGroupSpectrum

variable {G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ)}

variable (G) in
/-- The smash `X ∧ A₊` of a `D`-spectrum with a space: a bifunctor with natural homeomorphisms
`(X ∧ A₊)ₘ ≅ Xₘ ∧ A₊` (`A₊ = A ⊕ ∗`) carrying `σ` and the `Gₘ`-action to those of `Xₘ`, and a
natural isomorphism `X ≅ X ∧ ∗₊` which is `x ↦ x ∧ ∗` levelwise.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 9.3.
Catalogue: ht-con-the-set-k-of-generating-acyclic-q-cofibrations-for-the-stabl. -/
structure SpaceTensor where
  obj : MatrixGroupSpectrum.{u} ℝ G ⥤ TopCat.{u} ⥤ MatrixGroupSpectrum.{u} ℝ G
  levelHomeo (X : MatrixGroupSpectrum.{u} ℝ G) (A : TopCat.{u}) (m : ℕ) :
    ((obj.obj X).obj A).X m ≃ₜ SmashProduct (X.base m) (Sum.inr PUnit.unit : A ⊕ PUnit.{u + 1})
  levelHomeo_mapLeft {X Y : MatrixGroupSpectrum.{u} ℝ G} (f : X ⟶ Y) (A : TopCat.{u}) (m : ℕ) w :
    levelHomeo Y A m (((obj.map f).app A).f m w) =
      SmashProduct.map (f.f m) id (f.f_base m) rfl (levelHomeo X A m w)
  levelHomeo_mapRight (X : MatrixGroupSpectrum.{u} ℝ G) {A B : TopCat.{u}} (g : A ⟶ B) (m : ℕ) w :
    levelHomeo X B m (((obj.obj X).map g).f m w) =
      SmashProduct.map id (Sum.map g.hom id) rfl rfl (levelHomeo X A m w)
  levelHomeo_σ (X : MatrixGroupSpectrum.{u} ℝ G) (A : TopCat.{u}) (n p : ℕ) w
    (v : OnePoint (Fin p → ℝ)) : levelHomeo X A (n + p) (((obj.obj X).obj A).σ n p _ rfl w v) =
      SmashProduct.map (X.σ n p _ rfl · v) id (X.σ_base n p _ rfl v) rfl (levelHomeo X A n w)
  levelHomeo_act (X : MatrixGroupSpectrum.{u} ℝ G) (A : TopCat.{u}) (n : ℕ) (B : G n) w :
    levelHomeo X A n (((obj.obj X).obj A).act n B w) =
      SmashProduct.map (X.act n B) id (X.act_base n B) rfl (levelHomeo X A n w)
  unit : 𝟭 _ ≅ obj.flip.obj (TopCat.of PUnit.{u + 1})
  levelHomeo_unit (X : MatrixGroupSpectrum.{u} ℝ G) (m : ℕ) (x : X.X m) :
    levelHomeo X _ m ((unit.hom.app X).f m x) = SmashProduct.mk _ _ x (Sum.inl PUnit.unit)

/-- The end inclusion `X ≅ X ∧ ∗₊ → X ∧ I₊`, `x ↦ x ∧ t`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 9.3.
Catalogue: ht-con-the-set-k-of-generating-acyclic-q-cofibrations-for-the-stabl. -/
def SpaceTensor.endInclusion (T : SpaceTensor.{u} G) (X : MatrixGroupSpectrum.{u} ℝ G) (t : I) :
    X ⟶ (T.obj.obj X).obj (TopCat.of (ULift.{u} I)) :=
  T.unit.hom.app X ≫ (T.obj.obj X).map (TopCat.ofHom (ContinuousMap.const _ (ULift.up t)))

/-- Auxiliary: the set `K = FJ ∪ ⋃ₙ Kₙ`, `Kₙ = {kₙ □ i | i ∈ I}`, at arbitrary classes `Igen`,
`Jgen` of maps of spaces in place of the source's `I`, `J`: `kₙ : Fₙ₊₁S¹ → Mλₙ` is the end at `1`
of a mapping cylinder `Mλₙ = (Fₙ₊₁S¹ ∧ I₊) ∪_{λₙ} FₙS⁰` (any pushout, glued at `0`) and `kₙ □ i` is
any Leibniz pushout of `kₙ` and `i` for `∧`; `FJ = {F_d j | j ∈ J}` (`I`, `J` are `Igen`, `Jgen`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 9.3
(auxiliary; the printed notion is `stableGeneratingAcyclicQCofibrationsOfDisks`).
Catalogue: ht-con-the-set-k-of-generating-acyclic-q-cofibrations-for-the-stabl. -/
def stableGeneratingAcyclicQCofibrations (T : SpaceTensor.{u} G)
    (P : ∀ n, FreeOnSphere.{u} G (n + 1) 1) (Q : ∀ n, FreeOnSphere.{u} G n 0)
    (F : ℕ → TopCat.{u} ⥤ MatrixGroupSpectrum.{u} ℝ G) (adj : ∀ n, F n ⊣ spaceEval n)
    (Igen Jgen : MorphismProperty TopCat.{u}) : MorphismProperty (MatrixGroupSpectrum.{u} ℝ G) :=
  generatingMapsOn (fun n : ℕ => spaceEval n) Set.univ F adj Jgen ⊔
    fun _ _ f => ∃ (n : ℕ) (M : MatrixGroupSpectrum.{u} ℝ G) (inl : _ ⟶ M) (inr : (Q n).obj ⟶ M),
      IsPushout (T.endInclusion (P n).obj 0) (lambda (P n) (Q n)) inl inr ∧
      ∃ (A B : TopCat.{u}) (i : A ⟶ B), Igen i ∧
        ∃ po : T.obj.PushoutObjObj (T.endInclusion (P n).obj 1 ≫ inl) i,
          Arrow.mk po.ι = Arrow.mk f

/-- The set `K = FJ ∪ ⋃ₙ Kₙ` of generating acyclic q-cofibrations, at the source's sets of maps
of spaces `I = {∂𝔻ᵐ → 𝔻ᵐ | m ≥ 0}` (`∂𝔻⁰ = ∅`: the case `∗ → S⁰`) and
`J = {𝔻ᵐ → 𝔻ᵐ × I, x ↦ (x, 0) | m ≥ 0}`, read unbased: the disjoint basepoints are added by
`F n ⊣ Evₙ` and by `SpaceTensor` (`X ∧ A₊`). `Kₙ = {kₙ □ i | i ∈ I}`, `kₙ : Fₙ₊₁S¹ → Mλₙ` the end
at `1` of a mapping cylinder `Mλₙ` glued at `0` along `λₙ`. Every choice of the pushouts `Mλₙ`
and `kₙ □ i` is admitted, so `K` is a class of maps closed under the choice of pushouts.
Not claimed: that `K` is independent of `T`, `P`, `Q`, `F` up to isomorphism of arrows.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 9.3 (`I`,
`J`: Definition 6.2).
Catalogue: ht-con-the-set-k-of-generating-acyclic-q-cofibrations-for-the-stabl. -/
def stableGeneratingAcyclicQCofibrationsOfDisks (T : SpaceTensor.{u} G)
    (P : ∀ n, FreeOnSphere.{u} G (n + 1) 1) (Q : ∀ n, FreeOnSphere.{u} G n 0)
    (F : ℕ → TopCat.{u} ⥤ MatrixGroupSpectrum.{u} ℝ G) (adj : ∀ n, F n ⊣ spaceEval n) :
    MorphismProperty (MatrixGroupSpectrum.{u} ℝ G) :=
  stableGeneratingAcyclicQCofibrations T P Q F adj
    (MorphismProperty.ofHoms fun m : ℕ => TopCat.diskBoundaryInclusion.{u} m)
    (MorphismProperty.ofHoms fun m : ℕ => TopCat.ofHom (Y := TopCat.of (TopCat.disk.{u} m × I))
      ⟨fun x => (x, 0), continuous_id.prodMk continuous_const⟩)

end MatrixGroupSpectrum

namespace OrthogonalSpectrum

/-- For closed `K ≤ O(n)` and `ρ : K → O(m)`: `σ̃ : Xₙ → map_*(Sᵐ, Xₙ₊ₘ)` on `K`-fixed points,
`K` acting on `Xₙ` through `O(n)`, on `Sᵐ` through `ρ`, on `Xₙ₊ₘ` through `k ⊕ ρ k`, on based maps
by conjugation: the fixed `ω` satisfy `ω(ρ(k)v) = (k ⊕ ρ k)·ω(v)`.
See more: Schwede, Global homotopy theory, Definition 4.3.32.
Catalogue: ht-def-positive-spectrum. -/
def fixedAdjointStructureMap (X : OrthogonalSpectrum.{u}) (n m : ℕ)
    (K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)) (ρ : K →* Matrix.orthogonalGroup (Fin m) ℝ) :
    C({x : X.X n // ∀ k : K, X.act n k x = x},
      {ω : SphereLoopSpace m (X.base (n + m)) //
        ∀ (k : K) (C : Matrix.orthogonalGroup (Fin (n + m)) ℝ),
          C.1 = MatrixGroupSpectrum.blockMatrix rfl (k : Matrix.orthogonalGroup (Fin n) ℝ).1
            (ρ k).1 →
          ∀ v, ω.1 (OnePoint.map (ρ k).1.mulVec v) = X.act (n + m) C (ω.1 v)}) :=
  ⟨fun x => ⟨X.adjointStructureMap n m x.1, fun k C hC v =>
    (congrArg (fun y => X.σ n m (n + m) rfl y _) (x.2 k)).symm.trans
      (X.σ_equivariant n m _ rfl k (ρ k) C hC x.1 v)⟩,
    ((X.adjointStructureMap n m).continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- `X` is a positive global Ω-spectrum: for compact Lie groups `G` and suitable `G`-data `V` and
faithful `W ≠ 0`, the adjoint structure map `σ̃ : X(W) → map_*(S^V, X(V ⊕ W))` is a `G`-weak
equivalence. Here this is encoded as: for `n > 0`, closed `K ≤ O(n)` and continuous
`ρ : K → O(m)`, `σ̃` is a weak homotopy equivalence on `K`-fixed points.
See more: Schwede, Global homotopy theory, Definition 4.3.32.
Catalogue: ht-def-positive-spectrum. -/
def IsPositiveGlobalOmegaSpectrum (X : OrthogonalSpectrum.{u}) : Prop :=
  ∀ n m, 0 < n → ∀ K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ),
    IsClosed (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)) →
    ∀ ρ : K →* Matrix.orthogonalGroup (Fin m) ℝ, Continuous ρ →
      (X.fixedAdjointStructureMap n m K ρ).IsWeakHomotopyEquiv

end OrthogonalSpectrum
