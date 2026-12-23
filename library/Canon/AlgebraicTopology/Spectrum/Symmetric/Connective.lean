import Canon.AlgebraicTopology.Spectrum.Diagram.GammaSpace
import Canon.AlgebraicTopology.Spectrum.Diagram.StableEquivalence
import Canon.AlgebraicTopology.Spectrum.Symmetric.TrueHomotopyGroups
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

open CategoryTheory Limits

universe w v u v₁ u₁ u₂

namespace SymmetricSpectrum.HomotopySetting

variable {C : Type u} [Category.{v} C] (S : HomotopySetting.{w} C)

/-- A symmetric spectrum `X` is *`n`-connected* (`n ∈ ℤ`) if its true homotopy groups `π_k X`
vanish for all `k ≤ n`; connective is the case `n = -1`.
See more: Schwede, Symmetric spectra, p. 264, prose (between Example 5.20 and Proposition 5.21).
Catalogue: ht-def-n-connected-spectrum. -/
def IsNConnected (n : ℤ) (X : C) : Prop := ∀ k ≤ n, IsZero ((S.trueHomotopy k).obj X)

/-- A spectrum `X` is *bounded below* if there is a degree below which all its (true)
homotopy groups vanish: `X` is `n`-connected for some `n ∈ ℤ`.
See more: Schwede, Symmetric spectra, p. 292, prose.
Catalogue: ht-def-bounded-below-spectrum. -/
def IsBoundedBelow (X : C) : Prop := ∃ n : ℤ, S.IsNConnected n X

/-- The *connective cover* of `O`-algebras (`O` an operad with each `O(n)`
connective), on a category `A` of `O`-algebras with forgetful functor `U` to symmetric spectra: a
functor `τ≥0 : O-alg → O-alg` with a natural morphism of `O`-algebras `τ≥0 A → A` such that
`τ≥0 A` is connective and `τ≥0 A → A` is an isomorphism on `π_k` for every `k ≥ 0`.
See more: Schwede, Symmetric spectra, Theorem 7.8(i).
Catalogue: ht-con-connective-cover-2. -/
structure ConnectiveCover {A : Type u₁} [Category.{v₁} A] (U : A ⥤ C) where
  /-- The functor `τ≥0`. -/
  cover : A ⥤ A
  /-- The natural morphism `τ≥0 A → A`. -/
  toSelf : cover ⟶ 𝟭 A
  /-- `τ≥0 A` is connective. -/
  isNConnected_cover (a : A) : S.IsNConnected (-1) (U.obj (cover.obj a))
  /-- `τ≥0 A → A` is an isomorphism on `π_k` for `k ≥ 0`. -/
  isIso_map_toSelf (a : A) (k : ℤ) : 0 ≤ k → IsIso ((S.trueHomotopy k).map (U.map (toSelf.app a)))

end SymmetricSpectrum.HomotopySetting

namespace SymmetricSpectrum

/-- The input to (4.27) on a category `C` of symmetric spectra: `S¹ ∧ − ⊣ Ω`, the shift `sh` with
its left adjoint `Σ`, the interchange `Ω(sh A) ≅ sh(Ω A)` (an identity in the source), and the
natural morphism `λ_A : S¹ ∧ A → sh A` of (3.12).
See more: Schwede, Symmetric spectra, equation (4.27).
Catalogue: ht-con-the-natural-morphisms-a-a-a-and-a-s-1-a-a. -/
structure LambdaSetting (C : Type u) [Category.{v} C] where
  /-- The suspension `S¹ ∧ −`. -/
  susp : C ⥤ C
  /-- The loop functor `Ω`. -/
  loop : C ⥤ C
  /-- The adjunction `S¹ ∧ − ⊣ Ω`. -/
  adj : susp ⊣ loop
  /-- The shift `sh`. -/
  shift : C ⥤ C
  /-- The functor `Σ`, left adjoint to `sh`. -/
  desusp : C ⥤ C
  /-- The adjunction `Σ ⊣ sh`. -/
  shiftAdj : desusp ⊣ shift
  /-- The interchange `Ω(sh A) ≅ sh(Ω A)`. -/
  shiftLoop : shift ⋙ loop ≅ loop ⋙ shift
  /-- The natural morphism `λ_A : S¹ ∧ A → sh A`. -/
  lambda : susp ⟶ shift

namespace LambdaSetting

variable {C : Type u} [Category.{v} C] (L : LambdaSetting C)

/-- `λ̃_A : A → Ω(sh A) = sh(Ω A)`, the `(S¹ ∧ −, Ω)`-adjoint of `λ_A` (4.16).
See more: Schwede, Symmetric spectra, equation (4.27).
Catalogue: ht-con-the-natural-morphisms-a-a-a-and-a-s-1-a-a. -/
def lambdaTilde : 𝟭 C ⟶ L.loop ⋙ L.shift :=
  L.adj.unit ≫ Functor.whiskerRight L.lambda L.loop ≫ L.shiftLoop.hom

/-- `λ̄_A : ΣA → ΩA`, the composite `ΣA → Σ(sh(ΩA)) → ΩA` of `Σ λ̃_A` and the counit of `Σ ⊣ sh`.
See more: Schwede, Symmetric spectra, equation (4.27).
Catalogue: ht-con-the-natural-morphisms-a-a-a-and-a-s-1-a-a. -/
def lambdaBar : L.desusp ⟶ L.loop :=
  (Functor.leftUnitor L.desusp).inv ≫ Functor.whiskerRight L.lambdaTilde L.desusp ≫
    (Functor.associator L.loop L.shift L.desusp).hom ≫
    Functor.whiskerLeft L.loop L.shiftAdj.counit ≫ (Functor.rightUnitor L.loop).hom

/-- `λ̂_A : S¹ ∧ ΣA → A`, the composite `S¹ ∧ ΣA → S¹ ∧ ΩA → A` of `S¹ ∧ λ̄_A` and the evaluation.
See more: Schwede, Symmetric spectra, equation (4.27).
Catalogue: ht-con-the-natural-morphisms-a-a-a-and-a-s-1-a-a. -/
def lambdaHat : L.desusp ⋙ L.susp ⟶ 𝟭 C :=
  Functor.whiskerRight L.lambdaBar L.susp ≫ L.adj.counit

end LambdaSetting

end SymmetricSpectrum

/-- A functor `X : W ⥤ PointedTopCat` out of a category `W` whose objects have underlying based
spaces `ι A` is *strictly connective* if `X(A)` is `n`-connected whenever `ι A` is (`n ≥ 0`; `π_k`
trivial for `k ≤ n` at every basepoint). MMSS's case is `WSpace.IsStrictlyConnective`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 17.17 (part).
Catalogue: ht-def-strictly-connective-w-space. -/
def CategoryTheory.Functor.IsStrictlyConnective {W : Type u₁} [Category.{v₁} W]
    (X : W ⥤ PointedTopCat.{u₂}) (ι : W ⥤ PointedTopCat.{u}) : Prop :=
  ∀ (A : W) (n : ℕ),
    (∀ k ≤ n, ∀ a : (ι.obj A).right, Subsingleton (HomotopyGroup (Fin k) (ι.obj A).right a)) →
      ∀ k ≤ n, ∀ x : (X.obj A).right, Subsingleton (HomotopyGroup (Fin k) (X.obj A).right x)

/-- A `W`-space `X` is *strictly connective* if `X(A)` is `n`-connected whenever the finite based
CW complex `A` is (`n ≥ 0`; `π_k` trivial for `k ≤ n` at every basepoint).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 17.17 (part).
Catalogue: ht-def-strictly-connective-w-space. -/
def WSpace.IsStrictlyConnective (X : WSpace) : Prop :=
  (PointedTop.ContinuousFunctorOn.toFunctor X ⋙ PointedTop.toPointedTopCat).IsStrictlyConnective
    (ObjectProperty.ι PointedTop.IsFiniteCW.{0} ⋙ PointedTop.toPointedTopCat)

namespace GSpectrum

variable {G : Type u₁} [Group G] [TopologicalSpace G] {C : Type u} [Category.{v} C]
  (pi : ℤ → {H : Subgroup G // IsClosed (H : Set G)} → C ⥤ AddCommGrpCat.{w})

/-- A `G`-spectrum `E` (with equivariant homotopy groups `pi q H = π_q^H`) is *`n`-connected* if
`π_q^H E = 0` for all `q ≤ n` and all closed subgroups `H ⊆ G`.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Definition 4.4(iii).
Catalogue: ht-def-connective-spectrum. -/
def IsNConnected (n : ℤ) (E : C) : Prop := ∀ q ≤ n, ∀ H, IsZero ((pi q H).obj E)

/-- A `G`-spectrum is *connective* if it is `(-1)`-connected.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Definition 4.4(iii).
Catalogue: ht-def-connective-spectrum. -/
def IsConnective (E : C) : Prop := IsNConnected pi (-1) E

/-- A `G`-spectrum is *bounded below* if it is `n`-connected for some `n ∈ ℤ`.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Definition 4.4(iii).
Catalogue: ht-def-connective-spectrum. -/
def IsBoundedBelow (E : C) : Prop := ∃ n : ℤ, IsNConnected pi n E

end GSpectrum

/-- A map `f : X → Y` is *`m`-connected* (`m ≥ 0`) if for `0 ≤ k ≤ m`, every `α : ∂Dᵏ → X` and
`β : Dᵏ → Y` with `β|∂Dᵏ = f ∘ α` extend to some `λ : Dᵏ → X` with `λ|∂Dᵏ = α` and
`f ∘ λ ≃ β` rel `∂Dᵏ` (`Dᵏ` the closed unit ball of `ℝᵏ`; `∂D⁰ = ∅`).
See more: Schwede, Global homotopy theory, p. 257, prose (unnumbered, recalled before
Proposition 3.1.44).
Catalogue: ht-def-n-connected-map. -/
def ContinuousMap.IsNConnected {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (m : ℕ) : Prop :=
  ∀ k ≤ m, ∀ (α : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1, X))
    (β : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1, Y)),
    (∀ x, β (Set.inclusion Metric.sphere_subset_closedBall x) = f (α x)) →
    ∃ l : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1, X),
      (∀ x, l (Set.inclusion Metric.sphere_subset_closedBall x) = α x) ∧
      (f.comp l).HomotopicRel β {x | (x : EuclideanSpace ℝ (Fin k)) ∈ Metric.sphere 0 1}

namespace CategoryTheory.Triangulated.TStructure

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)

/-- The *Postnikov section* `τ_{≤n} : GH → GH_{≤n}`, left adjoint to the inclusion, for the
t-structure `t` (Schwede's `F = All`): `π_k(τ_{≤n} X) = 0` for `k > n`. Mathlib's t-structures are
cohomological (`t.IsGE X m` is `π_k X = 0` for `k > -m`), so `τ_{≤n}` is `t.truncGE (-n)`.
See more: Schwede, Global homotopy theory, Remark 4.4.11 (Postnikov sections).
Catalogue: ht-con-postnikov-section. -/
noncomputable def postnikovSection (n : ℤ) : C ⥤ C := t.truncGE (-n)

/-- The unit `X → τ_{≤n} X` of the Postnikov section, an isomorphism on `π_k` for `k ≤ n`.
See more: Schwede, Global homotopy theory, Remark 4.4.11 (Postnikov sections).
Catalogue: ht-con-postnikov-section. -/
noncomputable def postnikovUnit (n : ℤ) : 𝟭 C ⟶ t.postnikovSection n := t.truncGEπ (-n)

end CategoryTheory.Triangulated.TStructure
