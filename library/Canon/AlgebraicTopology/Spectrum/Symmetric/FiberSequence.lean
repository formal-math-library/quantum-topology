import Canon.AlgebraicTopology.Spectrum.Sequential
import Canon.AlgebraicTopology.Spectrum.Symmetric.CofiberSequence
import Canon.AlgebraicTopology.Spectrum.Symmetric.Linearization
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

universe w v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace CategoryTheory.SymmetricSpectrumIn

open Limits MonoidalRightAction Simplicial

variable {C : Type*} [Category C] [HasTerminal C] [MonoidalRightAction SSet.{u} C]

/-- The composite `fⁿ⁺ᵐ⁻¹ ∘ ⋯ ∘ fⁿ : Xⁿ → Xⁿ⁺ᵐ` of `m` consecutive maps of a sequence
`X⁰ → X¹ → ⋯` of symmetric spectra in `C`.
See more: Schwede, Symmetric spectra, Example 2.21.
Catalogue: ht-con-diagonal-of-a-sequential-diagram-of-spectra. -/
def seqComp (X : ℕ → SymmetricSpectrumIn.{u} C) (f : ∀ i, X i ⟶ X (i + 1)) (n : ℕ) :
    ∀ m, X n ⟶ X (n + m) :=
  fun m => Nat.rec (motive := fun m => X n ⟶ X (n + m)) (𝟙 _) (fun m g => g ≫ f (n + m)) m

/-- The diagonal `diag_i Xⁱ` of a sequence `X⁰ → X¹ → ⋯` of symmetric spectra in `C`: level `n` is
`Xⁿₙ` with the `Σₙ`-action of `Xⁿ`, and the structure map `Xⁿₙ ∧ S¹ → Xⁿ⁺¹ₙ₊₁` is `fⁿₙ₊₁ ∘ σⁿₙ`.
The iterated `σᵐ` is `σᵐ` of `Xⁿ` followed by `Xⁿ → Xⁿ⁺ᵐ` at level `n + m`, hence equivariant.
See more: Schwede, Symmetric spectra, Example 2.21.
Catalogue: ht-con-diagonal-of-a-sequential-diagram-of-spectra. -/
def diagonal (X : ℕ → SymmetricSpectrumIn.{u} C) (f : ∀ i, X i ⟶ X (i + 1)) :
    SymmetricSpectrumIn.{u} C where
  X n := (X n).X n
  base n := (X n).base n
  act n := (X n).act n
  act_base n γ := (X n).act_base n γ
  σ n := (X n).σ n ≫ (f n).app (n + 1)
  σ_base n := by
    rw [← Category.assoc, (X n).σ_base, Category.assoc, (f n).base]
  σ_boundary n := by
    rw [← Category.assoc, (X n).σ_boundary, Category.assoc, (f n).base]
  equivariant n m γ τ := by
    have hs : ∀ {Y : ℕ → C} (τ : ∀ k, Y k ⊙ᵣ (Δ[1] : SSet.{u}) ⟶ Y (k + 1)) (m : ℕ),
        iterStructureMap τ n (m + 1) = (Y n ⊴ᵣ SSet.cubeSplit m) ≫ (αᵣ (Y n) _ _).hom ≫
          (iterStructureMap τ n m ⊵ᵣ (Δ[1] : SSet.{u})) ≫ τ (n + m) := fun _ _ => rfl
    have hc : ∀ m, (seqComp X f n (m + 1)).app (n + (m + 1)) =
        (seqComp X f n m).app (n + m + 1) ≫ (f (n + m)).app (n + m + 1) := fun _ => rfl
    have key : ∀ m, iterStructureMap (X := fun k => (X k).X k)
        (fun k => (X k).σ k ≫ (f k).app (k + 1)) n m =
          iterStructureMap (X n).σ n m ≫ (seqComp X f n m).app (n + m) := by
      intro m
      induction m with
      | zero => exact (Category.comp_id _).symm
      | succ m ih =>
        rw [hs, hs, ih, hc, comp_actionHomLeft]
        simp only [Category.assoc]
        rw [reassoc_of% (seqComp X f n m).σ (n + m)]
    rw [key, reassoc_of% (X n).equivariant n m γ τ, (seqComp X f n m).act, Category.assoc]

end CategoryTheory.SymmetricSpectrumIn

end

namespace CategoryTheory.MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The canonical isomorphism `a₂ : X ∧ (S¹ ∧ Y) ≅ S¹ ∧ (X ∧ Y)`, with `S¹` an object `s`: the
inverse associator, the symmetry isomorphism `τ_{X,S¹}` swapping `S¹` past `X` smashed with `Y`,
then the associator.
See more: Schwede, Symmetric spectra, §6.2, unnumbered (prose before Theorem 6.16).
Catalogue: ht-con-canonical-isomorphisms-relating-suspension-and-smash-product. -/
def tensorLeftComm (s X Y : C) : X ⊗ (s ⊗ Y) ≅ s ⊗ (X ⊗ Y) :=
  (α_ X s Y).symm ≪≫ whiskerRightIso (β_ X s) Y ≪≫ α_ s X Y

end CategoryTheory.MonoidalCategory

noncomputable section

namespace SymmetricSpectrum.HomotopySetting

variable {C : Type u} [Category.{v} C] (S : HomotopySetting.{w} C)

/-- A family `τ_k : π_k → π_{k+l}(− ∧ Y)`, `k ∈ ℤ`, of natural transformations out of the true
homotopy groups is stable if for every `k` and every `X` the square (6.19) commutes: `S¹ ∧ −`
followed by `τ_{1+k}` at `S¹ ∧ X` and `(a₁)_*` equals `τ_k` at `X` followed by `S¹ ∧ −`. Here
`S¹ ∧ −` is the suspension isomorphism `π_k X ≅ π_{1+k}(S¹ ∧ X)`. The setting's `S¹ ∧ −` is `s ⊗ −`
through `e`, and `a₁ : (S¹ ∧ X) ∧ Y ≅ S¹ ∧ (X ∧ Y)` is the associator transported along `e`.
See more: Schwede, Symmetric spectra, equation (6.19), in the proof of Theorem 6.16.
Catalogue: ht-def-stable-collection-of-natural-transformations-out-of-true-hom. -/
def IsStableFamily [MonoidalCategory C] (s : C) (e : S.susp ≅ tensorLeft s) (Y : C) (l : ℤ)
    (τ : ∀ k : ℤ, S.trueHomotopy k ⟶ tensorRight Y ⋙ S.trueHomotopy (k + l)) : Prop :=
  ∀ (k : ℤ) (X : C),
    (S.suspIso k X).hom ≫ (τ (1 + k)).app (S.susp.obj X) ≫
        (S.trueHomotopy (1 + k + l)).map (e.hom.app X ▷ Y ≫ (α_ s X Y).hom ≫ e.inv.app (X ⊗ Y)) =
      (τ k).app X ≫ (S.suspIso (k + l) (X ⊗ Y)).hom ≫
        eqToHom (congrArg (fun m => (S.trueHomotopy m).obj (S.susp.obj (X ⊗ Y)))
          (add_assoc 1 k l).symm)

/-- The connecting map `δ : π̂_{1+k} Y → π̂_k F` of a levelwise Serre fibration `f : X → Y` with
strict fibre `F`: the naive connecting map `π̂_{1+k} Y → π̂_k F(f)` of the homotopy fibre (2.15)
followed by the inverse of `c_* : π̂_k F → π̂_k F(f)`, with `c : F → F(f)` the comparison from the
strict to the homotopy fibre. For a levelwise Serre fibration `c` is a level equivalence, so `c_*`
is invertible.
See more: Schwede, Symmetric spectra, p. 30, prose.
Catalogue: ht-con-connecting-morphism-for-a-levelwise-serre-fibration-of-seque. -/
def naiveStrictFiberConnecting (k : ℤ) {X Y F : C} (f : X ⟶ Y)
    (c : F ⟶ S.fiber.obj (Arrow.mk f)) [IsIso ((S.naive k).map c)] :
    (S.naive (1 + k)).obj Y ⟶ (S.naive k).obj F :=
  S.naiveFiberConnecting k f ≫ inv ((S.naive k).map c)

end SymmetricSpectrum.HomotopySetting
