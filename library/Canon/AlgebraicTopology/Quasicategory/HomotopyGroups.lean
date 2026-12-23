import Canon.AlgebraicTopology.Quasicategory.Basic
import Canon.AlgebraicTopology.SimplicialSet.Pointed
import Canon.AlgebraicTopology.Spectrum.Symmetric.Sequence
/-!
# Homotopy groups of ∞-groupoids

The file defines the spaces of composable sequences of maps in a simplicial set and the composition
law given by a section of the restriction to the spine, the loop space and the iterated loop spaces
of a pointed simplicial set, their sets of components, the homotopy groups, and the simplicial
spheres.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

variable (X : SSet.{u})

/-- The ∞-groupoid `X(x₀, …, xₙ)` of composable sequences `x₀ → ⋯ → xₙ` in `X`: the pullback of
the vertex evaluation `Hom(Δⁿ, X) ⟶ ∏_{i ≤ n} X` along `(x₀, …, xₙ) : Δ⁰ ⟶ ∏_{i ≤ n} X`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §3.7.7.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), §6.6
(opening); Remark 6.6.4(i); Proposition 6.6.10(ii).
Catalogue: ht-con-groupoid-of-composable-sequences-of-maps-in-an-category. -/
noncomputable def composableHomSpace {n : ℕ} (x : Fin (n + 1) → X _⦋0⦌) : SSet.{u} :=
  pullback
    (Pi.lift fun i => lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ (ihom.ev Δ[n]).app X)
    (Pi.lift fun i => const (X := Δ[0]) (x i))

namespace composableHomSpace

/-- Restriction of a composable sequence along an edge `f : Δ¹ ⟶ Δⁿ`: the map
`X(x₀, …, xₙ) ⟶ X(x_{f 0}, x_{f 1})` induced by `Hom(Δⁿ, X) ⟶ Hom(Δ¹, X)`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §3.7.7.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), §6.6
(opening); Remark 6.6.4(i); Proposition 6.6.10(ii).
Catalogue: ht-con-groupoid-of-composable-sequences-of-maps-in-an-category. -/
noncomputable def restrictEdge {n : ℕ} (x : Fin (n + 1) → X _⦋0⦌) (f : ⦋1⦌ ⟶ ⦋n⦌) :
    X.composableHomSpace x ⟶ X.homSpace (x (f.toOrderHom 0)) (x (f.toOrderHom 1)) :=
  pullback.lift (pullback.fst _ _ ≫ (MonoidalClosed.pre (SSet.stdSimplex.map f)).app X)
    (pullback.snd _ _ ≫ stdSimplex.isTerminalObj₀.from _) (by
      have hev (i : Fin 2) : (MonoidalClosed.pre (SSet.stdSimplex.map f)).app X ≫
          lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X =
          lift (const (stdSimplex.obj₀Equiv.symm (f.toOrderHom i))) (𝟙 _) ≫
            (ihom.ev Δ[n]).app X := by
        rw [← Category.assoc, comp_lift, comp_const, Category.comp_id,
          ← Category.id_comp ((MonoidalClosed.pre (SSet.stdSimplex.map f)).app X),
          ← lift_whiskerLeft, Category.assoc, MonoidalClosed.id_tensor_pre_app_comp_ev,
          ← Category.assoc, lift_whiskerRight, const_comp]
        rfl
      have hx (j : Fin (n + 1)) := pullback.condition
        (f := Pi.lift fun i => lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
          (ihom.ev Δ[n]).app X) (g := Pi.lift fun i => const (X := Δ[0]) (x i)) =≫ Pi.π _ j
      simp only [Category.assoc, Pi.lift_π, comp_const] at hx
      apply CartesianMonoidalCategory.hom_ext <;>
        simp only [Category.assoc, lift_fst, lift_snd, comp_const] <;>
        first
        | exact (Category.assoc _ _ _).trans
            ((congrArg (pullback.fst _ _ ≫ ·) (hev 0)).trans (hx _))
        | exact (Category.assoc _ _ _).trans
            ((congrArg (pullback.fst _ _ ≫ ·) (hev 1)).trans (hx _)))

/-- The map `X(x₀, …, xₙ) ⟶ ∏_{0 ≤ i < n} X(xᵢ, xᵢ₊₁)` restricting a composable sequence to its
spine. For an ∞-category it is a trivial fibration.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §3.7.7.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), §6.6
(opening); Remark 6.6.4(i); Proposition 6.6.10(ii).
Catalogue: ht-con-groupoid-of-composable-sequences-of-maps-in-an-category. -/
noncomputable def toSpine {n : ℕ} (x : Fin (n + 1) → X _⦋0⦌) :
    X.composableHomSpace x ⟶ ∏ᶜ fun i : Fin n => X.homSpace (x i.castSucc) (x i.succ) :=
  Pi.lift fun i => restrictEdge X x (SimplexCategory.mkOfSucc i)

/-- The composition law `∏_{0 ≤ i < n} X(xᵢ, xᵢ₊₁) ⟶ X(x₀, xₙ)` given by a section `s` of the
spine restriction followed by restriction along `γ : Δ¹ ⟶ Δⁿ`, `0 ↦ 0`, `1 ↦ n`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §3.7.7.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), §6.6.12;
Lurie, Kerodon.
Catalogue: ht-con-composition-law-on-mapping-groupoids-via-a-chosen-section. -/
noncomputable def compositionLaw {n : ℕ} (x : Fin (n + 1) → X _⦋0⦌)
    (s : SplitEpi (toSpine X x)) :
    (∏ᶜ fun i : Fin n => X.homSpace (x i.castSucc) (x i.succ)) ⟶
      X.homSpace (x 0) (x (Fin.last n)) :=
  s.section_ ≫ restrictEdge X x (SimplexCategory.diag n)

end composableHomSpace

end SSet

namespace PointedSSet

open SSet

/-- The loop space `Ω(X, x) = X(x, x)` of a pointed ∞-groupoid `(X, x)`. Its basepoint is the
identity `1ₓ`, the constant path `Δ¹ ⟶ Δ⁰ ⟶ X` at `x`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §3.8.1.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definition
6.6.3(ii); §6.7.1.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §1.1.8.
Catalogue: ht-con-loop-space. -/
noncomputable def loopSpace (X : PointedSSet.{u}) : PointedSSet.{u} :=
  Under.mk (show 𝟙_ SSet.{u} ⟶ X.right.homSpace (X.right.unitHomEquiv X.hom)
      (X.right.unitHomEquiv X.hom) from pullback.lift
    (const (X.right.unitHomEquiv X.hom) ≫ MonoidalClosed.curry (snd Δ[1] X.right))
    (const (stdSimplex.obj₀Equiv.symm 0)) (by
      have h (i : Fin 2) : MonoidalClosed.curry (snd Δ[1] X.right) ≫
          lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X.right =
          𝟙 _ := by
        have e : MonoidalClosed.curry (snd Δ[1] X.right) ≫
            lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) =
            lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
              (Δ[1] ◁ MonoidalClosed.curry (snd Δ[1] X.right)) := by
          apply CartesianMonoidalCategory.hom_ext <;>
            simp only [Nat.reduceAdd, stdSimplex.obj₀Equiv_symm_apply, comp_lift, comp_const,
              Category.comp_id, lift_fst, lift_snd, lift_whiskerLeft, Category.id_comp]
        rw [← Category.assoc, e, Category.assoc, MonoidalClosed.whiskerLeft_curry_ihom_ev_app]
        exact lift_snd _ _
      apply CartesianMonoidalCategory.hom_ext <;>
        simp only [Category.assoc, lift_fst, lift_snd, h, Category.comp_id, comp_const]))

/-- The iterated loop space `Ωⁿ(X, x)`: `Ω⁰(X, x) = (X, x)` and `Ωⁿ⁺¹(X, x) = Ω(Ωⁿ(X, x))`, each
based at its identity loop.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §3.8.1.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definition
6.6.3(ii); §6.7.1.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §1.1.8.
Catalogue: ht-con-loop-space. -/
noncomputable def iteratedLoopSpace (X : PointedSSet.{u}) (n : ℕ) : PointedSSet.{u} :=
  match n with
  | 0 => X
  | n + 1 => loopSpace (iteratedLoopSpace X n)

/-- The `n`-th homotopy group `πₙ(X, x) = π₀(Ωⁿ(X, x))` of a pointed ∞-groupoid, as the set of
path components of the iterated loop space, pointed at the component of the basepoint;
`π₁(X, x) = π₀(Ω(X, x))` is the fundamental group and `π₀(X, x)` is the pointed set of components.
For a Kan complex it is the homotopy group of the realization:
`PointedSSet.exists_homotopyGroup_equiv`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §3.8.1.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), §6.7.1;
Friedman, An elementary illustrated introduction to simplicial sets, arXiv:0809.4221.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §1.1.8, final paragraph.
Catalogue: ht-def-homotopy-groups-of-a-space. -/
noncomputable def homotopyGroup (X : PointedSSet.{u}) (n : ℕ) : Pointed.{u} :=
  ⟨π₀ (iteratedLoopSpace X n).right,
    π₀.mk ((iteratedLoopSpace X n).right.unitHomEquiv (iteratedLoopSpace X n).hom)⟩

/-- The simplicial spheres: `S⁰ = Δ[0]₊`, `S¹ = Δ[1]/∂Δ[1]` and `Sⁿ = S¹ ∧ Sⁿ⁻¹` for `n ≥ 2`, so
that `Sⁿ` is the `n`-fold smash power of `S¹`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §3.8.8.
See more: Hovey, Shipley, Smith, Symmetric spectra, arXiv:math/9801077, §1.1 (S⁰); §1.2 (S¹, Sᵖ).
Catalogue: ht-con-simplicial-n-sphere. -/
noncomputable def sphere (n : ℕ) : PointedSSet.{u} :=
  match n with
  | 0 => (disjointBasepoint SSet.{u}).obj (𝟙_ SSet.{u})
  | 1 => circle
  | n + 2 => smash.obj (circle, sphere (n + 1))

end PointedSSet
