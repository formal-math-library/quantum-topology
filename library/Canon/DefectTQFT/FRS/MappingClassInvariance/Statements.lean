import Canon.DefectTQFT.FRS.Correlator
import Canon.DefectTQFT.FRS.Isotopy
import Canon.DefectTQFT.FRS.Symmetry
import Canon.TensorCat.FRS.SpecialFrobenius
import Canon.TensorCat.ModularTensorCategory

/-!
# Invariance of correlators under mapping classes

An orientation-preserving isomorphism of world sheets lifts to the doubles, and the lift carries
correlators to correlators; that of a mapping class of a sheet fixes them.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj AlgebraicTopology TensorCat
open scoped ContDiff Manifold

namespace DefectTQFT.FRS

/-- **Invariance of correlators under mapping classes.** Let `C` be a modular tensor category
over `ℂ`, with a square root `D` of its dimension, and `A` a special symmetric Frobenius algebra
in it.  Then the Reshetikhin–Turaev theory exists and, in it, every oriented world sheet has a
double and every double has a correlator, exactly one if `A` is normalised by `m ∘ Δ = id`.

* For every isomorphism `f : X → Y` of oriented world sheets and doubles of `X` and `Y`, `f` has
  exactly one lift `f̂` to the doubles, and it carries the Lagrangian subspace to the Lagrangian
  subspace; the mapping class of `f` has a representative whose lift has an operator, the value of
  the theory on its mapping cylinder; operators compose without anomaly; and every such operator
  carries every correlator of `X` to a correlator of `Y`.
* For every representative `f` of an element of `Map(X)`, every operator of its lift fixes every
  correlator of `X`.

Catalogue: qt-thm-w-mapping-class-group-invariance-of-the-tft-constr
Convention: special: `m ∘ Δ`, `ε ∘ η` non-zero scalars; `C(X)` is one vector once normalised, and each decomposition's vector is fixed; smooth isotopy for isotopy; operators need framing rays kept, which some representative of each class does; Lagrangians in cohomology; orientations reversed.
First proved or stated (we believe): Fjelstad, Fuchs, Runkel, Schweigert (2005), TFT construction of RCFT correlators V: Proof of modular invariance and factorisation. -/
theorem correlator_map_eq {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C]
    [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsModularTensorCategory ℂ θ) {D : ℂ}
    (hD : D ^ 2 = premodularDim ℂ θ) {A : C} [FrobeniusObj A]
    (hA : IsSpecialSymmetricFrobenius ℂ θ A) :
    Nonempty (RTTheory ℂ θ D) ∧
    ∀ Z : RTTheory ℂ θ D,
    (∀ X : WorldSheet ℂ A, Nonempty (Double X) ∧
      ∀ Xd : Double X, (∃ x, IsCorrelator Z Xd x) ∧
        (Δ[A] ≫ μ[A] = 𝟙 A → ∃! x, IsCorrelator Z Xd x)) ∧
    (∀ (X Y : WorldSheet ℂ A) (Xd : Double X) (Yd : Double Y) (f : WorldSheet.Iso X Y),
      (∃! g : Xd.surface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Yd.surface.surface.carrier,
        Xd.IsLift Yd f g) ∧
      (∀ g, Xd.IsLift Yd f g → Yd.surface.lagrangian.map
        (singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩) = Xd.surface.lagrangian) ∧
      (∃ (f₁ : WorldSheet.Iso X Y) (g : _) (φ : Z.obj Xd.surface ⟶ Z.obj Yd.surface),
        f.IsIsotopic f₁ ∧ Xd.IsLift Yd f₁ g ∧ IsCylinderOperator Z.map g φ) ∧
      (∀ (W : WorldSheet ℂ A) (Wd : Double W) (f' : WorldSheet.Iso Y W) g g'
          (φ : Z.obj Xd.surface ⟶ Z.obj Yd.surface) (φ' : Z.obj Yd.surface ⟶ Z.obj Wd.surface),
        Xd.IsLift Yd f g → Yd.IsLift Wd f' g' → IsCylinderOperator Z.map g φ →
          IsCylinderOperator Z.map g' φ' → IsCylinderOperator Z.map (g.trans g') (φ ≫ φ')) ∧
      ∀ g (φ : Z.obj Xd.surface ⟶ Z.obj Yd.surface), Xd.IsLift Yd f g →
        IsCylinderOperator Z.map g φ → ∀ x, IsCorrelator Z Xd x →
          IsCorrelator Z Yd (φ x)) ∧
    ∀ (X : WorldSheet ℂ A) (Xd : Double X) (f : WorldSheet.Iso X X) g
      (φ : Z.obj Xd.surface ⟶ Z.obj Xd.surface), Xd.IsLift Xd f g →
        IsCylinderOperator Z.map g φ → ∀ x, IsCorrelator Z Xd x → φ x = x :=
  sorry

end DefectTQFT.FRS
