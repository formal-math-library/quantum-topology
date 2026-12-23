/-
The clause of the handlebodies from the slabs of the steps.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.HandleVectors
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.KillingJoin
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.StepJoin
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.SphereScalar

/-!
# The clause of the handlebodies from the slabs

When the steps of the towers of a handlebody are read in the bimodule functors of vector spaces
as whiskered slabs, with the vectors of the colours as cells cut along the two circles of the
slabs, the cells of the handlebody and of its reverse are those of the vectors of the classes that
extend over it.

## Main results

* `FusionFieldTheory.Handles.Tower.LevelChains.IsSnocCut`, `IsInitCut`, `IsKillCut`: the slabs.
* `FusionFieldTheory.exists_handleVectors_of_slabs`: **the clause of the handlebodies.**
-/

open CategoryTheory Module Opposite Simplicial Bundle BordismB HigherBord
  HigherCat HigherCat.NUpleSimplicialSpace FiniteGauge FiniteGauge.PrincipalBundleB Manifold3
  Set TensorCat TensorCat.FinBimodCat
open TensorCat.FinTensorCat (vect)
open Surface.StandardModel (carrier radius)
open FusionFieldTheory.Handles.Tower (halfWidth levelIndex levelIndex_mono rev_levelIndex_le
  levelPlace levelVector SlabMargins LevelChains)
open scoped Manifold ContDiff CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory

open Stabilise

variable {X X' Q Q' : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 2) Q] [TopologicalSpace Q']
  [MulAction (Matrix.rotationGroup 3) Q']
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E']
  {pr : Q → X} {φ : Q → OrthonormalFrameB 2 E} {pr' : Q' → X'}
  {φ' : Q' → OrthonormalFrameB 3 E'} {u : Q → Q'}
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}
  {D : NUpleSimplicialSpace.{0} 1} {G : Type} [Group G] [Fintype G] {B : Type}
  [TopologicalSpace B] {k : Type} [Field k] [CharZero k]

namespace Handles.Tower.LevelChains

variable {hΦ : IsStabilisingIso Φ} {g : ℕ} {σ : Equiv.Perm (Fin g)} {lam : Fin g → ℝ}
  {c : Fin (g + 1) → ℝ} {η : ℝ} {M : SlabMargins σ lam c η}

/-- **A step cut along a slab.** The step of the chain of the height at the level `j` is, in the
bimodule functors of vector spaces, a whiskered transformation of a slab, in whose reading the
vectors of the tuples are cells cut along two circles, whose loops compose as pairs, span the
cells of the slab and fix those into its cut where the transformation is not zero. -/
def IsSnocCut (T : LevelChains φ φ' hΦ M) (Z : closedCells 2 (n := 1) (oriented E') ⟶ D)
    (Λ : hoCat D ⥤ (regular (vect k) ⟶ regular (vect k)))
    (v : ∀ c, 𝟙 (regular (vect k)) ⟶
      Λ.obj (hoCat.mk ((colourlessObj B (stabilisedObj hΦ Z)).app (op ⦋0⦌) c)))
    (W₀ : PrincipalBundleB G B) [Nonempty W₀.TotalSpace]
    (hW₀ : ∀ (m : ℕ) (w : W₀.TotalSpace), Subsingleton (HomotopyGroup.Pi m W₀.TotalSpace w))
    {b₀ : B} (ℓ : G → Path b₀ b₀) {a₀ : ℝ} (ha : 0 < a₀) (har : a₀ < radius g) (j : ℕ) : Prop :=
  ∃ (Q₁ Q₂ : FinBimodCat k (vect k) (vect k)) (p : regular (vect k) ⟶ Q₁)
    (q : Q₂ ⟶ regular (vect k)) (b₁ : Q₁ ⟶ regular (vect k)) (b₂ : Q₂ ⟶ regular (vect k))
    (d d₁ : Q₁ ⟶ Q₂) (θ : d ⟶ d₁)
    (e₁ : (hoCat.map Z ⋙ Λ).obj (hoCat.mk (T.x (levelIndex g j))) ≅ p ≫ d ≫ q)
    (e₂ : (hoCat.map Z ⋙ Λ).obj (hoCat.mk (T.x (levelIndex g (j + 1)))) ≅ p ≫ d₁ ≫ q)
    (τ : G → G ≃ G) (gp : (Fin j → G) → (𝟙 (regular (vect k)) ⟶ p ≫ b₁))
    (gq : (Fin j → G) → (b₂ ⟶ q)) (C₁ : G → G → (b₁ ⟶ b₁)) (C₂ : b₁ ⟶ d₁ ≫ b₂)
    (γ : b₁ ⟶ d ≫ b₂),
    (hoCat.map Z ⋙ Λ).map (T.a _ _ (levelIndex_mono g j.le_succ)) ≫ e₂.hom =
      e₁.hom ≫ p ◁ θ ▷ q ∧
    (θ ≠ 0 → (∀ s h s' h', C₁ s h ≫ C₁ s' h' = C₁ (s * s') (h * h')) ∧
      (∀ ψ : b₁ ⟶ d₁ ≫ b₂, ∃ a : G → G → k, ψ = ∑ s, ∑ h, a s h • (C₁ s h ≫ C₂)) ∧
      ∀ s (ψ : b₁ ⟶ d ≫ b₂), C₁ s 1 ≫ ψ = ψ) ∧
    (∀ z, levelVector T.inHandlebody (T.vec Z Λ v W₀ hW₀) W₀ ℓ ha har j z ≫ e₁.hom =
      Handles.slabVector (gp z) (gq z) γ) ∧
    ∀ z s h, levelVector T.inHandlebody (T.vec Z Λ v W₀ hW₀) W₀ ℓ ha har (j + 1)
        (Fin.snoc z (τ h s)) ≫ e₂.hom = Handles.slabVector (gp z) (gq z) (C₁ s h ≫ C₂)

/-- **A step of the reversed chain cut along a slab.** The twin of `IsSnocCut` at the chain of minus
the height, with the vectors carried there along the two shifts of each level. -/
def IsInitCut (T : LevelChains φ φ' hΦ M) (Z : closedCells 2 (n := 1) (oriented E') ⟶ D)
    (Λ : hoCat D ⥤ (regular (vect k) ⟶ regular (vect k)))
    (v : ∀ c, 𝟙 (regular (vect k)) ⟶
      Λ.obj (hoCat.mk ((colourlessObj B (stabilisedObj hΦ Z)).app (op ⦋0⦌) c)))
    (W₀ : PrincipalBundleB G B) [Nonempty W₀.TotalSpace]
    (hW₀ : ∀ (m : ℕ) (w : W₀.TotalSpace), Subsingleton (HomotopyGroup.Pi m W₀.TotalSpace w))
    {b₀ : B} (ℓ : G → Path b₀ b₀) {a₀ : ℝ} (ha : 0 < a₀) (har : a₀ < radius g) (j : ℕ) : Prop :=
  ∃ (Q₁ Q₂ : FinBimodCat k (vect k) (vect k)) (p : regular (vect k) ⟶ Q₁)
    (q : Q₂ ⟶ regular (vect k)) (b₁ : Q₁ ⟶ regular (vect k)) (b₂ : Q₂ ⟶ regular (vect k))
    (d₁ d : Q₁ ⟶ Q₂) (θ : d₁ ⟶ d)
    (e₁ : (hoCat.map Z ⋙ Λ).obj (hoCat.mk (T.y (levelIndex g (j + 1)).rev)) ≅ p ≫ d₁ ≫ q)
    (e₂ : (hoCat.map Z ⋙ Λ).obj (hoCat.mk (T.y (levelIndex g j).rev)) ≅ p ≫ d ≫ q)
    (τ : G → G ≃ G) (gp : (Fin j → G) → (𝟙 (regular (vect k)) ⟶ p ≫ b₁))
    (gq : (Fin j → G) → (b₂ ⟶ q)) (C₁ : G → G → (b₁ ⟶ b₁)) (C₂ : b₁ ⟶ d₁ ≫ b₂)
    (γ : b₁ ⟶ d ≫ b₂),
    (hoCat.map Z ⋙ Λ).map (T.a' _ _ (rev_levelIndex_le g j.le_succ)) ≫ e₂.hom =
      e₁.hom ≫ p ◁ θ ▷ q ∧
    (θ ≠ 0 → (∀ s h s' h', C₁ s h ≫ C₁ s' h' = C₁ (s * s') (h * h')) ∧
      (∃ Γ : b₁ ⟶ d ≫ b₂, ∀ ψ : b₁ ⟶ d ≫ b₂, ∃ a : G → k,
        ψ = ∑ h, a h • (C₁ 1 h ≫ Γ)) ∧
      ∀ s (ψ : b₁ ⟶ d ≫ b₂), C₁ s 1 ≫ ψ = ψ) ∧
    (∀ z s h, levelVector T.inHandlebody (T.vec Z Λ v W₀ hW₀) W₀ ℓ ha har (j + 1)
          (Fin.snoc z (τ h s)) ≫
        (hoCat.map Z ⋙ Λ).map
          ((T.sh' (levelPlace g (j + 1))).symm ≪≫ T.sh (levelPlace g (j + 1))).inv ≫ e₁.hom =
      Handles.slabVector (gp z) (gq z) (C₁ s h ≫ C₂)) ∧
    ∀ z h, levelVector T.inHandlebody (T.vec Z Λ v W₀ hW₀) W₀ ℓ ha har j z ≫
        (hoCat.map Z ⋙ Λ).map ((T.sh' (levelPlace g j)).symm ≪≫ T.sh (levelPlace g j)).inv ≫
        e₂.hom =
      Handles.slabVector (gp z) (gq z) (C₁ 1 h ≫ γ)

/-- **A meridian cut along a slab.** The first step of the chain of minus the height is, in the
bimodule functors of vector spaces, a whiskered transformation of a slab, and the vector of each
colour with holonomies other than one round the meridian is a cell between two ends, with no cell
from the first into the cut of the second. -/
def IsKillCut (T : LevelChains φ φ' hΦ M) (Z : closedCells 2 (n := 1) (oriented E') ⟶ D)
    (Λ : hoCat D ⥤ (regular (vect k) ⟶ regular (vect k)))
    (v : ∀ c, 𝟙 (regular (vect k)) ⟶
      Λ.obj (hoCat.mk ((colourlessObj B (stabilisedObj hΦ Z)).app (op ⦋0⦌) c)))
    (W₀ : PrincipalBundleB G B) [Nonempty W₀.TotalSpace]
    (hW₀ : ∀ (m : ℕ) (w : W₀.TotalSpace), Subsingleton (HomotopyGroup.Pi m W₀.TotalSpace w))
    (σ₀ : (T.S (levelPlace g g)).carrier ≃ₜ carrier g) (i₀ : Fin g)
    (hi : |-halfWidth g| ≤ radius g) : Prop :=
  ∃ (Q₂ : FinBimodCat k (vect k) (vect k)) (p : regular (vect k) ⟶ Q₂) (d d' : Q₂ ⟶ Q₂)
    (q : Q₂ ⟶ regular (vect k)) (θ : d ⟶ d')
    (e₁ : (hoCat.map Z ⋙ Λ).obj (hoCat.mk (T.y (levelPlace g g).succ.rev)) ≅ p ≫ d ≫ q)
    (e₂ : (hoCat.map Z ⋙ Λ).obj (hoCat.mk (T.y (levelIndex g (g - 1)).rev)) ≅ p ≫ d' ≫ q),
    (hoCat.map Z ⋙ Λ).map (T.a' _ _ (rev_levelIndex_le g (Nat.sub_le g 1))) ≫ e₂.hom =
      e₁.hom ≫ p ◁ θ ▷ q ∧
    ∀ f : C(carrier g, B), (∀ e, W₀.holonomy e (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((Handles.meridian i₀ hi).map f.continuous))) ≠ 1) →
      ∃ (b₁ b₂ : Q₂ ⟶ regular (vect k))
        (gp : 𝟙 (regular (vect k)) ⟶ p ≫ b₁) (gq : b₂ ⟶ q) (γ : b₁ ⟶ d ≫ b₂),
        (∀ ψ : b₁ ⟶ d' ≫ b₂, ψ = 0) ∧
        (T.vec Z Λ v W₀ hW₀ (levelPlace g g) (classPullback
            (σ₀ : C((T.S (levelPlace g g)).carrier, carrier g)) (classPullback f ⟦W₀⟧)) ≫
          (hoCat.map Z ⋙ Λ).map
            ((T.sh' (levelPlace g g)).symm ≪≫ T.sh (levelPlace g g)).inv) ≫ e₁.hom =
          Handles.slabVector gp gq γ

omit [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q] [TopologicalSpace Q']
  [MulAction (Matrix.rotationGroup 3) Q']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E']

variable (T : LevelChains φ φ' hΦ M) (Z : closedCells 2 (n := 1) (oriented E') ⟶ D)
  (Λ : hoCat D ⥤ (regular (vect k) ⟶ regular (vect k)))
  (v : ∀ c, 𝟙 (regular (vect k)) ⟶
    Λ.obj (hoCat.mk ((colourlessObj B (stabilisedObj hΦ Z)).app (op ⦋0⦌) c)))
  (W₀ : PrincipalBundleB G B) [Nonempty W₀.TotalSpace]
  (hW₀ : ∀ (m : ℕ) (w : W₀.TotalSpace), Subsingleton (HomotopyGroup.Pi m W₀.TotalSpace w))
  {b₀ : B} (ℓ : G → Path b₀ b₀) {a₀ : ℝ} (ha : 0 < a₀) (har : a₀ < radius g)

/-- The steps cut along slabs take the vector of a tuple to the sum over its extensions. -/
theorem exists_step_of_isSnocCut (h : ∀ j < g, T.IsSnocCut Z Λ v W₀ hW₀ ℓ ha har j) :
    ∀ j < g, ∃ a : k, ∀ z,
      levelVector T.inHandlebody (T.vec Z Λ v W₀ hW₀) W₀ ℓ ha har j z ≫
          (hoCat.map Z ⋙ Λ).map (T.a _ _ (levelIndex_mono g j.le_succ)) =
        a • ∑ t, levelVector T.inHandlebody (T.vec Z Λ v W₀ hW₀) W₀ ℓ ha har (j + 1)
          (Fin.snoc z t) :=
  exists_levelStep_snoc (hoCat.map Z ⋙ Λ) (x := fun l => hoCat.mk (T.x l)) (a := T.a)
    (levelVector T.inHandlebody (T.vec Z Λ v W₀ hW₀) W₀ ℓ ha har)
    (Nat.cast_ne_zero.2 Fintype.card_ne_zero) h

/-- The reversed steps cut along slabs take the vector of a tuple to that of its restriction. -/
theorem exists_step_of_isInitCut (h : ∀ j < g, T.IsInitCut Z Λ v W₀ hW₀ ℓ ha har j) :
    ∀ j < g, (∀ z, levelVector T.inHandlebody (T.vec Z Λ v W₀ hW₀) W₀ ℓ ha har j z = 0) ∨
      ∃ a : k, ∀ z,
        levelVector T.inHandlebody (T.vec Z Λ v W₀ hW₀) W₀ ℓ ha har (j + 1) z ≫
            (hoCat.map Z ⋙ Λ).map
              ((T.sh' (levelPlace g (j + 1))).symm ≪≫ T.sh (levelPlace g (j + 1))).inv ≫
            (hoCat.map Z ⋙ Λ).map (T.a' _ _ (rev_levelIndex_le g j.le_succ)) ≫
            (hoCat.map Z ⋙ Λ).map ((T.sh' (levelPlace g j)).symm ≪≫ T.sh (levelPlace g j)).hom =
          a • levelVector T.inHandlebody (T.vec Z Λ v W₀ hW₀) W₀ ℓ ha har j (Fin.init z) :=
  exists_levelStep_init (hoCat.map Z ⋙ Λ) (x := fun l => hoCat.mk (T.x l))
    (levelVector T.inHandlebody (T.vec Z Λ v W₀ hW₀) W₀ ℓ ha har)
    (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (y := fun l => hoCat.mk (T.y l)) (a' := T.a')
    (fun l => (T.sh' l).symm ≪≫ T.sh l) h

omit [Fintype G] [CharZero k] in
/-- The step cut along the slab of a meridian kills the colours that do not contract it. -/
theorem eq_zero_of_isKillCut
    (σ₀ : (T.S (levelPlace g g)).carrier ≃ₜ carrier g) (i₀ : Fin g)
    (hi : |-halfWidth g| ≤ radius g) (h : T.IsKillCut Z Λ v W₀ hW₀ σ₀ i₀ hi)
    (f : C(carrier g, B))
    (hf : ¬((Handles.meridian i₀ hi).map f.continuous).Homotopic (Path.refl _)) :
    T.vec Z Λ v W₀ hW₀ (levelPlace g g) (classPullback
          (σ₀ : C((T.S (levelPlace g g)).carrier, carrier g)) (classPullback f ⟦W₀⟧)) ≫
        (hoCat.map Z ⋙ Λ).map ((T.sh' (levelPlace g g)).symm ≪≫ T.sh (levelPlace g g)).inv ≫
        (hoCat.map Z ⋙ Λ).map (T.a' _ _ (rev_levelIndex_le g (Nat.sub_le g 1))) = 0 :=
  (Category.assoc _ _ _).symm.trans (comp_map_eq_zero_of_meridian W₀ hW₀ (hoCat.map Z ⋙ Λ) hi
    (σ₀ : C((T.S (levelPlace g g)).carrier, carrier g)) _
    (fun K => T.vec Z Λ v W₀ hW₀ (levelPlace g g) K ≫ (hoCat.map Z ⋙ Λ).map
      ((T.sh' (levelPlace g g)).symm ≪≫ T.sh (levelPlace g g)).inv) h f hf)

end Handles.Tower.LevelChains

/-- **The clause of the handlebodies from the slabs.** See the module's doc. -/
theorem exists_handleVectors_of_slabs
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 2 :
      Matrix.rotationGroup 2 →* Matrix.orthogonalGroup (Fin 2) ℝ) pr φ)
    (hφ' : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr' φ')
    (hΦ : IsStabilisingIso Φ) (hframe : ∀ y, IsStabilisedFrame Φ (φ y) (φ' (u y)))
    (Z : closedCells 2 (n := 1) (oriented E') ⟶ D)
    (Λ : hoCat D ⥤ (regular (vect k) ⟶ regular (vect k)))
    (i : ∀ d, (hoCat.map Z ⋙ Λ).obj (hoCat.mk (unitObject (oriented E') d)) ≅ 𝟙 (regular (vect k)))
    (v : ∀ c, 𝟙 (regular (vect k)) ⟶
      Λ.obj (hoCat.mk ((colourlessObj B (stabilisedObj hΦ Z)).app (op ⦋0⦌) c)))
    (hv : IsPathNatural B (stabilisedObj hΦ Z) Λ v)
    (W₀ : PrincipalBundleB G B) [Nonempty W₀.TotalSpace]
    (hW₀ : ∀ (m : ℕ) (w : W₀.TotalSpace), Subsingleton (HomotopyGroup.Pi m W₀.TotalSpace w))
    {b₀ : B} (e₀ : W₀.proj ⁻¹' {b₀}) (ℓ : G → Path b₀ b₀)
    (hℓ : ∀ g, W₀.holonomy e₀
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (ℓ g))) = g)
    -- the surfaces at the middles of seams and the cells of bordisms
    {r : ClosedOrientedManifold 2 → ℕ}
    {eL : ∀ L : ClosedOrientedManifold 2, C(L.carrier, (Fin (r L) → ℝ) × (Fin 2 → ℝ))}
    {p : ClosedOrientedManifold 2 →
      (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌}
    {gL : ∀ L : ClosedOrientedManifold 2, L.carrier → X'}
    {AL : ∀ (L : ClosedOrientedManifold 2) y,
      ((Fin (r L) → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E' (gL L y)}
    {m : ClosedOrientedManifold 2 → (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
    {τ : ClosedOrientedManifold 2 → (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌}
    (h : ∀ L, IsPlanarSeam Φ φ φ' L.orientation (eL L) (p L) (gL L) (AL L) (m L) (τ L))
    (hm : ∀ L, closedCells.HasUnitFaces 2 (oriented E') (zeroIndex 1) (m L))
    (lower : ∀ L, (ClosedOrientedManifold.empty 2 ⟶ L) →
      (hoCat.mk (unitObject (oriented E') (seamUnit E' 0)) ⟶
        hoCat.mk (surfaceObj (m L) (hm L))))
    (hlower : ∀ L f, IsLowerCell (x := surfaceObj (m L) (hm L)) φ' (eL L) (gL L) (AL L) f
      (lower L f))
    (upper : ∀ L, (L ⟶ ClosedOrientedManifold.empty 2) →
      (hoCat.mk (surfaceObj (m L) (hm L)) ⟶
        hoCat.mk (unitObject (oriented E') (seamUnit E' 2))))
    (hupper : ∀ L f, IsUpperCell (x := surfaceObj (m L) (hm L)) φ' (eL L) (gL L) (AL L) f
      (upper L f))
    -- the handlebody
    {g : ℕ} {M : ClosedOrientedManifold 3} {H : Set M.carrier} {L : ClosedOrientedManifold 2}
    {W : BordismB (ClosedOrientedManifold.empty 2) L} {j : W.carrier → M.toBordism.carrier}
    (hH : IsSmoothHandlebody g H)
    (hj : IsOutgoingRegion (Manifold.OverHalfSpace.orientation 3 M.orientation) H W j)
    -- the lowest level is a sphere and the slabs of the steps
    (hsphere : ∀ {lam : Fin g → ℝ} {c : Fin (g + 1) → ℝ} {η : ℝ}
      {M : SlabMargins (Equiv.refl (Fin g)) lam c η} (T : LevelChains φ φ' hΦ M),
      Nonempty ((hoCat.map Z ⋙ Λ).obj (hoCat.mk (T.x (levelIndex g 0))) ≅ 𝟙 (regular (vect k))) ∧
        ∀ K, T.vec Z Λ v W₀ hW₀ (levelPlace g 0) K ≠ 0)
    (hsnoc : ∀ {lam : Fin g → ℝ} {c : Fin (g + 1) → ℝ} {η : ℝ}
      {M : SlabMargins (Equiv.refl (Fin g)) lam c η} (T : LevelChains φ φ' hΦ M)
      (_ : T.ε ≤ halfWidth g / 2)
      (ha : 0 < halfWidth g / 2) (har : halfWidth g / 2 < radius g), ∀ j < g,
        T.IsSnocCut Z Λ v W₀ hW₀ ℓ ha har j)
    (hinit : ∀ {lam : Fin g → ℝ} {c : Fin (g + 1) → ℝ} {η : ℝ}
      {M : SlabMargins (Equiv.refl (Fin g)) lam c η} (T : LevelChains φ φ' hΦ M)
      (_ : T.ε ≤ halfWidth g / 2)
      (ha : 0 < halfWidth g / 2) (har : halfWidth g / 2 < radius g), ∀ j < g,
        T.IsInitCut Z Λ v W₀ hW₀ ℓ ha har j)
    (hslab : ∀ (i₀ last : Fin g), (last : ℕ) + 1 = g → ∀ {lam : Fin g → ℝ}
      {c : Fin (g + 1) → ℝ} {η : ℝ} {M : SlabMargins (Equiv.swap i₀ last) lam c η}
      (T : LevelChains φ φ' hΦ M) (σ₀ : (T.S (levelPlace g g)).carrier ≃ₜ carrier g),
      T.ε ≤ halfWidth g / 2 → (∀ q, (σ₀ q : EuclideanSpace ℝ (Fin 3)) = T.Ψ _ q) →
      ∀ hi : |-halfWidth g| ≤ radius g, T.IsKillCut Z Λ v W₀ hW₀ σ₀ i₀ hi) :
    ∃ (b : BundleClass G L.carrier →
        (𝟙 (regular (vect k)) ⟶
          (hoCat.map Z ⋙ Λ).obj (hoCat.mk (surfaceObj (m L) (hm L))))) (c d : k),
      (i (seamUnit E' 0)).inv ≫ (hoCat.map Z ⋙ Λ).map (lower L (Hom.mk W)) =
        c • ∑ᶠ Q ∈ extendingClasses W, (classMass Q : k) • b Q ∧
      (∀ Q, b Q ≫ (hoCat.map Z ⋙ Λ).map (upper L (Hom.mk W.reverse)) ≫
          (i (seamUnit E' 2)).hom =
        Set.indicator (extendingClasses W) (fun _ => d) Q • 𝟙 (𝟙 (regular (vect k)))) ∧
      ∀ (ψ : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier) (hψ : L.orientation.Preserves L.orientation ψ),
        ∃ T : (hoCat.map Z ⋙ Λ).obj (hoCat.mk (surfaceObj (m L) (hm L))) ⟶
            (hoCat.map Z ⋙ Λ).obj (hoCat.mk (surfaceObj (m L) (hm L))),
          (∀ Q, b Q ≫ T = b (classPullback (ContinuousMap.mk ψ.symm ψ.symm.continuous) Q)) ∧
          (i (seamUnit E' 0)).inv ≫ (hoCat.map Z ⋙ Λ).map
              (lower L ((Hom.mk W : ClosedOrientedManifold.empty 2 ⟶ L) ≫
                (ClosedOrientedManifold.isoOfDiffeo ψ hψ).hom)) =
            ((i (seamUnit E' 0)).inv ≫ (hoCat.map Z ⋙ Λ).map (lower L (Hom.mk W))) ≫ T := by
  exact exists_handleVectors_of_seam hφ hφ' hΦ hframe Z Λ
    (fun f => Normalisation.exists_eq_smul_id_regular f) i v hv W₀ hW₀ e₀ ℓ hℓ h hm lower hlower
    upper hupper hH hj hsphere
    (fun {_ _ _ _} T hε ha har =>
      T.exists_step_of_isSnocCut Z Λ v W₀ hW₀ ℓ ha har (hsnoc T hε ha har))
    (fun {_ _ _ _} T hε ha har =>
      T.exists_step_of_isInitCut Z Λ v W₀ hW₀ ℓ ha har (hinit T hε ha har))
    fun i₀ last hlast {_ _ _ _} T σ₀ hε hσ hi f hf =>
      T.eq_zero_of_isKillCut Z Λ v W₀ hW₀ σ₀ i₀ hi (hslab i₀ last hlast T σ₀ hε hσ hi) f hf

end FusionFieldTheory
