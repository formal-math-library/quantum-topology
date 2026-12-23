/-
The cyclic cover of a manifold given by the roots of a map to the circle.
-/
import Canon.Lemmas.Bordism.Cut
import Canon.Lemmas.CassonGordon.Bordism.Transfer
import Canon.Lemmas.CassonGordon.Filling.RootFilling
import Canon.Lemmas.Manifold.Orientation.Pullback
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Root covers as manifolds

The `p`-th roots of a map of a manifold to the circle form a manifold over it, on which
`Multiplicative (ZMod p)` acts by the roots of unity, smoothly, freely and keeping the pulled-back
orientation.

## Main definitions and results

* `Knot.CassonGordon.RootSpace.mk`, and the charts and action of a root cover.
* `Knot.CassonGordon.RootSpace.exists_smul_eq_of_proj_eq`: the fibres are orbits.
* `Knot.CassonGordon.RootSpace.orientation`: the pulled-back orientation.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Knot.CassonGordon.RootSpace

variable {p : ℕ} [NeZero p] {d : ℕ} {A : Type} [TopologicalSpace A]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) A] [IsManifold (𝓡 d) ∞ A] {f : C(A, Circle)}

omit [NeZero p] [ChartedSpace (EuclideanSpace ℝ (Fin d)) A] [IsManifold (𝓡 d) ∞ A] in
/-- A root as a point of the cover. -/
def mk (x : A) (z : Circle) (h : z ^ p = f x) : RootSpace p f := ⟨(x, z), h⟩

omit [NeZero p] [ChartedSpace (EuclideanSpace ℝ (Fin d)) A] [IsManifold (𝓡 d) ∞ A] in
/-- The root of a point of the cover. -/
def root (y : RootSpace p f) : Circle := y.1.2

omit [NeZero p] [ChartedSpace (EuclideanSpace ℝ (Fin d)) A] [IsManifold (𝓡 d) ∞ A] in
/-- A point of the cover is its projection with its root. -/
@[ext]
theorem ext {y y' : RootSpace p f} (h₁ : y.proj = y'.proj) (h₂ : y.root = y'.root) : y = y' :=
  Subtype.ext (Prod.ext h₁ h₂)

omit [NeZero p] [ChartedSpace (EuclideanSpace ℝ (Fin d)) A] [IsManifold (𝓡 d) ∞ A] in
/-- The equation of the cover. -/
theorem root_pow (y : RootSpace p f) : y.root ^ p = f y.proj := y.2

omit [NeZero p] [ChartedSpace (EuclideanSpace ℝ (Fin d)) A] [IsManifold (𝓡 d) ∞ A] in
/-- The root is continuous. -/
theorem continuous_root : Continuous (root : RootSpace p f → Circle) :=
  continuous_snd.comp continuous_subtype_val

omit [NeZero p] [ChartedSpace (EuclideanSpace ℝ (Fin d)) A] [IsManifold (𝓡 d) ∞ A] in
/-- Continuity into the cover. -/
theorem continuous_mk {B : Type*} [TopologicalSpace B] {g : B → A} {z : B → Circle}
    (hg : Continuous g) (hz : Continuous z) (h : ∀ b, z b ^ p = f (g b)) :
    Continuous fun b => mk (g b) (z b) (h b) :=
  (hg.prodMk hz).subtype_mk _

/-- The charts of the cover. -/
instance : ChartedSpace (EuclideanSpace ℝ (Fin d)) (RootSpace p f) :=
  (isLocalHomeomorph_proj f.continuous).pullbackChartedSpace

/-- The cover is a manifold. -/
instance : IsManifold (𝓡 d) ∞ (RootSpace p f) :=
  (isLocalHomeomorph_proj f.continuous).isManifold_pullbackChartedSpace (𝓡 d) ∞

/-- The cover is a manifold of class one. -/
instance : IsManifold (𝓡 d) 1 (RootSpace p f) := IsManifold.of_le (n := ∞) (by simp)

/-- The projection is a local diffeomorphism. -/
theorem isLocalDiffeomorph_proj :
    IsLocalDiffeomorph (𝓡 d) (𝓡 d) ∞ (proj : RootSpace p f → A) :=
  (isLocalHomeomorph_proj f.continuous).isLocalDiffeomorph_pullbackChartedSpace (𝓡 d) ∞

omit [NeZero p] [ChartedSpace (EuclideanSpace ℝ (Fin d)) A] [IsManifold (𝓡 d) ∞ A] in
/-- The roots of unity are values of the standard character. -/
theorem toCircle_pow [NeZero p] (g : Multiplicative (ZMod p)) :
    ZMod.toCircle g.toAdd ^ p = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, ZModModule.char_nsmul_eq_zero, AddChar.map_zero_eq_one]

/-- The roots of unity act on the roots. -/
instance : MulAction (Multiplicative (ZMod p)) (RootSpace p f) where
  smul g y := mk y.proj (ZMod.toCircle g.toAdd * y.root)
    (by rw [mul_pow, toCircle_pow, one_mul, root_pow])
  one_smul y := ext rfl (show ZMod.toCircle (0 : ZMod p) * y.root = y.root by
    rw [AddChar.map_zero_eq_one, one_mul])
  mul_smul g h y := ext rfl (show ZMod.toCircle (g.toAdd + h.toAdd) * y.root =
      ZMod.toCircle g.toAdd * (ZMod.toCircle h.toAdd * y.root) by
    rw [AddChar.map_add_eq_mul, mul_assoc])

omit [ChartedSpace (EuclideanSpace ℝ (Fin d)) A] [IsManifold (𝓡 d) ∞ A] in
/-- The action keeps the projection. -/
@[simp]
theorem proj_smul (g : Multiplicative (ZMod p)) (y : RootSpace p f) : (g • y).proj = y.proj := rfl

omit [ChartedSpace (EuclideanSpace ℝ (Fin d)) A] [IsManifold (𝓡 d) ∞ A] in
/-- The action on the root. -/
@[simp]
theorem root_smul (g : Multiplicative (ZMod p)) (y : RootSpace p f) :
    (g • y).root = ZMod.toCircle g.toAdd * y.root := rfl

omit [ChartedSpace (EuclideanSpace ℝ (Fin d)) A] [IsManifold (𝓡 d) ∞ A] in
/-- The action is continuous. -/
instance : ContinuousConstSMul (Multiplicative (ZMod p)) (RootSpace p f) :=
  ⟨fun g => continuous_mk continuous_proj (continuous_const.mul continuous_root)
    fun y => (g • y).root_pow⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin d)) A] [IsManifold (𝓡 d) ∞ A] in
/-- The action is free. -/
theorem eq_one_of_smul_eq {g : Multiplicative (ZMod p)} {y : RootSpace p f} (h : g • y = y) :
    g = 1 := by
  have h1 : ZMod.toCircle g.toAdd * y.root = y.root := congrArg root h
  rw [mul_eq_right, ← AddChar.map_zero_eq_one (ZMod.toCircle (N := p))] at h1
  exact Multiplicative.toAdd.injective (ZMod.injective_toCircle h1)

omit [ChartedSpace (EuclideanSpace ℝ (Fin d)) A] [IsManifold (𝓡 d) ∞ A] in
/-- The fibres are orbits. -/
theorem exists_smul_eq_of_proj_eq {y y' : RootSpace p f} (h : y.proj = y'.proj) :
    ∃ g : Multiplicative (ZMod p), g • y = y' := by
  obtain ⟨g, hg⟩ := exists_char_eq (G := Multiplicative (ZMod p))
    (ZMod.toCircle (N := p)).toMonoidHom
    (fun _ _ h => Multiplicative.toAdd.injective (ZMod.injective_toCircle h))
    (ζ := y'.root * y.root⁻¹) (by
      rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card, mul_pow, inv_pow,
        root_pow, root_pow, h, mul_inv_cancel])
  refine ⟨g, ext h ?_⟩
  rw [root_smul, show ZMod.toCircle g.toAdd = _ from hg, inv_mul_cancel_right]

/-- The action is smooth. -/
theorem contMDiff_smul (g : Multiplicative (ZMod p)) :
    ContMDiff (𝓡 d) (𝓡 d) ∞ (g • · : RootSpace p f → RootSpace p f) :=
  (IsLocalDiffeomorph.contMDiff_comp_iff_left isLocalDiffeomorph_proj (continuous_const_smul g)).1
    (isLocalDiffeomorph_proj.contMDiff :
      ContMDiff (𝓡 d) (𝓡 d) ∞ fun y : RootSpace p f => (g • y).proj)

/-- The pulled-back orientation. -/
def orientation (o : Manifold.Orientation (𝓡 d) A) : Manifold.Orientation (𝓡 d) (RootSpace p f) :=
  o.comap proj (isLocalDiffeomorph_proj.contMDiff.of_le (by simp))
    fun y => (isLocalDiffeomorph_proj y).bijective_mfderiv (by simp)

/-- The projection preserves it. -/
theorem preserves_proj (o : Manifold.Orientation (𝓡 d) A) :
    (orientation (p := p) (f := f) o).Preserves o proj :=
  Manifold.Orientation.preserves_comap o _ _ _

/-- The action preserves it. -/
theorem preserves_smul (o : Manifold.Orientation (𝓡 d) A) (g : Multiplicative (ZMod p)) :
    (orientation (p := p) (f := f) o).Preserves (orientation o) (g • · : RootSpace p f → _) :=
  fun y => Manifold.Orientation.PreservesAt.of_comp_left (g := proj) (preserves_proj o (g • y))
    (preserves_proj o y) ((isLocalDiffeomorph_proj _).contMDiffAt.mdifferentiableAt (by simp))
    ((contMDiff_smul g y).mdifferentiableAt (by simp))

/-- A map into the cover with a local diffeomorphism as projection is one. -/
theorem isLocalDiffeomorph_of_proj_comp {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {B : Type*} [TopologicalSpace B]
    [ChartedSpace H B] {g : B → RootSpace p f} (hg : Continuous g)
    (h : IsLocalDiffeomorph I (𝓡 d) ∞ (proj ∘ g)) : IsLocalDiffeomorph I (𝓡 d) ∞ g := fun x =>
  Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt (isLocalDiffeomorph_proj _) (h x)
    hg.continuousAt

end Knot.CassonGordon.RootSpace
