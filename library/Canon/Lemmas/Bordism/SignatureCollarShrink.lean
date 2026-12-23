/-
Cutting down the collars of a 1-morphism of the componentwise-signature bordism bicategory.
-/
import Canon.Bordism.Signature
import Canon.Lemmas.Bordism.ShrunkOutCollar
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.ShrunkCollar

/-!
# Cutting down the collars of a cell with bounding manifolds

The collars of a 1-morphism of the componentwise-signature bordism bicategory are data.  Cutting
one of them down to a given height (`Manifold.shrunkCollar`) changes it away from the boundary
only, and gives another 1-morphism with the same manifolds and inclusions.

## Main definitions

* `BordismB.shrinkInCollar S hδ`: the bordism `S` with its incoming collar cut down.
* `BordismB.CSig.Obj.shrinkCollar A hδ`: the object `A` with the collar of its bounding surface
  cut down.
* `BordismB.CSig.Hom.shrinkInCollar f hδ`: the 1-morphism `f` with the incoming collar of its
  surface cut down.
* `BordismB.CSig.Hom.shrinkBounding f hδ`: the 1-morphism `f` with the collar of its bounding
  3-manifold cut down.
* `BordismB.CSig.TwoHom.shrinkBounding x hδ`: the representative `x` of a 2-morphism with the
  collar of its bounding 4-manifold cut down.

## Main results

* `BordismB.CSig.Hom.shrinkInCollar_bordism_ne`, `BordismB.CSig.Hom.shrinkBounding_collar_ne`,
  `BordismB.CSig.TwoHom.shrinkBounding_collar_ne`: the cut-down collar differs from the collar
  at a height at least `δ`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace BordismB

section Shrink

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {δ : ℝ}

/-- At a height at least `δ` the collar cut down to `δ` differs from the collar. -/
theorem shrunkCollar_ne {F W : Type*} {c : EuclideanHalfSpace 1 × F → W} (hc : Injective c)
    (hδ : 0 < δ) (x : F) :
    Manifold.shrunkCollar c δ (Manifold.halfLineMk δ, x) ≠ c (Manifold.halfLineMk δ, x) := by
  intro h
  have h1 := Manifold.halfLineCoord_halfLineMap_shrink_lt hδ (Manifold.halfLineMk δ)
  have e : Manifold.halfLineMap (SmoothReparam.shrink δ) (Manifold.halfLineMk δ) =
      Manifold.halfLineMk δ := (Prod.ext_iff.1 (hc h)).1
  rw [e, Manifold.halfLineCoord_mk_of_nonneg hδ.le] at h1
  exact lt_irrefl _ h1

/-- The bordism `S` with its incoming collar cut down to the height `δ`. -/
def shrinkInCollar (S : BordismB M N) (hδ : 0 < δ) : BordismB M N where
  carrier := S.carrier
  orientation := S.orientation
  inCollar := Manifold.shrunkCollar S.inCollar δ
  outCollar := S.outCollar
  isLocalDiffeomorph_inCollar :=
    Manifold.isLocalDiffeomorph_shrunkCollar S.isLocalDiffeomorph_inCollar hδ
  injective_inCollar := Manifold.injective_shrunkCollar S.injective_inCollar hδ
  preserves_inCollar := S.preserves_inCollar.shrunkCollar S.isLocalDiffeomorph_inCollar hδ
  isLocalDiffeomorph_outCollar := S.isLocalDiffeomorph_outCollar
  injective_outCollar := S.injective_outCollar
  reverses_outCollar := S.reverses_outCollar
  disjoint_range := S.disjoint_range.mono_left (range_shrunkCollar_subset _ _)
  boundary_eq := by
    rw [image_shrunkCollar_zero S.inCollar hδ]
    exact S.boundary_eq

/-- A gluing stays one when the collar along which the second piece is glued is cut down. -/
theorem IsGluing.shrinkInCollar_right {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂)
    (hδ : 0 < δ) : IsGluing W₁ (W₂.shrinkInCollar hδ) X j₁ j₂ := by
  have h0 : ∀ y, (W₂.shrinkInCollar hδ).inCollar (Manifold.halfLineMk 0, y) =
      W₂.inCollar (Manifold.halfLineMk 0, y) := fun y =>
    shrunkCollar_halfLineMk_zero W₂.inCollar hδ (by simp [Manifold.halfLineMk])
  have hne : ∀ w, w ∉ (W₂.shrinkInCollar hδ).inCollar '' {p | p.1.1 0 = 0} →
      w ∉ W₂.inCollar '' {p | p.1.1 0 = 0} := fun w hw => by
    rwa [← image_shrunkCollar_zero W₂.inCollar hδ]
  refine IsGluing.mk h.continuous_left h.continuous_right h.injective_left h.injective_right
    h.range_union (fun w₁ w₂ => ?_) h.isLocalDiffeomorphAt_left h.preservesAt_left
    (fun w hw => h.isLocalDiffeomorphAt_right w (hne w hw))
    (fun w hw => h.preservesAt_right w (hne w hw)) (fun y => ?_) h.exists_inCollar
    h.exists_outCollar
  · simp only [h0]
    exact h.eq_iff w₁ w₂
  · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (h.isLocalDiffeomorphAt_bicollar y)
      ?_
    have hn : {p : ℝ × N.carrier | p.1 < δ / 4} ∈ 𝓝 ((0 : ℝ), y) :=
      (isOpen_lt continuous_fst continuous_const).mem_nhds (by change (0 : ℝ) < δ / 4; linarith)
    filter_upwards [hn] with p hp
    unfold BordismB.bicollar
    split_ifs with hs
    · rfl
    · refine congrArg j₂ (Manifold.shrunkCollar_of_lt hδ ?_).symm
      simpa [Manifold.halfLineMk, (not_le.1 hs).le] using hp

end Shrink

namespace CSig

variable {A B : Obj} {δ : ℝ}

/-- The object `A` with the collar of its bounding surface cut down to the height `δ`. -/
def Obj.shrinkCollar (A : Obj) (hδ : 0 < δ) : Obj where
  manifold := A.manifold
  bounding := A.bounding.shrinkOutCollar hδ
  componentwise := by
    refine (congrArg IsComponentwise (funext fun x => ?_)).mp A.componentwise
    exact (shrunkCollar_halfLineMk_zero A.bounding.outCollar hδ
      (by simp [Manifold.halfLineMk])).symm

/-- Cutting down the collar of the bounding surface changes it at every point of the object. -/
theorem Obj.shrinkCollar_bounding_ne (A : Obj) (hδ : 0 < δ) (x : A.manifold.carrier) :
    (A.shrinkCollar hδ).bounding.outCollar (Manifold.halfLineMk δ, x) ≠
      A.bounding.outCollar (Manifold.halfLineMk δ, x) :=
  shrunkCollar_ne A.bounding.injective_outCollar hδ x

/-- The 1-morphism `f` with the incoming collar of its surface cut down to the height `δ`. -/
def Hom.shrinkInCollar (f : Hom A B) (hδ : 0 < δ) : Hom A B where
  bordism := f.bordism.shrinkInCollar hδ
  closed := f.closed
  inclIn := f.inclIn
  inclBordism := f.inclBordism
  inclOut := f.inclOut
  isClosedUp := by
    obtain ⟨G, a₁, a₂, c, h₁, h₂, hI, hS⟩ := f.isClosedUp
    exact ⟨G, a₁, a₂, c, h₁.shrinkInCollar_right hδ, h₂, hI, hS⟩
  bounding := f.bounding
  componentwise := f.componentwise

/-- The 1-morphism `f` with the collar of its bounding 3-manifold cut down to the height `δ`. -/
def Hom.shrinkBounding (f : Hom A B) (hδ : 0 < δ) : Hom A B where
  bordism := f.bordism
  closed := f.closed
  inclIn := f.inclIn
  inclBordism := f.inclBordism
  inclOut := f.inclOut
  isClosedUp := f.isClosedUp
  bounding :=
    { f.bounding with
      targetCollar := Manifold.shrunkCollar f.bounding.targetCollar δ
      isLocalDiffeomorph_targetCollar :=
        Manifold.isLocalDiffeomorph_shrunkCollar f.bounding.isLocalDiffeomorph_targetCollar hδ
      injective_targetCollar :=
        Manifold.injective_shrunkCollar f.bounding.injective_targetCollar hδ
      reverses_targetCollar :=
        f.bounding.reverses_targetCollar.shrunkCollar f.bounding.isLocalDiffeomorph_targetCollar hδ
      disjoint_range_sourceCollar_targetCollar :=
        f.bounding.disjoint_range_sourceCollar_targetCollar.mono_right
          (range_shrunkCollar_subset _ _)
      exists_targetCollar_inCollar := ⟨1, one_pos, fun _ _ x => isEmptyElim x⟩
      exists_targetCollar_outCollar := ⟨1, one_pos, fun _ _ x => isEmptyElim x⟩
      boundary_eq := by
        rw [image_shrunkCollar_zero f.bounding.targetCollar hδ]
        exact f.bounding.boundary_eq }
  componentwise := by
    refine (congrArg IsComponentwise (funext fun p => ?_)).mp f.componentwise
    exact (shrunkCollar_halfLineMk_zero f.bounding.targetCollar hδ
      (by simp [Manifold.halfLineMk])).symm

/-- Cutting down the incoming collar of the surface changes it at every point of the source. -/
theorem Hom.shrinkInCollar_bordism_ne (f : Hom A B) (hδ : 0 < δ) (x : A.manifold.carrier) :
    (f.shrinkInCollar hδ).bordism.inCollar (Manifold.halfLineMk δ, x) ≠
      f.bordism.inCollar (Manifold.halfLineMk δ, x) :=
  shrunkCollar_ne f.bordism.injective_inCollar hδ x

/-- Cutting down the collar of the bounding 3-manifold changes it at every point of the
closed-up surface. -/
theorem Hom.shrinkBounding_collar_ne (f : Hom A B) (hδ : 0 < δ) (p : f.closed.carrier) :
    (f.shrinkBounding hδ).bounding.targetCollar (Manifold.halfLineMk δ, p) ≠
      f.bounding.targetCollar (Manifold.halfLineMk δ, p) :=
  shrunkCollar_ne f.bounding.injective_targetCollar hδ p

/-- The representative `x` of a 2-morphism with the collar of its bounding 4-manifold cut down to
the height `δ`. -/
def TwoHom.shrinkBounding {f g : Hom A B} (x : TwoHom f g) (hδ : 0 < δ) : TwoHom f g :=
  { x with
    bounding :=
      { x.bounding with
        collar := Manifold.shrunkCollar x.bounding.collar δ
        isLocalDiffeomorph_collar :=
          Manifold.isLocalDiffeomorph_shrunkCollar x.bounding.isLocalDiffeomorph_collar hδ
        injective_collar := Manifold.injective_shrunkCollar x.bounding.injective_collar hδ
        reverses_collar :=
          x.bounding.reverses_collar.shrunkCollar x.bounding.isLocalDiffeomorph_collar hδ
        boundary_eq := by
          rw [image_shrunkCollar_zero x.bounding.collar hδ]
          exact x.bounding.boundary_eq }
    componentwise := by
      refine (congrArg IsComponentwise (funext fun p => ?_)).mp x.componentwise
      exact (shrunkCollar_halfLineMk_zero x.bounding.collar hδ
        (by simp [Manifold.halfLineMk])).symm }

/-- Cutting down the collar of the bounding 4-manifold changes it at every point of the
closed-up 3-manifold. -/
theorem TwoHom.shrinkBounding_collar_ne {f g : Hom A B} (x : TwoHom f g) (hδ : 0 < δ)
    (p : x.closed.carrier) :
    (x.shrinkBounding hδ).bounding.collar (Manifold.halfLineMk δ, p) ≠
      x.bounding.collar (Manifold.halfLineMk δ, p) :=
  shrunkCollar_ne x.bounding.injective_collar hδ p

end CSig

end BordismB
