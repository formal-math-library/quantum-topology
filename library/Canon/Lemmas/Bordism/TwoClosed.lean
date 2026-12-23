/-
Gluings of closed manifolds with bordisms without points.
-/
import Canon.Bordism.TwoGluing
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Bordism.FaceCollar
import Canon.Lemmas.Bordism.TwoOfClosed

/-!
# Gluings of closed manifolds with bordisms without points

Gluing a bordism without points to a closed manifold, as a bordism or as a bordism between
bordisms without points (`BordismB.TwoBordism.ofClosed`), gives the closed manifold back.

## Main results

* `BordismB.isGluing_ofClosed_left`, `BordismB.isGluing_ofClosed_right`,
  `BordismB.isSeamGluing_of_isEmpty_left`, `BordismB.isSeamGluing_of_isEmpty_right`,
  `BordismB.TwoBordism.isVerticalGluing_ofClosed_left`,
  `BordismB.TwoBordism.isVerticalGluing_ofClosed_right`,
  `BordismB.TwoBordism.isHorizontalGluing_ofClosed_left`,
  `BordismB.TwoBordism.isHorizontalGluing_ofClosed_right`: a closed manifold glued to a
  manifold without points is the closed manifold.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismB

variable {m : ℕ} {M N P : ClosedOrientedManifold m}

section Gluing

variable (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
  [BoundarylessManifold (𝓡∂ (m + 1)) X] (o : Manifold.Orientation (𝓡∂ (m + 1)) X)

/-- A closed manifold glued to a bordism without points, on the left, is the closed manifold. -/
theorem isGluing_ofClosed_right [IsEmpty M.carrier] [IsEmpty N.carrier] [IsEmpty P.carrier]
    (W₁ : BordismB M N) [IsEmpty W₁.carrier] :
    IsGluing W₁ (ofClosed X o : BordismB N P) (ofClosed X o : BordismB M P)
      (fun w => isEmptyElim w) id :=
  IsGluing.mk (continuous_of_const fun w => isEmptyElim w) continuous_id
    (fun w => isEmptyElim w) injective_id (eq_univ_of_forall fun x => Or.inr ⟨x, rfl⟩)
    (fun w => isEmptyElim w) (fun w => isEmptyElim w) (fun w => isEmptyElim w)
    (fun w _ => (Diffeomorph.refl _ _ _).isLocalDiffeomorph w)
    (fun w _ => o.preservesAt_id w) (fun y => isEmptyElim y)
    ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩ ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩

/-- A closed manifold glued to a bordism without points, on the right, is the closed
manifold. -/
theorem isGluing_ofClosed_left [IsEmpty M.carrier] [IsEmpty N.carrier] [IsEmpty P.carrier]
    (W₂ : BordismB N P) [IsEmpty W₂.carrier] :
    IsGluing (ofClosed X o : BordismB M N) W₂ (ofClosed X o : BordismB M P) id
      (fun w => isEmptyElim w) :=
  IsGluing.mk continuous_id (continuous_of_const fun w => isEmptyElim w) injective_id
    (fun w => isEmptyElim w) (eq_univ_of_forall fun x => Or.inl ⟨x, rfl⟩)
    (fun _ w => isEmptyElim w)
    (fun w _ => (Diffeomorph.refl _ _ _).isLocalDiffeomorph w)
    (fun w _ => o.preservesAt_id w) (fun w => isEmptyElim w)
    (fun w => isEmptyElim w) (fun y => isEmptyElim y)
    ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩ ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩

end Gluing

section Seam

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
  {A : Type} [TopologicalSpace A] [ChartedSpace H A]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') [IsManifold J ∞ F] [IsManifold I ∞ A]
  [T2Space A] [IsManifold I ∞ X] [T2Space X]

/-- A manifold glued to a manifold without points, on the left, is the manifold itself. -/
theorem isSeamGluing_of_isEmpty_left [IsEmpty A] (c₁ : EuclideanHalfSpace 1 × F → A)
    (c₂ : EuclideanHalfSpace 1 × F → X) (oA : Manifold.Orientation I A)
    (oX : Manifold.Orientation I X) :
    IsSeamGluing I J c₁ c₂ oA oX oX (fun a => isEmptyElim a) id :=
  ⟨⟨continuous_of_const fun a => isEmptyElim a, continuous_id⟩,
    ⟨fun a => isEmptyElim a, injective_id⟩,
    ⟨eq_univ_of_forall fun x => Or.inr ⟨x, rfl⟩, fun a => isEmptyElim a⟩,
    fun a => isEmptyElim a,
    fun x _ => ⟨(Diffeomorph.refl _ _ _).isLocalDiffeomorph x, oX.preservesAt_id x⟩,
    fun y => isEmptyElim (c₁ (Manifold.halfLineMk 0, y)),
    haveI : IsEmpty F := ⟨fun y => isEmptyElim (c₁ (Manifold.halfLineMk 0, y))⟩
    ⟨isFaceCollar_of_isEmpty c₁, isFaceCollar_of_isEmpty c₂⟩⟩

/-- A manifold glued to a manifold without points, on the right, is the manifold itself. -/
theorem isSeamGluing_of_isEmpty_right [IsEmpty A] (c₁ : EuclideanHalfSpace 1 × F → X)
    (c₂ : EuclideanHalfSpace 1 × F → A) (oA : Manifold.Orientation I A)
    (oX : Manifold.Orientation I X) :
    IsSeamGluing I J c₁ c₂ oX oA oX id (fun a => isEmptyElim a) :=
  ⟨⟨continuous_id, continuous_of_const fun a => isEmptyElim a⟩,
    ⟨injective_id, fun a => isEmptyElim a⟩,
    ⟨eq_univ_of_forall fun x => Or.inl ⟨x, rfl⟩, fun _ a => isEmptyElim a⟩,
    fun x _ => ⟨(Diffeomorph.refl _ _ _).isLocalDiffeomorph x, oX.preservesAt_id x⟩,
    fun a => isEmptyElim a,
    fun y => isEmptyElim (c₂ (Manifold.halfLineMk 0, y)),
    haveI : IsEmpty F := ⟨fun y => isEmptyElim (c₂ (Manifold.halfLineMk 0, y))⟩
    ⟨isFaceCollar_of_isEmpty c₁, isFaceCollar_of_isEmpty c₂⟩⟩

end Seam

namespace TwoBordism

section Gluing

variable (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) X]
  [IsManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ X]
  [BoundarylessManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) X]
  (o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (m + 1))) X)

/-- A closed manifold glued vertically to a bordism without points, below it, is the closed
manifold. -/
theorem isVerticalGluing_ofClosed_right [IsEmpty M.carrier] [IsEmpty N.carrier]
    {S T U : BordismB M N} [IsEmpty S.carrier] [IsEmpty T.carrier] [IsEmpty U.carrier]
    (W₁ : TwoBordism S T) [IsEmpty W₁.carrier] :
    IsVerticalGluing W₁ (ofClosed T U X o) (ofClosed S U X o) (fun w => isEmptyElim w) id :=
  ⟨isSeamGluing_of_isEmpty_left _ _ _ _ _ _, ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩,
    ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩, id, id, 1, one_pos,
    fun _ _ x => isEmptyElim x, fun _ _ y => isEmptyElim y⟩

/-- A closed manifold glued vertically to a bordism without points, above it, is the closed
manifold. -/
theorem isVerticalGluing_ofClosed_left [IsEmpty M.carrier] [IsEmpty N.carrier]
    {S T U : BordismB M N} [IsEmpty S.carrier] [IsEmpty T.carrier] [IsEmpty U.carrier]
    (W₂ : TwoBordism T U) [IsEmpty W₂.carrier] :
    IsVerticalGluing (ofClosed S T X o) W₂ (ofClosed S U X o) id (fun w => isEmptyElim w) :=
  ⟨isSeamGluing_of_isEmpty_right _ _ _ _ _ _, ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩,
    ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩, id, id, 1, one_pos,
    fun _ _ x => isEmptyElim x, fun _ _ y => isEmptyElim y⟩

/-- A closed manifold glued horizontally to a bordism without points, on the left, is the
closed manifold. -/
theorem isHorizontalGluing_ofClosed_right [IsEmpty M.carrier] [IsEmpty N.carrier]
    [IsEmpty P.carrier] {S T : BordismB M N} {S' T' : BordismB N P} {A B : BordismB M P}
    [IsEmpty S'.carrier] [IsEmpty T'.carrier] [IsEmpty A.carrier] [IsEmpty B.carrier]
    {a₁ : S.carrier → A.carrier} {a₂ : S'.carrier → A.carrier} {b₁ : T.carrier → B.carrier}
    {b₂ : T'.carrier → B.carrier} (hA : IsGluing S S' A a₁ a₂) (hB : IsGluing T T' B b₁ b₂)
    (W : TwoBordism S T) [IsEmpty W.carrier] :
    IsHorizontalGluing W (ofClosed S' T' X o) (ofClosed A B X o) a₁ a₂ b₁ b₂
      (fun w => isEmptyElim w) id :=
  haveI := isEmpty_cylinder_carrier P
  ⟨hA, hB, isSeamGluing_of_isEmpty_left _ _ _ _ _ _,
    ⟨1, one_pos, fun p _ => isEmptyElim (W.inCollar p)⟩,
    ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩,
    ⟨1, one_pos, fun _ _ => ⟨fun p => isEmptyElim (a₁ p), fun p => isEmptyElim p⟩⟩,
    ⟨1, one_pos, fun _ _ => ⟨fun p => isEmptyElim (b₁ p), fun p => isEmptyElim p⟩⟩⟩

/-- A closed manifold glued horizontally to a bordism without points, on the right, is the
closed manifold. -/
theorem isHorizontalGluing_ofClosed_left [IsEmpty M.carrier] [IsEmpty N.carrier]
    [IsEmpty P.carrier] {S T : BordismB M N} {S' T' : BordismB N P} {A B : BordismB M P}
    [IsEmpty S.carrier] [IsEmpty T.carrier] [IsEmpty A.carrier] [IsEmpty B.carrier]
    {a₁ : S.carrier → A.carrier} {a₂ : S'.carrier → A.carrier} {b₁ : T.carrier → B.carrier}
    {b₂ : T'.carrier → B.carrier} (hA : IsGluing S S' A a₁ a₂) (hB : IsGluing T T' B b₁ b₂)
    (W' : TwoBordism S' T') [IsEmpty W'.carrier] :
    IsHorizontalGluing (ofClosed S T X o) W' (ofClosed A B X o) a₁ a₂ b₁ b₂ id
      (fun w => isEmptyElim w) :=
  haveI := isEmpty_cylinder_carrier M
  ⟨hA, hB, isSeamGluing_of_isEmpty_right _ _ _ _ _ _,
    ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩,
    ⟨1, one_pos, fun p _ => isEmptyElim (W'.outCollar p)⟩,
    ⟨1, one_pos, fun _ _ => ⟨fun p => isEmptyElim p, fun p => isEmptyElim (a₂ p)⟩⟩,
    ⟨1, one_pos, fun _ _ => ⟨fun p => isEmptyElim p, fun p => isEmptyElim (b₂ p)⟩⟩⟩

end Gluing

end TwoBordism

end BordismB
