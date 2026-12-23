/-
Tests for parameterized Cerf decompositions.
-/
import Canon.Bordism.CerfDecomposition
import Canon.Bordism.ElementaryCobordism
import Canon.Bordism.FramedAttachingSphere.Sanity
import Canon.Bordism.ElementaryCobordism.Sanity
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.IntervalBordism
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Skein.BigonHalves

/-!
# Tests for `BordismB.ParameterizedCerfDecomposition`

* An elementary cobordism with a framed attaching sphere and a diffeomorphism of the trace is
  decomposed in one piece: the cylinder, the disc.
* A cylinder is cut into its two halves, with two empty attaching spheres and the identity as both
  attaching diffeomorphisms; in particular `pt × [0, 1]` is `[0, 1/2] ∪ [1/2, 1]`.
* The attaching diffeomorphisms are isotopy classes: two different representatives give one
  decomposition of the cylinder over the circle.
* Over a point, with no critical point, there is only one class of attaching diffeomorphisms,
  although there are several diffeomorphisms of the trace.
* The pieces are elementary; the outgoing end does not meet the last piece but one; a closed
  non-empty manifold has no decomposition in one piece.
-/

noncomputable section

namespace BordismB.CerfDecompositionSanity

open scoped Manifold ContDiff
open Manifold Set Topology

variable {n : ℕ} {M N : ClosedOrientedManifold n}

/-- The decomposition in one piece. -/
def onePiece (W : BordismB M N) (T : Manifold.FramedSphere M.orientation)
    (hT : ∃ f, W.IsFramedAttachingSphere f T) (D : W.TraceDiffeo T) :
    ParameterizedCerfDecomposition W 0 where
  level := Fin.cons M fun _ => N
  level_zero := rfl
  level_last := rfl
  piece := fun i => match i with | ⟨0, _⟩ => W
  incl := fun i => match i with | ⟨0, _⟩ => id
  isClosedEmbedding_incl := fun i => match i with | ⟨0, _⟩ => IsClosedEmbedding.id
  contMDiff_incl := fun i => match i with | ⟨0, _⟩ => contMDiff_id
  preserves_incl := fun i => match i with
    | ⟨0, _⟩ => Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun x =>
      Manifold.Orientation.preservesAt_id _ x
  cover := eq_univ_of_forall fun x => mem_iUnion.2 ⟨⟨0, one_pos⟩, x, rfl⟩
  seam := fun i => i.elim0
  overlap := fun i j h => absurd h (by simp [Subsingleton.elim (α := Fin 1) i j])
  incl_inEnd := fun _ => rfl
  incl_outEnd := fun _ => rfl
  attaching := fun i => match i with | ⟨0, _⟩ => T
  isFramedAttachingSphere := fun i => match i with | ⟨0, _⟩ => hT
  diffeo := fun i => match i with | ⟨0, _⟩ => Quotient.mk (TraceDiffeo.setoid W T) D

/-- **Example, the cylinder**, in one piece. -/
theorem nonempty_cylinder (M : ClosedOrientedManifold n) :
    Nonempty (ParameterizedCerfDecomposition (cylinder M) 0) :=
  ⟨onePiece _ _ ⟨_, FramedAttachingSphereSanity.isFramedAttachingSphere_cylinder_empty M⟩
    (FramedAttachingSphereSanity.cylinderTrace M)⟩

/-- **Example, the disc**, in one piece, with attaching sphere `0`. -/
theorem nonempty_roundDisc : Nonempty (ParameterizedCerfDecomposition roundDisc 0) :=
  ⟨onePiece _ _ ⟨_, FramedAttachingSphereSanity.isFramedAttachingSphere_roundDisc_zero⟩
    FramedAttachingSphereSanity.discTrace⟩

/-- **The attaching diffeomorphisms are taken up to isotopy**: two diffeomorphisms of the trace
with different restrictions to the outgoing circle give the same decomposition. -/
theorem exists_onePiece_eq_top_ne :
    ∃ D D' : (cylinder circle).TraceDiffeo (.empty : Manifold.FramedSphere circle.orientation),
      (∃ x : circle.carrier, TraceDiffeo.top (cylinder circle) D x ≠
          TraceDiffeo.top (cylinder circle) D' x) ∧
        ∀ h, onePiece (cylinder circle) .empty h D = onePiece (cylinder circle) .empty h D' := by
  obtain ⟨D, D', hiso, -, hne⟩ := FramedAttachingSphereSanity.exists_isotopicTop_top_ne
  exact ⟨D, D', hne, fun h => congrArg
    (fun q : Quotient (TraceDiffeo.setoid (cylinder circle) .empty) =>
      ({ onePiece (cylinder circle) .empty h D with
          diffeo := fun i => match i with | ⟨0, _⟩ => q } :
        ParameterizedCerfDecomposition (cylinder circle) 0))
    (Quotient.sound (s := TraceDiffeo.setoid (cylinder circle) .empty) hiso)⟩

/-- The inclusion of the cylinder onto its first or second half. -/
def halfCylinder (M : ClosedOrientedManifold n) (i : Fin 2) :
    (cylinder M).carrier → (cylinder M).carrier :=
  (cylinderDiffeomorph M).symm ∘ Prod.map (Skein.Bigon.halfSegment i) id ∘ cylinderDiffeomorph M

/-- The half `i` is `(t, x) ↦ ((t + i) / 2, x)`. -/
theorem coe_halfCylinder (M : ClosedOrientedManifold n) (i : Fin 2) (z : (cylinder M).carrier) :
    ((cylinderDiffeomorph M (halfCylinder M i z)).1 : ℝ) =
        (((cylinderDiffeomorph M z).1 : ℝ) + ((i : ℕ) : ℝ)) / 2 ∧
      (cylinderDiffeomorph M (halfCylinder M i z)).2 = (cylinderDiffeomorph M z).2 := by
  simp [halfCylinder, Skein.Bigon.halfSegment]

/-- Equality of points of the cylinder, read in `[0, 1] × M`. -/
theorem cylinder_ext {z z' : (cylinder M).carrier}
    (h₁ : ((cylinderDiffeomorph M z).1 : ℝ) = (cylinderDiffeomorph M z').1)
    (h₂ : (cylinderDiffeomorph M z).2 = (cylinderDiffeomorph M z').2) : z = z' :=
  (cylinderDiffeomorph M).injective (Prod.ext (Subtype.ext h₁) h₂)

/-- The heights of the two ends. -/
theorem height_inEnd (x : M.carrier) :
    ((cylinderDiffeomorph M ((cylinder M).inEnd x)).1 : ℝ) = 0 ∧
      (cylinderDiffeomorph M ((cylinder M).inEnd x)).2 = x := by
  rw [inEnd_cylinder_apply]
  exact ⟨rfl, rfl⟩

/-- The heights of the two ends. -/
theorem height_outEnd (x : M.carrier) :
    ((cylinderDiffeomorph M ((cylinder M).outEnd x)).1 : ℝ) = 1 ∧
      (cylinderDiffeomorph M ((cylinder M).outEnd x)).2 = x := by
  rw [outEnd_cylinder_apply]
  exact ⟨rfl, rfl⟩

/-- **Example, the cylinder in two halves**, with `S₀ = S₁ = ∅` and `d₀ = d₁ = id`. -/
def twoHalves (M : ClosedOrientedManifold n) :
    ParameterizedCerfDecomposition (cylinder M) 1 where
  level := fun _ => M
  level_zero := rfl
  level_last := rfl
  piece := fun _ => cylinder M
  incl := halfCylinder M
  isClosedEmbedding_incl := fun i => by
    refine (Continuous.isClosedEmbedding ?_ ?_)
    · exact (cylinderDiffeomorph M).symm.continuous.comp
        (((Skein.Bigon.contMDiff_halfSegment i).continuous.prodMap continuous_id).comp
          (cylinderDiffeomorph M).continuous)
    · intro z z' h
      obtain ⟨h₁, h₂⟩ := coe_halfCylinder M i z
      obtain ⟨h₁', h₂'⟩ := coe_halfCylinder M i z'
      rw [h] at h₁ h₂
      exact cylinder_ext (by linarith) (h₂.symm.trans h₂')
  contMDiff_incl := fun i => (cylinderDiffeomorph M).symm.contMDiff.comp
    (((Skein.Bigon.contMDiff_halfSegment i).prodMap contMDiff_id).comp
      (cylinderDiffeomorph M).contMDiff)
  preserves_incl := fun i z => by
    have hp : ((Manifold.Orientation.icc 0 1).prod M.orientation).PreservesAt
        ((Manifold.Orientation.icc 0 1).prod M.orientation)
        (Prod.map (Skein.Bigon.halfSegment i) id) (cylinderDiffeomorph M z) :=
      Manifold.Orientation.PreservesAt.prodMap (Skein.Bigon.preservesAt_halfSegment i _)
        (Manifold.Orientation.preservesAt_id _ _)
        ((Skein.Bigon.contMDiff_halfSegment i _).mdifferentiableAt (by simp)) mdifferentiableAt_id
    exact Manifold.Orientation.PreservesAt.comp (preserves_cylinderDiffeomorph_symm M _)
      (hp.comp (preserves_cylinderDiffeomorph M z)
        (((Skein.Bigon.contMDiff_halfSegment i).prodMap contMDiff_id).mdifferentiable (by simp) _)
        ((cylinderDiffeomorph M).mdifferentiable (by simp) _))
      ((cylinderDiffeomorph M).symm.mdifferentiable (by simp) _)
      ((((Skein.Bigon.contMDiff_halfSegment i).prodMap contMDiff_id).comp
        (cylinderDiffeomorph M).contMDiff).mdifferentiable (by simp) _)
  cover := eq_univ_of_forall fun w => by
    rw [mem_iUnion]
    set t : ℝ := ((cylinderDiffeomorph M w).1 : ℝ) with ht
    have ht0 := (cylinderDiffeomorph M w).1.2
    by_cases h : t ≤ 1 / 2
    · refine ⟨0, (cylinderDiffeomorph M).symm
        (⟨2 * t, by constructor <;> linarith [ht0.1]⟩, (cylinderDiffeomorph M w).2), ?_⟩
      refine cylinder_ext ?_ ?_
      · rw [(coe_halfCylinder M 0 _).1]; simp [ht]
      · rw [(coe_halfCylinder M 0 _).2]; simp
    · refine ⟨1, (cylinderDiffeomorph M).symm
        (⟨2 * t - 1, by constructor <;> linarith [ht0.2]⟩, (cylinderDiffeomorph M w).2), ?_⟩
      refine cylinder_ext ?_ ?_
      · rw [(coe_halfCylinder M 1 _).1]; simp [ht]
      · rw [(coe_halfCylinder M 1 _).2]; simp
  seam := fun i y => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    refine cylinder_ext ?_ ?_
    · rw [(coe_halfCylinder M _ _).1, (coe_halfCylinder M _ _).1, (height_outEnd y).1,
        (height_inEnd y).1]
      simp
    · rw [(coe_halfCylinder M _ _).2, (coe_halfCylinder M _ _).2, (height_outEnd y).2,
        (height_inEnd y).2]
  overlap := fun i j hij a b h => by
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by
      clear h; revert hij; revert i j; decide
    obtain ⟨ha₁, ha₂⟩ := coe_halfCylinder M 0 a
    obtain ⟨hb₁, hb₂⟩ := coe_halfCylinder M 1 b
    rw [h] at ha₁ ha₂
    have h₁ := (cylinderDiffeomorph M a).1.2.2
    have h₂ := (cylinderDiffeomorph M b).1.2.1
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] at ha₁ hb₁
    refine ⟨rfl, (cylinderDiffeomorph M a).2, cylinder_ext ?_ ?_⟩
    · rw [(height_outEnd _).1]; linarith
    · rw [(height_outEnd _).2]
  incl_inEnd := fun x => by
    refine cylinder_ext ?_ ?_
    · rw [(coe_halfCylinder M _ _).1, (height_inEnd x).1, (height_inEnd (cast rfl x)).1]
      simp
    · rw [(coe_halfCylinder M _ _).2, (height_inEnd x).2, (height_inEnd (cast rfl x)).2]
      rfl
  incl_outEnd := fun x => by
    refine cylinder_ext ?_ ?_
    · rw [(coe_halfCylinder M _ _).1, (height_outEnd x).1, (height_outEnd (cast rfl x)).1]
      simp [Fin.last]
    · rw [(coe_halfCylinder M _ _).2, (height_outEnd x).2, (height_outEnd (cast rfl x)).2]
      rfl
  attaching := fun _ => .empty
  isFramedAttachingSphere := fun _ =>
    ⟨_, FramedAttachingSphereSanity.isFramedAttachingSphere_cylinder_empty M⟩
  diffeo := fun _ => Quotient.mk _ (FramedAttachingSphereSanity.cylinderTrace M)

/-- **The source's example**: `pt × [0, 1] = [0, 1/2] ∪ [1/2, 1]`. -/
theorem nonempty_cylinder_point :
    Nonempty (ParameterizedCerfDecomposition (cylinder point) 1) :=
  ⟨twoHalves point⟩

/-- A diffeomorphism of the trace along `∅` carries the top of the cylinder to the outgoing end. -/
theorem top_mem_range_outEnd {W : BordismB M N}
    (D : W.TraceDiffeo (.empty : Manifold.FramedSphere M.orientation)) (x : M.carrier) :
    TraceDiffeo.top W D x ∈ range W.outEnd := by
  have hb : D.1 ((cylinder M).outEnd x) ∈ (𝓡∂ (n + 1)).boundary W.carrier := by
    rw [← IsLocalDiffeomorph.image_boundary D.1.isLocalDiffeomorph (by simp) D.1.surjective]
    exact mem_image_of_mem _ ((cylinder M).isBoundaryPoint_outEnd x)
  rw [W.boundary_eq] at hb
  rcases hb with ⟨⟨t, x'⟩, ht, h⟩ | ⟨⟨t, y⟩, ht, h⟩
  · have hz : W.inEnd x' = D.1 ((cylinder M).outEnd x) := by
      rw [← h, show t = Manifold.halfLineMk 0 from Subtype.ext (PiLp.ext fun i => by
        fin_cases i; simpa [Manifold.halfLineMk] using ht)]
      rfl
    rw [← D.2.2 x'] at hz
    exact ((cylinder M).disjoint_range.le_bot
      ⟨⟨_, D.1.injective hz⟩, ⟨_, rfl⟩⟩).elim
  · refine ⟨y, ?_⟩
    change W.outEnd y = D.1 ((cylinder M).outEnd x)
    rw [← h, show t = Manifold.halfLineMk 0 from Subtype.ext (PiLp.ext fun i => by
      fin_cases i; simpa [Manifold.halfLineMk] using ht)]
    rfl

/-- For a point as target, all diffeomorphisms of the trace along `∅` have one class. -/
theorem class_eq_of_point {A B : ClosedOrientedManifold 0} {V V' : BordismB A B}
    {T T' : Manifold.FramedSphere A.orientation} (hV : V = V') (hT : T = .empty)
    (hT' : T' = .empty) (hB : B = point) (q : Quotient (TraceDiffeo.setoid V T))
    (q' : Quotient (TraceDiffeo.setoid V' T')) : HEq q q' := by
  subst hV hT hT' hB
  induction q using Quotient.inductionOn with
  | h D =>
    induction q' using Quotient.inductionOn with
    | h D' =>
      refine heq_of_eq (Quotient.sound ⟨1, one_mem _, fun p y => ?_⟩)
      obtain ⟨z, hz⟩ := top_mem_range_outEnd D p
      obtain ⟨z', hz'⟩ := top_mem_range_outEnd D' p
      have : Subsingleton point.carrier := inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
      rw [← hz, ← hz', Subsingleton.elim z y, Subsingleton.elim z' y]
      exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- **Only the isotopy class is recorded**: two decompositions of `pt × [0, 1]` in one piece,
the cylinder with `S₀ = ∅`, are equal when their pieces lie in the same way in it, whatever
diffeomorphisms of the trace represent the attaching diffeomorphism. -/
theorem eq_cylinder_point (P P' : ParameterizedCerfDecomposition (cylinder point) 0)
    (h : HEq (P.piece 0) (cylinder point)) (h' : HEq (P'.piece 0) (cylinder point))
    (hi : HEq P.incl P'.incl)
    (hT : HEq (P.attaching 0) (Manifold.FramedSphere.empty (o := point.orientation)))
    (hT' : HEq (P'.attaching 0) (Manifold.FramedSphere.empty (o := point.orientation))) :
    P = P' := by
  revert h h' hi hT hT'
  obtain ⟨lv, h0, h1, pc, inc, -, -, -, -, -, -, -, -, att, -, d⟩ := P
  obtain ⟨lv', h0', h1', pc', inc', -, -, -, -, -, -, -, -, att', -, d'⟩ := P'
  obtain rfl : lv = lv' := funext fun i => by
    fin_cases i
    exacts [h0.trans h0'.symm, h1.trans h1'.symm]
  obtain rfl : lv = fun _ => point := funext fun i => by
    fin_cases i
    exacts [h0, h1]
  intro h h' hi hT hT'
  obtain rfl : pc = pc' := funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    exact (eq_of_heq h).trans (eq_of_heq h').symm
  obtain rfl : att = att' := funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    exact (eq_of_heq hT).trans (eq_of_heq hT').symm
  obtain rfl : inc = inc' := eq_of_heq hi
  obtain rfl : d = d' := funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    exact eq_of_heq (class_eq_of_point rfl (eq_of_heq hT) (eq_of_heq hT) rfl (d 0) (d' 0))
  rfl

/-- The pieces are elementary cobordisms. -/
theorem isElementaryCobordism_piece {W : BordismB M N} {m : ℕ}
    (P : ParameterizedCerfDecomposition W m) (i : Fin (m + 1)) :
    (P.piece i).IsElementaryCobordism :=
  have ⟨_, h⟩ := P.isFramedAttachingSphere i
  FramedAttachingSphereSanity.isElementaryCobordism_of_isFramedAttachingSphere h

/-- The outgoing end lies off the last piece but one. -/
theorem outEnd_not_mem_range_incl {W : BordismB M N} {m : ℕ}
    (P : ParameterizedCerfDecomposition W (m + 1))
    (y : (P.level (Fin.last (m + 1)).succ).carrier) :
    W.outEnd (cast (congrArg ClosedOrientedManifold.carrier P.level_last) y) ∉
      range (P.incl (Fin.last m).castSucc) := by
  rintro ⟨a, ha⟩
  rw [← P.incl_outEnd y] at ha
  obtain ⟨-, z, rfl⟩ := P.overlap _ _ (Fin.castSucc_lt_last _) _ _ ha
  have hs := (P.seam (Fin.last m) z).symm.trans ha
  have h' : (P.piece (Fin.last (m + 1))).inEnd z = (P.piece (Fin.last (m + 1))).outEnd y :=
    (P.isClosedEmbedding_incl _).injective hs
  exact (P.piece (Fin.last (m + 1))).disjoint_range.le_bot ⟨⟨_, h'⟩, ⟨_, rfl⟩⟩

/-- **Non-example.** A closed non-empty manifold, as a cobordism between empty manifolds, has no
decomposition in one piece: this piece would be elementary. -/
theorem isEmpty_of_isEmpty_ends (W : BordismB M N) [IsEmpty M.carrier] [IsEmpty N.carrier]
    [Nonempty W.carrier] : IsEmpty (ParameterizedCerfDecomposition W 0) := by
  refine ⟨fun P => ?_⟩
  have : IsEmpty (P.level (Fin.castSucc 0)).carrier := P.level_zero.symm ▸ ‹IsEmpty M.carrier›
  have : IsEmpty (P.level (Fin.succ 0)).carrier := P.level_last.symm ▸ ‹IsEmpty N.carrier›
  obtain ⟨x⟩ := ‹Nonempty W.carrier›
  obtain ⟨i, hi⟩ := mem_iUnion.1 (P.cover.ge (mem_univ x))
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
  obtain ⟨z, -⟩ := hi
  have : Nonempty (P.piece 0).carrier := ⟨z⟩
  exact ElementaryCobordismSanity.not_isElementaryCobordism_of_isEmpty_of_nonempty _
    (isElementaryCobordism_piece P 0)

/-- The sphere has no decomposition in one piece. -/
theorem isEmpty_sphere (m : ℕ) :
    IsEmpty (ParameterizedCerfDecomposition (sphere m) 0) :=
  isEmpty_of_isEmpty_ends _

end BordismB.CerfDecompositionSanity

end
