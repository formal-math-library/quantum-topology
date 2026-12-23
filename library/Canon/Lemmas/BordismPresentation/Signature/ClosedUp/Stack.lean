/-
One identification of two stacked segments with one, for the cylinders over all manifolds and
bordisms at once.
-/
import Canon.Lemmas.Bordism.CylinderStacking
import Canon.Lemmas.Bordism.TwoGluingSegments

/-!
# Stacked cylinders

One pair `κ₁`, `κ₂` of maps of the segment stacks the cylinder over every closed manifold and
over every bordism, and it serves as the identification of the sides of a vertical gluing of
bordisms without sides.

## Main results

* `BordismB.TwoBordism.exists_stacking`: the pair, fixed as `BordismB.TwoBordism.stackLeft`,
  `BordismB.TwoBordism.stackRight`.
* `BordismB.TwoBordism.IsVerticalGluing.isVGluing_of_isEmpty`: without sides every pair serves.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m}

namespace TwoBordism

/-- A vertical gluing whose sides are placed by `k₁`, `k₂` near the boundary is a vertical
gluing of the underlying bordisms for `k₁`, `k₂`. -/
theorem IsVerticalGluing.isVGluing_of_sides {S T U : BordismB M N} {W₁ : TwoBordism S T}
    {W₂ : TwoBordism T U} {X : TwoBordism S U} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} {k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}
    (h : IsVerticalGluing W₁ W₂ X j₁ j₂)
    (hside : ∃ ε : ℝ, 0 < ε ∧
      (∀ (t : EuclideanHalfSpace 1) (u : Icc (0 : ℝ) 1) (x : M.carrier), t.1 0 < ε →
        j₁ (W₁.inCollar (t, (cylinderDiffeomorph M).symm (u, x))) =
            X.inCollar (t, (cylinderDiffeomorph M).symm (k₁ u, x)) ∧
          j₂ (W₂.inCollar (t, (cylinderDiffeomorph M).symm (u, x))) =
            X.inCollar (t, (cylinderDiffeomorph M).symm (k₂ u, x))) ∧
      ∀ (t : EuclideanHalfSpace 1) (u : Icc (0 : ℝ) 1) (y : N.carrier), t.1 0 < ε →
        j₁ (W₁.outCollar (t, (cylinderDiffeomorph N).symm (u, y))) =
            X.outCollar (t, (cylinderDiffeomorph N).symm (k₁ u, y)) ∧
          j₂ (W₂.outCollar (t, (cylinderDiffeomorph N).symm (u, y))) =
            X.outCollar (t, (cylinderDiffeomorph N).symm (k₂ u, y))) :
    Unoriented.BordismB.TwoBordism.IsVGluing k₁ k₂ W₁.forget W₂.forget X.forget j₁ j₂ := by
  obtain ⟨⟨hc, hi, ⟨hcov, hmeet⟩, hl₁, hl₂, hbi, -⟩, hsrc, htgt, -⟩ := h
  obtain ⟨ε, hε, hM, hN⟩ := hside
  exact Unoriented.BordismB.TwoBordism.isVGluing_of_side (W₁ := W₁.forget) (W₂ := W₂.forget)
    (X := X.forget) hc hi hcov hmeet (fun a ha => (hl₁ a ha).1) (fun b hb => (hl₂ b hb).1) hbi
    hsrc htgt
    ⟨ε, hε, fun p hp => (hM p.1 (cylinderDiffeomorph M p.2).1 (cylinderDiffeomorph M p.2).2 hp).1,
      fun p hp => (hM p.1 (cylinderDiffeomorph M p.2).1 (cylinderDiffeomorph M p.2).2 hp).2,
      fun p hp => (hN p.1 (cylinderDiffeomorph N p.2).1 (cylinderDiffeomorph N p.2).2 hp).1,
      fun p hp => (hN p.1 (cylinderDiffeomorph N p.2).1 (cylinderDiffeomorph N p.2).2 hp).2⟩

/-- A vertical gluing of bordisms without sides is one for every pair of maps of the segment. -/
theorem IsVerticalGluing.isVGluing_of_isEmpty [IsEmpty M.carrier] [IsEmpty N.carrier]
    {S T U : BordismB M N} {W₁ : TwoBordism S T} {W₂ : TwoBordism T U} {X : TwoBordism S U}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    (h : IsVerticalGluing W₁ W₂ X j₁ j₂) (k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) :
    Unoriented.BordismB.TwoBordism.IsVGluing k₁ k₂ W₁.forget W₂.forget X.forget j₁ j₂ :=
  h.isVGluing_of_sides ⟨1, one_pos, fun _ _ x => isEmptyElim x, fun _ _ y => isEmptyElim y⟩

/-- One pair of maps of the segment stacks the cylinder over every closed manifold and over
every bordism. -/
theorem exists_stacking : ∃ κ₁ κ₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1,
    (∀ {m : ℕ} (M : ClosedOrientedManifold m),
      Unoriented.BordismB.IsGluing (Unoriented.BordismB.cylinder M.forget)
        (Unoriented.BordismB.cylinder M.forget) (Unoriented.BordismB.cylinder M.forget)
        (Unoriented.BordismB.cylinderMap M.forget κ₁)
        (Unoriented.BordismB.cylinderMap M.forget κ₂)) ∧
    ∀ {m : ℕ} {M N : ClosedOrientedManifold m} (S : BordismB M N),
      IsVerticalGluing (cylinder S) (cylinder S) (cylinder S) (Prod.map κ₁ id) (Prod.map κ₂ id) ∧
        Unoriented.BordismB.TwoBordism.IsVGluing κ₁ κ₂ (cylinder S).forget (cylinder S).forget
          (cylinder S).forget (Prod.map κ₁ id) (Prod.map κ₂ id) := by
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  obtain ⟨k₁, k₂, h⟩ := hβ.exists_isStacking
  have key : ∀ {m : ℕ} {M N : ClosedOrientedManifold m} (S : BordismB M N),
      IsVerticalGluing (cylinder S) (cylinder S) (cylinder S)
          (stackMap k₁ S.carrier) (stackMap k₂ S.carrier) ∧
        Unoriented.BordismB.TwoBordism.IsVGluing (fun u => projIcc 0 1 zero_le_one (k₁ u))
          (fun u => projIcc 0 1 zero_le_one (k₂ u)) (cylinder S).forget (cylinder S).forget
          (cylinder S).forget (stackMap k₁ S.carrier) (stackMap k₂ S.carrier) := by
    intro m M N S
    have hV : IsVerticalGluing (cylinder S) (cylinder S) (cylinder S)
        (stackMap k₁ S.carrier) (stackMap k₂ S.carrier) :=
      ⟨⟨⟨continuous_stackMap h.contDiff_left.continuous _,
            continuous_stackMap h.contDiff_right.continuous _⟩,
          ⟨h.injective_stackMap_left hβ, h.injective_stackMap_right hβ⟩,
          ⟨h.range_stackMap_union hβ, h.stackMap_eq_stackMap_iff hβ⟩,
          fun _ ha => ⟨h.isLocalDiffeomorphAt_stackMap_left hβ
              (fst_lt_one_of_notMem_image_cylinderOutCollar ha),
            h.preservesAt_stackMap_left hβ S.orientation
              (fst_lt_one_of_notMem_image_cylinderOutCollar ha)⟩,
          fun _ hb => ⟨h.isLocalDiffeomorphAt_stackMap_right hβ
              (fst_pos_of_notMem_image_cylinderInCollar hb),
            h.preservesAt_stackMap_right hβ S.orientation
              (fst_pos_of_notMem_image_cylinderInCollar hb)⟩,
          h.isLocalDiffeomorphAt_stackMap_bicollar hβ,
          isFaceCollar_targetCollar _, isFaceCollar_sourceCollar _⟩,
        ⟨1 / 14, by norm_num, fun p hp => h.stackMap_left_cylinderInCollar hβ p hp⟩,
        ⟨1 / 14, by norm_num, fun p hp => h.stackMap_right_cylinderOutCollar hβ p hp⟩,
        fun u => projIcc 0 1 zero_le_one (k₁ u), fun u => projIcc 0 1 zero_le_one (k₂ u), 1,
        one_pos, fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ => ⟨rfl, rfl⟩⟩
    exact ⟨hV, hV.isVGluing_of_sides
      ⟨1, one_pos, fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ => ⟨rfl, rfl⟩⟩⟩
  exact ⟨fun u => projIcc 0 1 zero_le_one (k₁ u), fun u => projIcc 0 1 zero_le_one (k₂ u),
    fun M => (key (BordismB.cylinder M)).2.2.2.2.2.2.2.2.2.1, key⟩

/-- The lower of the two maps of the segment by which stacked cylinders are one cylinder, the
same in every dimension. -/
def stackLeft : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 :=
  exists_stacking.choose

/-- The upper of the two maps of the segment by which stacked cylinders are one cylinder, the
same in every dimension. -/
def stackRight : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 :=
  exists_stacking.choose_spec.choose

/-- The cylinder over every closed manifold is stacked by `stackLeft` and `stackRight`. -/
theorem isGluing_stack {m : ℕ} (M : ClosedOrientedManifold m) :
    Unoriented.BordismB.IsGluing (Unoriented.BordismB.cylinder M.forget)
      (Unoriented.BordismB.cylinder M.forget) (Unoriented.BordismB.cylinder M.forget)
      (Unoriented.BordismB.cylinderMap M.forget stackLeft)
      (Unoriented.BordismB.cylinderMap M.forget stackRight) :=
  exists_stacking.choose_spec.choose_spec.1 M

/-- The cylinder over every bordism is stacked by `stackLeft` and `stackRight`. -/
theorem isVerticalGluing_stack {m : ℕ} {M N : ClosedOrientedManifold m} (S : BordismB M N) :
    IsVerticalGluing (cylinder S) (cylinder S) (cylinder S) (Prod.map stackLeft id)
        (Prod.map stackRight id) ∧
      Unoriented.BordismB.TwoBordism.IsVGluing stackLeft stackRight (cylinder S).forget
        (cylinder S).forget (cylinder S).forget (Prod.map stackLeft id)
        (Prod.map stackRight id) :=
  exists_stacking.choose_spec.choose_spec.2 S

end TwoBordism

end BordismB

end
