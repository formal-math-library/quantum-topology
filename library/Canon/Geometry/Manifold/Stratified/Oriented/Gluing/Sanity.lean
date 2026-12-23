/-
Tests for the gluing of stratified bordisms.
-/
import Canon.Geometry.Manifold.Stratified.Oriented.Gluing
import Canon.Geometry.Manifold.Stratified.Oriented.Collared.Sanity
import Canon.Lemmas.OrientedStratified.DisjointUnion

/-!
# Gluing

The middle manifold becomes interior, the outer ends and collars stay, both bordisms embed with
their orientations, cylinders are units, gluing is associative, and it uses the parametrisations:
two exchanges of two points glue to a cylinder, one exchange does not. Gluing respects equivalence.
All strata, those of lower dimension too, run across the seam with their orientations: over a circle
with a signed point the marked lines of two cylinders join.
-/

noncomputable section

namespace OrientedStratified.GluingSanity

open Set Filter Topology TopologicalSpace Gluing

universe u

variable {n : ℕ} {M N P : Closed.{u} n} (W₁ : Bord M N) (W₂ : Bord N P)

theorem middle_is_interior (y : N.carrier) :
    GluedSpace.inl _ _ (outEnd W₁ y) ∈ (W₁.comp W₂).strat.interior :=
  seam_mem_interior W₁ W₂ y

theorem ends_are_kept (p : M.carrier × (Ici 0 : Set ℝ)) (q : P.carrier × (Ici 0 : Set ℝ)) :
    (W₁.comp W₂).inCollar.toFun p = GluedSpace.inl _ _ (W₁.inCollar.toFun p) ∧
      (W₁.comp W₂).outCollar.toFun q = GluedSpace.inr _ _ (W₂.outCollar.toFun q) :=
  ⟨rfl, rfl⟩

theorem middle_is_identified (y : N.carrier) :
    (GluedSpace.inl _ _ (W₁.outCollar.toFun (y, halfLineZero)) : (W₁.comp W₂).carrier) =
      GluedSpace.inr _ _ (W₂.inCollar.toFun (y, halfLineZero)) :=
  GluedSpace.inl_seam y

theorem parts_keep_orientations (x : W₁.carrier) (hx : x ∈ W₁.strat.interior)
    (z : W₂.carrier) (hz : z ∈ W₂.strat.interior) :
    W₁.strat.IsOrientedIsoAt (W₁.comp W₂).strat (GluedSpace.inl _ _) x ∧
      W₂.strat.IsOrientedIsoAt (W₁.comp W₂).strat (GluedSpace.inr _ _) z := by
  refine ⟨isOrientedIsoAt_inl W₁ W₂ x ?_, isOrientedIsoAt_inr W₁ W₂ z ?_⟩
  · rintro ⟨y, rfl⟩
    exact lt_irrefl (0 : ℝ) ((W₁.outCollar.mem_interior_iff_out _).1 hx)
  · rintro ⟨y, rfl⟩
    exact lt_irrefl (0 : ℝ) ((W₂.inCollar.mem_interior_iff_in _).1 hz)

theorem parts_keep_strata (x : W₁.carrier) (hx : x ∈ W₁.strat.interior) (j : ℕ) :
    GluedSpace.inl _ _ x ∈ (W₁.comp W₂).strat.stratum j ↔ x ∈ W₁.strat.stratum j := by
  refine Stratification.mem_stratum_iff
    (isOrientedIsoAt_inl W₁ W₂ x ?_).2.1.self_of_nhds j
  rintro ⟨y, rfl⟩
  exact lt_irrefl (0 : ℝ) ((W₁.outCollar.mem_interior_iff_out _).1 hx)

theorem units_and_assoc {Q : Closed.{u} n} (W₃ : Bord P Q) :
    ((Bord.cylinder M).comp W₁).Equiv W₁ ∧ (W₁.comp (Bord.cylinder N)).Equiv W₁ ∧
      ((W₁.comp W₂).comp W₃).Equiv (W₁.comp (W₂.comp W₃)) :=
  ⟨Bord.cylinder_comp W₁, Bord.comp_cylinder W₁, Bord.comp_assoc W₁ W₂ W₃⟩

/-- Gluing respects equivalence of bordisms, so it is defined on their classes. -/
theorem respects_equivalence {W₁ W₁' : Bord M N} {W₂ W₂' : Bord N P} (h₁ : W₁.Equiv W₁')
    (h₂ : W₂.Equiv W₂') : (W₁.comp W₂).Equiv (W₁'.comp W₂') :=
  Bord.comp_congr h₁ h₂

/-- Across the seam the glued bordism is the product of the middle manifold with a line, with all
strata and their orientations. -/
theorem seam_keeps_orientations (q : N.carrier × ℝ) :
    (N.strat.prodHalf.comap expLine (isOpenEmbedding_expLine _)).IsOrientedIsoAt
      (W₁.comp W₂).strat (seam W₁ W₂) q :=
  isOrientedIsoAt_incl W₁ W₂ 1 q

/-- The strata of the middle manifold run across the seam, one dimension higher. -/
theorem strata_cross_seam (y : N.carrier) (s : ℝ) (j : ℕ) :
    seam W₁ W₂ (y, s) ∈ (W₁.comp W₂).strat.stratum (j + 1) ↔ y ∈ N.strat.stratum j :=
  seam_mem_stratum_iff W₁ W₂ (y, s) j

/-- Every point of the two parts, on the seam too, lies in the stratum of its own dimension. -/
theorem parts_keep_all_strata (x : W₁.carrier) (z : W₂.carrier) (j : ℕ) :
    (GluedSpace.inl _ _ x ∈ (W₁.comp W₂).strat.stratum j ↔ x ∈ W₁.strat.stratum j) ∧
      (GluedSpace.inr _ _ z ∈ (W₁.comp W₂).strat.stratum j ↔ z ∈ W₂.strat.stratum j) := by
  have hseam (y : N.carrier) : seam W₁ W₂ (y, 0) ∈ (strat W₁ W₂).stratum j ↔
      (y, halfLineZero) ∈ N.strat.prodHalf.stratum j := by
    refine (Stratification.mem_stratum_iff
      (isOrientedIsoAt_incl W₁ W₂ 1 (y, 0)).2.1.self_of_nhds j).trans ?_
    cases j with
    | zero => exact iff_of_false (fun h => h.1) fun h => h.1
    | succ j =>
      exact (Stratification.mem_stratumOf_prodSkeleton (p := expLine (y, 0))).trans
        (Stratification.mem_stratumOf_prodSkeleton (p := (y, halfLineZero))).symm
  constructor
  · by_cases hx : x ∈ range (outEnd W₁)
    · obtain ⟨y, rfl⟩ := hx
      rw [← seam_zero W₁ W₂]
      exact (hseam y).trans (Stratification.mem_stratum_iff
        (W₁.outCollar.isOrientedIsoAt (y, halfLineZero)).2.1.self_of_nhds j).symm
    · exact Stratification.mem_stratum_iff (isOrientedIsoAt_inl W₁ W₂ x hx).2.1.self_of_nhds j
  · by_cases hz : z ∈ range (inEnd W₂)
    · obtain ⟨y, rfl⟩ := hz
      rw [← GluedSpace.inl_seam, ← seam_zero W₁ W₂]
      exact (hseam y).trans (Stratification.mem_stratum_iff
        (W₂.inCollar.isOrientedIsoAt (y, halfLineZero)).2.1.self_of_nhds j).symm
    · exact Stratification.mem_stratum_iff (isOrientedIsoAt_inr W₁ W₂ z hz).2.1.self_of_nhds j

/-- Two cylinders over a circle with a signed point glue to a surface whose lines are those of the
two cylinders; they meet at the marked point of the seam. -/
theorem marked_lines (ε : ℤˣ) :
    ((Bord.cylinder (Sanity.markedClosed ε)).comp
        (Bord.cylinder (Sanity.markedClosed ε))).strat.stratum 1 =
      GluedSpace.inl _ _ '' ({Circle.point 0} ×ˢ univ) ∪
        GluedSpace.inr _ _ '' ({Circle.point 0} ×ˢ univ) := by
  let W := Bord.cylinder (Sanity.markedClosed ε)
  have hW : ∀ x : UnitSphere 1 × unitInterval,
      x ∈ W.strat.stratum 1 ↔
        x ∈ ({Circle.point 0} ×ˢ univ : Set (UnitSphere 1 × unitInterval)) := by
    intro x
    refine (Cylinder.mem_stratum_iff (Sanity.markedClosed ε).toMfd 1 x).trans ?_
    constructor
    · rintro ⟨i, hi, hx⟩
      obtain rfl : i = 0 := by omega
      exact ⟨hx.1, trivial⟩
    · exact fun hx => ⟨0, rfl, hx.1, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  ext p
  constructor
  · intro hp
    rcases GluedSpace.exists_inl_or_inr p with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact Or.inl ⟨x, (hW x).1 ((parts_keep_all_strata W W x x 1).1.1 hp), rfl⟩
    · exact Or.inr ⟨x, (hW x).1 ((parts_keep_all_strata W W x x 1).2.1 hp), rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact (parts_keep_all_strata W W x x 1).1.2 ((hW x).2 hx)
    · exact (parts_keep_all_strata W W x x 1).2.2 ((hW x).2 hx)

/-- The exchange of two points as a homeomorphism. -/
def exchange : Sanity.twoPoints.carrier ≃ₜ Sanity.twoPoints.carrier where
  toFun b := Bool.not b
  invFun b := Bool.not b
  left_inv := Bool.not_not
  right_inv := Bool.not_not
  continuous_toFun := continuous_of_discreteTopology (α := Bool)
  continuous_invFun := continuous_of_discreteTopology (α := Bool)

theorem isIso_exchange : Closed.IsIso exchange := Sanity.isOrientedIsoAt_not

theorem twisted_comp_twisted :
    (Sanity.twistedCylinder.comp Sanity.twistedCylinder).Equiv
      (Bord.cylinder Sanity.twoPoints) := by
  have h : Sanity.twistedCylinder.Equiv (Bord.ofHomeo exchange isIso_exchange) :=
    ⟨Homeomorph.refl _, fun x => Stratification.isIsoAt_id _ x, 1, one_pos,
      fun _ _ => rfl, fun _ _ => rfl⟩
  refine Bord.equiv_equivalence.trans (Bord.comp_congr h h) ?_
  refine Bord.equiv_equivalence.trans (Bord.ofHomeo_trans _ _ _ _) ?_
  refine Bord.equiv_equivalence.trans (Bord.mapOut_ext _ _ (Closed.isIso_refl _) ?_)
    (Bord.mapOut_refl _)
  exact Homeomorph.ext Bool.not_not

theorem twisted_comp_cylinder_not_trivial :
    ¬ (Sanity.twistedCylinder.comp (Bord.cylinder Sanity.twoPoints)).Equiv
      (Bord.cylinder Sanity.twoPoints) := fun h =>
  Sanity.not_equiv_twisted (Bord.equiv_equivalence.symm
    (Bord.equiv_equivalence.trans (Bord.equiv_equivalence.symm
      (Bord.comp_cylinder Sanity.twistedCylinder)) h))

end OrientedStratified.GluingSanity

end
