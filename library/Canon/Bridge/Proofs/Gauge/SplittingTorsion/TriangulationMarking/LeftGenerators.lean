/-
Free generators of the lower body of a triangulation.
-/
import Canon.Bridge.Proofs.Gauge.SplittingTorsion.TriangulationMarking.Dual
import Canon.Other.Proofs.Lemmas.GroupTheory.FreeGroupPairs
import Canon.Other.Proofs.Lemmas.Manifold.Handlebody.Group
import Canon.Other.Proofs.Manifold.HeegaardSplitting

/-!
# Free generators of the lower body

When the lower body of a triangulation is a handlebody of the genus of a tree of the triangles,
the loops of the triangles outside the tree are free generators of its group, and the loop of
the wire of an edge, based anyhow, reads a conjugate of the inverse of the word of the wire.

* `Gauge.SplittingTorsion.exists_leftGenerators`.
-/

noncomputable section

open Set Function
open Canon Canon.Kuperberg Canon.Kuperberg.TriangulationDiagram
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)
open FramedCover (between between_mul inv_between map_between mk_eq_of_range_subset)

namespace Gauge.SplittingTorsion

variable {n : ℕ} {T : OrientedSingularManifold (Fin n)} {M : Type*} [TopologicalSpace M]
  (f : geometricRealization T.toAbstractSimplicialComplex ≃ₜ M)

/-- A path through a triangle between the centres of its tetrahedra stays in the two. -/
theorem range_dualPath_map_subset (s : T.Simplex 2) :
    range ((dualPath f s).map continuous_subtype_val) ⊆
      cellImage f (sideTet s false).vertices ∪ cellImage f (sideTet s true).vertices := by
  rintro _ ⟨r, rfl⟩
  have h := range_dualPath_subset f s ⟨r, rfl⟩
  obtain ⟨u, hu, hsu, hxu⟩ := exists_face_superset h.1 h.2.2
  obtain ⟨b, hb⟩ : ∃ b, u ⊆ (sideTet s b).vertices := by
    rcases (T.isSingularManifold.card_le u hu).lt_or_eq with h4 | h4
    · refine ⟨false, ?_⟩
      rw [← Finset.eq_of_subset_of_card_le hsu (by rw [s.card_vertices]; omega)]
      exact vertices_subset_sideTet s false
    · obtain ⟨t, rfl⟩ := OrderedSimplicialComplex.exists_simplex
        (K := T.toOrderedSimplicialComplex) (n := 3) hu h4
      obtain ⟨b, rfl⟩ := exists_sideTet_eq hsu
      exact ⟨b, subset_rfl⟩
  have hx := (mem_cellImage_iff f).2 (closedSimplex_mono hb hxu)
  cases b
  exacts [.inl hx, .inr hx]

/-- The start of the curve of a wire is near the tail of its first passing. -/
theorem wireStart_mem (e : T.Simplex 1) :
    toLower f ((upperLoop e).path (-(2 * (wireLength T e : ℝ))⁻¹)) ∈
      lowerNbhd f (wireTail T (wireCrossing T e 0)).1.vertices := by
  have hL : (0 : ℝ) < wireLength T e := Nat.cast_pos.2 (wireLength_pos T e)
  have hp : (upperLoop e).path (-(2 * (wireLength T e : ℝ))⁻¹) = (upperLoop e).segment 0 (-1) :=
    (upperLoop e).path_eq (by norm_num)
      (by
        rw [show ((upperLoop e).length : ℝ) = wireLength T e from rfl]
        push_cast
        field_simp
        ring)
  show weightMap f (toLower f _) ∈ thick T _
  rw [weightMap_toLower, hp, Loop.segment_eq_back _ (by norm_num), neg_neg]
  exact surfacePoint_mem_thick_tetrahedron
    (crossingFlag (wireCrossing T e 0) (tailSign (wireCrossing T e 0).2))
    (by rw [axisPoint_upperSide (by norm_num)]; norm_num)

/-- Free generators of the lower body, with classes to the centres of the tetrahedra. -/
theorem exists_leftGenerators {g : ℕ} (hU : IsHandlebody g ↥(lowerPiece f))
    (base : ↥(lowerPiece f ∩ upperPiece f)) {τ : Fin g → T.Simplex 2} (hτ : Injective τ)
    (hc : ∀ x y, Relation.ReflTransGen (fun a b => ∃ s, s ∉ range τ ∧
      s((triangleEnds T s).1, (triangleEnds T s).2) = s(a, b)) x y)
    (hbr : ∀ s, s ∉ range τ → ¬Relation.ReflTransGen (fun a b => ∃ s', s' ∉ range τ ∧
      s' ≠ s ∧ s((triangleEnds T s').1, (triangleEnds T s').2) = s(a, b))
        (triangleEnds T s).1 (triangleEnds T s).2) :
    ∃ (freeLeft : FreeGroup (Fin g) ≃*
        FundamentalGroup ↥(lowerPiece f) (Set.inclusion inter_subset_left base))
      (toCentre : ∀ t, Quotient (base : M) (f (centrePoint T t))),
      (∀ s, s ∉ range τ →
        ∀ p : Path (f (centrePoint T (sideTet s false))) (f (centrePoint T (sideTet s true))),
          range p ⊆ cellImage f (sideTet s false).vertices ∪ cellImage f (sideTet s true).vertices →
            (toCentre (sideTet s false)).trans (mk p) = toCentre (sideTet s true)) ∧
      (∀ j, ∀ p : Path (f (centrePoint T (sideTet (τ j) false)))
          (f (centrePoint T (sideTet (τ j) true))),
        range p ⊆ cellImage f (sideTet (τ j) false).vertices ∪
          cellImage f (sideTet (τ j) true).vertices →
        FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(lowerPiece f), M))
          _ (freeLeft (FreeGroup.of j)) =
          between ((toCentre (sideTet (τ j) false)).trans (mk p))
            (toCentre (sideTet (τ j) true))) ∧
      ∀ e (R : Quotient (Set.inclusion inter_subset_left base)
          (toLower f ((upperLoop e).path (-(2 * (wireLength T e : ℝ))⁻¹)))),
        ∃ c, freeLeft.symm (between (R.trans (mk (wireLoop f e))) R) =
          c * (wireWord T τ e)⁻¹ * c⁻¹ := by
  obtain ⟨u, w, huw, -⟩ := exists_pair_le
    (lt_of_lt_of_le (by norm_num) ((mem_upperPiece_iff f).1 base.2.2))
  have : Nontrivial (Fin n) := ⟨u, w, huw⟩
  set x₀ : ↥(lowerPiece f) := Set.inclusion inter_subset_left base
  obtain ⟨Q, hQ⟩ := exists_centre_classes x₀ hc hbr
  have hsur := surjective_lift_dualLoop Q hτ hQ
  obtain ⟨eU⟩ := hU.nonempty_mulEquiv_freeGroup x₀
  have hinj : Injective (FreeGroup.lift fun j => dualLoop Q (τ j)) := fun a b h =>
    injective_of_surjective_freeGroup (eU.symm.surjective.comp hsur)
      (f := eU.symm.toMonoidHom.comp (FreeGroup.lift fun j => dualLoop Q (τ j)))
      (congrArg eU.symm h)
  let freeLeft := MulEquiv.ofBijective _ ⟨hinj, hsur⟩
  let val : C(↥(lowerPiece f), M) := ⟨Subtype.val, continuous_subtype_val⟩
  let toCentre : ∀ t, Quotient (base : M) (f (centrePoint T t)) := fun t => (Q t).map val
  -- a path through two cells is the dual path
  have key : ∀ s (p : Path (f (centrePoint T (sideTet s false)))
      (f (centrePoint T (sideTet s true)))),
      range p ⊆ cellImage f (sideTet s false).vertices ∪ cellImage f (sideTet s true).vertices →
        (toCentre (sideTet s false)).trans (mk p) =
          ((Q (sideTet s false)).trans (mk (dualPath f s))).map val := fun s p hp => by
    have hd := range_dualPath_map_subset f s
    rw [mk_eq_of_range_subset (isSimplyConnected_cellImage_union f s) hp hd]
    show ((Q _).map val).trans _ = _
    induction Q (sideTet s false) using Path.Homotopic.Quotient.ind with | mk A => ?_
    exact congrArg mk (Path.map_trans A (dualPath f s) val.continuous).symm
  refine ⟨freeLeft, toCentre, fun s hs p hp => ?_, fun j p hp => ?_, fun e R => ?_⟩
  · rw [key s p hp]
    refine congrArg (fun q => Path.Homotopic.Quotient.map q val) ?_
    have h := hQ s hs
    rw [dualLoop] at h
    rw [← FramedCover.toPath_between_trans ((Q _).trans (mk (dualPath f s))) (Q (sideTet s true)),
      h]
    exact Path.Homotopic.Quotient.refl_trans _
  · rw [key _ p hp]
    exact (congrArg (FundamentalGroup.map val x₀) (FreeGroup.lift_apply_of
      (f := fun j => dualLoop Q (τ j)) (x := j))).trans
      (map_between val ((Q _).trans (mk (dualPath f (τ j)))) (Q _))
  · obtain ⟨q, hq⟩ : ∃ q : Path (lowerCentre f (wireTail T (wireCrossing T e 0)).1)
        (toLower f ((upperLoop e).path (-(2 * (wireLength T e : ℝ))⁻¹))),
        range q ⊆ lowerNbhd f (wireTail T (wireCrossing T e 0)).1.vertices :=
      ⟨_, range_subset_iff.2 ((isSimplyConnected_lowerNbhd_tetrahedron f _).isPathConnected.joinedIn
        _ (lowerCentre_mem f _) _ (wireStart_mem f e)).somePath_mem⟩
    refine ⟨freeLeft.symm (between ((Q _).trans (mk q)) R), freeLeft.injective ?_⟩
    rw [map_mul, map_mul, map_inv, map_inv, MulEquiv.apply_symm_apply,
      MulEquiv.apply_symm_apply]
    show _ = _ * (FreeGroup.lift _ (wireWord T τ e))⁻¹ * _
    rw [← between_wireLoop Q hτ hQ e q hq, inv_between, ← FramedCover.between_trans R
      ((Q _).trans (mk q)) (mk (wireLoop f e)), between_mul, between_mul]

end Gauge.SplittingTorsion
