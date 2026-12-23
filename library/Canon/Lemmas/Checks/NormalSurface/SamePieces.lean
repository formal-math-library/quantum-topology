/-
Families of disjoint pieces of the same types in a tetrahedron.
-/
import Canon.Lemmas.Checks.NormalSurface.SameArcs
import Canon.Lemmas.NormalSurface.Gluing.PieceTypes
import Canon.Lemmas.NormalSurface.Skeleton.PieceLayout
import Canon.Lemmas.NormalSurface.Skeleton.TraceComponents

/-!
# Families of pieces of the same types

A normal surface is told, up to a normal isotopy, by the numbers of its pieces of each type.  In one
tetrahedron this says: two families of disjoint pieces with the same types are carried onto one
another, piece by piece, by a homeomorphism that preserves the faces.

## Main results

* `NormalSurface.Checks.exists_isFacePreserving_family`: the homeomorphism.
-/

open Set TetrahedralGluing

namespace NormalSurface.Checks

/-- **Two families of disjoint pieces of the same types are carried onto one another** by a
homeomorphism of the tetrahedron that preserves the faces. -/
theorem exists_isFacePreserving_family {ι : Type*} [Finite ι] {k : ι → Fin 10}
    {D D' : ι → Set (stdSimplex ℝ (Fin 4))} (hD : ∀ i, IsPieceOfType (k i) (D i))
    (hD' : ∀ i, IsPieceOfType (k i) (D' i)) (hd : Pairwise fun i j => Disjoint (D i) (D j))
    (hd' : Pairwise fun i j => Disjoint (D' i) (D' j)) :
    ∃ φ : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4), IsFacePreserving φ ∧
      ∃ σ : Equiv.Perm ι, ∀ i, φ '' D i = D' (σ i) := by
  -- the pieces numbered by their types
  let x : Unit × Fin 10 → ℕ := fun q => Nat.card {i // k i = q.2}
  let e : ι ≃ Σ j : Fin 10, Fin (x ((), j)) := (Equiv.sigmaFiberEquiv k).symm.trans
    (Equiv.sigmaCongrRight fun j => Finite.equivFin {i // k i = j})
  have he : ∀ p, k (e.symm p) = p.1 := fun p => by
    obtain ⟨i, rfl⟩ := e.surjective p
    rw [e.symm_apply_apply]
    rfl
  have hlayout : ∀ {F : ι → Set (stdSimplex ℝ (Fin 4))}, (∀ i, IsPieceOfType (k i) (F i)) →
      (Pairwise fun i j => Disjoint (F i) (F j)) → ∀ a, ∃ L,
        IsArcLayout a (fun b => arcSum x ((), a) b) L ∧
          layoutUnion (fun b => arcSum x ((), a) b) L = (⋃ i, F i) ∩ faceSet a :=
    fun {F} hF hdF a => by
      rw [← e.symm.surjective.iUnion_comp F]
      exact exists_isArcLayout_pieces (fun p => he p ▸ hF (e.symm p))
        (fun p q hpq => hdF (e.symm.injective.ne hpq)) a
  choose L hL hu using hlayout hD hd
  choose L' hL' hu' using hlayout hD' hd'
  obtain ⟨g, hg, hb, hz, hgD⟩ := exists_boundaryMap hL hL' hu hu'
  -- the boundary circles are matched
  have hcl : IsClosed simplexBoundary := by
    rw [show simplexBoundary = ⋃ a, faceSet a by ext y; simp [simplexBoundary, faceSet]]
    exact isClosed_iUnion_of_finite fun a =>
      isClosed_eq ((continuous_apply a).comp continuous_subtype_val) continuous_const
  have hcomp : ∀ {k : Fin 10} {P : Set (stdSimplex ℝ (Fin 4))}, IsPieceOfType k P →
      IsCompact (P ∩ simplexBoundary) := fun {k P} hP => by
    obtain ⟨A, B, hcut, -, -⟩ := isGoodCut_of_disc_or_octagon (isNormalDisc_or_isOctagon hP)
    exact hcut.disc.isCompact.inter_right hcl
  have hcon : ∀ {k : Fin 10} {P : Set (stdSimplex ℝ (Fin 4))}, IsPieceOfType k P →
      IsConnected (P ∩ simplexBoundary) := fun hP =>
    isConnected_inter_simplexBoundary (isNormalDisc_or_isOctagon hP)
  obtain ⟨σ, hσ⟩ := exists_equiv_image_eq (f := g) (fun i => hcomp (hD i)) (fun i => hcon (hD i))
    (fun i => hcomp (hD' i)) (fun i => hcon (hD' i))
    (fun i j hij => (hd hij).mono inter_subset_left inter_subset_left)
    (fun i j hij => (hd' hij).mono inter_subset_left inter_subset_left) hg.continuousOn
    (hb.injOn.mono (iUnion_subset fun i => inter_subset_right))
    (by rw [← iUnion_inter, ← iUnion_inter, hgD])
  obtain ⟨φ, hφ, hφD⟩ := exists_homeomorph_extend (D := D) (D' := fun i => D' (σ i)) hd
    (fun i j hij => hd' (σ.injective.ne hij)) (fun i => isNormalDisc_or_isOctagon (hD i))
    (fun i => isNormalDisc_or_isOctagon (hD' (σ i))) hg.continuousOn hb hσ
  refine ⟨φ, fun x a => ?_, σ, hφD⟩
  by_cases hx : x ∈ simplexBoundary
  · rw [hφ hx]
    exact hz x hx a
  · refine ⟨fun h0 => ?_, fun h0 => (hx ⟨a, h0⟩).elim⟩
    obtain ⟨y, hy, hyx⟩ := hb.surjOn (show φ x ∈ simplexBoundary from ⟨a, h0⟩)
    rw [← hφ hy] at hyx
    exact (hx (φ.injective hyx ▸ hy)).elim

end NormalSurface.Checks
