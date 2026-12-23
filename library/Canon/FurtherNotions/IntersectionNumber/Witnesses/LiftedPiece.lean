/-
Wall intersection numbers of classes carried by a lifted piece of the base.
-/
import Canon.Knot.Solvable.Statements.IntersectionNumber.Witnesses.NumberPiece
import Canon.FurtherNotions.IntersectionNumber.Witnesses.WallForm

/-!
# Wall intersection numbers in a lifted piece

Let an open piece of the base lift to a regular covering.  The Wall intersection number of two
classes of the piece is their intersection number, as a multiple of the neutral element.

## Main results

* `FurtherNotions.Wall.isIntersectionNumber_piece`
-/

open AlgebraicTopology CategoryTheory Set TopManifold Topology

noncomputable section

namespace FurtherNotions.Wall

variable {T E X : Type} [TopologicalSpace T] [TopologicalSpace E] [TopologicalSpace X] {k : ℕ}
  {oT : Orientation (k + k) T} {o : Orientation (k + k) E} {p : C(E, X)} {e₀ : E}
  {N : Subgroup (FundamentalGroup.Concat X (p e₀))} [N.Normal]

/-- **A lifted piece.**  Let `s` be an open embedding in the cover of a manifold `T` that the
covering map embeds in the base.  Two classes of `T` with the intersection number `m` have the Wall
intersection number `m` in the cover. -/
theorem isIntersectionNumber_piece [T2Space E] [PathConnectedSpace E] (hp : IsNormalCovering p)
    (hps : Function.Surjective p)
    (ho : ∃ o' : Orientation (k + k) X, ∀ e, ∃ U ∈ 𝓝 e, o.PreservesOn o' p U)
    (hN : (FundamentalGroup.Concat.map p rfl).range = N) (hT : IsTopologicalManifold (k + k) T)
    (hk : 0 < k) {s : C(T, E)} (hs : IsOpenEmbedding s) (hi : Function.Injective (p ∘ s))
    (hoT : oT.PreservesOn o s univ) {x y : H k T} {m : ℤ}
    (h : MixedLemmas.IsIntersectionNumber oT x y m) :
    IsIntersectionNumber o p N (push s x) (push s y) (.single 1 m) := by
  classical
  have : NeZero (k + k) := ⟨by omega⟩
  obtain ⟨φ, hφ⟩ := exists_deckMulEquiv hp hN
  refine (isIntersectionNumber_iff hp hps ho hN hφ).2 fun τ => ?_
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with hτ
  · obtain rfl : τ = 1 := φ.injective (hτ.symm.trans (map_one φ).symm)
    exact (push_id (push s y)).symm ▸ h.map_isOpenEmbedding hs hoT
  · obtain ⟨y', rfl⟩ := (MixedLemmas.bijective_homologyMap_manifoldInterior hT k).2 y
    let i : C(↥(manifoldInterior (k + k) T), T) := ⟨Subtype.val, continuous_subtype_val⟩
    have h1 : push (τ.1 : C(E, E)) (push s (push i y')) =
        push ((τ.1 : C(E, E)).comp (s.comp i)) y' := by rw [push_push, push_push]
    refine h1 ▸ h.zero_of_disjoint hs hoT _ (fun u => ?_) ?_ y'
    · exact (mem_manifoldInterior_iff_of_isOpenEmbedding (τ.1.isOpenEmbedding.comp hs) u.1).2 u.2
    · rintro u ⟨v, hv : s v = τ.1 (s u.1)⟩
      obtain rfl : v = u.1 := hi ((congrArg p hv).trans (congrFun τ.2 _))
      exact hτ ((map_one φ).symm.trans (congrArg φ (Subtype.ext (Homeomorph.ext (congrFun
        (hp.isCoveringMap.eq_of_comp_eq continuous_id τ.1.continuous τ.2.symm (s u.1) hv))))))

end FurtherNotions.Wall
