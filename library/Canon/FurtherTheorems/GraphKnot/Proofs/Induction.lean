/-
Slopes of knots whose complements are cut into Seifert fibred pieces.
-/
import Canon.FurtherTheorems.GraphKnot.Proofs.Companion
import Canon.FurtherTheorems.GraphKnot.Proofs.Compression
import Canon.FurtherTheorems.GraphKnot.Proofs.SeifertKnot
import Canon.FurtherTheorems.GraphKnot.Proofs.Side
import Canon.FurtherTheorems.GraphKnot.Proofs.Summands

/-!
# Slopes of knots with a torus cut

The complement of a knot of the 3-sphere is cut along tori into Seifert fibred pieces.  If the piece
next to the knot is the whole complement, then the knot is a torus knot.  If it is bounded by one
torus, then the knot is a cable of the core of a solid torus, and if it is bounded by several, then
the knot is a connected sum.  In both cases fewer tori cut the complements of the new knots, so that
the slopes are under control by induction.

## Main results

* `FurtherTheorems.GraphKnot.IsTorusCut.hasIntegralJonesSlopes`
-/

noncomputable section

open Set Topology Metric Function
open Canon Canon.SphereThree
open Manifold3 (SeifertFibration)
open scoped Manifold

namespace FurtherTheorems.GraphKnot

/-- **Slopes of knots with a torus cut.** -/
theorem IsTorusCut.hasIntegralJonesSlopes {ι : Type} [Finite ι]
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {e : ι → Torus × ℝ → SphereThree} (h : IsTorusCut K.carrierᶜ e) : HasIntegralJonesSlopes K := by
  induction hn : Nat.card ι using Nat.strong_induction_on generalizing ι K with
  | _ n ih =>
  -- knots whose complement is an open set with a smaller cut
  have ih' {J : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {O : Set SphereThree}
      (hO : IsOpen O) (φ : ↥J.carrierᶜ ≃ₜ O)
      (H : ∃ (ι' : Set ι) (e' : ι' → Torus × ℝ → SphereThree), ι' ≠ univ ∧ IsTorusCut O e') :
      HasIntegralJonesSlopes J := by
    obtain ⟨ι', e', hι', he'⟩ := H
    obtain ⟨i, hi⟩ := (ne_univ_iff_exists_notMem ι').1 hι'
    exact ih _ (hn ▸ Finite.card_subtype_lt hi)
      (he'.of_homeomorph hO J.isClosed_carrier.isOpen_compl φ.symm) rfl
  obtain ⟨f, hf, hK⟩ := exists_tube_carrier K
  obtain ⟨R, U, c, V, hR, hS, hc⟩ := h.exists_isRoot hf hK
  rcases subsingleton_or_nontrivial R with hs | hs
  · rcases isEmpty_or_nonempty R with hR0 | ⟨⟨i⟩⟩
    · -- the piece is the complement
      have hU : U = univ := by rw [← hR.compl_iUnion_side, iUnion_of_empty, compl_empty]
      have hUK : U \ K.carrier = K.carrierᶜ := by rw [hU, compl_eq_univ_sdiff]
      exact hasIntegralJonesSlopes_of_nonempty_seifertFibration (hUK ▸ hS.nonempty_seifertFibration)
    · -- the knot is a curve in a solid torus
      obtain ⟨T, hT, hTU, a, b, u, v, hab, ha, hKT⟩ :=
        hR.exists_tube i hS.nonempty_seifertFibration hf hK
      refine hasIntegralJonesSlopes_of_tube hT hab ha u v hKT fun J ⟨φ⟩ => ?_
      have hU : U = (V i)ᶜ := by
        rw [← hR.compl_iUnion_side]
        exact congrArg compl ((iUnion_subset fun k => by rw [Subsingleton.elim k i]).antisymm
          (subset_iUnion V i))
      have hVU : interior (V i) = (closure U)ᶜ := by rw [hU, closure_compl, compl_compl]
      have hVK : interior (V i) \ K.carrier = (closure U)ᶜ := by
        rw [hVU]
        exact sdiff_eq_left.2 (disjoint_compl_left_iff_subset.2 (hR.subset.trans subset_closure))
      obtain ⟨Φ, -⟩ := exists_homeomorph_compl_zero hT
      have hcore : (range fun z => T (z, 0)) = T '' {p | p.2 = 0} := by
        refine Subset.antisymm (range_subset_iff.2 fun z => ⟨(z, 0), rfl, rfl⟩) ?_
        rintro _ ⟨⟨z, w⟩, h0, rfl⟩
        exact ⟨z, congrArg (fun w => T (z, w)) (Eq.symm h0)⟩
      refine ih' isClosed_closure.isOpen_compl ((φ.trans (Homeomorph.setCongr
        (congrArg compl hcore))).trans (Φ.trans (Homeomorph.setCongr (congrArg compl hTU)))) ?_
      rw [← hVK]
      have hlev (k : R) (y : Torus) : e k (y, 0) ∉ interior (V i) := by
        rw [hVU, ← hc]
        exact fun h' => h' ((hR.mem_closure_iff k _).2 le_rfl)
      refine hR.exists_isTorusCut h K.isClosed_carrier hS hc isOpen_interior
        (fun k => Or.inl (by rw [Subsingleton.elim k i])) (fun k => Or.inr (hlev k))
        ⟨i, hlev i⟩ fun ⟨x, hx, hxV⟩ => ?_
      rw [hVU] at hxV
      exact (hxV (subset_closure hx.1)).elim
  · -- the knot is a connected sum
    obtain ⟨j, s, hj, hjK, hz⟩ := hR.exists_isRefilled_ring hS.nonempty_seifertFibration hf hK
    choose z hz1 hz using hz
    obtain ⟨Ψ, hΨ⟩ := hj.exists_homeomorph hR
    have hkeys : (⋃ i, range fun w => s i (w, 0))ᶜ = {y | secondCoord y ∉ range z} := by
      ext y
      simp only [hz, mem_compl_iff, mem_iUnion, mem_range, not_exists, mem_ofPred_eq]
      exact forall_congr' fun i => not_congr eq_comm
    have hzi : Injective z := fun i k hik => by
      by_contra h'
      have hd := hj.disjoint h'
      have h1 : s i (1, 0) ∈ range fun w => s k (w, 0) := by
        rw [hz, ← hik, ← hz]
        exact ⟨1, rfl⟩
      obtain ⟨w, hw⟩ := h1
      exact disjoint_left.1 hd ⟨_, rfl⟩ ⟨_, hw⟩
    let Ψ' : ↥(⋃ i, V i)ᶜ ≃ₜ {y : SphereThree // secondCoord y ∉ range z} :=
      (Homeomorph.setCongr hR.compl_iUnion_side).trans (Ψ.trans (Homeomorph.setCongr hkeys))
    have hUV (i : R) : Disjoint U (V i) := by
      rw [← hR.compl_iUnion_side]
      exact disjoint_compl_left_iff_subset.2 (subset_iUnion V i)
    have hV (i : R) (y : Torus) : e i (y, 0) ∈ V i := hc i y ▸ (hR.mem_side_iff i _).2 le_rfl
    refine hasIntegralJonesSlopes_of_ring_and_keys K hR.isClosed_side
      (fun i => (hR.isConnected_side i).isPreconnected)
      (fun i => carrier_eq K ▸ (hUV i).mono_left hR.subset) (finite_range z)
      (forall_mem_range.2 hz1) ?_ Ψ' (fun x => ?_) fun B hB hVB ⟨k, hk⟩ hBc hBS K' ⟨φ⟩ => ?_
    · obtain ⟨i, k, hik⟩ := exists_pair_ne R
      exact ⟨z i, ⟨i, rfl⟩, z k, ⟨k, rfl⟩, hzi.ne hik⟩
    · obtain ⟨y, hy⟩ : ∃ y : U, y = Homeomorph.setCongr hR.compl_iUnion_side x := ⟨_, rfl⟩
      have hyx : (y : SphereThree) = x := congrArg Subtype.val hy
      have hΨ' : (Ψ' x : SphereThree) = Ψ y := by rw [hy]; rfl
      rw [hΨ', ← hyx, ← carrier_eq]
      constructor
      · intro h0
        obtain ⟨w, hw, hwy⟩ := hjK.ge h0
        have h1 := (hΨ ⟨w, hR.subset hw⟩ hw).trans hwy
        exact mem_of_eq_of_mem (congrArg Subtype.val (Ψ.injective (Subtype.ext h1))).symm hw
      · intro h0
        exact hjK.subset ⟨_, h0, (hΨ y h0).symm⟩
    · refine ih' (hB.sdiff K.isClosed_carrier) (φ.trans (Homeomorph.setCongr (by rw [carrier_eq])))
        (hR.exists_isTorusCut h K.isClosed_carrier hS hc hB
          (fun i => (hVB i).imp interior_subset.trans fun h' => h'.mono_left interior_subset)
          (fun i => (hVB i).imp (fun h' y => h' (hV i y)) fun h' y => disjoint_left.1 h' (hV i y))
          ⟨k, fun y => disjoint_left.1 hk (hV k y)⟩ fun _ => ?_)
      have hUB : (U \ K.carrier) ∩ B = B \ (range (K 0) ∪ ⋃ i, V i) := by
        rw [← carrier_eq, ← hR.compl_iUnion_side]
        ext x
        simp only [mem_inter_iff, mem_sdiff, mem_compl_iff, mem_union]
        tauto
      rw [hUB]
      exact ⟨hBc, hBS⟩

end FurtherTheorems.GraphKnot
