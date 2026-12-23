/-
Every ideal triangulation of a connected surface has a lift to a Farey set.
-/
import Canon.Lemmas.FareySet.Development.Lift
import Canon.Lemmas.FareySet.IsotopyInvariance
import Canon.Lemmas.FareySet.LiftWitness

/-!
# The Farey set of a triangulated surface

A connected surface with an ideal triangulation `T₀` has a Farey set: the cusps of the unfolding
of the table of the sides of `T₀` (`FareySet.Development.exists_isLabelling_isCornerMap`), with
the universal cover glued from the lifted faces
(`FareySet.IdealTriangulation.exists_universalCover_of_corner_map`).  So `T₀` is the triangulation
under an ideal triangulation on a Farey set.

## Main results

* `FareySet.IdealTriangulation.reflTransGen_faceLinked_of_connectedSpace`: the dual graph of a
  triangulated connected space is connected.
* `FareySet.IdealTriangulation.exists_lift_of_surface`: the lift of an ideal triangulation.
-/

open Filter Topology

namespace FareySet

namespace IdealTriangulation

universe u

variable {S : Type u} [TopologicalSpace S] {n : ℕ} {ι : Type*}

/-- The dual graph of an ideal triangulation of a connected space is connected. -/
theorem reflTransGen_faceLinked_of_connectedSpace [ConnectedSpace S]
    (T₀ : Surface.IdealTriangulation S (Fin n) ι) (f g : Fin n) :
    Relation.ReflTransGen (Surface.FaceLinked T₀.side) f g := by
  obtain ⟨s, hs⟩ := T₀.faceSet_nonempty f
  obtain ⟨t, ht⟩ := T₀.faceSet_nonempty g
  exact T₀.reflTransGen_faceLinked_of_inter_connectedComponent hs
    ⟨t, ht, by simp [PreconnectedSpace.connectedComponent_eq_univ]⟩

/-- **Every ideal triangulation of a connected surface has a lift to a Farey set.**  There are a
group acting on a cyclically ordered set of cusps, a universal cover with a filter for every
cusp, and an ideal triangulation on this Farey set which lies over `T₀`, the faces of `T₀`
lifting into the cusps of the corners above them. -/
theorem exists_lift_of_surface [ConnectedSpace S] (T₀ : Surface.IdealTriangulation S (Fin n) ι) :
    ∃ (G C : Type) (_ : Group G) (_ : CircularOrder C) (_ : MulAction G C) (E : Type)
      (_ : TopologicalSpace E) (_ : MulAction G E) (_ : SimplyConnectedSpace E) (p : E → S)
      (cusp : C → Filter E) (T : IdealTriangulation G p cusp ι)
      (π : C × C × C → Fin n × Fin 3),
      IsCornerMap G T.label T₀.side π ∧ HasFaceLifts p cusp T.label T₀ π := by
  obtain ⟨s⟩ := ‹ConnectedSpace S›.toNonempty
  obtain ⟨f₀, x, -⟩ := Surface.IdealRealization.exists_rep (T₀.toHomeomorph.symm s)
  obtain ⟨G, C, _, _, _, hF, label, π, hl, hπ⟩ :=
    Development.exists_isLabelling_isCornerMap T₀.side T₀.side_le_two f₀
      (reflTransGen_faceLinked_of_connectedSpace T₀ f₀)
  obtain ⟨E, _, _, _, p, cusp, hp, hne, hdis, hsmul, htend, hend, hconn, hdisc, hlift⟩ :=
    exists_universalCover_of_corner_map hl.label_smul hl.exists_smul_eq
      hl.label_eq_none_of_isDiag hl.not_crosses hl.finite_crosses hl.exists_crosses
      hl.exists_three T₀ π hπ.label_eq hπ.rotate hπ.surj hπ.eq_iff
  exact ⟨G, C, inferInstance, inferInstance, inferInstance, E, inferInstance, inferInstance,
    inferInstance, p, cusp,
    { disjoint_cusp := hdis
      cusp_neBot := hne
      tendsto_cusp := htend
      exists_isPreconnected_cusp := hconn
      map_smul_cusp := hsmul
      exists_le_cusp := fun F hF ht hc => hend F hF hc ht
      isQuotientCoveringMap := hp
      exists_disc := hdisc
      eq_one_of_smul_eq := hF.eq_one_of_smul_eq
      eq_one_of_pow_eq_one := hF.eq_one_of_pow_eq_one
      btw_smul := hF.btw_smul
      label := label
      label_smul := hl.label_smul
      exists_smul_eq := hl.exists_smul_eq
      exists_label_eq := fun i => by
        obtain ⟨f, k, hfk⟩ := T₀.side_surjective i
        obtain ⟨v, x, y, hc, hπc⟩ := hπ.surj (f, k)
        exact ⟨s(v, x), by rw [hπ.label_eq v x y hc, hπc, hfk]⟩
      label_eq_none_of_isDiag := hl.label_eq_none_of_isDiag
      not_crosses := hl.not_crosses
      finite_crosses := hl.finite_crosses
      exists_crosses := hl.exists_crosses
      exists_three := hl.exists_three
      exists_surface := ⟨n, T₀, π, hπ.label_eq, hπ.rotate, hπ.surj, hπ.eq_iff, hlift⟩ },
    π, hπ, hlift⟩

end IdealTriangulation

end FareySet
