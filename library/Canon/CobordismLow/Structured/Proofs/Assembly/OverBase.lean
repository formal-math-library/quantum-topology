import Canon.CobordismLow.Structured.Proofs.Assembly.Cylinder
import Canon.CobordismLow.Structured.Proofs.Assembly.Over
import Canon.CobordismLow.Structured.Proofs.Frames.OrbitsOverLocal

/-!
# The comparison over two open sets, and over exhausting families

The comparison of orbits of frames and bordisms with fields of classes passes from the traces of
two open sets and their intersection to the set they cover, given excision on the bordisms, and
to the whole base from a family of sets absorbing the compact sets.

## Main results

* `CobordismLow.isLocal_overMap_cover`: gluing over two open sets.
* `CobordismLow.isLocal_frameFieldMap_of_family`: the comparison over all of the base.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord Canon Canon.Bordism

namespace CobordismLow

variable {n : ℕ} {P X : Type} [TopologicalSpace P] [TopologicalSpace X]
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P]
  {π : C(P, X)} {hπ : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) p, π (g • p) = π p}

/-- The bordisms over two traces on `T` lie in those over `T`. -/
theorem valuesOver_cover_le (U V T : Set X) :
    Local.Sub.union (valuesOver π hπ (U ∩ T)) (valuesOver π hπ (V ∩ T)) ≤ valuesOver π hπ T :=
  fun _ _ z h => h.elim (valuesOver_mono π hπ Set.inter_subset_right z)
    (valuesOver_mono π hπ Set.inter_subset_right z)

/-- **Gluing over two open sets.** The comparison is local over `T` when it is over the traces of
two open sets covering `T` and of their intersection, and the bordisms over the two traces
include locally into those over `T`. -/
theorem isLocal_overMap_cover (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin n) ℝ) π)
    {U V T : Set X} (hU : IsOpen U) (hV : IsOpen V) (hT : T ⊆ U ∪ V)
    (hUT : Local.IsLocal (overMap π hπ (U ∩ T))) (hVT : Local.IsLocal (overMap π hπ (V ∩ T)))
    (hUVT : Local.IsLocal (overMap π hπ (U ∩ V ∩ T)))
    (hex : Local.IsLocal (Local.Sub.homOfLE (valuesOver_cover_le (π := π) (hπ := hπ) U V T))) :
    Local.IsLocal (overMap π hπ T) := by
  have hle : Local.Sub.union (pointOrbitsOver (n := n) π (extSub (U ∩ T)))
      (pointOrbitsOver π (extSub (V ∩ T))) ≤ pointOrbitsOver π (extSub T) := by
    rw [← pointOrbitsOver_sup]
    exact pointOrbitsOver_mono π (extSub_cover_le U V T)
  rw [Set.inter_inter_distrib_right] at hUVT
  exact Local.Sub.isLocal_restrictMap_of_homOfLE (frameFieldMap P) hle
    (valuesOver_cover_le U V T) _ (mapsInto_frameFieldMap π hπ T)
    (isLocal_pointOrbitsOver_cover h hU hV hT hle) hex
    (isLocal_overMap_union π hπ _ _ hUT hVT hUVT)

/-- **The comparison over the whole base.** It is local when it is local over the members of a
well-founded family closed under intersections which absorbs the compact sets, and the bordisms
over the members together include locally into all bordisms. -/
theorem isLocal_frameFieldMap_of_family
    (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin n) ℝ) π) {ι : Type} [SemilatticeInf ι]
    [WellFoundedLT ι] [Nonempty ι] (W : ι → Set X) (hmono : Monotone W)
    (hinf : ∀ K K', W K ∩ W K' ⊆ W (K ⊓ K')) (hdir : Directed (· ⊆ ·) W)
    (hcompact : ∀ C : Set X, IsCompact C → ∃ K, C ⊆ W K)
    (hloc : ∀ K, Local.IsLocal (overMap π hπ (W K)))
    (hfields : Local.IsLocal (Local.Sub.iUnion fun K => valuesOver π hπ (W K)).ι) :
    Local.IsLocal (frameFieldMap (n := n) P) := by
  have hab : Local.Sub.MapsInto (frameFieldMap P)
      (Local.Sub.iUnion fun K => pointOrbitsOver π (extSub (W K)))
      (Local.Sub.iUnion fun K => valuesOver π hπ (W K)) := fun z ⟨K, hK⟩ =>
    ⟨K, mapsInto_frameFieldMap π hπ _ z hK⟩
  have hsub : ∀ {S T : Set X}, S ⊆ T → extSub S ≤ extSub T := fun hST _ _ hσ s => hST (hσ s)
  have hu := Local.Sub.isLocal_restrictMap_of_family (φ := frameFieldMap P)
    (s := fun K => pointOrbitsOver π (extSub (W K))) (t := fun K => valuesOver π hπ (W K))
    (fun _ _ hK => pointOrbitsOver_mono π (hsub (hmono hK)))
    (fun _ _ hK => valuesOver_mono π hπ (hmono hK))
    (fun K K' => by
      rw [← pointOrbitsOver_inf hπ, ← extSub_inter]
      exact pointOrbitsOver_mono π (hsub (hinf K K')))
    (fun K K' => by
      rw [← valuesOver_inter]
      exact valuesOver_mono π hπ (hinf K K'))
    (fun K => mapsInto_frameFieldMap π hπ (W K)) hloc hab
    (fun K _ _ z hz => ⟨K, hz⟩) (fun K _ _ z hz => ⟨K, hz⟩) (fun _ hz => hz) fun _ hz => hz
  exact Local.IsLocal.of_square (u := (Local.Sub.iUnion fun K =>
    pointOrbitsOver π (extSub (W K))).ι) (v := (Local.Sub.iUnion fun K =>
    valuesOver π hπ (W K)).ι) rfl (isLocal_pointOrbitsOver_exhaust h W hdir hcompact) hfields hu

end CobordismLow
