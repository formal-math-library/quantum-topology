import Canon.Lemmas.FareySet.IsotopyInvariance
import Canon.Lemmas.FareySet.LiftUnique

/-!
# Lifts to the universal cover and the cusps at their ends

In the universal cover of an ideal triangulation on a Farey set, a lifted map runs into exactly
one cusp along every end of its domain which has a basis of connected sets and along which the
map below leaves every compact set of the surface. Maps from simply connected spaces lift, and
two lifts of a connected map differ by a deck transformation.

## Main results

* `FareySet.IdealTriangulation.existsUnique_tendsto_cusp`: the cusp at an end of a lift.
* `FareySet.IdealTriangulation.exists_lift`, `exists_smul_eq_lift`: lifts exist and differ by
  deck transformations.
* `FareySet.IdealTriangulation.exists_lift_edgeArc`: the lift of a side of a face into the two
  cusps of a corner above it.
-/

open Filter Topology Set

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {ι : Type*} {E : Type*} [TopologicalSpace E] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E} {A : Type*} [TopologicalSpace A]

/-- A continuous lift runs into exactly one cusp along an end with a basis of connected sets
along which its projection leaves every compact set. -/
theorem existsUnique_tendsto_cusp (T : IdealTriangulation G p cusp ι) {l : Filter A} [l.NeBot]
    (hl : ∀ s ∈ l, ∃ t ∈ l, t ⊆ s ∧ IsPreconnected t) {L : A → E} (hL : Continuous L)
    (hco : Tendsto (fun x => p (L x)) l (cocompact S)) : ∃! c, Tendsto L l (cusp c) := by
  obtain ⟨c, hc⟩ := T.exists_le_cusp (map L l) inferInstance (tendsto_map'_iff.mpr hco)
    fun s hs => by
      obtain ⟨t, ht, hts, htc⟩ := hl _ hs
      exact ⟨L '' t, image_mem_map ht, image_subset_iff.mpr hts, htc.image L hL.continuousOn⟩
  have hc : Tendsto L l (cusp c) := hc
  refine ⟨c, hc, fun d hd => ?_⟩
  by_contra hne
  exact hc.not_tendsto (T.disjoint_cusp c d (Ne.symm hne)) hd

omit [TopologicalSpace A] in
/-- Two cusps at one end of one map are equal. -/
theorem eq_of_tendsto_cusp (T : IdealTriangulation G p cusp ι) {l : Filter A} [l.NeBot]
    {L : A → E} {c d : C} (hc : Tendsto L l (cusp c)) (hd : Tendsto L l (cusp d)) : c = d := by
  by_contra hne
  exact hc.not_tendsto (T.disjoint_cusp c d hne) hd

omit [TopologicalSpace A] in
/-- A translated lift runs into the translated cusp. -/
theorem tendsto_smul_cusp (T : IdealTriangulation G p cusp ι) {l : Filter A} {L : A → E} {c : C}
    (g : G) (hc : Tendsto L l (cusp c)) : Tendsto (fun x => g • L x) l (cusp (g • c)) := by
  rw [← T.map_smul_cusp]
  exact tendsto_map.comp hc

/-- A map of a simply connected, locally path connected space to the surface lifts. -/
theorem exists_lift (T : IdealTriangulation G p cusp ι) [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] {f : A → S} (hf : Continuous f) :
    ∃ L : A → E, Continuous L ∧ ∀ a, p (L a) = f a := by
  obtain ⟨a₀⟩ : Nonempty A := PathConnectedSpace.nonempty
  obtain ⟨e₀, he⟩ := T.isQuotientCoveringMap.surjective (f a₀)
  obtain ⟨L, ⟨-, hL⟩, -⟩ := T.isQuotientCoveringMap.isCoveringMap.existsUnique_continuousMap_lifts
    ⟨f, hf⟩ a₀ e₀ he
  exact ⟨L, L.continuous, congrFun hL⟩

/-- Two lifts of one map of a connected space differ by a deck transformation. -/
theorem exists_smul_eq_lift (T : IdealTriangulation G p cusp ι) [ConnectedSpace A] {L L' : A → E}
    (hL : Continuous L) (hL' : Continuous L') (h : ∀ a, p (L a) = p (L' a)) :
    ∃ g : G, ∀ a, g • L a = L' a := by
  obtain ⟨a₀⟩ := ‹ConnectedSpace A›.toNonempty
  obtain ⟨g, hg⟩ := T.isQuotientCoveringMap.apply_eq_iff_mem_orbit.mp (h a₀).symm
  have := T.isQuotientCoveringMap.toContinuousConstSMul
  exact ⟨g, congrFun (T.isQuotientCoveringMap.isCoveringMap.eq_of_comp_eq (hL.const_smul g) hL'
    (funext fun a => by simp [T.isQuotientCoveringMap.map_smul, h a]) a₀ hg)⟩

/-- **The lift of a side into the cusps of a corner.** A side of a face of the triangulation
under a lifted one has a lift into the first two cusps of each corner above it. -/
theorem exists_lift_edgeArc (T : IdealTriangulation G p cusp ι) {n : ℕ}
    {T₀ : Surface.IdealTriangulation S (Fin n) ι} {π : C × C × C → Fin n × Fin 3}
    (hL : HasFaceLifts p cusp T.label T₀ π) {v x y : C} (hc : IsCorner T.label v x y) :
    ∃ L : Ioo (0 : ℝ) 1 → E, Continuous L ∧
      (∀ t, p (L t) = edgeArc T₀ (π (v, x, y)).1 (π (v, x, y)).2 t) ∧
      Tendsto L (comap Subtype.val (𝓝 0)) (cusp v) ∧
      Tendsto L (comap Subtype.val (𝓝 1)) (cusp x) := by
  obtain ⟨L, hL, hp, hv, hx, -⟩ := hL v x y hc
  exact ⟨fun t => L (sideArc _ t), hL.comp (continuous_sideArc _), fun t => hp _,
    hv.comp (tendsto_sideArc_zero _), hx.comp (tendsto_sideArc_one _)⟩

end IdealTriangulation

end FareySet
