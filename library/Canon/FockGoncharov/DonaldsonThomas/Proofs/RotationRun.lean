import Canon.FockGoncharov.DonaldsonThomas.Proofs.TriangulationRun
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.Invariance
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.RotationCuspFlag
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.MarkedLift
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.RotationChain

/-!
# The rotation of the special points as a run of mutations

Lift a triangulation without self-folded faces to a Farey set.  The rotation image of a framed
local system has at each cusp the flag of the system at the next cusp along the boundary, so its
coordinates are those of the system at the triangulation with the cusps renamed, to which
exchanges through triangulations without self-folded faces lead.

## Main statements

* `GarsideBaxter.DonaldsonThomas.isSystemRun_rotation_of_renamed`: from the rotated triangulation
  back to the triangulation, the rotation is a relabelling.
* `GarsideBaxter.DonaldsonThomas.isSystemRun_rotation`: the rotation is a run.
-/

open Cluster FockGoncharov Surface FareySet FareySet.IdealTriangulation

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

universe u

variable {m : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] {P : Finset M}
  {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
  {p : X → ↥((P : Set M)ᶜ)} {C : Type*} [CircularOrder C] {G : Type*} [Group G] [MulAction G C]
  [MulAction G X] {cusp : C → Filter X} {ι : Type*} {n : ℕ}
  {T U : FareySet.IdealTriangulation G p cusp ι}
  {μ μ' : Surface.IdealTriangulation ↥((P : Set M)ᶜ) (Fin n) ι}
  {π π' : C × C × C → Fin n × Fin 3}

/-- **The rotation between the triangulation and the rotated one is a relabelling.** -/
theorem isSystemRun_rotation_of_renamed (hπ : IsCornerMap G T.label μ.side π)
    (hL : HasFaceLifts p cusp T.label μ π) {φ : C ≃ C}
    (hfol : ∀ v x, IsFollower v x → φ v = x) (hfix : ∀ v, φ v ≠ v → IsFollower v (φ v))
    (hord : ∀ a b c : C, sbtw (φ a) (φ b) (φ c) ↔ sbtw a b c)
    (hU : ∀ s, U.label (Sym2.map φ s) = T.label s)
    (hUπ : IsCornerMap G U.label μ.side fun t => π (φ.symm t.1, φ.symm t.2.1, φ.symm t.2.2))
    {σ : Equiv.Perm ι} (hπ' : IsCornerMap G (U.reindex σ).label μ'.side π')
    (hL' : HasFaceLifts p cusp (U.reindex σ).label μ' π') :
    IsSystemRun μ' μ fun _ _ (L L' : FramedLocalSystem _ m P) => IsRotationImage μ L L' := by
  have := T.isFareyAction
  have hp : Continuous p := T.isQuotientCoveringMap.isCoveringMap.continuous
  have := locallyPathConnectedSpace_cover T μ
  set label := (U.reindex σ).label with hlabel
  have hcor : ∀ v x y, IsCorner label v x y ↔ IsCorner U.label v x y := fun v x y =>
    isCorner_map_iff σ.symm v x y
  obtain ⟨e, hπ''⟩ := exists_sideIso_of_cornerMaps σ.symm hUπ hπ'
  -- a corner at `T` and the renamed corner at the rotated triangulation
  have hren : ∀ v a b, IsCorner T.label v a b → IsCorner label (φ v) (φ a) (φ b) ∧
      π' (φ v, φ a, φ b) = (e.face (π (v, a, b)).1, (π (v, a, b)).2 + e.turn (π (v, a, b)).1) := by
    intro v a b h
    have hlab : ∀ a b, U.label s(φ a, φ b) = T.label s(a, b) := fun a b => by
      rw [← hU s(a, b), Sym2.map_mk]
    have h' : IsCorner label (φ v) (φ a) (φ b) := (hcor _ _ _).2
      ⟨(hord v a b).2 h.1, hlab v a ▸ h.2.1, hlab a b ▸ h.2.2.1, hlab b v ▸ h.2.2.2⟩
    refine ⟨h', ?_⟩
    simpa using hπ'' _ _ _ ((hcor _ _ _).1 h')
  refine ⟨[], e.innerVertexEquiv, e.isSeedRun trivial, 1,
    one_ne_zero, fun K _ _ y _ _ L hy =>
      ⟨exists_isRotationImage μ L, fun L' hR => ?_⟩⟩
  change HasInnerCoordinates μ L' (y ∘ e.innerVertexEquiv)
  obtain ⟨z₀, -⟩ := (T.cusp_neBot T.exists_three.choose).nonempty_of_mem Filter.univ_mem
  obtain ⟨Φ, hΦ⟩ := exists_cuspFlags T μ L hp z₀
  have hΦ' : ∀ c, IsCuspFlag L' hp (cusp c) z₀ (Φ (φ c)) := fun c =>
    (isCuspFlag_iff_of_isRotationImage hp hπ hL hfol hfix hR c z₀ _).2 (hΦ (φ c))
  have hadj : ∀ q q', μ.IsMate q q' → ∃ v a b c, IsCorner T.label v a b ∧
      IsCorner T.label a v c ∧ π (v, a, b) = q ∧ π (a, v, c) = q' := fun q q' hq =>
    exists_adjacent_corners hπ T.label_smul T.exists_smul_eq T.not_crosses
      T.isFareyAction.btw_smul hq
  have hadj' : ∀ q q', μ'.IsMate q q' → ∃ v a b c, IsCorner label v a b ∧
      IsCorner label a v c ∧ π' (v, a, b) = q ∧ π' (a, v, c) = q' := fun q q' hq =>
    exists_adjacent_corners hπ' (U.reindex σ).label_smul (U.reindex σ).exists_smul_eq
      (U.reindex σ).not_crosses T.isFareyAction.btw_smul hq
  obtain ⟨hv, he⟩ := (hasInnerCoordinates_iff_cuspFlags T hπ' hL' hadj' hΦ y).1 hy
  refine (hasInnerCoordinates_iff_cuspFlags T hπ hL hadj hΦ' _).2
    ⟨fun v a b h => ?_, fun v a b c h h' t ht htm => ?_⟩
  · obtain ⟨hc, hπc⟩ := hren v a b h
    refine ⟨(hv _ _ _ hc).1, fun w => ?_⟩
    obtain ⟨w', hw'⟩ : ∃ w' : TripleIndex m, ∀ i,
        w.1 i = w'.1 (i + e.turn (π (v, a, b)).1) := by
      refine ⟨⟨fun j => w.1 (j - e.turn (π (v, a, b)).1), ?_⟩, fun i => by simp⟩
      have hw := Finset.mem_filter.1 w.2
      refine Finset.mem_filter.2 ⟨Finset.Nat.mem_antidiagonalTuple.2 ?_, fun i => hw.2 _⟩
      exact (Equiv.sum_comp (Equiv.subRight _) w.1).trans
        (Finset.Nat.mem_antidiagonalTuple.1 hw.1)
    have hval := faceValues_comp_sideIso e (y ∘ e.innerVertexEquiv) (π (v, a, b)).1 w' w hw'
    simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at hval
    have hface := (hv _ _ _ hc).2 w'
    rw [hπc, hval] at hface
    refine hface.trans ?_
    congr 1
    funext i
    rw [add_right_comm, ← hw']
  · obtain ⟨hc, hπc⟩ := hren v a b h
    obtain ⟨hc', -⟩ := hren a v c h'
    have hedge := he _ _ _ _ hc hc' t ht htm
    rw [hπc] at hedge
    obtain ⟨q', hq'⟩ : ∃ q', μ.IsMate (π (v, a, b)) q' :=
      ⟨_, (sideQuad_eq_smul T hΦ' (exists_centreFlags μ L').choose_spec hπ hL h h').1⟩
    have hval := sideValues_comp_sideIso e (y ∘ e.innerVertexEquiv) (f := (π (v, a, b)).1)
      (k := (π (v, a, b)).2) ⟨q', hq'⟩ ht htm
    simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at hval
    exact hval.symm.trans hedge

omit [CompactSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M] in
/-- **The rotation is a run** in every triangulation without self-folded faces. -/
theorem isSystemRun_rotation {g b : ℕ} (hM : Surface.IsOfType M g b 0) (hm : 2 ≤ m)
    {F E : Type*}
    [Fintype F] (T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E)
    (hT : ∀ f, Function.Injective (T.side f)) :
    IsSystemRun T T fun _ _ (L L' : FramedLocalSystem _ m P) => IsRotationImage T L L' := by
  have := hM.compactSpace
  have := hM.t2Space
  obtain ⟨_⟩ := nonempty_chartedSpace_of_isOfType hM
  let e := (Fintype.equivFin F).symm
  let μ := renamedFaces T e
  have hμ : ∀ f, Function.Injective (μ.side f) := fun f => hT (e f)
  obtain ⟨G, C, _, _, _, X, _, _, _, p, cusp, T₀, π, hπ, hL⟩ := exists_markedLift hM μ
  have := T₀.finite_index
  obtain ⟨φ, hφ, hord, hfol, hfix⟩ := exists_boundaryRotation T₀
  obtain ⟨U, σ, μ', π', hU, hUπ, hc, hπ', hL'⟩ :=
    exists_chain_renamed T₀ hπ hL hμ (MulEquiv.refl G) φ (fun g c => hφ g c) hord
  refine ((isTrackedRun_renamedFaces T e).isSystemRun.conj
    ((isTrackedRun_of_reflTransGen hM hm hμ hc).1.isSystemRun.comp
    (isSystemRun_rotation_of_renamed hπ hL hfol hfix hord hU hUπ hπ' hL'))
    (isTrackedRun_of_renamedFaces T e).isSystemRun).congr fun K _ _ _ L _ L' => ?_
  simp [SystemRel.comp, SystemRel.id, isRotationImage_renamedFaces]

end GarsideBaxter.DonaldsonThomas
