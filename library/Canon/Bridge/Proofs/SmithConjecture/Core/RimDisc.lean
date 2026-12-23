/-
Generation by the rim of a piecewise-linear disc.
-/
import Canon.Bridge.Proofs.SmithConjecture.Core.RimRetraction

/-!
# Generation by the rim of any compressing disc

Near the rim of a piecewise-linear disc the boundary of a polyhedral 3-manifold slides along
segments onto the rim. So the disc may be replaced by a parallel one which is a piece of a zero
level, and every loop of the new rim moves to the old one along segments in the boundary.

## Main results

* `SmithConjecture.exists_rim_nhds`: the sliding.
* `SmithConjecture.toFun_eq_one_of_disc`: generation by the rim.
-/

open Set Topology Geometry
open scoped unitInterval

universe v

namespace SmithConjecture

open Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K M : SimplicialComplex ℝ E} {j : (Fin 2 → ℝ) → E}

/-- The boundary near the rim of a disc slides onto the rim along segments in the boundary. -/
theorem exists_rim_nhds (hM : M.faces.Finite) (hMm : IsPLManifoldSet 3 M.space) {R₀ : Set E}
    (hj : IsPLDiscIn M.space R₀ j) :
    ∃ (U : Set E) (π : E → E), IsOpen U ∧ j '' plSphere 1 ⊆ U ∧
      ContinuousOn π (plBoundary 3 M.space ∩ U) ∧
      ∀ x ∈ plBoundary 3 M.space ∩ U, π x ∈ j '' plSphere 1 ∧
        segment ℝ (π x) x ⊆ plBoundary 3 M.space := by
  classical
  obtain ⟨K', hK', hsub', T, -, hTK, -, -, hrim⟩ := exists_full_disc_of_isPLDiscIn hM hj
  set R := j '' plSphere 1
  obtain ⟨L, hL, hsub, -, hfull⟩ := exists_subdivision hK' ∅
    (S := (↑(TriangleSurface.boundary T) : Set (Finset E))) (Finset.finite_toSet _)
  have hR : ∀ s ∈ L.faces, ((s : Set E) ⊆ R ∨ (openFace s ∩ R).Nonempty) →
      convexHull ℝ (s : Set E) ⊆ R := fun s hs hsR ↦ by
    have hu : ⋃ e ∈ (↑(TriangleSurface.boundary T) : Set (Finset E)),
        convexHull ℝ (e : Set E) = R := hrim
    exact hu ▸ hfull _ subset_rfl s hs (hu.symm ▸ hsR)
  have hLs : L.space = M.space := hsub.space_eq.trans hsub'.space_eq
  have hB : IsCellUnion L (plBoundary 3 M.space) := by
    have := isCellUnion_plBoundary hL (hLs.symm ▸ hMm)
    rwa [hLs] at this
  have hRB : R ⊆ plBoundary 3 M.space := fun x hx ↦ (hj.inter_plBoundary.superset hx).2
  set c := vertexMap L (offPartValue R) with hc
  have hcc : ContinuousOn c M.space := hLs ▸ (isPiecewiseAffineOn_vertexMap hL _).1
  have hMc : IsCompact M.space :=
    hM.isCompact_biUnion fun s _ ↦ s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hcl : IsClosed {x | x ∈ M.space ∧ 1 / 2 ≤ c x} :=
    hcc.preimage_isClosed_of_isClosed hMc.isClosed isClosed_Ici
  have hface : ∀ x ∈ M.space, c x < 1 / 2 → ∃ s ∈ L.faces, x ∈ openFace s ∧
      towardPart L R x ∈ openFace (s.filter (· ∈ R)) ∧
      convexHull ℝ ((s.filter (· ∈ R) : Finset E) : Set E) ⊆ R := by
    intro x hx hlt
    obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace L (hLs.symm ▸ hx)
    obtain ⟨hne, -, -, hπ⟩ := vertexMap_offPartValue_spec (B := R) hs hxs
    exact ⟨s, hs, hxs, hπ (hne.1 hlt), hR _ (L.down_closed hs (Finset.filter_subset _ _)
      (hne.1 hlt)) (.inl fun v hv ↦ (Finset.mem_filter.1 hv).2)⟩
  refine ⟨{x | x ∈ M.space ∧ 1 / 2 ≤ c x}ᶜ, towardPart L R, hcl.isOpen_compl,
    fun x hx h' ↦ ?_, ?_, fun x hx ↦ ?_⟩
  · have hxL : x ∈ L.space := hLs.symm ▸ h'.1
    obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace L hxL
    have hsR := hR s hs (.inr ⟨x, hxs, hx⟩)
    have hval : c x = -(1 / 2) := (vertexMap_offPartValue_spec (B := R) hs hxs).2.1.2
      fun v hv ↦ hsR (subset_convexHull ℝ _ hv)
    linarith [h'.2]
  · have hsub : plBoundary 3 M.space ∩ {x | x ∈ M.space ∧ 1 / 2 ≤ c x}ᶜ ⊆ L.space :=
      fun x hx ↦ hLs.symm ▸ hx.1.1
    refine (((isPiecewiseAffineOn_vertexMap hL _).1.mono hsub).inv₀ fun x hx ↦ ?_).smul
      ((isPiecewiseAffineOn_vertexMap hL _).1.mono hsub)
    obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace L (hsub hx)
    have hlt : c x < 1 / 2 := not_le.1 fun h' ↦ hx.2 ⟨hx.1.1, h'⟩
    obtain ⟨v, hv⟩ := (vertexMap_offPartValue_spec hs hxs).1.1 hlt
    obtain ⟨hvs, hvR⟩ := Finset.mem_filter.1 hv
    obtain ⟨w, hw, hw₁, rfl⟩ := hxs
    rw [vertexMap_eq_sum hs (openFace_subset_convexHull s ⟨w, hw, hw₁, rfl⟩)]
    have hb : ∀ a ∈ s, bary L a (∑ y ∈ s, w y • y) = w a := fun a ha ↦ by
      rw [bary_eq_of_pos hs hw hw₁, if_pos ha]
    refine (Finset.sum_pos' (fun a ha ↦ ?_) ⟨v, hvs, ?_⟩).ne'
    · rw [hb a ha]
      split_ifs <;> simp [(hw a ha).le]
    · rw [hb v hvs, if_pos hvR, smul_eq_mul, mul_one]
      exact hw v hvs
  · obtain ⟨s, hs, hxs, hπ, hsR⟩ := hface x hx.1.1 (not_le.1 fun h' ↦ hx.2 ⟨hx.1.1, h'⟩)
    have hmem := openFace_subset_convexHull _ hπ
    refine ⟨hsR hmem, ?_⟩
    exact ((convex_convexHull ℝ _).segment_subset
      (convexHull_mono (Finset.coe_subset.2 (Finset.filter_subset _ _)) hmem)
      (openFace_subset_convexHull s hxs)).trans (hB.convexHull_subset s hs ⟨x, hxs, hx.1⟩)

/-- **Generation by the rim of a disc.** A piece of a simply connected closed polyhedral
3-manifold has connected boundary of Euler characteristic zero and a disc with essential rim. A
path transport on the outside of the piece which is trivial on the loops of the rim is trivial on
all loops. -/
theorem toFun_eq_one_of_disc
    (hKm : IsPLManifoldSet 3 K.space) (hKb : plBoundary 3 K.space = ∅)
    [SimplyConnectedSpace K.space] (hM : M.faces.Finite) (hMm : IsPLManifoldSet 3 M.space)
    (hMK : M.space ⊆ K.space)
    (hMo : ∃ O, IsOpen O ∧ M.space \ plBoundary 3 M.space = O ∩ K.space)
    (hout : IsPathConnected (K.space \ (M.space \ plBoundary 3 M.space)))
    (hBn : _root_.IsConnected (plBoundary 3 M.space))
    (hχ : HasPLEulerChar (plBoundary 3 M.space) 0)
    (hj : IsPLDiscIn M.space (plBoundary 3 M.space) j)
    (hess : IsEssential (plBoundary 3 M.space) (ContinuousMap.id _) (j '' plSphere 1))
    {G : Type v} [Group G]
    (τ : PathTransport ↥(K.space \ (M.space \ plBoundary 3 M.space)) G)
    (hτ : ∀ (a : ↥(K.space \ (M.space \ plBoundary 3 M.space))) (p : Path a a),
      (∀ t, (p t : E) ∈ j '' plSphere 1) → τ.toFun p = 1)
    (a : ↥(K.space \ (M.space \ plBoundary 3 M.space))) (p : Path a a) : τ.toFun p = 1 := by
  classical
  obtain ⟨U, π, hU, hRU, hπc, hπ⟩ := exists_rim_nhds hM hMm hj
  let ρ : C(↥(plBoundary 3 M.space ∩ U), ↥(plBoundary 3 M.space)) :=
    ⟨inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩
  have hj₀ : IsPLDiscIn M.space (plBoundary 3 M.space ∩ U) j :=
    ⟨hj.isPiecewiseAffineOn, hj.injOn, hj.mapsTo, hj.inter_plBoundary,
      subset_inter hj.rim_subset hRU⟩
  have hess₀ : IsEssential (plBoundary 3 M.space ∩ U) ρ (j '' plSphere 1) :=
    ⟨hj₀.rim_subset, hess.2⟩
  obtain ⟨M', h, j', hM', hsub, hne, hj', ⟨hrim', hnull'⟩, hD⟩ :=
    exists_disc_eq_zero_set hM hMm ⟨U, hU, rfl⟩ ρ hj₀ hess₀
  have hess' : IsEssential (plBoundary 3 M.space) (ContinuousMap.id _) (j' '' plSphere 1) :=
    ⟨hrim'.trans inter_subset_left, hnull'⟩
  -- the loops of the new rim move to the old one
  have hτ' : ∀ (b : ↥(K.space \ (M.space \ plBoundary 3 M.space))) (q : Path b b),
      (∀ t, (q t : E) ∈ j' '' plSphere 1) → τ.toFun q = 1 := by
    intro b q hq
    let S := {y : ↥(K.space \ (M.space \ plBoundary 3 M.space)) //
      (y : E) ∈ plBoundary 3 M.space ∩ U}
    have hseg : ∀ (z : I × S), AffineMap.lineMap ((z.2.1 : E)) (π (z.2.1 : E)) (z.1 : ℝ) ∈
        K.space \ (M.space \ plBoundary 3 M.space) := fun z ↦ by
      have hmem := (hπ _ z.2.2).2 (segment_symm ℝ ((z.2.1 : E)) (π (z.2.1 : E)) ▸
        (segment_eq_image_lineMap ℝ (z.2.1 : E) (π (z.2.1 : E))).symm ▸ mem_image_of_mem _ z.1.2)
      exact ⟨hMK hmem.1, fun h' ↦ h'.2 hmem⟩
    have hπS : Continuous fun y : S ↦ π (y.1 : E) :=
      hπc.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) fun y ↦ y.2
    let f₀ : C(S, ↥(K.space \ (M.space \ plBoundary 3 M.space))) :=
      ⟨Subtype.val, continuous_subtype_val⟩
    have hπout : ∀ y : S, π (y.1 : E) ∈ K.space \ (M.space \ plBoundary 3 M.space) := fun y ↦ by
      have := hseg (1, y)
      simpa using this
    let f₁ : C(S, ↥(K.space \ (M.space \ plBoundary 3 M.space))) :=
      ⟨fun y ↦ ⟨π (y.1 : E), hπout y⟩, hπS.subtype_mk hπout⟩
    let H : f₀.Homotopy f₁ :=
      { toFun := fun z ↦ ⟨AffineMap.lineMap ((z.2.1 : E)) (π (z.2.1 : E)) (z.1 : ℝ), hseg z⟩
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          simp only [AffineMap.lineMap_apply_module]
          have hs : Continuous fun z : I × S ↦ (z.1 : ℝ) :=
            continuous_subtype_val.comp continuous_fst
          exact ((continuous_const.sub hs).smul (continuous_subtype_val.comp
            (continuous_subtype_val.comp continuous_snd))).add
              (hs.smul (hπS.comp continuous_snd))
        map_zero_left := fun y ↦ Subtype.ext (by simp [f₀])
        map_one_left := fun y ↦ Subtype.ext (by simp [f₁]) }
    have hqS : ∀ t, (q t : E) ∈ plBoundary 3 M.space ∩ U := fun t ↦ hrim' (hq t)
    let q' : Path (⟨b, by simpa using hqS 0⟩ : S) ⟨b, by simpa using hqS 0⟩ :=
      ⟨⟨fun t ↦ ⟨q t, hqS t⟩, q.continuous.subtype_mk _⟩, Subtype.ext q.source,
        Subtype.ext q.target⟩
    have h1 : τ.toFun (q'.map f₁.continuous) = 1 := hτ _ _ fun t ↦ (hπ _ (hqS t)).1
    have h2 := τ.map_homotopic (Path.Homotopic.map_trans_evalAt H q')
    rw [τ.map_trans, τ.map_trans, h1, mul_one] at h2
    have h3 : τ.toFun (q'.map f₀.continuous) = 1 := mul_eq_right.1 h2
    rw [← h3]
    exact τ.map_homotopic (Path.Homotopic.refl _)
  revert p a τ
  rw [← hsub.space_eq] at hMm hMK hMo hout hBn hχ hj' hess' hD ⊢
  intro τ _ a p hτ'
  exact toFun_eq_one_of_rim hKm hKb hM' hMm hMK hMo hout hBn hχ (fun _ _ v _ ↦ hne v)
    ⟨hj'.isPiecewiseAffineOn, hj'.injOn, hj'.mapsTo, hj'.inter_plBoundary,
      hj'.rim_subset.trans inter_subset_left⟩ hess' hD τ hτ' a p

end SmithConjecture
