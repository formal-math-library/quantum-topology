/-
The complement of a manifold piece cut along a disc in a simply connected polyhedron.
-/
import Canon.Bridge.Proofs.SmithConjecture.Core.BoundarySphere
import Canon.Lemmas.Covering.Separation
import Canon.Other.Proofs.Lemmas.Manifold.PL.CollarLevel
import Canon.Other.Proofs.Lemmas.Manifold.PL.CutAlongDisc
import Canon.Other.Proofs.Lemmas.Manifold.PL.TopologicalChart

/-!
# Cutting a piece of a simply connected polyhedron along a disc

A piece of a simply connected closed polyhedral 3-manifold has a connected boundary surface of
Euler characteristic zero and contains a properly embedded disc with essential rim, given as a
piece of a zero level. When a band at the disc is taken out, the new boundary surfaces have
positive Euler characteristic; each separates, so it bounds and is a sphere. Hence the rest of
the polyhedron, the outside of the piece with the closed band, is simply connected.

## Main results

* `SmithConjecture.exists_simplyConnectedSpace_outside`: the outside with the band.
-/

open Set Topology Geometry
open scoped Manifold unitInterval

namespace SmithConjecture

open Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A closed polyhedral 3-manifold is locally path-connected. -/
theorem locallyPathConnectedSpace_space [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E}
    (hX : IsPLManifoldSet 3 K.space) (hbd : plBoundary 3 K.space = ∅) :
    LocallyPathConnectedSpace K.space := by
  have hchart : ∀ y : K.space, ∃ c : OpenPartialHomeomorph K.space (EuclideanSpace ℝ (Fin 3)),
      y ∈ c.source := fun y ↦
    (manifoldInterior_space_eq_univ hX hbd).superset (mem_univ y)
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) K.space :=
    { atlas := univ
      chartAt := fun y ↦ (hchart y).choose
      mem_chart_source := fun y ↦ (hchart y).choose_spec
      chart_mem_atlas := fun _ ↦ mem_univ _ }
  exact ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) K.space

/-- In a simply connected space, a function with values in `±1` which changes only across `C`,
by its crossing of the frontier of `W`, is constant along paths off `C`. -/
theorem exists_crossing_potential {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    {C W N : Set X} (hC : IsClosed C) (hW : IsClosed W) (hN : IsOpen N) (hCN : C ⊆ N)
    (hNW : ∀ x ∈ N, x ∈ W → x ∉ C → x ∈ interior W) [DecidablePred (· ∈ W)] :
    ∃ f : X → ℤˣ, (∀ {a b : X} (p : Path a b), (∀ t, p t ∉ C) → f a = f b) ∧
      ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ N) →
        f a * f b = (if a ∈ W then 1 else -1) * (if b ∈ W then 1 else -1) := by
  let s : X → ℤˣ := fun x ↦ if x ∈ W then 1 else -1
  obtain ⟨Ψ, hΨ, hΨC, hΨN⟩ := Separation.exists_isCocycleOn_of_isClosed hC hN hCN s
    fun {a b} p hpN hpC ↦ by
      have hclopen : IsClopen {t | p t ∈ W} := by
        refine ⟨hW.preimage p.continuous, ?_⟩
        rw [show {t | p t ∈ W} = p ⁻¹' interior W from Set.ext fun t ↦
          ⟨fun h ↦ hNW _ (hpN t) h (hpC t), fun h ↦ interior_subset (s := W) h⟩]
        exact isOpen_interior.preimage p.continuous
      have hab : a ∈ W ↔ b ∈ W := by
        rcases isClopen_iff.1 hclopen with h | h
        · exact iff_of_false (fun ha ↦ h.subset (show p 0 ∈ W by rwa [p.source]) |>.elim)
            fun hb ↦ h.subset (show p 1 ∈ W by rwa [p.target]) |>.elim
        · refine iff_of_true ?_ ?_
          · simpa using h.superset (mem_univ (0 : I))
          · simpa using h.superset (mem_univ (1 : I))
      simp only [s, hab]
  obtain ⟨w, hw⟩ := hΨ.exists_potential_of_loops fun {a} q _ ↦ by
    have h1 := hΨ.map_eq (ContinuousMap.id X) (fun z ↦ mem_univ z) q (Path.refl _)
    rw [VanKampen.congr_of_forall_eq Ψ (q.map (ContinuousMap.id X).continuous) q fun _ ↦ rfl] at h1
    rw [h1]
    exact hΨ.of_forall_eq_const (mem_univ _) _ fun _ ↦ rfl
  refine ⟨w, fun p hp ↦ inv_mul_eq_one.1 ((hw p fun _ ↦ mem_univ _).symm.trans (hΨC p hp)),
    fun p hp ↦ ?_⟩
  have h := (hw p fun _ ↦ mem_univ _).symm.trans (hΨN p hp)
  rwa [Int.units_inv_eq_self, Int.units_inv_eq_self] at h

variable [FiniteDimensional ℝ E] {K M : SimplicialComplex ℝ E} {h : E → ℝ} {η : ℝ}
  {j : (Fin 2 → ℝ) → E}

/-- **The outside with the band.** A piece `M` of a simply connected closed polyhedral 3-manifold
has connected boundary of Euler characteristic zero and a disc with essential rim which is a
piece of the zero level of `h`. For some width the outside of the piece with the closed band at
the disc is simply connected. -/
theorem exists_simplyConnectedSpace_outside
    (hKm : IsPLManifoldSet 3 K.space) (hKb : plBoundary 3 K.space = ∅)
    [SimplyConnectedSpace K.space] (hM : M.faces.Finite) (hMm : IsPLManifoldSet 3 M.space)
    (hMK : M.space ⊆ K.space)
    (hMo : ∃ O, IsOpen O ∧ M.space \ plBoundary 3 M.space = O ∩ K.space)
    (hout : IsPathConnected (K.space \ (M.space \ plBoundary 3 M.space)))
    (hBn : _root_.IsConnected (plBoundary 3 M.space))
    (hχ : HasPLEulerChar (plBoundary 3 M.space) 0)
    (hη : 0 < η) (hP : ∀ s ∈ M.faces, ∀ v ∈ s, η ≤ |h v|)
    (hj : IsPLDiscIn M.space (plBoundary 3 M.space) j)
    (hess : IsEssential (plBoundary 3 M.space) (ContinuousMap.id _) (j '' plSphere 1))
    (hD : ∃ U, IsOpen U ∧ j '' plBall 2 = U ∩ {y | y ∈ M.space ∧ vertexMap M h y = 0}) :
    ∃ r, 0 < r ∧ r < η ∧ SimplyConnectedSpace ↥(K.space \ (M.space \ (plBoundary 3 M.space ∪
      {x | x ∈ levelBand M h η (j '' plBall 2) ∧ |vertexMap M h x| ≤ r}))) := by
  classical
  set B₀ := plBoundary 3 M.space with hB₀
  set D := j '' plBall 2 with hDdef
  have hDc : IsCompact D := (isCompact_plBall 2).image_of_continuousOn hj.isPiecewiseAffineOn.1
  have hB₀c : IsCompact B₀ := (isCellUnion_plBoundary hM hMm).isCompact hM
  obtain ⟨r, hr, hrη, L, hL, hsub, hlev, hQ, hW, hWm, hWb⟩ :=
    exists_band_complement hM hMm hη hP hDc hD
  refine ⟨r, hr, hrη, ?_⟩
  set band := levelBand M h η D
  set k := vertexMap M h
  set Q := {x | x ∈ band ∧ |k x| ≤ r}
  set W₁ := M.space \ {x | x ∈ band ∧ |k x| < r} with hW₁def
  set Sb := W₁ ∩ (B₀ ∪ Q) with hSbdef
  have hcut := eulerChar_lt_of_cut hM hMm hP subset_rfl hB₀c
    ⟨univ, isOpen_univ, (univ_inter _).symm⟩ hBn hχ hj hess hD hr hrη hL hsub hlev hQ hW hWm hWb
  obtain ⟨K₁, hK₁, hK₁s, hK₁f⟩ := exists_subcomplex_space hL hW.subset hW.convexHull_subset
  have hB₀L : IsCellUnion L B₀ := (isCellUnion_plBoundary hM hMm).of_isSubdivision hsub
  have hSbcell : IsCellUnion L Sb := hW.inter (hB₀L.union hQ)
  -- the boundary of the cut piece
  have hSb : plBoundary 3 K₁.space = Sb := by
    rw [hK₁s, hWb]
    ext x
    constructor
    · rintro (⟨hx, hxr⟩ | ⟨hx, hxn⟩)
      · exact ⟨⟨hx.1, fun h' ↦ h'.2.ne hxr⟩, .inr ⟨hx, hxr.le⟩⟩
      · exact ⟨⟨hx.1, hxn⟩, .inl hx⟩
    · rintro ⟨hxW, hx | hx⟩
      · exact .inr ⟨hx, hxW.2⟩
      · exact .inl ⟨hx.1, hx.2.antisymm (not_lt.1 fun h' ↦ hxW.2 ⟨hx.1, h'⟩)⟩
  have hinner : W₁ \ Sb = M.space \ (B₀ ∪ Q) := by
    ext x
    exact ⟨fun hx ↦ ⟨hx.1.1, fun h' ↦ hx.2 ⟨hx.1, h'⟩⟩,
      fun hx ↦ ⟨⟨hx.1, fun h' ↦ hx.2 (.inr ⟨h'.1, h'.2.le⟩)⟩, fun h' ↦ hx.2 h'.2⟩⟩
  have hW₁c : IsClosed W₁ := (hW.isCompact hL).isClosed
  have hSbc : IsClosed Sb := (hSbcell.isCompact hL).isClosed
  have hQc : IsClosed Q := (hQ.isCompact hL).isClosed
  obtain ⟨O, hO, hMO⟩ := hMo
  have hinK : W₁ \ Sb = (O ∩ Qᶜ) ∩ K.space := by
    rw [hinner]
    ext x
    constructor
    · intro hx
      have h' := hMO.subset ⟨hx.1, fun h' ↦ hx.2 (.inl h')⟩
      exact ⟨⟨h'.1, fun h' ↦ hx.2 (.inr h')⟩, h'.2⟩
    · rintro ⟨⟨hxO, hxQ⟩, hxK⟩
      obtain ⟨hxM, hxB⟩ := hMO.superset ⟨hxO, hxK⟩
      exact ⟨hxM, fun h' ↦ h'.elim hxB hxQ⟩
  -- each new boundary component is a sphere
  have hsphere : ∀ b ∈ Sb, SimplyConnectedSpace (connectedComponentIn Sb b) := by
    intro b hb
    obtain ⟨⟨U₁, hU₁, hCU⟩, χ, hCχ, hpos⟩ := hcut b hb
    set C := connectedComponentIn Sb b with hCdef
    have hCS : C ⊆ Sb := connectedComponentIn_subset _ _
    have hCL : IsCellUnion L C := hSbcell.connectedComponentIn b
    have hCc : IsClosed C := (hCL.isCompact hL).isClosed
    have hCn : _root_.IsConnected C := isConnected_connectedComponentIn_iff.2 hb
    -- a potential for the crossings of this component
    let Xs : Type _ := ↥K.space
    have hlpc : LocallyPathConnectedSpace Xs := locallyPathConnectedSpace_space hKm hKb
    let C' : Set Xs := Subtype.val ⁻¹' C
    let W' : Set Xs := Subtype.val ⁻¹' W₁
    have hSC : IsClosed (Sb \ C) := by
      rw [show Sb \ C = Sb \ U₁ from Set.ext fun y ↦ and_congr_right fun hy ↦
        not_congr ⟨fun h' ↦ (hCU.subset h').1, fun h' ↦ hCU.superset ⟨h', hy⟩⟩]
      exact hSbc.sdiff hU₁
    let N' : Set Xs := (Subtype.val ⁻¹' (Sb \ C))ᶜ
    have hN' : IsOpen N' := (hSC.preimage continuous_subtype_val).isOpen_compl
    have hCN : C' ⊆ N' := fun x hx h' ↦ h'.2 hx
    obtain ⟨f, hfC, hfN⟩ := exists_crossing_potential (hCc.preimage continuous_subtype_val)
      (hW₁c.preimage continuous_subtype_val) hN' hCN fun x hxN hxW hxC ↦ by
        have hx : (x : E) ∈ W₁ \ Sb := ⟨hxW, fun h' ↦ hxN ⟨h', hxC⟩⟩
        refine mem_interior.2 ⟨Subtype.val ⁻¹' (O ∩ Qᶜ), fun y hy ↦ (hinK.superset ⟨hy, y.2⟩).1,
          (hO.inter hQc.isOpen_compl).preimage continuous_subtype_val, (hinK.subset hx).1⟩
    -- on the cut piece it is locally constant
    have hWK : W₁ ⊆ K.space := sdiff_subset.trans hMK
    let F : W₁ → ℤˣ := fun x ↦ f ⟨x, hWK x.2⟩
    have hF : IsLocallyConstant F := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun x ↦ ?_
      set x' : Xs := ⟨x, hWK x.2⟩
      have hnh : ∃ G ∈ 𝓝 x', ∀ y ∈ G, (y : E) ∈ W₁ → f y = f x' := by
        by_cases hx : x' ∈ C'
        · obtain ⟨G, ⟨hG, hGc⟩, hGN⟩ :=
            (LocallyPathConnectedSpace.path_connected_basis x').mem_iff.1
              (hN'.mem_nhds (hCN hx))
          refine ⟨G, hG, fun y hy hyW ↦ ?_⟩
          obtain ⟨p, hp⟩ := hGc.joinedIn x' (mem_of_mem_nhds hG) y hy
          have := hfN p fun t ↦ hGN (hp t)
          rw [if_pos (show x' ∈ W' from x.2), if_pos (show y ∈ W' from hyW), one_mul] at this
          rw [← Int.units_inv_eq_self (f x'), eq_inv_iff_mul_eq_one, mul_comm]
          exact this
        · obtain ⟨G, ⟨hG, hGc⟩, hGN⟩ :=
            (LocallyPathConnectedSpace.path_connected_basis x').mem_iff.1
              ((hCc.preimage continuous_subtype_val).isOpen_compl.mem_nhds hx)
          refine ⟨G, hG, fun y hy _ ↦ ?_⟩
          obtain ⟨p, hp⟩ := hGc.joinedIn x' (mem_of_mem_nhds hG) y hy
          exact (hfC p fun t ↦ hGN (hp t)).symm
      obtain ⟨G, hG, hGf⟩ := hnh
      have hc : Continuous fun y : W₁ ↦ (⟨y, hWK y.2⟩ : Xs) :=
        continuous_subtype_val.subtype_mk _
      filter_upwards [hc.continuousAt.preimage_mem_nhds hG] with y hy using hGf _ hy y.2
    -- the level through the band joins the two rims and crosses the component at one end
    obtain ⟨y₀, hy₀D⟩ : D.Nonempty := ⟨j 0, mem_image_of_mem j (by simp [plBall])⟩
    obtain ⟨U, hU, hDU⟩ := hD
    obtain ⟨hy₀M, hy₀0⟩ := (hDU.subset hy₀D).2
    let γ : ℝ → E := fun t ↦ levelFlow M h y₀ t
    have hy₀η : |k y₀| < η := by rw [show k y₀ = 0 from hy₀0, abs_zero]; exact hη
    have hγ : ∀ t, |t| < η → γ t ∈ band ∧ k (γ t) = t := fun t ht ↦
      ⟨levelFlow_mem_levelBand hP hy₀D hy₀M hy₀0 ht, (levelFlow_spec hP hy₀M hy₀η ht).2.1⟩
    have hγout : ∀ t, |t| < r → γ t ∉ W₁ := fun t ht hW' ↦
      hW'.2 ⟨(hγ t (ht.trans hrη)).1, by rw [(hγ t (ht.trans hrη)).2]; exact ht⟩
    have hγend : ∀ t, |t| = r → γ t ∈ Sb := fun t ht ↦ by
      obtain ⟨h1, h2⟩ := hγ t (ht ▸ hrη)
      exact ⟨⟨h1.1, fun h' ↦ h'.2.ne (by rw [h2]; exact ht)⟩, .inr ⟨h1, by rw [h2]; exact ht.le⟩⟩
    have hγK : ∀ t, |t| < η → γ t ∈ K.space := fun t ht ↦ hMK (hγ t ht).1.1
    have hγc : ContinuousOn γ (Ioo (-η) η) := (continuousOn_levelFlow hP hM).comp
      (continuousOn_const.prodMk continuousOn_id) fun t _ ↦ ⟨⟨hy₀M, hy₀η⟩, trivial⟩
    -- every component holds an end of that level
    have hends : ∀ b' ∈ Sb, connectedComponentIn Sb b' = connectedComponentIn Sb (γ r) ∨
        connectedComponentIn Sb b' = connectedComponentIn Sb (γ (-r)) := by
      intro b' hb'
      by_contra! hne
      set C₁ := connectedComponentIn Sb b'
      have hlevC : ∀ t, |t| = r → ∀ x ∈ C₁, x ∈ band → k x = t →
          connectedComponentIn Sb b' = connectedComponentIn Sb (γ t) := by
        intro t ht x hx hxb hxt
        have htη : |t| < η := ht ▸ hrη
        have hconn : IsPreconnected ((fun y ↦ levelFlow M h y t) '' D) :=
          (((convex_plBall 2).isPreconnected.image j hj.isPiecewiseAffineOn.1)).image _
            ((continuousOn_levelFlow hP hM).comp (continuousOn_id.prodMk continuousOn_const)
              fun y hy ↦ ⟨⟨(hDU.subset hy).2.1, by
                show |vertexMap M h y| < η
                rw [show vertexMap M h y = 0 from (hDU.subset hy).2.2, abs_zero]; exact hη⟩,
                trivial⟩)
        have hsubS : (fun y ↦ levelFlow M h y t) '' D ⊆ Sb := by
          rintro _ ⟨y, hy, rfl⟩
          obtain ⟨hyM, hy0⟩ := (hDU.subset hy).2
          have hb1 := levelFlow_mem_levelBand hP hy hyM hy0 htη
          have hk1 := (levelFlow_spec hP hyM
            (by rw [show vertexMap M h y = 0 from hy0, abs_zero]; exact hη) htη).2.1
          exact ⟨⟨hb1.1, fun h' ↦ h'.2.ne ((congrArg abs hk1).trans ht)⟩, .inr ⟨hb1,
            ((congrArg abs hk1).trans ht).le⟩⟩
        have hxim : x ∈ (fun y ↦ levelFlow M h y t) '' D := by
          refine ⟨levelFlow M h x 0, hxb.2.2, ?_⟩
          show levelFlow M h (levelFlow M h x 0) t = x
          rw [levelFlow_levelFlow hP hxb.1 hxb.2.1 (by rwa [abs_zero]), ← hxt]
          exact levelFlow_self
        rw [show connectedComponentIn Sb b' = connectedComponentIn Sb x from
          connectedComponentIn_eq hx]
        exact connectedComponentIn_eq
          (hconn.subset_connectedComponentIn hxim hsubS ⟨y₀, hy₀D, rfl⟩)
      have hC₁S : C₁ ⊆ Sb := connectedComponentIn_subset _ _
      have hC₁Q : ∀ x ∈ C₁, x ∉ Q := by
        intro x hx hxQ
        have habs : |k x| = r := hxQ.2.antisymm (not_lt.1 fun h' ↦ (hC₁S hx).1.2 ⟨hxQ.1, h'⟩)
        rcases eq_or_eq_neg_of_abs_eq habs with h' | h'
        · exact hne.1 (hlevC r (abs_of_pos hr) x hx hxQ.1 h')
        · exact hne.2 (hlevC (-r) (by rw [abs_neg, abs_of_pos hr]) x hx hxQ.1 h')
      obtain ⟨⟨V, hV, hC₁V⟩, -⟩ := hcut b' hb'
      have hRQ : j '' plSphere 1 ⊆ B₀ ∩ Q := by
        intro y hy
        have hyD : y ∈ D := image_mono (plSphere_subset_plBall 1) hy
        obtain ⟨hyM, hy0⟩ := (hDU.subset hyD).2
        have hy0' : k y = 0 := hy0
        refine ⟨hj.rim_subset hy, ⟨⟨hyM, ?_, ?_⟩, by rw [hy0', abs_zero]; exact hr.le⟩⟩
        · rw [show vertexMap M h y = 0 from hy0, abs_zero]; exact hη
        · rwa [← hy0, levelFlow_self]
      obtain ⟨z, hzR⟩ : (j '' plSphere 1).Nonempty :=
        ⟨j ![1, 0], mem_image_of_mem j ⟨fun i ↦ by fin_cases i <;> simp, 0, by simp⟩⟩
      have hbC := mem_connectedComponentIn hb'
      obtain ⟨w, hwB, ⟨hwV, hwQ⟩, hwC⟩ := hBn.isPreconnected (V ∩ Qᶜ) C₁ᶜ
        (hV.inter hQc.isOpen_compl)
        ((hSbcell.connectedComponentIn b').isCompact hL).isClosed.isOpen_compl
        (fun w _ ↦ (em (w ∈ C₁)).imp (fun h' ↦ ⟨(hC₁V.subset h').1, hC₁Q w h'⟩) id)
        ⟨b', (hC₁S hbC).2.resolve_right (hC₁Q b' hbC), (hC₁V.subset hbC).1, hC₁Q b' hbC⟩
        ⟨z, (hRQ hzR).1, fun h' ↦ hC₁Q z h' (hRQ hzR).2⟩
      exact hwC (hC₁V.superset ⟨hwV, ⟨hwB.1, fun h' ↦ hwQ ⟨h'.1, h'.2.le⟩⟩, .inl hwB⟩)
    -- the signs at the two ends
    let e : ∀ t, |t| ≤ r → Xs := fun t ht ↦ ⟨γ t, hγK t (ht.trans_lt hrη)⟩
    have h0r : |(0 : ℝ)| ≤ r := by rw [abs_zero]; exact hr.le
    have hseg : ∀ t : ℝ, ∀ ht : |t| ≤ r, ∃ p : Path (e 0 h0r) (e t ht),
        ∀ s, ((p s : Xs) : E) = γ ((s : ℝ) * t) := by
      intro t ht
      have hb' : ∀ s : I, |(s : ℝ) * t| < η := fun s ↦ by
        rw [abs_mul, abs_of_nonneg s.2.1]
        exact ((mul_le_of_le_one_left (abs_nonneg t) s.2.2).trans ht).trans_lt hrη
      refine ⟨⟨⟨fun s ↦ ⟨γ ((s : ℝ) * t), hγK _ (hb' s)⟩, (hγc.comp_continuous (by fun_prop)
        fun s ↦ abs_lt.1 (hb' s)).subtype_mk _⟩, Subtype.ext (by simp [e]),
        Subtype.ext (by simp [e])⟩, fun s ↦ rfl⟩
    have hin : ∀ t, |t| ≤ r → γ t ∈ Sb → |t| = r := fun t ht h' ↦
      ht.antisymm (not_lt.1 fun h'' ↦ hγout t h'' h'.1)
    have hsign : ∀ t : ℝ, ∀ ht : |t| ≤ r, |t| = r →
        f (e t ht) = (if γ t ∈ C then -1 else 1) * f (e 0 h0r) := by
      intro t ht htr
      obtain ⟨p, hp⟩ := hseg t ht
      have hmid : ∀ s : I, ((p s : Xs) : E) ∈ Sb → (s : ℝ) = 1 := fun s hs ↦ by
        rw [hp] at hs
        have h' : |(s : ℝ) * t| = r := hin _ (by
          rw [abs_mul, abs_of_nonneg s.2.1]
          exact (mul_le_of_le_one_left (abs_nonneg t) s.2.2).trans ht) hs
        rw [abs_mul, abs_of_nonneg s.2.1, htr] at h'
        exact (mul_eq_right₀ hr.ne').1 h'
      split_ifs with htC
      · have hN : ∀ s, p s ∈ N' := fun s h' ↦ by
          have h1 := hmid s h'.1
          exact h'.2 (by rw [hp, h1, one_mul]; exact htC)
        have := hfN p hN
        rw [if_neg (show e 0 h0r ∉ W' from hγout 0 (by rwa [abs_zero])),
          if_pos (show e t ht ∈ W' from (hγend t htr).1), mul_one] at this
        rw [← mul_right_inj (f (e 0 h0r)), this, mul_left_comm, Int.units_mul_self, mul_one]
      · rw [one_mul]
        refine (hfC p fun s (h' : ((p s : Xs) : E) ∈ C) ↦ htC ?_).symm
        have h1 := hmid s (hCS h')
        rwa [hp, h1, one_mul] at h'
    -- the piece on its side
    set A := {x | ∃ hx : x ∈ W₁, F ⟨x, hx⟩ = F ⟨b, hb.1⟩} with hAdef
    obtain ⟨UA, hUA, hAeq⟩ : ∃ UA, IsOpen UA ∧ A = UA ∩ K₁.space := by
      obtain ⟨UA, hUA, he⟩ := isOpen_induced_iff.1 (hF {F ⟨b, hb.1⟩})
      refine ⟨UA, hUA, Set.ext fun x ↦ ?_⟩
      rw [hK₁s]
      constructor
      · rintro ⟨hx, hfx⟩
        exact ⟨(Set.ext_iff.1 he ⟨x, hx⟩).2 hfx, hx⟩
      · rintro ⟨hxU, hx⟩
        exact ⟨hx, (Set.ext_iff.1 he ⟨x, hx⟩).1 hxU⟩
    have hAc : IsClosed A := by
      obtain ⟨T, hT, he⟩ := isClosed_induced_iff.1 (hF.isClosed_fiber (F ⟨b, hb.1⟩))
      have hAT : A = T ∩ W₁ := by
        ext x
        constructor
        · rintro ⟨hx, hfx⟩
          exact ⟨(Set.ext_iff.1 he ⟨x, hx⟩).2 hfx, hx⟩
        · rintro ⟨hxT, hx⟩
          exact ⟨hx, (Set.ext_iff.1 he ⟨x, hx⟩).1 hxT⟩
      rw [hAT]
      exact hT.inter hW₁c
    have hK₁cell : IsCellUnion K₁ K₁.space :=
      ⟨subset_rfl, fun s hs _ ↦ K₁.convexHull_subset_space hs⟩
    have hAcell := hK₁cell.of_clopen (hAeq.subset.trans inter_subset_right) hAc ⟨UA, hUA, hAeq⟩
    have hconst : ∀ x (hx : x ∈ C), F ⟨x, (hCS hx).1⟩ = F ⟨b, hb.1⟩ := fun x hx ↦ by
      have hpre : IsPreconnected (Subtype.val ⁻¹' C : Set W₁) := by
        rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
          inter_eq_right.2 (hCS.trans inter_subset_left)]
        exact hCn.isPreconnected
      exact hF.apply_eq_of_isPreconnected hpre hx (mem_connectedComponentIn hb)
    have hAC : A ∩ plBoundary 3 K₁.space = C := by
      refine subset_antisymm ?_ fun x hx ↦
        ⟨⟨(hCS hx).1, hconst x hx⟩, hSb.symm ▸ hCS hx⟩
      rintro x ⟨⟨hxW, hfx⟩, hxb⟩
      rw [hSb] at hxb
      by_contra hxC
      have hrr : |r| = r := abs_of_pos hr
      have hrr' : |(-r)| = r := by rw [abs_neg, hrr]
      -- the component and the other one hold one end each
      have key : ∀ t t', |t| = r → |t'| = r → γ t ∈ C →
          connectedComponentIn Sb x = connectedComponentIn Sb (γ t') → False := by
        intro t t' ht ht' htC hxt'
        have ht'C : γ t' ∉ C := fun h' ↦ hxC <| by
          rw [show C = connectedComponentIn Sb (γ t') from connectedComponentIn_eq h', ← hxt']
          exact mem_connectedComponentIn hxb
        have hxt : F ⟨x, hxW⟩ = f (e t' ht'.le) := by
          have hpre : IsPreconnected (Subtype.val ⁻¹' connectedComponentIn Sb x : Set W₁) := by
            rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
              inter_eq_right.2 ((connectedComponentIn_subset _ _).trans inter_subset_left)]
            exact isPreconnected_connectedComponentIn
          exact hF.apply_eq_of_isPreconnected hpre (mem_connectedComponentIn hxb)
            (show (⟨γ t', (hγend t' ht').1⟩ : W₁) ∈ _ by
              show γ t' ∈ connectedComponentIn Sb x
              rw [hxt']; exact mem_connectedComponentIn (hγend t' ht'))
        have hbt : F ⟨b, hb.1⟩ = f (e t ht.le) := (hconst _ htC).symm
        have h4 : f (e t' ht'.le) = f (e t ht.le) := hxt.symm.trans (hfx.trans hbt)
        rw [hsign t' ht'.le ht', hsign t ht.le ht, if_pos htC, if_neg ht'C] at h4
        exact absurd (mul_right_cancel h4) (by decide)
      have hxne : ∀ t, γ t ∈ C → connectedComponentIn Sb x ≠ connectedComponentIn Sb (γ t) :=
        fun t htC h' ↦ hxC <| by
          rw [show C = connectedComponentIn Sb (γ t) from connectedComponentIn_eq htC, ← h']
          exact mem_connectedComponentIn hxb
      have hCmem : ∀ t, |t| = r → C = connectedComponentIn Sb (γ t) → γ t ∈ C :=
        fun t ht h' ↦ h' ▸ mem_connectedComponentIn (hγend t ht)
      rcases hends b hb with h1 | h1 <;> rcases hends x hxb with h2 | h2
      · exact hxne r (hCmem r hrr h1) h2
      · exact key r (-r) hrr hrr' (hCmem r hrr h1) h2
      · exact key (-r) r hrr' hrr (hCmem (-r) hrr' h1) h2
      · exact hxne (-r) (hCmem (-r) hrr' h1) h2
    have hK₁m : IsPLManifoldSet 3 K₁.space := hK₁s.symm ▸ hWm
    have hCK₁ : IsCellUnion K₁ C := ⟨hK₁s.symm ▸ hCS.trans inter_subset_left, fun s hs ↦
      hCL.convexHull_subset s ((hK₁f s).1 hs).1⟩
    have heven := cellEulerSum_inter_plBoundary hK₁ hK₁m hAcell ⟨UA, hUA, hAeq⟩
    rw [hAC, (hCK₁.hasPLEulerChar hK₁).unique hCχ] at heven
    refine simplyConnectedSpace_of_boundaryPart hK₁ hK₁m (hSb.symm ▸ hCS) hCc
      ⟨U₁, hU₁, by rw [hSb]; exact hCU⟩ hCn ?_
    rw [(hCK₁.hasPLEulerChar hK₁).unique hCχ]
    omega
  -- the collar of the cut piece
  have hK₁m : IsPLManifoldSet 3 K₁.space := hK₁s.symm ▸ hWm
  obtain ⟨K', hsub', hpart⟩ := exists_subdivision_isBoundaryPart hK₁ hK₁m (B := Sb)
    hSb.superset (hSbcell.isCompact hL) ⟨univ, isOpen_univ, by rw [hSb, univ_inter]⟩
  have hK's : K'.space = W₁ := hsub'.space_eq.trans hK₁s
  set c := vertexMap K' (offPartValue Sb) with hcdef
  set π := towardPart K' Sb with hπdef
  have hc : ContinuousOn c W₁ := hK's ▸ (isPiecewiseAffineOn_vertexMap hpart.finite _).1
  set Y := K.space \ (M.space \ (B₀ ∪ Q)) with hYdef
  have hYeq : Y = K.space \ (W₁ \ Sb) := by rw [hinner]
  have hSbK : Sb ⊆ K.space := fun x hx ↦ hMK hx.1.1
  have hSbY : Sb ⊆ Y := fun x hx ↦ hYeq.superset ⟨hSbK hx, fun h' ↦ h'.2 hx⟩
  have hcSb : ∀ x ∈ Sb, c x < 1 / 2 := fun x hx ↦ by
    show vertexMap K' (offPartValue Sb) x < 1 / 2
    rw [(hpart.vertexMap_eq_iff (hK's.symm ▸ hx.1)).2 hx]; norm_num
  have hπ : ∀ x ∈ W₁, c x < 1 / 2 → π x ∈ Sb ∧
      ∀ y ∈ segment ℝ (π x) x, y ∈ W₁ ∧ c y < 1 / 2 := fun x hx hlt ↦ by
    obtain ⟨h1, h2⟩ := hpart.towardPart_spec (hK's.symm ▸ hx) hlt
    exact ⟨h1, fun y hy ↦ ⟨hK's ▸ (h2 y hy).1, (h2 y hy).2.trans_lt hlt⟩⟩
  have hπc : ContinuousOn π {x | x ∈ W₁ ∧ c x < 1 / 2} := hK's ▸ hpart.continuousOn_towardPart
  have hπfix : ∀ x ∈ Sb, π x = x := fun x hx ↦ hpart.towardPart_eq_self hx
  let A : Set K.space := {x | ¬ ((x : E) ∈ W₁ ∧ 1 / 2 ≤ c x)}
  let B : Set K.space := Subtype.val ⁻¹' (O ∩ Qᶜ)
  have hAo : IsOpen A := by
    have hcl : IsClosed {y | y ∈ W₁ ∧ 1 / 2 ≤ c y} :=
      hc.preimage_isClosed_of_isClosed hW₁c isClosed_Ici
    exact (hcl.preimage (continuous_subtype_val (p := (· ∈ K.space)))).isOpen_compl
  have hBo : IsOpen B := (hO.inter hQc.isOpen_compl).preimage continuous_subtype_val
  have hYA : ∀ x : K.space, (x : E) ∈ Y → x ∈ A := fun x hx h' ↦ by
    have hxS : (x : E) ∈ Sb := by_contra fun h'' ↦ (hYeq.subset hx).2 ⟨h'.1, h''⟩
    exact not_le.2 (hcSb _ hxS) h'.2
  have hAB : A ∪ B = univ := eq_univ_of_forall fun x ↦ by
    by_cases hx : (x : E) ∈ W₁ \ Sb
    · exact .inr (hinK.subset hx).1
    · exact .inl (hYA x (hYeq.superset ⟨x.2, hx⟩))
  -- the outside is path-connected
  obtain ⟨o, ho⟩ := hout.nonempty
  have houtY : K.space \ (M.space \ B₀) ⊆ Y := fun x hx ↦
    ⟨hx.1, fun h' ↦ hx.2 ⟨h'.1, fun h'' ↦ h'.2 (.inl h'')⟩⟩
  have hYc : IsPathConnected Y := by
    refine ⟨o, houtY ho, fun {x} hx ↦ ?_⟩
    by_cases hxo : x ∈ K.space \ (M.space \ B₀)
    · exact (hout.joinedIn o ho x hxo).mono houtY
    have hxMB : x ∈ M.space ∧ x ∉ B₀ := by
      by_contra h'
      exact hxo ⟨hx.1, h'⟩
    have hxQ : x ∈ Q := by
      by_contra h'
      exact hx.2 ⟨hxMB.1, fun h'' ↦ h''.elim hxMB.2 h'⟩
    obtain ⟨U, hU, hDU⟩ := hD
    have hflow : ContinuousOn (fun s ↦ levelFlow M h x s) (Ioo (-η) η) :=
      (continuousOn_levelFlow hP hM).comp (continuousOn_const.prodMk continuousOn_id)
        fun s _ ↦ ⟨⟨hxQ.1.1, hxQ.1.2.1⟩, trivial⟩
    have hQY : Q ⊆ Y := fun y hy ↦ ⟨hMK hy.1.1, fun h' ↦ h'.2 (.inr hy)⟩
    -- first into the disc, then along it to the rim
    have h1 : JoinedIn Y x (levelFlow M h x 0) := by
      have hs : ∀ s : I, |(1 - (s : ℝ)) * k x| ≤ r := fun s ↦ by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _)
          (by rw [abs_of_nonneg (sub_nonneg.2 s.2.2)]; linarith [s.2.1])).trans hxQ.2
      refine ⟨⟨⟨fun s ↦ levelFlow M h x ((1 - (s : ℝ)) * k x), hflow.comp_continuous (by fun_prop)
        fun s ↦ abs_lt.1 ((hs s).trans_lt hrη)⟩, ?_, by simp⟩, fun s ↦ hQY ?_⟩
      · show levelFlow M h x ((1 - ((0 : I) : ℝ)) * k x) = x
        rw [Icc.coe_zero, sub_zero, one_mul]
        exact levelFlow_self
      · have hsη := (hs s).trans_lt hrη
        show levelFlow M h x ((1 - (s : ℝ)) * k x) ∈ Q
        obtain ⟨-, hk, -⟩ := levelFlow_spec hP hxQ.1.1 hxQ.1.2.1 hsη
        refine ⟨⟨levelFlow_mem hP hxQ.1.1 hxQ.1.2.1 hsη, by rwa [hk], ?_⟩, ?_⟩
        · rw [levelFlow_levelFlow hP hxQ.1.1 hxQ.1.2.1 hsη]; exact hxQ.1.2.2
        · show |k _| ≤ r
          rw [show k _ = _ from hk]
          exact hs s
    have hDQ : D ⊆ Q := fun y hy ↦ by
      obtain ⟨hyM, hy0⟩ := (hDU.subset hy).2
      refine ⟨⟨hyM, by rw [show vertexMap M h y = 0 from hy0, abs_zero]; exact hη,
        by rwa [← (show vertexMap M h y = 0 from hy0), levelFlow_self]⟩, ?_⟩
      rw [show k y = 0 from hy0, abs_zero]; exact hr.le
    have h2 : JoinedIn D (levelFlow M h x 0) (j ![1, 0]) := by
      have hDp : IsPathConnected D := ((convex_plBall 2).isPathConnected ⟨0, by simp [plBall]⟩).image'
        hj.isPiecewiseAffineOn.1
      exact hDp.joinedIn _ hxQ.1.2.2 _
        (mem_image_of_mem j fun i ↦ by fin_cases i <;> simp)
    have hrim : j ![1, 0] ∈ B₀ :=
      hj.rim_subset (mem_image_of_mem j ⟨fun i ↦ by fin_cases i <;> simp, 0, by simp⟩)
    have hrimout : j ![1, 0] ∈ K.space \ (M.space \ B₀) :=
      ⟨hMK hrim.1, fun h' ↦ h'.2 hrim⟩
    exact ((hout.joinedIn o ho _ hrimout).mono houtY).trans
      (h1.trans (h2.mono (hDQ.trans hQY))).symm
  -- every point near the outside slides onto it
  have hslide : ∀ x : K.space, x ∈ A → (x : E) ∈ W₁ →
      ∀ y ∈ segment ℝ (π x) (x : E), ∃ hy : y ∈ K.space, (⟨y, hy⟩ : K.space) ∈ A := by
    intro x hxA hxW y hy
    obtain ⟨hyW, hyc⟩ := (hπ x hxW (not_le.1 fun h' ↦ hxA ⟨hxW, h'⟩)).2 y hy
    exact ⟨hMK hyW.1, fun h' ↦ not_le.2 hyc h'.2⟩
  have hYc' : IsPathConnected (Subtype.val ⁻¹' Y : Set K.space) :=
    IsInducing.subtypeVal.isPathConnected_iff.2 (by
      rwa [Subtype.image_preimage_coe, inter_eq_right.2 fun x hx ↦ hx.1])
  have hAc : IsPathConnected A := by
    obtain ⟨a, ha, hj'⟩ := hYc'
    refine ⟨a, hYA a ha, fun {x} hx ↦ ?_⟩
    by_cases hxY : (x : E) ∈ Y
    · exact (hj' hxY).mono fun z hz ↦ hYA z hz
    have hxW : (x : E) ∈ W₁ := by
      by_contra h'
      exact hxY (hYeq.superset ⟨x.2, fun h'' ↦ h' h''.1⟩)
    have hπx := (hπ x hxW (not_le.1 fun h' ↦ hx ⟨hxW, h'⟩)).1
    have hseg : ∀ s : I, AffineMap.lineMap (π x) (x : E) (s : ℝ) ∈ segment ℝ (π x) (x : E) :=
      fun s ↦ segment_eq_image_lineMap ℝ (π x) (x : E) ▸ mem_image_of_mem _ s.2
    refine ((hj' (show (⟨π x, hSbK hπx⟩ : K.space) ∈ Subtype.val ⁻¹' Y from
      hSbY hπx)).mono fun z hz ↦ hYA z hz).trans
      ⟨⟨⟨fun s ↦ ⟨AffineMap.lineMap (π x) (x : E) (s : ℝ), (hslide x hx hxW _ (hseg s)).1⟩,
        (AffineMap.lineMap_continuous.comp continuous_subtype_val).subtype_mk _⟩,
        Subtype.ext (by simp), Subtype.ext (by simp)⟩, fun s ↦ ?_⟩
    exact (hslide x hx hxW _ (hseg s)).2
  -- loops in the collar die
  have hA1 : SimplyConnectedSpace A := by
    refine Separation.simplyConnectedSpace_of_union hAo hBo hAB hAc fun x p hp ↦ ?_
    have hpW : ∀ t, ((p t : K.space) : E) ∈ W₁ := fun t ↦ (hinK.superset ⟨hp t, (p t).1.2⟩).1
    have hpc : ∀ t, c (p t : K.space) < 1 / 2 := fun t ↦
      not_le.1 fun h' ↦ (p t).2 ⟨hpW t, h'⟩
    let Cx := connectedComponentIn Sb (π (x : K.space))
    have hxW : ((x : K.space) : E) ∈ W₁ := by simpa using hpW 0
    have hxc : c (x : K.space) < 1 / 2 := by simpa using hpc 0
    have hπx := (hπ _ hxW hxc).1
    have hcont : Continuous fun t : I ↦ π (p t : K.space) :=
      hπc.comp_continuous (continuous_subtype_val.comp (continuous_subtype_val.comp p.continuous))
        fun t ↦ ⟨hpW t, hpc t⟩
    have hqC : ∀ t, π (p t : K.space) ∈ Cx := fun t ↦
      (isPreconnected_range hcont).subset_connectedComponentIn ⟨0, by simp⟩
        (range_subset_iff.2 fun t ↦ (hπ _ (hpW t) (hpc t)).1) (mem_range_self t)
    let q : Path (⟨π (x : K.space), by simpa using hqC 0⟩ : Cx)
        ⟨π (x : K.space), by simpa using hqC 0⟩ :=
      ⟨⟨fun t ↦ ⟨π (p t : K.space), hqC t⟩, hcont.subtype_mk _⟩,
        Subtype.ext (by simp), Subtype.ext (by simp)⟩
    have := hsphere _ hπx
    let ι : C(Cx, A) := ⟨fun y ↦ ⟨⟨y, hSbK (connectedComponentIn_subset _ _ y.2)⟩,
      hYA _ (hSbY (connectedComponentIn_subset _ _ y.2))⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
    -- the segments give a free homotopy
    let R := {y : A // ((y : K.space) : E) ∈ W₁}
    have hR : ∀ y : R, c (y.1 : K.space) < 1 / 2 := fun y ↦
      not_le.1 fun h' ↦ y.1.2 ⟨y.2, h'⟩
    let f₀ : C(R, A) := ⟨Subtype.val, continuous_subtype_val⟩
    let f₁ : C(R, A) :=
      ⟨fun y ↦ ⟨⟨π (y.1 : K.space), hSbK (hπ _ y.2 (hR y)).1⟩, hYA _ (hSbY (hπ _ y.2 (hR y)).1)⟩,
        ((hπc.comp_continuous (continuous_subtype_val.comp (continuous_subtype_val.comp
          continuous_subtype_val)) fun y ↦ ⟨y.2, hR y⟩).subtype_mk _).subtype_mk _⟩
    have hsegmem : ∀ z : I × R,
        AffineMap.lineMap (π (z.2.1 : K.space)) ((z.2.1 : K.space) : E) (z.1 : ℝ) ∈
          segment ℝ (π (z.2.1 : K.space)) ((z.2.1 : K.space) : E) := fun z ↦
      (segment_eq_image_lineMap ℝ (π (z.2.1 : K.space)) ((z.2.1 : K.space) : E)).symm ▸
        mem_image_of_mem _ z.1.2
    let H : f₁.Homotopy f₀ :=
      { toFun := fun z ↦ ⟨⟨AffineMap.lineMap (π (z.2.1 : K.space)) ((z.2.1 : K.space) : E) (z.1 : ℝ),
            (hslide _ z.2.1.2 z.2.2 _ (hsegmem z)).1⟩,
            (hslide _ z.2.1.2 z.2.2 _ (hsegmem z)).2⟩
        continuous_toFun := by
          refine (Continuous.subtype_mk ?_ _).subtype_mk _
          simp only [AffineMap.lineMap_apply_module]
          have h₁ : Continuous fun z : I × R ↦ π (z.2.1 : K.space) :=
            hπc.comp_continuous (continuous_subtype_val.comp (continuous_subtype_val.comp
              (continuous_subtype_val.comp continuous_snd))) fun z ↦ ⟨z.2.2, hR z.2⟩
          have hs : Continuous fun z : I × R ↦ (z.1 : ℝ) :=
            continuous_subtype_val.comp continuous_fst
          exact ((continuous_const.sub hs).smul h₁).add (hs.smul (continuous_subtype_val.comp
            (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))))
        map_zero_left := fun y ↦ Subtype.ext (Subtype.ext (by simp [f₁]))
        map_one_left := fun y ↦ Subtype.ext (Subtype.ext (by simp [f₀])) }
    let p' : Path (⟨x, hxW⟩ : R) ⟨x, hxW⟩ :=
      ⟨⟨fun t ↦ ⟨p t, hpW t⟩, p.continuous.subtype_mk _⟩, Subtype.ext (by simp),
        Subtype.ext (by simp)⟩
    have h1 := Path.Homotopic.map_trans_evalAt H p'
    have hq1 : (p'.map f₁.continuous).Homotopic (Path.refl _) :=
      Path.Homotopic.of_forall_eq (fun t ↦ rfl) (fun t ↦ rfl)
        ((SimplyConnectedSpace.paths_homotopic q (Path.refl _)).map ι)
    have h2 : (H.evalAt ⟨x, hxW⟩).Homotopic ((H.evalAt ⟨x, hxW⟩).trans (p'.map f₀.continuous)) :=
      (((hq1.hcomp (Path.Homotopic.refl _)).trans
        ⟨Path.Homotopy.reflTrans _⟩).symm).trans h1
    have h3 : (p'.map f₀.continuous).Homotopic (Path.refl _) := by
      refine Path.Homotopic.Quotient.eq.1 ?_
      have := congrArg ((Path.Homotopic.Quotient.mk (H.evalAt ⟨x, hxW⟩)).symm.trans ·)
        (Path.Homotopic.Quotient.eq.2 h2)
      simp only [Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans] at this
      exact this.symm
    exact Path.Homotopic.of_forall_eq (fun t ↦ rfl) (fun t ↦ rfl) h3
  -- the outside is a retract of it
  have hYcl : IsClosed {x : A | ((x : K.space) : E) ∈ Y} := by
    have : IsClosed (Subtype.val ⁻¹' Y : Set K.space) := by
      rw [show (Subtype.val ⁻¹' Y : Set K.space) = (Subtype.val ⁻¹' (O ∩ Qᶜ))ᶜ from
        Set.ext fun x ↦ ⟨fun hx h' ↦ (hYeq.subset hx).2 (hinK.superset ⟨h', x.2⟩),
          fun hx ↦ hYeq.superset ⟨x.2, fun h' ↦ hx (hinK.subset h').1⟩⟩]
      exact hBo.isClosed_compl
    exact this.preimage continuous_subtype_val
  let ret : A → E := fun x ↦ if ((x : K.space) : E) ∈ W₁ then π (x : K.space) else (x : K.space)
  have hretY : ∀ x : A, ((x : K.space) : E) ∈ Y → ret x = (x : K.space) := fun x hx ↦ by
    simp only [ret]
    split_ifs with hxW
    · exact hπfix _ (by_contra fun h' ↦ (hYeq.subset hx).2 ⟨hxW, h'⟩)
    · rfl
  have hretW : ∀ x : A, ((x : K.space) : E) ∈ W₁ → ret x = π (x : K.space) := fun x hx ↦ if_pos hx
  have hretmem : ∀ x, ret x ∈ Y := fun x ↦ by
    by_cases hxW : ((x : K.space) : E) ∈ W₁
    · rw [hretW x hxW]
      exact hSbY (hπ _ hxW (not_le.1 fun h' ↦ x.2 ⟨hxW, h'⟩)).1
    · have hxY : ((x : K.space) : E) ∈ Y := hYeq.superset ⟨x.1.2, fun h' ↦ hxW h'.1⟩
      rw [hretY x hxY]; exact hxY
  have hretc : Continuous ret := by
    have hv : Continuous fun x : A ↦ ((x : K.space) : E) :=
      continuous_subtype_val.comp continuous_subtype_val
    refine continuousOn_univ.1 ((?_ : ContinuousOn ret ({x : A | ((x : K.space) : E) ∈ Y} ∪
      {x : A | ((x : K.space) : E) ∈ W₁})).mono fun x _ ↦ ?_)
    · refine ContinuousOn.union_of_isClosed (hv.continuousOn.congr fun x hx ↦ hretY x hx)
        ((hπc.comp hv.continuousOn fun x hx ↦ ⟨hx, ?_⟩).congr fun x hx ↦ hretW x hx) hYcl
        (hW₁c.preimage hv)
      exact not_le.1 fun h' ↦ x.2 ⟨hx, h'⟩
    · by_cases hxW : ((x : K.space) : E) ∈ W₁
      · exact .inr hxW
      · exact .inl (hYeq.superset ⟨x.1.2, fun h' ↦ hxW h'.1⟩)
  let ret' : C(A, Y) := ⟨fun x ↦ ⟨ret x, hretmem x⟩, hretc.subtype_mk _⟩
  let inc : C(Y, A) := ⟨fun y ↦ ⟨⟨y, y.2.1⟩, hYA _ y.2⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  have hid : ∀ y, ret' (inc y) = y := fun y ↦ Subtype.ext (hretY _ y.2)
  refine simply_connected_iff_loops_nullhomotopic.2
    ⟨isPathConnected_iff_pathConnectedSpace.1 hYc, fun y γ ↦ ?_⟩
  have := (SimplyConnectedSpace.paths_homotopic (γ.map inc.continuous) (Path.refl _)).map ret'
  exact Path.Homotopic.of_forall_eq (fun t ↦ (hid _).symm) (fun t ↦ (hid _).symm) this

end SmithConjecture
