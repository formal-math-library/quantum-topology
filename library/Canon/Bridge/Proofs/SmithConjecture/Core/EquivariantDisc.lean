/-
The equivariant loop theorem for invariant unions of cells.
-/
import Canon.Bridge.Proofs.SmithConjecture.Core.EssentialPattern
import Canon.Bridge.Proofs.SmithConjecture.Core.PatternPLDisc
import Canon.Bridge.Proofs.SmithConjecture.Core.Translates
import Canon.Bridge.Proofs.SmithConjecture.Exchange.HasExchange

/-!
# An equivariant disc

In an invariant union of cells of a periodic polyhedron that is a 3-manifold with a singular disc
with essential rim there is an embedded one whose translates are equal to it or disjoint from it
and that meets the axis in finitely many points. It is the surface of a least placed pattern with
essential rim, numbered among its translates.

## Main results

* `SmithConjecture.exists_equivariant_disc`: the disc.
-/

open Set Function Topology

noncomputable section

namespace SmithConjecture

open Canon Canon.TetraComplex Engine Exchange

/-- A coordinate permutation keeps closed simplices. -/
theorem mapsTo_permCoord_closedSimplex {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) :
    MapsTo (permCoord σ) (closedSimplex s) (closedSimplex (s.image σ)) := fun z hz ↦ by
  refine ⟨⟨fun v ↦ hz.1.1 _, (Equiv.sum_comp σ.symm z).trans hz.1.2⟩, fun v hv ↦ hz.2 _ ?_⟩
  intro h
  exact hv (Finset.mem_image.2 ⟨_, h, σ.apply_symm_apply v⟩)

/-- A coordinate permutation permutes the vertices. -/
theorem permCoord_unitVertex {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : Fin n) :
    permCoord σ (unitVertex a) = unitVertex (σ a) := funext fun v ↦ by
  show (Pi.single a (1 : ℝ) : Fin n → ℝ) (σ.symm v) = (Pi.single (σ a) (1 : ℝ) : Fin n → ℝ) v
  simp [Pi.single_apply, Equiv.symm_apply_eq]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace IsNumbering

variable {g : E → E} {W : Set E} {T : Triangulation W}
  {L : (Fin T.numVertices → ℝ) →L[ℝ] E} {σ : Equiv.Perm (Fin T.numVertices)} {m : ℕ}

/-- The translates of a disc in the realisation are equal to it or disjoint from it. -/
theorem exists_equivariant_disc (h : IsNumbering g (m + 1) W T L σ)
    {f : (Fin 2 → ℝ) → E} (hf : ContinuousOn f (plBall 2)) (hfW : MapsTo f (plBall 2) W)
    (hrim : ∀ w : plSphere 1, f w ∈ plBoundary 3 W)
    (hne : ∀ δ : C(plSphere 1, plBoundary 3 W), (∀ w, (δ w : E) = f w) → ¬ δ.Nullhomotopic) :
    ∃ j, IsPLDiscIn T.geometricComplex.space (plBoundary 3 T.geometricComplex.space) j ∧
      IsEssential (plBoundary 3 T.geometricComplex.space) (ContinuousMap.id _) (j '' plSphere 1) ∧
      (∃ S : Set (Fin T.numVertices → ℝ), S.Finite ∧ ∀ e : Finset (Fin T.numVertices),
        e.card ≤ 2 → j '' plBall 2 ∩ closedSimplex e ⊆ S) ∧
      ∀ i, (permCoord σ)^[i] '' (j '' plBall 2) ⊆ T.geometricComplex.space ∧
        ((permCoord σ)^[i] '' (j '' plBall 2) = j '' plBall 2 ∨
          Disjoint ((permCoord σ)^[i] '' (j '' plBall 2)) (j '' plBall 2)) := by
  classical
  have hK := h.isPseudoManifold
  set R := plBoundary 3 T.geometricComplex.space
  have hσR : ∀ z ∈ R, permCoord σ z ∈ R := fun z hz ↦ by
    obtain ⟨F, hF, hzF⟩ := Triangulation.exists_isBoundaryTriangle_of_mem_plBoundary h.manifold hz
    exact Triangulation.closedSimplex_subset_plBoundary h.manifold
      (h.simplicial.isBoundaryTriangle_image hF) (mapsTo_permCoord_closedSimplex σ F hzF)
  let A : (Fin T.numVertices → ℝ) →L[ℝ] (Fin T.numVertices → ℝ) :=
    (permCoord σ).toContinuousLinearMap
  let φ : C(R, R) := ⟨fun z ↦ ⟨A z, hσR z z.2⟩,
    (A.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hper : σ ^ (m + 1) = 1 := Equiv.ext fun v ↦ by
    rw [← Equiv.Perm.iterate_eq_pow]
    exact h.iterate_eq v
  have hφper : ∀ z, φ^[m + 1] z = z := fun z ↦ by
    refine Subtype.ext ((Semiconj.iterate_right (f := Subtype.val) (gb := permCoord σ)
      (fun _ ↦ rfl) (m + 1) z).trans ?_)
    rw [iterate_permCoord, hper]
    rfl
  let w : Fin T.numVertices → Fin T.numVertices → _ := fun a b ↦
    translateLabel φ (unitVertex a) (unitVertex b)
  have hw : IsBoundaryCocycle T.tetraComplex w := fun F hF a ha b hb c hc ↦
    translateLabel_mul φ (Triangulation.convex_closedSimplex F)
      (Triangulation.closedSimplex_subset_plBoundary h.manifold hF)
      (Triangulation.unitVertex_mem ha) (Triangulation.unitVertex_mem hb)
      (Triangulation.unitVertex_mem hc)
  -- the shift of the labels belongs to the symmetry
  have hψ₁ : ∀ F, T.tetraComplex.IsBoundaryTriangle F → ∀ a ∈ F, ∀ b ∈ F,
      shiftLabels R m (w (σ a) (σ b)) = w a b := fun F hF a ha b hb ↦ by
    have := shiftLabels_translateLabel φ A (fun _ ↦ rfl) hφper (a := unitVertex a)
      (b := unitVertex b) (((Triangulation.convex_closedSimplex F).segment_subset
        (Triangulation.unitVertex_mem hb) (Triangulation.unitVertex_mem ha)).trans
          (Triangulation.closedSimplex_subset_plBoundary h.manifold hF))
    simpa only [A, LinearMap.coe_toContinuousLinearMap', permCoord_unitVertex] using this
  have hψ : ∀ i : ℕ, ∃ ψ : (ℕ → ∀ y : R, FundamentalGroup R y) →*
      (ℕ → ∀ y : R, FundamentalGroup R y), ∀ F, T.tetraComplex.IsBoundaryTriangle F →
        ∀ a ∈ F, ∀ b ∈ F, ψ (w ((σ ^ i) a) ((σ ^ i) b)) = w a b := fun i ↦ by
    induction i with
    | zero => exact ⟨MonoidHom.id _, fun F _ a _ b _ ↦ rfl⟩
    | succ i ih =>
      obtain ⟨ψ, hψ⟩ := ih
      refine ⟨ψ.comp (shiftLabels R m), fun F hF a ha b hb ↦ ?_⟩
      rw [MonoidHom.comp_apply, pow_succ' σ i, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        hψ₁ _ ((h.simplicial.pow i).isBoundaryTriangle_image hF) _ (Finset.mem_image_of_mem _ ha)
          _ (Finset.mem_image_of_mem _ hb), hψ F hF a ha b hb]
  -- a least placed disc pattern and its translates
  obtain ⟨P, u, hl⟩ := exists_isLeastPlaced hK (h.exists_isDisc φ hf hfW hrim hne)
    fun Q hQ hmin ↦ ⟨Exchange.IsDisc.isReduced_of_least hK hw hQ hmin, hQ.isConnected, hQ.isAcyclic,
      hQ.essential.exists_boundary_incidence⟩
  have hR : P.IsReduced := Exchange.IsDisc.isReduced_of_least hK hw hl.mem hl.weight_le
  have : Nonempty (Fin T.numVertices) := by
    obtain ⟨x, hx⟩ := hl.mem.isConnected.1
    exact ⟨(Finset.card_pos.1 (P.card_fst hx ▸ Nat.two_pos)).choose⟩
  have hdisc : ∀ i, Exchange.IsDisc w (translatePattern (m := m) h.simplicial P i) := fun i ↦
    let ⟨ψ, hψi⟩ := hψ i
    (isPatternMap_mapPattern _ P).isDisc ψ hψi hl.mem
  have hred : ∀ i, (translatePattern (m := m) h.simplicial P i).IsReduced := fun i ↦
    (isPatternMap_mapPattern _ P).isReduced hR
  have hlp : ∀ i, IsLeastPlaced (Exchange.IsDisc w) (translatePattern (m := m) h.simplicial P i)
      (translatePlaces σ u i) := fun i ↦ hl.map _ (hdisc i)
  have hsep : IsSeparatedFamily (translatePattern (m := m) h.simplicial P) (translatePlaces σ u) :=
    isSeparatedFamily_of_same_or_apart hK hred (fun i ↦ (hdisc i).isConnected)
      (fun i ↦ (hdisc i).isAcyclic) (fun i ↦ (hlp i).placing) fun i j ↦
      (hlp i).same_or_disjoint (hasExchange_isDisc hK hw) (hlp j) (hred i).hasNoReturn
        (hdisc i).isConnected (hdisc i).isAcyclic (hred j).hasNoReturn (hdisc j).isConnected
  obtain ⟨U, Q, hU, hQ, himg⟩ := exists_translates_union h.simplicial hper hsep
  have hQdisc : ∀ i, Exchange.IsDisc w (Q i) := fun i ↦ by
    obtain ⟨-, -, χ, hχ⟩ := hQ i
    obtain ⟨ψ, hψi⟩ := hψ i
    exact hχ.isDisc ψ hψi hl.mem
  have hQred : ∀ i, (Q i).IsReduced := fun i ↦ by
    rw [eq_ofClosed (hQ i).1 (hQ i).2.1]
    exact hU.ofClosed
  obtain ⟨F, x, hi, hF⟩ := (hQdisc 0).essential.exists_boundary_incidence
  obtain ⟨j, hj, hjD, hjrim⟩ := exists_isPLDiscIn_discSpace h.manifold hK (hQred 0)
    (hQdisc 0).isConnected (hQdisc 0).isAcyclic ⟨F, x, hi, hi.1, hF⟩
  refine ⟨j, hj, ⟨hj.rim_subset, fun hnull ↦ ?_⟩, ?_, fun i ↦ ?_⟩
  · obtain ⟨l, hlab⟩ := exists_isRimLabel_of_nullhomotopic h.manifold φ (Q 0) hj.rim_subset hnull
      hjrim
    exact (hQdisc 0).essential l hlab
  · refine ⟨_, (Q 0).pts.finite_toSet.image place, fun e he ↦ ?_⟩
    rw [hjD]
    exact discSpace_inter_closedSimplex_subset (hQred 0) he
  · rw [hjD, iterate_permCoord, pow_eq_pow_mod i hper]
    have e := himg ⟨i % (m + 1), Nat.mod_lt i m.succ_pos⟩
    rw [e]
    exact ⟨Triangulation.discSpace_subset_space (hQred _),
      discSpace_eq_or_disjoint hU (hQ _).1 (hQ _).2.1 (hQdisc _).isConnected (hQ 0).1 (hQ 0).2.1
        (hQdisc 0).isConnected⟩

end IsNumbering

/-- **An equivariant disc**: from a singular disc of an invariant union of cells with rim not
null-homotopic in the boundary, an embedded one with essential rim, finitely many points on the
axis, and translates equal to it or disjoint from it. -/
theorem exists_equivariant_disc [FiniteDimensional ℝ E] {K : Geometry.SimplicialComplex ℝ E}
    {g : E ≃L[ℝ] E} {p : ℕ} (h : IsPeriodicPolyhedron K g p) {W : Set E} (hW : IsCellUnion K W)
    (hWg : g '' W = W) (hWm : IsPLManifoldSet 3 W)
    {f : (Fin 2 → ℝ) → E} (hf : ContinuousOn f (plBall 2)) (hfW : MapsTo f (plBall 2) W)
    (hrim : ∀ w : plSphere 1, f w ∈ plBoundary 3 W)
    (hne : ∀ δ : C(plSphere 1, plBoundary 3 W), (∀ w, (δ w : E) = f w) → ¬ δ.Nullhomotopic) :
    ∃ j, IsPLDiscIn W (plBoundary 3 W) j ∧
      IsEssential (plBoundary 3 W) (ContinuousMap.id _) (j '' plSphere 1) ∧
      (j '' plBall 2 ∩ axis W g).Finite ∧
      ∀ i, (⇑g)^[i] '' (j '' plBall 2) = j '' plBall 2 ∨
        Disjoint ((⇑g)^[i] '' (j '' plBall 2)) (j '' plBall 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos h.prime.pos).symm⟩
  obtain ⟨T, L, σ, hN⟩ := h.exists_isNumbering hW hWg hWm
  obtain ⟨j, hj, ⟨hsub, hess⟩, ⟨S, hS, hjS⟩, htr⟩ :=
    hN.exists_equivariant_disc hf hfW hrim hne
  have hjX : j '' plBall 2 ⊆ T.geometricComplex.space := hj.mapsTo.image_subset
  have hjX' : j '' plSphere 1 ⊆ T.geometricComplex.space :=
    (image_mono (plSphere_subset_plBall 1)).trans hjX
  have hLW : MapsTo L T.geometricComplex.space W := fun x hx ↦
    hN.image_space.subset (mem_image_of_mem L hx)
  have hpl : IsPiecewiseAffineOn (L ∘ j) (plBall 2) :=
    (isPiecewiseAffineOn_continuousAffineMap L.toContinuousAffineMap univ).comp
      hj.isPiecewiseAffineOn (mapsTo_univ _ _)
  refine ⟨L ∘ j, ⟨hpl, hN.injOn.comp hj.injOn hj.mapsTo, hLW.comp hj.mapsTo, ?_, ?_⟩, ?_, ?_,
    fun i ↦ ?_⟩
  · rw [image_comp, image_comp, ← hj.inter_plBoundary]
    ext z
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hz⟩
      exact ⟨x, ⟨hx, (hN.mem_plBoundary_iff x (hjX hx)).2 hz⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxb⟩, rfl⟩
      exact ⟨mem_image_of_mem L hx, (hN.mem_plBoundary_iff x (hjX hx)).1 hxb⟩
  · rintro _ ⟨q, hq, rfl⟩
    have hq' := hsub (mem_image_of_mem j hq)
    exact (hN.mem_plBoundary_iff _ (hjX' (mem_image_of_mem j hq))).1 hq'
  · have hL : (L ∘ j) '' plSphere 1 = L '' (j '' plSphere 1) := image_comp _ _ _
    refine ⟨?_, fun hnull ↦ hess ?_⟩
    · rw [hL]
      rintro _ ⟨x, hx, rfl⟩
      exact (hN.mem_plBoundary_iff x (hjX' hx)).1 (hsub hx)
    · let a : C(↥(j '' plSphere 1), ↥((L ∘ j) '' plSphere 1)) :=
        ⟨fun x ↦ ⟨L x, hL ▸ mem_image_of_mem L x.2⟩,
          (L.continuous.comp continuous_subtype_val).subtype_mk _⟩
      let back : plBoundary 3 W → Fin T.numVertices → ℝ := fun y ↦
        T.spaceHomeo.symm ⟨y, y.2.1⟩
      have hback : ∀ y, L (back y) = y := fun y ↦ by
        simp [back, ← hN.coe_spaceHomeo]
      let b : C(plBoundary 3 W, plBoundary 3 T.geometricComplex.space) :=
        ⟨fun y ↦ ⟨back y, (hN.mem_plBoundary_iff _ (T.spaceHomeo.symm _).2).2
          ((hback y).symm ▸ y.2)⟩, (continuous_subtype_val.comp (T.spaceHomeo.symm.continuous.comp
            (continuous_subtype_val.subtype_mk _))).subtype_mk _⟩
      convert (hnull.comp_left a).comp_right b using 1
      ext x : 2
      exact hN.injOn (hjX' x.2) (T.spaceHomeo.symm _).2 (hback ⟨L x, _⟩).symm
  · refine (hS.image L).subset ?_
    rintro y ⟨⟨q, hq, rfl⟩, -, hy⟩
    obtain ⟨e, he, hxe⟩ := hN.exists_edge_of_fixed (j q) (hj.mapsTo hq) hy
    exact mem_image_of_mem L (hjS e he ⟨mem_image_of_mem j hq, hxe⟩)
  · have hsem : Semiconj L (permCoord σ) g := fun x ↦ hN.map_perm x
    have himg : (⇑g)^[i] '' ((L ∘ j) '' plBall 2) = L '' ((permCoord σ)^[i] '' (j '' plBall 2)) := by
      simp only [image_comp, image_image]
      exact image_congr fun x _ ↦ ((hsem.iterate_right i) (j x)).symm
    rw [himg, image_comp]
    obtain ⟨hiX, heq | hd⟩ := htr i
    · exact Or.inl (by rw [heq])
    · refine Or.inr ?_
      rw [disjoint_iff_inter_eq_empty, ← hN.injOn.image_inter hiX hjX, hd.inter_eq, image_empty]

end SmithConjecture
