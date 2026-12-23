/-
A disc of the side in whose tree the surface fixes no vertex.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.HandleAddition.Disc
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.HandleAddition.DiscTree
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.HandleAddition.SurfaceCircleMaps
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Connected
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveSideDisc
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop

/-!
# Discs that move the surface

A punctured surface that is not injective in its side, and has near each puncture a loop that is not
null there, has a disc of the side in whose tree its group fixes no vertex.  Where a map to the
circle sees a curve that the side kills, the disc may be chosen with a rim that does not separate,
and then a loop crosses it once.  Otherwise a separating rim has on either side a loop that the
side does not kill, and the two loops have no common fixed vertex.

## Main results

* `CyclicSurgery.exists_mem_stabilizer_map_ne_one`;
* `CyclicSurgery.LevelSide.exists_disc_moving`.
-/

noncomputable section

open Set Metric Function Topology Canon MulAction
open scoped Manifold ContDiff Real
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace CyclicSurgery

variable {X F : Type*} [TopologicalSpace X] [TopologicalSpace F] (D : TwoSidedCut F) (ι : C(F, X))
  {y₀ : F}

/-- A loop off the collared set that is not null after the map gives an element with image not
one that fixes the vertex of its piece. -/
theorem exists_mem_stabilizer_map_ne_one {a : ℝ} (ha : a ≠ 0) (s : D.surface)
    (p : Quotient y₀ (s : F)) {x : F} (η : Path (D.collar (s, a)) x) (hη : ∀ t, η t ∉ D.surface)
    (l : Path x x) (hl : ∀ t, l t ∉ D.surface)
    (hne : ¬ (l.map ι.continuous).Homotopic (Path.refl (ι x))) :
    ∃ g : FundamentalGroup F y₀, g • D.side ha (Piece.of s.2 p) = D.side ha (Piece.of s.2 p) ∧
      FundamentalGroup.map ι y₀ g ≠ 1 := by
  have hx : x ∈ D.surfaceᶜ := by simpa using hη 1
  let A : Quotient y₀ x := (p.trans (D.out s a)).trans (qmk η)
  refine ⟨(FundamentalGroup.fromPath (A.trans ((qmk l).trans A.symm)))⁻¹, ?_, fun h => hne ?_⟩
  · have hA : D.side ha (Piece.of s.2 p) = Piece.of hx A := by
      rw [D.side_of, Piece.of_eq_of_iff]
      exact ⟨η, hη, rfl⟩
    rw [hA, Piece.smul_of, inv_inv]
    refine (Piece.of_eq_of_iff.2 ⟨l, hl, ?_⟩).symm
    show (A.trans ((qmk l).trans A.symm)).trans A = A.trans (qmk l)
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  · rw [map_inv, inv_eq_one] at h
    have h' : (A.map ι).trans (((qmk l).map ι).trans (A.map ι).symm) = Quotient.refl _ := by
      rw [← quotient_map_symm, ← quotient_map_trans, ← quotient_map_trans]
      exact h
    have h1 := congrArg (fun r => (A.map ι).symm.trans (r.trans (A.map ι))) h'
    simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans] at h1
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl] at h1
    rw [← Path.Homotopic.Quotient.mk_map] at h1
    exact Path.Homotopic.Quotient.eq.1 h1

/-- A path from one side of the collared set to the other, off it, gives an element that carries
one end of an edge to the other. -/
theorem exists_smul_plus_eq_minus (s : D.surface) (p : Quotient y₀ (s : F))
    (η : Path (D.collar (s, -1)) (D.collar (s, 1))) (hη : ∀ t, η t ∉ D.surface) :
    ∃ g : FundamentalGroup F y₀,
      g • D.plus (Piece.of s.2 p) = D.minus (Piece.of s.2 p) := by
  let A : Quotient y₀ (D.collar (s, -1)) := p.trans (D.out s (-1))
  let B : Quotient y₀ (D.collar (s, 1)) := p.trans (D.out s 1)
  refine ⟨(FundamentalGroup.fromPath ((A.trans (qmk η)).trans B.symm))⁻¹, ?_⟩
  rw [TwoSidedCut.plus, TwoSidedCut.minus, D.side_of, D.side_of, Piece.smul_of, inv_inv]
  refine (Piece.of_eq_of_iff.2 ⟨η, hη, ?_⟩).symm
  show ((A.trans (qmk η)).trans B.symm).trans B = A.trans (qmk η)
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

variable {S : ClosedOrientedManifold 2} {P : Set S.carrier}

/-- The plane has rank above one. -/
theorem one_lt_rank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

/-- A connected closed surface without finitely many points is path connected. -/
theorem pathConnectedSpace_compl {C : ClosedOrientedManifold 2} [ConnectedSpace C.carrier]
    {P : Set C.carrier} (hP : P.Finite)
    (hne : (Pᶜ : Set C.carrier).Nonempty) : PathConnectedSpace (Pᶜ : Set C.carrier) := by
  have : LocallyPathConnectedSpace C.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  refine isPathConnected_iff_pathConnectedSpace.1
    (hP.isClosed.isOpen_compl.isConnected_iff_isPathConnected.1 ⟨hne, ?_⟩)
  rw [compl_eq_univ_sdiff]
  exact Canon.isPreconnected_diff_finite (E := EuclideanSpace ℝ (Fin 2)) one_lt_rank isOpen_univ
    isPreconnected_univ hP

/-- Points of a connected open set missing the collared set are joined in it off that set. -/
theorem exists_path_notMem (hP : P.Finite) (E : TwoSidedCut (Pᶜ : Set S.carrier))
    {A : Set S.carrier} (hA : IsOpen A) (hAc : IsPreconnected A)
    (hAD : ∀ y : (Pᶜ : Set S.carrier), y ∈ E.surface → (y : S.carrier) ∉ A)
    {q x : (Pᶜ : Set S.carrier)} (hq : (q : S.carrier) ∈ A) (hx : (x : S.carrier) ∈ A) :
    ∃ η : Path q x, ∀ t, η t ∉ E.surface := by
  have : LocallyPathConnectedSpace S.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have hc : IsConnected (A \ P) := ⟨⟨_, hq, q.2⟩, Canon.isPreconnected_diff_finite
    (E := EuclideanSpace ℝ (Fin 2)) one_lt_rank hA hAc hP⟩
  obtain ⟨η, hη⟩ := ((hA.sdiff hP.isClosed).isConnected_iff_isPathConnected.1 hc).joinedIn
    q ⟨hq, q.2⟩ x ⟨hx, x.2⟩
  exact ⟨⟨⟨fun t => ⟨η t, (hη t).2⟩, η.continuous.subtype_mk _⟩, Subtype.ext η.source,
    Subtype.ext η.target⟩, fun t ht => hAD _ ht (hη t).1⟩

/-- The closed curve of a loop after a map. -/
theorem comp_circleCurve_eq {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (f : C(Y, Z))
    {x : Y} (p : Path x x) : f.comp p.circleCurve = (p.map f.continuous).circleCurve :=
  ContinuousMap.ext fun z => by
    obtain ⟨t, rfl⟩ := surjective_exp_two_pi z
    simp [Path.circleCurve_exp]

/-- The closed curve of a null loop is null. -/
theorem nullhomotopic_circleCurve {Y : Type*} [TopologicalSpace Y] {x : Y} {p : Path x x}
    (h : p.Homotopic (Path.refl x)) : p.circleCurve.Nullhomotopic := by
  refine ⟨x, ?_⟩
  convert homotopic_circleCurve h using 1
  exact ContinuousMap.ext fun z => by
    obtain ⟨t, rfl⟩ := surjective_exp_two_pi z
    simp [Path.circleCurve_exp]

namespace LevelSide

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  (L : LevelSide S P N) [ConnectedSpace S.carrier]

/-- A side of a separating curve that is not null after some map has a loop that the inclusion
does not kill, when the inclusion kills no curve that a map to the circle sees. -/
theorem exists_loop_in_left {σ : SimpleClosedCurve (𝓡 2) S.carrier} {e : ℝ × ℝ → S.carrier}
    {U V : Set S.carrier} (h : σ.AreSides e U V) {Y : Type*} [TopologicalSpace Y]
    (ρ : C((Pᶜ : Set S.carrier), Y)) {c : C(Circle, (Pᶜ : Set S.carrier))}
    (hc : range (fun u => (c u : S.carrier)) = σ.range) (hρ : ¬ (ρ.comp c).Nullhomotopic)
    (hpunct : ∀ p ∈ P, ∀ W ∈ 𝓝 p, ∃ (x : (Pᶜ : Set S.carrier)) (l : Path x x),
      (∀ t, (l t : S.carrier) ∈ W) ∧
        ¬ (l.map L.inclusion.continuous).Homotopic (Path.refl (L.inclusion x)))
    (hA : ∀ (f : C(S.carrier, Circle)) (γ : C(Circle, (Pᶜ : Set S.carrier))),
      (L.inclusion.comp γ).Nullhomotopic →
        ((f.comp ⟨Subtype.val, continuous_subtype_val⟩).comp γ).Nullhomotopic) :
    ∃ (x : (Pᶜ : Set S.carrier)) (l : Path x x), (∀ t, (l t : S.carrier) ∈ U) ∧
      ¬ (l.map L.inclusion.continuous).Homotopic (Path.refl (L.inclusion x)) := by
  by_cases hPU : ∃ p ∈ P, p ∈ U
  · obtain ⟨p, hp, hpU⟩ := hPU
    exact hpunct p hp U (h.isOpen_left.mem_nhds hpU)
  push Not at hPU
  have hUP : ∀ y ∈ U, y ∈ (Pᶜ : Set S.carrier) := fun y hy hyP => hPU y hyP hy
  by_cases hcl : ∀ (x : U) (g : FundamentalGroup U x),
      abelianizedClass (FundamentalGroup.map (subtypeInclusion U) x g) = 0
  · obtain ⟨f, hf, -, hfr⟩ := h.exists_closedDisc S.orientation hcl
    have hfP : ∀ z, f z ∈ (Pᶜ : Set S.carrier) := fun z => by
      rcases hfr.subset (mem_range_self z) with hz | hz
      · exact hUP _ hz
      · obtain ⟨u, hu⟩ := hc.superset hz
        exact hu ▸ (c u).2
    let f' : C(closedBall (0 : ℂ) 1, (Pᶜ : Set S.carrier)) :=
      ⟨fun z => ⟨f z, hfP z⟩, hf.continuous.subtype_mk _⟩
    have hcf : ∀ u, (c u : S.carrier) ∈ range f := fun u =>
      hfr.superset (.inr (hc.subset (mem_range_self u)))
    let k : C(Circle, closedBall (0 : ℂ) 1) := (hf.toHomeomorph.symm : C(range f, _)).comp
      ⟨fun u => (⟨c u, hcf u⟩ : range f),
        (continuous_subtype_val.comp c.continuous).subtype_mk _⟩
    have hck : c = f'.comp k := ContinuousMap.ext fun u => Subtype.ext
      (congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply ⟨c u, hcf u⟩)).symm
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall _ _).contractibleSpace (nonempty_closedBall.2 zero_le_one)
    refine absurd ?_ hρ
    rw [hck]
    exact (((id_nullhomotopic _).comp_right f').comp_left k).comp_right ρ
  push Not at hcl
  obtain ⟨x, g, hg⟩ := hcl
  obtain ⟨f, hf⟩ := exists_circleMap_map_ne_one hg
  induction g using Path.Homotopic.Quotient.ind with | mk l₀ => ?_
  let l : Path (⟨x, hUP x x.2⟩ : (Pᶜ : Set S.carrier)) ⟨x, hUP x x.2⟩ :=
    ⟨⟨fun t => ⟨l₀ t, hUP _ (l₀ t).2⟩, by fun_prop⟩, Subtype.ext (by simp),
      Subtype.ext (by simp)⟩
  refine ⟨_, l, fun t => (l₀ t).2, fun hl => hf ?_⟩
  let v : C((Pᶜ : Set S.carrier), S.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  have hn : (L.inclusion.comp l.circleCurve).Nullhomotopic := by
    rw [comp_circleCurve_eq]
    exact nullhomotopic_circleCurve hl
  have h2 := hA f l.circleCurve hn
  rw [comp_circleCurve_eq] at h2
  exact Path.Homotopic.Quotient.eq.2 (homotopic_refl_of_nullhomotopic_circleCurve h2)

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- **A disc that moves the surface.**  A punctured surface that is not injective in its side and
has loops not null there near each puncture has a collared disc of the side such that its group
fixes no vertex of the tree of the disc. -/
theorem exists_disc_moving (x₀ : (Pᶜ : Set S.carrier))
    (hker : ¬ Injective (FundamentalGroup.map L.inclusion x₀))
    (hpunct : ∀ p ∈ P, ∀ W ∈ 𝓝 p, ∃ (x : (Pᶜ : Set S.carrier)) (l : Path x x),
      (∀ t, (l t : S.carrier) ∈ W) ∧
        ¬ (l.map L.inclusion.continuous).Homotopic (Path.refl (L.inclusion x))) :
    ∃ (C : TwoSidedCut L.side) (D : TwoSidedCut (Pᶜ : Set S.carrier))
      (hD : MapsTo L.inclusion D.surface C.surface),
      SimplyConnectedSpace C.surface ∧ D.surface = L.inclusion ⁻¹' C.surface ∧
        (∀ (s : D.surface) t,
          L.inclusion (D.collar (s, t)) = C.collar (⟨L.inclusion s, hD s.2⟩, t)) ∧
        IsPathConnected D.surface ∧
        ∀ w : Piece (L.inclusion x₀) C.surfaceᶜ,
          ∃ g ∈ (FundamentalGroup.map L.inclusion x₀).range, g • w ≠ w := by
  have := L.pathConnectedSpace
  have := L.locallyPathConnectedSpace
  have hloc := L.exists_nhds_loops_nullhomotopic
  have : LocallyPathConnectedSpace S.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have hPo : IsOpen (Pᶜ : Set S.carrier) := L.finite.isClosed.isOpen_compl
  have hcpre : IsPreconnected (Pᶜ : Set S.carrier) := by
    rw [compl_eq_univ_sdiff]
    exact Canon.isPreconnected_diff_finite
      (E := EuclideanSpace ℝ (Fin 2)) one_lt_rank isOpen_univ
      isPreconnected_univ L.finite
  have : PathConnectedSpace (Pᶜ : Set S.carrier) := isPathConnected_iff_pathConnectedSpace.1
    (hPo.isConnected_iff_isPathConnected.1 ⟨⟨x₀, x₀.2⟩, hcpre⟩)
  -- the disc of either case
  let v : C((Pᶜ : Set S.carrier), S.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨C, D, hD, σ, c, hSC, hDs, hcol, hcσ, hσr, hcr, hnull, hcase⟩ :
      ∃ (C : TwoSidedCut L.side) (D : TwoSidedCut (Pᶜ : Set S.carrier))
        (hD : MapsTo L.inclusion D.surface C.surface) (σ : SimpleClosedCurve (𝓡 2) S.carrier)
        (c : C(Circle, (Pᶜ : Set S.carrier))),
        SimplyConnectedSpace C.surface ∧ D.surface = L.inclusion ⁻¹' C.surface ∧
          (∀ (s : D.surface) t,
            L.inclusion (D.collar (s, t)) = C.collar (⟨L.inclusion s, hD s.2⟩, t)) ∧
          (∀ t : ℝ, (c (Circle.exp (2 * π * t)) : S.carrier) = σ t) ∧
          σ.range = Subtype.val '' D.surface ∧ range c = D.surface ∧ ¬ c.Nullhomotopic ∧
          ((∃ f : C(S.carrier, Circle), ¬ ((f.comp v).comp c).Nullhomotopic) ∨
            ∀ (f : C(S.carrier, Circle)) (γ : C(Circle, (Pᶜ : Set S.carrier))),
              (L.inclusion.comp γ).Nullhomotopic → ((f.comp v).comp γ).Nullhomotopic) := by
    by_cases hA : ∀ (f : C(S.carrier, Circle)) (γ : C(Circle, (Pᶜ : Set S.carrier))),
        (L.inclusion.comp γ).Nullhomotopic → ((f.comp v).comp γ).Nullhomotopic
    · obtain ⟨γ, -, hγ, hγ'⟩ := exists_circleMap_of_not_injective L.inclusion hker
      obtain ⟨C, D, hD, σ, c, hSC, hDs, hcol, hcσ, -, hcr, hσr, hn⟩ :=
        L.exists_disc (ContinuousMap.id _) hγ' hγ
      exact ⟨C, D, hD, σ, c, hSC, hDs, hcol, hcσ, hσr, hcr, hn, .inr hA⟩
    · push Not at hA
      obtain ⟨f, γ, hγ', hγ⟩ := hA
      obtain ⟨C, D, hD, σ, c, hSC, hDs, hcol, hcσ, -, hcr, hσr, hn⟩ :=
        L.exists_disc (f.comp v) hγ' hγ
      exact ⟨C, D, hD, σ, c, hSC, hDs, hcol, hcσ, hσr, hcr,
        fun h => hn (h.comp_right _), .inl ⟨f, hn⟩⟩
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have hrim : IsPathConnected D.surface := hcr ▸ isPathConnected_range c.continuous
  refine ⟨C, D, hD, hSC, hDs, hcol, hrim, fun w => ?_⟩
  have hDc : MapsTo L.inclusion D.surfaceᶜ C.surfaceᶜ := fun y hy hyC => hy (hDs ▸ hyC)
  let s : D.surface := ⟨c 1, hcr ▸ mem_range_self 1⟩
  let p : Quotient x₀ (s : (Pᶜ : Set S.carrier)) := qmk (PathConnectedSpace.somePath x₀ s)
  let e := Piece.of s.2 p
  have hσD : ∀ y : (Pᶜ : Set S.carrier), y ∈ D.surface → (y : S.carrier) ∈ σ.range :=
    fun y hy => hσr ▸ mem_image_of_mem _ hy
  have hoff : ∀ {t : ℝ}, t ≠ 0 → ∀ z : D.surface,
      (D.collar (z, t) : S.carrier) ∈ σ.rangeᶜ := fun {t} ht z hz => by
    obtain ⟨y, hy, hyz⟩ := hσr ▸ hz
    exact ht (D.collar_mem_surface_iff.1 (Subtype.ext hyz ▸ hy))
  by_cases hsep : IsPreconnected σ.rangeᶜ
  · -- a loop crosses the rim once
    obtain ⟨η, hη⟩ := exists_path_notMem L.finite D σ.isCompact_range.isClosed.isOpen_compl hsep
      (fun y hy => not_not.2 (hσD y hy)) (hoff (neg_ne_zero.2 one_ne_zero) s)
      (hoff one_ne_zero s)
    obtain ⟨g, hg⟩ := exists_smul_plus_eq_minus D s p η hη
    refine ⟨_, ⟨g, rfl⟩, forall_smul_ne_of_smul_eq_of_adj C hloc _
      (C.adj_ends hloc (Piece.map L.inclusion hD e)).symm ?_ w⟩
    rw [TwoSidedCut.plus, TwoSidedCut.minus, ← D.map_side C L.inclusion hD hDc hcol,
      ← D.map_side C L.inclusion hD hDc hcol, ← piece_map_smul]
    exact congrArg (Piece.map L.inclusion hDc) hg
  · obtain ⟨e₀, U, V, h⟩ := SimpleClosedCurve.exists_areSides S.orientation hsep
    have hA := hcase.resolve_left fun ⟨f, hf⟩ => hf
      (nullhomotopic_comp_of_areSides h f (v.comp c) hcσ)
    -- the halves of the collar lie on different sides
    have hR : ∀ I : Set ℝ, IsPreconnected I → (0 : ℝ) ∉ I →
        (fun q => (D.collar q : S.carrier)) '' (univ ×ˢ I) ⊆ U ∨
          (fun q => (D.collar q : S.carrier)) '' (univ ×ˢ I) ⊆ V := fun I hI h0 => by
      have hpre : IsPreconnected ((fun q => (D.collar q : S.carrier)) '' (univ ×ˢ I)) := by
        have : PreconnectedSpace D.surface :=
          isPreconnected_iff_preconnectedSpace.1 hrim.isConnected.isPreconnected
        exact (isPreconnected_univ.prod hI).image _
          (continuous_subtype_val.comp D.isOpenEmbedding.continuous).continuousOn
      refine isPreconnected_iff_subset_of_disjoint.1 hpre U V h.isOpen_left h.isOpen_right
        ?_ (by rw [h.disjoint.inter_eq, inter_empty])
      rintro _ ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
      exact h.union_eq.symm.subset (hoff (fun h' => h0 (h' ▸ ht)) z)
    have hboth : ∀ {U' V' : Set S.carrier} {e' : ℝ × ℝ → S.carrier}, σ.AreSides e' U' V' →
        ¬ ((fun q => (D.collar q : S.carrier)) '' (univ ×ˢ Iio 0) ⊆ V' ∧
          (fun q => (D.collar q : S.carrier)) '' (univ ×ˢ Ioi 0) ⊆ V') := by
      rintro U' V' e' h' ⟨h1, h2⟩
      have hopen : IsOpen (Subtype.val '' range D.collar) :=
        hPo.isOpenMap_subtype_val _ D.isOpenEmbedding.isOpen_range
      have hs : (s : S.carrier) ∈ closure U' := h'.closure_eq.symm.subset (.inr (hσD _ s.2))
      obtain ⟨_, ⟨_, ⟨⟨z, t⟩, rfl⟩, rfl⟩, hU⟩ := mem_closure_iff.1 hs _ hopen
        ⟨_, ⟨(s, 0), D.collar_zero s⟩, rfl⟩
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · exact disjoint_left.1 h'.disjoint hU (h1 ⟨(z, t), ⟨trivial, ht⟩, rfl⟩)
      · rw [D.collar_zero] at hU
        exact h'.left_subset hU (hσD _ z.2)
      · exact disjoint_left.1 h'.disjoint hU (h2 ⟨(z, t), ⟨trivial, ht⟩, rfl⟩)
    have hvert : ∀ {a : ℝ} (ha : a ≠ 0) {U' V' : Set S.carrier} {e' : ℝ × ℝ → S.carrier},
        σ.AreSides e' U' V' → (D.collar (s, a) : S.carrier) ∈ U' →
        ∃ g ∈ (FundamentalGroup.map L.inclusion x₀).range, g ≠ 1 ∧
          g • C.side ha (Piece.map L.inclusion hD e) = C.side ha (Piece.map L.inclusion hD e) := by
      intro a ha U' V' e' h' hmem
      obtain ⟨x, l, hl, hne⟩ := L.exists_loop_in_left h' (ContinuousMap.id _)
        (by rw [hσr, ← hcr, ← range_comp]; rfl) hnull hpunct hA
      have hAD : ∀ y : (Pᶜ : Set S.carrier), y ∈ D.surface → (y : S.carrier) ∉ U' :=
        fun y hy hyU => h'.left_subset hyU (hσD y hy)
      obtain ⟨η, hη⟩ := exists_path_notMem L.finite D h'.isOpen_left
        h'.isConnected_left.isPreconnected hAD hmem (by simpa using hl 0)
      obtain ⟨g, hg, hg1⟩ := exists_mem_stabilizer_map_ne_one D L.inclusion ha s p η hη l
        (fun t ht => hAD _ ht (hl t)) hne
      refine ⟨_, ⟨g, rfl⟩, hg1, ?_⟩
      rw [← D.map_side C L.inclusion hD hDc hcol, ← piece_map_smul]
      exact congrArg (Piece.map L.inclusion hDc) hg
    have hs1 : ∀ {t : ℝ} {I : Set ℝ}, t ∈ I →
        (D.collar (s, t) : S.carrier) ∈ (fun q => (D.collar q : S.carrier)) '' (univ ×ˢ I) :=
      fun ht => ⟨_, ⟨trivial, ht⟩, rfl⟩
    obtain ⟨⟨g, hg, hg1, hgu⟩, g', hg', hg1', hgv⟩ :
        (∃ g ∈ (FundamentalGroup.map L.inclusion x₀).range, g ≠ 1 ∧
          g • C.minus (Piece.map L.inclusion hD e) = C.minus (Piece.map L.inclusion hD e)) ∧
        ∃ g ∈ (FundamentalGroup.map L.inclusion x₀).range, g ≠ 1 ∧
          g • C.plus (Piece.map L.inclusion hD e) = C.plus (Piece.map L.inclusion hD e) := by
      rcases hR (Iio 0) isPreconnected_Iio self_notMem_Iio,
        hR (Ioi 0) isPreconnected_Ioi self_notMem_Ioi
        with ⟨hn | hn, hp | hp⟩
      · exact absurd ⟨hn, hp⟩ (hboth h.symm)
      · exact ⟨hvert _ h (hn (hs1 (mem_Iio.2 neg_one_lt_zero))),
          hvert _ h.symm (hp (hs1 (mem_Ioi.2 one_pos)))⟩
      · exact ⟨hvert _ h.symm (hn (hs1 (mem_Iio.2 neg_one_lt_zero))),
          hvert _ h (hp (hs1 (mem_Ioi.2 one_pos)))⟩
      · exact absurd ⟨hn, hp⟩ (hboth h)
    have hT := isFreeOnEdges_graph C hloc (x₀ := L.inclusion x₀)
    by_contra! hw
    exact (C.adj_ends hloc _).ne ((hT.eq_of_smul_eq hg1 hgu (hw g hg)).trans
      (hT.eq_of_smul_eq hg1' hgv (hw g' hg')).symm)

end LevelSide

end CyclicSurgery

end
