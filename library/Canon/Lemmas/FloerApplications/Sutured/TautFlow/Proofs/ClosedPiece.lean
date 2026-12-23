/-
A balanced sutured manifold as a piece of a closed three-manifold.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.Chains.Descent
import Canon.Bridge.Proofs.Sutured.PieceBridge.Taut
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.ChainsImage
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.DoubleEmbedding
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.PieceImage
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CutRetreat
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.LevelShift
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.Shrink

/-!
# A sutured manifold in a closed manifold

A connected balanced sutured manifold is a piece of its interior.  Pushed into the open part of
that piece it is carried into the double, which retracts onto the manifold, so discs retreat into
it; if spheres bound balls in the interior, chains of stages in it have bounded length.

## Main results

* `FarFloer.Sutured.TautFlow.exists_closedPiece`
-/

noncomputable section

open Set Filter Function Topology TopologicalSpace Canon.Sutured
open scoped Manifold ContDiff

namespace FarFloer.Sutured.TautFlow

variable {N : Type} [TopologicalSpace N]

/-- Discs retreat from a side into the side at a shrinking height. -/
theorem discsRetreat_of_isShrinkHeight {h : N → ℝ} {ε : ℝ}
    (hs : Canon.Chartwise.IsShrinkHeight h ε) :
    Canon.Chartwise.DiscsRetreat {x | 0 ≤ h x} {x | ε ≤ h x} := by
  obtain ⟨e, F, hF, he, -⟩ := hs
  refine .of_nullhomotopic fun γ γ' heq hnull => ?_
  let push : C({x | 0 ≤ h x}, {x | ε ≤ h x}) := ⟨fun x => ⟨e x, (he x).2 x.2⟩, by fun_prop⟩
  have h1 : γ.Homotopic (push.comp γ') := ⟨{
    toFun := fun q => ⟨F (q.1, γ q.2), (show ε ≤ h (γ q.2) from (γ q.2).2).trans (hF _ _)⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun z => Subtype.ext (F.apply_zero _)
    map_one_left := fun z => Subtype.ext ((F.apply_one _).trans (congrArg e (heq z))) }⟩
  obtain ⟨y, hy⟩ := hnull.comp_right push
  exact ⟨y, h1.trans hy⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : Sutured.SuturedManifold o}

/-- A connected balanced sutured manifold with irreducible interior whose pieces are taut is a
taut piece of a closed connected oriented manifold, into which discs retreat, with sutures on
every component of the edge and bounded chains of stages. -/
theorem exists_closedPiece [ConnectedSpace M] (hb : γ.IsBalanced)
    (hI : Canon.IsIrreducible ↥(Canon.manifoldInterior 3 M))
    (hP : ∀ (N : Type) [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
      (_ : Manifold.Orientation (𝓡 3) N) (P : Piece N) (e : M → N),
      γ.IsPieceModel P e → P.IsTaut) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : CompactSpace N)
      (_ : ConnectedSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (oN : Manifold.Orientation (𝓡 3) N)
      (P : Piece N) (e : M → N),
      γ.IsPieceModel P e ∧ P.IsTaut ∧ P.HasEdgeSutures ∧ P.side ≠ univ ∧
        Canon.Chartwise.DiscsRetreat univ P.side ∧ (∃ L, ∀ n, P.HasChain n → n ≤ L) ∧
        ∀ x, (𝓡∂ 3).IsInteriorPoint x → o.PreservesAt oN e x := by
  obtain ⟨N₀, _, _, _, _, _, _, o₀, P₀, e₀, hm, ⟨ψ⟩, -⟩ := γ.exists_pieceModel hb.tori_eq_empty
  obtain ⟨D, j, r, hj, hr, hrj, -, hjs, hconn⟩ := exists_retract_closed o.toOther
  have hbd : ((𝓡∂ 3).boundary M).Nonempty :=
    (hb.1 (Classical.arbitrary M)).mono inter_subset_right
  have : ConnectedSpace D.carrier := hconn inferInstance hbd
  have hinj : Injective e₀ := hm.isEmbedding.injective
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N₀
  have hbij : ∀ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      Injective L → Bijective L := fun L h => ⟨h, L.toLinearMap.injective_iff_surjective.1 h⟩
  -- the inverse of the model on the open piece
  set inv : N₀ → M := invFun e₀
  have hinv : ∀ x, inv (e₀ x) = x := leftInverse_invFun hinj
  have hpos : ∀ y, 0 < P₀.height y → e₀ (inv y) = y ∧ (𝓡∂ 3).IsInteriorPoint (inv y) := by
    intro y hy
    obtain ⟨x, rfl⟩ := hm.range_eq.ge (show y ∈ P₀.side from hy.le)
    refine ⟨by rw [hinv], ?_⟩
    rw [hinv]
    exact ((𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint x).resolve_right fun hx =>
      hy.ne' (hm.image_boundary.le (mem_image_of_mem e₀ hx))
  have hinvd : ∀ y, 0 < P₀.height y → IsLocalDiffeomorphAt (𝓡 3) (𝓡∂ 3) ∞ inv y := by
    intro y hy
    obtain ⟨hey, hint⟩ := hpos y hy
    have hl : IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡 3) ∞ e₀ (inv y) :=
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hint
        (Eventually.of_forall fun z => hm.contMDiff z)
        (hbij _ (hm.injective_mfderiv _))
    refine ⟨hl.localInverse, ?_, fun z hz =>
      (congrArg inv (hl.localInverse_right_inv hz).symm).trans (hinv _)⟩
    have h := hl.localInverse_mem_source
    rwa [hey] at h
  -- a push of the side into the open piece
  obtain ⟨δ₁, hδ₁, hdiff⟩ := P₀.isCompactSide.exists_diffeomorph_sub
  obtain ⟨δ₂, hδ₂, hshrink⟩ := P₀.isCompactSide.exists_shrink
  set ε := min δ₁ δ₂
  have hε : 0 < ε := lt_min hδ₁ hδ₂
  obtain ⟨Φ, hΦ⟩ := hdiff ε hε.le (min_le_left _ _)
  have hΦle : ∀ x, 0 ≤ P₀.height (Φ x) ↔ ε ≤ P₀.height x := fun x => by
    rw [le_iff_lt_or_eq, eq_comm, (hΦ x).1, (hΦ x).2, le_iff_lt_or_eq, sub_pos, sub_eq_zero,
      @eq_comm _ ε]
  have hTε : ∀ y, ε ≤ P₀.height (Φ.symm y) ↔ 0 ≤ P₀.height y := fun y => by
    rw [← hΦle, Φ.apply_symm_apply]
  set F : N₀ → D.carrier := fun y => j (inv (Φ.symm y))
  set U : Opens N₀ := ⟨{y | 0 < P₀.height (Φ.symm y)},
    isOpen_lt continuous_const (P₀.continuous_height.comp Φ.symm.continuous)⟩
  have hPU : P₀.side ⊆ U := fun y hy => hε.trans_le ((hTε y).2 hy)
  have hjd : ∀ x, (𝓡∂ 3).IsInteriorPoint x → IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡 3) ∞ j x :=
    fun x hx => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hx
      (by
        filter_upwards [((𝓡∂ 3).isOpen_interior (M := M) (n := ∞) (by simp)).mem_nhds hx] with z hz
        exact (hjs z hz).1)
      (hjs x hx).2.bijective
  have hFd : ∀ y ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F y := fun y hy =>
    ((Φ.symm.isLocalDiffeomorph y).comp _ _ (hinvd _ hy)).comp _ _ (hjd _ (hpos _ hy).2)
  set κ : U → D.carrier := fun y => F y
  have hκd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ κ := fun y =>
    (Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 3) (n := ∞) U y).comp _ _ (hFd y y.2)
  have hκe : IsOpenEmbedding κ :=
    .of_continuous_injective_isOpenMap hκd.contMDiff.continuous (fun a b hab => by
      have h := congrArg e₀ (hj.injective hab)
      rw [(hpos _ a.2).1, (hpos _ b.2).1] at h
      exact Subtype.ext (Φ.symm.injective h)) hκd.isOpenMap
  obtain ⟨Q, hQf, hQside, hQnear⟩ := exists_piece_image (P := P₀) U hPU hκd hκe
  -- the model
  set e : M → D.carrier := fun x => F (e₀ x)
  have hmem : ∀ x, e₀ x ∈ P₀.side := fun x => hm.range_eq.le (mem_range_self x)
  have hed : ∀ x, MDifferentiableAt (𝓡∂ 3) (𝓡 3) e₀ x := fun x =>
    (hm.contMDiff x).mdifferentiableAt (by simp)
  have hat : ∀ x, Q.height (e x) = P₀.height (e₀ x) ∧ Q.sign (e x) = P₀.sign (e₀ x) :=
    fun x => (hQnear ⟨e₀ x, hPU (hmem x)⟩ (hmem x)).self_of_nhds
  have hec : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ e := fun x =>
    (hFd _ (hPU (hmem x))).contMDiffAt.comp x (hm.contMDiff x)
  have heinj : Injective e := fun a b hab => hinj (congrArg Subtype.val (hκe.injective
    (show κ ⟨e₀ a, hPU (hmem a)⟩ = κ ⟨e₀ b, hPU (hmem b)⟩ from hab)))
  have hmQ : γ.IsPieceModel Q e :=
    { contMDiff := hec
      injective_mfderiv := fun x => by
        rw [show e = F ∘ e₀ from rfl, mfderiv_comp x
          ((hFd _ (hPU (hmem x))).contMDiffAt.mdifferentiableAt (by simp)) (hed x)]
        exact ((hFd _ (hPU (hmem x))).mfderivToContinuousLinearEquiv (by simp)).injective.comp
          (hm.injective_mfderiv x)
      isEmbedding := (hec.continuous.isClosedEmbedding heinj).isEmbedding
      range_eq := by
        rw [hQside]
        ext z
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨⟨e₀ x, hPU (hmem x)⟩, hmem x, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          obtain ⟨x, hx⟩ := hm.range_eq.ge hy
          exact ⟨x, show F (e₀ x) = F y by rw [hx]⟩
      image_boundary := by
        ext z
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact (hat x).1.trans (hm.image_boundary.le (mem_image_of_mem e₀ hx))
        · intro hz
          obtain ⟨y, hy, rfl⟩ := hQside.le (show z ∈ Q.side from Eq.ge hz)
          obtain ⟨x, hx, hxy⟩ := hm.image_boundary.ge
            (show (y : N₀) ∈ P₀.edge from (hQnear y hy).self_of_nhds.1.symm.trans hz)
          exact ⟨x, hx, show F (e₀ x) = F y by rw [hxy]⟩
      sign_collar := fun i p => (hat _).2.trans (hm.sign_collar i p)
      one_le_sign := fun x hx => (hm.one_le_sign x hx).trans_eq (hat x).2.symm
      sign_le_neg_one := fun x hx => (hat x).2.trans_le (hm.sign_le_neg_one x hx)
      filled_eq := hQf }
  -- one sign for the orientation
  set oD := Manifold.Orientation.ofOther D.orientation
  have hsign : ∀ x, (𝓡∂ 3).IsInteriorPoint x →
      o.PreservesAt oD e x ∨ o.PreservesAt (-oD) e x := fun x _ =>
    o.preservesAt_or_neg oD (hbij _ (hmQ.injective_mfderiv x))
  obtain ⟨oN, hoN⟩ : ∃ oN : Manifold.Orientation (𝓡 3) D.carrier,
      ∀ x, (𝓡∂ 3).IsInteriorPoint x → o.PreservesAt oN e x := by
    have hiM : Canon.manifoldInterior 3 M = (𝓡∂ 3).interior M := by
      rw [← ModelWithCorners.compl_boundary, ← Canon.manifoldBoundary_eq_boundary]
      exact (compl_compl _).symm
    have hint : IsPreconnected ((𝓡∂ 3).interior M) :=
      hiM ▸ isPreconnected_iff_preconnectedSpace.2
        (ψ.surjective.denseRange.preconnectedSpace ψ.continuous)
    obtain ⟨x₀, hx₀⟩ : ∃ x₀, (𝓡∂ 3).IsInteriorPoint x₀ := by
      obtain ⟨y⟩ := ‹ConnectedSpace N₀›.toNonempty
      obtain ⟨x, hx⟩ := ψ y
      exact ⟨x, hiM.le hx⟩
    have hall : ∀ oN : Manifold.Orientation (𝓡 3) D.carrier, o.PreservesAt oN e x₀ →
        (∀ x, (𝓡∂ 3).IsInteriorPoint x → o.PreservesAt oN e x ∨ o.PreservesAt (-oN) e x) →
        ∀ x, (𝓡∂ 3).IsInteriorPoint x → o.PreservesAt oN e x := by
      intro oN h₀ hor x hx
      by_contra hne
      have hopen : ∀ o' : Manifold.Orientation (𝓡 3) D.carrier,
          IsOpen {z | o.PreservesAt o' e z} := fun o' => isOpen_iff_eventually.2 fun z hz =>
        hz.eventually ((hec z).of_le (by simp))
      obtain ⟨z, -, hz, hz'⟩ := hint _ _ (hopen oN) (hopen (-oN)) (fun z hz => hor z hz)
        ⟨x₀, hx₀, h₀⟩ ⟨x, hx, (hor x hx).resolve_left hne⟩
      exact hz.not_neg hz'
    rcases hsign x₀ hx₀ with h | h
    · exact ⟨oD, hall oD h hsign⟩
    · have hneg : - -oD = oD := by
        show Manifold.Orientation.neg (Manifold.Orientation.neg oD) = oD
        generalize oD = p
        cases p
        simp only [Manifold.Orientation.neg, Manifold.Orientation.mk.injEq]
        rename_i f _
        funext x
        generalize f x = X
        exact _root_.neg_neg X
      exact ⟨-oD, hall (-oD) h fun x hx => (hsign x hx).symm.imp id fun h' => hneg.symm ▸ h'⟩
  refine ⟨D.carrier, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, oN, Q, e, hmQ, hP D.carrier oN Q e hmQ, hmQ.hasEdgeSutures hb, ?_, ?_, ?_, hoN⟩
  · intro hu
    obtain ⟨x, hx⟩ := hbd
    obtain ⟨y, -, hy⟩ := hQside.le (hu.ge (mem_univ (j x)))
    exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint x).1
      (hj.injective hy ▸ (hpos _ y.2).2) hx
  · intro f hf _ hfS
    have hrim : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ∃ u, ε ≤ P₀.height u ∧ f z = j (inv u) := by
      intro z hz
      obtain ⟨y, hy, hyz⟩ := hQside.le (hfS hz)
      exact ⟨Φ.symm y, (hTε y).2 hy, hyz.symm⟩
    obtain ⟨g, hg, hgε, hge⟩ := discsRetreat_of_isShrinkHeight
      (hshrink ε hε.le (min_le_right _ _)) (fun z => e₀ (r (f z)))
      ((hm.contMDiff.continuous.comp hr).comp_continuousOn hf) (fun z _ => hmem _) fun z hz => by
        obtain ⟨u, hu, huz⟩ := hrim z hz
        show ε ≤ P₀.height (e₀ (r (f z)))
        rw [huz, hrj, (hpos u (hε.trans_le hu)).1]
        exact hu
    have hback : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, e₀ (inv (g z)) = g z := fun z hz =>
      (hpos _ (hε.trans_le (hgε hz))).1
    refine ⟨fun z => j (inv (g z)), hj.continuous.comp_continuousOn
      (hm.isEmbedding.isInducing.continuousOn_iff.2 (hg.congr hback)), fun z hz => ?_,
      fun z hz => ?_⟩
    · refine hQside.ge ⟨⟨Φ (g z), ?_⟩, (hΦle _).2 (hgε hz), ?_⟩
      · exact hPU ((hΦle _).2 (hgε hz))
      · show j (inv (Φ.symm (Φ (g z)))) = _
        rw [Φ.symm_apply_apply]
    · obtain ⟨u, -, huz⟩ := hrim z hz
      show j (inv (g z)) = f z
      rw [hge hz, hinv, huz, hrj]
  · have hU : (U : Set N₀) = Φ '' {y | 0 < P₀.height y} := by
      ext y
      exact ⟨fun hy => ⟨Φ.symm y, hy, Φ.apply_symm_apply y⟩, by
        rintro ⟨x, hx, rfl⟩
        show 0 < P₀.height (Φ.symm (Φ x))
        rwa [Φ.symm_apply_apply]⟩
    let θ : Canon.manifoldInterior 3 M ≃ₜ U :=
      ((hm.isEmbedding.homeomorphImage _).trans
        (Homeomorph.setCongr hm.image_manifoldInterior)).trans
        ((Φ.toHomeomorph.image _).trans (Homeomorph.setCongr hU.symm))
    have : ConnectedSpace U :=
      have := ψ.surjective.connectedSpace ψ.continuous
      θ.surjective.connectedSpace θ.continuous
    have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) U
    obtain ⟨L, hL⟩ := exists_forall_length_le_image
      (Canon.Chartwise.spheresBoundBalls_of_isIrreducible (o₀.restrictOpens U).toOther ⊤
        (hI.of_homeomorph
          (θ.trans (Homeomorph.Set.univ U).symm)))
      hκd hκe (IsEmbedding.subtypeVal.isInducing.isCompact_preimage' P₀.isCompact_side
        (by simpa using hPU))
    exact ⟨L, fun n ⟨s, g, hs, hsQ⟩ => hL s g n hs (hsQ.trans hQside.le)⟩

end FarFloer.Sutured.TautFlow

end
