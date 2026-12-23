/-
Spheres crossing a wall whose null loops are null in it bound balls if spheres off the wall do.
-/
import Canon.Bridge.Proofs.CassonGordon.CutAndPaste.DiscBox
import Canon.Bridge.Proofs.Waldhausen.InnermostFilling
import Canon.Lemmas.Jordan.InnermostDisc
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.BallUnion

/-!
# Cut and paste along a wall

Let a regular wall cut an open set into two sides, so that loops of the wall in a given open set
which bound singular discs in a side bound them in the wall, and spheres in either side bound
balls in the manifold.  Then so does a sphere of the whole set meeting the wall in that open set.

The sphere is made to cross the wall.  An innermost circle of the sphere bounds a disc on one
side, so a disc in the wall, and a circle innermost there has a box, along which the sphere is cut
into two spheres with fewer circles.

## Main results

* `CassonGordon.boundsSmoothBallIn_of_cut`
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

open WaldhausenSphere

/-- Finitely many disjoint circles inside a disc have one bounding a disc there free of all. -/
theorem exists_innermost_circle {X : Type*} [TopologicalSpace X] [T2Space X] {D : ℂ → X}
    (hD : IsDiscMap D) {F : Set (Set X)} (hfin : F.Finite) (hne : F.Nonempty)
    (hcirc : ∀ Q ∈ F, ∃ γ : C(Circle, X), Injective γ ∧ range γ = Q)
    (hd : F.PairwiseDisjoint id) (hsub : ∀ Q ∈ F, Q ⊆ D '' ball 0 1) :
    ∃ e : ℂ → X, IsDiscMap e ∧ e '' sphere 0 1 ∈ F ∧ e '' closedBall 0 1 ⊆ D '' ball 0 1 ∧
      Disjoint (e '' ball 0 1) (⋃₀ F) := by
  classical
  have := hfin.to_subtype
  have := hne.to_subtype
  obtain ⟨n, hn⟩ : ∃ n, Nat.card F = n + 1 := ⟨_, (Nat.succ_pred Nat.card_pos.ne').symm⟩
  let E : Fin (n + 1) ≃ F := (finCongr hn.symm).trans (Finite.equivFin F).symm
  let q := invFunOn D (closedBall 0 1)
  have hq : ∀ Q ∈ F, ∀ y ∈ Q, q y ∈ ball (0 : ℂ) 1 ∧ D (q y) = y := fun Q hQ y hy => by
    obtain ⟨z, hz, rfl⟩ := hsub Q hQ hy
    have : q (D z) = z := hD.injOn.leftInvOn_invFunOn (ball_subset_closedBall hz)
    exact ⟨by rwa [this], by rw [this]⟩
  have hqc : ContinuousOn q (D '' closedBall 0 1) :=
    continuousOn_invFunOn (isCompact_closedBall _ _) hD.continuousOn hD.injOn
  obtain ⟨i, p, hp, hpi, hps, hpb, hfree⟩ := Jordan.exists_innermost_disc
    (K := fun i => q '' (E i : Set X))
    (fun i => by
      obtain ⟨γ, hγ, hγr⟩ := hcirc _ (E i).2
      have hm : ∀ u, γ u ∈ (E i : Set X) := fun u => hγr ▸ mem_range_self u
      refine ⟨fun u => q (γ u), hqc.comp_continuous γ.continuous fun u =>
        image_mono ball_subset_closedBall (hsub _ (E i).2 (hm u)), fun u v h => hγ ?_, ?_⟩
      · rw [← (hq _ (E i).2 _ (hm u)).2, ← (hq _ (E i).2 _ (hm v)).2, show q (γ u) = q (γ v) from h]
      · rw [show (fun u => q (γ u)) = q ∘ γ from rfl, range_comp, hγr])
    (fun a b hab => disjoint_left.2 fun w ⟨y, hy, hyw⟩ ⟨y', hy', hyw'⟩ =>
      disjoint_left.1 (hd (E a).2 (E b).2 fun h => hab (E.injective (Subtype.ext h))) hy (by
        rwa [← (hq _ (E a).2 y hy).2, hyw, ← hyw', (hq _ (E b).2 y' hy').2]))
    fun i => by
      rintro _ ⟨y, hy, rfl⟩
      exact (hq _ (E i).2 y hy).1
  have hpc : MapsTo p (closedBall 0 1) (closedBall 0 1) := fun z hz =>
    ball_subset_closedBall (hpb (mem_image_of_mem p hz))
  refine ⟨D ∘ p, ⟨hD.continuousOn.comp hp hpc, hD.injOn.comp hpi hpc⟩, ?_, ?_, ?_⟩
  · rw [image_comp, hps, image_image, image_congr fun y hy => (hq _ (E i).2 y hy).2, image_id']
    exact (E i).2
  · rw [image_comp]
    exact image_mono hpb
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨Q, hQ, hzQ⟩
    obtain ⟨k, hk⟩ := E.surjective ⟨Q, hQ⟩
    have hk' : p z ∈ q '' (E k : Set X) := by
      rw [hk]
      exact ⟨D (p z), hzQ, hD.injOn.leftInvOn_invFunOn (hpc (ball_subset_closedBall hz))⟩
    rcases eq_or_ne k i with rfl | hki
    · rw [← hps] at hk'
      obtain ⟨w, hw, he⟩ := hk'
      rw [hpi (sphere_subset_closedBall hw) (ball_subset_closedBall hz) he] at hw
      exact (mem_ball_zero_iff.1 hz).ne (mem_sphere_zero_iff_norm.1 hw)
    · exact disjoint_left.1 (hfree k hki) (mem_image_of_mem p (ball_subset_closedBall hz)) hk'

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N]

omit [T2Space N] in
/-- A point of a sphere off a closed set has a disc about it in the sphere off the set. -/
private theorem exists_disc_off {Z K : Set N} (hZ : IsLevelSphere Z) (hK : IsClosed K) {y : N}
    (hy : y ∈ Z) (hyK : y ∉ K) :
    ∃ g : ℂ → N, IsDiscMap g ∧ MapsTo g (closedBall 0 1) Z ∧
      Disjoint (g '' closedBall 0 1) K := by
  obtain ⟨eZ⟩ := hZ.nonempty_homeomorph
  let π : TwoSphere → N := fun u => eZ.symm u
  have hπ : Continuous π := continuous_subtype_val.comp eZ.symm.continuous
  obtain ⟨e, he⟩ := hasPlaneCharts_sphere (eZ ⟨y, hy⟩)
  obtain ⟨r, hr, hsub⟩ : ∃ r > 0,
      closedBall (e (eZ ⟨y, hy⟩)) r ⊆ e.target ∩ e.symm ⁻¹' (π ⁻¹' Kᶜ) :=
    Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem (e.open_target.mem_nhds (e.map_source he))
      ((e.continuousAt_symm (e.map_source he)).preimage_mem_nhds
        ((hK.isOpen_compl.preimage hπ).mem_nhds (by
          rw [e.left_inv he]
          show π (eZ ⟨y, hy⟩) ∈ Kᶜ
          simp only [π, eZ.symm_apply_apply]
          exact hyK))))
  have hb : MapsTo (fun z : ℂ => e (eZ ⟨y, hy⟩) + r • z) (closedBall 0 1)
      (closedBall (e (eZ ⟨y, hy⟩)) r) := fun z hz => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hz)
  refine ⟨fun z => π (e.symm (e (eZ ⟨y, hy⟩) + r • z)),
    ⟨hπ.comp_continuousOn (e.continuousOn_symm.comp (by fun_prop) fun z hz => (hsub (hb hz)).1),
      fun a ha b hb' h => ?_⟩, fun z _ => (eZ.symm _).2, ?_⟩
  · have h1 := e.symm.injOn (hsub (hb ha)).1 (hsub (hb hb')).1
      (eZ.symm.injective (Subtype.ext h))
    exact smul_right_injective ℂ hr.ne' (add_left_cancel h1)
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (hsub (hb hz)).2

variable [CompactSpace N] [IsManifold (𝓡 3) ∞ N]

/-- A sphere crossing the wall at finitely many circles bounds a ball. -/
private theorem boundsSmoothBallIn_of_crossing {U A B V W : Set N} {φ : N → ℝ}
    (hU : IsOpen U) (hA : IsOpen A) (hB : IsOpen B) (hV : IsOpen V) (hAB : Disjoint A B)
    (hφ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ V)
    (hreg : ∀ x ∈ V, φ x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) φ x ≠ 0)
    (hcover : U = A ∪ B ∪ {x | x ∈ V ∧ φ x = 0})
    (hdA : ∀ x ∈ V, φ x = 0 → x ∉ A) (hdB : ∀ x ∈ V, φ x = 0 → x ∉ B)
    (hfA : Fillable (A ∪ {x | x ∈ V ∧ φ x = 0}) {x | x ∈ V ∧ φ x = 0}
      ({x | x ∈ V ∧ φ x = 0} ∩ W))
    (hfB : Fillable (B ∪ {x | x ∈ V ∧ φ x = 0}) {x | x ∈ V ∧ φ x = 0}
      ({x | x ∈ V ∧ φ x = 0} ∩ W))
    (hbA : BallsIn A) (hbB : BallsIn B) (n : ℕ) :
    ∀ Z : Set N, IsLevelSphere Z → Z ⊆ U → Z ∩ {x | x ∈ V ∧ φ x = 0} ⊆ W →
      (∀ x ∈ Z, x ∈ V → φ x = 0 → Crosses φ Z x) →
      (connectedComponentIn (Z ∩ {x | x ∈ V ∧ φ x = 0}) ''
        (Z ∩ {x | x ∈ V ∧ φ x = 0})).ncard = n → BoundsSmoothBallIn univ Z := by
  set S := {x | x ∈ V ∧ φ x = 0} with hSdef
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Z hZ hZU hZW hcross hn
  set K := Z ∩ S with hKdef
  have hSoff : ∀ x ∈ S, x ∉ A ∪ B := fun x hx =>
    fun h => h.elim (hdA x hx.1 hx.2) (hdB x hx.1 hx.2)
  have hoff : ∀ x ∈ Z, x ∉ S → x ∈ A ∪ B := fun x hx hxS =>
    ((hcover ▸ hZU) hx).resolve_right hxS
  have hK : IsCompact K := by
    rw [show K = Z \ (A ∪ B) from Set.ext fun x => ⟨fun h => ⟨h.1, hSoff x h.2⟩,
      fun h => ⟨h.1, by_contra fun hx => h.2 (hoff x h.1 hx)⟩⟩]
    exact hZ.isCompact.diff (hA.union hB)
  rcases K.eq_empty_or_nonempty with hK0 | ⟨x₀, hx₀⟩
  · exact (hbA.union hbB hA hB hAB) Z hZ fun x hx =>
      hoff x hx fun h => (eq_empty_iff_forall_notMem.1 hK0) x ⟨hx, h⟩
  set F := connectedComponentIn K '' K
  have harcs := hasArcs_inter_wall hZ hV hφ hK hcross
  have hfin : F.Finite := finite_image_connectedComponentIn hK harcs
  have hcirc : ∀ Q ∈ F, ∃ γ : C(Circle, N), Injective γ ∧ range γ = Q := by
    rintro _ ⟨x, hx, rfl⟩
    exact exists_circle_range_eq hK harcs hx
  have hd : F.PairwiseDisjoint id := by
    rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ hne
    exact disjoint_left.2 fun w hwx hwy =>
      hne ((connectedComponentIn_eq hwx).trans (connectedComponentIn_eq hwy).symm)
  have hFK : ∀ Q ∈ F, Q ⊆ K := by
    rintro _ ⟨x, -, rfl⟩
    exact connectedComponentIn_subset K x
  have hFc : ∀ Q ∈ F, IsPreconnected Q := by
    rintro _ ⟨x, -, rfl⟩
    exact isPreconnected_connectedComponentIn
  have hFU : ∀ x ∈ K, ∃ Q ∈ F, x ∈ Q := fun x hx =>
    ⟨_, mem_image_of_mem _ hx, mem_connectedComponentIn hx⟩
  -- an innermost circle on the sphere is null in the wall
  obtain ⟨y, hy, hy0⟩ := (hcross x₀ hx₀.1 hx₀.2.1 hx₀.2.2).exists_ne_zero
  obtain ⟨g, hg, hgZ, hgK⟩ := exists_disc_off hZ hK.isClosed hy fun h => hy0 h.2.2
  obtain ⟨eZ⟩ := hZ.nonempty_homeomorph
  obtain ⟨D, hD, -, hDb⟩ := exists_compl_disc eZ hg hgZ
  obtain ⟨e, he, heF, heD, hefree⟩ := exists_innermost_circle hD hfin
    ⟨_, mem_image_of_mem _ hx₀⟩ hcirc hd fun Q hQ x hx =>
      hDb.superset ⟨(hFK Q hQ hx).1, fun h => disjoint_left.1 hgK h (hFK Q hQ hx)⟩
  have heZ : MapsTo e (closedBall 0 1) Z := fun z hz =>
    (hDb.subset (heD (mem_image_of_mem e hz))).1
  have hew : MapsTo e (sphere 0 1) (S ∩ W) := fun z hz => by
    have := hFK _ heF (mem_image_of_mem e hz)
    exact ⟨this.2, hZW this⟩
  have heoff : e '' ball 0 1 ⊆ A ∪ B := by
    rintro _ ⟨z, hz, rfl⟩
    have hzZ := heZ (ball_subset_closedBall hz)
    refine hoff _ hzZ fun h => disjoint_left.1 hefree (mem_image_of_mem e hz) ?_
    obtain ⟨Q, hQ, hzQ⟩ := hFU _ ⟨hzZ, h⟩
    exact ⟨Q, hQ, hzQ⟩
  have hcase : ∀ {P : Set N}, e '' ball 0 1 ⊆ P → MapsTo e (closedBall 0 1) (P ∪ S) :=
    fun hP z hz => by
      rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
      exacts [Or.inl (hP (mem_image_of_mem e (mem_ball_zero_iff.2 h))),
        Or.inr (hew (mem_sphere_zero_iff_norm.2 h)).1]
  obtain ⟨H, hH, hHS, hHe⟩ : ∃ H, ContinuousOn H (closedBall 0 1) ∧
      MapsTo H (closedBall 0 1) S ∧ EqOn H e (sphere 0 1) := by
    rcases ((convex_ball (0 : ℂ) 1).isPreconnected.image e
        (he.continuousOn.mono ball_subset_closedBall)).subset_or_subset hA hB hAB heoff with h | h
    exacts [hfA e he.continuousOn (hcase h) hew, hfB e he.continuousOn (hcase h) hew]
  obtain ⟨G₀, hG₀, hG₀S, hG₀r, O₀, hO₀, hO₀e⟩ := exists_isDiscMap_level
    (hasPlaneCharts_wall hV hφ hreg) hH hHS fun a ha b hb h => by
      rw [hHe ha, hHe hb] at h
      exact he.injOn (sphere_subset_closedBall ha) (sphere_subset_closedBall hb) h
  rw [hHe.image_eq] at hG₀r
  -- a circle innermost in the wall
  obtain ⟨G, hG, hGS, hGF, hGb⟩ : ∃ G : ℂ → N, IsDiscMap G ∧ MapsTo G (closedBall 0 1) S ∧
      G '' sphere 0 1 ∈ F ∧ Disjoint (G '' ball 0 1) Z := by
    set F₀ := {Q ∈ F | Q ⊆ G₀ '' ball 0 1}
    have hinside : ∀ x ∈ Z, x ∈ G₀ '' ball 0 1 → ∃ Q ∈ F₀, x ∈ Q := by
      rintro x hx hxb
      obtain ⟨Q, hQ, hxQ⟩ := hFU x ⟨hx, hG₀S.image_subset (image_mono ball_subset_closedBall hxb)⟩
      refine ⟨Q, ⟨hQ, fun w hw => ?_⟩, hxQ⟩
      have hne : Q ≠ e '' sphere 0 1 := by
        rintro rfl
        rw [← hG₀r] at hxQ
        obtain ⟨a, ha, hae⟩ := hxQ
        obtain ⟨b, hb, hbe⟩ := hxb
        rw [hG₀.injOn (sphere_subset_closedBall ha) (ball_subset_closedBall hb)
          (hae.trans hbe.symm)] at ha
        exact (mem_ball_zero_iff.1 hb).ne (mem_sphere_zero_iff_norm.1 ha)
      have hball : G₀ '' ball 0 1 = O₀ ∩ S := by
        rw [hO₀e, ← hG₀.injOn.image_sdiff_subset sphere_subset_closedBall,
          closedBall_sdiff_sphere]
      by_contra hw'
      have hrim : ∀ u ∈ Q, u ∈ G₀ '' closedBall 0 1 → u ∈ O₀ ∩ S := fun u hu h => by
        rw [hO₀e]
        exact ⟨h, fun h' => disjoint_left.1 (hd hQ heF hne) hu (hG₀r ▸ h')⟩
      obtain ⟨u, hu, hu1, hu2⟩ := hFc Q hQ O₀ (G₀ '' closedBall 0 1)ᶜ hO₀
        hG₀.isCompact_image.isClosed.isOpen_compl
        (fun u hu => (em (u ∈ G₀ '' closedBall 0 1)).imp (fun h => (hrim u hu h).1) id)
        ⟨x, hxQ, (hball.le hxb).1⟩
        ⟨w, hw, fun h => hw' (hball.ge (hrim w hw h))⟩
      exact hu2 (image_mono ball_subset_closedBall (hball.ge ⟨hu1, (hFK Q hQ hu).2⟩))
    rcases F₀.eq_empty_or_nonempty with h0 | hne
    · refine ⟨G₀, hG₀, hG₀S, hG₀r ▸ heF, disjoint_left.2 fun x hx hxZ => ?_⟩
      obtain ⟨Q, hQ, -⟩ := hinside x hxZ hx
      exact (eq_empty_iff_forall_notMem.1 h0) Q hQ
    · obtain ⟨G, hG, hGF, hGD, hGfree⟩ := exists_innermost_circle hG₀
        (hfin.subset fun Q hQ => hQ.1) hne (fun Q hQ => hcirc Q hQ.1)
        (hd.subset fun Q hQ => hQ.1) fun Q hQ => hQ.2
      refine ⟨G, hG, fun z hz => hG₀S.image_subset
        (image_mono ball_subset_closedBall (hGD (mem_image_of_mem G hz))), hGF.1,
        disjoint_left.2 fun x hx hxZ => ?_⟩
      obtain ⟨Q, hQ, hxQ⟩ := hinside x hxZ (hGD (image_mono ball_subset_closedBall hx))
      exact disjoint_left.1 hGfree hx ⟨Q, hQ, hxQ⟩
  have hrest : IsClosed (K \ G '' sphere 0 1) := by
    have e1 : K \ G '' sphere 0 1 = ⋃ Q ∈ F \ {G '' sphere 0 1}, Q := by
      ext x
      simp only [mem_iUnion, exists_prop, Set.mem_sdiff, mem_singleton_iff]
      constructor
      · rintro ⟨hx, hxr⟩
        obtain ⟨Q, hQ, hxQ⟩ := hFU x hx
        exact ⟨Q, ⟨hQ, fun h => hxr (h ▸ hxQ)⟩, hxQ⟩
      · rintro ⟨Q, ⟨hQ, hne⟩, hxQ⟩
        exact ⟨hFK Q hQ hxQ, disjoint_left.1 (hd hQ hGF hne) hxQ⟩
    rw [e1]
    refine (hfin.subset sdiff_subset).isClosed_biUnion fun Q hQ => ?_
    obtain ⟨γ, -, rfl⟩ := hcirc Q hQ.1
    exact (isCompact_range γ.continuous).isClosed
  obtain ⟨κ, ε, hε, hκ, hκ', hbox, hκU, hcyl, hwall, hκrim⟩ := exists_discBox hZ hV hφ hreg hK
    hcross hG hGS ((hFK _ hGF).trans inter_subset_left) hGb hrest hU
    (hGS.image_subset.trans fun x hx => hcover.superset (Or.inr hx))
  obtain ⟨P, Q, hP, hQ, hPQ, hZe, hPb, hQb, hPL, hQL⟩ :=
    hZ.exists_cappedHalves hε hκ hκ' hbox hcyl
  set C := κ '' Alexander.cylinder (Icc (-2) 2)
  have hcylbox : ∀ p ∈ Alexander.cylinder (Icc (-2 : ℝ) 2), p ∈ Alexander.cutBox ε := fun p hp =>
    Alexander.mem_cutBox hε.le hp.1.le (by linarith [hp.2.1]) (by linarith [hp.2.2])
  have hCK : ∀ x ∈ C, x ∈ S → x ∈ G '' sphere 0 1 := by
    rintro _ ⟨p, hp, rfl⟩ hxS
    exact hκrim ▸ mem_image_of_mem κ ⟨hp.1, (hwall p (hcylbox p hp)).1 hxS⟩
  have hCc : IsClosed C := by
    have : Alexander.cylinder (Icc (-2 : ℝ) 2) = sphere (0 : ℂ) 1 ×ˢ Icc (-2 : ℝ) 2 := by
      ext p; simp [Alexander.cylinder]
    refine (IsCompact.image_of_continuousOn ?_ (κ.continuousOn.mono fun p hp =>
      hbox (hcylbox p hp))).isClosed
    rw [this]
    exact (isCompact_sphere 0 1).prod isCompact_Icc
  -- each capped half has fewer circles
  have key : ∀ (P Q : Set N) (T : Set (ℂ × ℝ)), IsCompact Q → IsCompact P → Disjoint P Q →
      Z = P ∪ C ∪ Q → Disjoint P (G '' sphere 0 1) → IsLevelSphere (P ∪ κ '' T) →
      (∀ p ∈ T, p ∈ Alexander.cutBox ε ∧ p.2 ≠ 0) →
      BoundsSmoothBallIn univ (P ∪ κ '' T) := by
    intro P Q T hQc hPc hPQ hZe hPr hL hT
    have hTS : ∀ x ∈ κ '' T, x ∉ S := by
      rintro _ ⟨p, hp, rfl⟩ hxS
      exact (hT p hp).2 ((hwall p (hT p hp).1).1 hxS)
    have hPZ : P ⊆ Z := hZe ▸ subset_union_left.trans subset_union_left
    have hK' : (P ∪ κ '' T) ∩ S = K ∩ P := by
      ext x
      exact ⟨fun ⟨h, hxS⟩ => h.elim (fun h => ⟨⟨hPZ h, hxS⟩, h⟩) fun h => absurd hxS (hTS x h),
        fun ⟨h, hxP⟩ => ⟨Or.inl hxP, h.2⟩⟩
    have hcomp : ∀ x ∈ K ∩ P,
        connectedComponentIn K x ∈ F \ {G '' sphere 0 1} ∧
          connectedComponentIn (K ∩ P) x = connectedComponentIn K x := by
      rintro x ⟨hx, hxP⟩
      have hne : connectedComponentIn K x ≠ G '' sphere 0 1 := fun h =>
        disjoint_left.1 hPr hxP (h ▸ mem_connectedComponentIn hx)
      have hmem : connectedComponentIn K x ∈ F := mem_image_of_mem _ hx
      refine ⟨⟨hmem, hne⟩, (connectedComponentIn_mono x inter_subset_left).antisymm ?_⟩
      refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hx) (subset_inter (connectedComponentIn_subset K x) ?_)
      have hcov : connectedComponentIn K x ⊆ P ∪ Q := fun w hw => by
        have hwK := connectedComponentIn_subset K x hw
        rcases hZe.subset hwK.1 with (h | h) | h
        · exact Or.inl h
        · exact absurd (hCK w h hwK.2) (disjoint_left.1 (hd hmem hGF hne) hw)
        · exact Or.inr h
      refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn
        P Q hPc.isClosed hQc.isClosed hcov (by rw [hPQ.inter_eq, inter_empty])).resolve_right
        fun h => disjoint_left.1 hPQ hxP (h (mem_connectedComponentIn hx))
    refine ih _ ?_ (P ∪ κ '' T) hL ?_ ?_ ?_ rfl
    · rw [hK', ← hn]
      refine lt_of_le_of_lt (ncard_le_ncard ?_ (hfin.subset sdiff_subset))
        (ncard_sdiff_singleton_lt_of_mem hGF hfin)
      rintro _ ⟨x, hx, rfl⟩
      rw [(hcomp x hx).2]
      exact (hcomp x hx).1
    · exact union_subset (hPZ.trans hZU)
        ((image_mono fun p hp => (hT p hp).1).trans hκU)
    · rw [hK']
      exact inter_subset_left.trans hZW
    · intro x hx hxV hx0
      have hxP : x ∈ P := (hx.resolve_right fun h => hTS x h ⟨hxV, hx0⟩)
      refine (hcross x (hPZ hxP) hxV hx0).of_eventually ?_
      filter_upwards [(hCc.union hQc.isClosed).isOpen_compl.mem_nhds (show x ∉ C ∪ Q from
        fun h => h.elim (fun h => disjoint_left.1 hPr hxP (hCK x h ⟨hxV, hx0⟩))
          (disjoint_left.1 hPQ hxP))] with w hw hwZ
      rcases hZe.subset hwZ with (h | h) | h
      exacts [Or.inl h, absurd (Or.inl h) hw, absurd (Or.inr h) hw]
  have hrimbox : ∀ p ∈ Alexander.cylinder ({0} : Set ℝ), p ∈ Alexander.cutBox ε := fun p hp => by
    have hz : p.2 = 0 := hp.2
    exact Alexander.mem_cutBox hε.le hp.1.le (by linarith) (by linarith)
  refine hZ.boundsSmoothBallIn_of_cappedHalves isOpen_univ hε hbox hκ hκ' (subset_univ _) hZe hP
    hPQ hPb hQb ?_ ?_
  · refine key P Q _ hQ hP hPQ hZe ?_ hPL fun p hp => ?_
    · rw [← hκrim]
      refine disjoint_left.2 ?_
      rintro _ hxP ⟨p, hp, rfl⟩
      have hz : p.2 = 0 := hp.2
      linarith [((hPb p (hrimbox p hp)).1 hxP).2.1]
    · obtain ⟨hz, hn⟩ := Alexander.mem_capBelow_bounds hp
      exact ⟨Alexander.mem_cutBox hε.le hn (by linarith [hz.1]) (by linarith [hz.2]),
        by linarith [hz.1]⟩
  · refine key Q P _ hP hQ hPQ.symm ?_ ?_ hQL fun p hp => ?_
    · rw [hZe, union_comm (P ∪ C) Q, union_comm P C, ← union_assoc]
    · rw [← hκrim]
      refine disjoint_left.2 ?_
      rintro _ hxQ ⟨p, hp, rfl⟩
      have hz : p.2 = 0 := hp.2
      linarith [((hQb p (hrimbox p hp)).1 hxQ).2.2]
    · obtain ⟨hz, hn⟩ := Alexander.mem_capAbove_bounds hp
      exact ⟨Alexander.mem_cutBox hε.le hn (by linarith [hz.1]) (by linarith [hz.2]),
        by linarith [hz.2]⟩

/-- A sphere crossing a wall whose loops are fillable bounds a ball when spheres off the wall
do. -/
theorem boundsSmoothBallIn_of_cut {U A B V W Z : Set N} {φ : N → ℝ}
    (hU : IsOpen U) (hA : IsOpen A) (hB : IsOpen B) (hV : IsOpen V) (hAB : Disjoint A B)
    (hφ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ V)
    (hreg : ∀ x ∈ V, φ x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) φ x ≠ 0)
    (hcover : U = A ∪ B ∪ {x | x ∈ V ∧ φ x = 0})
    (hpos : ∀ x ∈ V, x ∈ A ↔ 0 < φ x) (hneg : ∀ x ∈ V, x ∈ B ↔ φ x < 0) (hW : IsOpen W)
    (hfA : Fillable (A ∪ {x | x ∈ V ∧ φ x = 0}) {x | x ∈ V ∧ φ x = 0}
      ({x | x ∈ V ∧ φ x = 0} ∩ W))
    (hfB : Fillable (B ∪ {x | x ∈ V ∧ φ x = 0}) {x | x ∈ V ∧ φ x = 0}
      ({x | x ∈ V ∧ φ x = 0} ∩ W))
    (hbA : BallsIn A) (hbB : BallsIn B) (hZ : IsLevelSphere Z) (hZU : Z ⊆ U)
    (hZW : Z ∩ {x | x ∈ V ∧ φ x = 0} ⊆ W) : BoundsSmoothBallIn univ Z := by
  have hdA : ∀ x ∈ V, φ x = 0 → x ∉ A := fun x hx h0 h => ((hpos x hx).1 h).ne' h0
  have hdB : ∀ x ∈ V, φ x = 0 → x ∉ B := fun x hx h0 h => ((hneg x hx).1 h).ne h0
  obtain ⟨Ψ, hΨU, hΨW, hcross⟩ :=
    exists_crossing_move hA hB hV hU hW hφ hreg hcover hdA hdB hZ hZU hZW
  exact BoundsSmoothBallIn.of_image Ψ (fun y hy => absurd (mem_univ y) hy)
    (boundsSmoothBallIn_of_crossing hU hA hB hV hAB hφ hreg hcover hdA hdB hfA hfB hbA hbB _
      (Ψ '' Z) (hZ.image Ψ) hΨU hΨW hcross rfl)

end CassonGordon
