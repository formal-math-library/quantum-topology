/-
Removing the circles in which bands cross discs.
-/
import Canon.Manifold3.Irreducible
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CirclePush

/-!
# Removing circles of intersection

Let `S` and `T` be surfaces without boundary, closed in a 3-manifold `N` without boundary in which
spheres bound balls, crossing in circles outside a closed set `G` of common points each of which
lies on a connected part of `G` that runs out of every compact set, as the arcs do. Let the
circles of `S` be null-homotopic in `S`, let the loops of `T` that die in `N` die in `T`, and let
no component of `T` be compact. Then an isotopy with compact support away from `G` leaves only `G`
in common.

Route: an innermost circle bounds discs in both surfaces, whose sphere bounds a ball; the ball
cannot hold the strip of `T` beyond the circle, as no component of `T` is compact, so it fills the
pinch of the two discs, and pushing across it removes the circle.

## Main results

* `SkeinStructure.Guts.exists_push_circles`: the circles are removed.
-/

open Set Metric Function Topology
open Canon (HasPlaneCharts IsDiscMap Crossing circlesIn IsIsotopicToIdRel)

noncomputable section

namespace SkeinStructure.Guts

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {N : Type} [TopologicalSpace N] [T2Space N]

/-- A disc in a surface without boundary avoids a connected set that avoids its rim and lies in no
compact set. -/
theorem disjoint_disc_of_disjoint_rim {Y : Set N} (hY : HasPlaneCharts Y) {g : ℂ → Y}
    (hg : IsDiscMap g) {A : Set N} (hA : IsPreconnected A) (hAY : A ⊆ Y)
    (hrim : Disjoint A ((fun z => (g z : N)) '' sphere 0 1))
    (hnc : ∀ K, IsCompact K → ¬ A ⊆ K) :
    Disjoint A ((fun z => (g z : N)) '' closedBall 0 1) := by
  set A' : Set Y := Subtype.val ⁻¹' A with hA'def
  have hA' : IsPreconnected A' := by
    rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 hAY]
    exact hA
  have hcpt : IsCompact (g '' closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall _ _).image_of_continuousOn hg.continuousOn
  have hsplit : ∀ y ∈ A', y ∈ g '' closedBall (0 : ℂ) 1 → y ∈ g '' ball (0 : ℂ) 1 := by
    rintro _ hy ⟨z, hz, rfl⟩
    refine ⟨z, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).lt_of_ne fun h => ?_), rfl⟩
    exact disjoint_left.1 hrim hy ⟨z, mem_sphere_zero_iff_norm.2 h, rfl⟩
  rw [disjoint_left]
  rintro _ ha ⟨z, hz, rfl⟩
  have hin : A' ⊆ g '' ball (0 : ℂ) 1 :=
    hA'.subset_left_of_subset_union (hg.isOpen_image_ball hY) hcpt.isClosed.isOpen_compl
      (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall))
      (fun y hy => or_iff_not_imp_right.2 fun h => hsplit y hy (notMem_compl_iff.1 h))
      ⟨g z, ha, hsplit _ ha ⟨z, hz, rfl⟩⟩
  refine hnc _ (hcpt.image continuous_subtype_val) fun a ha => ?_
  exact ⟨⟨a, hAY ha⟩, image_mono ball_subset_closedBall (hin ha), rfl⟩

/-- A simple closed curve of a surface without boundary that is null-homotopic there bounds a
disc in it. -/
theorem exists_disc_of_circle {Y : Set N} (hY : HasPlaneCharts Y) (γ : C(Circle, Y))
    (hi : Injective γ) (hγ : γ.Nullhomotopic) :
    ∃ g : ℂ → Y, IsDiscMap g ∧
      (fun z => (g z : N)) '' sphere 0 1 = range fun u => (γ u : N) := by
  classical
  obtain ⟨f, hf, hfY, hfe⟩ := Canon.Chartwise.exists_disc_of_nullhomotopic γ hγ
  let F : ℂ → Y := fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then ⟨f z, hfY hz⟩ else γ 1
  have hF : ∀ z ∈ closedBall (0 : ℂ) 1, (F z : N) = f z := fun z hz =>
    congrArg Subtype.val (dif_pos hz)
  have hFe : ∀ u : Circle, F u = γ u := fun u => Subtype.ext
    ((hF u (mem_closedBall_zero_iff.2 (Circle.norm_coe u).le)).trans (hfe u))
  obtain ⟨g, hg, hgs⟩ := Canon.exists_isDiscMap_of_injOn_sphere hY
    (IsInducing.subtypeVal.continuousOn_iff.2 (hf.congr hF))
    fun a ha b hb e => congrArg Subtype.val (hi (((hFe ⟨a, ha⟩).symm.trans e).trans
      (hFe ⟨b, hb⟩)))
  refine ⟨g, hg, ?_⟩
  rw [← image_image (fun y : Y => (y : N)) g, hgs, image_image]
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, congrArg Subtype.val (hFe ⟨z, hz⟩).symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u, mem_sphere_zero_iff_norm.2 (Circle.norm_coe u), congrArg Subtype.val (hFe u)⟩

/-- An open piece of a surface has plane charts. -/
theorem hasPlaneCharts_inter {N : Type} [TopologicalSpace N] {Y O : Set N} (hY : HasPlaneCharts Y) (hO : IsOpen O) :
    HasPlaneCharts (Y ∩ O : Set N) := by
  intro y
  obtain ⟨c, hc⟩ := hY ⟨y, y.2.1⟩
  have hj : IsOpenEmbedding (inclusion (inter_subset_left : Y ∩ O ⊆ Y)) := by
    refine IsOpenEmbedding.inclusion _ ?_
    convert hO.preimage (continuous_subtype_val (p := (· ∈ Y))) using 1
    ext z
    exact ⟨fun hz => hz.2, fun hz => ⟨z.2, hz⟩⟩
  have : Nonempty (Y ∩ O : Set N) := ⟨y⟩
  exact ⟨hj.toOpenPartialHomeomorph.trans c, by simpa using hc⟩

variable [ChartedSpace E3 N]

/-- Where spheres bound balls, a pair of discs whose sphere avoids a set `G` of connected parts
running out of every compact set is removed by a push away from `G`, if no component of the
second set is compact. -/
theorem exists_push_pair (hb : Manifold3.IsIrreducible N) {S T G : Set N} (hS : HasPlaneCharts S)
    (hT : HasPlaneCharts T) (hTc : IsClosed T) (hG : IsClosed G)
    (hGout : ∀ x ∈ G, ∃ A ⊆ G, x ∈ A ∧ IsPreconnected A ∧ ∀ K, IsCompact K → ¬ A ⊆ K)
    (hTout : ∀ x ∈ T, ¬ IsCompact (connectedComponentIn T x))
    {C : Crossing S T Gᶜ} (P : C.DiscPair) :
    ∃ (K W : Set N) (ψ : N ≃ₜ N), IsCompact K ∧ K ⊆ Gᶜ ∧ IsIsotopicToIdRel Kᶜ ψ ∧ IsClosed W ∧
      range (fun u => (P.fst.rim u : N)) ⊆ W ∧ S ∩ ψ '' T ∩ Gᶜ = (S ∩ T ∩ Gᶜ) \ W ∧
      Nonempty (Crossing S (ψ '' T) Gᶜ) := by
  classical
  have hO : IsOpen Gᶜ := hG.isOpen_compl
  have hX : Canon.HasSpaceChartsOn Gᶜ := fun x _ => ⟨chartAt E3 x, mem_chart_source E3 x⟩
  have hYS := hasPlaneCharts_inter hS hO
  obtain ⟨δ, hδ, -, hi, -, ho⟩ := P.exists_bicollar hX isOpen_univ
    fun _ _ => ⟨mem_univ _, mem_univ _⟩
  let line : ℝ ≃ₜ Ioo (-1 : ℝ) 1 :=
    Homeomorph.unitBall.trans (Homeomorph.setCongr (by simp [Real.ball_eq_Ioo]))
  let s : sphere (0 : E3) 1 × ℝ → Canon.TwoSphere × ℝ := fun q => (q.1, δ * (line q.2 : ℝ))
  have hs : IsOpenEmbedding s := IsOpenEmbedding.id.prodMap
    ((Homeomorph.mulLeft₀ δ hδ.ne').isOpenEmbedding.comp
      ((isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).isOpenEmbedding_subtypeVal.comp line.isOpenEmbedding))
  have hsm : ∀ q, s q ∈ (univ : Set Canon.TwoSphere) ×ˢ Ioo (-δ) δ := fun q =>
    ⟨mem_univ _, by
      show δ * (line q.2 : ℝ) ∈ Ioo (-δ) δ
      constructor <;> nlinarith [(line q.2).2.1, (line q.2).2.2]⟩
  have he : IsOpenEmbedding (P.bicollar ∘ s) := by
    refine .of_continuous_injective_isOpenMap (P.continuous_bicollar.comp hs.continuous)
      (fun q q' h => hs.injective (hi (hsm q) (hsm q') h)) fun V hV => ?_
    rw [image_comp]
    refine Canon.isOpen_image_of_spaceCharts
      (fun q _ => Canon.hasSpaceChartsOn_prod_real Canon.hasPlaneCharts_sphere q (mem_univ q)) hX
      (hs.isOpenMap _ hV) P.continuous_bicollar.continuousOn
      (hi.mono (by rintro _ ⟨q, -, rfl⟩; exact hsm q)) ?_
    rintro _ ⟨q, -, rfl⟩
    show P.bicollar (s q) ∈ Gᶜ
    unfold Canon.Crossing.DiscPair.bicollar
    split_ifs
    exacts [P.fst.collar_mem _, P.snd.collar_mem _]
  obtain ⟨f, hf, -, hfS⟩ := hb _ he
  have hfS' : f '' {p | ‖(p : E3)‖ = 1} = range fun x => P.bicollar (x, 0) := by
    refine hfS.trans (congrArg range (funext fun u => congrArg P.bicollar (Prod.ext rfl ?_)))
    show δ * (Homeomorph.unitBall (0 : ℝ) : ℝ) = 0
    simp
  have hmid : ∀ v ∈ closedBall (0 : ℂ) 1,
      (P.fst.disc v : N) ∈ range f ∧ (P.snd.disc v : N) ∈ range f := fun v hv => by
    have h := hfS'.superset
    rw [P.range_bicollar_zero] at h
    exact ⟨image_subset_range _ _ (h (.inl ⟨v, hv, rfl⟩)),
      image_subset_range _ _ (h (.inr ⟨v, hv, rfl⟩))⟩
  have hFcpt : IsCompact (range f) := by
    have : CompactSpace (closedBall (0 : E3) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    exact isCompact_range hf.continuous
  have hFc := hFcpt.isClosed
  -- the ball avoids `G`
  have hfG : range f ⊆ Gᶜ := fun x hx hxG => by
    obtain ⟨A, hAG, hxA, hA, hAnc⟩ := hGout x hxG
    have hoff : ∀ a ∈ A, a ∉ f '' {p | ‖(p : E3)‖ = 1} := fun a ha hm => by
      rw [hfS', P.range_bicollar_zero] at hm
      rcases hm with ⟨v, -, rfl⟩ | ⟨v, -, rfl⟩
      exacts [(P.fst.disc v).2.2 (hAG ha), (P.snd.disc v).2.2 (hAG ha)]
    refine hAnc _ hFcpt fun a ha => (hA.subset_left_of_subset_union
      (Canon.isOpen_range_sdiff_of_ball hf) hFc.isOpen_compl
      (disjoint_compl_right.mono_left sdiff_subset)
      (fun b hb => or_iff_not_imp_right.2 fun h => ⟨notMem_compl_iff.1 h, hoff b hb⟩)
      ⟨x, hxA, hx, hoff x hxA⟩ ha).1
  rcases P.exists_filling_or_strip hYS hf hfG hfS' with ⟨Q, h, hQ, hW⟩ | ⟨η, hη, hstrip⟩
  · obtain ⟨K, ψ, hK, hKO, hψ, hmeet, C', -⟩ :=
      hQ.exists_push hYS hO hX isOpen_univ (subset_univ _)
    refine ⟨K, range f, ψ, hK, fun x hx => (hKO hx).2, hψ, hFc, ?_, hW ▸ hmeet, ⟨C'⟩⟩
    rintro _ ⟨u, rfl⟩
    have h1 : ‖(u : ℂ)‖ = 1 := Circle.norm_coe u
    have hu : Canon.circleDir (u : ℂ) = u := by simpa using Canon.circleDir_mul one_pos u
    show (P.fst.rim u : N) ∈ range f
    rw [← hu, ← P.fst.mem_rim_of_norm_eq_one h1]
    exact (hmid _ (mem_closedBall_zero_iff.2 h1.le)).1
  -- a component of the second set would be compact in the ball
  exfalso
  set ι : (T ∩ Gᶜ : Set N) → T := inclusion inter_subset_left
  have hι : IsOpenEmbedding ι := by
    refine IsOpenEmbedding.inclusion _ ?_
    convert hO.preimage (continuous_subtype_val (p := (· ∈ T))) using 1
    ext z
    exact ⟨fun hz => hz.2, fun hz => ⟨z.2, hz⟩⟩
  have h1m : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  let A : Set T := Subtype.val ⁻¹' range f
  have hA : IsClopen A := by
    refine ⟨hFc.preimage continuous_subtype_val, isOpen_iff_forall_mem_open.2 fun y hy => ?_⟩
    by_cases hy1 : (y : N) ∈ f '' {p | ‖(p : E3)‖ = 1}
    swap
    · exact ⟨Subtype.val ⁻¹' (range f \ f '' {p | ‖(p : E3)‖ = 1}), fun z hz => hz.1,
        (Canon.isOpen_range_sdiff_of_ball hf).preimage continuous_subtype_val, hy, hy1⟩
    obtain ⟨v, hv, hvy⟩ : ∃ v ∈ closedBall (0 : ℂ) 1, (P.snd.disc v : N) = y := by
      rw [hfS', P.range_bicollar_zero] at hy1
      rcases hy1 with ⟨v, hv, e⟩ | ⟨v, hv, e⟩
      · have e' : (P.fst.disc v : N) = y := e
        have h1 : ‖v‖ = 1 := (mem_closedBall_zero_iff.1 hv).eq_or_lt.resolve_right fun hlt =>
          P.disc_notMem v (mem_ball_zero_iff.2 hlt) (e' ▸ y.2)
        exact ⟨v, hv, (P.disc_eq_of_norm_eq_one h1).symm.trans e'⟩
      · exact ⟨v, hv, e⟩
    rcases (mem_closedBall_zero_iff.1 hv).lt_or_eq with hlt | heq
    · -- inside the disc of the second set
      refine ⟨ι '' (P.snd.disc '' ball 0 1), ?_, hι.isOpenMap _
        (P.snd.isDiscMap.isOpen_image_ball (hasPlaneCharts_inter hT hO)), P.snd.disc v,
        ⟨v, mem_ball_zero_iff.2 hlt, rfl⟩, Subtype.ext hvy⟩
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact (hmid w (ball_subset_closedBall hw)).2
    · -- at the rim, in the strip
      set V := C.swap.crossLeft ''
        (range P.snd.rim ×ˢ {a : Ioo (-1 : ℝ) 1 | |(a : ℝ)| < η})
      have hrimo : IsOpen (range P.snd.rim) := by
        have e : range P.snd.rim =
            (fun q : (T ∩ S ∩ Gᶜ : Set N) => (⟨q, q.2.1.symm, q.2.2⟩ : (S ∩ T ∩ Gᶜ : Set N))) ⁻¹'
              range P.fst.rim := by
          ext q
          exact ⟨fun ⟨u, hu⟩ => ⟨u, Subtype.ext (by rw [← hu]; exact (P.rim_eq u).symm)⟩,
            fun ⟨u, hu⟩ => ⟨u, Subtype.ext ((P.rim_eq u).trans (congrArg Subtype.val hu :))⟩⟩
        rw [e]
        exact (C.isClopen_range_circle hYS P.fst.continuous_rim
          P.fst.injective_rim).isOpen.preimage (continuous_subtype_val.subtype_mk _)
      refine ⟨ι '' V, ?_, hι.isOpenMap _ (C.swap.isOpenEmbedding_crossLeft.isOpenMap _
        (hrimo.prod (isOpen_lt (by fun_prop) continuous_const))), C.swap.crossLeft
          (P.snd.rim (Canon.circleDir v), ⟨0, by simp⟩),
        ⟨_, ⟨mem_range_self _, by simpa using hη⟩, rfl⟩, Subtype.ext ?_⟩
      · rintro _ ⟨_, ⟨⟨q, a⟩, ⟨⟨u, rfl⟩, ha⟩, rfl⟩, rfl⟩
        show (C.swap.crossLeft (P.snd.rim u, a) : N) ∈ range f
        rw [← P.crossRight_rim]
        exact hstrip u a ha
      · rw [← hvy, P.snd.disc_eq ⟨by rw [heq]; norm_num, heq.le⟩, heq, sub_self,
          Canon.halfClamp_zero]
  let y₀ : T := ι (P.snd.disc 1)
  have hsub : connectedComponentIn T (y₀ : N) ⊆ range f := by
    rw [connectedComponentIn_eq_image y₀.2]
    rintro _ ⟨z, hz, rfl⟩
    exact hA.connectedComponent_subset (show y₀ ∈ A from (hmid 1 h1m).2) hz
  refine hTout y₀ y₀.2 (hFcpt.of_isClosed_subset ?_ hsub)
  exact closure_subset_iff_isClosed.1 <|
    isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn y₀.2))
      (closure_minimal (connectedComponentIn_subset _ _) hTc)

/-- In a 3-manifold without boundary in which spheres bound balls, circles in which two surfaces
cross off a closed set `G` of connected parts running out of every compact set are removed by an
isotopy with compact support off `G`, if the circles of the first die in it, discs retreat to the
second and no component of the second is compact. -/
theorem exists_push_circles (hb : Manifold3.IsIrreducible N) {S T G : Set N} (hS : HasPlaneCharts S)
    (hT : HasPlaneCharts T) (hTc : IsClosed T) (hG : IsClosed G) (hGS : G ⊆ S) (hGT : G ⊆ T)
    (hGout : ∀ x ∈ G, ∃ A ⊆ G, x ∈ A ∧ IsPreconnected A ∧ ∀ K, IsCompact K → ¬ A ⊆ K)
    (hTout : ∀ x ∈ T, ¬ IsCompact (connectedComponentIn T x))
    (hSnull : ∀ γ : C(Circle, S), Injective γ → γ.Nullhomotopic)
    (hr : Canon.Chartwise.DiscsRetreat univ T) (C : Crossing S T Gᶜ)
    (hcirc : ∀ p ∈ S ∩ T ∩ Gᶜ,
      ∃ γ : C(Circle, N), Injective γ ∧ p ∈ range γ ∧ range γ ⊆ S ∩ T ∩ Gᶜ) :
    ∃ (K : Set N) (ψ : N ≃ₜ N), IsCompact K ∧ K ⊆ Gᶜ ∧ IsIsotopicToIdRel Kᶜ ψ ∧
      S ∩ ψ '' T = G := by
  classical
  have hO : IsOpen Gᶜ := hG.isOpen_compl
  have hYS := hasPlaneCharts_inter hS hO
  induction hn : (circlesIn (S ∩ T ∩ Gᶜ)).ncard using Nat.strong_induction_on generalizing T with
  | _ n ih =>
    rcases (S ∩ T ∩ Gᶜ).eq_empty_or_nonempty with he | ⟨p, hp⟩
    · refine ⟨∅, Homeomorph.refl N, isCompact_empty, empty_subset _,
        Canon.isIsotopicToIdRel_refl _, ?_⟩
      rw [show ⇑(Homeomorph.refl N) '' T = T from image_id T]
      exact Subset.antisymm (fun x hx => by_contra fun h => eq_empty_iff_forall_notMem.1 he x
        ⟨hx, h⟩) fun x hx => ⟨hGS hx, hGT hx⟩
    have hcov : ∀ q ∈ S ∩ T ∩ Gᶜ, ∃ c ∈ circlesIn (S ∩ T ∩ Gᶜ), q ∈ c := fun q hq =>
      let ⟨γ, hγ, hqγ, hγM⟩ := hcirc q hq
      ⟨_, ⟨γ, hγ, rfl, hγM⟩, hqγ⟩
    have hm : ∀ z : Circle, (z : ℂ) ∈ sphere (0 : ℂ) 1 := fun z =>
      mem_sphere_zero_iff_norm.2 (Circle.norm_coe z)
    -- a disc of the first set
    obtain ⟨γ, hγ, -, hγM⟩ := hcirc p hp
    let γS : C(Circle, S) := ⟨fun u => ⟨γ u, (hγM (mem_range_self u)).1.1⟩,
      γ.continuous.subtype_mk _⟩
    obtain ⟨g₀, hg₀, hg₀s⟩ := exists_disc_of_circle hS γS
      (fun u v h => hγ (congrArg Subtype.val h)) (hSnull γS fun u v h => hγ (congrArg Subtype.val h))
    have havoid : ∀ {Y : Set N}, HasPlaneCharts Y → G ⊆ Y → ∀ {g : ℂ → Y}, IsDiscMap g →
        (∀ z ∈ sphere (0 : ℂ) 1, (g z : N) ∉ G) → ∀ z ∈ closedBall (0 : ℂ) 1, (g z : N) ∉ G := by
      intro Y hY hGY g hg hrim z hz hzG
      obtain ⟨A, hAG, hzA, hA, hAnc⟩ := hGout _ hzG
      refine disjoint_left.1 (disjoint_disc_of_disjoint_rim hY hg hA (hAG.trans hGY) ?_ hAnc) hzA
        ⟨z, hz, rfl⟩
      exact disjoint_left.2 fun a ha ⟨w, hw, e⟩ => hrim w hw ((show (g w : N) = a from e) ▸ hAG ha)
    have hg₀G := havoid hS hGS hg₀ fun z hz => by
      obtain ⟨u, hu⟩ := hg₀s.subset ⟨z, hz, rfl⟩
      rw [← show (γ u : N) = g₀ z from hu]
      exact (hγM (mem_range_self u)).2
    let g : ℂ → (S ∩ Gᶜ : Set N) := fun z => if hz : z ∈ closedBall (0 : ℂ) 1
      then ⟨g₀ z, (g₀ z).2, hg₀G z hz⟩ else ⟨p, hp.1.1, hp.2⟩
    have hgv : ∀ z ∈ closedBall (0 : ℂ) 1, (g z : N) = g₀ z := fun z hz =>
      congrArg Subtype.val (dif_pos hz)
    have hg : IsDiscMap g := ⟨IsInducing.subtypeVal.continuousOn_iff.2
        ((continuous_subtype_val.comp_continuousOn hg₀.continuousOn).congr hgv),
      fun a ha b hb e => hg₀.injOn ha hb (Subtype.ext (by rw [← hgv a ha, ← hgv b hb, e]))⟩
    have hgT : ∀ z ∈ sphere (0 : ℂ) 1, (g z : N) ∈ T := fun z hz => by
      obtain ⟨u, hu⟩ := hg₀s.subset ⟨z, hz, rfl⟩
      rw [hgv z (sphere_subset_closedBall hz), ← show (γ u : N) = g₀ z from hu]
      exact (hγM (mem_range_self u)).1.2
    obtain ⟨g', hg', -, hg'T, hclean⟩ := C.exists_disc_notMem hYS hcov hg hgT
    -- a disc of the second set
    obtain ⟨f', hf', hf'm, hf'e⟩ := hr (fun z => (g' z : N))
      (continuous_subtype_val.comp_continuousOn hg'.continuousOn) (mapsTo_univ _ _) hg'T
    let γT : C(Circle, T) := ⟨fun u => ⟨g' u, hg'T u (hm u)⟩,
      (continuous_subtype_val.comp (hg'.continuousOn.comp_continuous continuous_subtype_val
        fun u => sphere_subset_closedBall (hm u))).subtype_mk _⟩
    obtain ⟨d₀, hd₀, hd₀s⟩ := exists_disc_of_circle hT γT
      (fun u v h => Subtype.ext (hg'.injOn (sphere_subset_closedBall (hm u))
        (sphere_subset_closedBall (hm v)) (Subtype.ext (congrArg Subtype.val h :))))
      (Canon.Chartwise.nullhomotopic_of_disc hf' hf'm γT fun u => (hf'e (hm u)).symm)
    have hd₀G := havoid hT hGT hd₀ fun z hz => by
      obtain ⟨u, hu⟩ := hd₀s.subset ⟨z, hz, rfl⟩
      rw [← show (g' u : N) = d₀ z from hu]
      exact (g' u).2.2
    let d : ℂ → (T ∩ Gᶜ : Set N) := fun z => if hz : z ∈ closedBall (0 : ℂ) 1
      then ⟨d₀ z, (d₀ z).2, hd₀G z hz⟩ else ⟨p, hp.1.2, hp.2⟩
    have hdv : ∀ z ∈ closedBall (0 : ℂ) 1, (d z : N) = d₀ z := fun z hz =>
      congrArg Subtype.val (dif_pos hz)
    have hd : IsDiscMap d := ⟨IsInducing.subtypeVal.continuousOn_iff.2
        ((continuous_subtype_val.comp_continuousOn hd₀.continuousOn).congr hdv),
      fun a ha b hb e => hd₀.injOn ha hb (Subtype.ext (by rw [← hdv a ha, ← hdv b hb, e]))⟩
    obtain ⟨C₀, -, P, -⟩ := C.exists_discPair hYS hg' hg'T hclean (hasPlaneCharts_inter hT hO)
      (j := id) IsOpenEmbedding.id hd (by
        rw [show (fun z => ((id (d z) : (T ∩ Gᶜ : Set N)) : N)) '' sphere 0 1 =
          (fun z => (d₀ z : N)) '' sphere 0 1 from
            image_congr fun z hz => hdv z (sphere_subset_closedBall hz), hd₀s]
        ext x
        exact ⟨fun ⟨u, hu⟩ => ⟨u, hm u, hu⟩, fun ⟨z, hz, hx⟩ => ⟨⟨z, hz⟩, hx⟩⟩)
    obtain ⟨K, W, ψ, hK, hKO, hψ, hW, hrimW, hmeet, ⟨C'⟩⟩ :=
      exists_push_pair hb hS hT hTc hG hGout hTout P
    -- the circles that are left
    have hsubM : S ∩ ψ '' T ∩ Gᶜ ⊆ S ∩ T ∩ Gᶜ := hmeet.subset.trans sdiff_subset
    have hcirc' : ∀ q ∈ S ∩ ψ '' T ∩ Gᶜ,
        ∃ γ : C(Circle, N), Injective γ ∧ q ∈ range γ ∧ range γ ⊆ S ∩ ψ '' T ∩ Gᶜ := fun q hq => by
      obtain ⟨δ, hδ, hqδ, hδM⟩ := hcirc q (hsubM hq)
      refine ⟨δ, hδ, hqδ, fun x hx => by_contra fun hx' => ?_⟩
      have hxW : x ∈ W := by_contra fun h => hx' (hmeet.superset ⟨hδM hx, h⟩)
      obtain ⟨z, -, hz1, hz2⟩ := isPreconnected_closed_iff.1
        (Canon.isPreconnected_of_mem_circlesIn ⟨δ, hδ, rfl, hδM⟩) _ _
        C'.isCompact_inter.isClosed hW
        (fun y hy => or_iff_not_imp_right.2 fun h => hmeet.superset ⟨hδM hy, h⟩)
        ⟨q, hqδ, hq⟩ ⟨x, hx, hxW⟩
      exact (hmeet.subset hz1).2 hz2
    have hlt : (circlesIn (S ∩ ψ '' T ∩ Gᶜ)).ncard < n := by
      rw [← hn]
      refine ncard_lt_ncard ⟨fun c ⟨δ, h1, h2, h3⟩ => ⟨δ, h1, h2, h3.trans hsubM⟩, fun h => ?_⟩
        (C.finite_circlesIn hYS hcov)
      have hmem : range (fun u => (P.fst.rim u : N)) ∈ circlesIn (S ∩ T ∩ Gᶜ) :=
        ⟨⟨_, continuous_subtype_val.comp P.fst.continuous_rim⟩,
          fun u v e => P.fst.injective_rim (Subtype.ext e), rfl,
          range_subset_iff.2 fun u => (P.fst.rim u).2⟩
      obtain ⟨-, -, -, hsub⟩ := h hmem
      exact (hmeet.subset (hsub (mem_range_self (1 : Circle)))).2 (hrimW (mem_range_self 1))
    -- the hypotheses for the moved set
    have hfix : ∀ x ∉ K, ψ x = x := fun x hx => by
      obtain ⟨H, -, -, h1, hA⟩ := hψ
      exact congrArg Prod.snd ((h1 x).symm.trans (hA 1 x hx))
    have hT' : HasPlaneCharts (ψ '' T) := fun y => by
      obtain ⟨c, hc⟩ := hT ((ψ.image T).symm y)
      exact ⟨(ψ.image T).symm.toOpenPartialHomeomorph.trans c, by simpa using hc⟩
    have hr' : Canon.Chartwise.DiscsRetreat univ (ψ '' T) := fun f hfc _ hfT => by
      obtain ⟨f₀, h1, h2, h3⟩ := hr (ψ.symm ∘ f) (ψ.symm.continuous.comp_continuousOn hfc)
        (mapsTo_univ _ _) fun z hz => by
          obtain ⟨x, hx, e⟩ := hfT hz
          rw [comp_apply, ← e, ψ.symm_apply_apply]
          exact hx
      exact ⟨ψ ∘ f₀, ψ.continuous.comp_continuousOn h1, fun z hz => mem_image_of_mem ψ (h2 hz),
        fun z hz => by rw [comp_apply, h3 hz, comp_apply, ψ.apply_symm_apply]⟩
    have hTout' : ∀ x ∈ ψ '' T, ¬ IsCompact (connectedComponentIn (ψ '' T) x) := by
      rintro _ ⟨x, hx, rfl⟩ hc
      rw [← ψ.image_connectedComponentIn hx] at hc
      exact hTout x hx (ψ.isCompact_image.1 hc)
    obtain ⟨K', ψ', hK', hK'O, hψ', hgood⟩ := ih _ hlt hT' (ψ.isClosed_image.2 hTc)
      (fun x hx => ⟨x, hGT hx, hfix x fun h => hKO h hx⟩) hTout' hr' C' hcirc' rfl
    refine ⟨K ∪ K', ψ.trans ψ', hK.union hK', union_subset hKO hK'O,
      (hψ.mono (compl_subset_compl.2 subset_union_left)).trans
        (hψ'.mono (compl_subset_compl.2 subset_union_right)), ?_⟩
    rw [show ⇑(ψ.trans ψ') '' T = ψ' '' (ψ '' T) from image_comp ψ' ψ T]
    exact hgood

end SkeinStructure.Guts

end
