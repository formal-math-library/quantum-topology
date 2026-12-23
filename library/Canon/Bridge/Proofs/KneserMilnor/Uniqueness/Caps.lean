/-
The two caps of a cut are on different spheres.
-/
import Canon.Bridge.Proofs.KneserMilnor.SurgerySpheres
import Canon.Bridge.Proofs.KneserMilnor.SurgeryPieces
import Canon.Bridge.Proofs.KneserMilnor.PlanarCut
import Canon.Lemmas.Jordan.CurveTheorem
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The caps of a cut

The rim separates the sphere it lies on, by the Jordan curve theorem, and the two half bands lie
on different sides of it; so the two caps lie on different spheres of the cut system.

* `KneserMilnor.not_isPreconnected_diff_circle`: a circle separates a two-sphere.
* `KneserMilnor.nonneg_of_cut_eq_zero`, `KneserMilnor.mem_sphere_of_mem_slab`.
* `KneserMilnor.lowerCentre_notMem`: the centre of the lower cap is not on the sphere of the upper.
-/

open Set Metric Filter Topology Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace KneserMilnor

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of space. -/
private abbrev S2 := ↥(sphere (0 : E3) 1)

/-- A circle separates the round two-sphere. -/
private theorem not_isPreconnected_compl_circle {γ : Circle → S2} (hγ : Continuous γ)
    (hinj : Function.Injective γ) {p : S2} (hp : p ∉ range γ) :
    ¬ IsPreconnected (range γ)ᶜ := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set st := stereographic' 2 p with hst
  set L := Complex.orthonormalBasisOneI.repr.symm
  set f : S2 → ℂ := fun x => L (st x)
  have hsrc : st.source = {p}ᶜ := stereographic'_source p
  have hfc : ContinuousOn f {p}ᶜ := L.continuous.comp_continuousOn (hsrc ▸ st.continuousOn)
  have hne : ∀ ζ, γ ζ ∈ ({p}ᶜ : Set S2) := fun ζ h => hp ⟨ζ, h⟩
  have hγ' : Continuous (f ∘ γ) := hfc.comp_continuous hγ hne
  have hγi : Function.Injective (f ∘ γ) := fun a b h =>
    hinj (st.injOn (hsrc ▸ hne a) (hsrc ▸ hne b) (L.injective h))
  obtain ⟨hIo, hIc, hIb, -, hOc, -, hd, hun, hfr, -⟩ := Jordan.jordan_curve_theorem hγ' hγi
  set I := Jordan.inside (range (f ∘ γ))
  set g : ℂ → S2 := fun z => st.symm (L.symm z)
  have hgc : Continuous g := by
    refine ContinuousOn.comp_continuous (s := st.target) st.continuousOn_symm
      L.symm.continuous fun z => ?_
    rw [stereographic'_target]
    trivial
  have hfg : ∀ z, f (g z) = z ∧ g z ∈ ({p}ᶜ : Set S2) := fun z => by
    have hz : L.symm z ∈ st.target := by rw [stereographic'_target]; trivial
    exact ⟨by simp [f, g, st.right_inv hz], hsrc ▸ st.map_target hz⟩
  have hgf : ∀ x ∈ ({p}ᶜ : Set S2), g (f x) = x := fun x hx => by
    simp [f, g, st.left_inv (hsrc.symm ▸ hx)]
  set K := g '' closure I
  have hK : IsClosed K :=
    (hIb.isCompact_closure.image hgc).isClosed
  intro hpre
  obtain ⟨a, ha⟩ := hIc.nonempty
  have hu : IsOpen ({p}ᶜ ∩ f ⁻¹' I) := hfc.isOpen_inter_preimage isOpen_compl_singleton hIo
  obtain ⟨x, hx, hxu, hxv⟩ := hpre _ _ hu hK.isOpen_compl
    (fun x hx => by
      by_cases hxK : x ∈ K
      · obtain ⟨z, hz, rfl⟩ := hxK
        refine .inl ⟨(hfg z).2, ?_⟩
        rw [mem_preimage, (hfg z).1]
        by_contra hzI
        obtain ⟨ζ, hζ⟩ := hfr.subset (hIo.frontier_eq.superset ⟨hz, hzI⟩)
        exact hx ⟨ζ, by rw [← hgf _ (hne ζ)]; exact congrArg g hζ⟩
      · exact .inr hxK)
    ⟨g a, fun ⟨ζ, hζ⟩ => (hun.subset (.inl ha)) ⟨ζ, by simp [hζ, (hfg a).1]⟩,
      (hfg a).2, by simp [(hfg a).1, ha]⟩
    ⟨p, hp, fun ⟨z, _, hz⟩ => (hfg z).2 hz⟩
  exact hxv ⟨f x, subset_closure hxu.2, hgf x hxu.1⟩

/-- A circle separates a two-sphere. -/
theorem not_isPreconnected_diff_circle {X : Type*} [TopologicalSpace X] {S : Set X} (q : S ≃ₜ S2)
    {γ : Circle → X} (hγ : Continuous γ) (hinj : Function.Injective γ) (hsub : range γ ⊆ S)
    {p : X} (hp : p ∈ S) (hpγ : p ∉ range γ) : ¬ IsPreconnected (S \ range γ) := by
  intro h
  let δ : Circle → S := fun ζ => ⟨γ ζ, hsub ⟨ζ, rfl⟩⟩
  have hδ : Continuous δ := hγ.subtype_mk _
  refine not_isPreconnected_compl_circle (q.continuous.comp hδ)
    (q.injective.comp fun a b e => hinj (congrArg Subtype.val e)) (p := q ⟨p, hp⟩) ?_ ?_
  · rintro ⟨ζ, hζ⟩
    exact hpγ ⟨ζ, congrArg Subtype.val (q.injective hζ)⟩
  · have h1 : IsPreconnected ((range δ)ᶜ : Set S) := by
      rw [← IsInducing.subtypeVal.isPreconnected_image, image_compl_eq_range_sdiff_image
        Subtype.val_injective, Subtype.range_coe, ← range_comp]
      exact h
    rw [range_comp, ← q.image_compl]
    exact h1.image q q.continuous.continuousOn

variable {N : Type*} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {h h₁ : N → ℝ}
  {e : OpenPartialHomeomorph (ℂ × ℝ) N} {τ : ℝ}

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- The zeros of the cut function are in the old side, and old zeros off the slab. -/
theorem nonneg_of_cut_eq_zero (he : IsMeridianChart h e) (hc : IsHandleCut h e τ h₁) {x : N}
    (hx : h₁ x = 0) : 0 ≤ h x := by
  by_cases hs : x ∈ e '' slab τ
  · obtain ⟨p, hp, rfl⟩ := hs
    have hm := (hc.eq_zero_iff_chart p (hc.slab_subset hp)).1 hx
    refine (he.nonneg_iff (hc.slab_subset hp)).2 ?_
    nlinarith [handleModel_le τ p, norm_nonneg p.1]
  · exact ((hc.eq_zero_iff x hs).1 hx).ge

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- In the slab the system has only the sphere of the rim. -/
theorem mem_sphere_of_mem_slab (he : IsMeridianChart h e) (hc : IsHandleCut h e τ h₁) {p : ℂ × ℝ}
    (hp : p ∈ slab τ) (h0 : h (e p) = 0) :
    e p ∈ connectedComponentIn {y | h y = 0} (e (1, 0)) := by
  have hband : sphere (0 : ℂ) 1 ×ˢ Icc (-τ) τ ⊆ slab τ :=
    prod_mono (sphere_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [hc.pos])))
      Subset.rfl
  refine ((isPreconnected_sphere (by simp [Complex.rank_real_complex]) (0 : ℂ) 1).prod
    isPreconnected_Icc).image e (e.continuousOn.mono (hband.trans hc.slab_subset))
    |>.subset_connectedComponentIn ⟨(1, 0), ⟨by simp, by linarith [hc.pos], hc.pos.le⟩, rfl⟩ ?_
      ⟨p, ⟨mem_sphere_zero_iff_norm.2 ((he.eq_zero_iff p (hc.slab_subset hp)).1 h0), hp.2⟩, rfl⟩
  rintro _ ⟨q, hq, rfl⟩
  exact (he.eq_zero_iff q (hc.slab_subset (hband hq))).2 (mem_sphere_zero_iff_norm.1 hq.1)

/-- The centre of the lower cap is not on the sphere of the upper cap. -/
theorem lowerCentre_notMem (hh : IsSphereSystem h) (he : IsMeridianChart h e)
    (hc : IsHandleCut h e τ h₁) :
    e (0, -handleHeight τ 0) ∉
      connectedComponentIn {y | h₁ y = 0} (e (0, handleHeight τ 0)) := by
  have hτ := hc.pos
  obtain ⟨hσ0, hστ⟩ := handleHeight_mem hτ (show ‖(0 : ℂ)‖ ≤ 1 by simp)
  set σ := handleHeight τ 0
  set S := connectedComponentIn {y | h y = 0} (e (1, 0))
  set rim := range fun ζ : Circle => e ((ζ : ℂ), 0)
  have hsl : ∀ (w : ℂ) (s : ℝ), ‖w‖ ≤ 1 → |s| ≤ τ → (w, s) ∈ slab τ := fun w s hw hs =>
    ⟨mem_closedBall_zero_iff.2 (by linarith), abs_le.1 hs⟩
  have hsrc : ∀ (w : ℂ) (s : ℝ), ‖w‖ ≤ 1 → |s| ≤ τ → (w, s) ∈ e.source := fun w s hw hs =>
    hc.slab_subset (hsl w s hw hs)
  have h10 : h (e (1, 0)) = 0 := (he.eq_zero_iff _ (hsrc 1 0 (by simp) (by simp [hτ.le]))).2 (by simp)
  have hS : IsCompact S := hh.isCompact_zeros.of_isClosed_subset
    (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn h10))
      ((hh.isCompact_zeros.isClosed.closure_subset_iff).2 (connectedComponentIn_subset _ _))
      |> closure_subset_iff_isClosed.1)
    (connectedComponentIn_subset _ _)
  have hrimS : rim ⊆ S := range_subset_iff.2 fun ζ =>
    mem_sphere_of_mem_slab he hc (hsl _ _ (Circle.norm_coe ζ).le (by simp [hτ.le]))
      ((he.eq_zero_iff _ (hsrc _ _ (Circle.norm_coe ζ).le (by simp [hτ.le]))).2 (Circle.norm_coe ζ))
  have hrimc : Continuous fun ζ : Circle => e ((ζ : ℂ), 0) := e.continuousOn.comp_continuous
    (continuous_subtype_val.prodMk continuous_const)
    fun ζ => hsrc _ _ (Circle.norm_coe ζ).le (by simp [hτ.le])
  have hoffrim : ∀ p ∈ slab τ, p.2 ≠ 0 → e p ∉ rim := fun p hp hp0 ⟨ζ, hζ⟩ =>
    hp0 (by rw [← e.injOn (hsrc _ _ (Circle.norm_coe ζ).le (by simp [hτ.le]))
      (hc.slab_subset hp) hζ])
  -- the half bands
  have hbandS : ∀ J ⊆ Icc (-τ) τ, (0 : ℝ) ∉ J → e '' sphere (0 : ℂ) 1 ×ˢ J ⊆ S \ rim := by
    rintro J hJ h0 _ ⟨⟨w, s⟩, ⟨hw, hs⟩, rfl⟩
    have hp := hsl w s (mem_sphere_zero_iff_norm.1 hw).le (abs_le.2 (hJ hs))
    exact ⟨mem_sphere_of_mem_slab he hc hp
      ((he.eq_zero_iff _ (hc.slab_subset hp)).2 (mem_sphere_zero_iff_norm.1 hw)),
      hoffrim _ hp fun h => h0 (h ▸ hs)⟩
  have hbandc : ∀ J ⊆ Icc (-τ) τ, IsPreconnected J →
      IsPreconnected (e '' sphere (0 : ℂ) 1 ×ˢ J) := fun J hJ hJc =>
    ((isPreconnected_sphere (by simp [Complex.rank_real_complex]) (0 : ℂ) 1).prod hJc).image e
      (e.continuousOn.mono fun p hp => hsrc _ _ (mem_sphere_zero_iff_norm.1 hp.1).le
        (abs_le.2 (hJ hp.2)))
  set Bp := e '' sphere (0 : ℂ) 1 ×ˢ Ioc 0 τ
  set Bm := e '' sphere (0 : ℂ) 1 ×ˢ Ico (-τ) 0
  have hsubp : Ioc (0 : ℝ) τ ⊆ Icc (-τ) τ := fun s hs => ⟨by linarith [hs.1], hs.2⟩
  have hsubm : Ico (-τ) (0 : ℝ) ⊆ Icc (-τ) τ := fun s hs => ⟨hs.1, by linarith [hs.2]⟩
  obtain ⟨u, v, hu, hv, hcov, hnu, hnv, hdis⟩ : ∃ u v : Set N, IsOpen u ∧ IsOpen v ∧
      S \ rim ⊆ u ∪ v ∧ (S \ rim ∩ u).Nonempty ∧ (S \ rim ∩ v).Nonempty ∧
        S \ rim ∩ (u ∩ v) = ∅ := by
    obtain ⟨q⟩ := hh.nonempty_homeomorph_sphere _ h10
    have := not_isPreconnected_diff_circle q hrimc (fun a b hab => Circle.coe_injective
      (congrArg Prod.fst (e.injOn (hsrc _ _ (Circle.norm_coe a).le (by simp [hτ.le]))
        (hsrc _ _ (Circle.norm_coe b).le (by simp [hτ.le])) hab))) hrimS
      (p := e (1, τ)) (hbandS _ hsubp (by simp) ⟨(1, τ), ⟨by simp, hτ, le_rfl⟩, rfl⟩).1
      (hoffrim _ (hsl 1 τ (by simp) (abs_of_pos hτ).le) hτ.ne')
    simp only [IsPreconnected, not_forall, exists_prop] at this
    obtain ⟨u, v, hu, hv, h1, h2, h3, h4⟩ := this
    exact ⟨u, v, hu, hv, h1, h2, h3, not_nonempty_iff_eq_empty.1 h4⟩
  -- each half band lies on one side
  have hside : ∀ (a b : Set N), IsOpen a → IsOpen b → S \ rim ⊆ a ∪ b →
      S \ rim ∩ (a ∩ b) = ∅ → ∀ J ⊆ Icc (-τ) τ, (0 : ℝ) ∉ J → IsPreconnected J →
      (e '' sphere (0 : ℂ) 1 ×ˢ J ∩ a).Nonempty → e '' sphere (0 : ℂ) 1 ×ˢ J ⊆ a := by
    intro a b ha hb hab hd J hJ h0 hJc hne x hx
    by_contra hxa
    obtain ⟨y, hy, hy'⟩ := hbandc J hJ hJc a b ha hb ((hbandS J hJ h0).trans hab) hne
      ⟨x, hx, (hab (hbandS J hJ h0 hx)).resolve_left hxa⟩
    exact hd.subset ⟨hbandS J hJ h0 hy, hy'⟩
  have hnot : ∀ a b : Set N, IsOpen a → IsOpen b → S \ rim ⊆ a ∪ b →
      S \ rim ∩ (a ∩ b) = ∅ → (S \ rim ∩ b).Nonempty → Bp ⊆ a → Bm ⊆ a → False := by
    intro a b ha hb hab hd hne hpa hma
    set B := S \ rim ∩ b
    have hnear : ∀ y ∈ rim, y ∉ closure B := by
      rintro _ ⟨ζ, rfl⟩ hy
      obtain ⟨_, ⟨p, ⟨hps, hp2⟩, rfl⟩, hyB⟩ := mem_closure_iff.1 hy
        (e '' (e.source ∩ {p : ℂ × ℝ | |p.2| < τ}))
        (e.isOpen_image_of_subset_source
          (e.open_source.inter (isOpen_lt continuous_snd.abs continuous_const)) inter_subset_left)
        ⟨_, ⟨hsrc _ _ (Circle.norm_coe ζ).le (by simp [hτ.le]), by simpa using hτ⟩, rfl⟩
      have hw : ‖p.1‖ = 1 :=
        (he.eq_zero_iff p hps).1 (connectedComponentIn_subset {y | h y = 0} _ hyB.1.1)
      have hpne : p.2 ≠ 0 := fun h0 => hyB.1.2 ⟨⟨p.1, mem_sphere_zero_iff_norm.2 hw⟩,
        congrArg e (Prod.ext rfl h0.symm)⟩
      have hpa' : e p ∈ a := by
        obtain ⟨h1, h2⟩ := abs_lt.1 (show |p.2| < τ from hp2)
        rcases hpne.lt_or_gt with h | h
        · exact hma ⟨p, ⟨mem_sphere_zero_iff_norm.2 hw, h1.le, h⟩, rfl⟩
        · exact hpa ⟨p, ⟨mem_sphere_zero_iff_norm.2 hw, h, h2.le⟩, rfl⟩
      exact hd.subset ⟨hyB.1, hpa', hyB.2⟩
    have hBS : closure B ⊆ S :=
      (closure_mono fun y hy => hy.1.1).trans hS.isClosed.closure_eq.subset
    have hBcl : IsClosed B := closure_subset_iff_isClosed.1 fun y hy => by
      have hyr : y ∉ rim := fun hr => hnear y hr hy
      refine ⟨⟨hBS hy, hyr⟩, (hab ⟨hBS hy, hyr⟩).resolve_left fun hya => ?_⟩
      obtain ⟨z, hza, hzB⟩ := mem_closure_iff.1 hy a ha hya
      exact hd.subset ⟨hzB.1, hza, hzB.2⟩
    have hrim : IsClosed rim := (isCompact_range hrimc).isClosed
    have hA : IsClosed (S \ (b \ rim)) := hS.isClosed.sdiff (hb.sdiff hrim)
    obtain ⟨y, -, hyA, hyB⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn
      (S \ (b \ rim)) B hA hBcl (fun y hy => by
        by_cases hyb : y ∈ b \ rim
        · exact .inr ⟨⟨hy, hyb.2⟩, hyb.1⟩
        · exact .inl ⟨hy, hyb⟩)
      ⟨e (1, 0), mem_connectedComponentIn h10, mem_connectedComponentIn h10,
        fun hb1 => hb1.2 ⟨1, by simp⟩⟩
      (hne.mono fun y hy => ⟨hy.1.1, hy⟩)
    exact hyA.2 ⟨hyB.2, hyB.1.2⟩
  -- name the side of the upper band `u` and that of the lower one `v`
  wlog hpu : (Bp ∩ u).Nonempty generalizing u v
  · refine this v u hv hu (union_comm u v ▸ hcov) hnv hnu (inter_comm u v ▸ hdis) ?_
    obtain ⟨y, hy⟩ : Bp.Nonempty := ⟨_, (1, τ), ⟨by simp, hτ, le_rfl⟩, rfl⟩
    exact ⟨y, hy, (hcov (hbandS _ hsubp (by simp) hy)).resolve_left fun hyu => hpu ⟨y, hy, hyu⟩⟩
  have hBu : Bp ⊆ u := hside u v hu hv hcov hdis _ hsubp (by simp) isPreconnected_Ioc hpu
  have hBv : Bm ⊆ v := by
    obtain ⟨y, hy⟩ : Bm.Nonempty :=
      ⟨_, (1, -τ), ⟨by simp, le_rfl, by linarith⟩, rfl⟩
    rcases hcov (hbandS _ hsubm (by simp) hy) with hyu | hyv
    · exact (hnot u v hu hv hcov hdis hnv hBu
        (hside u v hu hv hcov hdis _ hsubm (by simp) isPreconnected_Ico ⟨y, hy, hyu⟩)).elim
    · exact hside v u hv hu (union_comm u v ▸ hcov) (inter_comm u v ▸ hdis) _ hsubm (by simp)
        isPreconnected_Ico ⟨y, hy, hyv⟩
  -- the zeros of the cut fall into three disjoint closed parts
  have hz : IsClosed {y | h₁ y = 0} := isClosed_eq hc.contMDiff.continuous continuous_const
  have hcap : ∀ T : Set (ℂ × ℝ), IsClosed T →
      IsClosed (e '' (slab τ ∩ {p | handleModel τ p = 0} ∩ T)) := fun T hT =>
    ((((isCompact_slab τ).inter_right
      (isClosed_eq (contDiff_handleModel τ).continuous continuous_const)).inter_right hT)
      |>.image_of_continuousOn
        (e.continuousOn.mono fun p hp => hc.slab_subset hp.1.1)).isClosed
  set Kp := e '' (slab τ ∩ {p | handleModel τ p = 0} ∩ {p | 0 ≤ p.2}) ∪
    (closure (S \ rim ∩ u) ∩ {y | h₁ y = 0})
  set Km := e '' (slab τ ∩ {p | handleModel τ p = 0} ∩ {p | p.2 ≤ 0}) ∪
    (closure (S \ rim ∩ v) ∩ {y | h₁ y = 0})
  set Kr := {y | h y = 0} \ interior {y | h y = 0 → y ∈ S}
  have hKr : ∀ y ∈ Kr, y ∉ S := fun y hy hyS => hy.2 (mem_interior_iff_mem_nhds.2 (by
    rw [show S = connectedComponentIn {z | h z = 0} y from connectedComponentIn_eq hyS]
    exact hh.eventually_mem_zeros hy.1))
  have hclS : ∀ a : Set N, closure (S \ rim ∩ a) ⊆ S := fun a =>
    (closure_mono fun y hy => hy.1.1).trans hS.isClosed.closure_eq.subset
  have hrim0 : ∀ y ∈ rim, h₁ y ≠ 0 := by
    rintro _ ⟨ζ, rfl⟩ h0
    exact (handleModel_neg (ζ : ℂ)).ne
      ((hc.eq_zero_iff_chart _ (hsrc _ _ (Circle.norm_coe ζ).le (by simp [hτ.le]))).1 h0)
  have hmid : ∀ p ∈ slab τ, handleModel τ p = 0 → p.2 ≠ 0 := fun p _ hp0 h =>
    (handleModel_neg (τ := τ) p.1).ne (by rwa [show p = (p.1, 0) from Prod.ext rfl h] at hp0)
  -- the closure of one side misses the other side
  have hapart : ∀ a b : Set N, IsOpen b → S \ rim ∩ (a ∩ b) = ∅ → ∀ y ∈ b,
      y ∉ closure (S \ rim ∩ a) := fun a b hb hd y hy hyc => by
    obtain ⟨z, hzb, hza⟩ := mem_closure_iff.1 hyc b hb hy
    exact hd.subset ⟨hza.1, hza.2, hzb⟩
  have hin : ∀ p ∈ slab τ, h (e p) = 0 → ‖p.1‖ = 1 := fun p hp h0 =>
    (he.eq_zero_iff p (hc.slab_subset hp)).1 h0
  have hdisj : ∀ y ∈ Kp, y ∉ Km ∪ Kr := by
    rintro y hy (hy' | hy')
    · rcases hy with ⟨p, ⟨⟨hp, hp0⟩, hp2⟩, rfl⟩ | ⟨hyu, hy0⟩
      · rcases hy' with ⟨q, ⟨⟨hq, -⟩, hq2⟩, hqp⟩ | ⟨hyv, -⟩
        · obtain rfl := e.injOn (hc.slab_subset hq) (hc.slab_subset hp) hqp
          exact hmid q hq hp0 (le_antisymm hq2 hp2)
        · have h0 : h (e p) = 0 := connectedComponentIn_subset {z | h z = 0} _ (hclS _ hyv)
          exact hapart v u hu (inter_comm u v ▸ hdis) _ (hBu ⟨p, ⟨mem_sphere_zero_iff_norm.2
            (hin p hp h0), hp2.lt_of_ne' (hmid p hp hp0), hp.2.2⟩, rfl⟩) hyv
      · rcases hy' with ⟨q, ⟨⟨hq, hq0⟩, hq2⟩, rfl⟩ | ⟨hyv, -⟩
        · have h0 : h (e q) = 0 := connectedComponentIn_subset {z | h z = 0} _ (hclS _ hyu)
          exact hapart u v hv hdis _ (hBv ⟨q, ⟨mem_sphere_zero_iff_norm.2 (hin q hq h0),
            hq.2.1, lt_of_le_of_ne hq2 (hmid q hq hq0)⟩, rfl⟩) hyu
        · have hyr : y ∉ rim := fun hr => hrim0 y hr hy0
          rcases hcov ⟨hclS _ hyu, hyr⟩ with h | h
          · exact hapart v u hu (inter_comm u v ▸ hdis) y h hyv
          · exact hapart u v hv hdis y h hyu
    · rcases hy with ⟨p, ⟨⟨hp, -⟩, -⟩, rfl⟩ | ⟨hyu, -⟩
      · exact hKr _ hy' (mem_sphere_of_mem_slab he hc hp hy'.1)
      · exact hKr y hy' (hclS _ hyu)
  have ha0 : h₁ (e (0, σ)) = 0 ∧ h₁ (e (0, -σ)) = 0 := by
    constructor <;> refine (hc.eq_zero_iff_chart _ (hsrc _ _ (by simp) ?_)).2
      ((handleModel_eq_zero_iff hτ (by simp)).2 (.inl ?_)) <;>
      simp [σ, abs_of_pos hσ0, hστ]
  intro hmem
  set C := connectedComponentIn {y | h₁ y = 0} (e (0, σ))
  have haK : e (0, σ) ∈ Kp := .inl ⟨(0, σ), ⟨⟨hsl _ _ (by simp) (by rwa [abs_of_pos hσ0]),
    (hc.eq_zero_iff_chart _ (hsrc _ _ (by simp) (by rwa [abs_of_pos hσ0]))).1 ha0.1⟩, hσ0.le⟩, rfl⟩
  have hbK : e (0, -σ) ∈ Km := .inl ⟨(0, -σ), ⟨⟨hsl _ _ (by simp)
    (by rwa [abs_neg, abs_of_pos hσ0]), (hc.eq_zero_iff_chart _ (hsrc _ _ (by simp)
      (by rwa [abs_neg, abs_of_pos hσ0]))).1 ha0.2⟩, show -σ ≤ 0 by linarith⟩, rfl⟩
  obtain ⟨y, -, hy1, hy2⟩ := isPreconnected_closed_iff.1
    (isPreconnected_connectedComponentIn (x := e (0, σ)) (F := {y | h₁ y = 0})) Kp (Km ∪ Kr)
    ((hcap _ (isClosed_le continuous_const continuous_snd)).union (isClosed_closure.inter hz))
    (((hcap _ (isClosed_le continuous_snd continuous_const)).union
      (isClosed_closure.inter hz)).union
      ((isClosed_eq hh.contMDiff.continuous continuous_const).sdiff isOpen_interior))
    (fun y hy => by
      have hy0 : h₁ y = 0 := connectedComponentIn_subset {y | h₁ y = 0} _ hy
      by_cases hs : y ∈ e '' slab τ
      · obtain ⟨p, hp, rfl⟩ := hs
        have hm0 := (hc.eq_zero_iff_chart p (hc.slab_subset hp)).1 hy0
        rcases le_total 0 p.2 with h | h
        · exact .inl (.inl ⟨p, ⟨⟨hp, hm0⟩, h⟩, rfl⟩)
        · exact .inr (.inl (.inl ⟨p, ⟨⟨hp, hm0⟩, h⟩, rfl⟩))
      · have h0 : h y = 0 := (hc.eq_zero_iff y hs).1 hy0
        by_cases hyS : y ∈ S
        · rcases hcov ⟨hyS, fun hr => hrim0 y hr hy0⟩ with h | h
          · exact .inl (.inr ⟨subset_closure ⟨⟨hyS, fun hr => hrim0 y hr hy0⟩, h⟩, hy0⟩)
          · exact .inr (.inl (.inr ⟨subset_closure ⟨⟨hyS, fun hr => hrim0 y hr hy0⟩, h⟩, hy0⟩))
        · exact .inr (.inr ⟨h0, fun hi => hyS (interior_subset hi h0)⟩))
    ⟨_, mem_connectedComponentIn ha0.1, haK⟩ ⟨_, hmem, .inl hbK⟩
  exact hdisj y hy1 hy2

end KneserMilnor
