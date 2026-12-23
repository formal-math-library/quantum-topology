/-
The complementary disc of a closed disc in the two-sphere.
-/
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Canon.Lemmas.Jordan.Annulus
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Discs in the two-sphere

A closed disc embedded in the two-sphere has a complementary closed disc: the two cover the
sphere and meet exactly in their common rim, on which their parametrisations agree.  The rim is
read in the plane through the stereographic projection from the centre of the given disc, and
the Schoenflies theorem of the plane parametrises the side of the rim which misses that centre.

## Main results

* `BordismPresentation.Model.Fill.exists_complementary_disc`: the complementary disc.
-/

open Set Metric Function Topology Module

namespace BordismPresentation.Model.Fill

private local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- A point removed from the sphere leaves a plane. -/
private theorem exists_plane_chart (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (s : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ)
      (t : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      ContinuousOn s {v}ᶜ ∧ Continuous t ∧ (∀ z, t z ≠ v) ∧ (∀ z, s (t z) = z) ∧
        ∀ x, x ≠ v → t (s x) = x := by
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofFinrankEq
    (finrank_euclideanSpace_fin.trans Complex.finrank_real_complex.symm)
  let σ := stereographic' 2 v
  have hsrc : σ.source = {v}ᶜ := stereographic'_source v
  have htgt : σ.target = univ := stereographic'_target v
  refine ⟨fun x => L (σ x), fun z => σ.symm (L.symm z), ?_, ?_, fun z => ?_, fun z => ?_,
    fun x hx => ?_⟩
  · exact L.continuous.comp_continuousOn (hsrc ▸ σ.continuousOn)
  · exact (continuousOn_univ.1 (htgt ▸ σ.continuousOn_symm)).comp L.symm.continuous
  · have : σ.symm (L.symm z) ∈ σ.source := σ.map_target (htgt ▸ mem_univ _)
    rw [hsrc] at this
    exact this
  · show L (σ (σ.symm (L.symm z))) = z
    rw [σ.right_inv (htgt ▸ mem_univ _), L.apply_symm_apply]
  · show σ.symm (L.symm (L (σ x))) = x
    rw [L.symm_apply_apply, σ.left_inv (hsrc ▸ hx)]

/-- The outside of the unit circle of the plane is connected. -/
private theorem isPreconnected_norm_gt : IsPreconnected {z : ℂ | 1 < ‖z‖} := by
  have hset : {z : ℂ | 1 < ‖z‖} = (fun p : ℝ × ℝ => (p.1 : ℂ) * (Circle.exp p.2 : ℂ)) ''
      (Ioi (1 : ℝ) ×ˢ (univ : Set ℝ)) := by
    ext z
    constructor
    · intro hz
      refine ⟨(‖z‖, Complex.arg z), ⟨hz, mem_univ _⟩, ?_⟩
      show (‖z‖ : ℂ) * (Circle.exp (Complex.arg z) : ℂ) = z
      rw [Circle.coe_exp]
      exact Complex.norm_mul_exp_arg_mul_I z
    · rintro ⟨⟨r, θ⟩, ⟨hr, -⟩, rfl⟩
      have hr' : (1 : ℝ) < r := hr
      show 1 < ‖(r : ℂ) * (Circle.exp θ : ℂ)‖
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (zero_lt_one.trans hr')]
      exact hr'
  rw [hset]
  exact (isPreconnected_Ioi.prod isPreconnected_univ).image _
    ((Complex.continuous_ofReal.comp continuous_fst).mul
      (continuous_subtype_val.comp (Circle.exp.continuous.comp continuous_snd))).continuousOn

/-- The open part of an embedded closed disc of the sphere is open, if some point is missed. -/
private theorem isOpen_image_ball {f : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hf : ContinuousOn f (ball 0 1)) (hi : InjOn f (ball 0 1))
    {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hp : p ∉ f '' ball 0 1) :
    IsOpen (f '' ball 0 1) := by
  obtain ⟨s, t, hs, -, -, -, hts⟩ := exists_plane_chart p
  have hne : ∀ z ∈ ball (0 : ℂ) 1, f z ∈ ({p}ᶜ : Set _) :=
    fun z hz h => hp ⟨z, hz, h⟩
  have hopen : IsOpen ((fun z => s (f z)) '' ball 0 1) :=
    Complex.isOpen_image_of_continuousOn_of_injOn isOpen_ball (hs.comp hf hne)
      fun a ha b hb hab => hi ha hb (by
        rw [← hts _ (hne a ha), ← hts _ (hne b hb)]
        exact congrArg t hab)
  have hset : f '' ball 0 1 = {p}ᶜ ∩ s ⁻¹' ((fun z => s (f z)) '' ball 0 1) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hne z hz, ⟨z, hz, rfl⟩⟩
    · rintro ⟨hx, ⟨z, hz, hzx⟩⟩
      refine ⟨z, hz, ?_⟩
      rw [← hts _ hx, ← hts _ (hne z hz)]
      exact congrArg t hzx
  rw [hset]
  exact hs.isOpen_inter_preimage isOpen_compl_singleton hopen

/-- **The complementary disc.**  A closed disc in the two-sphere and a second one cover the
sphere, agree on the rim and meet nowhere else. -/
theorem exists_complementary_disc
    (d : closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hd : Continuous d) (hi : Injective d) :
    ∃ d' : closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Continuous d' ∧ Injective d' ∧ (∀ w : closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ = 1 → d' w = d w) ∧
        (∀ w w' : closedBall (0 : ℂ) 1, d' w = d w' → ‖(w' : ℂ)‖ = 1) ∧
          range d ∪ range d' = univ := by
  classical
  let f : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun z =>
    if hz : z ∈ closedBall (0 : ℂ) 1 then d ⟨z, hz⟩ else d ⟨0, mem_closedBall_self zero_le_one⟩
  have hfd : ∀ w : closedBall (0 : ℂ) 1, f w = d w := fun w => dif_pos w.2
  have hfc : ContinuousOn f (closedBall 0 1) :=
    continuousOn_iff_continuous_domRestrict.2 (hd.congr fun w => (hfd w).symm)
  have hfi : InjOn f (closedBall 0 1) := fun a ha b hb hab =>
    congrArg Subtype.val (hi ((hfd ⟨a, ha⟩).symm.trans (hab.trans (hfd ⟨b, hb⟩))))
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  obtain ⟨s, t, hs, htc, htv, hst, hts⟩ := exists_plane_chart (f 0)
  have hne : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ 0 → f z ≠ f 0 :=
    fun z hz hz0 h => hz0 (hfi hz h0 h)
  have hsph : ∀ z ∈ sphere (0 : ℂ) 1, z ∈ closedBall (0 : ℂ) 1 ∧ f z ≠ f 0 := fun z hz =>
    ⟨sphere_subset_closedBall hz, hne z (sphere_subset_closedBall hz) fun h => by
      rw [mem_sphere_zero_iff_norm, h, norm_zero] at hz
      exact zero_ne_one hz⟩
  -- the rim as a Jordan curve of the plane
  have hrim : ContinuousOn (fun z => s (f z)) (sphere 0 1) :=
    hs.comp (hfc.mono sphere_subset_closedBall) fun z hz => (hsph z hz).2
  have hrimi : InjOn (fun z => s (f z)) (sphere 0 1) := fun a ha b hb hab =>
    hfi (hsph a ha).1 (hsph b hb).1 (by
      rw [← hts _ (hsph a ha).2, ← hts _ (hsph b hb).2]
      exact congrArg t hab)
  have hJ' : Jordan.IsJordanCurve ((fun z => s (f z)) '' sphere 0 1) := by
    obtain ⟨γ, hγ, hγi, hγr⟩ := Jordan.isJordanCurve_sphere zero_lt_one
    have hmem : ∀ u, γ u ∈ sphere (0 : ℂ) 1 := fun u => hγr ▸ mem_range_self u
    exact ⟨fun u => s (f (γ u)), hrim.comp_continuous hγ hmem,
      fun u v h => hγi (hrimi (hmem u) (hmem v) h), by
        rw [← hγr, ← range_comp]
        rfl⟩
  obtain ⟨G, hG⟩ := Jordan.exists_homeomorph_plane (Jordan.isJordanCurve_sphere zero_lt_one) hJ'
    hrim hrimi rfl
  let d' : closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun w => t (G w)
  have hd'c : Continuous d' := htc.comp (G.continuous.comp continuous_subtype_val)
  have hd'i : Injective d' := fun a b h =>
    Subtype.ext (G.injective (by rw [← hst (G a), ← hst (G b)]; exact congrArg s h))
  have hrimd : ∀ w : closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ = 1 → d' w = d w := fun w hw => by
    have hw' : (w : ℂ) ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 hw
    show t (G w) = d w
    rw [hG hw', hts _ (hsph _ hw').2, hfd]
  -- the open sides of the rim
  let A : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := (range d')ᶜ
  let B : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    {f 0}ᶜ ∩ s ⁻¹' (G '' ball 0 1)
  have hA : IsOpen A := by
    have : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    exact (isCompact_range hd'c).isClosed.isOpen_compl
  have hB : IsOpen B := hs.isOpen_inter_preimage isOpen_compl_singleton (G.isOpenMap _ isOpen_ball)
  have hBd' : B ⊆ range d' := by
    rintro x ⟨hx, ⟨z, hz, hzx⟩⟩
    refine ⟨⟨z, ball_subset_closedBall hz⟩, ?_⟩
    show t (G z) = x
    rw [hzx, hts x hx]
  have hrimB : ∀ w : closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ ≠ 1 → d' w ∈ B := fun w hw =>
    ⟨htv _, ⟨(w : ℂ), mem_ball_zero_iff.2
      (lt_of_le_of_ne (mem_closedBall_zero_iff.1 w.2) hw), (hst _).symm⟩⟩
  have hinner : f '' ball 0 1 ⊆ A := by
    refine IsPreconnected.subset_left_of_subset_union hA hB ?_ ?_ ?_
      ((convex_ball (0 : ℂ) 1).isPreconnected.image f (hfc.mono ball_subset_closedBall))
    · exact disjoint_left.2 fun x hxA hxB => hxA (hBd' hxB)
    · rintro _ ⟨z, hz, rfl⟩
      by_cases h : f z ∈ range d'
      · obtain ⟨w, hw⟩ := h
        refine .inr (hw ▸ hrimB w fun h1 => ?_)
        rw [hrimd w h1, ← hfd w] at hw
        rw [← hfi (ball_subset_closedBall hz) w.2 hw.symm] at h1
        exact (mem_ball_zero_iff.1 hz).ne h1
      · exact .inl h
    · exact ⟨f 0, mem_image_of_mem f (mem_ball_self zero_lt_one), fun ⟨w, hw⟩ => htv _ hw⟩
  have hopen : IsOpen (f '' ball 0 1) := by
    refine isOpen_image_ball (hfc.mono ball_subset_closedBall)
      (hfi.mono ball_subset_closedBall) (p := t (G 0)) fun h => ?_
    exact hinner h ⟨⟨0, h0⟩, rfl⟩
  -- the outer side lies in the given disc
  let V : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := (fun z => t (G z)) '' {z | 1 < ‖z‖}
  have hVA : ∀ x, x ∉ range d' → x ≠ f 0 → x ∈ V := fun x hx hx0 => by
    refine ⟨G.symm (s x), lt_of_not_ge fun h => hx ⟨⟨G.symm (s x),
      mem_closedBall_zero_iff.2 h⟩, ?_⟩, ?_⟩
    · show t (G (G.symm (s x))) = x
      rw [G.apply_symm_apply, hts x hx0]
    · show t (G (G.symm (s x))) = x
      rw [G.apply_symm_apply, hts x hx0]
  have hV : V ⊆ f '' ball 0 1 := by
    have : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    refine IsPreconnected.subset_left_of_subset_union hopen
      (isCompact_range hd).isClosed.isOpen_compl ?_ ?_ ?_
      (isPreconnected_norm_gt.image _ (htc.comp G.continuous).continuousOn)
    · exact disjoint_left.2 fun x ⟨z, hz, hzx⟩ hx' =>
        hx' ⟨⟨z, ball_subset_closedBall hz⟩, (hfd _).symm.trans hzx⟩
    · rintro _ ⟨z, hz, rfl⟩
      by_cases h : t (G z) ∈ range d
      · obtain ⟨w, hw⟩ := h
        refine .inl ⟨(w : ℂ), mem_ball_zero_iff.2 (lt_of_le_of_ne
          (mem_closedBall_zero_iff.1 w.2) fun h1 => ?_), (hfd w).trans hw⟩
        rw [← hrimd w h1] at hw
        have hz' : 1 < ‖z‖ := hz
        rw [← G.injective (show G w = G z by rw [← hst (G w), ← hst (G z)]; exact congrArg s hw),
          h1] at hz'
        exact lt_irrefl _ hz'
      · exact .inr h
    · have hhalf : ((1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
        norm_num
      refine ⟨f ((1 / 2 : ℝ) : ℂ), hVA _ (hinner (mem_image_of_mem f hhalf)) ?_,
        mem_image_of_mem f hhalf⟩
      exact hne _ (ball_subset_closedBall hhalf) (by norm_num)
  refine ⟨d', hd'c, hd'i, hrimd, fun w w' h => ?_, eq_univ_iff_forall.2 fun x => ?_⟩
  · by_contra h1
    exact hinner ⟨(w' : ℂ), mem_ball_zero_iff.2
      (lt_of_le_of_ne (mem_closedBall_zero_iff.1 w'.2) h1), hfd w'⟩ ⟨w, h⟩
  · by_cases hx : x ∈ range d'
    · exact .inr hx
    · by_cases hx0 : x = f 0
      · exact .inl ⟨⟨0, h0⟩, (hfd _).symm.trans hx0.symm⟩
      · obtain ⟨z, hz, rfl⟩ := hV (hVA x hx hx0)
        exact .inl ⟨⟨z, ball_subset_closedBall hz⟩, (hfd _).symm⟩

end BordismPresentation.Model.Fill
