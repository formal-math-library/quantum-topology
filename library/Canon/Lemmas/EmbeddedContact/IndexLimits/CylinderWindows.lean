/-
Intersections with parts of the cylinder over a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.Index.CommonCopy
import Canon.Lemmas.EmbeddedContact.IndexLimits.CylinderEnds
import Canon.Lemmas.EmbeddedContact.IndexLimits.DiscCount
import Canon.Lemmas.EmbeddedContact.IndexLimits.LocalCount

/-!
# Parts of the cylinder over a closed orbit

The cylinder over a closed orbit goes to itself when it is raised.  So the part of it near the
height `s` has the same intersections with a surface as the part near the height `0`, raised by `s`,
and this part may be replaced by a transverse copy.  The intersections with such a copy pass to
limits.

## Main results

* `EmbeddedContact.IsPushed.exists_forall_window`: the intersections with the part of the cylinder
  near a given height.
* `EmbeddedContact.IsResolution.exists_forall_sum_eq`: the intersections with a copy of the cylinder
  pass to limits of curves.
-/

open Filter Function Manifold3 Metric Set Topology FarFloer.Taubes
open Canon.Models.RiemannSphereOnePoint
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

attribute [local instance] sphereChartedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {ψ : (x : M) → TangentSpace (𝓡 3) x} {γ : ℝ → M} {T : ℝ}
  {g : (orbitCylinder γ T).Domain → ℝ × M}

/-- In the coordinate of the plane intersections with the punctured sphere have the same signs. -/
theorem intersectionSign_coe (hg : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g
    (orbitCylinder γ T).interior) {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]
    {f : D → ℝ × M} {z : D} {w : ℂ} (hw : w ≠ 0) :
    intersectionSign α f (fun w : ℂ => g (w : OnePoint ℂ)) z w =
      intersectionSign α f g z (w : OnePoint ℂ) := by
  have : T2Space (orbitCylinder γ T).Domain := inferInstanceAs (T2Space (OnePoint ℂ))
  obtain ⟨a, ha, h1⟩ := (isSheetedCover_coe one_ne_zero isOpen_univ).exists_hasMFDerivAt
    (mem_univ w)
  have h2 := intersectionSign_comp (α := α) (g := f) (f := g) (z := z) ha h1
    ((hg.contMDiffAt ((orbitCylinder γ T).isOpen_interior.mem_nhds
      (mem_interior_orbitCylinder.2 ⟨_, mul_ne_zero one_ne_zero hw, rfl⟩))).mdifferentiableAt
        (by simp))
  simp only [one_mul] at h2
  exact h2

variable [CompactSpace M] [T2Space M]

/-- **The part of a cylinder near the height `s`** has the same intersections with a surface as the
part of a copy near the height `0`, raised by `s`. -/
theorem IsPushed.exists_forall_window (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hγ : IsReebOrbit α γ T)
    {Q : M → M} (hQ : ContMDiff (𝓡 3) (𝓡 3) ∞ Q) (hg : IsPushed (orbitCylinder γ T) Q g) :
    ∃ R₁, ∀ u : Parametrisation M, IsFramedSurface α ψ u → ∀ R₀ R s : ℝ, R₁ ≤ R₀ → R₀ < R →
      (∀ x ∈ (orbitCylinder γ T).interior, (orbitCylinder γ T).moved Q x ∈ u.image →
        |((orbitCylinder γ T).map x).1 - s| < R → |((orbitCylinder γ T).map x).1 - s| ≤ R₀) →
      ∃ y, HasIntersectionNumber α (u.interior ×ˢ {x | x ∈ (orbitCylinder γ T).interior ∧
          |((orbitCylinder γ T).map x).1 - s| < R}) u.map ((orbitCylinder γ T).moved Q) y ∧
        HasIntersectionNumber α (u.interior ×ˢ {w : ℂ | w ≠ 0 ∧
          |((orbitCylinder γ T).map (w : OnePoint ℂ)).1| < R}) u.map
            (fun w => raise s (g (w : OnePoint ℂ))) y := by
  have : T2Space (orbitCylinder γ T).Domain := inferInstanceAs (T2Space (OnePoint ℂ))
  have : IsManifold 𝓘(ℂ) ω (orbitCylinder γ T).Domain := sphere_isManifold
  have hE : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (orbitCylinder γ T).map
      (orbitCylinder γ T).interior := fun x hx => by
    obtain ⟨w, hw, rfl⟩ := mem_interior_orbitCylinder.1 hx
    exact (contMDiffAt_orbitCylinder hγ.1 hγ.2.2.1 (contMDiff_trajectory hα hγ.2.1)
      hw).contMDiffWithinAt
  have hEi : IsOpen (orbitCylinder γ T).interior := (orbitCylinder γ T).isOpen_interior
  have hEQ : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ ((orbitCylinder γ T).moved Q)
      (orbitCylinder γ T).interior :=
    (contMDiff_fst.comp_contMDiffOn hE).prodMk
      (hQ.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn hE))
  obtain ⟨-, K, H, hK, hKi, hH, hH01, hHK⟩ := hg
  obtain ⟨R₁, hR₁⟩ := hK.exists_bound_of_continuousOn (hE.continuousOn.mono hKi).fst
  refine ⟨R₁, fun u hu R₀ R s hR₀ hR hs => ?_⟩
  obtain ⟨hu1, -, hu3, hus, -⟩ := id hu
  let W : Set (orbitCylinder γ T).Domain := {x | x ∈ (orbitCylinder γ T).interior ∧
    |((orbitCylinder γ T).map x).1 - s| < R}
  let S : Set ℂ := {w : ℂ | w ≠ 0 ∧ |((orbitCylinder γ T).map (w : OnePoint ℂ)).1| < R}
  have hW : IsOpen W := (hE.continuousOn.fst.sub continuousOn_const).abs.isOpen_inter_preimage hEi
    isOpen_Iio
  have hB : IsCompact {x | x ∈ (orbitCylinder γ T).interior ∧
      |((orbitCylinder γ T).map x).1 - s| ≤ R₀} := by
    have h1 := isCompact_setOf_abs_orbitCylinder_le hα hγ (R₀ + |s|)
    have h2 : ContinuousOn (fun x => |((orbitCylinder γ T).map x).1 - s|)
        {x | x ∈ (orbitCylinder γ T).interior ∧ |((orbitCylinder γ T).map x).1| ≤ R₀ + |s|} :=
      (hE.continuousOn.fst.sub continuousOn_const).abs.mono fun x hx => hx.1
    convert h1.of_isClosed_subset (h2.preimage_isClosed_of_isClosed h1.isClosed isClosed_Iic)
      inter_subset_left using 1
    refine ext fun x => ⟨fun hx => ⟨⟨hx.1, ?_⟩, hx.2⟩, fun hx => ⟨hx.1.1, hx.2⟩⟩
    have h3 := abs_add_le (((orbitCylinder γ T).map x).1 - s) s
    rw [sub_add_cancel] at h3
    exact h3.trans (add_le_add_left hx.2 _)
  have hc : IsCompact {r ∈ u.interior ×ˢ W | u.map r.1 = (orbitCylinder γ T).moved Q r.2} := by
    convert hu.isCompact_setOf_eq hα hB (hEQ.continuousOn.mono fun x hx => hx.1) using 1
    ext r
    exact ⟨fun h => ⟨h.1.1, ⟨h.1.2.1, hs _ h.1.2.1 (h.2 ▸ mem_image_of_mem _ h.1.1) h.1.2.2⟩, h.2⟩,
      fun h => ⟨⟨h.1, h.2.1.1, h.2.1.2.trans_lt hR⟩, h.2.2⟩⟩
  obtain ⟨y, hy⟩ := exists_hasIntersectionNumber hα u.isOpen_interior hEi
    (u.isOpen_interior.prod hW) (prod_mono_right fun x hx => hx.1) hus hEQ hc
  refine ⟨y, hy, ?_⟩
  -- the part of the plane
  have hraise {w : ℂ} (hw : w ≠ 0) := orbitCylinder_map_exp_mul (γ := γ) hγ.1.ne' s hw
  let b : ℂ := Real.exp (2 * Real.pi / T * s)
  have hb : b ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have hmem {w : ℂ} (hw : w ≠ 0) : (w : OnePoint ℂ) ∈ (orbitCylinder γ T).interior :=
    mem_interior_orbitCylinder.2 ⟨w, hw, rfl⟩
  have hSo : IsOpen S := (continuousOn_const.mul (continuousOn_id.norm.log fun w hw =>
    norm_ne_zero_iff.2 hw)).abs.isOpen_inter_preimage (isOpen_ne (x := (0 : ℂ))) isOpen_Iio
  let χ (w : ℂ) : (orbitCylinder γ T).Domain := ((b * w : ℂ) : OnePoint ℂ)
  have hχs {w : ℂ} (hw : w ≠ 0) : ((orbitCylinder γ T).map (χ w)).1 - s =
      ((orbitCylinder γ T).map (w : OnePoint ℂ)).1 := by
    rw [sub_eq_iff_eq_add]
    exact congrArg Prod.fst (hraise hw)
  have hχ : IsSheetedCover χ S W 1 := by
    have h1 : χ '' S = W := by
      refine Subset.antisymm ?_ fun x hx => ?_
      · rintro _ ⟨w, hw, rfl⟩
        exact ⟨hmem (mul_ne_zero hb hw.1), (hχs hw.1).symm ▸ hw.2⟩
      · obtain ⟨w, hw, rfl⟩ := mem_interior_orbitCylinder.1 hx.1
        have h1 := mul_ne_zero (inv_ne_zero hb) hw
        have h2 : χ (b⁻¹ * w) = (w : OnePoint ℂ) := congrArg _ (mul_inv_cancel_left₀ hb w)
        exact ⟨b⁻¹ * w, ⟨h1, hχs h1 ▸ h2 ▸ hx.2⟩, h2⟩
    exact h1 ▸ isSheetedCover_coe hb hSo
  have h1 := hy.comp_cover hα he hχ u.isOpen_interior hW hus (hEQ.mono fun x hx => hx.1) hc
  rw [Nat.cast_one, one_mul] at h1
  -- the copy
  have hmov {w : ℂ} (hw : w ≠ 0) : (orbitCylinder γ T).moved Q (χ w) =
      raise s ((orbitCylinder γ T).moved Q (w : OnePoint ℂ)) :=
    congrArg (fun q : ℝ × M => (q.1, Q q.2)) (hraise hw)
  have hrc : Continuous (raise s : ℝ × M → ℝ × M) := by
    change Continuous fun q : ℝ × M => (q.1 + s, q.2)
    fun_prop
  have hHc : ContinuousOn (fun q : ℝ × ℂ => raise s (H q.1 (q.2 : OnePoint ℂ)))
      (Icc 0 1 ×ˢ {w | w ≠ 0}) := hrc.comp_continuousOn (hH.comp
    (f := fun q : ℝ × ℂ => (q.1, (q.2 : OnePoint ℂ))) (continuous_fst.prodMk
      (OnePoint.continuous_coe.comp continuous_snd)).continuousOn fun q hq => ⟨hq.1, hmem hq.2⟩)
  have h2 := HasIntersectionNumber.of_homotopy (α := α) (n := y) (G := fun _ => u.map)
    (H := fun t (w : ℂ) => raise s (H t (w : OnePoint ℂ))) (u.isOpen_interior.prod hSo) subset_rfl
    (hus.continuousOn.comp continuousOn_snd fun q hq => hq.2)
    (hHc.mono (prod_mono_right fun w hw => hw.1)) ?_ (h1.congr (fun _ _ => rfl) fun r hr => ?_)
  · exact h2.congr (fun _ _ => rfl) fun r hr => congrArg _ (hH01 _ (hmem hr.2.1)).2
  · have h2 := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (hχ.isCompact (fun x hx => ⟨hx.1, hx.2.trans_lt hR⟩) hB)
    convert (hu.isCompact_setOf_eq hα h2 (hHc.mono (prod_mono_right fun w hw => hw.1.1))).image
      (f := fun q : u.Domain × ℝ × ℂ => (q.2.1, q.1, q.2.2)) (by fun_prop) using 1
    ext ⟨t, z, w⟩
    constructor
    · rintro ⟨ht, ⟨hz, hw⟩, h3⟩
      have h4 := hmem (mul_ne_zero hb hw.1)
      refine ⟨(z, t, w), ⟨hz, ⟨ht, hw, h4, not_lt.1 fun h5 => h5.not_ge ?_⟩, h3⟩, rfl⟩
      refine hs (χ w) h4 ⟨z, hz, ?_⟩ ((congrArg _ (hχs hw.1)).trans_lt hw.2)
      rw [hχs hw.1] at h5
      refine h3.trans ((congrArg _ (hHK t ht _ ⟨hmem hw.1, fun h6 => ?_⟩)).trans (hmov hw.1).symm)
      exact ((hR₁ _ h6).trans hR₀).not_gt h5
    · rintro ⟨q, h4, h5⟩
      obtain ⟨rfl, rfl, rfl⟩ : q.2.1 = t ∧ q.1 = z ∧ q.2.2 = w := by simpa using h5
      exact ⟨h4.2.1.1, ⟨h4.1, h4.2.1.2.1⟩, h4.2.2⟩
  · exact (hmov hr.2.1).trans (congrArg _ (hH01 _ (hmem hr.2.1)).1.symm)

variable {X : M → ℝ × Space →L[ℝ] ℝ × Space} {Z : ℕ → Set (ℝ × M)} {c : ℕ → (ℂ → ℝ × M) → ℤ}
  {a : ℕ → ℝ} {K : ℕ → Type*} [∀ n, Fintype (K n)] {u : ∀ n, K n → Parametrisation M}
  {d : ∀ n, K n → ℕ} {ψ' : (x : M) → TangentSpace (𝓡 3) x} {p m : Set M →₀ ℕ}
  {𝒞 : Set (ℝ × M) →₀ ℕ} {v : ↥𝒞.support → Parametrisation M}

/-- **Intersections with a copy of a cylinder** pass to limits of curves: all of them lie in a part
of bounded height. -/
theorem IsResolution.exists_forall_sum_eq (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hγ : IsReebOrbit α γ T)
    (hv : IsResolution α X p m 𝒞 v) (hψ : ∀ k, IsFramedSurface α ψ (v k))
    (h : TendstoCurve α X univ Z c a (currentWeight 𝒞)) (hZ : ∀ n k, (u n k).image ⊆ Z n)
    (hc : ∀ n, CountsDiscs α (u n) (d n) (c n))
    (hg : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g (orbitCylinder γ T).interior)
    (hs : ∀ x ∈ (orbitCylinder γ T).interior, (fibre v (g x)).Subsingleton)
    (hgt : ∀ k, IsTransverseTo α (v k) (orbitCylinder γ T) g) :
    ∃ R₁, ∀ R, R₁ < R → ∀ᶠ n in atTop, (∀ k, IsFramedSurface α ψ' (u n k)) → ∀ x : K n → ℤ,
      (∀ k, HasIntersectionNumber α ((u n k).interior ×ˢ {w : ℂ | w ≠ 0 ∧
        |((orbitCylinder γ T).map (w : OnePoint ℂ)).1| < R}) (u n k).map
          (fun w => raise (a n) (g (w : OnePoint ℂ))) (x k)) →
        ∑ k, d n k * x k = ∑ k : ↥𝒞.support, 𝒞 (k : Set (ℝ × M)) *
          intersectionCount α (v k).map g ((v k).interior ×ˢ (orbitCylinder γ T).interior) := by
  have hE : ContinuousOn (fun w : ℂ => |((orbitCylinder γ T).map (w : OnePoint ℂ)).1|)
      {w | w ≠ 0} := (continuousOn_const.mul (continuousOn_id.norm.log fun w hw =>
    norm_ne_zero_iff.2 hw)).abs
  have hmem {w : ℂ} : (w : OnePoint ℂ) ∈ (orbitCylinder γ T).interior ↔ w ≠ 0 := by
    rw [mem_interior_orbitCylinder]
    exact ⟨fun ⟨_, h, h'⟩ => OnePoint.coe_injective h' ▸ h, fun h => ⟨w, h, rfl⟩⟩
  -- the heights of the common points
  have h1 : {w : ℂ | w ≠ 0 ∧ (fibre v (g (w : OnePoint ℂ))).Nonempty}.Finite := by
    refine ((finite_iUnion fun k => (hgt k).1.image Prod.snd).preimage
      OnePoint.coe_injective.injOn).subset ?_
    rintro w ⟨hw, r, hr⟩
    exact mem_iUnion.2 ⟨r.1, (r.2, (w : OnePoint ℂ)), ⟨⟨hr.1, hmem.2 hw⟩, hr.2⟩, rfl⟩
  obtain ⟨R₁, hR₁⟩ := (h1.image fun w : ℂ =>
    |((orbitCylinder γ T).map (w : OnePoint ℂ)).1|).bddAbove
  refine ⟨R₁, fun R hR => ?_⟩
  have hC : IsCompact {w : ℂ | w ≠ 0 ∧ |((orbitCylinder γ T).map (w : OnePoint ℂ)).1| ≤ R} := by
    convert (OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage_iff fun x hx => ?_).2
      (isCompact_setOf_abs_orbitCylinder_le hα hγ R) using 1
    · exact ext fun w => and_congr_left fun _ => hmem.symm
    · obtain ⟨w, -, rfl⟩ := mem_interior_orbitCylinder.1 hx.1
      exact mem_range_self w
  have hgc : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun w : ℂ => g (w : OnePoint ℂ))
      {w | w ≠ 0} := by
    have h2 := (isSheetedCover_coe one_ne_zero isOpen_univ).contMDiffOn
    simp only [one_mul] at h2
    exact hg.comp (h2.mono (subset_univ _)) fun w hw => hmem.2 hw
  have h2 := hv.eventually_sum_eq hα he hψ h hZ hc (ψ' := ψ') isOpen_ne hgc hC (fun w hw => hw.1)
    (hE.isOpen_inter_preimage isOpen_ne isOpen_Iio) (fun w hw => ⟨hw.1, le_of_lt hw.2⟩)
    (fun w hw hf => ⟨hw.1, (hR₁ (mem_image_of_mem _ ⟨hw.1, hf⟩)).trans_lt hR⟩)
    (fun w hw => hs _ (hmem.2 hw.1)) fun k r hr he => ?_
  · filter_upwards [h2] with n h2 hu x hx
    refine (h2 hu x hx).trans (Finset.sum_congr rfl fun k _ => congrArg _ ?_)
    refine finsum_mem_eq_of_bijOn (Prod.map id fun w : ℂ => (w : OnePoint ℂ))
      ⟨fun r hr => ⟨⟨hr.1.1, hmem.2 hr.1.2.1⟩, hr.2⟩,
        (injective_id.prodMap OnePoint.coe_injective).injOn, ?_⟩
      fun r hr => intersectionSign_coe hg hr.1.2.1
    rintro ⟨z, x⟩ ⟨⟨hz, hx⟩, he⟩
    obtain ⟨w, hw, rfl⟩ := mem_interior_orbitCylinder.1 hx
    exact ⟨(z, w), ⟨⟨hz, hw, (hR₁ (mem_image_of_mem _ ⟨hw, ⟨k, z⟩, hz, he⟩)).trans hR.le⟩, he⟩, rfl⟩
  · rw [intersectionSign_coe hg hr.2.1]
    exact (hgt k).2 (r.1, (r.2 : OnePoint ℂ)) ⟨hr.1, hmem.2 hr.2.1⟩ he

end EmbeddedContact
