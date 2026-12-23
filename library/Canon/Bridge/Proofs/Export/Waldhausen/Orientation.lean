/-
Orientations in local homology and atlases of local degree one.
-/
import Canon.Bridge.Proofs.KneserMilnor.TopOrientation
import Canon.Bridge.Proofs.Manifold.LocalDegree
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.SingularHomology.Reflection
import Canon.Lemmas.SingularHomology.RelativeHomotopy
import Canon.Lemmas.Topology.LocalDegreeDichotomy
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability

/-!
# Orientability through local homology and through local degree

A homeomorphism between open sets of `ℝⁿ` of local degree one at a point carries the generator of
the local homology there to the generator at the image: the deformation of the difference maps,
scaled to go to zero at the point, is a homotopy of maps of pairs. Conversely, as the reflection
carries each generator to its negative, a homeomorphism that carries the generators has local
degree one. So the orientations of a manifold in local homology are the same as the atlases of its
interior with changes of charts of local degree one, with boundary or without, compact or not.

## Main results

* `Export.carries_of_isOrientationPreservingAt`, `Export.isOrientationPreservingAt_of_carries`:
  the two readings of preserving orientation at a point.
* `Export.isOrientableManifold_iff_orientation`: the two notions of an orientable manifold.
-/

open AlgebraicTopology Set Filter Topology Metric KneserMilnor DoubleModels
open scoped unitInterval

noncomputable section

namespace Export

variable {n : ℕ}

/-- Euclidean space has a family of generators of its local homology. -/
private theorem exists_isFamilyOn_euclidean :
    ∃ ν : ClassFamily n (EuclideanSpace ℝ (Fin n)), IsFamilyOn ν univ := by
  obtain ⟨μ₀, h₀⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ
    (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n)))
    (mem_univ (0 : EuclideanSpace ℝ (Fin n))) finrank_euclideanSpace_fin
  obtain ⟨μ, -, hμ, hb⟩ :=
    homologyAlong.exists_isLocallyConsistent_of_singleton ℤ (0 : EuclideanSpace ℝ (Fin n)) n μ₀
  have hv : IsOpenEmbedding
      (Subtype.val : ↥(univ : Set (EuclideanSpace ℝ (Fin n))) → EuclideanSpace ℝ (Fin n)) :=
    isOpen_univ.isOpenEmbedding_subtypeVal
  obtain ⟨ω, hω⟩ := homologyAlong.exists_map_eq (R := ℤ) _ hv μ
  refine ⟨μ, isOpen_univ, fun x _ => ⟨Homeomorph.ulift.symm.toOpenPartialHomeomorph, mem_univ x⟩,
    ω, hμ.of_map_eq _ hv hω, fun p => ?_, hω⟩
  refine (TopManifold.span_singleton_apply_eq_top_iff _
    (homologyAlong.bijective_map ℤ _ hv p n) _).1 ?_
  rw [hω]
  exact (span_singleton_eq_top_iff_bijective_smul (hb h₀ _) _).2 (hb h₀ _)

variable {ν : ClassFamily n (EuclideanSpace ℝ (Fin n))}

/-- A translation carries a family of generators of Euclidean space to itself: it is the square
of the translation by half the vector. -/
private theorem carries_translation (hν : IsFamilyOn ν univ) (v p : EuclideanSpace ℝ (Fin n)) :
    Carries ν ν (fun y => y + v) p := by
  set h := fun y : EuclideanSpace ℝ (Fin n) => y + (2⁻¹ : ℝ) • v
  have hh : h ∘ h = fun y => y + v := funext fun y => by
    simp only [h, Function.comp_apply]
    module
  rw [← hh]
  have hemb : IsOpenEmbedding h := (Homeomorph.addRight ((2⁻¹ : ℝ) • v)).isOpenEmbedding
  rcases carries_or_carries_neg hν hν isPreconnected_univ
      (hemb.comp isOpen_univ.isOpenEmbedding_subtypeVal) (mapsTo_univ _ _) with H | H
  · exact (H p (mem_univ _)).comp (H _ (mem_univ _))
  · have := (H p (mem_univ _)).comp (H (h p) (mem_univ _)).neg
    rwa [neg_neg] at this

/-- A reflection carries a locally consistent family of generators to its negative. -/
private theorem carries_reflect [NeZero n] (hν : IsFamilyOn ν univ)
    (p : EuclideanSpace ℝ (Fin n)) : Carries ν (-ν) (reflect n) p := by
  obtain ⟨-, -, ω, hc, -, hω⟩ := hν
  have hcν : IsLocallyConsistent ℤ n ν :=
    hc.of_map_eq_of_surjective (Subtype.val : ↥(univ : Set (EuclideanSpace ℝ (Fin n))) → _)
      isOpen_univ.isOpenEmbedding_subtypeVal (fun y => ⟨⟨y, mem_univ y⟩, rfl⟩) hω
  exact Carries.intro (f := reflect n) (e := id) IsOpenEmbedding.id p (continuous_reflect n)
    (reflect_injective n) (ν p) (homologyAlong.map_eq_of_eq_id ℤ id _ _ (fun _ => rfl) ν p)
    (hcν.map_reflect p)

/-- Of two maps joined by a homotopy that meets a value only at one point, one sends a class to
the class at that value if the other does. -/
private theorem map_eq_of_homotopy_point {W Y : Type} [TopologicalSpace W] [TopologicalSpace Y]
    {f₀ f₁ : W → Y} (hc₀ : Continuous f₀) (hi₀ : Function.Injective f₀) (hc₁ : Continuous f₁)
    (hi₁ : Function.Injective f₁) (w : W) (hw : f₁ w = f₀ w) (H : C(W × I, Y))
    (h0 : ∀ x, H (x, 0) = f₀ x) (h1 : ∀ x, H (x, 1) = f₁ x)
    (hH : ∀ x, x ≠ w → ∀ t, H (x, t) ≠ f₀ w) {μ : ClassFamily n Y}
    {α : homologyAlong ℤ ({w} : Set W) n}
    (h : (homologyAlong.map ℤ f₁ hc₁ hi₁ w n).hom α = μ (f₁ w)) :
    (homologyAlong.map ℤ f₀ hc₀ hi₀ w n).hom α = μ (f₀ w) := by
  have key : ∀ z (_ : f₁ w = z)
      (hm : MapsTo (⟨f₁, hc₁⟩ : C(W, Y)) ({w}ᶜ : Set W) ({z}ᶜ : Set Y)),
      (relativeHomology.map ℤ (⟨f₁, hc₁⟩ : C(W, Y)) (subset_univ ({w}ᶜ : Set W))
        (subset_univ ({z}ᶜ : Set Y)) (mapsTo_univ _ _) hm n).hom α = μ z := by
    rintro z rfl hm
    exact h
  have hm₁ : MapsTo (⟨f₁, hc₁⟩ : C(W, Y)) ({w}ᶜ : Set W) ({f₀ w}ᶜ : Set Y) :=
    fun x hx e => hx (hi₁ (e.trans hw.symm))
  refine Eq.trans ?_ (key (f₀ w) hw hm₁)
  exact congrArg (fun φ => φ.hom α) (relativeHomology.map_eq_of_homotopy ℤ
    (f := ⟨f₀, hc₀⟩) (g := ⟨f₁, hc₁⟩) (B := ({w}ᶜ : Set W)) (B' := ({f₀ w}ᶜ : Set Y))
    (fun x hx e => hx (hi₀ e)) hm₁ H h0 h1 (fun x hx t => hH x hx t) n)

/-- **Local degree one gives the generators**: a homeomorphism of open sets of Euclidean space of
local degree one at a point carries the generator there to the generator at the image. -/
theorem carries_of_isOrientationPreservingAt (hν : IsFamilyOn ν univ)
    {g : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ g.source) (h : IsOrientationPreservingAt g p) :
    Carries ν ν g p := by
  classical
  obtain ⟨-, ε, hε, φ, ψ, hφ, hψ, ⟨K⟩⟩ := h
  obtain ⟨δ, hδ, hδs⟩ := Metric.nhds_basis_ball.mem_iff.1 (g.open_source.mem_nhds hp)
  set r := min ε δ
  have hr : 0 < r := lt_min hε hδ
  have hrs : ball p r ⊆ g.source := (ball_subset_ball (min_le_right _ _)).trans hδs
  let W : Type := ↥(ball p r)
  let e : W → EuclideanSpace ℝ (Fin n) := Subtype.val
  let w : W := ⟨p, mem_ball_self hr⟩
  have he : IsOpenEmbedding e := isOpen_ball.isOpenEmbedding_subtypeVal
  obtain ⟨α, hα⟩ := (homologyAlong.bijective_map ℤ e he w n).2 (ν p)
  let τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y => y + (g p - p)
  have hτc : Continuous (τ ∘ e) := ((continuous_id.add continuous_const).comp he.continuous :)
  have hτi : Function.Injective (τ ∘ e) := (add_left_injective (g p - p)).comp he.injective
  have hτ := (carries_translation hν (g p - p) p).map_eq he (w := w) hτc hτi α hα
  have hgc : Continuous (g ∘ e) := (g.continuousOn.mono hrs).domRestrict
  have hgi : Function.Injective (g ∘ e) := (g.injOn.mono hrs).injective
  have hτp : τ p = g p := add_sub_cancel p (g p)
  let cf : W × I → ℝ := fun z => (1 - (z.2 : ℝ)) * ‖g z.1.1 - g p‖ + z.2 * ‖z.1.1 - p‖
  let dir : W × I → EuclideanSpace ℝ (Fin n) := fun z =>
    if hz : z.1.1 = p then 0 else
      (K (z.2, ⟨z.1.1, ball_subset_ball (min_le_left ε δ) z.1.2, hz⟩) :
        {v : EuclideanSpace ℝ (Fin n) // v ≠ 0}).1
  let Hf : W × I → EuclideanSpace ℝ (Fin n) := fun z => g p + cf z • (‖dir z‖⁻¹ • dir z)
  have hcfc : Continuous cf := by
    have h1 : Continuous fun z : W × I => g z.1.1 := hgc.comp continuous_fst
    have h2 : Continuous fun z : W × I => z.1.1 := continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
      (h1.sub continuous_const).norm).add
      ((continuous_subtype_val.comp continuous_snd).mul (h2.sub continuous_const).norm)
  have hcf0 : ∀ z, 0 ≤ cf z := fun z =>
    add_nonneg (mul_nonneg (sub_nonneg.2 z.2.2.2) (norm_nonneg _))
      (mul_nonneg z.2.2.1 (norm_nonneg _))
  have hHc : Continuous Hf := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z.1.1 = p
    · have hz0 : cf z = 0 := by simp [cf, hz]
      have hHz : Hf z = g p := by simp [Hf, hz0]
      rw [ContinuousAt, hHz, tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun z' => ?_)
        (hz0 ▸ hcfc.tendsto z)
      simp only [Hf, add_sub_cancel_left]
      rw [norm_smul, norm_smul, norm_inv, norm_norm, Real.norm_of_nonneg (hcf0 z')]
      refine mul_le_of_le_one_right (hcf0 z') ?_
      rcases eq_or_ne ‖dir z'‖ 0 with h0 | h0 <;> simp [h0]
    · have hopen : IsOpen {z' : W × I | z'.1.1 ≠ p} :=
        isOpen_ne_fun (continuous_subtype_val.comp continuous_fst) continuous_const
      have hKc : ContinuousOn dir {z' : W × I | z'.1.1 ≠ p} := by
        rw [continuousOn_iff_continuous_domRestrict]
        have : {z' : W × I | z'.1.1 ≠ p}.domRestrict dir = fun z' =>
            (K (z'.1.2, ⟨z'.1.1.1, ball_subset_ball (min_le_left ε δ) z'.1.1.2, z'.2⟩) :
              {v : EuclideanSpace ℝ (Fin n) // v ≠ 0}).1 :=
          funext fun z' => dif_neg z'.2
        rw [this]
        exact continuous_subtype_val.comp (K.continuous.comp
          ((continuous_snd.comp continuous_subtype_val).prodMk
            ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk
              _)))
      have hd := hKc.continuousAt (hopen.mem_nhds hz)
      have hne : ‖dir z‖ ≠ 0 := by
        rw [norm_ne_zero_iff, show dir z = _ from dif_neg hz]
        exact (K (z.2, _)).2
      exact continuousAt_const.add (hcfc.continuousAt.smul ((hd.norm.inv₀ hne).smul hd))
  have hend : ∀ {v : EuclideanSpace ℝ (Fin n)}, v ≠ 0 → ‖v‖ • (‖v‖⁻¹ • v) = v := fun hv =>
    smul_inv_smul₀ (norm_ne_zero_iff.2 hv) _
  refine Carries.intro he w hgc hgi α hα (map_eq_of_homotopy_point hgc hgi hτc hτi w hτp
    ⟨Hf, hHc⟩ (fun x => ?_) (fun x => ?_) (fun x hx t => ?_) hτ)
  · by_cases hz : x.1 = p
    · simp [Hf, cf, hz, e]
    · have hd : dir (x, 0) = g x.1 - g p := by
        simp [dir, hz, K.apply_zero, hφ]
      change g p + cf (x, 0) • (‖dir (x, 0)‖⁻¹ • dir (x, 0)) = g x.1
      rw [hd, show cf (x, 0) = ‖g x.1 - g p‖ by simp [cf], hend (sub_ne_zero.2 fun h' =>
        hz (g.injOn (hrs x.2) hp h')), add_sub_cancel]
  · by_cases hz : x.1 = p
    · simp [Hf, cf, hz, e, τ, add_sub_cancel]
    · have hd : dir (x, 1) = x.1 - p := by
        simp [dir, hz, K.apply_one, hψ]
      change g p + cf (x, 1) • (‖dir (x, 1)‖⁻¹ • dir (x, 1)) = x.1 + (g p - p)
      rw [hd, show cf (x, 1) = ‖x.1 - p‖ by simp [cf], hend (sub_ne_zero.2 hz)]
      abel
  · have hz : x.1 ≠ p := fun h' => hx (Subtype.ext h')
    have hne : dir (x, t) ≠ 0 := by
      rw [show dir (x, t) = _ from dif_neg hz]
      exact (K (t, _)).2
    have hcpos : 0 < cf (x, t) := by
      rcases eq_or_lt_of_le t.2.1 with h0 | h0
      · simp [cf, ← h0, sub_eq_zero]
        exact fun h' => hz (g.injOn (hrs x.2) hp h')
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 t.2.2) (norm_nonneg _))
          (mul_pos h0 (norm_pos_iff.2 (sub_ne_zero.2 hz)))
    intro h'
    have h'' : cf (x, t) • (‖dir (x, t)‖⁻¹ • dir (x, t)) = 0 := add_eq_left.1 h'
    exact smul_ne_zero hcpos.ne' (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hne)) hne) h''

/-- **The generators give local degree one.** -/
theorem isOrientationPreservingAt_of_carries [NeZero n] (hn : 2 ≤ n) (hν : IsFamilyOn ν univ)
    {g : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ g.source) (h : Carries ν ν g p) :
    IsOrientationPreservingAt g p := by
  let R := Submodule.reflection
    (ℝ ∙ (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin n)))ᗮ
  have hR : LinearMap.det (R.toLinearEquiv :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = -1 := by
    change LinearMap.det (Submodule.reflection _).toLinearMap = -1
    rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
      finrank_span_singleton (by simp)]
    norm_num
  have hRr : (R : EuclideanSpace ℝ (Fin n) → _) = reflect n := funext fun v => PiLp.ext fun i => by
    rcases eq_or_ne i 0 with rfl | hi
    · rw [reflect_apply_zero]
      simp [R, Submodule.reflection_orthogonal, Submodule.reflection_singleton_apply,
        EuclideanSpace.inner_single_left]
      ring
    · rw [reflect_apply_of_ne n v hi]
      simp [R, Submodule.reflection_orthogonal, Submodule.reflection_singleton_apply,
        EuclideanSpace.inner_single_left, hi]
  rcases LocalDegree.isOrientationPreservingAt_or_comp (by simpa using hn) g.open_source
      g.continuousOn g.injOn hp R hR with h' | h'
  · exact h'
  · exfalso
    have h1 : Carries ν ν (g.transHomeomorph R.toHomeomorph) p :=
      carries_of_isOrientationPreservingAt hν hp h'
    have h2 : Carries ν (-ν) (g.transHomeomorph R.toHomeomorph) p :=
      (show (g.transHomeomorph R.toHomeomorph : _ → _) = reflect n ∘ g by rw [← hRr]; rfl) ▸
        h.comp (carries_reflect hν (g p))
    exact hν.ne_neg (mem_univ _) (h1.unique h2)

variable [NeZero n] {M : Type} [TopologicalSpace M]

/-- An orientation in local homology gives an atlas of local degree one. -/
theorem isOrientableManifold_of_orientation (hn : 2 ≤ n)
    (hM : TopManifold.IsTopologicalManifold n M) (o : TopManifold.Orientation n M) :
    Canon.IsOrientableManifold n M := by
  obtain ⟨ν, hν⟩ := exists_isFamilyOn_euclidean (n := n)
  have := hM.t2Space
  have := regularSpace_of_manifold hM
  have hI := KneserMilnor.isOpen_manifoldInterior hM
  have hint : TopManifold.manifoldInterior n M = Canon.manifoldInterior n M := by
    rw [← hM.compl_boundary_eq_other]
    exact Set.ext fun x => ⟨fun hx => hx, fun hx => fun {_} => hx⟩
  set μ := localClass o
  have hμ : IsFamilyOn μ (TopManifold.manifoldInterior n M) := isFamilyOn_localClass o hM
  refine ⟨hM.toOther, {e | ∀ x ∈ e.source, Carries μ ν e x}, fun x hx => ?_,
    fun e he e' he' x hx => ?_⟩
  · rw [← hint] at hx
    obtain ⟨e₀, hxe⟩ : ∃ e₀ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)),
        x ∈ e₀.source := by
      rcases hM.exists_chart x with h | ⟨Φ, hΦ, h0⟩
      exacts [h, absurd (show x ∈ TopManifold.boundary n M from ⟨Φ, hΦ, h0⟩) hx]
    have hO : IsOpen (e₀.target ∩ e₀.symm ⁻¹' TopManifold.manifoldInterior n M) :=
      e₀.isOpen_inter_preimage_symm hI
    obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_ball.mem_iff.1 (hO.mem_nhds
      ⟨e₀.map_source hxe, show e₀.symm (e₀ x) ∈ TopManifold.manifoldInterior n M by
        rw [e₀.left_inv hxe]; exact fun {_} => hx⟩)
    let e := e₀.trans (OpenPartialHomeomorph.ofSet (ball (e₀ x) r) isOpen_ball)
    have het : e.target = ball (e₀ x) r :=
      inter_eq_left.2 fun v hv => (hball hv).1
    have hes : e.source = e.symm '' ball (e₀ x) r := by
      rw [← het, e.symm_image_target_eq_source]
    have hpc : IsPreconnected e.source :=
      hes ▸ (convex_ball _ r).isPreconnected.image _ (het ▸ e.continuousOn_symm)
    have hsub : e.source ⊆ TopManifold.manifoldInterior n M := fun y hy => by
      have h' : e₀.symm (e₀ y) ∈ TopManifold.manifoldInterior n M := fun {_} => (hball hy.2).2
      rwa [e₀.left_inv hy.1] at h'
    have hxs : x ∈ e.source := ⟨hxe, mem_ball_self hr⟩
    rcases carries_or_carries_neg (hμ.mono e.open_source hsub) hν hpc e.isOpenEmbedding_restrict
        (mapsTo_univ _ _) with h | h
    · exact ⟨e, h, hxs⟩
    · refine ⟨e.transHomeomorph (reflectHomeomorph n), fun y hy => ?_, hxs⟩
      have h' := (h y hy).comp (carries_reflect hν (e y)).neg
      rwa [neg_neg] at h'
  · obtain ⟨hxe, hxe'⟩ := hx
    set g := e.symm.trans e'
    have hg : e x ∈ g.source := ⟨e.map_source hxe, by simpa [e.left_inv hxe] using hxe'⟩
    refine Bridge.otherPreservingAt_of_preservingAt
      (isOrientationPreservingAt_of_carries (g := g) hn hν hg ?_)
    refine Carries.of_comp e.open_source hxe e.isOpenEmbedding_restrict (he x hxe) ?_
    refine (he' x hxe').congr ?_
    filter_upwards [e.open_source.mem_nhds hxe] with y hy
    simp [g, e.left_inv hy]

/-- An atlas of local degree one gives an orientation in local homology. -/
theorem nonempty_orientation_of_isOrientableManifold (h : Canon.IsOrientableManifold n M) :
    Nonempty (TopManifold.Orientation n M) := by
  classical
  obtain ⟨ν, hν⟩ := exists_isFamilyOn_euclidean (n := n)
  obtain ⟨hM', A, hcov, hA⟩ := h
  have hM := TopManifold.IsTopologicalManifold.ofOther hM'
  have := hM.t2Space
  have := regularSpace_of_manifold hM
  have hint : TopManifold.manifoldInterior n M = Canon.manifoldInterior n M := by
    rw [← hM.compl_boundary_eq_other]
    exact Set.ext fun x => ⟨fun hx => hx, fun hx => fun {_} => hx⟩
  choose κ hκ using fun e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)) =>
    exists_carries (f := e.symm) e.open_target e.symm.isOpenEmbedding_restrict ν
  let μ : ClassFamily n M := fun x =>
    if hx : ∃ e ∈ A, x ∈ e.source then κ hx.choose x else 0
  have hμe : ∀ e ∈ A, ∀ x ∈ e.source, μ x = κ e x := by
    intro e he x hxe
    have hx : ∃ e ∈ A, x ∈ e.source := ⟨e, he, hxe⟩
    obtain ⟨he', hxe'⟩ := hx.choose_spec
    set e' := hx.choose
    rw [show μ x = κ e' x from dif_pos hx]
    set g := e.symm.trans e'
    have hg : e x ∈ g.source := ⟨e.map_source hxe, by simpa [e.left_inv hxe] using hxe'⟩
    have hgc : Carries ν ν g (e x) := carries_of_isOrientationPreservingAt hν hg
      (Bridge.preservingAt_of_otherPreservingAt
        (Canon.OpenPartialHomeomorph.eventually_continuousAt g hg) (hA e he e' he' x ⟨hxe, hxe'⟩))
    have h1 : Carries ν (κ e') e.symm (e x) := by
      refine (hgc.comp (hκ e' (g (e x)) (g.map_source hg).1)).congr ?_
      filter_upwards [g.open_source.mem_nhds hg] with y hy
      exact e'.left_inv hy.2
    have := h1.unique (hκ e (e x) (e.map_source hxe))
    rwa [e.left_inv hxe] at this
  have hfam : IsFamilyOn μ (TopManifold.manifoldInterior n M) := by
    refine IsFamilyOn.of_local fun x hx => ?_
    obtain ⟨e, he, hxe⟩ := hcov x (hint ▸ hx)
    refine ⟨e.source, hxe, fun y hy => hint.ge ⟨e, hy⟩, ?_⟩
    rw [← e.symm_image_target_eq_source]
    refine (hν.mono e.open_target (subset_univ _)).image e.symm.isOpenEmbedding_restrict
      fun v hv => (hκ e v hv).congr_target ?_
    rw [hμe e he (e.symm v) (e.map_target hv)]
  obtain ⟨o, -⟩ := exists_orientation hM hfam
  exact ⟨o⟩

/-- **The two notions of an orientable manifold agree**, with boundary or without, compact or
not, from the dimension two on. -/
theorem isOrientableManifold_iff_orientation (hn : 2 ≤ n) :
    Canon.IsOrientableManifold n M ↔
      TopManifold.IsTopologicalManifold n M ∧ Nonempty (TopManifold.Orientation n M) :=
  ⟨fun h => ⟨TopManifold.IsTopologicalManifold.ofOther h.1,
      nonempty_orientation_of_isOrientableManifold h⟩,
    fun h => h.2.elim (isOrientableManifold_of_orientation hn h.1)⟩

end Export

end
