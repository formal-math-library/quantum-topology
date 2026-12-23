/-
What is left of a bordered diagram on a closed surface when the disc is taken out.
-/
import Canon.Lemmas.BorderedFloer.PointedDiagram.Basic
import Canon.Lemmas.BorderedFloer.PointedDiagram.Chart
import Canon.Lemmas.HandleCalculus.Gompf.ConnectedFibre.Disc
import Canon.Lemmas.Manifold3.HandlebodySurface
import Canon.Lemmas.Surface.StandardSum
import Canon.Lemmas.Surface.TypeBoundary

/-!
# The surface outside the disc

## Main results

* `BorderedFloer.IsDiscFilling.isBorderedPointedDiagram`
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace BorderedFloer

variable {F M : Type*} [TopologicalSpace F] [TopologicalSpace M] {S : Set M} {g : ℕ}
  {e : OpenPartialHomeomorph S ℂ} {u : Circle → F} {f : F → M}

/-- The chart of a disc as a map of the plane. -/
def plane (e : OpenPartialHomeomorph S ℂ) (z : ℂ) : S :=
  e.symm (squeeze z)

theorem isOpenEmbedding_plane (he : e.target = ball 0 1) : IsOpenEmbedding (plane e) :=
  (squeeze.trans e.symm).isOpenEmbedding <| eq_univ_of_forall fun z =>
    ⟨mem_univ z, show squeeze z ∈ e.target from he ▸ squeeze.map_source (mem_univ z)⟩

theorem image_plane_ball : plane e '' ball 0 1 = e.symm '' ball 0 (1 / 2) := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, mem_ball_zero_iff.2 ((norm_squeeze_lt_iff z).2 (mem_ball_zero_iff.1 hz)), rfl⟩
  · rintro ⟨w, hw, rfl⟩
    have hw1 : w ∈ squeeze.target := ball_subset_ball (by norm_num) hw
    refine ⟨squeeze.symm w, ?_, by rw [plane, squeeze.right_inv hw1]⟩
    rw [mem_ball_zero_iff, ← norm_squeeze_lt_iff, squeeze.right_inv hw1]
    exact mem_ball_zero_iff.1 hw

theorem mem_borderedSurface_iff {x : M} :
    x ∈ borderedSurface S e ↔ ∃ h : x ∈ S, (⟨x, h⟩ : S) ∉ plane e '' ball 0 1 := by
  rw [image_plane_ball, borderedSurface]
  constructor
  · rintro ⟨h, hx⟩
    exact ⟨h, fun ⟨w, hw, hwx⟩ => hx ⟨w, hw, congrArg Subtype.val hwx⟩⟩
  · rintro ⟨h, hx⟩
    exact ⟨h, fun ⟨w, hw, hwx⟩ => hx ⟨w, hw, Subtype.ext hwx⟩⟩

/-- **In the disc the loops of a bordered diagram are diameters.** -/
theorem IsBorderedDiagram.exists_axis {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M}
    {l : Fin 2 → Circle → M} {x : M} (h : IsBorderedDiagram S a b l e x) (s : Fin 2) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ z, (plane e z : M) ∈ range (l s) ↔ ∃ r : ℝ, z = r * v := by
  have hz : ∀ z : ℂ, (1 + ‖z‖)⁻¹ ≠ 0 := fun z => by have := norm_nonneg z; positivity
  fin_cases s
  · refine ⟨1, norm_one, fun z => ?_⟩
    refine ((h.isCrossingChart.2.2 _ (squeeze.map_source (mem_univ z))).1).trans ?_
    rw [squeeze_apply, Complex.smul_im, smul_eq_zero, or_iff_right (hz z)]
    exact ⟨fun h => ⟨z.re, Complex.ext (by simp) (by simp [h])⟩, fun ⟨r, hr⟩ => by simp [hr]⟩
  · refine ⟨Complex.I, Complex.norm_I, fun z => ?_⟩
    refine ((h.isCrossingChart.2.2 _ (squeeze.map_source (mem_univ z))).2).trans ?_
    rw [squeeze_apply, Complex.smul_re, smul_eq_zero, or_iff_right (hz z)]
    exact ⟨fun h => ⟨z.im, Complex.ext (by simp [h]) (by simp)⟩, fun ⟨r, hr⟩ => by simp [hr]⟩

namespace IsDiscFilling

variable (hf : IsDiscFilling S e u f)
include hf

/-- The surface as a part of the closed one. -/
def toSurface (x : F) : S :=
  ⟨f x, (mem_borderedSurface_iff.1 (hf.range_eq ▸ mem_range_self x)).1⟩

theorem isEmbedding_toSurface : IsEmbedding hf.toSurface :=
  hf.isEmbedding.codRestrict _ _

theorem range_toSurface : range hf.toSurface = (plane e '' ball 0 1)ᶜ := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact (mem_borderedSurface_iff.1 (hf.range_eq ▸ mem_range_self y)).2
  · intro hx
    obtain ⟨y, hy⟩ := hf.range_eq.symm.subset (mem_borderedSurface_iff.2 ⟨x.2, hx⟩)
    exact ⟨y, Subtype.ext hy⟩

/-- Curves separate the surface if and only if they separate the part outside the disc. -/
theorem isConnected_sdiff_iff {A : Set M} {A' : Set F} (h : ∀ x, f x ∈ A ↔ x ∈ A') :
    IsConnected (borderedSurface S e \ A) ↔ IsConnected A'ᶜ := by
  have : borderedSurface S e \ A = f '' A'ᶜ := by
    rw [← hf.range_eq]
    ext y
    constructor
    · rintro ⟨⟨x, rfl⟩, hx⟩
      exact ⟨x, mt (h x).2 hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, mt (h x).1 hx⟩
  rw [this]
  exact and_congr image_nonempty hf.isEmbedding.isInducing.isPreconnected_image

/-- The boundary circle is the unit circle of the plane. -/
theorem mem_range_iff (x : F) : x ∈ range u ↔ hf.toSurface x ∈ plane e '' sphere 0 1 := by
  obtain ⟨ψ, -, hψ⟩ := hf.exists_isTurn
  have hψ' : ∀ w, hf.toSurface (u w) = plane e ((ψ w)⁻¹ : Circle) := fun w =>
    Subtype.ext (by rw [plane, squeeze_circle]; exact hψ w)
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨_, mem_sphere_zero_iff_norm.2 (Circle.norm_coe _), (hψ' w).symm⟩
  · rintro ⟨z, hz, hzx⟩
    obtain ⟨v, rfl⟩ : ∃ v : Circle, (v : ℂ) = z :=
      ⟨⟨z, show z ∈ Submonoid.unitSphere ℂ from hz⟩, rfl⟩
    refine ⟨ψ.symm v⁻¹, hf.isEmbedding_toSurface.injective ?_⟩
    rw [hψ', ψ.apply_symm_apply, inv_inv, ← hzx]

/-- **The surface has one boundary circle**, and this is `u`. -/
theorem isOfType_and_boundary (he : e.target = ball 0 1) (θ : S ≃ₜ Surface.standard g) :
    Surface.IsOfType F g 1 0 ∧ range u = TopManifold.boundary 2 F := by
  have := θ.symm.t2Space
  let E : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let D : EuclideanSpace ℝ (Fin 2) → S := plane e ∘ E
  have hD : IsOpenEmbedding D := (isOpenEmbedding_plane he).comp E.toHomeomorph.isOpenEmbedding
  have hball : D '' ball 0 1 = plane e '' ball 0 1 := by
    rw [image_comp, E.image_ball, map_zero]
  have hsphere : D '' sphere 0 1 = plane e '' sphere 0 1 := by
    rw [image_comp, E.image_sphere, map_zero]
  let k : F ≃ₜ ↥(((⋃ _ : Fin 1, D '' ball 0 1) ∪ ∅)ᶜ) := hf.isEmbedding_toSurface.toHomeomorph.trans
    (Homeomorph.setCongr (by rw [hf.range_toSurface, iUnion_const, union_empty, hball]))
  refine ⟨((Surface.isOfType_compl_image_ball θ hD).of_homeomorph (Homeomorph.setCongr
    (by rw [iUnion_const, union_empty]))).of_homeomorph k.symm, ?_⟩
  ext x
  rw [← TopManifold.preimage_boundary k, mem_preimage, Surface.mem_boundary_compl_discs_iff
    (fun _ => D) ∅ ?_ (fun _ => hD) (fun i j hij => absurd (Subsingleton.elim i j) hij) finite_empty
    (fun _ => disjoint_empty _), iUnion_const, hsphere, hf.mem_range_iff]
  · rfl
  · exact fun y => (Surface.isPlanarAt_homeomorph_iff θ).1 (Surface.StandardModel.exists_chart g _)

/-- Off the boundary the surface is open in the closed one. -/
def interiorHomeomorph [T2Space S] (he : e.target = ball 0 1) : OpenPartialHomeomorph F S where
  toFun := hf.toSurface
  invFun := have : Nonempty F := ⟨u 1⟩; Function.invFun hf.toSurface
  source := (range u)ᶜ
  target := (plane e '' closedBall 0 1)ᶜ
  map_source' x hx := by
    rw [← ball_union_sphere, image_union, compl_union, ← hf.range_toSurface]
    exact ⟨mem_range_self x, mt (hf.mem_range_iff x).2 hx⟩
  map_target' y hy := by
    have : Nonempty F := ⟨u 1⟩
    rw [← ball_union_sphere, image_union, compl_union, ← hf.range_toSurface] at hy
    rw [mem_compl_iff, hf.mem_range_iff, Function.invFun_eq hy.1]
    exact hy.2
  left_inv' x _ := have : Nonempty F := ⟨u 1⟩
    Function.leftInverse_invFun hf.isEmbedding_toSurface.injective x
  right_inv' y hy := by
    have : Nonempty F := ⟨u 1⟩
    rw [← ball_union_sphere, image_union, compl_union, ← hf.range_toSurface] at hy
    exact Function.invFun_eq hy.1
  open_source := by
    have : range u = hf.toSurface ⁻¹' (plane e '' sphere 0 1) := ext hf.mem_range_iff
    rw [this]
    exact (((isCompact_sphere 0 1).image (isOpenEmbedding_plane he).continuous).isClosed.preimage
      hf.isEmbedding_toSurface.continuous).isOpen_compl
  open_target := ((isCompact_closedBall 0 1).image
    (isOpenEmbedding_plane he).continuous).isClosed.isOpen_compl
  continuousOn_toFun := hf.isEmbedding_toSurface.continuous.continuousOn
  continuousOn_invFun := by
    have : Nonempty F := ⟨u 1⟩
    rw [hf.isEmbedding_toSurface.isInducing.continuousOn_iff]
    refine continuousOn_id.congr fun y hy => ?_
    rw [← ball_union_sphere, image_union, compl_union, ← hf.range_toSurface] at hy
    exact Function.invFun_eq hy.1

end IsDiscFilling

/-- Two points that do not separate the interval are its ends. -/
theorem pair_eq_ends {p q : I} (hpq : p ≠ q) (h : IsPreconnected ({p, q}ᶜ : Set I)) :
    ({p, q} : Set I) = {0, 1} := by
  wlog hlt : p < q generalizing p q
  · rw [pair_comm] at h ⊢
    exact this hpq.symm h (lt_of_le_of_ne (not_lt.1 hlt) hpq.symm)
  obtain ⟨y, hy⟩ := exists_between hlt
  have hy' : y ∈ ({p, q}ᶜ : Set I) := by simp [hy.1.ne', hy.2.ne]
  have hp : p = 0 := by
    by_contra h0
    obtain ⟨x, hx⟩ := exists_between (unitInterval.pos_iff_ne_zero.2 h0)
    exact h.Icc_subset (by simp [hx.2.ne, (hx.2.trans hlt).ne]) hy' ⟨hx.2.le, hy.1.le⟩ (by simp)
  have hq : q = 1 := by
    by_contra h1
    obtain ⟨x, hx⟩ := exists_between (unitInterval.lt_one_iff_ne_one.2 h1)
    exact h.Icc_subset hy' (by simp [hx.1.ne', (hlt.trans hx.1).ne']) ⟨hy.2.le, hx.1.le⟩ (by simp)
  rw [hp, hq]

namespace IsDiscFilling

variable (hf : IsDiscFilling S e u f)
include hf

/-- **The ends of an arc** that a diameter of the disc closes up to a simple closed curve are its
points on the boundary. -/
theorem mem_range_iff_end [T2Space S] (he : e.target = ball 0 1) {c : I → F} (hc : IsEmbedding c)
    {γ : Circle → M} (hγ : IsEmbedding γ) (hS : range γ ⊆ S)
    (hcγ : f '' range c = range γ ∩ range f)
    {v : ℂ} (hv1 : ‖v‖ = 1) (hv : ∀ z, (plane e z : M) ∈ range γ ↔ ∃ r : ℝ, z = r * v) (t : I) :
    c t ∈ range u ↔ t = 0 ∨ t = 1 := by
  have hJ := isOpenEmbedding_plane he
  -- the points of the arc and of the curve
  have hmem : ∀ x : F, x ∈ range c ↔ f x ∈ range γ := fun x => by
    rw [← hf.isEmbedding.injective.mem_set_image, hcγ]
    exact and_iff_left (mem_range_self x)
  have hout : ∀ {x : F} {z : ℂ}, hf.toSurface x = plane e z → 1 ≤ ‖z‖ := fun {x z} h => by
    by_contra hz
    exact hf.range_toSurface.subset (mem_range_self x) ⟨z, by simpa using hz, h.symm⟩
  have hin : ∀ {z : ℂ}, 1 ≤ ‖z‖ → ∃ x, hf.toSurface x = plane e z := fun {z} h => by
    refine hf.range_toSurface.symm.subset ?_
    rw [mem_compl_iff, hJ.injective.mem_set_image]
    simpa using h
  have hn : ∀ r : ℝ, ‖(r * v : ℂ)‖ = |r| := fun r => by simp [hv1]
  have hend : ∀ r : ℝ, |r| = 1 → ∃ t, hf.toSurface (c t) = plane e (r * v) := fun r hr => by
    obtain ⟨x, hx⟩ := hin ((hn r).trans hr).ge
    have hx' : f x = plane e (r * v) := congrArg Subtype.val hx
    obtain ⟨t, rfl⟩ := (hmem x).2 (hx' ▸ (hv _).2 ⟨r, rfl⟩)
    exact ⟨t, hx⟩
  obtain ⟨p, hp⟩ := hend 1 abs_one
  obtain ⟨q, hq⟩ := hend (-1) (by simp)
  have hT : {t | c t ∈ range u} = {p, q} := by
    ext t
    rw [mem_ofPred_eq, hf.mem_range_iff]
    constructor
    · rintro ⟨z, hz, hzt⟩
      have hz1 := mem_sphere_zero_iff_norm.1 hz
      obtain ⟨r, rfl⟩ := (hv z).1 (congrArg Subtype.val hzt ▸ (hmem _).1 (mem_range_self t))
      have hr : |r| = 1 := (hn r).symm.trans hz1
      rcases eq_or_eq_neg_of_abs_eq hr with rfl | rfl
      · exact Or.inl (hc.injective (hf.isEmbedding_toSurface.injective (hzt.symm.trans hp.symm)))
      · exact Or.inr (hc.injective (hf.isEmbedding_toSurface.injective (hzt.symm.trans hq.symm)))
    · rintro (rfl | rfl)
      exacts [⟨_, mem_sphere_zero_iff_norm.2 ((hn 1).trans abs_one), hp.symm⟩,
        ⟨_, mem_sphere_zero_iff_norm.2 ((hn (-1)).trans (by simp)), hq.symm⟩]
  have hpq : p ≠ q := by
    rintro rfl
    have h := hJ.injective (hp.symm.trans hq)
    have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (hv1 ▸ one_ne_zero)
    have := mul_right_cancel₀ hv0 h
    norm_num at this
  -- the part of the curve in the closed disc is connected, and so is the rest
  let K : Set Circle := {w | ∃ z ∈ closedBall (0 : ℂ) 1, (plane e z : M) = γ w}
  have hK : IsPreconnected K := by
    rw [← hγ.isInducing.isPreconnected_image]
    have : γ '' K = (fun r : ℝ => (plane e (r * v) : M)) '' Icc (-1) 1 := by
      ext x
      constructor
      · rintro ⟨w, ⟨z, hz, hzw⟩, rfl⟩
        obtain ⟨r, rfl⟩ := (hv z).1 (hzw ▸ mem_range_self w)
        exact ⟨r, abs_le.1 ((hn r).symm.trans_le (mem_closedBall_zero_iff.1 hz)), hzw⟩
      · rintro ⟨r, hr, rfl⟩
        obtain ⟨w, hw⟩ := (hv _).2 ⟨r, rfl⟩
        exact ⟨w, ⟨_, mem_closedBall_zero_iff.2 ((hn r).trans_le (abs_le.2 hr)), hw.symm⟩, hw⟩
    rw [this]
    exact isPreconnected_Icc.image _ (continuous_subtype_val.comp
      (hJ.continuous.comp (by fun_prop))).continuousOn
  have hTc : IsPreconnected ({p, q}ᶜ : Set I) := by
    rw [← hT, ← (hf.isEmbedding.comp hc).isInducing.isPreconnected_image]
    have : f ∘ c '' {t | c t ∈ range u}ᶜ = γ '' Kᶜ := by
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨w, hw⟩ := (hmem _).1 (mem_range_self t)
        refine ⟨w, fun ⟨z, hz, hzw⟩ => ht ?_, hw⟩
        have h : hf.toSurface (c t) = plane e z := Subtype.ext (hw.symm.trans hzw.symm)
        exact (hf.mem_range_iff _).2 ⟨z, mem_sphere_zero_iff_norm.2
          ((mem_closedBall_zero_iff.1 hz).antisymm (hout h)), h.symm⟩
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨x, hx⟩ := hf.range_toSurface.symm.subset (show (⟨γ w, hS ⟨w, rfl⟩⟩ : S) ∈ _ from
          fun ⟨z, hz, hzw⟩ => hw ⟨z, ball_subset_closedBall hz, congrArg Subtype.val hzw⟩)
        have hx' : f x = γ w := congrArg Subtype.val hx
        obtain ⟨t, rfl⟩ := (hmem x).2 (hx' ▸ mem_range_self w)
        refine ⟨t, fun ht => ?_, hx'⟩
        obtain ⟨z, hz, hzt⟩ := (hf.mem_range_iff _).1 ht
        exact hw ⟨z, sphere_subset_closedBall hz, (congrArg Subtype.val hzt).trans hx'⟩
    rw [this]
    exact (HandleCalculus.Gompf.isPreconnected_compl_circle hK).image _ hγ.continuous.continuousOn
  have h := hT.trans (pair_eq_ends hpq hTc)
  exact (Set.ext_iff.1 h t)

/-- **The rays of the disc are the fibres of a collar** of the boundary. -/
theorem exists_collar (he : e.target = ball 0 1) :
    ∃ κ : Circle × Ico (0 : ℝ) 1 → F, IsOpenEmbedding κ ∧ (∀ w, κ (w, 0) = u w) ∧
      ∀ w r, ∃ v : Circle, hf.toSurface (u w) = plane e v ∧
        hf.toSurface (κ (w, r)) = plane e ((1 + r : ℝ) * v) := by
  have hJ := isOpenEmbedding_plane he
  obtain ⟨ψ, -, hψ⟩ := hf.exists_isTurn
  have hψ' : ∀ w, hf.toSurface (u w) = plane e ((ψ w)⁻¹ : Circle) := fun w =>
    Subtype.ext (by rw [plane, squeeze_circle]; exact hψ w)
  let Z : Circle × ℝ → ℂ := fun p => (1 + p.2 : ℝ) * ((ψ p.1)⁻¹ : Circle)
  have hZc : Continuous Z := by fun_prop
  have hZn : ∀ p : Circle × ℝ, 0 ≤ p.2 → ‖Z p‖ = 1 + p.2 := fun p hp => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hex : ∀ p : Circle × Ico (0 : ℝ) 1,
      ∃ x, hf.toSurface x = plane e (Z (p.1, p.2)) := fun p => by
    refine hf.range_toSurface.symm.subset ?_
    rw [mem_compl_iff, hJ.injective.mem_set_image, mem_ball_zero_iff, hZn _ p.2.2.1]
    linarith [p.2.2.1]
  choose κ hκ using hex
  have hZe : IsEmbedding fun p : Circle × Ico (0 : ℝ) 1 => Z (p.1, p.2) := by
    have hK : IsClosedEmbedding fun p : Circle × Icc (0 : ℝ) 1 => Z (p.1, p.2) := by
      refine (hZc.comp (by fun_prop)).isClosedEmbedding ?_
      rintro ⟨w, r⟩ ⟨w', r'⟩ h
      replace h : Z (w, r) = Z (w', r') := h
      have h1 : (r : ℝ) = r' := by
        have := congrArg norm h
        rw [hZn _ r.2.1, hZn _ r'.2.1] at this
        exact add_left_cancel this
      have h2 : (1 + r : ℝ) ≠ 0 := by linarith [r.2.1]
      rw [← h1] at h
      have h3 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h2) h
      rw [Prod.mk.injEq, Subtype.ext_iff]
      exact ⟨ψ.injective (inv_injective (Circle.coe_injective h3)), h1⟩
    exact hK.isEmbedding.comp ((IsEmbedding.id).prodMap (IsEmbedding.inclusion Ico_subset_Icc_self))
  refine ⟨κ, ⟨?_, ?_⟩, fun w => hf.isEmbedding_toSurface.injective ?_, fun w r => ⟨_, hψ' w, hκ _⟩⟩
  · rw [← hf.isEmbedding_toSurface.of_comp_iff]
    exact (funext hκ : hf.toSurface ∘ κ = _) ▸ hJ.isEmbedding.comp hZe
  · have : range κ = hf.toSurface ⁻¹' (plane e '' ball 0 2) := by
      ext x
      constructor
      · rintro ⟨p, rfl⟩
        refine ⟨_, mem_ball_zero_iff.2 ?_, (hκ p).symm⟩
        rw [hZn _ p.2.2.1]
        linarith [p.2.2.2]
      · rintro ⟨z, hz, hzx⟩
        have h1 : 1 ≤ ‖z‖ := not_lt.1 fun h => hf.range_toSurface.subset (mem_range_self x)
          ⟨z, mem_ball_zero_iff.2 h, hzx⟩
        have h0 : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
        obtain ⟨v, hv⟩ : ∃ v : Circle, (v : ℂ) = z / ‖z‖ :=
          ⟨⟨z / ‖z‖, mem_sphere_zero_iff_norm.2 (by
            rw [norm_div, Complex.norm_real, norm_norm, div_self (by linarith)])⟩, rfl⟩
        refine ⟨(ψ.symm v⁻¹, ⟨‖z‖ - 1, by linarith, by linarith [mem_ball_zero_iff.1 hz]⟩),
          hf.isEmbedding_toSurface.injective ?_⟩
        rw [hκ, ← hzx]
        simp only [Z, ψ.apply_symm_apply, inv_inv, hv]
        congr 1
        push_cast
        field_simp
        ring
    rw [this]
    exact (hJ.isOpenMap _ isOpen_ball).preimage hf.isEmbedding_toSurface.continuous
  · rw [hκ, hψ']
    simp [Z]

/-- **What is left of a bordered diagram when the disc is taken out** is a bordered pointed Heegaard
diagram. -/
theorem isBorderedPointedDiagram {a : Fin g → Circle → F} {b : Fin (g + 1) → Circle → F}
    {c : Fin 2 → I → F} {l : Fin 2 → Circle → M} (hc : ∀ s, IsEmbedding (c s))
    {τ : Equiv.Perm (Fin 2)} (hτ : ∀ s, f '' range (c s) = range (l (τ s)) ∩ range f)
    (h : IsBorderedDiagram S (fun i => f ∘ a i) (fun j => f ∘ b j) l e (f (u 1))) :
    IsBorderedPointedDiagram a b c u := by
  obtain ⟨θ₀⟩ := h.nonempty_homeomorph
  obtain ⟨θ₁⟩ := Manifold3.nonempty_homeomorph_frontier_handlebody_standard (g + 1)
  have := θ₀.symm.t2Space
  have he := h.isCrossingChart.1
  obtain ⟨hF, hu⟩ := hf.isOfType_and_boundary he (θ₀.trans θ₁)
  have hJ := isOpenEmbedding_plane he
  -- the arcs and the loops
  have hmem : ∀ s (x : F), x ∈ range (c s) ↔ f x ∈ range (l (τ s)) := fun s x => by
    rw [← hf.isEmbedding.injective.mem_set_image, hτ]
    exact and_iff_left (mem_range_self x)
  have hoff : ∀ {γ : Circle → F}, range (f ∘ γ) ⊆ S \ (↑) '' e.source →
      Disjoint (range γ) (range u) := fun {γ} hγ => disjoint_left.2 fun _ ⟨w, hw⟩ hx => by
    subst hw
    obtain ⟨z, -, hz⟩ := (hf.mem_range_iff _).1 hx
    exact (hγ ⟨w, rfl⟩).2 ⟨_, e.map_target (he ▸ squeeze.map_source (mem_univ z)),
      congrArg Subtype.val hz⟩
  have hdisj : ∀ {γ γ' : Circle → F}, Disjoint (range (f ∘ γ)) (range (f ∘ γ')) →
      Disjoint (range γ) (range γ') := fun h => by
    rwa [range_comp, range_comp, disjoint_image_iff hf.isEmbedding.injective] at h
  have hA : ∀ x, f x ∈ (⋃ i, range (f ∘ a i)) ∪ ⋃ s, range (l s) ↔
      x ∈ (⋃ i, range (a i)) ∪ ⋃ s, range (c s) := fun x => by
    simp only [mem_union, mem_iUnion, hmem, range_comp, hf.isEmbedding.injective.mem_set_image]
    exact or_congr_right τ.surjective.exists
  have hB : ∀ x, f x ∈ ⋃ j, range (f ∘ b j) ↔ x ∈ ⋃ j, range (b j) := fun x => by
    simp only [mem_iUnion, range_comp, hf.isEmbedding.injective.mem_set_image]
  obtain ⟨κ, hκ, hκ0, hκr⟩ := hf.exists_collar he
  refine ⟨hF, ⟨?_, hu⟩,
    ⟨fun j => ⟨hf.isEmbedding.of_comp_iff.1 (h.upper.1 j).1, hoff (h.upper.1 j).2⟩,
      fun j j' hj => hdisj (h.upper.2 hj)⟩,
    ⟨fun i => ⟨hf.isEmbedding.of_comp_iff.1 (h.lower.1 i).1, hoff (h.lower.1 i).2⟩,
      fun i i' hi => hdisj (h.lower.2 hi)⟩,
    ⟨fun s => ⟨hc s, ?_, ?_⟩, ?_⟩, ⟨κ, hκ, hκ0, fun s w r => ?_⟩, fun s => ?_, fun y hy => ?_,
    (hf.isConnected_sdiff_iff hB).1 h.connected.1, (hf.isConnected_sdiff_iff hA).1 h.connected.2⟩
  · have : u = κ ∘ fun w => (w, 0) := funext fun w => (hκ0 w).symm
    rw [this]
    exact hκ.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  · obtain ⟨v, hv1, hv⟩ := h.exists_axis (τ s)
    exact hf.mem_range_iff_end he (hc s) (h.loops.1 (τ s)).1 (h.loops.1 (τ s)).2.1 (hτ s) hv1 hv
  · refine fun i => disjoint_left.2 fun _ ⟨w, hw⟩ hx => ?_
    subst hw
    exact disjoint_left.1 ((h.loops.1 (τ s)).2.2 i) ⟨w, rfl⟩ ((hmem s _).1 hx)
  · refine disjoint_left.2 fun x h0 h1 => ?_
    have hx : ∀ s, f x ∈ range (l s) := fun s => by
      obtain ⟨s, rfl⟩ := τ.surjective s
      fin_cases s
      exacts [(hmem 0 x).1 h0, (hmem 1 x).1 h1]
    have h2 : f x = l 0 1 := h.loops.2.1.subset ⟨hx 0, hx 1⟩
    refine hf.range_toSurface.subset (mem_range_self x) ⟨0, mem_ball_self one_pos, Subtype.ext ?_⟩
    rw [plane, squeeze_apply, smul_zero, h.isCrossingChart.2.1]
    exact h2.symm
  · obtain ⟨v, hv1, hv2⟩ := hκr w r
    obtain ⟨d, -, hd⟩ := h.exists_axis (τ s)
    have h1 : f (u w) = plane e v := congrArg Subtype.val hv1
    have h2 : f (κ (w, r)) = plane e ((1 + r : ℝ) * v) := congrArg Subtype.val hv2
    have h0 : ((1 + r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith [r.2.1])
    rw [hmem, hmem, h1, h2, hd, hd]
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨q / (1 + r : ℝ), ?_⟩
      rw [Complex.ofReal_div, div_mul_eq_mul_div, ← hq, mul_div_cancel_left₀ _ h0]
    · rintro ⟨q, hq⟩
      exact ⟨(1 + r) * q, by rw [hq, Complex.ofReal_mul, mul_assoc]⟩
  · rw [hmem]
    obtain ⟨θ, hθ, hu1⟩ := h.basepoint
    have hw : Complex.exp (θ * Complex.I) / 2 ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_exp_ofReal_mul_I]
      norm_num
    obtain ⟨h0, h1⟩ := h.isCrossingChart.2.2 _ hw
    rw [hu1]
    have hs : ∀ s, ((e.symm (Complex.exp (θ * Complex.I) / 2) : S) : M) ∉ range (l s) := fun s => by
      fin_cases s
      · refine fun h => (Real.sin_pos_of_mem_Ioo ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩).ne' ?_
        simpa [Complex.exp_ofReal_mul_I_im] using h0.1 h
      · refine fun h => (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩).ne' ?_
        simpa [Complex.exp_ofReal_mul_I_re] using h1.1 h
    exact hs _
  · have hy1 : y ∉ range u := by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hy.2
      exact disjoint_left.1 (hoff (h.upper.1 j).2) hj
    let Φ : OpenPartialHomeomorph S (univ : Set F) :=
      (hf.interiorHomeomorph he).symm.transHomeomorph (Homeomorph.Set.univ F).symm
    have hΦ : ∀ x ∈ Φ.source, f (Φ x : F) = x := fun x hx =>
      congrArg Subtype.val ((hf.interiorHomeomorph he).right_inv hx)
    have hys : hf.toSurface y ∈ Φ.source := (hf.interiorHomeomorph he).map_source hy1
    have hy2 : (Φ (hf.toSurface y) : F) = y := (hf.interiorHomeomorph he).left_inv hy1
    rw [← hy2]
    refine exists_isCrossingChart Φ hys (fun x hx => ?_)
      (h.transverse (f y) ⟨(hA y).2 hy.1, (hB y).2 hy.2⟩)
    rw [← hA, ← hB, hΦ x hx]
    exact ⟨Iff.rfl, Iff.rfl⟩

end IsDiscFilling

end BorderedFloer
