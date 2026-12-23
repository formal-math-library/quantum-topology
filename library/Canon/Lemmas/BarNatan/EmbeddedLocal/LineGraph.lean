/-
Transverse lines run from the first to the last of finitely many parallel planes.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.LineChain

/-!
# Neighbourhoods of transverse lines

A smooth curve on which a linear function is the parameter is the first axis in suitable coordinates
of the whole space.  So every line between two points of a surface has a neighbourhood in which the
surface consists of parallel planes, and any two points of a surface in a convex open set are joined
by such a neighbourhood.

## Main results

* `exists_graphWindow`: a curve becomes the first axis.
* `IsLine.exists_lineWindow`: the neighbourhood of a line.
* `exists_lineWindow_of_ne`: two points of a surface are the ends of a line with such a
  neighbourhood, which avoids given curves.
-/

open Set Function Topology FurtherNotions.AnnularCobordism ComparisonTheorems.WehrliEmbedded
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

variable {U Ω : Set (ℂ × ℝ)} {l : ℂ × ℝ →L[ℝ] ℝ} {a b : ℝ} {p q : ℂ × ℝ} {γ : ℝ → ℂ × ℝ}

/-- A smooth curve on which `l` is the parameter is the first axis in coordinates of the whole
space, in which the other axes are parallel to the kernel of `l`. -/
theorem exists_graphWindow (hγ : ContDiff ℝ ∞ γ) (hlγ : ∀ t, l (γ t) = t) :
    ∃ u w, l u = 0 ∧ l w = 0 ∧
      IsWindow univ fun q : ℂ × ℝ => γ q.1.re + q.1.im • u + q.2 • w := by
  have hl : l ≠ 0 := fun h => by simpa [h] using hlγ 1
  obtain ⟨L₀, hL₀, hL₀l⟩ := exists_equiv_snd_eq hl
  let L : (ℂ × ℝ) ≃L[ℝ] ℂ × ℝ :=
    (LinearEquiv.ofBijective (L₀ : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ) hL₀).toContinuousLinearEquiv
  have hLl : ∀ v, (L v).2 = l v := hL₀l
  have hu : l (L.symm (1, 0)) = 0 := by rw [← hLl, L.apply_symm_apply]
  have hw : l (L.symm (Complex.I, 0)) = 0 := by rw [← hLl, L.apply_symm_apply]
  have hid : IsWindow univ (id : ℂ × ℝ → ℂ × ℝ) := ⟨contDiff_id, injective_id, fun q => by
    rw [fderiv_id]
    exact bijective_id, subset_univ _⟩
  refine ⟨_, _, hu, hw, ?_⟩
  set u := L.symm (1, 0) with hu'
  set w := L.symm (Complex.I, 0) with hw'
  have hLu : L u = (1, 0) := L.apply_symm_apply _
  have hLw : L w = (Complex.I, 0) := L.apply_symm_apply _
  have hlG : ∀ q : ℂ × ℝ, l (γ q.1.re + q.1.im • u + q.2 • w) = q.1.re := fun q => by
    simp [hlγ, hu, hw]
  let H : ℂ × ℝ → ℂ × ℝ := fun v =>
    ((l v : ℂ) + ((L (v - γ (l v))).1.re : ℂ) * Complex.I, (L (v - γ (l v))).1.im)
  have h1 : ContDiff ℝ ∞ fun v => (L (v - γ (l v))).1 :=
    (L.contDiff.comp (contDiff_id.sub (hγ.comp l.contDiff))).fst
  have hH : ContDiff ℝ ∞ H :=
    ((Complex.ofRealCLM.contDiff.comp l.contDiff).add ((Complex.ofRealCLM.contDiff.comp
      (Complex.reCLM.contDiff.comp h1)).mul contDiff_const)).prodMk (Complex.imCLM.contDiff.comp h1)
  refine hid.comp_of_inverse (g := H) ?_ hH (fun q => ?_) fun v => ?_
  · exact ((hγ.comp (Complex.reCLM.contDiff.comp contDiff_fst)).add
      ((Complex.imCLM.contDiff.comp contDiff_fst).smul contDiff_const)).add
        (contDiff_snd.smul contDiff_const)
  · simp only [H, hlG]
    have h2 : L (γ q.1.re + q.1.im • u + q.2 • w - γ q.1.re) =
        ((q.1.im : ℂ) + q.2 * Complex.I, 0) := by
      rw [add_assoc, add_sub_cancel_left, map_add, map_smul, map_smul, hLu, hLw]
      simp
    rw [h2]
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp
  · have h2 : (L (v - γ (l v))).2 = 0 := by rw [hLl, map_sub, hlγ, sub_self]
    have h3 : ((H v).1.re, (H v).1.im, (H v).2) =
        (l v, (L (v - γ (l v))).1.re, (L (v - γ (l v))).1.im) := by simp [H]
    simp only [Prod.mk.injEq] at h3
    simp only [h3.1, h3.2.1, h3.2.2]
    refine L.injective ?_
    rw [add_assoc, map_add, ← eq_sub_iff_add_eq', ← map_sub, map_add, map_smul, map_smul, hLu, hLw]
    exact Prod.ext (Complex.ext (by simp) (by simp)) (by simpa using h2.symm)

/-- **The neighbourhood of a line.**  A line between two points of the surface runs from the first
to the last of finitely many parallel planes, and these are the surface. -/
theorem IsLine.exists_lineWindow (hΩ : IsOpen Ω) (hU : IsOpen (Ω \ U)) (hab : a ≤ b)
    (h : IsLine U Ω l a b p q γ) (hp : p ∈ U) (hq : q ∈ U) :
    ∃ (m : ℕ) (F : ℂ × ℝ → ℂ × ℝ), IsWindow Ω F ∧ F ⁻¹' U = planes (m + 1) ∧
      ∃ φ : ℝ → ℝ, StrictMono φ ∧ φ 1 = a ∧ φ (m + 1) = b ∧
        ∀ x : ℝ, F ((x : ℂ), (0 : ℝ)) = γ (φ x) := by
  obtain ⟨u, w, -, -, hG⟩ := exists_graphWindow h.contDiff h.apply_apply
  set G : ℂ × ℝ → ℂ × ℝ := fun q => γ q.1.re + q.1.im • u + q.2 • w with hG'
  have hGx : ∀ x : ℝ, G ((x : ℂ), (0 : ℝ)) = γ x := fun x => by simp [hG']
  have hGd : ∀ x : ℝ, fderiv ℝ G ((x : ℂ), (0 : ℝ)) (1, 0) = deriv γ x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => ((x : ℂ), (0 : ℝ))) ((1 : ℂ), (0 : ℝ)) x :=
      (Complex.ofRealCLM.hasDerivAt (x := x)).prodMk (hasDerivAt_const x (0 : ℝ))
    have h2 := (hG.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x h1
    rw [show G ∘ (fun x : ℝ => ((x : ℂ), (0 : ℝ))) = γ from funext hGx] at h2
    exact h2.deriv.symm
  obtain ⟨m, F, hF, hFU, φ, hφ, h1, hm, hFφ⟩ := RefinedNotions.EmbeddedLocal.exists_lineWindow hG hΩ hU
    hab (fun x hx => by rw [hGx]; exact h.mem x hx)
    (fun x hx hxU => by rw [hGx] at hxU ⊢; rw [hGd]; exact h.crossesAt x hx hxU)
    (by rwa [hGx, h.apply_left]) (by rwa [hGx, h.apply_right])
  exact ⟨m, F, hF, hFU, φ, hφ, h1, hm, fun x => (hFφ x).trans (hGx _)⟩

/-- Two points of a surface in a convex open set are the ends of a line which has a neighbourhood
in which the surface consists of parallel planes.  The neighbourhood avoids a given closed set of
curves in which the two points do not lie. -/
theorem exists_lineWindow_of_ne (hΩ : IsOpen Ω) (hΩc : Convex ℝ Ω) (hU : IsOpen (Ω \ U))
    (hUs : ∀ x ∈ U, x ∈ Ω → IsSurfaceAt U x) {K : Set (ℂ × ℝ)} (hK : IsClosed K) {ι : Type*}
    [Countable ι] {k : ι → ℝ → ℂ × ℝ} (hk : ∀ i, Differentiable ℝ (k i))
    (hKk : K ⊆ ⋃ i, range (k i)) (hp : p ∈ U ∩ Ω) (hq : q ∈ U ∩ Ω) (hpK : p ∉ K) (hqK : q ∉ K)
    (hpq : p ≠ q) :
    ∃ (m : ℕ) (F : ℂ × ℝ → ℂ × ℝ), IsWindow (Ω \ K) F ∧ F ⁻¹' U = planes (m + 1) ∧
      F (1, 0) = p ∧ F (m + 1, 0) = q := by
  obtain ⟨l, hl⟩ := geometric_hahn_banach_point_point hpq
  have hc : 0 < l q - l p := sub_pos.2 hl
  set g : ℝ → ℂ × ℝ := fun t => p + ((t - l p) / (l q - l p)) • (q - p)
  have hg : ContDiff ℝ ∞ g := contDiff_const.add
    (((contDiff_id.sub contDiff_const).div_const _).smul contDiff_const)
  have hlg : ∀ t, l (g t) = t := fun t => by
    simp only [g, map_add, map_smul, map_sub, smul_eq_mul, div_mul_cancel₀ _ hc.ne']
    ring
  have hgp : g (l p) = p := by simp [g]
  have hgq : g (l q) = q := by simp [g, div_self hc.ne']
  have hgΩ : ∀ t ∈ Icc (l p) (l q), g t ∈ Ω := fun t ht => hΩc.add_smul_sub_mem hp.2 hq.2
    ⟨div_nonneg (sub_nonneg.2 ht.1) hc.le, (div_le_one hc).2 (sub_le_sub_right ht.2 _)⟩
  obtain ⟨f, hf, -, hfk⟩ := exists_isLine hΩ hUs hl hg hlg hgΩ one_pos k hk
  rw [hgp, hgq] at hf
  have hfK : ∀ t ∈ Icc (l p) (l q), f t ∈ Ω \ K := fun t ht => by
    refine ⟨hf.mem t ht, fun htK => ?_⟩
    rcases ht.1.eq_or_lt with rfl | h1
    · exact hpK (hf.apply_left ▸ htK)
    rcases ht.2.eq_or_lt with rfl | h2
    · exact hqK (hf.apply_right ▸ htK)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hKk htK)
      exact hfk t ⟨h1, h2⟩ i hi
  have hΩK : IsOpen ((Ω \ K) \ U) := by
    rw [Set.sdiff_sdiff_comm]
    exact hU.sdiff hK
  obtain ⟨m, F, hF, hFU, φ, -, h1, hm, hFφ⟩ := IsLine.exists_lineWindow (hΩ.sdiff hK) hΩK hl.le
    ⟨hf.contDiff, hf.apply_apply, hf.apply_left, hf.apply_right, hfK, hf.crossesAt⟩ hp.1 hq.1
  refine ⟨m, F, hF, hFU, ?_, ?_⟩
  · simpa [h1, hf.apply_left] using hFφ 1
  · simpa [hm, hf.apply_right] using hFφ (m + 1)

end RefinedNotions.EmbeddedLocal
