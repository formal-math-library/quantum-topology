/-
The shadow of a knot arc which bounds a half disc with an arc of the surface.
-/
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcPlaced
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Shadows from half discs

A disc in a closed side which meets the surface in the upper half of its rim and the knot in the
lower half gives a shadow: the lower half is an interval of angles of the knot, and the vertical
segments of the disc move the upper half onto the lower one.

## Main results

* `FloerAnalysis.BP.exists_hasShadow_of_halfDisc`.
-/

noncomputable section

open Set Function Metric Topology
open scoped Real ComplexConjugate

namespace FloerAnalysis.BP

variable {M : Canon.ClosedOrientedManifold 3} {S : Type*} [TopologicalSpace S]

/-- A half disc between an arc of an embedded knot and an arc of the surface gives an interval
of angles with ends at the corners and a shadow over it. -/
theorem exists_hasShadow_of_halfDisc {K : Circle → M.carrier} (hK : IsEmbedding K)
    {ι : S → M.carrier} (hι : IsEmbedding ι) {A B : Set M.carrier} (hAB : A ∩ B ⊆ range ι)
    {avoid : Set S} {F : closedBall (0 : ℂ) 1 → M.carrier} (hF : IsEmbedding F)
    (hFA : range F ⊆ A) (hav : Disjoint (range F) (ι '' avoid))
    (hFB : ∀ x : closedBall (0 : ℂ) 1, F x ∈ B ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im)
    (hFK : ∀ x : closedBall (0 : ℂ) 1, F x ∈ range K ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) :
    ∃ θ θ' : ℝ, θ < θ' ∧
      (∀ x : closedBall (0 : ℂ) 1, F x ∈ range K → F x ∈ B →
        F x = K (Circle.exp θ) ∨ F x = K (Circle.exp θ')) ∧
      (K (Circle.exp θ) ∈ B ∧ K (Circle.exp θ') ∈ B) ∧
      (∀ s ∈ Icc θ θ', K (Circle.exp s) ∈ A) ∧ (∀ s ∈ Ioo θ θ', K (Circle.exp s) ∉ B) ∧
      HasShadow K A ι avoid θ θ' := by
  -- the lower half of the rim
  set e : unitInterval → closedBall (0 : ℂ) 1 := fun τ =>
    ⟨Circle.exp (π + π * τ), mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩ with he
  have he1 : ∀ τ, ‖(e τ : ℂ)‖ = 1 := fun τ => Circle.norm_coe _
  have him : ∀ τ, (e τ : ℂ).im = -Real.sin (π * τ) := fun τ => by
    simp only [he, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    rw [add_comm, Real.sin_add_pi]
  have hsin : ∀ τ : unitInterval, 0 ≤ Real.sin (π * τ) := fun τ =>
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_nonneg τ.2.1)
      (mul_le_of_le_one_right Real.pi_nonneg τ.2.2)
  have hlow : ∀ τ, F (e τ) ∈ range K := fun τ =>
    (hFK _).2 ⟨he1 τ, by rw [him]; linarith [hsin τ]⟩
  choose γ hγ using hlow
  have heinj : Injective e := fun τ τ' h => by
    have h1 : Circle.exp (π + π * τ) = Circle.exp (π + π * τ') :=
      Subtype.ext (by simpa [he] using congrArg Subtype.val h)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    have h2 : (τ : ℝ) - τ' = 2 * m := by
      refine mul_left_cancel₀ Real.pi_ne_zero ?_
      linarith
    have hm0 : m = 0 := by
      have ha : -1 < (2 * (m : ℝ)) + 1 ∧ (2 * (m : ℝ)) < 2 := by
        constructor <;> linarith [τ.2.1, τ.2.2, τ'.2.1, τ'.2.2]
      have hb : (-1 : ℝ) < m ∧ (m : ℝ) < 1 := ⟨by linarith, by linarith⟩
      norm_cast at hb
      omega
    subst hm0
    exact Subtype.ext (by simpa [sub_eq_zero] using h2)
  have hec : Continuous e := by fun_prop
  have hγc : Continuous γ := hK.continuous_iff.2
    ((funext hγ : K ∘ γ = F ∘ e) ▸ hF.continuous.comp hec)
  have hγinj : Injective γ := fun τ τ' h =>
    heinj (hF.injective (by rw [← hγ, ← hγ, h]))
  obtain ⟨φ₀, hφ₀⟩ := Circle.exp_surjective (γ 0)
  set φ := Circle.isCoveringMap_exp.liftPath ⟨γ, hγc⟩ φ₀ hφ₀.symm with hφdef
  have hφ : ∀ τ, Circle.exp (φ τ) = γ τ := fun τ =>
    congrFun (Circle.isCoveringMap_exp.liftPath_lifts ⟨γ, hγc⟩ φ₀ hφ₀.symm) τ
  have hφinj : Injective φ := fun τ τ' h => hγinj (by rw [← hφ, ← hφ, h])
  set θ := min (φ 0) (φ 1)
  set θ' := max (φ 0) (φ 1)
  have hmono := Continuous.strictMono_of_inj_boundedOrder (f := (φ : unitInterval → ℝ)) φ.continuous
  have hne : φ 0 ≠ φ 1 := fun h => zero_ne_one (hφinj h)
  have hrange : ∀ s ∈ Icc θ θ', ∃ τ, φ τ = s := fun s hs => by
    have := intermediate_value_uIcc (f := φ) (a := (0 : unitInterval)) (b := 1)
      φ.continuous.continuousOn (show s ∈ uIcc (φ 0) (φ 1) from hs)
    obtain ⟨τ, -, hτ⟩ := this
    exact ⟨τ, hτ⟩
  have hpoint : ∀ τ, K (Circle.exp (φ τ)) = F (e τ) := fun τ => by rw [hφ, hγ]
  have hend : ∀ τ, τ = 0 ∨ τ = 1 → (e τ : ℂ).im = 0 := by
    rintro τ (rfl | rfl) <;> simp [him]
  have hcorner : (K (Circle.exp θ) ∈ B ∧ K (Circle.exp θ') ∈ B) := by
    have h : ∀ τ, τ = 0 ∨ τ = 1 → K (Circle.exp (φ τ)) ∈ B := fun τ hτ => by
      rw [hpoint]
      exact (hFB _).2 ⟨he1 τ, (hend τ hτ).ge⟩
    rcases le_total (φ 0) (φ 1) with h' | h' <;>
      simp only [θ, θ', min_eq_left, min_eq_right, max_eq_left, max_eq_right, h'] <;>
      exact ⟨h _ (by simp), h _ (by simp)⟩
  have hmid : ∀ τ, φ τ ∈ Ioo θ θ' → (e τ : ℂ).im < 0 := fun τ hτ => by
    have h0 : τ ≠ 0 := by
      rintro rfl
      rcases le_total (φ 0) (φ 1) with h | h
      · exact absurd hτ.1 (by simp [θ, min_eq_left h])
      · exact absurd hτ.2 (by simp [θ', max_eq_left h])
    have h1 : τ ≠ 1 := by
      rintro rfl
      rcases le_total (φ 0) (φ 1) with h | h
      · exact absurd hτ.2 (by simp [θ', max_eq_right h])
      · exact absurd hτ.1 (by simp [θ, min_eq_right h])
    rw [him, neg_lt_zero]
    refine Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ?_) ?_
    · exact lt_of_le_of_ne τ.2.1 fun h => h0 (Subtype.ext h.symm)
    · exact mul_lt_of_lt_one_right Real.pi_pos
        (lt_of_le_of_ne τ.2.2 fun h => h1 (Subtype.ext h))
  have hθ : θ < θ' := min_lt_max.2 hne
  -- the point of the disc over an angle
  have hz : ∀ s : unitInterval, ∃ x : closedBall (0 : ℂ) 1,
      F x = K (Circle.exp ((1 - s) * θ + s * θ')) := fun s => by
    obtain ⟨τ, hτ⟩ := hrange ((1 - s) * θ + s * θ')
      ⟨by nlinarith [s.2.1], by nlinarith [s.2.2]⟩
    exact ⟨e τ, by rw [← hτ, hpoint]⟩
  choose ζ hζ using hz
  have hζc : Continuous ζ := hF.continuous_iff.2 <| by
    rw [show F ∘ ζ = fun s : unitInterval => K (Circle.exp ((1 - s) * θ + s * θ')) from funext hζ]
    exact hK.continuous.comp (Circle.exp.continuous.comp (by fun_prop))
  have hζrim : ∀ s, ‖(ζ s : ℂ)‖ = 1 ∧ (ζ s : ℂ).im ≤ 0 := fun s =>
    (hFK _).1 (hζ s ▸ mem_range_self _)
  have hζmid : ∀ s : unitInterval, (s : ℝ) ∈ Ioo (0 : ℝ) 1 → (ζ s : ℂ).im < 0 := fun s hs => by
    obtain ⟨τ, hτ⟩ := hrange ((1 - s) * θ + s * θ')
      ⟨by nlinarith [s.2.1], by nlinarith [s.2.2]⟩
    have : ζ s = e τ := hF.injective (by rw [hζ, ← hτ, hpoint])
    rw [this]
    exact hmid τ (hτ ▸ ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩)
  -- the vertical segments
  have hmem : ∀ (s : unitInterval) (t : unitInterval),
      ((ζ s : ℂ).re : ℂ) + ((2 * t - 1) * (ζ s : ℂ).im : ℝ) * Complex.I ∈
        closedBall (0 : ℂ) 1 := fun s t => by
    rw [mem_closedBall_zero_iff]
    refine le_trans ?_ (hζrim s).1.le
    rw [Complex.norm_add_mul_I, Complex.norm_eq_sqrt_sq_add_sq]
    refine Real.sqrt_le_sqrt (add_le_add le_rfl ?_)
    rw [mul_pow]
    refine mul_le_of_le_one_left (sq_nonneg _) ?_
    nlinarith [t.2.1, t.2.2]
  set h : unitInterval × unitInterval → closedBall (0 : ℂ) 1 := fun p =>
    ⟨_, hmem p.1 p.2⟩ with hh
  have hhc : Continuous h := by
    refine Continuous.subtype_mk ?_ _
    have := continuous_subtype_val.comp (hζc.comp continuous_fst (X := unitInterval × unitInterval))
    fun_prop
  have him' : ∀ p, (h p : ℂ).im = (2 * p.2 - 1) * (ζ p.1 : ℂ).im := fun p => by simp [hh]
  have hre' : ∀ p, (h p : ℂ).re = (ζ p.1 : ℂ).re := fun p => by simp [hh]
  have hn0 : ∀ s, ‖(h (s, 0) : ℂ)‖ = 1 := fun s => by
    refine Eq.trans ?_ (hζrim s).1
    rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq, him', hre']
    norm_num
  have hh1 : ∀ s, h (s, 1) = ζ s := fun s => Subtype.ext <| Complex.ext (hre' _) <| by
    rw [him']; norm_num
  have hζ0 : (ζ 0 : ℂ).im = 0 ∧ (ζ 1 : ℂ).im = 0 := by
    have hm : ∀ (s : unitInterval) (a : ℝ), (1 - (s : ℝ)) * θ + s * θ' = a →
        K (Circle.exp a) ∈ B → (ζ s : ℂ).im = 0 := fun s a ha hB =>
      le_antisymm (hζrim s).2 ((hFB _).1 (by rw [hζ, ha]; exact hB)).2
    exact ⟨hm 0 θ (by simp) hcorner.1, hm 1 θ' (by simp) hcorner.2⟩
  have hsurf : ∀ s, F (h (s, 0)) ∈ range ι := fun s => hAB ⟨hFA (mem_range_self _),
    (hFB _).2 ⟨hn0 s, by rw [him']; norm_num; exact (hζrim s).2⟩⟩
  choose σ hσ using hsurf
  have hσc : Continuous σ := hι.continuous_iff.2 <| by
    rw [show ι ∘ σ = fun s => F (h (s, 0)) from funext hσ]
    exact hF.continuous.comp (hhc.comp (by fun_prop))
  refine ⟨θ, θ', hθ, fun x hxK hxB => ?_, hcorner, fun s hs => ?_, fun s hs => ?_,
    fun s => σ (projIcc 0 1 zero_le_one s),
    fun p => F (h (projIcc 0 1 zero_le_one p.1, projIcc 0 1 zero_le_one p.2)),
    (hσc.comp continuous_projIcc).continuousOn,
    (hF.continuous.comp (hhc.comp (by fun_prop))).continuousOn,
    fun s _ hm => disjoint_left.1 hav (mem_range_self _) ⟨_, hm, hσ _⟩,
    fun s hs => ⟨?_, ?_⟩, fun t ht => ⟨?_, ?_⟩, fun p _ => hFA (mem_range_self _),
    fun s hs t ht hK' => ?_⟩
  · obtain ⟨hn, hi⟩ := (hFK x).1 hxK
    have hi' : (x : ℂ).im = 0 := le_antisymm hi ((hFB x).1 hxB).2
    have hre : (x : ℂ).re = 1 ∨ (x : ℂ).re = -1 := by
      refine sq_eq_one_iff.1 ?_
      have := Complex.sq_norm (x : ℂ)
      rw [hn, Complex.normSq_apply, hi'] at this
      linarith
    have hx : x = e 0 ∨ x = e 1 := by
      rcases hre with h1 | h1
      · refine Or.inr (Subtype.ext (Complex.ext ?_ ?_))
        · rw [h1]; simp [he]
        · rw [hi', hend 1 (Or.inr rfl)]
      · refine Or.inl (Subtype.ext (Complex.ext ?_ ?_))
        · rw [h1]; simp [he]
        · rw [hi', hend 0 (Or.inl rfl)]
    rcases hx with rfl | rfl <;> rw [← hpoint] <;>
      rcases le_total (φ 0) (φ 1) with h' | h' <;>
      simp [θ, θ', h']
  · obtain ⟨τ, hτ⟩ := hrange s hs
    rw [← hτ, hpoint]
    exact hFA (mem_range_self _)
  · obtain ⟨τ, hτ⟩ := hrange s (Ioo_subset_Icc_self hs)
    rw [← hτ, hpoint, hFB]
    exact fun hc => absurd hc.2 (not_le.2 (hmid τ (hτ ▸ hs)))
  · simp only [projIcc_left]
    exact (hσ _).symm
  · simp only [projIcc_right]
    rw [show (⟨1, _⟩ : unitInterval) = 1 from rfl, hh1, hζ, projIcc_of_mem zero_le_one hs]
  · simp only [projIcc_left]
    rw [show h ((⟨0, _⟩ : unitInterval), _) = ζ 0 from ?_, hζ]
    · simp
    · exact Subtype.ext (Complex.ext (hre' _) (by
        rw [him', show ((⟨0, _⟩ : unitInterval) : unitInterval) = 0 from rfl, hζ0.1, mul_zero]))
  · simp only [projIcc_right]
    rw [show h ((⟨1, _⟩ : unitInterval), _) = ζ 1 from ?_, hζ]
    · simp
    · exact Subtype.ext (Complex.ext (hre' _) (by
        rw [him', show ((⟨1, _⟩ : unitInterval) : unitInterval) = 1 from rfl, hζ0.2, mul_zero]))
  · obtain ⟨hn, hi⟩ := (hFK _).1 hK'
    set s' := projIcc 0 1 zero_le_one s
    have hs' : (s' : ℝ) = s := congrArg Subtype.val
      (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hs))
    have ht' : (projIcc 0 1 zero_le_one t : ℝ) = t := congrArg Subtype.val
      (projIcc_of_mem zero_le_one (Ico_subset_Icc_self ht))
    have hlt : (ζ s' : ℂ).im < 0 := hζmid s' (hs'.symm ▸ hs)
    have h2 := Complex.sq_norm (h (s', projIcc 0 1 zero_le_one t) : ℂ)
    have h3 := Complex.sq_norm (ζ s' : ℂ)
    rw [hn, Complex.normSq_apply, him', hre', ht'] at h2
    rw [(hζrim s').1, Complex.normSq_apply] at h3
    rw [him', ht'] at hi
    have hsq : (2 * t - 1) ^ 2 = 1 := by
      have : ((2 * t - 1) ^ 2 - 1) * ((ζ s' : ℂ).im * (ζ s' : ℂ).im) = 0 := by ring_nf; linarith
      rcases mul_eq_zero.1 this with h4 | h4
      · linarith
      · exact absurd h4 (mul_self_pos.2 hlt.ne).ne'
    rcases sq_eq_one_iff.1 hsq with h4 | h4
    · exact absurd (by linarith) ht.2.ne
    · rw [h4] at hi; linarith

end FloerAnalysis.BP

end
