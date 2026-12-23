/-
Links with the carried inside of one link and the outside of another.
-/
import Canon.FoamCategories.Ball.Proofs.HeldLayered.RimCarry
import Canon.Lemmas.FloerLinks.Adapted.GluedChart
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.AgreeingGeneric
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.GluedLinks

/-!
# Hybrid links

A motion of space that carries the germ of one link at the rim of a disc onto that of another glues
the carried inside of the first to the outside of the second.  Such motions compose, and over a
diffeomorphism of the plane general position is kept, so the glued link is in general position
with both.

## Main results

* `Canon.Link.RimCarry.trans`: motions at a rim compose.
* `Canon.Link.IsGeneric.embedded_of_plane`: general position under a motion over one of the plane.
* `Canon.Link.RimCarry.exists_hybrid`: **the glued link.**
-/

noncomputable section

open Set Function FoamCat
open FloerLinks.MorseFlat (discFun continuous_discFun mem_roundDisc_iff_discFun)
open scoped ContDiff

namespace Canon.Link

variable {L L' L'' : Link} {c : ℝ × ℝ} {r : ℝ}

/-- An injective linear map of the plane keeps independence. -/
private theorem planeCross_map_ne_zero {D : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hD : Injective D) {v w : ℝ × ℝ}
    (h : planeCross v w ≠ 0) : planeCross (D v) (D w) ≠ 0 := by
  have hv : ∀ u : ℝ × ℝ, D u = u.1 • D (1, 0) + u.2 • D (0, 1) := fun u => by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  have hdet : planeCross (D (1, 0)) (D (0, 1)) ≠ 0 := fun h0 => by
    simp only [planeCross] at h0
    have hker : ∀ u : ℝ × ℝ, D u = 0 → u = 0 := fun u hu => hD (hu.trans (map_zero D).symm)
    have h2 := hker ((D (0, 1)).2, -(D (1, 0)).2) (by
      rw [hv]
      ext <;> simp <;> linarith)
    have h1 := hker ((D (0, 1)).1, -(D (1, 0)).1) (by
      rw [hv]
      ext <;> simp <;> linarith)
    simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h1 h2
    exact absurd (hker (1, 0) (Prod.ext h1.2 h2.2)) (by simp)
  have e : planeCross (D v) (D w) = planeCross (D (1, 0)) (D (0, 1)) * planeCross v w := by
    rw [hv v, hv w]
    simp only [planeCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [e]
  exact mul_ne_zero hdet h

/-- **General position is kept** by a motion of space over a diffeomorphism of the plane. -/
theorem IsGeneric.embedded_of_plane (hL : L.IsGeneric)
    {Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hΨ : ContDiff ℝ ∞ Ψ)
    (hinj : Injective Ψ) (hd : ∀ x, Injective (fderiv ℝ Ψ x)) {φ : ℝ × ℝ → ℝ × ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφinj : Injective φ) (hφd : ∀ P, Injective (fderiv ℝ φ P))
    (hproj : ∀ x, planeProj (Ψ x) = φ (planeProj x)) : (L.embedded hΨ hinj hd).IsGeneric := by
  have hsh : ∀ i, (L.embedded hΨ hinj hd).shadow i = φ ∘ L.shadow i := fun i =>
    funext fun s => hproj (L.curve i s)
  have hder : ∀ i s, deriv ((L.embedded hΨ hinj hd).shadow i) s =
      fderiv ℝ φ (L.shadow i s) (deriv (L.shadow i) s) := fun i s => by
    rw [hsh]
    exact fderiv_comp_deriv s (hφ.differentiable (by simp) _)
      ((L.contDiff_shadow_infty i).differentiable (by simp) s)
  refine ⟨fun i s h => ?_, fun p q x hp hq hx he he' => ?_, fun p q hp hq hne he => ?_⟩
  · rw [hder] at h
    exact hL.immersed i s (hφd _ (h.trans (map_zero _).symm))
  · simp only [hsh, Function.comp_apply] at he he'
    exact hL.double p q x hp hq hx (hφinj he) (hφinj he')
  · simp only [hsh, Function.comp_apply] at he
    rw [hder, hder, ← hφinj he]
    exact planeCross_map_ne_zero (hφd _) (hL.transverse p q hp hq hne (hφinj he))

namespace RimCarry

/-- **Motions at a rim compose.** -/
theorem exists_trans (K : L.RimCarry L' c r) (K' : L'.RimCarry L'' c r) (hr : 0 < r) :
    ∃ J : L.RimCarry L'' c r, ∀ x, J.space x = K'.space (K.space x) := by
  obtain ⟨δ, hδ, hδw, hback⟩ : ∃ δ > 0, δ ≤ K'.width ∧ ∀ P, |discFun c r P| < δ →
      |discFun c r (K'.plane.symm P)| < K.width := by
    set g := fun P => |discFun c r (K'.plane.symm P)|
    have hg : Continuous g := (continuous_discFun.comp K'.plane.symm.continuous).abs
    set C := roundDisc c (2 * r) ∩ g ⁻¹' Ici K.width
    have hC : IsCompact C :=
      (isCompact_roundDisc c (2 * r)).inter_right (isClosed_Ici.preimage hg)
    have hzero : ∀ P ∈ C, discFun c r P ≠ 0 := fun P hP h0 => by
      have h1 : K'.plane.symm P ∈ roundDisc c r := (K'.mem_roundDisc _).1
        (by rw [K'.plane.apply_symm_apply]; exact mem_roundDisc_iff_discFun.2 h0.le)
      have h2 : K'.plane.symm P ∉ openRoundDisc c r := fun h => by
        have h' := (K'.mem_openRoundDisc _).2 h
        rw [K'.plane.apply_symm_apply] at h'
        exact (sub_neg.2 h').ne h0
      have h3 : g P = 0 := abs_eq_zero.2
        (le_antisymm (mem_roundDisc_iff_discFun.1 h1) (not_lt.1 fun h => h2 (sub_neg.1 h)))
      exact K.width_pos.not_ge ((show K.width ≤ g P from hP.2).trans h3.le)
    obtain ⟨δ, hδ, hδC⟩ : ∃ δ > 0, ∀ P ∈ C, δ ≤ |discFun c r P| := by
      rcases C.eq_empty_or_nonempty with he | hne
      · exact ⟨1, one_pos, fun P hP => (he.subset hP).elim⟩
      obtain ⟨P₀, hP₀, hmin⟩ := hC.exists_isMinOn hne continuous_discFun.abs.continuousOn
      exact ⟨_, abs_pos.2 (hzero P₀ hP₀), fun P hP => hmin hP⟩
    refine ⟨min (min δ K'.width) (r ^ 2), lt_min (lt_min hδ K'.width_pos) (by positivity),
      (min_le_left _ _).trans (min_le_right _ _), fun P hP => not_le.1 fun hge => ?_⟩
    have hin : P ∈ roundDisc c (2 * r) := by
      have := (abs_lt.1 (hP.trans_le (min_le_right _ _))).2
      simp only [discFun] at this
      show _ ≤ (2 * r) ^ 2
      nlinarith
    exact (hδC P ⟨hin, hge⟩).not_gt (hP.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hd : ∀ x, Injective (fderiv ℝ (K.space.trans K'.space) x) := fun x => by
    rw [show ⇑(K.space.trans K'.space) = K'.space ∘ K.space from rfl,
      fderiv_comp x (K'.contDiff_space.differentiable (by simp) _)
        (K.contDiff_space.differentiable (by simp) x)]
    exact (K'.injective_fderiv_space _).comp (K.injective_fderiv_space x)
  refine ⟨
    { space := K.space.trans K'.space
      plane := K.plane.trans K'.plane
      contDiff_space := K'.contDiff_space.comp K.contDiff_space
      injective_fderiv_space := hd
      contDiff_plane := K'.contDiff_plane.comp K.contDiff_plane
      injective_fderiv_plane := fun P => by
        rw [show ⇑(K.plane.trans K'.plane) = K'.plane ∘ K.plane from rfl,
          fderiv_comp P (K'.contDiff_plane.differentiable (by simp) _)
            (K.contDiff_plane.differentiable (by simp) P)]
        exact (K'.injective_fderiv_plane _).comp (K.injective_fderiv_plane P)
      exists_isotopy :=
        FloerLinks.Adapted.exists_planeIsotopy_trans K.exists_isotopy K'.exists_isotopy
      planeProj_space := fun x => by
        show planeProj (K'.space (K.space x)) = _
        rw [K'.planeProj_space, K.planeProj_space]
        rfl
      mem_roundDisc := fun P => (K'.mem_roundDisc _).trans (K.mem_roundDisc P)
      mem_openRoundDisc := fun P => (K'.mem_openRoundDisc _).trans (K.mem_openRoundDisc P)
      space_lt := fun x y hxy h => K'.space_lt _ _
        ((K.planeProj_space x).trans ((congrArg K.plane hxy).trans (K.planeProj_space y).symm))
        (K.space_lt x y hxy h)
      width := δ
      width_pos := hδ
      agreesOn := ?_ }, fun x => rfl⟩
  have hmid : ∀ y, |discFun c r (planeProj (K'.space y))| < δ →
      |discFun c r (planeProj y)| < K.width := fun y hy => by
    have := hback _ hy
    rwa [K'.planeProj_space, K'.plane.symm_apply_apply] at this
  refine ⟨fun z hz => ?_, fun i s hs j t hjt => ?_⟩
  · obtain ⟨y, rfl⟩ := K'.space.surjective z
    have h1 := K.agreesOn.mem_iff y (hmid y hz)
    have h2 := K'.agreesOn.mem_iff (K'.space y) (hz.trans_le hδw)
    rw [h2]
    constructor <;> intro h
    · obtain ⟨i, s, e⟩ := mem_iUnion.1 h
      obtain ⟨l, u, e'⟩ := mem_iUnion.1 (h1.1 (mem_iUnion.2 ⟨i, s, K'.space.injective e⟩))
      exact mem_iUnion.2 ⟨l, u, congrArg K'.space e'⟩
    · obtain ⟨i, s, e⟩ := mem_iUnion.1 h
      obtain ⟨l, u, e'⟩ := mem_iUnion.1 (h1.2 (mem_iUnion.2 ⟨i, s, K'.space.injective e⟩))
      exact mem_iUnion.2 ⟨l, u, congrArg K'.space e'⟩
  · have hy := hmid (K.space (L.curve i s)) hs
    obtain ⟨l, u, e⟩ := mem_iUnion.1 ((K.agreesOn.mem_iff _ hy).2 (mem_iUnion.2 ⟨i, s, rfl⟩))
    obtain ⟨a, ha, hda⟩ := K.agreesOn.exists_pos_smul i s hy l u e
    have hz : (L'.embedded K'.contDiff_space K'.space.injective
        K'.injective_fderiv_space).shadow l u ∈ {P | |discFun c r P| < K'.width} := by
      have e' : K'.space (L'.curve l u) = K'.space (K.space (L.curve i s)) := congrArg _ e
      show |discFun c r ((K'.space (L'.curve l u)) 0, (K'.space (L'.curve l u)) 1)| < K'.width
      rw [e']
      exact lt_of_lt_of_le hs hδw
    obtain ⟨b, hb, hdb⟩ := K'.agreesOn.exists_pos_smul l u hz j t
      (hjt.trans (congrArg K'.space e.symm))
    refine ⟨a * b, mul_pos ha hb, ?_⟩
    show deriv (K'.space ∘ (K.space ∘ L.curve i)) s = _
    rw [fderiv_comp_deriv s (K'.contDiff_space.differentiable (by simp) _)
      (((K.contDiff_space.comp (L.smooth i)).differentiable (by simp)) s)]
    change deriv (K.space ∘ L.curve i) s = a • deriv (L'.curve l) u at hda
    change deriv (K'.space ∘ L'.curve l) u = b • deriv (L''.curve j) t at hdb
    rw [fderiv_comp_deriv u (K'.contDiff_space.differentiable (by simp) _)
      ((L'.smooth l).differentiable (by simp) u), e] at hdb
    rw [hda, map_smul, show (K.space ∘ L.curve i) s = K.space (L.curve i s) from rfl, hdb,
      ← mul_smul]

/-- **The hybrid link**: the carried inside of the first link and the outside of the second, in
general position with both. -/
theorem exists_hybrid (K : L.RimCarry L' c r) (hr : 0 < r) (hL : L.IsGeneric)
    (hL' : L'.IsGeneric) :
    ∃ (M : Link) (r₀ R₀ : ℝ), 0 < r₀ ∧ r₀ < r ∧ r < R₀ ∧ M.IsGeneric ∧
      (L.embedded K.contDiff_space K.space.injective K.injective_fderiv_space).AgreesOn M
        (openRoundDisc c R₀) ∧
      L'.AgreesOn M (roundDisc c r₀)ᶜ := by
  set w := min K.width (r ^ 2 / 2)
  have hw : 0 < w := lt_min K.width_pos (by positivity)
  have hw2 : w ≤ r ^ 2 / 2 := min_le_right _ _
  set r₀ := √(r ^ 2 - w)
  set R₀ := √(r ^ 2 + w)
  have h0 : r₀ ^ 2 = r ^ 2 - w := Real.sq_sqrt (by nlinarith)
  have h1 : R₀ ^ 2 = r ^ 2 + w := Real.sq_sqrt (by positivity)
  obtain ⟨M, hM, hM'⟩ := (K.agreesOn.mono (Ω' := openRoundDisc c R₀ ∩ (roundDisc c r₀)ᶜ)
    fun P ⟨hP, hP'⟩ => by
      have e1 : (P.1 - c.1) ^ 2 + (P.2 - c.2) ^ 2 < R₀ ^ 2 := hP
      have e2 : r₀ ^ 2 < (P.1 - c.1) ^ 2 + (P.2 - c.2) ^ 2 := not_le.1 hP'
      show |discFun c r P| < K.width
      simp only [discFun, abs_lt]
      constructor <;> linarith [min_le_left K.width (r ^ 2 / 2)]).exists_glue
    (isOpen_lt (f := fun P : ℝ × ℝ => (P.1 - c.1) ^ 2 + (P.2 - c.2) ^ 2) (by fun_prop)
      continuous_const)
    (isCompact_roundDisc c r₀).isClosed.isOpen_compl
    (eq_univ_of_forall fun P => (lt_or_ge ((P.1 - c.1) ^ 2 + (P.2 - c.2) ^ 2) (R₀ ^ 2)).imp id
      fun h (hP : _ ≤ r₀ ^ 2) => by linarith)
  refine ⟨M, r₀, R₀, Real.sqrt_pos.2 (by nlinarith), (Real.sqrt_lt' hr).2 (sub_lt_self _ hw),
    Real.lt_sqrt hr.le |>.2 (lt_add_of_pos_right _ hw), IsGeneric.of_agreesOn fun P => ?_, hM, hM'⟩
  by_cases hP : P ∈ openRoundDisc c R₀
  · exact ⟨_, _, hL.embedded_of_plane K.contDiff_space K.space.injective K.injective_fderiv_space
      K.contDiff_plane K.plane.injective K.injective_fderiv_plane K.planeProj_space, hP, hM⟩
  · exact ⟨L', (roundDisc c r₀)ᶜ, hL',
      fun h => hP (lt_of_le_of_lt (α := ℝ) h (show r₀ ^ 2 < R₀ ^ 2 by linarith)), hM'⟩

end RimCarry

end Canon.Link

end
