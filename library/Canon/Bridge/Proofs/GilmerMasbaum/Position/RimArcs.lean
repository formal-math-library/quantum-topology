/-
Moving the intervals of a surface to arcs of the outer rim of the standard surface.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Position.StripTransport
import Canon.Bridge.Proofs.GilmerMasbaum.Position.SurfaceStrip
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Classification

/-!
# Intervals in standard position

The outer rim of the standard surface of genus `g` is the circle of radius `3 g + 2` at height
zero.  Finitely many disjoint smooth embedded intervals of a connected closed oriented surface
are carried, with their parameters, to arcs of this circle whose angles are affine in the
parameter, lie in `(-π/2, 0)` and increase with the number of the interval, by an orientation
preserving diffeomorphism onto the standard surface.

## Main definitions

* `Canon.HandlebodyProfile.rimAngle n i t`: the angle of the arc number `i` of `n`.
* `Canon.HandlebodyProfile.rimArc g n i`: that arc on the standard surface.

## Main results

* `Canon.StandardSurface.exists_diffeomorph_surface_rimArcs`,
  `Canon.StandardSurface.exists_diffeomorph_rimArcs_of_diffeomorph`.
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff Topology Real

namespace Canon

/-- Disjoint compact sets of finite number have disjoint open neighbourhoods. -/
private theorem exists_disjoint_open_nhds {M : Type*} [TopologicalSpace M] [T2Space M] {n : ℕ}
    {K : Fin n → Set M} (hK : ∀ i, IsCompact (K i))
    (hd : Pairwise fun i j => Disjoint (K i) (K j)) :
    ∃ U : Fin n → Set M, (∀ i, IsOpen (U i)) ∧ (∀ i, K i ⊆ U i) ∧
      Pairwise fun i j => Disjoint (U i) (U j) := by
  have h : ∀ i j, ∃ A B : Set M, IsOpen A ∧ IsOpen B ∧ K i ⊆ A ∧ K j ⊆ B ∧
      (i ≠ j → Disjoint A B) := fun i j => by
    rcases eq_or_ne i j with rfl | hij
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _,
        fun h => (h rfl).elim⟩
    · obtain ⟨A, B, hA, hB, hiA, hjB, hAB⟩ :=
        SeparatedNhds.of_isCompact_isCompact (hK i) (hK j) (hd hij)
      exact ⟨A, B, hA, hB, hiA, hjB, fun _ => hAB⟩
  choose A B hA hB hiA hjB hAB using h
  refine ⟨fun i => (⋂ j, A i j) ∩ ⋂ j, B j i,
    fun i => (isOpen_iInter_of_finite (hA i)).inter (isOpen_iInter_of_finite fun j => hB j i),
    fun i => subset_inter (subset_iInter (hiA i)) (subset_iInter fun j => hjB j i),
    fun i j hij => disjoint_left.2 fun x hx hy =>
      disjoint_left.1 (hAB i j hij) (mem_iInter.1 hx.1 j) (mem_iInter.1 hy.2 i)⟩

namespace HandlebodyProfile

open RegularFunction

/-- The angle of the arc number `i` of `n` on the rim: affine in the parameter. -/
def rimAngle (n : ℕ) (i : Fin n) (t : ℝ) : ℝ := -(π / 2) + π / (2 * n) * ((i : ℕ) + 1 / 2 + t / 4)

/-- The derivative of the angle. -/
theorem hasDerivAt_rimAngle (n : ℕ) (i : Fin n) (t : ℝ) :
    HasDerivAt (rimAngle n i) (π / (2 * n) / 4) t := by
  exact ((((hasDerivAt_id t).div_const 4).const_add _).const_mul _ |>.const_add _).congr_deriv
    (by ring)

/-- The angle increases strictly with the parameter. -/
theorem strictMono_rimAngle {n : ℕ} (i : Fin n) : StrictMono (rimAngle n i) := by
  have : (0 : ℝ) < n := Nat.cast_pos.2 (i.pos)
  exact strictMono_of_hasDerivAt_pos (hasDerivAt_rimAngle n i) fun _ => by positivity

/-- The angles lie in the fourth quadrant. -/
theorem rimAngle_mem {n : ℕ} (i : Fin n) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    rimAngle n i t ∈ Ioo (-(π / 2)) 0 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
  have hi : ((i : ℕ) : ℝ) + 1 ≤ n := mod_cast i.2
  have hc : 0 < π / (2 * n) := by positivity
  have e : π / (2 * n) * n = π / 2 := by field_simp
  refine ⟨?_, ?_⟩
  · have : 0 < π / (2 * n) * ((i : ℕ) + 1 / 2 + t / 4) :=
      mul_pos hc (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) (i : ℕ)])
    unfold rimAngle; linarith
  · have : π / (2 * n) * ((i : ℕ) + 1 / 2 + t / 4) < π / (2 * n) * n :=
      mul_lt_mul_of_pos_left (by linarith [ht.2]) hc
    unfold rimAngle; linarith

/-- A later arc has larger angles. -/
theorem rimAngle_lt {n : ℕ} {i j : Fin n} (h : i < j) {t s : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (hs : s ∈ Icc (-1 : ℝ) 1) : rimAngle n i t < rimAngle n j s := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
  have hij : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := mod_cast (Fin.lt_def.1 h)
  have := mul_lt_mul_of_pos_left (show ((i : ℕ) : ℝ) + 1 / 2 + t / 4 < (j : ℕ) + 1 / 2 + s / 4 by
    linarith [ht.2, hs.1]) (show 0 < π / (2 * n) by positivity)
  unfold rimAngle; linarith

/-- The rim lies on the standard surface. -/
theorem rounded_rim (g : ℕ) (θ : ℝ) :
    rounded g !₂[(3 * (g : ℝ) + 2) * Real.cos θ, (3 * (g : ℝ) + 2) * Real.sin θ, 0] = 0 := by
  have hk : factor g none !₂[(3 * (g : ℝ) + 2) * Real.cos θ, (3 * (g : ℝ) + 2) * Real.sin θ, 0]
      = 0 := by
    simp [factor, mul_pow]
    linear_combination (-(3 * (g : ℝ) + 2) ^ 2) * Real.cos_sq_add_sin_sq θ
  rw [rounded, profile_eq_of_factor_lt (k := none) (by rw [hk]; norm_num), hk]
  simp [edge]

/-- The arc number `i` of `n` on the outer rim of the standard surface. -/
def rimArc (g n : ℕ) (i : Fin n) (t : ℝ) : Surface g :=
  ⟨!₂[(3 * (g : ℝ) + 2) * Real.cos (rimAngle n i t),
      (3 * (g : ℝ) + 2) * Real.sin (rimAngle n i t), 0], rounded_rim g _⟩

/-- The arcs are smooth. -/
theorem contMDiff_rimArc (g : ℕ) {n : ℕ} (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (rimArc g n i) := by
  have ha : ContDiff ℝ ∞ (rimAngle n i) := by unfold rimAngle; fun_prop
  refine contMDiff_of_incl (contMDiff_iff_contDiff.2 (contDiff_piLp' 2 fun k => ?_))
  fin_cases k
  · exact contDiff_const.mul (Real.contDiff_cos.comp ha)
  · exact contDiff_const.mul (Real.contDiff_sin.comp ha)
  · exact contDiff_const

/-- The arcs have non-zero velocity. -/
theorem mfderivWithin_rimArc_ne_zero (g : ℕ) {n : ℕ} (i : Fin n) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (rimArc g n i) (Icc (-1) 1) t ≠ 0 := by
  intro h
  have hI : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (-1 : ℝ) 1) t :=
    (uniqueDiffOn_Icc (by norm_num) t ht).uniqueMDiffWithinAt
  have hsm := contMDiff_rimArc g i
  have e := mfderiv_comp_mfderivWithin t
    (g := (incl : Surface g → EuclideanSpace ℝ (Fin 3)))
    (contMDiff_incl.mdifferentiableAt (n := ∞) (by simp))
    ((hsm.mdifferentiableAt (by simp)).mdifferentiableWithinAt) hI
  rw [h, ContinuousLinearMap.comp_zero, mfderivWithin_eq_fderivWithin] at e
  have hd : HasDerivAt (fun s => (3 * (g : ℝ) + 2) * Real.sin (rimAngle n i s))
      ((3 * (g : ℝ) + 2) * (Real.cos (rimAngle n i t) * (π / (2 * n) / 4))) t :=
    ((hasDerivAt_rimAngle n i t).sin).const_mul _
  have hP : HasFDerivWithinAt (incl ∘ rimArc g n i) (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (Icc (-1) 1) t := by
    have := (((contMDiff_incl.comp hsm).contDiff.differentiable (by simp) t)
      |>.differentiableWithinAt).hasFDerivWithinAt (s := Icc (-1 : ℝ) 1)
    rwa [e] at this
  have h1 := ((EuclideanSpace.proj (1 : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasFDerivWithinAt t hP).hasDerivWithinAt
  have := (uniqueDiffOn_Icc (by norm_num) t ht).eq_deriv _ h1 hd.hasDerivWithinAt
  simp only [ContinuousLinearMap.comp_zero, zero_apply] at this
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
  obtain ⟨hlo, hhi⟩ := rimAngle_mem i ht
  have hcos : 0 < Real.cos (rimAngle n i t) :=
    Real.cos_pos_of_mem_Ioo ⟨hlo, by linarith [Real.pi_pos]⟩
  have : 0 < (3 * (g : ℝ) + 2) * (Real.cos (rimAngle n i t) * (π / (2 * n) / 4)) := by positivity
  linarith

/-- The arcs are embedded and disjoint. -/
theorem rimArc_injective (g : ℕ) {n : ℕ} (i j : Fin n) {t s : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (hs : s ∈ Icc (-1 : ℝ) 1) (h : rimArc g n i t = rimArc g n j s) : i = j ∧ t = s := by
  have h1 := congrArg (fun x : Surface g => incl x 1) h
  simp [rimArc, incl] at h1
  replace h1 := h1.resolve_right (by positivity)
  obtain ⟨ha, hb⟩ := rimAngle_mem i ht
  obtain ⟨hc, hd⟩ := rimAngle_mem j hs
  have he := Real.injOn_sin ⟨ha.le, by linarith [Real.pi_pos]⟩ ⟨hc.le, by linarith [Real.pi_pos]⟩ h1
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact absurd he (rimAngle_lt hij ht hs).ne
  · exact ⟨rfl, (strictMono_rimAngle i).injective he⟩
  · exact absurd he (rimAngle_lt hij hs ht).ne'

/-- Disjoint embedded intervals of the standard surface have disjoint strips. -/
theorem exists_strips {g n : ℕ} {γ : Fin n → ℝ → Surface g}
    (hγ : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ (γ i) (Icc (-1) 1))
    (hv : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (γ i) (Icc (-1) 1) t ≠ 0)
    (hi : ∀ i j, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, γ i t = γ j s → i = j ∧ t = s) :
    ∃ E : Fin n → EuclideanSpace ℝ (Fin 2) → Surface g,
      (∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (E i)) ∧ (∀ i, Injective (E i)) ∧
      (Pairwise fun i j => Disjoint (range (E i)) (range (E j))) ∧
      ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, E i (axisPoint t) = γ i t := by
  obtain ⟨U, hU, hsub, hUd⟩ := exists_disjoint_open_nhds (K := fun i => γ i '' Icc (-1) 1)
    (fun i => isCompact_Icc.image_of_continuousOn (hγ i).continuousOn)
    fun i j hij => disjoint_left.2 fun x hx hy => by
      obtain ⟨t, ht, rfl⟩ := hx
      obtain ⟨s, hs, e⟩ := hy
      exact hij (hi i j t ht s hs e.symm).1
  choose E hE hEi hEU hEγ using fun i => exists_strip (hγ i) (hv i)
    (fun t ht s hs e => (hi i i t ht s hs e).2) (hU i)
    (fun t ht => hsub i (mem_image_of_mem _ ht))
  exact ⟨E, hE, hEi, fun i j hij => (hUd hij).mono (hEU i) (hEU j), hEγ⟩

end HandlebodyProfile

namespace StandardSurface

open HandlebodyProfile RegularFunction

/-- The intervals of the standard surface are moved to the arcs of the rim. -/
theorem exists_diffeomorph_surface_rimArcs {g n : ℕ} {γ : Fin n → ℝ → Surface g}
    (hγ : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ (γ i) (Icc (-1) 1))
    (hv : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (γ i) (Icc (-1) 1) t ≠ 0)
    (hi : ∀ i j, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, γ i t = γ j s → i = j ∧ t = s) :
    ∃ φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g,
      IsOrientationPreserving (StandardCollar.orientation g) (StandardCollar.orientation g) φ ∧
      ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, φ (γ i t) = rimArc g n i t := by
  obtain ⟨E, hE, hEi, hEd, hEγ⟩ := exists_strips hγ hv hi
  obtain ⟨F, hF, hFi, hFd, hFγ⟩ := exists_strips (γ := rimArc g n)
    (fun i => (contMDiff_rimArc g i).contMDiffOn)
    (fun i t ht => mfderivWithin_rimArc_ne_zero g i ht)
    (fun i j t ht s hs => rimArc_injective g i j ht hs)
  obtain ⟨φ, hφ, hφe⟩ :=
    exists_diffeomorph_strips (StandardCollar.orientation g) hE hEi hEd hF hFi hFd
  exact ⟨φ, hφ, fun i t ht => by rw [← hEγ i t ht, hφe i t ht, hFγ i t ht]⟩

variable (S : ClosedOrientedManifold 2) {n : ℕ} {γ : Fin n → ℝ → S.carrier}
  (hγ : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ (γ i) (Icc (-1) 1))
  (hv : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (γ i) (Icc (-1) 1) t ≠ 0)
  (hi : ∀ i j, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, γ i t = γ j s → i = j ∧ t = s)
include hγ hv hi

/-- An identification with the standard surface is corrected to one taking the intervals to the
arcs of the rim. -/
theorem exists_diffeomorph_rimArcs_of_diffeomorph {g : ℕ}
    (e : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (StandardCollar.surface g).carrier)
    (he : IsOrientationPreserving S.orientation (StandardCollar.orientation g) e) :
    ∃ e' : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (StandardCollar.surface g).carrier,
      IsOrientationPreserving S.orientation (StandardCollar.orientation g) e' ∧
      ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, e' (γ i t) = rimArc g n i t := by
  let e₀ : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Surface g := e
  obtain ⟨φ, hφ, hφe⟩ := exists_diffeomorph_surface_rimArcs (γ := fun i => e₀ ∘ γ i)
    (fun i => e₀.contMDiff.comp_contMDiffOn (hγ i))
    (fun i t ht h => hv i t ht <| by
      have := mfderiv_comp_mfderivWithin t (g := e₀) (e₀.mdifferentiable (by simp) _)
        ((hγ i t ht).mdifferentiableWithinAt (by simp))
        (uniqueDiffOn_Icc (by norm_num) t ht).uniqueMDiffWithinAt
      ext
      exact (e₀.mfderivToContinuousLinearEquiv (by simp) (γ i t)).injective
        ((DFunLike.congr_fun (this.symm.trans h) 1).trans (map_zero _).symm))
    (fun i j t ht s hs h => hi i j t ht s hs (e₀.injective h))
  exact ⟨e₀.trans φ, hφ.comp he (φ.mdifferentiable (by simp)) (e₀.mdifferentiable (by simp)),
    hφe⟩

end StandardSurface

end Canon
