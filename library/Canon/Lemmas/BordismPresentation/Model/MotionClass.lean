/-
Classes of mapping cylinders given by motions of discs in axial models.
-/
import Canon.Lemmas.Bordism.AxialModel
import Canon.Lemmas.Bordism.CircleCellsModels
import Canon.Lemmas.Bordism.PlanarIsotopyClass
import Canon.Lemmas.BordismPresentation.Model.MotionHomotopy

/-!
# Motions of discs between axial models

Between two bordisms with axial models whose holes are joined by paths, a motion along the paths
gives an isomorphism of the bordisms, and two isomorphisms which are motions along paths in which
the same points pass above, with equal ends, have equal classes of mapping cylinders.

## Main results

* `BordismPresentation.Motion.IsMotion.exists_collarDiffeo`: the isomorphism of a motion.
* `BordismPresentation.Motion.ofDiffeo_eq_of_planeIsotopy`,
  `BordismPresentation.Motion.ofDiffeo_eq_of_upper`: equal classes.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace BordismPresentation.Motion

open BordismB PlanarDomain
open BordismB.TwoBordism (Class)
open Manifold (halfLineCoord halfLineCoord_nonneg)

variable {M : ClosedOrientedManifold 1} {W W' : BordismB M circle} {ι : W.carrier → ℂ}
  {ι' : W'.carrier → ℂ} {cen cen' : M.carrier → ℂ} {dir dir' : M.carrier → Circle} {r a R : ℝ}

/-- Two isomorphisms of bordisms with axial models which are the ends of an isotopy of the plane
that translates a neighbourhood of each hole to its place and fixes a neighbourhood of the outer
circle have equal classes of mapping cylinders. -/
theorem ofDiffeo_eq_of_planeIsotopy (h' : IsAxialModel W' ι' cen' dir' r) (hr : 0 < r) (hra : r < a)
    (hR : R < 1)
    {K K' : ℝ × ℂ → ℂ} (hK : ContDiff ℝ ∞ K) (hK' : ContDiff ℝ ∞ K')
    (hinv : ∀ s z, K' (s, K (s, z)) = z ∧ K (s, K' (s, z)) = z)
    (hfix : ∀ s z, R ≤ ‖z‖ → K (s, z) = z)
    (hdisc : ∀ y s v, ‖v‖ ≤ a → K (s, cen y + v) = cen' y + v)
    {p q : CollarDiffeo W W'} (hp : ∀ x, ι' (p x) = K (0, ι x))
    (hq : ∀ x, ι' (q x) = K (1, ι x)) : Class.ofDiffeo q = Class.ofDiffeo p := by
  let L : ℝ × ℂ → ℂ := fun z => K (z.1, K' (0, z.2))
  let L' : ℝ × ℂ → ℂ := fun z => K (0, K' (z.1, z.2))
  have key : ∀ s z, (R ≤ ‖z‖ ∨ ∃ y, ‖z - cen' y‖ ≤ a) → L (s, z) = z := by
    rintro s z (hz | ⟨y, hy⟩)
    · have e : K' (0, z) = z := by simpa [hfix 0 z hz] using (hinv 0 z).1
      simp only [L, e, hfix s z hz]
    · have e : K (0, cen y + (z - cen' y)) = z := by rw [hdisc y 0 _ hy, add_sub_cancel]
      have e' : K' (0, z) = cen y + (z - cen' y) := by
        conv_lhs => rw [← e]
        exact (hinv 0 _).1
      simp only [L, e', hdisc y s _ hy, add_sub_cancel]
  have e0 : ∀ z, L (0, z) = z := fun z => (hinv 0 z).2
  have e1 : ∀ y, ι' ((p.symm.trans q) y) = L (1, ι' y) := fun y => by
    change ι' (q (p.symm y)) = K (1, K' (0, ι' y))
    rw [hq]
    conv_rhs => rw [← p.apply_symm_apply y, hp, (hinv 0 _).1]
  obtain ⟨ε₁, hε₁, hin⟩ := h'.inCollar_eq
  obtain ⟨ε₂, hε₂, hout⟩ := h'.outCollar_eq
  obtain ⟨δ, hδ, hκ⟩ : ∃ δ > 0, ∀ t : ℝ, |t| < δ → r * kappa t < a ∧ R < 1 * kappa (-t) := by
    have hk : Continuous kappa := (contDiff_kappa (n := 0)).continuous
    have c1 := ((continuous_const (y := r)).mul hk).continuousAt.eventually_lt
      (continuousAt_const (x := (0 : ℝ)) (y := a)) (by simpa [kappa_zero] using hra)
    have c2 := (continuousAt_const (x := (0 : ℝ)) (y := R)).eventually_lt
      ((continuous_const (y := (1 : ℝ))).mul (hk.comp continuous_neg)).continuousAt
      (by simpa [kappa_zero] using hR)
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 (c1.and c2)
    exact ⟨δ, hδ, fun t ht => hb (by simpa [Real.dist_eq] using ht)⟩
  have hL : ContDiff ℝ ∞ L :=
    hK.comp (contDiff_fst.prodMk (hK'.comp (contDiff_const.prodMk contDiff_snd)))
  have hL' : ContDiff ℝ ∞ L' :=
    hK.comp (contDiff_const.prodMk (hK'.comp (contDiff_fst.prodMk contDiff_snd)))
  have main : Class.ofDiffeo (p.symm.trans q) = Class.ofDiffeo (CollarDiffeo.refl W') := by
    refine h'.isPlanarEmbedding.ofDiffeo_eq_of_isotopy hL hL'
      (fun s z => ⟨by simp only [L, L', (hinv _ _).1, (hinv _ _).2],
        by simp only [L, L', (hinv _ _).1, (hinv _ _).2]⟩)
      (fun x => (e0 _).symm) e1 (fun s z hz => key s z ?_) (lt_min (lt_min hε₁ hε₂) hδ)
      (fun s t y ht => key s _ (Or.inr ⟨y, ?_⟩)) fun s t w ht => key s _ (Or.inl ?_)
    · rw [h'.range_eq, Set.mem_sdiff, not_and_or, not_not] at hz
      rcases hz with hz | hz
      · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
        exact Or.inl (by linarith)
      · obtain ⟨y, hy⟩ := mem_iUnion.1 hz
        rw [Metric.mem_ball, dist_eq_norm] at hy
        exact Or.inr ⟨y, by linarith⟩
    · rw [hin t y (ht.trans_le ((min_le_left _ _).trans (min_le_left _ _))), norm_polar_sub _ hr]
      refine (hκ _ ?_).1.le
      rw [abs_of_nonneg (halfLineCoord_nonneg t)]
      exact ht.trans_le (min_le_right _ _)
    · rw [hout t w (ht.trans_le ((min_le_left _ _).trans (min_le_right _ _))),
        ← sub_zero (polar 0 1 (-halfLineCoord t, w)), norm_polar_sub 0 one_pos]
      refine (hκ _ ?_).2.le
      rw [abs_of_nonneg (halfLineCoord_nonneg t)]
      exact ht.trans_le (min_le_right _ _)
  exact Class.ofDiffeo_eq_of_symm_trans (main.trans (Class.ofDiffeo_refl W'))

variable {κ : Type*} {c c' : κ → ℝ → ℂ} {F G : ℂ → ℂ} (e : M.carrier → κ)

/-- A motion which carries the holes of one axial model to those of another is an isomorphism of
the bordisms. -/
theorem IsMotion.exists_collarDiffeo (hF : IsMotion a R c F) (h : IsAxialModel W ι cen dir r)
    (h' : IsAxialModel W' ι' cen' dir r) (hr : 0 < r) (hra : r < a) (hR : R ≤ 1 / 2)
    (hc₀ : ∀ y, cen y = c (e y) 0) (hc₁ : ∀ y, cen' y = c (e y) 1) :
    ∃ p : CollarDiffeo W W', ∀ x, ι' (p x) = F (ι x) := by
  obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, h0, h1, hfix, hd⟩ := hF
  obtain ⟨H, hH, hHΦ⟩ := PlaneDiffeo.exists_isOrientedDiffeo_of_isotopy hΦ hΨ hinv h0
  obtain ⟨A, ψ, hA, hψ⟩ := h.exists_isMappingCylinder h' hr hra one_pos (one_mul r) hH
    (fun z hz => by rw [hHΦ, hfix 1 z (hR.trans hz)]) fun y z hz => by
      have e' := hd (e y) 1 (z - cen y) hz
      rw [← hc₀ y, ← hc₁ y, add_sub_cancel] at e'
      rw [hHΦ, e', one_smul]
  obtain ⟨p, hp, -⟩ := hA.exists_eq_ofDiffeo
  exact ⟨p, fun x => by rw [hp, hψ, hHΦ, h1]⟩

/-- Two isomorphisms of axial models which are motions along paths with the same ends, in which
the same points pass above, have equal classes of mapping cylinders. -/
theorem ofDiffeo_eq_of_upper [Fintype κ] {d : ℝ} (h' : IsAxialModel W' ι' cen' dir' r) (hr : 0 < r)
    (hra : r < a) (hR : R < 1)
    (hc₀ : ∀ y, cen y = c (e y) 0) (hc₁ : ∀ y, cen' y = c (e y) 1) (up : κ → Bool) (hd : a < d)
    (hF : IsMotion a R c F) (hG : IsMotion a R c' G)
    (hc : ∀ i, ContDiff ℝ ∞ (c i)) (hc' : ∀ i, ContDiff ℝ ∞ (c' i))
    (hin : ∀ i s, ‖c i s‖ + 3 * d ≤ R) (hin' : ∀ i s, ‖c' i s‖ + 3 * d ≤ R)
    (h₀ : ∀ i, c' i 0 = c i 0) (h₁ : ∀ i, c' i 1 = c i 1)
    (hsep : ∀ i j, i ≠ j → ∀ s, 2 * d ≤ ‖c i s - c j s‖)
    (hsep' : ∀ i j, i ≠ j → ∀ s, 2 * d ≤ ‖c' i s - c' j s‖)
    (hup : ∀ i j, up i = true → up j = false →
      ∀ s, (c j s).im ≤ (c i s).im ∧ (c' j s).im ≤ (c' i s).im)
    (hord : ∀ i j, i ≠ j → up i = up j →
      (∀ s, 2 * d ≤ (c i s - c j s).re ∧ 2 * d ≤ (c' i s - c' j s).re) ∨
        ∀ s, 2 * d ≤ (c j s - c i s).re ∧ 2 * d ≤ (c' j s - c' i s).re)
    {p q : CollarDiffeo W W'} (hp : ∀ x, ι' (p x) = F (ι x)) (hq : ∀ x, ι' (q x) = G (ι x)) :
    Class.ofDiffeo q = Class.ofDiffeo p := by
  obtain ⟨K, K', hK, hK', hinv, k0, k1, kfix, kd⟩ := hF.exists_isotopy_of_upper hG up
    (hr.trans hra).le hd hc hc' hin hin' h₀ h₁ hsep hsep' hup hord
  exact ofDiffeo_eq_of_planeIsotopy (cen := cen) h' hr hra hR hK hK' hinv kfix
    (fun y s v hv => by rw [hc₀, hc₁]; exact kd (e y) s v hv) (fun x => by rw [k0, hp])
    fun x => by rw [k1, hq]

end BordismPresentation.Motion
