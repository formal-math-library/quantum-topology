/-
Flat cobordisms moved by motions of the plane during windows of time.
-/
import Canon.FoamCategories.Ball.Proofs.RoundFlat.MorsePosition
import Canon.Lemmas.FloerLinks.EventValues.Proofs.MovedLevels
import Canon.Lemmas.Manifold.SupportedFamilyFibre
import Canon.Bridge.Proofs.Knot.Movie.FlatSaddle

/-!
# Slides of flat cobordisms

A motion of the plane supported over the interior of a set, run as far as a function of the time
says that vanishes near the ends, slides a cobordism flat over the set along the levels.  The times
of its points stay, so do their heights, and so the slid cobordism is again flat and in Morse
position, isotopic, and of homeomorphic shadow.

## Main results

* `FloerLinks.EventValues.isNondegenerateCriticalPoint_image`: critical points along a
  diffeomorphism of space-time that keeps the times.
* `FloerLinks.EventValues.IsFlatMorse.exists_slid`: **the slid cobordism**.
-/

noncomputable section

open FoamCat Set Filter Canon FloerLinks.FlatMap
open scoped Manifold ContDiff Topology

namespace FloerLinks.EventValues

variable {X Y : DrawnLink} {S : Knot.LinkCobordism X.link Y.link} {V : Set (ℝ × ℝ)} {z₀ : ℝ}

/-- A diffeomorphism of space-time that keeps the times takes non-degenerate critical points to
non-degenerate critical points of the image, where these are critical. -/
theorem isNondegenerateCriticalPoint_image {L₀ L₁ : Canon.Link}
    {T T' : Canon.LinkCobordism L₀ L₁} {e : SpaceTime ≃ SpaceTime} (he : ContDiff ℝ ∞ e)
    (he' : ContDiff ℝ ∞ e.symm) (htime : ∀ z, (e z).2 = z.2) (hT : T'.carrier = e '' T.carrier)
    {q : SpaceTime} (hq : T.IsNondegenerateCriticalPoint q) (hc : T'.IsCriticalPoint (e q)) :
    T'.IsNondegenerateCriticalPoint (e q) := by
  obtain ⟨-, ht, f, hf, hf0, hfi, hfT, hfnd⟩ := hq
  refine ⟨hc, (htime q).symm ▸ ht, e ∘ f, he.contDiffAt.comp 0 hf, congrArg e hf0, ?_,
    hfT.mono fun y hy => hT ▸ mem_image_of_mem e hy, ?_⟩
  · rw [fderiv_comp 0 (he.differentiable (by simp) _) (hf.differentiableAt (by simp))]
    have hinj : Function.Injective (fderiv ℝ e (f 0)) := fun u v huv => by
      rw [← EndFixed.fderiv_symm_fderiv (he.differentiable (by simp))
        (he'.differentiable (by simp)) (f 0) u, huv,
        EndFixed.fderiv_symm_fderiv (he.differentiable (by simp)) (he'.differentiable (by simp))]
    exact hinj.comp hfi
  · simpa only [Function.comp_apply, htime] using hfnd

/-- **A slide of a flat cobordism in Morse position.** -/
theorem IsFlatMorse.exists_slid (hS : IsFlatMorse S V z₀) {O : Set (ℝ × ℝ)} (hO : O ⊆ interior V)
    {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} (hΦ : Manifold.IsSupportedFamily O Φ) {β : ℝ → ℝ}
    (hβ : ContDiff ℝ ∞ β) {a b : ℝ} (ha : 0 < a) (hb : b < 1)
    (hβ0 : ∀ τ ∉ Icc a b, β τ = 0) :
    ∃ (R : Knot.LinkCobordism X.link Y.link) (e : SpaceTime ≃ SpaceTime),
      S.IsotopicB R ∧ IsFlatMorse R V z₀ ∧
      (∃ Ψ : Trace.Space ≃ₜ Trace.Space, (∀ x ∉ interior V ×ˢ Ioo (0 : ℝ) 1, Ψ x = x) ∧
        Ψ '' flatShadow S V = flatShadow R V) ∧
      (∀ q, (e q).2 = q.2 ∧ (e q).1 2 = q.1 2 ∧
        planeProj (e q).1 = Φ (β q.2) (planeProj q.1)) ∧
      R.carrier = e '' S.carrier ∧
      ∀ p, R.toSlab.IsCriticalPoint p → ∃ q, S.toSlab.IsCriticalPoint q ∧ p = e q := by
  obtain ⟨G, g, hGs, hGs', -, hg, hG0, hproj, hheight⟩ := exists_spaceMotion hΦ
  -- the isotopy
  let ψ : ℝ → (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯ (EuclideanSpace ℝ (Fin 3) × ℝ) := fun u =>
    ⟨{ toFun := fun p => (G (u * β p.2) p.1, p.2)
       invFun := fun p => ((G (u * β p.2)).symm p.1, p.2)
       left_inv := fun p => by simp
       right_inv := fun p => by simp },
      contMDiff_iff_contDiff.2 ((hGs.comp (((contDiff_const (c := u)).mul
        (hβ.comp contDiff_snd)).prodMk contDiff_fst)).prodMk contDiff_snd),
      contMDiff_iff_contDiff.2 ((hGs'.comp (((contDiff_const (c := u)).mul
        (hβ.comp contDiff_snd)).prodMk contDiff_fst)).prodMk contDiff_snd)⟩
  have hψ : ContDiff ℝ ∞ fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => ψ q.1 q.2 :=
    (hGs.comp ((contDiff_fst.mul (hβ.comp contDiff_snd.snd)).prodMk contDiff_snd.fst)).prodMk
      contDiff_snd.snd
  have hψ0 : ∀ p, ψ 0 p = p := fun p => by
    show (G (0 * β p.2) p.1, p.2) = p
    rw [zero_mul, hG0]
  have hfix : ∀ u (p : SpaceTime), β p.2 = 0 → ψ u p = p := fun u p hp => by
    show (G (u * β p.2) p.1, p.2) = p
    rw [hp, mul_zero, hG0]
  have hends : ∀ u (p : SpaceTime), p.2 < min a (1 - b) ∨ 1 - min a (1 - b) < p.2 → ψ u p = p :=
    fun u p hp => hfix u p (hβ0 _ fun h => by
      rcases hp with hp | hp
      · linarith [h.1, min_le_left a (1 - b)]
      · linarith [h.2, min_le_right a (1 - b)])
  obtain ⟨R, hR, -, hiso⟩ := S.exists_isotopic_image ψ hψ hψ0 (lt_min ha (sub_pos.2 hb)) hends
  set e : SpaceTime ≃ SpaceTime := (ψ 1).toEquiv
  have he : ∀ q, e q = (G (β q.2) q.1, q.2) := fun q => by
    show (G (1 * β q.2) q.1, q.2) = _
    rw [one_mul]
  have hspec : ∀ q, (e q).2 = q.2 ∧ (e q).1 2 = q.1 2 ∧
      planeProj (e q).1 = Φ (β q.2) (planeProj q.1) := fun q => by
    rw [he]
    exact ⟨rfl, hheight _ _, (hproj _ _).trans (hg _ _)⟩
  -- over the outside of the set nothing moves
  have hout : ∀ q : SpaceTime, planeProj q.1 ∉ O → e q = q := fun q hq =>
    Prod.ext (EventValues.eq_of_planeProj_eq ((hspec q).2.2.trans (hΦ.eq_of_notMem _ hq))
      (hspec q).2.1) (hspec q).1
  have hin : ∀ q, planeProj (e q).1 ∈ interior V ↔ planeProj q.1 ∈ interior V := fun q => by
    by_cases hq : planeProj q.1 ∈ O
    · exact iff_of_true (hO ((hspec q).2.2 ▸ hΦ.mapsTo _ hq)) (hO hq)
    · rw [hout q hq]
  have hslab : ∀ q, (e q).2 ∈ Icc (0 : ℝ) 1 ↔ q.2 ∈ Icc (0 : ℝ) 1 := fun q => by
    rw [(hspec q).1]
  have hsurf : R.toSlab.carrier = e '' S.toSlab.carrier := by
    simp only [Knot.LinkCobordism.carrier_toSlab, Knot.LinkCobordism.surface, hR]
    ext x
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hx⟩
      exact ⟨q, ⟨hq, (hslab q).1 hx⟩, rfl⟩
    · rintro ⟨q, ⟨hq, hqt⟩, rfl⟩
      exact ⟨⟨q, hq, rfl⟩, (hslab q).2 hqt⟩
  have hes : ContDiff ℝ ∞ e := (ψ 1).contMDiff.contDiff
  have hes' : ContDiff ℝ ∞ e.symm := (ψ 1).symm.contMDiff.contDiff
  have hback : ∀ p, R.toSlab.IsCriticalPoint p → ∃ q, S.toSlab.IsCriticalPoint q ∧ p = e q :=
    fun p hp => ⟨e.symm p, hp.of_image (hes.differentiable (by simp))
      (hes'.differentiable (by simp)) (fun z => (hspec z).1) hsurf, (e.apply_symm_apply p).symm⟩
  have hnd : ∀ p, R.toSlab.IsCriticalPoint p → R.toSlab.IsNondegenerateCriticalPoint p := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := hback p hp
    exact isNondegenerateCriticalPoint_image hes hes' (fun z => (hspec z).1) hsurf
      (hS.critical q hq).2 hp
  refine ⟨R, e, hiso, ⟨⟨fun t ht x hx => ?_, fun t ht x hx hxR => ?_⟩,
    finite_critical_of_nondegenerate R.toSlab hnd, fun p hp => ⟨?_, hnd p hp⟩,
    fun p p' hp hp' ht => ?_⟩, ?_, hspec, hR, hback⟩
  · have hfx : e (x, t) = (x, t) := hout _ fun h => hx (interior_subset (hO h))
    rw [hR, ← hS.rest t ht x hx]
    exact ⟨fun ⟨q, hq, hqe⟩ => e.injective (hqe.trans hfx.symm) ▸ hq, fun hq => ⟨_, hq, hfx⟩⟩
  · rw [hR] at hxR
    obtain ⟨q, hq, hqe⟩ := hxR
    obtain ⟨hq2, hq3, -⟩ := hspec q
    rw [show e q = (x, t) from hqe] at hq2 hq3
    obtain ⟨y, s⟩ := q
    obtain rfl : t = s := hq2
    have hy : planeProj y ∈ V := by
      by_cases hy' : planeProj y ∈ O
      · exact interior_subset (hO hy')
      · have := congrArg (fun z : SpaceTime => planeProj z.1) (hqe.symm.trans (hout _ hy'))
        exact (show planeProj x = planeProj y from this) ▸ hx
    exact hq3.trans (hS.height t ht y hy hq)
  · obtain ⟨q, hq, rfl⟩ := hback p hp
    exact (hin q).2 (hS.critical q hq).1
  · obtain ⟨q, hq, rfl⟩ := hback p hp
    obtain ⟨q', hq', rfl⟩ := hback p' hp'
    rw [(hspec q).1, (hspec q').1] at ht
    rw [hS.eq_of_time q q' hq hq' ht]
  · -- the shadow moves by the motion of the plane
    obtain ⟨Φ', hΦ', hinv⟩ := hΦ.exists_inverse
    have hsm : ∀ {Θ : ℝ → ℝ × ℝ → ℝ × ℝ}, Manifold.IsSupportedFamily O Θ →
        Continuous fun x : Trace.Space => (Θ (β x.2) x.1, x.2) := fun hΘ =>
      (hΘ.1.continuous.comp ((hβ.continuous.comp continuous_snd).prodMk continuous_fst)).prodMk
        continuous_snd
    refine ⟨⟨⟨fun x => (Φ (β x.2) x.1, x.2), fun x => (Φ' (β x.2) x.1, x.2),
      fun x => Prod.ext (hinv _ _).1 rfl, fun x => Prod.ext (hinv _ _).2 rfl⟩, hsm hΦ, hsm hΦ'⟩,
      fun x hx => Prod.ext ?_ rfl, ?_⟩
    · show Φ (β x.2) x.1 = x.1
      by_cases hx1 : x.1 ∈ O
      · have hβx : β x.2 = 0 := hβ0 _ fun h => hx ⟨hO hx1, ha.trans_le h.1, h.2.trans_lt hb⟩
        rw [hβx, hΦ.2.1]
      · exact hΦ.eq_of_notMem _ hx1
    ext x
    constructor
    · rintro ⟨⟨w, t⟩, ⟨ht, hw, y, hy, hyS⟩, rfl⟩
      obtain ⟨h2, -, h1⟩ := hspec (y, t)
      refine ⟨ht, ?_, (e (y, t)).1, h1.trans (congrArg (Φ (β t)) hy), ?_⟩
      · show Φ (β t) w ∈ V
        by_cases hw' : w ∈ O
        · exact interior_subset (hO (hΦ.mapsTo _ hw'))
        · rwa [hΦ.eq_of_notMem _ hw']
      · rw [hR]
        exact ⟨(y, t), hyS, Prod.ext rfl h2⟩
    · rintro ⟨ht, hw, y, hy, hyR⟩
      rw [hR] at hyR
      obtain ⟨⟨y', s⟩, hq, hqe⟩ := hyR
      obtain ⟨h2, -, h1⟩ := hspec (y', s)
      rw [show e (y', s) = (y, x.2) from hqe] at h1 h2
      obtain rfl : s = x.2 := h2.symm
      refine ⟨(planeProj y', x.2), ⟨ht, ?_, y', rfl, hq⟩,
        Prod.ext (h1.symm.trans hy) rfl⟩
      by_cases hw' : planeProj y' ∈ O
      · exact interior_subset (hO hw')
      · rw [← hΦ.eq_of_notMem (β x.2) hw']
        exact (h1.symm.trans hy).symm ▸ hw

end FloerLinks.EventValues

end
