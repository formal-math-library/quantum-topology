/-
Framed links are disjoint unions of smoothly embedded closed annuli.
-/
import Canon.Skein.FramedLink
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Skein.RibbonSurgery.RectExtension
import Canon.Lemmas.Skein.StripExtension
import Canon.Topology.Knot.Clasper.BandKit
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Framed links as disjoint unions of smoothly embedded closed annuli

`Skein.FramedLink` describes the annuli of a framed link by maps of the plane, of which only the
closed strip `ℝ × [-1, 1]` matters.  In the literature a framed link is a disjoint union of
annuli, that is, of smooth embeddings of the compact surface with boundary `S¹ × [0, 1]`.  The two
agree in every Hausdorff manifold: an embedded annulus extends beyond its boundary circles by
Seeley's theorem.

## Main definitions

* `Checks.SkeinLinks.IsAnnulusFamily`: finitely many disjoint closed annuli, smoothly embedded in
  the interior of a manifold.

## Main results

* `Checks.SkeinLinks.exists_framedLink_coe_eq_iff`: the underlying sets of framed links are the
  unions of such families of annuli.
-/

open Set Function Manifold Real
open scoped Manifold ContDiff Topology

noncomputable section

namespace Checks.SkeinLinks

/-- The covering of the closed annulus `S¹ × [0, 1]` by the strip `ℝ × [0, 1]`, of period `1`. -/
def cover (p : ℝ × unitInterval) : Circle × unitInterval :=
  (Circle.exp (2 * π * p.1), p.2)

/-- The strip `ℝ × [0, 1]` as the strip `ℝ × [-1, 1]` of the plane. -/
def strip (p : ℝ × unitInterval) : ℝ × ℝ :=
  (p.1, 2 * (p.2 : ℝ) - 1)

/-- The covering of the closed annulus by the strip is a local diffeomorphism. -/
theorem isLocalDiffeomorph_cover :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ cover :=
  (isLocalDiffeomorph_circleExp_mul (by positivity)).prodMap
    (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞).isLocalDiffeomorph

/-- The strip covers the whole annulus. -/
theorem cover_surjective : Surjective cover := by
  rintro ⟨z, u⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  refine ⟨(t / (2 * π), u), ?_⟩
  simp only [cover]
  congr 2
  field_simp

/-- The map from the strip to the plane is smooth. -/
theorem contMDiff_strip : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) ∞ strip := by
  have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × unitInterval => (p.2 : ℝ) :=
    contMDiff_subtypeVal_Icc.comp contMDiff_snd
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × unitInterval => 2 * (p.2 : ℝ) - 1 :=
    (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => 2 * t - 1).contMDiff.comp h
  exact contMDiff_fst.prodMk_space h2

/-- The strip is immersed in the plane. -/
theorem injective_mfderiv_strip (p : ℝ × unitInterval) :
    Injective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) strip p) := by
  let V : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : unitInterval → ℝ) p.2
  have hV : Injective V := SmoothBandKit.mfderiv_val_injective p.2
  have hc : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : unitInterval → ℝ) p.2 V :=
    (contMDiff_subtypeVal_Icc.mdifferentiableAt (n := ∞) (by simp)).hasMFDerivAt
  have hl : HasFDerivAt (fun t : ℝ => 2 * t - 1) ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
      (p.2 : ℝ) := ((hasFDerivAt_id _).const_mul 2).sub_const 1
  have hf := hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ 1) p
  have hg := hl.hasMFDerivAt.comp p (hc.comp p (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ 1) p))
  have h : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) strip p
      (((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 1))).prod
        (((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).comp (V.comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 1))))) :
        ℝ × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ × ℝ)) :=
    ⟨hf.1.prodMk hg.1, hf.2.prodMk hg.2⟩
  rw [h.mfderiv]
  rintro ⟨a, v⟩ ⟨a', v'⟩ hvv
  have h1 : a = a' := congrArg Prod.fst hvv
  have h2 : 2 * V v = 2 * V v' := congrArg Prod.snd hvv
  rw [h1, hV (mul_left_cancel₀ two_ne_zero h2)]

/-- The differential of the strip is a linear isomorphism. -/
theorem surjective_mfderiv_strip (p : ℝ × unitInterval) :
    Surjective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) strip p) := by
  let A : ℝ × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ × ℝ :=
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) strip p
  have hA : Injective A.toLinearMap := injective_mfderiv_strip p
  have h := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap)
    (by simp)).1 hA
  exact h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (J : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- The maps `g i` of the closed annulus `S¹ × [0, 1]` embed `n` closed annuli smoothly and
disjointly in the interior of the manifold `M`: each `g i` is smooth, with values in the interior
and injective differentials, and no two points of the `n` annuli have the same image. -/
def IsAnnulusFamily (g : Fin n → Circle × unitInterval → M) : Prop :=
  (∀ i, ContMDiff ((𝓡 1).prod (𝓡∂ 1)) J ∞ (g i)) ∧
  (∀ i x, Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) J (g i) x)) ∧
  (∀ i j x y, g i x = g j y → i = j ∧ x = y) ∧
  ∀ i x, J.IsInteriorPoint (g i x)

variable {J}

/-- The image of the strip lies in `ℝ × [-1, 1]`. -/
theorem abs_strip_snd_le (p : ℝ × unitInterval) : |(strip p).2| ≤ 1 := by
  have h0 := p.2.2.1
  have h1 := p.2.2.2
  simp only [strip, abs_le]
  constructor <;> linarith

/-- Every point of the closed strip of the plane is a point of the strip. -/
theorem exists_strip_eq {s t : ℝ} (ht : |t| ≤ 1) : ∃ p, strip p = (s, t) := by
  rw [abs_le] at ht
  exact ⟨(s, ⟨(t + 1) / 2, by linarith, by linarith⟩), Prod.ext rfl (by simp only [strip]; ring)⟩

/-- Two points of the strip lie over one point of the annulus exactly when their second coordinates
agree and their first coordinates differ by an integer. -/
theorem cover_eq_iff {p q : ℝ × unitInterval} :
    cover p = cover q ↔ p.2 = q.2 ∧ ∃ k : ℤ, q.1 = p.1 + k := by
  have hpi := Real.pi_pos
  simp only [cover, Prod.mk.injEq, Circle.exp_eq_exp]
  constructor
  · rintro ⟨⟨k, hk⟩, h⟩
    refine ⟨h, -k, ?_⟩
    have : p.1 = q.1 + k := by
      have h2 : 2 * π * p.1 = 2 * π * (q.1 + k) := by linarith
      exact mul_left_cancel₀ (by positivity) h2
    push_cast
    linarith
  · rintro ⟨h, k, hk⟩
    refine ⟨⟨-k, ?_⟩, h⟩
    rw [hk]
    push_cast
    ring

/-- The annuli of a family of bands. -/
theorem exists_isAnnulusFamily {b : Fin n → ℝ × ℝ → M} (hb : Skein.IsBandFamily J b) :
    ∃ g : Fin n → Circle × unitInterval → M, IsAnnulusFamily J g ∧
      ∀ i p, g i (cover p) = b i (strip p) := by
  let σ : Circle × unitInterval → ℝ × unitInterval := surjInv cover_surjective
  have hσ : ∀ x, cover (σ x) = x := surjInv_eq cover_surjective
  have hg : ∀ i p, b i (strip (σ (cover p))) = b i (strip p) := by
    intro i p
    obtain ⟨h, k, hk⟩ := cover_eq_iff.1 (hσ (cover p)).symm
    have h1 : strip (σ (cover p)) = (p.1 + k, (strip p).2) := Prod.ext hk (by simp [strip, h])
    rw [h1, Skein.IsBandFamily.apply_add_int hb]
    rfl
  have hloc : ∀ i p, (fun x => b i (strip (σ x))) =ᶠ[𝓝 (cover p)]
      fun x => b i (strip ((isLocalDiffeomorph_cover p).localInverse x)) := by
    intro i p
    filter_upwards [(isLocalDiffeomorph_cover p).localInverse_eventuallyEq_right] with x hx
    have hx' : cover ((isLocalDiffeomorph_cover p).localInverse x) = x := hx
    exact (congrArg (fun y => b i (strip (σ y))) hx').symm.trans (hg i _)
  have hsm : ∀ i, ContMDiff ((𝓡 1).prod (𝓡∂ 1)) J ∞ fun x => b i (strip (σ x)) := by
    intro i x
    obtain ⟨p, rfl⟩ := cover_surjective x
    refine ContMDiffAt.congr_of_eventuallyEq ?_ (hloc i p)
    exact ((hb.1 i).comp contMDiff_strip).contMDiffAt.comp _
      (isLocalDiffeomorph_cover p).localInverse_contMDiffAt
  refine ⟨fun i x => b i (strip (σ x)),
    ⟨hsm, fun i x => ?_, fun i j x y h => ?_, fun i x => ?_⟩, hg⟩
  · obtain ⟨p, rfl⟩ := cover_surjective x
    have hc := (isLocalDiffeomorph_cover p).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp p ((hsm i).mdifferentiableAt (by simp) (x := cover p)) hc
    have h2 := mfderiv_comp p ((hb.1 i).mdifferentiableAt (by simp) (x := strip p))
      (contMDiff_strip.mdifferentiableAt (by simp) (x := p))
    have h3 : (fun x => b i (strip (σ x))) ∘ cover = b i ∘ strip := funext (hg i)
    rw [h3, h2] at h1
    have h4 : Injective ((mfderiv ((𝓡 1).prod (𝓡∂ 1)) J (fun x => b i (strip (σ x))) (cover p)).comp
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) cover p)) := by
      rw [← h1]
      exact (hb.2.2.1 i _ _ (abs_strip_snd_le p)).comp (injective_mfderiv_strip p)
    have h5 : Surjective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) cover p) :=
      ((isLocalDiffeomorph_cover p).mfderivToContinuousLinearEquiv (by simp)).surjective
    exact fun v w hvw => by
      obtain ⟨v, rfl⟩ := h5 v
      obtain ⟨w, rfl⟩ := h5 w
      rw [h4 hvw]
  · obtain ⟨hij, h2, k, hk⟩ := hb.2.2.2.1 i j _ _ _ _ (abs_strip_snd_le (σ x))
      (abs_strip_snd_le (σ y)) h
    refine ⟨hij, ?_⟩
    rw [← hσ x, ← hσ y]
    refine cover_eq_iff.2 ⟨Subtype.ext ?_, k, hk⟩
    simp only [strip] at h2
    linarith
  · exact hb.2.2.2.2 i _ _ (abs_strip_snd_le _)

/-- The bands of a family of annuli. -/
theorem exists_isBandFamily [FiniteDimensional ℝ E] [IsManifold J ∞ M]
    {g : Fin n → Circle × unitInterval → M} (hg : IsAnnulusFamily J g) :
    ∃ b : Fin n → ℝ × ℝ → M, Skein.IsBandFamily J b ∧ ∀ i p, b i (strip p) = g i (cover p) := by
  obtain ⟨hsm, himm, hinj, hint⟩ := hg
  -- the annuli as maps of the closed strip of the plane
  let r : ℝ × ℝ → Circle × unitInterval := fun q =>
    (Circle.exp (2 * π * q.1), projIcc 0 1 zero_le_one ((q.2 + 1) / 2))
  have hr : ∀ p, r (strip p) = cover p := fun p =>
    Prod.ext rfl (by simp only [r, strip, cover, sub_add_cancel]; simp)
  have hrs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡∂ 1)) ∞ r (univ ×ˢ Icc (-1) 1) := by
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 1) ∞
        (fun q : ℝ × ℝ => projIcc (0 : ℝ) 1 zero_le_one ((q.2 + 1) / 2)) (univ ×ˢ Icc (-1) 1) :=
      contMDiffOn_projIcc.comp (t := Icc (0 : ℝ) 1) (f := fun q : ℝ × ℝ => (q.2 + 1) / 2)
        (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.2 + 1) / 2).contMDiff.contMDiffOn
        fun q hq => ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
    have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 1) ∞ fun q : ℝ × ℝ => Circle.exp (2 * π * q.1) :=
      contMDiff_circleExp.comp
        (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ => 2 * π * q.1).contMDiff
    exact h2.contMDiffOn.prodMk h1
  have hext : ∀ i, ∃ β : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ β ∧
      (∀ s t, β (s + 1, t) = β (s, t)) ∧ ∀ s t, |t| ≤ 1 → β (s, t) = g i (r (s, t)) := by
    intro i
    refine Skein.exists_contMDiff_periodic_eqOn_strip (fun q => g i (r q)) (fun s t _ => ?_)
      (fun s t _ => hint i _) (fun s t ht => ?_)
    · simp only [r, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi]
    · exact Skein.RibbonSurgery.exists_extension_of_contMDiffOn_rect (f := fun q => g i (r q))
        (u := s - 1) (v := s + 1)
        ((hsm i).comp_contMDiffOn (hrs.mono (prod_mono (subset_univ _) subset_rfl)))
        ⟨by linarith, by linarith⟩ (abs_le.1 ht) (hint i _)
  choose β hβ hper hβg using hext
  have hβp : ∀ i p, β i (strip p) = g i (cover p) := fun i p =>
    (hβg i _ _ (abs_strip_snd_le p)).trans (congrArg (g i) (hr p))
  refine ⟨β, ⟨hβ, hper, fun i s t ht => ?_, fun i j s t s' t' ht ht' h => ?_, fun i s t ht => ?_⟩,
    hβp⟩
  · obtain ⟨p, hp⟩ := exists_strip_eq (s := s) ht
    rw [← hp]
    have h1 := mfderiv_comp p ((hβ i).mdifferentiableAt (by simp) (x := strip p))
      (contMDiff_strip.mdifferentiableAt (by simp) (x := p))
    have h2 := mfderiv_comp p ((hsm i).mdifferentiableAt (by simp) (x := cover p))
      ((isLocalDiffeomorph_cover p).mdifferentiableAt (by simp))
    have h3 : β i ∘ strip = g i ∘ cover := funext (hβp i)
    rw [h3, h2] at h1
    have h4 : Injective ((mfderiv 𝓘(ℝ, ℝ × ℝ) J (β i) (strip p)).comp
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) strip p)) := by
      rw [← h1]
      exact (himm i _).comp
        ((isLocalDiffeomorph_cover p).mfderivToContinuousLinearEquiv (by simp)).injective
    exact fun v w hvw => by
      obtain ⟨v, rfl⟩ := surjective_mfderiv_strip p v
      obtain ⟨w, rfl⟩ := surjective_mfderiv_strip p w
      rw [h4 hvw]
  · obtain ⟨p, hp⟩ := exists_strip_eq (s := s) ht
    obtain ⟨q, hq⟩ := exists_strip_eq (s := s') ht'
    rw [← hp, ← hq, hβp, hβp] at h
    obtain ⟨hij, h⟩ := hinj i j _ _ h
    obtain ⟨h2, k, hk⟩ := cover_eq_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hp
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hq
    exact ⟨hij, by simp only [strip, h2], k, hk⟩
  · obtain ⟨p, hp⟩ := exists_strip_eq (s := s) ht
    rw [← hp, hβp]
    exact hint i _

/-- **Framed links are disjoint unions of annuli.**  A subset of a Hausdorff manifold is a framed
link exactly when it is the union of finitely many disjoint closed annuli, smoothly embedded in
the interior. -/
theorem exists_framedLink_coe_eq_iff [FiniteDimensional ℝ E] [IsManifold J ∞ M] [T2Space M]
    {S : Set M} :
    (∃ L : Skein.FramedLink J M, (L : Set M) = S) ↔
      ∃ (n : ℕ) (g : Fin n → Circle × unitInterval → M), IsAnnulusFamily J g ∧
        S = ⋃ i, range (g i) := by
  have key : ∀ {n : ℕ} {b : Fin n → ℝ × ℝ → M} {g : Fin n → Circle × unitInterval → M},
      (∀ i p, b i (strip p) = g i (cover p)) → Skein.bandSet b = ⋃ i, range (g i) := by
    intro n b g h
    ext x
    simp only [Skein.bandSet, mem_ofPred_eq, mem_iUnion, mem_range]
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      obtain ⟨p, hp⟩ := exists_strip_eq (s := s) ht
      exact ⟨i, cover p, by rw [← h, hp]⟩
    · rintro ⟨i, y, rfl⟩
      obtain ⟨p, rfl⟩ := cover_surjective y
      exact ⟨i, _, _, abs_strip_snd_le p, h i p⟩
  constructor
  · rintro ⟨L, rfl⟩
    obtain ⟨n, b, hb, hL⟩ := L.exists_bands
    obtain ⟨g, hg, hgb⟩ := exists_isAnnulusFamily hb
    exact ⟨n, g, hg, hL.trans (key fun i p => (hgb i p).symm)⟩
  · rintro ⟨n, g, hg, rfl⟩
    obtain ⟨b, hb, hbg⟩ := exists_isBandFamily hg
    exact ⟨⟨_, n, b, hb, rfl⟩, key hbg⟩

end Checks.SkeinLinks
