import Canon.CobordismSingularities.Proofs.Excision.Squeeze
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.BandedEmbeddingComp
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.SmoothAlongFst
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.StandardSequences
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Transport

/-!
# Bounded banded embeddings

An odd increasing bounded stand-in of the line, taken in every coordinate, commutes with the
projections and reflections of standard coordinates and, within its bound, with the moves of their
radial coordinates.  After it a banded embedding has bounded images, still smooth along the first
parameters, and is unchanged where its values are within the bound.

## Main definitions

* `CobordismSingularities.StrataSmoothing.saturateCoords M`: the stand-in in every coordinate.

## Main results

* `StrataCoords.IsBandedEmbedding.exists_bounded`: bounded embeddings.
-/

open Set Filter Function Canon.Bordism
open CobordismSingularities.Excision (saturate saturate_of_abs_le squeeze squeeze_neg
  abs_squeeze_lt_one deriv_squeeze_mem hasDerivAt_squeeze contDiff_saturate)
open scoped ContDiff Topology

noncomputable section

namespace CobordismSingularities.StrataSmoothing

variable {R : ℕ} {B : ℝ}

/-- The bounded stand-in in every coordinate. -/
def saturateCoords (B : ℝ) (v : Fin R → ℝ) : Fin R → ℝ :=
  fun p ↦ saturate B (v p)

/-- The stand-in is odd. -/
theorem saturate_neg (B r : ℝ) : saturate B (-r) = -saturate B r := by
  simp only [saturate, neg_div, squeeze_neg, mul_neg]

/-- The slope of the stand-in is positive. -/
theorem exists_hasDerivAt_saturate (hB : 0 < B) (r : ℝ) :
    ∃ c, 0 < c ∧ HasDerivAt (saturate B) c r :=
  ⟨_, (deriv_squeeze_mem (r / (4 * B))).1,
    (((hasDerivAt_squeeze (r / (4 * B))).comp r
      ((hasDerivAt_id r).div_const (4 * B))).const_mul (4 * B)).congr_deriv (by field_simp)⟩

/-- The stand-in is increasing. -/
theorem strictMono_saturate (hB : 0 < B) : StrictMono (saturate B) :=
  strictMono_of_deriv_pos fun r ↦ by
    obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_saturate hB r
    rwa [hd.deriv]

/-- Beyond the bound the stand-in stays beyond it. -/
theorem le_abs_saturate (hB : 0 < B) {r : ℝ} (hr : B ≤ |r|) : B ≤ |saturate B r| := by
  have h : B ≤ saturate B |r| :=
    (saturate_of_abs_le hB (abs_of_pos hB).le).symm.trans_le
      ((strictMono_saturate hB).monotone hr)
  rcases le_total 0 r with h0 | h0
  · rw [abs_of_nonneg h0] at h
    exact h.trans (le_abs_self _)
  · rw [abs_of_nonpos h0, saturate_neg] at h
    exact h.trans (neg_le_abs _)

/-- The stand-in in every coordinate is smooth. -/
theorem contDiff_saturateCoords : ContDiff ℝ ∞ (saturateCoords (R := R) B) :=
  contDiff_pi.2 fun p ↦ (contDiff_saturate B).comp (contDiff_apply ℝ ℝ p)

/-- Its derivatives are injective. -/
theorem injective_fderiv_saturateCoords (hB : 0 < B) (v : Fin R → ℝ) :
    Injective (fderiv ℝ (saturateCoords B) v) := by
  choose c hc hd using fun p ↦ exists_hasDerivAt_saturate hB (v p)
  have h : HasFDerivAt (saturateCoords B)
      (ContinuousLinearMap.pi fun p ↦ c p • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin R ↦ ℝ) p) v :=
    hasFDerivAt_pi.2 fun p ↦ (hd p).comp_hasFDerivAt v (hasFDerivAt_apply p v)
  rw [h.fderiv]
  exact fun x y hxy ↦ funext fun p ↦ mul_left_cancel₀ (hc p).ne' (congrFun hxy p)

namespace StrataCoords

variable {k : ℕ} {T : Set ℕ} (hR : k ≤ R) (hT : ∀ p ∈ T, k ≤ p)

/-- The stand-in commutes with the projections. -/
theorem proj_saturateCoords (hB : 0 < B) (j : Fin (k + 1)) (v : Fin R → ℝ) :
    (standardCoords hR T hT).proj j (saturateCoords B v) =
      saturateCoords B ((standardCoords hR T hT).proj j v) := by
  funext p
  show coordinateProjections R k T j _ p = saturate B (coordinateProjections R k T j v p)
  rw [coordinateProjections_apply, coordinateProjections_apply]
  split_ifs
  · rfl
  · exact (saturate_of_abs_le hB (by rw [abs_zero]; exact hB.le)).symm

/-- A move of a radial coordinate after the stand-in. -/
theorem saturateCoords_slide (i : Fin k) (a : ℝ) (v : Fin R → ℝ) :
    saturateCoords B ((standardCoords hR T hT).slide i a v) =
      (standardCoords hR T hT).slide i (saturate B a) (saturateCoords B v) := by
  funext p
  simp only [slide, standardCoords_radial]
  rcases eq_or_ne p (radialIndex hR i) with rfl | hp
  · simp [standardCoords, saturateCoords]
  · simp [standardCoords, saturateCoords, hp]

/-- The stand-in commutes with the reflections. -/
theorem saturateCoords_flip (i : Fin k) (v : Fin R → ℝ) :
    saturateCoords B ((standardCoords hR T hT).flip i v) =
      (standardCoords hR T hT).flip i (saturateCoords B v) := by
  funext p
  simp only [flip_apply, standardCoords_radial]
  rcases eq_or_ne p (radialIndex hR i) with rfl | hp
  · simp [standardCoords, saturateCoords, two_mul, saturate_neg]
  · simp [standardCoords, saturateCoords, hp]

end StrataCoords

variable {V₁ P : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [TopologicalSpace P]

/-- The stand-in carries families smooth along the first parameters to such families. -/
theorem IsSmoothAlongFst.image_saturateCoords (hB : 0 < B) {d : ℕ}
    {S : Set ((Fin R → ℝ) × (V₁ × P))} (hS : IsSmoothAlongFst d S) :
    IsSmoothAlongFst d ((fun q ↦ (saturateCoords B q.1, q.2)) '' S) := by
  let h : ((Fin R → ℝ) × V₁) × P → (Fin R → ℝ) × V₁ := fun q ↦ (saturateCoords B q.1.1, q.1.2)
  have hs : IsSmoothAlongFibres h univ :=
    IsSmoothAlongFibres.of_contDiff (g := fun e : (Fin R → ℝ) × V₁ ↦ (saturateCoords B e.1, e.2))
      ((contDiff_saturateCoords.comp contDiff_fst).prodMk contDiff_snd)
  have hd : ∀ q, fibreDeriv h q =
      (fderiv ℝ (saturateCoords B) q.1.1).prodMap (ContinuousLinearMap.id ℝ V₁) := fun q ↦
    (((contDiff_saturateCoords.differentiable (by simp)) q.1.1).hasFDerivAt.prodMap q.1
      (hasFDerivAt_id q.1.2)).fderiv
  have hinv : ∀ q ∈ (univ : Set (((Fin R → ℝ) × V₁) × P)),
      ∃ A : ((Fin R → ℝ) × V₁) ≃L[ℝ] ((Fin R → ℝ) × V₁),
        (A : (Fin R → ℝ) × V₁ →L[ℝ] (Fin R → ℝ) × V₁) = fibreDeriv h q := fun q _ ↦ by
    have hinj : Injective (fibreDeriv h q).toLinearMap := fun x y hxy ↦ by
      rw [hd] at hxy
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hxy :
        ((fderiv ℝ (saturateCoords B) q.1.1).prodMap (ContinuousLinearMap.id ℝ V₁)) x = _)
      exact Prod.ext (injective_fderiv_saturateCoords hB _ h₁) h₂
    exact ⟨(LinearEquiv.ofBijective _
      ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun x ↦ rfl⟩
  have hset : overSnd ((fun q ↦ (saturateCoords B q.1, q.2)) '' S) =
      (fun x ↦ (h x, x.2)) '' overSnd S := by
    ext ⟨⟨y, v⟩, p⟩
    constructor
    · rintro ⟨⟨e, v', p'⟩, hq, he⟩
      obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (he₂ : (v', p') = (v, p))
      exact ⟨((e, v'), p'), hq, Prod.ext (Prod.ext he₁ rfl) rfl⟩
    · rintro ⟨⟨⟨e, v'⟩, p'⟩, hq, he⟩
      obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
      exact ⟨(e, v', p'), hq, Prod.ext (congrArg Prod.fst he₁ :)
        (Prod.ext (congrArg Prod.snd he₁ :) he₂)⟩
  refine ⟨?_, fun q hq ↦ ?_⟩
  · rw [hset]
    rcases isEmpty_or_nonempty P with hP | hP
    · exact fun p _ ↦ isEmptyElim p.2
    obtain ⟨G, hGs, hG, hG'⟩ := hs.exists_openPartialHomeomorph_of_injOn isOpen_univ hinv
      fun x _ y _ hxy ↦ by
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj hxy
        obtain ⟨h₁, h₃⟩ := Prod.mk.inj h₁
        exact Prod.ext (Prod.ext (funext fun p ↦ (strictMono_saturate hB).injective
          (congrFun h₁ p)) h₃) h₂
    rw [show (fun x ↦ (h x, x.2)) '' overSnd S = G '' overSnd S from
      image_congr fun x _ ↦ (hG x).symm]
    refine hS.submanifold.image_openPartialHomeomorph G (by simp [hGs]) (fun x _ ↦ by rw [hG])
      ?_ hG'
    exact (hs.mono (subset_univ _)).congr G.open_source fun x _ ↦ by rw [hG]
  · rw [hset] at hq ⊢
    obtain ⟨x, hx, rfl⟩ := hq
    refine eq_top_iff.2 fun v _ ↦ ?_
    obtain ⟨z, hz, rfl⟩ : v ∈ (StrataCoords.tangent (overSnd S) x).map
        (LinearMap.snd ℝ (Fin R → ℝ) V₁) := by
      rw [hS.submersive x hx]
      trivial
    refine ⟨_, map_tangent_le hs (S := (fun x ↦ (h x, x.2)) '' overSnd S)
      (fun q hq ↦ ⟨q, hq, rfl⟩) (mem_univ x) ⟨z, hz, rfl⟩, ?_⟩
    rw [hd]
    rfl

namespace StrataCoords

variable {k : ℕ} {T : Set ℕ}

/-- **Bounded embeddings.** An embedding into standard coordinates can be made bounded, keeping
the smoothness of its images along the first parameters and its values within a bound. -/
theorem IsBandedEmbedding.exists_bounded {M : ℕ} {T₀ : Set ℕ} {hM : k ≤ M}
    {hT₀ : ∀ p ∈ T₀, k ≤ p} {hR : k ≤ R} {hT : ∀ p ∈ T, k ≤ p}
    {S : Fin (k + 1) → Set ((Fin M → ℝ) × (V₁ × P))} {D : Set (V₁ × P)} {w : V₁ × P → ℝ}
    {ι : Fin (k + 1) → (Fin M → ℝ) × (V₁ × P) → (Fin R → ℝ)} {d : Fin (k + 1) → ℕ}
    (hι : (standardCoords hM T₀ hT₀).IsBandedEmbedding (standardCoords hR T hT) S D w ι)
    (hD : IsOpen D) (hdom : ∀ j, ∀ q ∈ S j, q.2 ∈ D)
    (hsm : ∀ j, IsSmoothAlongFst (d j) (embImage ι S j))
    (R₀ : ℝ) :
    ∃ (w' : V₁ × P → ℝ) (ι' : Fin (k + 1) → (Fin M → ℝ) × (V₁ × P) → (Fin R → ℝ)),
      (standardCoords hM T₀ hT₀).IsBandedEmbedding (standardCoords hR T hT) S D w' ι' ∧
      (∀ s ∈ D, w' s ≤ w s) ∧ (∀ j, IsSmoothAlongFst (d j) (embImage ι' S j)) ∧
      (∀ j, Bornology.IsBounded (Prod.fst '' embImage ι' S j)) ∧
      ∀ j q, ‖ι j q‖ ≤ R₀ → ι' j q = ι j q := by
  set B := max R₀ 1
  have hB : 0 < B := one_pos.trans_le (le_max_right _ _)
  have hkeep : ∀ {a : ℝ}, |a| ≤ B → saturate B a = a := fun ha ↦ saturate_of_abs_le hB ha
  refine ⟨fun s ↦ min (w s) 1, fun j q ↦ saturateCoords B (ι j q), ?_, fun s _ ↦ min_le_left _ _,
    fun j ↦ ?_, fun j ↦ ?_, fun j q hq ↦ funext fun p ↦ hkeep ?_⟩
  · refine ⟨hι.continuous_width.inf continuousOn_const,
      fun s hs ↦ lt_min (hι.width_pos s hs) one_pos, fun j ↦ ?_,
      fun j s hs e he e' he' hee ↦ hι.injOn j s hs he he'
        (funext fun p ↦ (strictMono_saturate hB).injective (congrFun hee p)),
      fun j q hq ↦ ?_, fun j q hq ↦ ?_, fun i j hij q hq ↦ ?_, fun i j hij q hq hpos ↦ ?_,
      fun i j hij q hq hge ↦ ?_, fun i j hij q hq hlt a ha ↦ ?_, fun i j hij q hq hlt ↦ ?_⟩
    · exact IsSmoothAlongFibres.comp_contDiff contDiff_saturateCoords (hι.smooth j)
        (hD.preimage continuous_snd)
    · intro v hv v' hv' hvv
      have hd : fibreDeriv (fun q ↦ saturateCoords B (ι j q)) q =
          (fderiv ℝ (saturateCoords B) (ι j q)).comp (fibreDeriv (ι j) q) :=
        (HasFDerivAt.comp (g := saturateCoords B) (f := fun e ↦ ι j (e, q.2)) q.1
          ((contDiff_saturateCoords.differentiable (by simp)) (ι j q)).hasFDerivAt
          ((hι.smooth j).hasFDerivAt (hdom j q hq))).fderiv
      rw [hd] at hvv
      exact hι.immersive j q hq hv hv' (injective_fderiv_saturateCoords hB _ hvv)
    · rw [proj_saturateCoords hR hT hB, hι.support j q hq]
    · rw [hι.flip i j hij q hq, saturateCoords_flip]
    · have h := hι.sign i j hij q hq hpos
      rw [standardCoords_radial] at h ⊢
      exact (hkeep (by rw [abs_zero]; exact hB.le)).symm.trans_le
        ((strictMono_saturate hB).monotone h)
    · have hr : min (w q.2) 1 ≤ |(standardCoords hR T hT).radial i (ι j q)| := by
        rcases lt_or_ge |(standardCoords hM T₀ hT₀).radial i q.1| (w q.2) with h | h
        · rwa [hι.radial_eq i j hij hq h]
        · exact (min_le_left _ _).trans (hι.outside i j hij q hq h)
      rw [standardCoords_radial] at hr ⊢
      rcases le_total |ι j q (radialIndex hR i)| B with h | h
      · exact hr.trans_eq (congrArg abs (hkeep h)).symm
      · exact ((min_le_right _ _).trans (le_max_right _ _)).trans (le_abs_saturate hB h)
    · rw [hι.slide i j hij q hq (hlt.trans_le (min_le_left _ _)) a
        (ha.trans_le (min_le_left _ _)), saturateCoords_slide,
        hkeep (ha.le.trans ((min_le_right _ _).trans (le_max_right _ _)))]
    · rw [hι.proj i j hij q hq (hlt.trans_le (min_le_left _ _)), proj_saturateCoords hR hT hB]
  · have h : embImage (fun j q ↦ saturateCoords B (ι j q)) S j =
        (fun q ↦ (saturateCoords B q.1, q.2)) '' embImage ι S j := by
      simp only [embImage, image_image]
    rw [h]
    exact IsSmoothAlongFst.image_saturateCoords hB (hsm j)
  · refine isBounded_iff_forall_norm_le.2 ⟨4 * B, ?_⟩
    rintro _ ⟨_, ⟨q, -, rfl⟩, rfl⟩
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p ↦ ?_
    rw [Real.norm_eq_abs]
    show |4 * B * squeeze _| ≤ _
    rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * B)]
    exact mul_le_of_le_one_right (by positivity) (abs_squeeze_lt_one _).le
  · exact ((norm_le_pi_norm _ p).trans hq).trans (le_max_left _ _)

end StrataCoords

end CobordismSingularities.StrataSmoothing
