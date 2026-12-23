/-
Products of surfaces with an interval as bands.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.BandFamilies
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.ProductStructure

/-!
# Products as bands

A moving embedded surface times the last interval, with maps to the fibres that have positive
frames at every time and height, is a band: the line is run affinely over the interval and the
vertical unit vector is scaled by the positive length of the interval.

## Main results

* `FusionFieldTheory.exists_isBand_productGraph`: **the product as a band.**
* `FusionFieldTheory.between_of_productGraph`: the product of an edge between the intervals is
  between them.
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

variable {X Q : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  {φ : Q → OrthonormalFrameB 3 E}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : Manifold.Orientation (𝓡 2) S} {r l : ℕ}
  {H : (Fin l → ℝ) → S → (Fin r → ℝ) × (Fin 2 → ℝ)}

/-- A framing is a band frame at every point. -/
theorem IsFraming.isBandFrame {e : S → (Fin r → ℝ) × (Fin 2 → ℝ)} {g : S → X}
    {A : ∀ x, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g x)} (h : IsFraming φ o e g A) (x : S) :
    IsBandFrame φ o x ((A x).comp
      ((mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x).toLinearMap.prodMap
        LinearMap.id)) := by
  intro b hb
  obtain ⟨y, hy⟩ := h.2.2 x b hb
  refine ⟨y, fun i => Eq.trans (congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (g x))
    (congrArg (A x) ?_)) (hy i)⟩
  fin_cases i
  · rfl
  · rfl
  · exact Prod.ext (map_zero (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x)) rfl

variable [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]

omit [IsManifold (𝓡 2) ∞ S] in
/-- The product of an edge between the intervals is between them at every time. -/
theorem between_of_productGraph
    {σ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋l⦌} (hσ : IsBetween σ)
    {g : (Fin l → ℝ) × S × ℝ → X} {A : ∀ q, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g q)}
    (hG : σ.1.2 0 = productGraph H σ.1.1 g A) (t : Fin l → ℝ) (x : S) {i : Fin 3}
    (hi : (i : ℕ) < 2) :
    (σ.1.1 i).b 0 (timePoint t) < (withHeight r (H t x, 0)).2 i ∧
      (withHeight r (H t x, 0)).2 i < (σ.1.1 i).a (Fin.last _) (timePoint t) := by
  have hab : (σ.1.1 2).a 0 (timePoint t) < (σ.1.1 2).b (Fin.last _) (timePoint t) :=
    ((σ.1.1 2).lt 0 _).trans_le ((σ.1.1 2).b_mono _ _ (Fin.le_last _) _)
  obtain ⟨h, h0, h1⟩ := exists_between hab
  have hz := hσ (productPoint H (t, x, h)).toInf
    ⟨_, hG.ge ⟨(t, x, h), ⟨h0, h1⟩, 0, 0, rfl⟩, rfl⟩ i hi
  have e : (withHeight r (H t x, (0 : ℝ))).2 i = (withHeight r (H t x, h)).2 i := by
    rw [withHeight_snd, withHeight_snd]
    fin_cases i <;> first | rfl | exact absurd hi (by simp)
  rw [e]
  exact hz

variable [MulAction (Matrix.rotationGroup 3) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]

/-- **The product as a band.** See the module's doc. -/
theorem exists_isBand_productGraph
    (hH : ContMDiff (𝓘(ℝ, Fin l → ℝ).prod (𝓡 2)) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞
      (fun z : (Fin l → ℝ) × S => H z.1 z.2))
    (hinj : ∀ t, Function.Injective (H t))
    (hbdd : Bornology.IsBounded (range fun z : (Fin l → ℝ) × S => (H z.1 z.2).1))
    (I : ∀ i : Fin 3, IntSimplex (surfaceSteps i) l)
    (hbtw : ∀ t x, ∀ i : Fin 3, (i : ℕ) < 2 →
      (I i).b 0 (timePoint t) < (withHeight r (H t x, 0)).2 i ∧
        (withHeight r (H t x, 0)).2 i < (I i).a (Fin.last _) (timePoint t))
    {g : (Fin l → ℝ) × S × ℝ → X}
    {A : ∀ q, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g q)}
    (hA : Continuous fun w : ((Fin l → ℝ) × S × ℝ) × (((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (g w.1) (A w.1 w.2))
    (hfr : ∀ t c, IsFraming φ o (H t) (fun x => g (t, x, c)) fun x => A (t, x, c)) :
    ∃ (g' : (Fin l → ℝ) × (S × ℝ) → X) (A' : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g' q)),
      IsBand φ o I (fun t p => withHeight r (H t p.1, (1 - p.2) * (I 2).a 0 (timePoint t) +
        p.2 * (I 2).b (Fin.last _) (timePoint t))) g' A' ∧
      bandGraph (fun t p => withHeight r (H t p.1, (1 - p.2) * (I 2).a 0 (timePoint t) +
        p.2 * (I 2).b (Fin.last _) (timePoint t))) g' A' = productGraph H I g A := by
  let a : (Fin l → ℝ) → ℝ := fun t => (I 2).a 0 (timePoint t)
  let b : (Fin l → ℝ) → ℝ := fun t => (I 2).b (Fin.last _) (timePoint t)
  have hab : ∀ t, a t < b t := fun t =>
    ((I 2).lt 0 _).trans_le ((I 2).b_mono _ _ (Fin.le_last _) _)
  let P : (Fin l → ℝ) × (S × ℝ) → (Fin l → ℝ) × S × ℝ := fun q =>
    (q.1, q.2.1, (1 - q.2.2) * a q.1 + q.2.2 * b q.1)
  let A' : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g (P q)) := fun q => ((A (P q)).comp
    ((mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (H q.1) q.2.1).toLinearMap.prodMap
      LinearMap.id)).comp (scaleLine (b q.1 - a q.1))
  have hHt : ∀ t, ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞ (H t) := fun t =>
    (hH.comp (contMDiff_const.prodMk contMDiff_id) :)
  let J : (Fin l → ℝ) → S × ℝ → (Fin r → ℝ) × (Fin 3 → ℝ) := fun t p =>
    withHeight r (H t p.1, (1 - p.2) * a t + p.2 * b t)
  have hdJ : ∀ (q : (Fin l → ℝ) × (S × ℝ)) (w : EuclideanSpace ℝ (Fin 2) × ℝ),
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (Fin r → ℝ) × (Fin 3 → ℝ)) (J q.1) q.2 w =
        withHeight r (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (H q.1) q.2.1 w.1,
          (b q.1 - a q.1) * w.2) := by
    rintro ⟨t, x, u⟩ ⟨v, c⟩
    have hu : HasFDerivAt (fun u : ℝ => (1 - u) * a t + u * b t)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (b t - a t)) u := by
      have e : (fun u : ℝ => (1 - u) * a t + u * b t) = fun u => a t + u * (b t - a t) :=
        funext fun u => by ring
      rw [e]
      exact ((ContinuousLinearMap.id ℝ ℝ).smulRight (b t - a t)).hasFDerivAt.const_add (a t)
    have h1 := (((withHeight r).hasFDerivAt.comp _ ((hasFDerivAt_id (H t x)).prodMk
      (hasFDerivAt_const ((1 - u) * a t + u * b t) _))).hasMFDerivAt.comp x
        ((hHt t).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    have h2 := (((withHeight r).hasFDerivAt.comp _
      ((hasFDerivAt_const (H t x) u).prodMk hu)).hasMFDerivAt).mfderiv
    have hJ : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (Fin r → ℝ) × (Fin 3 → ℝ)) (J t)
        (x, u) := by
      have h : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (Fin r → ℝ) × (Fin 3 → ℝ)) ∞ (J t) :=
        (withHeight r).contMDiff.comp (((hHt t).comp contMDiff_fst).prodMk_space
          ((((contDiff_const (c := (1 : ℝ))).sub contDiff_id).mul contDiff_const |>.add
            (contDiff_id.mul contDiff_const)).comp_contMDiff contMDiff_snd))
      exact h.mdifferentiableAt (by simp)
    refine (mfderiv_prod_eq_add_apply hJ).trans ?_
    refine (congrArg₂ (fun v w : (Fin r → ℝ) × (Fin 3 → ℝ) => v + w)
      (congrArg (fun L => L v) h1) (congrArg (fun L => L c) h2)).trans ?_
    show withHeight r (_, (0 : ℝ)) + withHeight r ((0 : _ × _), c * (b t - a t)) = _
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, mul_comm]
    rfl
  have htc : Continuous (timePoint (l := l)) := contDiff_timePoint.continuous.subtype_mk _
  have hac : Continuous a := ((I 2).continuous_a 0).comp htc
  have hbc : Continuous b := ((I 2).continuous_b (Fin.last _)).comp htc
  refine ⟨fun q => g (P q), A',
    { contMDiff := ?_
      injective := fun t p p' h => ?_
      mfderiv_injective := fun t p w w' h => ?_
      isBounded := hbdd.subset (range_subset_iff.2 fun q => ⟨(q.1, q.2.1), rfl⟩)
      between := fun t p i hi => ?_
      height := fun t x u => congrFun (withHeight_snd _ _) 2
      continuous_frame := ?_
      isBandFrame := fun q => ((hfr q.1 _).isBandFrame q.2.1).scaleLine (sub_pos.2 (hab q.1)) },
    Set.ext fun z => ⟨?_, ?_⟩⟩
  · obtain ⟨Ga, hGa, hGa'⟩ := (I 2).smooth_a 0
    obtain ⟨Gb, hGb, hGb'⟩ := (I 2).smooth_b (Fin.last _)
    have ha' : ContDiff ℝ ∞ a := by
      rw [show a = Ga ∘ fun t => (timePoint t).1 from funext fun t => (hGa' (timePoint t)).symm]
      exact hGa.comp contDiff_timePoint
    have hb' : ContDiff ℝ ∞ b := by
      rw [show b = Gb ∘ fun t => (timePoint t).1 from funext fun t => (hGb' (timePoint t)).symm]
      exact hGb.comp contDiff_timePoint
    exact (withHeight r).contMDiff.comp ((hH.comp (contMDiff_fst.prodMk
      (contMDiff_fst.comp contMDiff_snd))).prodMk_space
        ((((contDiff_const (c := (1 : ℝ))).sub contDiff_snd).mul (ha'.comp contDiff_fst) |>.add
          (contDiff_snd.mul (hb'.comp contDiff_fst))).comp_contMDiff
            (contMDiff_fst.prodMk_space (contMDiff_snd.comp contMDiff_snd))))
  · have e := Prod.ext_iff.1 ((congrArg (heightSplit r) h).trans (heightSplit_withHeight _))
    rw [heightSplit_withHeight] at e
    exact Prod.ext (hinj t e.1) (mul_left_cancel₀ (sub_pos.2 (hab t)).ne'
      (by linear_combination e.2))
  · have e := (congrArg (heightSplit r) ((hdJ (t, p) w).symm.trans (h.trans (hdJ (t, p) w'))))
    rw [heightSplit_withHeight, heightSplit_withHeight] at e
    replace e := Prod.ext_iff.1 e
    refine Prod.ext ?_ (mul_left_cancel₀ (sub_pos.2 (hab t)).ne' e.2)
    refine sub_eq_zero.1 ((hfr t 0).eq_zero p.1 (w.1 - w'.1) 0 ?_).1
    exact (congrArg (fun v => A (t, p.1, 0) (v, (0 : ℝ)))
      ((map_sub (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (H t) p.1) _ _).trans
        (sub_eq_zero.2 e.1))).trans (map_zero (A (t, p.1, 0)))
  · have e : ∀ c : ℝ, (withHeight r (H t p.1, c)).2 i = (withHeight r (H t p.1, (0 : ℝ))).2 i :=
      fun c => by
        rw [withHeight_snd, withHeight_snd]
        fin_cases i <;> first | rfl | exact absurd hi (by simp)
    rw [e]
    exact hbtw t p.1 i hi
  · have hd : Continuous fun z : (Fin l → ℝ) × TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
        mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (H z.1) z.2.1.1
          (z.2.2 : EuclideanSpace ℝ (Fin 2) × ℝ).1 :=
      (continuous_mfderiv_family (hH.of_le (by exact_mod_cast le_top))).comp
        (continuous_fst.prodMk (continuous_surfaceVector.comp continuous_snd))
    have hb : Continuous fun z : (Fin l → ℝ) × TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
        z.2.1 :=
      (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 2) × ℝ)
        (TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) : S × ℝ → Type _)).comp continuous_snd
    exact hA.comp ((continuous_fst.prodMk ((continuous_fst.comp hb).prodMk
      (((continuous_const.sub (continuous_snd.comp hb)).mul (hac.comp continuous_fst)).add
        ((continuous_snd.comp hb).mul (hbc.comp continuous_fst))))).prodMk
      (hd.prodMk (((hbc.comp continuous_fst).sub (hac.comp continuous_fst)).mul
        (continuous_lineVector.comp continuous_snd))))
  · rintro ⟨q, ⟨h0, h1⟩, w, rfl⟩
    refine ⟨P q, ⟨?_, ?_⟩, w.1, (b q.1 - a q.1) * w.2,
      Prod.ext (Prod.ext rfl (congrArg (extendZeroProd r 3) (hdJ q w).symm)) rfl⟩
    · show a q.1 < (1 - q.2.2) * a q.1 + q.2.2 * b q.1
      nlinarith [hab q.1]
    · show (1 - q.2.2) * a q.1 + q.2.2 * b q.1 < b q.1
      nlinarith [hab q.1]
  · rintro ⟨⟨t, x, h⟩, ⟨h0, h1⟩, v, c, rfl⟩
    change a t < h at h0
    change h < b t at h1
    have hk : (0 : ℝ) < b t - a t := sub_pos.2 (hab t)
    let u : ℝ := (h - a t) / (b t - a t)
    let q : (Fin l → ℝ) × (S × ℝ) := (t, x, u)
    have hq : P q = (t, x, h) := Prod.ext rfl (Prod.ext rfl (by
      show (1 - u) * a t + u * b t = h
      rw [show (1 - u) * a t + u * b t = a t + u * (b t - a t) by ring, div_mul_cancel₀ _ hk.ne']
      ring))
    refine ⟨q, ⟨div_pos (sub_pos.2 h0) hk, (div_lt_one hk).2 (by linarith)⟩,
      ((v, c / (b t - a t)) : EuclideanSpace ℝ (Fin 2) × ℝ), ?_⟩
    have hc : (b t - a t) * (c / (b t - a t)) = c := mul_div_cancel₀ _ hk.ne'
    refine Eq.trans (Prod.ext (Prod.ext ?_ ?_) ?_)
      (rfl : (((productPoint H (t, x, h)).toInf, _), _) = _)
    · exact congrArg (fun p => (productPoint H p).toInf) hq
    · exact congrArg (extendZeroProd r 3) ((hdJ q (v, c / (b t - a t))).trans (by rw [hc]))
    · show TotalSpace.mk' _ (g (P q)) (A (P q) (_, (b t - a t) * (c / (b t - a t)))) = _
      rw [hc, hq]
      rfl

end FusionFieldTheory
