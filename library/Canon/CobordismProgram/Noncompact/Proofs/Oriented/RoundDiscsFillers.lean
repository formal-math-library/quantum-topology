import Canon.Bridge.Proofs.HigherBord.Smoothing.Hyperplanes
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.PairNormalise
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.RoundDiscsOrbits
import Canon.Lemmas.HigherCat.CoherentExhaust

/-!
# The untilted round discs are the orbits of framed points

A simplex of framed points whose vectors are orthonormal, with smooth planes, on some faces is
placed on a disc without tilt after changing the vectors off these faces.  So placing the discs
lifts against boundaries after forgetting the vectors, and is a weak equivalence.

## Main results

* `CobordismProgram.Oriented.exists_smooth_pair`: smooth planes over continuous pairs.
* `CobordismProgram.Oriented.rlp_monomorphisms_untiltedOrbits_orbitFst`
* `CobordismProgram.Oriented.isWeakEquivalence_untiltedOrbits`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Bundle
open Canon Canon.Bordism HigherCat HigherBord CobordismLow
open scoped ContDiff

noncomputable section

namespace CobordismProgram.Oriented

attribute [local instance] rotFrameModObj framedModObj

section Planes

variable {N l : ℕ}

/-- Independence in the first coordinates is independence in `ℝ^∞`. -/
theorem linearIndependent_extendPair_iff {u : Fin 2 → Fin N → ℝ} :
    LinearIndependent ℝ (extendPair u) ↔ LinearIndependent ℝ u := by
  simp only [Fintype.linearIndependent_iff]
  refine forall_congr' fun c ↦ imp_congr_left ⟨fun h ↦ funext fun r ↦ ?_, fun h ↦ funext fun r ↦ ?_⟩
  · simpa [extendPair, extendZero] using congrFun h r.1
  · by_cases hr : r < N
    · simpa [extendPair, extendZero, hr] using congrFun h ⟨r, hr⟩
    · simp [extendPair, extendZero, hr]

/-- An orthonormal pair is independent. -/
theorem IsPair.linearIndependent {u : Fin 2 → Fin N → ℝ} (hu : IsPair u) :
    LinearIndependent ℝ u := by
  refine Fintype.linearIndependent_iff.2 fun c hc i ↦ ?_
  have h := hu.sum_combination c (Pi.single i 1)
  rw [← Fin.sum_univ_two (f := fun j ↦ c j • u j), hc] at h
  rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;> simpa using h.symm

/-- The columns of an orthonormal pair in the plane are orthonormal. -/
theorem IsPair.isPair_transpose {m : Fin 2 → Fin 2 → ℝ} (hm : IsPair m) :
    IsPair fun i k ↦ m k i := fun i j ↦ by
  have := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' _ _).1 hm.mem_orthogonalGroup) i) j
  exact this.trans Matrix.one_apply

/-- An orthonormal pair read in an orthonormal pair is orthonormal. -/
theorem IsPair.isPair_combination {u : Fin 2 → Fin N → ℝ} (hu : IsPair u)
    {m : Fin 2 → Fin 2 → ℝ} (hm : IsPair m) :
    IsPair fun j ↦ m j 0 • u 0 + m j 1 • u 1 := fun i j ↦
  (hu.sum_combination_eq (fun _ ↦ rfl) i j).trans (hm i j)

/-- Orthonormal pairs related by an orthogonal matrix have the same plane. -/
theorem IsPair.sum_mul_combination {m : Fin 2 → Fin 2 → ℝ} (hm : IsPair m)
    (u : Fin 2 → Fin N → ℝ) (r r' : Fin N) :
    ∑ j, (m j 0 • u 0 + m j 1 • u 1) r * (m j 0 • u 0 + m j 1 • u 1) r' =
      ∑ j, u j r * u j r' := by
  have h00 := hm.isPair_transpose 0 0
  have h01 := hm.isPair_transpose 0 1
  have h11 := hm.isPair_transpose 1 1
  simp [Fin.sum_univ_two] at h00 h01 h11 ⊢
  linear_combination (u 0 r * u 0 r') * h00 + (u 0 r * u 1 r' + u 1 r * u 0 r') * h01 +
    (u 1 r * u 1 r') * h11

/-- The orthonormal pair of a continuous family of independent pairs is continuous. -/
theorem continuous_orthPair_comp {A : Type*} [TopologicalSpace A] {f : A → Fin 2 → Fin N → ℝ}
    (hf : Continuous f) (h : ∀ a, 0 < ∑ r, f a 0 r * f a 0 r ∧ 0 < gramDet (f a)) :
    Continuous fun a ↦ orthPair (f a) :=
  continuous_iff_continuousAt.2 fun a ↦ ContinuousAt.comp (g := orthPair)
    (contDiffAt_orthPair (h a).1 (h a).2).continuousAt hf.continuousAt

/-- **Smooth planes over continuous pairs**: independent pairs which are orthonormal with smooth
planes on some faces agree there with orthonormal pairs with smooth planes everywhere. -/
theorem exists_smooth_pair (F : Finset (Fin (l + 1)))
    (W : C(ExtSimplex l, Fin 2 → Fin N → ℝ)) (hW : ∀ s, LinearIndependent ℝ (W s))
    (hpair : ∀ j ∈ F, ∀ s, s.1 j = 0 → IsPair (W s))
    (hsmooth : ∀ j ∈ F, ∀ γ : (Fin l → ℝ) → ExtSimplex l, ContDiff ℝ ∞ (fun v ↦ (γ v).1) →
      (∀ v, (γ v).1 j = 0) →
      ContDiff ℝ ∞ fun v ↦ fun r r' : Fin N ↦ ∑ i, W (γ v) i r * W (γ v) i r') :
    ∃ V : C(ExtSimplex l, Fin 2 → Fin N → ℝ), (∀ s, IsPair (V s)) ∧
      ExtSimplex.IsSmooth (fun s ↦ fun r r' : Fin N ↦ ∑ i, V s i r * V s i r') ∧
      ∀ j ∈ F, ∀ s, s.1 j = 0 → V s = W s := by
  set U : ExtSimplex l → Fin 2 → Fin N → ℝ := fun s ↦ orthPair (W s)
  have hU : ∀ s, IsPair (U s) := fun s ↦
    isPair_orthPair (pos_of_linearIndependent (hW s)).1 (pos_of_linearIndependent (hW s)).2
  have hUc : Continuous U :=
    continuous_orthPair_comp W.continuous fun s ↦ pos_of_linearIndependent (hW s)
  have hUW : ∀ j ∈ F, ∀ s, s.1 j = 0 → U s = W s := fun j hj s hs ↦
    (hpair j hj s hs).orthPair_eq
  -- a smooth pair near the orthonormal one
  let coef : ExtSimplex l × (Fin 2 → Fin N → ℝ) → Fin 2 → Fin 2 → ℝ :=
    fun x j i ↦ ∑ r, x.2 j r * U x.1 i r
  have hcoef : Continuous coef := continuous_pi fun j ↦ continuous_pi fun i ↦
    continuous_finsetSum _ fun r _ ↦ ((continuous_apply r).comp
      ((continuous_apply j).comp continuous_snd)).mul ((continuous_apply r).comp
        ((continuous_apply i).comp (hUc.comp continuous_fst)))
  let det : (Fin 2 → Fin 2 → ℝ) → ℝ := fun m ↦ m 0 0 * m 1 1 - m 0 1 * m 1 0
  have hdet : Continuous det := by fun_prop
  obtain ⟨a, ha, -, haP⟩ := exists_smooth_approximation_faces (∅ : Finset (Fin (l + 1))) hUc
    (fun j hj ↦ absurd hj (Finset.notMem_empty j))
    (P := {x | 0 < det (coef x)}) (isOpen_lt continuous_const (hdet.comp hcoef)) fun s ↦ by
      show 0 < det (coef (s, U s))
      simp [det, coef, hU s _ _]
  have hm : ∀ s, 0 < det (coef (s, a s)) := fun s ↦ by
    simpa using haP s 1 (right_mem_Icc.2 zero_le_one)
  have hac : Continuous a := by
    obtain ⟨G, hG, hGa⟩ := ha
    exact (hG.continuous.comp continuous_subtype_val).congr hGa
  set m : ExtSimplex l → Fin 2 → Fin 2 → ℝ := fun s ↦ coef (s, a s)
  have hmc : Continuous m := hcoef.comp (continuous_id.prodMk hac)
  have hmpos : ∀ s, 0 < ∑ k, m s 0 k * m s 0 k ∧ 0 < gramDet (m s) := fun s ↦ by
    refine ⟨?_, gramDet_eq_det_sq (m s) ▸ pow_pos (hm s) 2⟩
    have h := hm s
    rw [Fin.sum_univ_two]
    by_contra! h0
    have h00 : m s 0 0 = 0 := by
      nlinarith [mul_self_nonneg (m s 0 0), mul_self_nonneg (m s 0 1)]
    have h01 : m s 0 1 = 0 := by
      nlinarith [mul_self_nonneg (m s 0 0), mul_self_nonneg (m s 0 1)]
    simp [det, h00, h01, m] at h h00 h01
  -- the pair turned to it, smooth on the faces
  set R : ExtSimplex l → Fin 2 → Fin 2 → ℝ := fun s ↦ orthPair (m s)
  have hR : ∀ s, IsPair (R s) := fun s ↦ isPair_orthPair (hmpos s).1 (hmpos s).2
  have hRc : Continuous R := continuous_orthPair_comp hmc hmpos
  let turned : ExtSimplex l → Fin 2 → Fin N → ℝ :=
    fun s j ↦ R s j 0 • U s 0 + R s j 1 • U s 1
  have hturned : Continuous turned := by fun_prop
  have hTpair : ∀ s, IsPair (turned s) := fun s ↦ (hU s).isPair_combination (hR s)
  have hTF : ∀ j ∈ F, ∀ γ : (Fin l → ℝ) → ExtSimplex l, ContDiff ℝ ∞ (fun v ↦ (γ v).1) →
      (∀ v, (γ v).1 j = 0) → ContDiff ℝ ∞ (turned ∘ γ) := by
    intro j hj γ hγ hγj
    have hproj : ∀ v k, (m (γ v) k 0 • U (γ v) 0 + m (γ v) k 1 • U (γ v) 1 : Fin N → ℝ) =
        fun r' ↦ ∑ r, a (γ v) k r * ∑ i, W (γ v) i r * W (γ v) i r' := fun v k ↦ by
      rw [hUW j hj _ (hγj v)]
      funext r'
      simp [m, coef, hUW j hj _ (hγj v), Fin.sum_univ_two, Finset.sum_add_distrib,
        Finset.sum_mul, mul_add, mul_assoc]
    set b : (Fin l → ℝ) → Fin 2 → Fin N → ℝ :=
      fun v k ↦ m (γ v) k 0 • U (γ v) 0 + m (γ v) k 1 • U (γ v) 1
    have hb : ContDiff ℝ ∞ b := by
      have hP := hsmooth j hj γ hγ hγj
      have haγ := ha.contDiff_comp hγ
      simp only [b, hproj]
      exact contDiff_pi.2 fun k ↦ contDiff_pi.2 fun r' ↦ ContDiff.sum fun r _ ↦
        (contDiff_pi.1 (contDiff_pi.1 haγ k) r).mul (contDiff_pi.1 (contDiff_pi.1 hP r) r')
    have he : turned ∘ γ = fun v ↦ orthPair (b v) :=
      funext fun v ↦ funext fun k ↦ ((hU (γ v)).orthPair_combination (fun _ ↦ rfl) k).symm
    rw [he]
    refine contDiff_iff_contDiffAt.2 fun v ↦
      ContDiffAt.comp (g := orthPair) v (contDiffAt_orthPair ?_ ?_) hb.contDiffAt
    · exact ((hU (γ v)).sum_combination_eq (fun _ ↦ rfl) 0 0).symm ▸ (hmpos (γ v)).1
    · exact ((hU (γ v)).gramDet_combination (fun _ ↦ rfl)).symm ▸ (hmpos (γ v)).2
  obtain ⟨g, hg, hgF, hgP⟩ := exists_smooth_approximation_faces F hturned hTF
    (P := {x | 0 < ∑ r, x.2 0 r * x.2 0 r} ∩ {x | 0 < gramDet x.2})
    ((isOpen_lt continuous_const
        (g := fun x : ExtSimplex l × (Fin 2 → Fin N → ℝ) ↦ ∑ r, x.2 0 r * x.2 0 r)
        (by fun_prop)).inter (isOpen_lt continuous_const
      (g := fun x : ExtSimplex l × (Fin 2 → Fin N → ℝ) ↦ gramDet x.2)
      (by unfold gramDet; fun_prop))) fun s ↦ by
      show _ ∧ _
      simp [(hTpair s).gramDet_eq, hTpair s 0 0]
  have hgpos : ∀ s, 0 < ∑ r, g s 0 r * g s 0 r ∧ 0 < gramDet (g s) := fun s ↦ by
    simpa using hgP s 1 (right_mem_Icc.2 zero_le_one)
  have hgc : Continuous g := by
    obtain ⟨G, hG, hGg⟩ := hg
    exact (hG.continuous.comp continuous_subtype_val).congr hGg
  -- turned back
  let V₁ : ExtSimplex l → Fin 2 → Fin N → ℝ := fun s ↦ orthPair (g s)
  have hV₁ : ∀ s, IsPair (V₁ s) := fun s ↦ isPair_orthPair (hgpos s).1 (hgpos s).2
  have hV₁c : Continuous V₁ := continuous_orthPair_comp hgc hgpos
  let V : C(ExtSimplex l, Fin 2 → Fin N → ℝ) :=
    ⟨fun s j ↦ R s 0 j • V₁ s 0 + R s 1 j • V₁ s 1, by fun_prop⟩
  refine ⟨V, fun s ↦ (hV₁ s).isPair_combination (hR s).isPair_transpose, ?_, fun j hj s hs ↦ ?_⟩
  · have hP : (fun s ↦ fun r r' : Fin N ↦ ∑ i, V s i r * V s i r') =
        fun s ↦ fun r r' : Fin N ↦ ∑ i, V₁ s i r * V₁ s i r' := funext fun s ↦ funext fun r ↦
      funext fun r' ↦ (hR s).isPair_transpose.sum_mul_combination (V₁ s) r r'
    have hchart : ContDiff ℝ ∞ fun v ↦ V₁ ((ExtSimplex.chart l).symm v) :=
      contDiff_iff_contDiffAt.2 fun v ↦ ContDiffAt.comp (g := orthPair) v
        (contDiffAt_orthPair (hgpos _).1 (hgpos _).2)
        (hg.contDiff_comp ExtSimplex.contDiff_chart_symm).contDiffAt
    rw [hP]
    refine ⟨fun x r r' ↦ ∑ i, V₁ ((ExtSimplex.chart l).symm fun k ↦ x k.succ) i r *
      V₁ ((ExtSimplex.chart l).symm fun k ↦ x k.succ) i r', ?_, fun s ↦ ?_⟩
    · have h := hchart.comp (contDiff_pi.2 fun k : Fin l ↦ contDiff_apply ℝ ℝ k.succ)
      exact contDiff_pi.2 fun r ↦ contDiff_pi.2 fun r' ↦ ContDiff.sum fun i _ ↦
        (contDiff_pi.1 (contDiff_pi.1 h i) r).mul (contDiff_pi.1 (contDiff_pi.1 h i) r')
    · have hs : ((ExtSimplex.chart l).symm fun k ↦ s.1 k.succ) = s :=
        (ExtSimplex.chart l).symm_apply_apply s
      simp only [hs]
  · have hV₁s : V₁ s = turned s := by
      show orthPair (g s) = _
      rw [hgF j hj s hs, (hTpair s).orthPair_eq]
    have hc := fun i k ↦ (hR s).isPair_transpose i k
    funext i r
    show (R s 0 i • V₁ s 0 + R s 1 i • V₁ s 1) r = W s i r
    rw [hV₁s, ← hUW j hj s hs]
    have h0 := hc i 0
    have h1 := hc i 1
    simp [Fin.sum_univ_two] at h0 h1
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;> simp [turned] at h0 h1 ⊢ <;>
      linear_combination (U s 0 r) * h0 + (U s 1 r) * h1

end Planes

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  {Q : Type} [TopologicalSpace Q] [MulAction SO₂ Q] [ContinuousSMul SO₂ Q]
  {pr : Q → X} {φ : C(Q, OrthonormalFrameB 2 E)}
  (hφ : ∀ (g : SO₂) (q : Q), φ (g • q) = Matrix.rotationGroup.inclusion 2 g • φ q)
  (hpr : IsPrincipalBundle SO₂ pr) (hproj : ∀ q, (φ q).proj = pr q)

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] in
include hφ in
/-- The framed simplices in the orbit of a lift are lifts. -/
theorem IsFramedLift.of_orbit_eq {L : SimplexCategoryᵒᵖ}
    {p : (untiltedDiscs E : SSet.{0}).obj L} {z z' : (framedSpace Q).obj L}
    (h : IsFramedLift φ p z)
    (e : (Quot.mk _ z : (orbitSSet (extComplex SO₂) (framedSpace Q)).obj L) = Quot.mk _ z') :
    IsFramedLift φ p z' := by
  obtain ⟨g, rfl⟩ := orbitRel_of_mk_eq e
  intro s
  have hd := (h s).turn_zero (Matrix.rotationGroup.inclusion 2
    ((show C(ExtSimplex L.unop.len, SO₂) from g) s))
  rw [← hφ] at hd
  exact hd

omit [MulAction SO₂ Q] [ContinuousSMul SO₂ Q] in
/-- **Placings extend**: framed points which are orthonormal with smooth planes on some faces
place a disc without tilt after changing the vectors off these faces. -/
theorem exists_isFramedLift_extension {l : ℕ} (F : Finset (Fin (l + 1)))
    (q : (extComplex Q).obj (op ⦋l⦌)) (u : (frameParams 2).obj (op ⦋l⦌)) {N : ℕ}
    (W : C(ExtSimplex l, Fin 2 → Fin N → ℝ))
    (hWu : ∀ s, extendPair (W s) = (show C(ExtSimplex l, StableTuple 2) from u.1) s)
    (hpair : ∀ j ∈ F, ∀ s, s.1 j = 0 → IsPair (W s))
    (hsmooth : ∀ j ∈ F, ∀ γ : (Fin l → ℝ) → ExtSimplex l, ContDiff ℝ ∞ (fun v ↦ (γ v).1) →
      (∀ v, (γ v).1 j = 0) →
      ContDiff ℝ ∞ fun v ↦ fun r r' : Fin N ↦ ∑ i, W (γ v) i r * W (γ v) i r') :
    ∃ (u' : (frameParams 2).obj (op ⦋l⦌)) (p : (untiltedDiscs E : SSet.{0}).obj (op ⦋l⦌)),
      IsFramedLift φ p (q, u') ∧ ∀ j ∈ F, ∀ s, s.1 j = 0 →
        (show C(ExtSimplex l, StableTuple 2) from u'.1) s =
          (show C(ExtSimplex l, StableTuple 2) from u.1) s := by
  obtain ⟨V, hV, hP, hVW⟩ := exists_smooth_pair F W
    (fun s ↦ linearIndependent_extendPair_iff.1 ((hWu s).symm ▸ u.2.1 s)) hpair hsmooth
  obtain ⟨p, hp, hd⟩ := exists_disc (k := fun i ↦ (cellTop.2.unop i).len) hV
    (C := ContinuousMap.const _ 0) (fun s ↦ by simp) hP
    ⟨fun _ _ ↦ 0, contDiff_const, fun s ↦ by simp⟩ one_le_cellTop_len
    (φ.comp (show C(ExtSimplex l, Q) from q))
  have hc : Continuous fun s ↦ extendPair (V s) := continuous_pi fun j ↦ continuous_pi fun r ↦ by
    by_cases hr : r < N
    · simp only [extendPair, extendZero, dif_pos hr]
      exact (continuous_apply (⟨r, hr⟩ : Fin N)).comp ((continuous_apply j).comp V.continuous)
    · simpa [extendPair, extendZero, hr] using continuous_const
  refine ⟨⟨(⟨fun s ↦ extendPair (V s), hc⟩ : C(ExtSimplex l, StableTuple 2)),
      fun s ↦ linearIndependent_extendPair_iff.2 (hV s).linearIndependent, N,
      fun s j r hr ↦ dif_neg (not_lt.2 hr)⟩,
    ⟨⟨p, isNoncompactTuple_of_isRoundDiscFamily hp⟩, hp, fun s ↦ ⟨_, _, hd s⟩⟩,
    fun s ↦ hd s, fun j hj s hs ↦ ?_⟩
  show extendPair (V s) = _
  rw [hVW j hj s hs, hWu]

include hφ hpr hproj

/-- Placing the discs and forgetting the vectors lifts against boundaries. -/
theorem hasLiftingProperty_boundary_untiltedOrbits_orbitFst (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).ι
      (untiltedOrbits φ hφ hpr hproj ≫
        orbitFst (extComplex SO₂) (extComplex Q) (frameParams 2)) := by
  refine ⟨fun {f b} sq ↦ ?_⟩
  have := hasLiftingProperty_boundary_orbitFst (G := extComplex SO₂) (P := extComplex Q)
    (Y := frameParams 2) (smulApp_extSing_injective hpr) exists_frameParams_filler n
  have sq' : CommSq (f ≫ untiltedOrbits φ hφ hpr hproj)
      (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).ι (orbitFst _ _ _) b :=
    ⟨(Category.assoc _ _ _).trans sq.w⟩
  obtain ⟨⟨w, hw₁, hw₂⟩⟩ := (this.sq_hasLift sq').exists_lift
  obtain ⟨⟨q, u⟩, hqu⟩ := Quot.exists_rep (SSet.yonedaEquiv w)
  have hb : ∀ (u' : (frameParams 2).obj (op ⦋n⦌)) (p : (untiltedDiscs E : SSet.{0}).obj _),
      IsFramedLift φ p (q, u') → SSet.yonedaEquiv.symm p ≫ untiltedOrbits φ hφ hpr hproj ≫
        orbitFst _ _ _ = b := fun u' p hp ↦ by
    rw [← hw₂]
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    show (orbitFst _ _ _).app _ ((untiltedOrbits φ hφ hpr hproj).app _ p) = _
    rw [untiltedOrbits_app φ hφ hpr hproj hp, ← hqu]
    rfl
  obtain _ | l := n
  · obtain ⟨W, hW⟩ := exists_truncation (show C(ExtSimplex 0, StableTuple 2) from u.1)
      u.2.2.choose_spec
    obtain ⟨u', p, hp, -⟩ := exists_isFramedLift_extension (φ := φ) (E := E) ∅ q u W hW
      (fun j hj ↦ absurd hj (Finset.notMem_empty j)) fun j hj ↦ absurd hj (Finset.notMem_empty j)
    exact CommSq.HasLift.mk'
      { l := SSet.yonedaEquiv.symm p, fac_left := SSet.boundary.hom_ext₀, fac_right := hb u' p hp }
  let qj : ∀ j : Fin (l + 2), (extComplex Q).obj (op ⦋l⦌) :=
    fun j ↦ (extComplex Q).map (SimplexCategory.δ j).op q
  let uj : ∀ j : Fin (l + 2), (frameParams 2).obj (op ⦋l⦌) :=
    fun j ↦ (frameParams 2).map (SimplexCategory.δ j).op u
  let fj : ∀ j : Fin (l + 2), (untiltedDiscs E : SSet.{0}).obj (op ⦋l⦌) :=
    fun j ↦ SSet.yonedaEquiv (SSet.boundary.ι j ≫ f)
  have hfj : ∀ j, IsFramedLift φ (fj j) (qj j, uj j) := fun j ↦ by
    obtain ⟨z, h⟩ := exists_isFramedLift φ hpr hproj (fj j)
    refine h.of_orbit_eq hφ ?_
    rw [← untiltedOrbits_app φ hφ hpr hproj h]
    show (untiltedOrbits φ hφ hpr hproj).app _ (SSet.yonedaEquiv (SSet.boundary.ι j ≫ f)) = _
    have e : SSet.boundary.ι j ≫ f ≫ untiltedOrbits φ hφ hpr hproj = SSet.stdSimplex.δ j ≫ w :=
      (congrArg (SSet.boundary.ι j ≫ ·) hw₁.symm).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ w) (SSet.boundary.ι_ι j)))
    rw [← SSet.yonedaEquiv_comp, Category.assoc, e]
    exact (SSet.stdSimplex.yonedaEquiv_δ_comp w j).trans
      (congrArg ((orbitProd (extComplex SO₂) (extComplex Q) (frameParams 2)).δ j) hqu.symm)
  have hr := fun j ↦ exists_isSmooth_discData (fj j).1.1
  choose r hr using hr
  obtain ⟨Nu, hNu⟩ := u.2.2
  let N := max Nu (Finset.univ.sup r)
  obtain ⟨W, hW⟩ := exists_truncation (N := N) (show C(ExtSimplex (l + 1), StableTuple 2) from u.1)
    fun s j i hi ↦ hNu s j i ((le_max_left _ _).trans hi)
  have hdata : ∀ j z, IsDiscData (fj j).1.1 z
      (φ ((show C(ExtSimplex (l + 1), Q) from q) (ExtSimplex.map j.succAbove z)))
      (extendPair (W (ExtSimplex.map j.succAbove z))) 0 := fun j z ↦ by
    rw [hW]
    exact hfj j z
  obtain ⟨u', p, hp, hu'⟩ := exists_isFramedLift_extension (φ := φ) (E := E) Finset.univ q u W hW
    (fun j _ s hs ↦ by
      rw [← ExtSimplex.map_faceProj j s hs]
      exact (hdata j _).1.isPair) fun j _ γ hγ hγj ↦ by
    have hsm := (hr j N ((Finset.le_sup (Finset.mem_univ j)).trans (le_max_right _ _)) _
      (fun z ↦ W (ExtSimplex.map j.succAbove z)) (fun _ ↦ 0)
      (fun z ↦ (hdata j z).1.isPair) (hdata j)).1
    have hface : ContDiff ℝ ∞ fun v ↦ (ExtSimplex.faceProj j (γ v)).1 :=
      (ExtSimplex.pushforward (Function.invFun j.succAbove)).contDiff.comp hγ
    convert hsm.contDiff_comp hface using 1
    funext v
    simp only [Function.comp_apply, ExtSimplex.map_faceProj j _ (hγj v)]
  refine CommSq.HasLift.mk'
    { l := SSet.yonedaEquiv.symm p, fac_left := ?_, fac_right := hb u' p hp }
  refine SSet.boundary.hom_ext fun j ↦ SSet.yonedaEquiv.injective ?_
  rw [← Category.assoc, SSet.boundary.ι_ι, SSet.stdSimplex.yonedaEquiv_δ_comp,
    Equiv.apply_symm_apply]
  refine Subtype.ext (Subtype.ext (eq_of_forall_isDiscData
    ((untiltedDiscs E).map (SimplexCategory.δ j).op p.2).1 (fj j).2.1 fun z ↦ ?_))
  refine ⟨_, _, _, (hp _).spatial, ?_⟩
  exact Eq.mp (congrArg (fun v ↦ IsDiscData _ z _ v 0) ((hW _).trans
    (hu' j (Finset.mem_univ j) _ (ExtSimplex.map_succAbove_val_self j z)).symm)) (hdata j z)

/-- Placing the discs and forgetting the vectors lifts against monomorphisms. -/
theorem rlp_monomorphisms_untiltedOrbits_orbitFst :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (untiltedOrbits φ hφ hpr hproj ≫
      orbitFst (extComplex SO₂) (extComplex Q) (frameParams 2)) := by
  rw [SSet.rlp_monomorphisms]
  intro A B i hi
  obtain ⟨n⟩ := hi
  exact hasLiftingProperty_boundary_untiltedOrbits_orbitFst hφ hpr hproj n

/-- **Placing is a weak equivalence** from the discs without tilt to the orbits of framed
points. -/
theorem isWeakEquivalence_untiltedOrbits :
    HigherCat.IsWeakEquivalence (untiltedOrbits φ hφ hpr hproj) :=
  (isWeakEquivalence_of_rlp_monomorphisms (rlp_monomorphisms_orbitFst
      (smulApp_extSing_injective hpr) exists_frameParams_filler)).of_comp_right
    (isWeakEquivalence_of_rlp_monomorphisms
      (rlp_monomorphisms_untiltedOrbits_orbitFst hφ hpr hproj))

end CobordismProgram.Oriented

end
