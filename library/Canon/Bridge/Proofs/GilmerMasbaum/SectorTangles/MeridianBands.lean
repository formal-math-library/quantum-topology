/-
Bands round the tubes of the windows, along their meridians.
-/
import Canon.Bordism.Extended
import Canon.Bridge.Proofs.GilmerMasbaum.RunningField
import Canon.Bridge.Proofs.Bordism.CopyOrientation
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.RelationPreimage
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.BoxMoves
import Canon.Other.Proofs.Lemmas.Skein.Encircling.ColourStack
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalChart

/-!
# Bands along meridians

Round each window the circles of radius three quarters at given levels carry thin bands in the
round cylinder through them, so along the axis, and the radial vectors make a field along these
bands.  The framed middle lines are the meridians, framed outwards.

## Main results

* `GilmerMasbaum.exists_axialBands`: the bands in coordinates of a manifold.
* `GilmerMasbaum.exists_meridianBands`: the bands round the tubes of the windows of a cylinder.
-/

noncomputable section

open Set Function Filter Module Bundle
open Canon.BHMVPlanar (slabMap)
open Canon.Skein (IsPositiveEmbedding)
open Canon.Skein.LineKink (Space framed)
open Canon.Skein.Encircling (meridianAt circlePt polarPt graphPt)
open Canon.Skein.BoxAlgebra (IsFieldAlong coreSet)
open scoped Manifold ContDiff Topology
open BordismB

namespace GilmerMasbaum

/-- The band of half width `η` along the axis at the circle of radius three quarters at the level
`t`. -/
def axialPt (t η : ℝ) (p : ℝ × ℝ) : Space :=
  graphPt (polarPt (3 / 4) (2 * Real.pi * p.1)) (t + η * p.2)

/-- The radial vector of a point off the axis. -/
def radialVec (q : Space) : Space := (4 / 3 : ℝ) • !₂[q 0, 0, q 2]

/-- The axial band is smooth. -/
theorem contDiff_axialPt (t η : ℝ) : ContDiff ℝ ∞ (axialPt t η) := by
  have hθ : ContDiff ℝ ∞ fun p : ℝ × ℝ => 2 * Real.pi * p.1 := contDiff_const.mul contDiff_fst
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  exacts [contDiff_const.mul hθ.cos, contDiff_const.add (contDiff_const.mul contDiff_snd),
    (contDiff_const.mul hθ.sin).neg]

/-- The derivative of the axial band. -/
theorem fderiv_axialPt (t η : ℝ) (p v : ℝ × ℝ) :
    fderiv ℝ (axialPt t η) p v =
      !₂[-(3 / 4 * (2 * Real.pi) * Real.sin (2 * Real.pi * p.1) * v.1), η * v.2,
        -(3 / 4 * (2 * Real.pi) * Real.cos (2 * Real.pi * p.1) * v.1)] := by
  have hl : HasDerivAt (fun u : ℝ => p + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have h := ((contDiff_axialPt t η).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hl (by simp)
  refine h.unique (Canon.Skein.LineKink.hasDerivAt_of_coords fun j => ?_)
  have h1 : HasDerivAt (fun u : ℝ => 2 * Real.pi * (p + u • v).1) (2 * Real.pi * v.1) 0 :=
    ((hasFDerivAt_fst (p := p)).comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).const_mul _
  have h2 : HasDerivAt (fun u : ℝ => t + η * (p + u • v).2) (η * v.2) 0 :=
    (((hasFDerivAt_snd (p := p)).comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).const_mul η).const_add
      t
  fin_cases j
  · exact (h1.cos.const_mul (3 / 4)).congr_deriv (by simp; ring)
  · exact h2
  · exact (h1.sin.const_mul (3 / 4)).neg.congr_deriv (by simp; ring)

/-- The radial vector along the middle of an axial band. -/
theorem radialVec_axialPt (t η u : ℝ) :
    radialVec (axialPt t η (u, 0)) = circlePt 1 (2 * Real.pi * u) := by
  ext i
  fin_cases i <;> simp [radialVec, axialPt, graphPt, polarPt, circlePt] <;> ring

/-- Velocity, width and radial vector of an axial band are independent. -/
theorem linearIndependent_axialPt {t η : ℝ} (hη : η ≠ 0) (u : ℝ) :
    LinearIndependent ℝ ![fderiv ℝ (axialPt t η) (u, 0) (1, 0),
      fderiv ℝ (axialPt t η) (u, 0) (0, 1), circlePt 1 (2 * Real.pi * u)] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have e : ∀ i : Fin 3, (∑ j, g j • (![fderiv ℝ (axialPt t η) (u, 0) (1, 0),
      fderiv ℝ (axialPt t η) (u, 0) (0, 1), circlePt 1 (2 * Real.pi * u)] : Fin 3 → Space) j) i =
      0 := fun i => by rw [hg]; rfl
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  simp [Fin.sum_univ_three, fderiv_axialPt, circlePt] at e0 e1 e2
  set S := Real.sin (2 * Real.pi * u)
  set C := Real.cos (2 * Real.pi * u)
  have h1 : g 1 = 0 := e1.resolve_right hη
  have hsc : S ^ 2 + C ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have h0 : g 0 * (3 / 4 * (2 * Real.pi)) = 0 := by
    linear_combination -S * e0 - C * e2 - g 0 * (3 / 4 * (2 * Real.pi)) * hsc
  have h2 : g 2 = 0 := by linear_combination C * e0 - S * e2 - g 2 * hsc
  intro i
  fin_cases i
  exacts [(mul_eq_zero.1 h0).resolve_right (by positivity), h1, h2]

/-- Equal points of axial bands are at equal levels and angles. -/
theorem axialPt_inj {t t' η : ℝ} {p p' : ℝ × ℝ} (h : axialPt t η p = axialPt t' η p') :
    t + η * p.2 = t' + η * p'.2 ∧ ∃ k : ℤ, p'.1 = p.1 + k := by
  refine ⟨congrArg (fun q : Space => q 1) h, ?_⟩
  obtain ⟨-, hc, hs⟩ := Canon.Skein.Encircling.polarPt_inj (by norm_num : (0 : ℝ) < 3 / 4)
    (by norm_num : (0 : ℝ) < 3 / 4)
    (Prod.ext (congrArg (fun q : Space => q 0) h) (congrArg (fun q : Space => q 2) h))
  have h1 : Real.cos (2 * Real.pi * p'.1 - 2 * Real.pi * p.1) = 1 := by
    rw [Real.cos_sub, ← hc, ← hs]
    linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * p.1)]
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 h1
  exact ⟨k, mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination -hk)⟩

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Bands along meridians.**  In disjoint coordinates of a manifold the circles of radius three
quarters at given levels carry thin bands along the axes, none where no level is given, and one
field is radial along them. -/
theorem exists_axialBands {N : ℕ} {ψ : Fin N → Space → M}
    (hψ : ∀ i, ContMDiff (𝓡 3) I ∞ (ψ i)) (hinj : ∀ i, Injective (ψ i))
    (himm : ∀ i p, Injective (mfderiv (𝓡 3) I (ψ i) p))
    (hI : ∀ i p, I.IsInteriorPoint (ψ i p))
    (hd : Pairwise fun i j => Disjoint (range (ψ i)) (range (ψ j)))
    (s : Fin N → Finset ℝ) (hs : ∀ i, ∀ t ∈ s i, |t| < 3 / 4) :
    ∃ (k : ℕ) (b : Fin k → ℝ × ℝ → M) (W : M → E),
      _root_.Skein.IsBandFamily I b ∧
      _root_.Skein.bandSet b ⊆
        ⋃ i, ⋃ (_ : (s i).Nonempty), ψ i '' {q | q 0 ^ 2 + q 2 ^ 2 = 9 / 16 ∧ |q 1| ≤ 4 / 5} ∧
      (∀ j u, IsFieldAlong I (b j) u W) ∧
      (fun x => (⟨x, W x⟩ : TangentBundle I M)) '' coreSet b =
        ⋃ i, framed I (ψ i) '' ⋃ t ∈ s i, meridianAt t := by
  classical
  -- the field
  let W : M → E := fun x => if hx : ∃ iq : Fin N × Space, ψ iq.1 iq.2 = x then
    mfderiv (𝓡 3) I (ψ hx.choose.1) hx.choose.2 (radialVec hx.choose.2) else 0
  have hW : ∀ i q, W (ψ i q) = mfderiv (𝓡 3) I (ψ i) q (radialVec q) := by
    intro i q
    have hex : ∃ iq : Fin N × Space, ψ iq.1 iq.2 = ψ i q := ⟨(i, q), rfl⟩
    refine (dif_pos hex).trans ?_
    have hi : hex.choose.1 = i := by
      by_contra hne
      exact (hd hne).notMem_of_mem_left (mem_range_self hex.choose.2) ⟨q, hex.choose_spec.symm⟩
    generalize hp : hex.choose = p at hi ⊢
    obtain ⟨i', q'⟩ := p
    obtain rfl : i' = i := hi
    have e : ψ i' q' = ψ i' q := by simpa [hp] using hex.choose_spec
    rw [hinj i' e]
  -- the width
  obtain ⟨η, ⟨hgap, hη5⟩, hη⟩ : ∃ η : ℝ, ((∀ i, ∀ t ∈ s i, ∀ t' ∈ s i, t ≠ t' →
      2 * η < |t - t'|) ∧ η < 1 / 20) ∧ 0 < η := by
    refine Eventually.exists (f := 𝓝[>] (0 : ℝ)) (Eventually.and (Eventually.and
      (eventually_all.2 fun i => (s i).eventually_all.2 fun t _ => (s i).eventually_all.2
        fun t' _ => eventually_imp_distrib_left.2 fun hne => ?_)
      (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by norm_num))))
      self_mem_nhdsWithin)
    filter_upwards [Ioo_mem_nhdsGT (half_pos (abs_pos.2 (sub_ne_zero.2 hne)))] with η hη
    linarith [hη.2]
  let e := Fintype.equivFin (Σ i, s i)
  let x : Fin (Fintype.card (Σ i, s i)) → Σ i, s i := e.symm
  let b : Fin (Fintype.card (Σ i, s i)) → ℝ × ℝ → M :=
    fun j p => ψ (x j).1 (axialPt (x j).2 η p)
  have hb : ∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b j) := fun j =>
    (hψ _).comp (contDiff_axialPt _ _).contMDiff
  have hmd : ∀ j p v, (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b j) p v : E) =
      mfderiv (𝓡 3) I (ψ (x j).1) (axialPt (x j).2 η p)
        (fderiv ℝ (axialPt (x j).2 η) p v) := fun j p v => by
    have h := mfderiv_comp p ((hψ (x j).1).mdifferentiableAt (by simp))
      ((contDiff_axialPt (x j).2 η).contMDiff.mdifferentiableAt (n := ∞) (by simp))
    rw [mfderiv_eq_fderiv] at h
    exact congrArg (fun A : ℝ × ℝ →L[ℝ] E => A v) h
  have hlevel : ∀ j, ∀ w, |w| ≤ 1 → |((x j).2 : ℝ) + η * w| ≤ 4 / 5 := fun j w hw => by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hη]
    linarith [hs _ _ (x j).2.2, mul_le_of_le_one_right hη.le hw]
  have hcore : ∀ j u, (⟨b j (u, 0), W (b j (u, 0))⟩ : TangentBundle I M) =
      framed I (ψ (x j).1) (axialPt (x j).2 η (u, 0), circlePt 1 (2 * Real.pi * u)) := fun j u => by
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    show W (b j (u, 0)) = _
    rw [hW, radialVec_axialPt]
    rfl
  refine ⟨_, b, W, ⟨hb, fun j u w => ?_, fun j u w _ => ?_, fun j j' u w u' w' hw hw' heq => ?_,
    fun j u w _ => hI _ _⟩, ?_, fun j u => ⟨hb j _, ?_, ?_⟩, ?_⟩
  · simp [b, axialPt, mul_add, Canon.Skein.Encircling.polarPt_add_two_pi]
  · rw [injective_iff_map_eq_zero]
    intro (v : ℝ × ℝ) hv
    have h0 : fderiv ℝ (axialPt (x j).2 η) (u, w) v = 0 :=
      (injective_iff_map_eq_zero _).1 (himm (x j).1 (axialPt (x j).2 η (u, w))) _
        ((hmd j (u, w) v).symm.trans hv)
    rw [fderiv_axialPt] at h0
    have e0 := congrArg (fun p : Space => p 0) h0
    have e1 := congrArg (fun p : Space => p 1) h0
    have e2 := congrArg (fun p : Space => p 2) h0
    simp [hη.ne'] at e0 e1 e2
    refine Prod.ext ?_ e1
    by_contra hne
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * u)
    simp [e0.resolve_right hne, e2.resolve_right hne] at this
  · have hi : (x j).1 = (x j').1 := by
      by_contra hne
      exact (hd hne).notMem_of_mem_left (mem_range_self _) ⟨_, heq.symm⟩
    have heq' : axialPt (x j).2 η (u, w) = axialPt (x j').2 η (u', w') :=
      hinj (x j').1 ((congrArg (fun i => ψ i (axialPt (x j).2 η (u, w))) hi).symm.trans heq)
    obtain ⟨hl, hk⟩ := axialPt_inj heq'
    have ht : ((x j).2 : ℝ) = (x j').2 := by
      by_contra hne
      have h1 := hgap _ _ (x j).2.2 _
        ((Finset.ext_iff.1 (congrArg s hi) _).2 (x j').2.2) hne
      have h2 : |((x j).2 : ℝ) - (x j').2| ≤ 2 * η := by
        rw [show ((x j).2 : ℝ) - (x j').2 = η * (w' - w) by simp at hl; linarith, abs_mul,
          abs_of_pos hη]
        nlinarith [abs_sub w' w]
      linarith
    refine ⟨e.symm.injective ?_, mul_left_cancel₀ hη.ne' (by simp at hl; linarith), hk⟩
    show x j = x j'
    generalize x j = a at hi ht
    generalize x j' = a' at hi ht
    obtain ⟨i, t, ht₁⟩ := a
    obtain ⟨i', t', ht₂⟩ := a'
    obtain rfl : i = i' := hi
    obtain rfl : t = t' := ht
    rfl
  · rintro _ ⟨j, u, w, hw, rfl⟩
    refine mem_iUnion₂.2 ⟨(x j).1, ⟨_, (x j).2.2⟩, _, ⟨?_, hlevel j w hw⟩, rfl⟩
    show (3 / 4 * Real.cos (2 * Real.pi * u)) ^ 2 + (-(3 / 4 * Real.sin (2 * Real.pi * u))) ^ 2 = _
    linear_combination (9 / 16 : ℝ) * Real.sin_sq_add_cos_sq (2 * Real.pi * u)
  · simp only [funext (hcore j)]
    refine ((Canon.Skein.LineKink.contMDiff_framed (hψ _)).comp (ContDiff.contMDiff ?_)) _
    exact ((contDiff_axialPt _ _).comp (contDiff_id.prodMk contDiff_const)).prodMk
      (contDiff_euclidean.2 fun i => by fin_cases i <;> simp [circlePt] <;> fun_prop)
  · let L : Space →L[ℝ] E := mfderiv (𝓡 3) I (ψ (x j).1) (axialPt (x j).2 η (u, 0))
    show LinearIndependent ℝ (M := E) ![Canon.Skein.BoxAlgebra.pieceVel I (b j) u,
      Canon.Skein.BoxAlgebra.pieceWidth I (b j) u, W (b j (u, 0))]
    rw [show Canon.Skein.BoxAlgebra.pieceVel I (b j) u =
        L (fderiv ℝ (axialPt (x j).2 η) (u, 0) (1, 0)) from hmd j (u, 0) (1, 0),
      show Canon.Skein.BoxAlgebra.pieceWidth I (b j) u =
        L (fderiv ℝ (axialPt (x j).2 η) (u, 0) (0, 1)) from hmd j (u, 0) (0, 1),
      show W (b j (u, 0)) = L (circlePt 1 (2 * Real.pi * u)) by
        rw [hW, radialVec_axialPt]; rfl]
    have hcomp : (![L (fderiv ℝ (axialPt (x j).2 η) (u, 0) (1, 0)),
        L (fderiv ℝ (axialPt (x j).2 η) (u, 0) (0, 1)),
        L (circlePt 1 (2 * Real.pi * u))] : Fin 3 → E) = L.toLinearMap ∘
          ![fderiv ℝ (axialPt (x j).2 η) (u, 0) (1, 0),
            fderiv ℝ (axialPt (x j).2 η) (u, 0) (0, 1), circlePt 1 (2 * Real.pi * u)] := by
      funext i
      fin_cases i <;> rfl
    rw [hcomp]
    exact (linearIndependent_axialPt (t := (x j).2) hη.ne' u).map' L.toLinearMap
      (LinearMap.ker_eq_bot.2 (himm _ _))
  · have hrange : ∀ j, (range fun u => framed I (ψ (x j).1)
        (axialPt (x j).2 η (u, 0), circlePt 1 (2 * Real.pi * u))) =
        framed I (ψ (x j).1) '' meridianAt (x j).2 := fun j => by
      rw [meridianAt, ← range_comp]
      refine Eq.trans (congrArg range (funext fun u => ?_))
        (Surjective.range_comp (f := fun u : ℝ => 2 * Real.pi * u)
          (fun t => ⟨t / (2 * Real.pi), mul_div_cancel₀ t Real.two_pi_pos.ne'⟩) _)
      simp only [comp_apply, axialPt, mul_zero, add_zero]
      rfl
    ext z
    simp only [coreSet, mem_image, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨_, ⟨j, u, rfl⟩, rfl⟩
      obtain ⟨q, hq, hqz⟩ := (hrange j).le (mem_range_self u)
      exact ⟨(x j).1, q, ⟨(x j).2, (x j).2.2, hq⟩, hqz.trans (hcore j u).symm⟩
    · rintro ⟨i, q, ⟨t, ht, hq⟩, rfl⟩
      obtain ⟨j, hj⟩ : ∃ j, x j = ⟨i, t, ht⟩ := e.symm.surjective _
      obtain ⟨u, hu⟩ := (hrange j).ge (mem_image_of_mem _ (show q ∈ meridianAt (x j).2 by
        rw [hj]; exact hq))
      refine ⟨_, ⟨j, u, rfl⟩, (hcore j u).trans (hu.trans ?_)⟩
      rw [hj]

end Manifold

variable {S : ExtendedSurface}

/-- **Bands round the tubes of the windows.**  Disjoint coordinates in the cylinder over a surface
and a map of the plane give bands round the tubes at given levels, along the tubes, with a field
along them which frames their middle lines outwards. -/
theorem exists_meridianBands {N : ℕ} {Φ : Fin N → Space → (cylinder S.surface).carrier}
    (hΦ : ∀ i, IsPositiveEmbedding (cylinder S.surface).toOther.orientation
      ((cylinder S.surface).toOtherDiffeomorph ∘ Φ i))
    (hΦd : Pairwise fun i j => Disjoint (range (Φ i)) (range (Φ j)))
    (hΦI : ∀ i p, (𝓡∂ (2 + 1)).IsInteriorPoint (Φ i p))
    {G : ℝ × ℝ → ℝ × ℝ} (hG : ContDiff ℝ ∞ G) (hGi : Injective G)
    (hGd : ∀ p, 0 < (fderiv ℝ G p (1, 0)).1 * (fderiv ℝ G p (0, 1)).2 -
      (fderiv ℝ G p (0, 1)).1 * (fderiv ℝ G p (1, 0)).2)
    (s : Fin N → Finset ℝ) (hs : ∀ i, ∀ t ∈ s i, |t| < 3 / 4) :
    ∃ (k : ℕ) (b₀ : Fin k → ℝ × ℝ → (cylinder S.surface).carrier)
      (W₀ : (cylinder S.surface).carrier → Space),
      _root_.Skein.IsBandFamily (𝓡∂ (2 + 1)) b₀ ∧
      (∀ j u t, |t| ≤ 1 → (𝓡∂ (2 + 1)).IsInteriorPoint (b₀ j (u, t))) ∧
      _root_.Skein.bandSet b₀ ⊆ ⋃ i, ⋃ (_ : (s i).Nonempty), Φ i ''
        (slabMap G '' {q | q 0 ^ 2 + q 2 ^ 2 = 9 / 16 ∧ |q 1| ≤ 4 / 5}) ∧
      (∀ j u, IsFieldAlong (𝓡∂ (2 + 1)) (b₀ j) u W₀) ∧
      (fun x => (⟨x, W₀ x⟩ : TangentBundle (𝓡∂ (2 + 1)) (cylinder S.surface).carrier)) ''
          coreSet b₀ =
        ⋃ i, framed (𝓡∂ (2 + 1)) (Φ i ∘ slabMap G) '' ⋃ t ∈ s i, meridianAt t := by
  have hS := Canon.BHMVPlanar.isPositiveEmbedding_slabMap hG hGi hGd
  have hsm : ∀ i, ContMDiff (𝓡 3) (𝓡∂ (2 + 1)) ∞ (Φ i) := fun i => by
    have := (cylinder S.surface).toOtherDiffeomorph.symm.contMDiff.comp (hΦ i).2.1
    refine this.congr fun p => ?_
    exact ((cylinder S.surface).toOtherDiffeomorph.symm_apply_apply (Φ i p)).symm
  have hpos := fun i => (hΦ i).of_comp (hsm i) (cylinder S.surface).toOtherDiffeomorph.contMDiff
    (cylinder S.surface).toOtherDiffeomorph.injective
    (cylinder S.surface).isOrientationPreserving_toOtherDiffeomorph
  obtain ⟨k, b, W, hb, hsub, hfield, hcore⟩ := exists_axialBands (I := 𝓡∂ (2 + 1))
    (ψ := fun i => Φ i ∘ slabMap G)
    (fun i => (hsm i).comp hS.2.1) (fun i => (hpos i).1.injective.comp hS.1.injective)
    (fun i p => by
      rw [mfderiv_comp p ((hsm i).mdifferentiableAt (by simp))
        (hS.2.1.mdifferentiableAt (by simp))]
      exact ((hpos i).bijective_mfderiv _).injective.comp (hS.bijective_mfderiv p).injective)
    (fun i p => hΦI i _)
    (fun i j hij => (hΦd hij).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _))
    s hs
  refine ⟨k, b, W, hb, hb.2.2.2.2, ?_, hfield, hcore⟩
  simpa only [image_comp] using hsub

end GilmerMasbaum

end
