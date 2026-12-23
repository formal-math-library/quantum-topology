/-
Skein triples come from Kauffman triples of the other part of the library.
-/
import Canon.Bridge.Proofs.Skein.InverseField
import Canon.Bridge.Proofs.Skein.ProfileIsotopy
import Canon.Bridge.Proofs.Skein.CrossingModels
import Canon.Bridge.Proofs.Skein.SameImage
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Skein.Fibred.Implant
import Canon.Lemmas.Skein.SameSideManifold
import Canon.Lemmas.Skein.SmoothingTransfer
import Canon.Other.Proofs.Lemmas.Skein.LocalModel.ChartChange

/-!
# Skein triples and Kauffman triples

The cores of a skein triple, framed by one field which is vertical in the middle of the ball and
across velocity and width of the bands everywhere, form three links which agree outside half the
ball.  Inside, the crossing and the two smoothings are moved onto the models of the other
part of the library, which gives a Kauffman triple with the classes of the skein triple, in the same order.

## Main results

* `Skein.OtherBridge.exists_agreesWith_of_bands`: the links of the field.
* `Skein.OtherBridge.exists_isKauffmanTriple_of_isSkeinTriple`: the triple.
-/

noncomputable section

open Set Function Filter
open Canon.Skein (modelBox vertical crossingModel smoothingModelA smoothingModelB AgreesWith
  IsPositiveEmbedding bend smoothingWidth)
open scoped Manifold ContDiff Topology

namespace Skein.OtherBridge

open KauffmanSphere (crossArcs zeroArcs inftyArcs axis smoothingStrip crossBox
  contDiff_smoothingStrip)

/-! ### The pictures at half the scale -/

/-- The profile of a standard smoothing at half the scale. -/
def halfProfile (a : ℝ) : ℝ := smoothAbs (2 * a) / 2

/-- The first standard smoothing has the rounded modulus as profile. -/
theorem zeroArcs_eq_profileArcs : zeroArcs = profileArcs 1 smoothAbs fun _ _ => 0 := by
  ext p
  simp [zeroArcs, profileArcs, and_comm]

/-- The second standard smoothing has the rounded modulus as profile. -/
theorem inftyArcs_eq_profileArcs : inftyArcs = profileArcs (-1) smoothAbs fun _ _ => 0 := by
  ext p
  simp only [inftyArcs, profileArcs, mem_ofPred_eq, neg_mul, one_mul, sub_neg_eq_add,
    ← sub_eq_add_neg, add_comm (p 1), and_comm (a := p 2 = 0)]
  rw [show smoothAbs (p 0 - p 1) = smoothAbs (p 1 - p 0) by rw [← smoothAbs_neg, neg_sub]]

/-- Halving the scale of a smoothing. -/
theorem two_smul_mem_profileArcs_iff {σ : ℝ} {p : EuclideanSpace ℝ (Fin 3)} :
    (2 : ℝ) • p ∈ profileArcs σ smoothAbs (fun _ _ => 0) ↔
      p ∈ profileArcs σ halfProfile fun _ _ => 0 := by
  simp only [profileArcs, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, halfProfile]
  rw [show (2 : ℝ) * p 1 - σ * (2 * p 0) = 2 * (p 1 - σ * p 0) by ring,
    show (2 : ℝ) * p 0 + σ * (2 * p 1) = 2 * (p 0 + σ * p 1) by ring, abs_mul,
    abs_of_pos (two_pos (α := ℝ))]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- The halved profile is a profile. -/
theorem isProfile_halfProfile : IsProfile halfProfile fun _ _ => 0 where
  smooth := (contDiff_smoothAbs.comp (contDiff_const.mul contDiff_id)).div_const _
  pos a := half_pos (smoothAbs_pos _)
  eq_abs a ha := by
    rw [halfProfile, smoothAbs_eq_abs (by nlinarith), abs_mul, abs_of_pos (two_pos (α := ℝ))]
    ring
  le a ha := by
    have h := smoothAbs_mul_self (2 * a)
    have := Real.smoothTransition.le_one (2 - 2 * a * (2 * a))
    rw [halfProfile]
    nlinarith [smoothAbs_pos (2 * a)]
  smooth_height := contDiff_const
  height_le _ _ := by norm_num
  height_axis _ _ _ := rfl

/-- The profile of the smoothing models is a profile. -/
theorem isProfile_smoothingWidth : IsProfile smoothingWidth fun _ _ => 0 where
  smooth := Canon.Skein.contDiff_smoothingWidth
  pos := Canon.Skein.smoothingWidth_pos
  eq_abs a ha := Canon.Skein.smoothingWidth_of_half_le_abs (by nlinarith [sq_abs a, abs_nonneg a])
  le a ha := by
    have h := Canon.Skein.sq_smoothingWidth a
    nlinarith [Canon.Skein.bend_le (a ^ 2), Canon.Skein.smoothingWidth_pos a]
  smooth_height := contDiff_const
  height_le _ _ := by norm_num
  height_axis _ _ _ := rfl

/-- The first smoothing model as arcs with a profile. -/
theorem smoothingModelA_eq_profileArcs :
    smoothingModelA = profileArcs 1 smoothingWidth fun _ _ => 0 := by
  ext p
  simp only [smoothingModelA, profileArcs, mem_ofPred_eq, one_mul, and_congr_left_iff]
  intro _
  rw [← sq_eq_sq₀ (abs_nonneg _) (Canon.Skein.smoothingWidth_pos _).le, sq_abs,
    Canon.Skein.sq_smoothingWidth]
  constructor <;> intro h
  · linear_combination (-4 : ℝ) * h
  · linear_combination (-1 / 4 : ℝ) * h

/-- The second smoothing model as arcs with a profile. -/
theorem smoothingModelB_eq_profileArcs :
    smoothingModelB = profileArcs (-1) smoothingWidth fun _ _ => 0 := by
  ext p
  simp only [smoothingModelB, profileArcs, mem_ofPred_eq, neg_mul, one_mul, sub_neg_eq_add,
    ← sub_eq_add_neg, and_congr_left_iff]
  intro _
  rw [← sq_eq_sq₀ (abs_nonneg _) (Canon.Skein.smoothingWidth_pos _).le, sq_abs,
    Canon.Skein.sq_smoothingWidth]
  constructor <;> intro h
  · linear_combination (4 : ℝ) * h
  · linear_combination (1 / 4 : ℝ) * h

/-- Away from the middle of the ball a smoothing is the crossing. -/
theorem mem_profileArcs_smoothAbs_iff {σ : ℝ} (hσ : σ * σ = 1) {p : EuclideanSpace ℝ (Fin 3)}
    (h : ∃ k, 2 ≤ |p k|) :
    p ∈ profileArcs σ smoothAbs (fun _ _ => 0) ↔ p ∈ crossArcs := by
  have far : 2 ≤ |p 0| ∨ 2 ≤ |p 1| ∨ 2 ≤ |p 2| := by
    obtain ⟨k, hk⟩ := h
    fin_cases k <;> simp_all
  have hsq : ∀ {x : ℝ}, 2 ≤ |x| → 4 ≤ x ^ 2 := fun {x} hx => by nlinarith [sq_abs x]
  constructor
  · rintro ⟨hd, hz⟩
    have hxy : p 0 * p 1 = 0 := by
      by_cases ha : 2 ≤ (p 0 + σ * p 1) * (p 0 + σ * p 1)
      · rw [smoothAbs_eq_abs ha] at hd
        have := congrArg (· ^ 2) hd
        simp only [sq_abs] at this
        rcases mul_self_eq_one_iff.1 hσ with rfl | rfl <;> linarith
      · exfalso
        have hd2 := congrArg (fun x => x * x) hd
        simp only [abs_mul_abs_self, smoothAbs_mul_self] at hd2
        have := Real.smoothTransition.le_one (2 - (p 0 + σ * p 1) * (p 0 + σ * p 1))
        rcases far with h | h | h
        · rcases mul_self_eq_one_iff.1 hσ with rfl | rfl <;>
            nlinarith [hsq h, sq_nonneg (p 0), sq_nonneg (p 1)]
        · rcases mul_self_eq_one_iff.1 hσ with rfl | rfl <;>
            nlinarith [hsq h, sq_nonneg (p 0), sq_nonneg (p 1)]
        · rw [hz, abs_zero] at h
          linarith
    have hz' : p 2 = 0 := hz
    rcases mul_eq_zero.1 hxy with h0 | h1
    · refine .inr ⟨h0, ?_⟩
      rcases far with h | h | h
      · rw [h0, abs_zero] at h; linarith
      · rw [hz', hill_of_one_le (by linarith), neg_zero]
      · rw [hz', abs_zero] at h; linarith
    · refine .inl ⟨h1, ?_⟩
      rcases far with h | h | h
      · rw [hz', hill_of_one_le (by linarith)]
      · rw [h1, abs_zero] at h; linarith
      · rw [hz', abs_zero] at h; linarith
  · rintro (⟨h1, h2⟩ | ⟨h0, h2⟩)
    · have hb : 2 ≤ |p 0| := by
        rcases far with h | h | h
        · exact h
        · rw [h1, abs_zero] at h; linarith
        · rw [h2, abs_of_nonneg (hill_nonneg _)] at h
          linarith [hill_le_one (p 0)]
      refine ⟨?_, by rw [h2, hill_of_one_le (by linarith)]⟩
      rw [h1, mul_zero, add_zero, smoothAbs_eq_abs (by nlinarith [hsq hb]), zero_sub, abs_neg,
        abs_mul]
      rcases mul_self_eq_one_iff.1 hσ with rfl | rfl <;> simp
    · have hb : 2 ≤ |p 1| := by
        rcases far with h | h | h
        · rw [h0, abs_zero] at h; linarith
        · exact h
        · rw [h2, abs_neg, abs_of_nonneg (hill_nonneg _)] at h
          linarith [hill_le_one (p 1)]
      refine ⟨?_, by rw [h2, hill_of_one_le (by linarith), neg_zero]⟩
      rw [h0, mul_zero, sub_zero, zero_add, smoothAbs_eq_abs
        (by rcases mul_self_eq_one_iff.1 hσ with rfl | rfl <;> nlinarith [hsq hb]), abs_mul]
      rcases mul_self_eq_one_iff.1 hσ with rfl | rfl <;> simp

/-- Horizontal vectors with a vertical one between them. -/
theorem linearIndependent_horizontal {u w : EuclideanSpace ℝ (Fin 3)}
    (h : LinearIndependent ℝ ![u, w]) (hu : u 2 = 0) (hw : w 2 = 0) :
    LinearIndependent ℝ ![u, (2 : ℝ) • vertical, w] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hg
  have h1 : g 1 = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hg
    simpa [vertical, hu, hw] using this
  rw [h1, zero_smul, add_zero] at hg
  obtain ⟨h0, h2⟩ := LinearIndependent.pair_iff.1 h _ _ hg
  intro i
  fin_cases i <;> assumption

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Scaling the ends of a triple keeps independence. -/
theorem linearIndependent_smul_ends {a v w : E} (h : LinearIndependent ℝ ![a, v, w]) {r r' : ℝ}
    (hr : r ≠ 0) (hr' : r' ≠ 0) : LinearIndependent ℝ ![r • a, v, r' • w] := by
  have hu := h.units_smul ![Units.mk0 r hr, 1, Units.mk0 r' hr']
  convert hu using 1
  funext k
  fin_cases k <;> simp [Units.smul_def]

/-- The differential of a band run through affinely. -/
theorem mfderiv_of_eventuallyEq_affine {g g₀ : ℝ × ℝ → M} {a w e s : ℝ}
    (hg₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g₀)
    (hg : g =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] fun q => g₀ (a + w * q.1, e * q.2)) (v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s, 0) v : E) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I g₀ (a + w * s, 0) (w * v.1, e * v.2) := by
  let A : ℝ × ℝ → ℝ × ℝ := fun q => (a + w * q.1, e * q.2)
  have hA : HasFDerivAt A ((w • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (e • ContinuousLinearMap.snd ℝ ℝ ℝ)) ((s, 0) : ℝ × ℝ) :=
    ((hasFDerivAt_fst.const_mul w).const_add a).prodMk (hasFDerivAt_snd.const_mul e)
  have hd := ((show MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I g₀ (A (s, 0)) from
    hg₀.mdifferentiableAt (by simp)).hasMFDerivAt.comp ((s, 0) : ℝ × ℝ) hA.hasMFDerivAt).mfderiv
  refine (DFunLike.congr_fun hg.mfderiv_eq v).trans ((DFunLike.congr_fun hd v).trans ?_)
  show (mfderiv 𝓘(ℝ, ℝ × ℝ) I g₀ (A (s, 0)) (w * v.1, e * v.2) : E) = _
  rw [show A (s, 0) = (a + w * s, 0) by simp [A]]

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] {o : Canon.ManifoldOrientation I M}
  {φ : EuclideanSpace ℝ (Fin 3) → M}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The vertical point of the halved chart. -/
theorem tangentMap_comp_two_smul (hφ : ContMDiff (𝓡 3) I ∞ φ) (p : EuclideanSpace ℝ (Fin 3)) :
    tangentMap (𝓡 3) I (fun r => φ ((2 : ℝ) • r)) ⟨p, vertical⟩ =
      ⟨φ ((2 : ℝ) • p), Canon.differential (𝓡 3) I φ ((2 : ℝ) • p) ((2 : ℝ) • vertical)⟩ := by
  have hd := ((hφ.mdifferentiableAt (x := (2 : ℝ) • p) (by simp)).hasMFDerivAt.comp p
    ((hasFDerivAt_id (𝕜 := ℝ) p).const_smul (2 : ℝ)).hasMFDerivAt).mfderiv
  exact Bundle.TotalSpace.ext rfl (heq_of_eq (DFunLike.congr_fun hd vertical))

variable [T2Space M]

/-- **The link of a field.**  Bands with the old cores outside the ball and with horizontal arcs
near its middle give, by the field, a link of their class which agrees outside half the ball
with the old cores. -/
theorem exists_agreesWith_of_bands [BoundarylessManifold I M] (hφ : IsPositiveEmbedding o φ)
    {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (hcore : ∀ q ∈ standardBall, (∃ i s, b i (s, 0) = φ q) ↔ q ∈ crossArcs) {V : M → E}
    (hVφ : ∀ q : EuclideanSpace ℝ (Fin 3), (∀ k, |q k| ≤ 13 / 5) →
      V (φ q) = Canon.differential (𝓡 3) I φ q ((2 : ℝ) • vertical))
    (hVs : ∀ i, ContMDiff 𝓘(ℝ) I.tangent ∞
      fun s => (⟨b i (s, 0), V (b i (s, 0))⟩ : TangentBundle I M))
    (hVli : ∀ i s, LinearIndependent ℝ
      ![coreVel (I := I) b i s, V (b i (s, 0)), coreWidth (I := I) b i s])
    {n' : ℕ} {b' : Fin n' → ℝ × ℝ → M} (hb' : IsBandFamily I b')
    {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hcores : ∀ x, (∃ i s, b' i (s, 0) = x) ↔
      ((∃ i s, b i (s, 0) = x) ∧ x ∉ φ '' standardBall) ∨ x ∈ φ '' (C ∩ standardBall))
    (hlocal : ∀ i s, (∃ (i₀ : Fin n) (a w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧
        ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), b' i q = b i₀ (a + w * q.1, e * q.2)) ∨
      ∃ (d d' : Fin 4) (θ : ℝ → ℝ) (e : ℝ), (d' = d + 1 ∨ d' = d + 3) ∧ |e| = 1 ∧
        ContDiffAt ℝ ∞ θ s ∧ deriv θ s ≠ 0 ∧
        smoothingStrip (axis d) (axis d') (θ s, 0) ∈ crossBox ∧
        ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ),
          b' i q = φ (smoothingStrip (axis d) (axis d') (θ q.1, e * q.2)))
    (hC : ∀ q ∈ standardBall, (∃ k, 2 ≤ |q k|) → (q ∈ C ↔ q ∈ crossArcs)) :
    ∃ L : Canon.FramedLink I M, linkClass L = germClass b' ∧
      AgreesWith (fun p => φ ((2 : ℝ) • p))
        {z | ∃ i s, z = ⟨b i (s, 0), V (b i (s, 0))⟩ ∧
          b i (s, 0) ∉ (fun p => φ ((2 : ℝ) • p)) '' modelBox}
        ((fun p => (2 : ℝ) • p) ⁻¹' C) L := by
  have hγ : ∀ i, ContMDiff 𝓘(ℝ) I ∞ fun t => b' i (t, 0) := fun i =>
    (hb'.1 i).comp (f := fun t : ℝ => ((t, 0) : ℝ × ℝ)) (ContDiff.contMDiff (by fun_prop))
  -- the field along the new bands
  have key : ∀ i s, ContMDiffAt 𝓘(ℝ) I.tangent ∞
        (fun t => (⟨b' i (t, 0), V (b' i (t, 0))⟩ : TangentBundle I M)) s ∧
      LinearIndependent ℝ
        ![coreVel (I := I) b' i s, V (b' i (s, 0)), coreWidth (I := I) b' i s] := by
    intro i s
    rcases hlocal i s with ⟨i₀, a, w, e, hw, he, hev⟩ | ⟨d, d', θ, e, -, -, hθ, -, hp, hev⟩
    · constructor
      · have hl : Tendsto (fun t : ℝ => ((t, 0) : ℝ × ℝ)) (𝓝 s) (𝓝 (s, 0)) :=
          (continuous_id.prodMk continuous_const).tendsto s
        refine (((hVs i₀).comp (f := fun t : ℝ => a + w * t)
          (ContDiff.contMDiff (by fun_prop))) s).congr_of_eventuallyEq ?_
        filter_upwards [hl.eventually hev] with t ht
        rw [mul_zero] at ht
        exact congrArg (fun x => (⟨x, V x⟩ : TangentBundle I M)) ht
      · have hx : b' i (s, 0) = b i₀ (a + w * s, 0) := by simpa using hev.self_of_nhds
        have hd := fun v => mfderiv_of_eventuallyEq_affine (hb.1 i₀) hev v
        have he0 : e ≠ 0 := fun h => by rw [h, abs_zero] at he; norm_num at he
        let D : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i₀) (a + w * s, 0)
        have h1 : coreVel (I := I) b' i s = w • coreVel (I := I) b i₀ (a + w * s) :=
          (hd _).trans (((congrArg D (by simp) : D _ = D (w • ((1 : ℝ), (0 : ℝ))))).trans
            (map_smul D w _))
        have h2 : coreWidth (I := I) b' i s = e • coreWidth (I := I) b i₀ (a + w * s) :=
          (hd _).trans (((congrArg D (by simp) : D _ = D (e • ((0 : ℝ), (1 : ℝ))))).trans
            (map_smul D e _))
        rw [h1, h2, hx]
        exact linearIndependent_smul_ends (hVli i₀ _) hw he0
    · set S := smoothingStrip (axis d) (axis d')
      let f : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => S (θ q.1, e * q.2)
      have hf : ContDiffAt ℝ ∞ f (s, 0) :=
        (contDiff_smoothingStrip _ _).contDiffAt.comp _
          ((hθ.comp ((s, 0) : ℝ × ℝ) contDiffAt_fst).prodMk (contDiffAt_const.mul contDiffAt_snd))
      have hfs : f (s, 0) = S (θ s, 0) := by simp [f]
      have hsmall : ∀ k, |f (s, 0) k| < 13 / 5 := fun k => by
        rw [hfs]
        linarith [hp k]
      constructor
      · have hg : ContDiffAt ℝ ∞ (fun t : ℝ => f (t, 0)) s :=
          hf.comp s (f := fun t : ℝ => ((t, 0) : ℝ × ℝ)) (contDiffAt_id.prodMk contDiffAt_const)
        have hpt : ContMDiffAt 𝓘(ℝ) (𝓡 3).tangent ∞ (fun t => (⟨f (t, 0), (2 : ℝ) • vertical⟩ :
            TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) s := by
          rw [Bundle.contMDiffAt_totalSpace]
          exact ⟨hg.contMDiffAt, by simpa using contMDiffAt_const⟩
        refine (((hφ.2.1.contMDiff_tangentMap (m := ∞) le_rfl).contMDiffAt).comp s
          hpt).congr_of_eventuallyEq ?_
        have hl : Tendsto (fun t : ℝ => ((t, 0) : ℝ × ℝ)) (𝓝 s) (𝓝 (s, 0)) :=
          (continuous_id.prodMk continuous_const).tendsto s
        have hk : ∀ᶠ t in 𝓝 s, ∀ k, |f (t, 0) k| < 13 / 5 := eventually_all.2 fun k =>
          (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousAt.comp
            hg.continuousAt).abs).eventually_lt continuousAt_const (hsmall k)
        filter_upwards [hl.eventually hev, hk] with t ht htk
        have ht' : b' i (t, 0) = φ (f (t, 0)) := ht
        rw [ht', hVφ _ fun k => (htk k).le]
        rfl
      · have hx : b' i (s, 0) = φ (f (s, 0)) := hev.self_of_nhds
        have hfd := hf.differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
        have hd := fun v => mfderiv_of_eventuallyEq_space hφ.2.1 (g := b' i) hev hfd v
        let Df : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := fderiv ℝ f (s, 0)
        have hinj : Injective Df := fun u v huv =>
          hb'.2.2.1 i s 0 (by simp) ((hd u).trans ((congrArg _ huv).trans (hd v).symm))
        have hhor : ∀ v, Df v 2 = 0 := fun v => by
          refine (fderiv_coord hfd (k := 2) (G := 0) ?_ v).trans (by simp)
          exact (hasFDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq
            (Eventually.of_forall fun q => by simp [f, S, smoothingStrip])
        have hbase : LinearIndependent ℝ ![((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))] :=
          LinearIndependent.pair_iff.2 fun x y hxy => by simpa using hxy
        have hh : LinearIndependent ℝ ![Df (1, 0), Df (0, 1)] := by
          have e : (Df.toLinearMap ∘ ![((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))] :
              Fin 2 → EuclideanSpace ℝ (Fin 3)) = ![Df (1, 0), Df (0, 1)] := by
            funext k
            fin_cases k <;> rfl
          exact e ▸ hbase.map' Df.toLinearMap (LinearMap.ker_eq_bot.2 hinj)
        let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] E :=
          Canon.differential (𝓡 3) I φ (f (s, 0))
        have h3 := (linearIndependent_horizontal hh (hhor _) (hhor _)).map' D.toLinearMap
          (LinearMap.ker_eq_bot.2 (hφ.bijective_mfderiv _).1)
        rw [show coreVel (I := I) b' i s = D (Df (1, 0)) from hd _,
          show coreWidth (I := I) b' i s = D (Df (0, 1)) from hd _,
          show V (b' i (s, 0)) = D ((2 : ℝ) • vertical) by
            rw [hx]; exact hVφ _ fun k => (hsmall k).le]
        have e : (D.toLinearMap ∘ ![Df (1, 0), (2 : ℝ) • vertical, Df (0, 1)] : Fin 3 → E) =
            ![D (Df (1, 0)), D ((2 : ℝ) • vertical), D (Df (0, 1))] := by
          funext k
          fin_cases k <;> rfl
        exact e ▸ h3
  have hband : Canon.IsFramedLinkBand
      fun i t => (⟨b' i (t, 0), V (b' i (t, 0))⟩ : TangentBundle I M) := by
    refine ⟨fun i t => (key i t).1, fun i t => ?_, fun i j s t h => ?_, fun i t => ?_⟩
    · show (⟨b' i (t + 1, 0), V (b' i (t + 1, 0))⟩ : TangentBundle I M) =
        ⟨b' i (t, 0), V (b' i (t, 0))⟩
      rw [hb'.2.1 i t 0]
    · obtain ⟨rfl, -, k, hk⟩ := hb'.2.2.2.1 i j s 0 t 0 (by simp) (by simp) h
      exact ⟨rfl, k, hk⟩
    · show LinearIndependent ℝ (M := E)
        ![(Canon.curveVelocity I (fun r => b' i (r, 0)) t : E), V (b' i (t, 0))]
      rw [← coreVel_eq_curveVelocity i (hb'.1 i) t]
      have := (key i t).2.comp ![0, 1] (by decide)
      convert this using 1
      funext k
      fin_cases k <;> rfl
  let L : Canon.FramedLink I M := ⟨n', _, hband⟩
  refine ⟨L, linkClass_eq_germClass_of_image_transverse
    (fun _ _ => BoundarylessManifold.isInteriorPoint) hb'.isBandGerm ?_ ?_, ?_⟩
  · ext x
    rw [Canon.FramedLink.mem_image]
    rfl
  · intro i s j t hst
    show LinearIndependent ℝ
      ![coreVel (I := I) b' i s, V (L.band j t).proj, coreWidth (I := I) b' i s]
    rw [← hst]
    exact (key i s).2
  · have hbox : ∀ {p}, p ∈ modelBox → ∀ k, |((2 : ℝ) • p) k| < 2 := fun {p} hp k => by
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (two_pos (α := ℝ))]
      linarith [hp k]
    have hout : ∀ {q : EuclideanSpace ℝ (Fin 3)},
        φ q ∉ (fun p => φ ((2 : ℝ) • p)) '' modelBox → ∃ k, 2 ≤ |q k| := fun {q} hq => by
      by_contra hn
      push Not at hn
      refine hq ⟨(1 / 2 : ℝ) • q, fun k => ?_, by simp [smul_smul]⟩
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (one_half_pos (α := ℝ))]
      linarith [hn k]
    refine ⟨?_, ?_⟩
    · rw [disjoint_left]
      rintro _ ⟨_, ⟨i, s, rfl, hx⟩, rfl⟩ hx'
      exact hx hx'
    ext z
    simp only [Canon.FramedLink.support, mem_iUnion, mem_range, mem_union, mem_ofPred_eq,
      Canon.Skein.localPiece, mem_image]
    constructor
    · rintro ⟨i, t, rfl⟩
      show _ ∨ ∃ p, _ ∧ tangentMap (𝓡 3) I _ _ = ⟨b' i (t, 0), V (b' i (t, 0))⟩
      rcases (hcores _).1 ⟨i, t, rfl⟩ with ⟨⟨i₀, s₀, hs⟩, hx⟩ | ⟨q, ⟨hqC, hqb⟩, hq⟩
      · refine .inl ⟨i₀, s₀, (congrArg (fun x => (⟨x, V x⟩ : TangentBundle I M)) hs).symm, ?_⟩
        rw [hs]
        rintro ⟨p, hp, hpe⟩
        exact hx ⟨_, fun k => ((hbox hp k).trans (by norm_num)).le, hpe⟩
      · by_cases hin : φ q ∈ (fun p => φ ((2 : ℝ) • p)) '' modelBox
        · obtain ⟨p, hp, hpq⟩ := hin
          obtain rfl := hφ.1.injective hpq
          refine .inr ⟨p, ⟨hqC, hp⟩, ?_⟩
          rw [tangentMap_comp_two_smul hφ.2.1, ← hq,
            hVφ _ fun k => ((hbox hp k).trans (by norm_num)).le]
        · obtain ⟨i₀, s₀, hs⟩ := (hcore q hqb).2 ((hC q hqb (hout hin)).1 hqC)
          refine .inl ⟨i₀, s₀,
            congrArg (fun x => (⟨x, V x⟩ : TangentBundle I M)) (hq.symm.trans hs.symm), ?_⟩
          rw [hs]
          simpa using hin
    · rintro (⟨i₀, s₀, rfl, hx⟩ | ⟨p, ⟨hpC, hp⟩, rfl⟩)
      · obtain ⟨i, t, ht⟩ : ∃ i t, b' i (t, 0) = b i₀ (s₀, 0) := by
          refine (hcores _).2 ?_
          by_cases hball : b i₀ (s₀, 0) ∈ φ '' standardBall
          · obtain ⟨q, hq, hqe⟩ := hball
            exact .inr ⟨q, ⟨(hC q hq (hout (by rw [hqe]; simpa using hx))).2
              ((hcore q hq).1 ⟨i₀, s₀, hqe.symm⟩), hq⟩, hqe⟩
          · exact .inl ⟨⟨i₀, s₀, rfl⟩, hball⟩
        exact ⟨i, t, by show (⟨_, _⟩ : TangentBundle I M) = _; rw [ht]⟩
      · obtain ⟨i, t, ht⟩ : ∃ i t, b' i (t, 0) = φ ((2 : ℝ) • p) :=
          (hcores _).2 (.inr ⟨_, ⟨hpC, fun k => ((hbox hp k).trans (by norm_num)).le⟩, rfl⟩)
        refine ⟨i, t, ?_⟩
        show (⟨b' i (t, 0), V (b' i (t, 0))⟩ : TangentBundle I M) = _
        rw [tangentMap_comp_two_smul hφ.2.1, ht,
          hVφ _ fun k => ((hbox hp k).trans (by norm_num)).le]

/-- **Levelling a crossing.** -/
theorem exists_isIsotopic_crossingModel {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψ : IsPositiveEmbedding o ψ) {L : Canon.FramedLink I M} {K : Set (TangentBundle I M)}
    (h : AgreesWith ψ K ((fun p => (2 : ℝ) • p) ⁻¹' crossArcs) L) :
    ∃ L' : Canon.FramedLink I M, AgreesWith ψ K crossingModel L' ∧ L.IsIsotopic L' := by
  set S := (fun p : EuclideanSpace ℝ (Fin 3) => (2 : ℝ) • p) ⁻¹' crossArcs
  set st := Real.smoothTransition
  let wgt : EuclideanSpace ℝ (Fin 3) → ℝ := fun q => st (16 * (q 0 ^ 2 - q 1 ^ 2) + 4 * q 2)
  let δ : EuclideanSpace ℝ (Fin 3) → ℝ := fun q =>
    wgt q * (bend (q 0 ^ 2) - hill (2 * q 0) / 2) + (1 - wgt q) * (hill (2 * q 1) / 2)
  let G : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun u q =>
    !₂[q 0, q 1, q 2 + st u * δ q]
  have hover : ∀ q : EuclideanSpace ℝ (Fin 3), q 1 = 0 → q 2 = hill (2 * q 0) / 2 →
      δ q = bend (q 0 ^ 2) - hill (2 * q 0) / 2 := by
    intro q h1 h2
    have h1' : wgt q = 1 := by
      refine Real.smoothTransition.one_of_one_le ?_
      rw [h1, h2]
      by_cases hx : (1 / 16 : ℝ) ≤ q 0 ^ 2
      · nlinarith [hill_nonneg (2 * q 0)]
      · have : 1 / 2 ≤ hill (2 * q 0) := half_le_smoothTransition (by nlinarith)
        nlinarith [sq_nonneg (q 0)]
    simp [δ, h1']
  have hunder : ∀ q : EuclideanSpace ℝ (Fin 3), q 0 = 0 → q 2 = -(hill (2 * q 1) / 2) →
      δ q = hill (2 * q 1) / 2 := by
    intro q h0 h2
    have h1' : wgt q = 0 := by
      refine Real.smoothTransition.zero_of_nonpos ?_
      rw [h0, h2]
      nlinarith [sq_nonneg (q 1), hill_nonneg (2 * q 1)]
    simp [δ, h1']
  have hS : ∀ q, q ∈ S → (q 1 = 0 ∧ q 2 = hill (2 * q 0) / 2) ∨
      (q 0 = 0 ∧ q 2 = -(hill (2 * q 1) / 2)) := by
    intro q hq
    rcases hq with ⟨h1, h2⟩ | ⟨h0, h2⟩ <;> simp only [PiLp.smul_apply, smul_eq_mul] at *
    · exact .inl ⟨by linarith, by linarith⟩
    · exact .inr ⟨by linarith, by linarith⟩
  have hG2 : ∀ u q, G u q 0 = q 0 ∧ G u q 1 = q 1 ∧ G u q 2 = q 2 + st u * δ q := fun u q => by
    simp [G]
  let C : Set (EuclideanSpace ℝ (Fin 3)) := {q | ∀ i, |q i| ≤ 7 / 8}
  have hC : IsCompact C := isCompact_displacementBox
  have hCbox : C ⊆ modelBox := displacementBox_subset
  have hhill2 : ∀ x, hill (2 * x) / 2 ∈ Icc (0 : ℝ) (1 / 2) := fun x =>
    ⟨by linarith [hill_nonneg (2 * x)], by linarith [hill_le_one (2 * x)]⟩
  have hstI : ∀ u, st u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hz : ∀ u q, q ∈ S → |G u q 2| ≤ 1 / 2 := fun u q hq => by
    obtain ⟨ha, hb⟩ := hstI u
    rw [(hG2 u q).2.2, abs_le]
    rcases hS q hq with ⟨h1, h2⟩ | ⟨h0, h2⟩
    · rw [hover q h1 h2, h2]
      obtain ⟨h3, h4⟩ := hhill2 (q 0)
      have h5 := Canon.Skein.bend_nonneg (q 0 ^ 2)
      have h6 := Canon.Skein.bend_le (q 0 ^ 2)
      constructor <;> nlinarith
    · rw [hunder q h0 h2, h2]
      obtain ⟨h3, h4⟩ := hhill2 (q 1)
      constructor <;> nlinarith
  have hfar : ∀ {x : ℝ}, 7 / 8 < |x| → hill (2 * x) = 0 ∧ bend (x ^ 2) = 0 := fun {x} hx =>
    ⟨hill_of_one_le (by rw [abs_mul, abs_of_pos (two_pos (α := ℝ))]; linarith),
      Canon.Skein.bend_eq_zero (by nlinarith [sq_abs x])⟩
  have hGs : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 3) => G z.1 z.2 := by
    have := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
    have := contDiff_hill
    have := Canon.Skein.contDiff_bend
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [G, δ, wgt, st] <;> fun_prop
  refine exists_isIsotopic_agreesWith hψ h hGs (fun q _ => ?_) hC hCbox (fun u q hq hqC => ?_)
    (fun u q hq i => ?_) (fun u q hq q' hq' he => ?_) (fun u c c' d t hc _ hli hd => ?_) ?_
  · ext i
    fin_cases i <;> simp [G, st]
  · obtain ⟨i, hi⟩ := not_forall.1 hqC
    have hq2 : |q 2| ≤ 1 / 2 := by simpa [G, st] using hz 0 q hq.1
    have hd0 : δ q = 0 := by
      rcases hS q hq.1 with ⟨h1, h2⟩ | ⟨h0, h2⟩
      · have : 7 / 8 < |q 0| := by
          fin_cases i <;> simp [h1] at hi ⊢ <;> linarith
        rw [hover q h1 h2, (hfar this).1, (hfar this).2]
        simp
      · have : 7 / 8 < |q 1| := by
          fin_cases i <;> simp [h0] at hi ⊢ <;> linarith
        rw [hunder q h0 h2, (hfar this).1]
        simp
    ext j
    fin_cases j <;> simp [G, hd0]
  · fin_cases i
    · simpa [G] using hq.2 0
    · simpa [G] using hq.2 1
    · exact lt_of_le_of_lt (hz u q hq.1) (by norm_num)
  · have e0 : q 0 = q' 0 := by simpa [G] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) he
    have e1 : q 1 = q' 1 := by simpa [G] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) he
    have e2 : q 2 + st u * δ q = q' 2 + st u * δ q' := by
      simpa [G] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) he
    have cross : ∀ a b : EuclideanSpace ℝ (Fin 3), a 1 = 0 → a 2 = hill (2 * a 0) / 2 →
        b 0 = 0 → b 2 = -(hill (2 * b 1) / 2) → a 0 = b 0 → a 1 = b 1 →
        b 2 + st u * δ b < a 2 + st u * δ a := by
      intro a b a1 a2 b0 b2 h0 h1
      rw [hover a a1 a2, hunder b b0 b2, a2, b2, h0, b0, ← h1, a1]
      simp only [mul_zero, hill_zero]
      have : (0 : ℝ) < bend (0 ^ 2) := Canon.Skein.bend_pos (by norm_num)
      obtain ⟨ha, hb⟩ := hstI u
      generalize bend ((0 : ℝ) ^ 2) = B at this ⊢
      generalize st u = r at ha hb ⊢
      rcases ha.eq_or_lt with h' | h'
      · rw [← h']; linarith
      · have := mul_pos h' this
        linarith [show r * (B - 1 / 2) = r * B - r / 2 by ring]
    have e2' : q 2 = q' 2 := by
      rcases hS q hq.1 with ⟨h1, h2⟩ | ⟨h0, h2⟩ <;>
        rcases hS q' hq'.1 with ⟨h1', h2'⟩ | ⟨h0', h2'⟩
      · rw [h2, h2', e0]
      · exact absurd e2 (cross q q' h1 h2 h0' h2' e0 e1).ne'
      · exact absurd e2 (cross q' q h1' h2' h0 h2 e0.symm e1.symm).ne
      · rw [h2, h2', e1]
    ext j
    fin_cases j <;> assumption
  · rw [linearIndependent_vertical_iff] at hli ⊢
    have hcoord : ∀ {f : ℝ → EuclideanSpace ℝ (Fin 3)} {f'}, HasDerivAt f f' t → ∀ k,
        HasDerivAt (fun r => f r k) (f' k) t := fun {f f'} hf k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t hf
    have h0 : d 0 = c' 0 := (show HasDerivAt (fun r => c r 0) (d 0) t by
      simpa [G] using hcoord hd 0).unique (hcoord hc 0)
    have h1 : d 1 = c' 1 := (show HasDerivAt (fun r => c r 1) (d 1) t by
      simpa [G] using hcoord hd 1).unique (hcoord hc 1)
    rwa [h0, h1]
  · have st1 : st 1 = 1 := Real.smoothTransition.one
    apply Subset.antisymm
    · rintro _ ⟨q, hq, rfl⟩
      refine ⟨?_, fun i => ?_⟩
      · rcases hS q hq.1 with ⟨h1, h2⟩ | ⟨h0, h2⟩
        · exact .inl ⟨by simp [G, h1], by simp [G, hover q h1 h2, h2, st1]⟩
        · exact .inr ⟨by simp [G, h0], by simp [G, hunder q h0 h2, h2, st1]⟩
      · fin_cases i
        · simpa [G] using hq.2 0
        · simpa [G] using hq.2 1
        · exact lt_of_le_of_lt (hz 1 q hq.1) (by norm_num)
    · rintro y ⟨hy, hyb⟩
      rcases hy with ⟨h1, h2⟩ | ⟨h0, h2⟩
      · let q : EuclideanSpace ℝ (Fin 3) := !₂[y 0, 0, hill (2 * y 0) / 2]
        refine ⟨q, ⟨.inl ⟨by simp [q], by simp [q]; ring⟩, fun i => ?_⟩, ?_⟩
        · obtain ⟨a, b⟩ := hhill2 (y 0)
          fin_cases i
          · simpa [q] using hyb 0
          · simp [q]
          · simp only [q]; simp [abs_lt]; constructor <;> linarith
        · have hd0 := hover q (by simp [q]) (by simp [q])
          ext i
          fin_cases i <;> simp [G, q, st1, hd0, h1, h2]
      · let q : EuclideanSpace ℝ (Fin 3) := !₂[0, y 1, -(hill (2 * y 1) / 2)]
        refine ⟨q, ⟨.inr ⟨by simp [q], by simp [q]; ring⟩, fun i => ?_⟩, ?_⟩
        · obtain ⟨a, b⟩ := hhill2 (y 1)
          fin_cases i
          · simp [q]
          · simpa [q] using hyb 1
          · simp only [q]; simp [abs_lt]; constructor <;> linarith
        · have hd0 := hunder q (by simp [q]) (by simp [q])
          ext i
          fin_cases i <;> simp [G, q, st1, hd0, h0, h2]

variable [BoundarylessManifold I M]

/-- **Skein triples come from Kauffman triples**, with the smoothings in the same order. -/
theorem exists_isKauffmanTriple_of_isSkeinTriple (o : Manifold.Orientation I M)
    {K K₀ K₁ : FramedLink I M} (h : IsSkeinTriple o K K₀ K₁) :
    ∃ L LA LB : Canon.FramedLink I M, Canon.Skein.IsKauffmanTriple o.toOther L LA LB ∧
      linkClass L = Quotient.mk (FramedLink.isotopySetoid I M) K ∧
      linkClass LA = Quotient.mk (FramedLink.isotopySetoid I M) K₀ ∧
      linkClass LB = Quotient.mk (FramedLink.isotopySetoid I M) K₁ := by
  obtain ⟨φ₀, hball, ⟨n, b, hb, hKb, ⟨i₁, t₁, c₁, e₁, hc₁, he₁, hover⟩,
    ⟨i₂, t₂, c₂, e₂, hc₂, he₂, hunder⟩⟩, hp, hz, hi, hout₀, hout₁⟩ := h
  obtain ⟨φ, hball', hinj, heq⟩ := hball.exists_injective
  have himg : ∀ S ⊆ standardBall, φ₀ '' S = φ '' S := fun S hS =>
    image_congr fun x hx => (heq x (hS hx)).symm
  rw [himg _ Subset.rfl, himg _ inter_subset_right] at hp hz hi
  rw [himg _ Subset.rfl] at hout₀ hout₁
  have hstrip : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ r ∈ Icc (-1 : ℝ) 1,
      overStrip (x, r) ∈ standardBall ∧ underStrip (x, r) ∈ standardBall := by
    intro x hx r hr
    have h1 := hill_nonneg x
    have h2 := hill_le_one x
    constructor <;> intro k <;> fin_cases k <;>
      simp [overStrip, underStrip, abs_le] <;> constructor <;>
        linarith [hx.1, hx.2, hr.1, hr.2]
  replace hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ r ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * x, e₁ * r) = φ (overStrip (x, r)) := fun x hx r hr =>
    (hover x hx r hr).trans (heq _ (hstrip x hx r hr).1).symm
  replace hunder : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ r ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * x, e₂ * r) = φ (underStrip (x, r)) := fun x hx r hr =>
    (hunder x hx r hr).trans (heq _ (hstrip x hx r hr).2).symm
  have hφ : IsPositiveEmbedding o.toOther φ :=
    Canon.Skein.isPositiveEmbedding_of_isOrientationPreserving hball'.1 hinj (by
      rw [← Manifold.Orientation.toOther_euclidean]
      exact (Manifold.Orientation.preserves_toOther_iff _ _ _).2 hball'.2.1)
  obtain ⟨hE, -⟩ := hφ.2.2
  have hinj' : InjOn φ standardBall := hinj.injOn
  rw [hKb] at hp hout₀ hout₁
  have hside : i₁ = i₂ → c₁ * e₁ * (c₂ * e₂) < 0 := by
    rintro rfl
    obtain ⟨n₀, b₀, hb₀, hK₀⟩ := K₀.exists_bands
    obtain ⟨n₁, b₁, hb₁, hK₁⟩ := K₁.exists_bands
    change (K₀ : Set M) = bandSet b₀ at hK₀
    change (K₁ : Set M) = bandSet b₁ at hK₁
    rw [hK₀] at hz hout₀
    rw [hK₁] at hi hout₁
    exact mul_mul_mul_neg_of_crossing_of_eq hb hball'.1 hinj' hc₁ hc₂ he₁ he₂ hover hunder hp
      hb₀ hb₁ hz hi hout₀ hout₁
  obtain ⟨V, hVφ, hVs, hVli⟩ := exists_crossing_framing hE hφ hb hc₁ hc₂ he₁ he₂ hover hunder hp
    hside
  have hcore : ∀ q ∈ standardBall, (∃ i s, b i (s, 0) = φ q) ↔ q ∈ crossArcs := by
    intro q hq
    constructor
    · rintro ⟨i, s, hs⟩
      rcases exists_core_of_mem_ball hb hinj' he₁ he₂ hover hunder hp hq hs with
        ⟨-, x, -, k, -, rfl⟩ | ⟨-, x, -, k, -, rfl⟩
      · exact .inl ⟨by simp [overStrip], by simp [overStrip]⟩
      · exact .inr ⟨by simp [underStrip], by simp [underStrip]⟩
    · rintro (⟨h1, h2⟩ | ⟨h0, h2⟩)
      · refine ⟨i₁, t₁ + c₁ * q 0, ?_⟩
        have e : overStrip (q 0, 0) = q := by
          ext k; fin_cases k <;> simp [overStrip, h1, h2]
        have := hover (q 0) (abs_le.1 (hq 0)) 0 ⟨by norm_num, by norm_num⟩
        rwa [mul_zero, e] at this
      · refine ⟨i₂, t₂ + c₂ * q 1, ?_⟩
        have e : underStrip (q 1, 0) = q := by
          ext k; fin_cases k <;> simp [underStrip, h0, h2]
        have := hunder (q 1) (abs_le.1 (hq 1)) 0 ⟨by norm_num, by norm_num⟩
        rwa [mul_zero, e] at this
  have hC : ∀ {σ : ℝ}, σ * σ = 1 → ∀ q ∈ standardBall, (∃ k, 2 ≤ |q k|) →
      (q ∈ profileArcs σ smoothAbs (fun _ _ => 0) ↔ q ∈ crossArcs) := fun hσ q _ hk =>
    mem_profileArcs_smoothAbs_iff hσ hk
  have hder : ∀ q ∈ standardBall, Injective (mfderiv (𝓡 3) I φ q) := fun q _ =>
    (hφ.bijective_mfderiv q).1
  obtain ⟨n₀, b₀, hb₀, hset₀, hcores₀, hloc₀⟩ := exists_bands_of_smoothing hb hball'.1 hinj' hder
    (fun _ _ => BoundarylessManifold.isInteriorPoint) hc₁ hc₂ he₁ he₂ hover hunder hp hside
    (T := zeroSmoothing) (C := zeroArcs) (.inl ⟨rfl, rfl⟩)
  obtain ⟨n₁, b₁, hb₁, hset₁, hcores₁, hloc₁⟩ := exists_bands_of_smoothing hb hball'.1 hinj' hder
    (fun _ _ => BoundarylessManifold.isInteriorPoint) hc₁ hc₂ he₁ he₂ hover hunder hp hside
    (T := inftySmoothing) (C := inftyArcs) (.inr ⟨rfl, rfl⟩)
  have hK₀ : (K₀ : Set M) = bandSet b₀ := by rw [hset₀, hout₀, ← hz, sdiff_union_inter]
  have hK₁ : (K₁ : Set M) = bandSet b₁ := by rw [hset₁, hout₁, ← hi, sdiff_union_inter]
  obtain ⟨L, hLc, hL⟩ := exists_agreesWith_of_bands hφ hb hcore hVφ hVs hVli hb (C := crossArcs)
    (fun x => by
      constructor
      · intro hx
        by_cases hxb : x ∈ φ '' standardBall
        · obtain ⟨q, hq, rfl⟩ := hxb
          exact .inr ⟨q, ⟨(hcore q hq).1 hx, hq⟩, rfl⟩
        · exact .inl ⟨hx, hxb⟩
      · rintro (⟨hx, -⟩ | ⟨q, ⟨hqC, hq⟩, rfl⟩)
        · exact hx
        · exact (hcore q hq).2 hqC)
    (fun i s => .inl ⟨i, 0, 1, 1, one_ne_zero, abs_one, Eventually.of_forall fun q => by simp⟩)
    fun _ _ _ => Iff.rfl
  obtain ⟨LA, hAc, hA⟩ := exists_agreesWith_of_bands hφ hb hcore hVφ hVs hVli hb₀
    (C := zeroArcs) hcores₀ hloc₀ (by rw [zeroArcs_eq_profileArcs]; exact hC (by norm_num))
  obtain ⟨LB, hBc, hB⟩ := exists_agreesWith_of_bands hφ hb hcore hVφ hVs hVli hb₁
    (C := inftyArcs) hcores₁ hloc₁ (by rw [inftyArcs_eq_profileArcs]; exact hC (by norm_num))
  have hψ := hφ.comp_smul (δ := 2) two_pos
  obtain ⟨L', hL', hiso⟩ := exists_isIsotopic_crossingModel hψ hL
  have hhalf : ∀ σ, (fun p : EuclideanSpace ℝ (Fin 3) => (2 : ℝ) • p) ⁻¹'
      profileArcs σ smoothAbs (fun _ _ => 0) = profileArcs σ halfProfile fun _ _ => 0 := fun σ =>
    Set.ext fun p => two_smul_mem_profileArcs_iff
  obtain ⟨LA', hA', hisoA⟩ := exists_isIsotopic_profileArcs hψ hA (σ := 1) (by norm_num)
    isProfile_halfProfile isProfile_smoothingWidth
    (by rw [zeroArcs_eq_profileArcs, hhalf]) (S' := smoothingModelA)
    (by rw [smoothingModelA_eq_profileArcs])
  obtain ⟨LB', hB', hisoB⟩ := exists_isIsotopic_profileArcs hψ hB (σ := -1) (by norm_num)
    isProfile_halfProfile isProfile_smoothingWidth
    (by rw [inftyArcs_eq_profileArcs, hhalf]) (S' := smoothingModelB)
    (by rw [smoothingModelB_eq_profileArcs])
  refine ⟨L', LA', LB', ⟨_, _, hψ, hL', hA', hB'⟩, ?_, ?_, ?_⟩
  · rw [← linkClass_eq_of_isIsotopic hiso, hLc]
    exact germClass_eq_of_isBandFamily hb K hKb
  · rw [← linkClass_eq_of_isIsotopic hisoA, hAc]
    exact germClass_eq_of_isBandFamily hb₀ K₀ hK₀
  · rw [← linkClass_eq_of_isIsotopic hisoB, hBc]
    exact germClass_eq_of_isBandFamily hb₁ K₁ hK₁

end Skein.OtherBridge
