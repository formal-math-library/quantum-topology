import Canon.CyclicExpansion.Proofs.Existence.WindingLift
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.VerticalCircle
import Canon.Other.Proofs.Lemmas.Skein.Threading.ColouredSupport
import Canon.Other.Proofs.Lemmas.Skein.Threading.ColourFunctional
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SectorTrace.TubeColours
import Canon.Other.Proofs.TQFT.Circle
import Mathlib.LinearAlgebra.Lagrange

/-!
# The value of a coloured curve system

Over a surface `X` a linear form on the skeins of `X × S¹` that kills the colour `r - 1` sees a
circle fibre through `r - 1` idempotents, one for each colour `1, …, r - 1`. The value of a
coloured curve system is that of the curves without winding beside one fibre in each region,
threaded by the idempotent of the colour of the region.

## Main definitions

* `Canon.colourEigen`, `Canon.colourIdempotent`: the value of a fibre at a colour and the
  interpolating polynomial of a colour.
* `Canon.SkeinModule.KillsTop`: a linear form kills the colour `r - 1`.
* `Canon.CurveSystem.windLift`: the lift winding uniformly.
* `Canon.FibreMarks`: finitely many framed fibres off a set.
* `Canon.CurveSystem.markedValue`: the lift beside coloured fibres, evaluated.
* `Canon.CurveSystem.sectorValue`: the value of a coloured curve system.

## Main results

* `Canon.ClosedOrientedManifold.killsTop_comp_map`: the form of the pair values kills the top
  colour.
* `Canon.CurveSystem.sectorValue_congr`, `Canon.CurveSystem.sectorValue_eq_zero`.
-/

noncomputable section

open Set Filter Function Topology Polynomial
open scoped Manifold ContDiff Real

namespace Canon

/-- The value of a circle fibre in the colour `s`. -/
def colourEigen (A : ℂˣ) (s : ℤ) : ℂ :=
  -((A ^ (2 * s) : ℂˣ) : ℂ) - ((A ^ (-(2 * s)) : ℂˣ) : ℂ)

/-- The polynomial that is one at the colour `s` and zero at the other colours `1, …, r - 1`. -/
def colourIdempotent (A : ℂˣ) (r : ℕ) (s : ℤ) : ℂ[X] :=
  Lagrange.interpolate (Finset.Icc (1 : ℤ) (r - 1)) (colourEigen A) fun t => if t = s then 1 else 0

section Colours

variable {A : ℂˣ} {r : ℕ}

theorem colourEigen_natCast_succ (A : ℂˣ) (j : ℕ) :
    colourEigen A ((j : ℤ) + 1) = Skein.Encircling.loopEigen A j := by
  rw [colourEigen, Skein.Encircling.loopEigen, zpow_neg,
    show 2 * ((j : ℤ) + 1) = ((2 * j + 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, ← inv_pow,
    Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]

/-- Colours from `0` to `r` are told apart by the values of a fibre. -/
theorem injOn_colourEigen (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) :
    InjOn (colourEigen A) (Icc 0 (r : ℤ)) := by
  intro a ha b hb hab
  simp only [mem_Icc] at ha hb
  have hA' : IsPrimitiveRoot A (4 * r) := IsPrimitiveRoot.coe_units_iff.1 hA
  have h1 : ((A ^ (2 * a) : ℂˣ) : ℂ) + ((A ^ (-(2 * a)) : ℂˣ) : ℂ) =
      (A ^ (2 * b) : ℂˣ) + (A ^ (-(2 * b)) : ℂˣ) := by
    simp only [colourEigen] at hab
    linear_combination -hab
  simp only [zpow_neg, Units.val_inv_eq_inv_val] at h1
  have hx : ((A ^ (2 * a) : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  have hy : ((A ^ (2 * b) : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  field_simp at h1
  have hprod : (((A ^ (2 * a) : ℂˣ) : ℂ) - (A ^ (2 * b) : ℂˣ)) *
      (((A ^ (2 * a) : ℂˣ) : ℂ) * (A ^ (2 * b) : ℂˣ) - 1) = 0 := by
    linear_combination h1
  have key : ∀ k : ℤ, A ^ k = 1 → ((4 * r : ℕ) : ℤ) ∣ k := fun k hk =>
    (hA'.zpow_eq_one_iff_dvd k).1 hk
  rcases mul_eq_zero.1 hprod with h | h
  · have := key (2 * a - 2 * b) (by
      rw [zpow_sub, Units.ext (sub_eq_zero.1 h)]; exact mul_inv_cancel _)
    obtain ⟨c, hc⟩ := this
    push_cast at hc
    rcases lt_trichotomy c 0 with hc0 | rfl | hc0
    · nlinarith
    · linarith
    · nlinarith
  · have := key (2 * a + 2 * b) (by
      rw [zpow_add]; exact Units.ext (by simpa [sub_eq_zero] using h))
    obtain ⟨c, hc⟩ := this
    push_cast at hc
    rcases lt_trichotomy c 1 with hc0 | rfl | hc0
    · nlinarith
    · linarith
    · nlinarith

/-- A polynomial that vanishes at every colour is a multiple of the colour `r - 1`. -/
theorem chebyshevS_dvd_of_eval_colourEigen (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) (hr : 1 ≤ r)
    {P : ℂ[X]} (h : ∀ s ∈ Finset.Icc (1 : ℤ) (r - 1), P.eval (colourEigen A s) = 0) :
    Chebyshev.S ℂ ((r : ℤ) - 1) ∣ P :=
  Skein.chebyshevS_dvd_of_eval_loopEigen (IsPrimitiveRoot.coe_units_iff.1 hA) hr fun j hj => by
    rw [← colourEigen_natCast_succ]
    exact h _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩)

theorem eval_colourIdempotent (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) (s : ℤ) {t : ℤ}
    (ht : t ∈ Finset.Icc (1 : ℤ) (r - 1)) :
    (colourIdempotent A r s).eval (colourEigen A t) = if t = s then 1 else 0 :=
  Lagrange.eval_interpolate_at_node _ ((injOn_colourEigen hA).mono fun x hx => by
    simp only [Finset.coe_Icc, mem_Icc] at hx ⊢
    omega) ht

end Colours

namespace SkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M} {A : ℂˣ} {r : ℕ} {Ψ : SkeinModule o ℂ A →ₗ[ℂ] ℂ}

/-- A linear form kills the colour `r - 1` on any component, times any polynomial, beside
components threaded with any polynomials. -/
def KillsTop (r : ℕ) (Ψ : SkeinModule o ℂ A →ₗ[ℂ] ℂ) : Prop :=
  ∀ (L : FramedLink I M) (P : Fin L.numComponents → ℂ[X]) c,
    Chebyshev.S ℂ ((r : ℤ) - 1) ∣ P c → Ψ (threadEach o A L P) = 0

/-- Polynomials congruent modulo the colour `r - 1`, component by component, give one value. -/
theorem KillsTop.congr (hΨ : KillsTop r Ψ) (L : FramedLink I M)
    {P P' : Fin L.numComponents → ℂ[X]}
    (h : ∀ c, Chebyshev.S ℂ ((r : ℤ) - 1) ∣ P c - P' c) :
    Ψ (threadEach o A L P) = Ψ (threadEach o A L P') := by
  classical
  suffices key : ∀ s : Finset (Fin L.numComponents),
      Ψ (threadEach o A L (s.piecewise P' P)) = Ψ (threadEach o A L P) by
    rw [← key Finset.univ, Finset.piecewise_univ]
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.piecewise_empty]
  | insert c s hc ih =>
    rw [← ih, Finset.piecewise_insert]
    have h0 : Ψ (threadEach o A L (update (s.piecewise P' P) c (P c - P' c))) = 0 :=
      hΨ L _ c (by rw [update_self]; exact h c)
    have hadd := congrArg Ψ (threadEach_update_add (o := o) (A := A) L (s.piecewise P' P) c
      (P' c) (P c - P' c))
    rw [add_sub_cancel, map_add, h0, add_zero] at hadd
    rw [← hadd]
    exact congrArg (fun Q => Ψ (threadEach o A L Q))
      (update_eq_self_iff.2 (s.piecewise_eq_of_notMem _ _ hc).symm)

end SkeinModule

namespace ClosedOrientedManifold

variable {N : ClosedOrientedManifold 3} [ConnectedSpace N.carrier] {r : ℕ} {A : ℂˣ}

/-- The form of the pair values at a primitive `4r`-th root of unity kills the colour `r - 1`. -/
theorem killsTop (hr : 3 ≤ r) (hA : IsPrimitiveRoot (A : ℂ) (4 * r))
    {Φ : SkeinModule N.orientation ℂ A →ₗ[ℂ] ℂ}
    (hΦ : ∀ (K : FramedLink (𝓡 3) N.carrier) v, N.IsPairValue (2 * r) A K v →
      v = Φ (SkeinModule.mk N.orientation ℂ A K)) :
    SkeinModule.KillsTop r Φ := by
  classical
  have hp : 3 ≤ 2 * r := by omega
  have ha : IsPrimitiveRoot (A : ℂ) (2 * (2 * r)) := by rwa [← mul_assoc]
  obtain ⟨Φ', hΦ', hzero⟩ := N.exists_pairFunctional hp ha
  obtain rfl : Φ = Φ' := SkeinModule.hom_ext fun K => by
    obtain ⟨D, S, hD⟩ := N.exists_isLinkPresentedBy K
    exact (hΦ K _ ⟨⟨hp, ha⟩, D, S, hD, rfl⟩).symm.trans (hΦ' K _ ⟨⟨hp, ha⟩, D, S, hD, rfl⟩)
  have ho : orderOf (A ^ 4) = r :=
    ((IsPrimitiveRoot.coe_units_iff.1 hA).pow (by omega) rfl).eq_orderOf.symm
  intro L P c hc
  obtain ⟨Q, hQ⟩ := hc
  rw [← update_eq_self c P, hQ, mul_comm]
  clear hQ
  induction Q using Polynomial.induction_on' with
  | add Q Q' hQ hQ' =>
    rw [add_mul, SkeinModule.threadEach_update_add, map_add, hQ, hQ', add_zero]
  | monomial n w =>
    obtain ⟨L', hL'⟩ := L.exists_isParallelCopies (update (fun _ => 1) c (n + 1))
    obtain ⟨f, hf, hthread⟩ :=
      SkeinModule.exists_threadEach_eq_prod (o := N.orientation) (A := A) hL'
    obtain ⟨x₀, hx₀⟩ : ∃ x, f x = c := by
      have h := hf c
      rw [update_self] at h
      obtain ⟨x, hx⟩ := Finset.card_pos.1 (n.succ_pos.trans_eq h.symm)
      exact ⟨x, (Finset.mem_filter.1 hx).2⟩
    let R : Fin L'.numComponents → ℂ[X] :=
      update (fun x => if f x = c then X else P (f x)) x₀ (Chebyshev.S ℂ ((r : ℤ) - 1))
    have hprod : (fun c' => ∏ x ∈ Finset.univ.filter (fun x => f x = c'), R x) =
        update P c (X ^ n * Chebyshev.S ℂ ((r : ℤ) - 1)) := by
      funext c'
      rcases eq_or_ne c' c with rfl | hc
      · rw [update_self, Finset.prod_update_of_mem (by simp [hx₀]),
          Finset.prod_congr rfl (g := fun _ => (X : ℂ[X])) fun x hx => by
            rw [if_pos (Finset.mem_filter.1 (Finset.mem_sdiff.1 hx).1).2],
          Finset.prod_const, Finset.card_sdiff_of_subset (by simp [hx₀]), hf, update_self,
          mul_comm]
        simp
      · rw [update_of_ne hc, Finset.prod_congr rfl (g := fun _ => P c') fun x hx => ?_,
          Finset.prod_const, hf, update_of_ne hc, pow_one]
        have hx' := (Finset.mem_filter.1 hx).2
        have hne : f x ≠ c := fun h => hc (hx'.symm.trans h)
        change update (fun x => if f x = c then X else P (f x)) x₀ _ x = P c'
        rw [update_of_ne (fun h : x = x₀ => hne ((congrArg f h).trans hx₀)), if_neg hne, hx']
    have h0 := hzero L' R x₀ (by simp [R, ho])
    rw [hthread, hprod] at h0
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, smul_mul_assoc,
      show SkeinModule.threadEach _ _ L (update _ c _) = _ from
        map_smul (SkeinModule.threadAt L P c) w _, map_smul]
    change w • Φ (SkeinModule.threadEach _ _ L (update _ c _)) = 0
    rw [h0, smul_zero]

end ClosedOrientedManifold

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {N : ClosedOrientedManifold 3} [ConnectedSpace N.carrier] {r : ℕ} {A : ℂˣ}

/-- Moved by an embedding, the form of the pair values still kills the colour `r - 1`. -/
theorem ClosedOrientedManifold.killsTop_comp_map (hr : 3 ≤ r)
    (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) {Φ : SkeinModule N.orientation ℂ A →ₗ[ℂ] ℂ}
    (hΦ : ∀ (K : FramedLink (𝓡 3) N.carrier) v, N.IsPairValue (2 * r) A K v →
      v = Φ (SkeinModule.mk N.orientation ℂ A K))
    {o : ManifoldOrientation I M} {f : M → N.carrier} (hf : ContMDiff I (𝓡 3) ∞ f)
    (hinj : Injective f) (ho : IsOrientationPreserving o N.orientation f) :
    SkeinModule.KillsTop r (Φ ∘ₗ SkeinModule.map ℂ A hf hinj ho) := fun L P c h => by
  refine Eq.trans ?_ (killsTop hr hA hΦ (L.map hf hinj ho.injective_mfderiv) P c h)
  exact congrArg Φ (SkeinModule.threadEach_map L P hf hinj ho).symm

end

/-- The tangent vector of speed one turn for the circle at the angle `θ`. -/
def circlePush (θ : ℝ) : TangentBundle (𝓡 1) Circle :=
  tangentMap 𝓘(ℝ, ℝ) (𝓡 1) (fun s : ℝ => Circle.exp (2 * π * s)) ⟨θ, (1 : ℝ)⟩

theorem circlePush_eq (θ : ℝ) :
    circlePush θ = ⟨Circle.exp (2 * π * θ),
      TQFT.circleVelocity (Circle.exp (2 * π * θ)) (2 * π)⟩ := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  have hs : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => 2 * π * u) θ
      (ContinuousLinearMap.toSpanSingleton ℝ (2 * π)) :=
    (((hasDerivAt_id θ).const_mul (2 * π)).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun y => by simp; rfl)).hasMFDerivAt
  have h := ((contMDiff_circleExp (m := 1)) (2 * π * θ)).mdifferentiableAt one_ne_zero
    |>.hasMFDerivAt.comp θ hs
  change mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (Circle.exp ∘ fun s : ℝ => 2 * π * s) θ (1 : ℝ) = _
  rw [h.mfderiv, ← TQFT.differential_circleExp]
  exact congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (2 * π * θ))
    ((ContinuousLinearMap.toSpanSingleton_apply ℝ (2 * π) 1).trans (one_smul _ _))

theorem circlePush_add_intCast (θ : ℝ) (k : ℤ) : circlePush (θ + k) = circlePush θ := by
  rw [circlePush_eq, circlePush_eq,
    Circle.exp_eq_exp.2 ⟨k, show 2 * π * (θ + k) = 2 * π * θ + k * (2 * π) by ring⟩]

theorem circlePush_snd_ne_zero (θ : ℝ) : (circlePush θ).2 ≠ 0 := by
  rw [circlePush_eq]
  exact fun h => Real.two_pi_pos.ne' (TQFT.circleVelocity_injective _ (h.trans (map_zero _).symm))

theorem contMDiff_circlePush : ContMDiff 𝓘(ℝ) (𝓡 1).tangent ∞ circlePush := by
  have hV : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
      fun s : ℝ => (⟨s, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
    contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
  exact (contMDiff_circleTurn.contMDiff_tangentMap (by simp)).comp hV

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]

/-- Finitely many points off a set, with non-zero vectors: the circles over them are framed. -/
structure FibreMarks (K : Set X) where
  /-- The number of points. -/
  num : ℕ
  /-- The points with their vectors. -/
  frame : Fin num → TangentBundle (𝓡 2) X
  injective : Injective fun j => (frame j).proj
  notMem : ∀ j, (frame j).proj ∉ K
  ne_zero : ∀ j, (frame j).2 ≠ 0

namespace FibreMarks

variable {K : Set X}

/-- The points meet every component of the complement. -/
def Meets (m : FibreMarks K) : Prop :=
  ∀ x ∉ K, ∃ j, (m.frame j).proj ∈ connectedComponentIn Kᶜ x

variable [IsManifold (𝓡 2) ∞ X]

/-- The framed circle over a point with a vector. -/
def fibreBand (v : TangentBundle (𝓡 2) X) (t : ℝ) :
    TangentBundle ((𝓡 2).prod (𝓡 1)) (X × Circle) :=
  (equivTangentBundleProd (𝓡 2) X (𝓡 1) Circle).symm
    (v, ⟨Circle.exp (2 * π * t), (0 : EuclideanSpace ℝ (Fin 1))⟩)

/-- The circles over the points form a framed link. -/
theorem isFramedLinkBand_fibreBand (m : FibreMarks K) :
    IsFramedLinkBand fun j => fibreBand (m.frame j) := by
  have hexp : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ fun t : ℝ => Circle.exp (2 * π * t) := contMDiff_circleTurn
  refine ⟨fun j => contMDiff_equivTangentBundleProd_symm.comp (contMDiff_const.prodMk
      ((Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 1) : Circle → Type _)).comp hexp)),
    fun j t => ?_, fun i j s t h => ?_, fun j t => ?_⟩
  · exact congrArg (fun z : Circle => (equivTangentBundleProd (𝓡 2) X (𝓡 1) Circle).symm
      (m.frame j, ⟨z, (0 : EuclideanSpace ℝ (Fin 1))⟩))
      (Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩)
  · obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h)
    exact ⟨m.injective (congrArg Prod.fst h), -k, by push_cast; nlinarith [Real.two_pi_pos]⟩
  · exact (FramedLink.isFramedLinkBand_verticalCircle (I := 𝓡 2) (m.frame j).proj
      (v := (m.frame j).2) (m.ne_zero j)).independent 0 t

/-- The framed link of the circles over the points. -/
abbrev link (m : FibreMarks K) : FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle) :=
  ⟨m.num, fun j => fibreBand (m.frame j), m.isFramedLinkBand_fibreBand⟩

theorem fst_mem_of_mem_image (m : FibreMarks K) {q : X × Circle} (hq : q ∈ m.link.image) :
    ∃ j, (m.frame j).proj = q.1 := by
  obtain ⟨j, t, rfl⟩ := FramedLink.mem_image.1 hq
  exact ⟨j, rfl⟩

end FibreMarks

namespace CurveSystem

variable [IsManifold (𝓡 2) ∞ X]

/-- The band of the lift of the `i`-th curve that winds uniformly `b i` times. -/
def windBand (C : CurveSystem X) (b : Fin C.numCurves → ℤ) (i : Fin C.numCurves) (t : ℝ) :
    TangentBundle ((𝓡 2).prod (𝓡 1)) (X × Circle) :=
  (equivTangentBundleProd (𝓡 2) X (𝓡 1) Circle).symm
    (⟨C.curve i t, (0 : EuclideanSpace ℝ (Fin 2))⟩, circlePush (b i * t))

/-- Smooth angles along the curves, periodic modulo turns, give a framed link. -/
theorem isFramedLinkBand_liftBand (C : CurveSystem X) {φ : Fin C.numCurves → ℝ → ℝ}
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hper : ∀ i t, circlePush (φ i (t + 1)) = circlePush (φ i t)) :
    IsFramedLinkBand fun i t => (equivTangentBundleProd (𝓡 2) X (𝓡 1) Circle).symm
      (⟨C.curve i t, (0 : EuclideanSpace ℝ (Fin 2))⟩, circlePush (φ i t)) := by
  refine ⟨fun i => contMDiff_equivTangentBundleProd_symm.comp
      (((Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 2) : X → Type _)).comp
        (C.curve i).contMDiff_toFun).prodMk (contMDiff_circlePush.comp (hφ i).contMDiff)),
    fun i t => ?_, fun i j s t h => ?_, fun i t => ?_⟩
  · show (equivTangentBundleProd (𝓡 2) X (𝓡 1) Circle).symm _ = _
    rw [hper, (C.curve i).periodic t]
  · have h' : C.curve i s = C.curve j t := congrArg Prod.fst h
    obtain rfl : i = j := by
      by_contra hij
      exact Set.disjoint_left.1 (C.disjoint hij) ⟨s, rfl⟩ ⟨t, h'.symm⟩
    exact ⟨rfl, (C.curve i).injective_mod s t h'⟩
  · have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun s : ℝ => Circle.exp (2 * π * φ i s) :=
      contMDiff_circleExp.comp (contDiff_const.mul (hφ i)).contMDiff
    have hv : curveVelocity ((𝓡 2).prod (𝓡 1))
        (fun u => (C.curve i u, Circle.exp (2 * π * φ i u))) t =
        (((C.curve i).velocity t, mfderiv 𝓘(ℝ, ℝ) (𝓡 1)
          (fun s : ℝ => Circle.exp (2 * π * φ i s)) t (1 : ℝ)) :
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) := by
      change mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod (𝓡 1))
        (fun u : ℝ => (C.curve i u, Circle.exp (2 * π * φ i u))) t (1 : ℝ) = _
      rw [mfderiv_prodMk ((C.curve i).contMDiff_toFun.mdifferentiableAt (by simp))
        (hc.mdifferentiableAt (by simp))]
      rfl
    change LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
      ![curveVelocity ((𝓡 2).prod (𝓡 1)) (fun u => (C.curve i u, Circle.exp (2 * π * φ i u))) t,
        ((0 : EuclideanSpace ℝ (Fin 2)), (circlePush (φ i t)).2)]
    rw [hv, LinearIndependent.pair_iff]
    intro x y h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, Prod.fst_zero] at h1
    obtain rfl := (smul_eq_zero.1 h1).resolve_right ((C.curve i).immersion t)
    simp only [Prod.smul_snd, zero_smul, zero_add, Prod.snd_zero] at h2
    exact ⟨rfl, (smul_eq_zero.1 h2).resolve_right (circlePush_snd_ne_zero _)⟩

/-- The lifts winding uniformly form a framed link. -/
theorem isFramedLinkBand_windBand (C : CurveSystem X) (b : Fin C.numCurves → ℤ) :
    IsFramedLinkBand (C.windBand b) :=
  C.isFramedLinkBand_liftBand (fun _ => contDiff_const.mul contDiff_id) fun i t => by
    rw [mul_add, mul_one, circlePush_add_intCast]

/-- The lift winding uniformly `b i` times along the `i`-th curve. -/
abbrev windLift (C : CurveSystem X) (b : Fin C.numCurves → ℤ) :
    FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle) :=
  ⟨C.numCurves, C.windBand b, C.isFramedLinkBand_windBand b⟩

theorem fst_mem_support_of_mem_image {C : CurveSystem X} {b : Fin C.numCurves → ℤ}
    {q : X × Circle} (hq : q ∈ (C.windLift b).image) : q.1 ∈ C.support := by
  obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hq
  exact mem_iUnion.2 ⟨i, t, rfl⟩

theorem disjoint_windLift_link (C : CurveSystem X) (b : Fin C.numCurves → ℤ)
    (m : FibreMarks C.support) : Disjoint (C.windLift b).image m.link.image :=
  Set.disjoint_left.2 fun q hq hq' => by
    obtain ⟨j, hj⟩ := m.fst_mem_of_mem_image hq'
    exact m.notMem j (hj ▸ fst_mem_support_of_mem_image hq)

/-- The lift beside the fibres of the marked points. -/
def markedLink (C : CurveSystem X) (b : Fin C.numCurves → ℤ) (m : FibreMarks C.support) :
    FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle) :=
  (C.windLift b).union m.link (C.disjoint_windLift_link b m)

variable [T2Space X] {o : ManifoldOrientation (𝓡 2) X} {A : ℂˣ}

/-- The value of the winding lift beside the fibres of the marked points, threaded by the given
polynomials. -/
def markedValue (Ψ : SkeinModule (o.prod TQFT.circleOrientation) ℂ A →ₗ[ℂ] ℂ)
    (C : CurveSystem X) (b : Fin C.numCurves → ℤ) (m : FibreMarks C.support)
    (P : Fin m.num → ℂ[X]) : ℂ :=
  Ψ (SkeinModule.threadEach (o.prod TQFT.circleOrientation) A (C.markedLink b m)
    (Fin.append (fun _ : Fin C.numCurves => Polynomial.X) P))

open Classical in
/-- The value of a coloured curve system: the curves without winding beside a fibre in each
region threaded by the idempotent of its colour, and zero for colours out of range. -/
def sectorValue (r : ℕ) (Ψ : SkeinModule (o.prod TQFT.circleOrientation) ℂ A →ₗ[ℂ] ℂ)
    (C : CurveSystem X) (σ : X → ℤ) : ℂ :=
  if h : (∀ x ∉ C.support, σ x ∈ Ioo 0 (r : ℤ)) ∧ ∃ m : FibreMarks C.support, m.Meets then
    markedValue Ψ C 0 h.2.choose fun j => colourIdempotent A r (σ (h.2.choose.frame j).proj)
  else 0

variable {r : ℕ} {Ψ : SkeinModule (o.prod TQFT.circleOrientation) ℂ A →ₗ[ℂ] ℂ}

/-- Without winding only the points of the curves matter. -/
theorem markedValue_eq_of_support_eq {C C' : CurveSystem X} (h : C.support = C'.support)
    {m : FibreMarks C.support} {m' : FibreMarks C'.support}
    (hm : range m.frame = range m'.frame) {c : X → ℂ[X]} :
    markedValue Ψ C 0 m (fun j => c (m.frame j).proj) =
      markedValue Ψ C' 0 m' (fun j => c (m'.frame j).proj) := by
  have hsupp : (C.windLift 0).support = (C'.windLift 0).support := by
    have key : ∀ C : CurveSystem X, (C.windLift 0).support =
        (fun x => (equivTangentBundleProd (𝓡 2) X (𝓡 1) Circle).symm
          (⟨x, (0 : EuclideanSpace ℝ (Fin 2))⟩, circlePush 0)) '' C.support := fun C => by
      rw [CurveSystem.support, image_iUnion]
      refine iUnion_congr fun i => ?_
      rw [SimpleClosedCurve.range, ← range_comp]
      exact congrArg range (funext fun t => by
        change (equivTangentBundleProd (𝓡 2) X (𝓡 1) Circle).symm (_, circlePush (_ * t)) = _
        rw [show (((0 : Fin C.numCurves → ℤ) i : ℤ) : ℝ) * t = 0 by simp]
        rfl)
    rw [key, key, h]
  have hlink : m.link.support = m'.link.support := by
    have key : ∀ {K : Set X} (m : FibreMarks K), m.link.support =
        ⋃ v ∈ range m.frame, range (FibreMarks.fibreBand v) := fun m => by
      rw [biUnion_range]; rfl
    rw [key, key, hm]
  refine congrArg Ψ (SkeinModule.threadEach_eq_of_support_eq ?_ _ _ fun i j t hij => ?_)
  · rw [markedLink, markedLink, FramedLink.support_union, FramedLink.support_union, hsupp, hlink]
  · have hx : ∀ (C : CurveSystem X) i t, (C.windBand 0 i t).proj.1 ∈ C.support :=
      fun C i t => mem_iUnion.2 ⟨i, t, rfl⟩
    change Fin.append _ _ i = Fin.append _ _ j
    change (Fin.append (C.windLift 0).band m.link.band i 0).proj =
      (Fin.append (C'.windLift 0).band m'.link.band j t).proj at hij
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j => rw [Fin.append_left, Fin.append_left]
      | right j =>
        rw [Fin.append_left, Fin.append_right] at hij
        exact absurd (h ▸ (congrArg Prod.fst hij).symm ▸ hx C i 0 :) (m'.notMem j)
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        rw [Fin.append_left, Fin.append_right] at hij
        exact absurd (h.symm ▸ congrArg Prod.fst hij ▸ hx C' j t :) (m.notMem i)
      | right j =>
        rw [Fin.append_right, Fin.append_right] at hij
        rw [Fin.append_right, Fin.append_right]
        exact congrArg c (congrArg Prod.fst hij)

theorem sectorValue_congr {C C' : CurveSystem X} {σ σ' : X → ℤ} (h : C.support = C'.support)
    (hσ : EqOn σ σ' C.supportᶜ) : sectorValue r Ψ C σ = sectorValue r Ψ C' σ' := by
  classical
  have key : ∀ K : Set X, K = C.support → ∀ (p : ∃ m : FibreMarks K, m.Meets)
      (q : ∃ m : FibreMarks C.support, m.Meets), range p.choose.frame = range q.choose.frame := by
    rintro _ rfl p q; rfl
  unfold sectorValue
  by_cases hc : (∀ x ∉ C.support, σ x ∈ Ioo 0 (r : ℤ)) ∧
      ∃ m : FibreMarks C.support, m.Meets
  · have hc' : (∀ x ∉ C'.support, σ' x ∈ Ioo 0 (r : ℤ)) ∧
        ∃ m : FibreMarks C'.support, m.Meets :=
      ⟨fun x hx => hσ (h ▸ hx : x ∉ C.support) ▸ hc.1 x (h ▸ hx), h ▸ hc.2⟩
    rw [dif_pos hc, dif_pos hc']
    refine Eq.trans ?_ (markedValue_eq_of_support_eq h (key _ h.symm hc'.2 hc.2).symm
      (c := fun x => colourIdempotent A r (σ' x)))
    exact congrArg _ (funext fun j => congrArg _ (hσ (hc.2.choose.notMem j)))
  · rw [dif_neg hc, dif_neg]
    exact fun hc' => hc ⟨fun x hx => (hσ hx).symm ▸ hc'.1 x (h ▸ hx), h ▸ hc'.2⟩

theorem sectorValue_eq_zero {C : CurveSystem X} {σ : X → ℤ} {x : X} (hx : x ∉ C.support)
    (hr : (r : ℤ) ∣ σ x) : sectorValue r Ψ C σ = 0 := by
  refine dif_neg fun h => ?_
  obtain ⟨h0, h1⟩ := h.1 x hx
  exact absurd (Int.le_of_dvd h0 hr) (not_le.2 h1)

end CurveSystem

end Canon

end
