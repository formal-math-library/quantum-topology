import Canon.Geometry.Manifold.FlatConnection.SUnModuli
import Canon.Lemmas.LinearAlgebra.OrthonormalGramDet
import Canon.Lemmas.Manifold.LeviFormMaximum
import Canon.Lemmas.Manifold.LiouvilleExists
import Canon.Lemmas.Manifold.ScalePlane
import Canon.Lemmas.Manifold.SymplecticFourSpace
import Canon.Lemmas.Manifold.SymplecticGramDet
import Canon.Lemmas.Manifold.VectorFieldThrough
import Canon.Lemmas.MeasureTheory.ChartDetermined
import Canon.Lemmas.MeasureTheory.ChartLocallyFinite
import Canon.Lemmas.MeasureTheory.FubiniStudyArea
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Group
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Canon.Lemmas.Manifold.CurvedComplexSpace

open Bundle MeasureTheory VectorField Complex FlatConnection Manifold
open scoped Manifold ContDiff InnerProductSpace Real ComplexConjugate

noncomputable section

namespace FlatConnection.SUnModuli.Sanity

theorem centre_zero : SurfaceGroupExtension.centre 0 = 1 := by
  have h : FreeGroup.map some (FreeGroup.mk (surfaceWord 0)) * (FreeGroup.of none)⁻¹ ∈
      surfaceExtensionRels 0 := Set.mem_insert _ _
  have h' := PresentedGroup.mk_eq_mk_of_mul_inv_mem h
  rw [show surfaceWord 0 = [] by simp [surfaceWord], FreeGroup.map.mk, List.map_nil,
    ← FreeGroup.one_eq_mk, map_one] at h'
  exact h'.symm

theorem centre_mem_center (g : ℕ) :
    SurfaceGroupExtension.centre g ∈ Subgroup.center (SurfaceGroupExtension g) := by
  have key : ∀ w, Commute (SurfaceGroupExtension.centre g)
      (PresentedGroup.mk (surfaceExtensionRels g) w) := fun w => by
    induction w using FreeGroup.induction_on with
    | C1 => simp
    | of a =>
      cases a with
      | none => exact Commute.refl _
      | some x =>
        have h := PresentedGroup.one_of_mem (rels := surfaceExtensionRels g)
          (Set.mem_insert_of_mem _ ⟨x, rfl⟩)
        simp only [map_mul, map_inv] at h
        rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h
        exact h
    | inv_of a ha => rw [map_inv]; exact ha.inv_right
    | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb
  refine Subgroup.mem_center_iff.mpr fun x => ?_
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ x
  exact (key w).eq.symm

def q8Gen : Option (Fin 1 × Fin 2) → QuaternionGroup 2 := fun o =>
  o.elim (QuaternionGroup.a 2) fun p =>
    if p.2 = 0 then QuaternionGroup.a 1 else QuaternionGroup.xa 0

theorem q8Gen_rels : ∀ r ∈ surfaceExtensionRels 1, FreeGroup.lift q8Gen r = 1 := by
  intro r hr
  simp [surfaceExtensionRels] at hr
  rcases hr with rfl | hr | hr
  all_goals try subst hr
  all_goals simp [q8Gen, surfaceWord]
  all_goals decide

theorem centre_one_ne_one : SurfaceGroupExtension.centre 1 ≠ 1 := by
  intro h
  have := congrArg (PresentedGroup.toGroup q8Gen_rels) h
  rw [map_one] at this
  change PresentedGroup.toGroup q8Gen_rels (PresentedGroup.of none) = 1 at this
  rw [PresentedGroup.toGroup.of] at this
  exact absurd this (by decide)

theorem toSurfaceGroup_centre (g : ℕ) :
    SurfaceGroupExtension.toSurfaceGroup g (SurfaceGroupExtension.centre g) = 1 := by
  simp [SurfaceGroupExtension.toSurfaceGroup, SurfaceGroupExtension.centre]

theorem toSurfaceGroup_of (g : ℕ) (x : Fin g × Fin 2) :
    SurfaceGroupExtension.toSurfaceGroup g (PresentedGroup.of (some x)) = PresentedGroup.of x := by
  simp [SurfaceGroupExtension.toSurfaceGroup]

theorem mem_centralHolonomyVariety_iff {g : ℕ} {G : Type*} [Group G] (d : Subgroup.center G)
    (ρ : Option (Fin g × Fin 2) → G) :
    ρ ∈ centralHolonomyVariety g G d ↔
      FreeGroup.lift (ρ ∘ some) (FreeGroup.mk (surfaceWord g)) = d ∧ ρ none = d := by
  have hm : ∀ w, FreeGroup.lift ρ (FreeGroup.map some w) = FreeGroup.lift (ρ ∘ some) w :=
    fun w => DFunLike.congr_fun (FreeGroup.ext_hom ((FreeGroup.lift ρ).comp (FreeGroup.map some))
      (FreeGroup.lift (ρ ∘ some)) fun x => by simp) w
  show ((∀ r ∈ surfaceExtensionRels g, FreeGroup.lift ρ r = 1) ∧ ρ none = d) ↔ _
  constructor
  · rintro ⟨h1, h2⟩
    have h := h1 _ (Set.mem_insert _ _)
    rw [map_mul, map_inv, hm, FreeGroup.lift_apply_of, mul_inv_eq_one, h2] at h
    exact ⟨h, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rintro r (rfl | ⟨x, rfl⟩)
    · rw [map_mul, map_inv, hm, FreeGroup.lift_apply_of, h1, h2, mul_inv_cancel]
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, h2]
      rw [← Subgroup.mem_center_iff.mp d.2 (ρ (some x))]
      group

theorem specialUnitaryModuli_sphere_isEmpty : IsEmpty (SpecialUnitaryModuli 0 2 1) := by
  have he : (2 * π * ((1 : ZMod 2).val : ℝ) / ((2 : ℕ) : ℝ)) = π := by
    rw [show (1 : ZMod 2).val = 1 from rfl]; push_cast; ring
  have hc : ((specialUnitaryCentre 2 1 : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
    show exp (((2 * π * ((1 : ZMod 2).val : ℝ) / ((2 : ℕ) : ℝ)) : ℝ) * Complex.I) •
      (1 : Matrix (Fin 2) (Fin 2) ℂ) = -1
    rw [he, exp_pi_mul_I, neg_one_smul]
  refine ⟨fun q => Quotient.inductionOn q fun ρ => ?_⟩
  have h := ((mem_centralHolonomyVariety_iff _ _).mp ρ.2).1
  rw [show surfaceWord 0 = [] by simp [surfaceWord], ← FreeGroup.one_eq_mk, map_one] at h
  have h' := congrArg (fun A : Matrix.specialUnitaryGroup (Fin 2) ℂ =>
    (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
  simp only [hc] at h'
  norm_num at h'

theorem conj_mem_centreAut (g : ℕ) (h : SurfaceGroupExtension g) :
    MulAut.conj h ∈ SurfaceGroupExtension.centreAut g := by
  rw [MulAction.mem_stabilizer_iff, MulAut.smul_def, MulAut.conj_apply,
    Subgroup.mem_center_iff.mp (centre_mem_center g) h, mul_inv_cancel_right]

def innerCentreAut (g : ℕ) (h : SurfaceGroupExtension g) : SurfaceGroupExtension.centreAut g :=
  ⟨MulAut.conj h, conj_mem_centreAut g h⟩

theorem innerCentreAut_smul {g : ℕ} {G : Type*} [Group G] {d : Subgroup.center G}
    (h : SurfaceGroupExtension g) (ρ : centralHolonomyVariety g G d) :
    innerCentreAut g h • ρ = (ConjAct.toConjAct (PresentedGroup.toGroup ρ.2.1 h))⁻¹ • ρ := by
  refine Subtype.ext <| funext fun o => ?_
  change PresentedGroup.toGroup ρ.2.1 ((MulAut.conj h)⁻¹ (PresentedGroup.of o)) =
    ConjAct.ofConjAct (ConjAct.toConjAct (PresentedGroup.toGroup ρ.2.1 h))⁻¹ * ρ.1 o *
      (ConjAct.ofConjAct (ConjAct.toConjAct (PresentedGroup.toGroup ρ.2.1 h))⁻¹)⁻¹
  rw [MulAut.conj_inv_apply, map_mul, map_mul, map_inv, PresentedGroup.toGroup.of,
    ConjAct.ofConjAct_inv, ConjAct.ofConjAct_toConjAct, inv_inv]

theorem centreAut_smul_mk {g : ℕ} {G : Type*} [Group G] {d : Subgroup.center G}
    (φ : SurfaceGroupExtension.centreAut g) (ρ : centralHolonomyVariety g G d) :
    (φ • Quotient.mk'' ρ : MulAction.orbitRel.Quotient (ConjAct G) (centralHolonomyVariety g G d)) =
      Quotient.mk'' (φ • ρ) := rfl

theorem innerCentreAut_smul_moduli (g n : ℕ) (d : ZMod n) (h : SurfaceGroupExtension g)
    (q : SpecialUnitaryModuli g n d) : innerCentreAut g h • q = q := by
  induction q using Quotient.inductionOn' with
  | h ρ => exact Quotient.sound' ⟨_, (innerCentreAut_smul h ρ).symm⟩

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {L : M → Type*} [TopologicalSpace (TotalSpace ℂ L)] [∀ x, NormedAddCommGroup (L x)]
  [∀ x, InnerProductSpace ℂ (L x)] [FiberBundle ℂ L] [VectorBundle ℝ ℂ L] [IsManifold I ∞ M]
  [ContMDiffVectorBundle ∞ ℂ L I] {Ω : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}

theorem prequantum_inner_curvature (P : PrequantumConnection I L Ω) (σ : Π x, L x)
    (X Y : Π x : M, TangentSpace I x)
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun x => TotalSpace.mk' ℂ x (σ x))
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    ⟪σ x, P.cov (fun y => P.cov σ y (Y y)) x (X x) - P.cov (fun y => P.cov σ y (X y)) x (Y x) -
      P.cov σ x (mlieBracket I X Y x)⟫_ℂ = -(Complex.I * Ω x (X x) (Y x)) * (‖σ x‖ : ℂ) ^ 2 := by
  rw [P.curvature σ X Y hσ hX hY x, inner_smul_right, inner_self_eq_norm_sq_to_K]
  rfl

theorem prequantum_antisymm (P : PrequantumConnection I L Ω) (σ : Π x, L x)
    (X Y : Π x : M, TangentSpace I x)
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun x => TotalSpace.mk' ℂ x (σ x))
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) (hσx : σ x ≠ 0) :
    Ω x (X x) (Y x) = -Ω x (Y x) (X x) := by
  have h1 := P.curvature σ X Y hσ hX hY x
  have h2 := P.curvature σ Y X hσ hY hX x
  have hb : mlieBracket I Y X x = -mlieBracket I X Y x := by
    rw [mlieBracket_swap]; rfl
  rw [hb, map_neg] at h2
  have h3 : (-(Complex.I * (Ω x (X x) (Y x) : ℂ)) + -(Complex.I * (Ω x (Y x) (X x) : ℂ))) •
      σ x = 0 := by
    rw [add_smul, ← h1, ← h2]; abel
  rcases smul_eq_zero.mp h3 with h | h
  · have h4 : Complex.I * ((Ω x (X x) (Y x) + Ω x (Y x) (X x) : ℝ) : ℂ) = 0 := by
      push_cast; linear_combination -h
    rcases mul_eq_zero.mp h4 with h5 | h5
    · exact absurd h5 Complex.I_ne_zero
    · have := Complex.ofReal_eq_zero.mp h5; linarith
  · exact absurd h hσx

theorem isEmpty_prequantumConnection (σ : Π x, L x) (X Y : Π x : M, TangentSpace I x)
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun x => TotalSpace.mk' ℂ x (σ x))
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) (hσx : σ x ≠ 0)
    (hΩ : Ω x (X x) (Y x) ≠ -Ω x (Y x) (X x)) : IsEmpty (PrequantumConnection I L Ω) :=
  ⟨fun P => hΩ (prequantum_antisymm P σ X Y hσ hX hY x hσx)⟩

theorem prequantum_curvature_source
    (om : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (P : PrequantumConnection I L ((-(1 / (2 * π))) • om)) (σ : Π x, L x)
    (X Y : Π x : M, TangentSpace I x)
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun x => TotalSpace.mk' ℂ x (σ x))
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    P.cov (fun y => P.cov σ y (Y y)) x (X x) - P.cov (fun y => P.cov σ y (X y)) x (Y x) -
      P.cov σ x (mlieBracket I X Y x) = ((Complex.I / (2 * π)) * om x (X x) (Y x)) • σ x := by
  rw [P.curvature σ X Y hσ hX hY x, Pi.smul_apply, smul_apply,
    smul_apply, smul_eq_mul]
  congr 1
  push_cast
  ring

omit [IsManifold I ∞ M] in
theorem prequantum_factor_source
    (om : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M)
    (v w : TangentSpace I x) :
    -(Complex.I * ((-(1 / (2 * π))) • om) x v w) = Complex.I / (2 * π) * om x v w := by
  rw [Pi.smul_apply, smul_apply, smul_apply, smul_eq_mul]
  push_cast
  ring

omit [VectorBundle ℝ ℂ L] [ContMDiffVectorBundle ∞ ℂ L I] in
theorem prequantum_curvature_law_iff_source (cov : CovariantDerivative I ℂ L)
    (om : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    (∀ (σ : Π x, L x) (X Y : Π x : M, TangentSpace I x),
      ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ (fun x => TotalSpace.mk' ℂ x (σ x)) →
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x, cov (fun y => cov σ y (Y y)) x (X x) -
        cov (fun y => cov σ y (X y)) x (Y x) - cov σ x (mlieBracket I X Y x) =
        (-(Complex.I * ((-(1 / (2 * π))) • om) x (X x) (Y x))) • σ x) ↔
    (∀ (σ : Π x, L x) (X Y : Π x : M, TangentSpace I x),
      ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ (fun x => TotalSpace.mk' ℂ x (σ x)) →
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x, cov (fun y => cov σ y (Y y)) x (X x) -
        cov (fun y => cov σ y (X y)) x (Y x) - cov σ x (mlieBracket I X Y x) =
        ((Complex.I / (2 * π)) * om x (X x) (Y x)) • σ x) := by
  have h : ∀ x (v w : TangentSpace I x),
      (-(Complex.I * ((-(1 / (2 * π))) • om) x v w) : ℂ) = (Complex.I / (2 * π)) * om x v w := by
    intro x v w
    rw [Pi.smul_apply, smul_apply, smul_apply,
      smul_eq_mul]
    push_cast
    ring
  refine forall_congr' fun σ => forall_congr' fun X => forall_congr' fun Y =>
    imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ =>
      forall_congr' fun x => ?_
  rw [h]

theorem mem_holomorphicSections_iff {Ω' : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (K : KahlerStructure I Ω) (P : PrequantumConnection I L Ω') (s : Π x, L x) :
    s ∈ holomorphicSections K P ↔
      ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ (fun x => TotalSpace.mk' ℂ x (s x)) ∧
      ∀ x v, P.cov s x v + Complex.I • P.cov s x (K.J x v) = 0 := by
  refine and_congr_right fun _ => forall_congr' fun x => forall_congr' fun v =>
    ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, smul_smul, I_mul_I, neg_one_smul, add_neg_cancel]
  · have h2 : Complex.I • (P.cov s x v + Complex.I • P.cov s x (K.J x v)) = 0 := by
      rw [h, smul_zero]
    rw [smul_add, smul_smul, I_mul_I, neg_one_smul, add_neg_eq_zero] at h2
    exact h2.symm

theorem zero_mem_holomorphicSections
    {Ω' : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (K : KahlerStructure I Ω) (P : PrequantumConnection I L Ω') :
    (0 : Π x, L x) ∈ holomorphicSections K P := by
  refine ⟨contMDiff_zeroSection ℝ L, fun x v => ?_⟩
  rw [P.cov.zero]
  simp only [Pi.zero_apply, zero_apply, smul_zero]

theorem holomorphicSections_smul
    {Ω' : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (K : KahlerStructure I Ω) (P : PrequantumConnection I L Ω') (c : ℂ) (s : Π x, L x)
    (hs : s ∈ holomorphicSections K P) : c • s ∈ holomorphicSections K P := by
  obtain ⟨hsm, hhol⟩ := hs
  refine ⟨P.contMDiff_smul c s hsm, fun x v => ?_⟩
  rw [P.cov_smul c s hsm, P.cov_smul c s hsm, hhol, smul_comm]

theorem kahlerStructure_antisymm (K : KahlerStructure I Ω) (x : M) (v w : TangentSpace I x) :
    Ω x v w = -Ω x w v := by
  rw [← K.symplecticForm_apply, ← K.symplecticForm_apply]
  have hs : ![v, w] ∘ Equiv.swap 0 1 = ![w, v] := by
    ext i; fin_cases i <;> rfl
  have hsw : K.symplecticForm.toFun x (![v, w] ∘ Equiv.swap 0 1) =
      -K.symplecticForm.toFun x ![v, w] :=
    (K.symplecticForm.toFun x).toAlternatingMap.map_swap _ (by decide)
  rw [← hs, hsw, neg_neg]

theorem ddc_const (K : KahlerStructure I Ω) (c : ℝ) (X Y : Π x : M, TangentSpace I x)
    (x : M) : ddc K (fun _ => c) X Y x = 0 := by
  have key : ∀ a b e : ℝ, a = 0 → b = 0 → e = 0 → a - b - e = 0 := by
    intro a b e ha hb he; rw [ha, hb, he]; ring
  have h0 : ∀ y : M, mfderiv I 𝓘(ℝ, ℝ) (fun _ : M => c) y = 0 := fun y => mfderiv_const ..
  have hz : ∀ (y : M) (v : TangentSpace I y),
      (-(mfderiv I 𝓘(ℝ, ℝ) (fun _ : M => c) y) v : ℝ) = 0 := by
    intro y v; rw [h0]; exact neg_zero
  have hG : ∀ G : M → ℝ, G = (fun _ => 0) → ∀ v : TangentSpace I x,
      (mfderiv I 𝓘(ℝ, ℝ) G x v : ℝ) = 0 := by
    rintro G rfl v; rw [mfderiv_const]; rfl
  exact key _ _ _ (hG _ (funext fun y => hz y _) _) (hG _ (funext fun y => hz y _) _) (hz x _)

variable [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

omit [IsManifold I ∞ M] in
/-- On a manifold that countably many charts cover, `liouvilleVolume Ω` is the measure with the
density of `Ω` in every chart, whenever there is one. -/
theorem liouvilleVolume_eq [LindelofSpace M] (vol : LiouvilleMeasure I Ω) :
    liouvilleVolume Ω = vol.μ :=
  le_antisymm (iSup_le fun vol' => (Measure.ext_of_map_extChartAt I fun x =>
    (vol'.map_chart x).trans (vol.map_chart x).symm).le)
    (le_iSup (fun v : LiouvilleMeasure I Ω => v.μ) vol)

omit [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L] [VectorBundle ℝ ℂ L] [IsManifold I ∞ M]
  [ContMDiffVectorBundle ∞ ℂ L I] in
/-- The `L²` pairing is the integral of the fibrewise pairing for the Liouville measure. -/
theorem l2Inner_eq_integral [LindelofSpace M] (vol : LiouvilleMeasure I Ω) (s t : Π x, L x) :
    l2Inner Ω s t = ∫ x, ⟪s x, t x⟫_ℂ ∂vol.μ := by
  rw [l2Inner, liouvilleVolume_eq vol]

omit [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L] [VectorBundle ℝ ℂ L] [IsManifold I ∞ M]
  [ContMDiffVectorBundle ∞ ℂ L I] in
theorem l2Inner_smul_right (s t : Π x, L x) (c : ℂ) :
    l2Inner Ω s (c • t) = c * l2Inner Ω s t := by
  simp only [l2Inner, Pi.smul_apply, inner_smul_right]
  exact integral_const_mul c _

omit [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L] [VectorBundle ℝ ℂ L] [IsManifold I ∞ M]
  [ContMDiffVectorBundle ∞ ℂ L I] in
theorem l2Inner_self_re_nonneg (s : Π x, L x) : 0 ≤ (l2Inner Ω s s).re := by
  unfold l2Inner
  show 0 ≤ RCLike.re (∫ x, ⟪s x, s x⟫_ℂ ∂(liouvilleVolume Ω))
  by_cases hi : Integrable (fun x => ⟪s x, s x⟫_ℂ) (liouvilleVolume Ω)
  · rw [← integral_re hi]
    exact integral_nonneg fun x => inner_self_nonneg
  · rw [integral_undef hi]
    simp

omit [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L] [VectorBundle ℝ ℂ L] [IsManifold I ∞ M]
  [ContMDiffVectorBundle ∞ ℂ L I] in
theorem l2Inner_zero_left (t : Π x, L x) : l2Inner Ω 0 t = 0 := by
  simp only [l2Inner, Pi.zero_apply, inner_zero_left, integral_zero]

theorem isRicciPotential_add_const (K : KahlerStructure I Ω) (vol : LiouvilleMeasure I Ω) (n : ℕ)
    (ric : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (F : M → ℝ) (c : ℝ)
    [IsFiniteMeasure vol.μ] (hint : Integrable F vol.μ) (hF : IsRicciPotential K vol n ric F)
    (hG : IsRicciPotential K vol n ric (F + fun _ => c)) : ∫ _x, c ∂vol.μ = 0 := by
  have h := hG.integral_eq_zero
  simp only [Pi.add_apply] at h
  rwa [integral_add hint (integrable_const c), hF.integral_eq_zero, zero_add] at h

theorem ric_sub_eq_ddc (K : KahlerStructure I Ω) (vol : LiouvilleMeasure I Ω) (n : ℕ)
    (ric : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (F : M → ℝ)
    (hF : IsRicciPotential K vol n ric F) (X Y : Π x : M, TangentSpace I x)
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    ric x (X x) (Y x) - 2 * n * Ω x (X x) (Y x) = ddc K F X Y x := by
  rw [hF.ric_eq X Y hX hY x, add_sub_cancel_left]

theorem ric_eq_of_isRicciPotential_zero (K : KahlerStructure I Ω) (vol : LiouvilleMeasure I Ω)
    (n : ℕ) (ric : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (h : IsRicciPotential K vol n ric fun _ => 0) (X Y : Π x : M, TangentSpace I x)
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    ric x (X x) (Y x) = 2 * n * Ω x (X x) (Y x) := by
  have := h.ric_eq X Y hX hY x
  rwa [ddc_const, add_zero] at this

end FlatConnection.SUnModuli.Sanity

namespace FlatConnection.SUnModuli.Sanity.FubiniStudy

def fsDensity (z : ℂ) : ℝ := 2 / (1 + ‖z‖ ^ 2) ^ 2
lemma fsDensity_pos (z : ℂ) : 0 < fsDensity z := by unfold fsDensity; positivity
def mulI : ℂ →L[ℝ] ℂ := Complex.I • ContinuousLinearMap.id ℝ ℂ
@[simp] lemma mulI_apply (v : ℂ) : mulI v = Complex.I * v := rfl
def fsFormC (z : ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  fsDensity z • (innerSL ℝ (E := ℂ)).comp mulI
def fsForm (z : ℂ) : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℝ := fsFormC z
lemma fsForm_apply (z v w : ℂ) :
    fsFormC z v w = fsDensity z * (v.re * w.im - v.im * w.re) := by
  change fsDensity z * ⟪Complex.I * v, w⟫_ℝ = _
  rw [Complex.inner]
  simp only [map_mul, conj_I, mul_re, mul_im, conj_re, conj_im, neg_re, neg_im, I_re, I_im]; ring

def fsS (z : ℂ) : ℝ := 1 + ‖z‖ ^ 2

lemma fsS_pos (z : ℂ) : 0 < fsS z := by unfold fsS; positivity

lemma fsS_eq (z : ℂ) : fsS z = 1 + z.re ^ 2 + z.im ^ 2 := by
  rw [fsS, Complex.sq_norm, Complex.normSq_apply]; ring

lemma hasFDerivAt_fsS (z : ℂ) :
    HasFDerivAt fsS (2 • (innerSL ℝ z).comp (ContinuousLinearMap.id ℝ ℂ)) z :=
  ((hasFDerivAt_id z).norm_sq).const_add 1

lemma fsS_deriv_apply (z v : ℂ) :
    (2 • (innerSL ℝ z).comp (ContinuousLinearMap.id ℝ ℂ)) v = 2 * (z.re * v.re + z.im * v.im) := by
  simp [Complex.inner, mul_re, conj_re, conj_im]; ring

lemma contDiff_fsS : ContDiff ℝ ∞ fsS := contDiff_const.add (contDiff_norm_sq ℝ)

lemma hasFDerivAt_fsDensity (z : ℂ) : HasFDerivAt fsDensity
    (((0 * fsS z ^ 2 - 2 * (↑2 * fsS z ^ (2 - 1))) / (fsS z ^ 2) ^ 2) •
      (2 • (innerSL ℝ z).comp (ContinuousLinearMap.id ℝ ℂ))) z :=
  ((hasDerivAt_const (fsS z) (2 : ℝ)).div (hasDerivAt_pow 2 (fsS z))
    (pow_ne_zero 2 (fsS_pos z).ne')).comp_hasFDerivAt z (hasFDerivAt_fsS z)

lemma fderiv_fsDensity_apply (z v : ℂ) :
    fderiv ℝ fsDensity z v = -8 * (z.re * v.re + z.im * v.im) / fsS z ^ 3 := by
  rw [(hasFDerivAt_fsDensity z).fderiv, smul_apply, fsS_deriv_apply,
    smul_eq_mul]
  have := (fsS_pos z).ne'
  field_simp
  ring

def fsA (z : ℂ) : ℂ := (-2 / fsS z) • conj z

lemma hasFDerivAt_fsA (z : ℂ) : HasFDerivAt fsA
    ((-2 / fsS z) • conjCLE.toContinuousLinearMap +
      ((((0 * fsS z - -2 * 1) / fsS z ^ 2) •
        (2 • (innerSL ℝ z).comp (ContinuousLinearMap.id ℝ ℂ))).smulRight (conj z))) z :=
  (((hasDerivAt_const (fsS z) (-2 : ℝ)).div (hasDerivAt_id' (fsS z))
    (fsS_pos z).ne').comp_hasFDerivAt z (hasFDerivAt_fsS z)).smul
      conjCLE.toContinuousLinearMap.hasFDerivAt

lemma fderiv_fsA_apply (z v : ℂ) :
    fderiv ℝ fsA z v = ((-2 / fsS z : ℝ) : ℂ) * conj v +
      ((4 * (z.re * v.re + z.im * v.im) / fsS z ^ 2 : ℝ) : ℂ) * conj z := by
  rw [(hasFDerivAt_fsA z).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearEquiv.coe_coe, conjCLE_apply, Complex.real_smul, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    Complex.inner, mul_re, conj_re, conj_im, nsmul_eq_mul]
  have := (fsS_pos z).ne'
  push_cast
  field_simp
  ring

lemma contDiff_fsA : ContDiff ℝ ∞ fsA :=
  (contDiff_const.div contDiff_fsS fun z => (fsS_pos z).ne').smul
    conjCLE.toContinuousLinearMap.contDiff

lemma differentiableAt_of_mdifferentiableAt {σ : Π z : ℂ, TangentSpace 𝓘(ℝ, ℂ) z} {x : ℂ}
    (h : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent
      (fun z => (⟨z, σ z⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ)) x) : DifferentiableAt ℝ σ x := by
  have h' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => σ z) x :=
    ((contMDiff_snd_tangentBundle_modelSpace ℂ 𝓘(ℝ, ℂ) (n := 1)).mdifferentiableAt
      (by norm_num)).comp x h
  exact mdifferentiableAt_iff_differentiableAt.mp h'

lemma lieBracketWithin_univ_apply (X Y : ℂ → ℂ) (x : ℂ) :
    lieBracketWithin ℝ X Y .univ x = fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x) := by
  simp only [lieBracketWithin_univ, lieBracket_eq]

lemma mlieBracket_apply (X Y : Π z : ℂ, TangentSpace 𝓘(ℝ, ℂ) z) (x : ℂ) :
    mlieBracket 𝓘(ℝ, ℂ) X Y x = fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x) := by
  simp only [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
  exact lieBracketWithin_univ_apply X Y x

def fsCovFun (σ : ℂ → ℂ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  fderiv ℝ σ z + (fsA z * σ z) • ContinuousLinearMap.id ℝ ℂ

lemma fsCovFun_apply (σ : ℂ → ℂ) (z v : ℂ) :
    fsCovFun σ z v = fderiv ℝ σ z v + fsA z * σ z * v := by
  simp [fsCovFun]

lemma fsCovFun_add {σ σ' : ℂ → ℂ} {x : ℂ} (hσ : DifferentiableAt ℝ σ x)
    (hσ' : DifferentiableAt ℝ σ' x) : fsCovFun (σ + σ') x = fsCovFun σ x + fsCovFun σ' x := by
  ext v
  rw [add_apply, fsCovFun_apply, fsCovFun_apply, fsCovFun_apply, fderiv_add hσ hσ']
  simp only [add_apply, Pi.add_apply]
  ring

lemma mvfderiv_eq_fderiv (g : ℂ → ℝ) (x : ℂ) : mvfderiv 𝓘(ℝ, ℂ) g x = fderiv ℝ g x := by
  unfold mvfderiv
  rw [mfderiv_eq_fderiv]
  rfl

lemma fsCovFun_smul {σ : ℂ → ℂ} {g : ℂ → ℝ} {x : ℂ} (hσ : DifferentiableAt ℝ σ x)
    (hg : DifferentiableAt ℝ g x) :
    let dg : ℂ →L[ℝ] ℝ := mvfderiv 𝓘(ℝ, ℂ) g x
    fsCovFun (g • σ) x = g x • fsCovFun σ x + dg.smulRight (σ x) := by
  intro dg
  ext v
  rw [show dg = fderiv ℝ g x from mvfderiv_eq_fderiv g x, add_apply, fsCovFun_apply,
    smul_apply, fsCovFun_apply, fderiv_smul hg hσ]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Complex.real_smul]
  rw [show (g • σ) x = ((g x : ℝ) : ℂ) * σ x from Complex.real_smul]
  ring

def fsCov : CovariantDerivative 𝓘(ℝ, ℂ) ℂ (TangentSpace 𝓘(ℝ, ℂ) : ℂ → Type _) where
  toFun := fsCovFun
  isCovariantDerivativeOnUniv :=
    { add := fun hσ hσ' _ => fsCovFun_add (differentiableAt_of_mdifferentiableAt hσ)
        (differentiableAt_of_mdifferentiableAt hσ')
      leibniz := fun hσ hg _ => fsCovFun_smul (differentiableAt_of_mdifferentiableAt hσ)
        (mdifferentiableAt_iff_differentiableAt.mp hg) }

lemma fsDensity_eq (z : ℂ) : fsDensity z = 2 / fsS z ^ 2 := rfl

lemma fderiv_fsForm_apply {Y Z : ℂ → ℂ} {x : ℂ} (hY : DifferentiableAt ℝ Y x)
    (hZ : DifferentiableAt ℝ Z x) (v : ℂ) :
    fderiv ℝ (fun y => fsFormC y (Y y) (Z y)) x v =
      fderiv ℝ fsDensity x v * ((Y x).re * (Z x).im - (Y x).im * (Z x).re) +
      fsDensity x * ((fderiv ℝ Y x v).re * (Z x).im - (fderiv ℝ Y x v).im * (Z x).re +
        ((Y x).re * (fderiv ℝ Z x v).im - (Y x).im * (fderiv ℝ Z x v).re)) := by
  have h := (hasFDerivAt_fsDensity x).differentiableAt.hasFDerivAt.mul
    ((hY.hasFDerivAt.const_mul Complex.I).inner ℝ hZ.hasFDerivAt)
  rw [show (fun y => fsFormC y (Y y) (Z y)) = fsDensity * fun y => ⟪Complex.I * Y y, Z y⟫_ℝ
    from rfl, h.fderiv]
  simp [Complex.inner, mul_re, mul_im]
  ring

lemma fs_closed {X Y Z : ℂ → ℂ} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y)
    (hZ : ContDiff ℝ ∞ Z) (x : ℂ) :
    fderiv ℝ (fun y => fsFormC y (Y y) (Z y)) x (X x) -
      fderiv ℝ (fun y => fsFormC y (X y) (Z y)) x (Y x) +
      fderiv ℝ (fun y => fsFormC y (X y) (Y y)) x (Z x) -
      fsFormC x (fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x)) (Z x) +
      fsFormC x (fderiv ℝ Z x (X x) - fderiv ℝ X x (Z x)) (Y x) -
      fsFormC x (fderiv ℝ Z x (Y x) - fderiv ℝ Y x (Z x)) (X x) = 0 := by
  have dX := hX.differentiable (by simp) x
  have dY := hY.differentiable (by simp) x
  have dZ := hZ.differentiable (by simp) x
  rw [fderiv_fsForm_apply dY dZ, fderiv_fsForm_apply dX dZ, fderiv_fsForm_apply dX dY]
  simp only [fsForm_apply, fderiv_fsDensity_apply, sub_re, sub_im]
  ring

lemma fs_metric {Y Z : ℂ → ℂ} {x : ℂ} (hY : DifferentiableAt ℝ Y x)
    (hZ : DifferentiableAt ℝ Z x) (v : ℂ) :
    fderiv ℝ (fun y => fsFormC y (Y y) (Complex.I * Z y)) x v =
      fsFormC x (fsCovFun Y x v) (Complex.I * Z x) +
        fsFormC x (Y x) (Complex.I * fsCovFun Z x v) := by
  have hIZ : DifferentiableAt ℝ (fun y => Complex.I * Z y) x :=
    (differentiableAt_const _).mul hZ
  have hD : fderiv ℝ (fun y => Complex.I * Z y) x v = Complex.I * fderiv ℝ Z x v := by
    rw [fderiv_const_mul hZ]; rfl
  rw [fderiv_fsForm_apply hY hIZ, hD, fsForm_apply, fsForm_apply, fsCovFun_apply,
    fsCovFun_apply, fderiv_fsDensity_apply, fsDensity_eq]
  have := (fsS_pos x).ne'
  simp only [fsA, Complex.real_smul, mul_re, mul_im, add_re, add_im, I_re, I_im, ofReal_re,
    ofReal_im, conj_re, conj_im]
  field_simp
  ring

lemma fs_covJ {Y : ℂ → ℂ} {x : ℂ} (hY : DifferentiableAt ℝ Y x) (v : ℂ) :
    fsCovFun (fun y => Complex.I * Y y) x v = Complex.I * fsCovFun Y x v := by
  rw [fsCovFun_apply, fsCovFun_apply, fderiv_const_mul hY]
  simp only [smul_apply, smul_eq_mul]
  ring

lemma fs_torsion (X Y : ℂ → ℂ) (x : ℂ) :
    fsCovFun Y x (X x) - fsCovFun X x (Y x) = fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x) := by
  rw [fsCovFun_apply, fsCovFun_apply]
  ring

lemma fs_contDiff_cov {X Y : ℂ → ℂ} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ fun y => fsCovFun Y y (X y) := by
  simp only [fsCovFun_apply]
  exact ((contDiff_infty_iff_fderiv.mp hY).2.clm_apply hX).add ((contDiff_fsA.mul hY).mul hX)

lemma fderiv_cov_apply {Y Z : ℂ → ℂ} (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z) (x v : ℂ) :
    fderiv ℝ (fun y => fsCovFun Z y (Y y)) x v =
      fderiv ℝ (fderiv ℝ Z) x v (Y x) + fderiv ℝ Z x (fderiv ℝ Y x v) +
      (fderiv ℝ fsA x v * Z x * Y x + fsA x * fderiv ℝ Z x v * Y x +
        fsA x * Z x * fderiv ℝ Y x v) := by
  have hZ' : DifferentiableAt ℝ (fderiv ℝ Z) x :=
    (contDiff_infty_iff_fderiv.mp hZ).2.differentiable (by simp) x
  have hY1 := hY.differentiable (by simp) x
  have hZ1 := hZ.differentiable (by simp) x
  have hA := contDiff_fsA.differentiable (by simp) x
  have h := (hZ'.hasFDerivAt.clm_apply hY1.hasFDerivAt).add
    ((hA.hasFDerivAt.mul hZ1.hasFDerivAt).mul hY1.hasFDerivAt)
  simp only [fsCovFun_apply]
  rw [show (fun y => fderiv ℝ Z y (Y y) + fsA y * Z y * Y y) =
    (fun y => fderiv ℝ Z y (Y y)) + fsA * Z * Y from rfl, h.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    smul_apply, smul_eq_mul, Pi.mul_apply]
  ring

def fsR (x : ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  let B := (ContinuousLinearMap.mul ℝ ℂ).comp (fderiv ℝ fsA x)
  (ContinuousLinearMap.compL ℝ ℂ ℂ (ℂ →L[ℝ] ℂ) (ContinuousLinearMap.mul ℝ ℂ)).comp (B - B.flip)

lemma fsR_apply (x u v w : ℂ) :
    fsR x u v w = (fderiv ℝ fsA x u * v - fderiv ℝ fsA x v * u) * w := by
  simp only [fsR, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']

lemma fs_R_apply {X Y Z : ℂ → ℂ} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y)
    (hZ : ContDiff ℝ ∞ Z) (x : ℂ) :
    fsR x (X x) (Y x) (Z x) = fsCovFun (fun y => fsCovFun Z y (Y y)) x (X x) -
      fsCovFun (fun y => fsCovFun Z y (X y)) x (Y x) -
      fsCovFun Z x (fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x)) := by
  have hs := (hZ.contDiffAt (x := x)).isSymmSndFDerivAt
    (by simp only [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out) (X x) (Y x)
  rw [fsR_apply, fsCovFun_apply, fsCovFun_apply, fsCovFun_apply, fderiv_cov_apply hY hZ,
    fderiv_cov_apply hX hZ, map_sub]
  simp only [fsCovFun_apply]
  linear_combination -hs

lemma nijenhuis_mulI (X Y : ℂ → ℂ) (x : ℂ) :
    lieBracketWithin ℝ (fun y => Complex.I * X y) (fun y => Complex.I * Y y) .univ x -
      Complex.I * lieBracketWithin ℝ (fun y => Complex.I * X y) Y .univ x -
      Complex.I * lieBracketWithin ℝ X (fun y => Complex.I * Y y) .univ x -
      lieBracketWithin ℝ X Y .univ x = 0 := by
  have h (Z : ℂ → ℂ) : fderiv ℝ (fun y => Complex.I * Z y) x = Complex.I • fderiv ℝ Z x := by
    rw [show (fun y => Complex.I * Z y) = Complex.I • Z from rfl, fderiv_const_smul_field]; rfl
  simp only [lieBracketWithin_univ, lieBracket_eq, h, smul_apply, smul_eq_mul]
  linear_combination (fderiv ℝ X x (Y x) - fderiv ℝ Y x (X x)) * I_mul_I

attribute [local instance] Complex.finrank_real_complex_fact

def areaForm : ℂ [⋀^Fin 2]→L[ℝ] ℝ :=
  Complex.orientation.volumeForm.mkContinuous 1 fun m => by
    simpa only [Real.norm_eq_abs, one_mul] using Complex.orientation.abs_volumeForm_apply_le m

lemma areaForm_apply (v w : ℂ) : areaForm ![v, w] = v.re * w.im - v.im * w.re := by
  change Complex.orientation.volumeForm ![v, w] = _
  rw [← Complex.orientation.areaForm_to_volumeForm, Complex.areaForm]
  simp only [mul_im, conj_re, conj_im]; ring

lemma alternating_three_eq_zero (f : ℂ [⋀^Fin 3]→L[ℝ] ℝ) : f = 0 := by
  ext v
  have hv : ¬ LinearIndependent ℝ v := fun h => by
    have := h.fintype_card_le_finrank
    rw [Complex.finrank_real_complex, Fintype.card_fin] at this
    omega
  exact f.toAlternatingMap.map_linearDependent v hv

lemma contDiff_fsDensity : ContDiff ℝ ∞ fsDensity :=
  contDiff_const.div (contDiff_fsS.pow 2) fun z => pow_ne_zero 2 (fsS_pos z).ne'

def fsSymplectic : SymplecticForm 𝓘(ℝ, ℂ) ℂ where
  toFun z := fsDensity z • areaForm
  contDiffWithinAt x := by
    have h : Manifold.localTwoForm 𝓘(ℝ, ℂ) ℂ (fun z => fsDensity z • areaForm) x =
        fun y => fsDensity y • areaForm := by
      funext y
      have hm : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x).symm y =
          ContinuousLinearMap.id ℝ ℂ := by
        rw [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe]
        exact mfderiv_id
      simp only [Manifold.localTwoForm, modelWithCornersSelf_coe, Set.range_id,
        mfderivWithin_univ, hm]
      rfl
    rw [h]
    exact (contDiff_fsDensity.smul contDiff_const).contDiffWithinAt
  closed x := alternating_three_eq_zero _
  nondegenerate x (v : ℂ) hv := by
    have h := hv (Complex.I * v)
    change fsDensity x * areaForm ![v, Complex.I * v] = 0 at h
    rw [areaForm_apply] at h
    simp only [mul_re, mul_im, I_re, I_im, zero_mul, one_mul, zero_sub, zero_add] at h
    have hd := fsDensity_pos x
    have h2 : v.re ^ 2 + v.im ^ 2 = 0 := by
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h hd.ne'
      · linear_combination h
    show v = (0 : ℂ)
    exact Complex.ext (by rw [zero_re]; nlinarith [sq_nonneg v.re, sq_nonneg v.im])
      (by rw [zero_im]; nlinarith [sq_nonneg v.re, sq_nonneg v.im])

def fsKahler : KahlerStructure 𝓘(ℝ, ℂ) fsForm where
  J _ := mulI
  contMDiff_J X hX := by
    rw [contMDiff_vectorSpace_iff_contDiff] at hX ⊢
    exact mulI.contDiff.comp hX
  J_J x (v : ℂ) := by
    change Complex.I * (Complex.I * v) = -v
    rw [← mul_assoc, I_mul_I, neg_one_mul]
  symplecticForm := fsSymplectic
  symplecticForm_apply x (v w : ℂ) := by
    change fsDensity x • areaForm ![v, w] = fsFormC x v w
    rw [areaForm_apply, fsForm_apply, smul_eq_mul]
  Ω_J x (v w : ℂ) := by
    change fsFormC x (Complex.I * v) (Complex.I * w) = fsFormC x v w
    simp only [fsForm_apply, mul_re, mul_im, I_re, I_im]; ring
  Ω_pos x (v : ℂ) hv := by
    change 0 < fsFormC x v (Complex.I * v)
    rw [fsForm_apply]
    simp only [mul_re, mul_im, I_re, I_im]
    have : 0 < v.re ^ 2 + v.im ^ 2 := by
      have := Complex.normSq_pos.mpr (show v ≠ 0 from hv)
      rw [Complex.normSq_apply] at this; nlinarith
    have := fsDensity_pos x
    nlinarith [mul_pos this ‹0 < v.re ^ 2 + v.im ^ 2›]
  nijenhuis X Y hX hY x := by
    simp only [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
    exact nijenhuis_mulI X Y x

def fsKahlerConnection : KahlerConnection fsKahler where
  cov := fsCov
  contMDiff_cov X Y hX hY := by
    rw [contMDiff_vectorSpace_iff_contDiff] at hX hY ⊢
    exact fs_contDiff_cov hX hY
  torsion_eq_zero := by
    rw [CovariantDerivative.torsion_eq_zero_iff]
    intro X Y x _ _
    rw [mlieBracket_apply]
    exact fs_torsion X Y x
  cov_metric Y Z hY hZ x v := by
    rw [contMDiff_vectorSpace_iff_contDiff] at hY hZ
    rw [mfderiv_eq_fderiv]
    exact fs_metric (hY.differentiable (by simp) x) (hZ.differentiable (by simp) x) v
  cov_J Y hY x v := by
    rw [contMDiff_vectorSpace_iff_contDiff] at hY
    exact fs_covJ (hY.differentiable (by simp) x) v
  R := fsR
  R_apply X Y Z hX hY hZ x := by
    rw [contMDiff_vectorSpace_iff_contDiff] at hX hY hZ
    rw [mlieBracket_apply]
    exact fs_R_apply hX hY hZ x

lemma inner_sq_of_orthonormal (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℝ = 0) :
    (a.re * b.im - a.im * b.re) ^ 2 = 1 := by
  rw [Complex.inner] at hab
  simp only [mul_re, conj_re, conj_im] at hab
  have ha' : a.re ^ 2 + a.im ^ 2 = 1 := by
    have := Complex.sq_norm a; rw [ha, Complex.normSq_apply] at this; linarith
  have hb' : b.re ^ 2 + b.im ^ 2 = 1 := by
    have := Complex.sq_norm b; rw [hb, Complex.normSq_apply] at this; linarith
  linear_combination (b.re ^ 2 + b.im ^ 2) * ha' + hb' - (a.re * b.re + a.im * b.im) * hab

lemma det_fsForm (z : ℂ) :
    Matrix.det (fun i j => fsFormC z (stdOrthonormalBasis ℝ ℂ i) (stdOrthonormalBasis ℝ ℂ j)) =
      fsDensity z ^ 2 := by
  set b := stdOrthonormalBasis ℝ ℂ
  set e := finCongr Complex.finrank_real_complex
  refine (Matrix.det_reindex_self e (Matrix.of fun i j => fsFormC z (b i) (b j))).symm.trans ?_
  rw [Matrix.det_fin_two]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, fsForm_apply]
  have h := inner_sq_of_orthonormal (b (e.symm 0)) (b (e.symm 1)) (b.orthonormal.1 _)
    (b.orthonormal.1 _) (b.orthonormal.2 (by simp [e]))
  linear_combination fsDensity z ^ 2 * h

def fsLiouville : LiouvilleMeasure 𝓘(ℝ, ℂ) fsForm where
  μ := volume.withDensity fun z => ENNReal.ofReal (fsDensity z)
  map_chart x := by
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_source, PartialEquiv.refl_target,
      PartialEquiv.refl_coe, Measure.restrict_univ, Measure.map_id]
    congr 1
    funext y
    have hm : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x).symm y =
        ContinuousLinearMap.id ℝ ℂ := by
      rw [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe]
      exact mfderiv_id
    rw [← Real.sqrt_sq (fsDensity_pos y).le, ← det_fsForm y, hm]
    rfl

def fsRicci (z : ℂ) : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℝ :=
  (2 : ℝ) • fsForm z

lemma trace_eq_of_mul {A : ℂ →L[ℝ] ℂ} (c : ℂ) (hA : ∀ u, A u = c * u) :
    LinearMap.trace ℝ ℂ A = 2 * c.re := by
  rw [show (A : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ c from LinearMap.ext fun u => by simp [hA],
    ← Algebra.trace_apply, Algebra.trace_complex_apply]

theorem fsRicci_isRicciForm : IsRicciForm fsKahler fsRicci := by
  refine ⟨inferInstance, fsKahlerConnection, fun x (v : ℂ) (w : ℂ) => ?_⟩
  change 2 * fsFormC x v w = LinearMap.trace ℝ ℂ (mulI.comp (fsR x v w) : ℂ →L[ℝ] ℂ) / 2
  rw [trace_eq_of_mul (Complex.I * (fderiv ℝ fsA x v * w - fderiv ℝ fsA x w * v))
    (fun u => by
      change Complex.I * fsR x v w u = _
      rw [fsR_apply]
      ring)]
  rw [fsForm_apply, fderiv_fsA_apply, fderiv_fsA_apply, fsDensity_eq]
  have := (fsS_pos x).ne'
  simp only [mul_re, mul_im, sub_re, sub_im, add_re, add_im, I_re, I_im, ofReal_re, ofReal_im,
    conj_re, conj_im]
  rw [fsS_eq] at this ⊢
  field_simp
  ring

theorem fubiniStudy_isRicciPotential : IsRicciPotential fsKahler fsLiouville 1 fsRicci 0 where
  isRicciForm := fsRicci_isRicciForm
  contMDiff := contMDiff_const
  integral_eq_zero := integral_zero _ _
  ric_eq X Y _ _ x := by
    have h0 (y : ℂ) : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) (0 : ℂ → ℝ) y = 0 := mfderiv_const
    have h1 (Z : Π y : ℂ, TangentSpace 𝓘(ℝ, ℂ) y) :
        (fun y => -(mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) (0 : ℂ → ℝ) y) (fsKahler.J y (Z y))) = fun _ => 0 := by
      funext y; rw [h0]; exact neg_zero
    have hddc : ddc fsKahler 0 X Y x = 0 := by
      unfold ddc
      simp only []
      erw [h1 X, h1 Y, h0]
      change (0 : ℝ) - 0 - -0 = 0
      norm_num
    rw [hddc]
    simp [fsRicci]

theorem re_isRicciPotential :
    IsRicciPotential fsKahler fsLiouville 1 fsRicci fun z => z.re where
  isRicciForm := fsRicci_isRicciForm
  contMDiff := reCLM.contDiff.contMDiff
  integral_eq_zero := by
    change ∫ z, z.re ∂(volume.withDensity fun z => ENNReal.ofReal (fsDensity z)) = 0
    have hm : Measurable fun z : ℂ => ENNReal.ofReal (fsDensity z) := by
      unfold fsDensity; fun_prop
    rw [integral_withDensity_eq_integral_toReal_smul hm
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hodd : ∀ z : ℂ, (ENNReal.ofReal (fsDensity (-z))).toReal • (-z).re =
        -((ENNReal.ofReal (fsDensity z)).toReal • z.re) := fun z => by
      simp [fsDensity]
    have h := Measure.integral_comp_smul (volume : Measure ℂ)
      (fun z : ℂ => (ENNReal.ofReal (fsDensity z)).toReal • z.re) (-1 : ℝ)
    simp only [neg_one_smul, hodd, integral_neg, Complex.finrank_real_complex] at h
    norm_num at h
    simp only [smul_eq_mul]
    linarith
  ric_eq X Y hX hY x := by
    rw [contMDiff_vectorSpace_iff_contDiff] at hX hY
    have key (v : ℂ) : reCLM (mulI v) = -imCLM v := by simp
    have hD (y : ℂ) : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) (fun z : ℂ => z.re) y = reCLM := by
      rw [mfderiv_eq_fderiv]; exact reCLM.fderiv
    have hdc (Z : Π y : ℂ, TangentSpace 𝓘(ℝ, ℂ) y) :
        (fun y => -(mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) (fun z : ℂ => z.re) y) (fsKahler.J y (Z y))) =
          fun y => imCLM (Z y) := by
      funext y; rw [hD]; exact (congrArg Neg.neg (key (Z y))).trans (neg_neg _)
    have hI {Z : ℂ → ℂ} (hZ : ContDiff ℝ ∞ Z) (v : ℂ) :
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) (fun y => imCLM (Z y)) x v = imCLM (fderiv ℝ Z x v) := by
      rw [mfderiv_eq_fderiv, fderiv_fun_comp x imCLM.differentiableAt
        (hZ.differentiable (by simp) x), imCLM.fderiv]
      rfl
    have hddc : ddc fsKahler (fun z => z.re) X Y x = 0 := by
      unfold ddc
      simp only []
      erw [hdc X, hdc Y, hI hY, hI hX, mlieBracket_apply, hD x]
      change _ - _ - -(reCLM (mulI (_ - _))) = (0 : ℝ)
      rw [key, map_sub]
      ring
    rw [hddc]
    simp [fsRicci]

lemma mdifferentiableAt_trivial_iff {σ : Π z : ℂ, Trivial ℂ ℂ z} {x : ℂ} :
    MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (fun z => TotalSpace.mk' ℂ z (σ z)) x ↔
      DifferentiableAt ℝ (σ : ℂ → ℂ) x := by
  rw [mdifferentiableAt_section]
  simp [mdifferentiableAt_iff_differentiableAt]

lemma contMDiff_trivial_iff {n : WithTop ℕ∞} {σ : Π z : ℂ, Trivial ℂ ℂ z} :
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) n (fun z => TotalSpace.mk' ℂ z (σ z)) ↔
      ContDiff ℝ n (σ : ℂ → ℂ) := by
  refine ⟨fun h => contDiff_iff_contDiffAt.mpr fun x => ?_, fun h x => ?_⟩
  · simpa [contMDiffAt_iff_contDiffAt] using (contMDiffAt_section x).mp (h x)
  · exact (contMDiffAt_section x).mpr (by simpa [contMDiffAt_iff_contDiffAt] using h.contDiffAt)

def flatCov : CovariantDerivative 𝓘(ℝ, ℂ) ℂ (Trivial ℂ ℂ) where
  toFun σ x := fderiv ℝ (σ : ℂ → ℂ) x
  isCovariantDerivativeOnUniv :=
    { add := fun hσ hσ' _ => fderiv_add (mdifferentiableAt_trivial_iff.mp hσ)
        (mdifferentiableAt_trivial_iff.mp hσ')
      leibniz := fun {σ g x} hσ hg _ => by
        rw [mvfderiv_eq_fderiv]
        exact fderiv_smul (mdifferentiableAt_iff_differentiableAt.mp hg)
          (mdifferentiableAt_trivial_iff.mp hσ) }

instance flatCov_contMDiff : CovariantDerivative.ContMDiffCovariantDerivative flatCov ∞ := by
  refine ⟨⟨fun {σ} hσ => ?_⟩⟩
  rw [contMDiffOn_univ] at hσ ⊢
  intro x₀
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  simp [ContinuousLinearMap.inCoordinates]
  rw [contMDiff_trivial_iff] at hσ
  exact ((hσ.fderiv_right le_rfl).contMDiff.contMDiffAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => ContinuousLinearMap.comp_id _)

lemma fderiv_fderiv_clm_apply {σ Y : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ) (hY : ContDiff ℝ ∞ Y)
    (x v : ℂ) :
    fderiv ℝ (fun y => fderiv ℝ σ y (Y y)) x v =
      fderiv ℝ (fderiv ℝ σ) x v (Y x) + fderiv ℝ σ x (fderiv ℝ Y x v) := by
  have hσ' : DifferentiableAt ℝ (fderiv ℝ σ) x :=
    (contDiff_infty_iff_fderiv.mp hσ).2.differentiable (by simp) x
  rw [(hσ'.hasFDerivAt.clm_apply (hY.differentiable (by simp) x).hasFDerivAt).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  ring

lemma flat_inner {σ τ : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ) (hτ : ContDiff ℝ ∞ τ) (x v : ℂ) :
    fderiv ℝ (fun y => ⟪σ y, τ y⟫_ℂ) x v = ⟪fderiv ℝ σ x v, τ x⟫_ℂ + ⟪σ x, fderiv ℝ τ x v⟫_ℂ := by
  rw [((hσ.differentiable (by simp) x).hasFDerivAt.inner ℂ
    (hτ.differentiable (by simp) x).hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply]
  rw [add_comm]

lemma flat_curvature {σ X Y : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ) (hX : ContDiff ℝ ∞ X)
    (hY : ContDiff ℝ ∞ Y) (x : ℂ) :
    fderiv ℝ (fun y => fderiv ℝ σ y (Y y)) x (X x) -
      fderiv ℝ (fun y => fderiv ℝ σ y (X y)) x (Y x) -
      fderiv ℝ σ x (fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x)) = 0 := by
  have hs := (hσ.contDiffAt (x := x)).isSymmSndFDerivAt
    (by simp only [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out) (X x) (Y x)
  rw [fderiv_fderiv_clm_apply hσ hY, fderiv_fderiv_clm_apply hσ hX, map_sub]
  linear_combination hs

def flatPrequantumConnection : PrequantumConnection 𝓘(ℝ, ℂ) (Trivial ℂ ℂ) 0 where
  cov := flatCov
  contMDiff_cov := flatCov_contMDiff
  finrank_eq_one _ := Module.finrank_self ℂ
  contMDiff_smul c σ hσ := by
    rw [contMDiff_trivial_iff] at hσ ⊢
    exact hσ.const_smul c
  cov_smul c σ hσ x v := by
    rw [contMDiff_trivial_iff] at hσ
    change fderiv ℝ (c • (σ : ℂ → ℂ)) x v = c • fderiv ℝ (σ : ℂ → ℂ) x v
    rw [fderiv_const_smul (hσ.differentiable (by simp) x)]
    rfl
  contMDiff_inner σ τ hσ hτ := by
    rw [contMDiff_trivial_iff] at hσ hτ
    rw [contMDiff_iff_contDiff]
    exact hσ.inner ℂ hτ
  cov_inner σ τ hσ hτ x v := by
    rw [contMDiff_trivial_iff] at hσ hτ
    rw [mfderiv_eq_fderiv]
    exact flat_inner hσ hτ x v
  curvature σ X Y hσ hX hY x := by
    rw [contMDiff_trivial_iff] at hσ
    rw [contMDiff_vectorSpace_iff_contDiff] at hX hY
    rw [mlieBracket_apply]
    simp only [Pi.zero_apply, zero_apply, ofReal_zero, mul_zero, neg_zero,
      zero_smul]
    exact flat_curvature hσ hX hY x

theorem nonempty_prequantumConnection_trivial :
    Nonempty (PrequantumConnection 𝓘(ℝ, ℂ) (Trivial ℂ ℂ) 0) :=
  ⟨flatPrequantumConnection⟩

theorem one_mem_holomorphicSections :
    (fun _ => 1 : Π z : ℂ, Trivial ℂ ℂ z) ∈ holomorphicSections fsKahler flatPrequantumConnection :=
  ⟨contMDiff_trivial_iff.mpr contDiff_const, fun x v => by
    have h (w u : ℂ) : fderiv ℝ (fun _ : ℂ => (1 : ℂ)) x w =
        Complex.I • fderiv ℝ (fun _ : ℂ => (1 : ℂ)) x u := by simp
    exact h _ _⟩

theorem conj_not_mem_holomorphicSections :
    (fun z => conj z : Π z : ℂ, Trivial ℂ ℂ z) ∉
      holomorphicSections fsKahler flatPrequantumConnection := by
  rintro ⟨-, h⟩
  have h1 := h 0 (1 : ℂ)
  change fderiv ℝ (conjCLE : ℂ → ℂ) 0 (Complex.I * 1) =
    Complex.I • fderiv ℝ (conjCLE : ℂ → ℂ) 0 1 at h1
  rw [ContinuousLinearEquiv.fderiv] at h1
  simp only [ContinuousLinearEquiv.coe_coe, conjCLE_apply, mul_one, map_one, smul_eq_mul,
    conj_I] at h1
  have h2 := congrArg Complex.im h1
  simp at h2
  norm_num at h2

lemma fderiv_normSq_apply (y v : ℂ) :
    fderiv ℝ (fun z : ℂ => ‖z‖ ^ 2) y v = 2 * (y.re * v.re + y.im * v.im) := by
  have h : HasFDerivAt (fun z : ℂ => ‖z‖ ^ 2)
      (2 • (innerSL ℝ y).comp (ContinuousLinearMap.id ℝ ℂ)) y := (hasFDerivAt_id y).norm_sq
  rw [h.fderiv]
  exact fsS_deriv_apply y v

lemma ddc_normSq_aux :
    fderiv ℝ (fun y : ℂ => -fderiv ℝ (fun z : ℂ => ‖z‖ ^ 2) y (Complex.I * Complex.I)) 0 1 -
      fderiv ℝ (fun y : ℂ => -fderiv ℝ (fun z : ℂ => ‖z‖ ^ 2) y (Complex.I * 1)) 0 Complex.I -
      -fderiv ℝ (fun z : ℂ => ‖z‖ ^ 2) 0 (Complex.I * (fderiv ℝ (fun _ : ℂ => Complex.I) 0 1 -
        fderiv ℝ (fun _ : ℂ => (1 : ℂ)) 0 Complex.I)) = 4 := by
  have hY : (fun y : ℂ => -fderiv ℝ (fun z : ℂ => ‖z‖ ^ 2) y (Complex.I * Complex.I)) =
      ⇑((2 : ℝ) • reCLM) := by
    funext y
    rw [fderiv_normSq_apply]
    simp only [I_mul_I, neg_re, one_re, neg_im, one_im, smul_apply,
      reCLM_apply, smul_eq_mul]
    ring
  have hX : (fun y : ℂ => -fderiv ℝ (fun z : ℂ => ‖z‖ ^ 2) y (Complex.I * 1)) =
      ⇑((-2 : ℝ) • imCLM) := by
    funext y
    rw [fderiv_normSq_apply]
    simp only [mul_one, I_re, I_im, smul_apply, imCLM_apply, smul_eq_mul]
    ring
  rw [hY, hX, ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]
  simp
  norm_num

theorem ddc_normSq :
    ddc fsKahler (fun z : ℂ => ‖z‖ ^ 2) (fun _ => (1 : ℂ)) (fun _ => Complex.I) 0 = 4 := by
  have hb : mlieBracket 𝓘(ℝ, ℂ) (fun _ => (1 : ℂ)) (fun _ => Complex.I) (0 : ℂ) =
      fderiv ℝ (fun _ : ℂ => Complex.I) 0 1 - fderiv ℝ (fun _ : ℂ => (1 : ℂ)) 0 Complex.I :=
    mlieBracket_apply _ _ (0 : ℂ)
  unfold ddc
  simp only []
  erw [hb, mfderiv_eq_fderiv, mfderiv_eq_fderiv, mfderiv_eq_fderiv]
  simp only [mfderiv_eq_fderiv]
  exact ddc_normSq_aux

def planeFormC (ρ : ℂ → ℝ) (z : ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  ρ z • (innerSL ℝ (E := ℂ)).comp mulI

def planeForm (ρ : ℂ → ℝ) (z : ℂ) :
    TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℝ := planeFormC ρ z

lemma planeFormC_apply (ρ : ℂ → ℝ) (z v w : ℂ) :
    planeFormC ρ z v w = ρ z * (v.re * w.im - v.im * w.re) := by
  change ρ z * ⟪Complex.I * v, w⟫_ℝ = _
  rw [Complex.inner]
  simp only [map_mul, conj_I, mul_re, mul_im, conj_re, conj_im, neg_re, neg_im, I_re, I_im]; ring

lemma det_planeForm (ρ : ℂ → ℝ) (z : ℂ) :
    Matrix.det (fun i j =>
        planeFormC ρ z (stdOrthonormalBasis ℝ ℂ i) (stdOrthonormalBasis ℝ ℂ j)) =
      ρ z ^ 2 := by
  set b := stdOrthonormalBasis ℝ ℂ
  set e := finCongr Complex.finrank_real_complex
  refine (Matrix.det_reindex_self e
    (Matrix.of fun i j => planeFormC ρ z (b i) (b j))).symm.trans ?_
  rw [Matrix.det_fin_two]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, planeFormC_apply]
  have h := inner_sq_of_orthonormal (b (e.symm 0)) (b (e.symm 1)) (b.orthonormal.1 _)
    (b.orthonormal.1 _) (b.orthonormal.2 (by simp [e]))
  linear_combination ρ z ^ 2 * h

theorem liouvilleMeasure_plane (ρ : ℂ → ℝ) (μ : Measure ℂ) :
    (∃ vol : LiouvilleMeasure 𝓘(ℝ, ℂ) (planeForm ρ), vol.μ = μ) ↔
      μ = volume.withDensity fun z => ENNReal.ofReal |ρ z| := by
  have key : ∀ (ν : Measure ℂ) (x : ℂ),
      ((ν.restrict (extChartAt 𝓘(ℝ, ℂ) x).source).map (extChartAt 𝓘(ℝ, ℂ) x) =
        (volume.restrict (extChartAt 𝓘(ℝ, ℂ) x).target).withDensity fun y =>
          ENNReal.ofReal √(Matrix.det fun i j => planeForm ρ ((extChartAt 𝓘(ℝ, ℂ) x).symm y)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x).symm y (stdOrthonormalBasis ℝ ℂ i))
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x).symm y
              (stdOrthonormalBasis ℝ ℂ j)))) ↔
        ν = volume.withDensity fun z => ENNReal.ofReal |ρ z| := by
    intro ν x
    have hd : (fun y : ℂ => ENNReal.ofReal √(Matrix.det fun i j =>
        planeForm ρ ((extChartAt 𝓘(ℝ, ℂ) x).symm y)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x).symm y (stdOrthonormalBasis ℝ ℂ i))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x).symm y
            (stdOrthonormalBasis ℝ ℂ j)))) = fun z => ENNReal.ofReal |ρ z| := by
      funext y
      have hm : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x).symm y =
          ContinuousLinearMap.id ℝ ℂ := by
        rw [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe]
        exact mfderiv_id
      rw [← Real.sqrt_sq_eq_abs, ← det_planeForm ρ y, hm]
      rfl
    rw [hd]
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_source, PartialEquiv.refl_target,
      PartialEquiv.refl_coe, Measure.restrict_univ, Measure.map_id]
  constructor
  · rintro ⟨vol, rfl⟩
    exact (key vol.μ 0).mp (vol.map_chart 0)
  · intro h
    exact ⟨⟨μ, fun x => (key μ x).mpr h⟩, rfl⟩

end FlatConnection.SUnModuli.Sanity.FubiniStudy

namespace FlatConnection.SUnModuli.Sanity

namespace TorusModuli

lemma lift_surfaceWord {G : Type*} [Group G] {g : ℕ} (f : Fin g × Fin 2 → G) :
    FreeGroup.lift f (FreeGroup.mk (surfaceWord g)) =
      ((List.finRange g).map fun i => f (i, 0) * f (i, 1) * (f (i, 0))⁻¹ * (f (i, 1))⁻¹).prod := by
  rw [FreeGroup.lift_mk, surfaceWord]
  induction List.finRange g with
  | nil => rfl
  | cons i l ih => simp [ih, mul_assoc]

lemma su2_sq_of_trace_eq_zero (A : Matrix (Fin 2) (Fin 2) ℂ) (hd : A.det = 1) (ht : A.trace = 0) :
    A * A = -1 := by
  rw [Matrix.trace_fin_two] at ht
  rw [Matrix.det_fin_two] at hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Matrix.neg_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
      neg_zero, Fin.isValue]
  · linear_combination A 0 0 * ht - hd
  · linear_combination A 0 1 * ht
  · linear_combination A 1 0 * ht
  · linear_combination A 1 1 * ht - hd

lemma trace_eq_zero_of_anticomm (A B : Matrix (Fin 2) (Fin 2) ℂ) (hB1 : B * star B = 1)
    (hB2 : star B * B = 1) (hAB : A * B = -(B * A)) : A.trace = 0 := by
  have h1 : A = -(B * A * star B) := by
    rw [← Matrix.neg_mul, ← hAB, Matrix.mul_assoc, hB1, Matrix.mul_one]
  have h2 : A.trace = -A.trace := by
    conv_lhs => rw [h1]
    rw [Matrix.trace_neg, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hB2, Matrix.one_mul]
  linear_combination (1 / 2 : ℂ) * h2

lemma su2_anticomm_conj (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (hB : B ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hAB : A * B = -(B * A)) :
    ∃ U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ,
      A * U = U * !![I, 0; 0, -I] ∧ B * U = U * !![0, -1; 1, 0] := by
  obtain ⟨hAu, hAd⟩ := Matrix.mem_specialUnitaryGroup_iff.mp hA
  obtain ⟨hBu, hBd⟩ := Matrix.mem_specialUnitaryGroup_iff.mp hB
  have hA1 : A * star A = 1 := Matrix.mem_unitaryGroup_iff.mp hAu
  have hA2 : star A * A = 1 := Matrix.mem_unitaryGroup_iff'.mp hAu
  have hB1 : B * star B = 1 := Matrix.mem_unitaryGroup_iff.mp hBu
  have hB2 : star B * B = 1 := Matrix.mem_unitaryGroup_iff'.mp hBu
  have htA : A.trace = 0 := trace_eq_zero_of_anticomm A B hB1 hB2 hAB
  have hBA : B * A = -(A * B) := by rw [hAB, neg_neg]
  have htB : B.trace = 0 := trace_eq_zero_of_anticomm B A hA1 hA2 hBA
  have hAA : A * A = -1 := su2_sq_of_trace_eq_zero A hAd htA
  have hBB : B * B = -1 := su2_sq_of_trace_eq_zero B hBd htB
  have hsA : star A = -A := by
    calc star A = star A * (A * -A) := by rw [Matrix.mul_neg, hAA, neg_neg, Matrix.mul_one]
      _ = -A := by rw [← Matrix.mul_assoc, hA2, Matrix.one_mul]
  have hABA : A * B * A = B := by
    rw [hAB, Matrix.neg_mul, Matrix.mul_assoc, hAA, Matrix.mul_neg, Matrix.mul_one, neg_neg]
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin 2) (Fin 2) ℂ, M = A + I • 1 := ⟨_, rfl⟩
  have hAM : A * M = I • M := by
    rw [hM, Matrix.mul_add, hAA, Matrix.mul_smul, Matrix.mul_one, smul_add, smul_smul, I_mul_I]
    module
  have hsM : star M = -M := by
    rw [hM, star_add, star_smul, star_one, hsA, Complex.star_def, conj_I]
    module
  have hAA' : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, A * (A * X) = -X := fun X => by
    rw [← Matrix.mul_assoc, hAA, Matrix.neg_mul, Matrix.one_mul]
  have hAB' : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, A * (B * X) = -(B * (A * X)) := fun X => by
    rw [← Matrix.mul_assoc, hAB, Matrix.neg_mul, Matrix.mul_assoc]
  have hMM : star M * M = (2 : ℂ) • 1 - (2 * I) • A := by
    rw [hsM, hM]
    simp only [Matrix.neg_mul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hAA, smul_add, smul_neg, smul_smul, I_mul_I]
    module
  have hMBM : star M * (B * M) = 0 := by
    rw [hsM, hM]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hAA, hAB, hAB',
      smul_add, smul_neg, smul_smul, I_mul_I, neg_neg]
    module
  obtain ⟨W, hW⟩ : ∃ W : Matrix (Fin 2) (Fin 2) ℂ, W = B * M := ⟨_, rfl⟩
  have hAW : A * W = (-I) • W := by
    rw [hW, hAB', hAM, Matrix.mul_smul, neg_smul]
  have hBW : B * W = -M := by
    rw [hW, ← Matrix.mul_assoc, hBB, Matrix.neg_mul, Matrix.one_mul]
  have hMW : star M * W = 0 := by rw [hW, hMBM]
  have hWM : star W * M = 0 := by
    rw [← star_star M, ← star_mul, hMW, star_zero]
  have hWW : star W * W = star M * M := by
    rw [hW, star_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (star B), hB2, Matrix.one_mul]
  have htr : (star M * M).trace = 4 := by
    rw [hMM, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, htA]
    simp only [Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, mul_zero, sub_zero]
    norm_num
  have e00 : ∀ j : Fin 2, (star M * M) j j = ((‖M 0 j‖ ^ 2 + ‖M 1 j‖ ^ 2 : ℝ) : ℂ) :=
    fun j => by
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
      rw [Complex.star_def, Complex.conj_mul', Complex.conj_mul']
      push_cast
      rfl
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, ‖M 0 j‖ ^ 2 + ‖M 1 j‖ ^ 2 ≠ 0 := by
    by_contra h
    have h0 := not_not.mp (not_exists.mp h 0)
    have h1 := not_not.mp (not_exists.mp h 1)
    rw [Matrix.trace_fin_two, e00, e00, h0, h1] at htr
    norm_num at htr
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ‖M 0 j‖ ^ 2 + ‖M 1 j‖ ^ 2 := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hr]
    exact lt_of_le_of_ne (by positivity) (Ne.symm hj)
  obtain ⟨U, hU⟩ : ∃ U : Matrix (Fin 2) (Fin 2) ℂ, U = Matrix.of fun i => ![M i j, W i j] :=
    ⟨_, rfl⟩
  have hU0 : ∀ i, U i 0 = M i j := fun i => by rw [hU]; rfl
  have hU1 : ∀ i, U i 1 = W i j := fun i => by rw [hU]; rfl
  have hAU : A * U = U * !![I, 0; 0, -I] := by
    ext i k
    have e1 := congrFun (congrFun hAM i) j
    have e2 := congrFun (congrFun hAW i) j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul] at e1 e2
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.mul_apply, hU0, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, hU1,
        Matrix.cons_val_one, mul_zero, add_zero]
      linear_combination e1
    · simp only [Fin.mk_one, Fin.isValue, Matrix.mul_apply, hU1, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_fin_one, hU0, Matrix.cons_val_zero,
        mul_zero, mul_neg, zero_add]
      linear_combination e2
  have hBU : B * U = U * !![0, -1; 1, 0] := by
    ext i k
    have e1 := congrFun (congrFun hW i) j
    have e2 := congrFun (congrFun hBW i) j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply] at e1 e2
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.mul_apply, hU0, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, mul_zero,
        hU1, Matrix.cons_val_one, mul_one, zero_add]
      linear_combination -e1
    · simp only [Fin.mk_one, Fin.isValue, Matrix.mul_apply, hU1, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_fin_one, hU0, Matrix.cons_val_zero,
        mul_neg, mul_one, mul_zero, add_zero]
      linear_combination e2
  have hUU : star U * U = (r : ℂ) • 1 := by
    have e1 := e00 j
    have e2 := congrFun (congrFun hMW j) j
    have e3 := congrFun (congrFun hWM j) j
    have e4 := congrFun (congrFun hWW j) j
    rw [e1] at e4
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.zero_apply,
      Complex.star_def] at e1 e2 e3 e4
    push_cast at e1 e4
    ext k l
    fin_cases k <;> fin_cases l
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.mul_apply, Matrix.star_apply, hU0,
        RCLike.star_def, Fin.sum_univ_two, hr, ofReal_add, ofReal_pow, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one]
      linear_combination e1
    · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.mul_apply, Matrix.star_apply, hU0,
        RCLike.star_def, hU1, Fin.sum_univ_two, Matrix.smul_apply, ne_eq, zero_ne_one,
        not_false_eq_true, Matrix.one_apply_ne, smul_eq_mul, mul_zero]
      linear_combination e2
    · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, Matrix.mul_apply, Matrix.star_apply, hU1,
        RCLike.star_def, hU0, Fin.sum_univ_two, Matrix.smul_apply, ne_eq, one_ne_zero,
        not_false_eq_true, Matrix.one_apply_ne, smul_eq_mul, mul_zero]
      linear_combination e3
    · simp only [Fin.mk_one, Fin.isValue, Matrix.mul_apply, Matrix.star_apply, hU1,
        RCLike.star_def, Fin.sum_univ_two, hr, ofReal_add, ofReal_pow, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one]
      linear_combination e4
  obtain ⟨δ, hδ⟩ : ∃ δ : ℂ, δ = U.det := ⟨_, rfl⟩
  have hδδ : (starRingEnd ℂ) δ * δ = (r : ℂ) ^ 2 := by
    have h := congrArg Matrix.det hUU
    rw [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, Matrix.det_smul,
      Matrix.det_one, Fintype.card_fin, mul_one, ← hδ] at h
    exact h
  have hnδ : ‖δ‖ = r := by
    have h : ((‖δ‖ ^ 2 : ℝ) : ℂ) = ((r ^ 2 : ℝ) : ℂ) := by
      push_cast
      rw [← Complex.conj_mul', hδδ]
    have h' : ‖δ‖ ^ 2 = r ^ 2 := by exact_mod_cast h
    exact (sq_eq_sq₀ (norm_nonneg δ) hr0.le).mp h'
  have hδ0 : δ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnδ
    exact hr0.ne hnδ
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c ^ 2 = δ⁻¹ :=
    ⟨δ⁻¹ ^ (((2 : ℕ) : ℂ)⁻¹), Complex.cpow_nat_inv_pow δ⁻¹ two_ne_zero⟩
  have hnc : ‖c‖ ^ 2 * r = 1 := by
    rw [← norm_pow, hc, norm_inv, hnδ, inv_mul_cancel₀ hr0.ne']
  have hcc : (starRingEnd ℂ) c * c * (r : ℂ) = 1 := by
    rw [Complex.conj_mul']
    exact_mod_cast hnc
  refine ⟨c • U, Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨Matrix.mem_unitaryGroup_iff'.mpr ?_, ?_⟩, ?_, ?_⟩
  · rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, hUU, smul_smul, smul_smul, Complex.star_def,
      hcc, one_smul]
  · rw [Matrix.det_smul, Fintype.card_fin, ← hδ, hc, inv_mul_cancel₀ hδ0]
  · rw [Matrix.mul_smul, hAU, Matrix.smul_mul]
  · rw [Matrix.mul_smul, hBU, Matrix.smul_mul]

lemma stdA_mem : (!![I, 0; 0, -I] : Matrix (Fin 2) (Fin 2) ℂ) ∈
    Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  · simp [Matrix.det_fin_two]

lemma stdB_mem : (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈
    Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  · simp [Matrix.det_fin_two]

lemma lift_surfaceWord_one {G : Type*} [Group G] (f : Fin 1 × Fin 2 → G) :
    FreeGroup.lift f (FreeGroup.mk (surfaceWord 1)) =
      f (0, 0) * f (0, 1) * (f (0, 0))⁻¹ * (f (0, 1))⁻¹ := by
  rw [lift_surfaceWord]
  simp [List.finRange_succ]

def stdRep : Option (Fin 1 × Fin 2) → Matrix.specialUnitaryGroup (Fin 2) ℂ := fun o =>
  o.elim (specialUnitaryCentre 2 1 : Matrix.specialUnitaryGroup (Fin 2) ℂ) fun p =>
    if p.2 = 0 then ⟨_, stdA_mem⟩ else ⟨_, stdB_mem⟩

lemma stdRep_mem
    (hc : ((specialUnitaryCentre 2 1 : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) = -1) :
    stdRep ∈ centralHolonomyVariety 1 (Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (specialUnitaryCentre 2 1) := by
  refine (mem_centralHolonomyVariety_iff _ _).mpr ⟨?_, rfl⟩
  rw [lift_surfaceWord_one, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  refine Subtype.ext ?_
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul, hc]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stdRep, Matrix.mul_apply, Fin.sum_univ_two]

lemma exists_smul_stdRep
    (hc : ((specialUnitaryCentre 2 1 : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) = -1)
    (ρ : centralHolonomyVariety 1 (Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (specialUnitaryCentre 2 1)) :
    ∃ k : ConjAct (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      k • (⟨stdRep, stdRep_mem hc⟩ : centralHolonomyVariety 1
        (Matrix.specialUnitaryGroup (Fin 2) ℂ) (specialUnitaryCentre 2 1)) = ρ := by
  obtain ⟨h1, h2⟩ := (mem_centralHolonomyVariety_iff _ _).mp ρ.2
  rw [lift_surfaceWord_one, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul] at h1
  have hAB : ((ρ.1 (some (0, 0)) : Matrix (Fin 2) (Fin 2) ℂ)) * (ρ.1 (some (0, 1))) =
      -((ρ.1 (some (0, 1)) : Matrix (Fin 2) (Fin 2) ℂ) * (ρ.1 (some (0, 0)))) := by
    have h := congrArg (Subtype.val) h1
    simp only [Function.comp_apply, Submonoid.coe_mul, hc] at h
    rw [h, Matrix.neg_mul, Matrix.neg_mul, Matrix.one_mul]
  obtain ⟨U, hU, hAU, hBU⟩ :=
    su2_anticomm_conj _ _ (ρ.1 (some (0, 0))).2 (ρ.1 (some (0, 1))).2 hAB
  refine ⟨ConjAct.toConjAct ⟨U, hU⟩, Subtype.ext <| funext fun o => ?_⟩
  change (⟨U, hU⟩ : Matrix.specialUnitaryGroup (Fin 2) ℂ) * stdRep o * (⟨U, hU⟩)⁻¹ = ρ.1 o
  rw [mul_inv_eq_iff_eq_mul]
  cases o with
  | none =>
    rw [h2]
    exact Subgroup.mem_center_iff.mp (specialUnitaryCentre 2 1).2 _
  | some p =>
    obtain ⟨i, l⟩ := p
    fin_cases i
    fin_cases l
    · exact Subtype.ext hAU.symm
    · exact Subtype.ext hBU.symm

lemma torusA_mem (t : ℝ) :
    (!![exp (t * I), 0; 0, exp (-(t * I))] : Matrix (Fin 2) (Fin 2) ℂ) ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, ← Complex.exp_conj,
        ← Complex.exp_add]
  · simp [Matrix.det_fin_two, ← Complex.exp_add]

def torusRep (t : ℝ) :
    Option (Fin 1 × Fin 2) → Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  fun o => o.elim (specialUnitaryCentre 2 0 : Matrix.specialUnitaryGroup (Fin 2) ℂ) fun p =>
    if p.2 = 0 then ⟨_, torusA_mem t⟩ else 1

lemma torusRep_mem (h0 : ((specialUnitaryCentre 2 0 : Matrix.specialUnitaryGroup (Fin 2) ℂ)) = 1)
    (t : ℝ) : torusRep t ∈ centralHolonomyVariety 1 (Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (specialUnitaryCentre 2 0) := by
  refine (mem_centralHolonomyVariety_iff _ _).mpr ⟨?_, rfl⟩
  rw [lift_surfaceWord_one, h0]
  simp [torusRep]

def traceA (d : Subgroup.center (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :
    MulAction.orbitRel.Quotient (ConjAct (Matrix.specialUnitaryGroup (Fin 2) ℂ))
      (centralHolonomyVariety 1 (Matrix.specialUnitaryGroup (Fin 2) ℂ) d) → ℂ :=
  Quotient.lift (fun ρ => Matrix.trace
    ((ρ.1 (some (0, 0)) : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) (by
    rintro _ ρ ⟨k, rfl⟩
    change Matrix.trace ((ConjAct.ofConjAct k * ρ.1 (some (0, 0)) * (ConjAct.ofConjAct k)⁻¹ :
      Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = _
    rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one, Matrix.one_mul])

theorem specialUnitaryModuli_torus :
    Nat.card (SpecialUnitaryModuli 1 2 1) = 1 ∧ Infinite (SpecialUnitaryModuli 1 2 0) := by
  constructor
  ·
    have hc : ((specialUnitaryCentre 2 1 : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
      have he : (2 * π * ((1 : ZMod 2).val : ℝ) / ((2 : ℕ) : ℝ)) = π := by
        rw [show (1 : ZMod 2).val = 1 from rfl]; push_cast; ring
      show exp (((2 * π * ((1 : ZMod 2).val : ℝ) / ((2 : ℕ) : ℝ)) : ℝ) * Complex.I) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ) = -1
      rw [he, Complex.exp_pi_mul_I, neg_one_smul]
    have key : ∀ q : SpecialUnitaryModuli 1 2 1, q = Quotient.mk'' ⟨stdRep, stdRep_mem hc⟩ :=
      fun q => by
        induction q using Quotient.inductionOn' with
        | h ρ =>
          obtain ⟨k, hk⟩ := exists_smul_stdRep hc ρ
          exact Quotient.sound' ⟨k, hk⟩
    exact Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun q q' => (key q).trans (key q').symm⟩, ⟨Quotient.mk'' ⟨stdRep, stdRep_mem hc⟩⟩⟩
  ·
    have h0 : ((specialUnitaryCentre 2 0 : Matrix.specialUnitaryGroup (Fin 2) ℂ)) = 1 := by
      refine Subtype.ext ?_
      show exp (((2 * π * ((0 : ZMod 2).val : ℝ) / ((2 : ℕ) : ℝ)) : ℝ) * Complex.I) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1
      rw [show (0 : ZMod 2).val = 0 from rfl, Nat.cast_zero, mul_zero, zero_div, ofReal_zero,
        zero_mul, Complex.exp_zero, one_smul]
    refine Infinite.of_injective (fun m : ℕ => (Quotient.mk'' ⟨torusRep (1 / ((m : ℝ) + 1)),
      torusRep_mem h0 _⟩ : SpecialUnitaryModuli 1 2 0)) fun m m' h => ?_
    have h1 := congrArg (traceA (specialUnitaryCentre 2 0)) h
    have h2 : ∀ t : ℝ, traceA (specialUnitaryCentre 2 0)
        (Quotient.mk'' ⟨torusRep t, torusRep_mem h0 t⟩) = ((2 * Real.cos t : ℝ) : ℂ) := by
      intro t
      change Matrix.trace (!![exp (t * I), 0; 0, exp (-(t * I))] : Matrix (Fin 2) (Fin 2) ℂ) = _
      rw [Matrix.trace_fin_two]
      push_cast
      rw [Complex.two_cos]
      simp
    simp only [h2] at h1
    have h3 : Real.cos (1 / ((m : ℝ) + 1)) = Real.cos (1 / ((m' : ℝ) + 1)) := by
      have := ofReal_injective h1
      linarith
    have hm : ∀ k : ℕ, (1 / ((k : ℝ) + 1)) ∈ Set.Icc (0 : ℝ) π := fun k => by
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      refine ⟨by positivity, ?_⟩
      have h4 : 1 / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one hk]; linarith [Nat.cast_nonneg (α := ℝ) k]
      linarith [Real.two_le_pi]
    have h5 := Real.injOn_cos (hm m) (hm m') h3
    have h6 : (m : ℝ) + 1 = (m' : ℝ) + 1 := by
      have hk : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hk' : (0 : ℝ) < (m' : ℝ) + 1 := by positivity
      field_simp at h5
      linarith
    exact_mod_cast add_right_cancel h6

end TorusModuli

namespace GenusTwo

theorem surfaceWord_two :
    surfaceWord 2 =
      [(((0 : Fin 2), (0 : Fin 2)), true), ((0, 1), true), ((0, 0), false), ((0, 1), false),
        ((1, 0), true), ((1, 1), true), ((1, 0), false), ((1, 1), false)] := by
  rfl

theorem lift_surface {G : Type*} [Group G] (ρ : Option (Fin 2 × Fin 2) → G) :
    FreeGroup.lift ρ
        (FreeGroup.map some (FreeGroup.mk (surfaceWord 2)) * (FreeGroup.of none)⁻¹) =
      ρ (some (0, 0)) * ρ (some (0, 1)) * (ρ (some (0, 0)))⁻¹ * (ρ (some (0, 1)))⁻¹ *
          (ρ (some (1, 0)) * ρ (some (1, 1)) * (ρ (some (1, 0)))⁻¹ * (ρ (some (1, 1)))⁻¹) *
        (ρ none)⁻¹ := by
  rw [surfaceWord_two, FreeGroup.map.mk, map_mul, map_inv, FreeGroup.lift_apply_of,
    FreeGroup.lift_mk]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, cond_true, cond_false,
    mul_one, mul_assoc]

abbrev SU2 : Type := Matrix.specialUnitaryGroup (Fin 2) ℂ

def cen : SU2 := (specialUnitaryCentre 2 1 : Subgroup.center SU2)

theorem cen_val : (cen : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  have h1 : ZMod.val (1 : ZMod 2) = 1 := rfl
  have h2 : ((2 * Real.pi * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) : ℝ) : ℂ) = (Real.pi : ℂ) := by
    push_cast
    ring
  show Complex.exp (((2 * Real.pi * ((ZMod.val (1 : ZMod 2) : ℕ) : ℝ) / ((2 : ℕ) : ℝ) : ℝ) : ℂ) *
      Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = -1
  rw [h1, h2, Complex.exp_pi_mul_I, neg_smul, one_smul]

theorem cen_ne_one : cen ≠ 1 := by
  intro h
  have h' : (cen : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by rw [h]; rfl
  rw [cen_val] at h'
  have h0 := congrFun (congrFun h' 0) 0
  norm_num at h0

theorem cen_comm (a : SU2) : cen * a = a * cen :=
  (Subgroup.mem_center_iff.mp (specialUnitaryCentre 2 1).2 a).symm

def matI : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]

def matJ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

theorem matI_mem : matI ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matI, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  · simp [matI, Matrix.det_fin_two]

theorem matJ_mem : matJ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matJ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  · simp [matJ, Matrix.det_fin_two]

theorem matI_mul_matJ : matI * matJ = -1 * (matJ * matI) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matI, matJ, Matrix.mul_apply, Fin.sum_univ_two]

def qI : SU2 := ⟨matI, matI_mem⟩

def qJ : SU2 := ⟨matJ, matJ_mem⟩

theorem qI_mul_qJ : qI * qJ = cen * (qJ * qI) := by
  apply Subtype.ext
  show matI * matJ = (cen : Matrix (Fin 2) (Fin 2) ℂ) * (matJ * matI)
  rw [cen_val, matI_mul_matJ]

def ρ₀ : Option (Fin 2 × Fin 2) → SU2 := fun x =>
  Option.elim x cen (fun p => if p.1 = 0 then (if p.2 = 0 then qI else qJ) else 1)

theorem ρ₀_mem : ρ₀ ∈ centralHolonomyVariety 2 SU2 (specialUnitaryCentre 2 1) := by
  refine ⟨fun r hr => ?_, rfl⟩
  rcases hr with rfl | ⟨x, rfl⟩
  · rw [lift_surface]
    have e00 : ρ₀ (some (0, 0)) = qI := rfl
    have e01 : ρ₀ (some (0, 1)) = qJ := rfl
    have e10 : ρ₀ (some (1, 0)) = 1 := rfl
    have e11 : ρ₀ (some (1, 1)) = 1 := rfl
    have en : ρ₀ none = cen := rfl
    rw [e00, e01, e10, e11, en, qI_mul_qJ]
    group
  · have en : ρ₀ none = cen := rfl
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [en, cen_comm]
    group

theorem exists_not_commute (ρ : centralHolonomyVariety 2 SU2 (specialUnitaryCentre 2 1)) :
    ∃ x y, ¬ Commute (ρ.1 x) (ρ.1 y) := by
  by_contra hcon
  have hcomm : ∀ x y, Commute (ρ.1 x) (ρ.1 y) := by
    intro x y
    by_contra hxy
    exact hcon ⟨x, y, hxy⟩
  obtain ⟨hrel, hnone⟩ := ρ.2
  have h1 := hrel _ (Set.mem_insert _ _)
  rw [lift_surface] at h1
  have c0 := (hcomm (some (0, 0)) (some (0, 1))).eq
  have c1 := (hcomm (some (1, 0)) (some (1, 1))).eq
  rw [c0, c1, mul_inv_cancel_right, mul_inv_cancel, mul_inv_cancel_right, mul_inv_cancel,
    one_mul, one_mul, inv_eq_one] at h1
  exact cen_ne_one (hnone.symm.trans h1)

end GenusTwo

theorem kahlerConnection_unique_and_R_J {E H : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {Ω : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} [FiniteDimensional ℝ E]
    [T2Space M] (K : KahlerStructure I Ω) (D D' : KahlerConnection K)
    (X Y Z : Π x : M, TangentSpace I x)
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    D.cov Y x (X x) = D'.cov Y x (X x) ∧
      D.R x (X x) (Y x) (K.J x (Z x)) = K.J x (D.R x (X x) (Y x) (Z x)) := by
  constructor
  ·
    have hsymm : ∀ U V : Π x : M, TangentSpace I x, CMDiff ∞ (T% U) → CMDiff ∞ (T% V) →
        D.cov V x (U x) - D'.cov V x (U x) = D.cov U x (V x) - D'.cov U x (V x) := by
      intro U V hU hV
      have h1 := D.cov.torsion_eq_zero_iff.mp D.torsion_eq_zero
        (hU.mdifferentiableAt (by simp) (x := x)) (hV.mdifferentiableAt (by simp))
      have h2 := D'.cov.torsion_eq_zero_iff.mp D'.torsion_eq_zero
        (hU.mdifferentiableAt (by simp) (x := x)) (hV.mdifferentiableAt (by simp))
      exact sub_eq_sub_iff_sub_eq_sub.mpr (h1.trans h2.symm)
    have hmet : ∀ U V W : Π x : M, TangentSpace I x, CMDiff ∞ (T% V) → CMDiff ∞ (T% W) →
        Ω x (D.cov V x (U x) - D'.cov V x (U x)) (K.J x (W x)) +
          Ω x (V x) (K.J x (D.cov W x (U x) - D'.cov W x (U x))) = 0 := by
      intro U V W hV hW
      have h1 := D.cov_metric V W hV hW x (U x)
      have h2 := D'.cov_metric V W hV hW x (U x)
      have h3 : (Ω x (D.cov V x (U x)) (K.J x (W x)) +
            Ω x (V x) (K.J x (D.cov W x (U x))) : ℝ) =
          Ω x (D'.cov V x (U x)) (K.J x (W x)) + Ω x (V x) (K.J x (D'.cov W x (U x))) :=
        h1.symm.trans h2
      simp only [map_sub, _root_.sub_apply]
      linear_combination h3
    have hW : CMDiff ∞ (T% ((fun y => D.cov Y y (X y)) - fun y => D'.cov Y y (X y))) :=
      (D.contMDiff_cov X Y hX hY).sub_section (D'.contMDiff_cov X Y hX hY)
    obtain ⟨W, hWdef⟩ : ∃ W : Π x : M, TangentSpace I x,
        W = (fun y => D.cov Y y (X y)) - fun y => D'.cov Y y (X y) := ⟨_, rfl⟩
    rw [← hWdef] at hW
    have hWx : W x = D.cov Y x (X x) - D'.cov Y x (X x) := by rw [hWdef]; rfl
    have e1 := hmet X Y W hY hW
    have e2 := hmet W Y X hY hX
    have e3 := hmet Y W X hW hX
    rw [hsymm X W hX hW, ← hWx] at e1
    rw [hsymm W Y hW hY] at e2
    rw [hsymm Y X hY hX, ← hWx] at e3
    have h0 : Ω x (W x) (K.J x (W x)) = 0 := by linarith
    have hw : W x = 0 := by
      by_contra hne
      exact absurd h0 (K.Ω_pos x (W x) hne).ne'
    rw [hWx] at hw
    exact sub_eq_zero.mp hw
  · have h1 : (fun y => D.cov (fun y => K.J y (Z y)) y (Y y)) =
        fun y => K.J y (D.cov Z y (Y y)) := funext fun y => D.cov_J Z hZ y (Y y)
    have h2 : (fun y => D.cov (fun y => K.J y (Z y)) y (X y)) =
        fun y => K.J y (D.cov Z y (X y)) := funext fun y => D.cov_J Z hZ y (X y)
    rw [D.R_apply X Y (fun y => K.J y (Z y)) hX hY (K.contMDiff_J Z hZ) x,
      D.R_apply X Y Z hX hY hZ x, h1, h2, D.cov_J _ (D.contMDiff_cov Y Z hY hZ),
      D.cov_J _ (D.contMDiff_cov X Z hX hZ), D.cov_J Z hZ, map_sub, map_sub]

end FlatConnection.SUnModuli.Sanity

namespace FlatConnection.SUnModuli.Sanity.Conformal

open FubiniStudy

def cfFormC (ρ : ℂ → ℝ) (z : ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  ρ z • (innerSL ℝ (E := ℂ)).comp mulI

def cfForm (ρ : ℂ → ℝ) (z : ℂ) :
    TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℝ :=
  cfFormC ρ z

lemma cfForm_apply (ρ : ℂ → ℝ) (z v w : ℂ) :
    cfFormC ρ z v w = ρ z * (v.re * w.im - v.im * w.re) := by
  change ρ z * ⟪Complex.I * v, w⟫_ℝ = _
  rw [Complex.inner]
  simp only [map_mul, conj_I, mul_re, mul_im, conj_re, conj_im, neg_re, neg_im, I_re, I_im]; ring

variable {ρ : ℂ → ℝ} {A : ℂ → ℂ}

def cfSymplectic (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ z, 0 < ρ z) : SymplecticForm 𝓘(ℝ, ℂ) ℂ where
  toFun z := ρ z • areaForm
  contDiffWithinAt x := by
    have h : Manifold.localTwoForm 𝓘(ℝ, ℂ) ℂ (fun z => ρ z • areaForm) x =
        fun y => ρ y • areaForm := by
      funext y
      have hm : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x).symm y =
          ContinuousLinearMap.id ℝ ℂ := by
        rw [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe]
        exact mfderiv_id
      simp only [Manifold.localTwoForm, modelWithCornersSelf_coe, Set.range_id,
        mfderivWithin_univ, hm]
      rfl
    rw [h]
    exact (hρ.smul contDiff_const).contDiffWithinAt
  closed x := alternating_three_eq_zero _
  nondegenerate x (v : ℂ) hv := by
    have h := hv (Complex.I * v)
    change ρ x * areaForm ![v, Complex.I * v] = 0 at h
    rw [areaForm_apply] at h
    simp only [mul_re, mul_im, I_re, I_im, zero_mul, one_mul, zero_sub, zero_add] at h
    have hd := hpos x
    have h2 : v.re ^ 2 + v.im ^ 2 = 0 := by
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h hd.ne'
      · linear_combination h
    show v = (0 : ℂ)
    exact Complex.ext (by rw [zero_re]; nlinarith [sq_nonneg v.re, sq_nonneg v.im])
      (by rw [zero_im]; nlinarith [sq_nonneg v.re, sq_nonneg v.im])

def cfKahler (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ z, 0 < ρ z) : KahlerStructure 𝓘(ℝ, ℂ) (cfForm ρ) where
  J _ := mulI
  contMDiff_J X hX := by
    rw [contMDiff_vectorSpace_iff_contDiff] at hX ⊢
    exact mulI.contDiff.comp hX
  J_J x (v : ℂ) := by
    change Complex.I * (Complex.I * v) = -v
    rw [← mul_assoc, I_mul_I, neg_one_mul]
  symplecticForm := cfSymplectic hρ hpos
  symplecticForm_apply x (v w : ℂ) := by
    change ρ x • areaForm ![v, w] = cfFormC ρ x v w
    rw [areaForm_apply, cfForm_apply, smul_eq_mul]
  Ω_J x (v w : ℂ) := by
    change cfFormC ρ x (Complex.I * v) (Complex.I * w) = cfFormC ρ x v w
    simp only [cfForm_apply, mul_re, mul_im, I_re, I_im]; ring
  Ω_pos x (v : ℂ) hv := by
    change 0 < cfFormC ρ x v (Complex.I * v)
    rw [cfForm_apply]
    simp only [mul_re, mul_im, I_re, I_im]
    have : 0 < v.re ^ 2 + v.im ^ 2 := by
      have := Complex.normSq_pos.mpr (show v ≠ 0 from hv)
      rw [Complex.normSq_apply] at this; nlinarith
    have := hpos x
    nlinarith [mul_pos this ‹0 < v.re ^ 2 + v.im ^ 2›]
  nijenhuis X Y hX hY x := by
    simp only [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
    exact nijenhuis_mulI X Y x

variable (A) in
def cfCovFun (σ : ℂ → ℂ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  fderiv ℝ σ z + (A z * σ z) • ContinuousLinearMap.id ℝ ℂ

lemma cfCovFun_apply (σ : ℂ → ℂ) (z v : ℂ) :
    cfCovFun A σ z v = fderiv ℝ σ z v + A z * σ z * v := by
  simp [cfCovFun]

lemma cfCovFun_add {σ σ' : ℂ → ℂ} {x : ℂ} (hσ : DifferentiableAt ℝ σ x)
    (hσ' : DifferentiableAt ℝ σ' x) :
    cfCovFun A (σ + σ') x = cfCovFun A σ x + cfCovFun A σ' x := by
  ext v
  rw [add_apply, cfCovFun_apply, cfCovFun_apply, cfCovFun_apply, fderiv_add hσ hσ']
  simp only [add_apply, Pi.add_apply]
  ring

lemma cfCovFun_smul {σ : ℂ → ℂ} {g : ℂ → ℝ} {x : ℂ} (hσ : DifferentiableAt ℝ σ x)
    (hg : DifferentiableAt ℝ g x) :
    let dg : ℂ →L[ℝ] ℝ := mvfderiv 𝓘(ℝ, ℂ) g x
    cfCovFun A (g • σ) x = g x • cfCovFun A σ x + dg.smulRight (σ x) := by
  intro dg
  ext v
  rw [show dg = fderiv ℝ g x from mvfderiv_eq_fderiv g x, add_apply, cfCovFun_apply,
    smul_apply, cfCovFun_apply, fderiv_smul hg hσ]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Complex.real_smul]
  rw [show (g • σ) x = ((g x : ℝ) : ℂ) * σ x from Complex.real_smul]
  ring

variable (A) in
def cfCov : CovariantDerivative 𝓘(ℝ, ℂ) ℂ (TangentSpace 𝓘(ℝ, ℂ) : ℂ → Type _) where
  toFun := cfCovFun A
  isCovariantDerivativeOnUniv :=
    { add := fun hσ hσ' _ => cfCovFun_add (differentiableAt_of_mdifferentiableAt hσ)
        (differentiableAt_of_mdifferentiableAt hσ')
      leibniz := fun hσ hg _ => cfCovFun_smul (differentiableAt_of_mdifferentiableAt hσ)
        (mdifferentiableAt_iff_differentiableAt.mp hg) }

lemma fderiv_cfForm_apply {Y Z : ℂ → ℂ} {x : ℂ} (hρ : DifferentiableAt ℝ ρ x)
    (hY : DifferentiableAt ℝ Y x) (hZ : DifferentiableAt ℝ Z x) (v : ℂ) :
    fderiv ℝ (fun y => cfFormC ρ y (Y y) (Z y)) x v =
      fderiv ℝ ρ x v * ((Y x).re * (Z x).im - (Y x).im * (Z x).re) +
      ρ x * ((fderiv ℝ Y x v).re * (Z x).im - (fderiv ℝ Y x v).im * (Z x).re +
        ((Y x).re * (fderiv ℝ Z x v).im - (Y x).im * (fderiv ℝ Z x v).re)) := by
  have h := hρ.hasFDerivAt.mul
    ((hY.hasFDerivAt.const_mul Complex.I).inner ℝ hZ.hasFDerivAt)
  rw [show (fun y => cfFormC ρ y (Y y) (Z y)) = ρ * fun y => ⟪Complex.I * Y y, Z y⟫_ℝ
    from rfl, h.fderiv]
  simp [Complex.inner, mul_re, mul_im]
  ring

lemma cf_metric (hρ : Differentiable ℝ ρ)
    (hρA : ∀ z v, fderiv ℝ ρ z v = 2 * ρ z * (A z * v).re) {Y Z : ℂ → ℂ} {x : ℂ}
    (hY : DifferentiableAt ℝ Y x) (hZ : DifferentiableAt ℝ Z x) (v : ℂ) :
    fderiv ℝ (fun y => cfFormC ρ y (Y y) (Complex.I * Z y)) x v =
      cfFormC ρ x (cfCovFun A Y x v) (Complex.I * Z x) +
        cfFormC ρ x (Y x) (Complex.I * cfCovFun A Z x v) := by
  have hIZ : DifferentiableAt ℝ (fun y => Complex.I * Z y) x :=
    (differentiableAt_const _).mul hZ
  have hD : fderiv ℝ (fun y => Complex.I * Z y) x v = Complex.I * fderiv ℝ Z x v := by
    rw [fderiv_const_mul hZ]; rfl
  rw [fderiv_cfForm_apply (hρ x) hY hIZ, hD, cfForm_apply, cfForm_apply, cfCovFun_apply,
    cfCovFun_apply, hρA]
  simp only [mul_re, mul_im, add_re, add_im, I_re, I_im]
  ring

lemma cf_covJ {Y : ℂ → ℂ} {x : ℂ} (hY : DifferentiableAt ℝ Y x) (v : ℂ) :
    cfCovFun A (fun y => Complex.I * Y y) x v = Complex.I * cfCovFun A Y x v := by
  rw [cfCovFun_apply, cfCovFun_apply, fderiv_const_mul hY]
  simp only [smul_apply, smul_eq_mul]
  ring

lemma cf_torsion (X Y : ℂ → ℂ) (x : ℂ) :
    cfCovFun A Y x (X x) - cfCovFun A X x (Y x) = fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x) := by
  rw [cfCovFun_apply, cfCovFun_apply]
  ring

lemma cf_contDiff_cov (hA : ContDiff ℝ ∞ A) {X Y : ℂ → ℂ} (hX : ContDiff ℝ ∞ X)
    (hY : ContDiff ℝ ∞ Y) : ContDiff ℝ ∞ fun y => cfCovFun A Y y (X y) := by
  simp only [cfCovFun_apply]
  exact ((contDiff_infty_iff_fderiv.mp hY).2.clm_apply hX).add ((hA.mul hY).mul hX)

lemma fderiv_cfCov_apply (hA : ContDiff ℝ ∞ A) {Y Z : ℂ → ℂ} (hY : ContDiff ℝ ∞ Y)
    (hZ : ContDiff ℝ ∞ Z) (x v : ℂ) :
    fderiv ℝ (fun y => cfCovFun A Z y (Y y)) x v =
      fderiv ℝ (fderiv ℝ Z) x v (Y x) + fderiv ℝ Z x (fderiv ℝ Y x v) +
      (fderiv ℝ A x v * Z x * Y x + A x * fderiv ℝ Z x v * Y x +
        A x * Z x * fderiv ℝ Y x v) := by
  have hZ' : DifferentiableAt ℝ (fderiv ℝ Z) x :=
    (contDiff_infty_iff_fderiv.mp hZ).2.differentiable (by simp) x
  have hY1 := hY.differentiable (by simp) x
  have hZ1 := hZ.differentiable (by simp) x
  have hA1 := hA.differentiable (by simp) x
  have h := (hZ'.hasFDerivAt.clm_apply hY1.hasFDerivAt).add
    ((hA1.hasFDerivAt.mul hZ1.hasFDerivAt).mul hY1.hasFDerivAt)
  simp only [cfCovFun_apply]
  rw [show (fun y => fderiv ℝ Z y (Y y) + A y * Z y * Y y) =
    (fun y => fderiv ℝ Z y (Y y)) + A * Z * Y from rfl, h.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    smul_apply, smul_eq_mul, Pi.mul_apply]
  ring

variable (A) in
def cfR (x : ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  let B := (ContinuousLinearMap.mul ℝ ℂ).comp (fderiv ℝ A x)
  (ContinuousLinearMap.compL ℝ ℂ ℂ (ℂ →L[ℝ] ℂ) (ContinuousLinearMap.mul ℝ ℂ)).comp (B - B.flip)

lemma cfR_apply (x u v w : ℂ) :
    cfR A x u v w = (fderiv ℝ A x u * v - fderiv ℝ A x v * u) * w := by
  simp only [cfR, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']

lemma cf_R_apply (hA : ContDiff ℝ ∞ A) {X Y Z : ℂ → ℂ} (hX : ContDiff ℝ ∞ X)
    (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z) (x : ℂ) :
    cfR A x (X x) (Y x) (Z x) = cfCovFun A (fun y => cfCovFun A Z y (Y y)) x (X x) -
      cfCovFun A (fun y => cfCovFun A Z y (X y)) x (Y x) -
      cfCovFun A Z x (fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x)) := by
  have hs := (hZ.contDiffAt (x := x)).isSymmSndFDerivAt
    (by simp only [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out) (X x) (Y x)
  rw [cfR_apply, cfCovFun_apply, cfCovFun_apply, cfCovFun_apply, fderiv_cfCov_apply hA hY hZ,
    fderiv_cfCov_apply hA hX hZ, map_sub]
  simp only [cfCovFun_apply]
  linear_combination -hs

def cfKahlerConnection (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ z, 0 < ρ z) (hA : ContDiff ℝ ∞ A)
    (hρA : ∀ z v, fderiv ℝ ρ z v = 2 * ρ z * (A z * v).re) :
    KahlerConnection (cfKahler hρ hpos) where
  cov := cfCov A
  contMDiff_cov X Y hX hY := by
    rw [contMDiff_vectorSpace_iff_contDiff] at hX hY ⊢
    exact cf_contDiff_cov hA hX hY
  torsion_eq_zero := by
    rw [CovariantDerivative.torsion_eq_zero_iff]
    intro X Y x _ _
    rw [mlieBracket_apply]
    exact cf_torsion X Y x
  cov_metric Y Z hY hZ x v := by
    rw [contMDiff_vectorSpace_iff_contDiff] at hY hZ
    rw [mfderiv_eq_fderiv]
    exact cf_metric (hρ.differentiable (by simp)) hρA (hY.differentiable (by simp) x)
      (hZ.differentiable (by simp) x) v
  cov_J Y hY x v := by
    rw [contMDiff_vectorSpace_iff_contDiff] at hY
    exact cf_covJ (hY.differentiable (by simp) x) v
  R := cfR A
  R_apply X Y Z hX hY hZ x := by
    rw [contMDiff_vectorSpace_iff_contDiff] at hX hY hZ
    rw [mlieBracket_apply]
    exact cf_R_apply hA hX hY hZ x

lemma det_cfForm (z : ℂ) :
    Matrix.det (fun i j => cfFormC ρ z (stdOrthonormalBasis ℝ ℂ i) (stdOrthonormalBasis ℝ ℂ j)) =
      ρ z ^ 2 := by
  set b := stdOrthonormalBasis ℝ ℂ
  set e := finCongr Complex.finrank_real_complex
  refine (Matrix.det_reindex_self e (Matrix.of fun i j => cfFormC ρ z (b i) (b j))).symm.trans ?_
  rw [Matrix.det_fin_two]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, cfForm_apply]
  have h := inner_sq_of_orthonormal (b (e.symm 0)) (b (e.symm 1)) (b.orthonormal.1 _)
    (b.orthonormal.1 _) (b.orthonormal.2 (by simp [e]))
  linear_combination ρ z ^ 2 * h

def cfLiouville (hpos : ∀ z, 0 < ρ z) : LiouvilleMeasure 𝓘(ℝ, ℂ) (cfForm ρ) where
  μ := volume.withDensity fun z => ENNReal.ofReal (ρ z)
  map_chart x := by
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_source, PartialEquiv.refl_target,
      PartialEquiv.refl_coe, Measure.restrict_univ, Measure.map_id]
    congr 1
    funext y
    have hm : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x).symm y =
        ContinuousLinearMap.id ℝ ℂ := by
      rw [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe]
      exact mfderiv_id
    rw [← Real.sqrt_sq (hpos y).le, ← det_cfForm y, hm]
    rfl

theorem cf_isRicciForm (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ z, 0 < ρ z) (hA : ContDiff ℝ ∞ A)
    (hρA : ∀ z v, fderiv ℝ ρ z v = 2 * ρ z * (A z * v).re)
    (ric : Π x : ℂ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℝ)
    (hric : ∀ x (v w : ℂ), ric x v w = -(fderiv ℝ A x v * w - fderiv ℝ A x w * v).im) :
    IsRicciForm (cfKahler hρ hpos) ric := by
  refine ⟨inferInstance, cfKahlerConnection hρ hpos hA hρA, fun x (v : ℂ) (w : ℂ) => ?_⟩
  change ric x v w = LinearMap.trace ℝ ℂ (mulI.comp (cfR A x v w) : ℂ →L[ℝ] ℂ) / 2
  rw [trace_eq_of_mul (Complex.I * (fderiv ℝ A x v * w - fderiv ℝ A x w * v))
    (fun u => by
      change Complex.I * cfR A x v w u = _
      rw [cfR_apply]
      ring), hric]
  simp only [mul_re, I_re, I_im]
  ring

lemma fderiv_dc_radial {f₁ f₂ : ℂ → ℝ} (hf₁ : Differentiable ℝ f₁)
    (hf₂ : ∀ y u, fderiv ℝ f₁ y u = f₂ y * ⟪y, u⟫_ℝ) {Z : ℂ → ℂ} (hZ : ContDiff ℝ ∞ Z) (x v : ℂ) :
    fderiv ℝ (fun y => -(f₁ y * ⟪y, Complex.I * Z y⟫_ℝ)) x v =
      -(f₂ x * ⟪x, v⟫_ℝ * ⟪x, Complex.I * Z x⟫_ℝ + f₁ x * (⟪v, Complex.I * Z x⟫_ℝ +
        ⟪x, Complex.I * fderiv ℝ Z x v⟫_ℝ)) := by
  have h := ((hf₁ x).hasFDerivAt.mul ((hasFDerivAt_id x).inner ℝ
    (((hZ.differentiable (by simp) x).hasFDerivAt.const_mul Complex.I)))).neg
  rw [show (fun y => -(f₁ y * ⟪y, Complex.I * Z y⟫_ℝ)) =
    -(f₁ * fun t => ⟪id t, Complex.I * Z t⟫_ℝ) from rfl, h.fderiv]
  simp only [neg_apply, add_apply, smul_apply, smul_eq_mul, hf₂,
    ContinuousLinearMap.comp_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply]
  simp [Complex.inner]
  ring

theorem ddc_radial (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ z, 0 < ρ z) {F f₁ f₂ : ℂ → ℝ}
    (hF : ∀ y v, fderiv ℝ F y v = f₁ y * ⟪y, v⟫_ℝ) (hf₁ : Differentiable ℝ f₁)
    (hf₂ : ∀ y u, fderiv ℝ f₁ y u = f₂ y * ⟪y, u⟫_ℝ) {X Y : ℂ → ℂ} (hX : ContDiff ℝ ∞ X)
    (hY : ContDiff ℝ ∞ Y) (x : ℂ) :
    ddc (cfKahler hρ hpos) F X Y x =
      (2 * f₁ x + ‖x‖ ^ 2 * f₂ x) * ((X x).re * (Y x).im - (X x).im * (Y x).re) := by
  have hdc (Z : ℂ → ℂ) :
      (fun y => -(mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) F y) ((cfKahler hρ hpos).J y (Z y))) =
        fun y => -(f₁ y * ⟪y, Complex.I * Z y⟫_ℝ) := by
    funext y; rw [mfderiv_eq_fderiv]; exact congrArg Neg.neg (hF y _)
  have hD {Z : ℂ → ℂ} (hZ : ContDiff ℝ ∞ Z) (v : ℂ) :
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) (fun y => -(f₁ y * ⟪y, Complex.I * Z y⟫_ℝ)) x v =
        -(f₂ x * ⟪x, v⟫_ℝ * ⟪x, Complex.I * Z x⟫_ℝ + f₁ x * (⟪v, Complex.I * Z x⟫_ℝ +
          ⟪x, Complex.I * fderiv ℝ Z x v⟫_ℝ)) := by
    rw [mfderiv_eq_fderiv]
    exact fderiv_dc_radial hf₁ hf₂ hZ x v
  unfold ddc
  simp only []
  erw [hdc X, hdc Y, hD hY, hD hX, mlieBracket_apply, mfderiv_eq_fderiv, hF x]
  change -(_ : ℝ) - -_ - -(f₁ x * ⟪x, Complex.I * (_ - _)⟫_ℝ) = _
  simp only [Complex.inner, mul_re, mul_im, conj_re, conj_im, I_re, I_im, sub_re, sub_im,
    Complex.sq_norm, Complex.normSq_apply]
  ring

end FlatConnection.SUnModuli.Sanity.Conformal

namespace FlatConnection.SUnModuli.Sanity.Conformal

lemma inner_eq (z v : ℂ) : ⟪z, v⟫_ℝ = z.re * v.re + z.im * v.im := by
  simp [Complex.inner, mul_re, conj_re, conj_im]
  ring

open FubiniStudy

lemma fderiv_radial {h : ℝ → ℝ} {d : ℝ} {z : ℂ} (hh : HasDerivAt h d (fsS z)) (v : ℂ) :
    fderiv ℝ (fun y => h (fsS y)) z v = 2 * d * ⟪z, v⟫_ℝ := by
  rw [(show HasFDerivAt (fun y => h (fsS y)) _ z from
    hh.comp_hasFDerivAt z (hasFDerivAt_fsS z)).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

def sqX (z : ℂ) : ℝ := (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2)

lemma sqX_eq (z : ℂ) : sqX z = 2 / fsS z - 1 := by
  have := fsS_pos z
  rw [sqX, show 1 + ‖z‖ ^ 2 = fsS z from rfl, show 1 - ‖z‖ ^ 2 = 2 - fsS z by rw [fsS]; ring]
  field_simp

def sqDensity (z : ℂ) : ℝ := (1 + sqX z / 2) * fsDensity z

lemma sqDensity_eq (z : ℂ) : sqDensity z = (fsS z + 2) / fsS z ^ 3 := by
  have := (fsS_pos z).ne'
  rw [sqDensity, sqX_eq, fsDensity_eq]
  field_simp
  ring

lemma sqDensity_pos (z : ℂ) : 0 < sqDensity z := by
  rw [sqDensity_eq]; have := fsS_pos z; positivity

lemma contDiff_sqDensity : ContDiff ℝ ∞ sqDensity := by
  rw [show sqDensity = fun z => (fsS z + 2) / fsS z ^ 3 from funext sqDensity_eq]
  exact (contDiff_fsS.add contDiff_const).div (contDiff_fsS.pow 3)
    fun z => pow_ne_zero 3 (fsS_pos z).ne'

def sqA (z : ℂ) : ℂ := (1 / (fsS z + 2) - 3 / fsS z) • conj z

lemma contDiff_sqA : ContDiff ℝ ∞ sqA :=
  ((contDiff_const.div (contDiff_fsS.add contDiff_const) fun z => by
      have := fsS_pos z; positivity).sub
    (contDiff_const.div contDiff_fsS fun z => (fsS_pos z).ne')).smul
    conjCLE.toContinuousLinearMap.contDiff

lemma fderiv_sqDensity (z v : ℂ) : fderiv ℝ sqDensity z v = 2 * sqDensity z * (sqA z * v).re := by
  have hs := fsS_pos z
  have h : HasDerivAt (fun s : ℝ => (s + 2) / s ^ 3)
      ((1 * fsS z ^ 3 - (fsS z + 2) * (↑3 * fsS z ^ (3 - 1))) / (fsS z ^ 3) ^ 2) (fsS z) :=
    ((hasDerivAt_id _).add_const 2).div (hasDerivAt_pow 3 _) (by positivity)
  conv_lhs => rw [show sqDensity = fun z => (fun s : ℝ => (s + 2) / s ^ 3) (fsS z) from
    funext sqDensity_eq]
  rw [fderiv_radial h, sqDensity_eq, inner_eq]
  simp only [sqA, Complex.real_smul, mul_re, mul_im, ofReal_re, ofReal_im, conj_re, conj_im]
  field_simp
  ring

lemma fderiv_sqA_apply (z v : ℂ) :
    fderiv ℝ sqA z v = ((1 / (fsS z + 2) - 3 / fsS z : ℝ) : ℂ) * conj v +
      ((2 * (3 / fsS z ^ 2 - 1 / (fsS z + 2) ^ 2) * (z.re * v.re + z.im * v.im) : ℝ) : ℂ) *
        conj z := by
  have hs := fsS_pos z
  have h2 : fsS z + 2 ≠ 0 := by positivity
  have hk := (((hasDerivAt_const (fsS z) (1 : ℝ)).div ((hasDerivAt_id (fsS z)).add_const 2)
    h2).sub ((hasDerivAt_const (fsS z) (3 : ℝ)).div (hasDerivAt_id (fsS z)) hs.ne'))
  have h := (hk.comp_hasFDerivAt z (hasFDerivAt_fsS z)).smul
    conjCLE.toContinuousLinearMap.hasFDerivAt
  rw [(show HasFDerivAt sqA _ z from h).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearEquiv.coe_coe, conjCLE_apply, Complex.real_smul, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    Complex.inner, mul_re, conj_re, conj_im, nsmul_eq_mul, id, Function.comp_apply,
    Pi.sub_apply, Pi.div_apply]
  push_cast
  field_simp
  ring

def sqRicci (z : ℂ) : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℝ :=
  cfFormC (fun y => 24 * (fsS y + 1) / (fsS y ^ 2 * (fsS y + 2) ^ 2)) z

def sqKahler : KahlerStructure 𝓘(ℝ, ℂ) (cfForm sqDensity) :=
  cfKahler contDiff_sqDensity sqDensity_pos

def sqKahlerConnection : KahlerConnection sqKahler :=
  cfKahlerConnection contDiff_sqDensity sqDensity_pos contDiff_sqA fderiv_sqDensity

def sqLiouville : LiouvilleMeasure 𝓘(ℝ, ℂ) (cfForm sqDensity) :=
  cfLiouville sqDensity_pos

theorem sqRicci_isRicciForm : IsRicciForm sqKahler sqRicci := by
  refine cf_isRicciForm _ _ contDiff_sqA fderiv_sqDensity _ fun x v w => ?_
  change cfFormC _ x v w = _
  rw [cfForm_apply, fderiv_sqA_apply, fderiv_sqA_apply]
  have := (fsS_pos x).ne'
  have h2 : fsS x + 2 ≠ 0 := by have := fsS_pos x; positivity
  simp only [mul_re, mul_im, sub_im, add_re, add_im, ofReal_re, ofReal_im,
    conj_re, conj_im]
  rw [fsS_eq] at this h2 ⊢
  field_simp
  ring

lemma contDiff_sqX : ContDiff ℝ ∞ sqX :=
  (contDiff_const.sub (contDiff_norm_sq ℝ)).div (contDiff_const.add (contDiff_norm_sq ℝ))
    fun z => by positivity

lemma sqX_mem (z : ℂ) : -1 < sqX z ∧ sqX z ≤ 1 := by
  have hs := fsS_pos z
  have h1 : 1 ≤ fsS z := by rw [fsS]; nlinarith [sq_nonneg ‖z‖]
  have h2 : 0 < 2 / fsS z := by positivity
  have h3 : 2 / fsS z ≤ 2 := div_le_self (by norm_num) h1
  rw [sqX_eq]
  constructor <;> linarith

def sqF0 (z : ℂ) : ℝ := -(1 / 2) * Real.log (1 + sqX z / 2) + sqX z / 4

lemma contDiff_sqF0 : ContDiff ℝ ∞ sqF0 :=
  (contDiff_const.mul ((contDiff_const.add (contDiff_sqX.div_const 2)).log fun z => by
    have := (sqX_mem z).1; linarith)).add (contDiff_sqX.div_const 4)

lemma abs_sqF0_le (z : ℂ) : |sqF0 z| ≤ 1 := by
  obtain ⟨h1, h2⟩ := sqX_mem z
  set y := 1 + sqX z / 2 with hy
  have hy0 : 0 < y := by linarith
  have hup := Real.log_le_sub_one_of_pos hy0
  have hlo := Real.one_sub_inv_le_log_of_pos hy0
  have hmul : y * y⁻¹ = 1 := mul_inv_cancel₀ hy0.ne'
  have hinv : y⁻¹ ≤ 2 := by nlinarith [inv_pos.mpr hy0]
  rw [sqF0, ← hy, abs_le]
  constructor <;> linarith

lemma sqF0_eq : sqF0 = fun z =>
    (fun s : ℝ => -(1 / 2) * Real.log (1 + (2 / s - 1) / 2) + (2 / s - 1) / 4) (fsS z) := by
  funext z; simp only [sqF0, sqX_eq]

def sqF1 (z : ℂ) : ℝ := (fsS z - 2) / (fsS z ^ 2 * (fsS z + 2))

def sqF2 (z : ℂ) : ℝ := -4 * (fsS z ^ 2 - 2 * fsS z - 4) / (fsS z ^ 3 * (fsS z + 2) ^ 2)

lemma fderiv_sqF0 (y v : ℂ) : fderiv ℝ sqF0 y v = sqF1 y * ⟪y, v⟫_ℝ := by
  have hs := fsS_pos y
  set s := fsS y with hsdef
  have hq : 0 < 1 + (2 / s - 1) / 2 := by
    have : 0 < 2 / s := by positivity
    linarith
  have hin := ((((hasDerivAt_const s (2 : ℝ)).div (hasDerivAt_id s) hs.ne').sub_const
    1).div_const 2).const_add 1
  have hg := ((hin.log hq.ne').const_mul (-(1 / 2))).add
    ((((hasDerivAt_const s (2 : ℝ)).div (hasDerivAt_id s) hs.ne').sub_const 1).div_const 4)
  have hg' : HasDerivAt (fun t : ℝ => -(1 / 2) * Real.log (1 + (2 / t - 1) / 2) +
      (2 / t - 1) / 4) ((s - 2) / (2 * s ^ 2 * (s + 2))) s :=
    have h2 : 2 + s ≠ 0 := ne_of_gt (by linarith)
    have e : 1 + (2 / s - 1) / 2 = (2 + s) / (2 * s) := by field_simp; ring
    hg.congr_deriv (by simp only [id, Pi.div_apply]; rw [e]; field_simp; ring)
  rw [sqF0_eq, fderiv_radial hg', sqF1, ← hsdef]
  field_simp

lemma differentiable_sqF1 : Differentiable ℝ sqF1 :=
  ((contDiff_fsS.sub contDiff_const).div ((contDiff_fsS.pow 2).mul
    (contDiff_fsS.add contDiff_const)) fun z => by
      have := fsS_pos z; positivity).differentiable (by simp)

lemma fderiv_sqF1 (y u : ℂ) : fderiv ℝ sqF1 y u = sqF2 y * ⟪y, u⟫_ℝ := by
  have hs := fsS_pos y
  have hq := ((hasDerivAt_id (fsS y)).sub_const 2).div
    ((hasDerivAt_pow 2 (fsS y)).mul ((hasDerivAt_id (fsS y)).add_const 2))
    (by positivity : fsS y ^ 2 * (id (fsS y) + 2) ≠ 0)
  rw [show sqF1 = fun z => (fun s : ℝ => (s - 2) / (s ^ 2 * (s + 2))) (fsS z) from rfl,
    fderiv_radial (show HasDerivAt (fun s : ℝ => (s - 2) / (s ^ 2 * (s + 2))) _ (fsS y) from hq),
    sqF2]
  have h2 : fsS y + 2 ≠ 0 := ne_of_gt (by linarith)
  simp only [id, Pi.mul_apply]
  field_simp
  ring

def sqC : ℝ := -(∫ z, sqF0 z ∂sqLiouville.μ) / sqLiouville.μ.real Set.univ

def sqPotential (z : ℂ) : ℝ := sqF0 z + sqC

lemma sqDensity_le (z : ℂ) : ‖sqDensity z‖ ≤ 3 * (1 + ‖z‖ ^ 2) ^ (-(4 : ℝ) / 2) := by
  have hs := fsS_pos z
  have h1 : 0 ≤ fsS z - 1 := by rw [show fsS z - 1 = ‖z‖ ^ 2 by rw [fsS]; ring]; positivity
  rw [Real.norm_eq_abs, abs_of_pos (sqDensity_pos z), show -(4 : ℝ) / 2 = -2 by norm_num,
    Real.rpow_neg (by positivity), Real.rpow_two, show 1 + ‖z‖ ^ 2 = fsS z from rfl,
    sqDensity_eq]
  have : 3 * (fsS z ^ 2)⁻¹ - (fsS z + 2) / fsS z ^ 3 = 2 * (fsS z - 1) / fsS z ^ 3 := by
    field_simp; ring
  have : 0 ≤ 2 * (fsS z - 1) / fsS z ^ 3 := div_nonneg (by linarith) (by positivity)
  linarith

lemma measurable_sqDensity : Measurable fun z => ENNReal.ofReal (sqDensity z) :=
  ENNReal.measurable_ofReal.comp contDiff_sqDensity.continuous.measurable

theorem sqLiouville_finite : IsFiniteMeasure sqLiouville.μ :=
  isFiniteMeasure_withDensity_ofReal (((integrable_rpow_neg_one_add_norm_sq (μ := volume)
    (E := ℂ) (r := 4) (by rw [Complex.finrank_real_complex]; norm_num)).const_mul 3).mono'
      contDiff_sqDensity.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall sqDensity_le)).2

theorem sqLiouville_pos : 0 < sqLiouville.μ.real Set.univ := by
  have := sqLiouville_finite
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  change volume.withDensity (fun z => ENNReal.ofReal (sqDensity z)) Set.univ ≠ 0
  rw [Ne, withDensity_apply_eq_zero measurable_sqDensity]
  have : {x | ENNReal.ofReal (sqDensity x) ≠ 0} ∩ Set.univ = Set.univ := by
    ext z; simp [sqDensity_pos z]
  rw [this]
  exact isOpen_univ.measure_ne_zero volume Set.univ_nonempty

lemma integrable_sqF0 : Integrable sqF0 sqLiouville.μ := by
  have := sqLiouville_finite
  exact Integrable.of_bound contDiff_sqF0.continuous.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact abs_sqF0_le z)

lemma fderiv_sqPotential (y v : ℂ) : fderiv ℝ sqPotential y v = sqF1 y * ⟪y, v⟫_ℝ := by
  rw [show sqPotential = fun z => sqF0 z + sqC from rfl, fderiv_add_const, fderiv_sqF0]

lemma ddc_sqPotential {X Y : ℂ → ℂ} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) (x : ℂ) :
    ddc sqKahler sqPotential X Y x =
      (2 * sqF1 x + ‖x‖ ^ 2 * sqF2 x) * ((X x).re * (Y x).im - (X x).im * (Y x).re) :=
  ddc_radial _ _ fderiv_sqPotential differentiable_sqF1 fderiv_sqF1 hX hY x

lemma sqRicci_eq (x v w : ℂ) :
    sqRicci x v w = 2 * ((1 : ℕ) : ℝ) * cfFormC sqDensity x v w +
      (2 * sqF1 x + ‖x‖ ^ 2 * sqF2 x) * (v.re * w.im - v.im * w.re) := by
  change cfFormC _ x v w = _
  rw [cfForm_apply, cfForm_apply, sqDensity_eq, sqF1, sqF2,
    show ‖x‖ ^ 2 = fsS x - 1 by rw [fsS]; ring]
  have := fsS_pos x
  field_simp
  ring

end FlatConnection.SUnModuli.Sanity.Conformal

namespace FlatConnection.SUnModuli.Sanity

open Conformal FubiniStudy

theorem sqRicciPotential : IsRicciPotential sqKahler sqLiouville 1 sqRicci sqPotential where
  isRicciForm := sqRicci_isRicciForm
  contMDiff := (contDiff_sqF0.add contDiff_const).contMDiff
  integral_eq_zero := by
    have := sqLiouville_finite
    have hμ := sqLiouville_pos.ne'
    change ∫ z, (sqF0 z + sqC) ∂sqLiouville.μ = 0
    rw [integral_add integrable_sqF0 (integrable_const _), integral_const, smul_eq_mul, sqC]
    field_simp
    ring
  ric_eq X Y hX hY x := by
    rw [contMDiff_vectorSpace_iff_contDiff] at hX hY
    rw [ddc_sqPotential hX hY x]
    exact sqRicci_eq x (X x) (Y x)

theorem ddc_sqPotential_zero :
    ddc sqKahler sqPotential (fun _ => (1 : ℂ)) (fun _ => Complex.I) 0 = -2 / 3 := by
  rw [ddc_sqPotential contDiff_const contDiff_const 0]
  simp only [sqF1, sqF2, fsS]
  norm_num

end FlatConnection.SUnModuli.Sanity

end

noncomputable section

namespace FlatConnection.SUnModuli.Sanity

theorem genusOneRelator_eq :
    FreeGroup.map some (FreeGroup.mk (surfaceWord 1)) =
      (FreeGroup.of (some (0, 0)) * FreeGroup.of (some (0, 1)) * (FreeGroup.of (some (0, 0)))⁻¹ *
        (FreeGroup.of (some (0, 1)))⁻¹ : FreeGroup (Option (Fin 1 × Fin 2))) := by
  rw [FreeGroup.map_eq_lift, TorusModuli.lift_surfaceWord_one]
  rfl

def q8Centre : Subgroup.center (QuaternionGroup 2) :=
  ⟨QuaternionGroup.a 2, Subgroup.mem_center_iff.mpr (by decide)⟩

def genusTwoTupleB : Option (Fin 2 × Fin 2) → GenusTwo.SU2 := fun x =>
  Option.elim x GenusTwo.cen (fun p =>
    if p.1 = 0 then (if p.2 = 0 then GenusTwo.qI else GenusTwo.qJ)
    else (if p.2 = 0 then GenusTwo.cen else 1))

theorem genusTwoTupleB_mem :
    genusTwoTupleB ∈ centralHolonomyVariety 2 GenusTwo.SU2 (specialUnitaryCentre 2 1) := by
  refine ⟨fun r hr => ?_, rfl⟩
  rcases hr with rfl | ⟨x, rfl⟩
  · rw [GenusTwo.lift_surface]
    have e00 : genusTwoTupleB (some (0, 0)) = GenusTwo.qI := rfl
    have e01 : genusTwoTupleB (some (0, 1)) = GenusTwo.qJ := rfl
    have e10 : genusTwoTupleB (some (1, 0)) = GenusTwo.cen := rfl
    have e11 : genusTwoTupleB (some (1, 1)) = 1 := rfl
    have en : genusTwoTupleB none = GenusTwo.cen := rfl
    rw [e00, e01, e10, e11, en, GenusTwo.qI_mul_qJ]
    group
  · have en : genusTwoTupleB none = GenusTwo.cen := rfl
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [en, GenusTwo.cen_comm]
    group

theorem surfaceExtensionRels_genusOne_test :
    (FreeGroup.of (some (0, 0)) * FreeGroup.of (some (0, 1)) * (FreeGroup.of (some (0, 0)))⁻¹ *
        (FreeGroup.of (some (0, 1)))⁻¹ * (FreeGroup.of none)⁻¹ :
        FreeGroup (Option (Fin 1 × Fin 2))) ∈ surfaceExtensionRels 1 ∧
      (FreeGroup.of (some (0, 0)) * FreeGroup.of (some (0, 1)) * (FreeGroup.of (some (0, 0)))⁻¹ *
        (FreeGroup.of (some (0, 1)))⁻¹ * FreeGroup.of none :
        FreeGroup (Option (Fin 1 × Fin 2))) ∉ surfaceExtensionRels 1 := by
  refine ⟨Set.mem_insert_iff.mpr (Or.inl (by rw [genusOneRelator_eq])), fun h => ?_⟩
  let χ : FreeGroup (Option (Fin 1 × Fin 2)) →* Multiplicative ℤ :=
    FreeGroup.lift fun o => o.elim (Multiplicative.ofAdd 1) fun _ => 1
  rcases h with h | ⟨x, hx⟩
  · rw [genusOneRelator_eq] at h
    have h' := congrArg χ h
    simp only [χ, map_mul, map_inv, FreeGroup.lift_apply_of, Option.elim_some, Option.elim_none,
      inv_one, one_mul] at h'
    exact absurd h' (by decide)
  · have h' := congrArg χ hx
    simp only [χ, map_mul, map_inv, FreeGroup.lift_apply_of, Option.elim_some, Option.elim_none,
      inv_one, one_mul, mul_one, mul_inv_cancel] at h'
    exact absurd h' (by decide)

theorem surfaceGroupExtension_genusOne_test :
    ¬ Commute (PresentedGroup.of (some (0, 0)) : SurfaceGroupExtension 1)
        (PresentedGroup.of (some (0, 1))) ∧
      Commute (PresentedGroup.of (some (0, 0)) : SurfaceGroupExtension 1)
        (PresentedGroup.of none) := by
  refine ⟨fun h => ?_, (Subgroup.mem_center_iff.mp (centre_mem_center 1) _)⟩
  have h' := congrArg (PresentedGroup.toGroup q8Gen_rels) h.eq
  simp only [map_mul, PresentedGroup.toGroup.of] at h'
  exact absurd h' (by decide)

theorem centre_genusOne_eq_commutator :
    SurfaceGroupExtension.centre 1 =
      (PresentedGroup.of (some (0, 0)) * PresentedGroup.of (some (0, 1)) *
        (PresentedGroup.of (some (0, 0)))⁻¹ * (PresentedGroup.of (some (0, 1)))⁻¹ :
        SurfaceGroupExtension 1) := by
  have h := PresentedGroup.one_of_mem (rels := surfaceExtensionRels 1) (Set.mem_insert _ _)
  rw [genusOneRelator_eq, map_mul, map_inv, mul_inv_eq_one] at h
  simp only [map_mul, map_inv] at h
  exact h.symm

theorem toSurfaceGroup_genusOne_test :
    SurfaceGroupExtension.toSurfaceGroup 1
        (PresentedGroup.of (some (0, 0)) * PresentedGroup.of none) = PresentedGroup.of (0, 0) ∧
      (PresentedGroup.of (0, 0) : PresentedGroup {FreeGroup.mk (surfaceWord 1)}) ≠ 1 := by
  refine ⟨by simp [SurfaceGroupExtension.toSurfaceGroup], fun h => ?_⟩
  have hr : ∀ r ∈ ({FreeGroup.mk (surfaceWord 1)} : Set (FreeGroup (Fin 1 × Fin 2))),
      FreeGroup.lift (fun p : Fin 1 × Fin 2 =>
        if p.2 = 0 then Multiplicative.ofAdd (1 : ℤ) else 1) r = 1 := by
    intro r hr
    rw [Set.mem_singleton_iff] at hr
    subst hr
    rw [TorusModuli.lift_surfaceWord_one]
    simp
  have h' := congrArg (PresentedGroup.toGroup hr) h
  simp only [PresentedGroup.toGroup.of, map_one] at h'
  exact absurd h' (by decide)

theorem centreAut_genusOne_test :
    MulAut.conj (PresentedGroup.of (some (0, 0)) : SurfaceGroupExtension 1) ∈
        SurfaceGroupExtension.centreAut 1 ∧
      MulAut.conj (PresentedGroup.of (some (0, 0)) : SurfaceGroupExtension 1) ≠ 1 := by
  refine ⟨?_, fun h => ?_⟩
  · rw [MulAction.mem_stabilizer_iff, MulAut.smul_def, MulAut.conj_apply,
      Subgroup.mem_center_iff.mp (centre_mem_center 1) _, mul_inv_cancel_right]
  have h' := congrArg (fun φ : MulAut (SurfaceGroupExtension 1) =>
    φ (PresentedGroup.of (some (0, 1)))) h
  simp only [MulAut.conj_apply, MulAut.one_apply] at h'
  exact surfaceGroupExtension_genusOne_test.1 (mul_inv_eq_iff_eq_mul.mp h')

theorem centralHolonomyVariety_q8_test :
    q8Gen ∈ centralHolonomyVariety 1 (QuaternionGroup 2) q8Centre ∧
      (fun o : Option (Fin 1 × Fin 2) => o.elim (QuaternionGroup.a 2) fun _ => 1) ∉
        centralHolonomyVariety 1 (QuaternionGroup 2) q8Centre := by
  refine ⟨⟨q8Gen_rels, rfl⟩, fun h => ?_⟩
  have h1 := h.1 _ (Set.mem_insert _ _)
  rw [genusOneRelator_eq] at h1
  simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Option.elim_some, Option.elim_none,
    inv_one, one_mul, inv_eq_one] at h1
  exact absurd h1 (by decide)

theorem specialUnitaryCentre_four_one :
    ((specialUnitaryCentre 4 1 : Matrix.specialUnitaryGroup (Fin 4) ℂ) :
      Matrix (Fin 4) (Fin 4) ℂ) = Complex.I • 1 := by
  have he : (2 * π * ((1 : ZMod 4).val : ℝ) / ((4 : ℕ) : ℝ)) = π / 2 := by
    rw [show (1 : ZMod 4).val = 1 from rfl]
    push_cast
    ring
  show exp (((2 * π * ((1 : ZMod 4).val : ℝ) / ((4 : ℕ) : ℝ)) : ℝ) * Complex.I) •
    (1 : Matrix (Fin 4) (Fin 4) ℂ) = _
  rw [he]
  push_cast
  rw [exp_pi_div_two_mul_I]

theorem specialUnitaryModuli_genusTwo_two_points :
    (Quotient.mk'' ⟨GenusTwo.ρ₀, GenusTwo.ρ₀_mem⟩ : SpecialUnitaryModuli 2 2 1) ≠
      Quotient.mk'' ⟨genusTwoTupleB, genusTwoTupleB_mem⟩ := by
  intro h
  obtain ⟨k, hk⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact' h))
  have h' := congrArg (fun ρ : centralHolonomyVariety 2 GenusTwo.SU2 (specialUnitaryCentre 2 1) =>
    ρ.1 (some (1, 0))) hk
  change ConjAct.ofConjAct k * GenusTwo.cen * (ConjAct.ofConjAct k)⁻¹ = 1 at h'
  rw [← GenusTwo.cen_comm, mul_inv_cancel_right] at h'
  exact GenusTwo.cen_ne_one h'

end FlatConnection.SUnModuli.Sanity

namespace FlatConnection.SUnModuli.Sanity

def prqBeta (c : ℝ) : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.compL ℝ ℂ ℝ ℂ ((-(c / 2) * Complex.I) • Complex.ofRealCLM)).comp
    ((innerSL ℝ (E := ℂ)).comp FubiniStudy.mulI)

theorem prqBeta_apply (c : ℝ) (y v : ℂ) :
    prqBeta c y v = -(c / 2) * Complex.I * ((y.re * v.im - y.im * v.re : ℝ) : ℂ) := by
  change (-(c / 2) * Complex.I) * ((⟪Complex.I * y, v⟫_ℝ : ℝ) : ℂ) = _
  congr 2
  rw [Complex.inner]
  simp only [map_mul, conj_I, mul_re, mul_im, conj_re, conj_im, neg_re, neg_im, I_re, I_im]; ring

theorem prqBeta_antisymm_apply (c : ℝ) (x u w s : ℂ) :
    (prqBeta c u w - prqBeta c w u) * s =
      (-(Complex.I * ((c * Conformal.cfFormC (fun _ => 1) x u w : ℝ) : ℂ))) * s := by
  rw [Conformal.cfForm_apply, prqBeta_apply, prqBeta_apply]
  push_cast
  ring

def prqCov (c : ℝ) : CovariantDerivative 𝓘(ℝ, ℂ) ℂ (Trivial ℂ ℂ) :=
  FubiniStudy.flatCov.addOneForm fun x => (ContinuousLinearMap.lsmul ℝ ℂ).flip (prqBeta c x)

theorem prqCovSmooth (c : ℝ) :
    CovariantDerivative.ContMDiffCovariantDerivative (prqCov c) ∞ := by
  refine ⟨⟨fun {σ} hσ => ?_⟩⟩
  rw [contMDiffOn_univ] at hσ ⊢
  intro x₀
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  simp [ContinuousLinearMap.inCoordinates]
  rw [FubiniStudy.contMDiff_trivial_iff] at hσ
  have h1 : ContDiff ℝ ∞ (fun x => fderiv ℝ (σ : ℂ → ℂ) x + (σ x : ℂ) • prqBeta c x) :=
    (hσ.fderiv_right le_rfl).add (hσ.smul (prqBeta c).contDiff)
  exact (h1.contMDiff.contMDiffAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => ContinuousLinearMap.comp_id _)

theorem prqCov_apply (c : ℝ) (σ : Π z : ℂ, Trivial ℂ ℂ z) (x v : ℂ) :
    prqCov c σ x v = fderiv ℝ (σ : ℂ → ℂ) x v + σ x * prqBeta c x v :=
  rfl

theorem prqCov_smul (c : ℝ) (a : ℂ) {σ : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ) (x v : ℂ) :
    prqCov c (a • σ) x v = a * (fderiv ℝ σ x v + σ x * prqBeta c x v) := by
  rw [prqCov_apply, fderiv_const_smul (hσ.differentiable (by simp) x)]
  change a * fderiv ℝ σ x v + a * σ x * prqBeta c x v = _
  ring

theorem prqCov_inner (c : ℝ) {σ τ : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ) (hτ : ContDiff ℝ ∞ τ)
    (x v : ℂ) :
    fderiv ℝ (fun y => ⟪σ y, τ y⟫_ℂ) x v = ⟪fderiv ℝ σ x v + σ x * prqBeta c x v, τ x⟫_ℂ +
      ⟪σ x, fderiv ℝ τ x v + τ x * prqBeta c x v⟫_ℂ := by
  rw [FubiniStudy.flat_inner hσ hτ x v]
  simp only [RCLike.inner_apply, prqBeta_apply, map_add, map_mul, map_neg, map_div₀,
    conj_ofReal, conj_I, map_ofNat]
  ring

theorem prq_curvature (c : ℝ) {σ X Y : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ) (hX : ContDiff ℝ ∞ X)
    (hY : ContDiff ℝ ∞ Y) (x : ℂ) :
    (fderiv ℝ (fun y => fderiv ℝ σ y (Y y) + σ y * prqBeta c y (Y y)) x (X x) +
        (fderiv ℝ σ x (Y x) + σ x * prqBeta c x (Y x)) * prqBeta c x (X x)) -
      (fderiv ℝ (fun y => fderiv ℝ σ y (X y) + σ y * prqBeta c y (X y)) x (Y x) +
        (fderiv ℝ σ x (X x) + σ x * prqBeta c x (X x)) * prqBeta c x (Y x)) -
      (fderiv ℝ σ x (fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x)) +
        σ x * prqBeta c x (fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x))) =
      (prqBeta c (X x) (Y x) - prqBeta c (Y x) (X x)) * σ x := by
  have hσd : DifferentiableAt ℝ σ x := hσ.differentiable (by simp) x
  have hσ' : DifferentiableAt ℝ (fderiv ℝ σ) x :=
    (contDiff_infty_iff_fderiv.mp hσ).2.differentiable (by simp) x
  have hD : ∀ Z : ℂ → ℂ, ContDiff ℝ ∞ Z → ∀ u,
      fderiv ℝ (fun y => fderiv ℝ σ y (Z y) + σ y * prqBeta c y (Z y)) x u =
        fderiv ℝ (fderiv ℝ σ) x u (Z x) + fderiv ℝ σ x (fderiv ℝ Z x u) +
          (σ x * (prqBeta c x (fderiv ℝ Z x u) + prqBeta c u (Z x)) +
            prqBeta c x (Z x) * fderiv ℝ σ x u) := by
    intro Z hZ u
    have hZd : DifferentiableAt ℝ Z x := hZ.differentiable (by simp) x
    have hA := hσ'.hasFDerivAt.clm_apply hZd.hasFDerivAt
    have hB := (prqBeta c).hasFDerivAt_of_bilinear (hasFDerivAt_id x) hZd.hasFDerivAt
    have hC := hσd.hasFDerivAt.mul hB
    change fderiv ℝ ((fun y => fderiv ℝ σ y (Z y)) + σ * fun y => prqBeta c (id y) (Z y)) x u = _
    rw [(hA.add hC).fderiv]
    simp
    ring
  have hs := (hσ.contDiffAt (x := x)).isSymmSndFDerivAt
    (by simp only [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out) (X x) (Y x)
  rw [hD Y hY, hD X hX, map_sub, map_sub]
  linear_combination hs

theorem prqCov_gauss_apply (c c' : ℝ) (x v : ℂ) :
    prqCov c (fun z => ((Real.exp (-(c' / 4) * ‖z‖ ^ 2) : ℝ) : ℂ)) x v =
      ((Real.exp (-(c' / 4) * ‖x‖ ^ 2) : ℝ) : ℂ) *
        (-(c' / 2) * ((x.re * v.re + x.im * v.im : ℝ) : ℂ) -
          c / 2 * Complex.I * ((x.re * v.im - x.im * v.re : ℝ) : ℂ)) := by
  have hg : HasFDerivAt (fun z : ℂ => ‖z‖ ^ 2) (fderiv ℝ (fun z : ℂ => ‖z‖ ^ 2) x) x :=
    ((hasFDerivAt_id x).norm_sq).differentiableAt.hasFDerivAt
  have he := (hg.const_mul (-(c' / 4))).exp
  have hs := Complex.ofRealCLM.hasFDerivAt.comp x he
  rw [prqCov_apply, prqBeta_apply]
  change fderiv ℝ (Complex.ofRealCLM ∘ fun z : ℂ => Real.exp (-(c' / 4) * ‖z‖ ^ 2)) x v + _ = _
  rw [hs.fderiv]
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Complex.ofRealCLM_apply]
  rw [FubiniStudy.fderiv_normSq_apply]
  push_cast
  ring

theorem prqGauss_contDiff (c' : ℝ) :
    ContDiff ℝ ∞ fun z : ℂ => ((Real.exp (-(c' / 4) * ‖z‖ ^ 2) : ℝ) : ℂ) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_norm_sq ℝ)).exp

theorem holomorphicSections_gaussian_test :
    (∃ P : PrequantumConnection 𝓘(ℝ, ℂ) (Trivial ℂ ℂ) ((1 : ℝ) • Conformal.cfForm fun _ => 1),
        P.cov = prqCov 1) ∧
      ∀ P : PrequantumConnection 𝓘(ℝ, ℂ) (Trivial ℂ ℂ) ((1 : ℝ) • Conformal.cfForm fun _ => 1),
        P.cov = prqCov 1 →
          (fun z => ((Real.exp (-(1 / 4) * ‖z‖ ^ 2) : ℝ) : ℂ) : Π z : ℂ, Trivial ℂ ℂ z) ∈
              holomorphicSections
                (Conformal.cfKahler (ρ := fun _ => 1) contDiff_const fun _ => one_pos) P ∧
            (fun _ => 1 : Π z : ℂ, Trivial ℂ ℂ z) ∉
              holomorphicSections
                (Conformal.cfKahler (ρ := fun _ => 1) contDiff_const fun _ => one_pos) P := by
  refine ⟨⟨{
              cov := prqCov 1
              contMDiff_cov := prqCovSmooth 1
              finrank_eq_one := fun _ => Module.finrank_self ℂ
              contMDiff_smul := fun a σ hσ => by
                rw [FubiniStudy.contMDiff_trivial_iff] at hσ ⊢
                exact hσ.const_smul a
              cov_smul := fun a σ hσ x v => by
                rw [FubiniStudy.contMDiff_trivial_iff] at hσ
                exact prqCov_smul 1 a hσ x v
              contMDiff_inner := fun σ τ hσ hτ => by
                rw [FubiniStudy.contMDiff_trivial_iff] at hσ hτ
                rw [contMDiff_iff_contDiff]
                exact hσ.inner ℂ hτ
              cov_inner := fun σ τ hσ hτ x v => by
                rw [FubiniStudy.contMDiff_trivial_iff] at hσ hτ
                rw [mfderiv_eq_fderiv]
                exact prqCov_inner 1 hσ hτ x v
              curvature := fun σ X Y hσ hX hY x => by
                rw [FubiniStudy.contMDiff_trivial_iff] at hσ
                rw [contMDiff_vectorSpace_iff_contDiff] at hX hY
                rw [FubiniStudy.mlieBracket_apply]
                refine (prq_curvature 1 hσ hX hY x).trans ?_
                exact prqBeta_antisymm_apply 1 x _ _ _ }, rfl⟩, fun P hP => ?_⟩
  refine ⟨⟨FubiniStudy.contMDiff_trivial_iff.mpr (prqGauss_contDiff 1), fun x v => ?_⟩, ?_⟩
  · have key : ∀ w : ℂ,
        prqCov 1 (fun z => ((Real.exp (-(1 / 4) * ‖z‖ ^ 2) : ℝ) : ℂ)) x (Complex.I * w) =
          Complex.I * prqCov 1 (fun z => ((Real.exp (-(1 / 4) * ‖z‖ ^ 2) : ℝ) : ℂ)) x w := by
      intro w
      rw [prqCov_gauss_apply, prqCov_gauss_apply]
      apply Complex.ext <;> simp <;> ring
    rw [hP]
    exact key v
  · rintro ⟨-, h⟩
    have e : (fun _ => 1 : Π z : ℂ, Trivial ℂ ℂ z) =
        fun z => ((Real.exp (-(0 / 4) * ‖z‖ ^ 2) : ℝ) : ℂ) := by
      funext z; simp
    have h1 : prqCov 1 (fun _ => 1 : Π z : ℂ, Trivial ℂ ℂ z) 1 (Complex.I * 1 : ℂ) =
        Complex.I * prqCov 1 (fun _ => 1 : Π z : ℂ, Trivial ℂ ℂ z) 1 (1 : ℂ) := by
      rw [← hP]
      exact h 1 (1 : ℂ)
    rw [e, prqCov_gauss_apply, prqCov_gauss_apply] at h1
    have h2 := congrArg Complex.im h1
    simp at h2

theorem holomorphicSections_levelTwo_test :
    (∃ P : PrequantumConnection 𝓘(ℝ, ℂ) (Trivial ℂ ℂ)
        (((2 : ℕ+) : ℝ) • Conformal.cfForm fun _ => 1), P.cov = prqCov 2) ∧
      ∀ P : PrequantumConnection 𝓘(ℝ, ℂ) (Trivial ℂ ℂ)
          (((2 : ℕ+) : ℝ) • Conformal.cfForm fun _ => 1), P.cov = prqCov 2 →
        (fun z => ((Real.exp (-(2 / 4) * ‖z‖ ^ 2) : ℝ) : ℂ) : Π z : ℂ, Trivial ℂ ℂ z) ∈
            holomorphicSections
              (Conformal.cfKahler (ρ := fun _ => 1) contDiff_const fun _ => one_pos) P ∧
          (fun z => ((Real.exp (-(1 / 4) * ‖z‖ ^ 2) : ℝ) : ℂ) : Π z : ℂ, Trivial ℂ ℂ z) ∉
            holomorphicSections
              (Conformal.cfKahler (ρ := fun _ => 1) contDiff_const fun _ => one_pos) P := by
  have h2 : ((2 : ℕ+) : ℝ) = 2 := by norm_num
  refine ⟨⟨{
              cov := prqCov 2
              contMDiff_cov := prqCovSmooth 2
              finrank_eq_one := fun _ => Module.finrank_self ℂ
              contMDiff_smul := fun a σ hσ => by
                rw [FubiniStudy.contMDiff_trivial_iff] at hσ ⊢
                exact hσ.const_smul a
              cov_smul := fun a σ hσ x v => by
                rw [FubiniStudy.contMDiff_trivial_iff] at hσ
                exact prqCov_smul 2 a hσ x v
              contMDiff_inner := fun σ τ hσ hτ => by
                rw [FubiniStudy.contMDiff_trivial_iff] at hσ hτ
                rw [contMDiff_iff_contDiff]
                exact hσ.inner ℂ hτ
              cov_inner := fun σ τ hσ hτ x v => by
                rw [FubiniStudy.contMDiff_trivial_iff] at hσ hτ
                rw [mfderiv_eq_fderiv]
                exact prqCov_inner 2 hσ hτ x v
              curvature := fun σ X Y hσ hX hY x => by
                rw [FubiniStudy.contMDiff_trivial_iff] at hσ
                rw [contMDiff_vectorSpace_iff_contDiff] at hX hY
                rw [FubiniStudy.mlieBracket_apply, h2]
                refine (prq_curvature 2 hσ hX hY x).trans ?_
                exact prqBeta_antisymm_apply 2 x _ _ _ }, rfl⟩, fun P hP => ?_⟩
  refine ⟨⟨FubiniStudy.contMDiff_trivial_iff.mpr (prqGauss_contDiff 2), fun x v => ?_⟩, ?_⟩
  · have key : ∀ w : ℂ,
        prqCov 2 (fun z => ((Real.exp (-(2 / 4) * ‖z‖ ^ 2) : ℝ) : ℂ)) x (Complex.I * w) =
          Complex.I * prqCov 2 (fun z => ((Real.exp (-(2 / 4) * ‖z‖ ^ 2) : ℝ) : ℂ)) x w := by
      intro w
      rw [prqCov_gauss_apply, prqCov_gauss_apply]
      apply Complex.ext <;> simp <;> ring
    rw [hP]
    exact key v
  · rintro ⟨-, h⟩
    have h1 : prqCov 2 (fun z => ((Real.exp (-(1 / 4) * ‖z‖ ^ 2) : ℝ) : ℂ)) 1
        (Complex.I * 1 : ℂ) = Complex.I *
          prqCov 2 (fun z => ((Real.exp (-(1 / 4) * ‖z‖ ^ 2) : ℝ) : ℂ)) 1 (1 : ℂ) := by
      rw [← hP]
      exact h 1 (1 : ℂ)
    rw [prqCov_gauss_apply, prqCov_gauss_apply] at h1
    have hp := Real.exp_pos (-(1 / 4) * ‖(1 : ℂ)‖ ^ 2)
    generalize Real.exp (-(1 / 4) * ‖(1 : ℂ)‖ ^ 2) = g at h1 hp
    have h3 := congrArg Complex.im h1
    simp at h3
    linarith

/-- On the plane with the form `c dx ∧ dy`, the trivial Hermitian line bundle has the prequantum
connection `∇ = d - (i c / 2) (x dy - y dx)`, whose curvature is `-i` times the form. -/
theorem exists_prequantumConnection_plane (c : ℝ)
    (Ω : Π x : ℂ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℝ)
    (hΩ : ∀ x v w : ℂ, Ω x v w = c * (v.re * w.im - v.im * w.re)) :
    ∃ P : PrequantumConnection 𝓘(ℝ, ℂ) (Trivial ℂ ℂ) Ω, ∀ (σ : ℂ → ℂ) (x v : ℂ),
      P.cov σ x v = fderiv ℝ σ x v -
        c / 2 * Complex.I * ((x.re * v.im - x.im * v.re : ℝ) : ℂ) * σ x := by
  refine ⟨{
      cov := prqCov c
      contMDiff_cov := prqCovSmooth c
      finrank_eq_one := fun _ => Module.finrank_self ℂ
      contMDiff_smul := fun a σ hσ => by
        rw [FubiniStudy.contMDiff_trivial_iff] at hσ ⊢
        exact hσ.const_smul a
      cov_smul := fun a σ hσ x v => by
        rw [FubiniStudy.contMDiff_trivial_iff] at hσ
        exact prqCov_smul c a hσ x v
      contMDiff_inner := fun σ τ hσ hτ => by
        rw [FubiniStudy.contMDiff_trivial_iff] at hσ hτ
        rw [contMDiff_iff_contDiff]
        exact hσ.inner ℂ hτ
      cov_inner := fun σ τ hσ hτ x v => by
        rw [FubiniStudy.contMDiff_trivial_iff] at hσ hτ
        rw [mfderiv_eq_fderiv]
        exact prqCov_inner c hσ hτ x v
      curvature := fun σ X Y hσ hX hY x => by
        rw [FubiniStudy.contMDiff_trivial_iff] at hσ
        rw [contMDiff_vectorSpace_iff_contDiff] at hX hY
        rw [FubiniStudy.mlieBracket_apply, hΩ x (X x) (Y x)]
        have key : ∀ u w s : ℂ, (prqBeta c u w - prqBeta c w u) * s =
            (-(Complex.I * ((c * (u.re * w.im - u.im * w.re) : ℝ) : ℂ))) * s := by
          intro u w s
          rw [prqBeta_apply, prqBeta_apply]
          push_cast
          ring
        exact (prq_curvature c hσ hX hY x).trans (key _ _ _) }, fun σ x v => ?_⟩
  rw [prqCov_apply, prqBeta_apply]
  ring

theorem l2Inner_unitSquare_test :
    l2Inner (L := Trivial ℂ ℂ) (FubiniStudy.planeForm fun _ => 1)
        ((parallelepiped Complex.orthonormalBasisOneI).indicator fun _ => Complex.I)
        ((parallelepiped Complex.orthonormalBasisOneI).indicator fun _ => 3) =
      -3 * Complex.I := by
  obtain ⟨vol, hvol⟩ := (FubiniStudy.liouvilleMeasure_plane (fun _ => 1) volume).mpr (by simp)
  have hS : MeasurableSet (parallelepiped Complex.orthonormalBasisOneI) :=
    (show IsCompact ((fun t : Fin 2 → ℝ => ∑ i, t i • Complex.orthonormalBasisOneI i) ''
      Set.Icc 0 1) from isCompact_Icc.image (by fun_prop)).measurableSet
  rw [l2Inner_eq_integral vol, hvol]
  have e : (fun x : ℂ => ⟪(parallelepiped Complex.orthonormalBasisOneI).indicator
      (fun _ => Complex.I) x, (parallelepiped Complex.orthonormalBasisOneI).indicator
        (fun _ => (3 : ℂ)) x⟫_ℂ) =
      (parallelepiped Complex.orthonormalBasisOneI).indicator fun _ => -3 * Complex.I := by
    funext x
    by_cases hx : x ∈ parallelepiped Complex.orthonormalBasisOneI
    · simp only [Set.indicator_of_mem hx]
      change (3 : ℂ) * conj Complex.I = -3 * Complex.I
      rw [conj_I]
      ring
    · simp only [Set.indicator_of_notMem hx]
      change (0 : ℂ) * conj 0 = 0
      simp
  erw [e]
  rw [integral_indicator hS, setIntegral_const, measureReal_def,
    Complex.orthonormalBasisOneI.volume_parallelepiped]
  simp

theorem isRicciForm_fubiniStudy_test :
    IsRicciForm FubiniStudy.fsKahler FubiniStudy.fsRicci ∧
      ¬ IsRicciForm FubiniStudy.fsKahler FubiniStudy.fsForm := by
  have hRic : IsRicciForm FubiniStudy.fsKahler FubiniStudy.fsRicci := by
    refine ⟨inferInstance, FubiniStudy.fsKahlerConnection, fun x (v : ℂ) (w : ℂ) => ?_⟩
    change 2 * FubiniStudy.fsFormC x v w = LinearMap.trace ℝ ℂ
      (FubiniStudy.mulI.comp (FubiniStudy.fsR x v w) : ℂ →L[ℝ] ℂ) / 2
    rw [FubiniStudy.trace_eq_of_mul
      (Complex.I * (fderiv ℝ FubiniStudy.fsA x v * w - fderiv ℝ FubiniStudy.fsA x w * v))
      (fun u => by
        change Complex.I * FubiniStudy.fsR x v w u = _
        rw [FubiniStudy.fsR_apply]
        ring)]
    rw [FubiniStudy.fsForm_apply, FubiniStudy.fderiv_fsA_apply, FubiniStudy.fderiv_fsA_apply,
      FubiniStudy.fsDensity_eq]
    have := (FubiniStudy.fsS_pos x).ne'
    simp only [mul_re, mul_im, sub_re, sub_im, add_re, add_im, I_re, I_im, ofReal_re, ofReal_im,
      conj_re, conj_im]
    rw [FubiniStudy.fsS_eq] at this ⊢
    field_simp
    ring
  refine ⟨hRic, fun ⟨_, D, hD⟩ => ?_⟩
  obtain ⟨_, D', hD'⟩ := hRic
  have hR : ∀ u v w : ℂ, D.R (0 : ℂ) u v w = D'.R (0 : ℂ) u v w := by
    intro u v w
    have e1 : (fun y => D.cov (fun _ => w) y v) = fun y => D'.cov (fun _ => w) y v :=
      funext fun y => (kahlerConnection_unique_and_R_J FubiniStudy.fsKahler D D' (fun _ => v)
        (fun _ => w) (fun _ => w) (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const)
        (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const)
        (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const) y).1
    have e2 : (fun y => D.cov (fun _ => w) y u) = fun y => D'.cov (fun _ => w) y u :=
      funext fun y => (kahlerConnection_unique_and_R_J FubiniStudy.fsKahler D D' (fun _ => u)
        (fun _ => w) (fun _ => w) (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const)
        (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const)
        (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const) y).1
    have o1 : D.cov (fun y => D'.cov (fun _ => w) y v) (0 : ℂ) u =
        D'.cov (fun y => D'.cov (fun _ => w) y v) (0 : ℂ) u :=
      (kahlerConnection_unique_and_R_J FubiniStudy.fsKahler D D' (fun _ => u)
        (fun y => D'.cov (fun _ => w) y v) (fun _ => w)
        (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const)
        (D'.contMDiff_cov (fun _ => v) (fun _ => w)
          (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const)
          (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const))
        (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const) (0 : ℂ)).1
    have o2 : D.cov (fun y => D'.cov (fun _ => w) y u) (0 : ℂ) v =
        D'.cov (fun y => D'.cov (fun _ => w) y u) (0 : ℂ) v :=
      (kahlerConnection_unique_and_R_J FubiniStudy.fsKahler D D' (fun _ => v)
        (fun y => D'.cov (fun _ => w) y u) (fun _ => w)
        (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const)
        (D'.contMDiff_cov (fun _ => u) (fun _ => w)
          (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const)
          (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const))
        (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const) (0 : ℂ)).1
    have o3 : D.cov (fun _ => w) (0 : ℂ)
          (mlieBracket 𝓘(ℝ, ℂ) (fun _ => u) (fun _ => v) (0 : ℂ)) =
        D'.cov (fun _ => w) (0 : ℂ) (mlieBracket 𝓘(ℝ, ℂ) (fun _ => u) (fun _ => v) (0 : ℂ)) :=
      (kahlerConnection_unique_and_R_J FubiniStudy.fsKahler D D'
        (fun _ => mlieBracket 𝓘(ℝ, ℂ) (fun _ => u) (fun _ => v) (0 : ℂ)) (fun _ => w)
        (fun _ => w) (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const)
        (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const)
        (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const) (0 : ℂ)).1
    calc D.R (0 : ℂ) u v w =
          D.cov (fun y => D.cov (fun _ => w) y v) (0 : ℂ) u -
            D.cov (fun y => D.cov (fun _ => w) y u) (0 : ℂ) v -
            D.cov (fun _ => w) (0 : ℂ) (mlieBracket 𝓘(ℝ, ℂ) (fun _ => u) (fun _ => v) (0 : ℂ)) :=
          D.R_apply (fun _ => u) (fun _ => v) (fun _ => w)
            (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const)
            (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const)
            (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const) (0 : ℂ)
      _ = D'.cov (fun y => D'.cov (fun _ => w) y v) (0 : ℂ) u -
            D'.cov (fun y => D'.cov (fun _ => w) y u) (0 : ℂ) v -
            D'.cov (fun _ => w) (0 : ℂ)
              (mlieBracket 𝓘(ℝ, ℂ) (fun _ => u) (fun _ => v) (0 : ℂ)) := by
          rw [e1, e2, o1, o2, o3]
      _ = D'.R (0 : ℂ) u v w :=
          (D'.R_apply (fun _ => u) (fun _ => v) (fun _ => w)
            (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const)
            (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const)
            (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const) (0 : ℂ)).symm
  have hRR : D.R (0 : ℂ) (1 : ℂ) Complex.I = D'.R (0 : ℂ) (1 : ℂ) Complex.I :=
    ContinuousLinearMap.ext fun w => hR 1 Complex.I w
  have a1 := hD (0 : ℂ) (1 : ℂ) Complex.I
  have a2 := hD' (0 : ℂ) (1 : ℂ) Complex.I
  simp only [] at a1 a2
  rw [hRR, ← a2] at a1
  change FubiniStudy.fsFormC 0 1 Complex.I = 2 * FubiniStudy.fsFormC 0 1 Complex.I at a1
  rw [FubiniStudy.fsForm_apply] at a1
  simp [FubiniStudy.fsDensity] at a1

theorem ddc_reSq_test :
    ddc FubiniStudy.fsKahler (fun z : ℂ => z.re ^ 2) (fun _ => (1 : ℂ)) (fun _ => Complex.I) 1 =
        2 ∧
      ddc FubiniStudy.fsKahler (fun z : ℂ => z.re ^ 2) (fun _ => Complex.I) (fun _ => (1 : ℂ))
        1 = -2 := by
  have hF : ∀ y v : ℂ, fderiv ℝ (fun z : ℂ => z.re ^ 2) y v = 2 * y.re * v.re := by
    intro y v
    have e : (fun z : ℂ => z.re ^ 2) = ⇑reCLM * ⇑reCLM := by
      funext z; simp [sq]
    rw [e, ((reCLM.hasFDerivAt (x := y)).mul (reCLM.hasFDerivAt (x := y))).fderiv]
    simp
    ring
  have hA : (fun y : ℂ => -fderiv ℝ (fun z : ℂ => z.re ^ 2) y (Complex.I * Complex.I)) =
      ⇑((2 : ℝ) • reCLM) := by
    funext y; rw [hF]; simp
  have hB : (fun y : ℂ => -fderiv ℝ (fun z : ℂ => z.re ^ 2) y (Complex.I * 1)) =
      ⇑(0 : ℂ →L[ℝ] ℝ) := by
    funext y; rw [hF]; simp
  have hb1 : mlieBracket 𝓘(ℝ, ℂ) (fun _ => (1 : ℂ)) (fun _ => Complex.I) (1 : ℂ) =
      fderiv ℝ (fun _ : ℂ => Complex.I) 1 1 - fderiv ℝ (fun _ : ℂ => (1 : ℂ)) 1 Complex.I :=
    FubiniStudy.mlieBracket_apply _ _ (1 : ℂ)
  have hb2 : mlieBracket 𝓘(ℝ, ℂ) (fun _ => Complex.I) (fun _ => (1 : ℂ)) (1 : ℂ) =
      fderiv ℝ (fun _ : ℂ => (1 : ℂ)) 1 Complex.I - fderiv ℝ (fun _ : ℂ => Complex.I) 1 1 :=
    FubiniStudy.mlieBracket_apply _ _ (1 : ℂ)
  have aux1 :
      fderiv ℝ (fun y : ℂ => -fderiv ℝ (fun z : ℂ => z.re ^ 2) y (Complex.I * Complex.I)) 1 1 -
        fderiv ℝ (fun y : ℂ => -fderiv ℝ (fun z : ℂ => z.re ^ 2) y (Complex.I * 1)) 1
          Complex.I -
        -fderiv ℝ (fun z : ℂ => z.re ^ 2) 1 (Complex.I * (fderiv ℝ (fun _ : ℂ => Complex.I) 1 1 -
          fderiv ℝ (fun _ : ℂ => (1 : ℂ)) 1 Complex.I)) = 2 := by
    rw [hA, hB, ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]
    simp
  have aux2 :
      fderiv ℝ (fun y : ℂ => -fderiv ℝ (fun z : ℂ => z.re ^ 2) y (Complex.I * 1)) 1
          Complex.I -
        fderiv ℝ (fun y : ℂ => -fderiv ℝ (fun z : ℂ => z.re ^ 2) y (Complex.I * Complex.I)) 1 1 -
        -fderiv ℝ (fun z : ℂ => z.re ^ 2) 1 (Complex.I * (fderiv ℝ (fun _ : ℂ => (1 : ℂ)) 1
          Complex.I - fderiv ℝ (fun _ : ℂ => Complex.I) 1 1)) = -2 := by
    rw [hA, hB, ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]
    simp
  constructor
  · unfold ddc
    simp only []
    erw [hb1, mfderiv_eq_fderiv, mfderiv_eq_fderiv, mfderiv_eq_fderiv]
    simp only [mfderiv_eq_fderiv]
    exact aux1
  · unfold ddc
    simp only []
    erw [hb2, mfderiv_eq_fderiv, mfderiv_eq_fderiv, mfderiv_eq_fderiv]
    simp only [mfderiv_eq_fderiv]
    exact aux2

end FlatConnection.SUnModuli.Sanity

end

noncomputable section

namespace FlatConnection.SUnModuli.Sanity

theorem toSurfaceGroup_comp_mk (g : ℕ) :
    (SurfaceGroupExtension.toSurfaceGroup g).comp
        ((PresentedGroup.mk (surfaceExtensionRels g)).comp (FreeGroup.map some)) =
      PresentedGroup.mk {FreeGroup.mk (surfaceWord g)} :=
  FreeGroup.ext_hom _ _ fun x => by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, FreeGroup.map.of]
    exact toSurfaceGroup_of g x

def heisA : (Matrix (Fin 3) (Fin 3) ℤ)ˣ :=
  ⟨!![1, 1, 0; 0, 1, 0; 0, 0, 1], !![1, -1, 0; 0, 1, 0; 0, 0, 1],
    by simp [Matrix.one_fin_three], by simp [Matrix.one_fin_three]⟩

def heisB : (Matrix (Fin 3) (Fin 3) ℤ)ˣ :=
  ⟨!![1, 0, 0; 0, 1, 1; 0, 0, 1], !![1, 0, 0; 0, 1, -1; 0, 0, 1],
    by simp [Matrix.one_fin_three], by simp [Matrix.one_fin_three]⟩

def heisC : (Matrix (Fin 3) (Fin 3) ℤ)ˣ :=
  ⟨!![1, 0, 1; 0, 1, 0; 0, 0, 1], !![1, 0, -1; 0, 1, 0; 0, 0, 1],
    by simp [Matrix.one_fin_three], by simp [Matrix.one_fin_three]⟩

theorem heis_comm : heisA * heisB * heisA⁻¹ * heisB⁻¹ = heisC := by
  ext : 1
  simp [heisA, heisB, heisC]

theorem heisC_mul_A : heisC * heisA = heisA * heisC := by
  ext : 1
  simp [heisA, heisC]

theorem heisC_mul_B : heisC * heisB = heisB * heisC := by
  ext : 1
  simp [heisB, heisC]

theorem heisC_pow (k : ℕ) : ((heisC ^ k : (Matrix (Fin 3) (Fin 3) ℤ)ˣ) :
    Matrix (Fin 3) (Fin 3) ℤ) = !![1, 0, (k : ℤ); 0, 1, 0; 0, 0, 1] := by
  induction k with
  | zero => simp [Matrix.one_fin_three]
  | succ k ih =>
    rw [pow_succ, Units.val_mul, ih]
    simp [heisC]
    ring

def heisGen (g : ℕ) : Option (Fin g × Fin 2) → (Matrix (Fin 3) (Fin 3) ℤ)ˣ := fun o =>
  o.elim heisC fun p => if p.1.val = 0 then (if p.2 = 0 then heisA else heisB) else 1

theorem heisGen_rels {g : ℕ} (hg : 1 ≤ g) :
    ∀ r ∈ surfaceExtensionRels g, FreeGroup.lift (heisGen g) r = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 1 := ⟨g - 1, by omega⟩
  rintro r (rfl | ⟨x, rfl⟩)
  · have hm : FreeGroup.lift (heisGen (m + 1)) (FreeGroup.map some (FreeGroup.mk (surfaceWord
        (m + 1)))) = FreeGroup.lift (heisGen (m + 1) ∘ some) (FreeGroup.mk (surfaceWord (m + 1))) :=
      DFunLike.congr_fun (FreeGroup.ext_hom ((FreeGroup.lift (heisGen (m + 1))).comp
        (FreeGroup.map some)) (FreeGroup.lift (heisGen (m + 1) ∘ some)) fun x => by simp)
        (FreeGroup.mk (surfaceWord (m + 1)))
    rw [map_mul, map_inv, hm, TorusModuli.lift_surfaceWord, List.finRange_succ, List.map_cons,
      List.prod_cons, List.map_map, List.prod_eq_one]
    · simp [heisGen, heis_comm]
    · intro y hy
      simp only [List.mem_map] at hy
      obtain ⟨i, _, rfl⟩ := hy
      simp [heisGen]
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
    show heisC * heisGen (m + 1) (some x) = heisGen (m + 1) (some x) * heisC
    simp only [heisGen, Option.elim_some]
    split_ifs
    · exact heisC_mul_A
    · exact heisC_mul_B
    · simp

theorem finRange_map_rev (g : ℕ) :
    (List.finRange g).map Fin.rev = (List.finRange g).reverse := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_map, List.getElem_reverse, List.getElem_finRange]
  ext
  simp only [Fin.val_rev, Fin.val_cast, List.length_finRange]
  simp at h1
  omega

def revGen (g : ℕ) : Option (Fin g × Fin 2) → SurfaceGroupExtension g := fun o =>
  o.elim (SurfaceGroupExtension.centre g)⁻¹ fun p => PresentedGroup.of (some (p.1.rev, p.2.rev))

theorem centre_eq_prod (g : ℕ) : SurfaceGroupExtension.centre g =
    ((List.finRange g).map fun i => (PresentedGroup.of (some (i, 0)) : SurfaceGroupExtension g) *
      PresentedGroup.of (some (i, 1)) * (PresentedGroup.of (some (i, 0)))⁻¹ *
      (PresentedGroup.of (some (i, 1)))⁻¹).prod := by
  rw [show SurfaceGroupExtension.centre g = PresentedGroup.mk (surfaceExtensionRels g)
    (FreeGroup.map some (FreeGroup.mk (surfaceWord g))) from
    (PresentedGroup.mk_eq_mk_of_mul_inv_mem (Set.mem_insert _ _)).symm]
  exact (DFunLike.congr_fun (FreeGroup.ext_hom ((PresentedGroup.mk _).comp (FreeGroup.map some))
    (FreeGroup.lift fun x => (PresentedGroup.of (some x) : SurfaceGroupExtension g)) fun x => by
      simp only [MonoidHom.coe_comp, Function.comp_apply, FreeGroup.map.of,
        FreeGroup.lift_apply_of, PresentedGroup.of]) (FreeGroup.mk (surfaceWord g))).trans
    (TorusModuli.lift_surfaceWord _)

theorem revGen_word (g : ℕ) : FreeGroup.lift (revGen g)
    (FreeGroup.map some (FreeGroup.mk (surfaceWord g))) = (SurfaceGroupExtension.centre g)⁻¹ := by
  have hm : FreeGroup.lift (revGen g) (FreeGroup.map some (FreeGroup.mk (surfaceWord g))) =
      FreeGroup.lift (revGen g ∘ some) (FreeGroup.mk (surfaceWord g)) :=
    DFunLike.congr_fun (FreeGroup.ext_hom ((FreeGroup.lift (revGen g)).comp (FreeGroup.map some))
      (FreeGroup.lift (revGen g ∘ some)) fun x => by simp) (FreeGroup.mk (surfaceWord g))
  rw [hm, TorusModuli.lift_surfaceWord, centre_eq_prod, List.prod_inv_reverse, List.map_map]
  congr 1
  rw [← List.map_reverse, ← finRange_map_rev, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  simp only [Function.comp_apply, revGen, Option.elim_some, r0, r1]
  group

theorem revGen_rels (g : ℕ) : ∀ r ∈ surfaceExtensionRels g, FreeGroup.lift (revGen g) r = 1 := by
  rintro r (rfl | ⟨x, rfl⟩)
  · rw [map_mul, map_inv, revGen_word, FreeGroup.lift_apply_of]
    show (SurfaceGroupExtension.centre g)⁻¹ * ((SurfaceGroupExtension.centre g)⁻¹)⁻¹ = 1
    rw [inv_inv, inv_mul_cancel]
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    show (SurfaceGroupExtension.centre g)⁻¹ * revGen g (some x) *
      ((SurfaceGroupExtension.centre g)⁻¹)⁻¹ * (revGen g (some x))⁻¹ = 1
    have hc : revGen g (some x) * SurfaceGroupExtension.centre g =
        SurfaceGroupExtension.centre g * revGen g (some x) :=
      Subgroup.mem_center_iff.mp (centre_mem_center g) _
    rw [inv_inv, mul_assoc _ _ (SurfaceGroupExtension.centre g), hc]
    group

theorem revHom_revHom (g : ℕ) : (PresentedGroup.toGroup (revGen_rels g)).comp
    (PresentedGroup.toGroup (revGen_rels g)) = MonoidHom.id _ := by
  refine PresentedGroup.ext fun o => ?_
  rcases o with _ | ⟨i, j⟩
  · rw [MonoidHom.comp_apply, PresentedGroup.toGroup.of]
    show PresentedGroup.toGroup (revGen_rels g) (PresentedGroup.of none)⁻¹ = PresentedGroup.of none
    rw [map_inv, PresentedGroup.toGroup.of]
    exact inv_inv _
  · rw [MonoidHom.comp_apply, PresentedGroup.toGroup.of]
    show PresentedGroup.toGroup (revGen_rels g) (PresentedGroup.of (some (i.rev, j.rev))) = _
    rw [PresentedGroup.toGroup.of]
    show PresentedGroup.of (some (i.rev.rev, j.rev.rev)) = _
    rw [Fin.rev_rev, Fin.rev_rev]
    rfl

theorem exp_neg_val (n : ℕ) (d : ZMod n) (hn : n ≠ 0) :
    exp ((2 * π * (-d).val / n : ℝ) * Complex.I) =
      exp (-((2 * π * d.val / n : ℝ) * Complex.I)) := by
  have : NeZero n := ⟨hn⟩
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [ZMod.neg_val]
  split_ifs with h
  · subst h
    simp
  · have hlt := ZMod.val_lt d
    have e : (((2 * π * ((n - d.val : ℕ) : ℝ) / n : ℝ)) : ℂ) * Complex.I =
        2 * π * Complex.I + -(((2 * π * d.val / n : ℝ) : ℂ) * Complex.I) := by
      rw [Nat.cast_sub hlt.le]
      push_cast
      field_simp
      ring
    rw [e, exp_add, exp_two_pi_mul_I, one_mul]

theorem exp_centre_conj (n : ℕ) (d : ZMod n) (hn : n ≠ 0) :
    starRingEnd ℂ (exp ((2 * π * d.val / n : ℝ) * Complex.I)) =
      exp ((2 * π * (-d).val / n : ℝ) * Complex.I) := by
  rw [← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg, exp_neg_val n d hn]

theorem map_conj_mem {n : ℕ} (A : Matrix.specialUnitaryGroup (Fin n) ℂ) :
    (A : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ) ∈ Matrix.specialUnitaryGroup (Fin n) ℂ := by
  obtain ⟨hu, hd⟩ := Matrix.mem_specialUnitaryGroup_iff.mp A.2
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · have hs : star ((A : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ)) =
        (star (A : Matrix (Fin n) (Fin n) ℂ)).map (starRingEnd ℂ) := by
      ext i j
      simp [Matrix.star_apply]
    rw [hs, ← Matrix.map_mul, Matrix.mem_unitaryGroup_iff.mp hu,
      Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hd, map_one]

def suConj (n : ℕ) :
    Matrix.specialUnitaryGroup (Fin n) ℂ ≃* Matrix.specialUnitaryGroup (Fin n) ℂ where
  toFun A := ⟨(A : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ), map_conj_mem A⟩
  invFun A := ⟨(A : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ), map_conj_mem A⟩
  left_inv A := Subtype.ext (by ext i j; simp)
  right_inv A := Subtype.ext (by ext i j; simp)
  map_mul' A B := Subtype.ext Matrix.map_mul

theorem suConj_suConj (n : ℕ) (A : Matrix.specialUnitaryGroup (Fin n) ℂ) :
    suConj n (suConj n A) = A :=
  Subtype.ext (by ext i j; simp [suConj])

theorem suConj_specialUnitaryCentre (n : ℕ) (d : ZMod n) :
    suConj n (specialUnitaryCentre n d) = specialUnitaryCentre n (-d) := by
  rcases eq_or_ne n 0 with rfl | hn
  · apply Subtype.ext
    ext i
    exact Fin.elim0 i
  apply Subtype.ext
  show (exp ((2 * π * d.val / n : ℝ) * Complex.I) •
      (1 : Matrix (Fin n) (Fin n) ℂ)).map (starRingEnd ℂ) =
    exp ((2 * π * (-d).val / n : ℝ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ)
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs
  · rw [mul_one, mul_one, exp_centre_conj n d hn]
  · simp

theorem suConj_specialUnitaryCentre_neg (n : ℕ) (d : ZMod n) :
    suConj n (specialUnitaryCentre n (-d)) = specialUnitaryCentre n d := by
  simpa only [neg_neg] using suConj_specialUnitaryCentre n (-d)

theorem comp_suConj_mem {g n : ℕ}
    {d₁ d₂ : Subgroup.center (Matrix.specialUnitaryGroup (Fin n) ℂ)}
    (h : suConj n d₁ = d₂) (ρ : centralHolonomyVariety g _ d₁) :
    (fun o => suConj n (ρ.1 o)) ∈ centralHolonomyVariety g _ d₂ := by
  have e := FreeGroup.ext_hom (FreeGroup.lift fun o => suConj n (ρ.1 o))
    ((suConj n).toMonoidHom.comp (FreeGroup.lift ρ.1)) fun x => by simp
  refine ⟨fun r hr => ?_, ?_⟩
  · have hr' : FreeGroup.lift (fun o => suConj n (ρ.1 o)) r = suConj n (FreeGroup.lift ρ.1 r) :=
      DFunLike.congr_fun e r
    rw [hr', ρ.2.1 r hr, map_one]
  · show suConj n (ρ.1 none) = d₂
    rw [ρ.2.2, h]

def conjModuliMap {g n : ℕ} {d₁ d₂ : Subgroup.center (Matrix.specialUnitaryGroup (Fin n) ℂ)}
    (h : suConj n d₁ = d₂) :
    MulAction.orbitRel.Quotient (ConjAct (Matrix.specialUnitaryGroup (Fin n) ℂ))
        (centralHolonomyVariety g _ d₁) →
      MulAction.orbitRel.Quotient (ConjAct (Matrix.specialUnitaryGroup (Fin n) ℂ))
        (centralHolonomyVariety g _ d₂) :=
  Quotient.map' (fun ρ => ⟨_, comp_suConj_mem h ρ⟩) (by
    rintro _ ρ ⟨k, rfl⟩
    refine ⟨ConjAct.toConjAct (suConj n (ConjAct.ofConjAct k)), Subtype.ext (funext fun o => ?_)⟩
    change ConjAct.ofConjAct (ConjAct.toConjAct (suConj n (ConjAct.ofConjAct k))) *
        suConj n (ρ.1 o) * (ConjAct.ofConjAct (ConjAct.toConjAct
          (suConj n (ConjAct.ofConjAct k))))⁻¹ =
      suConj n (ConjAct.ofConjAct k * ρ.1 o * (ConjAct.ofConjAct k)⁻¹)
    rw [ConjAct.ofConjAct_toConjAct, map_mul, map_mul, map_inv])

theorem conjModuliMap_smul {g n : ℕ}
    {d₁ d₂ : Subgroup.center (Matrix.specialUnitaryGroup (Fin n) ℂ)}
    (h : suConj n d₁ = d₂) (φ : SurfaceGroupExtension.centreAut g)
    (q : MulAction.orbitRel.Quotient (ConjAct (Matrix.specialUnitaryGroup (Fin n) ℂ))
        (centralHolonomyVariety g _ d₁)) :
    conjModuliMap h (φ • q) = φ • conjModuliMap h q := by
  induction q using Quotient.inductionOn' with
  | h ρ =>
    refine congrArg Quotient.mk'' (Subtype.ext (funext fun o => ?_))
    change suConj n (PresentedGroup.toGroup ρ.2.1 ((φ⁻¹).1 (PresentedGroup.of o))) =
      PresentedGroup.toGroup (comp_suConj_mem h ρ).1 ((φ⁻¹).1 (PresentedGroup.of o))
    exact PresentedGroup.toGroup.unique _ ((suConj n).toMonoidHom.comp
      (PresentedGroup.toGroup ρ.2.1)) (fun _ => by
        rw [MonoidHom.comp_apply, PresentedGroup.toGroup.of]; rfl)

theorem conjModuliMap_conjModuliMap {g n : ℕ}
    {d₁ d₂ : Subgroup.center (Matrix.specialUnitaryGroup (Fin n) ℂ)}
    (h : suConj n d₁ = d₂) (h' : suConj n d₂ = d₁)
    (q : MulAction.orbitRel.Quotient (ConjAct (Matrix.specialUnitaryGroup (Fin n) ℂ))
        (centralHolonomyVariety g _ d₁)) :
    conjModuliMap h' (conjModuliMap h q) = q := by
  induction q using Quotient.inductionOn' with
  | h ρ => exact congrArg Quotient.mk'' (Subtype.ext (funext fun o => suConj_suConj n (ρ.1 o)))

theorem centre_eq_mk_surfaceWord (g : ℕ) :
    SurfaceGroupExtension.centre g = PresentedGroup.mk (surfaceExtensionRels g)
      (FreeGroup.map some (FreeGroup.mk (surfaceWord g))) :=
  (PresentedGroup.mk_eq_mk_of_mul_inv_mem (Set.mem_insert _ _)).symm

theorem toSurfaceGroup_surjective (g : ℕ) :
    Function.Surjective (SurfaceGroupExtension.toSurfaceGroup g) := by
  intro y
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ y
  exact ⟨PresentedGroup.mk _ (FreeGroup.map some w),
    DFunLike.congr_fun (toSurfaceGroup_comp_mk g) w⟩

theorem ker_toSurfaceGroup (g : ℕ) :
    (SurfaceGroupExtension.toSurfaceGroup g).ker =
      Subgroup.zpowers (SurfaceGroupExtension.centre g) := by
  have hle : Subgroup.zpowers (SurfaceGroupExtension.centre g) ≤
      Subgroup.center (SurfaceGroupExtension g) :=
    Subgroup.zpowers_le.mpr (centre_mem_center g)
  have : (Subgroup.zpowers (SurfaceGroupExtension.centre g)).Normal :=
    ⟨fun n hn h => by
      rw [Subgroup.mem_center_iff.mp (hle hn) h, mul_inv_cancel_right]
      exact hn⟩
  have hrel : ∀ r ∈ ({FreeGroup.mk (surfaceWord g)} : Set (FreeGroup (Fin g × Fin 2))),
      FreeGroup.lift (fun x => (QuotientGroup.mk (PresentedGroup.of (some x)) :
        SurfaceGroupExtension g ⧸ Subgroup.zpowers (SurfaceGroupExtension.centre g))) r = 1 := by
    intro r hr
    rw [Set.mem_singleton_iff] at hr
    subst hr
    have e : FreeGroup.lift (fun x => (QuotientGroup.mk (PresentedGroup.of (some x)) :
        SurfaceGroupExtension g ⧸ Subgroup.zpowers (SurfaceGroupExtension.centre g))) =
        (QuotientGroup.mk' _).comp
          ((PresentedGroup.mk (surfaceExtensionRels g)).comp (FreeGroup.map some)) :=
      FreeGroup.ext_hom _ _ fun x => by
        simp only [MonoidHom.coe_comp, Function.comp_apply, FreeGroup.map.of,
          FreeGroup.lift_apply_of, QuotientGroup.mk'_apply, PresentedGroup.of]
    rw [e, MonoidHom.comp_apply, MonoidHom.comp_apply, ← centre_eq_mk_surfaceWord,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact Subgroup.mem_zpowers _
  have hcomp : (PresentedGroup.toGroup hrel).comp (SurfaceGroupExtension.toSurfaceGroup g) =
      QuotientGroup.mk' _ := by
    refine PresentedGroup.ext fun o => ?_
    rcases o with _ | x
    · rw [MonoidHom.comp_apply, show (PresentedGroup.of none : SurfaceGroupExtension g) =
        SurfaceGroupExtension.centre g from rfl, toSurfaceGroup_centre, map_one,
        QuotientGroup.mk'_apply, eq_comm, QuotientGroup.eq_one_iff]
      exact Subgroup.mem_zpowers _
    · rw [MonoidHom.comp_apply, toSurfaceGroup_of, PresentedGroup.toGroup.of]
      rfl
  refine le_antisymm (fun x hx => ?_)
    (Subgroup.zpowers_le.mpr (MonoidHom.mem_ker.mpr (toSurfaceGroup_centre g)))
  have h := DFunLike.congr_fun hcomp x
  rw [MonoidHom.comp_apply, MonoidHom.mem_ker.mp hx, map_one, QuotientGroup.mk'_apply] at h
  exact (QuotientGroup.eq_one_iff x).mp h.symm

theorem orderOf_centre {g : ℕ} (hg : 1 ≤ g) : orderOf (SurfaceGroupExtension.centre g) = 0 := by
  rw [orderOf_eq_zero_iff]
  intro h
  have h2 := (PresentedGroup.toGroup (heisGen_rels hg)).isOfFinOrder h
  rw [show PresentedGroup.toGroup (heisGen_rels hg) (SurfaceGroupExtension.centre g) = heisC from
    PresentedGroup.toGroup.of _] at h2
  obtain ⟨k, hk, hk1⟩ := isOfFinOrder_iff_pow_eq_one.mp h2
  have h3 : ((heisC ^ k : (Matrix (Fin 3) (Fin 3) ℤ)ˣ) : Matrix (Fin 3) (Fin 3) ℤ) 0 2 =
      ((1 : (Matrix (Fin 3) (Fin 3) ℤ)ˣ) : Matrix (Fin 3) (Fin 3) ℤ) 0 2 := by
    rw [hk1]
  rw [heisC_pow] at h3
  simp at h3
  omega

theorem centre_zpow_injective (g : ℕ) (hg : 1 ≤ g) :
    Function.Injective fun k : ℤ => SurfaceGroupExtension.centre g ^ k :=
  injective_zpow_iff_not_isOfFinOrder.mpr (orderOf_eq_zero_iff.mp (orderOf_centre hg))

theorem exists_centre_inv (g : ℕ) : ∃ τ : MulAut (SurfaceGroupExtension g),
    τ (SurfaceGroupExtension.centre g) = (SurfaceGroupExtension.centre g)⁻¹ ∧
      ∀ i j, τ (PresentedGroup.of (some (i, j))) = PresentedGroup.of (some (i.rev, j.rev)) :=
  ⟨MonoidHom.toMulEquiv (PresentedGroup.toGroup (revGen_rels g))
      (PresentedGroup.toGroup (revGen_rels g)) (revHom_revHom g) (revHom_revHom g),
    PresentedGroup.toGroup.of (revGen_rels g) (x := none),
    fun i j => PresentedGroup.toGroup.of (revGen_rels g) (x := some (i, j))⟩

/-- For `1 ≤ g` an automorphism that inverts the generator `J`, such as the reversal of
`exists_centre_inv`, does not belong to `centreAut g`. -/
theorem notMem_centreAut_of_apply_centre_eq_inv {g : ℕ} (hg : 1 ≤ g)
    (τ : MulAut (SurfaceGroupExtension g))
    (hτ : τ (SurfaceGroupExtension.centre g) = (SurfaceGroupExtension.centre g)⁻¹) :
    τ ∉ SurfaceGroupExtension.centreAut g := by
  intro h
  rw [MulAction.mem_stabilizer_iff, MulAut.smul_def, hτ] at h
  have h2 := centre_zpow_injective g hg (a₁ := -1) (a₂ := 1)
    (by simpa only [zpow_neg_one, zpow_one] using h)
  omega

theorem hom_mem {g : ℕ} {G : Type*} [Group G] {d : Subgroup.center G}
    (f : SurfaceGroupExtension g →* G) (hf : f (SurfaceGroupExtension.centre g) = d) :
    (fun o => f (PresentedGroup.of o)) ∈ centralHolonomyVariety g G d := by
  have e : FreeGroup.lift (fun o => f (PresentedGroup.of o)) =
      f.comp (PresentedGroup.mk (surfaceExtensionRels g)) :=
    FreeGroup.ext_hom _ _ fun x => by
      simp only [FreeGroup.lift_apply_of, MonoidHom.coe_comp, Function.comp_apply]
      rfl
  refine ⟨fun r hr => ?_, hf⟩
  rw [e, MonoidHom.comp_apply, PresentedGroup.one_of_mem hr, map_one]

theorem comp_mem_inv {g : ℕ} {G : Type*} [Group G] {d : Subgroup.center G}
    (θ : MulAut (SurfaceGroupExtension g))
    (hθ : θ (SurfaceGroupExtension.centre g) = (SurfaceGroupExtension.centre g)⁻¹)
    (ρ : centralHolonomyVariety g G d) :
    (fun o => PresentedGroup.toGroup ρ.2.1 (θ (PresentedGroup.of o))) ∈
      centralHolonomyVariety g G d⁻¹ := by
  refine hom_mem ((PresentedGroup.toGroup ρ.2.1).comp θ.toMonoidHom) ?_
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hθ, map_inv]
  show (PresentedGroup.toGroup ρ.2.1 (PresentedGroup.of none))⁻¹ = _
  rw [PresentedGroup.toGroup.of, ρ.2.2]
  rfl

theorem specialUnitaryCentre_neg (n : ℕ) (d : ZMod n) :
    specialUnitaryCentre n (-d) = (specialUnitaryCentre n d)⁻¹ := by
  rcases eq_or_ne n 0 with rfl | hn
  · apply Subtype.ext
    apply Subtype.ext
    ext i
    exact Fin.elim0 i
  apply Subtype.ext
  apply Subtype.ext
  show exp ((2 * π * (-d).val / n : ℝ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) =
    star (exp ((2 * π * d.val / n : ℝ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ))
  rw [star_smul, star_one, Complex.star_def, exp_centre_conj n d hn]

theorem exists_conj_equiv (g n : ℕ) (d : ZMod n) :
    ∃ e : SpecialUnitaryModuli g n d ≃ SpecialUnitaryModuli g n (-d),
      ∀ (φ : SurfaceGroupExtension.centreAut g) q, e (φ • q) = φ • e q :=
  ⟨{ toFun := conjModuliMap (suConj_specialUnitaryCentre n d)
     invFun := conjModuliMap (suConj_specialUnitaryCentre_neg n d)
     left_inv := conjModuliMap_conjModuliMap (suConj_specialUnitaryCentre n d)
       (suConj_specialUnitaryCentre_neg n d)
     right_inv := conjModuliMap_conjModuliMap (suConj_specialUnitaryCentre_neg n d)
       (suConj_specialUnitaryCentre n d) },
    conjModuliMap_smul (suConj_specialUnitaryCentre n d)⟩

theorem specialUnitaryModuli_conj (g n : ℕ) (d : ZMod n) :
    ∃ e : SpecialUnitaryModuli g n d ≃ₜ SpecialUnitaryModuli g n (-d),
      (∀ (φ : SurfaceGroupExtension.centreAut g) q, e (φ • q) = φ • e q) ∧
        ∀ ρ, ∃ ρ', e (Quotient.mk'' ρ) = Quotient.mk'' ρ' ∧
          ∀ o, (ρ'.1 o).1 = (ρ.1 o).1.map star := by
  have hc : ∀ {d₁ d₂ : Subgroup.center (Matrix.specialUnitaryGroup (Fin n) ℂ)}
      (h : suConj n d₁ = d₂), Continuous (conjModuliMap (g := g) h) := by
    intro d₁ d₂ h
    refine Continuous.quotient_map' ?_ _
    refine Continuous.subtype_mk (continuous_pi fun o => ?_) _
    refine Continuous.subtype_mk ?_ _
    have hA : Continuous fun ρ : centralHolonomyVariety g _ d₁ =>
        ((ρ.1 o : Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) :=
      continuous_subtype_val.comp ((continuous_apply o).comp continuous_subtype_val)
    exact hA.matrix_map continuous_star
  refine ⟨{ toFun := conjModuliMap (suConj_specialUnitaryCentre n d)
            invFun := conjModuliMap (suConj_specialUnitaryCentre_neg n d)
            left_inv := conjModuliMap_conjModuliMap (suConj_specialUnitaryCentre n d)
              (suConj_specialUnitaryCentre_neg n d)
            right_inv := conjModuliMap_conjModuliMap (suConj_specialUnitaryCentre_neg n d)
              (suConj_specialUnitaryCentre n d)
            continuous_toFun := hc _
            continuous_invFun := hc _ },
    conjModuliMap_smul (suConj_specialUnitaryCentre n d),
    fun ρ => ⟨⟨_, comp_suConj_mem (suConj_specialUnitaryCentre n d) ρ⟩, rfl, fun o => rfl⟩⟩

theorem exists_centralHolonomyVariety_equiv_hom {g : ℕ} {G : Type*} [Group G]
    (d : Subgroup.center G) :
    ∃ e : centralHolonomyVariety g G d ≃
        {f : SurfaceGroupExtension g →* G // f (SurfaceGroupExtension.centre g) = d},
      ∀ ρ, (∀ o, (e ρ).1 (PresentedGroup.of o) = ρ.1 o) ∧
        ∀ (k : ConjAct G) x, (e (k • ρ)).1 x =
          ConjAct.ofConjAct k * (e ρ).1 x * (ConjAct.ofConjAct k)⁻¹ := by
  refine ⟨{ toFun := fun ρ => ⟨PresentedGroup.toGroup ρ.2.1,
              (PresentedGroup.toGroup.of ρ.2.1 (x := none)).trans ρ.2.2⟩
            invFun := fun f => ⟨fun o => f.1 (PresentedGroup.of o), hom_mem f.1 f.2⟩
            left_inv := fun ρ => Subtype.ext <| funext fun o => PresentedGroup.toGroup.of ρ.2.1
            right_inv := fun f => Subtype.ext <| PresentedGroup.ext fun o =>
              PresentedGroup.toGroup.of (hom_mem f.1 f.2).1 }, fun ρ => ⟨fun o =>
              PresentedGroup.toGroup.of ρ.2.1, fun k x => ?_⟩⟩
  exact (PresentedGroup.toGroup.unique (k • ρ).2.1 ((MulAut.conj
    (ConjAct.ofConjAct k)).toMonoidHom.comp (PresentedGroup.toGroup ρ.2.1)) (fun _ => by
      rw [MonoidHom.comp_apply, PresentedGroup.toGroup.of]; rfl) (x := x)).symm

theorem exists_centralHolonomyVariety_equiv_inv {g : ℕ} {G : Type*} [Group G]
    (d : Subgroup.center G) :
    ∃ e' : centralHolonomyVariety g G d ≃ centralHolonomyVariety g G d⁻¹,
      ∀ ρ i j, (e' ρ).1 (some (i, j)) = ρ.1 (some (i.rev, j.rev)) := by
  let θ : MulAut (SurfaceGroupExtension g) := MonoidHom.toMulEquiv
    (PresentedGroup.toGroup (revGen_rels g)) (PresentedGroup.toGroup (revGen_rels g))
    (revHom_revHom g) (revHom_revHom g)
  have hθ : θ (SurfaceGroupExtension.centre g) = (SurfaceGroupExtension.centre g)⁻¹ :=
    PresentedGroup.toGroup.of (revGen_rels g) (x := none)
  have hθθ : ∀ y, θ (θ y) = y := fun y => DFunLike.congr_fun (revHom_revHom g) y
  have key : ∀ d₁ d₂ : Subgroup.center G, d₁⁻¹ = d₂ → ∀ ρ : centralHolonomyVariety g G d₁,
      (fun o => PresentedGroup.toGroup ρ.2.1 (θ (PresentedGroup.of o))) ∈
        centralHolonomyVariety g G d₂ := by
    rintro d₁ _ rfl ρ
    exact comp_mem_inv θ hθ ρ
  have hcomp : ∀ {d₁ d₂ : Subgroup.center G} (h : d₁⁻¹ = d₂) (ρ : centralHolonomyVariety g G d₁)
      (y : SurfaceGroupExtension g),
      PresentedGroup.toGroup (key d₁ d₂ h ρ).1 y = PresentedGroup.toGroup ρ.2.1 (θ y) :=
    fun h ρ y => (PresentedGroup.toGroup.unique (key _ _ h ρ).1
      ((PresentedGroup.toGroup ρ.2.1).comp θ.toMonoidHom) (fun _ => rfl) (x := y)).symm
  refine ⟨{ toFun := fun ρ => ⟨_, key d d⁻¹ rfl ρ⟩
            invFun := fun ρ => ⟨_, key d⁻¹ d (inv_inv d) ρ⟩
            left_inv := fun ρ => Subtype.ext <| funext fun o => ?_
            right_inv := fun ρ => Subtype.ext <| funext fun o => ?_ }, fun ρ i j => ?_⟩
  · exact (hcomp rfl ρ _).trans (by rw [hθθ, PresentedGroup.toGroup.of])
  · exact (hcomp (inv_inv d) ρ _).trans (by rw [hθθ, PresentedGroup.toGroup.of])
  · show PresentedGroup.toGroup ρ.2.1 (θ (PresentedGroup.of (some (i, j)))) = _
    rw [show θ (PresentedGroup.of (some (i, j))) = PresentedGroup.of (some (i.rev, j.rev)) from
      PresentedGroup.toGroup.of (revGen_rels g) (x := some (i, j)), PresentedGroup.toGroup.of]

theorem exists_stabilizer_hom_centreAut (g : ℕ) :
    ∃ Φ : MulAction.stabilizer (MulAut (FreeGroup (Fin g × Fin 2))) (FreeGroup.mk (surfaceWord g))
        →* SurfaceGroupExtension.centreAut g,
      ∀ ψ x, (Φ ψ).1 (PresentedGroup.of (some x)) =
        PresentedGroup.mk (surfaceExtensionRels g) (FreeGroup.map some (ψ.1 (FreeGroup.of x))) := by
  let S := MulAction.stabilizer (MulAut (FreeGroup (Fin g × Fin 2))) (FreeGroup.mk (surfaceWord g))
  let ι : FreeGroup (Fin g × Fin 2) →* SurfaceGroupExtension g :=
    (PresentedGroup.mk (surfaceExtensionRels g)).comp (FreeGroup.map some)
  let gen : MulAut (FreeGroup (Fin g × Fin 2)) → Option (Fin g × Fin 2) →
      SurfaceGroupExtension g :=
    fun ψ o => o.elim (SurfaceGroupExtension.centre g) fun x => ι (ψ (FreeGroup.of x))
  have hgen : ∀ ψ : MulAut (FreeGroup (Fin g × Fin 2)),
      (FreeGroup.lift (gen ψ)).comp (FreeGroup.map some) = ι.comp ψ.toMonoidHom :=
    fun ψ => FreeGroup.ext_hom _ _ fun x => by
      simp only [MonoidHom.coe_comp, Function.comp_apply, FreeGroup.map.of,
        FreeGroup.lift_apply_of, MulEquiv.coe_toMonoidHom]
      rfl
  have hrels : ∀ ψ : S, ∀ r ∈ surfaceExtensionRels g, FreeGroup.lift (gen ψ.1) r = 1 := by
    intro ψ r hr
    rcases hr with rfl | ⟨x, rfl⟩
    · have hψ : ψ.1 (FreeGroup.mk (surfaceWord g)) = FreeGroup.mk (surfaceWord g) := ψ.2
      rw [map_mul, map_inv, ← MonoidHom.comp_apply, hgen, MonoidHom.comp_apply,
        MulEquiv.coe_toMonoidHom, hψ, FreeGroup.lift_apply_of, mul_inv_eq_one]
      exact (centre_eq_mk_surfaceWord g).symm
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      show SurfaceGroupExtension.centre g * gen ψ.1 (some x) *
        (SurfaceGroupExtension.centre g)⁻¹ * (gen ψ.1 (some x))⁻¹ = 1
      rw [← Subgroup.mem_center_iff.mp (centre_mem_center g) (gen ψ.1 (some x))]
      group
  let L : S → SurfaceGroupExtension g →* SurfaceGroupExtension g :=
    fun ψ => PresentedGroup.toGroup (hrels ψ)
  have hLc : ∀ ψ, L ψ (SurfaceGroupExtension.centre g) = SurfaceGroupExtension.centre g :=
    fun ψ => PresentedGroup.toGroup.of (hrels ψ) (x := none)
  have hLι : ∀ ψ : S, (L ψ).comp ι = ι.comp ψ.1.toMonoidHom := fun ψ =>
    FreeGroup.ext_hom _ _ fun x => by
      simp only [ι, MonoidHom.coe_comp, Function.comp_apply, FreeGroup.map.of]
      exact PresentedGroup.toGroup.of (hrels ψ) (x := some x)
  have hmul : ∀ ψ₁ ψ₂ : S, L (ψ₁ * ψ₂) = (L ψ₁).comp (L ψ₂) := fun ψ₁ ψ₂ =>
    PresentedGroup.ext fun o => by
      rcases o with _ | x
      · rw [MonoidHom.comp_apply]
        exact (hLc _).trans (hLc ψ₂ ▸ (hLc ψ₁).symm)
      · rw [MonoidHom.comp_apply]
        refine (PresentedGroup.toGroup.of (hrels (ψ₁ * ψ₂)) (x := some x)).trans ?_
        refine Eq.trans ?_
          (congrArg (L ψ₁) (PresentedGroup.toGroup.of (hrels ψ₂) (x := some x))).symm
        exact (DFunLike.congr_fun (hLι ψ₁) (ψ₂.1 (FreeGroup.of x))).symm
  have hone : L 1 = MonoidHom.id _ := PresentedGroup.ext fun o => by
    rcases o with _ | x
    · exact hLc 1
    · refine (PresentedGroup.toGroup.of (hrels 1) (x := some x)).trans ?_
      show ι (FreeGroup.of x) = PresentedGroup.of (some x)
      simp only [ι, MonoidHom.coe_comp, Function.comp_apply, FreeGroup.map.of]
      rfl
  let E : S → MulAut (SurfaceGroupExtension g) := fun ψ =>
    MonoidHom.toMulEquiv (L ψ) (L ψ⁻¹) (by rw [← hmul, inv_mul_cancel, hone])
      (by rw [← hmul, mul_inv_cancel, hone])
  refine ⟨{ toFun := fun ψ => ⟨E ψ, hLc ψ⟩
            map_one' := Subtype.ext (MulEquiv.ext fun y => DFunLike.congr_fun hone y)
            map_mul' := fun ψ₁ ψ₂ => Subtype.ext (MulEquiv.ext fun y =>
              DFunLike.congr_fun (hmul ψ₁ ψ₂) y) }, fun ψ x => ?_⟩
  exact PresentedGroup.toGroup.of (hrels ψ) (x := some x)

end FlatConnection.SUnModuli.Sanity

end

noncomputable section

namespace FlatConnection.SUnModuli.Sanity

section LiouvilleUnique

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {Ω : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
  [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem liouvilleMeasure_unique [LindelofSpace M] (vol vol' : LiouvilleMeasure I Ω) :
    vol.μ = vol'.μ :=
  Measure.ext_of_map_extChartAt I fun x => (vol.map_chart x).trans (vol'.map_chart x).symm

theorem liouvilleMeasure_unique_of_compactSpace [CompactSpace M]
    (vol vol' : LiouvilleMeasure I Ω) : vol.μ = vol'.μ :=
  liouvilleMeasure_unique vol vol'

theorem liouvilleMeasure_unique_of_secondCountable [SecondCountableTopology M]
    (vol vol' : LiouvilleMeasure I Ω) : vol.μ = vol'.μ :=
  liouvilleMeasure_unique vol vol'

theorem liouvilleMeasure_subsingleton [LindelofSpace M] :
    Subsingleton (LiouvilleMeasure I Ω) :=
  ⟨fun vol vol' => by
    have h := liouvilleMeasure_unique vol vol'
    cases vol
    cases vol'
    cases h
    rfl⟩

end LiouvilleUnique

section LiouvilleBasis

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {Ω : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
  [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The density of a Liouville measure does not depend on the orthonormal basis of the model
space in which the matrix of the form is taken: a Liouville measure has, in each chart, the
density `√det (Ω (∂ᵢ, ∂ⱼ))` for the coordinate vector fields `∂ᵢ` of every orthonormal basis
`b`, not only of the one that the definition names. -/
theorem liouvilleMeasure_map_chart_orthonormalBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (vol : LiouvilleMeasure I Ω) (b : OrthonormalBasis ι ℝ E) (x : M) :
    (vol.μ.restrict (extChartAt I x).source).map (extChartAt I x) =
      (volume.restrict (extChartAt I x).target).withDensity fun y => ENNReal.ofReal √(Matrix.det
        fun i j => Ω ((extChartAt I x).symm y)
          (mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm y (b i))
          (mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm y (b j))) := by
  rw [vol.map_chart x]
  congr 1
  funext y
  let D : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm y
  let B : E →L[ℝ] E →L[ℝ] ℝ := Ω ((extChartAt I x).symm y)
  exact congrArg (fun d => ENNReal.ofReal √d) (OrthonormalBasis.det_bilin_eq b
    (stdOrthonormalBasis ℝ E) (ContinuousLinearMap.toLinearMap₁₂ (B.bilinearComp D D)))

end LiouvilleBasis

section L2Hermitian

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {L : M → Type*} [∀ x, NormedAddCommGroup (L x)] [∀ x, InnerProductSpace ℂ (L x)]
  {Ω : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
  [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem l2Inner_conj_symm (s t : Π x, L x) : conj (l2Inner Ω t s) = l2Inner Ω s t := by
  unfold l2Inner
  rw [← integral_conj]
  simp only [inner_conj_symm]

theorem l2Inner_smul_left (s t : Π x, L x) (c : ℂ) :
    l2Inner Ω (c • s) t = conj c * l2Inner Ω s t := by
  simp only [l2Inner, Pi.smul_apply, inner_smul_left]
  exact integral_const_mul _ _

theorem l2Inner_self (s : Π x, L x) :
    l2Inner Ω s s = ((∫ x, ‖s x‖ ^ 2 ∂(liouvilleVolume Ω) : ℝ) : ℂ) := by
  unfold l2Inner
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [inner_self_eq_norm_sq_to_K, coe_algebraMap, ofReal_pow]

end L2Hermitian

theorem fsLiouville_measure_univ (vol : LiouvilleMeasure 𝓘(ℝ, ℂ) FubiniStudy.fsForm) :
    vol.μ Set.univ = ENNReal.ofReal (2 * π) := by
  rw [liouvilleMeasure_unique vol FubiniStudy.fsLiouville]
  change (volume.withDensity fun z => ENNReal.ofReal (FubiniStudy.fsDensity z)) Set.univ = _
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact Complex.lintegral_two_div_one_add_normSq_sq

theorem volume_ne_fsLiouville :
    ¬ ∃ vol : LiouvilleMeasure 𝓘(ℝ, ℂ) FubiniStudy.fsForm, vol.μ = volume := by
  rintro ⟨vol, h⟩
  have h1 := fsLiouville_measure_univ vol
  rw [h, measure_univ_of_isAddLeftInvariant] at h1
  exact ENNReal.ofReal_ne_top h1.symm

theorem l2Inner_fs_const (a b : ℂ) :
    l2Inner (L := Trivial ℂ ℂ) FubiniStudy.fsForm (fun _ => a) (fun _ => b) =
      2 * π * (conj a * b) := by
  rw [l2Inner_eq_integral FubiniStudy.fsLiouville]
  change ∫ _ : ℂ, ⟪a, b⟫_ℂ ∂FubiniStudy.fsLiouville.μ = _
  rw [integral_const, measureReal_def, fsLiouville_measure_univ,
    ENNReal.toReal_ofReal (by positivity)]
  change ((2 * π : ℝ) : ℂ) * (b * conj a) = _
  push_cast
  ring

/-- On the plane with the two charts `z`, on the half-plane `re < 1`, and `2z`, on the
half-plane `-1 < re` (`Manifold.ScalePlane`), where `2z` is the preferred chart on the open
right half-plane and `z` elsewhere, the area form has the coefficient `1 / 4` on the right
half-plane and `1` elsewhere in the coordinates of the preferred charts. Its Liouville measure
is Lebesgue measure, and no other measure. Here no chart is global, so that the measure is
compared with its density on the domain of a chart only; and the density is taken on the
coordinate vector fields of the chart, the images of the basis vectors under the derivative of
the inverse of the chart, which is multiplication by `2` or by `1 / 2` where the chart is not
the preferred one. -/
theorem liouvilleMeasure_scalePlane (μ : Measure ScalePlane) :
    (∃ vol : LiouvilleMeasure 𝓘(ℝ, ℂ) ScalePlane.areaForm, vol.μ = μ) ↔ μ = volume := by
  constructor
  · rintro ⟨vol, rfl⟩
    exact (ScalePlane.forall_map_extChartAt_eq_iff vol.μ).mp vol.map_chart
  · intro h
    exact ⟨⟨μ, (ScalePlane.forall_map_extChartAt_eq_iff μ).mpr h⟩, rfl⟩

/-- On the plane with the two charts the unit disc, which meets both half-planes, has
Liouville measure `π`. -/
theorem liouvilleMeasure_scalePlane_unitDisc
    (vol : LiouvilleMeasure 𝓘(ℝ, ℂ) ScalePlane.areaForm) :
    vol.μ (ScalePlane.mk '' Metric.ball (0 : ℂ) 1) = ENNReal.ofReal π := by
  rw [(liouvilleMeasure_scalePlane vol.μ).mp ⟨vol, rfl⟩]
  change (volume : Measure ℂ) (id '' Metric.ball (0 : ℂ) 1) = _
  rw [Set.image_id, Complex.volume_ball, ENNReal.ofReal_one, one_pow, one_mul,
    ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]

theorem liouvilleMeasure_symplecticFour (μ : Measure (EuclideanSpace ℝ (Fin 4))) :
    (∃ vol : LiouvilleMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) FourSpace.form, vol.μ = μ) ↔
      μ = volume := by
  have key : ∀ (ν : Measure (EuclideanSpace ℝ (Fin 4))) (x : EuclideanSpace ℝ (Fin 4)),
      ((ν.restrict (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x).source).map
          (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) =
        (volume.restrict (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x).target).withDensity
          fun y => ENNReal.ofReal √(Matrix.det fun i j =>
            FourSpace.form ((extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x).symm y)
              (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
                (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x).symm y
                (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 4)) i))
              (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
                (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x).symm y
                (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 4)) j)))) ↔ ν = volume := by
    intro ν x
    have hd : (fun y : EuclideanSpace ℝ (Fin 4) => ENNReal.ofReal √(Matrix.det fun i j =>
        FourSpace.form ((extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x).symm y)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
            (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x).symm y
            (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 4)) i))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
            (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x).symm y
            (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 4)) j)))) = fun _ => 1 := by
      funext y
      have hm : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x).symm y =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)) := by
        rw [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe]
        exact mfderiv_id
      rw [← ENNReal.ofReal_one, ← Real.sqrt_one, ← FourSpace.det_pairing, hm]
      rfl
    rw [hd]
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_source, PartialEquiv.refl_target,
      PartialEquiv.refl_coe, Measure.restrict_univ, Measure.map_id]
    rw [show (fun _ : EuclideanSpace ℝ (Fin 4) => (1 : ENNReal)) = 1 from rfl, withDensity_one]
  constructor
  · rintro ⟨vol, rfl⟩
    exact (key vol.μ 0).mp (vol.map_chart 0)
  · intro h
    exact ⟨⟨μ, fun x => (key μ x).mpr h⟩, rfl⟩

theorem liouvilleMeasure_symplecticFour_unitCube
    (vol : LiouvilleMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) FourSpace.form) :
    vol.μ (parallelepiped (EuclideanSpace.basisFun (Fin 4) ℝ)) = 1 := by
  rw [(liouvilleMeasure_symplecticFour vol.μ).mp ⟨vol, rfl⟩]
  exact (EuclideanSpace.basisFun (Fin 4) ℝ).volume_parallelepiped

/-- On symplectic four-space, where `m = 2`, the product of the sections `a` and `b` on the unit
cube, zero elsewhere, is `conj a * b`: the factor `1 / m!` of the source is the one of the
Liouville measure, and there is no second one. -/
theorem l2Inner_symplecticFour_unitCube_test (a b : ℂ) :
    l2Inner (L := Trivial (EuclideanSpace ℝ (Fin 4)) ℂ) FourSpace.form
        ((parallelepiped (EuclideanSpace.basisFun (Fin 4) ℝ)).indicator fun _ => a)
        ((parallelepiped (EuclideanSpace.basisFun (Fin 4) ℝ)).indicator fun _ => b) =
      conj a * b := by
  have hS : MeasurableSet (parallelepiped (EuclideanSpace.basisFun (Fin 4) ℝ)) :=
    (show IsCompact ((fun t : Fin 4 → ℝ => ∑ i, t i • EuclideanSpace.basisFun (Fin 4) ℝ i) ''
      Set.Icc 0 1) from isCompact_Icc.image (by fun_prop)).measurableSet
  obtain ⟨vol, hvol⟩ := (liouvilleMeasure_symplecticFour volume).mpr rfl
  rw [l2Inner_eq_integral vol, hvol]
  have e : (fun x : EuclideanSpace ℝ (Fin 4) =>
      ⟪(parallelepiped (EuclideanSpace.basisFun (Fin 4) ℝ)).indicator (fun _ => a) x,
        (parallelepiped (EuclideanSpace.basisFun (Fin 4) ℝ)).indicator (fun _ => b) x⟫_ℂ) =
      (parallelepiped (EuclideanSpace.basisFun (Fin 4) ℝ)).indicator fun _ => conj a * b := by
    funext x
    by_cases hx : x ∈ parallelepiped (EuclideanSpace.basisFun (Fin 4) ℝ)
    · simp only [Set.indicator_of_mem hx]
      change b * conj a = conj a * b
      ring
    · simp only [Set.indicator_of_notMem hx]
      change (0 : ℂ) * conj 0 = 0
      simp
  erw [e]
  rw [integral_indicator hS, setIntegral_const, measureReal_def,
    (EuclideanSpace.basisFun (Fin 4) ℝ).volume_parallelepiped]
  simp

section KahlerMetric

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {Ω : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}

theorem kahlerStructure_metric_symm (K : KahlerStructure I Ω) (x : M) (v w : TangentSpace I x) :
    Ω x v (K.J x w) = Ω x w (K.J x v) := by
  have h1 := K.Ω_J x v (K.J x w)
  rw [K.J_J, map_neg] at h1
  have h2 := kahlerStructure_antisymm K x (K.J x v) w
  linarith

theorem kahlerStructure_metric_pos (K : KahlerStructure I Ω) (x : M) (v : TangentSpace I x) :
    0 ≤ Ω x v (K.J x v) ∧ (Ω x v (K.J x v) = 0 ↔ v = 0) := by
  by_cases hv : v = 0
  · subst hv
    simp
  · exact ⟨(K.Ω_pos x v hv).le, fun h => absurd h (K.Ω_pos x v hv).ne', fun h => absurd h hv⟩

end KahlerMetric

def constKahlerFour (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (hsq : ∀ v, J₀ (J₀ v) = -v)
    (hinv : ∀ v w, FourSpace.pairing (J₀ v) (J₀ w) = FourSpace.pairing v w)
    (hpos : ∀ v, v ≠ 0 → 0 < FourSpace.pairing v (J₀ v)) :
    KahlerStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) FourSpace.form where
  J _ := J₀
  contMDiff_J X hX := by
    rw [contMDiff_vectorSpace_iff_contDiff] at hX ⊢
    exact J₀.contDiff.comp hX
  J_J _ v := hsq v
  symplecticForm := FourSpace.symplecticForm
  symplecticForm_apply := FourSpace.symplecticForm_apply
  Ω_J _ v w := hinv v w
  Ω_pos _ v hv := hpos v hv
  nijenhuis X Y hX hY x := by
    rw [contMDiff_vectorSpace_iff_contDiff] at hX hY
    exact mlieBracket_nijenhuis_const _ J₀ (fun _ => rfl) hsq X Y x
      (hX.differentiable (by simp)).differentiableAt (hY.differentiable (by simp)).differentiableAt

theorem kahlerStructure_fourSpace_const_iff
    (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) :
    (∃ K : KahlerStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) FourSpace.form, ∀ x, K.J x = J₀) ↔
      (∀ v, J₀ (J₀ v) = -v) ∧
        (∀ v w, FourSpace.pairing (J₀ v) (J₀ w) = FourSpace.pairing v w) ∧
        ∀ v, v ≠ 0 → 0 < FourSpace.pairing v (J₀ v) := by
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨fun v => ?_, fun v w => ?_, fun v hv => ?_⟩
    · have h := K.J_J 0 v
      rwa [hK] at h
    · have h := K.Ω_J 0 v w
      rwa [hK] at h
    · have h := K.Ω_pos 0 v hv
      rwa [hK] at h
  · rintro ⟨hsq, hinv, hpos⟩
    exact ⟨constKahlerFour J₀ hsq hinv hpos, fun _ => rfl⟩

theorem kahlerStructure_fourSpace :
    ∃ K : KahlerStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) FourSpace.form,
      ∀ x, K.J x = FourSpace.complexStructure :=
  (kahlerStructure_fourSpace_const_iff _).mpr ⟨FourSpace.complexStructure_sq,
    FourSpace.pairing_complexStructure, fun _ hv => FourSpace.pairing_complexStructure_pos hv⟩

/-- A structure that is tame and not Kähler: the constant endomorphism `tameStructure` of `ℝ⁴`
squares to `-1` and the standard form is positive on the pairs `(v, J v)`, but the form is not
invariant under it, so that no Kähler structure has it as its complex structure. -/
theorem tameStructure_tame_not_kahlerStructure :
    (∀ v, FourSpace.tameStructure (FourSpace.tameStructure v) = -v) ∧
      (∀ v, v ≠ 0 → 0 < FourSpace.pairing v (FourSpace.tameStructure v)) ∧
      ¬ ∃ K : KahlerStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) FourSpace.form,
        ∀ x, K.J x = FourSpace.tameStructure :=
  ⟨FourSpace.tameStructure_sq, fun _ hv => FourSpace.pairing_tameStructure_pos hv, fun h =>
    FourSpace.pairing_tameStructure_ne (((kahlerStructure_fourSpace_const_iff _).mp h).2.1 _ _)⟩

/-- An almost Kähler structure that is not Kähler: the field of endomorphisms `shearStructure`
of `ℝ⁴` is smooth, squares to `-1`, leaves the standard form invariant and is positive for it,
but it is not integrable (its Nijenhuis tensor does not vanish at the origin), so that no Kähler
structure has it as its complex structure. -/
theorem shearStructure_almostKahler_not_kahlerStructure :
    ContDiff ℝ ∞ FourSpace.shearStructure ∧
      (∀ x v, FourSpace.shearStructure x (FourSpace.shearStructure x v) = -v) ∧
      (∀ x v w, FourSpace.pairing (FourSpace.shearStructure x v) (FourSpace.shearStructure x w) =
        FourSpace.pairing v w) ∧
      (∀ x v, v ≠ 0 → 0 < FourSpace.pairing v (FourSpace.shearStructure x v)) ∧
      ¬ ∃ K : KahlerStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) FourSpace.form,
        ∀ x, K.J x = FourSpace.shearStructure x := by
  refine ⟨FourSpace.contDiff_shearStructure, FourSpace.shearStructure_sq,
    FourSpace.pairing_shearStructure, fun x _ hv => FourSpace.pairing_shearStructure_pos x hv, ?_⟩
  rintro ⟨K, hK⟩
  exact FourSpace.mlieBracket_nijenhuis_shearStructure_ne K.J hK _ _ (fun _ => rfl) (fun _ => rfl)
    (K.nijenhuis (fun _ => EuclideanSpace.single 0 1) (fun _ => EuclideanSpace.single 2 1)
      (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const)
      (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const) 0)

/-- The function `x |x|` is not smooth. -/
theorem not_contDiff_mul_abs : ¬ ContDiff ℝ ∞ fun x : ℝ => x * |x| := by
  intro h
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x * |x|) (2 * |x|) x := by
    intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have h1 : HasDerivAt (fun y : ℝ => y * -y) (1 * -x + x * -1) x :=
        (hasDerivAt_id x).mul (hasDerivAt_id x).neg
      refine (h1.congr_of_eventuallyEq ?_).congr_deriv (by rw [abs_of_neg hx]; ring)
      filter_upwards [Iio_mem_nhds hx] with y hy
      rw [abs_of_neg hy]
    · rw [abs_zero, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
      simpa using (Asymptotics.isBigO_refl (fun x : ℝ => x) (nhds 0)).mul_isLittleO
        ((Asymptotics.isLittleO_one_iff ℝ).2 (continuous_abs.tendsto' (0 : ℝ) 0 abs_zero))
    · have h1 : HasDerivAt (fun y : ℝ => y * y) (1 * x + x * 1) x :=
        (hasDerivAt_id x).mul (hasDerivAt_id x)
      refine (h1.congr_of_eventuallyEq ?_).congr_deriv (by rw [abs_of_pos hx]; ring)
      filter_upwards [Ioi_mem_nhds hx] with y hy
      rw [abs_of_pos hy]
  have h3 : ContDiff ℝ (1 + 1) fun x : ℝ => x * |x| := contDiff_infty.1 h 2
  have h2 := (contDiff_succ_iff_deriv.1 h3).2.2
  rw [show (deriv fun x : ℝ => x * |x|) = fun x => 2 * |x| from funext fun x => (hd x).deriv] at h2
  have h5 : DifferentiableAt ℝ (fun x : ℝ => 2⁻¹ * (2 * |x|)) 0 :=
    ((h2.differentiable one_ne_zero) 0).const_mul _
  refine not_differentiableAt_abs_zero (h5.congr_of_eventuallyEq (.of_forall fun x => ?_))
  simp

/-- The complex structure of a Kähler structure is smooth.  With `h = exp (x₀ |x₀|)` the field
`J v = (-h v₁, v₀ / h, -v₃, v₂)` on `ℝ⁴` has a continuous derivative, squares to `-1`, leaves the
standard form invariant, is positive for it and integrable, but `h` is not smooth where `x₀ = 0`. -/
theorem not_exists_kahlerStructure_exp_mul_abs :
    ¬ ∃ K : KahlerStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) FourSpace.form,
      ∀ x v : EuclideanSpace ℝ (Fin 4), K.J x v =
        !₂[-(Real.exp (x 0 * |x 0|) * v 1), v 0 / Real.exp (x 0 * |x 0|), -v 3, v 2] := by
  rintro ⟨K, hK⟩
  have h := K.contMDiff_J (fun _ => EuclideanSpace.single (0 : Fin 4) (1 : ℝ))
    (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const)
  have h1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) =>
      (K.J x (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) : EuclideanSpace ℝ (Fin 4)) :=
    contMDiff_vectorSpace_iff_contDiff.1 h
  have h2 : ContDiff ℝ ∞ fun t : ℝ => (Real.exp (t * |t|))⁻¹ := by
    have h3 : ContDiff ℝ ∞ fun t : ℝ => t • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) :=
      contDiff_id.smul contDiff_const
    have h4 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 4) => v 1 :=
      (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff
    convert h4.comp (h1.comp h3) using 2 with t
    simp [hK]
  refine not_contDiff_mul_abs ?_
  have h4 := (h2.log fun x => (inv_pos.2 (Real.exp_pos _)).ne').neg
  simpa [Real.log_inv] using h4

section Hermitian

/-- The field of forms `(1 + x₂²) (dx₀ ∧ dx₁ + dx₂ ∧ dx₃)` on `ℝ⁴`. -/
def hermitianForm (z : EuclideanSpace ℝ (Fin 4)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) z →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) z →L[ℝ] ℝ :=
  (1 + z 2 ^ 2) • FourSpace.pairing

/-- A Hermitian structure that is not Kähler: `(1 + x₂²) (dx₀ ∧ dx₁ + dx₂ ∧ dx₃)` is a smooth
field of forms on `ℝ⁴ = ℂ²`, invariant under multiplication by `i` and positive on `(v, iv)`,
but it is not closed, so that it is the Kähler form of no Kähler structure. -/
theorem hermitianForm_not_kahlerStructure :
    ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 4) => 1 + z 2 ^ 2) ∧
      (∀ z v w, hermitianForm z (FourSpace.complexStructure v) (FourSpace.complexStructure w) =
        hermitianForm z v w) ∧
      (∀ z v, v ≠ 0 → 0 < hermitianForm z v (FourSpace.complexStructure v)) ∧
      IsEmpty (KahlerStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) hermitianForm) := by
  refine ⟨contDiff_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.pow 2),
    fun z v w => ?_, fun z v hv => ?_, ⟨fun K => ?_⟩⟩
  · exact congrArg ((1 + z 2 ^ 2) * ·) (FourSpace.pairing_complexStructure v w)
  · exact mul_pos (by positivity) (FourSpace.pairing_complexStructure_pos hv)
  · have hσ : Manifold.localTwoForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))
        K.symplecticForm.toFun (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) =
        fun y => (1 + y 2 ^ 2) • FourSpace.twoForm := by
      funext y
      ext v
      simp [Manifold.localTwoForm, chartAt_self_eq]
      rw [show v = ![v 0, v 1] from List.ofFn_inj.mp rfl, FourSpace.twoForm_apply]
      exact K.symplecticForm_apply y (v 0) (v 1)
    have h := K.symplecticForm.closed (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))
    rw [hσ] at h
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) => (1 + y 2 ^ 2) • FourSpace.twoForm)
        (((2 * (EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 4)) 2) •
          EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).smulRight FourSpace.twoForm)
        (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) := by
      refine HasFDerivAt.smul_const (c := fun y : EuclideanSpace ℝ (Fin 4) => 1 + y 2 ^ 2)
        (c' := (2 * (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) 2) •
          EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)) ?_ FourSpace.twoForm
      have := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt
        (x := EuclideanSpace.single 2 1)).pow 2
      simpa using this.const_add 1
    simp only [modelWithCornersSelf_coe, Set.range_id, extDerivWithin_univ,
      extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq] at h
    have h3 := congrArg (fun g => g ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
      EuclideanSpace.single 2 1]) h
    simp [extDeriv, hd.fderiv, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      Fin.sum_univ_succ, FourSpace.twoForm_apply] at h3
    have e : Fin.removeNth 2 ![EuclideanSpace.single (0 : Fin 4) (1 : ℝ),
        EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] =
        ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] := by
      funext i; fin_cases i <;> rfl
    rw [e, FourSpace.twoForm_apply, FourSpace.pairing_apply] at h3
    simp at h3

end Hermitian

section RicciUnique

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {Ω : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
  [FiniteDimensional ℝ E] [T2Space M]

/-- On a Hausdorff manifold two Kähler connections of one Kähler structure have the same
covariant derivative of a smooth vector field in every direction. -/
theorem kahlerConnection_cov_unique (K : KahlerStructure I Ω) (D D' : KahlerConnection K)
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (x : M) (v : TangentSpace I x) :
    D.cov Y x v = D'.cov Y x v := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_vectorField_apply_eq (I := I) x v
  exact (kahlerConnection_unique_and_R_J K D D' X Y Y hX hY hY x).1

/-- On a Hausdorff manifold two Kähler connections of one Kähler structure have the same
curvature tensor. -/
theorem kahlerConnection_R_unique (K : KahlerStructure I Ω) (D D' : KahlerConnection K) :
    D.R = D'.R := by
  funext x
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v =>
    ContinuousLinearMap.ext fun w => ?_
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_vectorField_apply_eq (I := I) x u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_vectorField_apply_eq (I := I) x v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_vectorField_apply_eq (I := I) x w
  have e1 : (fun y => D.cov Z y (Y y)) = fun y => D'.cov Z y (Y y) :=
    funext fun y => kahlerConnection_cov_unique K D D' hZ y (Y y)
  have e2 : (fun y => D.cov Z y (X y)) = fun y => D'.cov Z y (X y) :=
    funext fun y => kahlerConnection_cov_unique K D D' hZ y (X y)
  rw [D.R_apply X Y Z hX hY hZ x, D'.R_apply X Y Z hX hY hZ x, e1, e2,
    kahlerConnection_cov_unique K D D' (D'.contMDiff_cov Y Z hY hZ) x (X x),
    kahlerConnection_cov_unique K D D' (D'.contMDiff_cov X Z hX hZ) x (Y x),
    kahlerConnection_cov_unique K D D' hZ x (mlieBracket I X Y x)]

/-- On a Hausdorff manifold a Kähler structure has at most one Ricci form. -/
theorem isRicciForm_unique {K : KahlerStructure I Ω}
    {ric ric' : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (h : IsRicciForm K ric) (h' : IsRicciForm K ric') : ric = ric' := by
  obtain ⟨_, D, hD⟩ := h
  obtain ⟨_, D', hD'⟩ := h'
  funext x
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  rw [hD x v w, hD' x v w, kahlerConnection_R_unique K D D']

/-- The form `ric` of a Ricci potential is determined by the Kähler structure alone, whatever
the Liouville measure, the constant and the potential. -/
theorem isRicciPotential_ric_unique [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E]
    [BorelSpace E] {K : KahlerStructure I Ω} {vol vol' : LiouvilleMeasure I Ω} {n n' : ℕ}
    {ric ric' : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {F F' : M → ℝ}
    (h : IsRicciPotential K vol n ric F) (h' : IsRicciPotential K vol' n' ric' F') :
    ric = ric' :=
  isRicciForm_unique h.isRicciForm h'.isRicciForm

end RicciUnique

section CurvedSpace

open CurvedComplexSpace

/-- The Kähler structure of the metric `∑ exp |z_j|² |dz_j|²` of `ℂⁿ`. -/
def curvedKahler (n : ℕ) : KahlerStructure 𝓘(ℝ, V n) (form (n := n)) where
  J _ := rotation
  contMDiff_J X hX := by
    rw [contMDiff_vectorSpace_iff_contDiff] at hX ⊢
    exact rotation.contDiff.comp hX
  J_J _ := rotation_rotation
  symplecticForm := symplectic n
  symplecticForm_apply := alternating_pair
  Ω_J := pairing_rotation_rotation
  Ω_pos x _ hv := pairing_rotation_pos x hv
  nijenhuis X Y hX hY x := by
    rw [contMDiff_vectorSpace_iff_contDiff] at hX hY
    simp only [CurvedComplexSpace.mlieBracket_apply]
    exact nijenhuis_rotation (hX.differentiable (by simp) x) (hY.differentiable (by simp) x)

/-- The Kähler connection of this structure. -/
def curvedConnection (n : ℕ) : KahlerConnection (curvedKahler n) where
  cov := cov n
  contMDiff_cov X Y hX hY := by
    rw [contMDiff_vectorSpace_iff_contDiff] at hX hY ⊢
    exact contDiff_covFun hX hY
  torsion_eq_zero := torsion_cov n
  cov_metric Y Z hY hZ x v := by
    rw [contMDiff_vectorSpace_iff_contDiff] at hY hZ
    rw [mfderiv_eq_fderiv]
    exact fderiv_metric (hY.differentiable (by simp) x) (hZ.differentiable (by simp) x) v
  cov_J Y hY x v := by
    rw [contMDiff_vectorSpace_iff_contDiff] at hY
    exact covFun_rotation (hY.differentiable (by simp) x) v
  R _ := curvature n
  R_apply X Y Z hX hY hZ x := by
    rw [contMDiff_vectorSpace_iff_contDiff] at hX hY hZ
    rw [CurvedComplexSpace.mlieBracket_apply]
    exact curvature_eq hX hY hZ x

/-- The Ricci form of the metric `∑ exp |z_j|² |dz_j|²` of `ℂⁿ` is `-2 ∑ dx_j ∧ dy_j`, in every
dimension `n`: the trace is halved, not divided by the dimension. -/
theorem isRicciForm_curvedKahler_iff {n : ℕ}
    {ric : Π z : V n, TangentSpace 𝓘(ℝ, V n) z →L[ℝ] TangentSpace 𝓘(ℝ, V n) z →L[ℝ] ℝ} :
    IsRicciForm (curvedKahler n) ric ↔ ∀ z v w : V n,
      ric z v w = -2 * ∑ j, ((v j).re * (w j).im - (v j).im * (w j).re) := by
  have h0 (v w : V n) : LinearMap.trace ℝ (V n) (rotation.comp (curvature n v w) : V n →L[ℝ] V n) /
      2 = -2 * ∑ j, ((v j).re * (w j).im - (v j).im * (w j).re) := by
    rw [trace_rotation_curvature]
    ring
  refine ⟨?_, fun h => ⟨inferInstance, curvedConnection n, fun z v w =>
    (h z v w).trans (h0 v w).symm⟩⟩
  rintro ⟨_, D, hD⟩ z v w
  have h := hD z v w
  rw [kahlerConnection_R_unique (curvedKahler n) D (curvedConnection n)] at h
  exact h.trans (h0 v w)

end CurvedSpace

section FubiniStudyCurvature

open FubiniStudy

/-- The Christoffel symbol of the Fubini–Study plane: every Kähler connection of it
differentiates a smooth vector field `Y` by `∇_v Y = dY(v) + Γ Y v` with
`Γ = -2 z̄ / (1 + |z|²)`. -/
theorem kahlerConnection_fubiniStudy_cov (D : KahlerConnection fsKahler) {Y : ℂ → ℂ}
    (hY : ContDiff ℝ ∞ Y) (z v : ℂ) :
    D.cov Y z v = fderiv ℝ Y z v + (-2 / (1 + ‖z‖ ^ 2)) • conj z * Y z * v := by
  exact (kahlerConnection_cov_unique fsKahler D fsKahlerConnection (Y := Y)
    (contMDiff_vectorSpace_iff_contDiff.mpr hY) z v).trans (fsCovFun_apply Y z v)

/-- The derivative of vector fields of `ℂ`, a torsion-free connection for which `J` is
parallel, is not the covariant derivative of a Kähler connection of the Fubini–Study plane:
the metric is not parallel for it. -/
theorem not_exists_kahlerConnection_fubiniStudy_cov_eq_fderiv :
    ¬ ∃ D : KahlerConnection fsKahler, ∀ (Y : ℂ → ℂ) (x v : ℂ), ContDiff ℝ ∞ Y →
      D.cov Y x v = fderiv ℝ Y x v := by
  rintro ⟨D, hD⟩
  have h : fderiv ℝ (fun _ : ℂ => (1 : ℂ)) 1 1 = _ :=
    (hD _ 1 1 contDiff_const).symm.trans (kahlerConnection_fubiniStudy_cov D contDiff_const 1 1)
  norm_num at h

/-- The curvature of a Kähler connection of the Fubini–Study plane at the origin:
`R(1, i) w = -4 i w`, as for a metric of Gaussian curvature `2` in which `1` has square
length `2`. -/
theorem kahlerConnection_fubiniStudy_R_zero (D : KahlerConnection fsKahler) (w : ℂ) :
    D.R (0 : ℂ) (1 : ℂ) Complex.I w = -4 * Complex.I * w := by
  rw [kahlerConnection_R_unique fsKahler D fsKahlerConnection]
  change fsR 0 1 Complex.I w = _
  rw [fsR_apply, fderiv_fsA_apply, fderiv_fsA_apply]
  simp [fsS]
  ring

/-- The Fubini–Study plane is not flat: no Kähler connection of it has curvature zero. -/
theorem not_exists_kahlerConnection_fubiniStudy_R_eq_zero :
    ¬ ∃ D : KahlerConnection fsKahler, D.R = 0 := by
  rintro ⟨D, hD⟩
  have h := kahlerConnection_fubiniStudy_R_zero D 1
  rw [hD] at h
  change (0 : ℂ) = -4 * Complex.I * 1 at h
  simp at h

end FubiniStudyCurvature

section LiouvilleFinite

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {Ω : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
  [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [I.Boundaryless]

/-- A Liouville measure of a Kähler manifold without boundary is locally finite: its density in
each chart is continuous at the centre of the chart. -/
theorem liouvilleMeasure_isLocallyFiniteMeasure (K : KahlerStructure I Ω)
    (vol : LiouvilleMeasure I Ω) : IsLocallyFiniteMeasure vol.μ := by
  refine Measure.isLocallyFiniteMeasure_of_map_extChartAt I vol.map_chart fun x => ?_
  have hG := K.symplecticForm.continuousAt_det_mfderiv_extChartAt_symm x
    (fun i => stdOrthonormalBasis ℝ E i)
  simp only [K.symplecticForm_apply] at hG
  refine ⟨ENNReal.ofReal √(Matrix.det (fun i j => Ω ((extChartAt I x).symm (extChartAt I x x))
      (mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm (extChartAt I x x) (stdOrthonormalBasis ℝ E i))
      (mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm (extChartAt I x x)
        (stdOrthonormalBasis ℝ E j))) + 1), ENNReal.ofReal_ne_top, ?_⟩
  filter_upwards [hG.eventually_lt continuousAt_const (lt_add_one _)] with y hy
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hy.le)

/-- A Liouville measure of a compact Kähler manifold without boundary is finite. -/
theorem liouvilleMeasure_isFiniteMeasure_of_compactSpace [CompactSpace M]
    (K : KahlerStructure I Ω) (vol : LiouvilleMeasure I Ω) : IsFiniteMeasure vol.μ := by
  have := liouvilleMeasure_isLocallyFiniteMeasure K vol
  infer_instance

/-- On a compact Kähler manifold without boundary a Ricci potential is integrable for the
Liouville measure, so that its zero average is a condition on an honest integral. -/
theorem isRicciPotential_integrable_of_compactSpace [CompactSpace M] {K : KahlerStructure I Ω}
    {vol : LiouvilleMeasure I Ω} {n : ℕ}
    {ric : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {F : M → ℝ}
    (h : IsRicciPotential K vol n ric F) : Integrable F vol.μ := by
  have := liouvilleMeasure_isLocallyFiniteMeasure K vol
  exact h.contMDiff.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- On a compact Kähler manifold without boundary and of nonzero volume, adding a constant `c` to
a Ricci potential gives a Ricci potential only for `c = 0`: the zero average fixes the constant. -/
theorem isRicciPotential_add_const_iff_of_compactSpace [CompactSpace M] {K : KahlerStructure I Ω}
    {vol : LiouvilleMeasure I Ω} {n : ℕ}
    {ric : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {F : M → ℝ}
    (hvol : vol.μ ≠ 0) (hF : IsRicciPotential K vol n ric F) (c : ℝ) :
    IsRicciPotential K vol n ric (F + fun _ => c) ↔ c = 0 := by
  have := liouvilleMeasure_isFiniteMeasure_of_compactSpace K vol
  refine ⟨fun hG => ?_, fun hc => ?_⟩
  · have h := hG.integral_eq_zero
    simp only [Pi.add_apply] at h
    rw [integral_add (isRicciPotential_integrable_of_compactSpace hF) (integrable_const c),
      hF.integral_eq_zero, zero_add, integral_const, smul_eq_mul] at h
    refine (mul_eq_zero.mp h).resolve_left fun h0 => hvol ?_
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h0
    exact Measure.measure_univ_eq_zero.mp (h0.resolve_right (measure_ne_top _ _))
  · rw [hc]
    have e : (F + fun _ => (0 : ℝ)) = F := by
      funext x
      simp
    rwa [e]

variable {L : M → Type*} [TopologicalSpace (TotalSpace ℂ L)] [∀ x, NormedAddCommGroup (L x)]
  [∀ x, InnerProductSpace ℂ (L x)] [FiberBundle ℂ L] [VectorBundle ℝ ℂ L]
  [ContMDiffVectorBundle ∞ ℂ L I]
  {Ω' : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} [CompactSpace M]

/-- On a compact Kähler manifold without boundary the fibrewise pairing of two smooth sections of
a prequantum line bundle is integrable for the Liouville measure. -/
theorem integrable_inner_of_compactSpace (K : KahlerStructure I Ω)
    (P : PrequantumConnection I L Ω') (vol : LiouvilleMeasure I Ω) {s t : Π x, L x}
    (hs : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun x => TotalSpace.mk' ℂ x (s x))
    (ht : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun x => TotalSpace.mk' ℂ x (t x)) :
    Integrable (fun x => ⟪s x, t x⟫_ℂ) vol.μ := by
  have := liouvilleMeasure_isLocallyFiniteMeasure K vol
  exact (P.contMDiff_inner s t hs ht).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- On smooth sections over a compact Kähler manifold without boundary the `L²` pairing is
additive in its first argument. -/
theorem l2Inner_add_left_of_compactSpace (K : KahlerStructure I Ω)
    (P : PrequantumConnection I L Ω') {s s' t : Π x, L x}
    (hs : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun x => TotalSpace.mk' ℂ x (s x))
    (hs' : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun x => TotalSpace.mk' ℂ x (s' x))
    (ht : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun x => TotalSpace.mk' ℂ x (t x)) :
    l2Inner Ω (s + s') t = l2Inner Ω s t + l2Inner Ω s' t := by
  obtain ⟨vol⟩ := nonempty_liouvilleMeasure Ω
  simp only [l2Inner_eq_integral vol, Pi.add_apply, inner_add_left]
  exact integral_add (integrable_inner_of_compactSpace K P vol hs ht)
    (integrable_inner_of_compactSpace K P vol hs' ht)

/-- On smooth sections over a compact Kähler manifold without boundary the `L²` pairing is
additive in its second argument. -/
theorem l2Inner_add_right_of_compactSpace (K : KahlerStructure I Ω)
    (P : PrequantumConnection I L Ω') {s t t' : Π x, L x}
    (hs : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun x => TotalSpace.mk' ℂ x (s x))
    (ht : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun x => TotalSpace.mk' ℂ x (t x))
    (ht' : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun x => TotalSpace.mk' ℂ x (t' x)) :
    l2Inner Ω s (t + t') = l2Inner Ω s t + l2Inner Ω s t' := by
  obtain ⟨vol⟩ := nonempty_liouvilleMeasure Ω
  simp only [l2Inner_eq_integral vol, Pi.add_apply, inner_add_right]
  exact integral_add (integrable_inner_of_compactSpace K P vol hs ht)
    (integrable_inner_of_compactSpace K P vol hs ht')

end LiouvilleFinite

section PotentialUnique

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {Ω : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}

/-- On a pair `(X, JX)` the form `dd^c F` is the Levi form of `F`:
`dd^c F (X, JX) = X (X F) + (JX) (JX F) + (J [X, JX]) F`. -/
theorem ddc_apply_J (K : KahlerStructure I Ω) (F : M → ℝ) (X : Π x : M, TangentSpace I x)
    (x : M) : ddc K F X (fun y => K.J y (X y)) x = leviForm K.J F X x := by
  have h1 : (fun y => -(mfderiv I 𝓘(ℝ) F y) (K.J y (K.J y (X y)))) =
      fun y => mvfderiv I F y (X y) := by
    funext y
    rw [K.J_J, map_neg, neg_neg]
    rfl
  have h2 : mvfderiv I (-fun y => mvfderiv I F y (K.J y (X y))) x (K.J x (X x)) =
      -mvfderiv I (fun y => mvfderiv I F y (K.J y (X y))) x (K.J x (X x)) := by
    rw [mvfderiv_neg]
    rfl
  change mvfderiv I (fun y => -(mfderiv I 𝓘(ℝ) F y) (K.J y (K.J y (X y)))) x (X x) -
      mvfderiv I (-fun y => mvfderiv I F y (K.J y (X y))) x (K.J x (X x)) -
      -(mvfderiv I F x (K.J x (mlieBracket I X (fun y => K.J y (X y)) x))) = _
  rw [h1, h2, sub_neg_eq_add, sub_neg_eq_add]
  rfl

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M]
  [PreconnectedSpace M]

/-- On a compact connected Kähler manifold without boundary a smooth function `F` with
`dd^c F = 0` is constant (the strong maximum principle for the Levi form). -/
theorem exists_eq_const_of_ddc_eq_zero (K : KahlerStructure I Ω) {F : M → ℝ}
    (hF : ContMDiff I 𝓘(ℝ) ∞ F)
    (h : ∀ X Y : Π x : M, TangentSpace I x, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x,
      ddc K F X Y x = 0) : ∃ a : ℝ, ∀ x, F x = a :=
  exists_eq_const_of_leviForm_eq_zero K.contMDiff_J hF fun X hX x => by
    rw [← ddc_apply_J]
    exact h X _ hX (K.contMDiff_J X hX) x

/-- The page's closing claim: on a compact connected Kähler manifold without boundary and of
nonzero volume the two conditions determine the Ricci potential. The Ricci form is unique; two
potentials for the same constant differ by a function with `dd^c = 0`, which is constant by the
maximum principle, and the zero averages make that constant `0`. -/
theorem isRicciPotential_unique [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E]
    [BorelSpace E] {K : KahlerStructure I Ω} {vol : LiouvilleMeasure I Ω} {n : ℕ}
    {ric ric' : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {F F' : M → ℝ}
    (hvol : vol.μ ≠ 0) (h : IsRicciPotential K vol n ric F)
    (h' : IsRicciPotential K vol n ric' F') : F = F' := by
  have := liouvilleMeasure_isFiniteMeasure_of_compactSpace K vol
  obtain rfl := isRicciPotential_ric_unique h h'
  have hu : ContMDiff I 𝓘(ℝ) ∞ fun x => F x + -1 * F' x :=
    h.contMDiff.add (contMDiff_const.mul h'.contMDiff)
  obtain ⟨a, ha⟩ := exists_eq_const_of_leviForm_eq_zero K.contMDiff_J hu fun X hX x => by
    rw [leviForm_add_const_mul (-1) (h.contMDiff x) (h'.contMDiff x) (hX x)
      (K.contMDiff_J X hX x), ← ddc_apply_J, ← ddc_apply_J]
    have e := h.ric_eq X _ hX (K.contMDiff_J X hX) x
    have e' := h'.ric_eq X _ hX (K.contMDiff_J X hX) x
    linarith
  have hint : ∫ x, (F x + -1 * F' x) ∂vol.μ = 0 := by
    rw [integral_add (isRicciPotential_integrable_of_compactSpace h)
      ((isRicciPotential_integrable_of_compactSpace h').const_mul (-1)), integral_const_mul,
      h.integral_eq_zero, h'.integral_eq_zero, mul_zero, add_zero]
  simp only [ha, integral_const, smul_eq_mul] at hint
  have ha0 : a = 0 := (mul_eq_zero.mp hint).resolve_left fun h0 => hvol (by
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h0
    exact Measure.measure_univ_eq_zero.mp (h0.resolve_right (measure_ne_top _ _)))
  funext x
  have := ha x
  linarith

end PotentialUnique

section FubiniStudyPotential

open Conformal FubiniStudy

lemma fderiv_one_sub_log (y v : ℂ) :
    fderiv ℝ (fun z : ℂ => 1 - Real.log (1 + ‖z‖ ^ 2)) y v = -2 / fsS y * ⟪y, v⟫_ℝ := by
  have h : HasDerivAt (fun s : ℝ => 1 - Real.log s) (-(fsS y)⁻¹) (fsS y) :=
    (Real.hasDerivAt_log (fsS_pos y).ne').const_sub 1
  rw [show (fun z : ℂ => 1 - Real.log (1 + ‖z‖ ^ 2)) =
    fun z => (fun s : ℝ => 1 - Real.log s) (fsS z) from rfl, fderiv_radial h]
  have := (fsS_pos y).ne'
  field_simp

lemma differentiable_neg_two_div_fsS : Differentiable ℝ fun y : ℂ => -2 / fsS y :=
  (contDiff_const.div contDiff_fsS fun z => (fsS_pos z).ne').differentiable (by simp)

lemma fderiv_neg_two_div_fsS (y u : ℂ) :
    fderiv ℝ (fun z : ℂ => -2 / fsS z) y u = 4 / fsS y ^ 2 * ⟪y, u⟫_ℝ := by
  have h := (hasDerivAt_const (fsS y) (-2 : ℝ)).div (hasDerivAt_id (fsS y)) (fsS_pos y).ne'
  rw [show (fun z : ℂ => -2 / fsS z) = fun z => (fun s : ℝ => -2 / s) (fsS z) from rfl,
    fderiv_radial (show HasDerivAt (fun s : ℝ => -2 / s) _ (fsS y) from h)]
  have := (fsS_pos y).ne'
  simp only [id]
  field_simp
  ring

/-- On the Fubini–Study plane `dd^c (1 - log (1 + |z|²)) = -2 ω_FS`. -/
theorem ddc_fubiniStudy_one_sub_log {X Y : ℂ → ℂ} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y)
    (x : ℂ) :
    ddc fsKahler (fun z => 1 - Real.log (1 + ‖z‖ ^ 2)) X Y x = -2 * fsForm x (X x) (Y x) := by
  have h : ddc fsKahler (fun z => 1 - Real.log (1 + ‖z‖ ^ 2)) X Y x =
      ddc (cfKahler contDiff_fsDensity fsDensity_pos) (fun z => 1 - Real.log (1 + ‖z‖ ^ 2))
        X Y x := rfl
  rw [h, ddc_radial _ _ fderiv_one_sub_log differentiable_neg_two_div_fsS fderiv_neg_two_div_fsS
    hX hY x]
  change _ = -2 * fsFormC x (X x) (Y x)
  rw [fsForm_apply, fsDensity_eq, show ‖x‖ ^ 2 = fsS x - 1 by rw [fsS]; ring]
  have := (fsS_pos x).ne'
  field_simp
  ring

/-- The function `1 - log (1 + |z|²)` has integral zero for the Fubini–Study area of the
plane. -/
theorem integral_fubiniStudy_one_sub_log :
    ∫ z, (1 - Real.log (1 + ‖z‖ ^ 2)) ∂fsLiouville.μ = 0 := by
  change ∫ z, (1 - Real.log (1 + ‖z‖ ^ 2))
    ∂(volume.withDensity fun z => ENNReal.ofReal (fsDensity z)) = 0
  have hm : Measurable fun z : ℂ => ENNReal.ofReal (fsDensity z) := by
    unfold fsDensity; fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← Complex.integral_two_div_one_add_normSq_sq_mul_one_sub_log]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only []
  rw [ENNReal.toReal_ofReal (fsDensity_pos z).le, smul_eq_mul, fsDensity]

/-- The Fubini–Study plane with the constant `n = 2`: the Ricci form `2 ω_FS` is
`2 · 2 · ω_FS + dd^c F` for `F = 1 - log (1 + |z|²)`, which has integral zero. -/
theorem fubiniStudy_isRicciPotential_two :
    IsRicciPotential fsKahler fsLiouville 2 fsRicci fun z => 1 - Real.log (1 + ‖z‖ ^ 2) where
  isRicciForm := fsRicci_isRicciForm
  contMDiff := (contDiff_const.sub (contDiff_fsS.log fun z => (fsS_pos z).ne')).contMDiff
  integral_eq_zero := integral_fubiniStudy_one_sub_log
  ric_eq X Y hX hY x := by
    rw [contMDiff_vectorSpace_iff_contDiff] at hX hY
    rw [ddc_fubiniStudy_one_sub_log hX hY x]
    change (2 : ℝ) * fsFormC x (X x) (Y x) =
      2 * ((2 : ℕ) : ℝ) * fsFormC x (X x) (Y x) + -2 * fsFormC x (X x) (Y x)
    push_cast
    ring

/-- With the constant `1` in place of `2` the same function is no Ricci potential of the
Fubini–Study plane: the constant enters the equation as `2n`. -/
theorem not_isRicciPotential_fubiniStudy_one_sub_log :
    ¬ IsRicciPotential fsKahler fsLiouville 1 fsRicci fun z => 1 - Real.log (1 + ‖z‖ ^ 2) := by
  intro h
  have h1 := h.ric_eq (fun _ => (1 : ℂ)) (fun _ => Complex.I)
    (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const)
    (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const) 0
  rw [ddc_fubiniStudy_one_sub_log contDiff_const contDiff_const 0] at h1
  change (2 : ℝ) * fsFormC 0 1 Complex.I =
    2 * ((1 : ℕ) : ℝ) * fsFormC 0 1 Complex.I + -2 * fsFormC 0 1 Complex.I at h1
  rw [fsForm_apply] at h1
  simp [fsDensity] at h1

/-- A constant function other than `0` is no Ricci potential of the Fubini–Study plane, whose
area is `2π`: its integral is not zero. -/
theorem not_isRicciPotential_fubiniStudy_const_one :
    ¬ IsRicciPotential fsKahler fsLiouville 1 fsRicci fun _ => 1 := by
  intro h
  have h1 := h.integral_eq_zero
  rw [integral_const, measureReal_def, fsLiouville_measure_univ fsLiouville,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_one] at h1
  exact absurd h1 (by positivity)

/-- Shifting the potential `1 - log (1 + |z|²)` by the constant `1` loses the zero average. -/
theorem not_isRicciPotential_fubiniStudy_two_sub_log :
    ¬ IsRicciPotential fsKahler fsLiouville 2 fsRicci fun z => 2 - Real.log (1 + ‖z‖ ^ 2) := by
  intro h
  have hfin : IsFiniteMeasure fsLiouville.μ :=
    ⟨by rw [fsLiouville_measure_univ fsLiouville]; exact ENNReal.ofReal_lt_top⟩
  have hm : Measurable fun z : ℂ => ENNReal.ofReal (fsDensity z) := by
    unfold fsDensity; fun_prop
  have hint : Integrable (fun z : ℂ => 1 - Real.log (1 + ‖z‖ ^ 2)) fsLiouville.μ := by
    change Integrable (fun z : ℂ => 1 - Real.log (1 + ‖z‖ ^ 2))
      (volume.withDensity fun z => ENNReal.ofReal (fsDensity z))
    rw [integrable_withDensity_iff_integrable_smul' hm
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine Complex.integrable_two_div_one_add_normSq_sq_mul_one_sub_log.congr
      (Filter.Eventually.of_forall fun z => ?_)
    simp only []
    rw [ENNReal.toReal_ofReal (fsDensity_pos z).le, smul_eq_mul, fsDensity]
  have h1 := isRicciPotential_add_const fsKahler fsLiouville 2 fsRicci _ 1 hint
    fubiniStudy_isRicciPotential_two (by
      convert h using 1
      funext z
      simp only [Pi.add_apply]
      ring)
  rw [integral_const, measureReal_def, fsLiouville_measure_univ fsLiouville,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_one] at h1
  exact absurd h1 (by positivity)

/-- The form `4 ω_FS` is not the Ricci form of the Fubini–Study plane, which is `2 ω_FS`: so it
has no Ricci potential, although `4 ω_FS = 2 · 2 · ω_FS + dd^c 0`. -/
theorem not_isRicciPotential_fubiniStudy_four_smul :
    ¬ IsRicciPotential fsKahler fsLiouville 2 (fun z => (4 : ℝ) • fsForm z) 0 := by
  intro h
  have h1 := congrFun (isRicciForm_unique h.isRicciForm fsRicci_isRicciForm) 0
  have h2 : (4 : ℝ) * fsFormC 0 1 Complex.I = 2 * fsFormC 0 1 Complex.I :=
    congrArg (fun f : ℂ →L[ℝ] ℂ →L[ℝ] ℝ => f 1 Complex.I) h1
  rw [fsForm_apply] at h2
  simp [fsDensity] at h2

end FubiniStudyPotential

/-- In a commutative group the product of the commutators of any values is trivial. -/
theorem lift_surfaceWord_eq_one {C : Type*} [CommGroup C] (g : ℕ) (f : Fin g × Fin 2 → C) :
    FreeGroup.lift f (FreeGroup.mk (surfaceWord g)) = 1 := by
  rw [FreeGroup.lift_mk, surfaceWord]
  generalize List.finRange g = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.flatMap_cons, List.map_append, List.prod_append, ih, mul_one]
    simp [mul_comm, mul_left_comm]

/-- **Irreducibility.** For coprime `n` and `d` every point of `Hom_d(π̃₁(Σ), SU(n))` is an
irreducible representation: an invariant subspace `W` has `ζ^(dim W) = 1` for the primitive root of
unity `ζ = exp(2πi d/n)`, by taking the determinant of the product of commutators on `W`. -/
theorem centralHolonomyVariety_irreducible {g n : ℕ} [NeZero n] {d : ZMod n}
    (hnd : Nat.Coprime d.val n)
    (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d))
    (W : Submodule ℂ (Fin n → ℂ))
    (hW : ∀ x, ∀ v ∈ W, (ρ.1 (some x) : Matrix (Fin n) (Fin n) ℂ).mulVec v ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  set F := FreeGroup.lift (ρ.1 ∘ some)
  have hinj : ∀ (a : Matrix.specialUnitaryGroup (Fin n) ℂ) (v w : Fin n → ℂ),
      (a : Matrix (Fin n) (Fin n) ℂ).mulVec v = (a : Matrix (Fin n) (Fin n) ℂ).mulVec w → v = w := by
    intro a v w h
    have := congrArg ((↑a⁻¹ : Matrix (Fin n) (Fin n) ℂ).mulVec) h
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel,
      Submonoid.coe_one, Matrix.one_mulVec, Matrix.one_mulVec] at this
  let u : Fin g × Fin 2 → (W ≃ₗ[ℂ] W) := fun x =>
    LinearEquiv.ofInjectiveEndo ((Matrix.mulVecLin (ρ.1 (some x) :
      Matrix (Fin n) (Fin n) ℂ)).restrict (hW x)) fun v w h =>
        Subtype.ext (hinj _ _ _ (congrArg Subtype.val h))
  have key : ∀ (w : FreeGroup (Fin g × Fin 2)) (v : W),
      (F w : Matrix (Fin n) (Fin n) ℂ).mulVec v = (FreeGroup.lift u w v : W) := by
    intro w
    induction w using FreeGroup.induction_on with
    | C1 => intro v; simp
    | of x => intro v; simp only [F, u, FreeGroup.lift_apply_of, Function.comp_apply]; rfl
    | inv_of x ih =>
      intro v
      refine hinj (F (FreeGroup.of x)) _ _ ?_
      rw [Matrix.mulVec_mulVec, ← Submonoid.coe_mul, ← map_mul, mul_inv_cancel, map_one,
        Submonoid.coe_one, Matrix.one_mulVec, ih, map_inv]
      exact congrArg Subtype.val ((FreeGroup.lift u (FreeGroup.of x)).apply_symm_apply v).symm
    | mul a b iha ihb =>
      intro v
      rw [map_mul, map_mul, Submonoid.coe_mul, ← Matrix.mulVec_mulVec, ihb, iha]
      rfl
  obtain ⟨ζ, hζ, hζprim⟩ : ∃ ζ : ℂ, ((specialUnitaryCentre n d :
      Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = ζ • 1 ∧
      IsPrimitiveRoot ζ n := by
    refine ⟨_, rfl, ?_⟩
    convert Complex.isPrimitiveRoot_exp_of_coprime d.val n (NeZero.ne n) hnd using 2
    push_cast
    ring
  have hF : (F (FreeGroup.mk (surfaceWord g)) : Matrix (Fin n) (Fin n) ℂ) = ζ • 1 := by
    have h1 := ρ.2.1 _ (Set.mem_insert _ _)
    have hm : (FreeGroup.lift ρ.1).comp (FreeGroup.map some) = F :=
      FreeGroup.ext_hom _ _ fun x => by simp [F]
    rw [map_mul, map_inv, ← MonoidHom.comp_apply, hm, FreeGroup.lift_apply_of, mul_inv_eq_one,
      ρ.2.2] at h1
    rw [h1, hζ]
  have hdet : LinearEquiv.det (FreeGroup.lift u (FreeGroup.mk (surfaceWord g))) = 1 := by
    have h := DFunLike.congr_fun (FreeGroup.ext_hom (LinearEquiv.det.comp (FreeGroup.lift u))
      (FreeGroup.lift fun x => LinearEquiv.det (u x)) fun x => by simp)
      (FreeGroup.mk (surfaceWord g))
    exact h.trans (lift_surfaceWord_eq_one g _)
  have hlin : (FreeGroup.lift u (FreeGroup.mk (surfaceWord g)) : W →ₗ[ℂ] W) = ζ • LinearMap.id := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    show ((FreeGroup.lift u _ v : W) : Fin n → ℂ) = ζ • (v : Fin n → ℂ)
    rw [← key, hF, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hpow : ζ ^ Module.finrank ℂ W = 1 := by
    have := congrArg Units.val hdet
    rw [LinearEquiv.coe_det, hlin, LinearMap.det_smul, LinearMap.det_id, mul_one] at this
    exact this
  have hdvd := hζprim.dvd_of_pow_eq_one _ hpow
  have hle : Module.finrank ℂ W ≤ n := le_trans W.finrank_le (by simp)
  rcases Nat.eq_zero_or_pos (Module.finrank ℂ W) with h0 | hp
  · exact Or.inl (Submodule.finrank_eq_zero.mp h0)
  · exact Or.inr (Submodule.eq_top_of_finrank_eq
      (by simpa using le_antisymm hle (Nat.le_of_dvd hp hdvd)))

end FlatConnection.SUnModuli.Sanity

end

noncomputable section

namespace FlatConnection.SUnModuli.Sanity

/-- The twist along the curve of `a_i`, `b_i ↦ b_i a_i` with the other generators fixed, is an
automorphism of the extension that fixes `J`, and no composite with an inner automorphism lies over
the identity of the surface group: so it is neither inner nor a lift of the identity. -/
theorem exists_twist_mem_centreAut (g : ℕ) (i : Fin g) :
    ∃ φ ∈ SurfaceGroupExtension.centreAut g,
      φ (PresentedGroup.of (some (i, 1))) =
        (PresentedGroup.of (some (i, 1)) * PresentedGroup.of (some (i, 0)) :
          SurfaceGroupExtension g) ∧
      (∀ x, x ≠ (i, 1) → φ (PresentedGroup.of (some x)) = PresentedGroup.of (some x)) ∧
      ∀ h : SurfaceGroupExtension g, ∃ x, SurfaceGroupExtension.toSurfaceGroup g (φ x) ≠
        SurfaceGroupExtension.toSurfaceGroup g (h * x * h⁻¹) := by
  let a : FreeGroup (Fin g × Fin 2) := FreeGroup.of (i, 0)
  let f : FreeGroup (Fin g × Fin 2) → Fin g × Fin 2 → FreeGroup (Fin g × Fin 2) := fun c x =>
    if x = (i, 1) then FreeGroup.of x * c else FreeGroup.of x
  have hne : ((i, 0) : Fin g × Fin 2) ≠ (i, 1) := by simp
  have hinv : ∀ c d, c = a ∧ d = a⁻¹ ∨ c = a⁻¹ ∧ d = a →
      (FreeGroup.lift (f c)).comp (FreeGroup.lift (f d)) = MonoidHom.id _ := by
    intro c d hcd
    refine FreeGroup.ext_hom _ _ fun x => ?_
    by_cases hx : x = (i, 1)
    · rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [f, a, hx, hne, mul_assoc]
    · simp [f, hx]
  let ψ : MulAut (FreeGroup (Fin g × Fin 2)) :=
    MonoidHom.toMulEquiv (FreeGroup.lift (f a)) (FreeGroup.lift (f a⁻¹))
      (hinv _ _ (Or.inr ⟨rfl, rfl⟩))
      (hinv _ _ (Or.inl ⟨rfl, rfl⟩))
  have hψ : ψ ∈ MulAction.stabilizer (MulAut (FreeGroup (Fin g × Fin 2)))
      (FreeGroup.mk (surfaceWord g)) := by
    rw [MulAction.mem_stabilizer_iff, MulAut.smul_def]
    show FreeGroup.lift (f a) (FreeGroup.mk (surfaceWord g)) = FreeGroup.mk (surfaceWord g)
    refine Eq.trans ?_ (DFunLike.congr_fun (FreeGroup.lift_of_eq_id (Fin g × Fin 2))
      (FreeGroup.mk (surfaceWord g)))
    rw [TorusModuli.lift_surfaceWord, TorusModuli.lift_surfaceWord]
    congr 1
    refine List.map_congr_left fun k _ => ?_
    by_cases hk : k = i
    · subst hk
      simp only [f, a, hne, if_false, if_true]
      group
    · simp [f, hk]
  obtain ⟨Φ, hΦ⟩ := exists_stabilizer_hom_centreAut g
  have hb : (Φ ⟨ψ, hψ⟩).1 (PresentedGroup.of (some (i, 1))) =
      (PresentedGroup.of (some (i, 1)) * PresentedGroup.of (some (i, 0)) :
        SurfaceGroupExtension g) := by
    rw [hΦ]
    show PresentedGroup.mk _ (FreeGroup.map some (FreeGroup.lift (f a) (FreeGroup.of (i, 1)))) = _
    simp [f, a, PresentedGroup.of]
  refine ⟨(Φ ⟨ψ, hψ⟩).1, (Φ ⟨ψ, hψ⟩).2, hb, fun x hx => ?_, fun h =>
    ⟨PresentedGroup.of (some (i, 1)), fun he => ?_⟩⟩
  · rw [hΦ]
    show PresentedGroup.mk _ (FreeGroup.map some (FreeGroup.lift (f a) (FreeGroup.of x))) = _
    simp [f, hx, PresentedGroup.of]
  · have hχ : ∀ r ∈ ({FreeGroup.mk (surfaceWord g)} : Set (FreeGroup (Fin g × Fin 2))),
        FreeGroup.lift (fun p : Fin g × Fin 2 =>
          if p = (i, 0) then Multiplicative.ofAdd (1 : ℤ) else 1) r = 1 := by
      intro r hr
      rw [Set.mem_singleton_iff] at hr
      subst hr
      rw [TorusModuli.lift_surfaceWord]
      refine List.prod_eq_one fun y hy => ?_
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hy
      rw [mul_comm ((fun p : Fin g × Fin 2 =>
        if p = (i, 0) then Multiplicative.ofAdd (1 : ℤ) else 1) (k, 0))]
      simp
    rw [hb] at he
    have := congrArg (PresentedGroup.toGroup hχ) he
    simp only [map_mul, map_inv, toSurfaceGroup_of, PresentedGroup.toGroup.of, hne.symm,
      if_false, if_true, one_mul, mul_inv_cancel_comm] at this
    exact absurd this (by decide)

/-- The value of `φ • ρ` at `φ x` is the value of `ρ` at `x`, for every automorphism `φ` that fixes
`J` and every element `x` of the extension. -/
theorem toGroup_centreAut_smul {g : ℕ} {G : Type*} [Group G] {d : Subgroup.center G}
    (φ : SurfaceGroupExtension.centreAut g) (ρ : centralHolonomyVariety g G d)
    (x : SurfaceGroupExtension g) :
    PresentedGroup.toGroup (φ • ρ).2.1 (φ.1 x) = PresentedGroup.toGroup ρ.2.1 x :=
  (PresentedGroup.toGroup.unique (φ • ρ).2.1 ((PresentedGroup.toGroup ρ.2.1).comp
    (φ⁻¹).1.toMonoidHom) (fun _ => rfl) (x := φ.1 x)).symm.trans
    (congrArg (PresentedGroup.toGroup ρ.2.1) (φ.1.symm_apply_apply x))

/-- The twist `b_i ↦ b_i a_i` takes a representation `ρ` to the tuple in which `ρ(b_i)` is replaced
by `ρ(b_i) ρ(a_i)⁻¹` and the other values are unchanged. -/
theorem exists_twist_smul (g : ℕ) (i : Fin g) :
    ∃ φ : SurfaceGroupExtension.centreAut g,
      φ.1 (PresentedGroup.of (some (i, 1))) =
        (PresentedGroup.of (some (i, 1)) * PresentedGroup.of (some (i, 0)) :
          SurfaceGroupExtension g) ∧
      ∀ {G : Type*} [Group G] {d : Subgroup.center G} (ρ : centralHolonomyVariety g G d),
        (φ • ρ).1 =
          Function.update ρ.1 (some (i, 1)) (ρ.1 (some (i, 1)) * (ρ.1 (some (i, 0)))⁻¹) := by
  obtain ⟨φ, hφ, hb, hx, -⟩ := exists_twist_mem_centreAut g i
  refine ⟨⟨φ, hφ⟩, hb, fun {G _ d} ρ => ?_⟩
  generalize hσ : (⟨φ, hφ⟩ : SurfaceGroupExtension.centreAut g) • ρ = σ
  have key (x : SurfaceGroupExtension g) :
      PresentedGroup.toGroup σ.2.1 (φ x) = PresentedGroup.toGroup ρ.2.1 x :=
    hσ ▸ toGroup_centreAut_smul ⟨φ, hφ⟩ ρ x
  have hof (x : Fin g × Fin 2) (hne : x ≠ (i, 1)) : σ.1 (some x) = ρ.1 (some x) := by
    have h := key (PresentedGroup.of (some x))
    rwa [hx x hne, PresentedGroup.toGroup.of, PresentedGroup.toGroup.of] at h
  refine Function.eq_update_iff.2 ⟨?_, fun o ho => ?_⟩
  · have h := key (PresentedGroup.of (some (i, 1)))
    rw [hb, map_mul, PresentedGroup.toGroup.of, PresentedGroup.toGroup.of,
      PresentedGroup.toGroup.of, hof (i, 0) (by simp)] at h
    exact eq_mul_inv_of_mul_eq h
  · rcases o with _ | x
    · exact σ.2.2.trans ρ.2.2.symm
    · exact hof x fun h => ho (h ▸ rfl)

section LiouvilleExistence

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [SecondCountableTopology M]
  {Ω : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
  [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The Liouville measure exists and is unique on every second countable manifold without
boundary. -/
theorem exists_unique_liouvilleMeasure_measure :
    ∃! μ : Measure M, ∃ vol : LiouvilleMeasure I Ω, vol.μ = μ := by
  obtain ⟨vol⟩ := nonempty_liouvilleMeasure Ω
  exact ⟨vol.μ, ⟨vol, rfl⟩, fun μ ⟨vol', h⟩ => h ▸ liouvilleMeasure_unique vol' vol⟩

/-- The `L²` product of two sections is the integral of their fibrewise product for a measure with
the density of `Ω` in every chart, and for every such measure. -/
theorem exists_l2Inner_eq_integral {L : M → Type*} [∀ x, NormedAddCommGroup (L x)]
    [∀ x, InnerProductSpace ℂ (L x)] (s t : Π x, L x) :
    (∃ vol : LiouvilleMeasure I Ω, l2Inner Ω s t = ∫ x, ⟪s x, t x⟫_ℂ ∂vol.μ) ∧
      ∀ vol : LiouvilleMeasure I Ω, l2Inner Ω s t = ∫ x, ⟪s x, t x⟫_ℂ ∂vol.μ :=
  (nonempty_liouvilleMeasure Ω).elim fun vol =>
    ⟨⟨vol, l2Inner_eq_integral vol s t⟩, fun vol => l2Inner_eq_integral vol s t⟩

omit [I.Boundaryless] in
/-- A Ricci potential does not depend on the choice of the Liouville measure. -/
theorem isRicciPotential_iff_of_liouvilleMeasure {K : KahlerStructure I Ω}
    (vol vol' : LiouvilleMeasure I Ω) {n : ℕ}
    {ric : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {F : M → ℝ} :
    IsRicciPotential K vol n ric F ↔ IsRicciPotential K vol' n ric F := by
  rw [liouvilleMeasure_subsingleton.elim vol' vol]

end LiouvilleExistence

end FlatConnection.SUnModuli.Sanity

end
