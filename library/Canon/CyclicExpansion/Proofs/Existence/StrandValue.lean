import Canon.CyclicExpansion.Proofs.Existence.PointValue
import Canon.Other.Proofs.Lemmas.Skein.SurfaceAlgebra.Components

/-!
# A strand of a lift inside the annulus about its curve

A lift of a curve system has the value of the lift winding uniformly. Beside fibres on the two
sides of one of the curves that lift is, in the annulus about the curve, a strand between two
meridians: the framing by the velocity of the circle turns into the one across the annulus.

## Main results

* `Canon.CurveSystem.IsLift.mk_eq`: lifts with the same windings are isotopic.
* `Canon.CurveSystem.exists_boxValue_strandStack_eq`: a strand as a link of the thickened torus.
-/

noncomputable section

open Set Filter Function Topology Polynomial
open scoped Manifold ContDiff Real

namespace Canon

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]

/-- A smooth vector along a smooth path of a vector space. -/
theorem contMDiff_tangentVector {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {x v : P → V} (hx : ContDiff ℝ ∞ x)
    (hv : ContDiff ℝ ∞ v) :
    ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, V).tangent ∞
      fun a => (⟨x a, v a⟩ : TangentBundle 𝓘(ℝ, V) V) :=
  (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, V)) (n := ∞)).comp
    (contMDiff_iff_contDiff.2 (hx.prodMk hv) : ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, V × V) ∞ _)

/-- The tangent map of a periodic map is periodic. -/
theorem tangentMap_add_period {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {f : V → M} (hf : MDifferentiable 𝓘(ℝ, V) I f) {c : V} (hc : ∀ x, f (x + c) = f x) (x v : V) :
    tangentMap 𝓘(ℝ, V) I f ⟨x + c, v⟩ = tangentMap 𝓘(ℝ, V) I f ⟨x, v⟩ := by
  refine Bundle.TotalSpace.ext (hc x) (heq_of_eq ?_)
  have ht : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, V) (fun y : V => y + c) x (ContinuousLinearMap.id ℝ V) :=
    ((hasFDerivAt_id x).add_const c).hasMFDerivAt
  have h := ((hf (x + c)).hasMFDerivAt.comp x ht).mfderiv
  rw [show (f ∘ fun y => y + c) = f from funext hc] at h
  exact (DFunLike.congr_fun h v).symm

variable [IsManifold (𝓡 2) ∞ X] [T2Space X] {o : ManifoldOrientation (𝓡 2) X} {A : ℂˣ}

omit [T2Space X] in
/-- An annulus is an annular band. -/
theorem AnnulusBand.isAnnularBand (B : AnnulusBand o) : IsAnnularBand (𝓡 2) B.toFun :=
  ⟨B.smooth, fun x s => B.periodic s x, B.injective, fun q => (B.positive q).bijective⟩

namespace CurveSystem

variable {C : CurveSystem X} {b : Fin C.numCurves → ℤ}

/-- Lifts with the same windings are isotopic. -/
theorem IsLift.mk_eq {L : FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle)} (hL : C.IsLift b L) :
    SkeinModule.mk (o.prod TQFT.circleOrientation) ℂ A L =
      SkeinModule.mk (o.prod TQFT.circleOrientation) ℂ A (C.windLift b) := by
  obtain ⟨h, θ, hθ, hθb, hband⟩ := hL
  have hturn : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun s : ℝ => Circle.exp (2 * π * s) :=
    contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff
  have hfr : ∀ i t, tangentMap 𝓘(ℝ, ℝ) ((𝓡 2).prod (𝓡 1))
      (fun s : ℝ => (C.curve i t, Circle.exp (2 * π * s))) ⟨θ i t, (1 : ℝ)⟩ =
      (equivTangentBundleProd (𝓡 2) X (𝓡 1) Circle).symm
        (⟨C.curve i t, (0 : EuclideanSpace ℝ (Fin 2))⟩, circlePush (θ i t)) := fun i t => by
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    change mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod (𝓡 1)) (fun s : ℝ => (C.curve i t, Circle.exp (2 * π * s)))
      (θ i t) (1 : ℝ) = _
    rw [mfderiv_prodMk mdifferentiableAt_const (hturn.mdifferentiableAt (by simp)), mfderiv_const]
    rfl
  let φ : ℝ → Fin C.numCurves → ℝ → ℝ := fun σ i t => (1 - σ) * (b i * t) + σ * θ i t
  have hφ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => φ p.1 i p.2 := fun i =>
    ((contDiff_const.sub contDiff_fst).mul (contDiff_const.mul contDiff_snd)).add
      (contDiff_fst.mul ((hθ i).comp contDiff_snd))
  have key := SkeinModule.threadEach_eq_of_family (o := o.prod TQFT.circleOrientation) (A := A)
    (K := C.windLift b) (K' := L) (finCongr h.symm) (fun _ => false)
    (Φ := fun i p => (equivTangentBundleProd (𝓡 2) X (𝓡 1) Circle).symm
      (⟨C.curve i p.2, (0 : EuclideanSpace ℝ (Fin 2))⟩, circlePush (φ p.1 i p.2)))
    (fun i => contMDiff_equivTangentBundleProd_symm.comp
      ((((Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 2) : X → Type _)).comp
        (C.curve i).contMDiff_toFun).comp contDiff_snd.contMDiff).prodMk
        (contMDiff_circlePush.comp (hφ i).contMDiff)))
    (fun σ => C.isFramedLinkBand_liftBand
      (fun i => (hφ i).comp (contDiff_const.prodMk contDiff_id)) fun i t => by
      rw [show φ σ i (t + 1) = φ σ i t + b i by simp only [φ, hθb]; ring, circlePush_add_intCast])
    (fun i t => by simp [φ, windBand])
    (fun i t => by
      change _ = L.band (Fin.cast h.symm i) t
      rw [hband, hfr]
      simp [φ])
    (fun _ => Polynomial.X)
  rw [← SkeinModule.threadEach_X L, ← key]
  exact SkeinModule.threadEach_X (C.windLift b)

end CurveSystem

namespace AnnulusBand

variable (B : AnnulusBand o) (β : ℤ)

/-- The middle of the annulus winding `β` times, its framing turning from the vector across the
annulus at time zero to the velocity of the circle at time one. -/
def middleFamily (_ : Fin 1) (z : ℝ × ℝ) : TangentBundle ((𝓡 2).prod (𝓡 1)) (X × Circle) :=
  (equivTangentBundleProd (𝓡 2) X (𝓡 1) Circle).symm
    (tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡 2) B.toFun ⟨(z.2, 0), ((0 : ℝ), z.1 - 1)⟩,
      tangentMap 𝓘(ℝ, ℝ) (𝓡 1) (fun s : ℝ => Circle.exp (2 * π * s)) ⟨β * z.2, z.1⟩)

omit [T2Space X] in
theorem middleFamily_one (j : Fin 1) (t : ℝ) :
    B.middleFamily β j (1, t) = (equivTangentBundleProd (𝓡 2) X (𝓡 1) Circle).symm
      (⟨B.toFun (t, 0), (0 : EuclideanSpace ℝ (Fin 2))⟩, circlePush (β * t)) := by
  change (equivTangentBundleProd (𝓡 2) X (𝓡 1) Circle).symm (_, _) = _
  refine congrArg _ (Prod.ext (Bundle.TotalSpace.ext rfl (heq_of_eq ?_)) rfl)
  change mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) B.toFun (t, 0) ((0 : ℝ), (1 : ℝ) - 1) = _
  rw [sub_self]
  exact map_zero _

omit [T2Space X] in
theorem middleFamily_zero (j : Fin 1) (t : ℝ) :
    B.middleFamily β j (0, t) = (equivTangentBundleProd (𝓡 2) X (𝓡 1) Circle).symm
      (B.acrossVector t 0, ⟨Circle.exp (2 * π * (β * t)), (0 : EuclideanSpace ℝ (Fin 1))⟩) := by
  change (equivTangentBundleProd (𝓡 2) X (𝓡 1) Circle).symm (_, _) = _
  refine congrArg _ (Prod.ext ?_ (Bundle.TotalSpace.ext rfl (heq_of_eq ?_)))
  swap
  · exact map_zero _
  change tangentMap _ _ _ _ = tangentMap _ _ _ _
  rw [zero_sub]

omit [T2Space X] in
theorem isSmoothFamily_middleFamily : FramedLink.IsSmoothFamily (B.middleFamily β) := by
  refine ⟨fun _ => contMDiff_equivTangentBundleProd_symm.comp
    (((B.smooth.contMDiff_tangentMap (by simp)).comp ?_).prodMk
      ((contMDiff_circleTurn.contMDiff_tangentMap (by simp)).comp ?_)),
    fun σ => ⟨fun j => ?_, fun _ t => ?_, fun a a' s t h => ?_, fun _ t => ?_⟩⟩
  · exact contMDiff_tangentVector (contDiff_snd.prodMk contDiff_const)
      (contDiff_const.prodMk (contDiff_fst.sub contDiff_const))
  · exact contMDiff_tangentVector (contDiff_const.mul contDiff_snd) contDiff_fst
  · exact contMDiff_equivTangentBundleProd_symm.comp
      (((B.smooth.contMDiff_tangentMap (by simp)).comp (contMDiff_tangentVector
        (x := fun t : ℝ => (t, (0 : ℝ))) (v := fun _ => ((0 : ℝ), σ - 1))
        (contDiff_id.prodMk contDiff_const) contDiff_const)).prodMk
      ((contMDiff_circleTurn.contMDiff_tangentMap (by simp)).comp (contMDiff_tangentVector
        (x := fun t : ℝ => (β : ℝ) * t) (v := fun _ => σ)
        (contDiff_const.mul contDiff_id) contDiff_const)))
  · change (equivTangentBundleProd (𝓡 2) X (𝓡 1) Circle).symm _ = _
    rw [show ((t + 1, (0 : ℝ)) : ℝ × ℝ) = (t, 0) + (1, 0) by simp,
      tangentMap_add_period (B.smooth.mdifferentiable (by simp))
        (c := ((1, 0) : ℝ × ℝ)) fun x => by
          rw [show x + ((1, 0) : ℝ × ℝ) = (x.1 + 1, x.2) from Prod.ext rfl (add_zero _)]
          exact B.periodic x.2 x.1,
      mul_add, mul_one, tangentMap_add_period (contMDiff_circleTurn.mdifferentiable (by simp))
        (c := (β : ℝ)) fun x => Circle.exp_eq_exp.2
          ⟨β, show 2 * π * (x + β) = 2 * π * x + β * (2 * π) by ring⟩]
    rfl
  · exact ⟨Subsingleton.elim _ _, (B.injective _ _ (congrArg Prod.fst h :)).2⟩
  · have hl : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun w : ℝ => ((w, 0) : ℝ × ℝ)) t
        ((ContinuousLinearMap.id ℝ ℝ).prod 0) :=
      ((hasFDerivAt_id t).prodMk (hasFDerivAt_const _ _)).hasMFDerivAt
    have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞
        fun w : ℝ => Circle.exp (2 * π * (β * w)) :=
      contMDiff_circleTurn.comp (contDiff_const.mul contDiff_id).contMDiff
    have hv : curveVelocity ((𝓡 2).prod (𝓡 1)) 
        (fun w => (B.toFun (w, 0), Circle.exp (2 * π * (β * w)))) t =
        ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) B.toFun (t, 0) ((1 : ℝ), (0 : ℝ)),
          mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun w => Circle.exp (2 * π * (β * w))) t (1 : ℝ)) :
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :=
      DFunLike.congr_fun ((((B.smooth.mdifferentiableAt (by simp)).hasMFDerivAt.comp t
        hl).prodMk (hc.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv) 1
    let D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) B.toFun (t, 0)
    let T : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := mfderiv 𝓘(ℝ, ℝ) (𝓡 1)
        (fun s : ℝ => Circle.exp (2 * π * s)) (β * t)
    change LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
      ![curveVelocity ((𝓡 2).prod (𝓡 1)) 
        (fun w => (B.toFun (w, 0), Circle.exp (2 * π * (β * w)))) t,
        (D ((0 : ℝ), σ - 1), T σ)]
    rw [hv, LinearIndependent.pair_iff]
    intro x y hxy
    have h1 : D (x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), σ - 1)) = 0 :=
      ((map_add D _ _).trans (congrArg₂ (· + ·) (map_smul D _ _) (map_smul D _ _))).trans
        (congrArg Prod.fst hxy)
    have h2 := (B.positive (t, 0)).bijective.1 (h1.trans (map_zero D).symm)
    have hx : x = 0 := by simpa using congrArg Prod.fst h2
    have hy : y * (σ - 1) = 0 := by simpa using congrArg Prod.snd h2
    subst hx
    have h3 : (y * σ) • T 1 = 0 := by
      rw [mul_smul, ← map_smul T σ (1 : ℝ), smul_eq_mul, mul_one]
      simpa using congrArg Prod.snd hxy
    have h4 : T 1 ≠ 0 := circlePush_snd_ne_zero (β * t)
    rw [smul_eq_zero, or_iff_left h4] at h3
    exact ⟨rfl, by linear_combination h3 - hy⟩

omit [T2Space X] in
/-- The strand between its two meridians, in the surface times the circle. -/
theorem strandMap_band (t : ℝ) :
    let M := (strandStack β).map B.contMDiff_box B.box_injective
      B.isOrientationPreserving_box.injective_mfderiv
    M.band (0 : Fin 3) t = FibreMarks.fibreBand (B.acrossVector 0 (-(1 / 4))) t ∧
      M.band (1 : Fin 3) t = B.middleFamily β 0 (0, t) ∧
      M.band (2 : Fin 3) t = FibreMarks.fibreBand (B.acrossVector 0 (1 / 4)) t := by
  have e0 : Skein.Torus.curve 1 0 1 isCoprime_one_right t =
      Skein.Torus.angleMap 1 (0, 2 * π * t) := by
    simp [Skein.Torus.curve, Skein.Torus.line, Skein.Torus.angleMap]
  have e1 : Skein.Torus.curve 1 1 β isCoprime_one_left t =
      Skein.Torus.angleMap 1 (2 * π * t, 2 * π * (β * t)) := by
    simp [Skein.Torus.curve, Skein.Torus.line, Skein.Torus.angleMap, mul_assoc]
  have k0 : ∀ h : openUnitInterval, tangentMap (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ))
      ((𝓡 2).prod (𝓡 1)) B.box
      ((Skein.Torus.curve 1 0 1 isCoprime_one_right).verticalBand h 1 t) =
        FibreMarks.fibreBand (B.acrossVector 0 (1 / 2 - h)) t := fun h => by
    rw [SimpleClosedCurve.verticalBand, e0, B.tangentMap_box_vertical, zero_div]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · refine (k0 (strandHeights 0)).trans ?_
    rw [show (1 / 2 - (strandHeights 0 : ℝ)) = -(1 / 4) by norm_num [strandHeights]]
  · change tangentMap _ _ B.box ((Skein.Torus.curve 1 1 β isCoprime_one_left).verticalBand
      (strandHeights 1) 1 t) = _
    rw [SimpleClosedCurve.verticalBand, e1, B.tangentMap_box_vertical, middleFamily_zero,
      mul_div_cancel_left₀ t (by positivity : 2 * π ≠ 0),
      show (1 / 2 - (strandHeights 1 : ℝ)) = 0 by norm_num [strandHeights, middleHeight]]
    rfl
  · refine (k0 (strandHeights 2)).trans ?_
    rw [show (1 / 2 - (strandHeights 2 : ℝ)) = 1 / 4 by
      simp only [strandHeights, Matrix.cons_val]; norm_num]

end AnnulusBand

omit [T2Space X] in
/-- The values along a union of a function of the base. -/
theorem FramedLink.apply_curve_union {L K : FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle)}
    (hd : Disjoint L.image K.image) {α : Type*} {f : X → α} {u : Fin L.numComponents → α}
    {v : Fin K.numComponents → α} (hL : ∀ a t, f (L.curve a t).1 = u a)
    (hK : ∀ a t, f (K.curve a t).1 = v a) (a : Fin (L.union K hd).numComponents) (t : ℝ) :
    f ((L.union K hd).curve a t).1 = (Fin.append u v : Fin (L.numComponents + K.numComponents) → α)
      a := by
  change f (Fin.append L.band K.band a t).proj.1 = _
  induction a using Fin.addCases with
  | left a => rw [Fin.append_left, Fin.append_left]; exact hL a t
  | right a => rw [Fin.append_right, Fin.append_right]; exact hK a t

namespace CurveSystem

variable {C : CurveSystem X} {b : Fin C.numCurves → ℤ}

variable {Ψ : SkeinModule (o.prod TQFT.circleOrientation) ℂ A →ₗ[ℂ] ℂ}

/-- Beside fibres on its two sides a winding lift is, near one of its curves, a strand of the
thickened torus over an annulus about the curve. -/
theorem exists_boxValue_strandStack_eq [DecidableEq X] (B : AnnulusBand o)
    {i : Fin C.numCurves} (hcur : ∀ t, B.toFun (t, 0) = C.curve i t)
    (hB : ∀ j, j ≠ i → Disjoint B.core (C.curve j).range) {S : Finset X}
    (hS : Disjoint B.core ↑S) (b : Fin C.numCurves → ℤ) (c : X → ℂ[X]) :
    ∃ (K : FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle))
      (hK : Disjoint K.image (B.core ×ˢ univ)) (R : Fin K.numComponents → ℂ[X]),
      ∀ β : ℤ, pointsValue Ψ C (update b i β)
          (insert (B.toFun (0, -(1 / 4))) (insert (B.toFun (0, 1 / 4)) S)) c =
        B.boxValue Ψ K hK R (strandStack β)
          (![c (B.toFun (0, -(1 / 4))), Polynomial.X, c (B.toFun (0, 1 / 4))] :
            Fin 3 → ℂ[X]) := by
  classical
  have hqu : ∀ {u : ℝ}, |u| = 1 / 4 → B.toFun (0, u) ∉ C.support ∧ B.toFun (0, u) ∉ S := by
    intro u hu
    have hm : u ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
      constructor <;> nlinarith [abs_le.1 hu.le]
    refine ⟨fun h => ?_, fun h => hS.notMem_of_mem_left (B.apply_mem_core 0 hm) h⟩
    obtain ⟨j, t, ht⟩ := mem_iUnion.1 h
    rcases eq_or_ne j i with rfl | hj
    · have := (B.injective _ _ ((hcur t).trans ht)).1
      simp only at this
      rw [← this, abs_zero] at hu
      norm_num at hu
    · exact (hB j hj).notMem_of_mem_left (B.apply_mem_core 0 hm) ⟨t, ht⟩
  set p := B.toFun (0, -(1 / 4))
  set q := B.toFun (0, 1 / 4)
  have hp := hqu (u := -(1 / 4)) (by norm_num)
  have hq := hqu (u := 1 / 4) (by norm_num)
  have hpq : p ≠ q := fun h => by
    have := (B.injective _ _ h).1
    norm_num at this
  set m := fibreMarksOf C.support S
  let u : Fin 2 → ℝ := ![-(1 / 4), 1 / 4]
  let fr : Fin 2 → TangentBundle (𝓡 2) X := fun j => B.acrossVector 0 (u j)
  have hfr : ∀ j, (fr j).proj ∉ C.support ∧ (fr j).proj ∉ S := fun j => by
    refine hqu ?_
    fin_cases j <;> norm_num [u]
  let m' : FibreMarks C.support := m.append fr
    (fun a a' h => by
      fin_cases a <;> fin_cases a' <;>
        first
          | rfl
          | exact absurd h hpq
          | exact absurd h hpq.symm)
    (fun j => (hfr j).1) (fun j => B.acrossVector_ne_zero _ _)
    fun a j h => (hfr j).2 (show (fr j).proj ∈ S from h ▸ proj_fibreMarksOf_mem a)
  let emb : Fin (Fintype.card {j // j ≠ i}) ↪ Fin C.numCurves :=
    (Fintype.equivFin {j // j ≠ i}).symm.toEmbedding.trans (Embedding.subtype _)
  let K₀ : FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle) := (C.windLift b).sublink emb
  have hK₀ : ∀ x ∈ K₀.image, x.1 ∈ C.support ∧ ∃ j, j ≠ i ∧ x.1 ∈ (C.curve j).range := by
    intro x hx
    obtain ⟨a, t, rfl⟩ := FramedLink.mem_image.1 hx
    exact ⟨mem_iUnion.2 ⟨emb a, t, rfl⟩, emb a,
      ((Fintype.equivFin {j // j ≠ i}).symm a).2, t, rfl⟩
  have hd : ∀ m : FibreMarks C.support, Disjoint K₀.image m.link.image := fun m =>
    Set.disjoint_left.2 fun x hx hx' => by
      obtain ⟨j, hj⟩ := m.fst_mem_of_mem_image hx'
      exact m.notMem j (hj ▸ (hK₀ x hx).1)
  set f := C.liftColour c
  let K := K₀.union m.link (hd m)
  have hK : Disjoint K.image (B.core ×ˢ univ) := by
    rw [FramedLink.image_union]
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    rcases hx with hx | hx
    · obtain ⟨-, j, hj, hxj⟩ := hK₀ x hx
      exact (hB j hj).notMem_of_mem_left hx'.1 hxj
    · obtain ⟨j, hj⟩ := m.fst_mem_of_mem_image hx
      exact hS.notMem_of_mem_left hx'.1 (hj ▸ proj_fibreMarksOf_mem j)
  refine ⟨K, hK, fun a => f (K.curve a 0).1, fun β => ?_⟩
  have hmid := B.isSmoothFamily_middleFamily β
  have hmemi : ∀ σ x, x ∈ (hmid.member σ).image → x.1 ∈ (C.curve i).range := fun σ x hx => by
    obtain ⟨a, t, rfl⟩ := FramedLink.mem_image.1 hx
    exact ⟨t, (hcur t).symm⟩
  let rest := K₀.union m'.link (hd m')
  have hrest : ∀ σ, Disjoint (hmid.member σ).image rest.image := fun σ => by
    rw [FramedLink.image_union]
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    rcases hx' with hx' | hx'
    · obtain ⟨-, j, hj, hxj⟩ := hK₀ x hx'
      exact Set.disjoint_left.1 (C.disjoint hj.symm) (hmemi σ x hx) hxj
    · obtain ⟨j, hj⟩ := m'.fst_mem_of_mem_image hx'
      exact m'.notMem j (hj ▸ mem_iUnion.2 ⟨i, hmemi σ x hx⟩)
  let L := fun σ => (hmid.member σ).union rest (hrest σ)
  have hmidC : ∀ σ (a : Fin 1) t, f ((hmid.member σ).curve a t).1 = Polynomial.X := fun σ a t =>
    liftColour_of_mem c (mem_iUnion.2 ⟨i, t, (hcur t).symm⟩)
  have hcol₀ : ∀ a t, f (K₀.curve a t).1 = Polynomial.X := fun a t =>
    liftColour_of_mem c (mem_iUnion.2 ⟨emb a, t, rfl⟩)
  have hrestC : ∀ a t, f (rest.curve a t).1 = (Fin.append (fun _ => Polynomial.X)
      (fun a => f (m'.frame a).proj) : Fin (K₀.numComponents + m'.num) → ℂ[X]) a :=
    FramedLink.apply_curve_union _ hcol₀ fun a t => rfl
  have hL : ∀ σ a t, f ((L σ).curve a t).1 = (Fin.append (fun _ : Fin 1 => Polynomial.X)
      (Fin.append (fun _ => Polynomial.X) fun a => f (m'.frame a).proj) :
        Fin (1 + (K₀.numComponents + m'.num)) → ℂ[X]) a := fun σ =>
    FramedLink.apply_curve_union _ (hmidC σ) hrestC
  have hconst : ∀ a t, f ((L 0).curve a t).1 = f ((L 0).curve a 0).1 := fun a t =>
    (hL 0 a t).trans (hL 0 a 0).symm
  have hmove : projValue Ψ (L 0) f = projValue Ψ (L 1) f := by
    have hfam := hmid.append (FramedLink.isSmoothFamily_const rest) hrest
    have hP : (fun a => f ((L 0).curve a 0).1) = fun a => f ((L 1).curve a 0).1 :=
      funext fun a => (hL 0 a 0).trans (hL 1 a 0).symm
    have hth : ∀ P : Fin (1 + rest.numComponents) → ℂ[X],
        SkeinModule.threadEach (o.prod TQFT.circleOrientation) A (L 0) P =
          SkeinModule.threadEach (o.prod TQFT.circleOrientation) A (L 1) P := fun P => by
      refine SkeinModule.threadEach_eq_of_family (K := L 0) (K' := L 1)
        (Equiv.refl (Fin (1 + rest.numComponents))) (fun _ => false) hfam.1 hfam.2 (fun a t => ?_)
        (fun a t => ?_) P
      · change Fin.append (B.middleFamily β) (fun i p => rest.band i p.2) a (0, t) =
          Fin.append (hmid.member 0).band rest.band a t
        induction a using Fin.addCases with
        | left a => erw [Fin.append_left, Fin.append_left]; rfl
        | right a => erw [Fin.append_right, Fin.append_right]
      · change Fin.append (B.middleFamily β) (fun i p => rest.band i p.2) a (1, t) =
          Fin.append (hmid.member 1).band rest.band a t
        induction a using Fin.addCases with
        | left a => erw [Fin.append_left, Fin.append_left]; rfl
        | right a => erw [Fin.append_right, Fin.append_right]
    exact (congrArg Ψ (congrArg (SkeinModule.threadEach _ A (L 0)) hP)).trans
      (congrArg Ψ (hth _))
  have hpts : range (fun j => (m'.frame j).proj) = ↑(insert p (insert q S)) \ C.support := by
    refine (m.range_proj_append fr _ _ _ _).trans ?_
    rw [range_proj_fibreMarksOf]
    ext x
    simp only [Finset.coe_insert, mem_union, Set.mem_sdiff, Set.mem_insert_iff, mem_range,
      Fin.exists_fin_two]
    constructor
    · rintro (⟨h1, h2⟩ | rfl | rfl)
      exacts [⟨.inr (.inr h1), h2⟩, ⟨.inl rfl, hp.1⟩, ⟨.inr (.inl rfl), hq.1⟩]
    · rintro ⟨rfl | rfl | h, h2⟩
      exacts [.inr (.inl rfl), .inr (.inr rfl), .inl ⟨h, h2⟩]
  rw [← markedValue_eq_pointsValue hpts c, ← projValue_eq_markedValue (L := L 1) m' ?_ c,
    ← hmove]
  swap
  · rw [markedLink, FramedLink.support_union, FramedLink.support_union, FramedLink.support_union,
      ← union_assoc]
    refine congrArg (· ∪ _) ?_
    simp only [FramedLink.support]
    ext v
    simp only [mem_union, mem_iUnion, mem_range]
    have hΦ : ∀ t, B.middleFamily β 0 (1, t) = C.windBand (update b i β) i t := fun t => by
      rw [B.middleFamily_one, windBand, update_self, hcur]
    have hK₀b : ∀ a t, K₀.band a t = C.windBand (update b i β) (emb a) t := fun a t => by
      change C.windBand b (emb a) t = _
      have hne : emb a ≠ i := ((Fintype.equivFin {j // j ≠ i}).symm a).2
      rw [windBand, windBand, update_of_ne hne]
    constructor
    · rintro (⟨a, t, rfl⟩ | ⟨a, t, rfl⟩)
      · obtain rfl : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        exact ⟨i, t, (hΦ t).symm⟩
      · exact ⟨emb a, t, (hK₀b a t).symm⟩
    · rintro ⟨j, t, rfl⟩
      rcases eq_or_ne j i with rfl | hj
      · exact .inl ⟨(0 : Fin 1), t, hΦ t⟩
      · exact .inr ⟨Fintype.equivFin {j // j ≠ i} ⟨j, hj⟩, t,
          (hK₀b _ t).trans (by simp [emb])⟩
  set M := (strandStack β).map B.contMDiff_box B.box_injective
    B.isOrientationPreserving_box.injective_mfderiv
  have hM := B.strandMap_band β
  have hMK : (M.union K ((strandStack β).disjoint_image_map _ _ _
      (hK.mono_right B.range_box_subset))).support = (L 0).support := by
    rw [FramedLink.support_union, FramedLink.support_union, FramedLink.support_union,
      FramedLink.support_union, m.support_link_eq, m'.support_link_eq,
      show range m'.frame = range m.frame ∪ range fr from range_finAppend _ _, biUnion_union]
    have h1 : M.support =
        (hmid.member 0).support ∪ ⋃ v ∈ range fr, range (FibreMarks.fibreBand v) := by
      simp only [FramedLink.support, biUnion_range]
      ext v
      simp only [mem_union, mem_iUnion, mem_range]
      constructor
      · rintro ⟨a, t, rfl⟩
        change Fin 3 at a
        fin_cases a
        exacts [.inr ⟨0, t, (hM t).1.symm⟩, .inl ⟨(0 : Fin 1), t, (hM t).2.1.symm⟩,
          .inr ⟨1, t, (hM t).2.2.symm⟩]
      · rintro (⟨a, t, rfl⟩ | ⟨a, t, rfl⟩)
        · obtain rfl : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
          exact ⟨(1 : Fin 3), t, (hM t).2.1⟩
        · fin_cases a
          exacts [⟨(0 : Fin 3), t, (hM t).1⟩, ⟨(2 : Fin 3), t, (hM t).2.2⟩]
    rw [h1]
    ac_rfl
  rw [← projValue_eq_of_support_eq hMK hconst]
  refine congrArg Ψ (congrArg _ (funext fun a => ?_))
  refine FramedLink.apply_curve_union _ (fun a t => ?_) (fun a t => ?_) a 0
  · change f (M.band a t).proj.1 = _
    change Fin 3 at a
    fin_cases a
    · exact (congrArg (fun v => f v.proj.1) (hM t).1).trans (liftColour_of_notMem c hp.1)
    · exact (congrArg (fun v => f v.proj.1) (hM t).2.1).trans (hmidC 0 0 t)
    · exact (congrArg (fun v => f v.proj.1) (hM t).2.2).trans (liftColour_of_notMem c hq.1)
  · have hKC := FramedLink.apply_curve_union (hd m) hcol₀
      (v := fun a => f (m.frame a).proj) (fun a t => rfl)
    exact (hKC a t).trans (hKC a 0).symm

end CurveSystem

end Canon

end
