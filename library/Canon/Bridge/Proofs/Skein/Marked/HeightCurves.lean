/-
Framed curves and good bands under changes of height, and stacked.
-/
import Canon.Bridge.Proofs.Skein.Marked.Parts
import Canon.Other.Proofs.Skein.Stated.Stack
import Canon.Lemmas.Skein.MarkedLinkStack
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Changes of height of framed curves

A change of height `(x, h) ↦ (x, k h)` with `k' > 0` keeps systems of framed curves, good bands,
their normals and their axes, and two systems moved to disjoint sets of heights make one.

## Main definitions and results

* `Skein.MarkedBridge.heightPoint`, `Skein.MarkedBridge.contMDiffOn_heightPoint`.
* `Skein.MarkedBridge.MarkedCurves.stacked`, with
  `Skein.MarkedBridge.MarkedCurves.isStep_stacked` for families of changes of height.
* `Skein.MarkedBridge.IsGoodParam.stack`, `Skein.MarkedBridge.IsAxis.stack`.
-/

noncomputable section

open Set Function Canon Canon.Skein
open scoped Manifold ContDiff

namespace Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The change of height `k` on framed points. -/
def heightPoint (k : ℝ → ℝ) (p : FramedPoint F) : FramedPoint F :=
  ⟨(p.proj.1, k p.proj.2), (p.vector.1, deriv k p.proj.2 * p.vector.2)⟩

/-- The linear map of a change of height whose derivative is `s`. -/
def heightLin (s : ℝ) : Vec3 →ₗ[ℝ] Vec3 :=
  LinearMap.prod (LinearMap.fst ℝ _ _) (s • LinearMap.snd ℝ _ _)

theorem ker_heightLin {s : ℝ} (hs : s ≠ 0) : LinearMap.ker (heightLin s) = ⊥ :=
  LinearMap.ker_eq_bot.2 fun v w hvw => by
    have h' : ((v.1, s * v.2) : Vec3) = (w.1, s * w.2) := hvw
    simp only [Prod.mk.injEq, mul_eq_mul_left_iff, hs, or_false] at h'
    exact Prod.ext h'.1 h'.2

theorem linearIndependent_heightLin_pair {s : ℝ} (hs : s ≠ 0) {v w : Vec3}
    (h : LinearIndependent ℝ ![v, w]) :
    LinearIndependent ℝ ![heightLin s v, heightLin s w] := by
  rw [show ![heightLin s v, heightLin s w] = heightLin s ∘ ![v, w] by
    funext i; fin_cases i <;> rfl]
  exact h.map' _ (ker_heightLin hs)

theorem linearIndependent_heightLin_triple {s : ℝ} (hs : s ≠ 0) {u v w : Vec3}
    (h : LinearIndependent ℝ ![u, v, w]) :
    LinearIndependent ℝ ![heightLin s u, heightLin s v, heightLin s w] := by
  rw [show ![heightLin s u, heightLin s v, heightLin s w] = heightLin s ∘ ![u, v, w] by
    funext i; fin_cases i <;> rfl]
  exact h.map' _ (ker_heightLin hs)

theorem hasMFDerivAt_heightFun {k : ℝ → ℝ} {y : F × ℝ} (hk : DifferentiableAt ℝ k y.2) :
    HasMFDerivAt thickeningModel thickeningModel (Prod.map (id : F → F) k) y
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).prod
        (deriv k y.2 • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)) := by
  have h : HasFDerivAt k (deriv k y.2 • ContinuousLinearMap.id ℝ ℝ) y.2 :=
    hk.hasDerivAt.hasFDerivAt.congr_fderiv (by ext; simp)
  exact (hasMFDerivAt_fst y).prodMk (HasMFDerivAt.comp y h.hasMFDerivAt (hasMFDerivAt_snd y))

theorem arcVelocity_heightFun {k : ℝ → ℝ} (hk : Differentiable ℝ k) {γ : ℝ → F × ℝ} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hγ : MDifferentiableWithinAt 𝓘(ℝ) thickeningModel γ (Icc 0 1) t) :
    arcVelocity (fun u => Prod.map id k (γ u)) t =
      heightLin (deriv k (γ t).2) (arcVelocity γ t) := by
  have h := ((hasMFDerivAt_heightFun (hk (γ t).2)).comp_hasMFDerivWithinAt t
    hγ.hasMFDerivWithinAt).mfderivWithin
    (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
  simp only [arcVelocity]
  rw [show (fun u => Prod.map id k (γ u)) = Prod.map id k ∘ γ from rfl, h]
  rfl

theorem curveVelocity_heightFun {k : ℝ → ℝ} (hk : Differentiable ℝ k) {γ : ℝ → F × ℝ} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) thickeningModel γ t) :
    (curveVelocity thickeningModel (fun u => Prod.map id k (γ u)) t : Vec3) =
      heightLin (deriv k (γ t).2) (curveVelocity thickeningModel γ t) := by
  have h := ((hasMFDerivAt_heightFun (hk (γ t).2)).comp t hγ.hasMFDerivAt).mfderiv
  simp only [curveVelocity]
  rw [show (fun u => Prod.map id k (γ u)) = Prod.map id k ∘ γ from rfl, h]
  rfl

theorem mfderiv_heightFun_comp {k : ℝ → ℝ} (hk : Differentiable ℝ k) {g : ℝ × ℝ → F × ℝ}
    {p : ℝ × ℝ} (hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) thickeningModel g p) (v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (Prod.map id k ∘ g) p v : Vec3) =
      heightLin (deriv k (g p).2) (mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel g p v) := by
  rw [((hasMFDerivAt_heightFun (hk (g p).2)).comp p hg.hasMFDerivAt).mfderiv]
  rfl

theorem mfderivWithin_heightFun_comp {k : ℝ → ℝ} (hk : Differentiable ℝ k) {g : ℝ × ℝ → F × ℝ}
    {p : ℝ × ℝ} (hp : p ∈ bandRect)
    (hg : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) thickeningModel g bandRect p) (v : ℝ × ℝ) :
    (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (Prod.map id k ∘ g) bandRect p v : Vec3) =
      heightLin (deriv k (g p).2)
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel g bandRect p v) := by
  rw [((hasMFDerivAt_heightFun (hk (g p).2)).comp_hasMFDerivWithinAt p
    hg.hasMFDerivWithinAt).mfderivWithin (TangleStack.uniqueMDiffOn_bandRect p hp)]
  rfl

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- A smooth family of changes of height applied to smoothly varying framed points. -/
theorem contMDiffOn_heightPoint {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Φ : P → FramedPoint F} {s : Set P} (hΦ : ContMDiffOn 𝓘(ℝ, P) thickeningModel.tangent ∞ Φ s)
    {K : ℝ → ℝ → ℝ} (hK : ContDiff ℝ ∞ fun z : ℝ × ℝ => K z.1 z.2) {τ : P → ℝ}
    (hτ : ContDiffOn ℝ ∞ τ s) :
    ContMDiffOn 𝓘(ℝ, P) thickeningModel.tangent ∞ (fun x => heightPoint (K (τ x)) (Φ x)) s := by
  set D : ℝ × ℝ → ℝ := fun z => fderiv ℝ (fun z : ℝ × ℝ => K z.1 z.2) z (0, 1) with hD
  have hDs : ContDiff ℝ ∞ D :=
    ((hK.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
  have hder : ∀ u h, deriv (K u) h = D (u, h) := fun u h => by
    have h1 : HasDerivAt (fun w : ℝ => ((u, w) : ℝ × ℝ)) (0, 1) h :=
      (hasDerivAt_const h u).prodMk (hasDerivAt_id h)
    exact ((hK.differentiable (by simp) (u, h)).hasFDerivAt.comp_hasDerivAt h h1).deriv
  have hh : ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ) ∞ (fun x => (Φ x).proj.2) s :=
    contMDiff_snd.comp_contMDiffOn ((Bundle.contMDiff_proj (IB := thickeningModel)
      (TangentSpace thickeningModel : F × ℝ → Type _)).comp_contMDiffOn hΦ)
  have hz : ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, ℝ × ℝ) ∞ (fun x => (τ x, (Φ x).proj.2)) s :=
    hτ.contMDiffOn.prodMk_space hh
  have ha : ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ) ∞ (fun x => D (τ x, (Φ x).proj.2)) s :=
    hDs.contMDiff.comp_contMDiffOn hz
  have hb : ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ) ∞
      (fun x => K (τ x) (Φ x).proj.2 - D (τ x, (Φ x).proj.2) * (Φ x).proj.2) s :=
    (hK.contMDiff.comp_contMDiffOn hz).sub (ha.smul hh)
  refine (contMDiffOn_heightMap hΦ ha hb).congr fun x _ => ?_
  refine framedPoint_ext (Prod.ext rfl ?_) (Prod.ext rfl ?_)
  · show K (τ x) (Φ x).proj.2 = D (τ x, (Φ x).proj.2) * (Φ x).proj.2 +
      (K (τ x) (Φ x).proj.2 - D (τ x, (Φ x).proj.2) * (Φ x).proj.2)
    ring
  · show deriv (K (τ x)) (Φ x).proj.2 * (Φ x).vector.2 = D (τ x, (Φ x).proj.2) * (Φ x).vector.2
    rw [hder]

variable {B : Set F} {n m n' m' : ℕ}

/-- **A change of height keeps systems of framed curves.** -/
theorem IsMarkedCurves.height {loop : Fin n → ℝ → FramedPoint F}
    {arc : Fin m → ℝ → FramedPoint F} (h : IsMarkedCurves B loop arc) {k : ℝ → ℝ}
    (hk : ContDiff ℝ ∞ k) (hd : ∀ t, 0 < deriv k t) :
    IsMarkedCurves B (fun i t => heightPoint k (loop i t))
      fun i t => heightPoint k (arc i t) := by
  have hkd : Differentiable ℝ k := hk.differentiable (by simp)
  have hK : ContDiff ℝ ∞ fun z : ℝ × ℝ => k z.2 := hk.comp contDiff_snd
  have inj : Injective (Prod.map (id : F → F) k) :=
    injective_id.prodMap (strictMono_of_deriv_pos hd).injective
  have hvel : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, arcVelocity (fun u => (heightPoint k (arc i u)).proj) t =
      heightLin (deriv k (arc i t).proj.2) (arcVelocity (fun u => (arc i u).proj) t) :=
    fun i t ht => arcVelocity_heightFun hkd ht
      (((Bundle.contMDiff_proj (IB := thickeningModel)
        (TangentSpace thickeningModel : F × ℝ → Type _)).comp_contMDiffOn
          (h.smooth i)) t ht |>.mdifferentiableWithinAt (by simp))
  have hend : ∀ b, endTime b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endTime]
  refine ⟨⟨fun i => ?_, fun i t => ?_, fun i j s t e => ?_, fun i t => ?_⟩, fun i => ?_,
    fun i j s hs t ht e => h.injective i j s hs t ht (inj e),
    fun i j s t ht e => h.disjoint i j s t ht (inj e), h.loop_interior, h.arc_interior,
    h.end_boundary, h.end_mem, fun i b => ?_, fun i t ht => ?_, fun i b => ?_⟩
  · rw [← contMDiffOn_univ]
    exact contMDiffOn_heightPoint (K := fun _ => k) (h.loops.smooth i).contMDiffOn hK
      contDiffOn_const (τ := fun _ => 0)
  · exact congrArg (heightPoint k) (h.loops.periodic i t)
  · exact h.loops.injective i j s t (inj e)
  · have e := curveVelocity_heightFun hkd (γ := fun u => (loop i u).proj) (t := t)
      ((((Bundle.contMDiff_proj (IB := thickeningModel)
        (TangentSpace thickeningModel : F × ℝ → Type _)).comp (h.loops.smooth i)) t)
          |>.mdifferentiableAt (by simp))
    show LinearIndependent ℝ ![(curveVelocity thickeningModel
      (fun u => Prod.map id k (loop i u).proj) t : Vec3),
      heightLin (deriv k (loop i t).proj.2) (loop i t).vector]
    rw [e]
    exact linearIndependent_heightLin_pair (hd _).ne' (h.loops.independent i t)
  · exact contMDiffOn_heightPoint (K := fun _ => k) (h.smooth i) hK contDiffOn_const
      (τ := fun _ => 0)
  · rw [hvel i _ (hend b)]
    exact h.transverse i b
  · rw [hvel i t ht]
    exact linearIndependent_heightLin_pair (hd _).ne' (h.independent i t ht)
  · obtain ⟨c, hc, e⟩ := h.vertical i b
    refine ⟨_, mul_pos (hd (arc i (endTime b)).proj.2) hc, ?_⟩
    show ((arc i (endTime b)).vector.1, deriv k (arc i (endTime b)).proj.2 *
      (arc i (endTime b)).vector.2) = _
    rw [e]

/-- Two systems of framed curves without a common point make one. -/
theorem IsMarkedCurves.append {loop : Fin n → ℝ → FramedPoint F}
    {arc : Fin m → ℝ → FramedPoint F} {loop' : Fin n' → ℝ → FramedPoint F}
    {arc' : Fin m' → ℝ → FramedPoint F} (h : IsMarkedCurves B loop arc)
    (h' : IsMarkedCurves B loop' arc')
    (hll : ∀ i j s t, (loop i s).proj ≠ (loop' j t).proj)
    (hla : ∀ i j s, ∀ t ∈ Icc (0 : ℝ) 1, (loop i s).proj ≠ (arc' j t).proj)
    (hal : ∀ i j s, ∀ t ∈ Icc (0 : ℝ) 1, (loop' i s).proj ≠ (arc j t).proj)
    (haa : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (arc i s).proj ≠ (arc' j t).proj) :
    IsMarkedCurves B (Fin.append loop loop') (Fin.append arc arc') := by
  refine ⟨h.loops.append h'.loops hll, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left
  · intro i j s hs t ht e
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right] at e
    · obtain ⟨rfl, rfl⟩ := h.injective _ _ s hs t ht e
      exact ⟨rfl, rfl⟩
    · exact absurd e (haa _ _ s hs t ht)
    · exact absurd e.symm (haa _ _ t ht s hs)
    · obtain ⟨rfl, rfl⟩ := h'.injective _ _ s hs t ht e
      exact ⟨rfl, rfl⟩
  · intro i j s t ht e
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right] at e
    · exact h.disjoint _ _ s t ht e
    · exact hla _ _ s t ht e
    · exact hal _ _ s t ht e
    · exact h'.disjoint _ _ s t ht e
  all_goals
    refine Fin.addCases (fun i => ?_) (fun i => ?_) <;>
      simp only [Fin.append_left, Fin.append_right]
  exacts [h.loop_interior i, h'.loop_interior i, h.arc_interior i, h'.arc_interior i,
    h.end_boundary i, h'.end_boundary i, h.end_mem i, h'.end_mem i, h.transverse i,
    h'.transverse i, h.independent i, h'.independent i, h.vertical i, h'.vertical i,
    h.smooth i, h'.smooth i]

namespace MarkedCurves

/-- Two systems of framed curves moved to disjoint sets of heights make one. -/
@[reducible] def stacked (T U : MarkedCurves F B) {k l : ℝ → ℝ} (hk : ContDiff ℝ ∞ k)
    (hk' : ∀ t, 0 < deriv k t) (hl : ContDiff ℝ ∞ l) (hl' : ∀ t, 0 < deriv l t)
    (hkl : ∀ s t, k s ≠ l t) : MarkedCurves F B where
  numLoops := T.numLoops + U.numLoops
  numArcs := T.numArcs + U.numArcs
  loop := Fin.append (fun i t => heightPoint k (T.loop i t)) fun i t => heightPoint l (U.loop i t)
  arc := Fin.append (fun i t => heightPoint k (T.arc i t)) fun i t => heightPoint l (U.arc i t)
  isMarkedCurves := (T.isMarkedCurves.height hk hk').append (U.isMarkedCurves.height hl hl')
    (fun _ _ _ _ e => hkl _ _ (congrArg Prod.snd e))
    (fun _ _ _ _ _ e => hkl _ _ (congrArg Prod.snd e))
    (fun _ _ _ _ _ e => hkl _ _ (congrArg Prod.snd e).symm)
    fun _ _ _ _ _ _ e => hkl _ _ (congrArg Prod.snd e)

/-- **Families of changes of height move stacked curves.** -/
theorem isStep_stacked (T U : MarkedCurves F B) {K L : ℝ → ℝ → ℝ}
    (hK : ContDiff ℝ ∞ fun z : ℝ × ℝ => K z.1 z.2) (hK' : ∀ u t, 0 < deriv (K u) t)
    (hL : ContDiff ℝ ∞ fun z : ℝ × ℝ => L z.1 z.2) (hL' : ∀ u t, 0 < deriv (L u) t)
    (hKL : ∀ u s t, K u s ≠ L u t) :
    (T.stacked U (hK.comp (contDiff_const.prodMk contDiff_id)) (hK' 0)
        (hL.comp (contDiff_const.prodMk contDiff_id)) (hL' 0) (hKL 0)).IsStep
      (T.stacked U (hK.comp (contDiff_const.prodMk contDiff_id)) (hK' 1)
        (hL.comp (contDiff_const.prodMk contDiff_id)) (hL' 1) (hKL 1)) := by
  refine ⟨Equiv.refl _, fun _ => false, Equiv.refl _, fun _ => false,
    fun i p => Fin.append (fun i t => heightPoint (K p.1) (T.loop i t))
      (fun i t => heightPoint (L p.1) (U.loop i t)) i p.2,
    fun i p => Fin.append (fun i t => heightPoint (K p.1) (T.arc i t))
      (fun i t => heightPoint (L p.1) (U.arc i t)) i p.2,
    fun i => ?_, fun i => ?_, fun u => (T.stacked U (hK.comp (contDiff_const.prodMk contDiff_id))
      (hK' u) (hL.comp (contDiff_const.prodMk contDiff_id)) (hL' u) (hKL u)).isMarkedCurves,
    fun i t => rfl, fun i t _ => rfl, fun i t => rfl, fun i t _ => rfl⟩
  · rw [← contMDiffOn_univ]
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      exact contMDiffOn_heightPoint ((T.isMarkedCurves.loops.smooth i).comp
        contDiff_snd.contMDiff).contMDiffOn hK contDiffOn_fst
    | right i =>
      simp only [Fin.append_right]
      exact contMDiffOn_heightPoint ((U.isMarkedCurves.loops.smooth i).comp
        contDiff_snd.contMDiff).contMDiffOn hL contDiffOn_fst
  · induction i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      exact contMDiffOn_heightPoint ((T.isMarkedCurves.smooth i).comp
        contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2) hK contDiffOn_fst
    | right i =>
      simp only [Fin.append_right]
      exact contMDiffOn_heightPoint ((U.isMarkedCurves.smooth i).comp
        contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2) hL contDiffOn_fst

end MarkedCurves

variable {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
  {c' : Fin n' → ℝ × ℝ → F × ℝ} {a' : Fin m' → ℝ × ℝ → F × ℝ}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A change of height keeps rectangles good. -/
theorem IsGood.height {g : ℝ × ℝ → F × ℝ} (h : IsGood g)
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g bandRect) {k : ℝ → ℝ}
    (hk : Differentiable ℝ k) : IsGood (Prod.map id k ∘ g) := fun p hp he => by
  rw [bandVel, mfderivWithin_heightFun_comp hk hp ((hg p hp).mdifferentiableWithinAt (by simp))]
  exact h p hp he

/-- A change of height keeps normals. -/
theorem IsNormal.height {g : ℝ × ℝ → F × ℝ} {σ : ℝ → ℝ} {w : ℝ → Vec3} (h : IsNormal g σ w)
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g bandRect)
    (hσ : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Icc (-1 : ℝ) 1) {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k)
    (hd : ∀ t, 0 < deriv k t) :
    IsNormal (Prod.map id k ∘ g) σ fun t => heightLin (deriv k (g (t, σ t)).2) (w t) := by
  have hkd : Differentiable ℝ k := hk.differentiable (by simp)
  refine ⟨?_, fun t ht => ?_, fun b => ?_⟩
  · exact contMDiffOn_heightPoint (K := fun _ => k) h.1 (hk.comp contDiff_snd) contDiffOn_const
      (τ := fun _ => 0)
  · have hp : (t, σ t) ∈ bandRect := ⟨ht, hσ t ht⟩
    have hd1 := (hg _ hp).mdifferentiableWithinAt (by simp)
    rw [bandVel, bandAcross, mfderivWithin_heightFun_comp hkd hp hd1,
      mfderivWithin_heightFun_comp hkd hp hd1]
    exact linearIndependent_heightLin_triple (hd _).ne' (h.2.1 t ht)
  · obtain ⟨e, he, hw⟩ := h.2.2 b
    exact ⟨_, mul_pos (hd (g (endTime b, σ (endTime b))).2) he,
      (congrArg (heightLin _) hw).trans rfl⟩

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Two links with good bands moved to disjoint heights make one with good bands. -/
theorem IsGoodParam.stack (h : IsGoodParam B c a) (h' : IsGoodParam B c' a') {k l : ℝ → ℝ}
    (hk : ContDiff ℝ ∞ k) (hk' : ∀ t, 0 < deriv k t) (hl : ContDiff ℝ ∞ l)
    (hl' : ∀ t, 0 < deriv l t) (hkl : ∀ s t, k s ≠ l t) :
    IsGoodParam B (Fin.append (fun i => Prod.map id k ∘ c i) fun i => Prod.map id l ∘ c' i)
      (Fin.append (fun j => Prod.map id k ∘ a j) fun j => Prod.map id l ∘ a' j) := by
  refine ⟨(h.1.prodMap_id hk hk').append (h'.1.prodMap_id hl hl') ?_, fun j => ?_⟩
  · rw [TangleStack.bandSystemSet_comp, TangleStack.bandSystemSet_comp]
    exact Height.disjoint_image_of_forall_ne hkl _ _
  · induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      exact (h.2 j).height (h.1.1.2.1 j) (hk.differentiable (by simp))
    | right j =>
      rw [Fin.append_right]; exact (h'.2 j).height (h'.1.1.2.1 j) (hl.differentiable (by simp))

/-- **Axes of links moved to disjoint heights make an axis.** -/
theorem IsAxis.stack (h : IsGoodParam B c a) (h' : IsGoodParam B c' a')
    {loop : Fin n → ℝ → FramedPoint F} {arc : Fin m → ℝ → FramedPoint F}
    {loop' : Fin n' → ℝ → FramedPoint F} {arc' : Fin m' → ℝ → FramedPoint F}
    (hT : IsAxis B c a loop arc) (hT' : IsAxis B c' a' loop' arc') {k l : ℝ → ℝ}
    (hk : ContDiff ℝ ∞ k) (hk' : ∀ t, 0 < deriv k t) (hl : ContDiff ℝ ∞ l)
    (hl' : ∀ t, 0 < deriv l t) (hkl : ∀ s t, k s ≠ l t) :
    IsAxis B (Fin.append (fun i => Prod.map id k ∘ c i) fun i => Prod.map id l ∘ c' i)
      (Fin.append (fun j => Prod.map id k ∘ a j) fun j => Prod.map id l ∘ a' j)
      (Fin.append (fun i t => heightPoint k (loop i t)) fun i t => heightPoint l (loop' i t))
      (Fin.append (fun i t => heightPoint k (arc i t)) fun i t => heightPoint l (arc' i t)) := by
  have hloop : ∀ {N M : ℕ} {C : Fin N → ℝ × ℝ → F × ℝ} {A : Fin M → ℝ × ℝ → F × ℝ}
      {L : Fin N → ℝ → FramedPoint F} {R : Fin M → ℝ → FramedPoint F} {q : ℝ → ℝ},
      IsGoodParam B C A → IsAxis B C A L R → ContDiff ℝ ∞ q → (∀ t, 0 < deriv q t) →
      (∀ i t, (heightPoint q (L i t)).proj = (Prod.map id q ∘ C i) (t, 0)) ∧
      (∀ i t, LinearIndependent ℝ ![loopVel (Prod.map id q ∘ C i) (t, 0),
        loopAcross (Prod.map id q ∘ C i) (t, 0), (heightPoint q (L i t)).vector]) ∧
      (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (heightPoint q (R j t)).proj =
        (Prod.map id q ∘ A j) (t, coreLevel B (Prod.map id q ∘ A j) t)) ∧
      ∀ j, IsNormal (Prod.map id q ∘ A j) (coreLevel B (Prod.map id q ∘ A j))
        fun t => (heightPoint q (R j t)).vector := by
    intro N M C A L R q hC hA hq hq'
    obtain ⟨-, hA0, hA1, hA2, hA3⟩ := hA
    refine ⟨fun i t => congrArg (Prod.map id q) (hA0 i t), fun i t => ?_,
      fun j t ht => congrArg (Prod.map id q) (hA2 j t ht), fun j => ?_⟩
    · have hd1 := ((hC.1.1.1.1 i) (t, 0)).mdifferentiableAt (by simp)
      rw [loopVel, loopAcross, mfderiv_heightFun_comp (hq.differentiable (by simp)) hd1,
        mfderiv_heightFun_comp (hq.differentiable (by simp)) hd1,
        show (heightPoint q (L i t)).vector =
          heightLin (deriv q (L i t).proj.2) (L i t).vector from rfl, hA0 i t]
      exact linearIndependent_heightLin_triple (hq' _).ne' (hA1 i t)
    · have hend : ∀ e ∈ ({0, 1} : Set ℝ), endLevel B (A j) e ∈ Icc (-1 : ℝ) 1 := fun e he => by
        obtain ⟨⟨e', s⟩, ⟨hp, rfl : e' = e, hs⟩, -⟩ := hC.1.2.2.1 j e he
        exact (Classical.epsilon_spec
          (p := fun s => s ∈ Icc (-1 : ℝ) 1 ∧ (A j (e', s)).1 ∈ B) ⟨s, hp.2, hs⟩).1
      have hn := (hA3 j).height (hC.1.1.2.1 j)
        (fun t ht => (convex_Icc (-1 : ℝ) 1) (hend 0 (by simp)) (hend 1 (by simp))
          (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)) hq hq'
      refine ⟨hn.1.congr fun t ht => ?_, fun t ht => ?_, fun b => ?_⟩
      · refine Canon.Skein.framedPoint_ext rfl ?_
        show heightLin (deriv q (R j t).proj.2) (R j t).vector = _
        rw [hA2 j t ht]
        rfl
      · have := hn.2.1 t ht
        show LinearIndependent ℝ ![_, _, heightLin (deriv q (R j t).proj.2) (R j t).vector]
        rw [hA2 j t ht]
        exact this
      · have := hn.2.2 b
        show ∃ c > (0 : ℝ),
          heightLin (deriv q (R j (endTime b)).proj.2) (R j (endTime b)).vector = _
        rw [hA2 j _ (by cases b <;> simp [endTime])]
        exact this
  obtain ⟨p0, p1, p2, p3⟩ := hloop h hT hk hk'
  obtain ⟨q0, q1, q2, q3⟩ := hloop h' hT' hl hl'
  refine ⟨((⟨n, m, loop, arc, hT.1⟩ : MarkedCurves F B).stacked ⟨n', m', loop', arc', hT'.1⟩
    hk hk' hl hl' hkl).isMarkedCurves, ?_, ?_, ?_, ?_⟩ <;>
    refine Fin.addCases (fun i => ?_) (fun i => ?_) <;>
    simp only [Fin.append_left, Fin.append_right]
  exacts [p0 i, q0 i, p1 i, q1 i, p2 i, q2 i, p3 i, q3 i]

end Skein.MarkedBridge
