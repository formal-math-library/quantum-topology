/-
Spin structures of the two parts of the library.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Spin.ClosedCurve
import Canon.Bridge.Proofs.Spin.PlaneRotation
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.Manifold.FrameBundleConnected
import Canon.Lemmas.Manifold.SpinTorsor
import Canon.Lemmas.Matrix.DetPosConnected
import Canon.Lemmas.Matrix.DetPosMul

/-!
# Spin structures of the two parts of the library

The oriented frame bundle `Manifold.OrientedFrameBundle o` is homeomorphic to the space
`Canon.PositiveFrames o.toOther n` of positive frames, a frame going to the tuple of its vectors.
A class modulo two that is nonzero on the turns of the first two vectors of every frame is nonzero
on the turns of every pair of vectors, as the group of matrices of positive determinant is
connected.  So the spin structures of the two parts of the library are in bijection.

## Main results

* `Manifold.OrientedFrameBundle.otherHomeomorph`: the homeomorphism of frame spaces.
* `Manifold.OrientedFrameBundle.rotationLoop_homotopic`: turns of two planes of one point are
  freely homotopic.
* `Manifold.SpinStructureB.otherEquiv`: the bijection of spin structures.
-/

open scoped Manifold
open Module

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Orientation I M}

namespace OrientedFrameBundle

/-- The vectors of an oriented frame make a positive frame of the other part of the library. -/
theorem isPositiveTangentFrame_vectors {n : ℕ} (h : finrank ℝ E = n)
    (p : OrientedFrameBundle o) :
    Canon.IsPositiveTangentFrame o.toOther fun i : Fin n => p.1.2 (Fin.cast h.symm i) := by
  obtain ⟨b, hb, hv⟩ := p.2
  refine ⟨p.1.1, h, fun i => congrArg Bundle.TotalSpace.proj (hv _), ?_⟩
  have h1 : (fun i : Fin (finrank ℝ E) =>
      (((fun i : Fin n => p.1.2 (Fin.cast h.symm i)) (Fin.cast h i)).2 : E)) = fun i => b i := by
    funext i
    simp only [Fin.cast_cast, Fin.cast_eq_self]
    exact congrArg (fun v : TangentBundle I M => (v.2 : E)) (hv i)
  rw [h1]
  exact (Canon.isPositiveFrame_basis_iff (E := E) _ b).2 hb.symm

/-- A positive frame of the other part of the library is an oriented frame at its foot. -/
theorem isOrientedFrame_of_isPositiveTangentFrame {n : ℕ} [NeZero n] (h : finrank ℝ E = n)
    {e : Fin n → TangentBundle I M} (he : Canon.IsPositiveTangentFrame o.toOther e) :
    IsOrientedFrame o ((e 0).proj, fun k => e (Fin.cast h k)) := by
  obtain ⟨x, h', hx, hpos⟩ := he
  have hpos' : Canon.IsPositiveFrame (o.toFun (e 0).proj)
      fun i : Fin (finrank ℝ E) => ((e (Fin.cast h i)).2 : E) := by
    rw [hx 0]
    exact hpos
  obtain ⟨f, hf, hfo, hfv⟩ := hpos'
  have hli : LinearIndependent ℝ fun i : Fin (finrank ℝ E) => ((e (Fin.cast h i)).2 : E) := by
    by_contra hdep
    exact hfv.ne' (f.map_linearDependent _ hdep)
  have hsp : ⊤ ≤ Submodule.span ℝ
      (Set.range fun i : Fin (finrank ℝ E) => ((e (Fin.cast h i)).2 : E)) :=
    (hli.span_eq_top_of_card_eq_finrank' (by simp)).ge
  refine ⟨Basis.mk hli hsp, ?_, fun k => ?_⟩
  · refine ((Canon.isPositiveFrame_basis_iff (E := E) (o.toFun (e 0).proj)
      (Basis.mk hli hsp)).1 ?_).symm
    exact ⟨f, hf, hfo, (Basis.coe_mk hli hsp).symm ▸ hfv⟩
  · exact Bundle.TotalSpace.ext ((hx _).trans (hx 0).symm)
      (heq_of_eq (Basis.mk_apply hli hsp k).symm)

omit [FiniteDimensional ℝ E] in
/-- The passage to the tuple of vectors of a frame is continuous. -/
theorem continuous_vectors {n : ℕ} (h : finrank ℝ E = n) :
    Continuous fun p : OrientedFrameBundle o => fun i : Fin n => p.1.2 (Fin.cast h.symm i) := by
  refine continuous_pi fun i => ?_
  have h1 : Continuous fun p : OrientedFrameBundle o => p.1.2 :=
    continuous_snd.comp continuous_subtype_val
  exact (continuous_apply (A := fun _ : Fin (finrank ℝ E) => TangentBundle I M) _).comp h1

/-- The passage from a tuple of vectors to its foot and the tuple is continuous. -/
theorem continuous_footVectors {n : ℕ} [NeZero n] (h : finrank ℝ E = n) :
    Continuous fun e : Canon.PositiveFrames o.toOther n =>
      (((e.1 0).proj, fun k => e.1 (Fin.cast h k)) :
        M × (Fin (finrank ℝ E) → TangentBundle I M)) := by
  have h1 : Continuous fun e : Canon.PositiveFrames o.toOther n => e.1 := continuous_subtype_val
  have h2 : ∀ i, Continuous fun e : Canon.PositiveFrames o.toOther n => e.1 i := fun i =>
    (continuous_apply (A := fun _ : Fin n => TangentBundle I M) i).comp h1
  exact ((FiberBundle.continuous_proj E (TangentSpace I)).comp (h2 0)).prodMk
    (continuous_pi fun k => h2 _)

/-- Oriented frames and positive frames form homeomorphic spaces. -/
def otherHomeomorph {n : ℕ} [NeZero n] (h : finrank ℝ E = n) :
    OrientedFrameBundle o ≃ₜ Canon.PositiveFrames o.toOther n where
  toFun p := ⟨fun i => p.1.2 (Fin.cast h.symm i), isPositiveTangentFrame_vectors h p⟩
  invFun e := ⟨((e.1 0).proj, fun k => e.1 (Fin.cast h k)),
    isOrientedFrame_of_isPositiveTangentFrame h e.2⟩
  left_inv p := Subtype.ext (Prod.ext
    (p.2.elim fun _ hv => congrArg Bundle.TotalSpace.proj (hv.2 _))
    (funext fun _ => congrArg p.1.2 (Fin.ext rfl)))
  right_inv e := Subtype.ext (funext fun _ => congrArg e.1 (Fin.ext rfl))
  continuous_toFun := (continuous_vectors h).subtype_mk _
  continuous_invFun := (continuous_footVectors h).subtype_mk _

@[simp] theorem otherHomeomorph_apply {n : ℕ} [NeZero n] (h : finrank ℝ E = n)
    (p : OrientedFrameBundle o) (i : Fin n) :
    (otherHomeomorph h p).1 i = p.1.2 (Fin.cast h.symm i) := rfl

omit [FiniteDimensional ℝ E] in
/-- The turn of the plane of two vectors of a frame is freely homotopic to the turn of the first
two vectors of some frame at the same point, in dimension at least three. -/
theorem rotationLoop_homotopic (hn : 3 ≤ finrank ℝ E) (p : OrientedFrameBundle o)
    {i j : Fin (finrank ℝ E)} (hij : i ≠ j) :
    ∃ q : OrientedFrameBundle o, (rotationLoop p i j hij).Homotopic
      (rotationLoop q ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])) := by
  obtain ⟨g, hg, hconj⟩ := Matrix.exists_detPos_planeRotation_mul hn hij
  let G : ↥(Matrix.DetPos (Fin (finrank ℝ E))) := ⟨g, hg⟩
  have : PathConnectedSpace ↥(Matrix.DetPos (Fin (finrank ℝ E))) :=
    isPathConnected_iff_pathConnectedSpace.1 Matrix.isPathConnected_detPos
  obtain ⟨γ⟩ := PathConnectedSpace.joined (1 : ↥(Matrix.DetPos (Fin (finrank ℝ E)))) G
  have key : ∀ (A : ↥(Matrix.DetPos (Fin (finrank ℝ E)))) (z : Circle) (k : Fin (finrank ℝ E)),
      (vec (frameOfMatrix (frameOfMatrix p G) A) k : E) = vec (frameOfMatrix p (G * A)) k := by
    intro A z k
    change ∑ l, A.1 l k • (∑ m, G.1 m l • (vec p m : E)) =
      ∑ m, (G.1 * A.1) m k • (vec p m : E)
    simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by rw [mul_comm]
  refine ⟨frameOfMatrix p G, ⟨⟨⟨fun x => frameOfMatrix p
    (Matrix.rotationLoop i j hij x.2 * γ x.1), ?_⟩, fun z => ?_, fun z => ?_⟩⟩⟩
  · exact (frameOfMatrix p).continuous.comp
      (((Matrix.rotationLoop i j hij).continuous.comp continuous_snd).mul
        (γ.continuous.comp continuous_fst))
  · show frameOfMatrix p (Matrix.rotationLoop i j hij z * γ 0) = rotationLoop p i j hij z
    rw [γ.source, mul_one, frameOfMatrix_rotationLoop]
  · show frameOfMatrix p (Matrix.rotationLoop i j hij z * γ 1) = rotationLoop _ _ _ _ z
    rw [γ.target, ← frameOfMatrix_rotationLoop]
    refine eq_of_forall_vec_eq _ _ rfl fun k => ?_
    rw [key _ z]
    exact congrArg (fun A => (vec (frameOfMatrix p A) k : E)) (Subtype.ext (hconj z))

end OrientedFrameBundle

namespace SpinStructureB

variable [ConnectedSpace M] {p₀ : OrientedFrameBundle o} {n : ℕ} [NeZero n]

omit [ConnectedSpace M] in
/-- In dimension at least three a turn of a plane is the turn of the first two vectors of a
frame. -/
theorem isPlaneTurn_iff (h : finrank ℝ E = n) (hn : 3 ≤ n)
    (γ : C(Circle, Canon.PositiveFrames o.toOther n)) :
    Canon.IsPlaneTurn γ ↔ ∃ q : OrientedFrameBundle o, γ =
      ContinuousMap.comp (OrientedFrameBundle.otherHomeomorph (o := o) h : C(_, _))
        (OrientedFrameBundle.rotationLoop q ⟨0, by omega⟩ ⟨1, by omega⟩
          (by simp [Fin.ext_iff])) := by
  have hv : ∀ (q : OrientedFrameBundle o) (t : ℝ) (i : Fin n),
      ((OrientedFrameBundle.rotationLoop q ⟨0, by omega⟩ ⟨1, by omega⟩
        (by simp [Fin.ext_iff]) (Circle.exp t)).1.2 (Fin.cast h.symm i)).proj = q.1.1 ∧
      let v : Fin n → E := fun j => (q.1.2 (Fin.cast h.symm j)).2
      (((OrientedFrameBundle.rotationLoop q ⟨0, by omega⟩ ⟨1, by omega⟩
        (by simp [Fin.ext_iff]) (Circle.exp t)).1.2 (Fin.cast h.symm i)).2 : E) =
        if i = 0 then Real.cos t • v 0 + Real.sin t • v 1
        else if i = 1 then -Real.sin t • v 0 + Real.cos t • v 1
        else v i := by
    intro q t i
    refine ⟨rfl, ?_⟩
    have v1 : ((1 : Fin n) : ℕ) = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    have h1 : ((Fin.cast h.symm i = (⟨0, by omega⟩ : Fin (finrank ℝ E))) ↔ i = 0) := by
      simp only [Fin.ext_iff, Fin.val_cast, Fin.val_zero]
    have h2 : ((Fin.cast h.symm i = (⟨1, by omega⟩ : Fin (finrank ℝ E))) ↔ i = 1) := by
      simp only [Fin.ext_iff, Fin.val_cast, v1]
    have e0 : Fin.cast h.symm (0 : Fin n) = (⟨0, by omega⟩ : Fin (finrank ℝ E)) :=
      Fin.ext (by simp only [Fin.val_cast, Fin.val_zero])
    have e1 : Fin.cast h.symm (1 : Fin n) = (⟨1, by omega⟩ : Fin (finrank ℝ E)) :=
      Fin.ext (by simp only [Fin.val_cast, v1])
    intro v
    show (OrientedFrameBundle.rotatedVec q _ _ _ _ : E) = _
    simp only [v, OrientedFrameBundle.rotatedVec, h1, h2, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rw [e0, e1]
    by_cases hi0 : i = 0
    · simp only [if_pos hi0]
      rfl
    · by_cases hi1 : i = 1
      · simp only [if_neg hi0, if_pos hi1]
        exact (if_pos hi1).symm
      · simp only [if_neg hi0, if_neg hi1]
        exact (if_neg hi1).symm
  constructor
  · rintro ⟨e, he⟩
    set q := (OrientedFrameBundle.otherHomeomorph h).symm e with hq
    have heq : ∀ i, e.1 i = q.1.2 (Fin.cast h.symm i) := fun i => by
      rw [← OrientedFrameBundle.otherHomeomorph_apply h q i, hq, Homeomorph.apply_symm_apply]
    refine ⟨q, ContinuousMap.ext fun z => Subtype.ext (funext fun i => ?_)⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    obtain ⟨hp, hw⟩ := he t i
    obtain ⟨hp', hw'⟩ := hv q t i
    refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
    · rw [hp, heq]
      obtain ⟨b, -, hb⟩ := q.2
      exact (congrArg Bundle.TotalSpace.proj (hb _)).trans hp'.symm
    · exact hw.trans hw'.symm
  · rintro ⟨q, rfl⟩
    refine ⟨OrientedFrameBundle.otherHomeomorph h q, fun t i => ⟨?_, (hv q t i).2⟩⟩
    obtain ⟨b, -, hb⟩ := q.2
    exact (hv q t i).1.trans (congrArg Bundle.TotalSpace.proj (hb _)).symm

omit [FiniteDimensional ℝ E] in
/-- The frame bundle of a connected manifold with a base frame is path connected. -/
theorem pathConnectedSpace_frames (p₀ : OrientedFrameBundle o) :
    PathConnectedSpace (OrientedFrameBundle o) :=
  ⟨⟨p₀⟩, fun p q => OrientedFrameBundle.joined p q⟩

variable (p₀) in
/-- The class modulo two on the homology of the space of positive frames given by a homomorphism
from the fundamental group of the oriented frame bundle. -/
def monodromy (h : finrank ℝ E = n) (ξ : FundamentalGroup (OrientedFrameBundle o) p₀ →* ℤˣ) :
    Canon.singularHomology 1 (Canon.PositiveFrames o.toOther n) →+ ZMod 2 :=
  letI := pathConnectedSpace_frames p₀
  (Canon.parityHom p₀ ξ).comp (Canon.singularHomologyMap 1
    ((OrientedFrameBundle.otherHomeomorph (o := o) h).symm : C(_, _)))

/-- The monodromy on a closed curve is the value on an element representing it. -/
theorem monodromy_closedCurveClass (h : finrank ℝ E = n)
    (ξ : FundamentalGroup (OrientedFrameBundle o) p₀ →* ℤˣ)
    {γ : C(Circle, OrientedFrameBundle o)} {g : FundamentalGroup (OrientedFrameBundle o) p₀}
    (hg : FundamentalGroup.RepresentsLoop g γ) :
    monodromy p₀ h ξ (Canon.closedCurveClass
      (ContinuousMap.comp (OrientedFrameBundle.otherHomeomorph (o := o) h : C(_, _)) γ)) =
      Canon.signEquiv (Additive.ofMul (ξ g)) := by
  let := pathConnectedSpace_frames p₀
  rw [monodromy, AddMonoidHom.comp_apply, Canon.singularHomologyMap_closedCurveClass]
  let e : OrientedFrameBundle o ≃ₜ Canon.PositiveFrames o.toOther n :=
    OrientedFrameBundle.otherHomeomorph h
  have hcomp : (e.symm : C(Canon.PositiveFrames o.toOther n, OrientedFrameBundle o)).comp
      (ContinuousMap.comp (e : C(OrientedFrameBundle o, Canon.PositiveFrames o.toOther n)) γ) = γ :=
    ContinuousMap.ext fun z => e.symm_apply_apply (γ z)
  rw [hcomp, Canon.closedCurveClass_eq_loopClassHom hg, Canon.parityHom_loopClassHom]

/-- The spin structures of this library and of the other, at every base frame, are in
bijection in dimension at least three. -/
def otherEquiv (p₀ : OrientedFrameBundle o) (h : finrank ℝ E = n) (hn : 3 ≤ n) :
    SpinStructureB o p₀ ≃ Canon.ManifoldSpinStructure o.toOther n :=
  letI := pathConnectedSpace_frames p₀
  { toFun := fun σ =>
      { finrank_eq := h
        monodromy := monodromy p₀ h σ.1
        monodromy_planeTurn := fun γ hγ => by
          obtain ⟨q, rfl⟩ := (isPlaneTurn_iff h hn γ).1 hγ
          obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop p₀
            (OrientedFrameBundle.rotationLoop q ⟨0, by omega⟩ ⟨1, by omega⟩
              (by simp [Fin.ext_iff]))
          rw [monodromy_closedCurveClass h σ.1 hg, σ.2 q _ _ _ g hg, Canon.signEquiv_neg_one] }
    invFun := fun τ =>
      ⟨Canon.signHom p₀ (τ.monodromy.comp (Canon.singularHomologyMap 1
        (OrientedFrameBundle.otherHomeomorph (o := o) h : C(_, _)))), fun p i j hij g hg => by
          obtain ⟨q, hq⟩ := OrientedFrameBundle.rotationLoop_homotopic (by omega) p hij
          have hg' := hg.of_homotopic hq
          rw [Canon.signHom_apply, AddMonoidHom.comp_apply,
            ← Canon.closedCurveClass_eq_loopClassHom hg',
            Canon.singularHomologyMap_closedCurveClass,
            τ.monodromy_planeTurn _ ((isPlaneTurn_iff h hn _).2 ⟨q, rfl⟩),
            Canon.signEquiv_symm_one]
          rfl⟩
    left_inv := fun σ => Subtype.ext (by
      refine Eq.trans (congrArg (Canon.signHom p₀) ?_)
        ((Canon.signHomEquiv p₀).symm_apply_apply σ.1)
      refine AddMonoidHom.ext fun c => congrArg (Canon.parityHom p₀ σ.1) ?_
      rw [← Canon.singularHomologyMap_comp, Homeomorph.symm_comp_toContinuousMap,
        Canon.singularHomologyMap_id])
    right_inv := fun τ => by
      refine Canon.ManifoldSpinStructure.ext ?_
      refine AddMonoidHom.ext fun c => ?_
      refine (DFunLike.congr_fun ((Canon.signHomEquiv p₀).apply_symm_apply _) _).trans ?_
      rw [AddMonoidHom.comp_apply, ← Canon.singularHomologyMap_comp,
        Homeomorph.toContinuousMap_comp_symm, Canon.singularHomologyMap_id] }

/-- The bijection sends the value on an element to the monodromy of the curve it represents. -/
theorem monodromy_otherEquiv (p₀ : OrientedFrameBundle o) (h : finrank ℝ E = n) (hn : 3 ≤ n)
    (σ : SpinStructureB o p₀) {γ : C(Circle, OrientedFrameBundle o)}
    {g : FundamentalGroup (OrientedFrameBundle o) p₀}
    (hg : FundamentalGroup.RepresentsLoop g γ) :
    (otherEquiv p₀ h hn σ).monodromy (Canon.closedCurveClass
      (ContinuousMap.comp (OrientedFrameBundle.otherHomeomorph (o := o) h : C(_, _)) γ)) =
      Canon.signEquiv (Additive.ofMul (σ.1 g)) :=
  monodromy_closedCurveClass h σ.1 hg

end SpinStructureB

end Manifold
