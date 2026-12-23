import Canon.CobordismProgram.TangentialStructure
import Canon.CobordismProgram.Theta.Proofs.ValueKind
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TangentFields
import Canon.Topology.OrthonormalFrameBundle.Action

/-!
# Classes of frames and vectors as values of a tangential structure

The class of an orthonormal frame `(pᵢ)` of the plane `θ x` and of tangent vectors `(vᵢ)` is the
linear map of `θ x` onto the tangent space that carries `pᵢ` to `vᵢ`.  Followed by a linear map to
a space `E`, it is recorded as the value `(x, b)`, where `b m` is the image of the projection of
the `m`-th unit vector of `ℝ^∞` onto `θ x`.

## Main definitions

* `CobordismProgram.Collapse.classValue θ L`: the value in `E` of a class.

## Main results

* `CobordismProgram.Collapse.isThetaValue_classValue`: it is a value at the image of the tangent
  space.
-/

open Bundle Set Canon Canon.Bordism CobordismProgram.Submanifolds CobordismProgram.Theta

noncomputable section

namespace CobordismProgram.Collapse

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

/-- The orthonormal frames of the planes of a tangential structure. -/
abbrev Frames : Type := OrthonormalFrameB d (TangentialFibre θ)

variable {θ}

/-- A coordinate in `ℝ^∞` of a vector of a frame. -/
def frameCoord (p : Frames θ) (i : Fin d) (m : ℕ) : ℝ :=
  TangentialFibre.vec (p.basis i) m

/-- The coordinates of a frame depend continuously on it. -/
theorem continuous_frameCoord (i : Fin d) (m : ℕ) :
    Continuous fun p : Frames θ ↦ frameCoord p i m := by
  have h : Continuous (TangentialFibre.incl (θ := θ)) := continuous_induced_dom
  exact (continuous_apply m).comp
    (continuous_snd.comp (h.comp (OrthonormalFrameB.continuous_basis_apply i)))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : Ambient d →L[ℝ] E)

/-- The columns of the map carrying the vectors of a frame to the images of given vectors. -/
def frameColumns (z : Frames θ × (Fin d → Ambient d)) (m : ℕ) : E :=
  ∑ i, frameCoord z.1 i m • L (z.2 i)

/-- Rotating frame and vectors together keeps the columns. -/
theorem frameColumns_smul (g : Matrix.orthogonalGroup (Fin d) ℝ)
    (z : Frames θ × (Fin d → Ambient d)) :
    frameColumns L (g • z.1, frameSMul g z.2) = frameColumns L z := by
  funext m
  have hc : ∀ j, frameCoord (g • z.1) j m =
      ∑ i, (g : Matrix (Fin d) (Fin d) ℝ) j i * frameCoord z.1 i m := fun j ↦ by
    have h : (g • z.1).basis j =
        ∑ i, (g : Matrix (Fin d) (Fin d) ℝ) j i • z.1.basis i := rotateBasis_apply g z.1.basis j
    show TangentialFibre.coords z.1.proj ((g • z.1).basis j) m = _
    rw [h]
    refine (congrFun (map_sum (TangentialFibre.coords z.1.proj) _ _) m).trans ?_
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ congrFun (map_smul (TangentialFibre.coords z.1.proj) _ _) m
  have hg : ∀ i k, ∑ j, (g : Matrix (Fin d) (Fin d) ℝ) j i * (g : Matrix (Fin d) (Fin d) ℝ) j k =
      if i = k then 1 else 0 := fun i k ↦ by
    simpa [Matrix.mul_apply, Matrix.one_apply] using
      congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 g.2) i) k
  simp only [frameColumns, frameSMul, map_sum, map_smul, hc, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_smul]
  refine congrArg (· • L (z.2 k)) ?_
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc ∑ i, ∑ j, (g : Matrix (Fin d) (Fin d) ℝ) j i * frameCoord z.1 i m *
        (g : Matrix (Fin d) (Fin d) ℝ) j k
      = ∑ i, frameCoord z.1 i m * if i = k then 1 else 0 := Finset.sum_congr rfl fun i _ ↦ by
        rw [← hg i k, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = frameCoord z.1 k m := by simp

variable (θ) in
/-- The value in `E` of the class of a frame and vectors. -/
def classValue : C((structureClassType d (Frames θ)).Value, X × (ℕ → E)) where
  toFun := Quotient.lift (fun z ↦ (z.1.proj, frameColumns L z)) fun z z' ⟨g, h₁, h₂⟩ ↦ by
    obtain rfl : (g • z.1, frameSMul g z.2) = z' := Prod.ext h₁ h₂
    exact Prod.ext rfl (frameColumns_smul L g z).symm
  continuous_toFun := Continuous.quotient_lift
    ((OrthonormalFrameB.continuous_proj.comp continuous_fst).prodMk (continuous_pi fun m ↦
      continuous_finsetSum _ fun i _ ↦ ((continuous_frameCoord i m).comp continuous_fst).smul
        (L.continuous.comp ((continuous_apply i).comp continuous_snd)))) _

/-- The linear map of the columns: pairings with the frame as coefficients of the images. -/
theorem columnsMap_frameColumns (z : Frames θ × (Fin d → Ambient d)) (w : ℕ →₀ ℝ) :
    columnsMap (frameColumns L z) w =
      ∑ i, dot w (TangentialFibre.vec (z.1.basis i)) • L (z.2 i) := by
  simp only [columnsMap, Finsupp.linearCombination_apply, frameColumns, Finsupp.sum, dot,
    Finset.smul_sum, smul_smul, Finset.sum_smul, frameCoord]
  exact Finset.sum_comm

/-- The class of a frame and a basis of a subspace is a value at the image of that subspace under
a linear map injective on it. -/
theorem isThetaValue_classValue {W : Submodule ℝ (Ambient d)}
    {c : (structureClassType d (Frames θ)).Value}
    (hc : (structureClassType d (Frames θ)).IsAdmissible W c) (hL : InjOn L W) :
    IsThetaValue θ (W.map L.toLinearMap) (classValue θ L c) := by
  induction c using Quotient.inductionOn with | _ z =>
  obtain ⟨p, v⟩ := z
  obtain ⟨hli, hspan⟩ := hc p v rfl
  have hpair : ∀ i j, dot (TangentialFibre.vec (p.basis j)) (TangentialFibre.vec (p.basis i)) =
      if j = i then 1 else 0 := fun i j ↦ orthonormal_iff_ite.1 p.basis.orthonormal j i
  have hmap : ∀ j, columnsMap (frameColumns L (p, v)) (TangentialFibre.vec (p.basis j)) =
      L (v j) := fun j ↦ by
    rw [columnsMap_frameColumns]
    simp [hpair]
  have hrange : W.map L.toLinearMap = Submodule.span ℝ (range fun i ↦ L (v i)) := by
    rw [← hspan, Submodule.map_span, ← range_comp]
    rfl
  refine ⟨fun m ↦ ?_, le_antisymm ?_ ?_, fun w hw h0 ↦ ?_⟩
  · show columnsMap (frameColumns L (p, v)) (projColumn (θ p.proj) m) = frameColumns L (p, v) m
    rw [columnsMap_frameColumns]
    exact Finset.sum_congr rfl fun i _ ↦
      congrArg (· • L (v i)) ((projColumn_spec _ m).2 _ (TangentialFibre.vec_mem _))
  · rintro _ ⟨w, -, rfl⟩
    show columnsMap (frameColumns L (p, v)) w ∈ _
    rw [columnsMap_frameColumns, hrange]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  · rw [hrange, Submodule.span_le, range_subset_iff]
    exact fun j ↦ ⟨_, TangentialFibre.vec_mem (p.basis j), hmap j⟩
  · have hli' : LinearIndependent ℝ fun i ↦ L (v i) := hli.map (f := L.toLinearMap) (by
      rw [Submodule.disjoint_def]
      exact fun x hx hx' ↦ hL (hspan ▸ hx) W.zero_mem
        ((LinearMap.mem_ker.1 hx').trans (map_zero L).symm))
    change columnsMap (frameColumns L (p, v)) w = 0 at h0
    rw [columnsMap_frameColumns] at h0
    have hzero : ∀ i, dot w (TangentialFibre.vec (p.basis i)) = 0 :=
      Fintype.linearIndependent_iff.1 hli' _ h0
    let w' : TangentialFibre θ p.proj := ⟨w, hw⟩
    have hw' : w' = 0 := by
      rw [← p.basis.sum_repr' w']
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [real_inner_comm, show inner ℝ w' (p.basis i) = 0 from hzero i, zero_smul]
    exact congrArg TangentialFibre.vec hw'

end CobordismProgram.Collapse
