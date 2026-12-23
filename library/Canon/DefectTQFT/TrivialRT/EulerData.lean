import Canon.DefectTQFT.TrivialRT.Spheres
import Canon.Lemmas.DefectTQFT.Bord.Reverse
import Canon.Lemmas.DefectTQFT.Bord.SmallSpheres
import Canon.Lemmas.DefectTQFT.Bord.TransverseSpheres

/-!
# The Euler-completed defect data of the trivial Reshetikhin–Turaev theory, without points

The defect data of the modular category of vector spaces have one label for regions, Δ-separable
symmetric Frobenius algebras for surfaces and cyclic multimodules for lines.  The Euler completion
adds invertible insertions on regions and surfaces.

## Main definitions

* `DefectTQFT.eulerRTData k`: the completed data, without labels of points.
-/

universe u

noncomputable section

namespace DefectTQFT

variable (k : Type u) [Field k]

open StratifiedComplex

/-- The sphere around a surface is a decorated sphere. -/
theorem isDefectSphere_surfaceSphere {P : Type (u + 1)}
    (f₀ : P → ℤˣ → Class (trivialRTLabels k P) 1) (σ : SurfaceLabel k) :
    IsDefectSphere (trivialRTAdjacency f₀) (i := 2) (surfaceSphere σ) :=
  isDefectSphere_twoPointSphere _ _ _

/-- The rotation takes the predecessor of an index to it. -/
theorem finRotate_pred {n : ℕ} (i j : Fin n) (h : (j : ℕ) = ((i : ℕ) + n - 1) % n) :
    finRotate n j = i := by
  obtain _ | m := n
  · exact i.elim0
  rw [finRotate_apply]
  refine Fin.ext ?_
  have hi := i.isLt
  rw [Fin.val_add, h, Fin.val_one', Nat.add_mod_mod]
  rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
  · rw [h0, show 0 + (m + 1) - 1 = m by omega, Nat.mod_eq_of_lt (show m < m + 1 by omega),
      Nat.mod_self]
  · rw [show (i : ℕ) + (m + 1) - 1 = (i : ℕ) - 1 + (m + 1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show (i : ℕ) - 1 < m + 1 by omega),
      show (i : ℕ) - 1 + 1 = i by omega, Nat.mod_eq_of_lt hi]

/-- The circle around a line is a decorated sphere. -/
theorem isDefectSphere_lineSphere {P : Type (u + 1)}
    (f₀ : P → ℤˣ → Class (trivialRTLabels k P) 1) (x : LineMultimodule k) :
    IsDefectSphere (trivialRTAdjacency f₀) (i := 1) x.lineSphere := by
  refine isDefectSphere_circleSphere (trivialRTAdjacency f₀)
    (fun y => ULift.up y.source) (fun y => ULift.up y.target) (fun y => rfl) fun i => ⟨?_, ?_⟩
  · have hi := i.isLt
    have hlt : ((i : ℕ) + x.size - 1) % x.size < x.size := Nat.mod_lt _ (by omega)
    simp only [dif_pos hlt]
    have hrot : finRotate x.size ⟨((i : ℕ) + x.size - 1) % x.size, hlt⟩ = i :=
      finRotate_pred i ⟨_, hlt⟩ rfl
    rw [x.after_eq, hrot, Sheet.before, apply_ite ULift.up]
    rfl
  · simp only [dif_pos i.isLt, Fin.eta, Sheet.after, apply_ite ULift.up]
    rfl

/-- The Euler-completed defect data of the trivial Reshetikhin–Turaev theory over `k`, the theory
of the modular category of vector spaces, without labels of points.  The weights are those of the
source, the invertible elements of the algebras of labels of points on the strata: these algebras
are `k` for regions and the centre of `A` for surfaces with the algebra `A`
(`FurtherTheory.TrivialRT.exists_isPointLabelAlgebra_iff`).  So a region, which has a single label
in the theory itself, is labelled by its weight, a surface by a Δ-separable symmetric Frobenius
algebra with an invertible central element and the weights of the regions beside it, and a line by a
cyclic multimodule over the algebras of its sheets.

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.37
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.32
See more: crs-orbifolds-reshetikhin-turaev p.12
Convention: the completion of p.32, whose weights are labels, not the namesake `D^eu` of p.24; `C = vect`; the data `(D₁, D₂, D₃, s, t, j)`, which have no `D₀`, with the truncated completion of p.37: weights on regions and surfaces, none on lines; the only label `C` of a region is left out beside its weight. -/
def eulerRTData : DefectData.{u + 1} 3 where
  Label := trivialRTLabels k PEmpty
  adjacency := trivialRTAdjacency fun x => x.elim
  adjacency_neg i x := by
    match i, x with
    | 0, x => exact x.elim
    | 1, x => exact congrArg Class.mk (reverse_reverse_eq _).symm
    | 2, x =>
      simp [trivialRTAdjacency, Class.reverse, Class.mk]
      rfl
  exists_isDefectSphere i x ε := by
    match i, x with
    | 0, x => exact x.elim
    | 1, x =>
      by_cases hε : ε = 1
      · exact ⟨_, (if_pos hε).symm, (isDefectSphere_lineSphere k _ x).reverse⟩
      · exact ⟨_, (if_neg hε).symm, isDefectSphere_lineSphere k _ x⟩
    | 2, x =>
      by_cases hε : ε = 1
      · exact ⟨_, (if_pos hε).symm, isDefectSphere_surfaceSphere k _ x⟩
      · exact ⟨_, (if_neg hε).symm, (isDefectSphere_surfaceSphere k _ x).reverse⟩

instance : IsEmpty ((eulerRTData k).Label 0) :=
  inferInstanceAs (IsEmpty PEmpty)

end DefectTQFT
