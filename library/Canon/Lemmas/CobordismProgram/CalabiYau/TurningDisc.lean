import Canon.Bordism.Higher.FramedAction
import Canon.Lemmas.CobordismProgram.CalabiYau.DiscModel
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# A disc turning by half a turn

Over a point with the trivial plane bundle the orthogonal group moves the structures of the
bordisms.  Moving that of the model disc by the rotations of angles from `0` to `π` gives an edge
of round discs from this disc to the one with the opposite frame: the space of round discs is not
discrete.

## Main definitions

* `CobordismProgram.turningDisc`: this edge.

## Main results

* `CobordismProgram.turningDisc_ends_ne`: its ends are different discs.
-/

open CategoryTheory Opposite Simplicial Bundle HigherBord HigherCat Set

noncomputable section

namespace CobordismProgram

/-- The rotation by an angle. -/
def turnMatrix (θ : ℝ) : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨!![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ], by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      nlinarith [Real.sin_sq_add_cos_sq θ]⟩

/-- The angles from `0` at the first vertex to `π` at the second. -/
def halfTurn : C(ExtSimplex 1, Matrix.orthogonalGroup (Fin 2) ℝ) :=
  ⟨fun s => turnMatrix (Real.pi * s.1 1), by
    refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
    have h : Continuous fun s : ExtSimplex 1 => Real.pi * s.1 1 :=
      continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val)
    fin_cases i <;> fin_cases j <;> simp [turnMatrix] <;> fun_prop⟩

/-- An orthogonal matrix keeps orthonormal families. -/
theorem orthonormal_orthogonalLinearEquiv (g : Matrix.orthogonalGroup (Fin 2) ℝ)
    {b : Fin 2 → EuclideanSpace ℝ (Fin 2)} (hb : Orthonormal ℝ b) :
    Orthonormal ℝ fun i => orthogonalLinearEquiv g (b i) := by
  rw [orthonormal_iff_ite] at hb ⊢
  intro i j
  rw [← hb i j, orthogonalLinearEquiv_apply, orthogonalLinearEquiv_apply,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
    (Matrix.mem_orthogonalGroup_iff' _ _).1 g.2, Matrix.vecMul_one]

/-- The model disc over a point with the trivial plane bundle. -/
def pointDisc : (roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}) _⦋0⦌ :=
  modelDisc PUnit.unit (EuclideanSpace.basisFun (Fin 2) ℝ)

/-- The constant edge at the model disc. -/
def constantDisc : (roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}) _⦋1⦌ :=
  (roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}).map
    (SimplexCategory.σ (0 : Fin 1)).op pointDisc

/-- The turned structures keep the noncompact part. -/
theorem isNoncompactTuple_rotate {m l : ℕ} {k : Fin 2 → ℕ}
    {p : StableStrTuple (EuclideanSpace ℝ (Fin 2))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) 2 2 m k l}
    (hp : IsNoncompactTuple p) (γ : C(ExtSimplex l, Matrix.orthogonalGroup (Fin 2) ℝ)) :
    IsNoncompactTuple (p.rotate γ) := by
  intro β s lo hi hle x hx
  have e : cellFibre (p.rotate γ).1.1 ((p.rotate γ).1.2 β) s lo hi =
      cellFibre p.1.1 (p.1.2 β) s lo hi := by
    ext y
    refine and_congr ⟨?_, ?_⟩ Iff.rfl
    · rintro ⟨_, ⟨z, hz, rfl⟩, h⟩
      exact ⟨z, hz, h⟩
    · rintro ⟨z, hz, h⟩
      exact ⟨_, ⟨z, hz, rfl⟩, h⟩
  rw [e] at hx ⊢
  exact hp β s lo hi hle x hx

/-- The edge of discs turning by half a turn. -/
def turningDisc : (roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}) _⦋1⦌ :=
  ⟨⟨StableStrTuple.rotate halfTurn constantDisc.1.1,
    isNoncompactTuple_rotate constantDisc.1.2 halfTurn⟩, constantDisc.2.1, fun s => by
    obtain ⟨v, c, x, b, hv, hc, hb, h⟩ := constantDisc.2.2 s
    refine ⟨v, c, x, fun i => orthogonalLinearEquiv (halfTurn s) (b i), hv, hc,
      orthonormal_orthogonalLinearEquiv _ hb, fun z hz => ⟨?_, ?_⟩⟩
    · rintro ⟨z₀, hz₀, rfl⟩
      obtain ⟨w, a, hw, rfl⟩ := (h z₀ hz).1 hz₀
      refine ⟨w, a, hw, ?_⟩
      simp [GraphInf.post, roundPoint, rotateTotal, map_add, map_smul]
    · rintro ⟨w, a, hw, rfl⟩
      refine ⟨roundPoint _ v c x b s w a, (h _ rfl).2 ⟨w, a, hw, rfl⟩, ?_⟩
      simp [GraphInf.post, roundPoint, rotateTotal, map_add, map_smul]⟩

/-- The two ends of the turning disc are different discs. -/
theorem turningDisc_ends_ne :
    (roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}).map
        (SimplexCategory.δ (1 : Fin 2)).op turningDisc ≠
      (roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}).map
        (SimplexCategory.δ (0 : Fin 2)).op turningDisc := by
  intro h
  let e : OrthonormalBasis (Fin 2) ℝ
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2)) PUnit.unit) :=
    EuclideanSpace.basisFun (Fin 2) ℝ
  let s : ExtSimplex 0 := ExtSimplex.vertex 0
  let z := roundPoint (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) coordPair ![1, 0]
    PUnit.unit e s 0 ![1, 0]
  have hmem : z ∈ ((roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}).map
        (SimplexCategory.δ (1 : Fin 2)).op turningDisc).1.1.1.2 (0 : Fin 1) := by
    refine ⟨GraphInf.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom z,
      (mem_discTuple_iff PUnit.unit e 0 _).2 ⟨_, 0, ![1, 0], by norm_num, rfl⟩, ?_⟩
    have hs : (ExtSimplex.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom s).1 1 = 0 := by
      simp [s, ExtSimplex.map, ExtSimplex.pushforward, ExtSimplex.vertex, Finset.sum_filter,
        show (SimplexCategory.δ (1 : Fin 2)).toOrderHom 0 = (0 : Fin 2) from rfl]
    refine Prod.ext rfl ?_
    show rotateTotal _ (_, _) = z.2
    simp [z, roundPoint, rotateTotal, halfTurn, hs, turnMatrix, orthogonalLinearEquiv_apply,
      GraphInf.map, TotalInf.map]
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [e, Matrix.vecHead, Matrix.vecTail]
  rw [h] at hmem
  obtain ⟨z₀, hz₀, hz⟩ := hmem
  obtain ⟨t, w, a, -, he⟩ := (mem_discTuple_iff PUnit.unit e 0 _).1 hz₀
  have hs : (ExtSimplex.map (SimplexCategory.δ (0 : Fin 2)).toOrderHom s).1 1 = 1 := by
    simp [s, ExtSimplex.map, ExtSimplex.pushforward, ExtSimplex.vertex, Finset.sum_filter,
      show (SimplexCategory.δ (0 : Fin 2)).toOrderHom 0 = (1 : Fin 2) from rfl]
  have h1 := congrArg (fun q => q.1.2.1 0) he
  have h2 := congrArg (fun q => q.2.2 0) he
  have h3 := congrArg (fun q => q.1.2.1 0) hz
  have h4 := congrArg (fun q => q.2.2 0) hz
  have h5 := congrArg (fun q => (q.1.1.2.2).1 1) hz
  simp [z, e, roundPoint, coordPair, GraphInf.map, TotalInf.map, GraphInf.post, rotateTotal,
    halfTurn, turnMatrix, orthogonalLinearEquiv_apply] at h1 h2 h3 h4 h5
  rw [h5, hs, mul_one, Real.cos_pi, Real.sin_pi] at h4
  simp [Matrix.vecHead, Matrix.vecTail] at h4
  linarith

end CobordismProgram
