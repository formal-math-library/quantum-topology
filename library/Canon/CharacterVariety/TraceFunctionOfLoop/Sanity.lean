import Canon.CharacterVariety.TraceFunctionOfLoop
import Canon.CharacterVariety.Character.Sanity
import Canon.CharacterVariety.LoopTraceFunction
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.FundamentalGroup.GreatCircleDual

/-!
# Tests for the trace function of a loop on the set of characters

The trace function of a closed curve is the trace function of every element of the fundamental
group that represents the curve, so it does not depend on the connecting path; for a loop at the
base point it is the trace function of its class, and every trace function of a group element
arises from a closed curve.  It depends only on the free homotopy class of the curve and not on
its direction.  At the character of a representation its value is the value of the trace
function of the curve on representations.  Values: `2` for a constant curve; on the circle, the
trace of the image of the generator for the curve that winds once; in the complement of a great
circle of the 3-sphere, an open solid torus, `5/2` for the core circle at the character of the
representation sending the generator to `diag(2, 1/2)`.
-/

namespace CharacterVariety.TraceFunctionOfLoopSanity

open FundamentalGroup

variable {M : Type*} [TopologicalSpace M] [PathConnectedSpace M]

/-! ### Independence of the choices -/

/-- The element of the fundamental group used in the definition represents the curve. -/
theorem representsLoop_chosen (x₀ : M) (c : C(Circle, M)) :
    RepresentsLoop ((fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath x₀ (c 1))).symm
      (fromPath (Path.Homotopic.Quotient.mk (circleLoop c)))) c :=
  ⟨PathConnectedSpace.somePath x₀ (c 1), by rw [MulEquiv.apply_symm_apply]⟩

/-- The trace function of a closed curve is the trace function `t_γ` of every element `γ` of the
fundamental group that represents the curve, that is, is freely homotopic to it. -/
theorem eq_traceFunction_of_representsLoop {x₀ : M} {c : C(Circle, M)}
    {g : FundamentalGroup M x₀} (h : RepresentsLoop g c) :
    traceFunctionOfLoop x₀ c = traceFunction g := by
  obtain ⟨a, rfl⟩ := isConj_iff.1 ((representsLoop_chosen x₀ c).isConj h)
  exact (traceFunction_conj _ a).symm

/-- The connecting path is no choice: for every path `q` from the base point to the point `c 1`
of the curve, the trace function of `c` is the trace function of the class of the loop that
runs along `q`, once around `c`, and back along `q`. -/
theorem eq_traceFunction_of_path {x₀ : M} (c : C(Circle, M)) (q : Path x₀ (c 1)) :
    traceFunctionOfLoop x₀ c = traceFunction ((fundamentalGroupMulEquivOfPath q).symm
      (fromPath (Path.Homotopic.Quotient.mk (circleLoop c)))) :=
  eq_traceFunction_of_representsLoop ⟨q, by rw [MulEquiv.apply_symm_apply]⟩

/-- The value at the character of `ρ` is the trace of `ρ g` for every `g` representing the
curve. -/
theorem apply_characterMapB {x₀ : M} {c : C(Circle, M)} {g : FundamentalGroup M x₀}
    (h : RepresentsLoop g c)
    (ρ : FundamentalGroup M x₀ →* Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    traceFunctionOfLoop x₀ c (characterMapB ρ) = Matrix.trace (ρ g).1 := by
  rw [eq_traceFunction_of_representsLoop h]
  rfl

/-- The trace function of a loop at the base point: for a loop `p` at `x₀` and a closed curve
`c` that runs along `p`, the trace function of `c` is the trace function of the class of `p`. -/
theorem eq_traceFunction_of_based {x₀ : M} (p : Path x₀ x₀) (c : C(Circle, M))
    (hc : ∀ t : unitInterval, c (Circle.exp (2 * Real.pi * t)) = p t) :
    traceFunctionOfLoop x₀ c = traceFunction (fromPath (Path.Homotopic.Quotient.mk p)) :=
  eq_traceFunction_of_representsLoop (representsLoop_fromPath p c hc)

/-- Every trace function of an element of the fundamental group is the trace function of a
closed curve. -/
theorem exists_eq_traceFunction (x₀ : M) (g : FundamentalGroup M x₀) :
    ∃ c : C(Circle, M), traceFunctionOfLoop x₀ c = traceFunction g := by
  obtain ⟨c, hc⟩ := exists_representsLoop_self g
  exact ⟨c, eq_traceFunction_of_representsLoop hc⟩

/-! ### Properties -/

/-- Freely homotopic closed curves have the same trace function. -/
theorem congr_homotopic (x₀ : M) {c c' : C(Circle, M)} (h : c.Homotopic c') :
    traceFunctionOfLoop x₀ c = traceFunctionOfLoop x₀ c' := by
  rw [eq_traceFunction_of_representsLoop (representsLoop_chosen x₀ c),
    eq_traceFunction_of_representsLoop ((representsLoop_chosen x₀ c).of_homotopic h)]

/-- A closed curve and the same curve run backwards have the same trace function: the trace
function belongs to the curve without a direction. -/
theorem reverse (x₀ : M) {c c' : C(Circle, M)} (h : ∀ z, c' z = c z⁻¹) :
    traceFunctionOfLoop x₀ c' = traceFunctionOfLoop x₀ c := by
  rw [eq_traceFunction_of_representsLoop (representsLoop_chosen x₀ c),
    eq_traceFunction_of_representsLoop ((representsLoop_chosen x₀ c).inv h)]
  exact traceFunction_inv _

/-- Link with the trace function of a closed curve on the representations: the value at the
character of `ρ` is the value at `ρ` of that function. -/
theorem apply_characterMapB_eq_loopTraceFunction (x₀ : M) (c : C(Circle, M))
    (ρ : FundamentalGroup M x₀ →* Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    traceFunctionOfLoop x₀ c (characterMapB ρ) = loopTraceFunction x₀ c ρ :=
  rfl

/-! ### Values -/

/-- The trace function of a constant curve is the constant `2`. -/
theorem const (x₀ a : M) : traceFunctionOfLoop x₀ (ContinuousMap.const Circle a) = 2 := by
  rw [eq_traceFunction_of_representsLoop (g := 1)
    ((representsLoop_const_iff a).2 ⟨PathConnectedSpace.joined x₀ a, rfl⟩), traceFunction_one]

/-- On the circle: at the character of the representation that sends the class of winding
number one to a matrix `A`, the curve that winds once has trace function value the trace of
`A`. -/
theorem circle_id (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    traceFunctionOfLoop (1 : Circle) (ContinuousMap.id Circle)
        (characterMapB ((zpowersHom (Matrix.SpecialLinearGroup (Fin 2) ℂ) A).comp
          (Circle.fundamentalGroupEquiv 1).toMonoidHom)) = Matrix.trace A.1 := by
  have h := (Circle.representsLoop_iff (ContinuousMap.id Circle) _).1
    (representsLoop_chosen (1 : Circle) (ContinuousMap.id Circle))
  rw [Circle.degree_id] at h
  show Matrix.trace ((zpowersHom (Matrix.SpecialLinearGroup (Fin 2) ℂ) A)
    (Circle.fundamentalGroupEquiv 1 _)).1 = _
  rw [h, zpowersHom_apply, toAdd_ofAdd, zpow_one]

/-- In a 3-manifold: in the complement of a great circle of the 3-sphere, an open solid torus,
the trace function of the core circle `z ↦ (0, 0, re z, im z)` takes, at the character of the
representation that sends the class of winding number one to a matrix `A`, the value the trace
of `A`.  The great circle is the unknot, and the core circle is isotopic in the complement to a
meridian of it, so this is the function that the source writes `t_{1/0}`, for the unknot. -/
theorem greatCircle_core (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    traceFunctionOfLoop (Sphere3.ofCircle 1) Sphere3.ofCircle
        (characterMapB ((zpowersHom (Matrix.SpecialLinearGroup (Fin 2) ℂ) A).comp
          (Sphere3.fundamentalGroupGreatCircleCompl (Sphere3.ofCircle 1)).toMonoidHom)) =
      Matrix.trace A.1 := by
  rw [apply_characterMapB (representsLoop_circleClass Sphere3.ofCircle)]
  show Matrix.trace ((zpowersHom (Matrix.SpecialLinearGroup (Fin 2) ℂ) A)
    (Sphere3.fundamentalGroupGreatCircleCompl (Sphere3.ofCircle 1)
      (fromPath (Path.Homotopic.Quotient.mk (circleLoop Sphere3.ofCircle))))).1 = _
  rw [Sphere3.fundamentalGroupGreatCircleCompl_circleLoop_ofCircle, zpowersHom_apply, toAdd_ofAdd,
    zpow_one]

/-- The trace function of the core circle of that solid torus is not constant: it takes the
value `5/2` at the character of the representation sending the class of winding number one to
`diag(2, 1/2)`, so it is not the trace function of a constant curve. -/
theorem greatCircle_core_ne_const :
    traceFunctionOfLoop (Sphere3.ofCircle 1) Sphere3.ofCircle ≠
      traceFunctionOfLoop (Sphere3.ofCircle 1)
        (ContinuousMap.const Circle (Sphere3.ofCircle 1)) := by
  obtain ⟨A, hA⟩ : ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℂ, A.1 = !![2, 0; 0, 2⁻¹] :=
    ⟨⟨_, by simp [Matrix.det_fin_two_of]⟩, rfl⟩
  intro h
  have h1 := congrFun h (characterMapB ((zpowersHom (Matrix.SpecialLinearGroup (Fin 2) ℂ) A).comp
    (Sphere3.fundamentalGroupGreatCircleCompl (Sphere3.ofCircle 1)).toMonoidHom))
  rw [greatCircle_core, const, hA, Matrix.trace_fin_two_of] at h1
  norm_num at h1

end CharacterVariety.TraceFunctionOfLoopSanity
