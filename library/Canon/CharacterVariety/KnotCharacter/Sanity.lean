import Canon.CharacterVariety.KnotCharacter
import Canon.CharacterVariety.Character.Sanity
import Canon.CharacterVariety.LoopTraceFunction
import Canon.CharacterVariety.TraceFunctionOfLoop
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.FundamentalGroup.FreeLoopReparam
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.FundamentalGroup.SolidTorus

/-!
# Tests for the character of a representation evaluated at a knot

The value at a knot is the value of the character at every element of the fundamental group
freely homotopic to the knot, so it does not depend on the connecting path; it is the same for
the knot run backwards, for freely homotopic curves, and for two embedded circles with the same
image, so it belongs to the knot as a subset.  Conjugate representations give the same value.
Every value of a character at a group element is its value at a closed curve.  Values: `2` for
the trivial representation and for a null-homotopic knot; in the solid torus, a compact
orientable 3-manifold, the trace of the image of the generator for the core circle, which is
`5/2` for `diag(2, 1/2)`, so the core is told apart from a null-homotopic knot.
-/

namespace CharacterVariety.KnotCharacterSanity

open FundamentalGroup

variable {M : Type*} [TopologicalSpace M] [PathConnectedSpace M]

/-! ### Independence of the choices -/

/-- The element of the fundamental group used in the definition represents the curve. -/
theorem representsLoop_chosen (x₀ : M) (k : C(Circle, M)) :
    RepresentsLoop ((fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath x₀ (k 1))).symm
      (fromPath (Path.Homotopic.Quotient.mk (circleLoop k)))) k :=
  ⟨PathConnectedSpace.somePath x₀ (k 1), by rw [MulEquiv.apply_symm_apply]⟩

/-- The source's definition: the value at the knot is the value `χ_ρ(γ)` of the character at
every element `γ` of the fundamental group that is freely homotopic to the knot. -/
theorem eq_character_of_representsLoop {x₀ : M}
    (ρ : FundamentalGroup M x₀ →* Matrix.SpecialLinearGroup (Fin 2) ℂ) {k : C(Circle, M)}
    {g : FundamentalGroup M x₀} (h : RepresentsLoop g k) :
    knotCharacter ρ k = character ρ g := by
  obtain ⟨a, rfl⟩ := isConj_iff.1 ((representsLoop_chosen x₀ k).isConj h)
  exact (character_conj ρ _ a).symm

/-- The value at the knot is the trace of the matrix `ρ γ` for every `γ` freely homotopic to the
knot. -/
theorem eq_trace_of_representsLoop {x₀ : M}
    (ρ : FundamentalGroup M x₀ →* Matrix.SpecialLinearGroup (Fin 2) ℂ) {k : C(Circle, M)}
    {g : FundamentalGroup M x₀} (h : RepresentsLoop g k) :
    knotCharacter ρ k = Matrix.trace (ρ g).1 :=
  eq_character_of_representsLoop ρ h

/-- For a knot through the base point: if the curve `k` runs along the loop `p` at `x₀`, the
value at the knot is the value of the character at the class of `p`. -/
theorem eq_character_of_based {x₀ : M}
    (ρ : FundamentalGroup M x₀ →* Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : Path x₀ x₀)
    (k : C(Circle, M)) (hk : ∀ t : unitInterval, k (Circle.exp (2 * Real.pi * t)) = p t) :
    knotCharacter ρ k = character ρ (fromPath (Path.Homotopic.Quotient.mk p)) :=
  eq_character_of_representsLoop ρ (representsLoop_fromPath p k hk)

/-- Reversing the orientation of the knot does not change the value. -/
theorem reverse {x₀ : M} (ρ : FundamentalGroup M x₀ →* Matrix.SpecialLinearGroup (Fin 2) ℂ)
    {k k' : C(Circle, M)} (h : ∀ z, k' z = k z⁻¹) : knotCharacter ρ k' = knotCharacter ρ k := by
  rw [eq_character_of_representsLoop ρ (representsLoop_chosen x₀ k),
    eq_character_of_representsLoop ρ ((representsLoop_chosen x₀ k).inv h)]
  exact character_inv ρ _

/-- Freely homotopic closed curves give the same value. -/
theorem congr_homotopic {x₀ : M}
    (ρ : FundamentalGroup M x₀ →* Matrix.SpecialLinearGroup (Fin 2) ℂ) {k k' : C(Circle, M)}
    (h : k.Homotopic k') : knotCharacter ρ k = knotCharacter ρ k' := by
  rw [eq_character_of_representsLoop ρ (representsLoop_chosen x₀ k),
    eq_character_of_representsLoop ρ ((representsLoop_chosen x₀ k).of_homotopic h)]

/-- The value belongs to the knot as a subset: two embedded circles with the same image in a
Hausdorff space give the same value, whatever their parametrisations and directions. -/
theorem eq_of_range_eq [T2Space M] {x₀ : M}
    (ρ : FundamentalGroup M x₀ →* Matrix.SpecialLinearGroup (Fin 2) ℂ) {k k' : C(Circle, M)}
    (hk : Function.Injective k) (hk' : Function.Injective k')
    (h : Set.range k = Set.range k') : knotCharacter ρ k' = knotCharacter ρ k := by
  rw [eq_character_of_representsLoop ρ (representsLoop_chosen x₀ k)]
  rcases (representsLoop_chosen x₀ k).of_range_eq hk hk' h with h1 | h1
  · exact eq_character_of_representsLoop ρ h1
  · rw [eq_character_of_representsLoop ρ h1]
    exact character_inv ρ _

/-! ### Properties -/

/-- Conjugate representations give the same value at every knot. -/
theorem comp_conj {x₀ : M} (A : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (ρ : FundamentalGroup M x₀ →* Matrix.SpecialLinearGroup (Fin 2) ℂ) (k : C(Circle, M)) :
    knotCharacter ((MulAut.conj A).toMonoidHom.comp ρ) k = knotCharacter ρ k :=
  congrFun (character_comp_conj A ρ) _

/-- Every value of a character at an element of the fundamental group is its value at a closed
curve: for every `γ` there is a closed curve at which every `χ_ρ` takes the value `χ_ρ(γ)`. -/
theorem exists_forall_eq_character (x₀ : M) (g : FundamentalGroup M x₀) :
    ∃ k : C(Circle, M), ∀ ρ : FundamentalGroup M x₀ →* Matrix.SpecialLinearGroup (Fin 2) ℂ,
      knotCharacter ρ k = character ρ g := by
  obtain ⟨k, hk⟩ := exists_representsLoop_self g
  exact ⟨k, fun ρ => eq_character_of_representsLoop ρ hk⟩

/-- Link with the trace function of a closed curve on the representations: letting `ρ` vary,
the knot gives that function. -/
theorem eq_loopTraceFunction {x₀ : M}
    (ρ : FundamentalGroup M x₀ →* Matrix.SpecialLinearGroup (Fin 2) ℂ) (k : C(Circle, M)) :
    knotCharacter ρ k = loopTraceFunction x₀ k ρ :=
  rfl

/-- Link with the trace function of a closed curve on the set of characters: the value at the
knot is the value of that function at the character of `ρ`. -/
theorem eq_traceFunctionOfLoop {x₀ : M}
    (ρ : FundamentalGroup M x₀ →* Matrix.SpecialLinearGroup (Fin 2) ℂ) (k : C(Circle, M)) :
    knotCharacter ρ k = traceFunctionOfLoop x₀ k (characterMapB ρ) :=
  rfl

/-! ### Values -/

/-- The character of the trivial representation takes the value `2` at every knot. -/
theorem trivial (x₀ : M) (k : C(Circle, M)) :
    knotCharacter (1 : FundamentalGroup M x₀ →* Matrix.SpecialLinearGroup (Fin 2) ℂ) k = 2 :=
  character_trivial _

/-- Every character takes the value `2` at a constant curve. -/
theorem const {x₀ : M} (ρ : FundamentalGroup M x₀ →* Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (a : M) : knotCharacter ρ (ContinuousMap.const Circle a) = 2 := by
  rw [eq_character_of_representsLoop ρ (g := 1)
    ((representsLoop_const_iff a).2 ⟨PathConnectedSpace.joined x₀ a, rfl⟩), character_one]

/-- In a compact orientable 3-manifold: in the solid torus, at the embedded core circle, the
character of the representation that sends the class of winding number one to a matrix `A`
takes the value the trace of `A`. -/
theorem solidTorus_core (x₀ : Circle × Metric.closedBall (0 : ℂ) 1)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    knotCharacter ((zpowersHom (Matrix.SpecialLinearGroup (Fin 2) ℂ) A).comp
      (CircleDisc.groupEquiv x₀).toMonoidHom) CircleDisc.core = Matrix.trace A.1 := by
  rw [eq_trace_of_representsLoop _ (representsLoop_chosen x₀ CircleDisc.core)]
  show Matrix.trace ((zpowersHom (Matrix.SpecialLinearGroup (Fin 2) ℂ) A)
    (CircleDisc.groupEquiv x₀ _)).1 = _
  rw [CircleDisc.groupEquiv_of_representsLoop_core (representsLoop_chosen x₀ CircleDisc.core),
    zpowersHom_apply, toAdd_ofAdd, zpow_one]

/-- The core of the solid torus is told apart from a null-homotopic knot: some character takes
the value `5/2` at the core, and every character takes the value `2` at a constant curve. -/
theorem solidTorus_core_ne_const (x₀ a : Circle × Metric.closedBall (0 : ℂ) 1) :
    ∃ ρ : FundamentalGroup (Circle × Metric.closedBall (0 : ℂ) 1) x₀ →*
        Matrix.SpecialLinearGroup (Fin 2) ℂ,
      knotCharacter ρ CircleDisc.core = 5 / 2 ∧
        knotCharacter ρ CircleDisc.core ≠ knotCharacter ρ (ContinuousMap.const Circle a) := by
  obtain ⟨A, hA⟩ : ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℂ, A.1 = !![2, 0; 0, 2⁻¹] :=
    ⟨⟨_, by simp [Matrix.det_fin_two_of]⟩, rfl⟩
  have h1 : Matrix.trace A.1 = 5 / 2 := by
    rw [hA, Matrix.trace_fin_two_of]
    norm_num
  refine ⟨_, (solidTorus_core x₀ A).trans h1, ?_⟩
  rw [solidTorus_core x₀ A, h1, const]
  norm_num

end CharacterVariety.KnotCharacterSanity
