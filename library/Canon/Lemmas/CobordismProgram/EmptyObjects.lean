import Canon.CobordismProgram.CobordismCategory

/-!
# The cobordism category with only empty manifolds

When the bundle admits no structure on a non-empty manifold, as over the empty space, the objects
of the cobordism category are families of numbers, and any two vertices of its classifying space
span an edge.

## Main results

* `CobordismProgram.subsingleton_π₀_of_forall_cylinder_eq_empty`: the classifying space is then
  connected.
-/

open CategoryTheory Bundle HigherBord Simplicial

namespace CobordismProgram

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d : ℕ}

/-- If every object is a number with an empty manifold, the classifying space is connected. -/
theorem subsingleton_π₀_of_forall_cylinder_eq_empty
    (h : ∀ A : CobObj F E d 0, A.cylinder = ∅) :
    Subsingleton (SSet.π₀ (cobordismClassifyingSpace F E d)) := by
  refine ⟨fun p q => ?_⟩
  induction p with | mk x => ?_
  induction q with | mk y => ?_
  let a := (x.obj 0).time (ExtSimplex.vertex 0)
  let b := (y.obj 0).time (ExtSimplex.vertex 0)
  let P : CobObj F E d 1 :=
    { time := fun s => a * s.1 0 + b * s.1 1
      isSmooth_time := ⟨fun v => a * v 0 + b * v 1, (contDiff_const.mul (contDiff_apply ℝ ℝ 0)).add
        (contDiff_const.mul (contDiff_apply ℝ ℝ 1)), fun _ => rfl⟩
      cylinder := ∅
      translate_mem := fun _ _ hz => hz
      isFamily := IsStructuredFamily.empty _ }
  have hsub : Subsingleton (ExtSimplex 0) := ⟨fun s t => Subtype.ext (funext fun i => by
    have hi : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    subst hi
    simpa using s.2.trans t.2.symm)⟩
  have hext : ∀ A : CobObj F E d 0, ∀ i : Fin 2,
      A.time (ExtSimplex.vertex 0) = P.time (ExtSimplex.map (fun _ : Fin 1 => i)
        (ExtSimplex.vertex 0)) → P.pullback (fun _ : Fin 1 => i) = A := fun A i hA =>
    CobObj.ext (funext fun s => Subsingleton.elim (ExtSimplex.vertex 0) s ▸ hA.symm)
      ((h _).trans (h A).symm)
  let e : cobordismClassifyingSpace F E d _⦋1⦌ := ComposableArrows.mk₁ (𝟙 P)
  have hface : ∀ i j : Fin 2, i ≠ j → ((cobordismClassifyingSpace F E d).map
      (SimplexCategory.δ i).op e).obj 0 = P.pullback (fun _ : Fin 1 => j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
      exact congrArg (fun g => CobObj.pullback g P) (funext fun k => by fin_cases k; rfl)
  refine SSet.π₀.sound (SSet.Edge.mk e (ComposableArrows.ext₀ ((hface 1 0 (by decide)).trans
    (hext _ _ ?_))) (ComposableArrows.ext₀ ((hface 0 1 (by decide)).trans (hext _ _ ?_))))
  · show a = a * _ + b * _
    simp [ExtSimplex.map, ExtSimplex.pushforward, ExtSimplex.vertex]
  · show b = a * _ + b * _
    simp [ExtSimplex.map, ExtSimplex.pushforward, ExtSimplex.vertex]

end CobordismProgram
