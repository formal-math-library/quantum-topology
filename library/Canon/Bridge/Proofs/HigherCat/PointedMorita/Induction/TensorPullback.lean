import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.Cartesian

/-!
# Squares of homotopy cartesian squares

The product of a homotopy cartesian square of Kan complexes with itself is homotopy cartesian:
`HigherCat.Bridge.isHomotopyPullback_tensorHom`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat.Bridge

open NUpleSimplicialSpace

/-- Squares of a homotopy cartesian square of Kan complexes are homotopy cartesian. -/
theorem isHomotopyPullback_tensorHom {W X Y Z : SSet.{u}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} [SSet.KanComplex W] [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z]
    (h : IsHomotopyPullback a b f g) :
    IsHomotopyPullback (a ⊗ₘ a) (b ⊗ₘ b) (f ⊗ₘ f) (g ⊗ₘ g) := by
  let c : ∀ K : SSet.{u}, K ⊗ K ⟶ (vertexPower.obj (op ⦋1⦌)).obj K := fun K =>
    vertexPower.lift (op ⦋1⦌) fun v : Fin 2 => ![fst K K, snd K K] v
  have hc : ∀ {K L : SSet.{u}} (k : K ⟶ L),
      (k ⊗ₘ k) ≫ c L = c K ≫ (vertexPower.obj (op ⦋1⦌)).map k := fun {K L} k =>
    vertexPower.hom_ext fun (v : Fin 2) => by fin_cases v <;> rfl
  have iso : ∀ K, IsWeakEquivalence (c K) := fun K => by
    have : IsIso (c K) := by
      refine ⟨lift (vertexPower.π (op ⦋1⦌) _ (0 : Fin 2)) (vertexPower.π (op ⦋1⦌) _ (1 : Fin 2)),
        ?_, ?_⟩
      · exact CartesianMonoidalCategory.hom_ext _ _ rfl rfl
      · refine vertexPower.hom_ext fun (v : Fin 2) => ?_
        fin_cases v <;> rfl
    exact isWeakEquivalence_of_isIso _
  have := kanComplex_vertexPower (op ⦋1⦌) X
  have := kanComplex_vertexPower (op ⦋1⦌) Y
  have := kanComplex_vertexPower (op ⦋1⦌) Z
  have wv : (vertexPower.obj (op ⦋1⦌)).map a ≫ (vertexPower.obj (op ⦋1⦌)).map f =
      (vertexPower.obj (op ⦋1⦌)).map b ≫ (vertexPower.obj (op ⦋1⦌)).map g := by
    rw [← Functor.map_comp, h.w, Functor.map_comp]
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (iso W) (iso X) (iso Y) (iso Z) (hc a)
    (hc b) (hc f) (hc g) ?_ wv).2 (.of_isWeakEquivalence_lift wv
      (isWeakEquivalence_lift_vertexPower_map _ h.isWeakEquivalence_lift wv))
  rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h.w]

end HigherCat.Bridge
