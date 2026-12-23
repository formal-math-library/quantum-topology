import Canon.Bridge.Proofs.InfinityCat.SingularHomotopyEquiv
import Canon.InfinityCat.NerveHomotopy

/-!
# Contractible nerves of preorders

## Main results

* `SSet.isWeakEquivalence_terminalFrom_nerve_of_choice`: a preorder with a monotone function below
  the identity and below a fixed element has a weakly contractible nerve.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Limits

universe w

noncomputable section

namespace SSet

/-- A category with at most one arrow between two objects in which the objects below a monotone
choice map naturally to the identity and to a fixed object has a weakly contractible nerve. -/
theorem isWeakEquivalence_terminalFrom_nerve_of_choice {D : Type w} [Category.{w} D]
    [Quiver.IsThin D] (G : D → D) (d : D) (hid : ∀ X, Nonempty (G X ⟶ X))
    (hd : ∀ X, Nonempty (G X ⟶ d)) (hmap : ∀ {X Y}, (X ⟶ Y) → Nonempty (G X ⟶ G Y)) :
    Canon.IsWeakEquivalence (terminal.from (CategoryTheory.nerve D)) := by
  let R : D ⥤ D :=
    { obj := G
      map := fun f ↦ (hmap f).some
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  let η : R ⟶ 𝟭 D :=
    { app := fun X ↦ (hid X).some, naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
  let ε : R ⟶ (Functor.const D).obj d :=
    { app := fun X ↦ (hd X).some, naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
  let f : CategoryTheory.nerve D ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  let g : Δ[0] ⟶ CategoryTheory.nerve D := yonedaEquiv.symm (nerveEquiv.symm d)
  have hfg : f ≫ g = nerveMap ((Functor.const D).obj d) := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _
  have key : Canon.IsWeakEquivalence f := by
    intro Z _
    refine Function.bijective_iff_has_inverse.2
      ⟨SSet.mapπ₀ ((MonoidalClosed.pre g).app Z), ?_, ?_⟩
    · refine Canon.π₀_ihom_induction fun v ↦ ?_
      rw [Canon.mapπ₀_pre_ihomVertex,
        Canon.mapπ₀_pre_ihomVertex, ← Category.assoc,
        stdSimplex.isTerminalObj₀.hom_ext (g ≫ f) (𝟙 _), Category.id_comp]
    · refine Canon.π₀_ihom_induction fun v ↦ ?_
      rw [Canon.mapπ₀_pre_ihomVertex,
        Canon.mapπ₀_pre_ihomVertex, ← Category.assoc, hfg]
      refine (Canon.π₀_ihomVertex_eq (InfinityCat.nerveHomotopy ε ≫ v)
        (by rw [InfinityCat.ι₀_nerveHomotopy_assoc]) (by rw [InfinityCat.ι₁_nerveHomotopy_assoc]
        )).symm.trans (Canon.π₀_ihomVertex_eq
          (InfinityCat.nerveHomotopy η ≫ v) (by rw [InfinityCat.ι₀_nerveHomotopy_assoc]) ?_)
      rw [InfinityCat.ι₁_nerveHomotopy_assoc]
      rfl
  have := key.comp (Canon.IsWeakEquivalence.of_isIso
    (stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal).hom)
  rwa [Subsingleton.elim (f ≫ _) (terminal.from _)] at this

end SSet
