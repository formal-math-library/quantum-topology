import Canon.Lemmas.BordismPresentation.StringNet.Ground.Realisation

/-!
# Decompositions of the empty surface

A decomposition of the empty surface has no cells, and the empty surface has one coloured graph.

## Main results

* `BordismPresentation.StringNets.isEmpty_cells`: there are no cells.
* `BordismPresentation.StringNets.eq_of_isEmpty`: there is one coloured graph.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u t

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} [IsEmpty S]

/-- A decomposition of the empty surface has no darts, vertices, edges or faces. -/
theorem isEmpty_cells {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
    {base : {b : F → D // ∀ f, M.face (b f) = f}} (Δ : CellDecomposition σ M base) :
    IsEmpty D ∧ IsEmpty V ∧ IsEmpty E ∧ IsEmpty F :=
  have hD : IsEmpty D := ⟨fun d => isEmptyElim (Δ.arc d 0)⟩
  ⟨hD, ⟨fun v => isEmptyElim (Δ.point v)⟩, ⟨fun e => hD.false (M.edge_surjective e).choose⟩,
    ⟨fun f => hD.false (base.1 f)⟩⟩

/-- The empty surface has one coloured graph. -/
theorem eq_of_isEmpty {U : Set S} (G G' : ColouredGraph C σ U) : G = G' := by
  have hv : ∀ H : ColouredGraph C σ U, H.numVertices = 0 := fun H =>
    Nat.eq_zero_of_not_pos fun h => isEmptyElim (H.vertex ⟨0, h⟩)
  have he : ∀ H : ColouredGraph C σ U, H.numEdges = 0 := fun H =>
    Nat.eq_zero_of_not_pos fun h => isEmptyElim (H.edge ⟨0, h⟩ 0)
  have h1 := hv G
  have h2 := hv G'
  have h3 := he G
  have h4 := he G'
  obtain ⟨⟨n, m, v, e, s, t, c, l, φ⟩, _, _, _, _, _, _, _, _, _, _, _⟩ := G
  obtain ⟨⟨n', m', v', e', s', t', c', l', φ'⟩, _, _, _, _, _, _, _, _, _, _, _⟩ := G'
  subst h1 h2 h3 h4
  obtain rfl : v = v' := funext fun x => Fin.elim0 x
  obtain rfl : e = e' := funext fun x => Fin.elim0 x
  obtain rfl : s = s' := funext fun x => Fin.elim0 x
  obtain rfl : t = t' := funext fun x => Fin.elim0 x
  obtain rfl : c = c' := funext fun x => Fin.elim0 x
  obtain rfl : l = l' := funext fun x => Fin.elim0 x
  obtain rfl : φ = φ' := funext fun x => Fin.elim0 x
  rfl

end BordismPresentation.StringNets
