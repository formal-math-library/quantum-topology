/-
Invariance of the value of triangulations from the balls of pillows and of moves.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.MoveStar
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.PatternInvariance

/-!
# Invariance of the value

A new last vertex is put in by balls of pillows and of moves, and read backwards taken out.  As
three patterns of moves on two tetrahedra give all, the balls of pillows and of these three
patterns give invariance under all moves, and with it under all changes of triangulation, order
and gauge.

## Main results

* `DefectTQFT.SurgeryHQFT.isChangeInvariant_triangulationValue`: the invariance.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR Function Set
open StateSum (IsFlatOn)
open DefectTQFT.Away (Agree transfer)
open scoped Manifold ContDiff

universe w' v

noncomputable section

namespace DefectTQFT

namespace SurgeryHQFT

variable {k : Type v} [Field k] [IsAlgClosed k] {G : Type w'} [Group G] {A : Type (v + 1)}
  [Category.{v} A] [Preadditive A] [MonoidalCategory A] [MonoidalPreadditive A]
  [RightRigidCategory A] [PivotalCategoryB A] [Linear k A] [MonoidalLinear k A] {γ : Grading G A}
  [BraidedCategory (γ.component 1).FullSubcategory]
  [RigidCategory (γ.component 1).FullSubcategory]
  {c : ∀ g, (γ.component g).FullSubcategory} {N : NeutralBraiding A}
  {hN : ∀ {Y : A}, γ.component 1 Y → N.mem Y}
  {S S' : DecoratedSurface (γ.component 1).FullSubcategory}
  {V : BordismB S.surface S'.surface}
  {θ : 𝟭 (γ.component 1).FullSubcategory ≅ 𝟭 _} {hθ : TensorCat.IsModular k θ} {D₀ : k}

/-- **Balls of pillows and of moves give invariance under all changes.**  Balls are asked for
three patterns of moves: `{1, 4}`, which starring uses, `{0, 1}` and `{3, 4}`. -/
theorem isChangeInvariant_triangulationValue (Z : RTTheory k θ D₀)
    (hD₀ : D₀ ^ 2 = TensorCat.premodularDim k θ) (hdim : ∀ g, colourDim (k := k) c g ≠ 0)
    (hpillow : ∀ (σ : Bool) (g : Fin 5 → Fin 5 → G) hg, HasPillowBall k c N hN hθ σ g hg)
    (hball₀₁ : ∀ (σ : Bool) (g : Fin 5 → Fin 5 → G) hg, HasMoveBall k c N hN hθ σ {0, 1} g hg)
    (hball₁₄ : ∀ (σ : Bool) (g : Fin 5 → Fin 5 → G) hg, HasMoveBall k c N hN hθ σ {1, 4} g hg)
    (hball₃₄ : ∀ (σ : Bool) (g : Fin 5 → Fin 5 → G) hg, HasMoveBall k c N hN hθ σ {3, 4} g hg)
    (n : ℤ) :
    IsChangeInvariant (d := 2) V.orientation
      (fun T ε h => triangulationValue c N hN V Z.map n T ε h) := by
  set val : ∀ T : TriangulationB V.carrier, (T.Simplex (2 + 1) → ℤˣ) →
      (Fin T.numVertices → Fin T.numVertices → G) → _ :=
    fun T ε h => triangulationValue c N hN V Z.map n T ε h
  have hnew : KeepsPattern V.orientation val {4} := fun p q A₀ Q e ε ε' D D' hex hadm _ hPQ _ _ _
      hbd hε hε' hag hD hD' hage =>
    triangulationValue_move_new Z hD₀ hdim hpillow hball₁₄ hex hadm
      (by rw [← hPQ, Finset.card_map, Finset.card_singleton]) hbd hε hε' hag hD hD' hage n
  have hmove : ∀ {R : Finset (Fin 5)},
      (∀ (σ : Bool) (g : Fin 5 → Fin 5 → G) hg, HasMoveBall k c N hN hθ σ R g hg) →
      KeepsPattern V.orientation val R := by
    intro R hR p q A₀ Q e ε ε' D D' hex hadm hAQ hRQ hp hq _ hbd hε hε' hag hD hD' hage
    refine triangulationValue_move_of_hasMoveBall Z hD₀ hdim (hθ := hθ) hAQ hp hq
      (fun σ g hg P hP => ?_) hex hadm hbd hε hε' hag hD hD' hage n
    obtain rfl := Finset.map_injective e (hP.trans hRQ.symm)
    exact hR σ g hg
  have hv : IsRenumberingInvariant V.orientation val :=
    ⟨fun p q ε η D D' hf hco hord hε hη hpush _ hD =>
        triangulationValue_congr c N hN Z.map hf hco hord hε hη hpush hD n,
      fun T e ε h hfix hε hε' => triangulationValue_homeomorph c N hN V Z.map e hfix hε hε'⟩
  exact hv.isChangeInvariant hnew (hmove hball₀₁) (hmove hball₁₄) (hmove hball₃₄)

end SurgeryHQFT

end DefectTQFT

end
