/-
The operations of a functor on two presentations agree.
-/
import Canon.DefectTQFT.Gray.Evaluation
import Canon.Lemmas.DefectTQFT.Gray.Realise.PresentationIndependence

/-!
# The values of a functor on two presentations

A monoidal functor carries the isomorphisms between the spheres of two presentations to linear
isomorphisms of the spaces of 3-morphisms under which every operation of the one is that of the
other, so that either presentation gives the limit over all choices.

## Main results

* `DefectTQFT.Presentation.exists_hom₃Equiv`.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace DefectTQFT

universe v u

open TensorValue

variable {D : DefectData.{u} 3} {A : AdjacencyReading D}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G}

/-- A morphism that carries a morphism with two sources to another one carries its values to the
values of the other. -/
theorem TensorValue.map_bilin_eq {k : Type v} [Field k] (Z : DefectObj D ⥤ ModuleCat.{v} k)
    [Z.Monoidal] {M M' N N' T T' : DefectObj D} {m : M ⊗ N ⟶ T} {m' : M' ⊗ N' ⟶ T'}
    {e : T ⟶ T'} {e₁ : M ⟶ M'} {e₂ : N ⟶ N'} (h : m ≫ e = (e₁ ⊗ₘ e₂) ≫ m') (φ : Z.obj M)
    (ψ : Z.obj N) :
    Z.map e (bilin Z m φ ψ) = bilin Z m' (Z.map e₁ φ) (Z.map e₂ ψ) :=
  (bilin_comp Z _ _ φ ψ).symm.trans
    ((congrArg (fun m => bilin Z m φ ψ) h).trans (bilin_tensorHom Z _ _ _ φ ψ))

/-- A monoidal functor gives the spaces of 3-morphisms of two presentations linearly isomorphic
with all their operations. -/
theorem Presentation.exists_hom₃Equiv (P P' : Presentation glyph) (hglyph : glyph.IsLineOrFold)
    {k : Type v} [Field k] (Z : DefectObj D ⥤ ModuleCat.{v} k) [Z.Monoidal] :
    ∃ e : ∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X Y : StepSequence G f g),
        Z.obj (P.sphere X Y) ≃ₗ[k] Z.obj (P'.sphere X Y),
      (∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X : StepSequence G f g),
        e X X ((P.cellOperations Z).id₃ X) = (P'.cellOperations Z).id₃ X) ∧
      (∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X Y W : StepSequence G f g)
        (φ : Z.obj (P.sphere X Y)) (ψ : Z.obj (P.sphere Y W)),
        e X W ((P.cellOperations Z).comp₃ φ ψ) =
          (P'.cellOperations Z).comp₃ (e X Y φ) (e Y W ψ)) ∧
      (∀ {a b : A.data.D3} {f g h : SurfaceWord A.data a b} (X X' : StepSequence G f g)
        (Y Y' : StepSequence G g h) (φ : Z.obj (P.sphere X X')) (ψ : Z.obj (P.sphere Y Y')),
        e (X.comp Y) (X'.comp Y') ((P.cellOperations Z).hcomp₃ φ ψ) =
          (P'.cellOperations Z).hcomp₃ (e X X' φ) (e Y Y' ψ)) ∧
      (∀ {a b c : A.data.D3} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
        (X X' : StepSequence G f f') (Y Y' : StepSequence G g g')
        (φ : Z.obj (P.sphere X X')) (ψ : Z.obj (P.sphere Y Y')),
        e (X.box Y) (X'.box Y') ((P.cellOperations Z).box₃ φ ψ) =
          (P'.cellOperations Z).box₃ (e X X' φ) (e Y Y' ψ)) ∧
      ∀ {a b c : A.data.D3} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
        (X : StepSequence G f f') (Y : StepSequence G g g'),
        e _ _ ((P.cellOperations Z).tensorator X Y) = (P'.cellOperations Z).tensorator X Y := by
  obtain ⟨e, hid, hv, hh, hb, hc⟩ := P.exists_sphereIso P' hglyph
  exact ⟨fun X Y => (Z.mapIso (e X Y)).toLinearEquiv,
    fun X => (vec_comp Z _ _).symm.trans (congrArg (vec Z) (hid X)),
    fun X Y W φ ψ => TensorValue.map_bilin_eq Z (hv X Y W) φ ψ,
    fun X X' Y Y' φ ψ => TensorValue.map_bilin_eq Z (hh X X' Y Y') φ ψ,
    fun X X' Y Y' φ ψ => TensorValue.map_bilin_eq Z (hb X X' Y Y') φ ψ,
    fun X Y => (vec_comp Z _ _).symm.trans (congrArg (vec Z) (hc X Y))⟩

end DefectTQFT

end
