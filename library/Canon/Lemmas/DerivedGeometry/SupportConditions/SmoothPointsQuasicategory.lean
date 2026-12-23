import Canon.DerivedGeometry.SmoothPoints
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothInvariance
import Canon.Lemmas.DerivedGeometry.SmoothDescent.Bridge
import Canon.Lemmas.InfinityCat.EdgeSubcomplexQuasicategory

/-!
# The affines smooth over a prestack form a quasicategory

Smooth maps of animated algebras compose, so the smooth maps between smooth points cut out a
quasicategory of the dg points.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.2, 4.1.

## Main results

* `DerivedGeometry.Prestack.δ_one_mem_smoothEdges`
* `DerivedGeometry.Prestack.quasicategory_smoothPoints`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The edges of the smooth points: smooth maps between smooth points. -/
abbrev smoothEdges (Y : Prestack k) : Set ((dgPoints Y : SSet.{u + 1}) _⦋1⦌) :=
  {e | IsSmoothPoint Y ((dgPoints.point Y).app _ ((dgPoints Y : SSet.{u + 1}).δ 1 e)) ∧
    IsSmoothPoint Y ((dgPoints.point Y).app _ ((dgPoints Y : SSet.{u + 1}).δ 0 e)) ∧
      animatedAlgebras.IsSmooth ((dgPoints.point Y ≫ Y.proj).app _ e)}

omit [Algebra ℚ k] in
/-- Edges of smooth points compose. -/
theorem δ_one_mem_smoothEdges {Y : Prestack k} (t : (dgPoints Y : SSet.{u + 1}) _⦋2⦌)
    (h₂ : (dgPoints Y : SSet.{u + 1}).δ 2 t ∈ smoothEdges Y)
    (h₀ : (dgPoints Y : SSet.{u + 1}).δ 0 t ∈ smoothEdges Y) :
    (dgPoints Y : SSet.{u + 1}).δ 1 t ∈ smoothEdges Y := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show (dgPoints Y : SSet.{u + 1}).δ 1 ((dgPoints Y : SSet.{u + 1}).δ 1 t) =
      (dgPoints Y : SSet.{u + 1}).δ 1 ((dgPoints Y : SSet.{u + 1}).δ 2 t) from
        (ConcreteCategory.congr_hom ((dgPoints Y : SSet.{u + 1}).δ_comp_δ_self (i := (1 : Fin 2))) t)]
    exact h₂.1
  · rw [show (dgPoints Y : SSet.{u + 1}).δ 0 ((dgPoints Y : SSet.{u + 1}).δ 1 t) =
      (dgPoints Y : SSet.{u + 1}).δ 0 ((dgPoints Y : SSet.{u + 1}).δ 0 t) from
        (ConcreteCategory.congr_hom ((dgPoints Y : SSet.{u + 1}).δ_comp_δ_self (i := (0 : Fin 2))) t).symm]
    exact h₀.2.1
  · let π := dgPoints.point Y ≫ Y.proj
    let A := animatedAlgebras k
    let T := π.app _ t
    have hnat : ∀ i : Fin 3, A.δ i T = π.app _ ((dgPoints Y : SSet.{u + 1}).δ i t) := fun i =>
      (NatTrans.naturality_apply π (SimplexCategory.δ i).op t).symm
    refine (congrArg animatedAlgebras.IsSmooth (hnat 1)).mp ?_
    exact animatedAlgebras.IsSmooth.comp
      (e₀₁ := Edge.mk (A.δ 2 T) rfl rfl)
      (e₁₂ := Edge.mk (A.δ 0 T)
        (ConcreteCategory.congr_hom (A.δ_comp_δ (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _)) T).symm
        rfl)
      (e₀₂ := Edge.mk (A.δ 1 T)
        (ConcreteCategory.congr_hom (A.δ_comp_δ_self (i := (1 : Fin 2))) T)
        (ConcreteCategory.congr_hom (A.δ_comp_δ_self (i := (0 : Fin 2))) T).symm)
      (Edge.CompStruct.mk T rfl rfl rfl) ((congrArg animatedAlgebras.IsSmooth (hnat 2)).mpr h₂.2.2)
      ((congrArg animatedAlgebras.IsSmooth (hnat 0)).mpr h₀.2.2)

/-- The affines smooth over a prestack, with the smooth maps, form a quasicategory. -/
theorem quasicategory_smoothPoints (Y : Prestack k) :
    Quasicategory (smoothPoints Y : SSet.{u + 1}) :=
  have := quasicategory_dgPoints Y
  InfinityCat.quasicategory_edgeSubcomplex (smoothEdges Y) δ_one_mem_smoothEdges

end DerivedGeometry.Prestack
