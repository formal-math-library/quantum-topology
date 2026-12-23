import Canon.AlgebraicTopology.Spectrum.EInfinityRing.PowerOperation
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

open CategoryTheory Simplicial Opposite

namespace ModuliWideningHorn

def chain : (nerve (Fin 3)) _⦋2⦌ :=
  ComposableArrows.mk₂ (homOfLE (by decide : (0 : Fin 3) ≤ 1))
    (homOfLE (by decide : (1 : Fin 3) ≤ 2))

def hornToNerve : (Λ[2, 1] : SSet.{0}) ⟶ nerve (Fin 3) :=
  Λ[2, 1].ι ≫ SSet.yonedaEquiv.symm chain

def vertex (k : Fin 3) : (Λ[2, 1] : SSet.{0}) _⦋0⦌ :=
  ⟨SSet.stdSimplex.obj₀Equiv.symm k, by simp⟩

theorem horn_not_quasicategory : ¬ SSet.Quasicategory (Λ[2, 1] : SSet.{0}) := by
  intro hQ
  obtain ⟨σ, hσ⟩ := hQ.hornFilling' (n := 0) (i := 1) (𝟙 _) (by decide) (by decide)
  obtain ⟨τ, rfl⟩ := SSet.yonedaEquiv.symm.surjective σ
  have hv : ∀ k : Fin 3, τ.val k = k := fun k => by
    have h := congrArg (fun g => (g.app (op ⦋0⦌) (vertex k)).val 0) hσ
    exact h.symm
  obtain ⟨j, -, hj⟩ := (SSet.mem_horn_iff_notMem_range τ.val 1).1 τ.property
  exact hj ⟨j, hv j⟩

theorem moduli_nonempty :
    Nonempty ((SSet.moduliOfEInfinityStructures hornToNerve (2 : Fin 3)) _⦋0⦌) := by
  let F := ObjectProperty.ι (fun f : Over (2 : Fin 3) => IsIso f.hom) ⋙ Over.forget _
  let b : CategoryTheory.IsoOver (2 : Fin 3) :=
    ⟨Over.mk (𝟙 _), inferInstanceAs (IsIso (𝟙 (2 : Fin 3)))⟩
  have w : SSet.yonedaEquiv.symm (vertex 2) ≫ hornToNerve =
      SSet.yonedaEquiv.symm (nerveEquiv.symm b) ≫ nerveMap F := by
    apply SSet.yonedaEquiv.injective
    exact ComposableArrows.ext₀ rfl
  exact ⟨SSet.yonedaEquiv (Limits.pullback.lift _ _ w)⟩

theorem moduliHom_isEmpty :
    IsEmpty ((SSet.moduliOfEInfinityStructuresHom hornToNerve (vertex 0) (vertex 2)
      (homOfLE (by decide))).obj (op ⦋0⦌)) := by
  refine ⟨fun ⟨σ, hσ⟩ => ?_⟩
  let s : Δ[2] _⦋1⦌ := σ.val
  have h1 : s 1 = 2 := congrArg (fun s => s.val 0) hσ.1.1
  have h0 : s 0 = 0 := congrArg (fun s => s.val 0) hσ.1.2
  obtain ⟨j, hj1, hj⟩ := (SSet.mem_horn_iff_notMem_range s 1).1 σ.property
  fin_cases j
  · exact hj ⟨0, h0⟩
  · exact hj1 rfl
  · exact hj ⟨1, h1⟩

theorem nerve_quasicategory : SSet.Quasicategory (nerve (Fin 3)) := inferInstance

end ModuliWideningHorn
