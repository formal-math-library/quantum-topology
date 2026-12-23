/-
Primitive elements of the enveloping algebra of the Drinfeld–Kohno Lie algebra.
-/
import Canon.Lemmas.ChordDiagram.DrinfeldKohnoChords
import Canon.Algebra.Lie.UniversalEnveloping.HopfAlgebra
import Canon.Lemmas.Lie.PrimitiveElements

/-!
# Homogeneous primitive elements for the Drinfeld–Kohno Lie algebra

In characteristic zero a primitive element of the universal enveloping algebra of the
Drinfeld–Kohno Lie algebra whose chord diagram is homogeneous of degree `d` is an element of
degree `d` of that Lie algebra.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ChordDiagram.DrinfeldKohnoLieAlgebra

open TensorProduct

variable (F : Type*) [Field F] [CharZero F] {n : ℕ}

open UniversalEnvelopingAlgebra in
/-- A primitive element with homogeneous chord diagram comes from the homogeneous part of the
Lie algebra of the same degree. -/
theorem exists_mem_gradedPart_of_comul_eq {d : ℕ}
    {u : UniversalEnvelopingAlgebra F (DrinfeldKohnoLieAlgebra F n)}
    (hu : comul F _ u =
      PiTensorProduct.singleAlgHom (R := F)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra F (DrinfeldKohnoLieAlgebra F n)) 0 u +
        PiTensorProduct.singleAlgHom (R := F)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra F (DrinfeldKohnoLieAlgebra F n)) 1 u)
    (hd : UniversalEnvelopingAlgebra.lift F (toChords F n) u ∈
      HorizontalAlgebra.gradedPart F n d) :
    ∃ y ∈ gradedPart F n d, UniversalEnvelopingAlgebra.ι F y = u := by
  obtain ⟨y, rfl⟩ := mem_range_ι_of_comul_eq F _ hu
  rw [UniversalEnvelopingAlgebra.lift_ι_apply] at hd
  exact ⟨y, mem_gradedPart_of_toChords_mem F hd, rfl⟩

/-- An element that the comultiplication of the enveloping Hopf algebra takes to
`u ⊗ 1 + 1 ⊗ u`, with homogeneous chord diagram, comes from the homogeneous part of the Lie
algebra of the same degree. -/
theorem exists_mem_gradedPart_of_hopfAlgebra_comul_eq {d : ℕ}
    {u : UniversalEnvelopingAlgebra F (DrinfeldKohnoLieAlgebra F n)}
    (hu : UniversalEnvelopingAlgebra.hopfAlgebra.comul F _ u = u ⊗ₜ[F] 1 + 1 ⊗ₜ[F] u)
    (hd : UniversalEnvelopingAlgebra.lift F (toChords F n) u ∈
      HorizontalAlgebra.gradedPart F n d) :
    ∃ y ∈ gradedPart F n d, UniversalEnvelopingAlgebra.ι F y = u := by
  let U := UniversalEnvelopingAlgebra F (DrinfeldKohnoLieAlgebra F n)
  let s : Fin 2 → U →ₐ[F] ⨂[F] (_ : Fin 2), U := fun i =>
    PiTensorProduct.singleAlgHom (R := F) (A := fun _ : Fin 2 => U) i
  let φ : U ⊗[F] U →ₐ[F] ⨂[F] (_ : Fin 2), U :=
    Algebra.TensorProduct.lift (s 0) (s 1) fun a b => by
      simp only [s, commute_iff_eq, PiTensorProduct.singleAlgHom_apply,
        PiTensorProduct.tprod_mul_tprod]
      exact congrArg _ (funext fun i => by fin_cases i <;> simp)
  have hφ : φ.comp (UniversalEnvelopingAlgebra.hopfAlgebra.comul F _) =
      UniversalEnvelopingAlgebra.comul F _ :=
    UniversalEnvelopingAlgebra.hopfAlgebra.algHom_ext F _ fun x => by
      rw [AlgHom.comp_apply, UniversalEnvelopingAlgebra.hopfAlgebra.comul_ι,
        UniversalEnvelopingAlgebra.comul_apply_ι, map_add]
      simp [φ, s, UniversalEnvelopingAlgebra.legι_apply]
  refine exists_mem_gradedPart_of_comul_eq F ?_ hd
  rw [← AlgHom.congr_fun hφ u, AlgHom.comp_apply, hu, map_add]
  simp [φ, s]

end ChordDiagram.DrinfeldKohnoLieAlgebra
