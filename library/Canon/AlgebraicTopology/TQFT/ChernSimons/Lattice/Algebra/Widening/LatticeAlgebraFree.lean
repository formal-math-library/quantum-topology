import Canon.AlgebraicTopology.TQFT.ChernSimons.Lattice.Algebra


noncomputable section

namespace LatticeAlgebraFreeWidening

open TensorProduct

def loopCil : CiliatedGraph Unit Bool where
  reverse := not
  reverse_reverse := by decide
  reverse_ne := by decide
  target _ := ()
  next := Equiv.swap false true
  target_next := by decide
  sameCycle := by decide
  finite_links := inferInstance
  finite_vertices := inferInstance
  marked := ∅
  marked_face _ := Iff.rfl
  markedVertices := ∅
  target_ne_markedVertices _ _ := False.elim
  marked_eq_empty := rfl
  markedVertices_eq_empty := rfl
  cilium := {c | c = false}
  exists_cilium := by decide
  cilium_unique := by decide

theorem latticeAlgebra_one_eq_zero :
    (1 : loopCil.LatticeAlgebra ℚ (fun _ : Unit => Unit) (1 : ℚ ⊗[ℚ] ℚ)
      (fun _ _ => Algebra.ofId ℚ _) 0 (fun _ _ _ _ _ => 0)) = 0 := by
  set m := RingQuot.mkAlgHom ℚ (loopCil.latticeRel ℚ (fun _ : Unit => Unit) (1 : ℚ ⊗[ℚ] ℚ)
    (fun _ _ => Algebra.ofId ℚ _) 0 (fun _ _ _ _ _ => 0)) with hm
  have h3 := RingQuot.mkAlgHom_rel ℚ (s := loopCil.latticeRel ℚ (fun _ : Unit => Unit)
    (1 : ℚ ⊗[ℚ] ℚ) (fun _ _ => Algebra.ofId ℚ _) 0 (fun _ _ _ _ _ => 0))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨true, (), (), ((), ()), ((), ()), rfl, rfl⟩))))))
  have h4 := RingQuot.mkAlgHom_rel ℚ (s := loopCil.latticeRel ℚ (fun _ : Unit => Unit)
    (1 : ℚ ⊗[ℚ] ℚ) (fun _ _ => Algebra.ofId ℚ _) 0 (fun _ _ _ _ _ => 0))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨true, (), (), (), Or.inl rfl, rfl⟩)))))))
  rw [← hm] at h3 h4
  simp only [Matrix.kroneckerMap_apply, Matrix.of_apply, map_mul, Pi.zero_apply,
    Finsupp.support_zero, Finset.sum_empty, Matrix.zero_apply, map_zero] at h3
  simp only [Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton, map_mul,
    Matrix.one_apply_eq, map_one] at h4
  set u := m (FreeAlgebra.ι ℚ (Sum.inl (true, ⟨(), (), ()⟩)))
  set v := m (FreeAlgebra.ι ℚ (Sum.inl (loopCil.reverse true, ⟨(), (), ()⟩)))
  have hu : u = 0 := by
    calc u = u * (u * v) := by rw [h4, mul_one]
      _ = u * u * v := (mul_assoc u u v).symm
      _ = 0 := by rw [h3, zero_mul]
  calc (1 : loopCil.LatticeAlgebra ℚ (fun _ : Unit => Unit) (1 : ℚ ⊗[ℚ] ℚ)
        (fun _ _ => Algebra.ofId ℚ _) 0 (fun _ _ _ _ _ => 0)) = u * v := h4.symm
    _ = 0 := by rw [hu, zero_mul]

end LatticeAlgebraFreeWidening
