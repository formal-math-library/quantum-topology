/-
The capping and commutativity axioms of Moore and Tachikawa exclude one another for `SL₃`.
-/
import Canon.AlgebraicGeometry.Hamiltonian.FieldTheory.Proofs.GinzburgKazhdan

/-!
# Capping and commutativity exclude one another for `SL₃`

Moore and Tachikawa ask for a functor of symmetric monoidal categories with duality, the duality
of the target being `T*G` with its two translations.  So the annulus with two incoming circles goes
to `T*G`, and they reduce the functor to a disc `U = G × S` and a trinion `W`, symmetric in its
three legs, such that gluing `U` to a leg of `W` gives `T*G`.  Composition adds the moment maps of
the two copies of the group that are glued, so the invariant cubics of the two legs of `T*SL₃` are
opposite.  By the symmetry the cubics of each two legs of `W` would be opposite wherever the third
moment is opposite to one of the disc, so all three would vanish there; but they do not.

A functor that need not preserve the duality escapes this: the annulus with two incoming circles
may go to `T*G` with one copy of the group read through the Chevalley involution.

## Main results

* `Disproofs.not_isGluingAlong_symmetric_sliceBundle`: no such trinion exists for `SL₃`.
* `Disproofs.exists_principalTriple_not_capped`: the same with the slice of a principal triple.
-/

noncomputable section

open HopfAlgebra ComplexAlgebraicGroup GarsideBaxter.MooreTachikawa
open GarsideBaxter.MooreTachikawa.SlThree
open SlThree (Lie)
open HamiltonianAlgebra (isomorphic_iff)

namespace Disproofs

/-- For an algebra of `SL₃³` symmetric in its legs, a relation between the cubics of the first two
legs modulo the moments of the last, shifted by a form, holds for all legs. -/
theorem cubicMoment_add_mem_of_symmetric {W : HamiltonianAlgebra fun _ : Fin 3 ↦ specialLinear 3}
    {σ : Equiv.Perm (Fin 3)} (hσ : W.Isomorphic (W.reindex σ)) {ν : Module.Dual ℂ Lie}
    (h : cubicMoment (W.action 0).comoment + cubicMoment (W.action 1).comoment ∈
      Ideal.span (Set.range fun ξ ↦
        (W.action 2).comoment ξ + algebraMap ℂ W.carrier (ν ξ))) :
    cubicMoment (W.action (σ 0)).comoment + cubicMoment (W.action (σ 1)).comoment ∈
      Ideal.span (Set.range fun ξ ↦
        (W.action (σ 2)).comoment ξ + algebraMap ℂ W.carrier (ν ξ)) := by
  obtain ⟨φ, -, -, hφ⟩ := isomorphic_iff.1 hσ
  let f : W.carrier →ₐ[ℂ] W.carrier := φ.toAlgHom
  have hf : ∀ i, f.toLinearMap ∘ₗ (W.action i).comoment = (W.action (σ i)).comoment :=
    fun i ↦ LinearMap.ext fun ξ ↦ hφ i ξ
  have hmem := Ideal.mem_map_of_mem f h
  rw [map_add, map_cubicMoment, map_cubicMoment, hf, hf, Ideal.map_span, ← Set.range_comp] at hmem
  convert hmem using 4 with ξ
  exact ((map_add f _ _).trans (congrArg₂ (· + ·) (hφ 2 ξ) (f.commutes _))).symm

/-- For `SL₃` no Hamiltonian algebra of `G³` symmetric in its legs gives `T*G` when the bundle of a
slice through the companions of the Jordan block is glued to its last leg. -/
theorem not_isGluingAlong_symmetric_sliceBundle {K : Set (Module.Dual ℂ Lie)}
    (hK : ∀ c, traceDual (jordanSliceMatrix c) ∈ K)
    {U : HamiltonianAlgebra fun _ : Unit ↦ specialLinear 3}
    (hU : HamiltonianAlgebra.IsSliceBundle K U)
    {W : HamiltonianAlgebra fun _ : Fin 3 ↦ specialLinear 3}
    (hW : ∀ σ : Equiv.Perm (Fin 3), W.Isomorphic (W.reindex σ))
    {T : HamiltonianAlgebra fun _ : Fin 2 ↦ specialLinear 3}
    {v : Unit ⊕ Unit ≃ Fin 2} (hT : T.IsCotangentAlong v)
    (u : {a : Fin 3 // a ≠ 2} ⊕ {b : Unit // b ≠ ()} ≃ Fin 2) :
    ¬ HamiltonianAlgebra.IsGluingAlong W U T 2 () u := by
  intro hglue
  let a : {x : Fin 3 // x ≠ 2} := ⟨0, by decide⟩
  let b : {x : Fin 3 // x ≠ 2} := ⟨1, by decide⟩
  have hab : u (.inl a) ≠ u (.inl b) := u.injective.ne (by simp [a, b])
  -- the relation for each leg and each companion
  have hrel : ∀ (σ : Equiv.Perm (Fin 3)) (c : ℂ),
      cubicMoment (W.action (σ 0)).comoment + cubicMoment (W.action (σ 1)).comoment ∈
        Ideal.span (Set.range fun ξ ↦ (W.action (σ 2)).comoment ξ +
          algebraMap ℂ W.carrier (traceDual (jordanSliceMatrix c) ξ)) := fun σ c ↦ by
    obtain ⟨ψ, hψ⟩ := exists_sliceBundle_point hU (hK c)
    refine cubicMoment_add_mem_of_symmetric (hW σ) ?_
    rw [← hψ]
    exact cubicMoment_add_mem hglue (a := a) (b := b) (cubicMoment_isCotangentAlong hT hab) ψ
  obtain ⟨g, hg⟩ := exists_negating_point
  obtain ⟨χ, ha, hb⟩ := exists_cotangent_point hT hab (s := traceDual (jordanSliceMatrix 1))
    (t := traceDual (jordanSliceMatrix (-1))) (g := g) (by simpa using hg (-1)) (hg 1)
  have h₀ := hrel (Equiv.swap 0 2) 1
  have h₁ := hrel (Equiv.swap 1 2) (-1)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
    show (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 1 = 1 from rfl,
    show (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0 = 0 from rfl] at h₀ h₁
  have key := cubicMoment_eq_of_isGluingAlong hglue (a := a) (b := b) χ (by
    rw [show cubicMoment (W.action a).comoment - cubicMoment (W.action b).comoment =
      cubicMoment (W.action 0).comoment + cubicMoment (W.action 2).comoment -
        (cubicMoment (W.action 2).comoment + cubicMoment (W.action 1).comoment) by
      simp only [a, b]; ring]
    refine sub_mem (Ideal.span_mono ?_ h₁) (Ideal.span_mono ?_ h₀)
    · rintro _ ⟨ξ, rfl⟩
      refine Or.inr ⟨ξ, ?_⟩
      dsimp only
      rw [show χ ((T.action (u (.inl b))).comoment ξ) = -(traceDual (jordanSliceMatrix (-1)) ξ) from
        LinearMap.congr_fun hb ξ, map_neg, sub_neg_eq_add]
    · rintro _ ⟨ξ, rfl⟩
      refine Or.inl ⟨ξ, ?_⟩
      dsimp only
      rw [show χ ((T.action (u (.inl a))).comoment ξ) = -(traceDual (jordanSliceMatrix 1) ξ) from
        LinearMap.congr_fun ha ξ, map_neg, sub_neg_eq_add])
  have hdet : ∀ c, (jordanSliceMatrix c).det = 216 * c := fun c ↦ by
    simp [jordanSliceMatrix, Matrix.det_fin_three]
    ring
  rw [ha, hb, cubicMoment_neg, cubicMoment_neg, cubicMoment_traceDual, cubicMoment_traceDual,
    hdet, hdet] at key
  · norm_num at key
  all_goals simp [jordanSliceMatrix, Matrix.trace_fin_three]

/-- For `SL₃` there is a principal triple for which the axioms of capping and of commutativity
exclude one another: with `U` the bundle of its Kostant slice, no Hamiltonian algebra of `G³`
symmetric in its legs gives `T*G` when `U` is glued to its last leg. -/
theorem exists_principalTriple_not_capped
    [LieAlgebra.IsSemisimple ℂ (PointDerivation ℂ (specialLinear 3).functions)] :
    ∃ (e h f : PointDerivation ℂ (specialLinear 3).functions) (hehf : IsPrincipalSl2Triple e h f),
      ¬ ∃ (U : HamiltonianAlgebra fun _ : Unit ↦ specialLinear 3)
        (W : HamiltonianAlgebra fun _ : Fin 3 ↦ specialLinear 3)
        (T : HamiltonianAlgebra fun _ : Fin 2 ↦ specialLinear 3),
        HamiltonianAlgebra.IsSliceBundle (kostantSlice hehf) U ∧
          (∀ σ : Equiv.Perm (Fin 3), W.Isomorphic (W.reindex σ)) ∧
          (∃ v, T.IsCotangentAlong v) ∧ ∃ u, HamiltonianAlgebra.IsGluingAlong W U T 2 () u := by
  obtain ⟨e, h, f, hehf, hK⟩ := exists_principalTriple_slice
  exact ⟨e, h, f, hehf, fun ⟨_, _, _, hU, hW, ⟨_, hT⟩, u, hu⟩ ↦
    not_isGluingAlong_symmetric_sliceBundle hK hU hW hT u hu⟩

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
