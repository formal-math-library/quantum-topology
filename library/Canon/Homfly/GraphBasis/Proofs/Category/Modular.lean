/-
`H^{N,K}` with direct sums is modular over every field of characteristic zero with a primitive
root.
-/
import Canon.Lemmas.SkeinStructure.GraphBasis.Descent.Completion
import Canon.Homfly.GraphBasis.Proofs.Category.ModularFamily

/-!
# `H^{N,K}` with direct sums is modular over every such field

## Main results

* `SkeinStructure.GraphBasis.isModular_additiveCompletion_sunSkein`: the category is modular and
  the Young objects of the admissible diagrams list its simple objects.
-/

open CategoryTheory MonoidalCategory Homfly

universe w

noncomputable section

namespace SkeinStructure.GraphBasis

variable {k : Type w} [Field k] [CharZero k] {N K : ℕ}

/-- The admissible diagrams are finitely many. -/
theorem finite_admissible (hN : 2 ≤ N) (hK : 1 ≤ K) : (YoungDiagram.admissible N K).Finite := by
  have hn : 2 * N * (N + K) ≠ 0 := (Nat.mul_pos (by omega) (by omega)).ne'
  have hx := Complex.isPrimitiveRoot_exp _ hn
  obtain ⟨u, hu⟩ : IsUnit (Complex.exp (2 * Real.pi * Complex.I / ↑(2 * N * (N + K)))) :=
    (Complex.exp_ne_zero _).isUnit
  have hx' : IsPrimitiveRoot u (2 * N * (N + K)) :=
    IsPrimitiveRoot.of_map_of_injective (f := Units.coeHom ℂ) (by rwa [Units.coeHom_apply, hu])
      Units.val_injective
  obtain ⟨-, -, -, h, -⟩ := sunSkeinCategory_modular_proved N K hN hK u (u ^ N)⁻¹
    (hx'.pow (Nat.pos_of_ne_zero hn) (by ring)).inv (by rw [inv_inv]) hx'
  exact h

/-- **`H^{N,K}` with finite direct sums is modular** over every field of characteristic zero
with a primitive root of order `2N(N+K)`, and the Young objects of the admissible diagrams list
its simple objects. -/
theorem isModular_additiveCompletion_sunSkein (hN : 2 ≤ N) (hK : 1 ≤ K) (x s : kˣ)
    (hx : IsPrimitiveRoot (x : k) (2 * N * (N + K))) (hs : s = (x ^ N)⁻¹) :
    TensorCat.IsModular k (TensorCat.additiveTwist (SUNSkeinCategory.twist (N := N) x s)) ∧
      ∃ e : YoungDiagram.admissible N K ≃
          TensorCat.SimpleClass (TensorCat.additiveCompletion (SUNSkeinCategory k N x s)),
        ∀ μ, Nonempty ((e μ).out ≅
          (TensorCat.additiveCompletion.embedding (SUNSkeinCategory k N x s)).obj
            (SUNSkeinCategory.young x s μ.1)) := by
  classical
  have h := isModularFamily hN hK x s hx hs
  have := (finite_admissible hN hK).fintype
  let Γ := YoungDiagram.admissible N K
  let T := SUNSkeinCategory.toPurified k N x s
  refine isModular_additiveCompletion (I := Γ)
    (fun μ : Γ => SUNSkeinCategory.young (k := k) (N := N) x s μ.1)
    (SUNSkeinCategory.isRibbon_twist x s)
    (fun h0 => id_sunUnit_ne_zero x s h.unit_ne_zero (congrArg T.map h0))
    (fun a => ?_) (fun μ h0 => h.ne_zero μ.1 μ.2 (congrArg T.map h0))
    (fun μ f => ?_)
    (fun μ ν hμν f => T.map_injective ((h.orth μ.1 μ.2 ν.1 ν.2
      (fun he => hμν (Subtype.ext he)) (T.map f)).trans (T.map_zero _ _).symm)) (fun A => ?_) ?_
  · obtain ⟨c, hc⟩ := exists_smul_id_sunUnit x s (by omega) (T.map a)
    exact ⟨c, ObjectProperty.hom_ext _ hc⟩
  · obtain ⟨c, hc⟩ := h.scalar μ.1 μ.2 (T.map f)
    exact ⟨c, ObjectProperty.hom_ext _ hc⟩
  · -- the morphisms through the family over `A` are the images of those in `H^{N,K}`
    have h1 : Submodule.span k (factorSet x s Γ (T.obj A) (T.obj A)) ≤
        (Submodule.span k {f : A ⟶ A | ∃ (μ : Γ) (a : A ⟶ SUNSkeinCategory.young x s μ.1)
          (b : SUNSkeinCategory.young x s μ.1 ⟶ A), f = a ≫ b}).map (T.mapLinearMap k) := by
      rw [Submodule.map_span]
      refine Submodule.span_mono ?_
      rintro _ ⟨μ, hμ, a, b, rfl⟩
      obtain ⟨a', rfl⟩ := T.map_surjective a
      obtain ⟨b', rfl⟩ := T.map_surjective b
      exact ⟨a' ≫ b', ⟨⟨μ, hμ⟩, a', b', rfl⟩, T.map_comp a' b'⟩
    obtain ⟨u, hu, hu'⟩ := h1 (h.dominates (T.obj A))
    rwa [show u = 𝟙 A from T.map_injective (hu'.trans (T.map_id A).symm)] at hu
  · let e : Γ.toFinset ≃ Γ := Equiv.subtypeEquivRight fun μ => Set.mem_toFinset
    rw [← Matrix.det_submatrix_equiv_self e]
    exact h.det_ne_zero Γ.toFinset fun μ => Set.mem_toFinset

end SkeinStructure.GraphBasis

end
