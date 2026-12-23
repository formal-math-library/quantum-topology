/-
Simple objects of `H^{N,K}` with direct sums have scalar endomorphisms.
-/
import Canon.Homfly.GraphBasis.Proofs.Category.Modular
import Canon.Lemmas.TensorCat.SplittingFamily
import Canon.TensorCat.SemisimpleSpherical

/-!
# Scalar endomorphisms of the simple objects

## Main results

* `SkeinStructure.GraphBasis.isSimpleObject_of_simple_sunSkein`: the endomorphisms of a simple
  object of `H^{N,K}` with direct sums are the scalars.
-/

open CategoryTheory MonoidalCategory Homfly

universe w

noncomputable section

namespace SkeinStructure.GraphBasis

variable {k : Type w} [Field k] [CharZero k] {N K : ℕ}

/-- **The endomorphisms of a simple object of `H^{N,K}` with direct sums are the scalars.** -/
theorem isSimpleObject_of_simple_sunSkein (hN : 2 ≤ N) (hK : 1 ≤ K) (x s : kˣ)
    (hx : IsPrimitiveRoot (x : k) (2 * N * (N + K))) (hs : s = (x ^ N)⁻¹)
    (X : TensorCat.additiveCompletion (SUNSkeinCategory k N x s)) (hX : Simple X) :
    IsSimpleObject k X := by
  obtain ⟨-, e, he⟩ := isModular_additiveCompletion_sunSkein hN hK x s hx hs
  obtain ⟨μ, hμ⟩ := e.surjective (TensorCat.SimpleClass.mk X)
  obtain ⟨a⟩ := he μ
  obtain ⟨b⟩ := TensorCat.SimpleClass.nonempty_out_mk_iso X
  have h := isModularFamily hN hK x s hx hs
  let E := TensorCat.additiveCompletion.embedding (SUNSkeinCategory k N x s)
  have hlin : E.Linear k := Mat_.embedding_linear (C := (SUNSkeinCategory k N x s).carrier) k
  have : E.Faithful := inferInstanceAs (Mat_.embedding (SUNSkeinCategory k N x s).carrier).Faithful
  have : E.Additive := inferInstanceAs (Mat_.embedding (SUNSkeinCategory k N x s).carrier).Additive
  refine bijective_algebraMap_end_of_iso ?_ ((eqToIso (by rw [hμ]) ≪≫ b).symm ≪≫ a).symm
  refine bijective_algebraMap_end_of_forall_exists_smul (fun h0 => ?_) fun f => ?_
  · have h1 : 𝟙 (SUNSkeinCategory.young (k := k) (N := N) x s μ.1) = 0 := E.map_injective (by
      rw [CategoryTheory.Functor.map_id, Functor.map_zero]; exact h0)
    exact h.ne_zero μ.1 μ.2 (congrArg (SUNSkeinCategory.toPurified k N x s).map h1)
  · obtain ⟨g, rfl⟩ := exists_embedding_map f
    obtain ⟨c, hc⟩ := h.scalar μ.1 μ.2 ((SUNSkeinCategory.toPurified k N x s).map g)
    obtain rfl : g = c • 𝟙 (SUNSkeinCategory.young x s μ.1) :=
      (SUNSkeinCategory.toPurified k N x s).map_injective hc
    exact ⟨c, by rw [Functor.map_smul, CategoryTheory.Functor.map_id]⟩

end SkeinStructure.GraphBasis

end
