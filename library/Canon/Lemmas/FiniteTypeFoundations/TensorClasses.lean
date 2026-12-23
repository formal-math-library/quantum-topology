import Canon.FiniteTypeFoundations.Cobordism.TensorClass

/-!
# Representatives of a tensor product of classes of cobordisms

The tensor product of the classes of two cobordisms consists of the cobordisms that arise when the
two are put side by side.

## Main results

* `FiniteTypeFoundations.CobordismClass.tensor_eq_mk_iff`
-/

open Set Topology

namespace FiniteTypeFoundations.CobordismClass

variable {g h f k : ℕ} {M : Cobordism g f} {N : Cobordism h k} {P : Cobordism (g + h) (f + k)}

/-- **The tensor product of the classes of `M` and `N`** is the class of `P` exactly when `P` is the
sum of `M` and `N` along the side. -/
theorem tensor_eq_mk_iff : tensor (mk M) (mk N) = mk P ↔ Cobordism.IsTensor M N P := by
  refine ⟨fun e => ?_, tensor_mk⟩
  obtain ⟨Q, hQ⟩ := Cobordism.exists_isTensor M N
  obtain ⟨F, hF, -⟩ := Cobordism.equivalent_of_mk_eq ((tensor_mk hQ).symm.trans e)
  obtain ⟨i, j, hi, hj, hr, hij, h₁, h₂, h₃, h₄, hs, hs'⟩ := hQ
  let F' : C(Q.carrier, P.carrier) := F
  refine ⟨F'.comp i, F'.comp j, F.isEmbedding.comp hi, F.isEmbedding.comp hj, ?_,
    fun a b => F.injective.eq_iff.trans (hij a b),
    fun x => (hF _).symm.trans (congrArg F (h₁ x)), fun x => (hF _).symm.trans (congrArg F (h₂ x)),
    fun x => (hF _).symm.trans (congrArg F (h₃ x)), fun x => (hF _).symm.trans (congrArg F (h₄ x)),
    fun p q a b c => (hF _).symm.trans (congrArg F (hs p q a b c)),
    fun p q a b c => (hF _).symm.trans (congrArg F (hs' p q a b c))⟩
  show range (F ∘ i) ∪ range (F ∘ j) = univ
  rw [range_comp, range_comp, ← image_union, hr, image_univ, F.surjective.range_eq]

end FiniteTypeFoundations.CobordismClass
