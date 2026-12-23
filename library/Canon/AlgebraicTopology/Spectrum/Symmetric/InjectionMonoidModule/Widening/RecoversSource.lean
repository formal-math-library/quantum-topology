import Canon.AlgebraicTopology.Spectrum.Symmetric.InjectionMonoidModule.Sanity

open CategoryTheory
attribute [local instance high] Rep.hV2
namespace InjectionMonoid

/-- On `I_n = ({1, …, n} ↪ ω)` the action is componentwise evaluation,
`f (x₁, …, xₙ) = (f x₁, …, f xₙ)`: the printed formula, `{1, …, n}` read as `Fin n`;
catches an action on `I_n` other than evaluation in each component.
Catalogue: ht-con-the-tame-m-modules-p-n-of-ordered-n-tuples-of-distinct-natur. -/
theorem smul_tuple_apply (n : ℕ) (f : InjectionMonoid) (t : Fin n ↪ ℕ) (j : Fin n) :
    (f • t) j = f.1 (t j) := rfl

/-- Under `instMulActionEmbedding` the successor sends `(1, 2) ∈ I_2` to `(2, 3)` (in `ℕ`:
`(0, 1) ↦ (1, 2)`); catches a trivial action on `I_2` and an action moving the positions
instead of the values.
Catalogue: ht-con-the-tame-m-modules-p-n-of-ordered-n-tuples-of-distinct-natur. -/
theorem smul_tuple_succ_valEmbedding (j : Fin 2) :
    ((⟨Nat.succ, Nat.succ_injective⟩ : InjectionMonoid) • (Fin.valEmbedding : Fin 2 ↪ ℕ)) j =
      j.1 + 1 := rfl

/-- The action on `I_1` is not trivial: some `f ∈ M` moves some `1`-tuple; catches a trivial
action on `I_1`.
Catalogue: ht-con-the-tame-m-modules-p-n-of-ordered-n-tuples-of-distinct-natur. -/
theorem exists_smul_tuple_ne : ∃ (f : InjectionMonoid) (t : Fin 1 ↪ ℕ), f • t ≠ t :=
  ⟨⟨Nat.succ, Nat.succ_injective⟩, ⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩,
    fun h ↦ Nat.succ_ne_zero 0 (congrArg (fun e : Fin 1 ↪ ℕ ↦ e 0) h)⟩

/-- Off the printed index sets `{1, …, n}`: the instance also acts on `ω ↪ ω` itself, where
`f · id = f`; the source's `I_n` is the case `α = Fin n` of the instance.
Catalogue: ht-con-the-tame-m-modules-p-n-of-ordered-n-tuples-of-distinct-natur. -/
theorem smul_embeddingRefl (f : InjectionMonoid) :
    (f • Function.Embedding.refl ℕ : ℕ ↪ ℕ) = toEmbedding f := rfl

end InjectionMonoid
