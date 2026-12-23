import Canon.KLR.Concat
import Canon.Lemmas.KLR.Concat
import Canon.Lemmas.KLR.StrandEmbedding

/-!
# Adding a black strand to a Stendhal diagram

For Webster's tensor product algebra `T^λ` in the block of the black strands `ν` and a label
`j`, this file defines the homomorphism `ν_j : T^λ_ν → T^λ_{ν + j}` that draws one more black
strand, with label `j`, on the right of a diagram. Extension and restriction of scalars along
it are the functors that categorify the action of `F_j` and `E_j` on a tensor product of
highest weight modules.

## Main definitions

* `KLR.StendhalTriple.addStrand j s`: the triple `(ij, κ)` for `s = (i, κ)`.
* `KLR.TensorProductAlgebra.addStrand Q lam ν j`: the non-unital homomorphism `ν_j`.
-/

universe u v

namespace KLRAlgebra

/-- The sequence whose only entry is `j`. -/
def Seq.single {I : Type u} (j : I) : Seq ({j} : Multiset I) :=
  ⟨fun _ => j, rfl⟩

end KLRAlgebra

namespace KLR

open KLRAlgebra (Seq lo hi posLeft crossLeft)

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

namespace StendhalTriple

/-- The triple `(ij, κ)` obtained from `s = (i, κ)` when a black strand with label `j` is added
on the right of all strands: `j` is put at the end of the sequence of labels, and each red
strand has the same black strands on its left as before. -/
def addStrand (j : I) (s : StendhalTriple lam ν) : StendhalTriple lam (ν + {j}) where
  seq := s.seq.append (Seq.single j)
  kappa := ⟨fun m => ⟨s.kappa m, by
    have h := (s.kappa m).isLt
    rw [Multiset.card_add]
    omega⟩, fun _ _ h => s.kappa.monotone h⟩

/-- The old strands keep their labels. -/
theorem addStrand_seq_posLeft (j : I) (s : StendhalTriple lam ν) (a : Fin (Multiset.card ν)) :
    (s.addStrand j).seq (posLeft ν {j} a) = s.seq a :=
  Seq.append_posLeft s.seq (Seq.single j) a

/-- Different triples stay different when a strand is added. -/
theorem addStrand_injective (j : I) :
    Function.Injective (addStrand j : StendhalTriple lam ν → StendhalTriple lam (ν + {j})) := by
  intro s t h
  refine StendhalTriple.ext (Seq.append_inj (congrArg StendhalTriple.seq h)).1
    (OrderHom.ext _ _ (funext fun m => Fin.ext ?_))
  exact congrArg (fun u : StendhalTriple lam (ν + {j}) => (u.kappa m : ℕ)) h

/-- Adding a strand commutes with the exchange of two neighbouring old strands. -/
theorem addStrand_seq_swap (j : I) (s : StendhalTriple lam ν) (a : Fin (Multiset.card ν - 1)) :
    ((s.swap a).addStrand j).seq = (s.addStrand j).seq.swap (crossLeft ν {j} a) :=
  (Seq.swap_crossLeft_append a s.seq (Seq.single j)).symm

/-- A step across a red strand stays a step across the same red strand. -/
theorem Step.addStrand {s t : StendhalTriple lam ν} {m : Fin l} (h : s.Step m t) (j : I) :
    (s.addStrand j).Step m (t.addStrand j) := by
  refine ⟨congrArg (fun i : Seq ν => i.append (Seq.single j)) h.1, h.2.1, fun m' hm' => ?_⟩
  exact Fin.ext (show (t.kappa m' : ℕ) = s.kappa m' from congrArg Fin.val (h.2.2 m' hm'))

end StendhalTriple

/-- The triples and the black strands of `ν` among those of `ν + {j}`, when a black strand with
label `j` is added on the right of all strands: a triple `s` goes to `s.addStrand j`, and the
black strands keep their positions, counted from the left. -/
def StrandEmbedding.addRight (j : I) : StrandEmbedding lam ν (ν + {j}) :=
  Subtype.mk (StendhalTriple.addStrand j, posLeft ν {j})
    ⟨StendhalTriple.addStrand_injective j, KLRAlgebra.posLeft_injective, fun _ => rfl,
      StendhalTriple.addStrand_seq_posLeft j, fun _ _ h m => h m,
      fun s a b hb => by
        obtain rfl : b = crossLeft ν {j} a := Fin.ext hb
        exact StendhalTriple.addStrand_seq_swap j s a,
      fun _ _ => rfl, fun _ _ _ h => h.addStrand j, fun _ _ _ _ => rfl,
      fun _ ⟨a, ha⟩ => ⟨posLeft ν {j} a, ha⟩⟩

namespace TensorProductAlgebra

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  (lam : Fin l → I → ℕ) (ν : Multiset I)

/-- The homomorphism `ν_j : T^λ → T^λ` that adds a black strand with label `j` at the far
right, on the block of the diagrams with black strands `ν`: it takes values in the block of
`ν + {j}` and sends the class of a diagram to the class of the same diagram with one more
vertical black strand, with label `j` and without dots, on the right of all red and black
strands. On the generators, the idempotent `e(i, κ)` goes to `e(ij, κ)`, and a dot or a
crossing goes to the dot or the crossing of the same strands. The map is linear and
multiplicative but not unital: the unit goes to the sum of the idempotents `e(ij, κ)`.

Convention: the black strands of the target form the multiset ν + {j}; the old strands keep their positions counted from the left, and the new strand is the last one.

See more: webster-knot-invariants-higher-rep p.43 -/
noncomputable def addStrand (j : I) :
    TensorProductAlgebra Q lam ν →ₙₐ[k] TensorProductAlgebra Q lam (ν + {j}) :=
  strandMap Q lam (StrandEmbedding.addRight j)

end TensorProductAlgebra

end KLR
