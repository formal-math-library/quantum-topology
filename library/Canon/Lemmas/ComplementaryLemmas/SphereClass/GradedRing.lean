import Canon.Lemmas.ComplementaryLemmas.SphereClass.SphereSmash

/-!
# Products of homotopy classes
-/

universe u

open CategoryTheory Opposite TopPair EInfinityRingSpace GenLoop SphereCollapse
open scoped unitInterval Topology Topology.Homotopy

namespace ComplementaryLemmas.SphereClass

variable {P : Operad.EInfinityPair.{u}} {E : MultiplicativeCohomologyTheory.{u}}

/-- The product of two elements of homotopy groups of a ring space, on representatives. -/
theorem exists_homotopyMul_mk (A : EInfinityRingSpace P) {n m : ℕ} (p : Ω^ (Fin n) A.carrier A.zero)
    (q : Ω^ (Fin m) A.carrier A.zero) :
    ∃ (g : P.mul.ops 2) (r : Ω^ (Fin (n + m)) A.carrier A.zero), A.homotopyMul ⟦p⟧ ⟦q⟧ = ⟦r⟧ ∧
      ∀ t, r t = A.mulAct.act g ![p fun i => t (i.castAdd m), q fun i => t (i.natAdd n)] :=
  ⟨_, _, rfl, fun _ => rfl⟩

variable {S : Type} [TopologicalSpace S] {s : S} {n k : ℤ}
  {ι : (incl.op ⋙ E.A n).obj (op (times pt S))}

end ComplementaryLemmas.SphereClass
