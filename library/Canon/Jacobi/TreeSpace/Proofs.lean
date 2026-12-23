/-
Trees modulo AS and IHX and the kernel of the bracket map: proof.
-/
import Canon.Jacobi.TreeSpace.Statements
import Canon.Lemmas.Jacobi.TreeBracketEquiv

/-!
# Trees and the kernel of the bracket map: proof

The proof that the trees with `k` trivalent vertices modulo AS and IHX are the kernel `D_k(H)`
of the bracket map.
-/

namespace Jacobi

/-- **Rational isomorphism between tree diagrams and `D_k(H)`**, proved.

Route: the source states the result without proof and refers to Levine.  As in the proof that
Garoufalidis and Levine give, a tree is rooted at each of its legs, and gluing the roots back
multiplies it by the number `k + 2` of its legs, which gives injectivity
(`Jacobi.Forest.eq_zero_of_treeMap_eq_zero`).  Departure: they count ranks for surjectivity; here
the tree glued from `a ⊗ w` has the value `a ⊗ w + Ψ(w, a)` (`Jacobi.rootedGlue_spec`) and `Ψ(w, a)`
sums to `k + 1` times the tensor on the kernel of the bracket
(`FreeLieAlgebra.reroot_eq_smul_of_mem`), so the value of the glued trees is `k + 2` times the
tensor.  Together the two give the bijection onto the kernel (`Jacobi.bijOn_smul_treeMap`). -/
theorem exists_linearEquiv_treeSpace_bracketKernel_proved {m k : ℕ} (_hm : 1 ≤ m) (_hk : 1 ≤ k) :
    ∃ η : treeSpace ℚ m k ≃ₗ[ℚ] FreeLieAlgebra.bracketKernelB ℚ (Fin m) (k + 1),
      ∀ x : treeSpace ℚ m k, (η x).1 = (-1 : ℚ) ^ k • treeMap ℚ m x.1 := by
  have h := bijOn_smul_treeMap (k := ℚ) (m := m)
    (pow_ne_zero k (neg_ne_zero.mpr one_ne_zero) : (-1 : ℚ) ^ k ≠ 0) k
  let f : treeSpace ℚ m k →ₗ[ℚ] FreeLieAlgebra.bracketKernelB ℚ (Fin m) (k + 1) :=
    (((-1 : ℚ) ^ k • treeMap ℚ m).comp (treeSpace ℚ m k).subtype).codRestrict _
      fun x => h.mapsTo x.2
  refine ⟨LinearEquiv.ofBijective f
    ⟨fun x y e => Subtype.ext (h.injOn x.2 y.2 (congrArg Subtype.val e)), fun y => ?_⟩,
    fun x => rfl⟩
  obtain ⟨x, hx, e⟩ := h.surjOn y.2
  exact ⟨⟨x, hx⟩, Subtype.ext e⟩

end Jacobi
