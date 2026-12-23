import Canon.Jacobi.VogelModule.Statements
import Canon.Lemmas.Jacobi.VogelModule

/-!
# Proof that `A(∅; ℚ)conn` is an algebra over Vogel's `Λ`
-/

noncomputable section

namespace Jacobi

open Lambda

/-- The vertex action of `Λ`, restricted to the connected part of the space of trivalent graphs
without legs, as a linear map into the endomorphisms. -/
theorem exists_actConn :
    ∃ f : Lambda →ₗ[ℚ] Module.End ℚ ↥(connSubmodule ℚ Empty),
      ∀ (u : Lambda) (a : ↥(connSubmodule ℚ Empty)),
        (f u a : Space ℚ Empty) = act Empty u a :=
  ⟨{ toFun := fun u => (act Empty u).restrict fun a _ => act_mem_conn u a
     map_add' := fun u u' => LinearMap.ext fun a => Subtype.ext (by
       simp)
     map_smul' := fun c u => LinearMap.ext fun a => Subtype.ext (by
       simp) }, fun _ _ => rfl⟩

/-- `A(∅; ℚ)conn` is an algebra over Vogel's `Λ`.

Route: the source states the result as a remark without proof, referring to Vogel for the algebra
`Λ`. That the insertion of `u` at a trivalent vertex does not depend on the vertex is
`Jacobi.Diagram.insertAt_eq_of_connected`; with `Jacobi.vertexInsert_relabel`,
`Jacobi.vertexInsert_swap_slots` and `Jacobi.vertexInsert_ihx`, by which the insertion respects AS
and IHX, the definition of the action rests on it, and `Jacobi.Lambda.act_insertAt` states it for
the action itself; the action preserves the connected part by `Jacobi.Lambda.act_mem_conn`; it is
multiplicative by `Jacobi.Lambda.act_mul` and unital by `Jacobi.Lambda.act_one_of_mem_conn_empty`,
which gives the module structure; the connected sum is bilinear over `Λ` by
`Jacobi.Lambda.act_connSumMap` and `Jacobi.Lambda.act_connSumMap_right`. -/
theorem connSubmodule_vogelAlgebra_moduleAlgebra_proved :
    (∀ (u : Lambda) {V : Type} [Fintype V] [DecidableEq V] (D : Diagram V Empty),
      D.Connected → ∀ v v' : V,
        Diagram.insertAt ℚ D v (u : Space ℚ (Fin 3)) = Diagram.insertAt ℚ D v' u) ∧
    (∀ (u : Lambda) {V : Type} [Fintype V] [DecidableEq V] (D : Diagram V Empty),
      D.Connected → ∀ (v : V) (w : Space ℚ (Fin 3)), w ∈ connSubmodule ℚ (Fin 3) →
        Lambda.act Empty u (Diagram.insertAt ℚ D v w) =
          Diagram.insertAt ℚ D v (Lambda.act (Fin 3) u w)) ∧
    ∃ _ : Module Lambda ↥(connSubmodule ℚ Empty),
      (∀ (u : Lambda) (a : ↥(connSubmodule ℚ Empty)),
        ((u • a : ↥(connSubmodule ℚ Empty)) : Space ℚ Empty) = Lambda.act Empty u a) ∧
      ∃ μ : ↥(connSubmodule ℚ Empty) →ₗ[Lambda] ↥(connSubmodule ℚ Empty) →ₗ[Lambda]
          ↥(connSubmodule ℚ Empty),
        ∀ a b : ↥(connSubmodule ℚ Empty), μ a b = connMul ℚ a b := by
  refine ⟨fun u V _ _ D hD v v' =>
      Diagram.insertAt_eq_of_connected (relabelLegs_val u) D hD v v',
    fun u V _ _ D hD v w hw => act_insertAt u D hD v hw, ?_⟩
  obtain ⟨f, hf⟩ := exists_actConn
  have h1 : f 1 = 1 := LinearMap.ext fun a => Subtype.ext (by
    rw [hf, Module.End.one_apply, act_one_of_mem_conn_empty a.2])
  have hmul : ∀ x y, f (x * y) = f x * f y := fun x y => LinearMap.ext fun a => Subtype.ext (by
    rw [Module.End.mul_apply, hf, hf, hf, act_mul])
  let _ : Module Lambda ↥(connSubmodule ℚ Empty) :=
    Module.compHom _ (AlgHom.ofLinearMap f h1 hmul).toRingHom
  have hs : ∀ (u : Lambda) (a : ↥(connSubmodule ℚ Empty)), u • a = f u a := fun _ _ => rfl
  have hl : ∀ (u : Lambda) (a b : ↥(connSubmodule ℚ Empty)),
      connMul ℚ (u • a) b = u • connMul ℚ a b := fun u a b => Subtype.ext (by
    rw [hs, hs, hf, connMul_coe, connMul_coe, hf, act_connSumMap])
  have hr : ∀ (u : Lambda) (a b : ↥(connSubmodule ℚ Empty)),
      connMul ℚ a (u • b) = u • connMul ℚ a b := fun u a b => Subtype.ext (by
    rw [hs, hs, hf, connMul_coe, connMul_coe, hf, act_connSumMap_right])
  exact ⟨inferInstance, fun u a => hf u a,
    LinearMap.mk₂ Lambda (fun a b => connMul ℚ a b) (fun a a' b => LinearMap.map_add₂ _ a a' b)
      hl (fun a b b' => map_add _ b b') hr, fun _ _ => rfl⟩

end Jacobi
