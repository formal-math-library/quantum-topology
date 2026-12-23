import Canon.Lemmas.ComplementaryLemmas.Quasicategory.ClassifyingSpace
import Canon.Lemmas.ComplementaryLemmas.Spectral.FiniteSets.VectorBundle

/-!
# Automorphisms of the trivial line bundle

The automorphisms of the trivial line bundle on a set are the functions with values in the units of
the field. Their classifying space acts on the trivial line bundle, and the sum of two of its
simplices acts by the tensor product.

## Main definitions

* `ComplementaryLemmas.Spectral.FiniteSets.lineAction`: the action of the functions.
-/

universe w

open CategoryTheory Matrix
open scoped Kronecker

noncomputable section

namespace ComplementaryLemmas.Spectral.FiniteSets

variable (k T : Type w) [Field k]

/-- The invertible functions on a set. -/
abbrev InvertibleFunctions : Type w := Additive (T → kˣ)

variable {k} in
/-- The entry of a scalar matrix of rank one. -/
theorem scalar_apply_one (c : k) (i j : Fin 1) : Matrix.scalar (Fin 1) c i j = c := by
  rw [Subsingleton.elim i j]
  exact Matrix.diagonal_apply_eq (fun _ => c) j

/-- The action of the invertible functions on the trivial line bundle. -/
def lineAction : Multiplicative (InvertibleFunctions k T) →* End (VectorBundle.unit k T) where
  toFun a x := Matrix.scalar (Fin 1) (a.toAdd.toMul x : k)
  map_one' := funext fun _ => (Matrix.scalar (Fin 1)).map_one
  map_mul' a b := funext fun x => (congrArg (Matrix.scalar (Fin 1)) (mul_comm
    (a.toAdd.toMul x : k) (b.toAdd.toMul x : k))).trans ((Matrix.scalar (Fin 1)).map_mul _ _)

/-- The invertible functions act faithfully. -/
theorem lineAction_injective : Function.Injective (lineAction k T) := fun _ _ h =>
  funext fun x => Units.ext (Matrix.scalar_inj.1 (congrFun h x))

variable {k T}

/-- All automorphisms of the trivial line bundle are given by invertible functions. -/
theorem exists_lineAction_eq (φ : End (VectorBundle.unit k T)) (hφ : IsIso φ) :
    ∃ a, lineAction k T a = φ := by
  let M (x : T) : Matrix (Fin 1) (Fin 1) k := φ x
  let N (x : T) : Matrix (Fin 1) (Fin 1) k := (inv φ : End (VectorBundle.unit k T)) x
  have h₁ (x) : M x 0 0 * N x 0 0 = 1 := by
    have h : M x * N x = 1 := congrFun (IsIso.hom_inv_id φ) x
    simpa [Matrix.mul_apply] using congrFun (congrFun h 0) 0
  refine ⟨.ofAdd (.ofMul fun x => ⟨M x 0 0, N x 0 0, h₁ x, (mul_comm _ _).trans (h₁ x)⟩),
    funext fun x => Matrix.ext fun (i j : Fin 1) => ?_⟩
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  exact scalar_apply_one (M x 0 0) 0 0

/-- The tensor product of two automorphisms of the trivial line bundle is their product. -/
theorem tensor_lineAction (a b : Multiplicative (InvertibleFunctions k T)) :
    VectorBundle.tensor.map (X := (VectorBundle.unit k T, VectorBundle.unit k T))
      (Y := (VectorBundle.unit k T, VectorBundle.unit k T)) (lineAction k T a, lineAction k T b) =
        lineAction k T (a * b) :=
  funext fun x => Matrix.ext fun (i j : Fin 1) => by
    let e : Fin (1 * 1) → Fin 1 × Fin 1 := finProdFinEquiv.symm
    let s (c : Multiplicative (InvertibleFunctions k T)) : k := c.toAdd.toMul x
    change Matrix.scalar (Fin 1) (s a) (e i).1 (e j).1 *
      Matrix.scalar (Fin 1) (s b) (e i).2 (e j).2 = Matrix.scalar (Fin 1) (s a * s b) i j
    rw [scalar_apply_one, scalar_apply_one, scalar_apply_one]

/-- The pullback of an automorphism of the trivial line bundle. -/
theorem pullback_lineAction {U : Type w} (f : U → T)
    (a : Multiplicative (InvertibleFunctions k T)) :
    (VectorBundle.pullback f).map (lineAction k T a) =
      lineAction k U (.ofAdd (.ofMul (a.toAdd.toMul ∘ f))) := rfl

/-- The tensor product of two chains of automorphisms. -/
theorem tensor_actionChain {d : ℕ} (c c' : Fin (d + 1) → InvertibleFunctions k T) :
    (actionChain (lineAction k T) c).prod' (actionChain (lineAction k T) c') ⋙ VectorBundle.tensor =
      actionChain (lineAction k T) (c + c') :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun i j _ => heq_of_eq ((tensor_lineAction _ _).trans
    (congrArg (fun a => lineAction k T (.ofAdd a))
      (add_sub_add_comm (c j) (c' j) (c i) (c' i)).symm))

/-- The pullback of a chain of automorphisms. -/
theorem pullback_actionChain {U : Type w} (f : U → T) {d : ℕ}
    (c : Fin (d + 1) → InvertibleFunctions k T) :
    actionChain (lineAction k T) c ⋙ VectorBundle.pullback f =
      actionChain (lineAction k U) fun i => .ofMul ((c i).toMul ∘ f) := rfl

end ComplementaryLemmas.Spectral.FiniteSets

end
