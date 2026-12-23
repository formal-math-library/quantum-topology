import Canon.CobordismGeneral.Algebras.Proofs.BarColumns
import Canon.CobordismGeneral.Algebras.Proofs.DualBasisAdjoint
import Canon.CobordismGeneral.Algebras.Proofs.EdgeCategory
import Canon.CobordismGeneral.Algebras.Proofs.LabelInduction
import Canon.CobordismGeneral.Algebras.Proofs.Vertex
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Chains over given vertices

Equal arrows in a column of the families give isomorphisms of chains that keep the vectors at the
vertices.  So the algebras at the vertices may be identified with given ones without moving the
vectors, products at a vertex are computed in the given vertices, and two mutually inverse edges
have finite dual bases.

## Main definitions and results

* `CobordismGeneral.Algebras.Chain.vertexCast`: the identification of the algebra at a vertex.
* `CobordismGeneral.Algebras.exists_chainIso_of_columnArrow_eq`
* `CobordismGeneral.Algebras.coe_mul_of_vertex`
* `CobordismGeneral.Algebras.Chain.exists_dualBasis_of_inverse`
-/

open CategoryTheory Simplicial Opposite HigherCat Bicategory MulOpposite Morita

noncomputable section

namespace CobordismGeneral.Algebras

open Labels

variable {k : Type} [Field k]

namespace Chain

variable {p : ℕ}

/-- The chain without steps at a vertex. -/
abbrev atVertex (C : Chain k p) (i : Fin (p + 1)) : Chain k 0 :=
  (Chain.restrict (SimplexCategory.const ⦋0⦌ ⦋p⦌ i).toOrderHom).obj C

/-- The algebra at a vertex, identified with that of an equal chain without steps. -/
def vertexCast {C : Chain k p} {i : Fin (p + 1)} {D : Chain k 0} (h : C.atVertex i = D) :
    (D.vertexAlg 0).carrier ≃ₐ[k] (C.vertexAlg i).carrier :=
  Hom.vertexEquiv (eqToHom h.symm : D ⟶ C.atVertex i) 0

/-- The identification does not move vectors. -/
theorem vertexCast_coe {C : Chain k p} {i : Fin (p + 1)} {D : Chain k 0} (h : C.atVertex i = D)
    (a : D.car 0 0 le_rfl) :
    (Subtype.val (p := fun z => z ∈ C.car i i le_rfl) (vertexCast h a) : CountableSpace k) = a :=
  eqToHom_app_coe h.symm (le_refl (0 : Fin 1)) a

/-- A map keeping the vectors at a vertex respects the identifications. -/
theorem app_vertexCast {C C' : Chain k p} (f : C ⟶ C') {i : Fin (p + 1)}
    (hf : ∀ x : C.car i i le_rfl, (Hom.app f le_rfl x : CountableSpace k) = x) {D : Chain k 0}
    (h : C.atVertex i = D) (h' : C'.atVertex i = D) (a : D.car 0 0 le_rfl) :
    Hom.app f (le_refl i) (vertexCast h a) = vertexCast h' a :=
  Subtype.ext ((hf (vertexCast h a)).trans
    ((vertexCast_coe h a).trans (vertexCast_coe h' a).symm))

end Chain

/-- Equal arrows of the column of the families come from isomorphisms of the chains that keep the
vertices and their vectors. -/
theorem exists_chainIso_of_columnArrow_eq {m : ℕ} {E E' : Family k m 1}
    (h : columnArrow (S := (familyFunctor k).obj m) E =
      columnArrow (S := (familyFunctor k).obj m) E') (S : Labels m) :
    (∀ i, (E.chain S).atVertex i = (E'.chain S).atVertex i) ∧
      ∃ φ : E.chain S ≅ E'.chain S, ∀ (i : Fin 2) (x : (E.chain S).car i i le_rfl),
        (Chain.Hom.app φ.hom le_rfl x : CountableSpace k) = x := by
  obtain ⟨φ, hφ⟩ := (columnArrow_eq_iff (liftsVertices_familyFunctor k m 1)).1 h
  let φS : E.chain S ≅ E'.chain S :=
    { hom := Family.Hom.app φ.hom S
      inv := Family.Hom.app φ.inv S
      hom_inv_id := congrArg (fun f : E ⟶ E => Family.Hom.app f S) φ.hom_inv_id
      inv_hom_id := congrArg (fun f : E' ⟶ E' => Family.Hom.app f S) φ.inv_hom_id }
  refine ⟨fun i => congrArg (fun G : Family k m 0 => G.chain S) (hφ i).choose, φS, fun i x => ?_⟩
  obtain ⟨e, he⟩ := hφ i
  have h' : Family.Hom.app ((vertexPull ((familyFunctor k).obj m) 1 i).map φ.hom) S =
      eqToHom (congrArg (fun G : Family k m 0 => G.chain S) e) :=
    (congrArg (fun f => Family.Hom.app f S) he).trans (Family.eqToHom_app e S)
  have h'' : (Chain.Hom.app (Family.Hom.app
        ((vertexPull ((familyFunctor k).obj m) 1 i).map φ.hom) S)
      (le_refl (0 : Fin 1)) x : CountableSpace k) = x := by
    rw [h']
    exact Chain.eqToHom_app_coe (C := (E.chain S).atVertex i) _ (le_refl (0 : Fin 1)) x
  exact h''

/-- A product at a vertex that is a given family on preimages of labels is the product there. -/
theorem coe_mul_of_vertex {m n : ℕ} (F : Family k n 0) (f : Fin (n + 1) → Fin (m + 1))
    (hf : f 0 = 0) (W : Family k m 1) (i : Fin 2)
    (h : (vertexPull ((familyFunctor k).obj m) 1 i).obj W = (Family.pull OrderHom.id f hf).obj F)
    {S T U : Labels m} (hp : IsPartition S T U) {S' T' U' : Labels n}
    (hp' : IsPartition S' T' U') (eS : Labels.preimage f hf S = S')
    (eT : Labels.preimage f hf T = T') (x : (W.chain S).car i i le_rfl)
    (y : (W.chain T).car i i le_rfl) (x' : (F.chain S').car 0 0 le_rfl)
    (y' : (F.chain T').car 0 0 le_rfl) (hx : (x : CountableSpace k) = x')
    (hy : (y : CountableSpace k) = y') :
    (W.mul hp le_rfl x y : CountableSpace k) = F.mul hp' le_rfl x' y' := by
  subst eS eT
  obtain rfl : Labels.preimage f hf U = U' :=
    Labels.ext fun l => ((hp.preimage hf).2 l).trans (hp'.2 l).symm
  have key : ∀ (G : Family k m 0), (vertexPull ((familyFunctor k).obj m) 1 i).obj W = G →
      ∀ (a : (G.chain S).car 0 0 le_rfl) (b : (G.chain T).car 0 0 le_rfl),
        (x : CountableSpace k) = a → (y : CountableSpace k) = b →
          (W.mul hp le_rfl x y : CountableSpace k) = G.mul hp le_rfl a b := by
    rintro G rfl a b ha hb
    obtain rfl : x = a := Subtype.ext ha
    obtain rfl : y = b := Subtype.ext hb
    rfl
  exact key _ h x' y' hx hy

namespace Chain

/-- The constant edge of a chain without steps, with its own algebra at both ends. -/
abbrev constEdge (X : Chain k 0) : MarkedEdge (X.vertexAlg 0) (X.vertexAlg 0) :=
  ⟨(Chain.restrict (SimplexCategory.σ (0 : Fin 1)).toOrderHom).obj X, AlgEquiv.refl,
    AlgEquiv.refl⟩

/-- The bimodule of a constant edge is the algebra. -/
def constEdgeIso (X : Chain k 0) : X.constEdge.bimodule ≅ 𝟙 (X.vertexAlg 0) :=
  BimoduleCat.isoMk (LinearEquiv.refl k _) ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Isomorphic marked edges have isomorphic bimodules. -/
theorem nonempty_bimoduleIso {A B : Alg2 k} {x y : MarkedEdge A B} (e : x ≅ y) :
    Nonempty (x.bimodule ≅ y.bimodule) :=
  ⟨(ObjectProperty.ι _).mapIso ((MarkedEdge.bimoduleFunctor A B).mapIso e)⟩

/-- Mutually inverse marked edges have dual bases. -/
theorem exists_dualBasis_of_inverse {A B : Alg2 k} {U : MarkedEdge A B} {V : MarkedEdge B A}
    (e₁ : U.bimodule ≫ V.bimodule ≅ 𝟙 A) (e₂ : V.bimodule ≫ U.bimodule ≅ 𝟙 B) :
    ∃ (n : ℕ) (y : Fin n → U.chain.car 0 1 (Fin.zero_le 1))
      (g : Fin n → (U.chain.car 0 1 (Fin.zero_le 1) →ₗ[k] U.chain.car 1 1 le_rfl)),
      (∀ s m b, g s (U.chain.comp (Fin.zero_le 1) le_rfl m b) =
          U.chain.comp le_rfl le_rfl (g s m) b) ∧
        ∀ m, ∑ s, U.chain.comp (Fin.zero_le 1) le_rfl (y s) (g s m) = m := by
  let e : Bicategory.Equivalence A B := Bicategory.Equivalence.mkOfAdjointifyCounit e₁.symm e₂
  obtain ⟨b⟩ := (exists_adjunction_right_iff U.bimodule).1 ⟨e.inv,
    ⟨{ unit := e.unit.hom, counit := e.counit.hom, left_triangle := e.left_triangle_hom,
       right_triangle := e.right_triangle_hom }⟩⟩
  refine ⟨b.n, b.x, fun s => U.right.toLinearMap ∘ₗ (b.f s).1, fun s m c => ?_, fun m => ?_⟩
  · obtain ⟨c, rfl⟩ := U.right.surjective c
    exact (congrArg U.right ((b.f s).2 c m)).trans (map_mul U.right _ c)
  · exact b.sum_eq m

end Chain

end CobordismGeneral.Algebras
