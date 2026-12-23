import Canon.CobordismGeneral.Algebras.Proofs.ChainOfBimodule
import Canon.Morita.Companion
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Chains of one bimodule with marked ends

A chain of one step whose two algebras are identified with given algebras `A` and `B` is the same
thing as an `(A, B)`-bimodule of countable dimension, and its maps fixing the two ends are the
maps of bimodules.

## Main definitions and results

* `CobordismGeneral.Algebras.markedCompIso`: composition of bimodules between marked vertices.
* `CobordismGeneral.Algebras.MarkedEdge A B`: the chains of one step with marked ends.
* `CobordismGeneral.Algebras.MarkedEdge.bimoduleFunctor`: their bimodules, an equivalence for
  algebras of countable dimension.
-/

open CategoryTheory MulOpposite Morita
open scoped Cardinal

noncomputable section

namespace CobordismGeneral.Algebras

variable {k : Type} [Field k] {A B : Alg2 k}

/-- The bimodules between two algebras whose dimension is at most countable. -/
abbrev countableBimodules (A B : Alg2 k) : ObjectProperty (A ⟶ B) :=
  fun M => Module.rank k (BimoduleCat.carrier M) ≤ ℵ₀

/-- A chain of one step with its two algebras identified with `A` and `B`. -/
structure MarkedEdge (A B : Alg2 k) where
  /-- The chain. -/
  chain : Chain k 1
  /-- The identification of the first algebra. -/
  left : A.carrier ≃ₐ[k] (chain.vertexAlg 0).carrier
  /-- The identification of the second algebra. -/
  right : B.carrier ≃ₐ[k] (chain.vertexAlg 1).carrier

/-- The bimodule between two vertices of a chain, over algebras identified with those of the
vertices. -/
abbrev markedBimodule {p : ℕ} (C : Chain k p) {i j : Fin (p + 1)} (hij : i ≤ j)
    (u : A.carrier ≃ₐ[k] (C.vertexAlg i).carrier) (v : B.carrier ≃ₐ[k] (C.vertexAlg j).carrier) :
    A ⟶ B :=
  BimoduleCat.of ((C.edgeAction hij).restrict u.toAlgHom (AlgHom.op v.toAlgHom))

/-- Composition in a chain presents the tensor product over a marked copy of the middle algebra. -/
theorem isBalanced_markedAction {D : Alg2 k} {p : ℕ} (C : Chain k p) {i j l : Fin (p + 1)}
    (hij : i ≤ j) (hjl : j ≤ l) (u : A.carrier ≃ₐ[k] (C.vertexAlg i).carrier)
    (v : B.carrier ≃ₐ[k] (C.vertexAlg j).carrier) (w : D.carrier ≃ₐ[k] (C.vertexAlg l).carrier) :
    IsBalanced (k := k) (M := C.car i j hij) (A := B.carrier) (N := C.car j l hjl)
      (L := C.car i l (hij.trans hjl))
      ((((C.edgeAction hij).restrict u.toAlgHom (AlgHom.op v.toAlgHom)).rsmul.toLinearMap ∘ₗ
        (opLinearEquiv k).toLinearMap).flip)
      ((C.edgeAction hjl).restrict v.toAlgHom (AlgHom.op w.toAlgHom)).lsmul.toLinearMap
      (C.comp hij hjl) := by
  refine (C.balanced hij hjl).congr (LinearEquiv.refl k _)
    ({ v.symm.toLinearEquiv with
        toFun := fun t => v.symm t
        invFun := fun t => v t } : C.car j j le_rfl ≃ₗ[k] B.carrier)
    (LinearEquiv.refl k _) (LinearEquiv.refl k _) (fun m t => ?_) (fun t n => ?_) (fun _ _ => rfl)
  · exact congrArg (C.comp hij le_rfl m) (v.apply_symm_apply t)
  · exact congrArg (fun z => C.comp le_rfl hjl z n) (v.apply_symm_apply t)

/-- With marked algebras, the bimodule of two consecutive steps is still the relative tensor
product of the two. -/
def markedCompIso {D : Alg2 k} {p : ℕ} (C : Chain k p) {i j l : Fin (p + 1)} (hij : i ≤ j)
    (hjl : j ≤ l) (u : A.carrier ≃ₐ[k] (C.vertexAlg i).carrier)
    (v : B.carrier ≃ₐ[k] (C.vertexAlg j).carrier) (w : D.carrier ≃ₐ[k] (C.vertexAlg l).carrier) :
    markedBimodule C (hij.trans hjl) u w ≅ markedBimodule C hij u v ≫ markedBimodule C hjl v w :=
  let h := isBalanced_tmul ((C.edgeAction hij).restrict u.toAlgHom (AlgHom.op v.toAlgHom))
    ((C.edgeAction hjl).restrict v.toAlgHom (AlgHom.op w.toAlgHom))
  let h' := isBalanced_markedAction C hij hjl u v w
  (BimoduleCat.isoMk (h.equiv h')
    ⟨fun a z => by
      induction z using Bimodule.Tensor.induction_on with
      | zero => simp
      | tmul x y =>
        refine (IsBalanced.equiv_apply h h' (C.comp le_rfl hij (u a) x) y).trans
          ((C.assoc le_rfl hij hjl (u a) x y).trans ?_)
        exact congrArg (C.comp le_rfl (hij.trans hjl) (u a))
          (IsBalanced.equiv_apply h h' x y).symm
      | add z w hz hw => simp only [map_add, hz, hw],
    fun b z => by
      induction z using Bimodule.Tensor.induction_on with
      | zero => simp
      | tmul x y =>
        refine (IsBalanced.equiv_apply h h' x (C.comp hjl le_rfl y (w b.unop))).trans
          ((C.assoc hij hjl le_rfl x y (w b.unop)).symm.trans ?_)
        exact congrArg (fun z => C.comp (hij.trans hjl) le_rfl z (w b.unop))
          (IsBalanced.equiv_apply h h' x y).symm
      | add z w hz hw => simp only [map_add, hz, hw]⟩).symm

namespace MarkedEdge

instance : Category (MarkedEdge A B) where
  Hom x y := {f : x.chain ⟶ y.chain //
    (∀ a, Chain.Hom.app f le_rfl (x.left a) = y.left a) ∧
      ∀ b, Chain.Hom.app f le_rfl (x.right b) = y.right b}
  id x := ⟨𝟙 x.chain, fun _ => rfl, fun _ => rfl⟩
  comp f g := ⟨f.1 ≫ g.1,
    fun a => (congrArg (Chain.Hom.app g.1 le_rfl) (f.2.1 a)).trans (g.2.1 a),
    fun b => (congrArg (Chain.Hom.app g.1 le_rfl) (f.2.2 b)).trans (g.2.2 b)⟩

/-- An isomorphism of chains that respects the marks is one of marked chains. -/
def isoMk {x y : MarkedEdge A B} (e : x.chain ≅ y.chain)
    (hl : ∀ a, Chain.Hom.app e.hom le_rfl (x.left a) = y.left a)
    (hr : ∀ b, Chain.Hom.app e.hom le_rfl (x.right b) = y.right b) : x ≅ y where
  hom := ⟨e.hom, hl, hr⟩
  inv := ⟨e.inv,
    fun a => (congrArg (Chain.Hom.app e.inv le_rfl) (hl a)).symm.trans
      (congrArg (fun g => Chain.Hom.app g le_rfl (x.left a)) e.hom_inv_id),
    fun b => (congrArg (Chain.Hom.app e.inv le_rfl) (hr b)).symm.trans
      (congrArg (fun g => Chain.Hom.app g le_rfl (x.right b)) e.hom_inv_id)⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

/-- The bimodule of a marked chain: the carrier between the two vertices, the algebras acting
through the identifications. -/
abbrev bimodule (x : MarkedEdge A B) : A ⟶ B :=
  markedBimodule x.chain (Fin.zero_le 1) x.left x.right

/-- The map of bimodules of a map of marked chains. -/
def bimoduleMap {x y : MarkedEdge A B} (f : x ⟶ y) : x.bimodule ⟶ y.bimodule :=
  BimoduleCat.Hom.mk' (Chain.Hom.app f.1 (Fin.zero_le 1))
    ⟨fun a m => (f.1.map_comp le_rfl _ (x.left a) m).trans
        (congrArg (fun t => y.chain.comp le_rfl _ t _) (f.2.1 a)),
      fun b m => (f.1.map_comp _ le_rfl m (x.right b.unop)).trans
        (congrArg (y.chain.comp _ le_rfl _) (f.2.2 b.unop))⟩

/-- The bimodule of a marked chain, as a functor to the bimodules of countable dimension. -/
def bimoduleFunctor (A B : Alg2 k) :
    MarkedEdge A B ⥤ (countableBimodules A B).FullSubcategory where
  obj x := ⟨x.bimodule, rank_carrier_le _⟩
  map f := ObjectProperty.homMk (bimoduleMap f)

/-- Maps of marked chains are determined by their maps of bimodules. -/
instance : (bimoduleFunctor A B).Faithful where
  map_injective {x y f g} h := by
    refine Subtype.ext (Chain.hom_ext fun i j hij m => ?_)
    match i, j, hij with
    | 0, 0, _ =>
      obtain ⟨a, rfl⟩ := x.left.surjective m
      exact (f.2.1 a).trans (g.2.1 a).symm
    | 1, 1, _ =>
      obtain ⟨b, rfl⟩ := x.right.surjective m
      exact (f.2.2 b).trans (g.2.2 b).symm
    | 0, 1, _ =>
      exact DFunLike.congr_fun (congrArg InducedCategory.Hom.hom h) m
    | 1, 0, hij => exact absurd hij (by decide)

section Full

variable {x y : MarkedEdge A B} (g : x.bimodule ⟶ y.bimodule)

/-- The components of the map of marked chains of a map of their bimodules. -/
def liftApp : ∀ (i j : Fin 2) (hij : i ≤ j), x.chain.car i j hij →ₗ[k] y.chain.car i j hij
  | 0, 0, _ => (x.left.symm.trans y.left).toLinearMap
  | 1, 1, _ => (x.right.symm.trans y.right).toLinearMap
  | 0, 1, _ => g.toLinearMap
  | 1, 0, hij => absurd hij (by decide)

/-- A map of bimodules, completed by the identifications at the ends, is a map of chains. -/
def liftHom : x ⟶ y :=
  ⟨{ app := fun {i j} => liftApp g i j
     map_one := fun i => match i with
       | 0 => map_one (x.left.symm.trans y.left)
       | 1 => map_one (x.right.symm.trans y.right)
     map_comp := fun {i j l} hij hjl => match i, j, l, hij, hjl with
       | 0, 0, 0, _, _ => fun a b => (x.left.symm.trans y.left).map_mul' a b
       | 1, 1, 1, _, _ => fun a b => (x.right.symm.trans y.right).map_mul' a b
       | 0, 0, 1, _, _ => fun a m => by
         obtain ⟨a', rfl⟩ := x.left.surjective a
         refine (BimoduleCat.Hom.map_lsmul g a' m).trans
           (congrArg (fun t => y.chain.comp le_rfl _ t (g m)) ?_)
         exact (congrArg y.left (x.left.symm_apply_apply a')).symm
       | 0, 1, 1, _, _ => fun m b => by
         obtain ⟨b', rfl⟩ := x.right.surjective b
         refine (BimoduleCat.Hom.map_rsmul g (op b') m).trans
           (congrArg (y.chain.comp _ le_rfl (g m)) ?_)
         exact (congrArg y.right (x.right.symm_apply_apply b')).symm
       | 0, 1, 0, _, h => absurd h (by decide)
       | 1, 0, 0, h, _ => absurd h (by decide)
       | 1, 0, 1, h, _ => absurd h (by decide)
       | 1, 1, 0, _, h => absurd h (by decide)
     bijective := fun i => match i with
       | 0 => (x.left.symm.trans y.left).bijective
       | 1 => (x.right.symm.trans y.right).bijective },
    fun a => congrArg y.left (x.left.symm_apply_apply a),
    fun b => congrArg y.right (x.right.symm_apply_apply b)⟩

end Full

instance : (bimoduleFunctor A B).Full where
  map_surjective g := ⟨liftHom g.hom, rfl⟩

variable (hA : Module.rank k A.carrier ≤ ℵ₀) (hB : Module.rank k B.carrier ≤ ℵ₀)

include hA hB

/-- For algebras of countable dimension the marked chains are equivalent to the bimodules of
countable dimension. -/
theorem isEquivalence_bimoduleFunctor : (bimoduleFunctor A B).IsEquivalence :=
  have : (bimoduleFunctor A B).EssSurj := ⟨fun M => by
    obtain ⟨C, eA, eB, eM, hl, hr⟩ := exists_edgeChain A B M.obj hA hB M.property
    exact ⟨⟨C, eA.symm, eB.symm⟩, ⟨(countableBimodules A B).isoMk
      (BimoduleCat.isoMk eM
        ⟨fun a x => (hl _ x).trans
          (congrArg (fun t => M.obj.str.lsmul t (eM x)) (eA.apply_symm_apply a)),
        fun b x => (hr x _).trans
          (congrArg (fun t => M.obj.str.rsmul (op t) (eM x)) (eB.apply_symm_apply b.unop))⟩)⟩⟩⟩
  { }

end MarkedEdge

end CobordismGeneral.Algebras
