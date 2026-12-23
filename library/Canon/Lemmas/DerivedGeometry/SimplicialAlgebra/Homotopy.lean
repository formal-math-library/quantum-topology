import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.ProductDiagrams
import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.Tensor
import Canon.Lemmas.SSet.ComponentSubcomplex
import Canon.Lemmas.SSet.KanHomotopy

/-!
# Simplicial homotopies of maps of simplicial algebras

An edge of a mapping object gives homotopies of the maps of tuples, so a map with an inverse up to
such edges induces homotopy equivalences of tuples.  The collapse of the tensor with a simplex is
such a map, so the inclusions of the vertices into that tensor are weak equivalences.

## Main results

* `DerivedGeometry.SimplicialAlgebra.simplicialWeakEquivalences_of_homotopies`.
* `DerivedGeometry.SimplicialAlgebra.isWeakEquivalence_underlying_map`.
* `DerivedGeometry.SimplicialAlgebra.simplicialWeakEquivalences_proj`.

Original citation: Quillen, Homotopical algebra.
See more: Stacks Project, Tag 019J.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  SimplicialCategory CoherentNerve SSet

noncomputable section

namespace DerivedGeometry.SimplicialAlgebra

variable {k : Type u} [CommRing k] {A B : SimplicialObject (CommAlgCat.{u} k)} {K L : SSet.{u}}

/-- An edge of a mapping object gives a homotopy of the maps of tuples. -/
theorem nonempty_homotopy_tuples {f g : A ⟶ B} (e : (sHom A B) _⦋1⦌)
    (h₁ : (sHom A B).δ 1 e = homEquiv' A B f) (h₀ : (sHom A B).δ 0 e = homEquiv' A B g)
    (a : (PolynomialAlgebraCat k)ᵒᵖ) :
    Nonempty (SSet.Homotopy (((simplicialPoints k).map f).app a).hom
      (((simplicialPoints k).map g).app a).hom) := by
  let H : (tupleSpace A a.unop.arity).obj ⊗ Δ[1] ⟶ (tupleSpace B a.unop.arity).obj :=
    { app := fun l => ↾fun x => fun i => (e.app l (stdSimplex.objEquiv x.2).op).hom (x.1 i)
      naturality := fun l l' ρ => by
        ext x
        refine funext fun i => ?_
        exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom
          (e.naturality ρ (stdSimplex.objEquiv x.2).op)) (x.1 i) }
  refine ⟨{ h := H, h₀ := ?_, h₁ := ?_, rel := by ext _ ⟨⟨_, hx⟩, _⟩; exact hx.elim }⟩
  · refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun x => funext fun i => ?_
    change (e.app l _).hom (x i) = (f.app l).hom (x i)
    refine congrArg (fun φ : A.obj l ⟶ B.obj l => φ.hom (x i)) ?_
    refine Eq.trans (congrArg (e.app l) (Quiver.Hom.unop_inj ?_))
      (Functor.HomObj.congr_app h₁ l ((SimplexCategory.const l.unop ⦋0⦌ 0).op))
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_))
    rfl
  · refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun x => funext fun i => ?_
    change (e.app l _).hom (x i) = (g.app l).hom (x i)
    refine congrArg (fun φ : A.obj l ⟶ B.obj l => φ.hom (x i)) ?_
    refine Eq.trans (congrArg (e.app l) (Quiver.Hom.unop_inj ?_))
      (Functor.HomObj.congr_app h₀ l ((SimplexCategory.const l.unop ⦋0⦌ 0).op))
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_))
    rfl

/-- **A map with an inverse up to simplicial homotopy is a weak equivalence.** -/
theorem simplicialWeakEquivalences_of_homotopies (f : A ⟶ B) (g : B ⟶ A)
    (s : (sHom A A) _⦋1⦌) (hs₁ : (sHom A A).δ 1 s = homEquiv' A A (f ≫ g))
    (hs₀ : (sHom A A).δ 0 s = homEquiv' A A (𝟙 A))
    (t : (sHom B B) _⦋1⦌) (ht₁ : (sHom B B).δ 1 t = homEquiv' B B (g ≫ f))
    (ht₀ : (sHom B B).δ 0 t = homEquiv' B B (𝟙 B)) :
    ProductDiagram.simplicialWeakEquivalences k f := fun a => by
  obtain ⟨H⟩ := nonempty_homotopy_tuples s hs₁ hs₀ a
  obtain ⟨H'⟩ := nonempty_homotopy_tuples t ht₁ ht₀ a
  exact ⟨(((simplicialPoints k).map g).app a).hom, ⟨H⟩, ⟨H'⟩⟩

/-- A weak equivalence is a weak homotopy equivalence of underlying simplicial sets. -/
theorem isWeakEquivalence_underlying_map {f : A ⟶ B}
    (hf : ProductDiagram.simplicialWeakEquivalences k f) :
    HigherCat.IsWeakEquivalence ((underlying k).map f) := by
  let R : RetractArrow ((underlying k).map f)
      (((simplicialPoints k).map f).app (op ⟨1⟩)).hom :=
    { i := Arrow.homMk { app := fun _ => ↾fun x _ => x } { app := fun _ => ↾fun x _ => x }
      r := Arrow.homMk { app := fun _ => ↾fun v => v (0 : Fin 1) }
        { app := fun _ => ↾fun v => v (0 : Fin 1) } }
  exact (InfinityCat.IsHomotopyEquivalence.isWeakEquivalence (hf (op ⟨1⟩))).of_retractArrow R

/-- A map of simplicial sets maps the tensors. -/
def tensorMap (A : SimplicialObject (CommAlgCat.{u} k)) (g : K ⟶ L) : tensor A K ⟶ tensor A L where
  app n := tensorDesc fun a => tensorι (g.app n a)
  naturality n n' θ := tensor_hom_ext fun a => by
    rw [← Category.assoc, tensorι_map, Category.assoc, tensorι_desc, ← Category.assoc,
      tensorι_desc, tensorι_map, NatTrans.naturality_apply g θ a]

/-- A homotopy of maps of simplicial sets gives an edge between the maps of tensors. -/
def tensorMapEdge (A : SimplicialObject (CommAlgCat.{u} k)) (h : K ⊗ Δ[1] ⟶ L) :
    (sHom (tensor A K) (tensor A L)) _⦋1⦌ where
  app l θ := tensorDesc fun a => tensorι (h.app l (a, stdSimplex.objEquiv.symm θ.unop))
  naturality {l l'} ρ θ := tensor_hom_ext fun a => by
    rw [← Category.assoc, tensorι_map, Category.assoc, tensorι_desc, ← Category.assoc,
      tensorι_desc, tensorι_map]
    refine congrArg (A.map ρ ≫ tensorι ·) ?_
    exact NatTrans.naturality_apply h ρ ((a, stdSimplex.objEquiv.symm θ.unop) : (K ⊗ Δ[1]).obj l)

theorem δ_one_tensorMapEdge (h : K ⊗ Δ[1] ⟶ L) :
    (sHom (tensor A K) (tensor A L)).δ 1 (tensorMapEdge A h) =
      homEquiv' _ _ (tensorMap A (ι₀ ≫ h)) :=
  Functor.functorHom_ext fun l θ => congrArg tensorDesc (funext fun a => congrArg tensorι
    (congrArg (fun t => h.app l (a, t)) (SSet.stdSimplex.ext (n := 1) _ _ fun i => by
      change (SimplexCategory.δ (1 : Fin 2)).toOrderHom (θ.unop.toOrderHom i) = (0 : Fin 2)
      generalize θ.unop.toOrderHom i = j
      fin_cases j
      rfl)))

theorem δ_zero_tensorMapEdge (h : K ⊗ Δ[1] ⟶ L) :
    (sHom (tensor A K) (tensor A L)).δ 0 (tensorMapEdge A h) =
      homEquiv' _ _ (tensorMap A (ι₁ ≫ h)) :=
  Functor.functorHom_ext fun l θ => congrArg tensorDesc (funext fun a => congrArg tensorι
    (congrArg (fun t => h.app l (a, t)) (SSet.stdSimplex.ext (n := 1) _ _ fun i => by
      change (SimplexCategory.δ (0 : Fin 2)).toOrderHom (θ.unop.toOrderHom i) = (1 : Fin 2)
      generalize θ.unop.toOrderHom i = j
      fin_cases j
      rfl)))

theorem tensorMap_id : tensorMap A (𝟙 K) = 𝟙 (tensor A K) :=
  NatTrans.ext (funext fun _ => tensor_hom_ext fun _ =>
    (tensorι_desc _ _).trans (Category.comp_id _).symm)

/-- The copy at a vertex. -/
def vertexIncl (A : SimplicialObject (CommAlgCat.{u} k)) (v : K _⦋0⦌) : A ⟶ tensor A K where
  app n := tensorι (K.map (SimplexCategory.const n.unop ⦋0⦌ 0).op v)
  naturality n n' θ := by
    rw [tensorι_map, ← Functor.map_comp_apply]
    rfl

/-- The collapse of a tensor. -/
def collapse (A : SimplicialObject (CommAlgCat.{u} k)) (K : SSet.{u}) : tensor A K ⟶ A where
  app n := tensorDesc fun _ => 𝟙 _
  naturality n n' θ := tensor_hom_ext fun a => by
    rw [← Category.assoc, tensorι_map, Category.assoc, tensorι_desc, ← Category.assoc,
      tensorι_desc, Category.comp_id, Category.id_comp]

theorem vertexIncl_collapse (v : K _⦋0⦌) : vertexIncl A v ≫ collapse A K = 𝟙 A :=
  NatTrans.ext (funext fun _ => tensorι_desc _ _)

theorem collapse_vertexIncl (v : K _⦋0⦌) :
    collapse A K ≫ vertexIncl A v = tensorMap A (SSet.const v) :=
  NatTrans.ext (funext fun n => tensor_hom_ext fun a => by
    change tensorι a ≫ tensorDesc _ ≫ _ = tensorι a ≫ tensorDesc _
    rw [← Category.assoc, tensorι_desc, tensorι_desc, Category.id_comp]
    rfl)

/-- The contraction of a simplex to its first vertex. -/
def simplexContraction (m : SimplexCategory) :
    SSet.stdSimplex.obj m ⊗ Δ[1] ⟶ SSet.stdSimplex.{u}.obj m where
  app l := ↾fun x => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    { toFun := fun j => if (stdSimplex.objEquiv x.2).toOrderHom j = (0 : Fin 2) then 0
        else (stdSimplex.objEquiv x.1).toOrderHom j
      monotone' := fun i j hij => by
        dsimp only
        by_cases hj : (stdSimplex.objEquiv x.2).toOrderHom j = (0 : Fin 2)
        · have hi : (stdSimplex.objEquiv x.2).toOrderHom i = (0 : Fin 2) :=
            le_antisymm (le_of_le_of_eq ((stdSimplex.objEquiv x.2).toOrderHom.monotone hij) hj)
              (Fin.zero_le _)
          rw [if_pos hi, if_pos hj]
        · rw [if_neg hj]
          split_ifs
          · exact Fin.zero_le _
          · exact (stdSimplex.objEquiv x.1).toOrderHom.monotone hij })
  naturality _ _ _ := rfl

/-- The copy at any vertex of the tensor with a simplex is a weak equivalence. -/
theorem simplicialWeakEquivalences_vertexIncl (m : SimplexCategory)
    (v : (SSet.stdSimplex.{u}.obj m) _⦋0⦌) :
    ProductDiagram.simplicialWeakEquivalences k (vertexIncl A v) := by
  let v₀ : (SSet.stdSimplex.{u}.obj m) _⦋0⦌ :=
    stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ m 0)
  have e₀ : ι₀ ≫ simplexContraction m = SSet.const v₀ :=
    SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun a =>
      by
        change stdSimplex.objEquiv.symm _ = _
        refine congrArg stdSimplex.objEquiv.symm
          (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_)))
        rfl
  have e₁ : ι₁ ≫ simplexContraction m = 𝟙 _ :=
    SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun a =>
      by
        change stdSimplex.objEquiv.symm _ = a
        rw [Equiv.symm_apply_eq]
        refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_))
        rfl
  have hc : ProductDiagram.simplicialWeakEquivalences k (collapse A (SSet.stdSimplex.obj m)) := by
    refine simplicialWeakEquivalences_of_homotopies _ (vertexIncl A v₀)
      (tensorMapEdge A (simplexContraction m)) ?_ ?_ (constSimplex (𝟙 A) (op ⦋1⦌)) ?_ ?_
    · rw [δ_one_tensorMapEdge, e₀, collapse_vertexIncl]
    · rw [δ_zero_tensorMapEdge, e₁, tensorMap_id]
    · rw [SimplicialObject.δ, map_constSimplex, constSimplex_zero, vertexIncl_collapse]
    · rw [SimplicialObject.δ, map_constSimplex, constSimplex_zero]
  intro a
  have := (((simplicialPoints k).obj A).obj a).property
  have := (((simplicialPoints k).obj (tensor A (SSet.stdSimplex.obj m))).obj a).property
  have hid : (((simplicialPoints k).map (vertexIncl A v)).app a).hom ≫
      (((simplicialPoints k).map (collapse A (SSet.stdSimplex.obj m))).app a).hom = 𝟙 _ :=
    congrArg (fun φ => (((simplicialPoints k).map φ).app a).hom) (vertexIncl_collapse (A := A) v)
  change InfinityCat.IsHomotopyEquivalence (((simplicialPoints k).map (vertexIncl A v)).app a).hom
  refine InfinityCat.isHomotopyEquivalence_of_isWeakEquivalence
    ((InfinityCat.IsHomotopyEquivalence.isWeakEquivalence (hc a)).of_comp_right ?_)
  refine Eq.subst (motive := fun t => HigherCat.IsWeakEquivalence t) hid.symm ?_
  exact HigherCat.isWeakEquivalence_of_homotopyInverse _ (𝟙 _) (congrArg _ (Category.id_comp _))
    (congrArg _ (Category.id_comp _))

variable (k) in
/-- The projections of the copowers are weak equivalences. -/
theorem simplicialWeakEquivalences_proj (Y : (Cofibrant k)ᵒᵖ) (m : SimplexCategory)
    (t : Fin (m.len + 1)) :
    ProductDiagram.simplicialWeakEquivalences k ((copowers k).proj Y m t).unop.hom := by
  have h : ((copowers k).proj Y m t).unop.hom =
      vertexIncl Y.unop.obj (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ m t)) :=
    NatTrans.ext (funext fun n => by
      refine (Category.comp_id _).trans ?_
      rfl)
  rw [h]
  exact simplicialWeakEquivalences_vertexIncl m _

end DerivedGeometry.SimplicialAlgebra
