import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley
import Canon.AlgebraicTopology.SimplicialSet.TwistedArrow
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Elements

/-!
# Discrete simplicial sets

A simplicial set is discrete if all its simplices are degeneracies of vertices.  Maps and homotopies
out of it may be given vertex by vertex.  The fibres of the nerve of a category of elements over the
nerve of its base are discrete.

## Main results

* `AdditionalLemmas.DiscreteFibres.IsDiscrete`: discrete simplicial sets.
* `AdditionalLemmas.DiscreteFibres.IsDiscrete.lift`, `AdditionalLemmas.DiscreteFibres.IsDiscrete.toHomotopy`:
  maps and homotopies with given values at the vertices.
* `AdditionalLemmas.DiscreteFibres.isDiscrete_fiber`: the fibres of a category of elements are discrete.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace AdditionalLemmas.DiscreteFibres

/-- Every simplex of `K` is a degeneracy of a vertex: `K` is a set, seen as a simplicial set. -/
def IsDiscrete (K : SSet.{u}) : Prop :=
  ∀ (n : SimplexCategoryᵒᵖ) (x : K.obj n), ∃ v : K _⦋0⦌, x = K.map (n.unop.const ⦋0⦌ 0).op v

/-- The first vertex of a simplex. -/
def firstVertex {K : SSet.{u}} {n : SimplexCategoryᵒᵖ} (x : K.obj n) : K _⦋0⦌ :=
  K.map (SimplexCategory.const ⦋0⦌ n.unop 0).op x

/-- The first vertex of a vertex. -/
theorem firstVertex_eq {K : SSet.{u}} (x : K _⦋0⦌) : firstVertex x = x :=
  (congrArg (fun f => K.map (Quiver.Hom.op f) x)
    (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _))).trans (Functor.map_id_apply _ _ _)

/-- The edge of a homotopy at a vertex. -/
def homotopyEdge {K X : SSet.{u}} {f g : K ⟶ X} (H : SSet.Homotopy f g) (k : K _⦋0⦌) : X _⦋1⦌ :=
  H.h.app _ ((K.σ 0 k, stdSimplex.objEquiv.symm (𝟙 _)) : (K ⊗ Δ[1] : SSet.{u}) _⦋1⦌)

namespace IsDiscrete

variable {K L X : SSet.{u}}

/-- The simplices with a common face have the same first vertex. -/
theorem firstVertex_map (hK : IsDiscrete K) {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (x : K.obj n) :
    firstVertex (K.map f x) = firstVertex x := by
  obtain ⟨v, rfl⟩ := hK n x
  simp only [firstVertex, ← Functor.map_comp_apply]
  exact congrArg (fun g : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌ => K.map g.op v)
    (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- The two ends of an edge agree. -/
theorem δ_eq (hK : IsDiscrete K) (k : K _⦋1⦌) : K.δ 0 k = K.δ 1 k := by
  obtain ⟨v, rfl⟩ := hK _ k
  simp only [SimplicialObject.δ, ← Functor.map_comp_apply]
  rfl

/-- Maps out of a discrete simplicial set are determined by their values at the vertices. -/
theorem hom_ext (hK : IsDiscrete K) {f g : K ⟶ X} (h : ∀ v : K _⦋0⦌, f.app _ v = g.app _ v) :
    f = g := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_
  obtain ⟨v, rfl⟩ := hK n x
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply, h]

/-- The map with given values at the vertices. -/
def lift (hK : IsDiscrete K) (f : K _⦋0⦌ → X _⦋0⦌) : K ⟶ X where
  app n := TypeCat.ofHom fun x => X.map (n.unop.const ⦋0⦌ 0).op (f (firstVertex x))
  naturality n m g := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change X.map _ (f (firstVertex (K.map g x))) = X.map g (X.map _ (f (firstVertex x)))
    rw [hK.firstVertex_map, ← Functor.map_comp_apply]
    rfl

/-- The map with given values at the vertices has these values. -/
theorem lift_app (hK : IsDiscrete K) (f : K _⦋0⦌ → X _⦋0⦌) (v : K _⦋0⦌) :
    (hK.lift f).app _ v = f v :=
  (firstVertex_eq (f (firstVertex v))).trans (congrArg f (firstVertex_eq v))

/-- The homotopy with given edges at the vertices. -/
def toHomotopy (hK : IsDiscrete K) {f g : K ⟶ X} (e : ∀ k : K _⦋0⦌, Edge (f.app _ k) (g.app _ k)) :
    SSet.Homotopy f g where
  h :=
    { app n := TypeCat.ofHom fun x => (yonedaEquiv.symm (e (firstVertex x.1)).edge).app n x.2
      naturality n m θ := by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        change (yonedaEquiv.symm (e (firstVertex (K.map θ x.1))).edge).app m
            ((Δ[1] : SSet.{u}).map θ x.2) =
          X.map θ ((yonedaEquiv.symm (e (firstVertex x.1)).edge).app n x.2)
        rw [hK.firstVertex_map, NatTrans.naturality_apply] }
  h₀ := hK.hom_ext fun k => by
    refine ((congrArg (fun v => (yonedaEquiv.symm (e v).edge).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0)) (firstVertex_eq k)).trans ?_).trans (e k).src_eq
    refine congrArg (fun g : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ => X.map g.op (e k).edge) ?_
    ext i; fin_cases i; rfl
  h₁ := hK.hom_ext fun k => by
    refine ((congrArg (fun v => (yonedaEquiv.symm (e v).edge).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 1)) (firstVertex_eq k)).trans ?_).trans (e k).tgt_eq
    refine congrArg (fun g : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ => X.map g.op (e k).edge) ?_
    ext i; fin_cases i; rfl
  rel := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.1.2.elim

/-- The homotopy with given edges at the vertices has these edges. -/
theorem homotopyEdge_toHomotopy (hK : IsDiscrete K) {f g : K ⟶ X}
    (e : ∀ k : K _⦋0⦌, Edge (f.app _ k) (g.app _ k)) (k : K _⦋0⦌) :
    homotopyEdge (hK.toHomotopy e) k = (e k).edge := by
  change yonedaEquiv (yonedaEquiv.symm (e (firstVertex (K.σ 0 k))).edge) = _
  rw [Equiv.apply_symm_apply]
  exact congrArg (fun k => (e k).edge) ((hK.firstVertex_map _ k).trans (firstVertex_eq k))

/-- The twisted arrows of a discrete simplicial set. -/
theorem edgewiseSubdivision (hK : IsDiscrete K) : IsDiscrete (edgewiseSubdivision.obj K) :=
  fun n x => by
  obtain ⟨v, hv⟩ := hK _ (show K.obj (Opposite.op (SimplexCategory.edgewise.obj n.unop)) from x)
  exact ⟨K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v, hv.trans
    ((congrArg (fun g => K.map (Quiver.Hom.op g) v) (Subsingleton.elim _ _)).trans
      (Functor.map_comp_apply K (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
        (SimplexCategory.edgewise.map (n.unop.const ⦋0⦌ 0)).op v))⟩

/-- The product of two discrete simplicial sets. -/
theorem prod (hK : IsDiscrete K) (hL : IsDiscrete L) : IsDiscrete (K ⊗ L) := fun n x => by
  obtain ⟨v, hv⟩ := hK n x.1
  obtain ⟨w, hw⟩ := hL n x.2
  exact ⟨(v, w), Prod.ext hv hw⟩

/-- The opposite of a discrete simplicial set. -/
theorem op (hK : IsDiscrete K) : IsDiscrete K.op := fun n x => by
  obtain ⟨v, hv⟩ := hK n (opObjEquiv x)
  refine ⟨opObjEquiv.symm v, opObjEquiv.injective (hv.trans ?_)⟩
  rw [op_map]
  simp only [Equiv.apply_symm_apply]
  congr 1

end IsDiscrete

section Elements

variable {D : Type} [Category.{0} D] {I : Type} [Category.{0} I] {F : D ⥤ Type}

/-- A functor to a category of elements is determined by the functor beneath and its elements. -/
theorem functor_ext {L L' : I ⥤ F.Elements}
    (h : L ⋙ CategoryOfElements.π F = L' ⋙ CategoryOfElements.π F)
    (h' : ∀ i, (L.obj i).2 ≍ (L'.obj i).2) : L = L' := by
  have ho : ∀ i, L.obj i = L'.obj i := fun i => Sigma.ext (Functor.congr_obj h i) (h' i)
  refine CategoryTheory.Functor.ext ho fun i j f => (CategoryOfElements.π F).map_injective ?_
  simpa only [Functor.map_comp, eqToHom_map, Functor.comp_map] using Functor.congr_hom h f

/-- Equal functors carry equal elements to equal elements. -/
theorem map_heq {G G' : I ⥤ D} (h : G = G') {i j : I} (f : i ⟶ j) {x : F.obj (G.obj i)}
    {x' : F.obj (G'.obj i)} (hx : x ≍ x') : F.map (G.map f) x ≍ F.map (G'.map f) x' := by
  subst h
  rw [eq_of_heq hx]

/-- Equal objects of a category of elements have equal elements. -/
theorem snd_heq {a b : F.Elements} (h : a = b) : a.2 ≍ b.2 := by
  subst h
  rfl

/-- A simplex of the nerve of a category of elements is determined by the simplex beneath and its
first vertex. -/
theorem composableArrows_ext {n : ℕ} {L L' : ComposableArrows F.Elements n}
    (h : L ⋙ CategoryOfElements.π F = L' ⋙ CategoryOfElements.π F)
    (h' : L.obj 0 = L'.obj 0) : L = L' :=
  functor_ext h fun i =>
    ((heq_of_eq (L.map (homOfLE (Fin.zero_le i))).2.symm).trans
      (map_heq h (homOfLE (Fin.zero_le i)) (snd_heq h'))).trans
        (heq_of_eq (L'.map (homOfLE (Fin.zero_le i))).2)

end Elements

/-- A simplex of a fibre is determined by its image. -/
theorem fiber_ext {C X : SSet.{u}} {q : C ⟶ X} {x : X _⦋0⦌} {n : SimplexCategoryᵒᵖ}
    {s t : (fiber q x).obj n} (h : (pullback.fst _ _ : fiber q x ⟶ C).app _ s =
      (pullback.fst _ _ : fiber q x ⟶ C).app _ t) : s = t := by
  obtain ⟨n⟩ := n
  induction n using SimplexCategory.rec with | _ n => ?_
  refine yonedaEquiv.symm.injective (pullback.hom_ext (yonedaEquiv.injective ?_)
    (stdSimplex.isTerminalObj₀.hom_ext _ _))
  rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact h

/-- The nerve of a category of elements has discrete fibres over the nerve of its base, also if the
latter is embedded in a larger simplicial set. -/
theorem isDiscrete_fiber {D : Type} [Category.{0} D] {F : D ⥤ Type} {Y : SSet.{0}}
    (j : nerve D ⟶ Y) (hj : ∀ n, Function.Injective (j.app n)) (y : Y _⦋0⦌) :
    IsDiscrete (fiber (nerveMap (CategoryOfElements.π F) ≫ j) y) := by
  intro n x
  refine ⟨firstVertex x, fiber_ext ?_⟩
  rw [firstVertex, NatTrans.naturality_apply, NatTrans.naturality_apply]
  generalize hL : (pullback.fst _ _ :
    fiber (nerveMap (CategoryOfElements.π F) ≫ j) y ⟶ _).app n x = L
  have hy : j.app n ((nerveMap (CategoryOfElements.π F)).app n L) =
      Y.map (n.unop.const ⦋0⦌ 0).op y := by
    rw [← hL]
    exact congrArg (fun f => f.app n x) (pullback.condition
      (f := nerveMap (CategoryOfElements.π F) ≫ j) (g := const (X := Δ[0]) y))
  obtain ⟨n⟩ := n
  induction n using SimplexCategory.rec with | _ n => ?_
  refine composableArrows_ext (hj _ (hy.trans ?_)) rfl
  change _ = (nerveMap (CategoryOfElements.π F) ≫ j).app _ ((nerve F.Elements).map _
    ((nerve F.Elements).map _ L))
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
  change _ = Y.map _ (Y.map _ (j.app _ ((nerveMap (CategoryOfElements.π F)).app _ L)))
  rw [hy, ← Functor.map_comp_apply, ← Functor.map_comp_apply]
  rfl

end AdditionalLemmas.DiscreteFibres
