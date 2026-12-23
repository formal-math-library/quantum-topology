/-
Embeddings of planes in planes and their isotopies, as simplices of the ∞-category of oriented
disks.
-/
import Canon.Lemmas.FactorizationHomology.PlaneProduct

/-!
# The 1- and 2-morphisms of the oriented disks between planes

In the ∞-category of oriented disks the 1-morphisms are embeddings and the 2-morphisms are
isotopies, paths of embeddings.  Between disjoint unions of planes these are given by maps of
`ℝ²`.  This file turns such maps into simplices of `Disk2Op false false`.

* `Disk2Op.PlanesEmbedding m n`: a smooth embedding of `m` planes in `n` planes that preserves
  the orientation, given in coordinates; `PlanesEmbedding.refl`, `PlanesEmbedding.comp`.
* `Disk2Op.embeddingEdge f`: the edge of an embedding.
* `Disk2Op.isotopySimplex f g H …`: the 2-simplex of an isotopy `H` that ends at the composite
  of `f` and `g`; `Disk2Op.compositeSimplex f g` for the constant isotopy and
  `Disk2Op.homotopySimplex H …` when `g` is the identity.
-/

universe u

open scoped Manifold ContDiff Topology
open Module CategoryTheory Simplicial Opposite
open InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology

namespace Disk2Op

/-- A smooth embedding of `m` planes in `n` planes that preserves the orientation, in
coordinates: a plane `index i` for every `i` and a map of `ℝ²` into it, smooth, injective and
of positive Jacobian determinant, such that two planes that go to the same plane have disjoint
images.

See more: bzbj-integrating-quantum-groups p.16 ; entries p.4543
Convention: a plane stands for `ℝ²` with its standard coordinates and orientation; an embedding is a local diffeomorphism onto its image that preserves the orientation, so of positive Jacobian determinant. -/
structure PlanesEmbedding (m n : ℕ) where
  /-- The plane into which the `i`-th plane goes. -/
  index : Fin m → Fin n
  /-- The map of `ℝ²` by which it goes there. -/
  map : Fin m → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  smooth : ∀ i, ContDiff ℝ ∞ (map i)
  injective : ∀ i, Function.Injective (map i)
  positive : ∀ i p, 0 < LinearMap.det
    (fderiv ℝ (map i) p : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
  apart : ∀ i i', i < i' → index i = index i' → ∀ p q, map i p ≠ map i' q

namespace PlanesEmbedding

variable {l m n : ℕ}

/-- An embedding of planes is determined by its index map and its maps of `ℝ²`. -/
theorem ext' {f g : PlanesEmbedding m n} (hi : f.index = g.index) (hm : f.map = g.map) :
    f = g := by
  cases f; cases g; cases hi; cases hm; rfl

theorem refl_injective : Function.Injective (id : EuclideanSpace ℝ (Fin 2) → _) :=
  Function.injective_id

theorem refl_positive (p : EuclideanSpace ℝ (Fin 2)) : 0 < LinearMap.det
    (fderiv ℝ id p : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
  PlaneMap.det_fderiv_id_pos p

theorem refl_apart (n : ℕ) (i i' : Fin n) (h : i < i') (hi : id i = id i')
    (p q : EuclideanSpace ℝ (Fin 2)) : id p ≠ id q :=
  absurd hi h.ne

/-- Each map of an embedding of planes is injective. -/
theorem injective_map (f : PlanesEmbedding m n) (i : Fin m) : Function.Injective (f.map i) :=
  f.injective i

/-- Each map of an embedding of planes has positive Jacobian determinant. -/
theorem det_pos (f : PlanesEmbedding m n) (i : Fin m) (p : EuclideanSpace ℝ (Fin 2)) :
    0 < LinearMap.det
      (fderiv ℝ (f.map i) p : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
  f.positive i p

/-- The identity of `n` planes. -/
protected def refl (n : ℕ) : PlanesEmbedding n n where
  index := id
  map _ := id
  smooth _ := contDiff_id
  injective _ := refl_injective
  positive _ := refl_positive
  apart := refl_apart n

theorem comp_positive (f : PlanesEmbedding l m) (g : PlanesEmbedding m n) (i : Fin l)
    (p : EuclideanSpace ℝ (Fin 2)) : 0 < LinearMap.det
      (fderiv ℝ (g.map (f.index i) ∘ f.map i) p :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  rw [fderiv_comp p (((g.smooth _).differentiable (by simp)) _)
    (((f.smooth i).differentiable (by simp)) p)]
  change 0 < LinearMap.det ((fderiv ℝ (g.map (f.index i)) (f.map i p) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).comp
      (fderiv ℝ (f.map i) p : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))
  rw [LinearMap.det_comp]
  exact mul_pos (g.positive _ _) (f.positive _ _)

theorem comp_apart (f : PlanesEmbedding l m) (g : PlanesEmbedding m n) (i i' : Fin l)
    (h : i < i') (hi : g.index (f.index i) = g.index (f.index i'))
    (p q : EuclideanSpace ℝ (Fin 2)) :
    g.map (f.index i) (f.map i p) ≠ g.map (f.index i') (f.map i' q) := by
  rcases lt_trichotomy (f.index i) (f.index i') with h' | h' | h'
  · exact g.apart _ _ h' hi _ _
  · rw [← h']
    exact fun e => f.apart i i' h h' p q (g.injective_map _ e)
  · exact (g.apart _ _ h' hi.symm _ _).symm

/-- The composite of two embeddings of planes: `f`, then `g`. -/
def comp (f : PlanesEmbedding l m) (g : PlanesEmbedding m n) : PlanesEmbedding l n where
  index := g.index ∘ f.index
  map i := g.map (f.index i) ∘ f.map i
  smooth i := (g.smooth _).comp (f.smooth i)
  injective i := (g.injective _).comp (f.injective i)
  positive := comp_positive f g
  apart := comp_apart f g

theorem disjoint_range (f : PlanesEmbedding m n) (i i' : Fin m) (hii' : i ≠ i')
    (hi : f.index i = f.index i') :
    Disjoint
      (Set.range ((Surface.forget false).map
        (Surface.planeHom.{u} (f.map i) (f.smooth i) (f.injective_map i) (f.det_pos i))))
      (Set.range ((Surface.forget false).map
        (Surface.planeHom.{u} (f.map i') (f.smooth i') (f.injective_map i') (f.det_pos i')))) :=
  Surface.disjoint_range_forget_map_planeHom _ _ _ _ _ _ fun p q =>
    (lt_or_gt_of_ne hii').elim (fun h => f.apart i i' h hi p q)
      fun h => (f.apart i' i h hi.symm q p).symm

/-- The morphism of families of oriented planes that an embedding of planes is. -/
def toHom (f : PlanesEmbedding m n) :
    Fam.copies (Surface.forget.{u} false) (Surface.continuous_comp.{u} false) m
        (Surface.plane.{u} false) ⟶
      Fam.copies _ _ n (Surface.plane.{u} false) :=
  Fam.Hom.ofCopies f.index
    (fun i => Surface.planeHom (f.map i) (f.smooth i) (f.injective_map i) (f.det_pos i))
    (fun _ => Surface.injective_forget_map_planeHom _ _ _ _) f.disjoint_range

/-- The identity embedding is the identity morphism. -/
theorem toHom_refl (n : ℕ) : (PlanesEmbedding.refl n).toHom.{u} = 𝟙 _ :=
  (Fam.Hom.ofCopies_congr rfl (funext fun _ => Surface.planeHom_id _ _ _) _ _ (fun _ => by
    rw [(Surface.forget false).map_id]
    exact Function.injective_id) (fun _ _ hii' hi => absurd hi hii')).trans
      (Fam.Hom.ofCopies_id _ _)

/-- The morphism of a composite is the composite of the morphisms. -/
theorem toHom_comp (f : PlanesEmbedding l m) (g : PlanesEmbedding m n) :
    (f.comp g).toHom.{u} = f.toHom ≫ g.toHom :=
  rfl

/-- A family of embeddings of planes with a fixed index map, continuous in the parameter and the
point, gives a continuous family of morphisms. -/
theorem continuous_toHom {T : Type*} [TopologicalSpace T] (H : T → PlanesEmbedding m n)
    (α : Fin m → Fin n) (hindex : ∀ t, (H t).index = α)
    (hcont : ∀ i, Continuous fun q : T × EuclideanSpace ℝ (Fin 2) => (H q.1).map i q.2) :
    Continuous fun t => (H t).toHom.{u} := by
  have h : (fun t => (H t).toHom.{u}) = fun t => Fam.Hom.ofCopies α
      (fun i => Surface.planeHom ((H t).map i) ((H t).smooth i) ((H t).injective_map i)
        ((H t).det_pos i))
      (fun _ => Surface.injective_forget_map_planeHom _ _ _ _)
      (fun i i' hii' hi => (H t).disjoint_range i i' hii' (by rw [hindex t]; exact hi)) :=
    funext fun t => Fam.Hom.ofCopies_congr (hindex t) rfl _ _ _ _
  rw [h]
  refine Fam.Hom.continuous_ofCopies α _ _ _ fun i => ?_
  exact Surface.continuous_planeHom (fun t => (H t).map i) _ _ _ (hcont i)

end PlanesEmbedding

variable {l m n : ℕ}

/-- The edge of the ∞-category of oriented disks given by an embedding of `m` planes in `n`
planes: the 1-morphism that this embedding is, from the family of `m` planes to the family of
`n` planes.

See more: bzbj-integrating-quantum-groups p.16 ; entries p.4543
Convention: the disjoint union of `m` planes is the family with `m` members, as in the operadic presentation of the symmetric monoidal category of disks; the embedding is given by maps of `ℝ²` in the standard coordinates. -/
def embeddingEdge (f : PlanesEmbedding m n) : (Disk2Op.{u} false false : SSet.{u + 1}) _⦋1⦌ :=
  edge f.toHom

/-- An isotopy of embeddings of planes with a fixed index map as a path of morphisms, when its
end is a given composite. -/
def isotopyPath (f : PlanesEmbedding l m) (g : PlanesEmbedding m n)
    (H : unitInterval → PlanesEmbedding l n) (hindex : ∀ t, (H t).index = g.index ∘ f.index)
    (hcont : ∀ i, Continuous fun q : unitInterval × EuclideanSpace ℝ (Fin 2) =>
      (H q.1).map i q.2)
    (hend : H 1 = f.comp g) : Path (H 0).toHom.{u} (f.toHom ≫ g.toHom) where
  toFun t := (H t).toHom
  continuous_toFun := PlanesEmbedding.continuous_toHom H _ hindex hcont
  source' := rfl
  target' := (congrArg PlanesEmbedding.toHom hend).trans (f.toHom_comp g)

/-- The 2-simplex of the ∞-category of oriented disks given by an isotopy `H`, continuous in the
time and the point, that ends at the composite of the embeddings `f` and `g`: the 2-morphism
that this isotopy is.  Its edges are those of `f`, of `g` and of the embedding `H 0` at which
the isotopy starts, and its homotopy is the path `t ↦ H t` in the space of embeddings.

See more: bzbj-integrating-quantum-groups p.16 ; entries p.4543
Convention: an isotopy of embeddings of planes keeps the plane into which each plane goes; it is read from `H 0`, the long edge, to the composite, as a homotopy coherent nerve does. -/
def isotopySimplex (f : PlanesEmbedding l m) (g : PlanesEmbedding m n)
    (H : unitInterval → PlanesEmbedding l n) (hindex : ∀ t, (H t).index = g.index ∘ f.index)
    (hcont : ∀ i, Continuous fun q : unitInterval × EuclideanSpace ℝ (Fin 2) =>
      (H q.1).map i q.2)
    (hend : H 1 = f.comp g) : (Disk2Op.{u} false false : SSet.{u + 1}) _⦋2⦌ :=
  triangle f.toHom g.toHom (isotopyPath f g H hindex hcont hend)

/-- The 2-simplex of two composable embeddings of planes, with the constant isotopy. -/
def compositeSimplex (f : PlanesEmbedding l m) (g : PlanesEmbedding m n) :
    (Disk2Op.{u} false false : SSet.{u + 1}) _⦋2⦌ :=
  isotopySimplex f g (fun _ => f.comp g) (fun _ => rfl)
    (fun i => ((f.comp g).smooth i).continuous.comp continuous_snd) rfl

/-- The 2-simplex of an isotopy `H` with constant index map: its first edge is the end of `H`,
its second edge is an identity and its third edge is the origin of `H`. -/
def homotopySimplex (H : unitInterval → PlanesEmbedding m n)
    (hindex : ∀ t, (H t).index = (H 1).index)
    (hcont : ∀ i, Continuous fun q : unitInterval × EuclideanSpace ℝ (Fin 2) =>
      (H q.1).map i q.2) :
    (Disk2Op.{u} false false : SSet.{u + 1}) _⦋2⦌ :=
  isotopySimplex (H 1) (PlanesEmbedding.refl n) H hindex hcont (PlanesEmbedding.ext' rfl rfl)

end Disk2Op

end FactorizationHomology
