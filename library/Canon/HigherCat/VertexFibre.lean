import Canon.HigherCat.HomSpace

/-!
# Fibres of the vertices of a level of an n-uple simplicial space

For objects `a 0, …, a m` of an (n+1)-uple simplicial space `X` the simplices of the first
direction with these vertices form an n-uple simplicial space: the levelwise homotopy fibre over
the degenerate images of `a 0, …, a m` of the map `X_{m, •} ⟶ X_{0, •}^{m+1}` taking the
vertices. The power is bracketed to the right, so that for `m = 1` this is the space of arrows
`X.homSpace (a 0) (a 1)` and for `m = 2` the space of composition witnesses
`X.compSpace (a 0) (a 1) (a 2)`, both by definition. A monotone map of vertices induces a map
of fibres.

## Main definitions

* `HigherCat.nestedPower m Z`, with `nestedPower.lift` and `nestedPower.proj`: the power
  `Z ⊗ (Z ⊗ (⋯ ⊗ Z))` with `m + 1` factors.
* `HigherCat.NUpleSimplicialSpace.vertexFibre X a`: the simplices with vertices `a`.
* `HigherCat.NUpleSimplicialSpace.vertexFibreMap X φ h`: the map induced by a map of vertices.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

section NestedPower

variable {n : ℕ}

/-- The power `Z ⊗ (Z ⊗ (⋯ ⊗ Z))` of an n-uple simplicial space with `m + 1` factors. -/
noncomputable def nestedPower :
    (m : ℕ) → NUpleSimplicialSpace.{u} n → NUpleSimplicialSpace.{u} n
  | 0, Z => Z
  | m + 1, Z => Z ⊗ nestedPower m Z

/-- The map into the power given by its `m + 1` components. -/
noncomputable def nestedPower.lift {T Z : NUpleSimplicialSpace.{u} n} :
    (m : ℕ) → (Fin (m + 1) → (T ⟶ Z)) → (T ⟶ nestedPower m Z)
  | 0, f => f 0
  | m + 1, f => CartesianMonoidalCategory.lift (f 0) (nestedPower.lift m fun i => f i.succ)

/-- The projection of the power to its `i`-th factor. -/
noncomputable def nestedPower.proj {Z : NUpleSimplicialSpace.{u} n} :
    (m : ℕ) → Fin (m + 1) → (nestedPower m Z ⟶ Z)
  | 0, _ => 𝟙 Z
  | m + 1, i => Fin.cases (fst Z (nestedPower m Z))
      (fun j => snd Z (nestedPower m Z) ≫ nestedPower.proj m j) i

/-- The map into the power has the given components. -/
@[reassoc]
theorem nestedPower.lift_proj {T Z : NUpleSimplicialSpace.{u} n} :
    ∀ (m : ℕ) (f : Fin (m + 1) → (T ⟶ Z)) (i : Fin (m + 1)),
      nestedPower.lift m f ≫ nestedPower.proj m i = f i
  | 0, f, i => by
    obtain rfl : i = 0 := Fin.ext (by omega)
    exact Category.comp_id _
  | m + 1, f, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact lift_fst _ _
    · show CartesianMonoidalCategory.lift (f 0) _ ≫ snd _ _ ≫ nestedPower.proj m j = f j.succ
      rw [lift_snd_assoc]
      exact nestedPower.lift_proj m (fun i => f i.succ) j

/-- Maps into the power are equal when their components are. -/
theorem nestedPower.hom_ext {T Z : NUpleSimplicialSpace.{u} n} :
    ∀ (m : ℕ) {f g : T ⟶ nestedPower m Z},
      (∀ i, f ≫ nestedPower.proj m i = g ≫ nestedPower.proj m i) → f = g
  | 0, f, g, h => (Category.comp_id f).symm.trans ((h 0).trans (Category.comp_id g))
  | m + 1, f, g, h => by
    refine CartesianMonoidalCategory.hom_ext f g (h 0) ?_
    refine nestedPower.hom_ext m fun j => ?_
    exact (Category.assoc _ _ _).trans ((h j.succ).trans (Category.assoc _ _ _).symm)

end NestedPower

namespace NUpleSimplicialSpace

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1))

/-- The map `X_{m, •} ⟶ X_{0, •}^{m+1}` sending a simplex to its vertices. -/
noncomputable def vertices (m : ℕ) : X.curry _⦋m⦌ ⟶ nestedPower m (X.curry _⦋0⦌) :=
  nestedPower.lift m fun i => X.curry.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op

/-- The point of the power `X_{0, •}^{m+1}` given by the degenerate images of `m + 1` objects. -/
noncomputable def vertexPoint {m : ℕ} (a : Fin (m + 1) → X.Obj) :
    (Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj Δ[0] ⟶ nestedPower m (X.curry _⦋0⦌) :=
  nestedPower.lift m fun i => X.objPoint (a i)

/-- The n-uple simplicial space of simplices of the first direction with vertices
`a 0, …, a m`: its level `k` is the homotopy fibre over the degenerate images of these objects
of the map `X_{m, k} ⟶ X_{0, k}^{m+1}`. -/
noncomputable def vertexFibre {m : ℕ} (a : Fin (m + 1) → X.Obj) :
    NUpleSimplicialSpace.{u} n :=
  hoPullbackFunctor (X.vertices m) (X.vertexPoint a)

/-- The map of fibres given by a monotone map `φ` of vertices: a simplex goes to its image
under `φ`, and the paths at its vertices are selected accordingly. -/
noncomputable def vertexFibreMap {l m : ℕ} (φ : ⦋l⦌ ⟶ ⦋m⦌) {a : Fin (m + 1) → X.Obj}
    {b : Fin (l + 1) → X.Obj} (h : ∀ i, b i = a (φ.toOrderHom i)) :
    X.vertexFibre a ⟶ X.vertexFibre b :=
  hoPullbackFunctor.map (X.curry.map φ.op) (𝟙 _)
    (nestedPower.lift l fun i => nestedPower.proj m (φ.toOrderHom i))
    (nestedPower.hom_ext l fun i => by
      simp only [vertices, Category.assoc, nestedPower.lift_proj, ← Functor.map_comp, ← op_comp,
        SimplexCategory.const_comp])
    (nestedPower.hom_ext l fun i => by
      simp only [vertexPoint, Category.assoc, nestedPower.lift_proj, Category.id_comp, h])

/-- The fibre over two objects is the space of arrows between them. -/
theorem vertexFibre_pair (x y : X.Obj) : X.vertexFibre ![x, y] = X.homSpace x y :=
  rfl

/-- The fibre over three objects is the space of composition witnesses over them. -/
theorem vertexFibre_triple (x y z : X.Obj) : X.vertexFibre ![x, y, z] = X.compSpace x y z :=
  rfl

end NUpleSimplicialSpace

end HigherCat
