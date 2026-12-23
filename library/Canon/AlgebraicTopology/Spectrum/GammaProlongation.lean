/-
The prolongation of a Γ-space to based spaces, formed in compactly generated spaces.
-/
import Canon.Lemmas.Topology.CompactlyGeneratedTopology
import Canon.Topology.Homotopy.Basic
import Mathlib.CategoryTheory.Category.Pointed
import Mathlib.CategoryTheory.Limits.Shapes.End
import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace

/-!
# The prolongation of a Γ-space

A Γ-space `F` assigns a based space `F(n₊)` to each of the based sets `n₊ = {0, 1, …, n}`.  Its
prolongation extends it to all based spaces: the value at `K` is the coend of the spaces
`F(n₊) × Kⁿ`, formed in compactly generated spaces.

## Main definitions

* `GammaCG.Index`: the category `Γ` of the based sets `n₊` and based maps.
* `GammaCG.kification`: the compactly generated topology on a space, as a functor.
* `GammaCG.power K`: the spaces `Kⁿ` of based maps `n₊ → K`, contravariant in `n₊`.
* `GammaCG.prolongation F`: the prolongation of `F`, a functor from based spaces to based spaces.
-/

universe u

open CategoryTheory Limits Opposite

noncomputable section

namespace GammaCG

/-- The based set `n₊ = {0, 1, …, n}`, with base point `0`. -/
abbrev plus (n : ℕ) : Pointed.{0} := Pointed.of (0 : Fin (n + 1))

/-- The category `Γ`: its objects are the natural numbers, `n` standing for the based set `n₊`,
and its morphisms from `m` to `n` are the maps `m₊ → n₊` which preserve the base point. -/
abbrev Index : Type := InducedCategory Pointed.{0} plus

/-- The object `n₊` of the category `Γ`. -/
abbrev Index.of (n : ℕ) : Index := n

/-- The k-ification of a space: the same points with the compactly generated topology, in which a
set is closed when its preimage under every continuous map from a compact Hausdorff space is
closed.  A continuous map is sent to itself. -/
def kification : TopCat.{u} ⥤ TopCat.{u} where
  obj X := @TopCat.of X (TopologicalSpace.compactlyGenerated.{u} X)
  map {X Y} f := @TopCat.ofHom X Y (TopologicalSpace.compactlyGenerated.{u} X)
    (TopologicalSpace.compactlyGenerated.{u} Y)
    (@ContinuousMap.mk X Y (TopologicalSpace.compactlyGenerated.{u} X)
      (TopologicalSpace.compactlyGenerated.{u} Y) f.hom
      (TopologicalSpace.continuous_compactlyGenerated_map f.hom.continuous))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The powers `Kⁿ` of a based space `K`: the space of based maps `n₊ → K`, that is of tuples
`(k₀, k₁, …, kₙ)` in `K` with `k₀` the base point, in the product topology.  A based map
`α : m₊ → n₊` acts by `(k_i)_i ↦ (k_{α(j)})_j`, from `Kⁿ` to `Kᵐ`, and a based map `g : K → L`
by `(k_i)_i ↦ (g(k_i))_i`. -/
def power : PointedTopCat.{u} ⥤ Indexᵒᵖ ⥤ TopCat.{u} where
  obj K :=
    { obj n := TopCat.of {k : (plus n.unop).X → K.right // k (plus n.unop).point = K.pt}
      map {n _} α := TopCat.ofHom ⟨fun k => ⟨fun j => k.1 (α.unop.hom.toFun j),
          (congrArg k.1 α.unop.hom.map_point).trans k.2⟩,
        Continuous.subtype_mk (continuous_pi fun j =>
          (continuous_apply (α.unop.hom.toFun j)).comp
            (continuous_subtype_val (p := fun k : (plus n.unop).X → K.right =>
              k (plus n.unop).point = K.pt))) _⟩
      map_id _ := rfl
      map_comp _ _ := rfl }
  map g :=
    { app _ := TopCat.ofHom ⟨fun k => ⟨g.right.hom ∘ k.1, (congrArg g.right.hom k.2).trans
          (congrArg (fun φ => φ.hom PUnit.unit) (Under.w g))⟩,
        (continuous_pi fun j => g.right.hom.continuous.comp
          ((continuous_apply j).comp continuous_subtype_val)).subtype_mk _⟩
      naturality _ _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The spaces `F(n₊) × Kᵐ`, with the compactly generated topology of the product: covariant in
`n₊` through `F`, contravariant in `m₊` and covariant in `K` through the powers of `K`. -/
def integrand (F : Index ⥤ PointedTopCat.{u}) :
    PointedTopCat.{u} ⥤ Indexᵒᵖ ⥤ Index ⥤ TopCat.{u} where
  obj K :=
    { obj m :=
        { obj n := kification.obj (TopCat.of ((F.obj n).right × (power.obj K).obj m))
          map β := kification.map (TopCat.ofHom ⟨Prod.map (F.map β).right.hom id,
            (F.map β).right.hom.continuous.prodMap continuous_id⟩)
          map_id _ := by
            rw [F.map_id]
            rfl
          map_comp β γ := by
            rw [F.map_comp]
            rfl }
      map α :=
        { app n := kification.map (TopCat.ofHom
            (X := TopCat.of ((F.obj n).right × (power.obj K).obj _))
            ⟨Prod.map id ((power.obj K).map α).hom,
              continuous_id.prodMap ((power.obj K).map α).hom.continuous⟩)
          naturality _ _ _ := rfl }
      map_id _ := rfl
      map_comp _ _ := rfl }
  map g :=
    { app m :=
        { app n := kification.map (TopCat.ofHom
            (X := TopCat.of ((F.obj n).right × (power.obj _).obj m))
            ⟨Prod.map id ((power.map g).app m).hom,
              continuous_id.prodMap ((power.map g).app m).hom.continuous⟩)
          naturality _ _ _ := rfl }
      naturality _ _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The **prolongation** of a Γ-space `F` to based spaces: the functor which sends a based space
`K` to the coend `F(K) = ∫^{n₊ ∈ Γ} F(n₊) × Kⁿ`, the quotient of the disjoint union of the spaces
`F(n₊) × Kⁿ` in which, for every based map `α : m₊ → n₊`, every `x` in `F(m₊)` and every `k` in
`Kⁿ`, the point `(F(α)(x), k)` of `F(n₊) × Kⁿ` is identified with the point `(x, α^*(k))` of
`F(m₊) × Kᵐ`, where `α^*(k_1, …, k_n) = (k_{α(1)}, …, k_{α(m)})` and `k_0` is the base point of
`K`.  The products are those of compactly generated spaces, and the base point of `F(K)` is the
class of the base point of `F(0₊)` with the one point of `K⁰`.

See more: schwede-global-homotopy-theory p.455
See more: schwede-global-homotopy-theory p.456
See more: schwede-global-homotopy-theory p.773
Convention: compactly generated means that a set is closed when its preimages under all continuous maps from compact Hausdorff spaces are (a k-space; weak Hausdorff is not asked); products are Kelleyfied; `F(0₊)` need not be a point, nor `F(n₊)` and `K` compactly generated: the formula is used as it stands. -/
def prolongation (F : Index ⥤ PointedTopCat.{u}) : PointedTopCat.{u} ⥤ PointedTopCat.{u} :=
  Functor.toUnder (integrand F ⋙ coendFunctor Index TopCat.{u}) _
    (fun K => TopCat.ofHom (ContinuousMap.const _ (coend.ι ((integrand F).obj K)
      (Index.of 0) ((F.obj (Index.of 0)).pt, ⟨fun _ => K.pt, rfl⟩))))
    fun {K L} g => by
      ext
      change (coend.map ((integrand F).map g))
          ((coend.ι ((integrand F).obj K) (Index.of 0)) _) =
        (coend.ι ((integrand F).obj L) (Index.of 0)) _
      refine (ConcreteCategory.congr_hom (coend.ι_map ((integrand F).map g)
        (Index.of 0)) ((F.obj (Index.of 0)).pt,
          ⟨fun _ => K.pt, rfl⟩)).trans ?_
      exact congrArg (coend.ι ((integrand F).obj L) _) (Prod.ext rfl (Subtype.ext (funext fun _ =>
        congrArg (fun φ => φ.hom PUnit.unit) (Under.w g))))

end GammaCG
