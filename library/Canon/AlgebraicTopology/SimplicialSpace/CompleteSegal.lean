import Canon.AlgebraicTopology.HomotopyLimit.Pullback
import Canon.AlgebraicTopology.SimplicialSpace.Segal
/-!
# Complete Segal spaces

The file states the Segal condition and completeness for simplicial topological spaces, with mapping
spaces that are homotopy fibres, and defines Dwyer–Kan equivalences and completions of Segal spaces.
It also contains categories without identities and their nerves.
-/

universe v u w₁ w₂ w₃

open CategoryTheory Opposite Simplicial SimplexCategory unitInterval

namespace ContinuousMap

variable {X : Type w₁} {Y : Type w₂} {Z : Type w₃} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

/-- The map from the pullback of `p` and `q` to their homotopy pullback that adds to a pair of
points with the same image the constant path at this image. -/
def toHomotopyPullback (p : C(Y, X)) (q : C(Z, X)) :
    C({x : Y × Z // p x.1 = q x.2}, HomotopyPullback p q) where
  toFun x := ⟨(const I (p x.1.1), x.1), rfl, x.2⟩
  continuous_toFun := ((continuous_const'.comp (p.continuous.comp
    (continuous_fst.comp continuous_subtype_val))).prodMk continuous_subtype_val).subtype_mk _

end ContinuousMap

namespace CategoryTheory.SimplicialObject

variable (X : SimplicialObject TopCat.{u})

/-- The mapping space from the point `x` to the point `y` of `X₀`: the points of `X₁`, each with a
path in `X₀ × X₀` from the pair of its source and its target to `(x, y)`. -/
abbrev MappingSpace (x y : X _⦋0⦌) : Type u :=
  ContinuousMap.HomotopyPullback ((X.δ 1).hom.prodMk (X.δ 0).hom)
    (ContinuousMap.const PUnit.{u + 1} (x, y))

/-- The path components of the mapping space from `x` to `y`. -/
abbrev MappingClasses (x y : X _⦋0⦌) : Type u :=
  ZerothHomotopy (X.MappingSpace x y)

/-- The point `f` of `X₁` has the source `x` and the target `y`, and `a` is the path component of
`f`, taken with the constant path, in the mapping space from `x` to `y`. -/
def IsClassOf (f : X _⦋1⦌) {x y : X _⦋0⦌} (a : X.MappingClasses x y) : Prop :=
  ∃ h : (X.δ 1 f, X.δ 0 f) = (x, y), ZerothHomotopy.mk (ContinuousMap.toHomotopyPullback
    ((X.δ 1).hom.prodMk (X.δ 0).hom) (ContinuousMap.const PUnit (x, y)) ⟨(f, PUnit.unit), h⟩) = a

/-- The path component `c` is a composite of `a` and `b`: some point of `X₂` has edges that
represent `a` (from the vertex `0` to `1`), `b` (from `1` to `2`) and `c` (from `0` to `2`), with
paths from its three vertices to `x`, `y` and `z` that the edges share. -/
def Composes {x y z : X _⦋0⦌} (a : X.MappingClasses x y) (b : X.MappingClasses y z)
    (c : X.MappingClasses x z) : Prop :=
  ∃ (s : X _⦋2⦌) (p : X.MappingSpace x y) (q : X.MappingSpace y z) (r : X.MappingSpace x z),
    p.1.2.1 = X.δ 2 s ∧ q.1.2.1 = X.δ 0 s ∧ r.1.2.1 = X.δ 1 s ∧
    (∀ t, (p.1.1 t).1 = (r.1.1 t).1 ∧ (p.1.1 t).2 = (q.1.1 t).1 ∧ (q.1.1 t).2 = (r.1.1 t).2) ∧
    ZerothHomotopy.mk p = a ∧ ZerothHomotopy.mk q = b ∧ ZerothHomotopy.mk r = c

/-- The point `f` of `X₁` is invertible: some path component of the mapping space in the other
direction has composites with that of `f`, in both orders, that are the path components of
degenerate edges. -/
def IsInvertible (f : X _⦋1⦌) : Prop :=
  ∃ (x y : X _⦋0⦌) (a : ZerothHomotopy (X.MappingSpace x y))
    (b : ZerothHomotopy (X.MappingSpace y x)) (ex : ZerothHomotopy (X.MappingSpace x x))
    (ey : ZerothHomotopy (X.MappingSpace y y)), X.IsClassOf f a ∧ X.IsClassOf (X.σ 0 x) ex ∧
    X.IsClassOf (X.σ 0 y) ey ∧ X.Composes a b ex ∧ X.Composes b a ey

/-- The set of invertible points of `X₁`. -/
def invertibles : Set (X _⦋1⦌) :=
  {f | X.IsInvertible f}

/-- The Segal map from `X` at `n + 1` to the space of chains of `n + 1` points of `X₁`, each with a
path from its target to the source of the next: a simplex goes to the edges between its consecutive
vertices, with constant paths. -/
def homotopySegalMap (n : ℕ) : C(X _⦋n + 1⦌, {e : (Fin (n + 1) → X _⦋1⦌) × (Fin n → C(I, X _⦋0⦌)) //
    ∀ i : Fin n, e.2 i 0 = X.δ 0 (e.1 i.castSucc) ∧ e.2 i 1 = X.δ 1 (e.1 i.succ)}) where
  toFun s := ⟨(fun i => X.map (mkOfSucc i).op s,
    fun i => ContinuousMap.const I (X.δ 0 (X.map (mkOfSucc i.castSucc).op s))), fun i => ⟨rfl, by
      show X.δ 0 (X.map (mkOfSucc i.castSucc).op s) = X.δ 1 (X.map (mkOfSucc i.succ).op s)
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, SimplicialObject.δ_def,
        SimplicialObject.δ_def, ← X.map_comp, ← X.map_comp, ← op_comp, ← op_comp,
        SimplexCategory.δ_zero_mkOfSucc, SimplexCategory.δ_one_mkOfSucc, Fin.succ_castSucc]⟩⟩
  continuous_toFun := Continuous.subtype_mk (Continuous.prodMk
    (continuous_pi fun i => (X.map (mkOfSucc i).op).hom.continuous)
    (continuous_pi fun i : Fin n => ContinuousMap.continuous_const'.comp
      ((X.δ 0).hom.continuous.comp (X.map (mkOfSucc i.castSucc).op).hom.continuous))) _

/-- The Segal maps of the simplicial space `X` are weak homotopy equivalences. -/
def IsSegalSpace : Prop :=
  ∀ n : ℕ, DeltaGenerated.weakHomotopyEquivalences
    (TopCat.toDeltaGenerated.map (TopCat.ofHom (X.homotopySegalMap n)))

/-- The degenerate edges are invertible, and the map that sends a point of `X₀` to its degenerate
edge is a weak homotopy equivalence to the space of invertible points of `X₁`. -/
def IsComplete : Prop :=
  ∃ h : ∀ x : X _⦋0⦌, X.σ 0 x ∈ X.invertibles, DeltaGenerated.weakHomotopyEquivalences
    (TopCat.toDeltaGenerated.map (TopCat.ofHom
      ⟨fun x => (⟨X.σ 0 x, h x⟩ : X.invertibles), (X.σ 0).hom.continuous.subtype_mk _⟩))

/-- The simplicial space `X` is a Segal space and complete. -/
def IsCompleteSegalSpace : Prop :=
  X.IsSegalSpace ∧ X.IsComplete

end CategoryTheory.SimplicialObject

namespace CategoryTheory

/-- A category that need not have identities: objects and arrows with an associative composition. -/
class NonUnitalCategory (obj : Type u) : Type max u (v + 1) extends Quiver.{v} obj where
  /-- The composite of two arrows, the first one first. -/
  comp {X Y Z : obj} : (X ⟶ Y) → (Y ⟶ Z) → (X ⟶ Z)
  assoc {W X Y Z : obj} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    comp (comp f g) h = comp f (comp g h)

/-- The objects and arrows of a category with their composition, without the identities. -/
abbrev Category.toNonUnitalCategory (C : Type u) [Category.{v} C] : NonUnitalCategory.{v} C where
  toQuiver := CategoryStruct.toQuiver
  comp f g := f ≫ g
  assoc f g h := by simp

namespace NonUnitalCategory

variable (C : Type u) [NonUnitalCategory.{v} C]

/-- A chain of `n` composable arrows with its composites: `n + 1` objects and an arrow from each to
every later one, compatible with composition. -/
structure ComposableChain (n : ℕ) where
  /-- The objects of the chain. -/
  obj : Fin (n + 1) → C
  /-- The arrow from an object of the chain to a later one. -/
  map : ∀ i j : Fin (n + 1), i < j → (obj i ⟶ obj j)
  map_comp : ∀ (i j k : Fin (n + 1)) (hij : i < j) (hjk : j < k),
    comp (map i j hij) (map j k hjk) = map i k (hij.trans hjk)

/-- The nerve of a category without identities, a semi-simplicial set: its simplices of dimension
`n` are the chains of `n` composable arrows. -/
def nerve : SemiSimplicialObject (Type (max u v)) where
  obj n := ComposableChain C n.unop.len
  map θ := TypeCat.ofHom fun s =>
    { obj := s.obj ∘ SemiSimplexCategory.homEquiv θ.unop
      map := fun _ _ h => s.map _ _ (by simpa using h)
      map_comp := fun _ _ _ _ _ => s.map_comp _ _ _ _ _ }
  map_id _ := by rw [unop_id, SemiSimplexCategory.homEquiv_id]; rfl
  map_comp f g := by
    rw [unop_comp, SemiSimplexCategory.homEquiv_comp]
    generalize SemiSimplexCategory.homEquiv f.unop = a
    generalize SemiSimplexCategory.homEquiv g.unop = b
    rfl

end NonUnitalCategory

end CategoryTheory

namespace CategoryTheory.SimplicialObject

variable {X Y : SimplicialObject TopCat.{u}}

/-- The continuous maps from the mapping space of `X` from `x` to `y` to the mapping space of `Y`
between the images of `x` and `y` under `g`. -/
abbrev MappingSpaceHom (g : X ⟶ Y) (x y : X _⦋0⦌) : Type u :=
  C(X.MappingSpace x y, Y.MappingSpace (g.app _ x) (g.app _ y))

/-- The continuous map of mapping spaces that the map `g` of simplicial spaces induces. -/
def mapMappingSpace (g : X ⟶ Y) (x y : X _⦋0⦌) : MappingSpaceHom g x y where
  toFun p := ⟨(((g.app (Opposite.op ⦋0⦌)).hom.prodMap (g.app (Opposite.op ⦋0⦌)).hom).comp p.1.1,
      g.app (Opposite.op ⦋1⦌) p.1.2.1, p.1.2.2),
    (congrArg ((g.app (Opposite.op ⦋0⦌)).hom.prodMap (g.app (Opposite.op ⦋0⦌)).hom) p.2.1).trans
      (Prod.ext (ConcreteCategory.congr_hom (δ_naturality g 1) _)
        (ConcreteCategory.congr_hom (δ_naturality g 0) _)),
    congrArg ((g.app (Opposite.op ⦋0⦌)).hom.prodMap (g.app (Opposite.op ⦋0⦌)).hom) p.2.2⟩
  continuous_toFun := Continuous.subtype_mk (((ContinuousMap.continuous_postcomp _).comp
    (continuous_fst.comp continuous_subtype_val)).prodMk (((g.app _).hom.continuous.comp
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))) _

/-- The map `g` induces weak homotopy equivalences of mapping spaces, and every point of `Y₀` is
joined by a path to the target of an invertible point of `Y₁` whose source is joined by a path to a
point in the image of `g`. -/
def IsDwyerKanEquivalence (g : X ⟶ Y) : Prop :=
  (∀ x y : X _⦋0⦌, DeltaGenerated.weakHomotopyEquivalences
    (TopCat.toDeltaGenerated.map (TopCat.ofHom (mapMappingSpace g x y)))) ∧
  ∀ y : Y _⦋0⦌, ∃ (x : X _⦋0⦌) (e : Y _⦋1⦌),
    Y.IsInvertible e ∧ Joined (Y.δ 1 e) (g.app _ x) ∧ Joined (Y.δ 0 e) y

/-- A completion of the Segal space `X`: a complete Segal space with a Dwyer–Kan equivalence from
`X`. -/
structure Completion (X : SimplicialObject TopCat.{u}) (hX : X.IsSegalSpace) where
  /-- The complete Segal space. -/
  obj : SimplicialObject TopCat.{u}
  isCompleteSegalSpace : obj.IsCompleteSegalSpace
  /-- The map from `X` to the complete Segal space. -/
  map : X ⟶ obj
  isDwyerKanEquivalence : IsDwyerKanEquivalence map

end CategoryTheory.SimplicialObject
