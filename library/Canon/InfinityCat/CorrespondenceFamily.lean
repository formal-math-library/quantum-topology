import Canon.InfinityCat.CoCartesian
import Canon.InfinityCat.FinPointed
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.Data.Finset.Sort

/-!
# Families of infinity-categories on correspondences

Let `π : O ⥤ Fin_*` be a category of operators, let `W` be a simplicial set over the operations of
`π` and over `B`, an operation being mapped to the operations it contains, and let `p : E ⟶ B ⊗
N(Fin_*)` be a family of symmetric monoidal infinity-categories.  Thinking of `W` as a space for
each operation, with maps to the spaces of its parts, and of `E` as modules, the operations give
correspondences, and the family over `N(O)` built here has as objects over a tuple of colours the
tuples of coCartesian sections of `p` on the spaces of the colours, and as an edge over an
operation a map from the tensor product of the pullbacks of the inputs to the pullback of the
output, on the space of the operation.  Only pullbacks and tensor products are used: a push-forward
along the map from the space of an operation to the space of its output is not part of the data.

## Main definitions

* `InfinityCat.Operation π`: the category of operations and their parts.
* `InfinityCat.SubOperation π σ`: the parts of a chain of operators, with a level in each.
* `InfinityCat.correspondenceFamily π ω β p`: the family, with
  `InfinityCat.correspondenceFamily.proj` to `N(O)`.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat

variable {O : Type w} [Category.{0} O] (π : O ⥤ FinPtd.{w})

/-- The value at a position of the map of positions under a morphism. -/
def positionMap {X Y : O} (f : X ⟶ Y) : Fin (π.obj X).card → Option (Fin (π.obj Y).card) :=
  π.map f

lemma positionMap_id (X : O) : positionMap π (𝟙 X) = some :=
  π.map_id X

lemma positionMap_comp {X Y Z : O} (f : X ⟶ Y) (g : Y ⟶ Z) (a : Fin (π.obj X).card) :
    positionMap π (f ≫ g) a = (positionMap π f a).bind (positionMap π g) :=
  congrFun (π.map_comp f g) a

/-- An operation: a morphism of the category of operators with a position of its target, its
output.

See more: lurie-ha p.804
Convention: an object of the twisted arrow category of the category of operators with a marked position of its target. -/
structure Operation : Type w where
  /-- The tuple of inputs. -/
  src : O
  /-- The tuple containing the output. -/
  tgt : O
  /-- The morphism. -/
  hom : src ⟶ tgt
  /-- The output. -/
  root : Fin (π.obj tgt).card

variable {π}

namespace Operation

/-- A map from an operation to a part of it: the part is preceded and followed by morphisms whose
composite with it is the whole, and its output lies under the output of the whole.

See more: lurie-ha p.804
Convention: a morphism of the twisted arrow category, from the whole to the part as in the source's Example 5.2.1.2, that keeps the marked position. The source's morphisms are the case of a single position that every morphism keeps, where this is no condition. -/
@[ext]
structure Hom (ρ ρ' : Operation π) : Type where
  /-- The morphism before the part. -/
  pre : ρ.src ⟶ ρ'.src
  /-- The morphism after the part. -/
  post : ρ'.tgt ⟶ ρ.tgt
  /-- The composite is the whole. -/
  fac : pre ≫ ρ'.hom ≫ post = ρ.hom
  /-- The output of the part goes to the output of the whole. -/
  map_root : positionMap π post ρ'.root = some ρ.root

instance category : Category.{0} (Operation π) where
  Hom := Hom
  id ρ := ⟨𝟙 _, 𝟙 _, by simp, by rw [positionMap_id]⟩
  comp f g := ⟨f.pre ≫ g.pre, g.post ≫ f.post,
    by simp only [Category.assoc, reassoc_of% g.fac, f.fac],
    by rw [positionMap_comp, g.map_root, Option.bind_some, f.map_root]⟩
  id_comp f := Hom.ext (Category.id_comp _) (Category.comp_id _)
  comp_id f := Hom.ext (Category.comp_id _) (Category.id_comp _)
  assoc f g h := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _).symm

end Operation

variable (π) {n m : ℕ}

/-- A part of a chain `σ` of operators, with a level: levels `first ≤ level ≤ last` and a
position at the level `last`.  It stands for the operation from the positions at `first` over
that position, seen through the tuple of those at `level`.

See more: lurie-ha p.804
Convention: the twisted arrows of the simplex of a chain, with an intermediate level and a marked position of the last level. -/
structure SubOperation (σ : ComposableArrows O n) : Type w where
  /-- The level of the inputs. -/
  first : Fin (n + 1)
  /-- The level in between. -/
  level : Fin (n + 1)
  /-- The level of the output. -/
  last : Fin (n + 1)
  first_le : first ≤ level
  le_last : level ≤ last
  /-- The output. -/
  root : Fin (π.obj (σ.obj last)).card

variable {π}

namespace SubOperation

variable {σ : ComposableArrows O n}

/-- A map of parts: the interval of levels shrinks, the level moves forward and the output lies
under the previous one.

See more: lurie-ha p.804
Convention: the morphisms of twisted arrows of the simplex, from the larger interval to the smaller. -/
structure Hom (x y : SubOperation π σ) : Type where
  first_le : x.first ≤ y.first
  level_le : x.level ≤ y.level
  last_le : y.last ≤ x.last
  map_root : positionMap π (σ.map (homOfLE last_le)) y.root = some x.root

instance (x y : SubOperation π σ) : Subsingleton (Hom x y) :=
  ⟨fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ => rfl⟩

lemma map_map {i j l : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ l) :
    σ.map (homOfLE h) ≫ σ.map (homOfLE h') = σ.map (homOfLE (h.trans h')) := by
  rw [← σ.map_comp]
  rfl

instance category : Category.{0} (SubOperation π σ) where
  Hom := Hom
  id x := ⟨le_rfl, le_rfl, le_rfl, by
    rw [show σ.map (homOfLE (le_refl x.last)) = 𝟙 _ from σ.map_id _, positionMap_id]⟩
  comp f g := ⟨f.first_le.trans g.first_le, f.level_le.trans g.level_le,
    g.last_le.trans f.last_le, by
      rw [← map_map g.last_le f.last_le, positionMap_comp, g.map_root, Option.bind_some,
        f.map_root]⟩
  id_comp _ := Subsingleton.elim (α := Hom _ _) _ _
  comp_id _ := Subsingleton.elim (α := Hom _ _) _ _
  assoc _ _ _ := Subsingleton.elim (α := Hom _ _) _ _

/-- The operation under a part. -/
def toOperation (σ : ComposableArrows O n) : SubOperation π σ ⥤ Operation π where
  obj x := ⟨σ.obj x.first, σ.obj x.last, σ.map (homOfLE (x.first_le.trans x.le_last)), x.root⟩
  map {x y} f := ⟨σ.map (homOfLE f.first_le), σ.map (homOfLE f.last_le),
    by rw [map_map, map_map], f.map_root⟩
  map_id x := Operation.Hom.ext (σ.map_id _) (σ.map_id _)
  map_comp f g := Operation.Hom.ext (map_map _ _).symm (map_map _ _).symm

/-- The positions at the level of a part that lie under its output. -/
def leaves (x : SubOperation π σ) : Finset (Fin (π.obj (σ.obj x.level)).card) :=
  {a | positionMap π (σ.map (homOfLE x.le_last)) a = some x.root}

lemma mem_leaves {x : SubOperation π σ} {a : Fin (π.obj (σ.obj x.level)).card} :
    a ∈ x.leaves ↔ positionMap π (σ.map (homOfLE x.le_last)) a = some x.root := by
  simp [leaves]

/-- The map of positions under a map of parts: positions outside the smaller part go to the base
point. -/
def leavesMap {x y : SubOperation π σ} (f : x ⟶ y) (i : Fin x.leaves.card) :
    Option (Fin y.leaves.card) :=
  (positionMap π (σ.map (homOfLE f.level_le)) (x.leaves.orderEmbOfFin rfl i)).bind fun b =>
    if h : b ∈ y.leaves then some ((y.leaves.orderIsoOfFin rfl).symm ⟨b, h⟩) else none

lemma mem_leaves_of_map {x y : SubOperation π σ} (f : x ⟶ y)
    {a : Fin (π.obj (σ.obj x.level)).card} {b : Fin (π.obj (σ.obj y.level)).card}
    (hb : positionMap π (σ.map (homOfLE f.level_le)) a = some b) (h : b ∈ y.leaves) :
    a ∈ x.leaves := by
  have e : σ.map (homOfLE x.le_last) = σ.map (homOfLE f.level_le) ≫
      σ.map (homOfLE y.le_last) ≫ σ.map (homOfLE f.last_le) := by
    rw [map_map, map_map]
  rw [mem_leaves, e, positionMap_comp, hb, Option.bind_some, positionMap_comp, mem_leaves.1 h,
    Option.bind_some, f.map_root]

lemma orderIsoOfFin_symm_orderEmbOfFin {α : Type*} [LinearOrder α] (s : Finset α)
    (i : Fin s.card) (h : s.orderEmbOfFin rfl i ∈ s) :
    (s.orderIsoOfFin rfl).symm ⟨s.orderEmbOfFin rfl i, h⟩ = i :=
  (s.orderIsoOfFin rfl).symm_apply_apply i

/-- The functor to pointed finite sets that takes a part to its positions at the level. -/
def toFinPtd (σ : ComposableArrows O n) : SubOperation π σ ⥤ FinPtd.{w} where
  obj x := FinPtd.of x.leaves.card
  map f := leavesMap f
  map_id x := by
    refine funext fun (i : Fin x.leaves.card) => ?_
    change leavesMap (𝟙 x) i = some i
    rw [leavesMap, show σ.map (homOfLE (le_refl x.level)) = 𝟙 _ from σ.map_id _, positionMap_id,
      Option.bind_some, dif_pos (x.leaves.orderEmbOfFin_mem rfl i),
      orderIsoOfFin_symm_orderEmbOfFin]
  map_comp {x y z} f g := by
    refine funext fun (i : Fin x.leaves.card) => ?_
    change leavesMap (f ≫ g) i = (leavesMap f i).bind (leavesMap g)
    simp only [leavesMap]
    rw [show σ.map (homOfLE (f ≫ g).level_le) =
      σ.map (homOfLE f.level_le) ≫ σ.map (homOfLE g.level_le) from (map_map _ _).symm,
      positionMap_comp]
    rcases hb : positionMap π (σ.map (homOfLE f.level_le)) (x.leaves.orderEmbOfFin rfl i) with
      _ | b
    · rfl
    simp only [Option.bind_some]
    by_cases h : b ∈ y.leaves
    · rw [dif_pos h, Option.bind_some]
      have e : y.leaves.orderEmbOfFin rfl ((y.leaves.orderIsoOfFin rfl).symm ⟨b, h⟩) = b :=
        congrArg Subtype.val ((y.leaves.orderIsoOfFin rfl).apply_symm_apply ⟨b, h⟩)
      rw [leavesMap, e]
    · rw [dif_neg h, Option.bind_none]
      rcases hc : positionMap π (σ.map (homOfLE g.level_le)) b with _ | c
      · rfl
      · rw [Option.bind_some, dif_neg fun hz => h (mem_leaves_of_map g hc hz)]

/-- The parts of a restricted chain are parts of the chain. -/
def restrict (σ : ComposableArrows O n) (τ : Fin (m + 1) →o Fin (n + 1)) :
    SubOperation π (σ.whiskerLeft τ.monotone.functor) ⥤ SubOperation π σ where
  obj x := ⟨τ x.first, τ x.level, τ x.last, τ.monotone x.first_le, τ.monotone x.le_last, x.root⟩
  map f := ⟨τ.monotone f.first_le, τ.monotone f.level_le, τ.monotone f.last_le, f.map_root⟩

lemma restrict_toOperation (σ : ComposableArrows O n) (τ : Fin (m + 1) →o Fin (n + 1)) :
    restrict σ τ ⋙ toOperation σ =
      toOperation (π := π) (σ.whiskerLeft τ.monotone.functor) :=
  rfl

lemma restrict_toFinPtd (σ : ComposableArrows O n) (τ : Fin (m + 1) →o Fin (n + 1)) :
    restrict σ τ ⋙ toFinPtd σ = toFinPtd (π := π) (σ.whiskerLeft τ.monotone.functor) :=
  rfl

/-- The two ends of an edge of parts have the same level: only the algebra or the interval
changes along it, and the positions can only be left out. -/
def IsLevelEdge {σ : ComposableArrows O n} (e : ComposableArrows (SubOperation π σ) 1) : Prop :=
  (e.obj 0).level = (e.obj 1).level

end SubOperation

variable {B E W : SSet.{w}} (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) (p : E ⟶ B ⊗ NFin.{w})

/-- The points of `W` over the parts of a chain of operators. -/
abbrev partPoints (σ : ComposableArrows O n) : SSet.{w} :=
  pullback (nerveMap (SubOperation.toOperation σ)) ω

/-- The points over the parts of a chain over `B` and over pointed finite sets. -/
def partPoints.base (σ : ComposableArrows O n) : partPoints ω σ ⟶ B ⊗ NFin.{w} :=
  lift (pullback.snd _ _ ≫ β)
    (pullback.fst _ _ ≫ (nerveMap (SubOperation.toFinPtd σ) : _ ⟶ NFin.{w}))

/-- The points over the parts of a restricted chain. -/
def partPoints.restrict (σ : ComposableArrows O n) (τ : Fin (m + 1) →o Fin (n + 1)) :
    partPoints ω (σ.whiskerLeft τ.monotone.functor) ⟶ partPoints ω σ :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap (SubOperation.restrict σ τ)) (pullback.snd _ _)
    (by rw [Category.assoc]; exact pullback.condition)

lemma partPoints.restrict_base (σ : ComposableArrows O n) (τ : Fin (m + 1) →o Fin (n + 1)) :
    partPoints.restrict ω σ τ ≫ partPoints.base ω β σ =
      partPoints.base ω β (σ.whiskerLeft τ.monotone.functor) := by
  rw [partPoints.restrict, partPoints.base, comp_lift, pullback.lift_snd_assoc]
  refine congrArg (lift _) ?_
  erw [pullback.lift_fst_assoc, Category.assoc]

lemma partPoints.restrict_comp {l : ℕ} (σ : ComposableArrows O n) (μ : Fin (l + 1) →o Fin (m + 1))
    (τ : Fin (m + 1) →o Fin (n + 1)) :
    partPoints.restrict ω σ (τ.comp μ) =
      partPoints.restrict ω (σ.whiskerLeft τ.monotone.functor) μ ≫ partPoints.restrict ω σ τ := by
  refine pullback.hom_ext (f := nerveMap (SubOperation.toOperation σ)) (g := ω) ?_ ?_
  · refine (pullback.lift_fst _ _ _).trans (Eq.symm ?_)
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (partPoints.restrict ω (σ.whiskerLeft τ.monotone.functor) μ ≫ ·)
      (pullback.lift_fst _ _ _)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ nerveMap (SubOperation.restrict σ τ))
      (pullback.lift_fst _ _ _)).trans ?_
    rfl
  · refine (pullback.lift_snd _ _ _).trans (Eq.symm ?_)
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (partPoints.restrict ω (σ.whiskerLeft τ.monotone.functor) μ ≫ ·)
      (pullback.lift_snd _ _ _)).trans ?_
    exact pullback.lift_snd _ _ _

/-- A simplex of the family over a chain of operators: a map to `E` on the points over its parts,
over the base, that takes every edge along which the level is constant to a coCartesian edge.  Such
an edge only restricts to a smaller part, so the values on the space of an operation are pulled back
from those on the spaces of its inputs and of its output.  Along an edge that moves the level
forward the inputs are multiplied and mapped to the output, by any map.

See more: gaitsgory-rozenblyum-vol1 p.249 ; lurie-htt p.396
Convention: an auxiliary notion, the source's values with their pull-backs as a section over the points that is coCartesian where the level stays: on the points of each level it is a coCartesian section, and over a single tuple there is only one level. -/
def IsCorrespondenceSection (σ : ComposableArrows O n) (s : partPoints ω σ ⟶ E) : Prop :=
  s ≫ p = partPoints.base ω β σ ∧ ∀ e : (partPoints ω σ) _⦋1⦌,
    SubOperation.IsLevelEdge ((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ e) →
      IsCoCartesianEdge p (s.app _ e)

lemma IsCorrespondenceSection.restrict {σ : ComposableArrows O n} {s : partPoints ω σ ⟶ E}
    (h : IsCorrespondenceSection ω β p σ s) (τ : Fin (m + 1) →o Fin (n + 1)) :
    IsCorrespondenceSection ω β p (σ.whiskerLeft τ.monotone.functor)
      (partPoints.restrict ω σ τ ≫ s) := by
  refine ⟨by rw [Category.assoc, h.1, partPoints.restrict_base], fun e he => h.2 _ ?_⟩
  have h₁ : partPoints.restrict ω σ τ ≫ pullback.fst (nerveMap (SubOperation.toOperation σ)) ω =
      pullback.fst _ ω ≫ nerveMap (SubOperation.restrict σ τ) := pullback.lift_fst _ _ _
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋1⦌)) e
  rw [NatTrans.comp_app_apply] at h₂
  exact (congrArg SubOperation.IsLevelEdge h₂).mpr (congrArg τ he)

/-- The simplices of the family of correspondences. -/
abbrev CorrespondenceSimplex (d : SimplexCategoryᵒᵖ) : Type w :=
  Σ σ : ComposableArrows O d.unop.len,
    {s : partPoints ω σ ⟶ E // IsCorrespondenceSection ω β p σ s}

lemma CorrespondenceSimplex.ext {d : SimplexCategoryᵒᵖ} {x y : CorrespondenceSimplex ω β p d}
    (h : x.1 = y.1) (h' : x.2.1 = eqToHom (by rw [h]) ≫ y.2.1) : x = y := by
  obtain ⟨σ, s⟩ := x
  obtain ⟨σ', s'⟩ := y
  obtain rfl : σ = σ' := h
  exact congrArg (Sigma.mk σ) (Subtype.ext (h'.trans (Category.id_comp _)))

/-- The *family of infinity-categories on correspondences* of a category of operators
`π : O ⥤ Fin_*`, a simplicial set `W` over the operations of `π` and over `B`, and a family
`p : E ⟶ B ⊗ N(Fin_*)`.  It is a building block for sheaves that act on the sheaves on other spaces
by pullback and tensor product, as representations do on sheaves on local systems.

Here `W` is a space for each operation, which maps to the spaces of the parts of the operation, and
`E` are the sheaves, in the applications a family of symmetric monoidal infinity-categories.  An
object over a tuple of colours is, for each colour, a coCartesian section of `p` on the space of the
colour.  An edge over an operation is, on the space of the operation, a map from the tensor product
of the pullbacks of the inputs to the pullback of the output.  An `n`-simplex over a chain `σ` of
operators is a map to `E` from the points of `W` over the parts of `σ` with a level, as in
`IsCorrespondenceSection`.

See more: gaitsgory-rozenblyum-vol1 p.249 ; lurie-htt p.396
Convention: the functors of pullback and tensor product of a correspondence are encoded by the edges between them, with no push-forward; `π`, `W`, `B` and `p` are arbitrary, the source's case being a family of symmetric monoidal infinity-categories and spaces contravariant in the operations. An auxiliary simplicial set of strings of operators with sections over their parts. Push-forward is no datum, the edges determine it: over X ← Z → Y, by g and f, an edge F → G is a map g^!F → f^!G, for proper f a map from the source's f_*g^!F to G. -/
def correspondenceFamily : SSet.{w} where
  obj d := CorrespondenceSimplex ω β p d
  map {d d'} θ := ↾fun x =>
    ⟨x.1.whiskerLeft θ.unop.toOrderHom.monotone.functor,
      partPoints.restrict ω x.1 θ.unop.toOrderHom ≫ x.2.1, x.2.2.restrict _ _ _ _⟩
  map_id d := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine CorrespondenceSimplex.ext ω β p ?_ ?_
    · rfl
    refine Eq.trans ?_ (Category.id_comp _).symm
    refine (congrArg (· ≫ x.2.1) ?_).trans (Category.id_comp _)
    refine pullback.hom_ext (f := nerveMap (SubOperation.toOperation x.1)) (g := ω) ?_ ?_
    · exact (pullback.lift_fst _ _ _).trans ((Category.comp_id _).trans (Category.id_comp _).symm)
    · exact (pullback.lift_snd _ _ _).trans (Category.id_comp _).symm
  map_comp {d₁ d₂ d₃} θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine CorrespondenceSimplex.ext ω β p ?_ ?_
    · rfl
    refine Eq.trans ?_ (Category.id_comp _).symm
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact congrArg (· ≫ x.2.1) (partPoints.restrict_comp ω x.1 θ'.unop.toOrderHom θ.unop.toOrderHom)

/-- The projection of the family of correspondences to the category of operators. -/
def correspondenceFamily.proj : correspondenceFamily ω β p ⟶ nerve O where
  app d := ↾fun x : CorrespondenceSimplex ω β p d => x.1
  naturality _ _ _ := rfl

end InfinityCat
