import Canon.CategoryTheory.Enriched.Tensoring
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.IsConnected
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.Logic.Small.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.UnitInterval
import Mathlib.AlgebraicTopology.SimplicialSet.NerveCodiscrete
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import Mathlib.CategoryTheory.Limits.IsConnected
import Mathlib.CategoryTheory.Limits.Types.Products
import Canon.CategoryTheory.StrictNCategory.Basic

universe v u

open CategoryTheory MonoidalCategory Limits Simplicial Topology Opposite

namespace CategoryTheory.TensoringSanity

section Small

/-- `α` with the indiscrete topology. -/
def Indisc (α : Type u) : Type u := α

instance (α : Type u) : TopologicalSpace (Indisc α) := ⊤

/-- `α` with the discrete topology. -/
def Disc (α : Type u) : Type u := α

instance (α : Type u) : TopologicalSpace (Disc α) := ⊥

instance (α : Type u) : DiscreteTopology (Disc α) := ⟨rfl⟩

/-- The indiscrete space on the large type `Type u` is homotopy-small even in universe `0`: its
homotopy sets are singletons, though its set of points is not `u`-small. -/
theorem homotopySmall_indisc : HomotopySmall.{0} (Indisc (Type u)) := by
  intro n x
  have : Subsingleton (π_ n (Indisc (Type u)) x) := ⟨fun a b => by
    refine Quotient.inductionOn₂ a b fun p q => Quotient.sound ?_
    change ContinuousMap.HomotopicRel p.1 q.1 (Cube.boundary (Fin n))
    exact Nonempty.intro (show ContinuousMap.HomotopyRel p.1 q.1 (Cube.boundary (Fin n)) from
      { toFun := fun ty => if ty.1 = 0 then p.1 ty.2 else q.1 ty.2
        continuous_toFun := continuous_top
        map_zero_left := fun y => by simp
        map_one_left := fun y => by simp
        prop' := fun t y hy => by
          change (if t = 0 then p.1 y else q.1 y) = p.1 y
          split_ifs
          · rfl
          · rw [p.2 y hy, q.2 y hy] })⟩
  infer_instance

/-- The discrete space on `Type u` is not `u`-small: `π_0` is its set of points. -/
theorem not_homotopySmall_disc : ¬ HomotopySmall.{u} (Disc (Type u)) := by
  intro h
  have := h 0 PUnit
  let f : Disc (Type u) → π_ 0 (Disc (Type u)) PUnit := fun a =>
    HomotopyGroup.pi0EquivZerothHomotopy.symm (Quotient.mk _ a)
  have hf : Function.Injective f := fun a b hab => by
    obtain ⟨γ⟩ := Quotient.exact (HomotopyGroup.pi0EquivZerothHomotopy.symm.injective hab)
    simpa using PreconnectedSpace.constant inferInstance γ.continuous (x := 0) (y := 1)
  exact not_small_type.{u, u} (small_of_injective hf)

end Small

section Cotensor

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]

/-- `- ⊗ X ⊣ [X, -]` in a braided closed monoidal category, with `- ⊗ X` the right
action of `V` on itself. -/
noncomputable def actionRightAdj [BraidedCategory V] [MonoidalClosed V] (X : V) :
    MonoidalRightAction.actionRight V X ⊣ ihom X :=
  (ihom.adjunction X).ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight X)

instance [BraidedCategory V] [MonoidalClosed V] (X : V) :
    (MonoidalRightAction.actionRight V X).IsLeftAdjoint :=
  ⟨_, ⟨actionRightAdj X⟩⟩

/-- For `V` acting on itself by `c ⊙ᵣ X = c ⊗ X`, the cotensor `c^X` is the internal hom
`[X, c]`, not the tensor `c ⊗ X`. -/
theorem nonempty_cotensor_iso_ihom [BraidedCategory V] [MonoidalClosed V] (X c : V) :
    Nonempty ((MonoidalRightAction.cotensor V X).obj c ≅ (ihom X).obj c) :=
  ⟨((Adjunction.ofIsLeftAdjoint _).rightAdjointUniq (actionRightAdj X)).app c⟩

/-- The cotensor by the monoidal unit is the identity: `C^𝟙 ≅ C`. -/
theorem nonempty_cotensor_unit_iso {A : Type u} [Category.{v} A] [MonoidalRightAction V A]
    [(MonoidalRightAction.actionRight A (𝟙_ V)).IsLeftAdjoint] (C : A) :
    Nonempty ((MonoidalRightAction.cotensor A (𝟙_ V)).obj C ≅ C) :=
  ⟨((Adjunction.ofIsLeftAdjoint _).rightAdjointUniq
    (Adjunction.id.ofNatIsoLeft
      (MonoidalRightAction.actionUnitNatIso (C := V) (D := A)).symm)).app C⟩

end Cotensor

section PreservesTensor

attribute [local instance] enrichedCategoryTypeOfCategory

/-- The identity `V`-functor preserves every tensor. -/
theorem preservesTensors_id {V : Type u} [Category.{v} V] [MonoidalCategory V]
    [MonoidalClosed V] {C : Type u} [EnrichedCategory V C] :
    (EnrichedFunctor.id V C).PreservesTensors := by
  intro w c T n
  change IsIso (tensorComparison V (T.unit ≫ 𝟙 _) n)
  rw [Category.comp_id]
  exact T.isIso_comparison n

/-- `m × A` as the tensor of `A` and `m` in `Set` over itself. -/
def typesTensor (A m : Type u) : EnrichedTensor (Type u) A m where
  obj := m × A
  unit := ↾fun a => ↾fun x => (x, a)
  isIso_comparison n := by
    rw [isIso_iff_bijective]
    refine ⟨fun f g h => ConcreteCategory.hom_ext _ _ fun p => ?_, fun φ =>
      ⟨↾fun p => (show A ⟶ (m ⟶ n) from φ) p.2 p.1, rfl⟩⟩
    exact congrArg (fun ψ : A ⟶ (m ⟶ n) => ψ p.2 p.1) h

/-- The constant functor `Set ⥤ Set` at the point, as a `Set`-functor. -/
def constPUnitFunctor : EnrichedFunctor (Type u) (Type u) (Type u) where
  obj _ := PUnit.{u + 1}
  map _ _ := ↾fun _ => 𝟙 PUnit.{u + 1}
  map_id _ := ConcreteCategory.hom_ext (C := Type u) (X := 𝟙_ (Type u))
    (Y := PUnit.{u + 1} ⟶ PUnit.{u + 1}) _ _ fun _ =>
      ConcreteCategory.hom_ext (C := Type u) (X := PUnit.{u + 1}) (Y := PUnit.{u + 1}) _ _
        fun _ => rfl
  map_comp a b c := ConcreteCategory.hom_ext (C := Type u) (X := (a ⟶ b) ⊗ (b ⟶ c))
    (Y := PUnit.{u + 1} ⟶ PUnit.{u + 1}) _ _ fun _ =>
      ConcreteCategory.hom_ext (C := Type u) (X := PUnit.{u + 1}) (Y := PUnit.{u + 1}) _ _
        fun _ => rfl

/-- The constant functor at the point does not preserve the tensor `∅ ⊗ pt = pt × ∅` in `Set`:
`pt` with the unit `∅ ⟶ Set(pt, pt)` is not a tensor of `∅` and `pt`. -/
theorem not_preservesTensor_constPUnit :
    ¬ constPUnitFunctor.{u}.PreservesTensor (typesTensor PEmpty.{u + 1} PUnit.{u + 1}) := by
  intro h
  have hinj := ((isIso_iff_bijective _).1 (h (ULift.{u} Bool))).1
  have key : (↾fun _ => ULift.up true : PUnit.{u + 1} ⟶ ULift.{u} Bool) =
      ↾fun _ => ULift.up false :=
    hinj (ConcreteCategory.hom_ext (C := Type u) (X := PEmpty.{u + 1})
      (Y := PUnit.{u + 1} ⟶ ULift.{u} Bool) _ _ fun a => a.elim)
  have := congrArg (fun φ : PUnit.{u + 1} ⟶ ULift.{u} Bool => (φ PUnit.unit).down) key
  simp at this

/-- The comparison `τ : v ⊗ c ⟶ v ⊗ c` of the identity `V`-functor, for the same tensor on both
sides, is the identity (by the right unit law of enriched composition). -/
theorem tensorComparisonMap_id {V : Type u} [Category.{v} V] [MonoidalCategory V]
    [MonoidalClosed V] {D : Type u} [Category.{v} D] [EnrichedOrdinaryCategory V D] {w : V}
    {c : D} (T : EnrichedTensor V w c) :
    (EnrichedFunctor.id V D).tensorComparisonMap T T = 𝟙 T.obj := by
  refine (Equiv.symm_apply_eq _).2 ?_
  change MonoidalClosed.curry ((ρ_ w).hom ≫ T.unit ≫ 𝟙 _) ≫ (T.homIso T.obj).inv =
    eHomEquiv V (𝟙 T.obj)
  rw [eHomEquiv_id, Iso.comp_inv_eq, Category.comp_id]
  change _ = eId V T.obj ≫ tensorComparison V T.unit T.obj
  rw [tensorComparison, ← MonoidalClosed.curry_natural_left, whisker_exchange_assoc]
  congr 1
  rw [← rightUnitor_naturality]
  congr 1
  rw [← cancel_epi (ρ_ _).inv, Iso.inv_hom_id, e_comp_id]

end PreservesTensor

section Copower

variable {C : Type u} [Category.{v} C]

/-- The copower of `t` by the point `Δ⁰` is `t`. -/
theorem nonempty_constColimit_punit_iso (t : C)
    [HasColimit ((Functor.const (Discrete PUnit.{1})ᵒᵖ).obj t)] :
    Nonempty (constColimit (Discrete PUnit.{1}) t ≅ t) := by
  have : IsConnected (Discrete PUnit.{1})ᵒᵖ :=
    IsConnected.of_induct (j₀ := op ⟨⟨⟩⟩) fun p h0 _ j => by
      obtain ⟨⟨⟨⟩⟩⟩ := j
      exact h0
  exact ⟨colimit.isoColimitCocone ⟨_, isColimitConstCocone (Discrete PUnit.{1})ᵒᵖ t⟩⟩

/-- The copower of any object by the empty category is initial. -/
theorem isInitial_constColimit_pempty (t : C)
    [HasColimit ((Functor.const (Discrete PEmpty.{1})ᵒᵖ).obj t)] :
    Nonempty (IsInitial (constColimit (Discrete PEmpty.{1}) t)) := by
  have : IsEmpty (Discrete PEmpty.{1})ᵒᵖ := ⟨fun j => j.unop.as.elim⟩
  exact ⟨isColimitEquivIsInitialOfIsEmpty _ _ (colimit.isColimit _)⟩

end Copower

section TensorSSet

variable {J : Type u} [Category.{v} J]

/-- `X ⊗ ∅` is empty at every object, because `|∅|` is empty. -/
theorem isEmpty_tensorSSet_initial (X : J ⥤ TopCat.{u}) (j : J) :
    IsEmpty ((X.tensorSSet (⊥_ SSet.{u})).obj j) := by
  let g : SSet.toTop.obj (⊥_ SSet.{u}) ⟶ TopCat.of PEmpty.{u + 1} :=
    (sSetTopAdj.homEquiv _ _).symm (initial.to _)
  exact ⟨fun p => (g p.2).elim⟩

/-- `X ⊗ A` is empty wherever `X` is empty. -/
theorem isEmpty_tensorSSet_of_isEmpty (X : J ⥤ TopCat.{u}) (A : SSet.{u}) (j : J)
    [IsEmpty (X.obj j)] : IsEmpty ((X.tensorSSet A).obj j) :=
  ⟨fun p => isEmptyElim p.1⟩

/-- Every value of `X ⊗ A` is a compactly generated space (a k-space): the product `X(j) × |A|`
is formed in compactly generated spaces, as in the source, not with the product topology. -/
theorem uCompactlyGeneratedSpace_tensorSSet :
    ∀ (J : Type u) [Category.{u} J] (X : J ⥤ TopCat.{u}) (A : SSet.{u}) (j : J),
      UCompactlyGeneratedSpace.{u} ((X.tensorSSet A).obj j) := by
  intro J _ X A j
  refine uCompactlyGeneratedSpace_of_continuous_maps fun {Y} tY f h => ?_
  refine @continuous_from_compactlyGenerated _ _ instTopologicalSpaceProd tY f fun S g => ?_
  have hg : Continuous[_, TopologicalSpace.compactlyGenerated.{u} _] g := by
    refine continuous_def.mpr fun s hs => ?_
    have hs' : IsOpen ((fun p : (Σ i : (T : CompHaus.{u}) × C(T, X.obj j × SSet.toTop.obj A),
        i.1) => p.1.2 p.2) ⁻¹' s) := hs
    exact isOpen_sigma_iff.mp hs' ⟨S, g⟩
  exact h S ⟨g, hg⟩

/-- Where the product topology on `X(j) × |A|` is already compactly generated, the value of
`X ⊗ A` at `j` carries the product topology. -/
theorem tensorSSet_topology_eq_prod (X : J ⥤ TopCat.{u}) (A : SSet.{u}) (j : J)
    [UCompactlyGeneratedSpace.{u} (X.obj j × SSet.toTop.obj A)] :
    ((X.tensorSSet A).obj j).str =
      (inferInstance : TopologicalSpace (X.obj j × SSet.toTop.obj A)) :=
  eq_compactlyGenerated.symm

/-- Agreement of the topology of `X ⊗ A` at `j` with Mathlib's k-ification
`TopologicalSpace.compactlyGenerated` of the product topology on `X(j) × |A|`. -/
theorem tensorSSet_compactlyGenerated_agreement (X : J ⥤ TopCat.{u}) (A : SSet.{u}) (j : J) :
    ((X.tensorSSet A).obj j).str =
      TopologicalSpace.compactlyGenerated.{u} (X.obj j × SSet.toTop.obj A) :=
  rfl

end TensorSSet

section SplitFiber

open SimplicialCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- A constant map of simplicial sets takes every vertex to its value. -/
lemma const_app_zero {Y : SSet.{v}} (y : Y _⦋0⦌) (z : SSet.coherentIso.{v} _⦋0⦌) :
    (SSet.const y).app _ z = y := by
  change Y.map (SimplexCategory.const _ _ 0).op y = y
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _)]
  simp

/-- `(1_B, 1_B)` with the constant homotopy at `1_B` is a split fiber homotopy
equivalence. -/
theorem nonempty_splitFiberHomotopyEquiv_id (B : C) :
    Nonempty (SplitFiberHomotopyEquiv (𝟙 B) (𝟙 B)) :=
  ⟨{ section_comp := Category.comp_id _
     homotopy := SSet.const (homEquiv' B B (𝟙 B))
     homotopy_x₀ := const_app_zero _ _
     homotopy_x₁ := by rw [Category.comp_id]; exact const_app_zero _ _
     homotopy_comp := by rw [eHomWhiskerLeft_id, Category.comp_id] }⟩

/-- A split fiber homotopy equivalence gives simplicial homotopies `1_E ⇒ s ∘ p` and
`s ∘ p ⇒ 1_E` (edges of `Map(E, E)`), because `𝕀` is invertible. -/
theorem SplitFiberHomotopyEquiv.nonempty_edges {E B : C} {p : E ⟶ B} {s : B ⟶ E}
    (h : SplitFiberHomotopyEquiv p s) :
    Nonempty (SSet.Edge (homEquiv' E E (𝟙 E)) (homEquiv' E E (p ≫ s))) ∧
      Nonempty (SSet.Edge (homEquiv' E E (p ≫ s)) (homEquiv' E E (𝟙 E))) := by
  rw [← h.homotopy_x₀, ← h.homotopy_x₁]
  exact ⟨⟨SSet.coherentIso.hom.map h.homotopy⟩, ⟨SSet.coherentIso.inv.map h.homotopy⟩⟩

/-- The homotopy lies over `B`: `p ∘ α`, restricted to the edge `0 → 1` of `𝕀`, is the
degenerate (identity) homotopy at `p`. -/
theorem SplitFiberHomotopyEquiv.map_hom_comp_edge {E B : C} {p : E ⟶ B} {s : B ⟶ E}
    (h : SplitFiberHomotopyEquiv p s) :
    (SSet.coherentIso.hom.map (h.homotopy ≫ eHomWhiskerLeft SSet E p)).edge =
      (SSet.Edge.id (homEquiv' E B p)).edge := by
  rw [SSet.Edge.map_edge, h.homotopy_comp, SSet.Edge.id_edge]
  change (sHom E B).map (SimplexCategory.const _ _ 0).op _ =
    (sHom E B).map (SimplexCategory.σ 0).op _
  rw [Subsingleton.elim (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.σ 0)]

end SplitFiber

section TrivialBundle

open SimplicialCategory

/-- The nerve of the codiscrete category on a type `X`. -/
abbrev codiscNerve (X : Type u) : SSet.{u} := nerve (Codiscrete X)

/-- The map of nerves of codiscrete categories induced by a function on vertices. -/
def codiscNerveMap {X Y : Type u} (f : X → Y) : codiscNerve X ⟶ codiscNerve Y where
  app _ := TypeCat.ofHom fun x => Codiscrete.functor fun k => f (x.obj k).as

/-- The two-element type in universe `u`. -/
abbrev bundleTwo : Type u := ULift.{u} Bool

/-- The total space `N(B × I)` of the trivial `𝕀`-bundle over `N(B)`. -/
abbrev bundleTotal : SSet.{u} := codiscNerve (bundleTwo.{u} × bundleTwo.{u})

/-- The base `N(B)`, the nerve of the codiscrete category on two objects. -/
abbrev bundleBase : SSet.{u} := codiscNerve bundleTwo.{u}

/-- The projection `p : N(B × I) ⟶ N(B)`. -/
def bundleProj : bundleTotal.{u} ⟶ bundleBase.{u} := codiscNerveMap _root_.Prod.fst

/-- The section `s : N(B) ⟶ N(B × I)`, `b ↦ (b, 0)`. -/
def bundleSect : bundleBase.{u} ⟶ bundleTotal.{u} := codiscNerveMap fun b => (b, ⟨false⟩)

/-- The fibrewise contraction `𝕀 × N(B × I) ⟶ N(B × I)`,
`(t, (b, i)) ↦ (b, t = 0 ? i : 0)`, as a `HomObj`. -/
def bundleContraction :
    Functor.HomObj bundleTotal.{u} bundleTotal.{u} SSet.coherentIso.{u} where
  app _ a := TypeCat.ofHom fun x => Codiscrete.functor fun k =>
    ((x.obj k).as.1, ⟨!(a.obj k).as.down && (x.obj k).as.2.down⟩)

/-- The trivial `𝕀`-bundle `N(B × I) ⟶ N(B)` with its zero section is a split fiber homotopy
equivalence in the simplicial category `SSet`: the homotopy contracts each fibre `𝕀` onto `0`.
It is not the identity case: `s ∘ p ≠ 1_E` (`bundleProj_comp_bundleSect_ne_id`).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §1.2.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460;
Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144 (the projection `B × 𝕀 ⟶
B`).
Catalogue: ht-def-fiber-homotopy-equivalence-3. -/
def sfhe_prepWitness :
    SplitFiberHomotopyEquiv (C := SSet.{u}) bundleProj bundleSect where
  section_comp := rfl
  homotopy := (Functor.functorHomEquiv _ _ _).symm bundleContraction
  homotopy_x₀ := Functor.functorHom_ext fun _ _ => by ext <;> rfl
  homotopy_x₁ := Functor.functorHom_ext fun _ _ => by ext <;> rfl
  homotopy_comp := by
    ext
    rfl

/-- The witness is not the identity case: `s ∘ p ≠ 1_E`, since `s ∘ p` moves the vertex
`(0, 1)` to `(0, 0)`, so the homotopy `α` is not constant. -/
theorem bundleProj_comp_bundleSect_ne_id :
    bundleProj.{u} ≫ bundleSect.{u} ≠ 𝟙 bundleTotal.{u} := fun h => by
  let x : Codiscrete (bundleTwo.{u} × bundleTwo.{u}) := ⟨(⟨false⟩, ⟨true⟩)⟩
  have := congrArg (fun g => ((g.app (Opposite.op ⦋0⦌)
    (ComposableArrows.mk₀ x)).obj 0).as.2.down) h
  exact Bool.false_ne_true this

end TrivialBundle

section MathlibAgreement

open SimplicialCategory

/-- Agreement of `SimplicialCategory` with the mapping-space clauses of the source: a simplicial
category `C` has a mapping-space bifunctor `Cᵒᵖ ⥤ C ⥤ SSet` with value `map(X, Y)` at `(X, Y)`,
and `Hom_C(X, Y) ≃ map(X, Y)_0`. `SSet` is a simplicial category. The tensor
and exponential clauses are `SimpliciallyPowered`, which this theorem does not restate.
Catalogue: ht-def-simplicial-category. -/
theorem simplicialCategory_agreement {C : Type u} [Category.{v} C] [SimplicialCategory C]
    (X Y : C) :
    ((sHomFunctor C).obj (op X)).obj Y = sHom X Y ∧ Nonempty ((X ⟶ Y) ≃ (sHom X Y) _⦋0⦌) ∧
      Nonempty (SimplicialCategory SSet.{v}) :=
  ⟨rfl, ⟨homEquiv' X Y⟩, ⟨inferInstance⟩⟩

/-- Agreement of `SSet.Edge (homEquiv' m n f) (homEquiv' m n g)` with the source's homotopy: an
edge exists iff there is a map `H : Δ¹ ⟶ Map(m, n)` that restricts to `f` along `d¹ : Δ⁰ ⟶ Δ¹`
and to `g` along `d⁰`.
Catalogue: ht-def-simplicial-homotopy-3. -/
theorem simplicialHomotopy_edge_agreement {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {m n : C} (f g : m ⟶ n) :
    Nonempty (SSet.Edge (homEquiv' m n f) (homEquiv' m n g)) ↔
      ∃ H : Δ[1] ⟶ sHom m n, SSet.stdSimplex.δ 1 ≫ H = SSet.yonedaEquiv.symm (homEquiv' m n f) ∧
        SSet.stdSimplex.δ 0 ≫ H = SSet.yonedaEquiv.symm (homEquiv' m n g) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨SSet.yonedaEquiv.symm e.edge,
      (SSet.stdSimplex.δ_comp_yonedaEquiv_symm e.edge 1).trans (congrArg _ e.src_eq),
      (SSet.stdSimplex.δ_comp_yonedaEquiv_symm e.edge 0).trans (congrArg _ e.tgt_eq)⟩
  · rintro ⟨H, h₀, h₁⟩
    obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective H
    exact ⟨SSet.Edge.mk x
      (SSet.yonedaEquiv.symm.injective
        ((SSet.stdSimplex.δ_comp_yonedaEquiv_symm x 1).symm.trans h₀))
      (SSet.yonedaEquiv.symm.injective
        ((SSet.stdSimplex.δ_comp_yonedaEquiv_symm x 0).symm.trans h₁))⟩

open MonoidalClosed in
/-- Agreement of the notation `|X•|`, `pt`, internal `Map` with `colimit`, `terminal`,
`EnrichedCategory.Hom`: the realization `colim_{Δᵒᵖ}` of the constant simplicial object at `t`
is `t` (`Δᵒᵖ` is connected), `pt` in `Set` is the point, and the internal mapping object of a
closed monoidal `V`, enriched over itself, is the internal hom `[X, Y]`.
Catalogue: ht-not-map-vs-internal-mapping-object-notation-and-x-pt-conventions. -/
theorem colimit_terminal_hom_agreement {C : Type u} [Category.{v} C] (t : C)
    [HasColimit ((Functor.const SimplexCategoryᵒᵖ).obj t)]
    {V : Type u} [Category.{v} V] [MonoidalCategory V] [MonoidalClosed V] (X Y : V) :
    Nonempty (colimit ((Functor.const SimplexCategoryᵒᵖ).obj t) ≅ t) ∧
      Nonempty (terminal (Type v) ≅ PUnit.{v + 1}) ∧
      (EnrichedCategory.Hom X Y : V) = (ihom X).obj Y := by
  have : IsConnected SimplexCategory := isConnected_of_isTerminal _ SimplexCategory.isTerminalZero
  exact ⟨⟨colimit.isoColimitCocone ⟨_, isColimitConstCocone SimplexCategoryᵒᵖ t⟩⟩,
    ⟨Types.terminalIso⟩, rfl⟩

/-- Agreement of `Kan^Δ`, realised as `ObjectProperty.FullSubcategory KanComplex` with its
inherited enrichment: it is a simplicial category, its mapping space `Kan^Δ(X, Y)` is the mapping
space `Map(X, Y)` of simplicial sets, and its vertices are the maps `X ⟶ Y`. The half
`Cat_∞^Δ` of the notion is not realised.
Catalogue: ht-not-simplicial-categories-of-kan-complexes-and-categories. -/
theorem kanComplex_fullSubcategory_agreement
    (X Y : ObjectProperty.FullSubcategory (fun S : SSet.{v} => SSet.KanComplex S)) :
    Nonempty (SimplicialCategory
      (ObjectProperty.FullSubcategory (fun S : SSet.{v} => SSet.KanComplex S))) ∧
      sHom X Y = sHom X.obj Y.obj ∧ Nonempty ((X.obj ⟶ Y.obj) ≃ (sHom X Y) _⦋0⦌) :=
  ⟨⟨inferInstance⟩, rfl,
    ⟨(ObjectProperty.fullyFaithfulι _).homEquiv.symm.trans (homEquiv' X Y)⟩⟩

end MathlibAgreement

section StrictThree

/-- The cells of a strict 3-category `S` from the object `A` to the object `B`. -/
abbrev StrictHomCells {C : Type u} (S : StrictNCategory 3 C) (A B : C) : Type u :=
  {a : C // S.src 0 a = A ∧ S.tgt 0 a = B}

variable {C : Type u} {S : StrictNCategory 3 C} {A B : C}

/-- The `j`-source of a cell from `A` to `B`, the `(j + 1)`-source in `S`. -/
def strictHomSrc (j : ℕ) (a : StrictHomCells S A B) : StrictHomCells S A B :=
  ⟨S.src (j + 1) a.1, (S.bdry_low 0 (j + 1) a.1 j.succ_pos).1.trans a.2.1,
    (S.bdry_low 0 (j + 1) a.1 j.succ_pos).2.2.1.trans a.2.2⟩

/-- The `j`-target of a cell from `A` to `B`, the `(j + 1)`-target in `S`. -/
def strictHomTgt (j : ℕ) (a : StrictHomCells S A B) : StrictHomCells S A B :=
  ⟨S.tgt (j + 1) a.1, (S.bdry_low 0 (j + 1) a.1 j.succ_pos).2.1.trans a.2.1,
    (S.bdry_low 0 (j + 1) a.1 j.succ_pos).2.2.2.trans a.2.2⟩

lemma strictHomSrc_val (j : ℕ) (a : StrictHomCells S A B) :
    (strictHomSrc j a).1 = S.src (j + 1) a.1 := rfl

/-- A `(j + 1)`-composite of cells from `A` to `B` is a cell from `A` to `B`. -/
lemma strictHomCells_comp_mem (j : ℕ) (a b : StrictHomCells S A B)
    (h : S.tgt (j + 1) a.1 = S.src (j + 1) b.1) :
    S.src 0 (S.comp (j + 1) a.1 b.1) = A ∧ S.tgt 0 (S.comp (j + 1) a.1 b.1) = B :=
  ⟨(S.bdry_low 0 (j + 1) (S.comp (j + 1) a.1 b.1) j.succ_pos).1.symm.trans
      ((congrArg (S.src 0) (S.bdry_comp (j + 1) a.1 b.1 h).1).trans
        ((S.bdry_low 0 (j + 1) a.1 j.succ_pos).1.trans a.2.1)),
    (S.bdry_low 0 (j + 1) (S.comp (j + 1) a.1 b.1) j.succ_pos).2.2.2.symm.trans
      ((congrArg (S.tgt 0) (S.bdry_comp (j + 1) a.1 b.1 h).2).trans
        ((S.bdry_low 0 (j + 1) b.1 j.succ_pos).2.2.2.trans b.2.2))⟩

open Classical in
/-- The `j`-composite of cells from `A` to `B`, the `(j + 1)`-composite in `S` when the
cells are composable (and `a` otherwise). -/
noncomputable def strictHomComp (j : ℕ) (a b : StrictHomCells S A B) : StrictHomCells S A B :=
  if h : S.tgt (j + 1) a.1 = S.src (j + 1) b.1 then
    ⟨S.comp (j + 1) a.1 b.1, strictHomCells_comp_mem j a b h⟩
  else a

lemma strictHomComp_val {j : ℕ} (a b : StrictHomCells S A B)
    (h : S.tgt (j + 1) a.1 = S.src (j + 1) b.1) :
    (strictHomComp j a b).1 = S.comp (j + 1) a.1 b.1 := by
  rw [strictHomComp, dif_pos h]

variable (S A B) in
/-- The cells from `A` to `B` of a strict 3-category `S` form a strict 2-category, with
`j`-boundaries and `j`-composites those of `S` at level `j + 1`. -/
noncomputable def homStrictTwoCategory : StrictNCategory 2 (StrictHomCells S A B) where
  src := strictHomSrc
  tgt := strictHomTgt
  comp := strictHomComp
  src_of_le j a h := Subtype.ext (S.src_of_le (j + 1) a.1 (by omega))
  tgt_of_le j a h := Subtype.ext (S.tgt_of_le (j + 1) a.1 (by omega))
  bdry_low i j a h := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := S.bdry_low (i + 1) (j + 1) a.1 (by omega)
    exact ⟨Subtype.ext h₁, Subtype.ext h₂, Subtype.ext h₃, Subtype.ext h₄⟩
  bdry_high i j a h := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := S.bdry_high (i + 1) (j + 1) a.1 (by omega)
    exact ⟨Subtype.ext h₁, Subtype.ext h₂, Subtype.ext h₃, Subtype.ext h₄⟩
  bdry_comp j a b h := by
    have h' : S.tgt (j + 1) a.1 = S.src (j + 1) b.1 := congrArg Subtype.val h
    refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · rw [strictHomSrc_val, strictHomComp_val a b h']
      exact (S.bdry_comp (j + 1) a.1 b.1 h').1
    · change S.tgt (j + 1) (strictHomComp j a b).1 = S.tgt (j + 1) b.1
      rw [strictHomComp_val a b h']
      exact (S.bdry_comp (j + 1) a.1 b.1 h').2
  bdry_comp_high i j a b hji h := by
    have h' : S.tgt (j + 1) a.1 = S.src (j + 1) b.1 := congrArg Subtype.val h
    have ha := S.bdry_low (j + 1) (i + 1) a.1 (by omega)
    have hb := S.bdry_low (j + 1) (i + 1) b.1 (by omega)
    have hs : S.tgt (j + 1) (strictHomSrc i a).1 = S.src (j + 1) (strictHomSrc i b).1 :=
      ha.2.2.1.trans (h'.trans hb.1.symm)
    have ht : S.tgt (j + 1) (strictHomTgt i a).1 = S.src (j + 1) (strictHomTgt i b).1 :=
      ha.2.2.2.trans (h'.trans hb.2.1.symm)
    have hc := S.bdry_comp_high (i + 1) (j + 1) a.1 b.1 (by omega) h'
    refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · change S.src (i + 1) (strictHomComp j a b).1 =
        (strictHomComp j (strictHomSrc i a) (strictHomSrc i b)).1
      rw [strictHomComp_val a b h', strictHomComp_val _ _ hs]
      exact hc.1
    · change S.tgt (i + 1) (strictHomComp j a b).1 =
        (strictHomComp j (strictHomTgt i a) (strictHomTgt i b)).1
      rw [strictHomComp_val a b h', strictHomComp_val _ _ ht]
      exact hc.2
  id_comp j a := by
    have h : S.tgt (j + 1) (strictHomSrc j a).1 = S.src (j + 1) a.1 :=
      (S.bdry_high (j + 1) (j + 1) a.1 le_rfl).2.1
    exact Subtype.ext ((strictHomComp_val _ _ h).trans (S.id_comp (j + 1) a.1))
  comp_id j a := by
    have h : S.tgt (j + 1) a.1 = S.src (j + 1) (strictHomTgt j a).1 :=
      (S.bdry_high (j + 1) (j + 1) a.1 le_rfl).2.2.1.symm
    exact Subtype.ext ((strictHomComp_val _ _ h).trans (S.comp_id (j + 1) a.1))
  assoc j a b c hab hbc := by
    have hab' : S.tgt (j + 1) a.1 = S.src (j + 1) b.1 := congrArg Subtype.val hab
    have hbc' : S.tgt (j + 1) b.1 = S.src (j + 1) c.1 := congrArg Subtype.val hbc
    have h₁ : S.tgt (j + 1) (strictHomComp j a b).1 = S.src (j + 1) c.1 := by
      rw [strictHomComp_val a b hab']
      exact (S.bdry_comp (j + 1) a.1 b.1 hab').2.trans hbc'
    have h₂ : S.tgt (j + 1) a.1 = S.src (j + 1) (strictHomComp j b c).1 := by
      rw [strictHomComp_val b c hbc']
      exact hab'.trans (S.bdry_comp (j + 1) b.1 c.1 hbc').1.symm
    apply Subtype.ext
    rw [strictHomComp_val _ _ h₁, strictHomComp_val a b hab', strictHomComp_val _ _ h₂,
      strictHomComp_val b c hbc']
    exact S.assoc (j + 1) a.1 b.1 c.1 hab' hbc'
  interchange i j a b c d hij hab hcd hac := by
    have hab' : S.tgt (j + 1) a.1 = S.src (j + 1) b.1 := congrArg Subtype.val hab
    have hcd' : S.tgt (j + 1) c.1 = S.src (j + 1) d.1 := congrArg Subtype.val hcd
    have hac' : S.tgt (i + 1) a.1 = S.src (i + 1) c.1 := congrArg Subtype.val hac
    have hlt : i + 1 < j + 1 := by omega
    have hb : S.tgt (i + 1) b.1 = S.tgt (i + 1) a.1 :=
      (S.bdry_low _ _ b.1 hlt).2.2.1.symm.trans
        ((congrArg (S.tgt (i + 1)) hab'.symm).trans (S.bdry_low _ _ a.1 hlt).2.2.2)
    have hc : S.src (i + 1) c.1 = S.src (i + 1) d.1 :=
      (S.bdry_low _ _ c.1 hlt).2.1.symm.trans
        ((congrArg (S.src (i + 1)) hcd').trans (S.bdry_low _ _ d.1 hlt).1)
    have hbd : S.tgt (i + 1) b.1 = S.src (i + 1) d.1 := hb.trans (hac'.trans hc)
    have hL : S.tgt (i + 1) (strictHomComp j a b).1 = S.src (i + 1) (strictHomComp j c d).1 := by
      rw [strictHomComp_val a b hab', strictHomComp_val c d hcd']
      refine (S.bdry_low _ _ (S.comp (j + 1) a.1 b.1) hlt).2.2.2.symm.trans ?_
      rw [(S.bdry_comp (j + 1) a.1 b.1 hab').2, (S.bdry_low _ _ b.1 hlt).2.2.2, hb, hac',
        ← (S.bdry_low _ _ c.1 hlt).1, ← (S.bdry_comp (j + 1) c.1 d.1 hcd').1]
      exact (S.bdry_low _ _ (S.comp (j + 1) c.1 d.1) hlt).1
    have hR : S.tgt (j + 1) (strictHomComp i a c).1 = S.src (j + 1) (strictHomComp i b d).1 := by
      rw [strictHomComp_val a c hac', strictHomComp_val b d hbd,
        (S.bdry_comp_high (j + 1) (i + 1) a.1 c.1 hlt hac').2,
        (S.bdry_comp_high (j + 1) (i + 1) b.1 d.1 hlt hbd).1, hab', hcd']
    apply Subtype.ext
    rw [strictHomComp_val _ _ hL, strictHomComp_val a b hab', strictHomComp_val c d hcd',
      strictHomComp_val _ _ hR, strictHomComp_val a c hac', strictHomComp_val b d hbd]
    exact S.interchange (i + 1) (j + 1) a.1 b.1 c.1 d.1 hlt hab' hcd' hac'

/-- Agreement of `StrictNCategory 3` with the source's enriched description, in the direction the
one-sorted definition gives: for objects `A`, `B` the cells from `A` to `B` form a strict
2-category `Hom(A, B)` (boundaries and composites of `S` one level up), `0`-composition maps
`Hom(A, B) × Hom(B, D)` to `Hom(A, D)`, and it is strictly associative. The converse (every
such enriched structure is a `StrictNCategory 3`) is not stated.
Catalogue: ht-def-strict-3-category. -/
theorem strictNCategory_three_agreement (S : StrictNCategory 3 C) (A B D : C) :
    (∃ T : StrictNCategory 2 (StrictHomCells S A B), ∀ (j : ℕ) (a b : StrictHomCells S A B),
      (T.src j a).1 = S.src (j + 1) a.1 ∧ (T.tgt j a).1 = S.tgt (j + 1) a.1 ∧
        (S.tgt (j + 1) a.1 = S.src (j + 1) b.1 → (T.comp j a b).1 = S.comp (j + 1) a.1 b.1)) ∧
    (∀ (a : StrictHomCells S A B) (b : StrictHomCells S B D),
      S.src 0 (S.comp 0 a.1 b.1) = A ∧ S.tgt 0 (S.comp 0 a.1 b.1) = D) ∧
    ∀ a b c : C, S.tgt 0 a = S.src 0 b → S.tgt 0 b = S.src 0 c →
      S.comp 0 (S.comp 0 a b) c = S.comp 0 a (S.comp 0 b c) :=
  ⟨⟨homStrictTwoCategory S A B, fun _ a b => ⟨rfl, rfl, strictHomComp_val a b⟩⟩,
    fun a b => ⟨(S.bdry_comp 0 a.1 b.1 (a.2.2.trans b.2.1.symm)).1.trans a.2.1,
      (S.bdry_comp 0 a.1 b.1 (a.2.2.trans b.2.1.symm)).2.trans b.2.2⟩,
    fun a b c => S.assoc 0 a b c⟩

end StrictThree

end CategoryTheory.TensoringSanity
