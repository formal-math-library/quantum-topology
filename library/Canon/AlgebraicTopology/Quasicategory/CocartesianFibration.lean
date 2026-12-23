import Canon.AlgebraicTopology.TQFT.Extended.Family
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso

/-!
# CoCartesian lifts, and records of duals and of functors to infinity-categories

Chosen coCartesian lifts, and records from Section 3.3 of Lurie's *On the classification of
topological field theories*, on simplicial sets with a product.  The records hold only a part of
the structure of the source: the objects, the morphisms and the maps between them, without the
higher coherences.  Each docstring says what its declaration leaves out.

The full notions are elsewhere.  A functor to infinity-categories is a map to
`InfinityCat.CatInfty`, and `Groth(B, M)` is `InfinityCat.catElements`.  Symmetric monoidal
infinity-categories are `InfinityCat.SymmetricMonoidalInfinityCategory`, and a lax symmetric
monoidal functor from one of them to infinity-categories is a map of ∞-operads,
`InfinityCat.IsOperadMap`, to `InfinityCat.CatInftyTimes`.  An (∞,2)-category is a simplicial
object with `CategoryTheory.SimplicialObject.IsInfinityTwoCategory`.
-/

universe u
open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

namespace AdditionalLemmas

open SSet

variable {B : SSet.{u}}

/-- The 2-cells between two functors of quasi-categories: the natural transformations, up to
homotopy. -/
local instance qcatHomCategory (A A' : QCat.{u}) : Category (A ⟶ A') :=
  Bicategory.homCategory A A'

/-- The functor from `obj x` to `obj y` that `map` gives for an edge from `x` to `y`. -/
def edgeFunctor {obj : B _⦋0⦌ → QCat.{u}} (map : ∀ s : B _⦋1⦌, obj (B.δ 1 s) ⟶ obj (B.δ 0 s))
    {x y : B _⦋0⦌} (e : Edge x y) : obj x ⟶ obj y :=
  eqToHom (congrArg obj e.src_eq.symm) ≫ map e.edge ≫ eqToHom (congrArg obj e.tgt_eq)

/-- The functors `map` of the edges of `B` send identities to identities and composites to
composites, up to natural isomorphism. -/
def IsFunctorUpToIso {obj : B _⦋0⦌ → QCat.{u}}
    (map : ∀ s : B _⦋1⦌, obj (B.δ 1 s) ⟶ obj (B.δ 0 s)) : Prop :=
  (∀ x : B _⦋0⦌, Nonempty (edgeFunctor map (.id x) ≅ 𝟙 (obj x))) ∧
    ∀ ⦃x y z : B _⦋0⦌⦄ ⦃f : Edge x y⦄ ⦃g : Edge y z⦄ ⦃h : Edge x z⦄, f.CompStruct g h →
      Nonempty (edgeFunctor map f ≫ edgeFunctor map g ≅ edgeFunctor map h)

variable {A : QCat.{u}}

theorem edgeFunctor_of_const (map : B _⦋1⦌ → (A ⟶ A)) {x y : B _⦋0⦌} (e : Edge x y) :
    edgeFunctor (obj := fun _ => A) map e = map e.edge :=
  (Category.id_comp _).trans (Category.comp_id _)

theorem IsFunctorUpToIso.of_const (map : B _⦋1⦌ → (A ⟶ A))
    (hid : ∀ x : B _⦋0⦌, map (B.σ 0 x) = 𝟙 A)
    (hcomp : ∀ σ : B _⦋2⦌, map (B.δ 2 σ) ≫ map (B.δ 0 σ) = map (B.δ 1 σ)) :
    IsFunctorUpToIso (obj := fun _ => A) map := by
  refine ⟨fun x => ⟨eqToIso ((edgeFunctor_of_const map (.id x)).trans (hid x))⟩,
    fun x y z f g h σ => ⟨eqToIso ?_⟩⟩
  have hσ := hcomp σ.simplex
  rw [σ.d₂, σ.d₀, σ.d₁] at hσ
  exact (congrArg₂ (· ≫ ·) (edgeFunctor_of_const map f) (edgeFunctor_of_const map g)).trans
    (hσ.trans (edgeFunctor_of_const map h).symm)

/-- The constant functor at `A`. -/
theorem IsFunctorUpToIso.const (A : QCat.{u}) :
    IsFunctorUpToIso (B := B) (obj := fun _ => A) fun _ => 𝟙 A :=
  IsFunctorUpToIso.of_const _ (fun _ => rfl) fun _ => Category.comp_id _

open Classical in
/-- The functor on `Δ¹` that sends the edge from `0` to `1` to a functor `f` from `A` to itself. -/
theorem IsFunctorUpToIso.interval (f : A ⟶ A) :
    IsFunctorUpToIso (B := Δ[1]) (obj := fun _ => A)
      fun s => if s = stdSimplex.edge 1 0 1 (by decide) then f else 𝟙 A := by
  have key (s : (Δ[1] : SSet.{u}) _⦋1⦌) :
      s = stdSimplex.edge 1 0 1 (by decide) ↔ s 0 = 0 ∧ s 1 = 1 := by
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h1⟩
      refine SSet.stdSimplex.ext _ _ fun i => ?_
      fin_cases i
      · exact h0
      · exact h1
  refine IsFunctorUpToIso.of_const _ (fun x => if_neg ?_) fun σ => ?_
  · rw [key]
    rintro ⟨h0, h1⟩
    exact absurd (h0.symm.trans h1) (by decide)
  · have h01 : σ 0 ≤ σ 1 := stdSimplex.monotone_apply σ (by decide)
    have h12 : σ 1 ≤ σ 2 := stdSimplex.monotone_apply σ (by decide)
    simp only [key]
    change (if σ 0 = 0 ∧ σ 1 = 1 then f else 𝟙 A) ≫ (if σ 1 = 0 ∧ σ 2 = 1 then f else 𝟙 A) =
      if σ 0 = 0 ∧ σ 2 = 1 then f else 𝟙 A
    generalize σ 0 = a, σ 1 = b, σ 2 = c at h01 h12 ⊢
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all <;>
      first
      | exact Category.comp_id _
      | exact Category.id_comp _

end AdditionalLemmas

namespace SSet

variable {C D : SSet.{u}}

/-- A chosen coCartesian edge of a coCartesian fibration `p`, with source `x` and image `g`. -/
noncomputable def cocartesianLift {p : C ⟶ D} (hp : IsCocartesianFibration p) (x : C _⦋0⦌)
    (g : D _⦋1⦌) (h : D.δ 1 g = p.app _ x) : C _⦋1⦌ :=
  (hp.2 x g h).choose

/-- The target of the chosen coCartesian edge with source `x` and image `g`. -/
noncomputable def cocartesianPushforward {p : C ⟶ D} (hp : IsCocartesianFibration p)
    (x : C _⦋0⦌) (g : D _⦋1⦌) (h : D.δ 1 g = p.app _ x) : C _⦋0⦌ :=
  C.δ 0 (cocartesianLift hp x g h)

/-- A functor `M` from `B` to infinity-categories up to isomorphism: a quasi-category `M(X)` for each
vertex `X`, and a functor `M(X) ⟶ M(Y)` for each edge from `X` to `Y`, such that identities go to
identities and composites to composites, up to natural isomorphism.

The isomorphisms are not recorded, and nothing is asked of the simplices of `B` above the
triangles.  So this is a functor from the homotopy category of `B` to that of infinity-categories,
with a chosen functor for each edge; a functor of infinity-categories has more structure.

See more: standard textbooks -/
structure CatValuedFunctor (B : SSet.{u}) where
  obj : B _⦋0⦌ → QCat.{u}
  map (s : B _⦋1⦌) : obj (B.δ 1 s) ⟶ obj (B.δ 0 s)
  isFunctor : AdditionalLemmas.IsFunctorUpToIso map := by
    first
    | with_reducible exact AdditionalLemmas.IsFunctorUpToIso.const _
    | exact AdditionalLemmas.IsFunctorUpToIso.interval _

end SSet

namespace AdditionalLemmas

open SSet Opposite

variable {B : SSet.{u}}

/-- The object of the homotopy category of `B` that a vertex of `B` gives. -/
def hoVertex (x : B _⦋0⦌) : hoFunctor.obj B :=
  Truncated.HomotopyCategory.mk (V := (truncation 2).obj B) x

/-- The morphism of the homotopy category of `B` that an edge of `B` gives. -/
def hoEdge {x y : B _⦋0⦌} (e : Edge x y) : hoVertex x ⟶ hoVertex y :=
  Truncated.HomotopyCategory.homMk (V := (truncation 2).obj B) e.toTruncated

/-- The functor of two variables on the homotopy category of `B` that `μ` induces. -/
noncomputable def homotopyTensor (μ : B ⊗ B ⟶ B) :
    hoFunctor.obj B × hoFunctor.obj B ⥤ hoFunctor.obj B :=
  (Functor.LaxMonoidal.μ hoFunctor B B).toFunctor ⋙ (hoFunctor.map μ).toFunctor

/-- The laws of duals in the homotopy category of `B`, with a braided monoidal structure whose
product is that of `μ` by `t` and whose unit is `unit` by `i`.  The edges `coev X` and `ev X` are
the coevaluation and the evaluation of a dual pair, which satisfies the two triangle identities.
The edge `contract X Y Z` is the map `(X^∨ ⊗ Y) ⊗ (Y^∨ ⊗ Z) ⟶ X^∨ ⊗ Z` that the evaluation of `Y`
gives. -/
def DualityLaws {μ : B ⊗ B ⟶ B} {unit : B _⦋0⦌} [MonoidalCategory (hoFunctor.obj B)]
    [BraidedCategory (hoFunctor.obj B)] (t : homotopyTensor μ ≅ tensor (hoFunctor.obj B))
    (i : hoVertex unit ≅ 𝟙_ (hoFunctor.obj B)) {dual : B _⦋0⦌ → B _⦋0⦌}
    (ev : ∀ X, Edge (μ.app _ (dual X, X)) unit) (coev : ∀ X, Edge unit (μ.app _ (X, dual X)))
    (contract : ∀ X Y Z, Edge (μ.app _ (μ.app _ (dual X, Y), μ.app _ (dual Y, Z)))
      (μ.app _ (dual X, Z))) : Prop :=
  ∃ pairing : ∀ X, ExactPairing (hoVertex X) (hoVertex (dual X)),
    (∀ X, (pairing X).coevaluation' =
      i.inv ≫ hoEdge (coev X) ≫ t.hom.app (hoVertex X, hoVertex (dual X))) ∧
    (∀ X, (pairing X).evaluation' =
      t.inv.app (hoVertex (dual X), hoVertex X) ≫ hoEdge (ev X) ≫ i.hom) ∧
    ∀ X Y Z, hoEdge (contract X Y Z) ≫ t.hom.app (hoVertex (dual X), hoVertex Z) =
      t.hom.app (hoVertex (μ.app _ (dual X, Y)), hoVertex (μ.app _ (dual Y, Z))) ≫
        (t.hom.app (hoVertex (dual X), hoVertex Y) ⊗ₘ t.hom.app (hoVertex (dual Y), hoVertex Z)) ≫
        (α_ (hoVertex (dual X)) (hoVertex Y) (hoVertex (dual Y) ⊗ hoVertex Z)).hom ≫
        hoVertex (dual X) ◁ ((α_ _ _ _).inv ≫
          ((β_ (hoVertex Y) (hoVertex (dual Y))).hom ≫ (pairing Y).evaluation') ▷
            hoVertex Z ≫ (λ_ _).hom)

/-- The edges satisfy the laws of duals for some symmetric monoidal structure on the homotopy
category of `B` with product `μ`. -/
def IsDuality (μ : B ⊗ B ⟶ B) (unit : B _⦋0⦌) (dual : B _⦋0⦌ → B _⦋0⦌)
    (ev : ∀ X, Edge (μ.app _ (dual X, X)) unit) (coev : ∀ X, Edge unit (μ.app _ (X, dual X)))
    (contract : ∀ X Y Z, Edge (μ.app _ (μ.app _ (dual X, Y), μ.app _ (dual Y, Z)))
      (μ.app _ (dual X, Z))) : Prop :=
  ∃ (_ : MonoidalCategory (hoFunctor.obj B)) (_ : SymmetricCategory (hoFunctor.obj B))
    (t : homotopyTensor μ ≅ tensor (hoFunctor.obj B))
    (i : hoVertex unit ≅ 𝟙_ (hoFunctor.obj B)), DualityLaws t i ev coev contract

/-- If every edge of `B` is degenerate, the homotopy category of `B` has no morphisms but
identities. -/
theorem subsingleton_hom_of_degenerate (hB : ∀ e : B _⦋1⦌, B.σ 0 (B.δ 1 e) = e)
    (x y : hoFunctor.obj B) : Subsingleton (x ⟶ y) := by
  let W : MorphismProperty ((truncation 2).obj B).HomotopyCategory := fun X Y f =>
    ∃ h : X = Y, f = eqToHom h
  have : W.IsMultiplicative :=
    { id_mem _ := ⟨rfl, rfl⟩
      comp_mem f g := by
        rintro ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
        exact ⟨rfl, by simp⟩ }
  have hW : W = ⊤ := Truncated.HomotopyCategory.morphismProperty_eq_top fun {x y} e => by
    have h₀ : B.δ 0 e.edge = B.δ 1 e.edge :=
      (congrArg (B.δ 0) (hB e.edge)).symm.trans (δ_comp_σ_self_apply (i := 0) _)
    obtain rfl : x = y := e.src_eq.symm.trans (h₀.symm.trans e.tgt_eq)
    obtain rfl : e = .id x :=
      Truncated.Edge.ext ((hB e.edge).symm.trans (congrArg (B.σ 0) e.src_eq))
    exact ⟨rfl, by simp⟩
  refine ⟨fun f g => ?_⟩
  obtain ⟨rfl, hf⟩ := (show W f from hW.symm ▸ trivial)
  obtain ⟨_, hg⟩ := (show W g from hW.symm ▸ trivial)
  exact hf.trans hg.symm

/-- If every edge of `B` is degenerate, and `μ` is associative, commutative and unital on vertices,
then the laws of duals hold. -/
theorem isDuality_of_degenerate {μ : B ⊗ B ⟶ B} {unit : B _⦋0⦌} {dual : B _⦋0⦌ → B _⦋0⦌}
    (hB : ∀ e : B _⦋1⦌, B.σ 0 (B.δ 1 e) = e)
    (assoc : ∀ X Y Z : B _⦋0⦌, μ.app (op ⦋0⦌) (μ.app (op ⦋0⦌) (X, Y), Z) =
      μ.app (op ⦋0⦌) (X, μ.app (op ⦋0⦌) (Y, Z)))
    (comm : ∀ X Y : B _⦋0⦌, μ.app (op ⦋0⦌) (X, Y) = μ.app (op ⦋0⦌) (Y, X))
    (unit_mul : ∀ X : B _⦋0⦌, μ.app (op ⦋0⦌) (unit, X) = X)
    (ev : ∀ X, Edge (μ.app _ (dual X, X)) unit) (coev : ∀ X, Edge unit (μ.app _ (X, dual X)))
    (contract : ∀ X Y Z, Edge (μ.app _ (μ.app _ (dual X, Y), μ.app _ (dual Y, Z)))
      (μ.app _ (dual X, Z))) :
    IsDuality μ unit dual ev coev contract := by
  have hB := subsingleton_hom_of_degenerate hB
  let M : MonoidalCategory (hoFunctor.obj B) :=
    { tensorObj x y := (homotopyTensor μ).obj (x, y)
      whiskerLeft x _ _ f := (homotopyTensor μ).map (Prod.mkHom (𝟙 x) f)
      whiskerRight f y := (homotopyTensor μ).map (Prod.mkHom f (𝟙 y))
      tensorHom f g := (homotopyTensor μ).map (Prod.mkHom f g)
      tensorUnit := hoVertex unit
      associator x y z := eqToIso (congrArg hoVertex (assoc x.as.as y.as.as z.as.as))
      leftUnitor x := eqToIso (congrArg hoVertex (unit_mul x.as.as))
      rightUnitor x :=
        eqToIso (congrArg hoVertex ((comm x.as.as unit).trans (unit_mul x.as.as)))
      tensorHom_def _ _ := (hB _ _).elim _ _
      id_tensorHom_id _ _ := (hB _ _).elim _ _
      tensorHom_comp_tensorHom _ _ _ _ := (hB _ _).elim _ _
      whiskerLeft_id _ _ := (hB _ _).elim _ _
      id_whiskerRight _ _ := (hB _ _).elim _ _
      associator_naturality _ _ _ := (hB _ _).elim _ _
      leftUnitor_naturality _ := (hB _ _).elim _ _
      rightUnitor_naturality _ := (hB _ _).elim _ _
      pentagon _ _ _ _ := (hB _ _).elim _ _
      triangle _ _ := (hB _ _).elim _ _ }
  let S : SymmetricCategory (hoFunctor.obj B) :=
    { braiding x y := eqToIso (congrArg hoVertex (comm x.as.as y.as.as))
      braiding_naturality_left _ _ := (hB _ _).elim _ _
      braiding_naturality_right _ _ _ _ := (hB _ _).elim _ _
      hexagon_forward _ _ _ := (hB _ _).elim _ _
      hexagon_reverse _ _ _ := (hB _ _).elim _ _
      symmetry _ _ := (hB _ _).elim _ _ }
  exact ⟨M, S, NatIso.ofComponents (fun _ => Iso.refl _) fun _ => (hB _ _).elim _ _, Iso.refl _,
    fun X =>
      { coevaluation' := hoEdge (coev X)
        evaluation' := hoEdge (ev X)
        coevaluation_evaluation' := (hB _ _).elim _ _
        evaluation_coevaluation' := (hB _ _).elim _ _ },
    fun _ => (hB _ _).elim _ _, fun _ => (hB _ _).elim _ _, fun _ _ _ => (hB _ _).elim _ _⟩

/-- In a point the laws of duals hold. -/
theorem isDuality_of_subsingleton [Subsingleton (B _⦋0⦌)] [Subsingleton (B _⦋1⦌)] {μ : B ⊗ B ⟶ B}
    {unit : B _⦋0⦌} {dual : B _⦋0⦌ → B _⦋0⦌} (ev : ∀ X, Edge (μ.app _ (dual X, X)) unit)
    (coev : ∀ X, Edge unit (μ.app _ (X, dual X)))
    (contract : ∀ X Y Z, Edge (μ.app _ (μ.app _ (dual X, Y), μ.app _ (dual Y, Z)))
      (μ.app _ (dual X, Z))) :
    IsDuality μ unit dual ev coev contract :=
  isDuality_of_degenerate (fun _ => Subsingleton.elim (α := B _⦋1⦌) _ _)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ => Subsingleton.elim _ _)
    (fun _ => Subsingleton.elim _ _) ev coev contract

/-- In a commutative group, as a constant simplicial set, the laws of duals hold. -/
theorem isDuality_of_addCommGroup {A : Type u} [AddCommGroup A]
    {μ : (Functor.const SimplexCategoryᵒᵖ).obj A ⊗ (Functor.const SimplexCategoryᵒᵖ).obj A ⟶
      (Functor.const SimplexCategoryᵒᵖ).obj A} {unit : A} {dual : A → A}
    (hμ : ∀ a b : A, μ.app (op ⦋0⦌) (a, b) = a + b) (h0 : unit = 0)
    (ev : ∀ X, Edge (μ.app _ (dual X, X)) unit) (coev : ∀ X, Edge unit (μ.app _ (X, dual X)))
    (contract : ∀ X Y Z, Edge (μ.app _ (μ.app _ (dual X, Y), μ.app _ (dual Y, Z)))
      (μ.app _ (dual X, Z))) :
    IsDuality μ unit dual ev coev contract :=
  isDuality_of_degenerate (fun _ => rfl)
    (fun (a b c : A) => (hμ _ c).trans ((congrArg (fun d : A => d + c) (hμ a b)).trans
      ((add_assoc a b c).trans
        ((congrArg (fun d : A => a + d) (hμ b c)).symm.trans (hμ a _).symm))))
    (fun (a b : A) => (hμ a b).trans ((add_comm a b).trans (hμ b a).symm))
    (fun (a : A) => (hμ unit a).trans ((congrArg (fun d : A => d + a) h0).trans (zero_add a)))
    ev coev contract

end AdditionalLemmas

namespace SSet

/-- Duals of all vertices of `B`, where `⊗` is `μ`: for each vertex `X` a vertex `X^∨` with edges
`X^∨ ⊗ X ⟶ 1` and `1 ⟶ X ⊗ X^∨`, and edges `(X^∨ ⊗ Y) ⊗ (Y^∨ ⊗ Z) ⟶ X^∨ ⊗ Z`.  In the homotopy
category of `B` the first two satisfy the triangle identities, and the last one comes from the
evaluation of `Y`.

This is less than the source, where `B` is a symmetric monoidal infinity-category: here only `μ` is
given, and the laws hold for some symmetric monoidal structure on the homotopy category with
product `μ`.  As that structure is not a part of the data, the contractions are fixed only up to the
isomorphisms `1 ⊗ X ≅ X`.

See more: standard textbooks -/
structure DualityData (B : SSet.{u}) (μ : B ⊗ B ⟶ B) where
  unit : B _⦋0⦌
  dual : B _⦋0⦌ → B _⦋0⦌
  ev (X : B _⦋0⦌) : B _⦋1⦌
  ev_src (X : B _⦋0⦌) : B.δ 1 (ev X) = μ.app _ (dual X, X)
  ev_tgt (X : B _⦋0⦌) : B.δ 0 (ev X) = unit
  coev (X : B _⦋0⦌) : B _⦋1⦌
  coev_src (X : B _⦋0⦌) : B.δ 1 (coev X) = unit
  coev_tgt (X : B _⦋0⦌) : B.δ 0 (coev X) = μ.app _ (X, dual X)
  contract (X Y Z : B _⦋0⦌) : B _⦋1⦌
  contract_src (X Y Z : B _⦋0⦌) :
    B.δ 1 (contract X Y Z) = μ.app _ (μ.app _ (dual X, Y), μ.app _ (dual Y, Z))
  contract_tgt (X Y Z : B _⦋0⦌) : B.δ 0 (contract X Y Z) = μ.app _ (dual X, Z)
  /-- The laws of duals.  They are proved by themselves for a point and for a commutative group. -/
  isDuality : AdditionalLemmas.IsDuality μ unit dual (fun X => .mk (ev X) (ev_src X) (ev_tgt X))
    (fun X => .mk (coev X) (coev_src X) (coev_tgt X))
    (fun X Y Z => .mk (contract X Y Z) (contract_src X Y Z) (contract_tgt X Y Z)) := by
      first
      | exact AdditionalLemmas.isDuality_of_addCommGroup (fun _ _ => rfl) rfl _ _ _
      | exact AdditionalLemmas.isDuality_of_subsingleton _ _ _

end SSet
