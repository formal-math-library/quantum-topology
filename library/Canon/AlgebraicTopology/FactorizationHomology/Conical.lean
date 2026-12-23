/-
Conically smooth manifolds with a structure on their basics.
-/
import Canon.InfinityCat.FullSubcomplex
import Canon.InfinityCat.OverSlice
import Canon.InfinityCat.CoherentNerve
import Canon.Topology.Stratified.Entrance

/-!
# `B`-manifolds

For a category of basics `B → Bsc` a `B`-manifold is a singular manifold `X` with a map over `Bsc`
to `B` from the basics over `X`.  To make the `B`-manifolds a simplicial set this is done over every
simplex `σ` of singular manifolds: the basics over `σ` are the basics with an arrow to a point of
`σ`.

## Main definitions

* `BManifold.basicsOver σ`: the basics over a map `σ` to singular manifolds.
* `BManifold.mfld B`, `BManifold.category B`, `BManifold B`: the simplicial sets `Mfld(B)` of the
  enriched and the ordinary `B`-manifolds, and their objects.
* `BManifold.IsBasic B`, `BManifold.IsDisk B`: the objects of `B` and their finite disjoint
  unions.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology

noncomputable section

namespace BManifold

variable {A A' : SSet.{1}}

/-- The basics over a map `σ : A ⟶ Snglr`: a simplex is a simplex `b` of basics, a simplex `a`
of `A` and a homotopy `H` from `b` to `σ a` in singular manifolds. -/
def basicsOver (σ : A ⟶ snglrNerve) : SSet.{1} where
  obj m := { x : (SSet.stdSimplex.obj m.unop ⟶ bscNerve) × (SSet.stdSimplex.obj m.unop ⟶ A) ×
      (SSet.stdSimplex.obj m.unop ⊗ Δ[1] ⟶ snglrNerve) //
    ι₀ ≫ x.2.2 = x.1 ≫ bscNerveι ∧ ι₁ ≫ x.2.2 = x.2.1 ≫ σ }
  map θ := ↾fun x => ⟨(SSet.stdSimplex.map θ.unop ≫ x.1.1, SSet.stdSimplex.map θ.unop ≫ x.1.2.1,
    (SSet.stdSimplex.map θ.unop ▷ Δ[1]) ≫ x.1.2.2), by
      constructor
      · rw [ι₀_comp_assoc, x.2.1, Category.assoc]
      · rw [ι₁_comp_assoc, x.2.2, Category.assoc]⟩
  map_id m := by
    have h : SSet.stdSimplex.{1}.map (𝟙 m.unop) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
    refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
    change (SSet.stdSimplex.map (𝟙 _) ≫ _, SSet.stdSimplex.map (𝟙 _) ≫ _,
      (SSet.stdSimplex.map (𝟙 _) ▷ Δ[1]) ≫ _) = _
    rw [h, id_whiskerRight, Category.id_comp, Category.id_comp, Category.id_comp]
    rfl
  map_comp f g := by
    have h : SSet.stdSimplex.{1}.map (g.unop ≫ f.unop) = SSet.stdSimplex.map g.unop ≫ SSet.stdSimplex.map f.unop :=
      CategoryTheory.Functor.map_comp _ _ _
    refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
    change (SSet.stdSimplex.map (g.unop ≫ f.unop) ≫ _, SSet.stdSimplex.map (g.unop ≫ f.unop) ≫ _,
      (SSet.stdSimplex.map (g.unop ≫ f.unop) ▷ Δ[1]) ≫ _) = _
    rw [h, comp_whiskerRight, Category.assoc, Category.assoc, Category.assoc]
    rfl

/-- The projection of the basics over `σ` to the basics. -/
def basicsOver.toBsc (σ : A ⟶ snglrNerve) : basicsOver σ ⟶ bscNerve where
  app _ := ↾fun x => yonedaEquiv (Subtype.val x).1
  naturality _ _ θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact (yonedaEquiv_naturality θ.unop (Subtype.val x).1).symm

/-- The basics over `σ ∘ f` map to the basics over `σ`. -/
def basicsOver.map (f : A' ⟶ A) (σ : A ⟶ snglrNerve) : basicsOver (f ≫ σ) ⟶ basicsOver σ where
  app _ := ↾fun x => (⟨((Subtype.val x).1, (Subtype.val x).2.1 ≫ f, (Subtype.val x).2.2),
    (Subtype.property x).1, (Subtype.property x).2.trans (Category.assoc _ _ _).symm⟩ :
    Subtype _)
  naturality _ _ _ := by
    refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
    exact congrArg (fun a => (_, a, _)) (Category.assoc _ _ _)

theorem basicsOver.map_toBsc (f : A' ⟶ A) (σ : A ⟶ snglrNerve) :
    basicsOver.map f σ ≫ basicsOver.toBsc σ = basicsOver.toBsc (f ≫ σ) :=
  rfl

/-- A simplex of manifolds with lifts is determined by its manifolds and its lift. -/
theorem lifts_ext {B : CategoryOfBasics}
    {x y : Σ σ : A ⟶ snglrNerve, { g : basicsOver σ ⟶ B.carrier // g ≫ B.toBsc = basicsOver.toBsc σ }}
    (h₁ : x.1 = y.1) (h₂ : HEq x.2.1 y.2.1) : x = y := by
  obtain ⟨σ, g, hg⟩ := x
  obtain ⟨τ, k, hk⟩ := y
  cases h₁
  cases h₂
  rfl

/-- The simplicial set `Mfld(B)` of `B`-manifolds.  Over the singular manifolds it is equivalent to
the homotopy pullback of the slice over `B` of the right fibrations over `Bsc` along the tangent
classifier `X ↦ (Bsc_{/X} → Bsc)` (`BManifold.exists_pullback_rightFibrations`, and with presheaves
for the right fibrations `BManifold.exists_tangentClassifier_pullback`).  A simplex over a simplex
`σ` of singular manifolds is a map over `Bsc` to `B` from the basics over `σ`; so a vertex is a
singular manifold `X` with a lift to `B` of `Bsc_{/X} → Bsc`.

See more: standard textbooks
See more: ayala-francis-tanaka-stratified p.9
Convention: simplicial sets model ∞-categories and right fibrations model presheaves; the
pullback of the slice of presheaves over `B` along the tangent classifier is modelled by this
simplicial set, with `Bsc_{/X}` as the fat slice. As for `Topology.Bsc`, only the simplicial set
is defined: being a quasicategory is a property and no part of the definition. -/
def mfld (B : CategoryOfBasics) : SSet.{1} where
  obj n := Σ σ : SSet.stdSimplex.obj n.unop ⟶ snglrNerve,
    { g : basicsOver σ ⟶ B.carrier // g ≫ B.toBsc = basicsOver.toBsc σ }
  map θ := ↾fun x => ⟨SSet.stdSimplex.map θ.unop ≫ x.1,
    basicsOver.map (SSet.stdSimplex.map θ.unop) x.1 ≫ x.2.1, by
      rw [Category.assoc, x.2.2, basicsOver.map_toBsc]⟩
  map_id n := by
    have h : SSet.stdSimplex.{1}.map (𝟙 n.unop) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    obtain ⟨σ, g, hg⟩ := x
    refine lifts_ext ((congrArg (· ≫ σ) h).trans (Category.id_comp σ)) ?_
    change HEq (basicsOver.map (SSet.stdSimplex.map (𝟙 n.unop)) σ ≫ g) g
    rw [h]
    exact HEq.rfl
  map_comp f g := by
    have h : SSet.stdSimplex.{1}.map (g.unop ≫ f.unop) = SSet.stdSimplex.map g.unop ≫ SSet.stdSimplex.map f.unop :=
      CategoryTheory.Functor.map_comp _ _ _
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    obtain ⟨σ, k, hk⟩ := x
    refine lifts_ext ((congrArg (· ≫ σ) h).trans (Category.assoc _ _ _)) ?_
    change HEq (basicsOver.map (SSet.stdSimplex.map (g.unop ≫ f.unop)) σ ≫ k) _
    rw [h]
    exact HEq.rfl

/-- The functor forgetting the lift. It is the projection of the pullback of the slice over `B` of
right fibrations along the tangent classifier: `BManifold.exists_pullback_rightFibrations`.

See more: standard textbooks
See more: ayala-francis-tanaka-stratified p.9
Convention: as for `BManifold.mfld`. -/
def forget (B : CategoryOfBasics) : mfld B ⟶ snglrNerve where
  app _ := ↾fun x => yonedaEquiv x.1
  naturality _ _ θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact (yonedaEquiv_naturality θ.unop x.1).symm

/-- The category of `B`-manifolds: the pullback of `BManifold.mfld` along the functor to the
nerve of singular manifolds from the ordinary category of singular manifolds and open
embeddings.

See more: ayala-francis-tanaka-stratified p.9
Convention: as for `BManifold.mfld`; a category is seen through its nerve. -/
def category (B : CategoryOfBasics) : SSet.{1} :=
  Limits.pullback (CoherentNerve.ofNerve SnglrInfty :
    nerve SnglrInfty ⟶ snglrNerve) (forget B)

end BManifold

/-- A `B`-manifold: a vertex of `Mfld(B)`, that is a singular manifold `X`
with a lift to `B` of its tangent classifier. The `B`-manifolds are the pairs `(X, g)` of a singular
manifold and a functor `g : Entr(X) → B` over the basics: `BManifold.bijective_ofLift`.

See more: standard textbooks
See more: ayala-francis-tanaka-stratified p.9
Convention: as for `BManifold.mfld`. -/
def BManifold (B : CategoryOfBasics) : Type 1 :=
  (BManifold.mfld B) _⦋0⦌

/-- The singular manifold of a `B`-manifold. -/
def BManifold.space {B : CategoryOfBasics} (X : BManifold B) : ConicallySmoothStratifiedSpace :=
  snglrNerve.space ((BManifold.forget B).app (op ⦋0⦌) X)

namespace BManifold

variable {B : CategoryOfBasics}

/-- The `B`-manifolds whose singular manifold is a basic: the objects of `B`, seen among all
`B`-manifolds.  The full subcategory of `Mfld(B)` on them is equivalent to `B` over the basics, a
manifold on a basic going to the value of its structure on the whole manifold
(`BManifold.exists_isEquivalenceOver_isBasic`).  Their finite disjoint unions are
`BManifold.IsDisk B`.

See more: standard textbooks
See more: ayala-francis-tanaka-stratified p.15 -/
def IsBasic (B : CategoryOfBasics) : Set (BManifold B) :=
  {X | X.space.IsBasic}

/-- The objects of `Disk(B)`, as in Remark 2.3: the `B`-manifolds that are finite disjoint
unions of basics, that is, those which finitely many basics cover by open embeddings with
disjoint images.  The empty union gives `∅`.  They are the least class of `B`-manifolds that
contains the basics and is closed under disjoint union (`Checks.DiskGeneration.isLeast_isDisk`).

See more: ayala-francis-tanaka-stratified p.15
Convention: a predicate on objects, the ∞-category on them with disjoint union being `BManifold.Disk`; the unions are finite, as the smallest full symmetric monoidal subcategory containing `B` needs, and a piece, a basic, carries the structure restricted from the union. -/
def IsDisk (B : CategoryOfBasics) : Set (BManifold B) :=
  {X | ∃ (ι : Type) (_ : Finite ι) (U : ι → Snglr)
    (f : ∀ i, U i ⟶ Snglr.of X.space),
    (∀ i, (U i).toSpace.IsBasic) ∧
      Pairwise (fun i j => Disjoint (Set.range (f i).1) (Set.range (f j).1)) ∧
        ⋃ i, Set.range (f i).1 = Set.univ}

end BManifold
