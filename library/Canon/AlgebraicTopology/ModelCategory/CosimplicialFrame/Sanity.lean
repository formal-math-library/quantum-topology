import Canon.AlgebraicTopology.ModelCategory.CosimplicialFrame
import Mathlib.CategoryTheory.Limits.Opposites
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Types.Colimits

universe u v

open CategoryTheory Limits
open Opposite Simplicial

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C]
  [ModelCategory C] [HasColimitsOfSize.{0, 0} C]

namespace CosimplicialFrame

/-- All the structure maps `Â(s) : Â^a ⟶ Â^b` of a cosimplicial frame are weak equivalences:
they commute with the augmentations to `A`, so two-out-of-three applies.
See more: Dugger, A primer on homotopy colimits, §19.7, unnumbered.
Catalogue: ht-def-cosimplicial-frame. -/
theorem weakEquivalence_map {A : C} (G : CosimplicialFrame A)
    {a b : SimplexCategory} (s : a ⟶ b) : WeakEquivalence (G.obj.map s) := by
  have augWE := G.isCosimplicialFrame.weakEquivalence_app
  have overA : G.obj.map s ≫ G.π.app b = G.π.app a := by
    simpa using G.π.naturality s
  exact weakEquivalence_of_postcomp_of_fac overA

/-- A cosimplicial frame on `A` yields a cylinder object for `A` in level `1`: the augmentation
`Â^1 ⟶ A` is its weak equivalence, and the two cofaces `A ≅ Â^0 ⟶ Â^1` are its inclusions.
See more: Dugger, A primer on homotopy colimits, §19.7, unnumbered.
Catalogue: ht-def-cosimplicial-frame. -/
theorem exists_cylinder {A : C} (G : CosimplicialFrame A) :
    ∃ Q : Cylinder A,
      Q.I = G.obj.obj ⦋1⦌ ∧ HEq Q.π (G.π.app ⦋1⦌) := by
  have lvl0 := G.isCosimplicialFrame.isIso_app_zero
  have lvl1 := G.isCosimplicialFrame.weakEquivalence_app ⦋1⦌
  -- the augmentation retracts each coface, once `A` is identified with `Â^0`
  have retr : ∀ e : Fin 2,
      (inv (G.π.app ⦋0⦌) ≫ G.obj.map (SimplexCategory.δ e)) ≫ G.π.app ⦋1⦌ = 𝟙 A := by
    intro e
    rw [Category.assoc]
    rw [G.π.naturality]
    simp
  refine ⟨
    { I := G.obj.obj ⦋1⦌, π := G.π.app ⦋1⦌,
      i₀ := inv (G.π.app ⦋0⦌) ≫
        G.obj.map (SimplexCategory.δ 0),
      i₁ := inv (G.π.app ⦋0⦌) ≫
        G.obj.map (SimplexCategory.δ 1),
      i₀_π := retr 0, i₁_π := retr 1 }, rfl, HEq.rfl⟩

/-- If `A` is not cofibrant, the constant cosimplicial object at `A` is a cosimplicial frame on
`A`, since Reedy cofibrancy is only asked for when `A` is cofibrant.
See more: Dugger, A primer on homotopy colimits, §19.7, unnumbered.
Catalogue: ht-def-cosimplicial-frame. -/
theorem nonempty_of_not_isCofibrant (A : C)
    (notCof : ¬ IsCofibrant A) : Nonempty (CosimplicialFrame A) := by
  refine ⟨{
    obj := (CosimplicialObject.const C).obj A
    π := { app := fun _ ↦ 𝟙 A, naturality := fun _ _ _ ↦ rfl }
    isCosimplicialFrame := {
      weakEquivalence_app := fun _ ↦ show WeakEquivalence (𝟙 A) from inferInstance
      isIso_app_zero := show IsIso (𝟙 A) from inferInstance
      cofibration_latchingMap := fun cof ↦ absurd cof notCof } }⟩

end CosimplicialFrame

namespace DiagramCosimplicialFrame

variable {J : Type*} [Category* J]
variable {E : J ⥤ C}

/-- Restricting a cosimplicial frame on a diagram `E` to level `0` gives back `E`, up to natural
isomorphism.
See more: Dugger, A primer on homotopy colimits, §19.7, unnumbered.
Catalogue: ht-def-cosimplicial-frame-on-a-diagram. -/
theorem nonempty_iso_levelZero (G : DiagramCosimplicialFrame E) :
    Nonempty
      (G.obj ⋙ (evaluation SimplexCategory C).obj ⦋0⦌ ≅ E) := by
  let ε : G.obj ⋙ (evaluation SimplexCategory C).obj ⦋0⦌ ⟶ E :=
    { app := fun j ↦ (G.π.app j).app ⦋0⦌
      naturality := fun _ _ g ↦ congr_app (G.π.naturality g) ⦋0⦌ }
  have isoAt : ∀ j, IsIso (ε.app j) :=
    fun j ↦ (G.isCosimplicialFrame j).isIso_app_zero
  have isoε : IsIso ε := NatIso.isIso_of_isIso_app ε
  exact ⟨asIso ε⟩

/-- For the diagram on the terminal category with value `A`, having a cosimplicial frame is the
same as `A` having one.
See more: Dugger, A primer on homotopy colimits, §19.7, unnumbered.
Catalogue: ht-def-cosimplicial-frame-on-a-diagram. -/
theorem nonempty_const_punit_iff (A : C) :
    Nonempty (DiagramCosimplicialFrame
        ((Functor.const (Discrete PUnit.{1})).obj A)) ↔
      Nonempty (CosimplicialFrame A) := by
  constructor
  · rintro ⟨H⟩
    exact ⟨H.frame ⟨PUnit.unit⟩⟩
  · rintro ⟨G⟩
    refine ⟨{
      obj := (Functor.const (Discrete PUnit.{1})).obj G.obj
      π := Discrete.natTrans fun _ ↦ G.π
      isCosimplicialFrame _ := G.isCosimplicialFrame }⟩

end DiagramCosimplicialFrame

end HomotopicalAlgebra

noncomputable section

namespace HomotopicalAlgebra

namespace IsCosimplicialFrame

variable {C : Type u} [Category.{v} C]
  [ModelCategory C] [HasColimitsOfSize.{0, 0} C]

/-- The level-`0` augmentation `ε_0 : Â^0 ⟶ A` of a cosimplicial frame has an inverse, and
composing `ε_0` with it gives the identity of `Â^0`. This would fail for a definition of frames
without the level-`0` isomorphism condition, which would admit for instance
`Â^n = A × Fin (n + 2)`, where level `1` is no cylinder on `A`.
See more: Dugger, A primer on homotopy colimits, §19.7, unnumbered.
Catalogue: ht-def-cosimplicial-frame. -/
theorem hom_inv_app_zero {A : C} {Z : CosimplicialObject C}
    {ε : Z ⟶ (CosimplicialObject.const C).obj A} (hε : IsCosimplicialFrame ε) :
    ε.app ⦋0⦌ ≫ @inv _ _ _ _ (ε.app ⦋0⦌) hε.isIso_app_zero = 𝟙 (Z.obj ⦋0⦌) := by
  have lvl0 := hε.isIso_app_zero
  exact IsIso.hom_inv_id (ε.app ⦋0⦌)

end IsCosimplicialFrame

namespace DiagramCosimplicialFrame

variable {C : Type u} [Category.{v} C]
  [ModelCategory C] [HasColimitsOfSize.{0, 0} C]

/-- Any cosimplicial frame `G` on `A`, whether or not `A` is cofibrant (and so whether or not `G`
is Reedy cofibrant), can be read as a constant diagram; this is a cosimplicial frame on the
one-object diagram at `A`, and its restriction is `G` again. This would fail if frames on diagrams
had to have every `D̂(i)` Reedy cofibrant without condition, as the constant frame on a
non-cofibrant `A` shows.
See more: Dugger, A primer on homotopy colimits, §19.7, unnumbered.
Catalogue: ht-def-cosimplicial-frame-on-a-diagram. -/
theorem frame_ofConst (A : C) (G : CosimplicialFrame A) :
    DiagramCosimplicialFrame.frame
      (D := (Functor.const (Discrete PUnit.{1})).obj A)
      { obj := (Functor.const (Discrete PUnit.{1})).obj G.obj
        π := Discrete.natTrans fun _ ↦ G.π
        isCosimplicialFrame _ := G.isCosimplicialFrame }
      ⟨PUnit.unit⟩ = G := rfl

end DiagramCosimplicialFrame

/-- The source's cosimplicial objects are Mathlib's `CosimplicialObject E`, that is, functors
`Δ ⥤ E`. The cofaces `δ j : W^k ⟶ W^(k+1)` go up in dimension, the codegeneracies
`σ j : W^(k+1) ⟶ W^k` go down, and both are the values of the functor on the corresponding maps
of `Δ`.
See more: Dugger, A primer on homotopy colimits, §3, unnumbered.
Catalogue: ht-def-cosimplicial-object. -/
theorem cosimplicialObject_agreement (E : Type*) [Category* E] :
    CosimplicialObject E = (SimplexCategory ⥤ E) ∧
      (∀ (W : CosimplicialObject E) {k : ℕ} (j : Fin (k + 2)),
        (W.δ j : W.obj ⦋k⦌ ⟶ W.obj ⦋k + 1⦌) = W.map (SimplexCategory.δ j)) ∧
      ∀ (W : CosimplicialObject E) {k : ℕ} (j : Fin (k + 1)),
        (W.σ j : W.obj ⦋k + 1⦌ ⟶ W.obj ⦋k⦌) = W.map (SimplexCategory.σ j) := by
  refine ⟨rfl, ?_, ?_⟩ <;> (intros; exact rfl)

/-- A Mathlib `Cylinder A` consists of a weak equivalence `π : Cyl(A) ⟶ A` and two sections of it.
The source's `Cyl(A)` is `Cylinder.ofFactorizationData`: given a factorisation
`A ⨿ A ⟶ Z ⟶ A` of the fold map `codiag A` into a cofibration and then a trivial fibration, the
underlying object is `Z`, the inclusion `A ⨿ A ⟶ Z` is that cofibration, and the augmentation is
that trivial fibration.
See more: Dugger, A primer on homotopy colimits, §19.7, unnumbered.
Catalogue: ht-con-cylinder-object. -/
theorem cylinder_agreement {E : Type*} [Category* E] [ModelCategory E] (A : E)
    (d : MorphismProperty.MapFactorizationData
      (cofibrations E) (trivialFibrations E) (codiag A)) :
    (∀ Q : Cylinder A,
        Q.i₀ ≫ Q.π = 𝟙 A ∧ Q.i₁ ≫ Q.π = 𝟙 A ∧ WeakEquivalence Q.π) ∧
      (Cylinder.ofFactorizationData d).I = d.Z ∧
      (Cylinder.ofFactorizationData d).i = d.i ∧
      (Cylinder.ofFactorizationData d).π = d.p ∧
      d.i ≫ d.p = codiag A ∧
      Cofibration (Cylinder.ofFactorizationData d).i ∧
      Fibration (Cylinder.ofFactorizationData d).π ∧
      WeakEquivalence (Cylinder.ofFactorizationData d).π := by
  refine ⟨fun Q ↦ ⟨Q.i₀_π, Q.i₁_π, inferInstance⟩, rfl,
    Cylinder.ofFactorizationData_i d, rfl, d.fac, ?_, ?_, ?_⟩ <;> infer_instance

namespace TruncType

/-- Injections of types lift on the left against surjections. -/
theorem types_hasLiftingProperty {S T P Q : Type} (j : S ⟶ T) (q : P ⟶ Q)
    (hj : Function.Injective j) (hq : Function.Surjective q) :
    HasLiftingProperty j q := by
  refine ⟨fun {a b} sq => ?_⟩
  -- find an admissible value of the lift at each point, then choose
  have values : ∀ t : T, ∃ x : P, q x = b t ∧ ∀ s : S, j s = t → a s = x := by
    intro t
    by_cases ht : ∃ s, j s = t
    · obtain ⟨s, rfl⟩ := ht
      refine ⟨a s, ?_, fun s' hs' => by rw [hj hs']⟩
      simpa using ConcreteCategory.congr_hom sq.w s
    · obtain ⟨x, hx⟩ := hq (b t)
      exact ⟨x, hx, fun s hs => (ht ⟨s, hs⟩).elim⟩
  choose m hmq hjm using values
  refine ⟨⟨CommSq.LiftStruct.mk (TypeCat.ofHom m) ?_ ?_⟩⟩
  · ext s
    simpa using (hjm (j s) s rfl).symm
  · ext t
    simpa using hmq t

/-- Any map whose target is the empty type lifts on the left against all maps. -/
theorem types_hasLiftingProperty_of_isEmpty {S T P Q : Type}
    (j : S ⟶ T) (q : P ⟶ Q) [IsEmpty T] : HasLiftingProperty j q := by
  refine ⟨fun _ => ⟨⟨CommSq.LiftStruct.mk (TypeCat.ofHom fun t => isEmptyElim t) ?_ ?_⟩⟩⟩
  · ext s
    exact isEmptyElim (j s)
  · ext t
    exact isEmptyElim t

/-- The weak equivalences for the (−1)-truncated model structure on `Type`. A map
`P ⟶ Q` is one when `P` and `Q` are either both nonempty or both empty. -/
abbrev truncWeakEquivalences :
    CategoryWithWeakEquivalences Type := ⟨fun P Q _ => (Nonempty P ↔ Nonempty Q)⟩

/-- The fibrations for the (−1)-truncated model structure, namely all surjections together
with all maps whose source is empty. -/
abbrev truncFibrations :
    CategoryWithFibrations Type := ⟨fun P _ k => IsEmpty P ∨ Function.Surjective k⟩

/-- The cofibrations for the (−1)-truncated model structure, namely the injections. -/
abbrev truncCofibrations :
    CategoryWithCofibrations Type := ⟨MorphismProperty.monomorphisms Type⟩

section TruncatedSet

attribute [local instance] truncWeakEquivalences
attribute [local instance] truncFibrations truncCofibrations

/-- What it means to be a (−1)-truncated weak equivalence. -/
theorem trunc_weakEquivalences_iff {P Q : Type} (k : P ⟶ Q) :
    weakEquivalences Type k ↔ (Nonempty P ↔ Nonempty Q) :=
  Iff.rfl

/-- What it means to be a (−1)-truncated fibration. -/
theorem trunc_fibrations_iff {P Q : Type} (k : P ⟶ Q) :
    fibrations Type k ↔ IsEmpty P ∨ Function.Surjective k :=
  Iff.rfl

/-- Being a (−1)-truncated cofibration amounts to being injective. -/
theorem trunc_cofibrations_iff {P Q : Type} (k : P ⟶ Q) :
    cofibrations Type k ↔ Function.Injective k :=
  mono_iff_injective k

/-- Trivial fibrations in the (−1)-truncated structure are surjective. -/
theorem trunc_surjective_of_trivialFibration {P Q : Type} (k : P ⟶ Q)
    (hk : trivialFibrations Type k) :
    Function.Surjective k := by
  obtain ⟨kFib, kWE⟩ := hk
  intro y
  rcases (trunc_fibrations_iff k).1 kFib with noP | onto
  · obtain ⟨x⟩ := ((trunc_weakEquivalences_iff k).1 kWE).2 ⟨y⟩
    exact (noP.false x).elim
  · exact onto y

/-- Two-out-of-three holds for the (−1)-truncated weak equivalences. -/
local instance trunc_twoOutOfThree :
    (weakEquivalences Type).HasTwoOutOfThreeProperty where
  comp_mem _ _ hf hg := Iff.trans hf hg
  of_postcomp _ _ hg hfg := Iff.trans hfg (Iff.symm hg)
  of_precomp _ _ hf hfg := Iff.trans (Iff.symm hf) hfg

/-- A retract of a (−1)-truncated weak equivalence is again one. -/
local instance trunc_weakEquivalences_retracts : (weakEquivalences Type).IsStableUnderRetracts :=
  ⟨fun {_ _ _ _ _ _} ret big => by
    refine ⟨fun src => ?_, fun tgt => ?_⟩
    · obtain ⟨x⟩ := src
      exact ⟨ret.r.right ((big.1 ⟨ret.i.left x⟩).some)⟩
    · obtain ⟨y⟩ := tgt
      exact ⟨ret.r.left ((big.2 ⟨ret.i.right y⟩).some)⟩⟩

/-- A retract of a (−1)-truncated fibration is again one. -/
local instance trunc_fibrations_retracts :
    (fibrations Type).IsStableUnderRetracts :=
  ⟨fun {_ _ _ _ _ _} ret big => by
    rcases big with none | onto
    · exact Or.inl ⟨fun x => none.false (ret.i.left x)⟩
    · refine Or.inr fun y => ?_
      obtain ⟨w, hw⟩ := onto (ret.i.right y)
      have comm := ConcreteCategory.congr_hom ret.r.w w
      have back := ConcreteCategory.congr_hom ret.retract_right y
      simp only [Arrow.mk_hom, ConcreteCategory.comp_apply] at comm back
      refine ⟨ret.r.left w, ?_⟩
      rw [comm, hw, back]
      rfl⟩

/-- A retract of a (−1)-truncated cofibration is again one. -/
local instance trunc_cofibrations_retracts :
    (cofibrations Type).IsStableUnderRetracts := by
  change (MorphismProperty.monomorphisms Type).IsStableUnderRetracts
  infer_instance

/-- Axiom CM4a, the lifting of trivial cofibrations against fibrations. -/
theorem trunc_cm4a {S T P Q : Type} (j : S ⟶ T) (q : P ⟶ Q)
    [Cofibration j] [WeakEquivalence j] [Fibration q] :
    HasLiftingProperty j q := by
  rcases (trunc_fibrations_iff q).1 (mem_fibrations q) with noP | onto
  · -- `P` is empty, so a commutative square forces `S`, and hence `T`, to be empty
    have jWE := (trunc_weakEquivalences_iff j).1 (mem_weakEquivalences j)
    refine ⟨fun {a b} sq => ?_⟩
    have noT : IsEmpty T := ⟨fun t => by
      obtain ⟨s⟩ := jWE.2 ⟨t⟩
      exact noP.false (a s)⟩
    have lifts := types_hasLiftingProperty_of_isEmpty j q
    exact lifts.sq_hasLift sq
  · exact types_hasLiftingProperty j q ((trunc_cofibrations_iff j).1 (mem_cofibrations j)) onto

/-- Axiom CM4b, the lifting of cofibrations against trivial fibrations. -/
theorem trunc_cm4b {S T P Q : Type} (j : S ⟶ T) (q : P ⟶ Q)
    [Cofibration j] [Fibration q] [WeakEquivalence q] :
    HasLiftingProperty j q := by
  have inj := (trunc_cofibrations_iff j).1 (mem_cofibrations j)
  have onto := trunc_surjective_of_trivialFibration q ⟨mem_fibrations q, mem_weakEquivalences q⟩
  exact types_hasLiftingProperty j q inj onto

/-- Axiom CM5a, every map factors as a trivial cofibration and then a fibration. The
middle object used for `P ⟶ Q` is `P ⊕ (P × Q)`. -/
local instance trunc_cm5a : MorphismProperty.HasFactorization
    (trivialCofibrations Type) (fibrations Type) :=
  ⟨fun {P Q} k => by
    refine ⟨⟨P ⊕ (P × Q), TypeCat.ofHom Sum.inl,
      TypeCat.ofHom (Sum.elim (fun a => k a) (fun c => c.2)),
      by ext; rfl,
      ⟨(trunc_cofibrations_iff _).2
          Sum.inl_injective,
        ⟨fun ⟨a⟩ => ⟨Sum.inl a⟩,
          fun ⟨w⟩ => w.elim (fun a => ⟨a⟩) (fun c => ⟨c.1⟩)⟩⟩, ?_⟩⟩
    rcases isEmpty_or_nonempty P with hP | hP
    · exact Or.inl ⟨fun w => w.elim (fun a => hP.false a) (fun c => hP.false c.1)⟩
    · exact Or.inr fun b => ⟨Sum.inr (hP.some, b), rfl⟩⟩

/-- Every map factors as a cofibration followed by a trivial fibration (CM5b), through the
disjoint union of its source and target. -/
local instance trunc_cm5b :
    MorphismProperty.HasFactorization (cofibrations Type) (trivialFibrations Type) := by
  refine ⟨fun {P Q} k => ⟨⟨P ⊕ Q, TypeCat.ofHom Sum.inl,
    TypeCat.ofHom (Sum.elim (fun a => k a) id), ?_, ?_, ?_⟩⟩⟩
  · ext
    rfl
  · exact (trunc_cofibrations_iff _).2 Sum.inl_injective
  · exact ⟨Or.inr fun b => ⟨Sum.inr b, rfl⟩,
      ⟨fun ⟨w⟩ => w.elim (fun a => ⟨k a⟩) (fun b => ⟨b⟩), fun ⟨b⟩ => ⟨Sum.inr b⟩⟩⟩

/-- `Type` with its (−1)-truncated model structure (Riehl–Verity, *Elements*,
Example C.1.4). A map `f : X ⟶ Y` is a cofibration when injective, a weak equivalence when
`Nonempty X ↔ Nonempty Y`, and a fibration when it is surjective or `X` is empty. -/
abbrev truncModelCategory :
    ModelCategory Type where
  cm4a := trunc_cm4a
  cm4b := trunc_cm4b

end TruncatedSet

/-- The functor taking a type `S` to the cosimplicial type `[n] ↦ S × Fin (n + 1)`, whose
second factor is the vertex set of the standard `n`-simplex. -/
@[simps]
def vertexObj :
    Type ⥤ CosimplicialObject Type where
  obj S :=
    { obj a := S × Fin (a.len + 1)
      map s := TypeCat.ofHom fun c => (c.1, s.toOrderHom c.2) }
  map k :=
    { app a := TypeCat.ofHom fun c => (k c.1, c.2) }

/-- Projecting `S × Fin (n + 1)` to its first factor augments the vertex cosimplicial type
over `S`, naturally in `S`. -/
@[simps]
def vertexπ :
    vertexObj ⟶ CosimplicialObject.const Type where
  app S :=
    { app a := TypeCat.ofHom Prod.fst }

/-- The latching maps of the vertex cosimplicial type are injections. Every element of the
latching object comes from a vertex of the boundary, and is determined by that vertex together
with a point of `S`. -/
theorem vertex_latching_injective (S : Type) (d : ℕ) :
    Function.Injective
      (SimplicialObject.matchingMap d (vertexObj.obj S).op).unop := by
  let V := vertexObj.obj S
  let bd : SimplexCategoryᵒᵖ ⥤ Type :=
    (∂Δ[d] : SSet.{0})
  let inc {k : SimplexCategoryᵒᵖ} (s : bd.obj k) (t : V.obj k.unop) :
      unop (bd.weightedLimObjObj V.op) :=
    (bd.weightedLimObjObjπ V.op s).unop t
  -- how the latching map acts on the summand of a boundary simplex
  have onSummand {k : SimplexCategoryᵒᵖ} (s : bd.obj k) (t : V.obj k.unop) :
      (SimplicialObject.matchingMap d V.op).unop (inc s t) =
        V.map (SSet.stdSimplex.objEquiv s.1) t := by
    have e := congrArg Quiver.Hom.unop <|
      (bd.isLimitWeightedLimCone V.op).fac
        (Z := op (V.obj ⦋d⦌))
        (fun _ z ↦ V.op.map
          (SSet.stdSimplex.objEquiv z.1).op)
        (fun _ _ _ _ ↦ (V.op.map_comp _ _).symm) s
    exact ConcreteCategory.congr_hom e t
  -- the identifications made between the summands
  have glue {k l : SimplexCategoryᵒᵖ} (s : bd.obj k) (g : k ⟶ l) (t : V.obj l.unop) :
      inc s (V.map g.unop t) = inc (bd.map g s) t := by
    have e := congrArg Quiver.Hom.unop (bd.weightedLimObjObj_w V.op s g)
    exact ConcreteCategory.congr_hom e t
  have covered : ∀ z, ∃ (k : SimplexCategoryᵒᵖ) (s : bd.obj k) (t : V.obj k.unop),
      inc s t = z := by
    intro z
    obtain ⟨j, t, rfl⟩ := Types.jointly_surjective _ (isColimitCoconeLeftOpOfCone _
      (bd.isLimitWeightedLimCone V.op)) z
    exact ⟨_, (unop j).snd, t, rfl⟩
  -- so a boundary vertex and a point of `S` suffice to name any element
  have rep : ∀ z, ∃ (v : bd.obj (op ⦋0⦌)) (p : S), inc v (p, 0) = z := by
    intro z
    obtain ⟨k, s, t, rfl⟩ := covered z
    exact ⟨bd.map (SimplexCategory.const ⦋0⦌ k.unop t.2).op s, t.1,
      (glue s (SimplexCategory.const ⦋0⦌ k.unop t.2).op (t.1, 0)).symm⟩
  intro z z' same
  obtain ⟨v, p, rfl⟩ := rep z
  obtain ⟨w, q, rfl⟩ := rep z'
  have images := (onSummand v (p, 0)).symm.trans (same.trans (onSummand w (q, 0)))
  have coords :
      ((p, (SSet.stdSimplex.objEquiv v.1).toOrderHom (0 : Fin 1)) : S × Fin (d + 1)) =
        (q, (SSet.stdSimplex.objEquiv w.1).toOrderHom (0 : Fin 1)) := images
  obtain ⟨points, verts⟩ := Prod.mk.inj coords
  have agree : ∀ r : Fin 1, (SSet.stdSimplex.objEquiv v.1).toOrderHom r =
      (SSet.stdSimplex.objEquiv w.1).toOrderHom r := by
    intro r
    obtain rfl : r = 0 := Subsingleton.elim _ _
    exact verts
  have vw : v = w := by
    apply Subtype.ext
    apply Equiv.injective SSet.stdSimplex.objEquiv
    ext r : 3
    exact agree r
  rw [points, vw]

end TruncType

section VertexFrame

open TruncType

attribute [local instance]
  truncWeakEquivalences truncFibrations
  truncCofibrations truncModelCategory

/-- In the (−1)-truncated model structure, the vertex cosimplicial type of any type `S`,
augmented by the projections `S × Fin (n + 1) ⟶ S`, is a cosimplicial frame on `S`.
Catalogue: ht-def-cosimplicial-frame. -/
theorem TruncType.isCosimplicialFrame_vertex
    (S : Type) : IsCosimplicialFrame (vertexπ.app S) where
  weakEquivalence_app a := by
    refine (weakEquivalence_iff _).2 ⟨?_, ?_⟩
    · rintro ⟨c⟩
      exact ⟨c.1⟩
    · rintro ⟨s⟩
      exact ⟨(s, 0)⟩
  isIso_app_zero := by
    refine (isIso_iff_bijective _).2 ⟨fun c c' same => ?_, fun s => ⟨(s, 0), rfl⟩⟩
    exact Prod.ext same (Subsingleton.elim (α := Fin 1) _ _)
  cofibration_latchingMap _ d :=
    (trunc_cofibrations_iff _).2 (vertex_latching_injective S d)

/-- The cosimplicial frame on a type `S` given by `Ŝ^n = S × Fin (n + 1)`.
Catalogue: ht-def-cosimplicial-frame. -/
def TruncType.vertexFrame (S : Type) :
    CosimplicialFrame S :=
  { obj := vertexObj.obj S, π := vertexπ.app S,
    isCosimplicialFrame :=
      isCosimplicialFrame_vertex S }

/-- Any diagram of types carries a cosimplicial frame, obtained by taking the vertex frame
of each of its objects.
Catalogue: ht-def-cosimplicial-frame-on-a-diagram. -/
def TruncType.vertexDiagramFrame {K : Type*}
    [Category* K] (F : K ⥤ Type) :
    DiagramCosimplicialFrame F where
  obj := F ⋙ vertexObj
  π := Functor.whiskerLeft F vertexπ
  isCosimplicialFrame k := isCosimplicialFrame_vertex (F.obj k)

/-- For the (−1)-truncated model structure on `Type`, the cosimplicial type `[n] ↦ Bool × Δⁿ₀`
with its projections `Bool × Fin (n + 1) ⟶ Bool` is a cosimplicial frame on the two-point type
`Bool`: the projections are weak equivalences, the one in level `0` is a bijection, and the
latching maps are injective, which is Reedy cofibrancy.
Catalogue: ht-def-cosimplicial-frame. -/
theorem isCosimplicialFrame_prepWitness :
    IsCosimplicialFrame (vertexπ.app Bool) :=
  isCosimplicialFrame_vertex Bool

/-- The two-point type `Bool` with its cosimplicial frame `[n] ↦ Bool × Fin (n + 1)` for the
(−1)-truncated model structure on `Type`. In level `1` this is the cylinder `Bool × {0, 1}`.
Catalogue: ht-def-cosimplicial-frame. -/
def boolFrame_prepWitness :
    CosimplicialFrame Bool := vertexFrame Bool

/-- For the (−1)-truncated model structure on `Type`, a cosimplicial frame on the diagram
`id, not : Bool ⇉ Bool`. Both objects get the vertex frame `Bool × Fin (n + 1)`, and the two
parallel maps act through the factor `Bool`.
Catalogue: ht-def-cosimplicial-frame-on-a-diagram. -/
def pairFrame_prepWitness :
    DiagramCosimplicialFrame (parallelPair
      (TypeCat.ofHom (id : Bool → Bool))
      (TypeCat.ofHom not)) :=
  vertexDiagramFrame _

end VertexFrame

end HomotopicalAlgebra

end
