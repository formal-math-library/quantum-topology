import Canon.AlgebraicTopology.ModelCategory.CosimplicialFrame
import Canon.AlgebraicTopology.ModelCategory.CosimplicialFrame.Sanity
import Mathlib.CategoryTheory.Limits.Opposites
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Types.Colimits

open CategoryTheory
open Limits Opposite
open Simplicial HomotopicalAlgebra

noncomputable section

namespace HT.Witnesses
namespace AlgebraicTopology.ModelCategory.CosimplicialFrame

section TruncatedSet

variable {S T E F : Type} (j : S ⟶ T) (q : E ⟶ F)

/-- In `Type`, injections have the left lifting property against surjections. -/
theorem types_hasLiftingProperty
    (inj : Function.Injective j) (surj : Function.Surjective q) :
    HasLiftingProperty j q := by
  constructor
  intro u v sq
  -- On the image of `j` the filler is determined by `u`; elsewhere any point of the fibre will do.
  have pointwise : ∀ t : T, ∃ e : E, q e = v t ∧ ∀ s : S, j s = t → e = u s := by
    intro t
    by_cases im : ∃ s, j s = t
    · obtain ⟨s, rfl⟩ := im
      exact ⟨u s, ConcreteCategory.congr_hom sq.w s, fun s' hs' => by rw [inj hs']⟩
    · obtain ⟨e, he⟩ := surj (v t)
      exact ⟨e, he, fun s hs => (im ⟨s, hs⟩).elim⟩
  choose fill over under using pointwise
  refine ⟨⟨CommSq.LiftStruct.mk (TypeCat.ofHom fill) ?_ ?_⟩⟩
  · ext s
    exact under (j s) s rfl
  · ext t
    exact over t

/-- A map of types with empty target lifts against every map of types. -/
theorem types_hasLiftingProperty_of_isEmpty [IsEmpty T] :
    HasLiftingProperty j q := by
  constructor
  intro u v sq
  refine ⟨⟨CommSq.LiftStruct.mk (TypeCat.ofHom fun t => (IsEmpty.false t).elim) ?_ ?_⟩⟩
  · ext s
    exact (IsEmpty.false (j s)).elim
  · ext t
    exact (IsEmpty.false t).elim

/-- The weak equivalences of the (−1)-truncated model structure on `Type`: a map is one
when its source and target are both inhabited or both empty. -/
abbrev truncWeakEquivalences :
    CategoryWithWeakEquivalences Type := ⟨fun A B _ => (Nonempty A ↔ Nonempty B)⟩

/-- The fibrations of the (−1)-truncated model structure: maps that are surjective or have
empty source. -/
abbrev truncFibrations :
    CategoryWithFibrations Type := ⟨fun A _ g => IsEmpty A ∨ Function.Surjective g⟩

/-- The cofibrations of the (−1)-truncated model structure: the monomorphisms, that is,
the injective maps. -/
abbrev truncCofibrations :
    CategoryWithCofibrations Type := ⟨MorphismProperty.monomorphisms Type⟩

attribute [local instance]
  truncWeakEquivalences
  truncFibrations
  truncCofibrations

/-- What it means to be a weak equivalence in the (−1)-truncated structure. -/
theorem trunc_weakEquivalences_iff :
    weakEquivalences Type j ↔ (Nonempty S ↔ Nonempty T) :=
  Iff.rfl

/-- What it means to be a fibration in the (−1)-truncated structure. -/
theorem trunc_fibrations_iff :
    fibrations Type j ↔ IsEmpty S ∨ Function.Surjective j :=
  Iff.rfl

/-- Being a cofibration in the (−1)-truncated structure amounts to injectivity. -/
theorem trunc_cofibrations_iff :
    cofibrations Type j ↔ Function.Injective j :=
  mono_iff_injective j

/-- Trivial fibrations of the (−1)-truncated structure are surjective. -/
theorem trunc_surjective_of_trivialFibration
    (triv : trivialFibrations Type j) :
    Function.Surjective j := by
  intro t
  rcases triv with ⟨hS | onto, hw⟩
  · obtain ⟨s⟩ := ((trunc_weakEquivalences_iff j).1 hw).2 ⟨t⟩
    exact (hS.false s).elim
  · exact onto t

/-- Two-out-of-three for the (−1)-truncated weak equivalences. -/
instance trunc_twoOutOfThree :
    (weakEquivalences Type).HasTwoOutOfThreeProperty where
  comp_mem _ _ h₁ h₂ := Iff.trans h₁ h₂
  of_postcomp _ _ h₂ h₁₂ := Iff.symm (Iff.trans h₂ (Iff.symm h₁₂))
  of_precomp _ _ h₁ h₁₂ := Iff.symm (Iff.trans (Iff.symm h₁₂) h₁)

/-- A retract of a (−1)-truncated weak equivalence is again one. -/
instance trunc_weakEquivalences_retracts :
    (weakEquivalences Type).IsStableUnderRetracts := by
  refine ⟨fun {_ _ _ _ _ _} ret hw => ?_⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨a⟩
    obtain ⟨b⟩ := hw.1 ⟨ret.i.left a⟩
    exact ⟨ret.r.right b⟩
  · rintro ⟨b⟩
    obtain ⟨a⟩ := hw.2 ⟨ret.i.right b⟩
    exact ⟨ret.r.left a⟩

/-- A retract of a (−1)-truncated fibration is again one. -/
instance trunc_fibrations_retracts :
    (fibrations Type).IsStableUnderRetracts := by
  refine ⟨fun {_ _ _ _ f g} ret hg => ?_⟩
  rcases hg with void | onto
  · exact Or.inl ⟨fun a => void.false (ret.i.left a)⟩
  · refine Or.inr fun b => ?_
    obtain ⟨c, hc⟩ := onto (ret.i.right b)
    have square : f (ret.r.left c) = ret.r.right (g c) := ConcreteCategory.congr_hom ret.r.w c
    have back : ret.r.right (ret.i.right b) = b :=
      ConcreteCategory.congr_hom ret.retract_right b
    exact ⟨ret.r.left c, square.trans ((congrArg (fun e => ret.r.right e) hc).trans back)⟩

/-- A retract of a (−1)-truncated cofibration is again one. -/
instance trunc_cofibrations_retracts : (cofibrations Type).IsStableUnderRetracts := by
  change (MorphismProperty.monomorphisms Type).IsStableUnderRetracts
  infer_instance

/-- Axiom CM4a, lifting of trivial cofibrations against fibrations. -/
theorem trunc_cm4a [Cofibration j] [WeakEquivalence j] [Fibration q] :
    HasLiftingProperty j q := by
  rcases (trunc_fibrations_iff q).1 (mem_fibrations q) with hE | onto
  · -- A square over an empty `E` forces `S` to be empty, and with it `T`.
    refine ⟨fun {u v} sq => ?_⟩
    have hT : IsEmpty T := by
      refine ⟨fun t => ?_⟩
      obtain ⟨s⟩ := ((trunc_weakEquivalences_iff j).1 (mem_weakEquivalences j)).2 ⟨t⟩
      exact hE.false (u s)
    have lifts : HasLiftingProperty j q := types_hasLiftingProperty_of_isEmpty j q
    exact lifts.sq_hasLift sq
  · exact types_hasLiftingProperty j q ((trunc_cofibrations_iff j).1 (mem_cofibrations j)) onto

/-- Axiom CM4b, lifting of cofibrations against trivial fibrations. -/
theorem trunc_cm4b [Cofibration j] [Fibration q] [WeakEquivalence q] :
    HasLiftingProperty j q :=
  types_hasLiftingProperty j q
    ((trunc_cofibrations_iff j).1 (mem_cofibrations j))
    (trunc_surjective_of_trivialFibration q ⟨mem_fibrations q, mem_weakEquivalences q⟩)

/-- Axiom CM5a. A map `A ⟶ B` factors through `A ⊕ (A × B)` as a trivial cofibration and
then a fibration. -/
instance trunc_cm5a :
    MorphismProperty.HasFactorization (trivialCofibrations Type) (fibrations Type) := by
  refine ⟨fun {A B} f => ?_⟩
  have first : trivialCofibrations Type (TypeCat.ofHom (Sum.inl : A → A ⊕ (A × B))) := by
    refine ⟨(trunc_cofibrations_iff _).2 Sum.inl_injective, ⟨?_, ?_⟩⟩
    · rintro ⟨a⟩
      exact ⟨Sum.inl a⟩
    · rintro ⟨a | c⟩
      · exact ⟨a⟩
      · exact ⟨c.1⟩
  have second : fibrations Type
      (TypeCat.ofHom (Sum.elim (fun a : A => f a) (fun c : A × B => c.2))) := by
    rcases isEmpty_or_nonempty A with hA | ⟨⟨a⟩⟩
    · exact Or.inl ⟨fun z => z.elim (fun a => hA.false a) (fun c => hA.false c.1)⟩
    · refine Or.inr fun b => ?_
      exact ⟨Sum.inr (a, b), rfl⟩
  exact ⟨⟨_, _, _, by ext; rfl, first, second⟩⟩

/-- Axiom CM5b. A map `A ⟶ B` factors through `A ⊕ B` as a cofibration and then a trivial
fibration. -/
instance trunc_cm5b :
    MorphismProperty.HasFactorization (cofibrations Type) (trivialFibrations Type) := by
  refine ⟨fun {A B} f => ?_⟩
  have first : cofibrations Type (TypeCat.ofHom (Sum.inl : A → A ⊕ B)) :=
    (trunc_cofibrations_iff _).2 Sum.inl_injective
  have second : trivialFibrations Type
      (TypeCat.ofHom (Sum.elim (fun a : A => f a) (id : B → B))) := by
    refine ⟨Or.inr fun b => ⟨Sum.inr b, rfl⟩, ⟨?_, ?_⟩⟩
    · rintro ⟨a | b⟩
      · exact ⟨f a⟩
      · exact ⟨b⟩
    · rintro ⟨b⟩
      exact ⟨Sum.inr b⟩
  exact ⟨⟨_, _, _, by ext; rfl, first, second⟩⟩

/-- The (−1)-truncated model structure on `Type`. Its cofibrations are the injections, its weak
equivalences the maps between types that are both inhabited or both empty, and its fibrations the
maps that are surjective or start at the empty type. -/
abbrev truncModelCategory :
    ModelCategory Type where
  cm4a := trunc_cm4a
  cm4b := trunc_cm4b

attribute [local instance]
  truncModelCategory

end TruncatedSet

section VertexFrame

attribute [local instance]
  truncWeakEquivalences
  truncFibrations
  truncCofibrations
  truncModelCategory

/-- The functor taking a type `S` to the cosimplicial type `[m] ↦ S × Fin (m + 1)`, whose
second factor is the vertex set of the standard `m`-simplex. -/
@[simps]
def vertexObj :
    Type ⥤ CosimplicialObject Type where
  obj S :=
    { obj m := S × Fin (m.len + 1)
      map θ := TypeCat.ofHom fun z => (z.1, θ.toOrderHom z.2) }
  map g :=
    { app m := TypeCat.ofHom fun z => (g z.1, z.2) }

/-- The augmentation of the vertex cosimplicial type, forgetting the vertex. -/
@[simps]
def vertexπ :
    vertexObj ⟶ CosimplicialObject.const Type where
  app S :=
    { app _ := TypeCat.ofHom Prod.fst }

/-- All latching maps of the vertex cosimplicial type are injective. -/
theorem vertex_latching_injective (S : Type) (d : ℕ) :
    Function.Injective
      (SimplicialObject.matchingMap d (vertexObj.obj S).op).unop := by
  let V := vertexObj.obj S
  let K : SimplexCategoryᵒᵖ ⥤ Type := (∂Δ[d] : SSet.{0})
  -- Each simplex of the boundary gives a map into the latching object.
  let inc : ∀ {k : SimplexCategoryᵒᵖ} (_ : K.obj k),
      V.obj k.unop → unop (K.weightedLimObjObj V.op) :=
    fun s t => (K.weightedLimObjObjπ V.op s).unop t
  -- How the latching map acts on these.
  have latch : ∀ {k : SimplexCategoryᵒᵖ} (s : K.obj k) (t : V.obj k.unop),
      (SimplicialObject.matchingMap d V.op).unop (inc s t) =
        V.map (SSet.stdSimplex.objEquiv s.1) t := by
    intro k s t
    have e := congrArg Quiver.Hom.unop
      ((K.isLimitWeightedLimCone V.op).fac (Z := op (V.obj ⦋d⦌))
        (fun _ s ↦ V.op.map (SSet.stdSimplex.objEquiv s.1).op)
        (fun _ _ _ _ ↦ (V.op.map_comp _ _).symm) s)
    exact ConcreteCategory.congr_hom e t
  -- They are compatible with the simplicial operators.
  have glue : ∀ {k l : SimplexCategoryᵒᵖ} (s : K.obj k) (θ : k ⟶ l) (t : V.obj l.unop),
      inc s (V.map θ.unop t) = inc (K.map θ s) t := by
    intro k l s θ t
    have e := congrArg Quiver.Hom.unop (K.weightedLimObjObj_w V.op s θ)
    exact ConcreteCategory.congr_hom e t
  -- Together they cover the latching object.
  have cover : ∀ c, ∃ (k : SimplexCategoryᵒᵖ) (s : K.obj k) (t : V.obj k.unop), inc s t = c := by
    intro c
    obtain ⟨i, t, rfl⟩ := Types.jointly_surjective _
      (isColimitCoconeLeftOpOfCone _ (K.isLimitWeightedLimCone V.op)) c
    exact ⟨_, (unop i).snd, t, rfl⟩
  -- Vertices of the boundary are already enough.
  have vert : ∀ {k : SimplexCategoryᵒᵖ} (s : K.obj k) (t : V.obj k.unop),
      inc s t = inc (K.map (SimplexCategory.const ⦋0⦌ k.unop t.2).op s) (t.1, 0) := by
    intro k s t
    exact glue s (SimplexCategory.const ⦋0⦌ k.unop t.2).op (t.1, 0)
  intro x y hxy
  obtain ⟨k, s, t, rfl⟩ := cover x
  obtain ⟨l, s', t', rfl⟩ := cover y
  rw [latch, latch] at hxy
  have pair : ((t.1, (SSet.stdSimplex.objEquiv s.1).toOrderHom t.2) : S × Fin (d + 1)) =
      (t'.1, (SSet.stdSimplex.objEquiv s'.1).toOrderHom t'.2) := hxy
  obtain ⟨points, vertices⟩ := Prod.mk.inj pair
  have same : K.map (SimplexCategory.const ⦋0⦌ k.unop t.2).op s =
      K.map (SimplexCategory.const ⦋0⦌ l.unop t'.2).op s' := by
    apply Subtype.ext
    apply Equiv.injective SSet.stdSimplex.objEquiv
    change SimplexCategory.const ⦋0⦌ k.unop t.2 ≫ SSet.stdSimplex.objEquiv s.1 =
      SimplexCategory.const ⦋0⦌ l.unop t'.2 ≫ SSet.stdSimplex.objEquiv s'.1
    ext i : 3
    exact vertices
  rw [vert s t, vert s' t', points, same]

/-- In the (−1)-truncated model structure, the vertex cosimplicial type of any type `S`,
augmented by the projections `S × Fin (m + 1) ⟶ S`, is a cosimplicial frame on `S`. -/
theorem isCosimplicialFrame_vertex (S : Type) :
    IsCosimplicialFrame (vertexπ.app S) where
  weakEquivalence_app _ := by
    refine (weakEquivalence_iff _).2 ⟨?_, ?_⟩
    · rintro ⟨z⟩
      exact ⟨z.1⟩
    · rintro ⟨s⟩
      exact ⟨(s, 0)⟩
  isIso_app_zero := by
    refine (isIso_iff_bijective _).2 ⟨fun z z' hz => ?_, fun s => ⟨(s, 0), rfl⟩⟩
    exact Prod.ext hz (Subsingleton.elim (α := Fin 1) _ _)
  cofibration_latchingMap _ d :=
    (trunc_cofibrations_iff _).2 (vertex_latching_injective S d)

/-- The cosimplicial frame on `S` given in level `m` by `S × Fin (m + 1)`. -/
def vertexFrame (S : Type) :
    CosimplicialFrame S where
  obj := vertexObj.obj S
  π := vertexπ.app S
  isCosimplicialFrame := isCosimplicialFrame_vertex S

/-- Any diagram of types carries a cosimplicial frame, obtained by taking the vertex frame
of each of its objects. -/
def vertexDiagramFrame {J : Type*} [Category* J]
    (G : J ⥤ Type) : DiagramCosimplicialFrame G where
  obj := G ⋙ vertexObj
  π := Functor.whiskerLeft G vertexπ
  isCosimplicialFrame i := isCosimplicialFrame_vertex (G.obj i)

/-- For the two-point type `Bool` and the (−1)-truncated model structure on `Type`, the projections
`Bool × Fin (n + 1) ⟶ Bool` form a cosimplicial frame: they are weak equivalences in every level
and bijective in level `0`, and the latching maps of `[n] ↦ Bool × Δⁿ₀` are injective, which is
Reedy cofibrancy. -/
theorem isCosimplicialFrame_bool :
    IsCosimplicialFrame (vertexπ.app Bool) :=
  isCosimplicialFrame_vertex Bool

/-- The vertex frame `[n] ↦ Bool × Fin (n + 1)` on `Bool`, for the (−1)-truncated model structure
on `Type`. In level `1` it is the cylinder `Bool × {0, 1}`. -/
def boolFrame :
    CosimplicialFrame Bool := vertexFrame Bool

/-- For the (−1)-truncated model structure on `Type`, a cosimplicial frame on the diagram
`id, not : Bool ⇉ Bool`: both objects get the vertex frame `Bool × Fin (n + 1)`, and the two
arrows act through the `Bool` factor. -/
def parallelPairFrame :
    DiagramCosimplicialFrame (parallelPair
      (TypeCat.ofHom (id : Bool → Bool))
      (TypeCat.ofHom not)) :=
  vertexDiagramFrame _

end VertexFrame

end AlgebraicTopology.ModelCategory.CosimplicialFrame
end HT.Witnesses

