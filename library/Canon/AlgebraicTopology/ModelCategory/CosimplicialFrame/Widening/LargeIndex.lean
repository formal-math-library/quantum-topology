import Canon.AlgebraicTopology.ModelCategory.CosimplicialFrame
import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Cardinal.Finite

universe u

open CategoryTheory Limits Opposite
open Simplicial HomotopicalAlgebra

namespace CosimplicialFrameLargeIndex

theorem types_hasLiftingProperty {S T U V : Type} (j : S ⟶ T) (q : U ⟶ V)
    (hj : Function.Injective j) (hq : Function.Surjective q) :
    HasLiftingProperty j q := by
  refine ⟨fun {f g} sq => ?_⟩
  have key : ∀ t : T, ∃ x : U, q x = g t ∧ ∀ s : S, j s = t → f s = x := by
    intro t
    by_cases h : ∃ s, j s = t
    · obtain ⟨s, rfl⟩ := h
      have w := ConcreteCategory.congr_hom sq.w s
      exact ⟨f s, w, fun s' hs => by rw [hj hs]⟩
    · obtain ⟨x, hx⟩ := hq (g t)
      exact ⟨x, hx, fun s hs => (h ⟨s, hs⟩).elim⟩
  choose l hl hl' using key
  exact ⟨⟨CommSq.LiftStruct.mk (TypeCat.ofHom l)
    (by ext s; exact (hl' (j s) s rfl).symm) (by ext t; exact hl t)⟩⟩

theorem types_hasLiftingProperty_of_isEmpty {S T U V : Type} (j : S ⟶ T) (q : U ⟶ V)
    [IsEmpty T] : HasLiftingProperty j q := by
  refine ⟨fun _ => ⟨⟨CommSq.LiftStruct.mk (TypeCat.ofHom fun t => isEmptyElim t) ?_ ?_⟩⟩⟩
  · ext s
    exact isEmptyElim (j s)
  · ext t
    exact isEmptyElim t

abbrev truncWeakEquivalences :
    CategoryWithWeakEquivalences Type :=
  ⟨fun S T _ => (Nonempty S ↔ Nonempty T)⟩

abbrev truncFibrations :
    CategoryWithFibrations Type :=
  ⟨fun S _ q => IsEmpty S ∨ Function.Surjective q⟩

abbrev truncCofibrations :
    CategoryWithCofibrations Type := ⟨MorphismProperty.monomorphisms Type⟩

section TruncatedSet

attribute [local instance] truncCofibrations truncFibrations truncWeakEquivalences

theorem trunc_weakEquivalences_iff {S T : Type} (h : S ⟶ T) :
    weakEquivalences Type h ↔ (Nonempty S ↔ Nonempty T) :=
  Iff.rfl

theorem trunc_fibrations_iff {S T : Type} (h : S ⟶ T) :
    fibrations Type h ↔ IsEmpty S ∨ Function.Surjective h :=
  Iff.rfl

theorem trunc_cofibrations_iff {S T : Type} (h : S ⟶ T) :
    cofibrations Type h ↔ Function.Injective h :=
  mono_iff_injective h

theorem trunc_surjective_of_trivialFibration {S T : Type} (q : S ⟶ T)
    (hq : trivialFibrations Type q) : Function.Surjective q := by
  intro t
  rcases hq with ⟨hS | hs, hw⟩
  · obtain ⟨s⟩ := ((trunc_weakEquivalences_iff q).1 hw).2 ⟨t⟩
    exact (hS.false s).elim
  · exact hs t

local instance trunc_twoOutOfThree :
    MorphismProperty.HasTwoOutOfThreeProperty (weakEquivalences Type) where
  comp_mem _ _ h₁ h₂ := Iff.trans h₁ h₂
  of_postcomp _ _ h₂ h₁₂ := Iff.trans h₁₂ (Iff.symm h₂)
  of_precomp _ _ h₁ h₁₂ := Iff.trans (Iff.symm h₁) h₁₂

local instance trunc_weakEquivalences_retracts : MorphismProperty.IsStableUnderRetracts
    (weakEquivalences Type) :=
  ⟨fun {_ _ _ _ _ _} ret hw => by
    refine ⟨?_, ?_⟩
    · rintro ⟨x⟩
      exact ⟨ret.r.right ((hw.1 ⟨ret.i.left x⟩).some)⟩
    · rintro ⟨y⟩
      exact ⟨ret.r.left ((hw.2 ⟨ret.i.right y⟩).some)⟩⟩

local instance trunc_fibrations_retracts :
    MorphismProperty.IsStableUnderRetracts (fibrations Type) :=
  ⟨fun {X Y X' Y' f g} ret hg => by
    rcases hg with hE | hS
    · exact Or.inl ⟨fun x => hE.false (ret.i.left x)⟩
    · refine Or.inr fun y => ?_
      obtain ⟨t, ht⟩ := hS (ret.i.right y)
      have hsq := ConcreteCategory.congr_hom ret.r.w t
      have hid := ConcreteCategory.congr_hom ret.retract_right y
      refine ⟨ret.r.left t, ?_⟩
      calc f (ret.r.left t) = ret.r.right (g t) := hsq
        _ = ret.r.right (ret.i.right y) := congrArg (fun z => ret.r.right z) ht
        _ = y := hid⟩

local instance trunc_cofibrations_retracts :
    MorphismProperty.IsStableUnderRetracts (cofibrations Type) :=
  inferInstanceAs
    (MorphismProperty.IsStableUnderRetracts (MorphismProperty.monomorphisms Type))

theorem trunc_cm4a {S T U V : Type} (j : S ⟶ T) (q : U ⟶ V)
    [Cofibration j] [WeakEquivalence j] [Fibration q] :
    HasLiftingProperty j q := by
  rcases (trunc_fibrations_iff q).1 (mem_fibrations q) with hU | hs
  · have hw := (trunc_weakEquivalences_iff j).1 (mem_weakEquivalences j)
    refine ⟨fun {f g} square => ?_⟩
    have : IsEmpty T := ⟨fun t => (hw.2 ⟨t⟩).elim fun s => hU.false (f s)⟩
    exact (types_hasLiftingProperty_of_isEmpty j q).sq_hasLift square
  · exact types_hasLiftingProperty j q
      ((trunc_cofibrations_iff j).1 (mem_cofibrations j)) hs

theorem trunc_cm4b {S T U V : Type} (j : S ⟶ T) (q : U ⟶ V)
    [Cofibration j] [Fibration q] [WeakEquivalence q] :
    HasLiftingProperty j q := by
  have hq : trivialFibrations Type q := ⟨mem_fibrations q, mem_weakEquivalences q⟩
  exact types_hasLiftingProperty j q
    ((trunc_cofibrations_iff j).1 (mem_cofibrations j))
    (trunc_surjective_of_trivialFibration q hq)

local instance trunc_cm5a :
    (trivialCofibrations Type).HasFactorization (fibrations Type) :=
  ⟨fun {S T} h => by
    refine ⟨⟨S ⊕ (S × T), TypeCat.ofHom Sum.inl,
      TypeCat.ofHom (Sum.elim (fun s => h s) (fun w => w.2)),
      by ext; rfl,
      ⟨(trunc_cofibrations_iff _).2 Sum.inl_injective, ?_⟩, ?_⟩⟩
    · exact ⟨fun ⟨s⟩ => ⟨Sum.inl s⟩,
        fun ⟨z⟩ => z.elim (fun s => ⟨s⟩) (fun w => ⟨w.1⟩)⟩
    · rcases isEmpty_or_nonempty S with hS | hS
      · exact Or.inl ⟨fun z => z.elim (fun s => hS.false s) (fun w => hS.false w.1)⟩
      · exact Or.inr fun t => ⟨Sum.inr (hS.some, t), rfl⟩⟩

local instance trunc_cm5b :
    (cofibrations Type).HasFactorization (trivialFibrations Type) :=
  ⟨fun {S T} h => by
    refine ⟨⟨S ⊕ T, TypeCat.ofHom Sum.inl, TypeCat.ofHom (Sum.elim (fun s => h s) id),
      by ext; rfl, (trunc_cofibrations_iff _).2 Sum.inl_injective, ⟨?_, ?_⟩⟩⟩
    · exact Or.inr fun t => ⟨Sum.inr t, rfl⟩
    · exact ⟨fun ⟨z⟩ => ⟨Sum.elim (fun s => h s) id z⟩, fun ⟨t⟩ => ⟨Sum.inr t⟩⟩⟩

abbrev truncModelCategory :
    ModelCategory Type where
  cm4a := trunc_cm4a
  cm4b := trunc_cm4b

end TruncatedSet

@[simps]
def vertexObj :
    Type ⥤ CosimplicialObject Type where
  obj S :=
    { obj k := S × Fin (k.len + 1)
      map θ := TypeCat.ofHom fun q => (q.1, θ.toOrderHom q.2) }
  map h :=
    { app k := TypeCat.ofHom fun q => (h q.1, q.2) }

@[simps]
def vertexπ :
    vertexObj ⟶ CosimplicialObject.const Type where
  app S :=
    { app k := TypeCat.ofHom Prod.fst }

theorem vertex_latching_injective (S : Type) (r : ℕ) :
    Function.Injective (SimplicialObject.matchingMap r (vertexObj.obj S).op).unop := by
  let V := vertexObj.obj S
  let K : SimplexCategoryᵒᵖ ⥤ Type := (∂Δ[r] : SSet.{0})
  let inc : ∀ {m : SimplexCategoryᵒᵖ} (_ : K.obj m), V.obj m.unop →
      unop (K.weightedLimObjObj V.op) :=
    fun s v => (K.weightedLimObjObjπ V.op s).unop v
  -- The latching map on the summand indexed by a simplex of the boundary.
  have latch_inc : ∀ {m : SimplexCategoryᵒᵖ} (s : K.obj m) (v : V.obj m.unop),
      (SimplicialObject.matchingMap r V.op).unop (inc s v) =
        V.map (SSet.stdSimplex.objEquiv s.1) v := by
    intro m s v
    have e := congrArg Quiver.Hom.unop
      ((K.isLimitWeightedLimCone V.op).fac (Z := op (V.obj ⦋r⦌))
        (fun _ t ↦ V.op.map (SSet.stdSimplex.objEquiv t.1).op)
        (fun _ _ _ _ ↦ (V.op.map_comp _ _).symm) s)
    exact ConcreteCategory.congr_hom e v
  have inc_map : ∀ {m m' : SimplexCategoryᵒᵖ} (s : K.obj m) (θ : m ⟶ m') (v : V.obj m'.unop),
      inc s (V.map θ.unop v) = inc (K.map θ s) v := by
    intro m m' s θ v
    have e := congrArg Quiver.Hom.unop (K.weightedLimObjObj_w V.op s θ)
    exact ConcreteCategory.congr_hom e v
  have inc_surj : ∀ c, ∃ (m : SimplexCategoryᵒᵖ) (s : K.obj m) (v : V.obj m.unop),
      inc s v = c := by
    intro c
    obtain ⟨j, v, rfl⟩ := Types.jointly_surjective _
      (isColimitCoconeLeftOpOfCone _ (K.isLimitWeightedLimCone V.op)) c
    exact ⟨_, (unop j).snd, v, rfl⟩
  -- Each element is already represented on a vertex of the boundary.
  have inc_vertex : ∀ {m : SimplexCategoryᵒᵖ} (s : K.obj m) (v : V.obj m.unop),
      inc s v = inc (K.map (SimplexCategory.const ⦋0⦌ m.unop v.2).op s) (v.1, 0) := by
    intro m s v
    exact inc_map s (SimplexCategory.const ⦋0⦌ m.unop v.2).op (v.1, 0)
  intro c d hcd
  obtain ⟨m, s, v, rfl⟩ := inc_surj c
  obtain ⟨m', s', v', rfl⟩ := inc_surj d
  rw [latch_inc, latch_inc] at hcd
  have hpair : ((v.1, (SSet.stdSimplex.objEquiv s.1).toOrderHom v.2) : S × Fin (r + 1)) =
      (v'.1, (SSet.stdSimplex.objEquiv s'.1).toOrderHom v'.2) := hcd
  have hfst : v.1 = v'.1 := congrArg Prod.fst hpair
  have hsnd := congrArg Prod.snd hpair
  rw [inc_vertex s v, inc_vertex s' v', hfst]
  congr 1
  apply Subtype.ext
  apply Equiv.injective SSet.stdSimplex.objEquiv
  change SimplexCategory.const ⦋0⦌ m.unop v.2 ≫ SSet.stdSimplex.objEquiv s.1 =
    SimplexCategory.const ⦋0⦌ m'.unop v'.2 ≫ SSet.stdSimplex.objEquiv s'.1
  ext k : 3
  exact hsnd

section LargeIndex

attribute [local instance] truncCofibrations truncFibrations
  truncWeakEquivalences truncModelCategory

theorem isCosimplicialFrame_vertex (S : Type) :
    IsCosimplicialFrame (vertexπ.app S) where
  weakEquivalence_app _ :=
    (weakEquivalence_iff _).2 ⟨fun ⟨q⟩ => ⟨q.1⟩, fun ⟨x⟩ => ⟨(x, 0)⟩⟩
  isIso_app_zero := by
    refine (isIso_iff_bijective _).2 ⟨?_, ?_⟩
    · exact fun _ _ e => Prod.ext e (Subsingleton.elim (α := Fin 1) _ _)
    · exact fun x => ⟨(x, 0), rfl⟩
  cofibration_latchingMap _ k :=
    (trunc_cofibrations_iff _).2 (vertex_latching_injective S k)

def identityFrame :
    DiagramCosimplicialFrame (𝟭 Type) where
  obj := vertexObj
  π := vertexπ
  isCosimplicialFrame S := isCosimplicialFrame_vertex S

theorem card_identityFrame_frame_bool_one : Nat.card
    ((identityFrame.frame Bool).obj.obj ⦋1⦌) = 4 := by
  change Nat.card (Bool × Fin 2) = 4
  simp [Nat.card_eq_fintype_card]

theorem not_small_index : ¬ Small.{0} Type := not_small_type.{0, 0}

theorem not_essentiallySmall_index :
    ¬ EssentiallySmall.{0} Type := by
  intro hsmall
  have hskel : Small.{0} (Skeleton Type) := ((essentiallySmall_iff Type).1 hsmall).1
  -- Cardinality maps the skeleton onto the class of all cardinals.
  have onto : Function.Surjective
      (fun s : Skeleton Type => (Cardinal.mk ((fromSkeleton Type).obj s) : Cardinal.{0})) := by
    intro κ
    have e := Cardinal.mk_congr (fromSkeletonToSkeletonIso κ.out).toEquiv
    exact ⟨toSkeleton κ.out, e.trans (Cardinal.mk_out κ)⟩
  exact not_small_cardinal.{0, 0} (small_of_surjective onto)

theorem widening : Nonempty (DiagramCosimplicialFrame (𝟭 Type)) ∧
    ¬ EssentiallySmall.{0} Type ∧ ¬ Small.{0} Type :=
  ⟨⟨identityFrame⟩, not_essentiallySmall_index, not_small_index⟩

def pairFrame : DiagramCosimplicialFrame
    (parallelPair (TypeCat.ofHom (id : Bool → Bool))
      (TypeCat.ofHom not)) where
  obj :=
    parallelPair (TypeCat.ofHom (id : Bool → Bool))
      (TypeCat.ofHom not) ⋙ vertexObj
  π := Functor.whiskerLeft _ vertexπ
  isCosimplicialFrame := fun _ => isCosimplicialFrame_vertex _

theorem essentiallySmall_pair_index : EssentiallySmall.{0} WalkingParallelPair := by
  infer_instance

end LargeIndex

end CosimplicialFrameLargeIndex
