/-
Gluing disoriented surfaces, in the two parts of the library.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.Amalgamation
import Canon.Bridge.Proofs.ClarkMorrisonWalker.Surface
import Canon.ClarkMorrisonWalker.Composition
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Composition

/-!
# Gluing in both forms

Gluing two surfaces by joining their seams and regions along the middle smoothing gives, in the
other form, the stack of the two surfaces.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.toOther_comp`: the glued surface is the stack.
-/

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker

attribute [local instance] DisorientedSmoothing.circleFintype DisorientedSmoothing.sourceFintype
  DisorientedSmoothing.sinkFintype

open Sum
open Canon.BarNatan (ComponentData)

namespace DisorientedSurface

open DisorientedSurface

variable {S T U : DisorientedSmoothing} (f : DisorientedSurface S T) (g : DisorientedSurface T U)

/-- The regions of a surface as a finite type. -/
local instance {X Y : DisorientedSmoothing} (h : DisorientedSurface X Y) : Fintype h.Region :=
  Fintype.ofFinite _

/-- The seams of a surface as a finite type. -/
local instance {X Y : DisorientedSmoothing} (h : DisorientedSurface X Y) : Fintype h.Seam :=
  Fintype.ofFinite _

/-- The glued regions as a finite type. -/
local instance : Fintype (Quot (f.RegionJoined g)) := Fintype.ofFinite _

/-- The glued region of an atom of the stack. -/
def atomClass : f.toOther.StackAtom g.toOther → Quot (f.RegionJoined g)
  | inl c => Quot.mk _ (inl (f.regionOf (inl c)))
  | inr (inl c) => Quot.mk _ (inl (f.regionOf (inr (inl c))))
  | inr (inr (inl c)) => Quot.mk _ (inr (g.regionOf (inr (inl c))))
  | inr (inr (inr (z, b))) => f.sideRegion g b z

/-- The seams of the stack as a finite type. -/
local instance : Fintype (f.toOther.StackedSeam g.toOther) := Fintype.ofFinite _

/-- The regions of both surfaces as pieces of the stack. -/
def gluePiece : f.Region ⊕ g.Region → ComponentData (f.toOther.StackAtom g.toOther) :=
  Sum.elim
    (fun r => (f.otherRegion r).map
      (Canon.ClarkMorrisonWalker.DisorientedSurface.lowerAtom f.toOther g.toOther))
    fun r => (g.otherRegion r).map
      (Canon.ClarkMorrisonWalker.DisorientedSurface.upperAtom f.toOther g.toOther)

theorem map_gluePiece : Finset.univ.val.map (gluePiece f g) =
    Canon.ClarkMorrisonWalker.DisorientedSurface.stackPieces f.toOther g.toOther := by
  rw [Canon.ClarkMorrisonWalker.DisorientedSurface.stackPieces, Multiset.map_map, Multiset.map_map,
    ← Finset.univ_disjSum_univ, Finset.val_disjSum, Multiset.disjSum, Multiset.map_add,
    Multiset.map_map, Multiset.map_map]
  exact congrArg₂ (· + ·) (Multiset.map_congr (by congr) fun _ _ => rfl)
    (Multiset.map_congr (by congr) fun _ _ => rfl)

/-- A piece lies in the glued region of each of its atoms. -/
theorem atomClass_eq_of_mem {i : f.Region ⊕ g.Region} {a : f.toOther.StackAtom g.toOther}
    (h : a ∈ (gluePiece f g i).boundary) : atomClass f g a = Quot.mk _ i := by
  rcases i with r | r <;> obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h
  · obtain rfl := f.mem_otherRegion.1 hp
    rcases p with c | c | ⟨z, b⟩ <;> rfl
  · obtain rfl := g.mem_otherRegion.1 hp
    rcases p with c | c | ⟨z, b⟩
    · exact Quot.sound (.inl ⟨c, rfl, rfl⟩)
    · rfl
    · rfl

/-- Every atom lies on a piece. -/
theorem exists_mem_gluePiece (a : f.toOther.StackAtom g.toOther) :
    ∃ i, a ∈ (gluePiece f g i).boundary := by
  have hl : ∀ p, Canon.ClarkMorrisonWalker.DisorientedSurface.lowerAtom f.toOther g.toOther p ∈
      (gluePiece f g (inl (f.regionOf p))).boundary := fun p =>
    Finset.mem_image_of_mem _ (f.mem_otherRegion.2 rfl)
  have hu : ∀ p, Canon.ClarkMorrisonWalker.DisorientedSurface.upperAtom f.toOther g.toOther p ∈
      (gluePiece f g (inr (g.regionOf p))).boundary := fun p =>
    Finset.mem_image_of_mem _ (g.mem_otherRegion.2 rfl)
  rcases a with c | c | c | ⟨z, b⟩
  · exact ⟨_, hl (inl c)⟩
  · exact ⟨_, hl (inr (inl c))⟩
  · exact ⟨_, hu (inr (inl c))⟩
  · induction z using Quot.ind with
    | mk z =>
      rcases z with z | z
      · exact ⟨_, hl (inr (inr (z, b)))⟩
      · exact ⟨_, hu (inr (inr (z, b)))⟩

/-- Joined regions share an atom. -/
theorem meets_gluePiece {i j : f.Region ⊕ g.Region}
    (h : f.RegionJoined g i j) :
    ComponentData.Meets (gluePiece f g i) (gluePiece f g j) := by
  rw [Canon.BarNatan.ComponentData.meets_iff]
  rcases h with ⟨c, rfl, rfl⟩ | ⟨m, b, rfl, rfl⟩
  · exact ⟨inr (inl c), Finset.mem_image.2 ⟨inr (inl c), f.mem_otherRegion.2 rfl, rfl⟩,
      Finset.mem_image.2 ⟨inl c, g.mem_otherRegion.2 rfl, rfl⟩⟩
  · exact ⟨_, Finset.mem_image_of_mem _ (f.mem_otherRegion.2 rfl),
      Finset.mem_image.2 ⟨_, g.mem_otherRegion.2 rfl,
        congrArg (fun z => inr (inr (inr (z, b)))) (Quot.sound ⟨m, rfl, rfl⟩).symm⟩⟩

/-- The stack has one component for each glued region. -/
theorem amalgamate_stackPieces :
    Canon.BarNatan.amalgamate
        (Canon.ClarkMorrisonWalker.DisorientedSurface.stackPieces f.toOther g.toOther) =
      (Finset.univ : Finset (Quot (f.RegionJoined g))).val.map fun c =>
        ∑ i ∈ Finset.univ.filter (fun i => Quot.mk _ i = c), gluePiece f g i := by
  rw [← map_gluePiece]
  refine Canon.BarNatan.amalgamate_map_univ (f.RegionJoined g)
    (gluePiece f g) (fun i j h => meets_gluePiece f g h) fun i j h => ?_
  obtain ⟨a, hi, hj⟩ := Canon.BarNatan.ComponentData.meets_iff.1 h
  exact (atomClass_eq_of_mem f g hi).symm.trans (atomClass_eq_of_mem f g hj)

theorem sum_degree {A κ : Type*} [DecidableEq A] (s : Finset κ) (p : κ → ComponentData A) :
    (∑ i ∈ s, p i).degree = ∑ i ∈ s, (p i).degree := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; rfl

theorem sum_dots {A κ : Type*} [DecidableEq A] (s : Finset κ) (p : κ → ComponentData A) :
    (∑ i ∈ s, p i).dots = ∑ i ∈ s, (p i).dots := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; rfl

theorem fiberSum_eq_sum {α β M : Type*} [AddCommMonoid M] [Fintype α] (e : α → M) (φ : α → β)
    (c : β) : fiberSum e φ c = ∑ a ∈ Finset.univ.filter (fun a => φ a = c), e a := by
  rw [fiberSum, finsum_eq_sum_of_fintype, Finset.sum_filter]

/-- The sides of marks on the regions of a class, counted side by side. -/
theorem sum_card_markSides {X Y : DisorientedSmoothing} (h : DisorientedSurface X Y) {κ : Type*}
    (φ : h.Region → κ) [Fintype h.Region] [Fintype h.Seam] (c : κ) :
    ∑ r ∈ Finset.univ.filter (fun r => φ r = c), ((h.markSides r).card : ℤ) =
      (∑ x : X.Mark × Bool, if φ (h.regionOf (sidePiece h.seamOf (inl x.1) x.2)) = c then 1 else 0)
          +
        ∑ x : Y.Mark × Bool, if φ (h.regionOf (sidePiece h.seamOf (inr x.1) x.2)) = c then 1 else
          0 := by
  have key : ∑ r ∈ Finset.univ.filter (fun r => φ r = c), ((h.markSides r).card : ℤ) =
      ∑ x : (X.Mark ⊕ Y.Mark) × Bool,
        if φ (h.regionOf (sidePiece h.seamOf x.1 x.2)) = c then 1 else 0 := by
    simp only [DisorientedSurface.markSides, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
        Nat.cast_one,
      Nat.cast_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp
  rw [key, ← Equiv.sum_comp (Equiv.sumProdDistrib X.Mark Y.Mark Bool).symm, Fintype.sum_sum_type]
  rfl

/-- A count over all sides of marks is twice the count over the sides of sources when the two ends
of each interval count alike. -/
theorem sum_mark_eq_two_mul (X : DisorientedSmoothing) (F : X.Mark × Bool → ℤ)
    (hF : ∀ x : X.Source × Bool, F (inr (X.interval x).1, (X.interval x).2) = F (inl x.1, x.2)) :
    ∑ x : X.Mark × Bool, F x = 2 * ∑ x : X.Source × Bool, F (inl x.1, x.2) := by
  rw [← Equiv.sum_comp (Equiv.sumProdDistrib X.Source X.Sink Bool).symm, Fintype.sum_sum_type,
    two_mul]
  refine congrArg₂ (· + ·) rfl ?_
  rw [← Equiv.sum_comp X.interval]
  exact Finset.sum_congr rfl fun x _ => hF x

/-- The glued data, as a surface in the other form, have the degree of the sum of the pieces. -/
theorem degree_otherRegion_comp (c : Quot (f.RegionJoined g)) :
    ((f.comp g).otherRegion c).degree =
      ∑ i ∈ Finset.univ.filter (fun i => Quot.mk _ i = c), (gluePiece f g i).degree := by
  set mk : f.Region ⊕ g.Region → _ := Quot.mk (f.RegionJoined g)
  have hT : ∀ m b, mk (inl (f.regionOf (sidePiece f.seamOf (inr m) b))) =
      mk (inr (g.regionOf (sidePiece g.seamOf (inl m) b))) := fun m b =>
    Quot.sound (.inr ⟨m, b, rfl, rfl⟩)
  have hmid := sum_mark_eq_two_mul T
    (fun x => if mk (inl (f.regionOf (sidePiece f.seamOf (inr x.1) x.2))) = c then 1 else 0)
    fun x => by
      refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
      rw [f.regionOf_step _ _ (.inr ⟨x, rfl, rfl⟩)]
  have hY : (((f.comp g).markSides c).card : ℤ) =
      (∑ x : S.Mark × Bool,
        if mk (inl (f.regionOf (sidePiece f.seamOf (inl x.1) x.2))) = c then 1 else 0) +
      ∑ x : U.Mark × Bool,
        if mk (inr (g.regionOf (sidePiece g.seamOf (inr x.1) x.2))) = c then 1 else 0 := by
    simp only [DisorientedSurface.markSides, Finset.card_filter, Nat.cast_sum]
    rw [← Equiv.sum_comp (Equiv.sumProdDistrib S.Mark U.Mark Bool).symm, Fintype.sum_sum_type]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => ite_congr rfl (fun _ => rfl) fun _ =>
        rfl)
      (Finset.sum_congr rfl fun _ _ => ite_congr rfl (fun _ => rfl) fun _ => rfl)
  have hsplit : ∀ h : f.Region ⊕ g.Region → ℤ,
      ∑ i ∈ Finset.univ.filter (fun i => mk i = c), h i =
        (∑ r ∈ Finset.univ.filter (fun r => mk (inl r) = c), h (inl r)) +
        ∑ r ∈ Finset.univ.filter (fun r => mk (inr r) = c), h (inr r) := fun h => by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Fintype.sum_sum_type]
  have hdeg : ∑ i ∈ Finset.univ.filter (fun i => mk i = c), (gluePiece f g i).degree =
      4 * fiberSum (Sum.elim f.euler g.euler) mk c -
        (∑ r ∈ Finset.univ.filter (fun r => mk (inl r) = c),
            ((f.markSides r).card : ℤ) +
          ∑ r ∈ Finset.univ.filter (fun r => mk (inr r) = c),
            ((g.markSides r).card : ℤ)) := by
    rw [fiberSum_eq_sum, hsplit, hsplit, mul_add, Finset.mul_sum, Finset.mul_sum, ←
        sub_add_sub_comm,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    rfl
  rw [hdeg, sum_card_markSides f (fun r => mk (inl r)) c,
    sum_card_markSides g (fun r => mk (inr r)) c]
  show 4 * (fiberSum _ _ c - fiberSum _ _ c) - _ = _
  rw [hY, fiberSum_eq_sum (fun _ => (1 : ℤ)) _ c, Finset.sum_filter]
  simp only [← hT]
  have hmid' : ∑ a : T.Source × Bool,
      (if f.middleRegion g a = c then (1 : ℤ) else 0) =
      ∑ x : T.Source × Bool,
        if mk (inl (f.regionOf (sidePiece f.seamOf (inr (inl x.1)) x.2))) = c then 1 else 0 := rfl
  rw [hmid', hmid]
  ring

/-- A glued region is the sum of its pieces, the middle circles forgotten. -/
theorem otherRegion_comp (c : Quot (f.RegionJoined g)) :
    (f.comp g).otherRegion c =
      (∑ i ∈ Finset.univ.filter (fun i => Quot.mk _ i = c), gluePiece f g i).comap
        (Canon.ClarkMorrisonWalker.DisorientedSurface.outerAtom f.toOther g.toOther) := by
  refine ComponentData.ext ?_ ((degree_otherRegion_comp f g c).trans (sum_degree _ _).symm) ?_
  · refine Finset.ext fun p => ?_
    refine (DisorientedSurface.mem_otherRegion _).trans ?_
    refine Iff.trans ?_ (Canon.BarNatan.ComponentData.mem_comap_boundary _).symm
    rw [Finset.sum_eq_multiset_sum, Canon.BarNatan.ComponentData.mem_boundary_sum]
    constructor
    · rintro rfl
      obtain ⟨i, hi⟩ := exists_mem_gluePiece f g
        (Canon.ClarkMorrisonWalker.DisorientedSurface.outerAtom f.toOther g.toOther p)
      refine ⟨_, Multiset.mem_map_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩), hi⟩
      rw [← atomClass_eq_of_mem f g hi]
      rcases p with p | p | ⟨z, b⟩ <;> rfl
    · rintro ⟨q, hq, hp⟩
      obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hq
      rw [← (Finset.mem_filter.1 hi).2, ← atomClass_eq_of_mem f g hp]
      rcases p with p | p | ⟨z, b⟩ <;> rfl
  · refine (fiberSum_eq_sum (Sum.elim f.dots g.dots) _ c).trans
      (Eq.trans ?_ ((sum_dots _ _).symm.trans
        (Canon.BarNatan.ComponentData.comap_dots _ _).symm))
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases i with r | r <;> rfl

/-- The glued data have the regions of the stack. -/
theorem map_otherRegion_comp :
    (Finset.univ : Finset (Quot (f.RegionJoined g))).val.map
        (f.comp g).otherRegion =
      (f.toOther.stack g.toOther).regions := by
  show _ = (Canon.BarNatan.amalgamate _).map _
  rw [amalgamate_stackPieces]
  refine Eq.trans ?_ (Multiset.map_map _ _ _).symm
  refine Multiset.map_congr rfl fun c _ => (otherRegion_comp f g c).trans ?_
  exact congrArg (fun F => @ComponentData.comap _ _ _ F _ _) (Subsingleton.elim _ _)

/-- The glued surface is the stack in the other form. -/
theorem toOther_comp : (f.comp g).toOther.IsHomeomorphic (f.toOther.stack g.toOther) := by
  refine ⟨Equiv.refl _, fun m => ?_, ?_⟩
  · rcases m with m | m <;> rfl
  have hren : Canon.ClarkMorrisonWalker.DisorientedSurface.renameSeams (S := S.toOther)
      (T := U.toOther) (Equiv.refl (f.comp g).Seam) = id := by
    funext p
    rcases p with p | p | p <;> rfl
  erw [hren, Multiset.map_congr rfl fun p _ => ComponentData.map_id p, Multiset.map_id']
  exact (regions_toOther _).trans ((Multiset.map_congr (by congr) fun _ _ => rfl).trans
    (map_otherRegion_comp f g))

end DisorientedSurface

end ClarkMorrisonWalker

end
