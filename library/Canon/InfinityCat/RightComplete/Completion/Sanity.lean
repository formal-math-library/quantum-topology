import Canon.InfinityCat.FullSubcomplex.Sanity
import Canon.InfinityCat.RightComplete.Completion
import Canon.InfinityCat.TStructure.Sanity
import Canon.Lemmas.InfinityCat.RightComplete.CompletionFunctor
import Canon.Lemmas.InfinityCat.RightComplete.DerivedBounded
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence
import Canon.Lemmas.FurtherNotions.StableExample.RightCompletion
import Canon.Lemmas.FurtherNotions.StableExample.TruncationEdges
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# Tests for the right completion

For every t-structure the covers have a universal property and exist in every degree, the towers of
the right completion are read on maps, and the right completion inherits the t-structure.  The
functor to it that sends an object to the tower of its covers exists and is unique; it is exact,
t-exact and an equivalence of the connective parts.  In the derived infinity-category of an abelian
category covers and towers are read on homology.  When only the zero objects are connective, the
completion has only towers of zero objects.

Outside stable infinity-categories the completion is empty when no object is connective.  In abelian
groups `0 → ℤ` is a truncation edge for the zero groups, and there is none when `ℤ` is the only
coconnective object; the identity of `ℤ` is one at `1`.
-/

namespace InfinityCat

namespace RightCompletionSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed SSet Simplicial
  Opposite

universe w v u

/-! ### t-structures -/

section Stable

variable {C : SSet.{u}} {P Q : Set (C _⦋0⦌)} (h : IsTStructure C P Q)
include h

/-- For a t-structure an edge `x → y` exhibits `x` as the cover `τ_{≥ -k} y` exactly when `x` has
degree at least `-k` and every map to `y` from an object of degree at least `-k` factors uniquely
through it. -/
theorem isTruncationEdge_iff_bijective (k : ℤ) {x y : C _⦋0⦌} (e : Edge x y) :
    IsTruncationEdge C P Q k (yonedaEquiv.symm e.edge) ↔
      x ∈ connectiveFrom C P (-k) ∧ ∀ w ∈ connectiveFrom C P (-k),
        Function.Bijective fun g : hoObj w ⟶ hoObj x =>
          g ≫ (Truncated.HomotopyCategory.homMk e.toTruncated : hoObj x ⟶ hoObj y) :=
  InfinityCat.isTruncationEdge_iff_bijective h k e

/-- For a t-structure every object has a cover in every degree. -/
theorem exists_isTruncationEdge (k : ℤ) (y : C _⦋0⦌) :
    ∃ (x : C _⦋0⦌) (e : Edge x y), IsTruncationEdge C P Q k (yonedaEquiv.symm e.edge) :=
  InfinityCat.exists_isTruncationEdge h k y

/-- The cover `τ_{≥ -k} y` of an object `y` of degree at most `m` has degree at most `m`. -/
theorem mem_coconnectiveUpTo_of_isTruncationEdge {k m : ℤ} {x y : C _⦋0⦌} {e : Edge x y}
    (he : IsTruncationEdge C P Q k (yonedaEquiv.symm e.edge))
    (hy : y ∈ coconnectiveUpTo C Q m) : x ∈ coconnectiveUpTo C Q m :=
  IsTruncationEdge.mem_coconnectiveUpTo h he hy

/-- For a t-structure a tower lies in the right completion exactly when its `k`-th term has degree
at least `-k` and every map from an object of degree at least `-k` to a later term factors uniquely
through it. -/
theorem mem_rightCompletion_iff (T : nerve (ULift.{u} ℤ) ⟶ C) :
    diagramVertex T ∈ (rightCompletion C P Q).obj (op ⦋0⦌) ↔
      ∀ (k l : (nerve (ULift.{u} ℤ)) _⦋0⦌) (e : Edge k l),
        T.app _ k ∈ connectiveFrom C P (-(nerveEquiv k).down) ∧
          ∀ w ∈ connectiveFrom C P (-(nerveEquiv k).down),
            Function.Bijective fun g : hoObj w ⟶ hoObj (T.app _ k) =>
              g ≫ (Truncated.HomotopyCategory.homMk (e.map T).toTruncated :
                hoObj (T.app _ k) ⟶ hoObj (T.app _ l)) := by
  refine (FullSubcomplexSanity.vertex_mem_iff _).trans ⟨fun H k l e => ?_, fun H k l hkl => ?_⟩
  · obtain ⟨k, rfl⟩ := nerveEquiv.symm.surjective k
    obtain ⟨l, rfl⟩ := nerveEquiv.symm.surjective l
    obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
    have := H k.down l.down (show k ≤ l from leOfHom f)
    rw [homOfVertex_diagramVertex_eq, orderEdge_comp] at this
    exact (InfinityCat.isTruncationEdge_iff_bijective h k.down ((nerve.edgeMk f).map T)).1 this
  · have := H _ _ (nerve.edgeMk (homOfLE (show ULift.up.{u} k ≤ ULift.up l from hkl)))
    rw [homOfVertex_diagramVertex_eq, orderEdge_comp]
    exact (InfinityCat.isTruncationEdge_iff_bijective h k ((nerve.edgeMk (homOfLE _)).map T)).2 this

/-- The right completion of a stable infinity-category with a t-structure is stable, and its towers
of connective and of coconnective objects are a t-structure on it. -/
theorem isTStructure_rightCompletion : IsTStructure (rightCompletion C P Q : SSet.{u})
    {G | ∀ k, (SSet.evalAt C k).app _ G.1 ∈ P} {G | ∀ k, (SSet.evalAt C k).app _ G.1 ∈ Q} :=
  InfinityCat.isTStructure_rightCompletion h

/-- For every t-structure there is a functor to the right completion that sends each object to the
tower of its covers. -/
theorem exists_isCoverFunctor :
    ∃ F : C ⟶ (rightCompletion C P Q : SSet.{u}), IsCoverFunctor P Q F :=
  InfinityCat.exists_isCoverFunctor h

omit h in
/-- The terms of the tower of an object are its covers. -/
theorem exists_isTruncationEdge_app {F : C ⟶ (rightCompletion C P Q : SSet.{u})}
    (hF : IsCoverFunctor P Q F) (x : C _⦋0⦌) (k : ℤ) :
    ∃ e : Edge ((homOfVertex (F.app _ x).1).app _ (nerveEquiv.symm (ULift.up k))) x,
      IsTruncationEdge C P Q k (yonedaEquiv.symm e.edge) := by
  obtain ⟨e, he⟩ := hF.exists_edge x (nerveEquiv.symm (ULift.up k))
  exact ⟨e.ofEq (evalAt_app_eq_homOfVertex_app _ _) rfl, he⟩

/-- Any two functors that send each object to the tower of its covers are naturally equivalent. -/
theorem areNaturallyEquivalent_of_isCoverFunctor {F G : C ⟶ (rightCompletion C P Q : SSet.{u})}
    (hF : IsCoverFunctor P Q F) (hG : IsCoverFunctor P Q G) : AreNaturallyEquivalent F G :=
  hF.areNaturallyEquivalent_of_isCoverFunctor h hG

/-- The functor to the right completion is exact. -/
theorem isRightExact_of_isCoverFunctor {F : C ⟶ (rightCompletion C P Q : SSet.{u})}
    (hF : IsCoverFunctor P Q F) : SSet.IsRightExact F :=
  hF.isRightExact h

/-- The functor to the right completion sends connective objects to towers of connective objects,
and coconnective objects to towers of coconnective objects. -/
theorem isTExact_of_isCoverFunctor {F : C ⟶ (rightCompletion C P Q : SSet.{u})}
    (hF : IsCoverFunctor P Q F) : IsTExact F P Q {G | ∀ k, (SSet.evalAt C k).app _ G.1 ∈ P}
      {G | ∀ k, (SSet.evalAt C k).app _ G.1 ∈ Q} :=
  hF.isTExact h

/-- The functor to the right completion is an equivalence from the connective objects to the towers
of connective objects. -/
theorem isEquivalenceBetween_of_isCoverFunctor {F : C ⟶ (rightCompletion C P Q : SSet.{u})}
    (hF : IsCoverFunctor P Q F) :
    IsEquivalenceBetween F P {G | ∀ k, (SSet.evalAt C k).app _ G.1 ∈ P} :=
  hF.isEquivalenceBetween h

/-- A functor with only one value does not send each object to the tower of its covers, when some
connective object is not zero. -/
theorem not_isCoverFunctor_const {x : C _⦋0⦌} (hx : x ∈ P) (hx' : ¬ IsZeroVertex C x)
    (G : (rightCompletion C P Q : SSet.{u}) _⦋0⦌) : ¬ IsCoverFunctor P Q (const G) := fun hF => by
  have := h.isStableCategory.quasicategory
  obtain ⟨z, hz⟩ := h.isStableCategory.exists_zero
  have key {y : C _⦋0⦌} (hy : y ∈ P) : Nonempty (hoObj ((homOfVertex G.1).app _
      (nerveEquiv.symm (ULift.up 0))) ≅ hoObj y) := by
    obtain ⟨e, he⟩ := exists_isTruncationEdge_app hF y 0
    exact IsTruncationEdge.nonempty_iso h (e := e.ofEq (congrArg
      (fun G : (rightCompletion C P Q : SSet.{u}) _⦋0⦌ => (homOfVertex G.1).app (op ⦋0⦌) _)
        (const_app_zero G y)) rfl) he
          (isTruncationEdge_id h ((mem_connectiveFrom_zero_iff h.connective_of_iso neg_zero).2 hy))
  exact hx' (isZeroVertex_of_iso ((key (h.zero_mem hz)).some.symm ≪≫ (key hx).some) hz)

end Stable

/-! ### The derived category -/

section Derived

open Limits FurtherTheory.DerivedInfinityCategory

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- In the derived infinity-category a map of complexes is the cover of its target in degrees at
least `-k` exactly when its source has no homology below `-k` and it is an isomorphism on homology
from `-k` on. -/
theorem isTruncationEdge_derived_iff {M N : (IsFibrantComplex A).FullSubcategory} (f : M ⟶ N)
    (k : ℤ) :
    IsTruncationEdge (derivedInfinityCategory A) (derivedGE A 0) (derivedLE A 0) k
        (yonedaEquiv.symm ((derivedOfFibrant A).app (op ⦋1⦌) (ComposableArrows.mk₁ f))) ↔
      (∀ i < -k, IsZero (M.obj.homology i)) ∧
        ∀ i, -k ≤ i → IsIso (HomologicalComplex.homologyMap f.hom i) :=
  FurtherNotions.StableExample.isTruncationEdge_derivedOfFibrant_iff f k

/-- A sequence of complexes `M k → M l` is a tower in the right completion of the derived
infinity-category exactly when `M k` has no homology below `-k` and `M k → M l` is an isomorphism on
homology from `-k` on. -/
theorem mem_rightCompletion_derived_iff
    (M : nerve (ULift.{max u v} ℤ) ⟶ nerve (IsFibrantComplex A).FullSubcategory) :
    diagramVertex (M ≫ derivedOfFibrant A) ∈
        (rightCompletion (derivedInfinityCategory A) (derivedGE A 0) (derivedLE A 0)).obj (op ⦋0⦌) ↔
      ∀ (k l : (nerve (ULift.{max u v} ℤ)) _⦋0⦌) (e : Edge k l),
        (∀ i < -(nerveEquiv k).down, IsZero ((nerveEquiv (M.app _ k)).obj.homology i)) ∧
          ∀ i, -(nerveEquiv k).down ≤ i →
            IsIso (HomologicalComplex.homologyMap (nerve.homEquiv (e.map M)).hom i) := by
  have key {k l : ULift.{max u v} ℤ} (f : k ⟶ l) :
      IsTruncationEdge (derivedInfinityCategory A) (derivedGE A 0) (derivedLE A 0) k.down
          (yonedaEquiv.symm ((M ≫ derivedOfFibrant A).app _ (ComposableArrows.mk₁ f))) ↔ _ :=
    (congrArg (fun z => IsTruncationEdge _ _ _ k.down
      (yonedaEquiv.symm ((derivedOfFibrant A).app (op ⦋1⦌) z)))
        ((nerve.mk₁_homEquiv_apply ((nerve.edgeMk f).map M)).trans
          (ComposableArrows.mk₁_hom _)).symm).to_iff.trans (isTruncationEdge_derived_iff _ _)
  refine (FullSubcomplexSanity.vertex_mem_iff _).trans ⟨fun H k l e => ?_, fun H k l hkl => ?_⟩
  · obtain ⟨k, rfl⟩ := nerveEquiv.symm.surjective k
    obtain ⟨l, rfl⟩ := nerveEquiv.symm.surjective l
    obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
    have := H k.down l.down (show k ≤ l from leOfHom f)
    rw [homOfVertex_diagramVertex_eq, orderEdge_comp] at this
    exact (key f).1 this
  · rw [homOfVertex_diagramVertex_eq, orderEdge_comp]
    exact (key _).2 (H _ _ (nerve.edgeMk (homOfLE
      (show ULift.up.{max u v} k ≤ ULift.up l from hkl))))

/-- In the derived infinity-category the `k`-th term of the tower of `x` has the homology of `x` in
degrees at least `-k`, and none below. -/
theorem homology_of_isCoverFunctor [IsGrothendieckAbelian.{w} A] {F : derivedInfinityCategory A ⟶
      (rightCompletion (derivedInfinityCategory A) (derivedGE A 0) (derivedLE A 0) : SSet)}
    (hF : IsCoverFunctor _ _ F) {x y : (derivedInfinityCategory A) _⦋0⦌} {k : ℤ}
    (hy : (homOfVertex (F.app _ x).1).app (op ⦋0⦌) (nerveEquiv.symm (ULift.up k)) = y) (i : ℤ) :
    (i < -k → IsZero ((derivedUnderlying A y).homology i)) ∧
      (-k ≤ i → Nonempty ((derivedUnderlying A y).homology i ≅
        (derivedUnderlying A x).homology i)) := by
  subst hy
  obtain ⟨e, he⟩ := exists_isTruncationEdge_app hF x k
  refine ⟨fun hi => ?_, he.nonempty_homology_iso⟩
  have h := ((isTruncationEdge_iff_bijective (TStructureSanity.isTStructure_derived.{w} A) k
    e).1 he).1
  rw [TStructureSanity.connectiveFrom_derived] at h
  exact h i hi

end Derived

/-! ### The trivial t-structure -/

section Trivial

variable {C : SSet.{u}} (hC : IsStableCategory C)
include hC

/-- When only the zero objects are connective, they are the only objects of degree at least `n`. -/
theorem connectiveFrom_zeros (n : ℤ) :
    connectiveFrom C {v | IsZeroVertex C v} n = {v | IsZeroVertex C v} := by
  have := hC.quasicategory
  let := hoPreadditive hC
  let := suspensionHasShift hC
  have := hasZeroObject_hoFunctor hC.exists_zero
  have := additive_shiftFunctor_hoFunctor hC
  have hz : ∀ {y : C _⦋0⦌}, IsZeroVertex C y →
      Limits.IsZero ((hoObj y : hoFunctor.obj C)⟦n⟧) :=
    fun hy => (shiftFunctor (hoFunctor.obj C) n).map_isZero (isZero_hoObj hy)
  refine Set.ext fun x => ⟨fun ⟨y, hy, hs⟩ => ?_, fun hx => ⟨x, hx, ?_⟩⟩
  · obtain ⟨e⟩ := (isShift_iff (suspensionShiftIso hC) hC n y x).1 hs
    exact isZeroVertex_of_iso ((isZero_hoObj hy).iso ((hz hy).of_iso e.symm)) hy
  · exact (isShift_iff (suspensionShiftIso hC) hC n x x).2 ⟨(hz hx).iso (isZero_hoObj hx)⟩

/-- When only the zero objects are connective, the right completion consists of the towers of zero
objects. -/
theorem mem_rightCompletion_zeros_iff (T : nerve (ULift.{u} ℤ) ⟶ C) :
    diagramVertex T ∈ (rightCompletion C {v | IsZeroVertex C v} Set.univ).obj (op ⦋0⦌) ↔
      ∀ k, IsZeroVertex C (T.app _ k) := by
  have := hC.quasicategory
  rw [mem_rightCompletion_iff (TStructureSanity.isTStructure_zeros hC)]
  simp only [connectiveFrom_zeros hC]
  refine ⟨fun H k => (H k k (Edge.id k)).1, fun H k l e => ⟨H k, fun w hw => ?_⟩⟩
  have hw := isZero_hoObj hw
  exact ⟨fun _ _ _ => hw.eq_of_src _ _, fun _ => ⟨hw.to_ _, hw.eq_of_src _ _⟩⟩

end Trivial

/-! ### Simplicial sets without a t-structure -/

open SSet.ChaoticNerve

variable {C : SSet.{u}}

/-- With no connective objects there is no truncation edge. -/
theorem not_isTruncationEdge_empty (Q : Set (C _⦋0⦌)) (k : ℤ) (e : Δ[1] ⟶ C) :
    ¬ IsTruncationEdge C ∅ Q k e := fun ⟨_, _, _, ⟨_, hy, _⟩, _⟩ => hy

/-- With no connective objects the right completion has no object. -/
theorem isEmpty_rightCompletion (Q : Set (C _⦋0⦌)) :
    IsEmpty ((rightCompletion C ∅ Q : SSet.{u}) _⦋0⦌) :=
  ⟨fun G => not_isTruncationEdge_empty Q 0 _
    ((FullSubcomplexSanity.vertex_mem_iff _).1 G.2 0 0 le_rfl)⟩

/-! ### Abelian groups -/

section Ab

open Limits SSet.NerveSquare NerveCofiberAb TStructureSanity

/-- The square `0 → ℤ` over `0 → ℤ`. -/
theorem zero_int_comm : zeroToInt ≫ 𝟙 intObj = 𝟙 zeroObj ≫ zeroToInt := by simp

/-- `0 → ℤ` exhibits zero as the cover of `ℤ` in degrees at least `0` when the connective and
coconnective objects are the zero groups. -/
theorem isTruncationEdge_zero_int :
    IsTruncationEdge (nerve AbCat) zeros zeros 0
      (lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 0)) ≫
        homOfVertex (square _ _ _ _ zero_int_comm)) := by
  refine ⟨_, SuspensionSquareSanity.isCoexactTriangle_square_iff _ |>.2
    ⟨isZero_zeroObj, IsPushout.of_vert_isIso ⟨zero_int_comm⟩⟩, rfl, ?_, ?_⟩
  · rw [(SuspensionSquareSanity.squareCorner_square zero_int_comm).1]
    exact ⟨_, show IsZero _ from (Equiv.apply_symm_apply nerveEquiv NerveSquare.zeroObj).symm ▸
      isZero_zeroObj, ⟨Iso.refl _⟩⟩
  · rw [(SuspensionSquareSanity.squareCorner_square zero_int_comm).2.2.2]
    exact (int_coconnectiveUpTo zeros).1

/-- The zero group is a suspension of itself. -/
theorem isSuspension_zero_zero :
    IsSuspension (nerve AbCat) (nerveEquiv.symm NerveSquare.zeroObj)
      (nerveEquiv.symm NerveSquare.zeroObj) :=
  ⟨square (𝟙 zeroObj) (𝟙 zeroObj) (𝟙 zeroObj) (𝟙 zeroObj) rfl,
    (SuspensionSquareSanity.mem_suspensionDiagrams_vertex_iff _).2
      ⟨(SuspensionSquareSanity.isCoexactTriangle_square_iff _).2
        ⟨isZero_zeroObj, IsPushout.of_id_fst⟩,
      by rw [(SuspensionSquareSanity.squareCorner_square _).2.1]
         exact (isZeroVertex_nerve_iff_isZero _).2 isZero_zeroObj⟩,
    (SuspensionSquareSanity.squareCorner_square _).1,
    (SuspensionSquareSanity.squareCorner_square _).2.2.2⟩

/-- The identity of `ℤ` exhibits `ℤ` as its own cover in degrees at least `-1` when the
connective and coconnective objects are the zero groups: `ℤ` has zero suspension. -/
theorem isTruncationEdge_id_int :
    IsTruncationEdge (nerve AbCat) zeros zeros 1
      (lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 0)) ≫
        homOfVertex (square _ _ _ _ id_top_comm)) := by
  refine ⟨_, SuspensionSquareSanity.isCoexactTriangle_square_iff _ |>.2
    ⟨isZero_zeroObj, IsPushout.of_horiz_isIso ⟨id_top_comm⟩⟩, rfl, ?_, ?_⟩
  · rw [(SuspensionSquareSanity.squareCorner_square _).1]
    exact int_connectiveFrom.1
  · rw [(SuspensionSquareSanity.squareCorner_square _).2.2.2]
    exact ⟨_, show IsZero _ from (Equiv.apply_symm_apply nerveEquiv NerveSquare.zeroObj).symm ▸
      isZero_zeroObj,
      ⟨_, isSuspension_zero_zero, isShift_one_of_isSuspension isSuspension_zero_zero⟩⟩

/-- With `ℤ` the only coconnective object there is no truncation edge at `0`: no abelian group
has `ℤ` as suspension, so none is in degrees below `0`.  The zero square is a coexact triangle
whose last corner is a suspension of `ℤ`, one degree off on the other side. -/
theorem zero_square_not_isTruncationEdge_int :
    IsCoexactTriangle (nerve AbCat)
        (square (𝟙 zeroObj) (𝟙 zeroObj) (𝟙 zeroObj) (𝟙 zeroObj) rfl) ∧
      nerveEquiv.symm NerveSquare.zeroObj ∈
          coconnectiveUpTo (nerve AbCat) {nerveEquiv.symm intObj} 1 ∧
      ∀ e, ¬ IsTruncationEdge (nerve AbCat) {v | IsZero (nerveEquiv v)}
        {nerveEquiv.symm intObj} 0 e := by
  refine ⟨(SuspensionSquareSanity.isCoexactTriangle_square_iff _).2
      ⟨isZero_zeroObj, IsPushout.of_id_fst⟩,
    ⟨_, rfl, _, isSuspension_int_zero, ⟨Iso.refl _⟩⟩, fun e => ?_⟩
  rintro ⟨F, -, -, -, y, rfl, hy⟩
  change IsShift _ 1 _ _ at hy
  obtain ⟨z, ⟨G, hG, h₀, h₁⟩, hz⟩ := hy
  obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective z
  exact not_isZero_Z1 ((SuspensionSquareSanity.isZero_of_mem_suspensionDiagrams hG
    (h₀.trans (nerveEquiv.symm_apply_apply _).symm) h₁).of_iso (nonempty_iso_of_hoObj hz).some.symm)

open NervePushout NerveFiberLegs in
/-- In a nerve, a coexact triangle whose upper left and lower right corners are zero objects
has a zero object at the upper right. -/
theorem isZero_corner {D : Type u} [SmallCategory D]
    {F : ((ihom (Δ[1] ⊗ Δ[1])).obj (nerve D)) _⦋0⦌} (hF : IsCoexactTriangle (nerve D) F)
    (h00 : IsZero (nerveEquiv (squareCorner _ F 0 0)))
    (h11 : IsZero (nerveEquiv (squareCorner _ F 1 1))) :
    IsZero (nerveEquiv (squareCorner _ F 1 0)) := by
  obtain ⟨a, ha⟩ := nerveEquiv.symm.surjective (squareCorner _ F 0 0)
  obtain ⟨u, hu⟩ := nerveEquiv.symm.surjective (squareCorner _ F 1 0)
  obtain ⟨v, hv⟩ := nerveEquiv.symm.surjective (squareCorner _ F 0 1)
  obtain ⟨y, hy⟩ := nerveEquiv.symm.surjective (squareCorner _ F 1 1)
  rw [← ha, Equiv.apply_symm_apply] at h00
  rw [← hy, Equiv.apply_symm_apply] at h11
  rw [← hu, Equiv.apply_symm_apply]
  have key :
      ∃ (l : Edge (X := nerve D) (nerveEquiv.symm a) (nerveEquiv.symm v))
        (b : Edge (X := nerve D) (nerveEquiv.symm v) (nerveEquiv.symm y))
        (t : Edge (X := nerve D) (nerveEquiv.symm a) (nerveEquiv.symm u))
        (r : Edge (X := nerve D) (nerveEquiv.symm u) (nerveEquiv.symm y))
        (d : Edge (X := nerve D) (nerveEquiv.symm a) (nerveEquiv.symm y))
        (τ₁ : Edge.CompStruct l b d) (τ₂ : Edge.CompStruct t r d),
        IsZeroVertex (nerve D) (nerveEquiv.symm v) ∧ IsPushoutSquare τ₁ τ₂ := by
    rw [ha, hu, hv, hy]
    exact ⟨_, _, _, _, _, _, _, hF.1, hF.2⟩
  obtain ⟨l, b, t, r, d, τ₁, τ₂, hz, hP⟩ := key
  rw [isZeroVertex_nerve_iff_isZero] at hz
  obtain ⟨l, rfl⟩ := nerve.edgeMk_surjective l
  obtain ⟨b, rfl⟩ := nerve.edgeMk_surjective b
  obtain ⟨t, rfl⟩ := nerve.edgeMk_surjective t
  obtain ⟨r, rfl⟩ := nerve.edgeMk_surjective r
  have w : t ≫ r = l ≫ b := by
    have e := (nerve.homEquiv_comp τ₂).trans (nerve.homEquiv_comp τ₁).symm
    simp only [nerve.homEquiv_edgeMk] at e
    exact e
  have h' := (isPushoutSquare_congr (σ₁ := sqτ₁ (PushoutCocone.mk r b w))
    (σ₂ := sqτ₂ (PushoutCocone.mk r b w))
    (nerve_eq_of_δ (τ₁.d₂.trans (nerve.δ₂_mk₂_eq _ _).symm)
      (τ₁.d₀.trans (nerve.δ₀_mk₂_eq _ _).symm))
    (nerve_eq_of_δ (τ₂.d₂.trans (nerve.δ₂_mk₂_eq _ _).symm)
      (τ₂.d₀.trans (nerve.δ₀_mk₂_eq _ _).symm))).2.2.1 hP
  obtain ⟨hc⟩ := nonempty_isColimit_of_isPushoutSquare _ h'
  have hp := IsPushout.of_isColimit hc
  obtain ⟨φ, hφ, -⟩ := hp.exists_desc (𝟙 u) (hz.to_ u) (h00.eq_of_src _ _)
  exact h11.of_iso ⟨r, φ, hφ, h11.eq_of_src _ _⟩

/-- The upper edge of a square ends at its upper right corner. -/
theorem upperEdge_target {C : SSet.{u}} (F : ((ihom (Δ[1] ⊗ Δ[1])).obj C) _⦋0⦌) :
    (lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ homOfVertex F).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 1) = squareCorner C F 1 0 := by
  have hc : ∀ (c : (Δ[1] : SSet.{u}) _⦋0⦌),
      (const c : (Δ[1] : SSet.{u}) ⟶ Δ[1]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = c :=
    fun c => by simp
  have hv : (lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 0))).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 1) = (unitSquareVertex 1 0 : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) :=
    Prod.ext rfl (hc _)
  exact congrArg ((homOfVertex F).app (op ⦋0⦌)) hv

/-- In a nerve an iterated suspension of a zero object, or a suspension repeated at least once,
is a zero object. -/
theorem isZero_of_isIteratedSuspension {D : Type u} [SmallCategory D] {m : ℕ}
    {y x : (nerve D) _⦋0⦌} (h : m ≠ 0 ∨ IsZero (nerveEquiv y))
    (hyx : IsIteratedSuspension (nerve D) m y x) : IsZero (nerveEquiv x) := by
  induction m generalizing y with
  | zero =>
    obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
    obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
    obtain h | h := h
    · exact absurd rfl h
    · rw [Equiv.apply_symm_apply] at h ⊢
      exact h.of_iso (nonempty_iso_of_hoObj hyx).some.symm
  | succ m ih =>
    obtain ⟨z, ⟨F, hF, h₀, h₁⟩, hz⟩ := hyx
    refine ih (Or.inr ?_) hz
    obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
    obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective z
    rw [Equiv.apply_symm_apply]
    exact SuspensionSquareSanity.isZero_of_mem_suspensionDiagrams hF h₀ h₁

/-- A zero group is every shift of itself. -/
theorem isShift_of_isZero {a : AbCat} (ha : IsZero a) (n : ℤ) :
    IsShift (nerve AbCat) n (nerveEquiv.symm a) (nerveEquiv.symm a) := by
  have hs : IsSuspension (nerve AbCat) (nerveEquiv.symm a) (nerveEquiv.symm a) :=
    ⟨square (𝟙 a) (𝟙 a) (𝟙 a) (𝟙 a) rfl,
      (SuspensionSquareSanity.square_mem_suspensionDiagrams_iff _).2
        ⟨ha, ha, IsPushout.of_id_fst⟩,
      (SuspensionSquareSanity.squareCorner_square _).1,
      (SuspensionSquareSanity.squareCorner_square _).2.2.2⟩
  have hit : ∀ m : ℕ,
      IsIteratedSuspension (nerve AbCat) m (nerveEquiv.symm a) (nerveEquiv.symm a) := by
    intro m
    induction m with
    | zero => exact ⟨Iso.refl _⟩
    | succ m ih => exact ⟨_, hs, ih⟩
  cases n with
  | ofNat m => exact hit m
  | negSucc m => exact hit (m + 1)

/-- In abelian groups the completion of the pair of all objects consists of the towers of zero
groups: a term `G l` would have to be zero on both sides of the cover `G k → G l` for `k` far
below `0`, suspensions being zero. -/
theorem mem_rightCompletion_univ_iff
    (G : ((ihom (nerve (ULift.{1} ℤ))).obj (nerve AbCat)) _⦋0⦌) :
    G ∈ (rightCompletion (nerve AbCat) Set.univ Set.univ).obj (op ⦋0⦌) ↔
      ∀ l : ℤ, IsZero (nerveEquiv ((homOfVertex G).app (op ⦋0⦌)
        (nerveEquiv.symm (ULift.up.{1} l)))) := by
  have pos : ∀ (n : ℤ), 0 < n → ∀ x : (nerve AbCat) _⦋0⦌,
      (x ∈ connectiveFrom (nerve AbCat) Set.univ n ∨
        x ∈ coconnectiveUpTo (nerve AbCat) Set.univ n) → IsZero (nerveEquiv x) := by
    intro n hn x hx
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = ((m + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
    rcases hx with ⟨y, -, hy⟩ | ⟨y, -, hy⟩ <;>
      exact isZero_of_isIteratedSuspension (Or.inl (Nat.succ_ne_zero m)) hy
  refine (FullSubcomplexSanity.vertex_mem_iff _).trans ⟨fun h l => ?_, fun h k l hkl => ?_⟩
  · obtain ⟨F, hF, he, h00, h11⟩ := h (min l 0 - 3) l (by omega)
    have h10 := isZero_corner hF (pos _ (by omega) _ (Or.inl h00))
      (pos _ (by omega) _ (Or.inr h11))
    rw [← upperEdge_target, he] at h10
    exact (congrArg (fun v => IsZero (nerveEquiv ((homOfVertex G).app (op ⦋0⦌) v)))
      (nerveEquiv.injective rfl)).mp h10
  · let e := orderEdge (show ULift.up.{1} k ≤ ULift.up.{1} l from hkl) ≫ homOfVertex G
    have he : ∀ i : Fin 2, IsZero (nerveEquiv (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))) := by
      intro i
      fin_cases i
      · exact (congrArg (fun v => IsZero (nerveEquiv ((homOfVertex G).app (op ⦋0⦌) v)))
          (nerveEquiv.injective rfl)).mpr (h k)
      · exact (congrArg (fun v => IsZero (nerveEquiv ((homOfVertex G).app (op ⦋0⦌) v)))
          (nerveEquiv.injective rfl)).mpr (h l)
    obtain ⟨a, b, f, hf⟩ : ∃ (a b : AbCat) (f : a ⟶ b), (nerve.edgeMk f).edge = yonedaEquiv e :=
      ⟨_, _, (yonedaEquiv e).hom, ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm⟩
    have ha : IsZero a := by
      have := he 0
      rwa [← (Equiv.symm_apply_apply yonedaEquiv e), ← hf, yonedaEquiv_symm_app_vertex] at this
    have hb : IsZero b := by
      have := he 1
      rwa [← (Equiv.symm_apply_apply yonedaEquiv e), ← hf, yonedaEquiv_symm_app_vertex] at this
    have hsq : f ≫ isZero_zeroObj.from_ b = isZero_zeroObj.from_ a ≫ 𝟙 zeroObj :=
      isZero_zeroObj.eq_of_tgt _ _
    have : IsIso f := ⟨hb.to_ a, ha.eq_of_src _ _, hb.eq_of_src _ _⟩
    refine ⟨square f (isZero_zeroObj.from_ a) (isZero_zeroObj.from_ b) (𝟙 zeroObj) hsq,
      (SuspensionSquareSanity.isCoexactTriangle_square_iff _).2
        ⟨isZero_zeroObj, IsPushout.of_horiz_isIso ⟨hsq⟩⟩, ?_, ?_, ?_⟩
    · refine yonedaEquiv.injective (Eq.trans ?_ hf)
      exact ComposableArrows.ext₁ rfl rfl (ha.eq_of_src _ _)
    · rw [(SuspensionSquareSanity.squareCorner_square _).1]
      exact ⟨_, Set.mem_univ _, isShift_of_isZero ha _⟩
    · rw [(SuspensionSquareSanity.squareCorner_square _).2.2.2]
      exact ⟨_, Set.mem_univ _, isShift_of_isZero isZero_zeroObj _⟩

end Ab

end RightCompletionSanity

end InfinityCat
