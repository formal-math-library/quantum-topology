import Canon.InfinityCat.CommutingObjects
import Canon.InfinityCat.InfinityOperad.Sanity
import Canon.Lemmas.InfinityCat.OrderedMonoidTensor

/-!
# Tests for commuting objects

The nerve of pointed finite sets with ordered maps is an ∞-operad with contractible underlying
Kan complex; it has exactly two binary operations.  An ordered monoid gives a monoidal category
over it, and two of its elements commute as objects exactly when they commute in the monoid.
-/

namespace InfinityCat

namespace CommutingObjectsSanity

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open OrderedMap MonoidFam

/-- The ordered maps form an ∞-operad. -/
theorem isInfinityOperad_r : IsInfinityOperad r := by
  refine ⟨inferInstanceAs (Quasicategory (nerve OrderedMap)), fun x g hg hs => ?_,
    fun n x e hx he => ?_, fun n c hc => ?_⟩
  · obtain ⟨⟨m⟩, rfl⟩ := ComposableArrows.mk₀_surjective x
    obtain ⟨k, α, rfl, hα⟩ := exists_inert OrderedMap.forget _ g hg hs
    exact ⟨ComposableArrows.mk₁ (inertLift α hα), ComposableArrows.ext₀ rfl,
      nerveMap_app_mk₁ OrderedMap.forget (inertLift α hα),
      (isCoCartesianEdge_nerveMap_mk₁_iff _ _).2 (isCoCartesian_of_inert _ hα)⟩
  · obtain ⟨⟨m⟩, rfl⟩ := ComposableArrows.mk₀_surjective x
    obtain rfl : m = n :=
      congrArg (fun s : ComposableArrows FinPtd.{0} 0 => (s.obj 0).card) hx
    have key : ∀ i, ∃ f : (⟨m⟩ : OrderedMap) ⟶ ⟨1⟩, e i = ComposableArrows.mk₁ f ∧
        f.map = FinPtd.rho.{0} m i := fun i => by
      obtain ⟨⟨l⟩, hl, f, hf, hfm⟩ :=
        exists_morphism OrderedMap.forget (X := ⟨m⟩) rfl (he i).1 (he i).2.1
      obtain rfl : l = 1 := congrArg FinPtd.card hl
      exact ⟨f, hf, hfm.trans ((Category.id_comp _).trans (Category.comp_id _))⟩
    choose f hef hf using key
    obtain rfl : e = fun i => ComposableArrows.mk₁ (f i) := funext hef
    exact isRelativeProduct_nerveMap OrderedMap.forget f (existsUnique_of_rho f hf)
  · refine ⟨ComposableArrows.mk₀ ⟨n⟩, fun i => ComposableArrows.mk₁ (rho n i),
      ComposableArrows.ext₀ rfl, fun i => ⟨ComposableArrows.ext₀ rfl, ?_,
        nerveMap_app_mk₁ OrderedMap.forget (rho n i),
        (isCoCartesianEdge_nerveMap_mk₁_iff _ _).2
          (isCoCartesian_of_inert _ (isInert_rho n i))⟩⟩
    obtain ⟨⟨k⟩, hk⟩ := ComposableArrows.mk₀_surjective (c i)
    have h := hc i
    rw [hk] at h ⊢
    obtain rfl : k = 1 := congrArg (fun s : ComposableArrows FinPtd.{0} 0 => (s.obj 0).card) h
    exact ComposableArrows.ext₀ rfl

variable {M : Type} [Monoid M] [PartialOrder M] [MulLeftMono M] [MulRightMono M]

/-- The families in an ordered monoid form an ∞-operad. -/
theorem isInfinityOperad_comp : IsInfinityOperad (q M ≫ r) := by
  refine ⟨inferInstanceAs (Quasicategory (nerve (MonoidFam M))), fun x g hg hs => ?_,
    fun n x e hx he => ?_, fun n c hc => ?_⟩
  · obtain ⟨A, rfl⟩ := ComposableArrows.mk₀_surjective x
    obtain ⟨k, α, rfl, hα⟩ :=
      exists_inert (MonoidFam.proj M ⋙ OrderedMap.forget) _ g hg hs
    let φ : A.index ⟶ ⟨k⟩ := inertLift α hα
    refine ⟨ComposableArrows.mk₁ (show A ⟶ (⟨⟨k⟩, push φ A.mem⟩ : MonoidFam M) from
      ⟨φ, fun _ => le_rfl⟩), ComposableArrows.ext₀ rfl,
      nerveMap_app_mk₁ (MonoidFam.proj M ⋙ OrderedMap.forget) _,
      isCoCartesianEdge_inert _ hα rfl⟩
  · obtain ⟨⟨⟨m⟩, a⟩, rfl⟩ := ComposableArrows.mk₀_surjective x
    obtain rfl : m = n :=
      congrArg (fun s : ComposableArrows FinPtd.{0} 0 => (s.obj 0).card) hx
    choose f hef hf using fun i =>
      exists_of_edge_rho a (he i).1 (he i).2.1 (he i).2.2
    obtain rfl : e = fun i => ComposableArrows.mk₁ (f i) := funext hef
    refine isRelativeProduct_nerveMap (MonoidFam.proj M ⋙ OrderedMap.forget) f fun Y β g hg => ?_
    obtain ⟨h, ⟨hh, hhf⟩, huh⟩ :=
      existsUnique_of_rho (fun i => (f i).1) hf Y.index β (fun i => (g i).1) hg
    refine ⟨⟨h, fun j => ?_⟩, ⟨hh, fun i => Subtype.ext (hhf i)⟩, fun h' hh' =>
      Subtype.ext (huh h'.1 ⟨hh'.1, fun i => congrArg Subtype.val (hh'.2 i)⟩)⟩
    have := (g j).2 (0 : Fin 1)
    rw [← hhf j, push_comp, push, fibre_of_rho (hf j), List.map_singleton,
      List.prod_singleton] at this
    exact this
  · have key : ∀ i, ∃ z : M, c i = ComposableArrows.mk₀ (⟨⟨1⟩, fun _ => z⟩ : MonoidFam M) :=
      fun i => by
        obtain ⟨⟨⟨l⟩, b⟩, hb⟩ := ComposableArrows.mk₀_surjective (c i)
        have h := hc i
        rw [hb] at h
        obtain rfl : l = 1 :=
          congrArg (fun s : ComposableArrows FinPtd.{0} 0 => (s.obj 0).card) h
        exact ⟨b 0, hb.trans (congrArg (fun b' : Fin 1 → M => ComposableArrows.mk₀
          (⟨⟨1⟩, b'⟩ : MonoidFam M)) (funext fun j => congrArg b (Subsingleton.elim j 0)))⟩
    choose z hz using key
    obtain rfl : c = fun i => ComposableArrows.mk₀ (⟨⟨1⟩, fun _ => z i⟩ : MonoidFam M) := funext hz
    exact ⟨ComposableArrows.mk₀ ⟨⟨n⟩, z⟩, fun i => ComposableArrows.mk₁ (member z i),
      ComposableArrows.ext₀ rfl, fun i => ⟨ComposableArrows.ext₀ rfl, ComposableArrows.ext₀ rfl,
        nerveMap_app_mk₁ (MonoidFam.proj M ⋙ OrderedMap.forget) _, isCoCartesianEdge_member z i⟩⟩

/-- A binary operation is given by an active ordered map. -/
theorem exists_order (η : (binaryOperations r two one : SSet.{0}) _⦋0⦌) :
    ∃ φ : (⟨2⟩ : OrderedMap) ⟶ ⟨1⟩, evalHomEdge η.1 = ComposableArrows.mk₁ φ ∧
      φ.map = FinPtd.fold.{0} 2 := by
  have hm : r.app _ (evalHomEdge η.1) = (NFin.fold.{0} 2).edge := by
    have h0 := η.2 (𝟙 _)
    rwa [op_id, Functor.map_id_apply] at h0
  obtain ⟨A, B, φ, hφ⟩ := ComposableArrows.mk₁_surjective (evalHomEdge η.1)
  rw [hφ] at hm ⊢
  have hm' : ComposableArrows.mk₁ (OrderedMap.forget.map φ) =
      ComposableArrows.mk₁ (FinPtd.fold.{0} 2) :=
    (nerveMap_app_mk₁ OrderedMap.forget φ).symm.trans hm
  obtain ⟨hA, hB, he⟩ := (mk₁_eq_mk₁_iff _ _).1 hm'
  obtain ⟨m⟩ := A
  obtain ⟨l⟩ := B
  obtain rfl : m = 2 := congrArg FinPtd.card hA
  obtain rfl : l = 1 := congrArg FinPtd.card hB
  exact ⟨φ, rfl, he.trans ((Category.id_comp _).trans (Category.comp_id _))⟩

/-- An active ordered map gives a binary operation. -/
theorem exists_operation {φ : (⟨2⟩ : OrderedMap) ⟶ ⟨1⟩} (h : φ.map = FinPtd.fold.{0} 2) :
    ∃ η : (binaryOperations r two one : SSet.{0}) _⦋0⦌,
      evalHomEdge η.1 = ComposableArrows.mk₁ φ := by
  obtain ⟨k, hke⟩ := exists_homSpace_vertex φ
  refine ⟨⟨k, fun v => ?_⟩, hke⟩
  rw [Subsingleton.elim v (𝟙 _), op_id, Functor.map_id_apply]
  change r.app _ (evalHomEdge k) = _
  rw [show evalHomEdge k = ComposableArrows.mk₁ φ from hke]
  exact (nerveMap_app_mk₁ OrderedMap.forget φ).trans (congrArg ComposableArrows.mk₁ h)

/-- In a tensor family of a pair the value at an operation is the product in its order. -/
theorem app_eq_of_isTensorFamily {a : Fin 2 → M}
    {T : (binaryOperations r two one : SSet.{0}) ⟶ (underlying (q M ≫ r) : SSet.{0})}
    (hT : IsTensorFamily r (q M) (ComposableArrows.mk₀ ⟨⟨2⟩, a⟩) one T)
    (η : (binaryOperations r two one : SSet.{0}) _⦋0⦌) (φ : (⟨2⟩ : OrderedMap) ⟶ ⟨1⟩)
    (hφ : evalHomEdge η.1 = ComposableArrows.mk₁ φ) :
    T.app _ η = obj (push φ a (0 : Fin 1)) := by
  obtain ⟨h, hq, h0, h1, hco⟩ := hT
  exact app_eq_of_family hq h0 h1 hco η φ hφ

/-- The upper bound is no value: the family constant at `high`, which is above both products of
`low` and `high`, is not their family of tensor products. -/
theorem not_isTensorFamily_upperBound :
    ¬ IsTensorFamily r (q Endo) (ComposableArrows.mk₀ ⟨⟨2⟩, ![Endo.low, Endo.high]⟩) one
      (const (obj Endo.high)) := by
  intro hT
  obtain ⟨η, hη⟩ := exists_operation (φ := order false) rfl
  have h := (app_eq_of_isTensorFamily hT η _ hη).symm.trans (InfinityCat.const_app_vertex _ η)
  exact Endo.noConfusion (obj_injective h : push (order false) ![Endo.low, Endo.high] (0 : Fin 1) =
    Endo.high)

/-- **The notion recovers commutation.** Two elements of an ordered monoid commute as objects of
its monoidal category exactly when they commute in the monoid. -/
theorem commutesWith_iff (c d : M) :
    CommutesWith r (q M) (obj c) (obj d) ↔ c * d = d * c := by
  constructor
  · rintro ⟨-, -, -, -, v, x, hx, he, T, z, hT, hTz⟩
    obtain ⟨⟨m⟩, rfl⟩ := ComposableArrows.mk₀_surjective x
    obtain rfl : m = 1 := congrArg (fun s : ComposableArrows FinPtd.{0} 0 => (s.obj 0).card) hx
    obtain ⟨⟨⟨n⟩, a⟩, rfl⟩ := ComposableArrows.mk₀_surjective v
    obtain ⟨rfl, rfl⟩ : n = 2 ∧ a ≍ ![c, d] := by
      have h := congrArg (fun s : ComposableArrows (MonoidFam M) 0 => s.obj 0) (eq_pair_of_inert he)
      cases h
      exact ⟨rfl, HEq.rfl⟩
    have val : ∀ b, obj (push (order b) ![c, d] (0 : Fin 1)) = z := fun b => by
      obtain ⟨η, hη⟩ := exists_operation (φ := order b) rfl
      exact (app_eq_of_isTensorFamily hT η _ hη).symm.trans
        (app_eq_of_areNaturallyEquivalent hTz η)
    have h := obj_injective ((val false).trans (val true).symm)
    simpa [push, order] using h
  · intro h
    have hz : ∀ b, push (order b) ![c, d] (0 : Fin 1) = c * d := fun b => by
      cases b <;> simp [push, order, h]
    obtain ⟨k, hk, hk0, hk1, hkc⟩ := exists_family_of_active (binaryOperations r two one) exists_order (a := ![c, d]) fun b => (hz b).le
    refine ⟨isInfinityOperad_r, trivialFibrations_underlying_r, isCoCartesianFibration_q,
      isInfinityOperad_comp, ComposableArrows.mk₀ ⟨⟨2⟩, ![c, d]⟩, one, ComposableArrows.ext₀ rfl,
      fun i => ⟨ComposableArrows.mk₁ (member ![c, d] i), ComposableArrows.ext₀ rfl,
        by fin_cases i <;> exact ComposableArrows.ext₀ rfl,
        nerveMap_app_mk₁ (MonoidFam.proj M ⋙ OrderedMap.forget) _,
        isCoCartesianEdge_member _ i⟩, const (obj (c * d)), obj (c * d),
      ⟨k, hk, hk0, hk1, hkc hz⟩, areNaturallyEquivalent_refl _⟩

/-- The binary operations of ordered maps are exactly the two orders of two points. -/
theorem evalHomEdge_binaryOperations_iff (e : (nerve OrderedMap) _⦋1⦌) :
    (∃ η : (binaryOperations r two one : SSet.{0}) _⦋0⦌, evalHomEdge η.1 = e) ↔
      ∃ b, e = ComposableArrows.mk₁ (order b) := by
  constructor
  · rintro ⟨η, rfl⟩
    obtain ⟨φ, hφ, hφm⟩ := exists_order η
    rcases eq_order hφm with rfl | rfl
    exacts [⟨false, hφ⟩, ⟨true, hφ⟩]
  · rintro ⟨b, rfl⟩
    exact exists_operation rfl

/-- The space of binary operations of ordered maps has two vertices with different operations,
so it is not a point. -/
theorem exists_two_operations : ∃ η η' : (binaryOperations r two one : SSet.{0}) _⦋0⦌,
    evalHomEdge η.1 ≠ evalHomEdge η'.1 := by
  obtain ⟨η, hη⟩ := exists_operation (φ := order false) rfl
  obtain ⟨η', hη'⟩ := exists_operation (φ := order true) rfl
  exact ⟨η, η', fun h => mk₁_order_ne (hη.symm.trans (h.trans hη'))⟩

/-- An operation with one value only: the projection `ρⁱ` is no binary operation. -/
theorem rho_not_binaryOperation (i : Fin 2)
    (η : (binaryOperations r two one : SSet.{0}) _⦋0⦌) :
    evalHomEdge η.1 ≠ ComposableArrows.mk₁ (rho 2 i) := by
  intro h
  obtain ⟨φ, hφ, hφm⟩ := exists_order η
  obtain ⟨_, _, e⟩ := (mk₁_eq_mk₁_iff _ _).1 (h.symm.trans hφ)
  have h' : rho 2 i = φ := e.trans ((Category.id_comp _).trans (Category.comp_id _))
  subst h'
  have h0 := congrFun hφm (if i = 0 then 1 else 0 : Fin 2)
  fin_cases i <;> exact nomatch h0

/-- In a commutative monoid all objects commute. -/
theorem commutesWith_comm {N : Type} [CommMonoid N] [PartialOrder N] [MulLeftMono N]
    [MulRightMono N] (c d : N) : CommutesWith r (q N) (obj c) (obj d) :=
  (commutesWith_iff c d).2 (mul_comm c d)

/-- Commutation is symmetric in the monoidal category of an ordered monoid. -/
theorem commutesWith_symm (c d : M) (h : CommutesWith r (q M) (obj c) (obj d)) :
    CommutesWith r (q M) (obj d) (obj c) :=
  (commutesWith_iff d c).2 ((commutesWith_iff c d).1 h).symm

/-- The identity commutes with every endomorphism. -/
theorem commutesWith_ident (x : Endo) : CommutesWith r (q Endo) (obj Endo.ident) (obj x) :=
  (commutesWith_iff _ _).2 (by cases x <;> rfl)

/-- The two constant maps do not commute, though both products are below the same element. -/
theorem not_commutesWith_low_high : ¬ CommutesWith r (q Endo) (obj Endo.low) (obj Endo.high) :=
  fun h => Endo.noConfusion ((commutesWith_iff _ _).1 h : Endo.low = Endo.high)

end CommutingObjectsSanity

end InfinityCat

