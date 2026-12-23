import Canon.InfinityFoundations.CardinalColimits
import Canon.InfinityFoundations.SmallColimits.Sanity
import Canon.InfinityCat.FiniteCoproducts.Sanity
import Canon.Lemmas.InfinityCat.SmallClosure

/-!
# Tests for colimits of diagrams with fewer than `κ` cells

They follow from all small colimits, grow with `κ`, and for `κ = ℵ₀` are the finite colimits.
In the nerve of a preorder they are least upper bounds of sets with fewer than `κ` elements, so
the natural numbers have them for `ℵ₀` and not beyond, and the integers lack even the empty one.
The finite sets with a free involution have finite coproducts and not these colimits.
-/

namespace InfinityCat.CardinalColimitsSanity

universe w u

open CategoryTheory Simplicial SSet SSet.NerveColimit InfinityCat.DiscreteDiagram Opposite

/-- All small colimits give these. -/
theorem hasCardinalColimits_of_hasSmallColimits {C : SSet.{u}} (h : HasSmallColimits.{w} C)
    (κ : Cardinal.{w}) : HasCardinalColimits κ C :=
  fun K hK p => h K (small_obj_of_hasCardinalLT hK) p

/-- They grow with `κ`. -/
theorem hasCardinalColimits_of_le {C : SSet.{u}} {κ κ' : Cardinal.{w}} (hle : κ ≤ κ')
    (h : HasCardinalColimits κ' C) : HasCardinalColimits κ C :=
  fun K hK p => h K (hK.of_le hle) p

/-- A simplicial set is finite exactly when it has fewer than `ℵ₀` nondegenerate simplices. -/
theorem finite_iff_hasCardinalLT (K : SSet.{u}) :
    K.Finite ↔ HasCardinalLT (Σ n, K.nonDegenerate n) (Cardinal.aleph0 : Cardinal.{w}) := by
  rw [hasCardinalLT_aleph0_iff]
  let f : (Σ n, K.nonDegenerate n) → K.N := fun s => SSet.N.mk s.2.1 s.2.2
  have hf : Function.Surjective f := fun t => by
    obtain ⟨n, x, rfl⟩ := t.mk_surjective
    exact ⟨⟨n, x⟩, rfl⟩
  refine ⟨fun h => ?_, fun h => ⟨Finite.of_surjective f hf⟩⟩
  have := h.finite
  refine Finite.of_injective f fun a b hab => ?_
  obtain ⟨n, x, hx⟩ := a
  obtain ⟨m, y, hy⟩ := b
  simp only [f] at hab
  cases hab
  rfl

/-- For `κ = ℵ₀` they are the finite colimits. -/
theorem hasCardinalColimits_aleph0_iff (C : SSet.{u}) :
    HasCardinalColimits (Cardinal.aleph0 : Cardinal.{w}) C ↔ SSet.HasFiniteColimits C :=
  ⟨fun h K _ p => h K ((finite_iff_hasCardinalLT K).1 inferInstance) p,
    fun h K hK p => @h K ((finite_iff_hasCardinalLT K).2 hK) p⟩

/-- In the nerve of a preorder: least upper bounds of sets with fewer than `κ` elements. -/
theorem hasCardinalColimits_nerve_iff (P : Type u) [Preorder P] (κ : Cardinal.{w}) :
    HasCardinalColimits κ (nerve P) ↔ ∀ S : Set P, HasCardinalLT S κ → ∃ b, IsLUB S b := by
  constructor
  · intro h S hS
    have hN : HasCardinalLT (Σ n, (sset S).nonDegenerate n) κ := by
      obtain ⟨g, hg⟩ : ∃ g : S → Σ n, (sset S).nonDegenerate n, Function.Surjective g := by
        refine ⟨fun s => ⟨0, s, by rw [SSet.nondegenerate_zero]; trivial⟩, fun t => ?_⟩
        obtain ⟨n, y⟩ := t
        rcases n with _ | n
        · exact ⟨y.1, rfl⟩
        · exact absurd (show y.1 ∈ (sset S).degenerate (n + 1) from
            SSet.σ_mem_degenerate (X := sset S) 0 (show (sset S) _⦋n⦌ from y.1)) y.2
      exact hS.of_surjective g hg
    obtain ⟨c, hc⟩ := (exists_isColimitCocone_iff _).1 (h (sset S) hN (setDiagram S))
    exact ⟨c, range_setDiagram S ▸ hc⟩
  · intro h K hK p
    refine (exists_isColimitCocone_iff p).2 (h _ ?_)
    refine (hK.of_injective (fun k : K _⦋0⦌ =>
      (⟨0, k, by rw [SSet.nondegenerate_zero]; trivial⟩ : Σ n, K.nonDegenerate n))
        fun a b hab => by cases hab; rfl).of_surjective
      (fun k => (⟨_, k, rfl⟩ : Set.range fun k : K _⦋0⦌ => nerveEquiv (p.app _ k))) ?_
    rintro ⟨_, k, rfl⟩
    exact ⟨k, rfl⟩

/-- Example: the category of the small types has them for every `κ`. -/
theorem hasCardinalColimits_nerve_type (κ : Cardinal.{u}) :
    HasCardinalColimits κ (nerve (Type u)) :=
  hasCardinalColimits_of_hasSmallColimits SmallColimitsSanity.hasSmallColimits_nerve_type κ

/-- The natural numbers have them for `ℵ₀` and lack them for the next cardinal: every finite set
has a least upper bound, the whole set none. -/
theorem hasCardinalColimits_nerve_nat :
    HasCardinalColimits (Cardinal.aleph0 : Cardinal.{0}) (nerve ℕ) ∧
      ¬ HasCardinalColimits (Order.succ Cardinal.aleph0 : Cardinal.{0}) (nerve ℕ) := by
  refine ⟨(hasCardinalColimits_nerve_iff ℕ _).2 fun S hS => ?_, fun h => ?_⟩
  · have : Finite S := (hasCardinalLT_aleph0_iff _).1 hS
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, isLUB_empty⟩
    · exact ⟨_, isLUB_csSup hne (Set.toFinite S).bddAbove⟩
  · obtain ⟨b, hb⟩ := (hasCardinalColimits_nerve_iff ℕ _).1 h Set.univ (by
      rw [hasCardinalLT_iff_cardinal_mk_lt]
      exact lt_of_le_of_lt Cardinal.mk_le_aleph0 (Order.lt_succ _))
    exact Nat.not_succ_le_self b (hb.1 (Set.mem_univ (b + 1)))

/-- The integers lack the colimit of the empty diagram, although every finite set has upper
bounds. -/
theorem not_hasCardinalColimits_nerve_int :
    ¬ HasCardinalColimits (Cardinal.aleph0 : Cardinal.{0}) (nerve ℤ) := fun h => by
  obtain ⟨b, hb⟩ := (hasCardinalColimits_nerve_iff ℤ _).1 h ∅
    ((hasCardinalLT_aleph0_iff _).2 inferInstance)
  exact not_isMin b (isLUB_empty_iff.1 hb).isMin

/-- Coproducts are not enough: the finite sets with a free involution have the finite ones. -/
theorem exists_hasFiniteCoproducts_not_hasCardinalColimits :
    ∃ C : SSet.{0}, HasFiniteCoproducts C ∧
      ¬ HasCardinalColimits (Cardinal.aleph0 : Cardinal.{0}) C :=
  ⟨nerve FiniteCoproductsSanity.FreeInvolution,
    FiniteCoproductsSanity.hasFiniteCoproducts_not_hasFiniteColimits.1, fun h =>
      FiniteCoproductsSanity.hasFiniteCoproducts_not_hasFiniteColimits.2
        ((hasCardinalColimits_aleph0_iff _).1 h)⟩

end InfinityCat.CardinalColimitsSanity
