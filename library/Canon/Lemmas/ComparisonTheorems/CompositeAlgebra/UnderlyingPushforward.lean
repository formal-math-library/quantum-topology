import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.ActivePushforwardUnique
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.EdgeValues

/-!
# Pushforwards to the fibre over the corolla

Let `p : C ⟶ N((Δⁿ)ᵒᵖ)` be a coCartesian fibration.  Every diagram of active morphisms in `C` has an
active pushforward to the fibre over the corolla, and it is unique up to natural equivalence.

## Main results

* `ComparisonTheorems.CompositeAlgebra.exists_isUnderlyingPushforward`
* `ComparisonTheorems.CompositeAlgebra.IsUnderlyingPushforward.areNaturallyEquivalent`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace ComparisonTheorems.CompositeAlgebra

open InfinityCat

variable {n : ℕ} {C K L : SSet.{u}} {p : C ⟶ NDelta.{u} n}

/-- A diagram `F'` in the fibre over the corolla *is a pushforward of* the diagram `F` in `C` if an
active pushforward goes from `F` to `F'`. -/
def IsUnderlyingPushforward (p : C ⟶ NDelta.{u} n) (F : L ⟶ C)
    (F' : L ⟶ (deltaUnderlying n p : SSet.{u})) : Prop :=
  ∃ G : L ⊗ Δ[1] ⟶ C, IsActivePushforward p G ∧ ι₀ ≫ G = F ∧
    ι₁ ≫ G = F' ≫ (deltaUnderlying n p).ι

/-- A diagram whose edges are active has a pushforward to the fibre over the corolla. -/
theorem exists_isUnderlyingPushforward (hp : IsCoCartesianFibration p) {F : L ⟶ C}
    (hF : ∀ y, NDelta.IsActiveEdge ((F ≫ p).app _ y)) :
    ∃ F' : L ⟶ (deltaUnderlying n p : SSet.{u}), IsUnderlyingPushforward p F F' := by
  obtain ⟨c, c₀, c₁, hc⟩ := exists_active_cylinder (F ≫ p) hF
  obtain ⟨G, hGp, hG₀, hG⟩ := hp.exists_coCartesian_homotopy F c c₀
  have h : (ι₁ ≫ G) ≫ p = const (NDelta.corolla n) := by rw [Category.assoc, hGp, c₁]
  refine ⟨Subcomplex.lift _ (range_le_fibre p _ _ h), G, fun l => ⟨hG l, ?_⟩, hG₀,
    (Subcomplex.lift_ι _ _).symm⟩
  have := hc l
  rwa [← hGp, ← Category.assoc, SSet.yonedaEquiv_comp] at this

namespace IsUnderlyingPushforward

/-- Pushforwards of one diagram are naturally equivalent. -/
theorem areNaturallyEquivalent (hp : IsCoCartesianFibration p) {F : L ⟶ C}
    {E E' : L ⟶ (deltaUnderlying n p : SSet.{u})} (h : IsUnderlyingPushforward p F E)
    (h' : IsUnderlyingPushforward p F E') : AreNaturallyEquivalent E E' := by
  obtain ⟨G, hG, h₀, h₁⟩ := h
  obtain ⟨G', hG', h₀', h₁'⟩ := h'
  exact exists_invertibleTransformation hp hG hG' (h₀.trans h₀'.symm) h₁ h₁'

/-- A pushforward restricts along maps of shapes. -/
theorem comp {F : L ⟶ C} {F' : L ⟶ (deltaUnderlying n p : SSet.{u})}
    (h : IsUnderlyingPushforward p F F') (f : K ⟶ L) :
    IsUnderlyingPushforward p (f ≫ F) (f ≫ F') := by
  obtain ⟨G, hG, rfl, h₁⟩ := h
  refine ⟨f ▷ Δ[1] ≫ G, fun k => ?_, ι₀_comp_assoc _ _, by rw [ι₁_comp_assoc, h₁, Category.assoc]⟩
  rw [lift_whiskerRight_assoc, const_comp]
  exact hG _

end IsUnderlyingPushforward

end ComparisonTheorems.CompositeAlgebra
