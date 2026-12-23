import Canon.CategoryTheory.Sites.SGA4.Family
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

namespace SitesSGA4FamilySanity

open CategoryTheory Limits

/-- On the walking parallel pair `zero ⇉ one`, the system in which every indexed family
covers is not a Grothendieck topology by covering families. The two parallel arrows have no
fibre product (a cone over them would make them equal), so axiom (a)'s existence clause fails
for the one-member family of the first arrow, based along the second; the other axioms hold.
Catalogue: nt-def-grothendieck-topology. -/
theorem not_isFamilyPretopology_univ_walkingParallelPair :
    ¬ IsFamilyPretopology
      (fun U : WalkingParallelPair => (Set.univ : Set (CoveringFamily.{0} U))) := by
  intro hT
  have key : ∀ (P : WalkingParallelPair) (a b : P ⟶ WalkingParallelPair.zero),
      a ≫ WalkingParallelPairHom.left ≠ b ≫ WalkingParallelPairHom.right := by
    rintro (_ | _) a b h
    · cases a
      cases b
      cases h
    · cases a
  have : HasPullback (X := WalkingParallelPair.zero) (Y := WalkingParallelPair.zero)
      (Z := WalkingParallelPair.one) WalkingParallelPairHom.left WalkingParallelPairHom.right :=
    hT.hasPullback (U := WalkingParallelPair.one)
      ⟨PUnit, fun _ => WalkingParallelPair.zero, fun _ => WalkingParallelPairHom.left⟩
      (Set.mem_univ _) WalkingParallelPairHom.right PUnit.unit
  exact key _ _ _ pullback.condition

/-- In the category of types, the system in which a family covers `U` when each of its
members is `U` itself with the identity of `U` as its arrow is not a Grothendieck topology by
covering families. The square with the automorphism `not` of `Bool` on two sides and the
identity of `Bool` on the other two is a pullback square, so axiom (a)'s stability clause asks
the one-member family of `not` to cover `Bool`, and `not` is no identity; the other axioms hold.
Catalogue: nt-def-grothendieck-topology. -/
theorem not_isFamilyPretopology_identityFamilies :
    ¬ IsFamilyPretopology (fun U : Type => {𝒰 : CoveringFamily.{0} U |
      ∀ i, ∃ h : 𝒰.obj i = U, 𝒰.map i = eqToHom h}) := by
  intro hT
  let e : Bool ≅ Bool := Equiv.toIso ⟨not, not, Bool.not_not, Bool.not_not⟩
  have h := hT.pullback_mem (U := Bool) ⟨PUnit, fun _ => Bool, fun _ => 𝟙 Bool⟩
    (fun _ => ⟨rfl, rfl⟩) (𝟙 Bool) (fun _ => Bool) (fun _ => e.hom)
    fun _ => ⟨e.hom, IsPullback.of_horiz_isIso ⟨rfl⟩⟩
  obtain ⟨h₁, h₂⟩ := h PUnit.unit
  cases h₁
  have h₃ := congrArg (fun f : Bool ⟶ Bool => f true) h₂
  simp [e] at h₃

/-- In the category of types, the system in which a family covers when it has at most two
members (among any three indices two are equal) is not a Grothendieck topology by covering
families. The two-member family of the identity of the one-point type, composed with itself,
has four members, so axiom (b) fails; the other axioms hold.
Catalogue: nt-def-grothendieck-topology. -/
theorem not_isFamilyPretopology_atMostTwo :
    ¬ IsFamilyPretopology (fun U : Type => {𝒰 : CoveringFamily.{0} U |
      ∀ a b c : 𝒰.ι, a = b ∨ a = c ∨ b = c}) := by
  intro hT
  have h𝒰 : ∀ a b c : Bool, a = b ∨ a = c ∨ b = c := by decide
  have h := hT.comp_mem (U := PUnit) ⟨Bool, fun _ => PUnit, fun _ => 𝟙 PUnit⟩ h𝒰
    (fun _ => ⟨Bool, fun _ => PUnit, fun _ => 𝟙 PUnit⟩) fun _ => h𝒰
  have h₄ := h ⟨false, false⟩ ⟨false, true⟩ ⟨true, false⟩
  revert h₄
  decide

end SitesSGA4FamilySanity
