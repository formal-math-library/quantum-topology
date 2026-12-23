import Canon.AlgebraicGeometry.IndCoh.UnitalStructure.CorrespondenceSpace
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

namespace ComplementaryLemmas.CorrespondenceSpace

open CategoryTheory Limits AlgebraicGeometry

/-- A lift of `∅ ⊆ x'` restricts to a lift of `∅ ⊆ x` in two ways, as the first factor of
`∅ ⊆ x ⊆ x'` and through the factorization; they agree. -/
theorem corrProj_eq_compFst {P : Type} [DecidableEq P] (T : UnitalCorrespondenceSpace P Type)
    {x x' : Finset P} (h : x ≤ x') :
    T.corrProj (homOfLE x.empty_subset) (homOfLE x'.empty_subset) le_rfl h
        (Finset.empty_inter _).le = T.compFst (homOfLE x.empty_subset) (homOfLE h) := by
  have key := T.corrProj_compFst (homOfLE x.empty_subset) (𝟙 x) (homOfLE x.empty_subset)
    (homOfLE h) le_rfl le_rfl h (Finset.empty_inter _).le Finset.inter_subset_left
    (Finset.empty_inter _).le
  rwa [T.compFst_id, T.corrProj_refl, Category.comp_id, Category.comp_id] at key

variable (P : Type) [DecidableEq P] (G : Type)

/-- The functions on `S' ∖ S`. -/
abbrev Fn (S S' : Finset P) : Type := {v // v ∈ S' ∧ v ∉ S} → G

/-- `T_x` is a point and `T^{all+}_{x⊆x'}` is the set of functions on `x' ∖ x` with values in `G`;
for `x ⊆ x' ⊆ x''` two functions are glued. -/
def functionSpace : UnitalCorrespondenceSpace P Type where
  obj _ := PUnit
  isTerminalEmpty := IsTerminal.ofUniqueHom (fun _ => TypeCat.ofHom fun _ => .unit) fun _ _ =>
    ConcreteCategory.hom_ext _ _ fun _ => rfl
  proj _ := 𝟙 _
  proj_refl _ := rfl
  proj_trans _ _ := rfl
  isLimitFactor _ _ _ := BinaryFan.IsLimit.mk _ (fun f _ => f) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  corr {S S'} _ := Fn P G S S'
  small _ := TypeCat.ofHom fun _ => .unit
  big _ := TypeCat.ofHom fun _ => .unit
  corrId S :=
    { hom := TypeCat.ofHom fun _ => .unit
      inv := TypeCat.ofHom fun _ v => absurd v.2.1 v.2.2
      hom_inv_id := ConcreteCategory.hom_ext _ _ fun _ => funext fun v => absurd v.2.1 v.2.2
      inv_hom_id := rfl }
  small_id _ := rfl
  big_id _ := rfl
  compFst _ g := TypeCat.ofHom fun φ v => φ ⟨v.1, leOfHom g v.2.1, v.2.2⟩
  compSnd f _ := TypeCat.ofHom fun φ v => φ ⟨v.1, v.2.1, fun h => v.2.2 (leOfHom f h)⟩
  isPullback {S₀ S₁ S₂} f g := by
    refine (Types.isPullback_iff _ _ _ _).2 ⟨rfl, fun φ ψ h => funext fun v => ?_,
      fun φ ψ _ => ⟨fun v => if h : v.1 ∈ S₁ then φ ⟨v.1, h, v.2.2⟩ else ψ ⟨v.1, v.2.1, h⟩,
        funext fun v => dif_pos v.2.1, funext fun v => dif_neg v.2.2⟩⟩
    by_cases hv : v.1 ∈ S₁
    · exact congrFun h.1 ⟨v.1, hv, v.2.2⟩
    · exact congrFun h.2 ⟨v.1, v.2.1, hv⟩
  small_comp _ _ := rfl
  big_comp _ _ := rfl
  corrProj _ _ _ hA' hBA := TypeCat.ofHom fun φ v =>
    φ ⟨v.1, hA' v.2.1, fun h => v.2.2 (hBA (Finset.mem_inter.2 ⟨h, v.2.1⟩))⟩
  corrProj_refl _ := rfl
  corrProj_trans _ _ _ _ _ _ _ _ _ := rfl
  corrProj_small _ _ _ _ _ := rfl
  corrProj_big _ _ _ _ _ := rfl
  isLimitCorrFactor {S S' T T'} hS hT h' := BinaryFan.IsLimit.mk _
    (fun f g => TypeCat.ofHom fun z v => if h : v.1 ∈ S' then
        f z ⟨v.1, h, fun hS => v.2.2 (Finset.mem_union_left _ hS)⟩
      else g z ⟨v.1, (Finset.mem_union.1 v.2.1).resolve_left h,
        fun hT => v.2.2 (Finset.mem_union_right _ hT)⟩)
    (fun f g => ConcreteCategory.hom_ext _ _ fun z => funext fun v => dif_pos v.2.1)
    (fun f g => ConcreteCategory.hom_ext _ _ fun z => funext fun v =>
      dif_neg (Finset.disjoint_right.1 h' v.2.1))
    (fun f g m h₁ h₂ => by
      refine ConcreteCategory.hom_ext _ _ fun z => funext fun v => ?_
      by_cases h : v.1 ∈ S'
      · simp only [TypeCat.ofHom_apply, h, dite_true]
        exact congrFun (types_congr_hom h₁ z)
          ⟨v.1, h, fun hS => v.2.2 (Finset.mem_union_left _ hS)⟩
      · simp only [TypeCat.ofHom_apply, h, dite_false]
        exact congrFun (types_congr_hom h₂ z) ⟨v.1, (Finset.mem_union.1 v.2.1).resolve_left h,
          fun hT => v.2.2 (Finset.mem_union_right _ hT)⟩)

end ComplementaryLemmas.CorrespondenceSpace
