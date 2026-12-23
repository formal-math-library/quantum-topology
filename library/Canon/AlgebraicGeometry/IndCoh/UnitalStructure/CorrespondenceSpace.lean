import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.Data.Finset.Disjoint
import Mathlib.Data.Finset.Lattice.Basic

universe u v₁ u₁

open CategoryTheory Limits

namespace AlgebraicGeometry

variable (P : Type u) [DecidableEq P] (C : Type u₁) [Category.{v₁} C]

/-- A factorization space `x ↦ T_x` with a unital-in-correspondences structure, over the
finite subsets `x` of a set `P` of points. Only single finite sets are considered, where the source
has families of them (`S`-points of `Ran`).

`T_∅` is terminal; the projections `T_{S'} → T_S` for `S ⊆ S'` are functorial and exhibit
`T_{S ∪ T}` as `T_S × T_T` for disjoint `S`, `T`, as in `UnitalFactorizationSpace`.

The correspondences are `T_x ← T^{all+}_{x⊆x'} → T_{x'}` (C.60)–(C.61), with unit
`T^{all+}_{x⊆x} ≃ T_x`, under which both legs are the identity, and composition
`T^{all+}_{x⊆x''} ≃ T^{all+}_{x⊆x'} ×_{T_{x'}} T^{all+}_{x'⊆x''}`, compatible with the legs, unital
and associative: `x ↦ T_x` is a functor to correspondences (Remark C.10.2).

They live on the factorization: there are projections `T^{all+}_{B⊆B'} → T^{all+}_{A⊆A'}` onto the
sub-configurations (`A' ⊆ B'`, `A = B ∩ A'`), functorial and compatible with `pr_small`, `pr_big`
and composition, such that for `S ⊆ S'`, `T ⊆ T'`, `S'`, `T'` disjoint,
`T^{all+}_{S∪T ⊆ S'∪T'} ≃ T^{all+}_{S⊆S'} × T^{all+}_{T⊆T'}`; so both factorizations are
commutative and associative.
See more: glc-ii-kac-moody-fle, §C.12.6, p. 340.
Catalogue: rt-con-unital-structure-qcoh-co-unital-correspondences-structure-vi. -/
structure UnitalCorrespondenceSpace where
  /-- `x ↦ T_x`. -/
  obj : Finset P → C
  /-- `T_∅` is a point. -/
  isTerminalEmpty : IsTerminal (obj ∅)
  /-- The projection `T_{S'} → T_S`, `S ⊆ S'`. -/
  proj {S S' : Finset P} (h : S ≤ S') : obj S' ⟶ obj S
  /-- The projection along `S ⊆ S` is the identity. -/
  proj_refl (S : Finset P) : proj (le_refl S) = 𝟙 _
  /-- The projections compose: `T_{S₃} → T_{S₂} → T_{S₁}` is the projection `T_{S₃} → T_{S₁}`. -/
  proj_trans {S₁ S₂ S₃ : Finset P} (h₁ : S₁ ≤ S₂) (h₂ : S₂ ≤ S₃) :
    proj h₂ ≫ proj h₁ = proj (h₁.trans h₂)
  /-- For disjoint `S`, `T`, the projections exhibit `T_{S ∪ T}` as `T_S × T_T`. -/
  isLimitFactor (S T : Finset P) (h : Disjoint S T) :
    IsLimit (BinaryFan.mk (proj (show S ≤ S ∪ T from Finset.subset_union_left))
      (proj (show T ≤ S ∪ T from Finset.subset_union_right)))
  /-- The correspondence `T^{all+}_{x⊆x'}`. -/
  corr {S S' : Finset P} (f : S ⟶ S') : C
  /-- `pr_small : T^{all+}_{x⊆x'} → T_x`. -/
  small {S S' : Finset P} (f : S ⟶ S') : corr f ⟶ obj S
  /-- `pr_big : T^{all+}_{x⊆x'} → T_{x'}`. -/
  big {S S' : Finset P} (f : S ⟶ S') : corr f ⟶ obj S'
  /-- The unit: `T^{all+}_{x⊆x} ≃ T_x`. -/
  corrId (S : Finset P) : corr (𝟙 S) ≅ obj S
  /-- Under `corrId`, `pr_small` along `x ⊆ x` is the identity. -/
  small_id (S : Finset P) : small (𝟙 S) = (corrId S).hom
  /-- Under `corrId`, `pr_big` along `x ⊆ x` is the identity. -/
  big_id (S : Finset P) : big (𝟙 S) = (corrId S).hom
  /-- The projection `T^{all+}_{x⊆x''} → T^{all+}_{x⊆x'}`. -/
  compFst {S₀ S₁ S₂ : Finset P} (f : S₀ ⟶ S₁) (g : S₁ ⟶ S₂) : corr (f ≫ g) ⟶ corr f
  /-- The projection `T^{all+}_{x⊆x''} → T^{all+}_{x'⊆x''}`. -/
  compSnd {S₀ S₁ S₂ : Finset P} (f : S₀ ⟶ S₁) (g : S₁ ⟶ S₂) : corr (f ≫ g) ⟶ corr g
  /-- Composition: `T^{all+}_{x⊆x''} ≃ T^{all+}_{x⊆x'} ×_{T_{x'}} T^{all+}_{x'⊆x''}`. -/
  isPullback {S₀ S₁ S₂ : Finset P} (f : S₀ ⟶ S₁) (g : S₁ ⟶ S₂) :
    IsPullback (compFst f g) (compSnd f g) (big f) (small g)
  /-- `pr_small` of the composite factors through `T^{all+}_{x⊆x'}`. -/
  small_comp {S₀ S₁ S₂ : Finset P} (f : S₀ ⟶ S₁) (g : S₁ ⟶ S₂) :
    small (f ≫ g) = compFst f g ≫ small f
  /-- `pr_big` of the composite factors through `T^{all+}_{x'⊆x''}`. -/
  big_comp {S₀ S₁ S₂ : Finset P} (f : S₀ ⟶ S₁) (g : S₁ ⟶ S₂) :
    big (f ≫ g) = compSnd f g ≫ big g
  /-- Composing with the identity of `x'` does nothing: for `x ⊆ x' ⊆ x'` the projection to
  `T^{all+}_{x⊆x'}` is the identity. -/
  compFst_id {S S' : Finset P} (f : S ⟶ S') : compFst f (𝟙 S') = 𝟙 (corr f) := by intros; rfl
  /-- Composing with the identity of `x` does nothing: for `x ⊆ x ⊆ x'` the projection to
  `T^{all+}_{x⊆x'}` is the identity. -/
  compSnd_id {S S' : Finset P} (f : S ⟶ S') : compSnd (𝟙 S) f = 𝟙 (corr f) := by intros; rfl
  /-- Triple composites do not depend on the bracketing: the projection to the first factor. -/
  compFst_assoc {S₀ S₁ S₂ S₃ : Finset P} (f : S₀ ⟶ S₁) (g : S₁ ⟶ S₂) (h : S₂ ⟶ S₃) :
    compFst (f ≫ g) h ≫ compFst f g = compFst f (g ≫ h) := by intros; rfl
  /-- Triple composites do not depend on the bracketing: the projection to the middle factor. -/
  compFst_compSnd {S₀ S₁ S₂ S₃ : Finset P} (f : S₀ ⟶ S₁) (g : S₁ ⟶ S₂) (h : S₂ ⟶ S₃) :
    compFst (f ≫ g) h ≫ compSnd f g = compSnd f (g ≫ h) ≫ compFst g h := by intros; rfl
  /-- Triple composites do not depend on the bracketing: the projection to the last factor. -/
  compSnd_assoc {S₀ S₁ S₂ S₃ : Finset P} (f : S₀ ⟶ S₁) (g : S₁ ⟶ S₂) (h : S₂ ⟶ S₃) :
    compSnd f (g ≫ h) ≫ compSnd g h = compSnd (f ≫ g) h := by intros; rfl
  /-- The projection `T^{all+}_{B⊆B'} → T^{all+}_{A⊆A'}` onto a sub-configuration: `A ⊆ B`,
  `A' ⊆ B'`, `B ∩ A' ⊆ A` (so `A = B ∩ A'`). -/
  corrProj {A A' B B' : Finset P} (f : A ⟶ A') (g : B ⟶ B') (hA : A ≤ B) (hA' : A' ≤ B')
    (hBA : B ∩ A' ≤ A) : corr g ⟶ corr f
  /-- The projection of `T^{all+}_{A⊆A'}` onto itself is the identity. -/
  corrProj_refl {A A' : Finset P} (f : A ⟶ A') :
    corrProj f f (le_refl A) (le_refl A') Finset.inter_subset_left = 𝟙 _
  /-- The projections compose: `T^{all+}_{D⊆D'} → T^{all+}_{B⊆B'} → T^{all+}_{A⊆A'}` is the
  projection `T^{all+}_{D⊆D'} → T^{all+}_{A⊆A'}`. -/
  corrProj_trans {A A' B B' D D' : Finset P} (f : A ⟶ A') (g : B ⟶ B') (k : D ⟶ D')
    (hA : A ≤ B) (hA' : A' ≤ B') (hBA : B ∩ A' ≤ A) (hB : B ≤ D) (hB' : B' ≤ D')
    (hDB : D ∩ B' ≤ B) :
    corrProj g k hB hB' hDB ≫ corrProj f g hA hA' hBA =
      corrProj f k (hA.trans hB) (hA'.trans hB') (fun _ hx => hBA (Finset.mem_inter.2
        ⟨hDB (Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hx).1, hA' (Finset.mem_inter.1 hx).2⟩),
          (Finset.mem_inter.1 hx).2⟩))
  /-- `pr_small` is compatible with the projections: `T^{all+}_{B⊆B'} → T^{all+}_{A⊆A'} → T_A` is
  `T^{all+}_{B⊆B'} → T_B → T_A`. -/
  corrProj_small {A A' B B' : Finset P} (f : A ⟶ A') (g : B ⟶ B') (hA : A ≤ B) (hA' : A' ≤ B')
    (hBA : B ∩ A' ≤ A) : corrProj f g hA hA' hBA ≫ small f = small g ≫ proj hA
  /-- `pr_big` is compatible with the projections: `T^{all+}_{B⊆B'} → T^{all+}_{A⊆A'} → T_{A'}` is
  `T^{all+}_{B⊆B'} → T_{B'} → T_{A'}`. -/
  corrProj_big {A A' B B' : Finset P} (f : A ⟶ A') (g : B ⟶ B') (hA : A ≤ B) (hA' : A' ≤ B')
    (hBA : B ∩ A' ≤ A) : corrProj f g hA hA' hBA ≫ big f = big g ≫ proj hA'
  /-- Composition is compatible with the projections onto sub-configurations, first factor. -/
  corrProj_compFst {A A' A'' B B' B'' : Finset P} (f : A ⟶ A') (f' : A' ⟶ A'') (g : B ⟶ B')
    (g' : B' ⟶ B'') (hA : A ≤ B) (hA' : A' ≤ B') (hA'' : A'' ≤ B'') (h : B ∩ A' ≤ A)
    (h' : B' ∩ A'' ≤ A') (h'' : B ∩ A'' ≤ A) :
    corrProj (f ≫ f') (g ≫ g') hA hA'' h'' ≫ compFst f f' =
      compFst g g' ≫ corrProj f g hA hA' h := by intros; rfl
  /-- Composition is compatible with the projections onto sub-configurations, second factor. -/
  corrProj_compSnd {A A' A'' B B' B'' : Finset P} (f : A ⟶ A') (f' : A' ⟶ A'') (g : B ⟶ B')
    (g' : B' ⟶ B'') (hA : A ≤ B) (hA' : A' ≤ B') (hA'' : A'' ≤ B'') (h : B ∩ A' ≤ A)
    (h' : B' ∩ A'' ≤ A') (h'' : B ∩ A'' ≤ A) :
    corrProj (f ≫ f') (g ≫ g') hA hA'' h'' ≫ compSnd f f' =
      compSnd g g' ≫ corrProj f' g' hA' hA'' h' := by intros; rfl
  /-- Factorization: for `S ⊆ S'`, `T ⊆ T'`, `S'`, `T'` disjoint, the projections exhibit
  `T^{all+}_{S∪T ⊆ S'∪T'}` as `T^{all+}_{S⊆S'} × T^{all+}_{T⊆T'}`. -/
  isLimitCorrFactor {S S' T T' : Finset P} (hS : S ≤ S') (hT : T ≤ T') (h' : Disjoint S' T') :
    IsLimit (BinaryFan.mk
      (corrProj (homOfLE hS) (homOfLE (Finset.union_subset_union hS hT))
        Finset.subset_union_left Finset.subset_union_left fun _ hx =>
          (Finset.mem_union.1 (Finset.mem_inter.1 hx).1).resolve_right fun hxT =>
            Finset.disjoint_left.1 h' (Finset.mem_inter.1 hx).2 (hT hxT))
      (corrProj (homOfLE hT) (homOfLE (Finset.union_subset_union hS hT))
        Finset.subset_union_right Finset.subset_union_right fun _ hx =>
          (Finset.mem_union.1 (Finset.mem_inter.1 hx).1).resolve_left fun hxS =>
            Finset.disjoint_left.1 h' (hS hxS) (Finset.mem_inter.1 hx).2))

end AlgebraicGeometry
