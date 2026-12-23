import Canon.CategoryTheory.Limits.Shapes.Reflexive
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Ring.Rat
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackCone
import Mathlib.CategoryTheory.Monad.Algebra
import Mathlib.Data.PNat.Basic

namespace CategoryTheory

namespace Limits

namespace ReflexiveSanity

open Simplicial

universe v v₁ v₂ u u₁ u₂

/-- Agreement with EKMM's use: for any object `B` of any category `C`, the forgetful functor
from objects under `B` to `C` preserves connected colimits. For the empty diagram it fails: the
initial object under `B` is `𝟙 B`.

Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §2.
See more: Stacks Project, Tag 04AR.
Catalogue: ht-def-connected-colimit. -/
theorem under_forget_preservesConnectedColimits {C : Type u} [Category.{v} C] (B : C) :
    PreservesConnectedColimits (Under.forget B) :=
  ⟨fun _ _ _ => inferInstance⟩

/-- A constant functor `C ⥤ D` at an object `Z` preserves connected colimits: a connected
diagram that is constant at `Z` (with identity maps) has colimit `Z`. Nonemptiness is used:
over the empty category the colimit would be initial, not `Z`.

Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §2.
See more: Stacks Project, Tag 04AR.
Catalogue: ht-def-connected-colimit. -/
theorem const_preservesConnectedColimits {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] (Z : D) : PreservesConnectedColimits ((Functor.const C).obj Z) := by
  refine ⟨fun J _ _ => ⟨fun {K} => ⟨fun {c} _ => ⟨?_⟩⟩⟩⟩
  have hconst (s : Cocone (K ⋙ (Functor.const C).obj Z)) (j j' : J) : s.ι.app j = s.ι.app j' :=
    constant_of_preserves_morphisms (α := Z ⟶ s.pt) (fun j => s.ι.app j)
      (fun j₁ j₂ f => by
        simpa only [Functor.comp_obj, Functor.const_obj_obj, Functor.comp_map,
          Functor.const_obj_map, Category.id_comp] using (s.w f).symm) j j'
  exact
    { desc := fun s => s.ι.app (Classical.arbitrary J)
      fac := fun s j => by
        simpa only [Functor.comp_obj, Functor.const_obj_obj, Functor.mapCocone_pt,
          Functor.mapCocone_ι_app, Functor.const_obj_map, Category.id_comp] using
          hconst s (Classical.arbitrary J) j
      uniq := fun s m hm => by
        simpa only [Functor.mapCocone_pt, Functor.const_obj_obj, Functor.comp_obj,
          Functor.mapCocone_ι_app, Functor.const_obj_map, Category.id_comp] using
          hm (Classical.arbitrary J) }

/-- The monotone map `s ↦ {* | s = Set.univ}` from subsets of `Bool` to subsets of `Unit`. -/
def allOrNothing : Set Bool → Set Unit := fun s => {_u | s = Set.univ}

/-- `allOrNothing` is monotone. -/
theorem allOrNothing_monotone : Monotone allOrNothing := by
  intro s t hst u hu
  change s = Set.univ at hu
  change t = Set.univ
  exact Set.eq_univ_of_univ_subset (hu ▸ hst)

/-- Non-instance: the functor of posets `Set Bool ⥤ Set Unit` given by the monotone map
`s ↦ {* | s = Set.univ}` does not preserve connected colimits. It does not preserve the
pushout `{true} ∪ {false} = Set.univ` of `{true} ⊇ ∅ ⊆ {false}` (a colimit over the connected,
non-filtered category `WalkingSpan`): the images of `∅`, `{true}` and `{false}` are all `∅`.

Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §2.
See more: Stacks Project, Tag 04AR.
Catalogue: ht-def-connected-colimit. -/
theorem not_preservesConnectedColimits_allOrNothing :
    ¬ PreservesConnectedColimits allOrNothing_monotone.functor := by
  intro h
  let f : (∅ : Set Bool) ⟶ {true} := homOfLE (Set.empty_subset _)
  let g : (∅ : Set Bool) ⟶ {false} := homOfLE (Set.empty_subset _)
  let c : PushoutCocone f g :=
    PushoutCocone.mk (W := Set.univ) (homOfLE (Set.subset_univ _)) (homOfLE (Set.subset_univ _))
      (Subsingleton.elim _ _)
  have hc : IsColimit c := PushoutCocone.IsColimit.mk _
    (fun s => homOfLE fun b _ => by
      cases b
      · exact leOfHom s.inr rfl
      · exact leOfHom s.inl rfl)
    (fun _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _)
    (fun _ _ _ _ => Subsingleton.elim _ _)
  have hF := isColimitOfPreserves allOrNothing_monotone.functor hc
  have hnot (j : WalkingSpan) : (span f g).obj j ≠ Set.univ := by
    intro hj
    rcases j with _ | _ | _
    · exact Set.empty_ne_univ hj
    · have h' : ({true} : Set Bool) = Set.univ := hj
      have := Set.eq_univ_iff_forall.mp h' false
      simp only [Set.mem_singleton_iff, Bool.false_eq_true] at this
    · have h' : ({false} : Set Bool) = Set.univ := hj
      have := Set.eq_univ_iff_forall.mp h' true
      simp only [Set.mem_singleton_iff, Bool.true_eq_false] at this
  let s : Cocone (span f g ⋙ allOrNothing_monotone.functor) :=
    { pt := (∅ : Set Unit)
      ι :=
        { app := fun j => homOfLE fun _ hu => hnot j hu
          naturality := fun _ _ _ => Subsingleton.elim _ _ } }
  have hle := leOfHom (hF.desc s)
  exact hle (show () ∈ allOrNothing Set.univ from rfl)

/-- Size: a functor `F : C ⥤ D` that preserves connected colimits preserves colimits of every
connected shape `J` whose objects and morphisms live in the universe `v₁` of the morphisms of
`C`, not merely of shapes in the smallest universe.

Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §2.
See more: Stacks Project, Tag 04AR.
Catalogue: ht-def-connected-colimit. -/
theorem preservesColimitsOfShape_of_preservesConnectedColimits {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) [PreservesConnectedColimits F]
    (J : Type v₁) [SmallCategory J] [IsConnected J] : PreservesColimitsOfShape J F :=
  inferInstance

/-- The positive integers ordered by divisibility form a directed set (take `k = i * j`).

Original citation: Milne, Class Field Theory, p. 55.
See more: Friedl, Algebraic topology I-VI, §25.1, Examples (5); Miller, Lectures on Algebraic
Topology, Example 23.3.
Catalogue: ht-def-filtered-poset. -/
theorem pnat_dvd_isDirected : IsDirected ℕ+ (· ∣ ·) :=
  ⟨fun i j => ⟨i * j, dvd_mul_right i j, dvd_mul_left j i⟩⟩

/-- For a monad `S` on `C`, a functor `F : C ⥤ D` with a unital right `S`-action
`ρ : F S ⟶ F`, and an `S`-algebra `R`, the pair `F(a), ρ_R : F S R ⇉ F R` defining the monadic
tensor product `F ⊗_S R` is reflexive, with common section `F(η_R)`.

Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition 6.5.
See more: Mandell, Operads and operadic algebras in homotopy theory, arXiv:1912.13047, §6, after
  Proposition 6.2.
Catalogue: ht-def-reflexive-coequalizer. -/
theorem isReflexivePair_monadicTensor {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] (S : Monad C) (F : C ⥤ D) (ρ : (S : C ⥤ C) ⋙ F ⟶ F)
    (hρ : ∀ X : C, F.map (S.η.app X) ≫ ρ.app X = 𝟙 (F.obj X)) (R : S.Algebra) :
    IsReflexivePair (F.map R.a) (ρ.app R.A) :=
  IsReflexivePair.mk' (F.map (S.η.app R.A)) (by rw [← F.map_comp, R.unit, F.map_id]) (hρ R.A)

/-- In the augmented simplex category `Δ₊`, the added object `[-1] = ∅` is initial
(a unique arrow `∅ → [n]` for every `n`), `[0]` is terminal (a unique arrow `[m] → [0]` for
every `m`), and no object `[n]` of `Δ` maps to `[-1]`.

See more: Schwede, Symmetric spectra, §3, unnumbered (p. 429, prose).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 2.3.13.
See more: Riehl–Verity, Infinity category theory from scratch, §2.2, paragraph after Theorem 2.2.11;
Lurie, Kerodon, Remark 10.1.1.11; Ramero, ∞-Categories and Homotopical Algebra.
Original citation: Riehl, Categorical Homotopy Theory, §17.1.
See more: Lurie, Kerodon, Remark 10.2.1.11 (tag 04R1).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.2.1.
See more: Riehl–Verity, Infinity category theory from scratch, §2.2, paragraph after Theorem 2.2.11;
Lurie, Kerodon, Remark 10.1.1.11; Ramero, ∞-Categories and Homotopical Algebra.
See more: Gepner–Heine–Street–Roberts, Notation 3.3.15.
See more: Kock, Frobenius algebras and 2D topological quantum field theories (notes), §3.2.1.
Catalogue: ht-def-augmented-simplex-category. -/
theorem augmentedSimplexCategory_initial_terminal :
    Nonempty (IsInitial (WithInitial.star : AugmentedSimplexCategory)) ∧
      Nonempty (IsTerminal (WithInitial.of ⦋0⦌ : AugmentedSimplexCategory)) ∧
      ∀ n : ℕ, IsEmpty ((WithInitial.of ⦋n⦌ : AugmentedSimplexCategory) ⟶ WithInitial.star) := by
  refine ⟨⟨WithInitial.starInitial⟩, ⟨IsTerminal.ofUniqueHom (fun X => ?_) ?_⟩,
    fun n => ⟨fun f => (f : PEmpty).elim⟩⟩
  · rcases X with X | _
    · exact (SimplexCategory.isTerminalZero.from X : X ⟶ ⦋0⦌)
    · exact PUnit.unit
  · rintro (X | _) m
    · exact SimplexCategory.isTerminalZero.hom_ext (m : X ⟶ ⦋0⦌) _
    · rfl

/-- Inhabitant: the forgetful functor `Under (CommRingCat.of ℚ) ⥤ CommRingCat` from commutative
`ℚ`-algebras to commutative rings preserves connected colimits (EKMM's example: the forgetful
functor from objects under `R` creates connected colimits). It is not a functor preserving all
colimits: the initial object under `ℚ` is `ℚ` itself, which is not initial in `CommRingCat`.

Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §2.
See more: Stacks Project, Tag 04AR.
Catalogue: ht-def-connected-colimit. -/
theorem underRat_forget_prepWitness :
    PreservesConnectedColimitsOfSize.{0, 0} (Under.forget (CommRingCat.of ℚ)) :=
  ⟨fun _ _ _ => inferInstance⟩

/-- Agreement: `AugmentedSimplexCategory` is `Δ₊` as the source defines it. Its objects are
`[-1] = WithInitial.star` and the `[n] = {0, …, n}`, `n ≥ 0`; the morphisms `[m] ⟶ [n]` are the
weakly monotone maps `Fin (m + 1) → Fin (n + 1)`; `Δ` sits inside as a full subcategory
(`AugmentedSimplexCategory.inclusion` is full and faithful); `[-1]` is initial and receives no
morphism from any `[n]`, `n ≥ 0`.

See more: Schwede, Symmetric spectra, §3, unnumbered (p. 429, prose).
Catalogue: ht-def-augmented-simplex-category. -/
theorem augmentedSimplexCategory_agreement :
    (∀ X : AugmentedSimplexCategory, X = WithInitial.star ∨ ∃ n : ℕ, X = WithInitial.of ⦋n⦌) ∧
      (∀ m n : ℕ, Nonempty
        (((WithInitial.of ⦋m⦌ : AugmentedSimplexCategory) ⟶ WithInitial.of ⦋n⦌) ≃
          (Fin (m + 1) →o Fin (n + 1)))) ∧
      AugmentedSimplexCategory.inclusion.Full ∧ AugmentedSimplexCategory.inclusion.Faithful ∧
      Nonempty (IsInitial (WithInitial.star : AugmentedSimplexCategory)) ∧
      ∀ n : ℕ, IsEmpty ((WithInitial.of ⦋n⦌ : AugmentedSimplexCategory) ⟶ WithInitial.star) := by
  refine ⟨?_, fun m n => ⟨?_⟩, inferInstance, inferInstance, ⟨WithInitial.starInitial⟩,
    fun n => ⟨fun f => (f : PEmpty).elim⟩⟩
  · rintro (X | _)
    · exact Or.inr ⟨X.len, congrArg WithInitial.of (SimplexCategory.mk_len X).symm⟩
    · exact Or.inl rfl
  · exact
      { toFun := fun f => SimplexCategory.Hom.toOrderHom (f : ⦋m⦌ ⟶ ⦋n⦌)
        invFun := fun g => (SimplexCategory.Hom.mk g : ⦋m⦌ ⟶ ⦋n⦌)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }

/-- Agreement: a `ColimitCocone F` exists exactly when there is an object `X` and a natural
transformation `κ : F ⟶ const X` that is initial among natural transformations from `F` to
constant functors: every `τ : F ⟶ const Y` factors as `κ ≫ const h` for a unique `h : X ⟶ Y`.

See more: Schwede, Symmetric spectra, Introduction, unnumbered (Limits and colimits).
Catalogue: ht-def-colimit-of-a-functor. -/
theorem colimitCocone_agreement {J : Type u₁} [Category.{v₁} J] {C : Type u₂} [Category.{v₂} C]
    (F : J ⥤ C) :
    Nonempty (ColimitCocone F) ↔ ∃ (X : C) (κ : F ⟶ (Functor.const J).obj X),
      ∀ (Y : C) (τ : F ⟶ (Functor.const J).obj Y),
        ∃! h : X ⟶ Y, κ ≫ (Functor.const J).map h = τ := by
  constructor
  · rintro ⟨c⟩
    refine ⟨c.cocone.pt, c.cocone.ι, fun Y τ => ⟨c.isColimit.desc ⟨Y, τ⟩, ?_, ?_⟩⟩
    · ext j
      exact c.isColimit.fac ⟨Y, τ⟩ j
    · intro h hh
      exact c.isColimit.uniq ⟨Y, τ⟩ h fun j => congrArg (fun t => NatTrans.app t j) hh
  · rintro ⟨X, κ, hκ⟩
    refine ⟨⟨⟨X, κ⟩,
      { desc := fun s => (hκ s.pt s.ι).exists.choose
        fac := fun s j => ?_
        uniq := fun s m hm => ?_ }⟩⟩
    · exact congrArg (fun t => NatTrans.app t j) (hκ s.pt s.ι).exists.choose_spec
    · refine (hκ s.pt s.ι).unique ?_ (hκ s.pt s.ι).exists.choose_spec
      ext j
      exact hm j

/-- Agreement: for a functor `G : A ⥤ C`, `End G` is the type of natural self-transformations
`G ⟶ G`, and its monoid (`End.monoid`) has unit the identity transformation and product the
composition of natural transformations, `(α * β)_a = α_a ∘ β_a`.

See more: Schwede, Symmetric spectra, Exercise E.I.59, unnumbered introductory paragraph.
Catalogue: ht-def-endomorphism-monoid-of-a-functor. -/
theorem endMonoid_agreement {A : Type u₁} [SmallCategory A] {C : Type u₂} [Category.{v₂} C]
    (G : A ⥤ C) :
    End G = NatTrans G G ∧ (∀ a : A, NatTrans.app (1 : End G) a = 𝟙 (G.obj a)) ∧
      ∀ (α β : End G) (a : A), NatTrans.app (α * β) a = NatTrans.app β a ≫ NatTrans.app α a :=
  ⟨rfl, fun _ => rfl, fun _ _ _ => rfl⟩

/-- Agreement: `IsDirectedOrder P` holds for a partial order `P` exactly when every pair
`α, β ∈ P` has an upper bound `γ` (`α ≤ γ` and `β ≤ γ`).

See more: Miller, Lectures on Algebraic Topology, Definition 23.2; Lurie, Higher Topos Theory,
arXiv:math/0608040.
Catalogue: ht-def-filtered-poset. -/
theorem isDirectedOrder_agreement {P : Type u} [PartialOrder P] :
    IsDirectedOrder P ↔ ∀ α β : P, ∃ γ, α ≤ γ ∧ β ≤ γ :=
  ⟨fun h => h.directed, fun h => ⟨h⟩⟩

/-- Agreement: a `PartialOrder` on `P` is a reflexive, antisymmetric, transitive relation `≤`,
and every such relation `r` is the `≤` of a `PartialOrder`; in the category of the poset
(`Preorder.smallCategory`) there is a morphism `x ⟶ y` exactly when `x ≤ y`, and at most one.

See more: Schwede, Symmetric spectra, §2, unnumbered (p. 423, prose).
Catalogue: ht-def-partially-ordered-set. -/
theorem partialOrder_agreement {P : Type u} [PartialOrder P] :
    ((∀ x : P, x ≤ x) ∧ (∀ x y : P, x ≤ y → y ≤ x → x = y) ∧
      (∀ x y z : P, x ≤ y → y ≤ z → x ≤ z)) ∧
    (∀ r : P → P → Prop, (∀ x, r x x) → (∀ x y, r x y → r y x → x = y) →
      (∀ x y z, r x y → r y z → r x z) →
        ∃ o : PartialOrder P, ∀ x y, o.le x y ↔ r x y) ∧
    ∀ x y : P, (Nonempty (x ⟶ y) ↔ x ≤ y) ∧ Subsingleton (x ⟶ y) := by
  refine ⟨⟨le_refl, fun _ _ => le_antisymm, fun _ _ _ => le_trans⟩, ?_,
    fun x y => ⟨⟨fun ⟨f⟩ => leOfHom f, fun h => ⟨homOfLE h⟩⟩, inferInstance⟩⟩
  intro r hr ha ht
  let o : PartialOrder P :=
    { le := r
      lt := fun x y => r x y ∧ ¬(r y x)
      le_refl := hr
      le_trans := ht
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      le_antisymm := ha }
  exact ⟨o, fun _ _ => Iff.rfl⟩

/-- Agreement: the pair `f, g : A ⟶ B` is reflexive (`IsReflexivePair f g`) exactly when it has
a common section `s : B ⟶ A`, `s ≫ f = 𝟙 B = s ≫ g`.

Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition 6.5.
See more: Mandell, Operads and operadic algebras in homotopy theory, arXiv:1912.13047, §6, after
  Proposition 6.2.
Catalogue: ht-def-reflexive-coequalizer. -/
theorem isReflexivePair_agreement {C : Type u₁} [Category.{v₁} C] {A B : C} (f g : A ⟶ B) :
    IsReflexivePair f g ↔ ∃ s : B ⟶ A, s ≫ f = 𝟙 B ∧ s ≫ g = 𝟙 B :=
  ⟨fun h => h.common_section', fun h => ⟨h⟩⟩

end ReflexiveSanity

end Limits

end CategoryTheory
