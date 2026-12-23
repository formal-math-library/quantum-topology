import Canon.AlgebraicTopology.ModelCategory.Monoidal
import Mathlib.CategoryTheory.LiftingProperties.PushoutProduct
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Monoidal.Types.Basic

universe v u

open CategoryTheory
open Limits MonoidalCategory
open HomotopicalAlgebra

namespace CategoryTheory

variable {𝒞 : Type u} [Category.{v} 𝒞]

/-- Test (HSS 3.3.6): the pair `(a, b)` has the lifting property exactly when its corner map
`C⟨a, b⟩` is surjective. -/
theorem hasLiftingProperty_iff_surjective_cornerMap {P Q M N : 𝒞} (a : P ⟶ Q) (b : M ⟶ N) :
    HasLiftingProperty a b ↔ Function.Surjective (cornerMap a b) := by
  constructor
  · intro lifts ⟨⟨u, w⟩, comm⟩
    have square : CommSq u a b w := ⟨comm⟩
    refine ⟨square.lift, Subtype.ext ?_⟩
    exact Prod.ext square.fac_left square.fac_right
  · intro onto
    refine ⟨fun {u w} square ↦ ?_⟩
    obtain ⟨filler, hfiller⟩ := onto ⟨(u, w), square.w⟩
    exact ⟨⟨⟨filler, congrArg (fun z ↦ z.1.1) hfiller, congrArg (fun z ↦ z.1.2) hfiller⟩⟩⟩

/-- Degenerate case: the corner map `C⟨𝟙 P, b⟩` of an identity is bijective, since a square from
`𝟙 P` to `b` is filled by its top edge and by nothing else. -/
theorem bijective_cornerMap_id {P M N : 𝒞} (b : M ⟶ N) :
    Function.Bijective (cornerMap (𝟙 P) b) := by
  constructor
  · intro s t same
    have tops := congrArg (fun z ↦ z.1.1) same
    simpa [cornerMap] using tops
  · intro ⟨⟨u, w⟩, comm⟩
    refine ⟨u, Subtype.ext (Prod.ext (Category.id_comp u) ?_)⟩
    exact comm.trans (Category.id_comp w)

namespace MonoidalCategory.Arrow

variable [MonoidalCategory 𝒞] {K L : 𝒞}

/-- Degenerate case `n = 0`: `j^{□0}` goes from an initial object to the unit `𝟙_ 𝒞`. -/
theorem iteratedPushoutProduct_zero (j : K ⟶ L)
    [HasColimit (puncturedPushoutProductCube j 0)] :
    Nonempty (IsInitial (iteratedPushoutProduct j 0).left) ∧
      (iteratedPushoutProduct j 0).right = 𝟙_ 𝒞 := by
  -- there is no proper subset of `Fin 0`, so the punctured cube is empty
  have absurdVertex : ∀ T : {T : Finset (Fin 0) // T ≠ Finset.univ}, False :=
    fun T ↦ T.2 (Finset.ext fun k ↦ k.elim0)
  refine ⟨⟨IsInitial.ofUniqueHom
    (fun W ↦ colimit.desc (puncturedPushoutProductCube j 0)
      { pt := W
        ι := { app := fun T ↦ (absurdVertex T).elim
               naturality := fun T ↦ (absurdVertex T).elim } })
    (fun _ _ ↦ colimit.hom_ext fun T ↦ (absurdVertex T).elim)⟩, by rfl⟩

/-- `n = 2`: at a subset `S` the cube `K²(j)` has the product, bracketed to the left and starting
from `𝟙_ 𝒞`, with `L` in the positions belonging to `S` and `K` in the others. This fixes both the
restriction along `Fin.castSucc` and the position of `j` in the recursion. -/
theorem pushoutProductCube_two_obj (j : K ⟶ L) :
    (pushoutProductCube j 2).obj ∅ = (𝟙_ 𝒞 ⊗ K) ⊗ K ∧
      (pushoutProductCube j 2).obj {0} = (𝟙_ 𝒞 ⊗ L) ⊗ K ∧
      (pushoutProductCube j 2).obj {1} = (𝟙_ 𝒞 ⊗ K) ⊗ L ∧
      (pushoutProductCube j 2).obj Finset.univ = (𝟙_ 𝒞 ⊗ L) ⊗ L := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [pushoutProductCube]

/-- `n = 1`: in the arrow category, `j^{□1}` is isomorphic to `j` itself. -/
theorem nonempty_iteratedPushoutProduct_one_iso (j : K ⟶ L)
    [HasColimit (puncturedPushoutProductCube j 1)] :
    Nonempty (iteratedPushoutProduct j 1 ≅ Arrow.mk j) := by
  -- the only proper subset of `Fin 1` is the empty one
  have onlyEmpty : ∀ T : Finset (Fin 1), T ≠ Finset.univ → T = ∅ := by
    intro T proper
    by_contra filled
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 filled
    exact proper (Finset.eq_univ_iff_forall.2 fun y ↦ by rwa [Subsingleton.elim y x])
  let base : {T : Finset (Fin 1) // T ≠ Finset.univ} :=
    ⟨∅, Finset.univ_nonempty.ne_empty.symm⟩
  let isLast : IsTerminal base := IsTerminal.ofUniqueHom
    (fun T ↦ homOfLE (show T.1 ≤ ∅ from (onlyEmpty T.1 T.2).le))
    (fun _ _ ↦ Subsingleton.elim _ _)
  refine ⟨Arrow.isoMk
    (colimit.isoColimitCocone
      ⟨_, colimitOfDiagramTerminal isLast (puncturedPushoutProductCube j 1)⟩ ≪≫ λ_ K)
    (λ_ L) ?_⟩
  apply colimit.hom_ext
  rintro ⟨T, proper⟩
  obtain rfl := onlyEmpty T proper
  have atSource : colimit.ι (puncturedPushoutProductCube j 1) base ≫
      (colimit.isoColimitCocone
        ⟨_, colimitOfDiagramTerminal isLast (puncturedPushoutProductCube j 1)⟩).hom =
      𝟙 (𝟙_ 𝒞) ⊗ₘ 𝟙 K :=
    colimit.isoColimitCocone_ι_hom _ _
  have atEdge : colimit.ι (puncturedPushoutProductCube j 1) base ≫
      (iteratedPushoutProduct j 1).hom = 𝟙 (𝟙_ 𝒞) ⊗ₘ j :=
    colimit.ι_desc _ _
  have slide :
      ((𝟙 (𝟙_ 𝒞) ⊗ₘ 𝟙 K) ≫ (λ_ K).hom) ≫ j = (𝟙 (𝟙_ 𝒞) ⊗ₘ j) ≫ (λ_ L).hom := by
    simp
  exact (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ j) (Category.assoc _ _ _).symm).trans <|
    (congrArg (fun z ↦ (z ≫ (λ_ K).hom) ≫ j) atSource).trans <|
    slide.trans <|
    (congrArg (· ≫ (λ_ L).hom) atEdge.symm).trans (Category.assoc _ _ _)

/-- `n = 2`: `∅` indexes a vertex of the punctured 2-cube, on which `j^{□2}` is the map
`(𝟙_ ⊗ K) ⊗ K ⟶ (𝟙_ ⊗ L) ⊗ L` that the cube assigns to `∅ ⊆ {0, 1}`. -/
theorem ι_iteratedPushoutProduct_two_empty (j : K ⟶ L)
    [HasColimit (puncturedPushoutProductCube j 2)] :
    colimit.ι (puncturedPushoutProductCube j 2) ⟨∅, by decide⟩ ≫
        (iteratedPushoutProduct j 2).hom =
      (pushoutProductCube j 2).map (homOfLE (Finset.subset_univ _) :
        (∅ : Finset (Fin 2)) ⟶ Finset.univ) := by
  unfold iteratedPushoutProduct
  refine colimit.ι_desc _ _

/-- `n = 2`: `{0}` indexes a vertex of the punctured 2-cube, on which `j^{□2}` is the map
`(𝟙_ ⊗ L) ⊗ K ⟶ (𝟙_ ⊗ L) ⊗ L` that the cube assigns to `{0} ⊆ {0, 1}`. -/
theorem ι_iteratedPushoutProduct_two_zero (j : K ⟶ L)
    [HasColimit (puncturedPushoutProductCube j 2)] :
    colimit.ι (puncturedPushoutProductCube j 2) ⟨{0}, by decide⟩ ≫
        (iteratedPushoutProduct j 2).hom =
      (pushoutProductCube j 2).map (homOfLE (Finset.subset_univ _) :
        ({0} : Finset (Fin 2)) ⟶ Finset.univ) := by
  unfold iteratedPushoutProduct
  refine colimit.ι_desc _ _

/-- `n = 2`: `{1}` indexes a vertex of the punctured 2-cube, on which `j^{□2}` is the map
`(𝟙_ ⊗ K) ⊗ L ⟶ (𝟙_ ⊗ L) ⊗ L` that the cube assigns to `{1} ⊆ {0, 1}`. -/
theorem ι_iteratedPushoutProduct_two_one (j : K ⟶ L)
    [HasColimit (puncturedPushoutProductCube j 2)] :
    colimit.ι (puncturedPushoutProductCube j 2) ⟨{1}, by decide⟩ ≫
        (iteratedPushoutProduct j 2).hom =
      (pushoutProductCube j 2).map (homOfLE (Finset.subset_univ _) :
        ({1} : Finset (Fin 2)) ⟶ Finset.univ) := by
  unfold iteratedPushoutProduct
  refine colimit.ι_desc _ _

end MonoidalCategory.Arrow

end CategoryTheory

namespace HomotopicalAlgebra

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞] [ModelCategory 𝒞]

/-- The pushout-product `a □ b` of a trivial cofibration `a` with a cofibration `b` is a trivial
cofibration. -/
theorem MonoidalModelCategory.trivialCofibration_pushoutProduct [MonoidalModelCategory 𝒞]
    {K L M N : 𝒞} (a : K ⟶ L) (b : M ⟶ N)
    [Cofibration a] [WeakEquivalence a] [Cofibration b] :
    trivialCofibrations 𝒞 (Arrow.mk a □ Arrow.mk b).hom := by
  obtain ⟨cof, weq⟩ := MonoidalModelCategory.isLeftQuillenBifunctor_tensor (C := 𝒞) a b
    inferInstance inferInstance
  exact (mem_trivialCofibrations_iff _).2 ⟨cof, weq (Or.inl inferInstance)⟩

/-- For a cofibration `a` and a trivial fibration `q` in a closed monoidal model category, the
pullback-power `Hom□(a, q)` is again a trivial fibration (HSS 5.3.3). -/
theorem MonoidalModelCategory.trivialFibration_pullbackHom [MonoidalClosed 𝒞]
    [MonoidalModelCategory 𝒞] {K L M N : 𝒞} (a : K ⟶ L) (q : M ⟶ N)
    [Cofibration a] [Fibration q] [WeakEquivalence q] :
    trivialFibrations 𝒞 (Opposite.op (Arrow.mk a) ⋔ Arrow.mk q).hom := by
  rw [← cofibrations_rlp]
  intro S T t ht
  have tcof : Cofibration t := ⟨ht⟩
  -- pass to the adjoint lifting problem, of `a □ t` against `q`
  have boxCof : Cofibration (Arrow.mk a □ Arrow.mk t).hom :=
    (MonoidalModelCategory.isLeftQuillenBifunctor_tensor (C := 𝒞) a t inferInstance tcof).1
  refine Arrow.PushoutProduct.hasLiftingProperty_mk_iff.1 ?_
  infer_instance

/-- For a cofibration `a` and a fibration `q` in a closed monoidal model category, the
pullback-power `Hom□(a, q)` is again a fibration (HSS 5.3.3). -/
theorem MonoidalModelCategory.fibration_pullbackHom
    [MonoidalClosed 𝒞] [MonoidalModelCategory 𝒞] {K L M N : 𝒞} (a : K ⟶ L) (q : M ⟶ N)
    [Cofibration a] [Fibration q] :
    fibrations 𝒞 (Opposite.op (Arrow.mk a) ⋔ Arrow.mk q).hom := by
  rw [← trivialCofibrations_rlp]
  intro S T t ht
  obtain ⟨tcof, tweq⟩ := (mem_trivialCofibrations_iff t).1 ht
  obtain ⟨cof, weq⟩ := MonoidalModelCategory.isLeftQuillenBifunctor_tensor (C := 𝒞) a t
    inferInstance inferInstance
  -- pass to the adjoint lifting problem, where `a □ t` is a trivial cofibration
  have boxCof : Cofibration (Arrow.mk a □ Arrow.mk t).hom := cof
  have boxWeq : WeakEquivalence (Arrow.mk a □ Arrow.mk t).hom := weq (Or.inr inferInstance)
  refine Arrow.PushoutProduct.hasLiftingProperty_mk_iff.1 ?_
  infer_instance

/-- Degenerate case: cofibrant objects of a closed braided monoidal model category are closed under
the tensor product. One takes the pushout-product of `⊥ ⟶ M` and `⊥ ⟶ N`; its source is initial
because tensoring with an object, on either side, preserves the initial object. -/
theorem MonoidalModelCategory.isCofibrant_tensorObj [MonoidalClosed 𝒞] [BraidedCategory 𝒞]
    [MonoidalModelCategory 𝒞] (M N : 𝒞) [IsCofibrant M] [IsCofibrant N] :
    IsCofibrant (M ⊗ N) := by
  have initBoth : IsInitial ((⊥_ 𝒞) ⊗ (⊥_ 𝒞)) :=
    IsInitial.isInitialObj (tensorLeft (⊥_ 𝒞)) _ initialIsInitial
  have initM : IsInitial (M ⊗ ⊥_ 𝒞) :=
    IsInitial.isInitialObj (tensorLeft M) _ initialIsInitial
  have initN : IsInitial ((⊥_ 𝒞) ⊗ N) :=
    (IsInitial.isInitialObj (tensorLeft N) _ initialIsInitial).ofIso (β_ N (⊥_ 𝒞))
  have initSource : IsInitial (Arrow.mk (initial.to M) □ Arrow.mk (initial.to N)).left :=
    IsInitial.ofUniqueHom
      (fun W ↦ pushout.desc (initM.to W) (initN.to W) (initBoth.hom_ext _ _))
      (fun W r ↦ pushout.hom_ext (initM.hom_ext _ _) (initN.hom_ext _ _))
  rw [isCofibrant_iff_of_isInitial _ initSource]
  exact (MonoidalModelCategory.isLeftQuillenBifunctor_tensor (C := 𝒞)
    (initial.to M) (initial.to N) inferInstance inferInstance).1

end HomotopicalAlgebra

namespace CategoryTheory.MonoidalCategory

namespace Arrow

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞]

/-- Mathlib agreement (HSS 5.3.1): for `a : P ⟶ Q` and `b : M ⟶ N`, the arrow `op a ⋔ b` given by
Mathlib's `pullbackHom` is the pullback-power of HSS,
`Hom□(a, b) : Hom(Q, M) ⟶ Hom(P, M) ×_{Hom(P, N)} Hom(Q, N)`. Its target is the pullback of
`b_* : Hom(P, M) ⟶ Hom(P, N)` along `a^* : Hom(Q, N) ⟶ Hom(P, N)`, and its two components are
`a^* : Hom(Q, M) ⟶ Hom(P, M)` and `b_* : Hom(Q, M) ⟶ Hom(Q, N)`.
Catalogue: ht-def-pullback-power. -/
theorem pullbackHom_agreement [HasPullbacks 𝒞] [MonoidalClosed 𝒞] {P Q M N : 𝒞}
    (a : P ⟶ Q) (b : M ⟶ N) :
    (pullbackHom.obj (Opposite.op (Arrow.mk a))).obj (Arrow.mk b) =
      Arrow.mk (pullback.lift ((MonoidalClosed.pre a).app M) ((ihom Q).map b)
        ((MonoidalClosed.pre a).naturality b).symm :
          (ihom Q).obj M ⟶ pullback ((ihom P).map b) ((MonoidalClosed.pre a).app N)) :=
  rfl

/-- Mathlib agreement (HSS 5.3.1, MMSS (5.14)): for `a : K ⟶ L` and `b : M ⟶ N`, the arrow `a □ b`
given by Mathlib's `pushoutProduct` is `L ⊗ M ⊔_{K ⊗ M} K ⊗ N ⟶ L ⊗ N`. Its source is the pushout
of `a ▷ M` and `K ◁ b`, and it restricts to `L ◁ b` and `a ▷ N` on the two summands.
Catalogue: ht-def-pullback-power. -/
theorem pushoutProduct_agreement [HasPushouts 𝒞] {K L M N : 𝒞} (a : K ⟶ L) (b : M ⟶ N) :
    (pushoutProduct.obj (Arrow.mk a)).obj (Arrow.mk b) =
      Arrow.mk (pushout.desc (L ◁ b) (a ▷ N) (whisker_exchange a b).symm :
        pushout (a ▷ M) (K ◁ b) ⟶ L ⊗ N) :=
  rfl

end Arrow

end CategoryTheory.MonoidalCategory

namespace HomotopicalAlgebra

noncomputable section

namespace TruncTypePrep

/-- Injections of types lift against surjections. -/
theorem types_hasLiftingProperty {S T E D : Type} (m : S ⟶ T) (q : E ⟶ D)
    (inj : Function.Injective m) (onto : Function.Surjective q) : HasLiftingProperty m q := by
  classical
  -- on the image of `m` the top edge decides; elsewhere choose preimages under `q`
  refine ⟨fun {u w} square => ⟨⟨CommSq.LiftStruct.mk (TypeCat.ofHom fun t =>
      if h : (∃ s, m s = t) then u h.choose else Function.surjInv onto (w t)) ?_ ?_⟩⟩⟩
  · ext s
    have inImage : ∃ s', m s' = m s := ⟨s, rfl⟩
    simp [inj inImage.choose_spec]
  · ext t
    by_cases ht : ∃ s, m s = t
    · obtain ⟨s, rfl⟩ := ht
      have inImage : ∃ s', m s' = m s := ⟨s, rfl⟩
      simpa [inj inImage.choose_spec] using ConcreteCategory.congr_hom square.w s
    · simp [dif_neg ht, Function.surjInv_eq]

/-- A map whose target is the empty type lifts against any map at all. -/
theorem types_hasLiftingProperty_of_isEmpty {S T E D : Type} (m : S ⟶ T) (q : E ⟶ D)
    [IsEmpty T] : HasLiftingProperty m q := by
  refine ⟨fun _ => ⟨⟨CommSq.LiftStruct.mk (TypeCat.ofHom fun t => isEmptyElim t) ?_ ?_⟩⟩⟩
  · ext s
    exact isEmptyElim (m s)
  · ext t
    exact isEmptyElim t

/-- The weak equivalences for the (−1)-truncated model structure on `Type`. A map
`S ⟶ T` is one when `S` and `T` are both nonempty or both empty. -/
abbrev truncWeakEquivalences :
    CategoryWithWeakEquivalences Type :=
  ⟨fun S T _ => (Nonempty S ↔ Nonempty T)⟩

/-- The fibrations for the (−1)-truncated model structure. A map is one when its source is
empty or it is surjective. -/
abbrev truncFibrations :
    CategoryWithFibrations Type :=
  ⟨fun S _ m => IsEmpty S ∨ Function.Surjective m⟩

/-- The cofibrations for the (−1)-truncated model structure, namely the injective maps. -/
abbrev truncCofibrations :
    CategoryWithCofibrations Type := ⟨MorphismProperty.monomorphisms Type⟩

attribute [local instance] truncWeakEquivalences
attribute [local instance] truncFibrations
attribute [local instance] truncCofibrations

/-- What it means to be a weak equivalence in the (−1)-truncated structure. -/
theorem trunc_weakEquivalences_iff {S T : Type} (m : S ⟶ T) :
    weakEquivalences Type m ↔ (Nonempty S ↔ Nonempty T) :=
  Iff.rfl

/-- What it means to be a fibration in the (−1)-truncated structure. -/
theorem trunc_fibrations_iff {S T : Type} (m : S ⟶ T) :
    fibrations Type m ↔ IsEmpty S ∨ Function.Surjective m :=
  Iff.rfl

/-- Being a cofibration in the (−1)-truncated structure amounts to being injective. -/
theorem trunc_cofibrations_iff {S T : Type} (m : S ⟶ T) :
    cofibrations Type m ↔ Function.Injective m :=
  mono_iff_injective m

/-- Trivial fibrations of the (−1)-truncated structure are surjective. -/
theorem trunc_surjective_of_trivialFibration {S T : Type} (m : S ⟶ T)
    (triv : trivialFibrations Type m) : Function.Surjective m := by
  obtain ⟨fib, weq⟩ := triv
  rcases (trunc_fibrations_iff m).1 fib with void | onto
  · intro t
    obtain ⟨s⟩ := ((trunc_weakEquivalences_iff m).1 weq).2 ⟨t⟩
    exact (void.false s).elim
  · exact onto

/-- Two-out-of-three holds for the weak equivalences of the (−1)-truncated structure. -/
instance trunc_twoOutOfThree :
    MorphismProperty.HasTwoOutOfThreeProperty (weakEquivalences Type) where
  comp_mem _ _ first second :=
    ⟨fun s => second.1 (first.1 s), fun t => first.2 (second.2 t)⟩
  of_postcomp _ _ second both :=
    ⟨fun s => second.2 (both.1 s), fun t => both.2 (second.1 t)⟩
  of_precomp _ _ first both :=
    ⟨fun s => both.1 (first.2 s), fun t => first.1 (both.2 t)⟩

/-- A retract of a (−1)-truncated weak equivalence is again one. -/
instance trunc_weakEquivalences_retracts :
    MorphismProperty.IsStableUnderRetracts (weakEquivalences Type) := by
  refine ⟨fun {_ _ _ _ _ _} ρ weq => ⟨?_, ?_⟩⟩
  · rintro ⟨s⟩
    obtain ⟨e⟩ := weq.1 ⟨ρ.i.left s⟩
    exact ⟨ρ.r.right e⟩
  · rintro ⟨t⟩
    obtain ⟨e⟩ := weq.2 ⟨ρ.i.right t⟩
    exact ⟨ρ.r.left e⟩

/-- A retract of a (−1)-truncated fibration is again one. -/
instance trunc_fibrations_retracts :
    MorphismProperty.IsStableUnderRetracts (fibrations Type) := by
  refine ⟨fun {_ _ _ _ _ _} ρ fib => ?_⟩
  rcases fib with void | onto
  · exact Or.inl ⟨fun s => void.false (ρ.i.left s)⟩
  · refine Or.inr fun t => ?_
    obtain ⟨e, he⟩ := onto (ρ.i.right t)
    refine ⟨ρ.r.left e, ?_⟩
    have square := ConcreteCategory.congr_hom ρ.r.w e
    have back := ConcreteCategory.congr_hom ρ.retract_right t
    simp only [Arrow.mk_hom, ConcreteCategory.comp_apply] at square back
    rw [square, he, back]
    rfl

/-- A retract of a (−1)-truncated cofibration is again one, as for all monomorphisms. -/
instance trunc_cofibrations_retracts :
    MorphismProperty.IsStableUnderRetracts (cofibrations Type) := by
  change (MorphismProperty.monomorphisms Type).IsStableUnderRetracts
  infer_instance

/-- Helper (CM4a): every trivial cofibration has the left lifting property against every
fibration. -/
theorem trunc_cm4a {S T E D : Type} (m : S ⟶ T) (q : E ⟶ D)
    [Cofibration m] [WeakEquivalence m] [Fibration q] :
    HasLiftingProperty m q := by
  have inhabited := (trunc_weakEquivalences_iff m).1 (mem_weakEquivalences m)
  rcases (trunc_fibrations_iff q).1 (mem_fibrations q) with void | onto
  · refine ⟨fun {top bot} square => ?_⟩
    -- a point of `T` would give one of `S`, and then one of the empty type `E`
    have noTarget : IsEmpty T := by
      refine ⟨fun t => ?_⟩
      obtain ⟨s⟩ := inhabited.2 ⟨t⟩
      exact void.false (top s)
    have lifts := types_hasLiftingProperty_of_isEmpty m q
    exact lifts.sq_hasLift square
  · exact types_hasLiftingProperty m q ((trunc_cofibrations_iff m).1 (mem_cofibrations m)) onto

/-- Helper (CM4b): every cofibration has the left lifting property against every trivial
fibration. -/
theorem trunc_cm4b {S T E D : Type} (m : S ⟶ T) (q : E ⟶ D)
    [Cofibration m] [Fibration q] [WeakEquivalence q] :
    HasLiftingProperty m q :=
  types_hasLiftingProperty m q
    ((trunc_cofibrations_iff m).1 (mem_cofibrations m))
    (trunc_surjective_of_trivialFibration q ⟨mem_fibrations q, mem_weakEquivalences q⟩)

/-- Helper (CM5a): each map `S ⟶ T` factors through `S ⊕ (S × T)` as a trivial cofibration and
then a fibration. -/
instance trunc_cm5a :
    (trivialCofibrations Type).HasFactorization (fibrations Type) :=
  ⟨fun {S T} m => by
    refine ⟨⟨S ⊕ (S × T), TypeCat.ofHom Sum.inl,
      TypeCat.ofHom (Sum.elim (fun s => m s) (fun z => z.2)), by ext; rfl, ⟨?_, ?_⟩, ?_⟩⟩
    · exact (trunc_cofibrations_iff _).2 Sum.inl_injective
    · refine ⟨fun ⟨s⟩ => ⟨Sum.inl s⟩, ?_⟩
      rintro ⟨s | z⟩
      · exact ⟨s⟩
      · exact ⟨z.1⟩
    · rcases isEmpty_or_nonempty S with void | ⟨⟨base⟩⟩
      · exact Or.inl ⟨fun e => e.elim (fun s => void.false s) (fun z => void.false z.1)⟩
      · exact Or.inr fun t => ⟨Sum.inr (base, t), rfl⟩⟩

/-- Helper (CM5b): each map `S ⟶ T` factors through `S ⊕ T` as a cofibration and then a trivial
fibration. -/
instance trunc_cm5b :
    (cofibrations Type).HasFactorization (trivialFibrations Type) :=
  ⟨fun {S T} m => by
    refine ⟨⟨S ⊕ T, TypeCat.ofHom Sum.inl, TypeCat.ofHom (Sum.elim (fun s => m s) id),
      by ext; rfl, ?_, ⟨?_, ?_⟩⟩⟩
    · exact (trunc_cofibrations_iff _).2 Sum.inl_injective
    · exact Or.inr fun t => ⟨Sum.inr t, rfl⟩
    · exact ⟨fun ⟨e⟩ => ⟨Sum.elim (fun s => m s) id e⟩, fun ⟨t⟩ => ⟨Sum.inr t⟩⟩⟩

/-- The model category `Type` with its (−1)-truncated structure. Cofibrations are the
injections, a map `S ⟶ T` is a weak equivalence when `Nonempty S ↔ Nonempty T`, and the
fibrations are the surjections together with the maps whose source is empty. -/
abbrev truncModelCategory :
    ModelCategory Type :=
  { cm4a := trunc_cm4a, cm4b := trunc_cm4b }

attribute [local instance]
  truncModelCategory

/-- The pushout-product of injections, on the level of elements. If `Q` is covered by
`L × M` and `K × N`, glued along `K × M`, then the map `Q → L × N` induced by injections
`f₁` and `f₂` is injective. -/
theorem pushoutProduct_injective_aux {K L M N Q : Type}
    {f₁ : K → L} {f₂ : M → N} {inl : L × M → Q} {inr : K × N → Q} {corner : Q → L × N}
    (onLeft : ∀ z, corner (inl z) = (z.1, f₂ z.2))
    (onRight : ∀ z, corner (inr z) = (f₁ z.1, z.2))
    (glue : ∀ z : K × M, inl (f₁ z.1, z.2) = inr (z.1, f₂ z.2))
    (cover : ∀ t, (∃ z, inl z = t) ∨ ∃ z, inr z = t)
    (inj₁ : Function.Injective f₁) (inj₂ : Function.Injective f₂) :
    Function.Injective corner := by
  intro s t same
  rcases cover s with ⟨⟨l, m⟩, rfl⟩ | ⟨⟨k, n⟩, rfl⟩
  · rcases cover t with ⟨⟨l', m'⟩, rfl⟩ | ⟨⟨k', n'⟩, rfl⟩
    · simp only [onLeft, Prod.mk.injEq] at same
      rw [same.1, inj₂ same.2]
    · simp only [onLeft, onRight, Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      exact glue (k', m)
  · rcases cover t with ⟨⟨l', m'⟩, rfl⟩ | ⟨⟨k', n'⟩, rfl⟩
    · simp only [onLeft, onRight, Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      exact (glue (k, m')).symm
    · simp only [onRight, Prod.mk.injEq] at same
      rw [inj₁ same.1, same.2]

/-- Injections in `Type` have an injective pushout-product with respect to `×`. -/
theorem curriedTensor_injective_ι {K L M N : Type} {a : K ⟶ L} {b : M ⟶ N}
    (box : (curriedTensor Type).PushoutObjObj a b)
    (injA : Function.Injective a) (injB : Function.Injective b) :
    Function.Injective box.ι :=
  pushoutProduct_injective_aux
    (f₁ := a) (f₂ := b) (inl := box.inl) (inr := box.inr)
    (fun z => ConcreteCategory.congr_hom box.inl_ι z)
    (fun z => ConcreteCategory.congr_hom box.inr_ι z)
    (fun z => ConcreteCategory.congr_hom box.isPushout.w z)
    (Types.eq_or_eq_of_isPushout box.isPushout) injA injB

/-- The pushout-product condition for `×` and the (−1)-truncated model structure on
`Type`. Injections have an injective pushout-product, and if one of the two is a weak equivalence
then the source of the pushout-product is nonempty exactly when its target is. -/
theorem trunc_pushoutProduct : IsLeftQuillenBifunctor (curriedTensor Type) := by
  intro K L M N a b cofA cofB
  have injA := (trunc_cofibrations_iff a).1 (mem_cofibrations a)
  have injB := (trunc_cofibrations_iff b).1 (mem_cofibrations b)
  refine ⟨?_, fun oneWeq => ?_⟩
  · exact (cofibration_iff _).2
      ((trunc_cofibrations_iff _).2 (curriedTensor_injective_ι _ injA injB))
  · let box := Functor.PushoutObjObj.ofHasPushout (curriedTensor Type) a b
    rw [weakEquivalence_iff]
    refine (trunc_weakEquivalences_iff _).2 ⟨fun ⟨z⟩ => ⟨box.ι z⟩, fun ⟨t⟩ => ?_⟩
    let pair : L × N := t
    rcases oneWeq with weqA | weqB
    · obtain ⟨k⟩ := ((trunc_weakEquivalences_iff a).1 (mem_weakEquivalences a)).2 ⟨pair.1⟩
      exact ⟨box.inr ((k, pair.2) : K × N)⟩
    · obtain ⟨m⟩ := ((trunc_weakEquivalences_iff b).1 (mem_weakEquivalences b)).2 ⟨pair.2⟩
      exact ⟨box.inl ((pair.1, m) : L × M)⟩

end TruncTypePrep

end

section TruncType

open TruncTypePrep

attribute [local instance]
  truncWeakEquivalences truncFibrations
  truncCofibrations truncModelCategory

/-- A nontrivial example of a monoidal model category (Hovey–Shipley–Smith, Definition 5.3.2):
`Type` with the cartesian product and the (−1)-truncated model structure of Riehl–Verity,
*Elements*, Example C.1.4. There the cofibrations are the injections, the weak equivalences are
the maps with `Nonempty X ↔ Nonempty Y`, and the fibrations are the surjections and the maps out
of `∅`; the pushout-product property holds for `×`. The model structure is not trivial, since its
homotopy category has exactly two isomorphism classes, those of `∅` and of the point.
Catalogue: ht-def-monoidal-model-category. -/
theorem truncMonoidal_prepWitness :
    MonoidalModelCategory Type := ⟨trunc_pushoutProduct⟩

end TruncType

end HomotopicalAlgebra

