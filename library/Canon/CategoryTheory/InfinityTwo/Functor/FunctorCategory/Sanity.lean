import Canon.CategoryTheory.InfinityTwo.Basic.Widening.CheckInvertiblePoints
import Canon.CategoryTheory.InfinityTwo.Functor.FunctorCategory
import Canon.Lemmas.InfinityTwo.InternalHom
import Canon.Lemmas.InfinityTwo.ReplacementEquivalence
import Canon.Lemmas.InfinityTwo.StrictModelOfReedyFibrant

/-!
# Tests for the (∞,2)-category of functors

The simplicial object `SimplicialObject.functorTwoCategory S T` is an (∞,2)-category when `T` is
one. It has the universal property of the (∞,2)-category of functors: the maps to it from an
(∞,2)-category `X` are the maps from `S × X` to the replacement of `T`, which is equivalent to `T`
in every level. In its level `0` every edge is invertible.
-/

namespace AdditionalLemmas.InfinityTwo.Sanity

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open CategoryTheory.SimplicialObject

noncomputable section

variable {S T : SimplicialObject SSet.{u}}

/-- The replacement of `T` is equivalent to `T` in every level. -/
theorem exists_toReplacement (hT : T.IsInfinityTwoCategory) :
    ∃ c : T ⟶ replacement T, ∀ n, InfinityCat.IsEquivalence (c.app n) :=
  exists_toReplacement_isEquivalence hT.quasicategory

/-- **The functors to an (∞,2)-category form an (∞,2)-category.** -/
theorem isInfinityTwoCategory_functorTwoCategory (hT : T.IsInfinityTwoCategory) :
    (functorTwoCategory S T).IsInfinityTwoCategory := by
  obtain ⟨c, hc⟩ := exists_toReplacement hT
  have h := isStrictModel_of_isEquivalence hT (isReedyFibrant_replacement hT.quasicategory) c hc
  exact (h.isBifibrant.internalHom S).withSpaceOfObjects.isInfinityTwoCategory

/-- The inclusion of the part with a space of objects. -/
def withSpaceOfObjectsι (E : SimplicialObject SSet.{u}) : withSpaceOfObjects E ⟶ E where
  app n := (invertibleAtObjects E n).ι
  naturality _ _ θ := Subcomplex.lift_ι _ (range_le_invertibleAtObjects E θ)

/-- A map from a simplicial object with a space of objects factors through the part with a space of
objects. -/
theorem existsUnique_lift_withSpaceOfObjects {X E : SimplicialObject SSet.{u}}
    (hX : (X _⦋0⦌).KanComplex) (f : X ⟶ E) :
    ∃! g : X ⟶ withSpaceOfObjects E, g ≫ withSpaceOfObjectsι E = f := by
  have h : ∀ n, Subcomplex.range (f.app n) ≤ invertibleAtObjects E n := by
    rintro n U _ ⟨x, rfl⟩
    refine (mem_invertibleAtObjects_iff _).2 fun i e => ⟨trivial, ?_⟩
    have hx : (E.map i.op).app U ((f.app n).app U x) = (f.app _).app U ((X.map i.op).app U x) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality i.op) U) x).symm
    obtain ⟨I⟩ := isInvertibleEdge_of_kanComplex (X _⦋0⦌)
      ((X _⦋0⦌).map e.op ((X.map i.op).app U x))
    exact ⟨(I.map (f.app _)).ofEq ((NatTrans.naturality_apply _ _ _).trans (congrArg _ hx.symm))⟩
  refine ⟨⟨fun n => Subcomplex.lift (f.app n) (h n), fun n m θ => ?_⟩, ?_, ?_⟩
  · refine (cancel_mono (invertibleAtObjects E m).ι).1 ?_
    exact f.naturality θ
  · rfl
  · rintro g rfl
    rfl

/-- **The universal property.** For an (∞,2)-category `X`, every map `S × X ⟶ T`, to the replacement
of `T`, comes from exactly one map from `X` to the (∞,2)-category of functors. -/
theorem existsUnique_map_functorTwoCategory {X : SimplicialObject SSet.{u}}
    (hX : X.IsInfinityTwoCategory) (g : S ⊗ X ⟶ replacement T) :
    ∃! f : X ⟶ functorTwoCategory S T,
      S ◁ (f ≫ withSpaceOfObjectsι _) ≫ evaluation S (replacement T) = g := by
  obtain ⟨f, hf, hf'⟩ := existsUnique_lift_withSpaceOfObjects hX.kanComplex_zero
    (internalHomEquiv S (replacement T) X g)
  refine ⟨f, ?_, fun f₁ h₁ => hf' f₁ ?_⟩
  · dsimp only
    rw [whiskerLeft_evaluation, Equiv.symm_apply_eq]
    exact hf
  · dsimp only at h₁ ⊢
    rwa [whiskerLeft_evaluation, Equiv.symm_apply_eq] at h₁

/-- A triangle with invertible sides has only invertible edges. -/
theorem mem_isoCore_two {X : SSet.{u}} {σ : X _⦋2⦌} (h : ∀ i, X.IsInvertibleEdge (X.δ i σ)) :
    σ ∈ X.isoCore.obj (op ⦋2⦌) := by
  intro f
  refine ⟨trivial, ?_⟩
  by_cases hf : Function.Injective f.toOrderHom
  · have := (SimplexCategory.mono_iff_injective (f := f)).2 hf
    obtain ⟨i, rfl⟩ := SimplexCategory.eq_δ_of_mono f
    exact h i
  · obtain ⟨i, g, rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective f hf
    rw [op_comp, Functor.map_comp_apply]
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨(Edge.InvStruct.invStructId (X.map g.op σ)).ofEq rfl⟩

/-- In the core every edge is invertible. -/
theorem isInvertibleEdge_isoCore {X : SSet.{u}} (e : (X.isoCore : SSet.{u}) _⦋1⦌) :
    (X.isoCore : SSet.{u}).IsInvertibleEdge e := by
  obtain ⟨-, h⟩ := e.2 (𝟙 _)
  rw [op_id, Functor.map_id_apply] at h
  obtain ⟨I⟩ := h
  have he : X.IsInvertibleEdge e.1 := ⟨I⟩
  have hI : X.IsInvertibleEdge I.inv.edge := ⟨I.invStructInv.ofEq rfl⟩
  have hid : ∀ x, X.IsInvertibleEdge (X.σ 0 x) := fun x => ⟨(Edge.InvStruct.invStructId x).ofEq rfl⟩
  let a : (X.isoCore : SSet.{u}) _⦋2⦌ := ⟨I.homInvId.simplex, mem_isoCore_two fun i => by
    fin_cases i
    · exact I.homInvId.d₀ ▸ hI
    · exact I.homInvId.d₁ ▸ hid _
    · exact I.homInvId.d₂ ▸ he⟩
  let b : (X.isoCore : SSet.{u}) _⦋2⦌ := ⟨I.invHomId.simplex, mem_isoCore_two fun i => by
    fin_cases i
    · exact I.invHomId.d₀ ▸ he
    · exact I.invHomId.d₁ ▸ hid _
    · exact I.invHomId.d₂ ▸ hI⟩
  exact ⟨{
    inv := Edge.mk ((X.isoCore : SSet.{u}).δ 0 a)
      (Subtype.ext ((congrArg (X.δ 1) I.homInvId.d₀).trans I.inv.src_eq))
      (Subtype.ext ((congrArg (X.δ 0) I.homInvId.d₀).trans I.inv.tgt_eq))
    homInvId := Edge.CompStruct.mk a (Subtype.ext I.homInvId.d₂) rfl (Subtype.ext I.homInvId.d₁)
    invHomId := Edge.CompStruct.mk b (Subtype.ext (I.invHomId.d₂.trans I.homInvId.d₀.symm))
      (Subtype.ext I.invHomId.d₀) (Subtype.ext I.invHomId.d₁) }⟩

/-- **In the level `0` every edge is invertible:** it consists of the functors and of the
equivalences between them. -/
theorem isInvertibleEdge_functorTwoCategory_zero (e : ((functorTwoCategory S T) _⦋0⦌) _⦋1⦌) :
    ((functorTwoCategory S T) _⦋0⦌).IsInvertibleEdge e := by
  let E := internalHom S (replacement T)
  have h : (E _⦋0⦌).isoCore ≤ invertibleAtObjects E (op ⦋0⦌) := fun U σ hσ =>
    (mem_invertibleAtObjects_iff σ).2 fun i => by
      rw [Subsingleton.elim i (𝟙 _), op_id, E.map_id]
      exact hσ
  have he : e.1 ∈ (E _⦋0⦌).isoCore.obj (op ⦋1⦌) := by
    have := (mem_invertibleAtObjects_iff e.1).1 e.2 (𝟙 _)
    rwa [op_id, E.map_id] at this
  obtain ⟨I⟩ := isInvertibleEdge_isoCore ⟨e.1, he⟩
  exact ⟨(I.map (Subcomplex.homOfLE h)).ofEq rfl⟩

end

end AdditionalLemmas.InfinityTwo.Sanity
