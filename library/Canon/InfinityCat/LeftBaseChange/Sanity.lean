import Canon.InfinityCat.ExchangeMap.Sanity
import Canon.InfinityCat.LeftBaseChange
import Canon.Lemmas.CategoryTheory.TypeFamilyBaseChange
import Canon.Lemmas.InfinityCat.CylinderNerve

/-!
# Tests of base change for left adjoints

For nerves of categories base change for the left adjoints says that the mate of the square is an
isomorphism at every object.  For families of types over a commutative square, with the sums over
the fibres as left adjoints, it holds exactly when the square is cartesian.  It can hold for a
square that is no isomorphism, fail for one that is the identity, and it fails when the filling
does not start and end at the two composites.  Between identity functors it says that the square
itself is invertible; an inverse on one side is not enough.
-/

namespace InfinityCat.LeftBaseChangeSanity

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

open ExchangeMapSanity
open InfinityCat.AdjunctionSanity (ofAdjunction)

universe v u

variable {C D C' D' : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} C'] [Category.{v} D']
  {F : C ⥤ D} {G : D ⥤ C} {F' : C' ⥤ D'} {G' : D' ⥤ C'} (adj : F ⊣ G) (adj' : F' ⊣ G')
  (a : C ⥤ C') (b : D ⥤ D') (β : G ⋙ a ⟶ b ⋙ G')

/-- For nerves the condition is that of ordinary category theory: the mate is invertible. -/
theorem satisfiesLeftBaseChange_nerve_iff :
    SatisfiesLeftBaseChange (ofAdjunction adj) (ofAdjunction adj') (nerveQCatMap a) (nerveQCatMap b)
        (nerveHomotopy β) ↔
      ∀ c, IsIso (((mateEquiv adj adj').symm (TwoSquare.mk _ _ _ _ β)).natTrans.app c) := by
  have uniq : ∀ δ, IsExchangeMap (ofAdjunction adj) (ofAdjunction adj') (nerveQCatMap a)
      (nerveQCatMap b) δ (nerveHomotopy β) →
      δ = nerveHomotopy ((mateEquiv adj adj').symm (TwoSquare.mk _ _ _ _ β)).natTrans := by
    intro δ hδ
    obtain ⟨α, rfl⟩ : ∃ α : a ⋙ F' ⟶ F ⋙ b, δ = nerveHomotopy α :=
      ⟨_, eq_nerveHomotopy (F := a ⋙ F') (F' := F ⋙ b) δ hδ.1 hδ.2.1⟩
    have h := nerveHomotopy_injective (eq_mateEquiv_of_isExchangeMap adj adj' a b α hδ)
    refine congrArg nerveHomotopy ?_
    have e : TwoSquare.mk _ _ _ _ β = mateEquiv adj adj' (TwoSquare.mk _ _ _ _ α) :=
      TwoSquare.ext _ _ fun X => congrArg (fun t => NatTrans.app t X) h
    rw [e, Equiv.symm_apply_apply]
  have ex : IsExchangeMap (ofAdjunction adj) (ofAdjunction adj') (nerveQCatMap a) (nerveQCatMap b)
      (nerveHomotopy ((mateEquiv adj adj').symm (TwoSquare.mk _ _ _ _ β)).natTrans)
      (nerveHomotopy β) := by
    have h := isExchangeMap_mateEquiv adj adj' a b
      ((mateEquiv adj adj').symm (TwoSquare.mk _ _ _ _ β)).natTrans
    have e : ((mateEquiv adj adj') (TwoSquare.mk a F F' b
        ((mateEquiv adj adj').symm (TwoSquare.mk _ _ _ _ β)).natTrans)).natTrans = β :=
      congrArg TwoSquare.natTrans
        ((mateEquiv adj adj').apply_symm_apply (TwoSquare.mk _ _ _ _ β))
    exact cast (congrArg (fun t => IsExchangeMap (ofAdjunction adj) (ofAdjunction adj')
      (nerveQCatMap a) (nerveQCatMap b) _ (nerveHomotopy t)) e) h
  constructor
  · exact fun h => (isInvertibleTransformation_nerveHomotopy_iff _).1 (h.2 _ ex)
  · exact fun h => ⟨⟨_, ex⟩, fun δ hδ => by
      rw [uniq δ hδ]
      exact (isInvertibleTransformation_nerveHomotopy_iff _).2 h⟩

open TypeFamily in
/-- **Families of types.**  For a commutative square of types `f g' = g f'`, pullback of families
along `f` and `f'` has as left adjoints the sums `f_!` and `f'_!` over the fibres.  Base change
`f'_! g'^* ≃ g^* f_!` holds exactly when the square is cartesian. -/
theorem satisfiesLeftBaseChange_families_iff {X Y X' Y' : Type u} {f : X → Y} {g : Y' → Y}
    {f' : X' → Y'} {g' : X' → X} (h : ∀ x, f (g' x) = g (f' x)) :
    SatisfiesLeftBaseChange (ofAdjunction (sumAdjunction f)) (ofAdjunction (sumAdjunction f'))
        (nerveQCatMap (pullback g')) (nerveQCatMap (pullback g)) (nerveHomotopy (squareHom h)) ↔
      IsPullback (↾g') (↾f') (↾f) (↾g) :=
  (satisfiesLeftBaseChange_nerve_iff _ _ _ _ _).trans (isIso_mate_iff h)

/-- Between identity functors the condition says that the square itself is invertible. -/
theorem satisfiesLeftBaseChange_id_iff
    (A : Adjunction (nerveQCatMap (𝟭 C)) (nerveQCatMap (𝟭 C)))
    (A' : Adjunction (nerveQCatMap (𝟭 D)) (nerveQCatMap (𝟭 D))) (a b : C ⥤ D) (β : a ⟶ b) :
    SatisfiesLeftBaseChange A A' (nerveQCatMap a) (nerveQCatMap b) (nerveHomotopy β) ↔
      IsIso β := by
  obtain ⟨e, -, he⟩ := AdjunctionSanity.exists_adjunction_unit_counit A
  obtain ⟨e', -, he'⟩ := AdjunctionSanity.exists_adjunction_unit_counit A'
  have h : SatisfiesLeftBaseChange A A' (nerveQCatMap a) (nerveQCatMap b) (nerveHomotopy β) ↔
      SatisfiesLeftBaseChange (ofAdjunction e) (ofAdjunction e') (nerveQCatMap a) (nerveQCatMap b)
        (nerveHomotopy (show 𝟭 C ⋙ a ⟶ b ⋙ 𝟭 D from β)) := by
    simp only [SatisfiesLeftBaseChange, IsExchangeMap, he, he']
    rfl
  rw [h, satisfiesLeftBaseChange_nerve_iff, NatTrans.isIso_iff_isIso_app]
  refine forall_congr' fun c => ?_
  have h₁ : e.unit.app c ≫ e.counit.app c = 𝟙 c := e.left_triangle_components c
  have k₁ := e'.left_triangle_components (b.obj c)
  have : IsIso (e.unit.app c) :=
    ⟨_, h₁, (e.unit.naturality (e.counit.app c)).trans h₁⟩
  have : IsIso (e'.counit.app (b.obj c)) :=
    ⟨_, (e'.unit.naturality (e'.counit.app (b.obj c))).trans k₁, k₁⟩
  have mate : ((mateEquiv e e').symm (TwoSquare.mk _ _ _ _
      (show 𝟭 C ⋙ a ⟶ b ⋙ 𝟭 D from β))).natTrans.app c =
        a.map (e.unit.app c) ≫ β.app c ≫ e'.counit.app (b.obj c) := by
    simp [mateEquiv]
  rw [mate]
  exact ⟨fun i => (isIso_comp_right_iff _ _).1 ((isIso_comp_left_iff _ _).1 i),
    fun i => inferInstance⟩

/-- The successor among the maps from `ℕ` to itself has a left inverse and no inverse.  As a square
between identity functors it fails base change for the left adjoints. -/
theorem not_satisfiesLeftBaseChange_succ
    (A : Adjunction (nerveQCatMap (𝟭 PUnit.{1})) (nerveQCatMap (𝟭 PUnit.{1})))
    (A' : Adjunction (nerveQCatMap (𝟭 (SingleObj (Function.End ℕ))))
      (nerveQCatMap (𝟭 (SingleObj (Function.End ℕ)))))
    (β : (Functor.const PUnit.{1}).obj (SingleObj.star (Function.End ℕ)) ⟶
      (Functor.const PUnit.{1}).obj (SingleObj.star (Function.End ℕ)))
    (hβ : β.app PUnit.unit = (Nat.succ : Function.End ℕ)) :
    ¬ SatisfiesLeftBaseChange A A'
      (nerveQCatMap ((Functor.const PUnit.{1}).obj (SingleObj.star (Function.End ℕ))))
      (nerveQCatMap ((Functor.const PUnit.{1}).obj (SingleObj.star (Function.End ℕ))))
      (nerveHomotopy β) := by
  intro h
  have := (satisfiesLeftBaseChange_id_iff A A' _ _ β).1 h
  have e := NatTrans.congr_app (IsIso.inv_hom_id β) PUnit.unit
  rw [NatTrans.comp_app, hβ] at e
  exact Nat.succ_ne_zero _ (congrFun e 0)

/-- The counit of the least element of `{false < true}` is not invertible and satisfies base
change for the left adjoints: its mate is an identity. -/
theorem satisfiesLeftBaseChange_bottom :
    ¬ IsInvertibleTransformation (nerveHomotopy bottomAdjunction.counit) ∧
      SatisfiesLeftBaseChange (ofAdjunction bottomAdjunction)
        (ofAdjunction (Adjunction.id (C := Bool)))
        (nerveQCatMap ((Functor.const PUnit.{1}).obj false)) (nerveQCatMap (𝟭 Bool))
        (nerveHomotopy (show (Functor.const Bool).obj PUnit.unit ⋙
          (Functor.const PUnit.{1}).obj false ⟶ 𝟭 Bool ⋙ 𝟭 Bool from bottomAdjunction.counit)) := by
  refine ⟨fun h => ?_, (satisfiesLeftBaseChange_nerve_iff _ _ _ _ _).2 fun c => ?_⟩
  · have := (isInvertibleTransformation_nerveHomotopy_iff _).1 h true
    exact absurd (leOfHom (inv (bottomAdjunction.counit.app true)))
      (by decide : ¬ ((true : Bool) ≤ false))
  · exact ⟨⟨homOfLE le_rfl, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- The square of the greatest element of `{false < true}` is an identity and fails base change
for the left adjoints: at `false` the mate would be an inverse of `false < true`. -/
theorem not_satisfiesLeftBaseChange_top
    (A : Adjunction (nerveQCatMap ((Functor.const Bool).obj PUnit.unit.{1}))
      (nerveQCatMap ((Functor.const PUnit.{1}).obj true)))
    (A' : Adjunction (nerveQCatMap (𝟭 Bool)) (nerveQCatMap (𝟭 Bool))) :
    ¬ SatisfiesLeftBaseChange A A' (nerveQCatMap (𝟭 Bool))
      (nerveQCatMap ((Functor.const PUnit.{1}).obj true))
      (nerveHomotopy (𝟙 ((Functor.const PUnit.{1}).obj true ⋙ 𝟭 Bool))) := by
  rintro ⟨⟨d, hd⟩, h⟩
  obtain ⟨δ, rfl⟩ : ∃ δ : 𝟭 Bool ⋙ 𝟭 Bool ⟶
      (Functor.const Bool).obj PUnit.unit.{1} ⋙ (Functor.const PUnit.{1}).obj true,
      d = nerveHomotopy δ :=
    ⟨_, eq_nerveHomotopy (F := 𝟭 Bool ⋙ 𝟭 Bool)
      (F' := (Functor.const Bool).obj PUnit.unit.{1} ⋙ (Functor.const PUnit.{1}).obj true) d
      hd.1 hd.2.1⟩
  have := (isInvertibleTransformation_nerveHomotopy_iff δ).1 (h _ hd) false
  exact absurd (leOfHom (inv (δ.app false))) (by decide : ¬ ((true : Bool) ≤ false))

/-- For functors to the point with the least element of `{false < true}` as left adjoint, base
change fails for the functor constant at `true`, which does not keep the least element. -/
theorem not_satisfiesLeftBaseChange_least
    (A A' : Adjunction (nerveQCatMap ((Functor.const PUnit.{1}).obj false))
      (nerveQCatMap ((Functor.const Bool).obj PUnit.unit.{1}))) :
    ¬ SatisfiesLeftBaseChange A A' (nerveQCatMap (𝟭 PUnit.{1}))
      (nerveQCatMap ((Functor.const Bool).obj true))
      (nerveHomotopy (𝟙 ((Functor.const Bool).obj PUnit.unit.{1}))) := by
  rintro ⟨⟨d, hd⟩, h⟩
  obtain ⟨δ, rfl⟩ : ∃ δ : 𝟭 PUnit.{1} ⋙ (Functor.const PUnit.{1}).obj false ⟶
      (Functor.const PUnit.{1}).obj false ⋙ (Functor.const Bool).obj true, d = nerveHomotopy δ :=
    ⟨_, eq_nerveHomotopy (F := 𝟭 PUnit.{1} ⋙ (Functor.const PUnit.{1}).obj false)
      (F' := (Functor.const PUnit.{1}).obj false ⋙ (Functor.const Bool).obj true) d hd.1 hd.2.1⟩
  have := (isInvertibleTransformation_nerveHomotopy_iff δ).1 (h _ hd) PUnit.unit
  exact absurd (leOfHom (inv (δ.app PUnit.unit))) (by decide : ¬ ((true : Bool) ≤ false))

/-- A filling with other ends has no mate, so the square does not satisfy base change. -/
theorem not_satisfiesLeftBaseChange_ends
    (A A' : Adjunction (nerveQCatMap (𝟭 Bool)) (nerveQCatMap (𝟭 Bool))) :
    ¬ SatisfiesLeftBaseChange A A' (nerveQCatMap (𝟭 Bool)) (nerveQCatMap (𝟭 Bool))
      (nerveHomotopy (𝟙 ((Functor.const Bool).obj true))) := by
  rintro ⟨⟨δ, -, -, h, -⟩, -⟩
  replace h := (ι₀_nerveHomotopy _).symm.trans h
  have e : nerveMap ((Functor.const Bool).obj true) = nerveMap (𝟭 Bool ⋙ 𝟭 Bool) := h
  have := congrArg (fun f => (f.app (Opposite.op ⦋0⦌) (ComposableArrows.mk₀ false)).obj 0) e
  exact Bool.noConfusion this

end InfinityCat.LeftBaseChangeSanity
