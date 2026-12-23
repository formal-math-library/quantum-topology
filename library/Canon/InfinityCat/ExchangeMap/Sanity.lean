import Canon.InfinityCat.ExchangeMap
import Canon.InfinityCat.Adjunction.Sanity
import Mathlib.CategoryTheory.Adjunction.Mates
import Canon.Lemmas.InfinityCat.Exchange

/-!
# Tests of exchange maps

Between nerves of categories the exchange maps of a square are exactly the nerve of its mate.
In particular an exchange map exists and is unique, the exchange map of a square between identity
functors is the square itself, and exchange maps need not be invertible: for the square of the
projection of `{false < true}` to the point it is the inequality to the greatest element.
-/

namespace InfinityCat.ExchangeMapSanity

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open InfinityCat.AdjunctionSanity (ofAdjunction)

universe v u

variable {C D C' D' : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} C'] [Category.{v} D']
  {F : C ⥤ D} {G : D ⥤ C} {F' : C' ⥤ D'} {G' : D' ⥤ C'} (adj : F ⊣ G) (adj' : F' ⊣ G')
  (a : C ⥤ C') (b : D ⥤ D') (α : a ⋙ F' ⟶ F ⋙ b)

omit [Category.{v} C] [Category.{v} C'] in
/-- The third face of a prism between nerves is the nerve of the composite of the other two. -/
theorem eq_comp_of_prism {F₀ F₁ F₂ : D ⥤ D'} {β : F₀ ⟶ F₁} {γ : F₁ ⟶ F₂}
    (σ : nerve D ⊗ Δ[2] ⟶ nerve D') (h₂ : (nerve D ◁ stdSimplex.δ 2) ≫ σ = nerveHomotopy β)
    (h₀ : (nerve D ◁ stdSimplex.δ 0) ≫ σ = nerveHomotopy γ) :
    (nerve D ◁ stdSimplex.δ 1) ≫ σ = nerveHomotopy (β ≫ γ) := by
  obtain ⟨θ, hθ⟩ : ∃ θ : F₀ ⟶ F₂, (nerve D ◁ stdSimplex.δ 1) ≫ σ = nerveHomotopy θ := by
    refine ⟨_, eq_nerveHomotopy (F := F₀) (F' := F₂) _ ?_ ?_⟩
    · rw [← Category.assoc, ← ι₀_whiskerLeft_δ_two, Category.assoc, h₂, ι₀_nerveHomotopy]
    · rw [← Category.assoc, ← ι₁_whiskerLeft_δ_zero, Category.assoc, h₀, ι₁_nerveHomotopy]
  rw [hθ, comp_eq_of_prism σ h₂ h₀ hθ]

/-- The nerve of the mate of a square is an exchange map of it. -/
theorem isExchangeMap_mateEquiv :
    IsExchangeMap (ofAdjunction adj) (ofAdjunction adj') (nerveQCatMap a) (nerveQCatMap b)
      (nerveHomotopy α) (nerveHomotopy (mateEquiv adj adj' (TwoSquare.mk _ _ _ _ α)).natTrans) := by
  let δ := (mateEquiv adj adj' (TwoSquare.mk _ _ _ _ α)).natTrans
  refine ⟨ι₀_nerveHomotopy α, ι₁_nerveHomotopy α, ι₀_nerveHomotopy δ, ι₁_nerveHomotopy δ,
    nervePrism (Functor.whiskerLeft G α) (Functor.whiskerRight adj.counit b),
    nervePrism (Functor.whiskerRight δ F') (Functor.whiskerLeft b adj'.counit), ?_, ?_, ?_, ?_, ?_⟩
  · exact (δ_two_nervePrism _ _).trans (whiskerRight_nerveMap_comp_nerveHomotopy _ _).symm
  · exact (δ_zero_nervePrism _ _).trans (nerveHomotopy_comp_nerveMap_eq_whiskerRight _ _).symm
  · exact (δ_two_nervePrism _ _).trans (nerveHomotopy_comp_nerveMap_eq_whiskerRight _ _).symm
  · exact (δ_zero_nervePrism _ _).trans (whiskerRight_nerveMap_comp_nerveHomotopy _ _).symm
  · refine (δ_one_nervePrism _ _).trans (Eq.trans ?_ (δ_one_nervePrism _ _).symm)
    refine congrArg nerveHomotopy (NatTrans.ext (funext fun M => ?_))
    simp [δ, mateEquiv]

/-- Every exchange map between nerves is the nerve of the mate. -/
theorem eq_mateEquiv_of_isExchangeMap {d : nerve D ⊗ Δ[1] ⟶ nerve C'}
    (hd : IsExchangeMap (ofAdjunction adj) (ofAdjunction adj') (nerveQCatMap a) (nerveQCatMap b)
      (nerveHomotopy α) d) :
    d = nerveHomotopy (mateEquiv adj adj' (TwoSquare.mk _ _ _ _ α)).natTrans := by
  obtain ⟨-, -, h₀, h₁, σ, τ, σ₂, σ₀, τ₂, τ₀, στ⟩ := hd
  obtain ⟨δ, rfl⟩ : ∃ δ : G ⋙ a ⟶ b ⋙ G', d = nerveHomotopy δ :=
    ⟨_, eq_nerveHomotopy (F := G ⋙ a) (F' := b ⋙ G') d h₀ h₁⟩
  refine congrArg nerveHomotopy (NatTrans.ext (funext fun M => ?_))
  have hσ : (nerve D ◁ stdSimplex.δ 1) ≫ σ = nerveHomotopy
      (Functor.whiskerLeft G α ≫ Functor.whiskerRight adj.counit b) :=
    eq_comp_of_prism σ (σ₂.trans (whiskerRight_nerveMap_comp_nerveHomotopy _ _))
      (σ₀.trans (nerveHomotopy_comp_nerveMap_eq_whiskerRight _ _))
  have key := congrArg (fun t => NatTrans.app t M) (comp_eq_of_prism τ
    (τ₂.trans (nerveHomotopy_comp_nerveMap_eq_whiskerRight _ _))
    (τ₀.trans (whiskerRight_nerveMap_comp_nerveHomotopy _ _)) (στ.symm.trans hσ))
  apply (adj'.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  exact key.trans (by simp [mateEquiv])

omit adj adj' in
/-- Between nerves a square has at most one exchange map. -/
theorem eq_of_isExchangeMap (A : Adjunction (nerveQCatMap F) (nerveQCatMap G))
    (A' : Adjunction (nerveQCatMap F') (nerveQCatMap G')) (α : a ⋙ F' ⟶ F ⋙ b)
    {d d' : nerve D ⊗ Δ[1] ⟶ nerve C'}
    (hd : IsExchangeMap A A' (nerveQCatMap a) (nerveQCatMap b) (nerveHomotopy α) d)
    (hd' : IsExchangeMap A A' (nerveQCatMap a) (nerveQCatMap b) (nerveHomotopy α) d') :
    d = d' := by
  obtain ⟨e, -, he⟩ := AdjunctionSanity.exists_adjunction_unit_counit A
  obtain ⟨e', -, he'⟩ := AdjunctionSanity.exists_adjunction_unit_counit A'
  have key : ∀ {x : nerve D ⊗ Δ[1] ⟶ nerve C'},
      IsExchangeMap A A' (nerveQCatMap a) (nerveQCatMap b) (nerveHomotopy α) x →
      IsExchangeMap (ofAdjunction e) (ofAdjunction e') (nerveQCatMap a) (nerveQCatMap b)
        (nerveHomotopy α) x := by
    rintro x ⟨h₁, h₂, h₃, h₄, σ, τ, s₂, s₀, t₂, t₀, st⟩
    exact ⟨h₁, h₂, h₃, h₄, σ, τ, s₂, by rw [s₀, he]; rfl, t₂, by rw [t₀, he']; rfl, st⟩
  exact (eq_mateEquiv_of_isExchangeMap e e' a b α (key hd)).trans
    (eq_mateEquiv_of_isExchangeMap e e' a b α (key hd')).symm

/-- An exchange map of a square between identity functors is the square. -/
theorem eq_square_of_isExchangeMap_id (a b : C ⥤ C') (α : a ⟶ b)
    {d : nerve C ⊗ Δ[1] ⟶ nerve C'}
    (hd : IsExchangeMap (ofAdjunction (Adjunction.id (C := C)))
      (ofAdjunction (Adjunction.id (C := C'))) (nerveQCatMap a) (nerveQCatMap b)
      (nerveHomotopy (show a ⋙ 𝟭 C' ⟶ 𝟭 C ⋙ b from α)) d) :
    d = nerveHomotopy (show 𝟭 C ⋙ a ⟶ b ⋙ 𝟭 C' from α) := by
  rw [eq_mateEquiv_of_isExchangeMap _ _ _ _ _ hd]
  refine congrArg nerveHomotopy (NatTrans.ext (funext fun M => ?_))
  simp [mateEquiv]

/-- The projection of `{false < true}` to the point. -/
def toPoint : Bool ⥤ Unit where
  obj _ := ()
  map _ := 𝟙 _

/-- The greatest element, right adjoint to the projection. -/
def top : Unit ⥤ Bool where
  obj _ := true
  map _ := 𝟙 _

/-- The adjunction of the projection and the greatest element. -/
def toPointAdjunction : toPoint ⊣ top :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ =>
        { toFun := fun _ => homOfLE (Bool.le_true _)
          invFun := fun _ => 𝟙 _
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _ } }

/-- The exchange map of the square of the projection is not invertible: at `false` it is the
inequality `false < true`. -/
theorem not_isInvertibleTransformation_exchange {d : nerve Bool ⊗ Δ[1] ⟶ nerve Bool}
    (hd : IsExchangeMap (ofAdjunction (Adjunction.id (C := Bool)))
      (ofAdjunction toPointAdjunction) (nerveQCatMap (𝟭 Bool)) (nerveQCatMap toPoint)
      (nerveHomotopy (show 𝟭 Bool ⋙ toPoint ⟶ 𝟭 Bool ⋙ toPoint from 𝟙 _)) d) :
    ¬ IsInvertibleTransformation d := by
  rw [eq_mateEquiv_of_isExchangeMap _ _ _ _ _ hd, isInvertibleTransformation_nerveHomotopy_iff]
  intro h
  have := h false
  exact absurd (leOfHom (inv ((mateEquiv (Adjunction.id (C := Bool)) toPointAdjunction
    (TwoSquare.mk _ _ _ _ (show 𝟭 Bool ⋙ toPoint ⟶ 𝟭 Bool ⋙ toPoint from 𝟙 _))).natTrans.app
      false))) (by decide : ¬ ((true : Bool) ≤ false))

/-- The adjunction of the least element of `{false < true}` and the projection to the point. -/
def bottomAdjunction :
    (Functor.const PUnit.{1}).obj false ⊣ (Functor.const Bool).obj PUnit.unit :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ =>
        { toFun := fun _ => 𝟙 _
          invFun := fun _ => homOfLE (Bool.false_le _)
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _ } }

/-- For the inclusion of the least element of `{false < true}`, with identities on the other
side, some adjunctions have an exchange map: the counit. -/
theorem exists_isExchangeMap_bottom :
    ∃ (adj : Adjunction (nerveQCatMap ((Functor.const PUnit.{1}).obj false))
        (nerveQCatMap ((Functor.const Bool).obj PUnit.unit)))
      (adj' : Adjunction (nerveQCatMap (𝟭 Bool)) (nerveQCatMap (𝟭 Bool)))
      (d : nerve Bool ⊗ Δ[1] ⟶ nerve Bool),
      IsExchangeMap adj adj' (nerveQCatMap ((Functor.const PUnit.{1}).obj false))
        (nerveQCatMap (𝟭 Bool))
        (nerveHomotopy (𝟙 ((Functor.const PUnit.{1}).obj false ⋙ 𝟭 Bool))) d :=
  ⟨ofAdjunction bottomAdjunction, ofAdjunction (Adjunction.id (C := Bool)), _,
    isExchangeMap_mateEquiv bottomAdjunction (Adjunction.id (C := Bool))
      ((Functor.const PUnit.{1}).obj false) (𝟭 Bool) _⟩

/-- Exchange maps are determined up to homotopy, so whether one is invertible does not depend on
which is taken. -/
theorem isInvertibleTransformation_iff_of_isExchangeMap {C D C' D' : SSet.QCat.{u}} {F : C ⟶ D}
    {G : D ⟶ C} {F' : C' ⟶ D'} {G' : D' ⟶ C'} {adj : Adjunction F G} {adj' : Adjunction F' G'}
    {a : C ⟶ C'} {b : D ⟶ D'} {α : C.obj ⊗ Δ[1] ⟶ D'.obj} {d d' : D.obj ⊗ Δ[1] ⟶ C'.obj}
    (h : IsExchangeMap adj adj' a b α d) (h' : IsExchangeMap adj adj' a b α d') :
    IsInvertibleTransformation d ↔ IsInvertibleTransformation d' :=
  Adjunction.isInvertibleTransformation_iff_of_isExchangeMap h h'

end InfinityCat.ExchangeMapSanity
