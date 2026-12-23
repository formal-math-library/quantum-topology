import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# A retraction of the unit that is the counit of a second adjunction

Let `L ⊣ F` be an adjunction in a bicategory, with `L : a ⟶ b`, and let `ν : L F ⟶ 𝟙` be a
retraction of its unit. Think of `a` and `b` as categories of families over sets `x` and `y`, of `F`
as the restriction along a map `x ⟶ y` with finite fibres, and of `J t` and `I t s` as the members
of a family at a point `t` of `y` and at a point `s` over `t`, so that `F (I t s) ≅ J t`. If the
members are additive categories, then `L` is the direct sum over the fibres, so it is right adjoint
to `F` too, and `ν` is the counit of `F ⊣ L`. The unit of this adjunction at a point is the sum of
the components `J t ≅ F (I t s) ⟶ F L (J t)`, so integrals are sums over fibres.

## Main definitions

* `ComplementaryLemmas.pointIncl`, `ComplementaryLemmas.pointProj`: the components of `L ⊣ F` and `ν` at a point.
* `ComplementaryLemmas.pointUnit`: the unit of `F ⊣ L` at a point.

## Main results

* `ComplementaryLemmas.exists_adjunction_counit_eq`: `ν` is a counit.
* `ComplementaryLemmas.integral_whiskerRight_eq_sum`: integrals are sums over fibres.
-/

universe w v u

open CategoryTheory Bicategory

namespace ComplementaryLemmas

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B} {L : a ⟶ b} {F : b ⟶ a}

/-- The component `I ⟶ L J` of `L ⊣ F` at a 1-morphism `I` with `F I ≅ J`. -/
def pointIncl (A : L ⊣ F) {I : a ⟶ c} {J : b ⟶ c} (k : F ≫ I ≅ J) : I ⟶ L ≫ J :=
  𝟙 _ ⊗≫ A.unit ▷ I ⊗≫ L ◁ k.hom

/-- The component `L J ⟶ I` of a 2-morphism `L F ⟶ 𝟙` at a 1-morphism `I` with `F I ≅ J`. -/
def pointProj (ν : L ≫ F ⟶ 𝟙 a) {I : a ⟶ c} {J : b ⟶ c} (k : F ≫ I ≅ J) : L ≫ J ⟶ I :=
  L ◁ k.inv ⊗≫ ν ▷ I ⊗≫ 𝟙 _

variable (A : L ⊣ F) {ν : L ≫ F ⟶ 𝟙 a}

/-- The component `I ⟶ L J` followed by the component `L J ⟶ I` is the identity. -/
theorem pointIncl_proj (hν : A.unit ≫ ν = 𝟙 _) {I : a ⟶ c} {J : b ⟶ c} (k : F ≫ I ≅ J) :
    pointIncl A k ≫ pointProj ν k = 𝟙 I := by
  calc _ = 𝟙 _ ⊗≫ A.unit ▷ I ⊗≫ L ◁ (k.hom ≫ k.inv) ⊗≫ ν ▷ I ⊗≫ 𝟙 _ := by
        dsimp only [pointIncl, pointProj]
        bicategory
    _ = 𝟙 _ ⊗≫ (A.unit ≫ ν) ▷ I ⊗≫ 𝟙 _ := by
        rw [k.hom_inv_id]
        bicategory
    _ = _ := by
        rw [hν]
        bicategory

/-- The component `I ⟶ L J` followed by the counit of `L ⊣ F` is `F I ≅ J`. -/
theorem pointIncl_counit {I : a ⟶ c} {J : b ⟶ c} (k : F ≫ I ≅ J) :
    F ◁ pointIncl A k ⊗≫ A.counit ▷ J ⊗≫ 𝟙 _ = k.hom := by
  calc _ = 𝟙 _ ⊗≫ F ◁ A.unit ▷ I ⊗≫ ((F ≫ L) ◁ k.hom ≫ A.counit ▷ J) ⊗≫ 𝟙 _ := by
        dsimp only [pointIncl]
        bicategory
    _ = 𝟙 _ ⊗≫ (rightZigzag A.unit A.counit) ▷ I ⊗≫ k.hom := by
        rw [whisker_exchange]
        dsimp only [rightZigzag]
        bicategory
    _ = _ := by
        rw [A.right_triangle]
        bicategory

/-- The adjunct of a 2-morphism out of `e L`, at a point. -/
theorem homEquiv₂_whiskerRight {T : B} {e : T ⟶ a} {w : T ⟶ b} (g : e ≫ L ⟶ w) {I : a ⟶ c}
    {J : b ⟶ c} (k : F ≫ I ≅ J) : (A.homEquiv₂ g) ▷ I =
      (e ◁ pointIncl A k ≫ (α_ _ _ _).inv ≫ g ▷ J) ≫ w ◁ k.inv ≫ (α_ w F I).inv := by
  calc _ = 𝟙 _ ⊗≫ e ◁ A.unit ▷ I ⊗≫ g ▷ (F ≫ I) ⊗≫ w ◁ (k.hom ≫ k.inv) ⊗≫ 𝟙 _ := by
        rw [Adjunction.homEquiv₂_apply, k.hom_inv_id]
        bicategory
    _ = 𝟙 _ ⊗≫ e ◁ A.unit ▷ I ⊗≫ ((e ≫ L) ◁ k.hom ≫ g ▷ J) ⊗≫ w ◁ k.inv ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        bicategory
    _ = _ := by
        dsimp only [pointIncl]
        bicategory

/-- A 2-morphism `I ⟶ I'` is zero if an endomorphism of the identity is the identity at `I` and zero
at `I'`. -/
theorem eq_zero_of_whiskerRight [Limits.HasZeroMorphisms (a ⟶ c)] {I I' : a ⟶ c} {u : 𝟙 a ⟶ 𝟙 a}
    (hu : u ▷ I = 𝟙 _) (hu' : u ▷ I' = 0) (z : I ⟶ I') : z = 0 := by
  have e := whisker_exchange u z
  rw [hu, hu', Limits.comp_zero, Category.id_comp] at e
  have e' : z = (λ_ I).inv ≫ 𝟙 a ◁ z ≫ (λ_ I').hom := by simp
  rw [e', ← e, Limits.zero_comp, Limits.comp_zero]

section Point

variable [Preadditive (a ⟶ c)] [Preadditive (b ⟶ c)] {σ : Type*} [Fintype σ] {I : σ → (a ⟶ c)}
  {J : b ⟶ c} (k : ∀ s, F ≫ I s ≅ J)

/-- The component `J ⟶ F L J` of the unit of `F ⊣ L`: the sum of `J ≅ F (I s) ⟶ F L J`. -/
def pointUnit : J ⟶ F ≫ L ≫ J :=
  ∑ s, (k s).inv ≫ F ◁ pointIncl A (k s)

/-- The unit at a point followed by a projection is `J ≅ F (I s)`. -/
theorem pointUnit_proj (hν : A.unit ≫ ν = 𝟙 _) (h₀ : ∀ s s', s ≠ s' → ∀ z : I s ⟶ I s', z = 0)
    (hF : ∀ (g g' : a ⟶ c) (x y : g ⟶ g'), F ◁ (x + y) = F ◁ x + F ◁ y) (s : σ) :
    pointUnit A k ≫ F ◁ pointProj ν (k s) = (k s).inv := by
  have hz (g g' : a ⟶ c) : F ◁ (0 : g ⟶ g') = 0 := by
    have := hF g g' 0 0
    rwa [add_zero, left_eq_add] at this
  rw [pointUnit, Preadditive.sum_comp, Finset.sum_eq_single s]
  · rw [Category.assoc, ← Bicategory.whiskerLeft_comp, pointIncl_proj A hν, whiskerLeft_id,
      Category.comp_id]
  · intro s' _ hs
    rw [Category.assoc, ← Bicategory.whiskerLeft_comp,
      h₀ s' s hs (pointIncl A (k s') ≫ pointProj ν (k s)), hz, Limits.comp_zero]
  · exact fun h => absurd (Finset.mem_univ s) h

/-- The unit at a point followed by `ν` is the sum of the projections to the points. -/
theorem whiskerLeft_pointUnit
    (hL : ∀ (g g' : b ⟶ c) (x y : g ⟶ g'), L ◁ (x + y) = L ◁ x + L ◁ y) :
    L ◁ pointUnit A k ⊗≫ ν ▷ (L ≫ J) ⊗≫ 𝟙 _ = ∑ s, pointProj ν (k s) ≫ pointIncl A (k s) := by
  let φ (g g' : b ⟶ c) : (g ⟶ g') →+ (L ≫ g ⟶ L ≫ g') := AddMonoidHom.mk' (L ◁ ·) (hL g g')
  have h : L ◁ pointUnit A k = ∑ s, L ◁ ((k s).inv ≫ F ◁ pointIncl A (k s)) :=
    map_sum (φ _ _) _ _
  rw [h]
  dsimp only [bicategoricalComp]
  rw [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  calc _ = L ◁ (k s).inv ⊗≫ ((L ≫ F) ◁ pointIncl A (k s) ≫ ν ▷ (L ≫ J)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [whisker_exchange]
        dsimp only [pointProj]
        bicategory

omit [Preadditive (b ⟶ c)] in
/-- The component at a point followed by the sum of the projections is the component. -/
theorem pointIncl_sum_proj_incl (hν : A.unit ≫ ν = 𝟙 _)
    (h₀ : ∀ s s', s ≠ s' → ∀ z : I s ⟶ I s', z = 0) (s : σ) :
    pointIncl A (k s) ≫ ∑ s', pointProj ν (k s') ≫ pointIncl A (k s') = pointIncl A (k s) := by
  rw [Preadditive.comp_sum, Finset.sum_eq_single s]
  · rw [← Category.assoc, pointIncl_proj A hν, Category.id_comp]
  · intro s' _ hs
    rw [← Category.assoc, h₀ s s' hs.symm (pointIncl A (k s) ≫ pointProj ν (k s')),
      Limits.zero_comp]
  · exact fun h => absurd (Finset.mem_univ s) h

omit [Preadditive (a ⟶ c)] in
/-- **Integrals are sums over fibres**: the member at a point `J` of the integral `e ⟶ e F L ⟶ d F L
⟶ d` of a 2-morphism `u : e F ⟶ d F` is the sum of its members at the points over `J`. -/
theorem integral_whiskerRight_eq_sum {T : B} [Preadditive (T ⟶ c)] {e d : T ⟶ b}
    (he : ∀ (g g' : b ⟶ c) (x y : g ⟶ g'), e ◁ (x + y) = e ◁ x + e ◁ y) (A' : F ⊣ L)
    (hA' : A'.unit ▷ J = (λ_ _).hom ≫ pointUnit A k ≫ (α_ F L J).inv) (u : e ≫ F ⟶ d ≫ F) :
    ((ρ_ e).inv ≫ e ◁ A'.unit ≫ (α_ _ _ _).inv ≫ u ▷ L ≫ (α_ _ _ _).hom ≫ d ◁ A.counit ≫
        (ρ_ d).hom) ▷ J =
      ∑ s, e ◁ (k s).inv ≫ (α_ _ _ _).inv ≫ u ▷ I s ≫ (α_ _ _ _).hom ≫ d ◁ (k s).hom := by
  let φ (g g' : b ⟶ c) : (g ⟶ g') →+ (e ≫ g ⟶ e ≫ g') := AddMonoidHom.mk' (e ◁ ·) (he g g')
  have h : e ◁ pointUnit A k = ∑ s, e ◁ ((k s).inv ≫ F ◁ pointIncl A (k s)) :=
    map_sum (φ _ _) _ _
  calc _ = 𝟙 _ ⊗≫ e ◁ (A'.unit ▷ J) ⊗≫ u ▷ (L ≫ J) ⊗≫ d ◁ A.counit ▷ J ⊗≫ 𝟙 _ := by
        bicategory
    _ = e ◁ pointUnit A k ≫ ((α_ _ _ _).inv ≫ u ▷ (L ≫ J) ⊗≫ d ◁ A.counit ▷ J ⊗≫ 𝟙 _) := by
        rw [hA']
        bicategory
    _ = _ := by
        rw [h, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun s _ => ?_
        calc _ = e ◁ (k s).inv ⊗≫ ((e ≫ F) ◁ pointIncl A (k s) ≫ u ▷ (L ≫ J)) ⊗≫
              d ◁ A.counit ▷ J ⊗≫ 𝟙 _ := by bicategory
          _ = e ◁ (k s).inv ⊗≫ u ▷ I s ⊗≫
              d ◁ (F ◁ pointIncl A (k s) ⊗≫ A.counit ▷ J ⊗≫ 𝟙 _) := by
              rw [whisker_exchange]
              bicategory
          _ = _ := by
              rw [pointIncl_counit]
              bicategory

end Point

section Cover

variable {ι : Type*} {σ : ι → Type*} [∀ t, Fintype (σ t)] {c : ι → B}
  [∀ t, Preadditive (a ⟶ c t)] [∀ t, Preadditive (b ⟶ c t)] {I : ∀ t, σ t → (a ⟶ c t)}
  {J : ∀ t, b ⟶ c t} (k : ∀ t s, F ≫ I t s ≅ J t)

/-- **A retraction of the unit is the counit of a second adjunction**, if 2-morphisms into `a` are
determined by their members, 2-morphisms between different points vanish, and a family of members
`J t ⟶ F L (J t)` is one of a 2-morphism. -/
theorem exists_adjunction_counit_eq (hν : A.unit ≫ ν = 𝟙 _)
    (h₀ : ∀ t s s', s ≠ s' → ∀ z : I t s ⟶ I t s', z = 0)
    (hF : ∀ t (g g' : a ⟶ c t) (x y : g ⟶ g'), F ◁ (x + y) = F ◁ x + F ◁ y)
    (hL : ∀ t (g g' : b ⟶ c t) (x y : g ⟶ g'), L ◁ (x + y) = L ◁ x + L ◁ y)
    (ha : ∀ {T : B} (e e' : T ⟶ a) (α β : e ⟶ e'), (∀ t s, α ▷ I t s = β ▷ I t s) → α = β)
    (hb : ∀ β : ∀ t, 𝟙 b ≫ J t ⟶ (F ≫ L) ≫ J t, ∃ α : 𝟙 b ⟶ F ≫ L, ∀ t, α ▷ J t = β t) :
    ∃ A' : F ⊣ L, A'.counit = ν ∧
      ∀ t, A'.unit ▷ J t = (λ_ _).hom ≫ pointUnit A (k t) ≫ (α_ F L (J t)).inv := by
  obtain ⟨η, hη⟩ := hb fun t => (λ_ _).hom ≫ pointUnit A (k t) ≫ (α_ F L (J t)).inv
  refine ⟨⟨η, ν, ha _ _ _ _ fun t s => ?_, ?_⟩, rfl, hη⟩
  · calc _ = 𝟙 _ ⊗≫ η ▷ (F ≫ I t s) ⊗≫ F ◁ L ◁ ((k t s).hom ≫ (k t s).inv) ⊗≫ F ◁ ν ▷ I t s ⊗≫
          𝟙 _ := by
          rw [(k t s).hom_inv_id]
          bicategory
      _ = 𝟙 _ ⊗≫ (η ▷ (F ≫ I t s) ≫ (F ≫ L) ◁ (k t s).hom) ⊗≫ F ◁ pointProj ν (k t s) ⊗≫
          𝟙 _ := by
          dsimp only [pointProj]
          bicategory
      _ = 𝟙 _ ⊗≫ (k t s).hom ⊗≫ (pointUnit A (k t) ≫ F ◁ pointProj ν (k t s)) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange, hη]
          bicategory
      _ = 𝟙 _ ⊗≫ ((k t s).hom ≫ (k t s).inv) ⊗≫ 𝟙 _ := by
          rw [pointUnit_proj A (k t) hν (h₀ t) (hF t)]
          bicategory
      _ = _ := by
          rw [(k t s).hom_inv_id]
          bicategory
  · have key : (λ_ L).hom ≫ (ρ_ L).inv ≫ rightZigzag η ν ≫ (λ_ L).hom = (λ_ L).hom := by
      refine A.homEquiv₂.injective (ha _ _ _ _ fun t s => ?_)
      rw [homEquiv₂_whiskerRight A _ (k t s), homEquiv₂_whiskerRight A _ (k t s)]
      refine congrArg (· ≫ _) ?_
      calc _ = (λ_ _).hom ≫ pointIncl A (k t s) ≫
            (𝟙 _ ⊗≫ L ◁ (η ▷ J t) ⊗≫ ν ▷ (L ≫ J t) ⊗≫ 𝟙 _) := by
            dsimp only [rightZigzag]
            bicategory
        _ = (λ_ _).hom ≫ pointIncl A (k t s) ≫
            (L ◁ pointUnit A (k t) ⊗≫ ν ▷ (L ≫ J t) ⊗≫ 𝟙 _) := by
            rw [hη]
            bicategory
        _ = (λ_ _).hom ≫ pointIncl A (k t s) := by
            rw [whiskerLeft_pointUnit A (k t) (hL t),
              pointIncl_sum_proj_incl A (k t) hν (h₀ t)]
        _ = _ := by bicategory
    rw [← cancel_epi ((λ_ L).hom ≫ (ρ_ L).inv), ← cancel_mono (λ_ L).hom]
    simpa using key

end Cover

end ComplementaryLemmas
