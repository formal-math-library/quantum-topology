/-
Transparent objects of the Drinfeld centre.
-/
import Canon.Lemmas.Semisimple.Completeness
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Transparent objects of the Drinfeld centre

Let `C` be a monoidal category. A *free half-braiding* on an object `V`
(`CenterTransparent.IsFreeHalfBraiding`) is an object `F` of the Drinfeld centre `Center C` with a
family `u.app W : V ⊗ W ⟶ W ⊗ F.1`, natural in `W`, which is compatible with the half-braiding
of `F` and through which every natural family `V ⊗ W ⟶ W ⊗ T` factors. In a finite split
semisimple rigid category the object induced from `V` is of this kind.

An object `A` of the centre whose double braiding with such an `F` is the identity satisfies

`n.app A.1 = (A.2.β V).inv ≫ A.1 ◁ unitComponent n`

for every natural family `n` (`app_eq_of_centralize`). In a preadditive monoidal category in
which the unit object splits off from every object (`CenterTransparent.UnitSplitting`) there
are two such families: the complement of the projection to the copies of the unit object, and
the exchange of `V` with those copies. The first shows that `A.1` is a finite direct sum of
copies of the unit object, the second that the half-braiding of `A` is the trivial one, so
that `A` is a finite direct sum of copies of the unit object of the centre
(`exists_unit_decomposition_of_centralize`; the unit object splits off from every object when
the objects are finite direct sums of members of a Hom-orthogonal family that contains it,
`nonempty_unitSplitting_of_decomposition`). No duals, traces or dimensions are used.
-/

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple

universe v u

namespace CenterTransparent

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Free

/-- The morphism `V ⟶ T` that a family `V ⊗ W ⟶ W ⊗ T` gives at the unit object. -/
def unitComponent {V T : C} (n : tensorLeft V ⟶ tensorRight T) : V ⟶ T :=
  (ρ_ V).inv ≫ n.app (𝟙_ C) ≫ (λ_ T).hom

/-- A free half-braiding on `V`: an object `F` of the centre and a natural family
`u.app W : V ⊗ W ⟶ W ⊗ F.1` such that `u.app (W ⊗ U)` is `u.app W` followed by the half-braiding
of `F` at `U`, and such that every natural family `V ⊗ W ⟶ W ⊗ T` is `u` followed by a morphism
`F.1 ⟶ T`. -/
def IsFreeHalfBraiding (V : C) (F : Center C) (u : tensorLeft V ⟶ tensorRight F.1) : Prop :=
  (∀ W U : C, u.app (W ⊗ U) = (α_ V W U).inv ≫ u.app W ▷ U ≫ (α_ W F.1 U).hom ≫
      W ◁ (F.2.β U).hom ≫ (α_ W U F.1).inv) ∧
    ∀ (T : C) (n : tensorLeft V ⟶ tensorRight T),
      ∃ f : F.1 ⟶ T, ∀ W : C, n.app W = u.app W ≫ W ◁ f

variable {V : C} {F : Center C} {u : tensorLeft V ⟶ tensorRight F.1}

/-- A family compatible with a half-braiding is its unit component followed by the
half-braiding. -/
theorem app_eq_unitComponent_comp
    (hu : ∀ W U : C, u.app (W ⊗ U) = (α_ V W U).inv ≫ u.app W ▷ U ≫ (α_ W F.1 U).hom ≫
      W ◁ (F.2.β U).hom ≫ (α_ W U F.1).inv) (U : C) :
    u.app U = unitComponent u ▷ U ≫ (F.2.β U).hom := by
  have h1 := u.naturality (λ_ U).hom
  dsimp at h1
  have h2 : u.app U = V ◁ (λ_ U).inv ≫ u.app (𝟙_ C ⊗ U) ≫ (λ_ U).hom ▷ F.1 := by
    rw [← h1, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rw [h2, hu, unitComponent]
  monoidal

/-- **Key identity.** Let `(F, u)` be a free half-braiding on `V` and let `A` be an object of
the centre whose double braiding with `F` is the identity. Then every natural family
`n.app W : V ⊗ W ⟶ W ⊗ T` is given at the object `A.1` by the inverse half-braiding of `A`
followed by the unit component of `n`. -/
theorem app_eq_of_centralize (h : IsFreeHalfBraiding V F u) (A : Center C)
    (hA : (A.2.β F.1).hom ≫ (F.2.β A.1).hom = 𝟙 (A.1 ⊗ F.1)) {T : C}
    (n : tensorLeft V ⟶ tensorRight T) :
    n.app A.1 = (A.2.β V).inv ≫ A.1 ◁ unitComponent n := by
  obtain ⟨f, hf⟩ := h.2 T n
  have hβ : (F.2.β A.1).hom = (A.2.β F.1).inv := by
    rw [← cancel_epi (A.2.β F.1).hom, hA, Iso.hom_inv_id]
  have hι : unitComponent n = unitComponent u ≫ f := by
    simp only [unitComponent, hf, Category.assoc, leftUnitor_naturality]
  have hnat : unitComponent u ▷ A.1 ≫ (A.2.β F.1).inv =
      (A.2.β V).inv ≫ A.1 ◁ unitComponent u := by
    rw [Iso.comp_inv_eq, Category.assoc, HalfBraiding.naturality, Iso.inv_hom_id_assoc]
  rw [hf, app_eq_unitComponent_comp h.1, hβ, hι, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, reassoc_of% hnat]

end Free

section Splitting

variable [Preadditive C]

/-- The unit object split off from `W`: finitely many morphisms `p t : 𝟙_ C ⟶ W` and
`q t : W ⟶ 𝟙_ C` with `p s ≫ q t = δ`, through which every morphism from the unit to `W` and
every morphism from `W` to the unit factors. -/
structure UnitSplitting (W : C) where
  /-- The number of copies of the unit object. -/
  n : ℕ
  /-- The inclusions of the copies of the unit object. -/
  p : Fin n → (𝟙_ C ⟶ W)
  /-- The projections to the copies of the unit object. -/
  q : Fin n → (W ⟶ 𝟙_ C)
  /-- The inclusions and projections are orthonormal. -/
  p_q : ∀ s t, p s ≫ q t = if s = t then 𝟙 (𝟙_ C) else 0
  /-- Every morphism from the unit object factors through the copies. -/
  comp_q_p : ∀ g : 𝟙_ C ⟶ W, ∑ t, (g ≫ q t) ≫ p t = g
  /-- Every morphism to the unit object factors through the copies. -/
  q_p_comp : ∀ g : W ⟶ 𝟙_ C, ∑ t, q t ≫ p t ≫ g = g

namespace UnitSplitting

variable {W W' : C}

/-- The idempotent of `W` projecting to the copies of the unit object. -/
def proj (S : UnitSplitting W) : W ⟶ W :=
  ∑ t, S.q t ≫ S.p t

/-- The projections to the copies of the unit object commute with all morphisms. -/
theorem comp_proj (S : UnitSplitting W) (S' : UnitSplitting W') (f : W ⟶ W') :
    f ≫ S'.proj = S.proj ≫ f := by
  have h1 : f ≫ S'.proj = ∑ t', ∑ t, S.q t ≫ S.p t ≫ f ≫ S'.q t' ≫ S'.p t' := by
    rw [proj, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun t' _ => ?_
    have e := S.q_p_comp (f ≫ S'.q t')
    calc f ≫ S'.q t' ≫ S'.p t' = (∑ t, S.q t ≫ S.p t ≫ f ≫ S'.q t') ≫ S'.p t' := by
          rw [e, Category.assoc]
      _ = _ := by
          rw [Preadditive.sum_comp]
          simp only [Category.assoc]
  have h2 : S.proj ≫ f = ∑ t, ∑ t', S.q t ≫ S.p t ≫ f ≫ S'.q t' ≫ S'.p t' := by
    rw [proj, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun t _ => ?_
    have e := S'.comp_q_p (S.p t ≫ f)
    calc (S.q t ≫ S.p t) ≫ f = S.q t ≫ ∑ t', ((S.p t ≫ f) ≫ S'.q t') ≫ S'.p t' := by
          rw [e, Category.assoc]
      _ = _ := by
          rw [Preadditive.comp_sum]
          simp only [Category.assoc]
  rw [h1, h2, Finset.sum_comm]

/-- The projection to the copies of the unit object does not depend on the splitting. -/
theorem proj_eq (S S' : UnitSplitting W) : S.proj = S'.proj := by
  have := comp_proj S' S (𝟙 W)
  rwa [Category.id_comp, Category.comp_id] at this

/-- On the unit object itself the projection is the identity. -/
theorem proj_unit (S : UnitSplitting (𝟙_ C)) : S.proj = 𝟙 (𝟙_ C) := by
  have := S.comp_q_p (𝟙 _)
  simpa only [proj, Category.id_comp] using this

end UnitSplitting

end Splitting

section Swap

/-- The morphism `V ⊗ W ⟶ W' ⊗ V` through the unit object given by `q : W ⟶ 𝟙_ C` and
`p : 𝟙_ C ⟶ W'`. -/
def swapTerm (V : C) {W W' : C} (q : W ⟶ 𝟙_ C) (p : 𝟙_ C ⟶ W') : V ⊗ W ⟶ W' ⊗ V :=
  V ◁ q ≫ (ρ_ V).hom ≫ (λ_ V).inv ≫ p ▷ V

variable (V : C) {W W' : C}

/-- Precomposing `swapTerm` on the `W` strand. -/
theorem whiskerLeft_comp_swapTerm {W₀ : C} (f : W₀ ⟶ W) (q : W ⟶ 𝟙_ C) (p : 𝟙_ C ⟶ W') :
    V ◁ f ≫ swapTerm V q p = swapTerm V (f ≫ q) p := by
  simp [swapTerm]

/-- Postcomposing `swapTerm` on the `W'` strand. -/
theorem swapTerm_comp_whiskerRight {W₁ : C} (q : W ⟶ 𝟙_ C) (p : 𝟙_ C ⟶ W') (f : W' ⟶ W₁) :
    swapTerm V q p ≫ f ▷ V = swapTerm V q (p ≫ f) := by
  simp [swapTerm]

/-- An endomorphism of the unit object may be moved from one argument of `swapTerm` to the
other, when its two actions on `V` agree. -/
theorem swapTerm_balance (c : 𝟙_ C ⟶ 𝟙_ C)
    (hc : V ◁ c ≫ (ρ_ V).hom ≫ (λ_ V).inv = (ρ_ V).hom ≫ (λ_ V).inv ≫ c ▷ V)
    (q : W ⟶ 𝟙_ C) (p : 𝟙_ C ⟶ W') :
    swapTerm V (q ≫ c) p = swapTerm V q (c ≫ p) := by
  simp only [swapTerm, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [reassoc_of% hc]

/-- For identities of the unit object, `swapTerm` is the exchange of `V` with the unit. -/
theorem swapTerm_id_id : swapTerm V (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C)) = (ρ_ V).hom ≫ (λ_ V).inv := by
  simp [swapTerm]

variable [Preadditive C] [MonoidalPreadditive C]

/-- `swapTerm` is additive in its first argument. -/
theorem swapTerm_sum_left {J : Type*} (s : Finset J) (q : J → (W ⟶ 𝟙_ C)) (p : 𝟙_ C ⟶ W') :
    swapTerm V (∑ j ∈ s, q j) p = ∑ j ∈ s, swapTerm V (q j) p := by
  simp only [swapTerm, whiskerLeft_sum, Preadditive.sum_comp]

/-- `swapTerm` is additive in its second argument. -/
theorem swapTerm_sum_right {J : Type*} (s : Finset J) (q : W ⟶ 𝟙_ C) (p : J → (𝟙_ C ⟶ W')) :
    swapTerm V q (∑ j ∈ s, p j) = ∑ j ∈ s, swapTerm V q (p j) := by
  simp only [swapTerm, sum_whiskerRight, Preadditive.comp_sum]

/-- `swapTerm` vanishes when its first argument does. -/
theorem swapTerm_zero_left (p : 𝟙_ C ⟶ W') : swapTerm V (0 : W ⟶ 𝟙_ C) p = 0 := by
  simp [swapTerm]

/-- `swapTerm` vanishes when its second argument does. -/
theorem swapTerm_zero_right (q : W ⟶ 𝟙_ C) : swapTerm V q (0 : 𝟙_ C ⟶ W') = 0 := by
  simp [swapTerm]

end Swap

section NatTrans

variable [Preadditive C]

/-- The natural family `𝟙_ C ⊗ W ⟶ W ⊗ 𝟙_ C` given by the complement of the projection to the
copies of the unit object. -/
def complNatTrans (S : ∀ W : C, UnitSplitting W) : tensorLeft (𝟙_ C) ⟶ tensorRight (𝟙_ C) where
  app W := (λ_ W).hom ≫ (𝟙 W - (S W).proj) ≫ (ρ_ W).inv
  naturality W W' f := by
    dsimp
    have hf : f ≫ (𝟙 W' - (S W').proj) = (𝟙 W - (S W).proj) ≫ f := by
      rw [Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id, Category.id_comp,
        UnitSplitting.comp_proj (S W) (S W') f]
    rw [leftUnitor_naturality_assoc, reassoc_of% hf, rightUnitor_inv_naturality]
    simp only [Category.assoc]

/-- The unit component of `complNatTrans` vanishes. -/
theorem unitComponent_complNatTrans (S : ∀ W : C, UnitSplitting W) :
    unitComponent (complNatTrans S) = 0 := by
  simp [unitComponent, complNatTrans, UnitSplitting.proj_unit]

variable [MonoidalPreadditive C]

/-- The natural family `V ⊗ W ⟶ W ⊗ V` which exchanges `V` with the copies of the unit object
in `W`. -/
def swapNatTrans (S : ∀ W : C, UnitSplitting W) (V : C)
    (hc : ∀ c : 𝟙_ C ⟶ 𝟙_ C, V ◁ c ≫ (ρ_ V).hom ≫ (λ_ V).inv = (ρ_ V).hom ≫ (λ_ V).inv ≫ c ▷ V) :
    tensorLeft V ⟶ tensorRight V where
  app W := ∑ t, swapTerm V ((S W).q t) ((S W).p t)
  naturality W W' f := by
    dsimp
    have h1 : V ◁ f ≫ ∑ t', swapTerm V ((S W').q t') ((S W').p t') =
        ∑ t', ∑ t, swapTerm V ((S W).q t ≫ (S W).p t ≫ f ≫ (S W').q t') ((S W').p t') := by
      rw [Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun t' _ => ?_
      rw [whiskerLeft_comp_swapTerm, ← swapTerm_sum_left, (S W).q_p_comp]
    have h2 : (∑ t, swapTerm V ((S W).q t) ((S W).p t)) ≫ f ▷ V =
        ∑ t, ∑ t', swapTerm V ((S W).q t) (((S W).p t ≫ f ≫ (S W').q t') ≫ (S W').p t') := by
      rw [Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [swapTerm_comp_whiskerRight, ← swapTerm_sum_right]
      congr 1
      rw [← (S W').comp_q_p ((S W).p t ≫ f)]
      simp only [Category.assoc]
    rw [h1, h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
    rw [← swapTerm_balance V _ (hc _)]

/-- The unit component of `swapNatTrans` is the identity. -/
theorem unitComponent_swapNatTrans (S : ∀ W : C, UnitSplitting W) (V : C)
    (hc : ∀ c : 𝟙_ C ⟶ 𝟙_ C, V ◁ c ≫ (ρ_ V).hom ≫ (λ_ V).inv = (ρ_ V).hom ≫ (λ_ V).inv ≫ c ▷ V) :
    unitComponent (swapNatTrans S V hc) = 𝟙 V := by
  have h : ∑ t, swapTerm V ((S (𝟙_ C)).q t) ((S (𝟙_ C)).p t) = (ρ_ V).hom ≫ (λ_ V).inv := by
    have h' : ∀ t, swapTerm V ((S (𝟙_ C)).q t) ((S (𝟙_ C)).p t) =
        swapTerm V (𝟙 _) ((S (𝟙_ C)).q t ≫ (S (𝟙_ C)).p t) := by
      intro t
      rw [← swapTerm_balance V _ (hc _), Category.id_comp]
    rw [Finset.sum_congr rfl fun t _ => h' t, ← swapTerm_sum_right]
    have := (S (𝟙_ C)).proj_unit
    rw [UnitSplitting.proj] at this
    rw [this, swapTerm_id_id]
  simp only [unitComponent, swapNatTrans, h]
  simp

end NatTrans

section Main

variable [Preadditive C] [MonoidalPreadditive C]

/-- An object of the centre that centralizes a free half-braiding on the unit object has no
part outside the copies of the unit object. -/
theorem proj_eq_id_of_centralize {F : Center C} {u : tensorLeft (𝟙_ C) ⟶ tensorRight F.1}
    (h : IsFreeHalfBraiding (𝟙_ C) F u) (A : Center C)
    (hA : (A.2.β F.1).hom ≫ (F.2.β A.1).hom = 𝟙 (A.1 ⊗ F.1)) (S : ∀ W : C, UnitSplitting W) :
    (S A.1).proj = 𝟙 A.1 := by
  have h1 := app_eq_of_centralize h A hA (complNatTrans S)
  rw [unitComponent_complNatTrans, MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero] at h1
  have h2 : (λ_ A.1).hom ≫ (𝟙 A.1 - (S A.1).proj) ≫ (ρ_ A.1).inv = 0 := h1
  have h3 : 𝟙 A.1 - (S A.1).proj = 0 := by
    rw [← cancel_epi (λ_ A.1).hom, ← cancel_mono (ρ_ A.1).inv]
    simpa using h2
  exact (sub_eq_zero.mp h3).symm

/-- The inverse half-braiding of an object of the centre that centralizes a free half-braiding
on `V` exchanges `V` with the copies of the unit object. -/
theorem halfBraiding_inv_eq_sum_swapTerm {V : C} {F : Center C}
    {u : tensorLeft V ⟶ tensorRight F.1} (h : IsFreeHalfBraiding V F u) (A : Center C)
    (hA : (A.2.β F.1).hom ≫ (F.2.β A.1).hom = 𝟙 (A.1 ⊗ F.1)) (S : ∀ W : C, UnitSplitting W)
    (hc : ∀ c : 𝟙_ C ⟶ 𝟙_ C, V ◁ c ≫ (ρ_ V).hom ≫ (λ_ V).inv = (ρ_ V).hom ≫ (λ_ V).inv ≫ c ▷ V) :
    (A.2.β V).inv = ∑ t, swapTerm V ((S A.1).q t) ((S A.1).p t) := by
  have h1 := app_eq_of_centralize h A hA (swapNatTrans S V hc)
  rw [unitComponent_swapNatTrans, MonoidalCategory.whiskerLeft_id, Category.comp_id] at h1
  exact h1.symm

variable {A : Center C} (S : UnitSplitting A.1)
  (hβ : ∀ U : C, (A.2.β U).inv = ∑ t, swapTerm U (S.q t) (S.p t))

include hβ in
/-- An inclusion of a copy of the unit object passes through the inverse half-braiding as
through the trivial one. -/
theorem whiskerLeft_p_comp_halfBraiding_inv (s : Fin S.n) (U : C) :
    U ◁ S.p s ≫ (A.2.β U).inv = (ρ_ U).hom ≫ (λ_ U).inv ≫ S.p s ▷ U := by
  rw [hβ U, Preadditive.comp_sum, Finset.sum_eq_single s]
  · rw [whiskerLeft_comp_swapTerm, S.p_q, if_pos rfl, swapTerm, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  · intro t _ hts
    rw [whiskerLeft_comp_swapTerm, S.p_q, if_neg (Ne.symm hts), swapTerm_zero_left]
  · intro hs
    exact absurd (Finset.mem_univ s) hs

include hβ in
/-- A projection to a copy of the unit object passes through the inverse half-braiding as
through the trivial one. -/
theorem halfBraiding_inv_comp_q_whiskerRight (s : Fin S.n) (U : C) :
    (A.2.β U).inv ≫ S.q s ▷ U = U ◁ S.q s ≫ (ρ_ U).hom ≫ (λ_ U).inv := by
  rw [hβ U, Preadditive.sum_comp, Finset.sum_eq_single s]
  · rw [swapTerm_comp_whiskerRight, S.p_q, if_pos rfl, swapTerm, id_whiskerRight,
      Category.comp_id]
  · intro t _ hts
    rw [swapTerm_comp_whiskerRight, S.p_q, if_neg hts, swapTerm_zero_right]
  · intro hs
    exact absurd (Finset.mem_univ s) hs

/-- The inclusion of a copy of the unit object, as a morphism of the centre. -/
def unitIncl (s : Fin S.n) : 𝟙_ (Center C) ⟶ A where
  f := S.p s
  comm U := by
    have key := whiskerLeft_p_comp_halfBraiding_inv S hβ s U
    change S.p s ▷ U ≫ (A.2.β U).hom = ((λ_ U).hom ≫ (ρ_ U).inv) ≫ U ◁ S.p s
    rw [← cancel_mono (A.2.β U).inv, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Category.assoc, Category.assoc, key, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]

/-- The projection to a copy of the unit object, as a morphism of the centre. -/
def unitProj (s : Fin S.n) : A ⟶ 𝟙_ (Center C) where
  f := S.q s
  comm U := by
    have key := halfBraiding_inv_comp_q_whiskerRight S hβ s U
    change S.q s ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv = (A.2.β U).hom ≫ U ◁ S.q s
    rw [← cancel_epi (A.2.β U).inv, Iso.inv_hom_id_assoc, reassoc_of% key, Iso.inv_hom_id_assoc,
      Iso.hom_inv_id, Category.comp_id]

omit S hβ in
/-- **Transparent objects of the centre are direct sums of copies of the unit.** Let `C` be a
monoidal preadditive category in which the unit object splits off from every object, the two
actions of the endomorphisms of the unit object agree, and every object carries a free
half-braiding. If the double braiding of an object `A` of the centre with every object of the
centre is the identity, then `A` is a finite direct sum of copies of the unit object of the
centre: there are morphisms `ι s : 𝟙 ⟶ A` and `π s : A ⟶ 𝟙` of the centre with `ι s ≫ π s = 𝟙`,
`ι s ≫ π t = 0` for `s ≠ t`, and `∑ t, π t ≫ ι t = 𝟙`; the last two are stated for the
underlying morphisms of `C`. -/
theorem exists_unit_decomposition_of_centralize
    (hfree : ∀ V : C, ∃ (F : Center C) (u : tensorLeft V ⟶ tensorRight F.1),
      IsFreeHalfBraiding V F u)
    (hsplit : ∀ W : C, Nonempty (UnitSplitting W))
    (hc : ∀ (V : C) (c : 𝟙_ C ⟶ 𝟙_ C),
      V ◁ c ≫ (ρ_ V).hom ≫ (λ_ V).inv = (ρ_ V).hom ≫ (λ_ V).inv ≫ c ▷ V)
    (A : Center C)
    (hA : ∀ F : Center C, (A.2.β F.1).hom ≫ (F.2.β A.1).hom = 𝟙 (A.1 ⊗ F.1)) :
    ∃ (n : ℕ) (ι : Fin n → (𝟙_ (Center C) ⟶ A)) (π : Fin n → (A ⟶ 𝟙_ (Center C))),
      (∀ s, ι s ≫ π s = 𝟙 _) ∧ (∀ s t, s ≠ t → (ι s).f ≫ (π t).f = 0) ∧
        ∑ t, (π t).f ≫ (ι t).f = 𝟙 A.1 := by
  let S : ∀ W : C, UnitSplitting W := fun W => (hsplit W).some
  obtain ⟨F₁, u₁, h₁⟩ := hfree (𝟙_ C)
  have hproj := proj_eq_id_of_centralize h₁ A (hA F₁) S
  have hβ : ∀ U : C, (A.2.β U).inv = ∑ t, swapTerm U ((S A.1).q t) ((S A.1).p t) := by
    intro U
    obtain ⟨F, u, h⟩ := hfree U
    exact halfBraiding_inv_eq_sum_swapTerm h A (hA F) S (hc U)
  refine ⟨(S A.1).n, unitIncl (S A.1) hβ, unitProj (S A.1) hβ, ?_, ?_, hproj⟩
  · intro s
    apply Center.ext
    have := (S A.1).p_q s s
    rw [if_pos rfl] at this
    exact this
  · intro s t hst
    have := (S A.1).p_q s t
    rw [if_neg hst] at this
    exact this

end Main

section Family

variable [Preadditive C] {ι : Type*} {X : ι → C} {W : C}

/-- If the unit object is isomorphic to a member of a Hom-orthogonal family, a decomposition of
`W` over the family splits the unit object off from `W`. -/
theorem nonempty_unitSplitting_of_decomposition (o : HomOrthogonal X) (i₀ : ι)
    (e₀ : X i₀ ≅ 𝟙_ C) (D : Decomposition X W) : Nonempty (UnitSplitting W) := by
  classical
  let T := {j : Fin D.n // D.idx j = i₀}
  let e : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  have hsum : ∀ {A B : C} (f : Fin D.n → (A ⟶ B)), (∀ j, D.idx j ≠ i₀ → f j = 0) →
      ∑ t : T, f t.1 = ∑ j, f j := by
    intro A B f hf
    rw [← Finset.sum_subtype (Finset.univ.filter fun j => D.idx j = i₀) (by simp) f,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rfl
    · exact (hf j h).symm
  refine ⟨{ n := Fintype.card T
            p := fun t => e₀.inv ≫ D.incl i₀ (e.symm t)
            q := fun t => D.proj i₀ (e.symm t) ≫ e₀.hom
            p_q := ?_
            comp_q_p := ?_
            q_p_comp := ?_ }⟩
  · intro s t
    rw [Category.assoc, ← Category.assoc (D.incl i₀ (e.symm s)), D.incl_proj]
    by_cases h : s = t
    · subst h
      simp
    · rw [if_neg h, if_neg fun h' => h (e.symm.injective h')]
      simp
  · intro g
    rw [Equiv.sum_comp e.symm fun t' => (g ≫ D.proj i₀ t' ≫ e₀.hom) ≫ e₀.inv ≫ D.incl i₀ t']
    have h1 : ∀ t : T, (g ≫ D.proj i₀ t ≫ e₀.hom) ≫ e₀.inv ≫ D.incl i₀ t =
        g ≫ D.π t.1 ≫ D.ι t.1 := by
      intro t
      rw [← D.proj_incl i₀ t]
      simp
    rw [Finset.sum_congr rfl fun t _ => h1 t, hsum fun j => g ≫ D.π j ≫ D.ι j]
    · rw [← Preadditive.comp_sum, D.total, Category.comp_id]
    · intro j hj
      have h0 : g ≫ D.π j = 0 := by
        rw [← cancel_epi e₀.hom, o.eq_zero (Ne.symm hj) (e₀.hom ≫ g ≫ D.π j), Limits.comp_zero]
      rw [← Category.assoc, h0, Limits.zero_comp]
  · intro g
    rw [Equiv.sum_comp e.symm fun t' => (D.proj i₀ t' ≫ e₀.hom) ≫ (e₀.inv ≫ D.incl i₀ t') ≫ g]
    have h1 : ∀ t : T, (D.proj i₀ t ≫ e₀.hom) ≫ (e₀.inv ≫ D.incl i₀ t) ≫ g =
        (D.π t.1 ≫ D.ι t.1) ≫ g := by
      intro t
      rw [← D.proj_incl i₀ t]
      simp
    rw [Finset.sum_congr rfl fun t _ => h1 t, hsum fun j => (D.π j ≫ D.ι j) ≫ g]
    · rw [← Preadditive.sum_comp, D.total, Category.id_comp]
    · intro j hj
      have h0 : D.ι j ≫ g = 0 := by
        rw [← cancel_mono e₀.inv, o.eq_zero hj ((D.ι j ≫ g) ≫ e₀.inv), Limits.zero_comp]
      rw [Category.assoc, h0, Limits.comp_zero]

variable [MonoidalPreadditive C] {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- If the endomorphisms of the unit object are scalars, their two actions on every object
agree. -/
theorem whiskerLeft_comp_eq_of_scalar (h₁ : ∀ c : 𝟙_ C ⟶ 𝟙_ C, ∃ a : k, c = a • 𝟙 (𝟙_ C))
    (V : C) (c : 𝟙_ C ⟶ 𝟙_ C) :
    V ◁ c ≫ (ρ_ V).hom ≫ (λ_ V).inv = (ρ_ V).hom ≫ (λ_ V).inv ≫ c ▷ V := by
  obtain ⟨a, rfl⟩ := h₁ c
  simp

end Family

end CenterTransparent
