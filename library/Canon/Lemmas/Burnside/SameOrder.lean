/-
One-dimensional spatial refinements and orders on the fibres of correspondences.
-/
import Canon.Lemmas.Burnside.CoherentExists
import Mathlib.Topology.Connected.Clopen

/-!
# One-dimensional spatial refinements

A collection of one-dimensional little boxes puts the labels over each unit interval in an
order, and the collections with a given order form a convex set. So a one-dimensional spatial
refinement of a functor `F` exists as soon as there is a collection for every morphism such that
the composite of the collections of two morphisms has, after relabelling along the structure
2-morphism of `F`, the order of the collection of their composite. Conversely, the collections
of the single morphisms in a refinement have this property.

## Main definitions

* `BoxMap.Config.Before e a b`: the box of `a` lies to the left of the box of `b`.
* `BoxMap.Config.SameOrder e e'`: two collections order each fibre in the same way.
* `BoxMap.Config.blend u e e'`: the convex combination of two collections with the same order.
* `Burnside.orderFamily c p f t`: the collections built from those of the single morphisms.

## Main results

* `Burnside.nonempty_spatialRefinement_one_of_sameOrder`: orders that are compatible with the
  composition give a one-dimensional refinement.
* `Burnside.SpatialRefinement.sameOrder_boxes`: the orders of a refinement are compatible.
-/

universe v₁ u₁ u

open CategoryTheory

namespace BoxMap

namespace Config

variable {A X : Type*} {s : A → X}

/-- In a collection of one-dimensional boxes, the box of `a` is to the left of the box of `b`. -/
def Before (e : Config 1 s) (a b : A) : Prop :=
  e.upper a 0 < e.lower b 0

/-- Two collections of one-dimensional boxes put the labels over each unit interval in the same
order. -/
def SameOrder (e e' : Config 1 s) : Prop :=
  ∀ a b, s a = s b → (e.Before a b ↔ e'.Before a b)

theorem Before.asymm {e : Config 1 s} {a b : A} (h : e.Before a b) : ¬ e.Before b a := fun h' =>
  lt_irrefl _ ((e.lower_lt_upper a 0).trans (h.trans ((e.lower_lt_upper b 0).trans h')))

theorem not_before_self (e : Config 1 s) (a : A) : ¬ e.Before a a := fun h => h.asymm h

/-- Two different labels over one unit interval are ordered. -/
theorem before_or_before (e : Config 1 s) {a b : A} (hab : a ≠ b) (hs : s a = s b) :
    e.Before a b ∨ e.Before b a := by
  obtain ⟨j, hj⟩ := e.exists_lt_of_ne hab hs
  rw [Subsingleton.elim j 0] at hj
  exact hj

/-- It is enough that one collection is ordered whenever the other is. -/
theorem SameOrder.of_imp {e e' : Config 1 s}
    (h : ∀ a b, s a = s b → e.Before a b → e'.Before a b) : SameOrder e e' := fun a b hs =>
  ⟨h a b hs, fun hb => by
    have hab : a ≠ b := fun hab => e'.not_before_self b (hab ▸ hb)
    exact (e.before_or_before hab hs).resolve_right fun hba => hb.asymm (h b a hs.symm hba)⟩

theorem SameOrder.refl (e : Config 1 s) : SameOrder e e := fun _ _ _ => Iff.rfl

theorem SameOrder.symm {e e' : Config 1 s} (h : SameOrder e e') : SameOrder e' e :=
  fun a b hs => (h a b hs).symm

theorem SameOrder.trans {e e' e'' : Config 1 s} (h : SameOrder e e') (h' : SameOrder e' e'') :
    SameOrder e e'' :=
  fun a b hs => (h a b hs).trans (h' a b hs)

theorem mix_lt_mix (u : unitInterval) {x y x' y' : ℝ} (h : x < y) (h' : x' < y') :
    (1 - (u : ℝ)) * x + u * x' < (1 - (u : ℝ)) * y + u * y' := by
  rcases eq_or_lt_of_le u.2.2 with h1 | h1
  · rw [h1]
    linarith
  · nlinarith [mul_lt_mul_of_pos_left h (sub_pos.2 h1), mul_le_mul_of_nonneg_left h'.le u.2.1]

/-- The convex combination of two collections of one-dimensional boxes with the same order. -/
def mix (u : unitInterval) (e e' : Config 1 s) (h : SameOrder e e') : Config 1 s :=
  ofCoord s (fun a j => (1 - (u : ℝ)) * e.lower a j + u * e'.lower a j)
    (fun a j => (1 - (u : ℝ)) * e.upper a j + u * e'.upper a j)
    (fun a j => add_nonneg (mul_nonneg (sub_nonneg.2 u.2.2) (e.lower_nonneg a j))
      (mul_nonneg u.2.1 (e'.lower_nonneg a j)))
    (fun a j => mix_lt_mix u (e.lower_lt_upper a j) (e'.lower_lt_upper a j))
    (fun a j => by
      nlinarith [mul_le_mul_of_nonneg_left (e.upper_le_one a j) (sub_nonneg.2 u.2.2),
        mul_le_mul_of_nonneg_left (e'.upper_le_one a j) u.2.1])
    fun a b hab hs => ⟨0, (e.before_or_before hab hs).imp
      (fun hb => mix_lt_mix u hb (by exact (h a b hs).1 hb))
      fun hb => mix_lt_mix u hb (by exact (h b a hs.symm).1 hb)⟩

open scoped Classical in
/-- The convex combination of two collections of one-dimensional boxes, for collections with the
same order; the first collection for others. -/
noncomputable def blend (u : unitInterval) (e e' : Config 1 s) : Config 1 s :=
  if h : SameOrder e e' then mix u e e' h else e

theorem sameOrder_blend (u : unitInterval) {e e' : Config 1 s} (h : SameOrder e e') :
    SameOrder (blend u e e') e := by
  rw [blend, dif_pos h]
  exact (SameOrder.of_imp fun a b hs hb => mix_lt_mix u hb (by exact (h a b hs).1 hb)).symm

theorem blend_zero {e e' : Config 1 s} (h : SameOrder e e') : blend 0 e e' = e := by
  rw [blend, dif_pos h]
  exact ext' (funext₂ fun a j => by simp [mix, ofCoord]) (funext₂ fun a j => by simp [mix, ofCoord])

theorem blend_one {e e' : Config 1 s} (h : SameOrder e e') : blend 1 e e' = e' := by
  rw [blend, dif_pos h]
  exact ext' (funext₂ fun a j => by simp [mix, ofCoord]) (funext₂ fun a j => by simp [mix, ofCoord])

theorem continuous_blend {T : Type*} [TopologicalSpace T] {u : T → unitInterval}
    {e e' : T → Config 1 s} (hu : Continuous u) (he : Continuous e) (he' : Continuous e')
    (h : ∀ t, SameOrder (e t) (e' t)) : Continuous fun t => blend (u t) (e t) (e' t) := by
  have hf : (fun t => blend (u t) (e t) (e' t)) = fun t => mix (u t) (e t) (e' t) (h t) :=
    funext fun t => dif_pos (h t)
  rw [hf]
  obtain ⟨hl, hr⟩ := continuous_iff.1 he
  obtain ⟨hl', hr'⟩ := continuous_iff.1 he'
  have hu' : Continuous fun t => (u t : ℝ) := continuous_subtype_val.comp hu
  refine continuous_iff.2 ⟨continuous_pi fun a => continuous_pi fun j => ?_,
    continuous_pi fun a => continuous_pi fun j => ?_⟩
  · exact ((continuous_const.sub hu').mul
      ((continuous_apply j).comp ((continuous_apply a).comp hl))).add
      (hu'.mul ((continuous_apply j).comp ((continuous_apply a).comp hl')))
  · exact ((continuous_const.sub hu').mul
      ((continuous_apply j).comp ((continuous_apply a).comp hr))).add
      (hu'.mul ((continuous_apply j).comp ((continuous_apply a).comp hr')))

end Config

end BoxMap

namespace Burnside

open BoxMap BoxMap.Config

variable {X Y Z : FiniteSet.{u}}

theorem _root_.BoxMap.Config.SameOrder.relabel {A B : X ⟶ Y} (η : A ⟶ B) {e e' : Config 1 A.source}
    (h : SameOrder e e') : SameOrder (Burnside.relabel η e) (Burnside.relabel η e') := by
  intro a b hs
  refine h _ _ ?_
  have ha := η.source_comm (η.toEquiv.symm a)
  have hb := η.source_comm (η.toEquiv.symm b)
  rw [Equiv.apply_symm_apply] at ha hb
  rw [← ha, ← hb, hs]

variable {A : X ⟶ Y} {B : Y ⟶ Z}

/-- In a composite, a pair lies before another if its first element does. -/
theorem before_boxComp_of_fst (e₂ : Config 1 B.source) (e₁ : Config 1 A.source)
    {p q : (A ≫ B).carrier} (h : e₁.Before p.1.2 q.1.2) :
    Config.Before (boxComp e₂ e₁) p q := by
  have h1 := mul_le_mul_of_nonneg_left (e₂.upper_le_one p.1.1 0)
    (sub_nonneg.2 (e₁.lower_lt_upper p.1.2 0).le)
  have h2 := mul_nonneg (sub_nonneg.2 (e₁.lower_lt_upper q.1.2 0).le)
    (e₂.lower_nonneg q.1.1 0)
  change e₁.lower p.1.2 0 + (e₁.upper p.1.2 0 - e₁.lower p.1.2 0) * e₂.upper p.1.1 0 <
    e₁.lower q.1.2 0 + (e₁.upper q.1.2 0 - e₁.lower q.1.2 0) * e₂.lower q.1.1 0
  have h' : e₁.upper p.1.2 0 < e₁.lower q.1.2 0 := h
  linarith

/-- In a composite, pairs with the same first element are ordered as their second elements. -/
theorem before_boxComp_of_snd (e₂ : Config 1 B.source) (e₁ : Config 1 A.source)
    {p q : (A ≫ B).carrier} (h : p.1.2 = q.1.2) :
    Config.Before (boxComp e₂ e₁) p q ↔ e₂.Before p.1.1 q.1.1 := by
  change e₁.lower p.1.2 0 + (e₁.upper p.1.2 0 - e₁.lower p.1.2 0) * e₂.upper p.1.1 0 <
    e₁.lower q.1.2 0 + (e₁.upper q.1.2 0 - e₁.lower q.1.2 0) * e₂.lower q.1.1 0 ↔ _
  rw [h, add_lt_add_iff_left, mul_lt_mul_iff_right₀ (sub_pos.2 (e₁.lower_lt_upper q.1.2 0))]
  exact Iff.rfl

/-- The order of a composite is lexicographic. -/
theorem before_boxComp_iff (e₂ : Config 1 B.source) (e₁ : Config 1 A.source)
    {p q : (A ≫ B).carrier} (hs : (A ≫ B).source p = (A ≫ B).source q) :
    Config.Before (boxComp e₂ e₁) p q ↔
      e₁.Before p.1.2 q.1.2 ∨ (p.1.2 = q.1.2 ∧ e₂.Before p.1.1 q.1.1) := by
  by_cases h : p.1.2 = q.1.2
  · rw [before_boxComp_of_snd e₂ e₁ h]
    exact ⟨fun hb => Or.inr ⟨h, hb⟩, fun hb => hb.elim
      (fun hb => absurd (h ▸ hb) (e₁.not_before_self _)) And.right⟩
  · refine ⟨fun hb => Or.inl ?_, fun hb => ?_⟩
    · exact (e₁.before_or_before h hs).resolve_right
        fun hb' => Config.Before.asymm hb (before_boxComp_of_fst e₂ e₁ hb')
    · exact before_boxComp_of_fst e₂ e₁ (hb.resolve_right fun hb' => h hb'.1)

theorem _root_.BoxMap.Config.SameOrder.boxComp {e₂ e₂' : Config 1 B.source}
    {e₁ e₁' : Config 1 A.source}
    (h₂ : SameOrder e₂ e₂') (h₁ : SameOrder e₁ e₁') :
    SameOrder (Burnside.boxComp e₂ e₁) (Burnside.boxComp e₂' e₁') := by
  intro p q hs
  rw [before_boxComp_iff e₂ e₁ hs, before_boxComp_iff e₂' e₁' hs, h₁ _ _ hs]
  exact or_congr Iff.rfl (and_congr_right fun h => h₂ _ _ (by rw [← p.2, ← q.2, h]))

theorem relabel_blend {A B : X ⟶ Y} (η : A ⟶ B) (u : unitInterval) {e e' : Config 1 A.source}
    (h : SameOrder e e') :
    relabel η (blend u e e') = blend u (relabel η e) (relabel η e') := by
  rw [blend, blend, dif_pos h, dif_pos (h.relabel η)]
  rfl

theorem boxComp_blend (u : unitInterval) {e₂ e₂' : Config 1 B.source} (h : SameOrder e₂ e₂')
    (e₁ : Config 1 A.source) :
    boxComp (blend u e₂ e₂') e₁ = blend u (boxComp e₂ e₁) (boxComp e₂' e₁) := by
  rw [blend, blend, dif_pos h, dif_pos (h.boxComp (SameOrder.refl e₁))]
  refine Config.ext' (funext₂ fun p j => ?_) (funext₂ fun p j => ?_) <;>
    simp only [boxComp, Config.comp, mix, ofCoord] <;> ring

section Family

variable {C : Type u₁} [Category.{v₁} C]
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}}
  (c : ∀ ⦃x y : C⦄ (f : x ⟶ y), Config 1 (F.map f.toLoc).source)

/-- The collections for the sequence `p` followed by `f`, built from collections for the single
morphisms: the last parameter moves linearly from the composite of the collection of `p` and
that of `f` to the collection of the sequence with the last two morphisms composed. -/
noncomputable def orderFamily : ∀ {x y : C} (p : Quiver.Path x y) {z : C} (f : y ⟶ z),
    (ℕ → unitInterval) → Config 1 (F.map (composePath (p.cons f)).toLoc).source
  | _, _, .nil, _, f, _ => c (composePath (Quiver.Path.nil.cons f))
  | _, _, .cons p g, _, f, t =>
    blend (t p.length)
      (relabel (compHom F (composePath (p.cons g)) (composePath f.toPath)
          (composePath ((p.cons g).cons f)) (by simp))
        (boxComp (c (composePath f.toPath)) (orderFamily p g t)))
      (relabel (castHom F (by simp)) (orderFamily p (g ≫ f) t))

variable {c}

theorem orderFamily_nil {x z : C} (f : x ⟶ z) (t : ℕ → unitInterval) :
    orderFamily c Quiver.Path.nil f t = c (composePath (Quiver.Path.nil.cons f)) := by
  rw [orderFamily]

theorem orderFamily_cons {x y w z : C} (p : Quiver.Path x y) (g : y ⟶ w) (f : w ⟶ z)
    (t : ℕ → unitInterval) :
    orderFamily c (p.cons g) f t =
      blend (t p.length)
        (relabel (compHom F (composePath (p.cons g)) (composePath f.toPath)
            (composePath ((p.cons g).cons f)) (by simp))
          (boxComp (c (composePath f.toPath)) (orderFamily c p g t)))
        (relabel (castHom F (by simp)) (orderFamily c p (g ≫ f) t)) := by
  rw [orderFamily]

/-- The collections do not change, up to relabelling, if the last morphism is replaced by an
equal one. -/
theorem orderFamily_congr {x y z : C} (p : Quiver.Path x y) {f f' : y ⟶ z} (h : f = f')
    (t : ℕ → unitInterval) :
    orderFamily c p f t = relabel (castHom F (by rw [h])) (orderFamily c p f' t) := by
  subst h
  rfl

theorem orderFamily_dep : ∀ {x y : C} (p : Quiver.Path x y) {z : C} (f : y ⟶ z)
    (t t' : ℕ → unitInterval), (∀ j, j < p.length → t j = t' j) →
      orderFamily c p f t = orderFamily c p f t'
  | _, _, .nil, _, _, _, _, _ => by rw [orderFamily, orderFamily]
  | _, _, .cons p g, _, f, t, t', h => by
    rw [orderFamily, orderFamily, h p.length (by simp),
      orderFamily_dep p g t t' fun j hj => h j (by simp; omega),
      orderFamily_dep p (g ≫ f) t t' fun j hj => h j (by simp; omega)]

theorem sameOrder_castHom {x y : C} {f f' : x ⟶ y} (h : f = f') :
    SameOrder (relabel (castHom F h) (c f)) (c f') := by
  subst h
  exact SameOrder.refl _

variable {m : ℕ} (hC : ChainLengthLE C m)

include hC in
theorem composePath_ne_eqToHom : ∀ {x y : C} (p : Quiver.Path x y), NoIdentity p →
    0 < p.length → ∀ h, composePath p ≠ eqToHom h
  | _, _, .nil, _, h0 => absurd h0 (lt_irrefl _)
  | _, _, .cons .nil f, hp, _ => by
    intro h
    rw [composePath, composePath, Category.id_comp]
    exact ((noIdentity_cons _ f).1 hp).2 h
  | _, _, .cons (.cons p g) f, hp, _ => by
    rw [composePath]
    exact hC.comp_ne_eqToHom _ f (composePath_ne_eqToHom (p.cons g) ((noIdentity_cons _ f).1 hp).1
      (Nat.succ_pos _)) ((noIdentity_cons _ f).1 hp).2

variable (hc : ∀ ⦃x y z : C⦄ (f : x ⟶ y) (g : y ⟶ z) (fg : x ⟶ z) (h : f ≫ g = fg),
  (∀ h, f ≠ eqToHom h) → (∀ h, g ≠ eqToHom h) →
    SameOrder (relabel (compHom F f g fg h) (boxComp (c g) (c f))) (c fg))

include hC in
theorem noIdentity_merge {x y w z : C} (p : Quiver.Path x y) (g : y ⟶ w) (f : w ⟶ z)
    (h : NoIdentity ((p.cons g).cons f)) : NoIdentity (p.cons (g ≫ f)) :=
  hC.noIdentity_contract p g f Quiver.Path.nil h

include hC hc in
theorem sameOrder_orderFamily : ∀ {x y : C} (p : Quiver.Path x y) {z : C} (f : y ⟶ z),
    NoIdentity (p.cons f) → ∀ t : ℕ → unitInterval,
      SameOrder (orderFamily c p f t) (c (composePath (p.cons f)))
  | _, _, .nil, _, f, _, _ => by
    rw [orderFamily]
    exact SameOrder.refl _
  | _, _, .cons p g, _, f, hp, t => by
    have hp' := ((noIdentity_cons _ f).1 hp).1
    have h1 := ((SameOrder.refl (c (composePath f.toPath))).boxComp
      (sameOrder_orderFamily p g hp' t)).relabel (compHom F (composePath (p.cons g))
        (composePath f.toPath) (composePath ((p.cons g).cons f)) (by simp))
    have h2 := h1.trans (hc _ _ _ _ (composePath_ne_eqToHom hC _ hp' (Nat.succ_pos _))
      (composePath_ne_eqToHom hC f.toPath ((noIdentity_toPath f).2 ((noIdentity_cons _ f).1 hp).2)
        (Nat.succ_pos _)))
    have h3 := ((sameOrder_orderFamily p (g ≫ f) (noIdentity_merge hC p g f hp) t).relabel
      (castHom F (show composePath (p.cons (g ≫ f)) = composePath ((p.cons g).cons f) by
        simp))).trans (sameOrder_castHom _)
    rw [orderFamily]
    exact (sameOrder_blend _ (h2.trans h3.symm)).trans h2

include hC hc in
/-- The two collections that are blended have the same order. -/
theorem sameOrder_orderFamily_parts {x y w z : C} (p : Quiver.Path x y) (g : y ⟶ w) (f : w ⟶ z)
    (hp : NoIdentity ((p.cons g).cons f)) (t : ℕ → unitInterval) :
    SameOrder
      (relabel (compHom F (composePath (p.cons g)) (composePath f.toPath)
          (composePath ((p.cons g).cons f)) (by simp))
        (boxComp (c (composePath f.toPath)) (orderFamily c p g t)))
      (relabel (castHom F (show composePath (p.cons (g ≫ f)) = composePath ((p.cons g).cons f) by
        simp)) (orderFamily c p (g ≫ f) t)) := by
  have hp' := ((noIdentity_cons _ f).1 hp).1
  refine ((((SameOrder.refl (c (composePath f.toPath))).boxComp
    (sameOrder_orderFamily hC hc p g hp' t)).relabel _).trans
    (hc _ _ _ _ (composePath_ne_eqToHom hC _ hp' (Nat.succ_pos _))
      (composePath_ne_eqToHom hC f.toPath ((noIdentity_toPath f).2 ((noIdentity_cons _ f).1 hp).2)
        (Nat.succ_pos _)))).trans ?_
  exact (((sameOrder_orderFamily hC hc p (g ≫ f) (noIdentity_merge hC p g f hp) t).relabel
    _).trans (sameOrder_castHom _)).symm

include hC hc in
theorem continuous_orderFamily : ∀ {x y : C} (p : Quiver.Path x y) {z : C} (f : y ⟶ z),
    NoIdentity (p.cons f) → Continuous (orderFamily c p f)
  | _, _, .nil, _, f, _ =>
    continuous_const.congr fun t => (orderFamily_nil f t).symm
  | _, _, .cons p g, _, f, hp => by
    have hp' := ((noIdentity_cons _ f).1 hp).1
    rw [funext (orderFamily_cons p g f)]
    exact continuous_blend (continuous_apply _)
      ((continuous_relabel _).comp (continuous_boxComp.comp
        (continuous_const.prodMk (continuous_orderFamily p g hp'))))
      ((continuous_relabel _).comp
        (continuous_orderFamily p (g ≫ f) (noIdentity_merge hC p g f hp)))
      (sameOrder_orderFamily_parts hC hc p g f hp)

include hC hc in
/-- The rule for a parameter `0`. -/
theorem orderFamily_zero {x y₀ y : C} (p : Quiver.Path x y₀) (g₀ : y₀ ⟶ y) :
    ∀ {y' : C} (q : Quiver.Path y y') {z : C} (f : y' ⟶ z) (t : ℕ → unitInterval),
      t p.length = 0 → NoIdentity (((p.cons g₀).comp q).cons f) →
        orderFamily c ((p.cons g₀).comp q) f t =
          relabel (compHom F (composePath (p.cons g₀)) (composePath (q.cons f))
              (composePath (((p.cons g₀).comp q).cons f)) (by simp [composePath_comp]))
            (boxComp (orderFamily c q f (shift (p.cons g₀).length t)) (orderFamily c p g₀ t))
  | _, .nil, _, f, t, ht, hN => by
    refine (orderFamily_cons p g₀ f t).trans ?_
    rw [ht, blend_zero (sameOrder_orderFamily_parts hC hc p g₀ f hN t), orderFamily_nil]
    rfl
  | _, .cons q g, _, f, t, ht, hN => by
    have hN₁ : NoIdentity (((p.cons g₀).comp q).cons g) := ((noIdentity_cons _ f).1 hN).1
    have hN₂ : NoIdentity (((p.cons g₀).comp q).cons (g ≫ f)) := noIdentity_merge hC _ g f hN
    have hNq : NoIdentity ((q.cons g).cons f) :=
      ((noIdentity_comp (p.cons g₀) ((q.cons g).cons f)).1 hN).2
    have hu : t ((p.cons g₀).comp q).length = shift (p.cons g₀).length t q.length := by
      rw [Quiver.Path.length_comp]
      rfl
    have hs := sameOrder_orderFamily_parts hC hc q g f hNq (shift (p.cons g₀).length t)
    refine (orderFamily_cons ((p.cons g₀).comp q) g f t).trans ?_
    rw [orderFamily_zero p g₀ q g t ht hN₁, orderFamily_zero p g₀ q (g ≫ f) t ht hN₂, hu]
    conv_rhs => rw [orderFamily_cons, boxComp_blend _ hs,
      relabel_blend _ _ (hs.boxComp (SameOrder.refl _))]
    congr 1
    · exact (relabel_compHom_assoc F _ _ _ _ (by simp)
        (by simp [composePath_comp]) (by simp [composePath_comp]) _ _ _)
    · rw [relabel_compHom_castHom_right]
      exact relabel_castHom_compHom F _ _ _ _ _

include hC hc in
/-- The rule for a parameter `1`. -/
theorem orderFamily_one {w x y z : C} (p : Quiver.Path w x) (f : x ⟶ y) (g : y ⟶ z)
    (t : ℕ → unitInterval) (ht : t p.length = 1) (hN : NoIdentity ((p.cons f).cons g)) :
    orderFamily c (p.cons f) g t =
      relabel (castHom F (show composePath (p.cons (f ≫ g)) = composePath ((p.cons f).cons g) by
        simp)) (orderFamily c p (f ≫ g) t) :=
  (orderFamily_cons p f g t).trans (by
    rw [ht]
    exact blend_one (sameOrder_orderFamily_parts hC hc p f g hN t))

include hC hc in
/-- The rule for a parameter `1` before the last place. -/
theorem orderFamily_one' {w x y z : C} (p : Quiver.Path w x) (f : x ⟶ y) (g : y ⟶ z) :
    ∀ {z' : C} (q : Quiver.Path z z') {z'' : C} (h : z' ⟶ z'') (t : ℕ → unitInterval),
      t p.length = 1 → NoIdentity (((p.cons f).comp (g.toPath.comp q)).cons h) →
        orderFamily c ((p.cons f).comp (g.toPath.comp q)) h t =
          relabel (castHom F (show composePath (((p.cons (f ≫ g)).comp q).cons h) =
              composePath (((p.cons f).comp (g.toPath.comp q)).cons h) by
            simp [composePath_comp]))
            (orderFamily c ((p.cons (f ≫ g)).comp q) h
              (HomotopyCoherentDiagram.skip p.length t))
  | _, .nil, _, h, t, ht, hN => by
    have hN₁ : NoIdentity ((p.cons f).cons g) := ((noIdentity_cons _ h).1 hN).1
    have hN₂ : NoIdentity ((p.cons f).cons (g ≫ h)) := noIdentity_merge hC _ g h hN
    have hs := sameOrder_orderFamily_parts hC hc p (f ≫ g) h
      (hC.noIdentity_contract p f g h.toPath hN) (HomotopyCoherentDiagram.skip p.length t)
    have hd : ∀ j, j < p.length → HomotopyCoherentDiagram.skip p.length t j = t j :=
      fun j hj => skip_of_lt t hj
    refine (orderFamily_cons (p.cons f) g h t).trans ?_
    rw [orderFamily_one hC hc p f g t ht hN₁, orderFamily_one hC hc p f (g ≫ h) t ht hN₂]
    refine Eq.trans ?_ (congrArg (relabel _)
      (orderFamily_cons p (f ≫ g) h (HomotopyCoherentDiagram.skip p.length t)).symm)
    refine Eq.trans ?_ (relabel_blend _ _ hs).symm
    rw [skip_of_le t le_rfl,
      orderFamily_dep p (f ≫ g) _ t hd, orderFamily_dep p ((f ≫ g) ≫ h) _ t hd,
      orderFamily_congr p (Category.assoc f g h)]
    congr 1
    · rw [relabel_compHom_castHom_left]
      exact (relabel_castHom_compHom F _ _ _ _ _).symm
    · rw [relabel_castHom_castHom]
      exact (relabel_castHom_castHom F _ _ _).trans (relabel_castHom_castHom F _ _ _).symm
  | _, .cons q k, _, h, t, ht, hN => by
    have hN₁ : NoIdentity (((p.cons f).comp (g.toPath.comp q)).cons k) :=
      ((noIdentity_cons _ h).1 hN).1
    have hN₂ : NoIdentity (((p.cons f).comp (g.toPath.comp q)).cons (k ≫ h)) :=
      noIdentity_merge hC _ k h hN
    have hs := sameOrder_orderFamily_parts hC hc ((p.cons (f ≫ g)).comp q) k h
      (hC.noIdentity_contract p f g ((q.cons k).cons h) hN)
      (HomotopyCoherentDiagram.skip p.length t)
    have hu : t ((p.cons f).comp (g.toPath.comp q)).length =
        HomotopyCoherentDiagram.skip p.length t ((p.cons (f ≫ g)).comp q).length := by
      simp only [Quiver.Path.length_comp, Quiver.Path.length_cons, Quiver.Path.length_toPath]
      rw [skip_of_le t (by omega)]
      exact congrArg t (by omega)
    refine (orderFamily_cons ((p.cons f).comp (g.toPath.comp q)) k h t).trans ?_
    rw [orderFamily_one' p f g q k t ht hN₁, orderFamily_one' p f g q (k ≫ h) t ht hN₂, hu]
    refine Eq.trans ?_ (congrArg (relabel _) (orderFamily_cons ((p.cons (f ≫ g)).comp q) k h
      (HomotopyCoherentDiagram.skip p.length t)).symm)
    refine Eq.trans ?_ (relabel_blend _ _ hs).symm
    congr 1
    · rw [relabel_compHom_castHom_left]
      exact (relabel_castHom_compHom F _ _ _ _ _).symm
    · exact (relabel_castHom_castHom F _ _ _).trans (relabel_castHom_castHom F _ _ _).symm

variable (c) in
/-- The collections of `Burnside.orderFamily` as a family on the chains. -/
noncomputable def orderBoxes (n : ℕ) : BoxFamily F 1 n := fun _ _ P hP t =>
  match P, hP with
  | .nil, hP => absurd hP.2.1 (lt_irrefl _)
  | .cons p f, _ => orderFamily c p f t

include hC hc in
/-- **One-dimensional refinements from orders.** If collections `c` for the morphisms compose, up
to their orders, as the morphisms do, there is a one-dimensional spatial refinement. -/
theorem nonempty_spatialRefinement_one_of_sameOrder : Nonempty (SpatialRefinement F 1) := by
  have hE : Coherent F 1 (orderBoxes c m) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y P hP
      cases P with
      | nil => exact absurd hP.2.1 (lt_irrefl _)
      | cons p f => exact continuous_orderFamily hC hc p f hP.1
    · intro x y P hP t t' h
      cases P with
      | nil => exact absurd hP.2.1 (lt_irrefl _)
      | cons p f => exact orderFamily_dep p f t t' fun j hj => h j (Nat.succ_lt_succ hj)
    · rintro x z P hP t e ⟨y, p, q, hp, hq, rfl, ht, rfl⟩
      cases p with
      | nil => exact absurd hp.2.1 (lt_irrefl _)
      | cons p g₀ =>
        cases q with
        | nil => exact absurd hq.2.1 (lt_irrefl _)
        | cons q f => exact orderFamily_zero hC hc p g₀ q f t ht hP.1
    · rintro w z' P hP t e ⟨x, y, z, p, f, g, q, hP', rfl, ht, rfl⟩
      cases q with
      | nil =>
        refine (orderFamily_one hC hc p f g t ht hP.1).trans ?_
        exact congrArg (relabel _) (orderFamily_dep p _ _ _ fun j hj => (skip_of_lt t hj).symm)
      | cons q h => exact orderFamily_one' hC hc p f g q h t ht hP.1
  obtain ⟨R, -⟩ := exists_spatialRefinement_of_coherent hC hE
  exact ⟨R⟩

/-- The collection of a single morphism in a refinement. -/
noncomputable def SpatialRefinement.single (R : SpatialRefinement F 1) ⦃x y : C⦄ (f : x ⟶ y) :
    Config 1 (F.map f.toLoc).source :=
  relabel (castHom F (composePath_toPath f)) (R.boxes f.toPath fun _ => 0)

/-- **The orders of a refinement are compatible.** The collection of a composite has the order
of the composite of the collections: they are the two ends of a path of collections. -/
theorem SpatialRefinement.sameOrder_boxes (R : SpatialRefinement F 1) {x y z : C} (f : x ⟶ y)
    (g : y ⟶ z) (fg : x ⟶ z) (h : f ≫ g = fg) :
    SameOrder (relabel (compHom F f g fg h) (boxComp (R.single g) (R.single f)))
      (R.single fg) := by
  subst h
  set P : Quiver.Path x z := (Quiver.Path.nil.cons f).comp (g.toPath.comp Quiver.Path.nil) with hP
  have hcp : composePath P = f ≫ g := by simp [hP]
  let γ : unitInterval → Config 1 (F.map (f ≫ g).toLoc).source := fun u =>
    relabel (castHom F hcp) (R.boxes P fun _ => u)
  have hγ : Continuous γ :=
    (continuous_relabel _).comp ((R.boxes P).continuous.comp (continuous_pi fun _ => continuous_id))
  have hγ0 : γ 0 = relabel (compHom F f g (f ≫ g) rfl) (boxComp (R.single g) (R.single f)) := by
    have hb := R.boxes_zero Quiver.Path.nil f g Quiver.Path.nil (fun _ => 0) rfl
    refine (congrArg (relabel (castHom F hcp)) hb).trans ?_
    rw [relabel_castHom_compHom, SpatialRefinement.single, SpatialRefinement.single,
      relabel_compHom_castHom_left, relabel_compHom_castHom_right]
    rfl
  have hγ1 : γ 1 = R.single (f ≫ g) := by
    have hb := R.boxes_one Quiver.Path.nil f g Quiver.Path.nil (fun _ => 1) rfl
    refine (congrArg (relabel (castHom F hcp)) hb).trans ?_
    rw [relabel_castHom_castHom, SpatialRefinement.single]
    exact congrArg (relabel _) (congrArg (R.boxes _) (funext fun j => j.elim0))
  refine SameOrder.of_imp fun a b hs hab => ?_
  rw [← hγ0] at hab
  rw [← hγ1]
  obtain ⟨hl, hr⟩ := Config.continuous_iff.1 hγ
  have hne : a ≠ b := fun he => (γ 0).not_before_self b (he ▸ hab)
  have hco : ∀ (a b), IsOpen {u | (γ u).Before a b} := fun a b =>
    isOpen_lt ((continuous_apply 0).comp ((continuous_apply a).comp hr))
      ((continuous_apply 0).comp ((continuous_apply b).comp hl))
  have hclosed : IsClosed {u | (γ u).Before a b} := by
    rw [← isOpen_compl_iff]
    convert hco b a using 1
    ext u
    exact ⟨fun hu => ((γ u).before_or_before hne hs).resolve_left hu, fun hu => hu.asymm⟩
  exact (IsClopen.eq_univ ⟨hclosed, hco a b⟩ ⟨0, hab⟩).ge (Set.mem_univ 1)

end Family

end Burnside
