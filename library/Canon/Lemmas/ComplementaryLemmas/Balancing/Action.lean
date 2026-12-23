import Canon.CategoryTheory.Presentable.DGCategory.ModuleCategory.Regular
import Canon.Lemmas.ComplementaryLemmas.Balancing.Equations

/-!
# The action as a universal balanced functor

Let a symmetric monoidal infinity-category `V` act on `C`.  The action `V × C → C` is balanced, by
`(v ⊗ x) · c ≃ (x ⊗ v) · c ≃ x · (v · c)`, and universal: a balanced functor `G : V × C → E` is
`F (x · c)` with `F c = G(1, c)`.  So `C` is the tensor product of `V` and `C` over `V`.

## Main definitions and results

* `ComplementaryLemmas.Balancing.action`: the balancing of an action.
* `ComplementaryLemmas.Balancing.isUniversal_action`: it is universal.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace ComplementaryLemmas

variable {K L V C E : SSet.{u}} [Quasicategory V] [Quasicategory C] {μ : MonoidalData V}
  (σ : μ.SymmetricData) (b : μ.LeftAction C)

namespace ObjectFamily

/-- The transformation `(v ⊗ x) · c ⟶ (x ⊗ v) · c ⟶ x · (v · c)`, at families of objects. -/
noncomputable abbrev exchange (v x : ObjectFamily K V) (c : ObjectFamily K C) :
    obj₂ b.act (obj₂ μ.tensor v x) c ⟶ obj₂ b.act x (obj₂ b.act v c) :=
  map₂ b.act (braid σ.braiding v x) (𝟙 c) ≫ actAssoc b.associator x v c

/-- The restriction of the transformation. -/
theorem restrict_exchange (s : L ⟶ K) (v x : ObjectFamily K V) (c : ObjectFamily K C) :
    restrict s (exchange σ b v x c) rfl rfl =
      exchange σ b ⟨s ≫ v.toMap⟩ ⟨s ≫ x.toMap⟩ ⟨s ≫ c.toMap⟩ := by
  have h := restrict_map₂ s b.act (braid σ.braiding v x) (𝟙 c) rfl rfl rfl rfl
  rw [restrict_id] at h
  exact (restrict_comp s (map₂ b.act (braid σ.braiding v x) (𝟙 c)) (actAssoc b.associator x v c)
    rfl rfl rfl).trans (congrArg₂ (· ≫ ·) (h.trans (congrArg (map₂ b.act · _)
      (restrict_homMk s _ _ rfl rfl))) (restrict_homMk s _ _ rfl rfl))

/-- The transformation is an isomorphism. -/
theorem isIso_exchange (v x : ObjectFamily K V) (c : ObjectFamily K C) :
    IsIso (exchange σ b v x c) := by
  have := isIso_braid σ v x
  have := isIso_actAssoc b.invertible.1 x v c
  infer_instance

variable [ActionLaws μ.associator μ.rightUnitor μ.associator μ.leftUnitor]
  [laws : ActionLaws μ.associator μ.rightUnitor b.associator b.unitor]

/-- The transformation and the unit. -/
theorem exchange_unit (x : ObjectFamily K V) (c : ObjectFamily K C) :
    exchange σ b (constant μ.unit) x c ≫ map₂ b.act (𝟙 x) (actUnit b.unitor c) =
      map₂ b.act (actUnit μ.leftUnitor x) (𝟙 c) := by
  rw [Category.assoc, triangle laws, ← map₂_comp_left, braid_unit]

/-- The transformation and the tensor product. -/
theorem exchange_tensor (v w x : ObjectFamily K V) (c : ObjectFamily K C) :
    map₂ b.act (actAssoc μ.associator v w x) (𝟙 c) ≫ exchange σ b v (obj₂ μ.tensor w x) c ≫
        exchange σ b w x (obj₂ b.act v c) =
      exchange σ b (obj₂ μ.tensor v w) x c ≫
        map₂ b.act (𝟙 x) (map₂ b.act (braid σ.braiding v w) (𝟙 c)) ≫
          map₂ b.act (𝟙 x) (actAssoc b.associator w v c) := by
  have e := map₂_actAssoc b.associator (braid σ.braiding w x) (𝟙 v) (𝟙 c)
  have q := map₂_actAssoc b.associator (𝟙 x) (braid σ.braiding v w) (𝟙 c)
  have k := congrArg (map₂ b.act · (𝟙 c)) (braid_tensor σ v w x)
  rw [map₂_id] at e
  simp only [map₂_comp_left] at k
  rw [Category.assoc, Category.assoc, ← reassoc_of% e, ← pentagon laws x w v c, ← reassoc_of% q,
    ← reassoc_of% k]

end ObjectFamily

open ObjectFamily

namespace Balancing

/-- The transformation `(v ⊗ x) · c ⟶ x · (v · c)`, as one between functors. -/
noncomputable def actionHom : SSet.Homotopy ((α_ V V C).inv ≫ μ.regularAction.act ▷ C ≫ b.act)
    (lift (snd V (V ⊗ C) ≫ fst V C)
      (lift (fst V (V ⊗ C)) (snd V (V ⊗ C) ≫ snd V C) ≫ b.act) ≫ b.act) :=
  homotopy (exchange σ b ⟨fst V (V ⊗ C)⟩ ⟨snd V (V ⊗ C) ≫ fst V C⟩ ⟨snd V (V ⊗ C) ≫ snd V C⟩)
    (by rfl) (by rfl)

theorem balance_actionHom (v x : ObjectFamily K V) (c : ObjectFamily K C) :
    balance (actionHom σ b) v x c = exchange σ b v x c :=
  restrict_exchange σ b (lift v.toMap (lift x.toMap c.toMap)) ⟨fst V (V ⊗ C)⟩
    ⟨snd V (V ⊗ C) ≫ fst V C⟩ ⟨snd V (V ⊗ C) ≫ snd V C⟩

section Factor

variable [Quasicategory E] {G : V ⊗ C ⟶ E} {σ b} (γ : Balancing σ μ.regularAction b G)

/-- The isomorphism `G(v ⊗ x, c) ⟶ G(x, v · c)` of a balancing, at families of objects. -/
noncomputable def move (v x : ObjectFamily K V) (c : ObjectFamily K C) :
    obj₂ G (obj₂ μ.tensor v x) c ⟶ obj₂ G x (obj₂ b.act v c) :=
  balance γ.hom v x c

instance isIso_move (v x : ObjectFamily K V) (c : ObjectFamily K C) : IsIso (γ.move v x c) :=
  γ.isIso_balance v x c

/-- The map `G(1, x · c) ⟶ G(x ⊗ 1, c) ⟶ G(x, c)` that a balancing gives. -/
noncomputable def toFactor (x : ObjectFamily K V) (c : ObjectFamily K C) :
    obj₂ G (constant μ.unit) (obj₂ b.act x c) ⟶ obj₂ G x c :=
  inv (γ.move x (constant μ.unit) c) ≫ map₂ G (rightUnit μ.rightUnitor x) (𝟙 c)

theorem move_toFactor (x : ObjectFamily K V) (c : ObjectFamily K C) :
    γ.move x (constant μ.unit) c ≫ γ.toFactor x c = map₂ G (rightUnit μ.rightUnitor x) (𝟙 c) := by
  simp [toFactor]

theorem isIso_toFactor (x : ObjectFamily K V) (c : ObjectFamily K C) : IsIso (γ.toFactor x c) := by
  have := isIso_rightUnit μ.invertible.2.2 x
  exact IsIso.comp_isIso

theorem restrict_toFactor (s : L ⟶ K) (x : ObjectFamily K V) (c : ObjectFamily K C) :
    restrict s (γ.toFactor x c) rfl rfl = γ.toFactor ⟨s ≫ x.toMap⟩ ⟨s ≫ c.toMap⟩ := by
  have h := restrict_map₂ s G (rightUnit μ.rightUnitor x) (𝟙 c) rfl rfl rfl rfl
  have e : restrict s (rightUnit μ.rightUnitor x) rfl rfl =
      rightUnit μ.rightUnitor ⟨s ≫ x.toMap⟩ := restrict_homMk _ _ _ _ _
  have e' : restrict s (γ.move x (constant μ.unit) c) rfl rfl =
      γ.move ⟨s ≫ x.toMap⟩ (constant μ.unit) ⟨s ≫ c.toMap⟩ := restrict_homMk _ _ _ _ _
  rw [e, restrict_id] at h
  refine (cancel_epi (γ.move ⟨s ≫ x.toMap⟩ (constant μ.unit) ⟨s ≫ c.toMap⟩)).1 ?_
  exact (congrArg (· ≫ restrict s (γ.toFactor x c) rfl rfl) e').symm.trans
    ((restrict_comp s _ _ rfl rfl rfl).symm.trans
      ((congrArg (restrict s · rfl rfl) (γ.move_toFactor x c)).trans
        (h.trans (γ.move_toFactor _ _).symm)))

/-- The maps `G(1, x · c) ⟶ G(x, c)`, as a transformation between functors. -/
noncomputable def factorHom :
    SSet.Homotopy (b.act ≫ lift (SSet.const μ.unit) (𝟙 C) ≫ G) G :=
  homotopy (γ.toFactor ⟨fst V C⟩ ⟨snd V C⟩) (by simp [comp_lift_assoc]) (by simp)

theorem toFactor_eq_homMk (x : ObjectFamily K V) (c : ObjectFamily K C) :
    γ.toFactor x c = homMk ((lift x.toMap c.toMap ▷ Δ[1]) ≫ γ.factorHom.h)
      (by rw [ι₀_comp_assoc, Homotopy.h₀]; simp [comp_lift_assoc])
      (by rw [ι₁_comp_assoc, Homotopy.h₁]) :=
  (γ.restrict_toFactor (lift x.toMap c.toMap) ⟨fst V C⟩ ⟨snd V C⟩).symm

variable [ActionLaws μ.associator μ.rightUnitor μ.associator μ.leftUnitor] in
/-- The maps respect the balancings. -/
theorem toFactor_balance (v x : ObjectFamily K V) (c : ObjectFamily K C) :
    map₂ G (𝟙 (constant μ.unit)) (exchange σ b v x c) ≫ γ.toFactor x (obj₂ b.act v c) =
      γ.toFactor (obj₂ μ.tensor v x) c ≫ γ.move v x c := by
  have e : actAssoc μ.associator v x (constant μ.unit) ≫
      map₂ μ.tensor (𝟙 v) (rightUnit μ.rightUnitor x) =
        rightUnit μ.rightUnitor (obj₂ μ.tensor v x) := by
    let := monoidalCategory μ K
    exact (MonoidalCategory.rightUnitor_tensor_hom v x).symm
  have h : map₂ G (actAssoc μ.associator v x (constant μ.unit)) (𝟙 c) ≫
      γ.move v (obj₂ μ.tensor x (constant μ.unit)) c ≫ γ.move x (constant μ.unit) (obj₂ b.act v c) =
      γ.move (obj₂ μ.tensor v x) (constant μ.unit) c ≫
        map₂ G (𝟙 (constant μ.unit)) (map₂ b.act (braid σ.braiding v x) (𝟙 c)) ≫
          map₂ G (𝟙 (constant μ.unit)) (actAssoc b.associator x v c) :=
    γ.balance_tensor v x (constant μ.unit) c
  have n : map₂ G (map₂ μ.tensor (𝟙 v) (rightUnit μ.rightUnitor x)) (𝟙 c) ≫ γ.move v x c =
      γ.move v (obj₂ μ.tensor x (constant μ.unit)) c ≫
        map₂ G (rightUnit μ.rightUnitor x) (map₂ b.act (𝟙 v) (𝟙 c)) :=
    map₂_balance γ.hom (𝟙 v) (rightUnit μ.rightUnitor x) (𝟙 c)
  rw [map₂_id] at n
  rw [← cancel_epi (γ.move (obj₂ μ.tensor v x) (constant μ.unit) c), map₂_comp_right,
    Category.assoc, ← reassoc_of% h, move_toFactor, ← Category.assoc (γ.move _ _ _), move_toFactor,
    ← e, map₂_comp_left, Category.assoc, n]

end Factor

variable [ActionLaws μ.associator μ.rightUnitor μ.associator μ.leftUnitor]
  [ActionLaws μ.associator μ.rightUnitor b.associator b.unitor]

/-- **The balancing of an action**, `(v ⊗ x) · c ≃ x · (v · c)`. -/
noncomputable def action : Balancing σ μ.regularAction b b.act :=
  ofEquations (actionHom σ b)
    (@componentwiseInvertible_homotopy _ _ _ _ _ _ (isIso_exchange σ b _ _ _) _ _ _ _)
    (fun x c => by rw [balance_actionHom]; exact exchange_unit σ b x c)
    (fun v w x c => by
      rw [balance_actionHom, balance_actionHom, balance_actionHom]
      exact exchange_tensor σ b v w x c)

/-- The balancing of the composite of the action with `G(1, -)`. -/
theorem map₂_exchange [Quasicategory E] (G : V ⊗ C ⟶ E) (v x : ObjectFamily K V)
    (c : ObjectFamily K C) :
    map₂ G (𝟙 (constant μ.unit)) (exchange σ b v x c) =
      homMk ((lift v.toMap (lift x.toMap c.toMap) ▷ Δ[1]) ≫
          ((action σ b).comp (lift (SSet.const μ.unit) (𝟙 C) ≫ G)).hom.h)
        (by rw [ι₀_comp_assoc, Homotopy.h₀]; simp [comp_lift_assoc]; rfl)
        (by rw [ι₁_comp_assoc, Homotopy.h₁]; simp [comp_lift_assoc]) := by
  rw [← balance_actionHom, ← homMk_fst (constant μ.unit)]
  refine (map₂_homMk _ _ _ _ _).trans ?_
  congr 1

/-- **The action is the universal balanced functor.** -/
theorem isUniversal_action {P : SSet.{u} → Prop} (hP : ∀ {E}, P E → E.Quasicategory)
    (L : MorphismProperty SSet.{u}) : (action σ b).IsUniversal P L where
  factor {E} hE {G} _ hG γ := by
    have := hP hE
    refine ⟨lift (SSet.const μ.unit) (𝟙 C) ≫ G, γ.factorHom, hG _,
      @componentwiseInvertible_homotopy _ _ _ _ _ _ (γ.isIso_toFactor _ _) _ _ _ _,
      fun {K} v x c => ?_⟩
    have h := γ.toFactor_balance ⟨v⟩ ⟨x⟩ ⟨c⟩
    rw [map₂_exchange, toFactor_eq_homMk, toFactor_eq_homMk] at h
    exact (homMk_comp_eq_comp_iff _ _ _ _ _ _ _ _).1 h
  unique {E} hE F F' _ _ θ hθ _ := by
    have := hP hE
    let c : ObjectFamily C C := ⟨𝟙 C⟩
    have := isIso_actUnit b.invertible.2 c
    let m : (image F).obj (obj₂ b.act (constant μ.unit) c) ⟶
        (image F').obj (obj₂ b.act (constant μ.unit) c) :=
      homMk ((lift (SSet.const μ.unit) (𝟙 C) ▷ Δ[1]) ≫ θ.h) (by rw [ι₀_comp_assoc, θ.h₀]; rfl)
        (by rw [ι₁_comp_assoc, θ.h₁]; rfl)
    have : IsIso m :=
      isIso_homMk_whiskerRight ((CoherentMonoidal.componentwiseInvertible_iff _).1 hθ) _ _ _
    exact ⟨_, componentwiseInvertible_homotopy
      (inv ((image F).map (actUnit b.unitor c)) ≫ m ≫ (image F').map (actUnit b.unitor c))
        (by rfl) (by rfl)⟩

end Balancing

end ComplementaryLemmas
