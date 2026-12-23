/-
Two small circles that the mixed states of two adjacent bigons cut off.
-/
import Canon.Bridge.Proofs.BarNatan.LabelledSurface

/-!
# The circles at two adjacent bigons

Two states have the circles `C` of the diagram without the bigons.  In the first a set of points
is the circle `K` and the points of the other set lie on `P`; in the second the two sets change
places.  The saddle between them that leaves out a small circle is a labelled surface, and the two
composites with cylinders differ by the flip of `K`.

## Main definitions

* `BarNatan.BigonPair`, `BarNatan.saddleLabel`.

## Main results

* `BarNatan.BigonPair.saddleLabel_eq_iff`;
* `BarNatan.flipCircles_eq_update_sub_update`.
-/

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Finset

namespace BarNatan

variable {C Q Q' X₁ X₂ Y₁ Y₂ : Type}

/-- Where the points lie in two states that cut off two adjacent bigons. -/
structure BigonPair (c₁ : Q → X₁) (c₂ : Q → X₂) (e₁ : C ≃ X₁) (e₂ : C ≃ X₂) (I₁ I₂ : Q → Prop)
    (K P : C) : Prop where
  /-- The first set is `K` in the first state. -/
  small₁ : ∀ q, c₁ q = e₁ K ↔ I₁ q
  /-- The second set is `K` in the second state. -/
  small₂ : ∀ q, c₂ q = e₂ K ↔ I₂ q
  /-- The rest of the second set is on `P` in the first state. -/
  side₁ : ∀ q, I₂ q → ¬ I₁ q → c₁ q = e₁ P
  /-- The rest of the first set is on `P` in the second state. -/
  side₂ : ∀ q, I₁ q → ¬ I₂ q → c₂ q = e₂ P
  /-- The other points keep their circles. -/
  off : ∀ q, ¬ I₁ q → ¬ I₂ q → ∃ x, c₁ q = e₁ x ∧ c₂ q = e₂ x
  /-- A point of neither set is on `P`. -/
  exists_off : ∃ q, ¬ I₁ q ∧ ¬ I₂ q ∧ c₁ q = e₁ P
  /-- The first set is not in the second. -/
  exists₁ : ∃ q, I₁ q ∧ ¬ I₂ q
  /-- The second set is not in the first. -/
  exists₂ : ∃ q, I₂ q ∧ ¬ I₁ q
  /-- Every circle of the first state has a point. -/
  surjective₁ : Function.Surjective c₁
  /-- Every circle of the second state has a point. -/
  surjective₂ : Function.Surjective c₂

/-- The labels of the saddle with a disk on `K`: below `K` joins `P`, above it is alone. -/
def saddleLabel [DecidableEq C] (e₂ : C ≃ X₂) (K P : C) : C ⊕ X₂ → Option C :=
  Sum.elim (fun x => some (if x = K then P else x))
    fun X => if e₂.symm X = K then none else some (e₂.symm X)

namespace BigonPair

variable {c₁ : Q → X₁} {c₂ : Q → X₂} {e₁ : C ≃ X₁} {e₂ : C ≃ X₂} {I₁ I₂ : Q → Prop} {K P : C}
  (h : BigonPair c₁ c₂ e₁ e₂ I₁ I₂ K P)

include h

theorem ne : P ≠ K := by
  obtain ⟨q, h₁, -, hq⟩ := h.exists_off
  exact fun e => h₁ ((h.small₁ q).1 (e ▸ hq))

/-- The pair read with the two states exchanged. -/
theorem symm : BigonPair c₂ c₁ e₂ e₁ I₂ I₁ K P where
  small₁ := h.small₂
  small₂ := h.small₁
  side₁ := h.side₂
  side₂ := h.side₁
  off q h₂ h₁ := (h.off q h₁ h₂).imp fun _ e => e.symm
  exists_off := by
    obtain ⟨q, h₁, h₂, hq⟩ := h.exists_off
    obtain ⟨x, hx, hx'⟩ := h.off q h₁ h₂
    exact ⟨q, h₂, h₁, e₁.injective (hx.symm.trans hq) ▸ hx'⟩
  exists₁ := h.exists₂
  exists₂ := h.exists₁
  surjective₁ := h.surjective₂
  surjective₂ := h.surjective₁

/-- The pair read through bijections of the points and of the circles. -/
theorem comap (g : Q' → Q) (hg : Function.Surjective g) (u : Q' → Y₁) (v : Q' → Y₂)
    (a : X₁ ≃ Y₁) (b : X₂ ≃ Y₂) (ha : ∀ q, u q = a (c₁ (g q))) (hb : ∀ q, v q = b (c₂ (g q))) :
    BigonPair u v (e₁.trans a) (e₂.trans b) (I₁ ∘ g) (I₂ ∘ g) K P where
  small₁ q := by rw [ha, Equiv.trans_apply, a.injective.eq_iff]; exact h.small₁ _
  small₂ q := by rw [hb, Equiv.trans_apply, b.injective.eq_iff]; exact h.small₂ _
  side₁ q h₂ h₁ := (ha q).trans (congrArg a (h.side₁ _ h₂ h₁))
  side₂ q h₁ h₂ := (hb q).trans (congrArg b (h.side₂ _ h₁ h₂))
  off q h₁ h₂ := (h.off _ h₁ h₂).imp fun x e =>
    ⟨(ha q).trans (congrArg a e.1), (hb q).trans (congrArg b e.2)⟩
  exists_off := by
    obtain ⟨q, h₁, h₂, hq⟩ := h.exists_off
    obtain ⟨q, rfl⟩ := hg q
    exact ⟨q, h₁, h₂, (ha q).trans (congrArg a hq)⟩
  exists₁ := by
    obtain ⟨q, hq⟩ := h.exists₁
    obtain ⟨q, rfl⟩ := hg q
    exact ⟨q, hq⟩
  exists₂ := by
    obtain ⟨q, hq⟩ := h.exists₂
    obtain ⟨q, rfl⟩ := hg q
    exact ⟨q, hq⟩
  surjective₁ Y := by
    obtain ⟨q, hq⟩ := h.surjective₁ (a.symm Y)
    obtain ⟨q, rfl⟩ := hg q
    exact ⟨q, by rw [ha, hq, a.apply_symm_apply]⟩
  surjective₂ Y := by
    obtain ⟨q, hq⟩ := h.surjective₂ (b.symm Y)
    obtain ⟨q, rfl⟩ := hg q
    exact ⟨q, by rw [hb, hq, b.apply_symm_apply]⟩

variable [DecidableEq C]

/-- The links of the saddle keep the labels. -/
theorem saddleLabel_link {x : C} {q : Q} (hx : c₁ q = e₁ x) (hq : ¬ I₂ q) :
    saddleLabel e₂ K P (.inl x) = saddleLabel e₂ K P (.inr (c₂ q)) := by
  by_cases h₁ : I₁ q
  · obtain rfl : x = K := e₁.injective (hx.symm.trans ((h.small₁ q).2 h₁))
    simp [saddleLabel, h.side₂ q h₁ hq, h.ne]
  · obtain ⟨y, hy, hy'⟩ := h.off q h₁ hq
    obtain rfl : x = y := e₁.injective (hx.symm.trans hy)
    have hxK : x ≠ K := fun e => h₁ ((h.small₁ q).1 (e ▸ hx))
    simp [saddleLabel, hy', hxK]

/-- **The labels tell the components of the saddle apart.** -/
theorem saddleLabel_eq_iff (u v : C ⊕ X₂) :
    saddleLabel e₂ K P u = saddleLabel e₂ K P v ↔ Relation.EqvGen (fun a b => ∃ q, ¬ I₂ q ∧
      a = Sum.inl (e₁.symm (c₁ q)) ∧ b = Sum.inr (c₂ q)) u v := by
  let E := Relation.EqvGen (fun a b => ∃ q, ¬ I₂ q ∧
      a = Sum.inl (e₁.symm (c₁ q)) ∧ b = Sum.inr (c₂ q))
  constructor
  · have hK : E (.inl K) (.inr (e₂ P)) := by
      obtain ⟨q, h₁, h₂⟩ := h.exists₁
      exact .rel _ _ ⟨q, h₂, congrArg Sum.inl (e₁.symm_apply_eq.2 ((h.small₁ q).2 h₁)).symm,
        congrArg Sum.inr (h.side₂ q h₁ h₂).symm⟩
    have hP : E (.inl P) (.inr (e₂ P)) := by
      obtain ⟨q, h₂, h₁, hq⟩ := h.symm.exists_off
      obtain ⟨y, hy, hy'⟩ := h.off q h₁ h₂
      obtain rfl : y = P := e₂.injective (hy'.symm.trans hq)
      exact .rel _ _ ⟨q, h₂, congrArg Sum.inl (e₁.eq_symm_apply.2 hy.symm),
        congrArg Sum.inr hy'.symm⟩
    have hlink : ∀ x, x ≠ K → E (.inl x) (.inr (e₂ x)) := by
      intro x hx
      by_cases hxP : x = P
      · exact hxP ▸ hP
      obtain ⟨q, hq⟩ := h.surjective₂ (e₂ x)
      have h₂ : ¬ I₂ q := fun i => hx (e₂.injective (hq.symm.trans ((h.small₂ q).2 i)))
      have h₁ : ¬ I₁ q := fun i => hxP (e₂.injective (hq.symm.trans (h.side₂ q i h₂)))
      obtain ⟨y, hy, hy'⟩ := h.off q h₁ h₂
      obtain rfl : y = x := e₂.injective (hy'.symm.trans hq)
      exact .rel _ _ ⟨q, h₂, congrArg Sum.inl (e₁.eq_symm_apply.2 hy.symm),
        congrArg Sum.inr hy'.symm⟩
    let rep : Option C → C ⊕ X₂ := fun o => o.elim (.inr (e₂ K)) Sum.inl
    have hrep : ∀ w, E w (rep (saddleLabel e₂ K P w)) := by
      rintro (x | X)
      · by_cases hx : x = K
        · simp only [saddleLabel, Sum.elim_inl, hx, if_true]
          exact .trans _ _ _ hK (.symm _ _ hP)
        · simp only [saddleLabel, Sum.elim_inl, hx, if_false]
          exact .refl _
      · obtain ⟨x, rfl⟩ := e₂.surjective X
        by_cases hx : x = K
        · simp only [saddleLabel, Sum.elim_inr, e₂.symm_apply_apply, hx, if_true]
          exact .refl _
        · simp only [saddleLabel, Sum.elim_inr, e₂.symm_apply_apply, hx, if_false]
          exact .symm _ _ (hlink x hx)
    intro e
    exact .trans _ _ _ (hrep u) (e ▸ .symm _ _ (hrep v))
  · intro e
    induction e with
    | rel a b r =>
      obtain ⟨q, hq, rfl, rfl⟩ := r
      exact h.saddleLabel_link (e₁.apply_symm_apply _).symm hq
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i j => exact i.trans j

end BigonPair

open Canon.BarNatan (UndottedCob)

variable {S T : Canon.BarNatan.Smoothing 0}

/-- The saddle read along the renaming above it: `K` below joins `P`. -/
theorem labelledSurface_saddleLabel (e : S.Circle ≃ T.Circle) {K P : S.Circle} (hne : P ≠ K) :
    labelledSurface (saddleLabel e K P ∘ Sum.map id e) (fun _ => 0) =
      labelledSurface (Function.update (Sum.elim id id : S.Circle ⊕ S.Circle → S.Circle) (.inl K) P)
        fun _ => 0 := by
  refine labelledSurface_congr (fun u v => ?_) fun _ => rfl
  rcases u with u | u <;> rcases v with v | v <;> by_cases hu : u = K <;> by_cases hv : v = K <;>
    simp [saddleLabel, hu, hv, hne, hne.symm, Ne.symm]

/-- The saddle turned over, read along the renaming below it: `K` above joins `P`. -/
theorem labelledSurface_saddleLabel_swap (e : S.Circle ≃ T.Circle) {K P : S.Circle}
    (hne : P ≠ K) :
    labelledSurface ((saddleLabel e K P ∘ Sum.swap) ∘ Sum.map e id) (fun _ => 0) =
      labelledSurface (Function.update (Sum.elim id id : S.Circle ⊕ S.Circle → S.Circle) (.inr K) P)
        fun _ => 0 := by
  refine labelledSurface_congr (fun u v => ?_) fun _ => rfl
  rcases u with u | u <;> rcases v with v | v <;> by_cases hu : u = K <;> by_cases hv : v = K <;>
    simp [saddleLabel, hu, hv, hne, hne.symm, Ne.symm]

/-- **The move relation on cylinders**: `K` joining `P` below less `K` joining `P` above is the
flip of `K`. -/
theorem flipCircles_eq_update_sub_update (S : Canon.BarNatan.Smoothing 0) {K P : S.Circle}
    (hne : P ≠ K) :
    labelledSurface (Function.update (Sum.elim id id : S.Circle ⊕ S.Circle → S.Circle) (.inl K) P)
        (fun _ => 0) -
      labelledSurface (Function.update (Sum.elim id id : S.Circle ⊕ S.Circle → S.Circle) (.inr K) P)
        (fun _ => 0) = flipCircles S {K} := by
  let O := circleLoops S
  let f : O.Loop ⊕ O.Loop → O.Loop := Sum.elim id id
  have hflip : flipSet O {K} = flipLoop O K := by
    rw [← insert_empty, flipSet_insert (Finset.notMem_empty K), flipSet_empty, Category.comp_id]
  have h := flipLoop_comp_surf f (fun _ => 0) 0 K P hne ⟨.inl P, rfl⟩
    ⟨.inr K, Sum.inr_ne_inl, rfl⟩
  rw [← Cobordism.id_eq_surf, Cob3l.homMk_id, Category.comp_id] at h
  have hjoin : Cobordism.surf (Cobordism.joinLabel f (.inl K) P)
      (Cobordism.joinGenus (fun _ => 0) (f (.inl K)) P) 0 =
      Cobordism.surf (Function.update f (.inr K) P) (fun _ => 0) 0 := by
    refine Cobordism.surf_ext (fun u v => ?_) (fun u => ?_) rfl
    · rcases u with u | u <;> rcases v with v | v <;> by_cases hu : u = K <;>
      by_cases hv : v = K <;>
        simp [f, Cobordism.joinLabel, hu, hv, hne, hne.symm, Ne.symm]
    · simp only [Cobordism.joinLabel]
      split_ifs <;> simp [Cobordism.joinGenus]
  rw [hjoin] at h
  rw [flipCircles, hflip, h, show ∀ a b : Cob3l.of O ⟶ Cob3l.of O,
    undottedMap (a - b) = undottedMap a - undottedMap b from fun a b => toUndotted.map_sub,
    Preadditive.sub_comp, Preadditive.comp_sub]
  rfl

end BarNatan
