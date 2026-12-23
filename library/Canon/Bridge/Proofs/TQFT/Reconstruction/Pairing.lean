/-
The states of matchings of self-dual colours.
-/
import Canon.Bridge.Proofs.TQFT.Reconstruction.States
import Canon.Lemmas.TQFT.Reconstruction.MatchingTensor
import Mathlib.Data.Fintype.Card

/-!
# The states of matchings

A matching of the members of a family of self-dual colours gives a state: the product of the cups
of its pairs.  It does not depend on the order of the pairs or of the members of a pair.

## Main definitions

* `TensorReconstruction.Seed.IsPairing`.

## Main results

* `TensorReconstruction.Seed.IsPairing.unique`, `TensorReconstruction.Seed.exists_isPairing`,
  `TensorReconstruction.Seed.IsPairing.exists_front`.
-/

open CategoryTheory MonoidalCategory Canon.MonoidalElbows

noncomputable section

namespace TensorReconstruction

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {G : Type} {X : G → C}

/-- One member of a colour. -/
abbrev single (g : G) : Unit → G := fun _ => g

/-- Two members of a colour. -/
abbrev pairFam (g : G) : Unit ⊕ Unit → G := Sum.elim (single g) (single g)

variable (X) in
/-- The product of one member is its object. -/
def singleIso (g : G) : prodObj X (single g) ≅ X g :=
  Lab.cohIso (stdLab X (single g)) ⟨[()], (ρ_ (X g)).symm⟩
    ((List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_singleton _)).2 fun _ => by
      simp)
    (Finset.nodup_toList _)

/-- Pointwise equal bijections give the same morphism. -/
theorem relabel_hom_congr {L L' : Type} [Fintype L] [Fintype L'] {c : L → G} {c' : L' → G}
    {σ τ : L ≃ L'} (e : ∀ l, σ l = τ l) (h : ∀ l, c' (σ l) = c l) (h' : ∀ l, c' (τ l) = c l) :
    (relabel (X := X) σ h).hom = (relabel τ h').hom :=
  congrArg Iso.hom (relabel_congr e h h')

/-- A bijection that fixes every member gives the identity. -/
theorem relabel_hom_eq_id {L : Type} [Fintype L] {c : L → G} {σ : L ≃ L} (e : ∀ l, σ l = l)
    (h : ∀ l, c (σ l) = c l) : (relabel (X := X) σ h).hom = 𝟙 _ := by
  rw [relabel_congr (τ := Equiv.refl L) e h fun _ => rfl, relabel_refl, Iso.refl_hom]

/-- Relabelling the left factor of a product of states relabels that state. -/
theorem mulState_relabel_left {L L' M : Type} [Fintype L] [Fintype L'] [Fintype M] {c : L → G}
    {c' : L' → G} {d : M → G} (x : State X c) (y : State X c') (σ : L ≃ M)
    (h : ∀ l, d (σ l) = c l)
    (hs : ∀ l, Sum.elim d c' (σ.sumCongr (Equiv.refl L') l) = Sum.elim c c' l) :
    mulState x y ≫ (relabel (σ.sumCongr (Equiv.refl L')) hs).hom =
      mulState (x ≫ (relabel σ h).hom) y := by
  rw [mulState_relabel x y σ (Equiv.refl L') h (fun _ => rfl) hs]
  exact congrArg (mulState _)
    ((congrArg (y ≫ ·) (relabel_hom_eq_id (c := c') (fun _ => rfl) _)).trans (Category.comp_id y))

/-- Relabelling the right factor of a product of states relabels that state. -/
theorem mulState_relabel_right {L L' M : Type} [Fintype L] [Fintype L'] [Fintype M] {c : L → G}
    {c' : L' → G} {d : M → G} (x : State X c) (y : State X c') (τ : L' ≃ M)
    (h : ∀ l, d (τ l) = c' l)
    (hs : ∀ l, Sum.elim c d ((Equiv.refl L).sumCongr τ l) = Sum.elim c c' l) :
    mulState x y ≫ (relabel ((Equiv.refl L).sumCongr τ) hs).hom =
      mulState x (y ≫ (relabel τ h).hom) := by
  rw [mulState_relabel x y (Equiv.refl L) τ (fun _ => rfl) h hs]
  exact congrArg (mulState · _)
    ((congrArg (x ≫ ·) (relabel_hom_eq_id (c := c) (fun _ => rfl) _)).trans (Category.comp_id x))

/-- A bijection of two disjoint unions which fixes the first part gives one of the second. -/
theorem exists_restrict {A B B' : Type} (τ : A ⊕ B ≃ A ⊕ B')
    (h : ∀ a, τ (Sum.inl a) = Sum.inl a) : ∃ θ : B ≃ B', ∀ b, τ (Sum.inr b) = Sum.inr (θ b) := by
  have key : ∀ b, ∃ b', τ (Sum.inr b) = Sum.inr b' := fun b => by
    rcases hb : τ (Sum.inr b) with a | b'
    · exact absurd (τ.injective (hb.trans (h a).symm)) Sum.inr_ne_inl
    · exact ⟨b', rfl⟩
  choose θ hθ using key
  refine ⟨Equiv.ofBijective θ ⟨fun b b' e => Sum.inr_injective (τ.injective (by rw [hθ, hθ, e])),
    fun b' => ?_⟩, hθ⟩
  obtain ⟨a | b, hb⟩ := τ.surjective (Sum.inr b')
  · exact absurd ((h a).symm.trans hb) Sum.inl_ne_inr
  · exact ⟨b, Sum.inr_injective ((hθ b).symm.trans hb)⟩

/-- The exchange of the first two of three parts. -/
def leftCommEquiv (A B D : Type) : A ⊕ (B ⊕ D) ≃ B ⊕ (A ⊕ D) :=
  (Equiv.sumAssoc A B D).symm.trans
    (((Equiv.sumComm A B).sumCongr (Equiv.refl D)).trans (Equiv.sumAssoc B A D))

/-- The first two of three states may be exchanged. -/
theorem mulState_leftComm {A B D : Type} [Fintype A] [Fintype B] [Fintype D] {a : A → G}
    {b : B → G} {d : D → G} (x : State X a) (y : State X b) (z : State X d)
    (h : ∀ l, Sum.elim b (Sum.elim a d) (leftCommEquiv A B D l) =
      Sum.elim a (Sum.elim b d) l) :
    mulState x (mulState y z) ≫ (relabel (leftCommEquiv A B D) h).hom =
      mulState y (mulState x z) := by
  have h₁ : ∀ l, Sum.elim a (Sum.elim b d) (Equiv.sumAssoc A B D l) =
      Sum.elim (Sum.elim a b) d l := by rintro ((_ | _) | _) <;> rfl
  have h₂ : ∀ l, Sum.elim b (Sum.elim a d) (Equiv.sumAssoc B A D l) =
      Sum.elim (Sum.elim b a) d l := by rintro ((_ | _) | _) <;> rfl
  have h₃ : ∀ l, Sum.elim b a (Equiv.sumComm A B l) = Sum.elim a b l := by
    rintro (_ | _) <;> rfl
  have h₄ : ∀ l, Sum.elim (Sum.elim b a) d ((Equiv.sumComm A B).sumCongr (Equiv.refl D) l) =
      Sum.elim (Sum.elim a b) d l := by rintro ((_ | _) | _) <;> rfl
  rw [← mulState_assoc x y z h₁, ← mulState_assoc y x z h₂, Category.assoc, relabel_trans,
    ← mulState_comm x y h₃]
  rw [← mulState_relabel_left _ z (Equiv.sumComm A B) h₃ h₄, Category.assoc, relabel_trans]
  exact congrArg (mulState (mulState x y) z ≫ ·)
    (relabel_hom_congr (by rintro ((_ | _) | _) <;> rfl) _ _)

namespace Seed

variable (S : Seed X)

/-- The cup of a colour as a state. -/
def cupPair (g : G) : State X (pairFam g) :=
  S.cup g ≫ ((singleIso X g).inv ⊗ₘ (singleIso X g).inv) ≫ (mulIso _ _).hom

/-- The cup of a colour does not change when its two members are exchanged. -/
theorem cupPair_comm (g : G) (h : ∀ l, pairFam g (Equiv.sumComm Unit Unit l) = pairFam g l) :
    S.cupPair g ≫ (relabel (Equiv.sumComm Unit Unit) h).hom = S.cupPair g := by
  rw [cupPair, Category.assoc, Category.assoc, ← mulIso_comm (single g) (single g) h,
    BraidedCategory.braiding_naturality_assoc, reassoc_of% (S.isCup_cup g).braid]

/-- The state is the product of the cups of the pairs of the matching. -/
inductive IsPairing : ∀ {L : Type} [Fintype L] (c : L → G), (L → L) → State X c → Prop
  /-- No pairs. -/
  | nil {L : Type} [Fintype L] [IsEmpty L] (c : L → G) (π : L → L) :
      IsPairing c π (emptyState c)
  /-- One more pair. -/
  | step {L : Type} [Fintype L] {L' : Type} [Fintype L'] (g : G) {c' : L' → G} {π' : L' → L'}
      {y : State X c'} (hy : IsPairing c' π' y) {c : L → G} {π : L → L}
      (σ : (Unit ⊕ Unit) ⊕ L' ≃ L) (h : ∀ l, c (σ l) = Sum.elim (pairFam g) c' l)
      (hπ : ∀ l, π (σ l) = σ (Sum.map Sum.swap π' l)) :
      IsPairing c π (mulState (S.cupPair g) y ≫ (relabel σ h).hom)

variable {S}

/-- A state equal to the pairing state of a matching is its pairing state. -/
theorem IsPairing.of_eq {L : Type} [Fintype L] {c : L → G} {π : L → L} {x x' : State X c}
    (hx : S.IsPairing c π x) (e : x' = x) : S.IsPairing c π x' :=
  e ▸ hx

/-- Pairing states are kept by relabelling. -/
theorem IsPairing.relabel {L : Type} [Fintype L] {c : L → G} {π : L → L} {x : State X c}
    (hx : S.IsPairing c π x) {M : Type} [Fintype M] {d : M → G} {ρ : M → M} (τ : L ≃ M)
    (h : ∀ l, d (τ l) = c l) (hρ : ∀ l, ρ (τ l) = τ (π l)) :
    S.IsPairing d ρ (x ≫ (TensorReconstruction.relabel τ h).hom) := by
  cases hx with
  | nil =>
    have : IsEmpty M := τ.symm.isEmpty
    refine (IsPairing.nil d ρ).of_eq ?_
    rw [emptyState, emptyState, ← cancel_mono (emptyIso (X := X) d).hom, Category.assoc,
      Iso.inv_hom_id, Iso.inv_comp_eq, Category.comp_id]
    exact Lab.IsCoh.unique
      ((Lab.isCoh_cohIso_hom _ _ _ _).comp (Lab.isCoh_cohIso_hom _ _ _ _))
      (isCoh_emptyIso c τ h) (nodup_labIn_word h τ.injective)
  | step g hy σ hσ hπ =>
    refine (IsPairing.step g hy (σ.trans τ) (fun l => (h (σ l)).trans (hσ l)) fun l => ?_).of_eq ?_
    · rw [Equiv.trans_apply, Equiv.trans_apply, hρ, hπ]
    · rw [Category.assoc, relabel_trans]

/-- Pairing states side by side are a pairing state. -/
theorem IsPairing.mul {L : Type} [Fintype L] {c : L → G} {π : L → L} {x : State X c}
    (hx : S.IsPairing c π x) {M : Type} [Fintype M] {d : M → G} {ρ : M → M} {y : State X d}
    (hy : S.IsPairing d ρ y) : S.IsPairing (Sum.elim c d) (Sum.map π ρ) (mulState x y) := by
  induction hx with
  | @nil L _ _ c π =>
    have h : ∀ l, d (Equiv.emptySum L M l) = Sum.elim c d l := by
      rintro (l | _)
      · exact isEmptyElim l
      · rfl
    have h' : ∀ l, Sum.elim c d ((Equiv.emptySum L M).symm l) = d l := fun _ => rfl
    refine (hy.relabel (Equiv.emptySum L M).symm h' fun _ => rfl).of_eq ?_
    conv_rhs => rw [← mulState_emptyState y h, Category.assoc, relabel_trans]
    exact ((congrArg (mulState (emptyState c) y ≫ ·) (relabel_hom_eq_id
      (fun l => (Equiv.emptySum L M).symm_apply_apply l) _)).trans (Category.comp_id _)).symm
  | @step L _ L' _ g c' π' y' hy' c π σ h hπ ih =>
    have hm := fun (l : ((Unit ⊕ Unit) ⊕ L') ⊕ M) => show
      Sum.elim c d (σ.sumCongr (Equiv.refl M) l) = Sum.elim (Sum.elim (pairFam g) c') d l by
        rcases l with l | l
        · exact h l
        · rfl
    have ha : ∀ l, Sum.elim (pairFam g) (Sum.elim c' d) (Equiv.sumAssoc _ L' M l) =
        Sum.elim (Sum.elim (pairFam g) c') d l := by rintro ((_ | _) | _) <;> rfl
    have hs : ∀ l, Sum.elim c d
        (((Equiv.sumAssoc _ L' M).symm.trans (σ.sumCongr (Equiv.refl M))) l) =
        Sum.elim (pairFam g) (Sum.elim c' d) l := by
      rintro (l | l | l)
      · exact h (Sum.inl l)
      · exact h (Sum.inr l)
      · rfl
    refine (IsPairing.step g ih ((Equiv.sumAssoc _ L' M).symm.trans (σ.sumCongr (Equiv.refl M)))
      hs ?_).of_eq ?_
    · rintro (l | l | l)
      · exact congrArg Sum.inl (hπ (Sum.inl l))
      · exact congrArg Sum.inl (hπ (Sum.inr l))
      · rfl
    · rw [← mulState_relabel_left _ y σ h hm,
        ← mulState_assoc (S.cupPair g) y' y ha, Category.assoc, relabel_trans]
      exact congrArg (_ ≫ ·) (relabel_hom_congr (by rintro ((_ | _) | _) <;> rfl) _ _)

/-- A function with a pairing state is a matching. -/
theorem IsPairing.isMatching {L : Type} [Fintype L] {c : L → G} {π : L → L} {x : State X c}
    (hx : S.IsPairing c π x) : IsMatching c π := by
  induction hx with
  | nil => exact ⟨fun l => isEmptyElim l, fun l => isEmptyElim l, fun l => isEmptyElim l⟩
  | step g _ σ h hπ ih =>
    refine ⟨σ.forall_congr_right.1 fun l => ?_, σ.forall_congr_right.1 fun l e => ?_,
      σ.forall_congr_right.1 fun l => ?_⟩
    · rw [hπ, hπ, Sum.map_map]
      rcases l with l | l
      · simp
      · simp [ih.involutive l]
    · rw [hπ] at e
      rcases l with (l | l) | l
      all_goals have e' := σ.injective e
      · simp at e'
      · simp at e'
      · exact ih.apply_ne l (Sum.inr_injective e')
    · rw [hπ, h, h]
      rcases l with (l | l) | l
      · rfl
      · rfl
      · exact ih.colour l

/-- Any member can be brought to the front. -/
theorem IsPairing.exists_front {L : Type} [Fintype L] {c : L → G} {π : L → L} {x : State X c}
    (hx : S.IsPairing c π x) (a : L) :
    ∃ (g : G) (L' : Type) (_ : Fintype L') (c' : L' → G) (π' : L' → L') (y : State X c')
      (σ : (Unit ⊕ Unit) ⊕ L' ≃ L) (h : ∀ l, c (σ l) = Sum.elim (pairFam g) c' l),
      S.IsPairing c' π' y ∧ (∀ l, π (σ l) = σ (Sum.map Sum.swap π' l)) ∧
        σ (Sum.inl (Sum.inl ())) = a ∧
        x = mulState (S.cupPair g) y ≫ (TensorReconstruction.relabel σ h).hom := by
  induction hx with
  | nil => exact isEmptyElim a
  | @step L _ L' _ g c' π' y hy c π σ h hπ ih =>
    rcases hl : σ.symm a with (l | l) | b
    · exact ⟨g, L', inferInstance, c', π', y, σ, h, hy, hπ, ((σ.symm_apply_eq).1 hl).symm, rfl⟩
    · have hc : ∀ l, pairFam g (Equiv.sumComm Unit Unit l) = pairFam g l := by
        rintro (_ | _) <;> rfl
      have hs : ∀ l, Sum.elim (pairFam g) c'
          ((Equiv.sumComm Unit Unit).sumCongr (Equiv.refl L') l) = Sum.elim (pairFam g) c' l := by
        rintro ((_ | _) | _) <;> rfl
      refine ⟨g, L', inferInstance, c', π', y,
        ((Equiv.sumComm Unit Unit).sumCongr (Equiv.refl L')).trans σ,
        fun l => (h _).trans (hs l), hy, fun l => ?_, ((σ.symm_apply_eq).1 hl).symm, ?_⟩
      · rw [Equiv.trans_apply, hπ, Equiv.trans_apply]
        rcases l with (_ | _) | _ <;> rfl
      · conv_lhs => arg 1; rw [← S.cupPair_comm g hc,
          ← mulState_relabel_left _ y (Equiv.sumComm Unit Unit) hc hs]
        rw [Category.assoc, relabel_trans]
    · obtain ⟨g₂, L₂, _, c₂, π₂, y₂, σ₂, h₂, hy₂, hπ₂, ha₂, rfl⟩ := ih b
      let U := Unit ⊕ Unit
      let θ : U ⊕ (U ⊕ L₂) ≃ L :=
        (leftCommEquiv U U L₂).trans (((Equiv.refl U).sumCongr σ₂).trans σ)
      have hl₂ : ∀ l, Sum.elim (pairFam g) (Sum.elim (pairFam g₂) c₂) (leftCommEquiv U U L₂ l) =
          Sum.elim (pairFam g₂) (Sum.elim (pairFam g) c₂) l := by
        rintro (_ | _ | _) <;> rfl
      have hm : ∀ l, Sum.elim (pairFam g) c' ((Equiv.refl U).sumCongr σ₂ l) =
          Sum.elim (pairFam g) (Sum.elim (pairFam g₂) c₂) l := by
        rintro (l | l)
        · rfl
        · exact h₂ l
      have hθ : ∀ l, c (θ l) = Sum.elim (pairFam g₂) (Sum.elim (pairFam g) c₂) l := fun l =>
        (h _).trans ((hm _).trans (hl₂ l))
      refine ⟨g₂, U ⊕ L₂, inferInstance, Sum.elim (pairFam g) c₂, Sum.map Sum.swap π₂,
        mulState (S.cupPair g) y₂, θ, hθ,
        (IsPairing.step g hy₂ (Equiv.refl _) (fun _ => rfl) fun _ => rfl).of_eq
          ((congrArg (mulState (S.cupPair g) y₂ ≫ ·)
            (relabel_hom_eq_id (fun _ => rfl) _)).trans (Category.comp_id _)).symm,
        fun l => ?_, ?_, ?_⟩
      · show π (σ _) = σ _
        rw [hπ]
        refine congrArg σ ?_
        rcases l with l | l | l
        · exact congrArg Sum.inr (hπ₂ (Sum.inl l))
        · rfl
        · exact congrArg Sum.inr (hπ₂ (Sum.inr l))
      · show σ (Sum.inr (σ₂ (Sum.inl (Sum.inl ())))) = a
        rw [ha₂]
        exact ((σ.symm_apply_eq).1 hl).symm
      · rw [← mulState_relabel_right _ _ σ₂ h₂ hm, ← mulState_leftComm (S.cupPair g₂)
          (S.cupPair g) y₂ hl₂, Category.assoc, Category.assoc,
          relabel_trans]
        exact congrArg (_ ≫ ·) (relabel_trans _ _ _ _)

/-- A matching has one pairing state only. -/
theorem IsPairing.unique {L : Type} [Fintype L] {c : L → G} {π : L → L} {x y : State X c}
    (hx : S.IsPairing c π x) (hy : S.IsPairing c π y) : x = y := by
  induction hy with
  | nil c π =>
    cases hx with
    | nil => rfl
    | step g _ σ _ _ => exact isEmptyElim (σ (Sum.inl (Sum.inl ())))
  | @step L _ L' _ g c' π' y hy c π σ h hπ ih =>
    obtain ⟨g₂, L₂, _, c₂, π₂, y₂, σ₂, h₂, hy₂, hπ₂, ha, rfl⟩ :=
      hx.exists_front (σ (Sum.inl (Sum.inl ())))
    obtain rfl : g₂ = g := by
      have e := h₂ (Sum.inl (Sum.inl ()))
      rw [ha, h] at e
      exact e.symm
    have hfront : ∀ u : Unit ⊕ Unit, σ₂ (Sum.inl u) = σ (Sum.inl u) := by
      rintro (u | u)
      · exact ha
      · exact (hπ₂ (Sum.inl (Sum.inl u))).symm.trans (((congrArg π ha).trans
          (hπ (Sum.inl (Sum.inl u)))))
    obtain ⟨θ, hθ⟩ := exists_restrict (σ₂.trans σ.symm) fun u => by simp [hfront]
    have hσ₂ : ∀ b, σ₂ (Sum.inr b) = σ (Sum.inr (θ b)) := fun b =>
      (σ.symm_apply_eq).1 (hθ b)
    have hθc : ∀ b, c' (θ b) = c₂ b := fun b =>
      (h (Sum.inr (θ b))).symm.trans ((congrArg c (hσ₂ b).symm).trans (h₂ (Sum.inr b)))
    have hθπ : ∀ b, π' (θ b) = θ (π₂ b) := fun b => by
      have e := hπ₂ (Sum.inr b)
      rw [hσ₂, hπ] at e
      exact Sum.inr_injective (σ.injective (e.trans (hσ₂ (π₂ b))))
    have hm : ∀ l, Sum.elim (pairFam g₂) c' ((Equiv.refl (Unit ⊕ Unit)).sumCongr θ l) =
        Sum.elim (pairFam g₂) c₂ l := by
      rintro (l | l)
      · rfl
      · exact hθc l
    rw [← ih (hy₂.relabel θ hθc hθπ)]
    rw [← mulState_relabel_right _ _ θ hθc hm]
    rw [Category.assoc, relabel_trans]
    refine congrArg (_ ≫ ·) (relabel_hom_congr (fun l => ?_) _ _)
    rcases l with l | l
    · exact hfront l
    · exact hσ₂ l

variable (S)

/-- Every matching has a pairing state. -/
theorem exists_isPairing {L : Type} [Fintype L] (c : L → G) {π : L → L} (hπ : IsMatching c π) :
    ∃ x, S.IsPairing c π x := by
  classical
  induction hn : Fintype.card L using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    rcases isEmpty_or_nonempty L with hL | ⟨⟨a⟩⟩
    · exact ⟨_, .nil c π⟩
    · let P : L → Prop := fun l => l ≠ a ∧ l ≠ π a
      have hP : ∀ l, P l → P (π l) := fun l hl =>
        ⟨fun e => hl.2 (hπ.involutive.injective (e.trans (hπ.involutive a).symm)),
          fun e => hl.1 (hπ.involutive.injective e)⟩
      let π' : {l // P l} → {l // P l} := fun l => ⟨π l.1, hP l.1 l.2⟩
      obtain ⟨y, hy⟩ := ih (Fintype.card {l // P l}) (by
        rw [← hn]
        exact Fintype.card_subtype_lt (x := a) fun h => h.1 rfl) (fun l : {l // P l} => c l.1)
        (π := π') ⟨fun l => Subtype.ext (hπ.involutive l.1),
          fun l e => hπ.apply_ne l.1 (congrArg Subtype.val e), fun l => hπ.colour l.1⟩ rfl
      let f : (Unit ⊕ Unit) ⊕ {l // P l} → L := Sum.elim (Sum.elim (fun _ => a) fun _ =>
          π a) Subtype.val
      have hf : Function.Bijective f := by
        refine ⟨?_, fun l => ?_⟩
        · rintro ((_ | _) | ⟨l, hl⟩) ((_ | _) | ⟨l', hl'⟩) e <;> simp [f] at e ⊢
          · exact absurd e (hπ.apply_ne a).symm
          · exact absurd e.symm hl'.1
          · exact absurd e (hπ.apply_ne a)
          · exact absurd e.symm hl'.2
          · exact absurd e hl.1
          · exact absurd e hl.2
          · exact e
        · by_cases h1 : l = a
          · exact ⟨Sum.inl (Sum.inl ()), h1.symm⟩
          by_cases h2 : l = π a
          · exact ⟨Sum.inl (Sum.inr ()), h2.symm⟩
          · exact ⟨Sum.inr ⟨l, h1, h2⟩, rfl⟩
      refine ⟨_, IsPairing.step (c a) hy (Equiv.ofBijective f hf) ?_ ?_⟩
      · rintro ((_ | _) | l)
        exacts [rfl, hπ.colour a, rfl]
      · rintro ((_ | _) | l)
        exacts [rfl, hπ.involutive a, rfl]

end Seed

end TensorReconstruction
