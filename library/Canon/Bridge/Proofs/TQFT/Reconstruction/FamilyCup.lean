/-
Cups of families and the mirror of a state.
-/
import Canon.Bridge.Proofs.TQFT.Reconstruction.Contraction

/-!
# Cups of families and the mirror of a state

Every family of self-dual colours has a cup whose state is the pairing state of the matching of
each member with its copy.  Such a cup mirrors a state into another one with the conjugate form.

## Main definitions

* `TensorReconstruction.Seed.familyCup`, `TensorReconstruction.Seed.mirror`.

## Main results

* `TensorReconstruction.box_exchange`, `TensorReconstruction.Seed.exists_isCup`,
  `TensorReconstruction.Seed.pair_mirror`,
  `TensorReconstruction.Seed.pair_mulState_mirror`.
-/

open CategoryTheory MonoidalCategory Canon.MonoidalElbows

noncomputable section

namespace TensorReconstruction

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {G : Type} {X : G → C}

/-- An empty state on the right is a unit for the product of states. -/
theorem mulState_emptyState_right {L L' : Type} [Fintype L] [Fintype L'] [IsEmpty L'] {c : L → G}
    {c' : L' → G} (x : State X c) (h : ∀ l, c (Equiv.sumEmpty L L' l) = Sum.elim c c' l) :
    mulState x (emptyState c') ≫ (relabel (Equiv.sumEmpty L L') h).hom = x := by
  rw [mulState, Category.assoc, Category.assoc, mulIso_emptyRight c c' h, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, emptyState, Iso.inv_hom_id, Category.comp_id, tensorHom_id,
    rightUnitor_naturality, unitors_inv_equal, Iso.inv_hom_id_assoc]

/-- Exchanging the middle two of four families keeps the colours. -/
theorem exchange_colour {A B A' B' : Type} (a : A → G) (b : B → G) (a' : A' → G) (b' : B' → G) :
    ∀ l, Sum.elim (Sum.elim a a') (Sum.elim b b') (Equiv.sumSumSumComm A B A' B' l) =
      Sum.elim (Sum.elim a b) (Sum.elim a' b') l := by
  rintro ((_ | _) | (_ | _)) <;> rfl

/-- Exchanging the middle two factors matches the relabelling that exchanges the middle two
families. -/
theorem mulIso_middleFour {A B A' B' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    (a : A → G) (b : B → G) (a' : A' → G) (b' : B' → G)
    (h : ∀ l, Sum.elim (Sum.elim a a') (Sum.elim b b') (Equiv.sumSumSumComm A B A' B' l) =
      Sum.elim (Sum.elim a b) (Sum.elim a' b') l) :
    tensorμ _ _ _ _ ≫ ((mulIso (X := X) a a').hom ⊗ₘ (mulIso b b').hom) ≫ (mulIso _ _).hom =
      ((mulIso a b).hom ⊗ₘ (mulIso a' b').hom) ≫ (mulIso _ _).hom ≫
        (relabel (Equiv.sumSumSumComm A B A' B') h).hom := by
  refine Lab.IsCoh.unique
    ((isCoh_tensorμ _ _ _ _).comp
      (((isCoh_mulIso a a' Sum.inl fun _ => rfl).tensor
        (isCoh_mulIso b b' Sum.inr fun _ => rfl)).comp (Lab.isCoh_cohIso_hom _ _ _ _)))
    (((isCoh_mulIso a b (Equiv.sumSumSumComm A B A' B' ∘ Sum.inl) fun l => h (Sum.inl l)).tensor
        (isCoh_mulIso a' b' (Equiv.sumSumSumComm A B A' B' ∘ Sum.inr)
          fun l => h (Sum.inr l))).comp
      ((isCoh_mulIso _ _ (Equiv.sumSumSumComm A B A' B') h).comp (Lab.isCoh_cohIso_hom _ _ _ _))) ?_
  refine List.nodup_append.2 ⟨nodup_labIn_tensor (f := Equiv.sumSumSumComm A B A' B' ∘ Sum.inl)
      (fun l => h (Sum.inl (Sum.inl l))) (fun l => h (Sum.inl (Sum.inr l)))
      ((Equiv.injective _).comp Sum.inl_injective),
    nodup_labIn_tensor (f := Equiv.sumSumSumComm A B A' B' ∘ Sum.inr)
      (fun l => h (Sum.inr (Sum.inl l))) (fun l => h (Sum.inr (Sum.inr l)))
      ((Equiv.injective _).comp Sum.inr_injective), ?_⟩
  intro x hx y hy e
  rcases List.mem_append.1 hx with hx | hx <;> rcases List.mem_append.1 hy with hy | hy <;>
    obtain ⟨l, rfl⟩ := (mem_labIn_word _ _ x).1 hx <;>
    obtain ⟨l', rfl⟩ := (mem_labIn_word _ _ y).1 hy <;>
    simp at e

/-- Four morphisms side by side commute with the exchange of the inner two. -/
theorem box_exchange {A B A' B' D E D' E' : Type} [Fintype A] [Fintype B] [Fintype A']
    [Fintype B'] [Fintype D] [Fintype E] [Fintype D'] [Fintype E']
    {a : A → G} {b : B → G} {a' : A' → G} {b' : B' → G} {d : D → G} {e : E → G} {d' : D' → G}
    {e' : E' → G} (f : prodObj X a ⟶ prodObj X d) (g : prodObj X b ⟶ prodObj X e)
    (f' : prodObj X a' ⟶ prodObj X d') (g' : prodObj X b' ⟶ prodObj X e') :
    box (box f g) (box f' g') ≫
        (relabel (Equiv.sumSumSumComm D E D' E') (exchange_colour d e d' e')).hom =
      (relabel (Equiv.sumSumSumComm A B A' B') (exchange_colour a b a' b')).hom ≫
        box (box f f') (box g g') := by
  rw [← cancel_epi (((mulIso a b).hom ⊗ₘ (mulIso a' b').hom) ≫ (mulIso _ _).hom)]
  simp only [Category.assoc]
  rw [← reassoc_of% (mulIso_middleFour (X := X) a b a' b' (exchange_colour a b a' b'))]
  simp only [box, Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom_assoc]
  rw [← tensorHom_comp_tensorHom_assoc (f ⊗ₘ g),
    ← mulIso_middleFour d e d' e' (exchange_colour d e d' e'), tensorμ_natural_assoc,
    tensorHom_comp_tensorHom_assoc]

namespace Seed

variable (S : Seed X)

/-- The cup of a colour is the pairing state of the exchange of its two members. -/
theorem isPairing_cupPair (g : G) : S.IsPairing (pairFam g) Sum.swap (S.cupPair g) := by
  have h : ∀ l, pairFam g (Equiv.sumEmpty (Unit ⊕ Unit) Empty l) =
      Sum.elim (pairFam g) (fun e : Empty => e.elim) l := by
    rintro (l | l)
    exacts [rfl, l.elim]
  refine (IsPairing.step g (IsPairing.nil (fun e : Empty => e.elim) id) _ h ?_).of_eq
    (mulState_emptyState_right _ h).symm
  rintro (l | l)
  exacts [rfl, l.elim]

/-- Every family has a cup with the pairing state of the copies. -/
theorem exists_isCup {L : Type} [Fintype L] (c : L → G) :
    ∃ x, S.IsCup x ∧ S.IsPairing (Sum.elim c c) Sum.swap (cupState (X := X) (c := c) x) := by
  classical
  induction hn : Fintype.card L using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    rcases isEmpty_or_nonempty L with hL | ⟨⟨a⟩⟩
    · have h₁ : S.IsCup (λ_ (𝟙_ C)).inv := by
        constructor
        · simp [unitors_inv_equal]
        · rw [Reversal.IsUnitary.dag_inv (S.dag_leftUnitor _), zigzag]
          monoidal
      refine ⟨_, h₁.transport (Reversal.IsUnitary.symm (S.isUnitary_emptyIso c)), ?_⟩
      refine (((IsPairing.nil c id).mul (IsPairing.nil c id)).relabel (Equiv.refl (L ⊕ L))
        (fun _ => rfl) fun l => isEmptyElim l).of_eq ?_
      refine Eq.trans ?_ ((congrArg (_ ≫ ·) (relabel_hom_eq_id (fun _ => rfl) _)).trans
        (Category.comp_id _)).symm
      rw [cupState, mulState, emptyState, Category.assoc]
      rfl
    · obtain ⟨y, hy, hy'⟩ := ih (Fintype.card {l // l ≠ a}) (by
        rw [← hn]
        exact Fintype.card_subtype_lt (x := a) fun h => h rfl) (fun l : {l // l ≠ a} => c l.1) rfl
      let f : Unit ⊕ {l // l ≠ a} → L := Sum.elim (fun _ => a) Subtype.val
      have hf : Function.Bijective f := by
        refine ⟨?_, fun l => ?_⟩
        · rintro (_ | ⟨l, hl⟩) (_ | ⟨l', hl'⟩) e <;> simp [f] at e ⊢
          exacts [hl' e.symm, hl e, e]
        · by_cases hl : l = a
          exacts [⟨Sum.inl (), hl.symm⟩, ⟨Sum.inr ⟨l, hl⟩, rfl⟩]
      let σ := Equiv.ofBijective f hf
      have hσ : ∀ l, c (σ l) = Sum.elim (single (c a)) (fun l : {l // l ≠ a} => c l.1) l := by
        rintro (_ | _) <;> rfl
      have hs : ∀ l, Sum.elim c c (σ.sumCongr σ l) = Sum.elim (Sum.elim (single (c a))
          (fun l : {l // l ≠ a} => c l.1)) (Sum.elim (single (c a)) fun l => c l.1) l := by
        rintro (l | l) <;> exact hσ l
      have h4 : ∀ l, Sum.elim (Sum.elim (single (c a)) fun l : {l // l ≠ a} => c l.1)
          (Sum.elim (single (c a)) fun l : {l // l ≠ a} => c l.1) (Equiv.sumSumSumComm _ _ _ _ l) =
          Sum.elim (pairFam (c a)) (Sum.elim (fun l : {l // l ≠ a} => c l.1) fun l : {l // l ≠ a} =>
              c l.1) l := by
        rintro ((_ | _) | (_ | _)) <;> rfl
      refine ⟨_, ((S.isCup_singleCup (c a)).tensor hy).transport
        ((S.isUnitary_mulIso _ _).trans (e' := relabel σ hσ) (S.dag_relabel σ hσ)), ?_⟩
      refine (((S.isPairing_cupPair (c a)).mul hy').relabel
        ((Equiv.sumSumSumComm _ _ _ _).trans (σ.sumCongr σ))
        (fun l => (hs _).trans (h4 l)) ?_).of_eq ?_
      · rintro ((_ | _) | (_ | _)) <;> rfl
      · simp only [cupState, Reversal.tensorCup, Iso.trans_hom, Category.assoc,
          ← tensorHom_comp_tensorHom, mulIso_relabel σ σ hσ hσ hs]
        rw [tensorδ_eq_tensorμ, reassoc_of% (mulIso_middleFour _ _ _ _ h4), relabel_trans, mulState,
          S.cupPair_eq, cupState, Category.assoc, Category.assoc,
          tensorHom_comp_tensorHom_assoc]

/-- The cup of a family. -/
def familyCup {L : Type} [Fintype L] (c : L → G) : 𝟙_ C ⟶ prodObj X c ⊗ prodObj X c :=
  (S.exists_isCup c).choose

/-- The cup of a family is a cup. -/
theorem isCup_familyCup {L : Type} [Fintype L] (c : L → G) : S.IsCup (S.familyCup c) :=
  (S.exists_isCup c).choose_spec.1

/-- The cup of a family is the pairing state of the exchange of its two copies. -/
theorem isPairing_familyCup {L : Type} [Fintype L] (c : L → G) :
    S.IsPairing (Sum.elim c c) Sum.swap (cupState (S.familyCup c)) :=
  (S.exists_isCup c).choose_spec.2

/-- The cup of a disjoint union of families. -/
theorem cupState_familyCup_sum {L M : Type} [Fintype L] [Fintype M] (c : L → G) (d : M → G) :
    cupState (S.familyCup (Sum.elim c d)) =
      mulState (cupState (S.familyCup c)) (cupState (S.familyCup d)) ≫
        (relabel (Equiv.sumSumSumComm L L M M) (exchange_colour c c d d)).hom := by
  refine (S.isPairing_familyCup _).unique
    (((S.isPairing_familyCup c).mul (S.isPairing_familyCup d)).relabel _ _ ?_)
  rintro ((_ | _) | (_ | _)) <;> rfl

/-- The cup of no colours. -/
theorem cupState_familyCup_empty {L : Type} [Fintype L] [IsEmpty L] (c : L → G) :
    cupState (S.familyCup c) = mulState (emptyState c) (emptyState c) := by
  have hp := (IsPairing.nil (S := S) c id).mul (IsPairing.nil (S := S) c id)
  rw [show (Sum.map id id : L ⊕ L → L ⊕ L) = Sum.swap from funext fun l => isEmptyElim l] at hp
  exact (S.isPairing_familyCup c).unique hp

variable {S}

/-- The mirror of a state in a cup. -/
def mirror {A : C} (x : 𝟙_ C ⟶ A ⊗ A) (u : 𝟙_ C ⟶ A) : 𝟙_ C ⟶ A :=
  x ≫ A ◁ S.dag u ≫ (ρ_ A).hom

/-- The dagger of a mirrored state pairs the state with the dagger of the cup. -/
theorem dag_mirror {A : C} (x : 𝟙_ C ⟶ A ⊗ A) (u : 𝟙_ C ⟶ A) :
    S.dag (S.mirror x u) = (ρ_ A).inv ≫ A ◁ u ≫ S.dag x := by
  rw [mirror, S.dag_comp, S.dag_comp, S.dag_rightUnitor, ← id_tensorHom, S.dag_tensor, S.dag_id,
    S.dag_dag, id_tensorHom, Category.assoc]

/-- The form of mirrors is the conjugate form. -/
theorem pair_mirror {A : C} {x : 𝟙_ C ⟶ A ⊗ A} (hx : S.IsCup x) (u w : 𝟙_ C ⟶ A) :
    S.pair (S.mirror x u) (S.mirror x w) = S.pair w u := by
  have he : (β_ A A).hom ≫ S.dag x = S.dag x := by
    have := congrArg S.dag hx.braid
    rwa [S.dag_comp, S.dag_braiding, ← SymmetricCategory.braiding_swap_eq_inv_braiding] at this
  have hw : w = x ≫ S.dag (S.mirror x w) ▷ A ≫ (λ_ A).hom := by
    have hb : (ρ_ A).inv ≫ A ◁ w ≫ S.dag x = (λ_ A).inv ≫ w ▷ A ≫ S.dag x := by
      conv_lhs => rw [← he]
      rw [BraidedCategory.braiding_naturality_right_assoc, rightUnitor_inv_braiding_assoc]
    conv_lhs => rw [← Category.comp_id w, ← hx.zig]
    rw [dag_mirror, hb, zigzag, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
    simp only [comp_whiskerRight, Category.assoc]
    rw [associator_inv_naturality_left_assoc]
    simp only [← unitors_inv_equal]
    monoidal
  rw [pair, pair]
  conv_rhs => rw [hw]
  generalize S.dag (S.mirror x w) = D
  simp only [mirror, Category.assoc]
  rw [← rightUnitor_naturality, whisker_exchange_assoc, ← leftUnitor_naturality, unitors_equal]

/-- A state times a mirrored one pairs with the cup as the two states do. -/
theorem pair_mulState_mirror {L : Type} [Fintype L] {c : L → G}
    {x : 𝟙_ C ⟶ prodObj X c ⊗ prodObj X c} (hx : S.IsCup x) (u w : State X c) :
    S.pair (mulState u (S.mirror x w)) (cupState x) = S.pair u w := by
  have hz : (ρ_ (prodObj X c)).inv ≫ prodObj X c ◁ (x ≫ prodObj X c ◁ S.dag w ≫
      (ρ_ (prodObj X c)).hom) ≫ S.dag x = S.dag w := by
    calc _ = zigzag x (S.dag x) ≫ S.dag w := by
          simp only [zigzag, Category.assoc, whiskerLeft_comp]
          rw [← leftUnitor_naturality, ← whisker_exchange_assoc,
            ← associator_inv_naturality_right_assoc, unitors_equal, rightUnitor_naturality]
          monoidal
      _ = S.dag w := by rw [hx.zig, Category.id_comp]
  rw [pair, dag_cupState, mulState]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [tensorHom_def, unitors_inv_equal, Category.assoc, ← rightUnitor_inv_naturality_assoc]
  exact congrArg (fun f => S.value (u ≫ f)) hz

end Seed

end TensorReconstruction
