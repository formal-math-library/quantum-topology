/-
Bending of morphisms and contraction of states along cups.
-/
import Canon.Bridge.Proofs.TQFT.Reconstruction.Pairing

/-!
# Bending and contraction

A cup of the product of a family bends the morphisms out of it into states, and cutting a bent
morphism to a state by the reversed cup composes them.

## Main definitions

* `TensorReconstruction.shuffle`, `TensorReconstruction.cupState`, `TensorReconstruction.bend`.

## Main results

* `TensorReconstruction.bend_splice`, `TensorReconstruction.Seed.cupPair_splice`.
-/

open CategoryTheory MonoidalCategory Canon.MonoidalElbows

noncomputable section

namespace TensorReconstruction

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- The middle interchange is the coherence isomorphism of its labellings. -/
theorem isCoh_tensorμ {O : Type} {obj : O → C} {A B A' B' : C} (a : Lab obj A) (b : Lab obj B)
    (a' : Lab obj A') (b' : Lab obj B') :
    ((a.tensor b).tensor (a'.tensor b')).IsCoh ((a.tensor a').tensor (b.tensor b'))
      (tensorμ A B A' B') := by
  simp only [tensorμ, ← id_tensorHom, ← tensorHom_id]
  exact (Lab.isCoh_associator a b (a'.tensor b')).comp
    (((Lab.IsCoh.id a).tensor (Lab.isCoh_associator b a' b').inv).comp
      (((Lab.IsCoh.id a).tensor ((Lab.isCoh_braiding b a').tensor (Lab.IsCoh.id b'))).comp
        (((Lab.IsCoh.id a).tensor (Lab.isCoh_associator a' b b')).comp
          (Lab.isCoh_associator a a' (b.tensor b')).inv)))

variable {G : Type} {X : G → C} {A B D L L' M : Type} [Fintype A] [Fintype B] [Fintype D]
  [Fintype L] [Fintype L'] [Fintype M]

/-- The inner parts brought to the front. -/
def shuffle (A D D' B : Type) : (A ⊕ D) ⊕ (D' ⊕ B) ≃ (D ⊕ D') ⊕ (A ⊕ B) :=
  ((Equiv.sumComm A D).sumCongr (Equiv.refl _)).trans (Equiv.sumSumSumComm D A D' B)

omit [Fintype A] [Fintype B] [Fintype D] in
/-- The shuffle keeps the colours of the legs. -/
theorem shuffle_colour (a : A → G) (d : D → G) (b : B → G) : ∀ l,
    Sum.elim (Sum.elim d d) (Sum.elim a b) (shuffle A D D B l) =
      Sum.elim (Sum.elim a d) (Sum.elim d b) l := by
  rintro ((_ | _) | (_ | _)) <;> rfl

/-- The shuffle of colours realises the middle interchange of products of families. -/
theorem mulIso_shuffle (a : A → G) (d : D → G) (b : B → G) :
    ((mulIso (X := X) a d).hom ⊗ₘ (mulIso d b).hom) ≫ (mulIso _ _).hom ≫
        (relabel (shuffle A D D B) (shuffle_colour a d b)).hom =
      (β_ _ _).hom ▷ _ ≫ tensorμ _ _ _ _ ≫ ((mulIso d d).hom ⊗ₘ (mulIso a b).hom) ≫
        (mulIso _ _).hom := by
  have h := shuffle_colour a d b
  rw [← tensorHom_id]
  refine Lab.IsCoh.unique
    (((isCoh_mulIso a d (shuffle A D D B ∘ Sum.inl) fun l => h (Sum.inl l)).tensor
        (isCoh_mulIso d b (shuffle A D D B ∘ Sum.inr) fun l => h (Sum.inr l))).comp
      ((isCoh_mulIso _ _ (shuffle A D D B) h).comp (Lab.isCoh_cohIso_hom _ _ _ _)))
    (((Lab.isCoh_braiding _ _).tensor (Lab.IsCoh.id _)).comp ((isCoh_tensorμ _ _ _ _).comp
      (((isCoh_mulIso d d Sum.inl fun _ => rfl).tensor
        (isCoh_mulIso a b Sum.inr fun _ => rfl)).comp (Lab.isCoh_cohIso_hom _ _ _ _)))) ?_
  refine List.nodup_append.2 ⟨nodup_labIn_tensor (f := shuffle A D D B ∘ Sum.inl)
      (fun l => h (Sum.inl (Sum.inl l))) (fun l => h (Sum.inl (Sum.inr l)))
      ((Equiv.injective _).comp Sum.inl_injective),
    nodup_labIn_tensor (f := shuffle A D D B ∘ Sum.inr)
      (fun l => h (Sum.inr (Sum.inl l))) (fun l => h (Sum.inr (Sum.inr l)))
      ((Equiv.injective _).comp Sum.inr_injective), ?_⟩
  intro x hx y hy e
  rcases List.mem_append.1 hx with hx | hx <;> rcases List.mem_append.1 hy with hy | hy <;>
    obtain ⟨l, rfl⟩ := (mem_labIn_word _ _ x).1 hx <;>
    obtain ⟨l', rfl⟩ := (mem_labIn_word _ _ y).1 hy <;>
    exact Sum.inl_ne_inr ((shuffle A D D B).injective e)

/-- Cutting commutes with relabelling of the rest. -/
theorem relabel_cutLeft {c : L → G} {c' : L' → G} {d : M → G} (a : prodObj X c ⟶ 𝟙_ C)
    (θ : L' ≃ M) (h : ∀ l, d (θ l) = c' l)
    (hs : ∀ l, Sum.elim c d ((Equiv.refl L).sumCongr θ l) = Sum.elim c c' l) :
    (relabel ((Equiv.refl L).sumCongr θ) hs).hom ≫ cutLeft a =
      cutLeft a ≫ (relabel θ h).hom := by
  have e := mulIso_relabel (X := X) (c := c) (d := c) (Equiv.refl L) θ (fun _ => rfl) h hs
  have e' := relabel_hom_eq_id (X := X) (c := c) (σ := Equiv.refl L) (fun _ => rfl) fun _ => rfl
  rw [e', id_tensorHom] at e
  rw [cutLeft, cutLeft, ← cancel_epi (mulIso c c').hom, ← Category.assoc, ← e]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [whisker_exchange_assoc, leftUnitor_naturality]

/-- A cup of a product as a state. -/
def cupState {c : L → G} (x : 𝟙_ C ⟶ prodObj X c ⊗ prodObj X c) : State X (Sum.elim c c) :=
  x ≫ (mulIso c c).hom

/-- A morphism out of a product bent into a state by a cup. -/
def bend {c : L → G} {d : M → G} (x : 𝟙_ C ⟶ prodObj X c ⊗ prodObj X c)
    (f : prodObj X c ⟶ prodObj X d) : State X (Sum.elim c d) :=
  cupState x ≫ box (𝟙 _) f

/-- Bending the identity gives the state of the cup. -/
theorem bend_id {c : L → G} (x : 𝟙_ C ⟶ prodObj X c ⊗ prodObj X c) :
    bend x (𝟙 (prodObj X c)) = cupState x := by
  rw [bend, box_id, Category.comp_id]

/-- A bent morphism is the cup followed by the morphism on its second factor. -/
theorem bend_eq {c : L → G} {d : M → G} (x : 𝟙_ C ⟶ prodObj X c ⊗ prodObj X c)
    (f : prodObj X c ⟶ prodObj X d) : bend x f = x ≫ prodObj X c ◁ f ≫ (mulIso c d).hom := by
  simp [bend, cupState, box]

/-- Composing after bending is bending the composite. -/
theorem bend_box {c : L → G} {d : M → G} {e : B → G} (x : 𝟙_ C ⟶ prodObj X c ⊗ prodObj X c)
    (f : prodObj X c ⟶ prodObj X d) (g : prodObj X d ⟶ prodObj X e) :
    bend x f ≫ box (𝟙 _) g = bend x (f ≫ g) := by
  rw [bend, bend, Category.assoc, box_comp, Category.comp_id]

variable {R : Reversal C}

/-- The reversal of the state of a cup is the reversed cup. -/
theorem dag_cupState {c : L → G} (x : 𝟙_ C ⟶ prodObj X c ⊗ prodObj X c) :
    R.dag (cupState x) = (mulIso c c).inv ≫ R.dag x := by
  rw [cupState, R.dag_comp,
    show R.dag (mulIso c c).hom = (mulIso c c).inv from R.isUnitary_mulIso c c]

/-- Cutting a bent morphism to a state by the reversed cup composes them. -/
theorem bend_splice {a : A → G} {d : D → G} {b : B → G}
    {x : 𝟙_ C ⟶ prodObj X d ⊗ prodObj X d} (hx : R.IsCup x) (u : State X (Sum.elim a d))
    (g : prodObj X d ⟶ prodObj X b) :
    (mulState u (bend x g) ≫ (relabel (shuffle A D D B) (shuffle_colour a d b)).hom) ≫
        cutLeft (R.dag (cupState x)) = u ≫ box (𝟙 _) g := by
  obtain ⟨u', rfl⟩ : ∃ u', u = u' ≫ (mulIso a d).hom :=
    ⟨u ≫ (mulIso a d).inv, by simp⟩
  have e : mulState (u' ≫ (mulIso a d).hom) (bend x g) =
      (λ_ (𝟙_ C)).inv ≫ (u' ⊗ₘ (x ≫ _ ◁ g)) ≫
        ((mulIso a d).hom ⊗ₘ (mulIso d b).hom) ≫ (mulIso _ _).hom := by
    rw [mulState, bend_eq, tensorHom_comp_tensorHom_assoc, Category.assoc]
  have hcut : (mulIso (Sum.elim d d) (Sum.elim a b)).hom ≫ cutLeft (R.dag (cupState x)) =
      ((mulIso d d).inv ≫ R.dag x) ▷ _ ≫ (λ_ _).hom := by
    rw [cutLeft, Iso.hom_inv_id_assoc, dag_cupState]
  rw [e]
  simp only [Category.assoc]
  rw [reassoc_of% (mulIso_shuffle a d b), hcut, ← tensorHom_id ((mulIso d d).inv ≫ R.dag x),
    tensorHom_comp_tensorHom_assoc, Category.comp_id, Iso.hom_inv_id_assoc, tensorHom_def (R.dag x),
    Category.assoc, leftUnitor_naturality]
  rw [reassoc_of% (splice (R.dag x) u' (x ≫ _ ◁ g))]
  have hz : (ρ_ _).inv ≫ prodObj X d ◁ (x ≫ prodObj X d ◁ g) ≫ (α_ _ _ _).inv ≫
      R.dag x ▷ prodObj X b ≫ (λ_ _).hom = g := by
    calc _ = zigzag x (R.dag x) ≫ g := by
          simp only [zigzag, Category.assoc, whiskerLeft_comp]
          rw [← leftUnitor_naturality, ← whisker_exchange_assoc,
            associator_inv_naturality_right_assoc]
      _ = g := by rw [hx.zig, Category.id_comp]
  rw [hz]
  simp [box]

namespace Seed

variable (S : Seed X)

/-- The cup of one member. -/
def singleCup (g : G) : 𝟙_ C ⟶ prodObj X (single g) ⊗ prodObj X (single g) :=
  S.cup g ≫ ((singleIso X g).inv ⊗ₘ (singleIso X g).inv)

/-- The identification of one colour with its family preserves the form. -/
theorem isUnitary_singleIso (g : G) : S.IsUnitary (singleIso X g) :=
  Reversal.isUnitary_of_isCoh (Reversal.isUnitary_stdLab _)
    (Reversal.IsUnitary.symm (S.dag_rightUnitor (X g))) (Lab.isCoh_cohIso_hom _ _ _ _)

/-- The cup of one colour is a cup. -/
theorem isCup_singleCup (g : G) : S.IsCup (S.singleCup g) :=
  (S.isCup_cup g).transport (S.isUnitary_singleIso g).symm

/-- The pair state of a colour is the state of its cup. -/
theorem cupPair_eq (g : G) : S.cupPair g = cupState (S.singleCup g) := by
  rw [cupPair, cupState, singleCup, Category.assoc]

/-- Two cups joined by a reversed cup are a cup. -/
theorem cupPair_splice (g : G) :
    (mulState (S.cupPair g) (S.cupPair g) ≫
        (relabel (shuffle Unit Unit Unit Unit) (shuffle_colour _ _ _)).hom) ≫
      cutLeft (S.dag (S.cupPair g)) = S.cupPair g := by
  rw [cupPair_eq, ← bend_id (S.singleCup g)]
  conv_lhs => arg 2; rw [bend_id]
  rw [bend_splice (S.isCup_singleCup g), bend_box, Category.comp_id]

end Seed

end TensorReconstruction
