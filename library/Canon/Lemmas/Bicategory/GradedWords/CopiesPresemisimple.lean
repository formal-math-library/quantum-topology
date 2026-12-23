import Canon.Lemmas.Bicategory.GradedWords.CopiesSimple
import Canon.Lemmas.Bicategory.GradedWords.Dual
import Canon.Lemmas.Bicategory.Presemisimple.Unfold

/-!
# The copies of the 2-category of words form a presemisimple 2-category

Let the group of degrees be countable.  The categories of 1-morphisms of the copies of the
2-category of words along a function `φ` are semisimple, every 1-morphism has both adjoints,
given by the dual word, and every object is simple, so the copies form a linear presemisimple
2-category.  It is finite when the group of degrees and the type of labels are.

## Main results

* `GradedWords.Copies.locallyLinear`, `GradedWords.Copies.isPresemisimple`: the copies form a
  linear presemisimple 2-category.
* `GradedWords.Copies.isFiniteSemisimpleCategory`, `GradedWords.Copies.finite_simple`: the
  finiteness conditions.
-/

universe u v w w'

open CategoryTheory Bicategory Limits MonoidalCategory

namespace GradedWords

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k]

/-- A word with an exact pairing with a zero word is a zero word. -/
theorem isZero_of_exactPairing {V W : Word G k} [ExactPairing V W] (h : IsZero V) : IsZero W := by
  rw [IsZero.iff_id_eq_zero]
  have h0 : η_ V W = 0 := (isZero_append_left W h).eq_of_tgt _ _
  have := ExactPairing.coevaluation_evaluation V W
  rw [h0, MonoidalPreadditive.whiskerLeft_zero, zero_comp] at this
  have h2 : (ρ_ W).hom = 0 := by
    rw [← cancel_mono (λ_ W).inv, ← this, zero_comp]
  rw [← cancel_epi (ρ_ W).hom, h2, zero_comp, zero_comp]

/-- A finite direct sum of zero words is a zero word. -/
theorem isZero_biproduct [Countable G] {J : Type} [Finite J] (F : J → Word G k)
    (h : ∀ x, IsZero (F x)) : IsZero (⨁ F) := by
  have := Fintype.ofFinite J
  rw [IsZero.iff_id_eq_zero, ← biproduct.total]
  exact Finset.sum_eq_zero fun x _ => by rw [(h x).eq_of_tgt (biproduct.π F x) 0, zero_comp]

namespace Copies

variable {Q : Type w} {R : Type w'} {φ : Q → R}

section Whisker

variable {x y z : Copies G k φ}

/-- Whiskering on the left with a 1-morphism is additive in the 2-morphism. -/
theorem whiskerLeft_add (f : x ⟶ y) {g h : y ⟶ z} (η θ : g ⟶ h) :
    f ◁ (η + θ) = f ◁ η + f ◁ θ :=
  MonoidalPreadditive.whiskerLeft_add (C := Word G k) (X := f.obj) η θ

/-- Whiskering on the right with a 1-morphism is additive in the 2-morphism. -/
theorem add_whiskerRight {f g : x ⟶ y} (η θ : f ⟶ g) (h : y ⟶ z) :
    (η + θ) ▷ h = η ▷ h + θ ▷ h :=
  MonoidalPreadditive.add_whiskerRight (C := Word G k) (X := h.obj) η θ

/-- Whiskering on the left with a 1-morphism commutes with the multiplication of 2-morphisms
by scalars. -/
theorem whiskerLeft_smul (f : x ⟶ y) {g h : y ⟶ z} (c : k) (η : g ⟶ h) :
    f ◁ (c • η) = c • f ◁ η :=
  MonoidalLinear.whiskerLeft_smul (C := Word G k) f.obj c η

/-- Whiskering on the right with a 1-morphism commutes with the multiplication of 2-morphisms
by scalars. -/
theorem smul_whiskerRight {f g : x ⟶ y} (c : k) (η : f ⟶ g) (h : y ⟶ z) :
    (c • η) ▷ h = c • η ▷ h :=
  MonoidalLinear.smul_whiskerRight (C := Word G k) c η h.obj

end Whisker

variable (G k φ) in
/-- The copies of the 2-category of words form a linear 2-category. -/
theorem locallyLinear : LocallyLinear k (Copies G k φ) where
  homFinite _ _ := ⟨fun V W => inferInstanceAs (FiniteDimensional k (V.obj ⟶ W.obj))⟩
  whiskerLeft_add f _ _ η θ := whiskerLeft_add f η θ
  whiskerLeft_smul f _ _ c η := whiskerLeft_smul f c η
  add_whiskerRight η θ h := add_whiskerRight η θ h
  smul_whiskerRight c η h := smul_whiskerRight c η h

section Semisimple

variable [Countable G]

/-- The biproduct of a finite family of 1-morphisms, formed on the words. -/
noncomputable abbrev bicone₁ {x y : Copies G k φ} {J : Type} [Finite J] (F : J → (x ⟶ y)) :
    Bicone F where
  pt := ⟨⨁ fun j => (F j).obj, fun h => isZero_biproduct _ fun j => (F j).isZero h⟩
  π j := biproduct.π (fun j => (F j).obj) j
  ι j := biproduct.ι (fun j => (F j).obj) j
  ι_π i j := by
    classical
    by_cases hij : i = j
    · subst hij
      rw [dif_pos rfl]
      exact biproduct.ι_π_self (fun j => (F j).obj) i
    · rw [dif_neg hij]
      exact biproduct.ι_π_ne (fun j => (F j).obj) hij

/-- The categories of 1-morphisms have finite biproducts. -/
instance instHasFiniteBiproducts (x y : Copies G k φ) : HasFiniteBiproducts (x ⟶ y) where
  out _ := ⟨fun F =>
    ⟨⟨⟨bicone₁ F, isBilimitOfTotal _ (biproduct.total (f := fun j => (F j).obj))⟩⟩⟩⟩

variable (G k φ) in
/-- Whiskering in the copies of the 2-category of words is additive, and the categories of
1-morphisms have finite biproducts. -/
theorem isLocallyAdditive : IsLocallyAdditive (Copies G k φ) where
  homBiproducts _ _ := inferInstance
  whiskerLeft_add f _ _ η θ := whiskerLeft_add f η θ
  add_whiskerRight η θ h := add_whiskerRight η θ h

omit [Countable G] in
/-- Every 1-morphism is a finite direct sum of simple ones. -/
theorem isSemisimpleObject {x y : Copies G k φ} (V : x ⟶ y) : IsSemisimpleObject V := by
  by_cases h : φ x.as = φ y.as
  · obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := GradedWords.isSemisimpleObject V.obj
    refine ⟨n, fun i => ofEq h (S i),
      { pt := ofEq h b.pt
        π := b.π
        ι := b.ι
        ι_π := b.ι_π },
      fun i => (simple_iff _).2 (hS i), ⟨isBilimitOfTotal _ (IsBilimit.total (b := b) hb)⟩,
      ⟨isoMk e⟩⟩
  · let b : Bicone (fun i : Fin 0 => (i.elim0 : x ⟶ y)) :=
      { pt := V
        π := fun i => i.elim0
        ι := fun i => i.elim0
        ι_π := fun i => i.elim0 }
    exact ⟨0, _, b, fun i => i.elim0,
      ⟨isBilimitOfTotal b (((isZero_iff V).2 (V.isZero h)).eq_of_src _ _)⟩, ⟨Iso.refl _⟩⟩

/-- Each category of 1-morphisms of the copies of the 2-category of words is semisimple. -/
theorem isSemisimpleCategory (x y : Copies G k φ) : IsSemisimpleCategory (x ⟶ y) where
  isSemisimpleObject := isSemisimpleObject
  comp_ne_zero {X Y Z} hX hY hZ {f g} hf hg :=
    haveI := (simple_iff X).1 hX
    haveI := (simple_iff Y).1 hY
    haveI := (simple_iff Z).1 hZ
    @IsPresemisimple.comp_ne_zero (Word G k) _ _ _ X.obj Y.obj Z.obj _ _ _ _ _ hf hg
  idempotents_split V p hp := by
    obtain ⟨Y, ι, e, h₁, h₂⟩ :=
      IsIdempotentComplete.idempotents_split (C := Word G k) V.obj p hp
    refine ⟨⟨Y, fun h => ?_⟩, ι, e, h₁, h₂⟩
    rw [IsZero.iff_id_eq_zero, ← h₁, (V.isZero h).eq_of_tgt ι 0, zero_comp]

variable (G k φ) in
/-- The copies of the 2-category of words form a locally semisimple 2-category. -/
theorem isLocallySemisimple : IsLocallySemisimple (Copies G k φ) where
  toIsLocallyAdditive := isLocallyAdditive G k φ
  isSemisimpleCategory := isSemisimpleCategory

end Semisimple

section Adjoint

variable {x y : Copies G k φ}

/-- The dual 1-morphism, in the opposite direction: the dual word. -/
abbrev dual₁ (V : x ⟶ y) : y ⟶ x :=
  ⟨V.obj.dual, fun h => isZero_of_exactPairing (V.isZero fun h' => h h'.symm)⟩

/-- An exact pairing of the words is an adjunction of 1-morphisms. -/
def adjunctionOfExactPairing (V : x ⟶ y) (W : y ⟶ x) [ExactPairing V.obj W.obj] :
    Bicategory.Adjunction V W where
  unit := η_ V.obj W.obj
  counit := ε_ V.obj W.obj
  left_triangle := by
    unfold leftZigzag bicategoricalComp
    dsimp only [BicategoricalCoherence.iso]
    refine Eq.trans ?_ (ExactPairing.evaluation_coevaluation V.obj W.obj)
    change η_ V.obj W.obj ▷ V.obj ≫
      ((α_ V.obj W.obj V.obj).hom ≫ 𝟙 V.obj ▷ (W.obj ⊗ V.obj)) ≫ V.obj ◁ ε_ V.obj W.obj = _
    rw [MonoidalCategory.id_whiskerRight, Category.comp_id]
  right_triangle := by
    unfold rightZigzag bicategoricalComp
    dsimp only [BicategoricalCoherence.iso]
    refine Eq.trans ?_ (ExactPairing.coevaluation_evaluation V.obj W.obj)
    change W.obj ◁ η_ V.obj W.obj ≫
      (𝟙 W.obj ▷ (V.obj ⊗ W.obj) ≫ (α_ W.obj V.obj W.obj).inv) ≫ ε_ V.obj W.obj ▷ W.obj = _
    rw [MonoidalCategory.id_whiskerRight, Category.id_comp]

/-- Every 1-morphism has a right adjoint: its dual. -/
theorem isLeftAdjoint (V : x ⟶ y) : IsLeftAdjoint V :=
  .mk (adjunctionOfExactPairing V (dual₁ V))

/-- Every 1-morphism has a left adjoint: its dual. -/
theorem isRightAdjoint (V : x ⟶ y) : IsRightAdjoint V :=
  letI := exactPairingDual V.obj
  .mk (adjunctionOfExactPairing (dual₁ V) V)

end Adjoint

variable (G k φ) in
/-- The copies of the 2-category of words over a countable group of degrees form a
presemisimple 2-category. -/
theorem isPresemisimple [Countable G] :
    letI := locallyLinear G k φ
    Bicategory.Presemisimple k (Copies G k φ) :=
  letI := locallyLinear G k φ
  haveI := isLocallyAdditive G k φ
  Presemisimple.mk_of_isLocallySemisimple (isLocallySemisimple G k φ)
    (fun f => isLeftAdjoint f) (fun f => isRightAdjoint f)
    (fun X => exists_isDirectSum_of_isSimple (isSimple X)) fun {X} _ => simple_id X

/-- The categories of 1-morphisms of the copies of the 2-category of words over a finite group
of degrees are finite semisimple. -/
theorem isFiniteSemisimpleCategory [Finite G] (x y : Copies G k φ) :
    IsFiniteSemisimpleCategory (x ⟶ y) k :=
  { isSemisimpleCategory x y with
    finiteDimensional_hom := fun V W => inferInstanceAs (FiniteDimensional k (V.obj ⟶ W.obj))
    finite_simpleClasses := by
      have hex : ∀ q : {q : Quotient (isIsomorphicSetoid (x ⟶ y)) // Simple q.out},
          ∃ g : G, Nonempty ((line g : Word G k) ≅ q.1.out.obj) := fun q =>
        haveI := q.2
        exists_line_iso_of_simple q.1.out
      choose d hd using hex
      refine Finite.of_injective d fun q q' hqq' => Subtype.ext ?_
      obtain ⟨e⟩ := hd q
      obtain ⟨e'⟩ := hd q'
      rw [hqq'] at e
      rw [← Quotient.out_eq q.1, ← Quotient.out_eq q'.1]
      exact Quotient.sound ⟨isoMk (e.symm ≪≫ e')⟩ }

variable (G k φ) in
/-- The simple objects of the copies of the 2-category of words indexed by a finite type fall
into finitely many classes of equivalent objects. -/
theorem finite_simple [Finite Q] :
    Finite (Quot fun X Y : {X : Copies G k φ // IsSimple X} =>
      Nonempty (Bicategory.Equivalence X.1 Y.1)) :=
  haveI : Finite (Copies G k φ) := Finite.of_injective Copies.as fun _ _ => Copies.ext
  Finite.of_surjective _ Quot.mk_surjective

end Copies

end GradedWords
