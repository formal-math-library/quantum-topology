/-
The flips of circles, in the undotted category of the other part of the library.
-/
import Canon.Bridge.Proofs.BarNatan.StateSaddle
import Canon.Lemmas.BarNatan.FlipNatural
import Mathlib.Algebra.Ring.NegOnePow

/-!
# Flips of circles in both forms

The flip of a circle of a smoothing without ends keeps `v₊` and negates `v₋` under Khovanov's
functor.  Read in `UndottedCob ℤ 0`, a cobordism whose components do not mix the circles of two
colours commutes with the flips of one colour up to the sign given by half the Euler
characteristic of that colour with the difference of the numbers of its circles.

## Main definitions

* `BarNatan.flipCircles`: the flip of a set of circles.

## Main results

* `BarNatan.flipCircles_comp`, `BarNatan.flipCircles_empty`;
* `BarNatan.ofCobordism_comp_flipCircles`: the naturality.
-/

open CategoryTheory

namespace BarNatan

open Canon.BarNatan (Atom ComponentData UndottedCob)

/-- The pairing of no boundary points is crossingless. -/
theorem isCrossingless_elim0 : IsCrossingless (fun i : Fin 0 => (i.elim0 : Fin 0)) :=
  fun i => i.elim0

/-- The circles of a smoothing without ends, as loops. -/
abbrev circleLoops (S : Canon.BarNatan.Smoothing 0) : Smoothing 0 where
  pair i := i.elim0
  pair_pair i := i.elim0
  pair_ne i := i.elim0
  noncrossing := isCrossingless_elim0
  Loop := S.Circle

/-- A smoothing without ends is the one made of its circles. -/
theorem otherSmoothing_circleLoops (S : Canon.BarNatan.Smoothing 0) :
    otherSmoothing (circleLoops S) = S := by
  obtain ⟨C, M⟩ := S
  obtain rfl : M = (Canon.BarNatan.Smoothing.ofCircles C).matching :=
    OrientedTangleDiagram.matching_eq ⟨C, M⟩ (.ofCircles C)
  rfl

/-- The image in the undotted category of a combination of cobordisms. -/
noncomputable def undottedMap {O O' : Smoothing 0} (h : Cob3l.of O ⟶ Cob3l.of O') :
    (⟨otherSmoothing O⟩ : UndottedCob ℤ 0) ⟶ ⟨otherSmoothing O'⟩ :=
  toUndotted.map h

/-- The image of a composite. -/
theorem undottedMap_comp {O O' O'' : Smoothing 0} (h : Cob3l.of O ⟶ Cob3l.of O')
    (h' : Cob3l.of O' ⟶ Cob3l.of O'') :
    undottedMap (h ≫ h') = undottedMap h ≫ undottedMap h' :=
  toUndotted.map_comp h h'

/-- The image of the product cobordism. -/
theorem undottedMap_id (O : Smoothing 0) : undottedMap (𝟙 (Cob3l.of O)) = 𝟙 _ :=
  toUndotted.map_id _

/-- The image of an integral multiple. -/
theorem undottedMap_zsmul {O O' : Smoothing 0} (n : ℤ) (h : Cob3l.of O ⟶ Cob3l.of O') :
    undottedMap (n • h) = n • undottedMap h :=
  toUndotted.map_zsmul

/-- The **flip** of a set of circles, in the undotted category. -/
noncomputable def flipCircles (S : Canon.BarNatan.Smoothing 0) (A : Finset S.Circle) :
    (⟨S⟩ : UndottedCob ℤ 0) ⟶ ⟨S⟩ :=
  eqToHom (congrArg UndottedCob.mk (otherSmoothing_circleLoops S).symm) ≫
    undottedMap (flipSet (circleLoops S) A) ≫
      eqToHom (congrArg UndottedCob.mk (otherSmoothing_circleLoops S))

/-- The flip of no circle is the identity. -/
@[simp] theorem flipCircles_empty (S : Canon.BarNatan.Smoothing 0) :
    flipCircles S ∅ = 𝟙 (⟨S⟩ : UndottedCob ℤ 0) := by
  rw [flipCircles, flipSet_empty, undottedMap_id, Category.id_comp, eqToHom_trans, eqToHom_refl]

/-- The flips of two sets of circles compose to that of the symmetric difference. -/
theorem flipCircles_comp (S : Canon.BarNatan.Smoothing 0) (A B : Finset S.Circle) :
    flipCircles S A ≫ flipCircles S B = flipCircles S (symmDiff A B) := by
  simp only [flipCircles, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc (undottedMap _) (undottedMap _) (eqToHom _), ← undottedMap_comp,
    flipSet_comp_flipSet]

/-- The components with boundary that lie in one colour. -/
abbrev colouredPieces {α : Type} (m : Multiset (ComponentData α)) (col : α → Bool) :
    Multiset (ComponentData α) :=
  m.filter fun p => ∃ a ∈ p.boundary, col a = true

/-- The sign with a sum of `1 - g` less a number as exponent, as a product of signs. -/
theorem negOnePow_eq {ι : Type} (Q : Finset ι) (g : ι → ℕ) (t : ℕ) :
    ((∑ q ∈ Q, (1 - (g q : ℤ))) - t).negOnePow =
      (-1 : ℤˣ) ^ t * ∏ q ∈ Q, (-1 : ℤˣ) ^ (1 + g q) := by
  rw [sub_eq_add_neg, Int.negOnePow_add, Int.negOnePow_neg, mul_comm]
  refine congrArg₂ (· * ·) (Int.negOnePow_def _ |>.trans (zpow_natCast _ _)) ?_
  induction Q using Finset.cons_induction with
  | empty => simp
  | cons q Q hq ih =>
    rw [Finset.sum_cons, Finset.prod_cons, Int.negOnePow_add, ih, sub_eq_add_neg,
      Int.negOnePow_add, Int.negOnePow_neg, Int.negOnePow_one, pow_add, pow_one]
    simp [Int.negOnePow_def]

/-- Naturality for the cobordisms coming from `Cob3l 0`. -/
theorem map_homMk_comp_flipSet {O O' : Smoothing 0} (C : Cobordism O O')
    (col : Atom (otherSmoothing O) (otherSmoothing O') → Bool)
    (hcol : ∀ p ∈ C.otherOpen, ∀ a ∈ p.boundary, ∀ b ∈ p.boundary, col a = col b) :
    Even (((colouredPieces (otherCob C).components col).map ComponentData.degree).sum
        + (Finset.univ.filter fun l => col (.inl l)).card
        - (Finset.univ.filter fun l => col (.inr (.inl l))).card) ∧
    undottedMap (Cob3l.homMk C) ≫
        undottedMap (flipSet O' (Finset.univ.filter fun l => col (.inr (.inl l)))) =
      (((((colouredPieces (otherCob C).components col).map
          ComponentData.degree).sum
          + (Finset.univ.filter fun l => col (.inl l)).card
          - (Finset.univ.filter fun l => col (.inr (.inl l))).card) / 2).negOnePow : ℤ) •
        (undottedMap (flipSet O (Finset.univ.filter fun l => col (.inl l))) ≫
          undottedMap (Cob3l.homMk C)) := by
  classical
  set S := Finset.univ.filter fun l => col (.inl l) with hS
  set T := Finset.univ.filter fun l => col (.inr (.inl l)) with hT
  set f : O.Loop ⊕ O'.Loop → Finset (Port O O') := fun x => C.cls (Sum.inr x) with hf
  have hsame : ∀ x y : Port O O', C.rel.r x y →
      col (portAtom O O' x) = col (portAtom O O' y) := fun x y h =>
    hcol (C.otherPiece (C.cls x)) (C.mem_otherOpen.2 ⟨x, rfl⟩) _
      ((C.mem_otherPiece_cls x _).2 (by rw [Equiv.symm_apply_apply])) _
      ((C.mem_otherPiece_cls x _).2 (by rw [Equiv.symm_apply_apply]; exact h))
  set Q := (Finset.univ.image f).filter fun K => ∃ x ∈ K, col (portAtom O O' x) = true with hQ
  have hmemQ : ∀ x, f x ∈ Q ↔ col (portAtom O O' (Sum.inr x)) = true := by
    intro x
    simp only [hQ, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, y, hy, e⟩ => (hsame _ y (C.mem_cls.1 hy)).trans e,
      fun e => ⟨⟨x, rfl⟩, _, C.mem_cls.2 (C.rel.refl _), e⟩⟩
  have key := homMk_comp_flipSet f (fun K => K.sup C.genus) C.closed Q
    (Finset.filter_subset _ _) S T (fun l => by simp [hS, hmemQ, portAtom])
    (fun l => by simp [hT, hmemQ, portAtom])
  rw [hf, ← C.exists_eq_surf] at key
  have himg : Finset.univ.image C.cls = Finset.univ.image f := by
    ext K
    simp only [Finset.mem_image, Finset.mem_univ, true_and, hf]
    exact ⟨fun ⟨x, h⟩ => by rcases x with i | x; exacts [i.elim0, ⟨x, h⟩], fun ⟨x, h⟩ => ⟨_, h⟩⟩
  have hclosed : colouredPieces C.otherClosed col = 0 := by
    refine Multiset.filter_eq_nil.2 fun p hp => ?_
    obtain ⟨g, -, rfl⟩ := Multiset.mem_map.1 hp
    simp [surfacePiece]
  have hpieces : colouredPieces C.otherOpen col = Q.val.map C.otherPiece := by
    rw [colouredPieces, Cobordism.otherOpen, Multiset.filter_map, himg, hQ, Finset.filter_val]
    refine congrArg _ (Multiset.filter_congr fun K _ => ?_)
    constructor
    · rintro ⟨a, ha, hc⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
      exact ⟨x, hx, hc⟩
    · rintro ⟨x, hx, hc⟩
      exact ⟨_, Finset.mem_image_of_mem _ hx, hc⟩
  have hcard : (∑ K ∈ Q, (K.image (portAtom O O')).card : ℕ) = S.card + T.card := by
    rw [← Finset.card_disjSum, Finset.sum_congr rfl fun K _ =>
      Finset.card_image_of_injective K (portAtom O O').injective]
    change ∑ K ∈ Q, (id K).card = _
    rw [← Finset.card_biUnion (t := id)]
    · refine Finset.card_bij (fun x _ => Sum.elim (fun i => i.elim0) id x) ?_ ?_ ?_
      · rintro (i | x) hx
        · exact i.elim0
        · obtain ⟨K, hK, hxK⟩ := Finset.mem_biUnion.1 hx
          obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hK).1
          have hxQ : f x ∈ Q := by
            rw [show f x = f z from C.cls_eq_of_rel (C.rel.symm (C.mem_cls.1 hxK))]; exact hK
          rcases x with l | l <;> simpa [hS, hT, portAtom] using (hmemQ _).1 hxQ
      · rintro (i | x) _ (j | y) _ h <;> first | exact i.elim0 | exact j.elim0 | exact congrArg _ h
      · intro x hx
        refine ⟨Sum.inr x, Finset.mem_biUnion.2 ⟨f x, (hmemQ x).2 ?_, C.mem_cls.2 (C.rel.refl _)⟩,
          rfl⟩
        rcases x with l | l <;> simpa [hS, hT, portAtom] using hx
    · intro K hK K' hK' hne
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hK).1
      obtain ⟨z', -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hK').1
      exact Finset.disjoint_left.2 fun a ha ha' => hne
        (C.cls_eq_of_rel (C.rel.trans (C.mem_cls.1 ha) (C.rel.symm (C.mem_cls.1 ha'))))
  have htwo : ((colouredPieces (otherCob C).components col).map
      ComponentData.degree).sum + (S.card : ℤ) - T.card =
      ((∑ K ∈ Q, (1 - ((K.sup C.genus : ℕ) : ℤ))) - T.card) * 2 := by
    rw [colouredPieces, otherCob_components, Multiset.filter_add]
    change (Multiset.map _ (colouredPieces _ col + colouredPieces _ col)).sum + _ - _ = _
    rw [hclosed, hpieces, add_zero, Multiset.map_map]
    have hc := congrArg (Nat.cast : ℕ → ℤ) hcard
    push_cast at hc
    change (∑ K ∈ Q, (2 - 2 * ((K.sup C.genus : ℕ) : ℤ) -
      ((K.image (portAtom O O')).card : ℤ))) + _ - _ = _
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm (2 : ℤ),
      ← Finset.sum_mul] at hc ⊢
    linarith
  have hexp := Int.ediv_eq_of_eq_mul_left two_ne_zero htwo
  refine ⟨⟨_, htwo.trans (mul_two _)⟩, ?_⟩
  rw [← undottedMap_comp, key, undottedMap_zsmul, hexp, negOnePow_eq, ← undottedMap_comp]
  refine congrArg₂ (· • ·) ?_ rfl
  push_cast
  rfl

/-- **Naturality of the flips**: a cobordism whose components keep the colours commutes with
the flips of the coloured circles up to a sign, half the Euler characteristic of the coloured
components with the difference of the numbers of coloured circles below and above. -/
theorem ofCobordism_comp_flipCircles {S T : Canon.BarNatan.Smoothing 0}
    (f : Canon.BarNatan.Cobordism S T) (hf : f.IsUndotted) (col : Atom S T → Bool)
    (hcol : ∀ p ∈ f.components, ∀ a ∈ p.boundary, ∀ b ∈ p.boundary, col a = col b) :
    UndottedCob.ofCobordism (X := ⟨S⟩) (Y := ⟨T⟩) f hf ≫
        flipCircles T (Finset.univ.filter fun l => col (.inr (.inl l))) =
      (((((colouredPieces f.components col).map ComponentData.degree).sum
          + (Finset.univ.filter fun l => col (.inl l)).card
          - (Finset.univ.filter fun l => col (.inr (.inl l))).card) / 2).negOnePow : ℤ) •
        (flipCircles S (Finset.univ.filter fun l => col (.inl l)) ≫
          UndottedCob.ofCobordism (X := ⟨S⟩) (Y := ⟨T⟩) f hf) := by
  obtain ⟨A, M⟩ := S
  obtain rfl : M = (Canon.BarNatan.Smoothing.ofCircles A).matching :=
    OrientedTangleDiagram.matching_eq ⟨A, M⟩ (.ofCircles A)
  obtain ⟨B, N⟩ := T
  obtain rfl : N = (Canon.BarNatan.Smoothing.ofCircles B).matching :=
    OrientedTangleDiagram.matching_eq ⟨B, N⟩ (.ofCircles B)
  obtain ⟨C, hC⟩ := exists_otherCob_eq
    (O := circleLoops (Canon.BarNatan.Smoothing.ofCircles A))
    (O' := circleLoops (Canon.BarNatan.Smoothing.ofCircles B)) f hf
  have e : UndottedCob.ofCobordism (X := ⟨.ofCircles A⟩) (Y := ⟨.ofCircles B⟩) f hf =
      undottedMap (Cob3l.homMk C) :=
    Subtype.ext ((congrArg (Canon.BarNatan.localClass _) hC.symm).trans
      (toUndotted_map_homMk C).symm)
  subst hC
  rw [e]
  simp only [flipCircles, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (map_homMk_comp_flipSet C col fun p hp => hcol p
    (otherCob_components C ▸ Multiset.mem_add.2 (Or.inl hp))).2

/-- The coloured part of a cobordism that keeps the colours has Euler characteristic of the
parity of the number of its circles. -/
theorem even_colouredPieces {S T : Canon.BarNatan.Smoothing 0}
    (f : Canon.BarNatan.Cobordism S T) (hf : f.IsUndotted) (col : Atom S T → Bool)
    (hcol : ∀ p ∈ f.components, ∀ a ∈ p.boundary, ∀ b ∈ p.boundary, col a = col b) :
    Even (((colouredPieces f.components col).map ComponentData.degree).sum
      + (Finset.univ.filter fun l => col (.inl l)).card
      - (Finset.univ.filter fun l => col (.inr (.inl l))).card) := by
  obtain ⟨A, M⟩ := S
  obtain rfl : M = (Canon.BarNatan.Smoothing.ofCircles A).matching :=
    OrientedTangleDiagram.matching_eq ⟨A, M⟩ (.ofCircles A)
  obtain ⟨B, N⟩ := T
  obtain rfl : N = (Canon.BarNatan.Smoothing.ofCircles B).matching :=
    OrientedTangleDiagram.matching_eq ⟨B, N⟩ (.ofCircles B)
  obtain ⟨C, rfl⟩ := exists_otherCob_eq
    (O := circleLoops (Canon.BarNatan.Smoothing.ofCircles A))
    (O' := circleLoops (Canon.BarNatan.Smoothing.ofCircles B)) f hf
  exact (map_homMk_comp_flipSet C col fun p hp => hcol p
    (otherCob_components C ▸ Multiset.mem_add.2 (Or.inl hp))).1

/-- The closed components of a cobordism may be given the signs of half their Euler
characteristics. -/
theorem homMk_eq_negOnePow_closed {O O' : Smoothing 0} (C : Cobordism O O') :
    Cob3l.homMk C =
      (((C.closed.map fun g : ℕ => (1 : ℤ) - g).sum).negOnePow : ℤ) • Cob3l.homMk C := by
  set f : O.Loop ⊕ O'.Loop → Finset (Port O O') := fun x => C.cls (Sum.inr x)
  set γ : Finset (Port O O') → ℕ := fun K => K.sup C.genus
  suffices h : ∀ cl cl₀ : Multiset ℕ, Cob3l.homMk (Cobordism.surf f γ (cl + cl₀)) =
      (((cl.map fun g : ℕ => (1 : ℤ) - g).sum).negOnePow : ℤ) •
        Cob3l.homMk (Cobordism.surf f γ (cl + cl₀)) by
    have := h C.closed 0
    rwa [add_zero, ← C.exists_eq_surf] at this
  intro cl
  induction cl using Multiset.induction_on with
  | empty => simp
  | cons g cl ih =>
    intro cl₀
    have e : (g ::ₘ cl) + cl₀ = cl + (g ::ₘ cl₀) := by
      rw [Multiset.cons_add, Multiset.add_cons]
    have h₁ := homMk_surf_closed f γ (cl + cl₀) g
    rw [← Multiset.cons_add] at h₁
    rw [Multiset.map_cons, Multiset.sum_cons, Int.negOnePow_add, Units.val_mul, mul_smul, e,
      ← ih (g ::ₘ cl₀), ← e]
    refine h₁.trans (congrArg (· • _) ?_)
    rw [sub_eq_add_neg, Int.negOnePow_add, Int.negOnePow_neg, Int.negOnePow_one, Units.val_mul,
      pow_add, pow_one, Int.negOnePow_def, zpow_natCast, Units.val_pow_eq_pow_val]
    rfl

/-- **Naturality of the flip of all circles**: a cobordism commutes with it up to the sign given
by its degree. -/
theorem ofCobordism_comp_flipCircles_univ {S T : Canon.BarNatan.Smoothing 0}
    (f : Canon.BarNatan.Cobordism S T) (hf : f.IsUndotted) :
    Even (f.degree + Fintype.card S.Circle - Fintype.card T.Circle) ∧
    UndottedCob.ofCobordism (X := ⟨S⟩) (Y := ⟨T⟩) f hf ≫ flipCircles T Finset.univ =
      (((f.degree + Fintype.card S.Circle - Fintype.card T.Circle) / 2).negOnePow : ℤ) •
        (flipCircles S Finset.univ ≫ UndottedCob.ofCobordism (X := ⟨S⟩) (Y := ⟨T⟩) f hf) := by
  classical
  obtain ⟨A, M⟩ := S
  obtain rfl : M = (Canon.BarNatan.Smoothing.ofCircles A).matching :=
    OrientedTangleDiagram.matching_eq ⟨A, M⟩ (.ofCircles A)
  obtain ⟨B, N⟩ := T
  obtain rfl : N = (Canon.BarNatan.Smoothing.ofCircles B).matching :=
    OrientedTangleDiagram.matching_eq ⟨B, N⟩ (.ofCircles B)
  obtain ⟨C, rfl⟩ := exists_otherCob_eq
    (O := circleLoops (Canon.BarNatan.Smoothing.ofCircles A))
    (O' := circleLoops (Canon.BarNatan.Smoothing.ofCircles B)) f hf
  let col : Atom (otherSmoothing (circleLoops (Canon.BarNatan.Smoothing.ofCircles A)))
      (otherSmoothing (circleLoops (Canon.BarNatan.Smoothing.ofCircles B))) → Bool := fun _ => true
  obtain ⟨heven, hflip⟩ := map_homMk_comp_flipSet C col fun _ _ _ _ _ _ => rfl
  have hsel : colouredPieces (otherCob C).components col = C.otherOpen := by
    rw [← filter_nonempty_otherCob C]
    exact Multiset.filter_congr fun p _ => by simp [col, Finset.Nonempty]
  set m : ℤ := (C.closed.map fun g : ℕ => (1 : ℤ) - g).sum with hm
  have hclosed : (C.otherClosed.map ComponentData.degree).sum = 2 * m := by
    rw [hm, ← Multiset.sum_map_mul_left, Cobordism.otherClosed, Multiset.map_map]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun g _ => ?_)
    simp [surfacePiece]
    ring
  have hdots : ((otherCob C).components.map ComponentData.dots).sum = 0 :=
    Multiset.sum_eq_zero fun d hd => by
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hd
      exact hf p hp
  set d := (C.otherOpen.map ComponentData.degree).sum with hd
  have hdeg : (otherCob C).degree = d + 2 * m := by
    rw [Canon.BarNatan.Cobordism.degree, hdots, otherCob_components, Multiset.map_add,
      Multiset.sum_add, hclosed, hd]
    simp
  rw [hsel] at heven hflip
  simp only [col, Finset.filter_true, Finset.card_univ] at heven hflip
  obtain ⟨e, he⟩ := heven
  refine ⟨⟨e + m, by rw [hdeg]; linarith⟩, ?_⟩
  have hsign : ((otherCob C).degree + Fintype.card A - Fintype.card B) / 2 = e + m :=
    Int.ediv_eq_of_eq_mul_left two_ne_zero (by rw [hdeg]; linarith)
  have hN : (d + Fintype.card A - Fintype.card B) / 2 = e :=
    Int.ediv_eq_of_eq_mul_left two_ne_zero (by linarith)
  rw [hsign, Int.negOnePow_add, Units.val_mul, mul_smul]
  have ec : UndottedCob.ofCobordism (X := ⟨.ofCircles A⟩) (Y := ⟨.ofCircles B⟩) (otherCob C) hf =
      undottedMap (Cob3l.homMk C) :=
    Subtype.ext (toUndotted_map_homMk C).symm
  rw [ec]
  simp only [flipCircles, eqToHom_refl, Category.id_comp, Category.comp_id]
  have hc : undottedMap (Cob3l.homMk C) = (m.negOnePow : ℤ) • undottedMap (Cob3l.homMk C) :=
    (congrArg undottedMap (homMk_eq_negOnePow_closed C)).trans (undottedMap_zsmul _ _)
  rw [← Preadditive.comp_zsmul, ← hc, ← hN]
  exact hflip

end BarNatan
