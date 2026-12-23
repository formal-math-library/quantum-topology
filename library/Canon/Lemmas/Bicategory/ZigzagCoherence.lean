/-
Coherence paragraphs between sentences built from a pairing and a copairing.
-/
import Canon.Lemmas.Bicategory.CoherenceQuotient
import Canon.Lemmas.CategoryTheory.Monoidal.Zigzag

/-!
# Coherence paragraphs for zig-zags

Let `E : x ⊗ y → 1` and `C : 1 → y ⊗ x` be binary sentences, for binary words `x` and `y`.  This
file writes down the two zig-zag sentences of `E` and `C`, the two sentences
`x → (x ⊗ y) ⊗ x` with a cup on the last two, respectively on the first two, of three factors,
and the two sentences `(x ⊗ y) ⊗ x → x` with a cap on the last two, respectively on the first
two, and proves that certain pairs of sentences built from them are joined by coherence
paragraphs.
The proofs compute in the symmetric monoidal category `CoherenceQuotient` of sentences up to
coherence.

These are the sentences between which the swallowtail, cusp flip and symmetry relations of the
presentations of the bordism bicategories are stated; the results say that the coherence
paragraphs over which those relations are imposed exist.
-/

universe u

open CategoryTheory

namespace CategoryTheory.Bicategory

variable {G₀ : Type u} {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b → BinarySentence G₁ a b → Type u}
  {x y : FreeMonoidalCategory G₀}

namespace BinarySentence

/-- The zig-zag `ℓ ∘ (E ⊗ id) ∘ a⁻¹ ∘ (id ⊗ C) ∘ r : x → x` of `E : x ⊗ y → 1` and
`C : 1 → y ⊗ x`. -/
abbrev zigzagOne (E : BinarySentence G₁ (x.tensor y) .unit)
    (C : BinarySentence G₁ .unit (y.tensor x)) : BinarySentence G₁ x x :=
  (BinarySentence.word (.sym (.leftUnitor x))).comp <| (E.tensor (.id x)).comp <|
    (BinarySentence.word (.symInv (.assoc x y x))).comp <|
    ((BinarySentence.id x).tensor C).comp <| .word (.sym (.rightUnitor x))

/-- The zig-zag `r⁻¹ ∘ (id ⊗ E) ∘ a ∘ (C ⊗ id) ∘ ℓ⁻¹ : y → y` of `E : x ⊗ y → 1` and
`C : 1 → y ⊗ x`. -/
abbrev zigzagTwo (E : BinarySentence G₁ (x.tensor y) .unit)
    (C : BinarySentence G₁ .unit (y.tensor x)) : BinarySentence G₁ y y :=
  (BinarySentence.word (.symInv (.rightUnitor y))).comp <|
    ((BinarySentence.id y).tensor E).comp <|
    (BinarySentence.word (.sym (.assoc y x y))).comp <|
    (C.tensor (.id y)).comp <| .word (.symInv (.leftUnitor y))

/-- The sentence `(h ⊗ id) ∘ a⁻¹ ∘ (id ⊗ C) ∘ r ∘ k : x → (x ⊗ y) ⊗ x`: after `k`, the cup `C` on
the last two of three factors, then `h` on the first two. -/
abbrev cupLast (C : BinarySentence G₁ .unit (y.tensor x))
    (h : BinarySentence G₁ (x.tensor y) (x.tensor y)) (k : BinarySentence G₁ x x) :
    BinarySentence G₁ x ((x.tensor y).tensor x) :=
  ((h.tensor (.id x)).comp <| (BinarySentence.word (.symInv (.assoc x y x))).comp <|
    ((BinarySentence.id x).tensor C).comp <| .word (.sym (.rightUnitor x))).comp k

/-- The sentence `a⁻¹ ∘ (id ⊗ h) ∘ a ∘ (C' ⊗ id) ∘ ℓ⁻¹ ∘ k : x → (x ⊗ y) ⊗ x`: after `k`, the cup
`C'` on the first two of three factors, then `h` on the last two. -/
abbrev cupFirst (C' : BinarySentence G₁ .unit (x.tensor y))
    (h : BinarySentence G₁ (y.tensor x) (y.tensor x)) (k : BinarySentence G₁ x x) :
    BinarySentence G₁ x ((x.tensor y).tensor x) :=
  (((BinarySentence.word (.symInv (.assoc x y x))).comp ((BinarySentence.id x).tensor h)).comp
    ((BinarySentence.word (.sym (.assoc x y x))).comp
      ((C'.tensor (.id x)).comp (.word (.symInv (.leftUnitor x)))))).comp k

/-- The sentence `k ∘ r⁻¹ ∘ (id ⊗ E') ∘ a ∘ (h ⊗ id) : (x ⊗ y) ⊗ x → x`: `h` on the first two
of three factors, then the cap `E'` on the last two, then `k`. -/
abbrev capLast (E' : BinarySentence G₁ (y.tensor x) .unit)
    (h : BinarySentence G₁ (x.tensor y) (x.tensor y)) (k : BinarySentence G₁ x x) :
    BinarySentence G₁ ((x.tensor y).tensor x) x :=
  k.comp <| ((BinarySentence.word (.symInv (.rightUnitor x))).comp <|
    ((BinarySentence.id x).tensor E').comp <| .word (.sym (.assoc x y x))).comp (h.tensor (.id x))

/-- The sentence `k ∘ ℓ ∘ (E ⊗ id) ∘ a⁻¹ ∘ (id ⊗ h) ∘ a : (x ⊗ y) ⊗ x → x`: `h` on the last two
of three factors, then the cap `E` on the first two, then `k`. -/
abbrev capFirst (E : BinarySentence G₁ (x.tensor y) .unit)
    (h : BinarySentence G₁ (y.tensor x) (y.tensor x)) (k : BinarySentence G₁ x x) :
    BinarySentence G₁ ((x.tensor y).tensor x) x :=
  k.comp <| ((BinarySentence.word (.sym (.leftUnitor x))).comp (E.tensor (.id x))).comp <|
    ((BinarySentence.word (.symInv (.assoc x y x))).comp ((BinarySentence.id x).tensor h)).comp <|
    .word (.sym (.assoc x y x))

end BinarySentence

namespace CoherenceQuotient

open BinarySentence MonoidalCategory

theorem homMk_zigzagOne (E : BinarySentence G₁ (x.tensor y) .unit)
    (C : BinarySentence G₁ .unit (y.tensor x)) :
    (homMk (zigzagOne E C) : (⟨x⟩ : CoherenceQuotient G₂) ⟶ ⟨x⟩) =
      MonoidalCategory.zigzagOne (x := ⟨x⟩) (y := ⟨y⟩) (homMk E) (homMk C) := by
  simp only [homMk_comp, homMk_tensor, homMk_id, homMk_assoc_inv, homMk_leftUnitor,
    homMk_rightUnitor, MonoidalCategory.zigzagOne, Category.assoc, id_tensorHom, tensorHom_id]

theorem homMk_zigzagTwo (E : BinarySentence G₁ (x.tensor y) .unit)
    (C : BinarySentence G₁ .unit (y.tensor x)) :
    (homMk (zigzagTwo E C) : (⟨y⟩ : CoherenceQuotient G₂) ⟶ ⟨y⟩) =
      MonoidalCategory.zigzagTwo (x := ⟨x⟩) (y := ⟨y⟩) (homMk E) (homMk C) := by
  simp only [homMk_comp, homMk_tensor, homMk_id, homMk_assoc, homMk_leftUnitor_inv,
    homMk_rightUnitor_inv, MonoidalCategory.zigzagTwo, Category.assoc, id_tensorHom,
    tensorHom_id]

theorem homMk_cupLast (C : BinarySentence G₁ .unit (y.tensor x))
    (h : BinarySentence G₁ (x.tensor y) (x.tensor y)) (k : BinarySentence G₁ x x) :
    (homMk (cupLast C h k) : (⟨x⟩ : CoherenceQuotient G₂) ⟶ (⟨x⟩ ⊗ ⟨y⟩) ⊗ ⟨x⟩) =
      homMk k ≫ (ρ_ (⟨x⟩ : CoherenceQuotient G₂)).inv ≫ (⟨x⟩ : CoherenceQuotient G₂) ◁ homMk C ≫
        (α_ (⟨x⟩ : CoherenceQuotient G₂) ⟨y⟩ ⟨x⟩).inv ≫
        (homMk h : (⟨x⟩ ⊗ ⟨y⟩ : CoherenceQuotient G₂) ⟶ ⟨x⟩ ⊗ ⟨y⟩) ▷ ⟨x⟩ := by
  simp only [homMk_comp, homMk_tensor, homMk_id, homMk_assoc_inv, homMk_rightUnitor,
    Category.assoc, id_tensorHom, tensorHom_id]

theorem homMk_cupFirst (C' : BinarySentence G₁ .unit (x.tensor y))
    (h : BinarySentence G₁ (y.tensor x) (y.tensor x)) (k : BinarySentence G₁ x x) :
    (homMk (cupFirst C' h k) : (⟨x⟩ : CoherenceQuotient G₂) ⟶ (⟨x⟩ ⊗ ⟨y⟩) ⊗ ⟨x⟩) =
      homMk k ≫ (λ_ (⟨x⟩ : CoherenceQuotient G₂)).inv ≫
        (homMk C' : (𝟙_ (CoherenceQuotient G₂)) ⟶ ⟨x⟩ ⊗ ⟨y⟩) ▷ ⟨x⟩ ≫
        (α_ (⟨x⟩ : CoherenceQuotient G₂) ⟨y⟩ ⟨x⟩).hom ≫
        (⟨x⟩ : CoherenceQuotient G₂) ◁
          (homMk h : (⟨y⟩ ⊗ ⟨x⟩ : CoherenceQuotient G₂) ⟶ ⟨y⟩ ⊗ ⟨x⟩) ≫
        (α_ (⟨x⟩ : CoherenceQuotient G₂) ⟨y⟩ ⟨x⟩).inv := by
  simp only [homMk_comp, homMk_tensor, homMk_id, homMk_assoc_inv, homMk_assoc,
    homMk_leftUnitor_inv, Category.assoc, id_tensorHom, tensorHom_id]

theorem homMk_capLast (E' : BinarySentence G₁ (y.tensor x) .unit)
    (h : BinarySentence G₁ (x.tensor y) (x.tensor y)) (k : BinarySentence G₁ x x) :
    (homMk (capLast E' h k) : ((⟨x⟩ ⊗ ⟨y⟩) ⊗ ⟨x⟩ : CoherenceQuotient G₂) ⟶ ⟨x⟩) =
      (homMk h : (⟨x⟩ ⊗ ⟨y⟩ : CoherenceQuotient G₂) ⟶ ⟨x⟩ ⊗ ⟨y⟩) ▷ ⟨x⟩ ≫
        (α_ (⟨x⟩ : CoherenceQuotient G₂) ⟨y⟩ ⟨x⟩).hom ≫
        (⟨x⟩ : CoherenceQuotient G₂) ◁ homMk E' ≫ (ρ_ (⟨x⟩ : CoherenceQuotient G₂)).hom ≫
        homMk k := by
  simp only [homMk_comp, homMk_tensor, homMk_id, homMk_assoc, homMk_rightUnitor_inv,
    Category.assoc, id_tensorHom, tensorHom_id]

theorem homMk_capFirst (E : BinarySentence G₁ (x.tensor y) .unit)
    (h : BinarySentence G₁ (y.tensor x) (y.tensor x)) (k : BinarySentence G₁ x x) :
    (homMk (capFirst E h k) : ((⟨x⟩ ⊗ ⟨y⟩) ⊗ ⟨x⟩ : CoherenceQuotient G₂) ⟶ ⟨x⟩) =
      (α_ (⟨x⟩ : CoherenceQuotient G₂) ⟨y⟩ ⟨x⟩).hom ≫
        (⟨x⟩ : CoherenceQuotient G₂) ◁
          (homMk h : (⟨y⟩ ⊗ ⟨x⟩ : CoherenceQuotient G₂) ⟶ ⟨y⟩ ⊗ ⟨x⟩) ≫
        (α_ (⟨x⟩ : CoherenceQuotient G₂) ⟨y⟩ ⟨x⟩).inv ≫
        (homMk E : (⟨x⟩ ⊗ ⟨y⟩ : CoherenceQuotient G₂) ⟶ 𝟙_ (CoherenceQuotient G₂)) ▷ ⟨x⟩ ≫
        (λ_ (⟨x⟩ : CoherenceQuotient G₂)).hom ≫ homMk k := by
  simp only [homMk_comp, homMk_tensor, homMk_id, homMk_assoc, homMk_assoc_inv,
    homMk_leftUnitor, Category.assoc, id_tensorHom, tensorHom_id]

/-- A coherence paragraph can be reversed. -/
theorem exists_isCoherence_symm {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (h : ∃ p : Paragraph G₂ f g, p.IsCoherence) : ∃ q : Paragraph G₂ g f, q.IsCoherence :=
  Coherent.symm h

/-- Under the cap `E`, a zig-zag `k` on the second factor which is coherent with the second
zig-zag of `E` and `C` can be exchanged for the first zig-zag on the first factor. -/
theorem exists_isCoherence_cap (E : BinarySentence G₁ (x.tensor y) .unit)
    (C : BinarySentence G₁ .unit (y.tensor x)) (k : BinarySentence G₁ y y)
    (hk : (homMk k : (⟨y⟩ : CoherenceQuotient G₂) ⟶ ⟨y⟩) =
      MonoidalCategory.zigzagTwo (x := ⟨x⟩) (y := ⟨y⟩) (homMk E) (homMk C)) :
    ∃ φ : Paragraph G₂ (E.comp ((BinarySentence.id x).tensor k))
      (E.comp ((zigzagOne E C).tensor (.id y))), φ.IsCoherence :=
  exists_isCoherence (by
    rw [homMk_comp, homMk_comp, homMk_tensor, homMk_tensor, homMk_zigzagOne, hk, homMk_id,
      homMk_id, id_tensorHom, tensorHom_id]
    exact whiskerLeft_zigzagTwo_comp _ _)

/-- After the cup `C`, a zig-zag `k` on the first factor which is coherent with the second
zig-zag of `E` and `C` can be exchanged for the first zig-zag on the second factor. -/
theorem exists_isCoherence_cup (E : BinarySentence G₁ (x.tensor y) .unit)
    (C : BinarySentence G₁ .unit (y.tensor x)) (k : BinarySentence G₁ y y)
    (hk : (homMk k : (⟨y⟩ : CoherenceQuotient G₂) ⟶ ⟨y⟩) =
      MonoidalCategory.zigzagTwo (x := ⟨x⟩) (y := ⟨y⟩) (homMk E) (homMk C)) :
    ∃ φ : Paragraph G₂ ((k.tensor (.id x)).comp C)
      (((BinarySentence.id y).tensor (zigzagOne E C)).comp C), φ.IsCoherence :=
  exists_isCoherence (by
    rw [homMk_comp, homMk_comp, homMk_tensor, homMk_tensor, homMk_zigzagOne, hk, homMk_id,
      homMk_id, id_tensorHom, tensorHom_id]
    exact comp_zigzagTwo_whiskerRight _ _)

/-- A loop `h`, coherent with the cap `E` followed by the cup `C'`, on the first two factors
after the cup `C` on the last two, can be exchanged for the first zig-zag of `E` and `C` before
the cup `C'` on the first two factors. -/
theorem exists_isCoherence_cupLast_loop (E : BinarySentence G₁ (x.tensor y) .unit)
    (C : BinarySentence G₁ .unit (y.tensor x)) (C' : BinarySentence G₁ .unit (x.tensor y))
    (h : BinarySentence G₁ (x.tensor y) (x.tensor y))
    (hh : (homMk h : (⟨x.tensor y⟩ : CoherenceQuotient G₂) ⟶ ⟨x.tensor y⟩) =
      homMk E ≫ homMk C') :
    ∃ φ : Paragraph G₂ (cupLast C h (.id x)) (cupFirst C' (.id (y.tensor x)) (zigzagOne E C)),
      φ.IsCoherence :=
  exists_isCoherence (by
    rw [homMk_cupLast, homMk_cupFirst, homMk_zigzagOne, hh, homMk_id, homMk_id]
    exact cup_comp_loop_whiskerRight _ _ _)

/-- A zig-zag `k`, coherent with the second zig-zag of `e` and `C'`, before the cup `C` on the
last two factors, can be exchanged for a loop `h`, coherent with `e` followed by the cup `C`, on
the last two factors after the cup `C'` on the first two. -/
theorem exists_isCoherence_cupLast_zigzag (C : BinarySentence G₁ .unit (y.tensor x))
    (C' : BinarySentence G₁ .unit (x.tensor y)) (k : BinarySentence G₁ x x)
    (h : BinarySentence G₁ (y.tensor x) (y.tensor x))
    (e : (⟨y⟩ ⊗ ⟨x⟩ : CoherenceQuotient G₂) ⟶ 𝟙_ (CoherenceQuotient G₂))
    (hk : (homMk k : (⟨x⟩ : CoherenceQuotient G₂) ⟶ ⟨x⟩) =
      MonoidalCategory.zigzagTwo (x := ⟨y⟩) (y := ⟨x⟩) e (homMk C'))
    (hh : (homMk h : (⟨y.tensor x⟩ : CoherenceQuotient G₂) ⟶ ⟨y.tensor x⟩) = e ≫ homMk C) :
    ∃ ψ : Paragraph G₂ (cupLast C (.id (x.tensor y)) k) (cupFirst C' h (.id x)),
      ψ.IsCoherence :=
  exists_isCoherence (by
    rw [homMk_cupLast, homMk_cupFirst, hk, hh, homMk_id, homMk_id]
    exact zigzagTwo_comp_cup _ _ _)

/-- A loop `h`, coherent with the cap `E` followed by the cup `C'`, on the first two factors
before the cap `E'` on the last two, can be exchanged for a zig-zag `k`, coherent with the
second zig-zag of `E'` and `C'`, after the cap `E` on the first two factors. -/
theorem exists_isCoherence_capLast_loop (E : BinarySentence G₁ (x.tensor y) .unit)
    (E' : BinarySentence G₁ (y.tensor x) .unit) (C' : BinarySentence G₁ .unit (x.tensor y))
    (h : BinarySentence G₁ (x.tensor y) (x.tensor y)) (k : BinarySentence G₁ x x)
    (hh : (homMk h : (⟨x.tensor y⟩ : CoherenceQuotient G₂) ⟶ ⟨x.tensor y⟩) =
      homMk E ≫ homMk C')
    (hk : (homMk k : (⟨x⟩ : CoherenceQuotient G₂) ⟶ ⟨x⟩) =
      MonoidalCategory.zigzagTwo (x := ⟨y⟩) (y := ⟨x⟩) (homMk E') (homMk C')) :
    ∃ φ : Paragraph G₂ (capLast E' h (.id x)) (capFirst E (.id (y.tensor x)) k),
      φ.IsCoherence :=
  exists_isCoherence (by
    rw [homMk_capLast, homMk_capFirst, hh, hk, homMk_id, homMk_id]
    exact loop_whiskerRight_comp_cap _ _ _)

/-- The first zig-zag of `E` and `C` after the cap `E'` on the last two factors can be
exchanged for a loop `h`, coherent with the cap `E'` followed by the cup `C`, on the last two
factors before the cap `E` on the first two. -/
theorem exists_isCoherence_capLast_zigzag (E : BinarySentence G₁ (x.tensor y) .unit)
    (C : BinarySentence G₁ .unit (y.tensor x)) (E' : BinarySentence G₁ (y.tensor x) .unit)
    (h : BinarySentence G₁ (y.tensor x) (y.tensor x))
    (hh : (homMk h : (⟨y.tensor x⟩ : CoherenceQuotient G₂) ⟶ ⟨y.tensor x⟩) =
      homMk E' ≫ homMk C) :
    ∃ ψ : Paragraph G₂ (capLast E' (.id (x.tensor y)) (zigzagOne E C)) (capFirst E h (.id x)),
      ψ.IsCoherence :=
  exists_isCoherence (by
    rw [homMk_capLast, homMk_capFirst, homMk_zigzagOne, hh, homMk_id, homMk_id]
    exact cap_comp_zigzagOne _ _ _)

/-- The second zig-zag of `E` and `C` is coherent with the first zig-zag of `E` and `C` composed
with the symmetry. -/
theorem exists_isCoherence_zigzagTwo_braid (E : BinarySentence G₁ (x.tensor y) .unit)
    (C : BinarySentence G₁ .unit (y.tensor x)) :
    ∃ φ : Paragraph G₂ (zigzagTwo E C)
      (zigzagOne (E.comp (.word (.sym (.braid y x))))
        ((BinarySentence.word (.sym (.braid y x))).comp C)), φ.IsCoherence :=
  exists_isCoherence (by
    rw [homMk_zigzagOne, homMk_zigzagTwo, homMk_comp, homMk_comp, homMk_braid]
    exact (zigzagOne_braiding _ _).symm)

section Twisted

variable (E : BinarySentence G₁ (x.tensor y) .unit) (C : BinarySentence G₁ .unit (x.tensor y))

/-- The class of a cup followed by the symmetry and by the symmetry back is the class of the
cup. -/
theorem homMk_comp_braid_comp_braid :
    ((homMk C : (𝟙_ (CoherenceQuotient G₂)) ⟶ ⟨x⟩ ⊗ ⟨y⟩) ≫
        (β_ (⟨x⟩ : CoherenceQuotient G₂) ⟨y⟩).hom) ≫ (β_ (⟨y⟩ : CoherenceQuotient G₂) ⟨x⟩).hom =
      homMk C := by
  rw [Category.assoc, SymmetricCategory.symmetry]
  exact Category.comp_id _

/-- The first zig-zag of the cap `E ∘ β` and the cup `C` has the class of the second zig-zag of
the cap `E` and the cup `β ∘ C`. -/
theorem homMk_zigzagOne_comp_braid :
    (homMk (zigzagOne (E.comp (.word (.sym (.braid y x)))) C) :
        (⟨y⟩ : CoherenceQuotient G₂) ⟶ ⟨y⟩) =
      MonoidalCategory.zigzagTwo (x := ⟨x⟩) (y := ⟨y⟩) (homMk E)
        (homMk ((BinarySentence.word (.sym (.braid x y))).comp C)) :=
  calc (homMk (zigzagOne (E.comp (.word (.sym (.braid y x)))) C) :
        (⟨y⟩ : CoherenceQuotient G₂) ⟶ ⟨y⟩)
      = MonoidalCategory.zigzagOne (x := ⟨y⟩) (y := ⟨x⟩)
          ((β_ (⟨y⟩ : CoherenceQuotient G₂) ⟨x⟩).hom ≫ homMk E) (homMk C) :=
        homMk_zigzagOne _ _
    _ = MonoidalCategory.zigzagOne (x := ⟨y⟩) (y := ⟨x⟩)
          ((β_ (⟨y⟩ : CoherenceQuotient G₂) ⟨x⟩).hom ≫ homMk E)
          (((homMk C : (𝟙_ (CoherenceQuotient G₂)) ⟶ ⟨x⟩ ⊗ ⟨y⟩) ≫
            (β_ (⟨x⟩ : CoherenceQuotient G₂) ⟨y⟩).hom) ≫
            (β_ (⟨y⟩ : CoherenceQuotient G₂) ⟨x⟩).hom) := by
        rw [homMk_comp_braid_comp_braid]
    _ = MonoidalCategory.zigzagTwo (x := ⟨x⟩) (y := ⟨y⟩) (homMk E)
          (homMk ((BinarySentence.word (.sym (.braid x y))).comp C)) :=
        zigzagOne_braiding _ _

/-- The first zig-zag of the cap `E` and the cup `β ∘ C` has the class of the second zig-zag of
the cap `E ∘ β` and the cup `C`. -/
theorem homMk_zigzagOne_braid_comp :
    (homMk (zigzagOne E ((BinarySentence.word (.sym (.braid x y))).comp C)) :
        (⟨x⟩ : CoherenceQuotient G₂) ⟶ ⟨x⟩) =
      MonoidalCategory.zigzagTwo (x := ⟨y⟩) (y := ⟨x⟩)
        (homMk (E.comp (.word (.sym (.braid y x))))) (homMk C) :=
  calc (homMk (zigzagOne E ((BinarySentence.word (.sym (.braid x y))).comp C)) :
        (⟨x⟩ : CoherenceQuotient G₂) ⟶ ⟨x⟩)
      = MonoidalCategory.zigzagOne (x := ⟨x⟩) (y := ⟨y⟩) (homMk E)
          ((homMk C : (𝟙_ (CoherenceQuotient G₂)) ⟶ ⟨x⟩ ⊗ ⟨y⟩) ≫
            (β_ (⟨x⟩ : CoherenceQuotient G₂) ⟨y⟩).hom) :=
        homMk_zigzagOne _ _
    _ = MonoidalCategory.zigzagOne (x := ⟨x⟩) (y := ⟨y⟩)
          ((β_ (⟨x⟩ : CoherenceQuotient G₂) ⟨y⟩).hom ≫
            (β_ (⟨y⟩ : CoherenceQuotient G₂) ⟨x⟩).hom ≫
            (homMk E : (⟨x⟩ ⊗ ⟨y⟩ : CoherenceQuotient G₂) ⟶ 𝟙_ (CoherenceQuotient G₂)))
          ((homMk C : (𝟙_ (CoherenceQuotient G₂)) ⟶ ⟨x⟩ ⊗ ⟨y⟩) ≫
            (β_ (⟨x⟩ : CoherenceQuotient G₂) ⟨y⟩).hom) := by
        rw [SymmetricCategory.symmetry_assoc]
    _ = MonoidalCategory.zigzagTwo (x := ⟨y⟩) (y := ⟨x⟩)
          (homMk (E.comp (.word (.sym (.braid y x))))) (homMk C) :=
        zigzagOne_braiding _ _

/-- The class of the loop `β ∘ (C ∘ E) ∘ β` is the class of the cap `E ∘ β` followed by the
class of the cup `β ∘ C`. -/
theorem homMk_braid_comp_loop_comp_braid :
    (homMk ((BinarySentence.word (.sym (.braid x y))).comp
        ((C.comp E).comp (.word (.sym (.braid y x))))) :
        (⟨y.tensor x⟩ : CoherenceQuotient G₂) ⟶ ⟨y.tensor x⟩) =
      homMk (E.comp (.word (.sym (.braid y x)))) ≫
        homMk ((BinarySentence.word (.sym (.braid x y))).comp C) := by
  simp only [homMk_comp, Category.assoc]

end Twisted

end CoherenceQuotient

end CategoryTheory.Bicategory
