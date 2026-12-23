/-
Horizontal chord diagrams all of whose chords end on the last strand: words, degrees, parts.
-/
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.MonoidAlgebra.Support
import Canon.ChordDiagram.PathChordAlgebra
import Canon.Lemmas.ChordDiagram.Horizontal

/-!
# The diagrams of `A'(F_m)` and its grading

The classes of the horizontal chord diagrams on `n` strands up to deformation map to any monoid
in which the images of chords without a common strand commute; in particular the number of
chords of a class is defined. The diagrams on `m + 1` strands all of whose chords end on the
last strand correspond to the words in the first `m` strands, the part of degree `d` of the
algebra `A'(F_m)` is spanned by the classes of the diagrams with `d` chords, and the algebra is
the free algebra on the first `m` strands and embeds into the algebra of horizontal chord
diagrams.
-/

namespace ChordDiagram

namespace PathChordAlgebra

open FreeMonoid

variable {n : ℕ}

/-- Every class of diagrams is the class of a word. -/
theorem Diagram.mk_surjective : Function.Surjective (Diagram.mk (n := n)) :=
  Con.mk'_surjective

/-- Two neighbouring chords without a common strand may be exchanged. -/
theorem Diagram.mk_exchange {c d : Chord n} (h : ∀ i, i ∈ c.1 → i ∉ d.1) :
    Diagram.mk (of c * of d) = Diagram.mk (of d * of c) :=
  (Con.eq _).2 (ConGen.Rel.of _ _ ⟨c, d, h, rfl, rfl⟩)

/-- The monoid map out of the classes of diagrams given by a map on the chords under which
chords without a common strand commute. -/
def Diagram.lift {M : Type*} [Monoid M] (f : Chord n → M)
    (hf : ∀ c d : Chord n, (∀ i, i ∈ c.1 → i ∉ d.1) → f c * f d = f d * f c) :
    Diagram n →* M :=
  Con.lift _ (FreeMonoid.lift f) (Con.conGen_le.2 (by
    rintro v w ⟨c, d, h, rfl, rfl⟩
    show FreeMonoid.lift f _ = FreeMonoid.lift f _
    rw [map_mul, map_mul, FreeMonoid.lift_eval_of, FreeMonoid.lift_eval_of, hf c d h]))

/-- The map `Diagram.lift f hf` sends the class of a word to the product of the values of `f` on its
chords. -/
theorem Diagram.lift_mk {M : Type*} [Monoid M] (f : Chord n → M)
    (hf : ∀ c d : Chord n, (∀ i, i ∈ c.1 → i ∉ d.1) → f c * f d = f d * f c)
    (w : FreeMonoid (Chord n)) : Diagram.lift f hf (Diagram.mk w) = FreeMonoid.lift f w :=
  Con.lift_mk' _ w

/-- The number of chords of the class of a word is the length of the word. -/
theorem Diagram.numChords_mk (w : FreeMonoid (Chord n)) :
    Diagram.numChords (Diagram.mk w) = Multiplicative.ofAdd (toList w).length := by
  show FreeMonoid.lift (fun _ => Multiplicative.ofAdd 1) w = _
  induction w using FreeMonoid.inductionOn' with
  | one => rfl
  | of_mul c w ih =>
    rw [map_mul, ih, FreeMonoid.lift_eval_of, toList_mul, toList_of, List.length_append,
      List.length_singleton, add_comm, ofAdd_add, mul_comm]

/-! ### The words in the first `m` strands -/

variable {m : ℕ}

/-- The chord joining the strand `i` to the last strand. -/
def lastChord (m : ℕ) (i : Fin m) : Chord (m + 1) :=
  Chord.mk i.castSucc (Fin.last m) (Fin.castSucc_lt_last i).ne

/-- The last strand is an end of the chord joining the strand `i` to the last strand. -/
theorem last_mem_lastChord (i : Fin m) : Fin.last m ∈ (lastChord m i).1 :=
  Sym2.mem_mk_right _ _

/-- The letter of a chord that ends on the last strand: its other end; other chords give no
letter. -/
noncomputable def letter (m : ℕ) (c : Chord (m + 1)) : FreeMonoid (Fin m) :=
  open Classical in
  if h : Fin.last m ∈ c.1 then of ((Sym2.Mem.other h).castPred (Sym2.other_ne c.2 h)) else 1

/-- A chord that ends on the last strand is the chord joining its other end to the last strand. -/
theorem lastChord_other {c : Chord (m + 1)} (h : Fin.last m ∈ c.1) :
    lastChord m ((Sym2.Mem.other h).castPred (Sym2.other_ne c.2 h)) = c := by
  apply Subtype.ext
  show s(((Sym2.Mem.other h).castPred (Sym2.other_ne c.2 h)).castSucc, Fin.last m) = c.1
  rw [Fin.castSucc_castPred, Sym2.eq_swap]
  exact Sym2.other_spec h

/-- The letter of the chord joining the strand `i` to the last strand is `i`. -/
theorem letter_lastChord (i : Fin m) : letter m (lastChord m i) = of i := by
  have h := last_mem_lastChord i
  unfold letter
  rw [dif_pos h]
  congr 1
  apply Fin.castSucc_injective
  rw [Fin.castSucc_castPred]
  have h1 : s(Fin.last m, Sym2.Mem.other h) = s(i.castSucc, Fin.last m) := Sym2.other_spec h
  rw [Sym2.eq_iff] at h1
  rcases h1 with ⟨h3, _⟩ | ⟨_, h3⟩
  · exact absurd h3.symm (Fin.castSucc_lt_last i).ne
  · exact h3

/-- The word in the first `m` strands of a class of diagrams: the other ends of its chords that
end on the last strand, from top to bottom. -/
noncomputable def toWord (m : ℕ) : Diagram (m + 1) →* FreeMonoid (Fin m) :=
  Diagram.lift (letter m) (by
    intro c d h
    unfold letter
    by_cases hc : Fin.last m ∈ c.1
    · rw [dif_neg (h _ hc), mul_one, one_mul]
    · rw [dif_neg hc, mul_one, one_mul])

/-- The diagram of a word in the first `m` strands: the chords joining its letters to the last
strand, from top to bottom. -/
def ofWord (m : ℕ) : FreeMonoid (Fin m) →* diagrams m :=
  FreeMonoid.lift fun i => ⟨Diagram.mk (of (lastChord m i)), of (lastChord m i), by
    intro c hc
    rw [toList_of, List.mem_singleton] at hc
    rw [hc]
    exact last_mem_lastChord i, rfl⟩

/-- The word of the diagram of a word in the first `m` strands is that word. -/
theorem toWord_ofWord (v : FreeMonoid (Fin m)) :
    toWord m (ofWord m v : Diagram (m + 1)) = v := by
  have h : (toWord m).comp ((diagrams m).subtype.comp (ofWord m)) = MonoidHom.id _ := by
    apply FreeMonoid.hom_eq
    intro i
    show toWord m (Diagram.mk (of (lastChord m i))) = of i
    unfold toWord
    rw [Diagram.lift_mk, FreeMonoid.lift_eval_of, letter_lastChord]
  exact DFunLike.congr_fun h v

/-- The class of a word all of whose chords end on the last strand is the diagram of its word in the
first `m` strands. -/
theorem ofWord_toWord_mk (w : FreeMonoid (Chord (m + 1)))
    (hw : ∀ c ∈ toList w, Fin.last m ∈ c.1) :
    (ofWord m (toWord m (Diagram.mk w)) : Diagram (m + 1)) = Diagram.mk w := by
  induction w using FreeMonoid.inductionOn' with
  | one => rfl
  | of_mul c w ih =>
    have hc : Fin.last m ∈ c.1 := hw c (by rw [toList_mul, toList_of]; exact List.mem_cons_self)
    have hw' : ∀ c' ∈ toList w, Fin.last m ∈ c'.1 := fun c' h' =>
      hw c' (by rw [toList_mul, toList_of]; exact List.mem_cons_of_mem _ h')
    rw [map_mul, map_mul, map_mul, Submonoid.coe_mul, ih hw']
    congr 1
    unfold toWord
    rw [Diagram.lift_mk, FreeMonoid.lift_eval_of]
    unfold letter
    rw [dif_pos hc]
    show Diagram.mk (of (lastChord m _)) = _
    rw [lastChord_other hc]

/-- The diagrams all of whose chords end on the last strand are the words in the first `m`
strands. -/
noncomputable def equivWord (m : ℕ) : diagrams m ≃* FreeMonoid (Fin m) where
  toFun D := toWord m D
  invFun := ofWord m
  left_inv := by
    rintro ⟨_, w, hw, rfl⟩
    exact Subtype.ext (ofWord_toWord_mk w hw)
  right_inv := toWord_ofWord
  map_mul' D E := map_mul (toWord m) (D : Diagram (m + 1)) E

/-- The diagram of the one-letter word `i` is the class of the chord joining the strand `i` to the
last strand. -/
theorem equivWord_symm_of (i : Fin m) :
    ((equivWord m).symm (of i) : Diagram (m + 1)) = Diagram.mk (of (lastChord m i)) := by
  show (ofWord m (of i) : Diagram (m + 1)) = _
  unfold ofWord
  rw [FreeMonoid.lift_eval_of]

/-! ### The number of chords and the grading -/

/-- The number of chords of a diagram all of whose chords end on the last strand. -/
def degree (D : diagrams m) : ℕ :=
  Multiplicative.toAdd (Diagram.numChords (D : Diagram (m + 1)))

/-- The diagram without chords has `0` chords. -/
theorem degree_one : degree (1 : diagrams m) = 0 := by
  unfold degree
  rw [Submonoid.coe_one, map_one]
  rfl

/-- The number of chords of a product of two diagrams is the sum of their numbers of chords. -/
theorem degree_mul (D E : diagrams m) : degree (D * E) = degree D + degree E := by
  unfold degree
  rw [Submonoid.coe_mul, map_mul]
  rfl

/-- The number of chords of the class of a word, as a diagram all of whose chords end on the last
strand, is the length of the word. -/
theorem degree_mk {w : FreeMonoid (Chord (m + 1))} (hw : Diagram.mk w ∈ diagrams m) :
    degree ⟨Diagram.mk w, hw⟩ = (toList w).length := by
  unfold degree
  rw [Diagram.numChords_mk]
  rfl

/-- A diagram is the class of a word with `d` chords exactly when its number of chords is
`d`. -/
theorem exists_word_iff (D : diagrams m) (d : ℕ) :
    (∃ w : FreeMonoid (Chord (m + 1)), (toList w).length = d ∧
      (D : Diagram (m + 1)) = Diagram.mk w) ↔ degree D = d := by
  constructor
  · rintro ⟨w, hw, hD⟩
    unfold degree
    rw [hD, Diagram.numChords_mk, hw]
    rfl
  · intro h
    obtain ⟨w, hw⟩ := Diagram.mk_surjective (D : Diagram (m + 1))
    refine ⟨w, ?_, hw.symm⟩
    unfold degree at h
    rw [← hw, Diagram.numChords_mk] at h
    exact h

variable (k : Type*) [CommRing k]

/-- The part of degree `d` consists of the combinations of the diagrams with `d` chords. -/
theorem degreePart_eq_supported (m d : ℕ) :
    degreePart k m d = MonoidAlgebra.supported k k {D : diagrams m | degree D = d} :=
  rfl

/-- The part of degree `d` is spanned by the diagrams with `d` chords. -/
theorem degreePart_eq_span (m d : ℕ) :
    degreePart k m d =
      Submodule.span k (MonoidAlgebra.of k (diagrams m) '' {D | degree D = d}) := by
  rw [degreePart_eq_supported, MonoidAlgebra.supported_eq_span_single]
  rfl

/-- The basis element of a diagram lies in the part whose degree is the number of chords of the
diagram. -/
theorem of_mem_degreePart (D : diagrams m) :
    MonoidAlgebra.of k (diagrams m) D ∈ degreePart k m (degree D) := by
  rw [degreePart_eq_span]
  exact Submodule.subset_span ⟨D, rfl, rfl⟩

/-! ### The free algebra and the algebra of horizontal chord diagrams -/

/-- The algebra of the formal combinations of the diagrams is the free algebra on the first `m`
strands. -/
noncomputable def equivFreeAlgebra (m : ℕ) :
    MonoidAlgebra k (diagrams m) ≃ₐ[k] FreeAlgebra k (Fin m) :=
  (MonoidAlgebra.domCongr k k (equivWord m)).trans FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm

/-- Under `equivFreeAlgebra`, the generator `i` of the free algebra corresponds to the diagram of
the one-letter word `i`. -/
theorem equivFreeAlgebra_symm_ι (i : Fin m) :
    (equivFreeAlgebra k m).symm (FreeAlgebra.ι k i) =
      MonoidAlgebra.of k (diagrams m) ((equivWord m).symm (of i)) := by
  rw [AlgEquiv.symm_apply_eq]
  simp [equivFreeAlgebra, FreeAlgebra.equivMonoidAlgebraFreeMonoid]

/-- The class in `A_h(m + 1)` of a class of diagrams up to deformation. -/
noncomputable def Diagram.toHorizontal (n : ℕ) : Diagram n →* HorizontalAlgebra k n :=
  Diagram.lift (HorizontalAlgebra.ι k) (by
    intro c d h
    obtain ⟨i, j, hij, rfl⟩ := Chord.exists_eq_mk c
    obtain ⟨l, p, hlp, rfl⟩ := Chord.exists_eq_mk d
    have hi := h i (Sym2.mem_mk_left i j)
    have hj := h j (Sym2.mem_mk_right i j)
    exact HorizontalAlgebra.ι_mul_ι_of_disjoint i j l p hij hlp
      (fun e => hi (e ▸ Sym2.mem_mk_left l p)) (fun e => hi (e ▸ Sym2.mem_mk_right l p))
      (fun e => hj (e ▸ Sym2.mem_mk_left l p)) (fun e => hj (e ▸ Sym2.mem_mk_right l p)))

/-- The map from `A'(F_m)` to the algebra `A_h(m + 1)` of horizontal chord diagrams. -/
noncomputable def toHorizontal (m : ℕ) :
    MonoidAlgebra k (diagrams m) →ₐ[k] HorizontalAlgebra k (m + 1) :=
  MonoidAlgebra.lift k _ _ ((Diagram.toHorizontal k (m + 1)).comp (diagrams m).subtype)

/-- The map `toHorizontal` sends the basis element of a diagram to the class of the diagram in the
algebra of horizontal chord diagrams. -/
theorem toHorizontal_of (D : diagrams m) :
    toHorizontal k m (MonoidAlgebra.of k (diagrams m) D) = Diagram.toHorizontal k (m + 1) D := by
  simp [toHorizontal]

/-- The product of the chord generators of the algebra of horizontal chord diagrams along a word is
the class `HorizontalAlgebra.ofWord` of the list of its letters. -/
theorem lift_ι_eq_ofWord (w : FreeMonoid (Chord n)) :
    FreeMonoid.lift (HorizontalAlgebra.ι k) w = HorizontalAlgebra.ofWord k (toList w) := by
  induction w using FreeMonoid.inductionOn' with
  | one => rfl
  | of_mul c w ih =>
    rw [map_mul, ih, FreeMonoid.lift_eval_of, toList_mul, toList_of]
    rfl

/-- The map `toHorizontal` sends the basis element of the class of a word to the class of the word
in the algebra of horizontal chord diagrams. -/
theorem toHorizontal_of_mk {w : FreeMonoid (Chord (m + 1))} (hw : Diagram.mk w ∈ diagrams m) :
    toHorizontal k m (MonoidAlgebra.of k (diagrams m) ⟨Diagram.mk w, hw⟩) =
      HorizontalAlgebra.ofWord k (toList w) := by
  rw [toHorizontal_of]
  show Diagram.lift _ _ (Diagram.mk w) = _
  rw [Diagram.lift_mk, lift_ι_eq_ofWord]

/-- On the free algebra on the first `m` strands, the map `toHorizontal` is the map
`HorizontalAlgebra.strandFree` of the last strand. -/
theorem toHorizontal_comp_equivFreeAlgebra_symm (m : ℕ) :
    (toHorizontal k m).comp (equivFreeAlgebra k m).symm.toAlgHom =
      HorizontalAlgebra.strandFree k (Fin.last m) := by
  apply FreeAlgebra.hom_ext
  funext i
  show toHorizontal k m ((equivFreeAlgebra k m).symm (FreeAlgebra.ι k i)) =
    HorizontalAlgebra.strandFree k (Fin.last m) (FreeAlgebra.ι k i)
  rw [equivFreeAlgebra_symm_ι, toHorizontal_of, equivWord_symm_of]
  show Diagram.lift _ _ (Diagram.mk (of (lastChord m i))) = _
  rw [Diagram.lift_mk, FreeMonoid.lift_eval_of, HorizontalAlgebra.strandFree,
    FreeAlgebra.lift_ι_apply]
  rfl

/-- The map from `A'(F_m)` to `A_h(m + 1)` is injective. -/
theorem toHorizontal_injective (m : ℕ) : Function.Injective (toHorizontal k m) := by
  have h : Function.Injective
      ((toHorizontal k m).comp (equivFreeAlgebra k m).symm.toAlgHom) := by
    rw [toHorizontal_comp_equivFreeAlgebra_symm]
    exact HorizontalAlgebra.strandFree_injective _
  intro x y hxy
  apply (equivFreeAlgebra k m).injective
  apply h
  show toHorizontal k m ((equivFreeAlgebra k m).symm (equivFreeAlgebra k m x)) =
    toHorizontal k m ((equivFreeAlgebra k m).symm (equivFreeAlgebra k m y))
  rw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply, hxy]

end PathChordAlgebra

end ChordDiagram
