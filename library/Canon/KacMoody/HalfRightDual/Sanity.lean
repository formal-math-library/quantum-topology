/-
Tests for Rouquier's monoidal category `B₁`.
-/
import Canon.KacMoody.HalfRightDual
import Canon.KacMoody.RightDual.Sanity
import Canon.Lemmas.KacMoody.RegionLift
import Canon.Lemmas.KLR.BraidCorrection
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Data.Set.Card

/-!
# Tests for the monoidal category `B₁`

The word of an object is `KacMoody.B1.word`; the generating objects and arrows of `B₁` are
`KacMoody.B1.E`, `KacMoody.B1.F`, `KacMoody.B1.dot`, `KacMoody.B1.cross`, `KacMoody.B1.unit`
and `KacMoody.B1.counit`, and `KacMoody.B1.ofDiagram` is the arrow given by a combination of
diagrams.

* Objects: the objects are the words in the letters `E_s`, `F_s`, each word once; the tensor
  product concatenates the words in the order of the factors, so that `E_s ⊗ F_s` is the word
  `E_s F_s`, and the unit object is the empty word; `E_s` and `F_s` are the only objects,
  besides the unit object, that are not products of two other objects; the tensor product is
  strict, with identities as associator and unitors, and `k`-bilinear on arrows.
* The duality: `ε_s : E_s ⊗ F_s → 1` and `η_s : 1 → F_s ⊗ E_s` satisfy the two relations
  `(E_s η_s) ; (ε_s E_s) = 1` and `(η_s F_s) ; (F_s ε_s) = 1`; in the terms of Mathlib they are
  an exact pairing of `F_s` and `E_s`.
* The quiver Hecke relations: the arrow `x_s` slides through a crossing with a strand of
  another colour, the two nil Hecke relations for equal colours, the square of `τ_ss`, and
  `τ_ts ; τ_st = Q_st(E_t x_s, x_t E_s)`.
* The cubic braid relation: on `E_i E_j E_i` the two ways of crossing the three strands differ
  by the correction `(Q_ij(x₁, x₂) - Q_ij(x₃, x₂)) / (x₁ - x₃)`, which is the identity for
  `Q_ij(u, v) = u + v`; the identity of `E_i E_j E_i` is then a difference of an arrow through
  `E_j E_i E_i` and an arrow through `E_i E_i E_j`.
* `B₁` is not degenerate: for one colour and `Q = 0` over `ℚ`, the identity of `E` is not zero,
  `x` is not a scalar, `η` and `ε` are not zero, and `ε` has no right inverse. These are read
  off `A₁` for `sl₂`: giving every region of a diagram of `B₁` its weight carries the
  relations of `B₁` to relations of `A₁`.
-/

namespace KacMoody

universe u w

open CategoryTheory MonoidalCategory PresentedBicategory

namespace B1

variable {I : Type u} (k : Type w) [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- The word of an object of `B₁`, in the letters `E_s = (1, s)` and `F_s = (-1, s)`. -/
def word {k : Type w} [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k} (M : B1 k Q) :
    List (Letter I) :=
  (MonoidalOpposite.unmop M).1

/-- The generating object `E_s` of `B₁`: the one-letter word `E_s`. -/
def E (s : I) : B1 k Q :=
  MonoidalOpposite.mop (A1.E k (fun _ : I => ()) Q s () () rfl)

/-- The object `F_s` of `B₁`: the one-letter word `F_s`. -/
def F (s : I) : B1 k Q :=
  MonoidalOpposite.mop (A1.F k (fun _ : I => ()) Q s () () rfl)

/-- The arrow `x_s : E_s → E_s` of `B₁`. -/
noncomputable def dot (s : I) : E k Q s ⟶ E k Q s :=
  (A1.dot k (fun _ : I => ()) Q s ()).mop

/-- The arrow `τ_st : E_s E_t → E_t E_s` of `B₁`. -/
noncomputable def cross (s t : I) : E k Q s ⊗ E k Q t ⟶ E k Q t ⊗ E k Q s :=
  (A1.cross k (fun _ : I => ()) Q s t ()).mop

/-- The coevaluation `η_s : 1 → F_s E_s` of `B₁`. -/
noncomputable def unit (s : I) : 𝟙_ (B1 k Q) ⟶ F k Q s ⊗ E k Q s :=
  (A1.unit k (fun _ : I => ()) Q s ()).mop

/-- The evaluation `ε_s : E_s F_s → 1` of `B₁`. -/
noncomputable def counit (s : I) : E k Q s ⊗ F k Q s ⟶ 𝟙_ (B1 k Q) :=
  (A1.counit k (fun _ : I => ()) Q s ()).mop

/-- The arrow of `B₁` from `M` to `N` given by a `k`-linear combination `m` of diagrams from the
word of `M` to the word of `N`: the class of `m` modulo the relations. -/
noncomputable def ofDiagram (M N : B1 k Q)
    (m : PreCell k (Letter I) (Gen I Unit PEmpty.{max u w + 1}))
    (hm : m ∈ cells k (fun l lam => lam + A1.weight (fun _ : I => ()) l)
      (Gen.reg (PEmpty.elim : PEmpty → Unit)) (Gen.dom PEmpty.elim) (Gen.cod PEmpty.elim) ()
      (word M) (word N)) : M ⟶ N :=
  Quiver.Hom.mop (C := EndMonoidal (B1.star k Q))
    (cell (MonoidalOpposite.unmop M) (MonoidalOpposite.unmop N) m hm)

end B1

namespace Sanity

section General

variable {I : Type u} (k : Type w) [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- The objects of `B₁` are the words in the letters `E_s = (1, s)` and `F_s = (-1, s)`: every
word is the word of exactly one object. -/
theorem B1_word_bijective : Function.Bijective (B1.word : B1 k Q → List (Letter I)) :=
  ⟨fun _ _ e => MonoidalOpposite.unmop_injective (Subtype.ext e),
    fun w => ⟨MonoidalOpposite.mop (homMk w rfl), rfl⟩⟩

/-- The tensor product of objects is the concatenation of words, the word of the first factor
first, and the unit object is the empty word. -/
theorem B1_word_tensor (M N : B1 k Q) :
    B1.word (M ⊗ N) = B1.word M ++ B1.word N ∧ B1.word (𝟙_ (B1 k Q)) = [] :=
  ⟨rfl, rfl⟩

/-- The words of the generating objects, and of the source `E_s F_s` of `ε_s` and the target
`F_s E_s` of `η_s`. -/
theorem B1_word_E_and_F (s : I) :
    B1.word (B1.E k Q s) = [(1, s)] ∧ B1.word (B1.F k Q s) = [(-1, s)] ∧
      B1.word (B1.E k Q s ⊗ B1.F k Q s) = [(1, s), (-1, s)] ∧
      B1.word (B1.F k Q s ⊗ B1.E k Q s) = [(-1, s), (1, s)] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The tensor product of the objects of two words is the object of their concatenation, in the
order of the factors, and the unit object is the object of the empty word. -/
theorem B1_ofWord_tensor (v w : List (Letter I)) :
    B1.ofWord k Q v ⊗ B1.ofWord k Q w = B1.ofWord k Q (v ++ w) ∧
      𝟙_ (B1 k Q) = B1.ofWord k Q [] :=
  ⟨rfl, rfl⟩

/-- The object `KacMoody.B1.ofWord k Q w` has the word `w`, and the generating objects `E_s` and
`F_s` are the objects of the one-letter words. -/
theorem B1_word_ofWord (w : List (Letter I)) (s : I) :
    B1.word (B1.ofWord k Q w) = w ∧ B1.E k Q s = B1.ofWord k Q [(1, s)] ∧
      B1.F k Q s = B1.ofWord k Q [(-1, s)] :=
  ⟨rfl, rfl, rfl⟩

/-- The objects of `B₁` that are neither the unit object nor the tensor product of two objects
other than the unit object are the generating objects `E_s` and `F_s`. -/
theorem B1_indecomposable_iff (M : B1 k Q) :
    (M ≠ 𝟙_ (B1 k Q) ∧ ∀ N P : B1 k Q, M = N ⊗ P → N = 𝟙_ (B1 k Q) ∨ P = 𝟙_ (B1 k Q)) ↔
      ∃ s, M = B1.E k Q s ∨ M = B1.F k Q s := by
  have ext : ∀ {N P : B1 k Q}, B1.word N = B1.word P → N = P :=
    fun e => (B1_word_bijective k Q).1 e
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨⟨w, hw⟩⟩ := M
    cases w with
    | nil => exact absurd (ext rfl) h1
    | cons l w =>
      have h3 := h2 (B1.ofWord k Q [l]) (B1.ofWord k Q w) (ext rfl)
      rcases h3 with h3 | h3
      · exact absurd (congrArg B1.word h3) (List.cons_ne_nil l [])
      · have h4 : w = [] := congrArg B1.word h3
        subst h4
        obtain ⟨e, s⟩ := l
        refine ⟨s, ?_⟩
        rcases Int.units_eq_one_or e with rfl | rfl
        · exact Or.inl (ext rfl)
        · exact Or.inr (ext rfl)
  · rintro ⟨s, rfl | rfl⟩
    · refine ⟨fun h => List.cons_ne_nil _ _ (congrArg B1.word h), fun N P h => ?_⟩
      have h1 : [((1 : ℤˣ), s)] = B1.word N ++ B1.word P := congrArg B1.word h
      rcases List.append_eq_singleton_iff.1 h1.symm with ⟨h2, -⟩ | ⟨-, h2⟩
      · exact Or.inl (ext h2)
      · exact Or.inr (ext h2)
    · refine ⟨fun h => List.cons_ne_nil _ _ (congrArg B1.word h), fun N P h => ?_⟩
      have h1 : [((-1 : ℤˣ), s)] = B1.word N ++ B1.word P := congrArg B1.word h
      rcases List.append_eq_singleton_iff.1 h1.symm with ⟨h2, -⟩ | ⟨-, h2⟩
      · exact Or.inl (ext h2)
      · exact Or.inr (ext h2)

/-- For one colour exactly two objects of `B₁` are neither the unit object nor the tensor
product of two objects other than the unit object: `E` and `F` generate the objects. -/
theorem B1_ncard_indecomposable (Q : Unit → Unit → MvPolynomial (Fin 2) k) :
    Set.ncard {M : B1 k Q | M ≠ 𝟙_ (B1 k Q) ∧
      ∀ N P : B1 k Q, M = N ⊗ P → N = 𝟙_ (B1 k Q) ∨ P = 𝟙_ (B1 k Q)} = 2 := by
  have h : {M : B1 k Q | M ≠ 𝟙_ (B1 k Q) ∧
      ∀ N P : B1 k Q, M = N ⊗ P → N = 𝟙_ (B1 k Q) ∨ P = 𝟙_ (B1 k Q)} =
      {B1.E k Q (), B1.F k Q ()} := by
    ext M
    rw [Set.mem_ofPred_eq, B1_indecomposable_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩
  rw [h, Set.ncard_pair]
  intro e
  have h1 : [((1 : ℤˣ), ())] = [((-1 : ℤˣ), ())] := congrArg B1.word e
  exact absurd h1 (by decide)

/-- The monoidal category `B₁` is strict on objects. -/
theorem B1_tensor_assoc (M N P : B1 k Q) :
    (M ⊗ N) ⊗ P = M ⊗ (N ⊗ P) ∧ 𝟙_ (B1 k Q) ⊗ M = M ∧ M ⊗ 𝟙_ (B1 k Q) = M :=
  ⟨(B1_word_bijective k Q).1 (List.append_assoc _ _ _), (B1_word_bijective k Q).1 rfl,
    (B1_word_bijective k Q).1 (List.append_nil _)⟩

/-- The monoidal category `B₁` is strict: the associator and the unitors are identities. -/
theorem B1_associator_eq (M N P : B1 k Q) :
    (α_ M N P).hom = eqToHom (B1_tensor_assoc k Q M N P).1 ∧
      (λ_ M).hom = eqToHom (B1_tensor_assoc k Q M N P).2.1 ∧
      (ρ_ M).hom = eqToHom (B1_tensor_assoc k Q M N P).2.2 := by
  have key : ∀ {A B : B1 k Q} (e : A = B)
      (e' : MonoidalOpposite.unmop A = MonoidalOpposite.unmop B),
      eqToHom e = Quiver.Hom.mop (C := EndMonoidal (B1.star k Q)) (eqToHom e') := by
    intro A B e e'
    subst e
    rfl
  refine ⟨?_, ?_, ?_⟩
  · refine Eq.trans ?_ (key _ (Bicategory.Strict.assoc _ _ _).symm).symm
    exact congrArg (Quiver.Hom.mop (C := EndMonoidal (B1.star k Q)))
      ((congrArg Iso.inv (Bicategory.Strict.associator_eqToIso
        (MonoidalOpposite.unmop P) (MonoidalOpposite.unmop N) (MonoidalOpposite.unmop M))).trans
        (eqToIso.inv _))
  · refine Eq.trans ?_ (key _ (Bicategory.Strict.comp_id _)).symm
    exact congrArg (Quiver.Hom.mop (C := EndMonoidal (B1.star k Q)))
      (congrArg Iso.hom (Bicategory.Strict.rightUnitor_eqToIso (MonoidalOpposite.unmop M)))
  · refine Eq.trans ?_ (key _ (Bicategory.Strict.id_comp _)).symm
    exact congrArg (Quiver.Hom.mop (C := EndMonoidal (B1.star k Q)))
      (congrArg Iso.hom (Bicategory.Strict.leftUnitor_eqToIso (MonoidalOpposite.unmop M)))

/-- The tensor product of arrows is `k`-bilinear. -/
theorem B1_whisker_smul_add (M : B1 k Q) {N P : B1 k Q} (r : k) (f g : N ⟶ P) :
    M ◁ (r • f + g) = r • M ◁ f + M ◁ g ∧ (r • f + g) ▷ M = r • f ▷ M + g ▷ M := by
  simp

/-- The two relations of the duality between `E_s` and `F_s`:
`(E_s η_s) ; (ε_s E_s) = 1` on `E_s` and `(η_s F_s) ; (F_s ε_s) = 1` on `F_s`. -/
theorem B1_zigzag (s : I) :
    (B1.E k Q s ◁ B1.unit k Q s) ≫ (α_ _ _ _).inv ≫ (B1.counit k Q s ▷ B1.E k Q s) =
        (ρ_ _).hom ≫ (λ_ _).inv ∧
      (B1.unit k Q s ▷ B1.F k Q s) ≫ (α_ _ _ _).hom ≫ (B1.F k Q s ◁ B1.counit k Q s) =
        (λ_ _).hom ≫ (ρ_ _).inv := by
  constructor
  · have h := A1_left_triangle k (fun _ : I => ()) Q s ()
    simp [Bicategory.leftZigzag, bicategoricalComp] at h
    exact Quiver.Hom.unmop_inj h
  · have h := A1_right_triangle k (fun _ : I => ()) Q s ()
    simp [Bicategory.rightZigzag, bicategoricalComp] at h
    exact Quiver.Hom.unmop_inj h

/-- The coevaluation `η_s : 1 → F_s ⊗ E_s` and the evaluation `ε_s : E_s ⊗ F_s → 1` are an exact
pairing of `F_s` and `E_s` in the sense of Mathlib. -/
@[instance_reducible]
noncomputable def B1_exactPairing (s : I) : ExactPairing (B1.F k Q s) (B1.E k Q s) where
  coevaluation' := B1.unit k Q s
  evaluation' := B1.counit k Q s
  coevaluation_evaluation' := (B1_zigzag k Q s).1
  evaluation_coevaluation' := (B1_zigzag k Q s).2

/-- The arrow `x_s` slides through a crossing with a strand of another colour:
`x_s E_t ; τ_st = τ_st ; E_t x_s`. -/
theorem B1_dot_comp_cross (s t : I) (hst : s ≠ t) :
    (B1.dot k Q s ▷ B1.E k Q t) ≫ B1.cross k Q s t =
      B1.cross k Q s t ≫ (B1.E k Q t ◁ B1.dot k Q s) :=
  Quiver.Hom.unmop_inj ((A1_dot_comp_cross k (fun _ : I => ()) Q s t hst ()).trans
    (congrArg (A1.cross k (fun _ : I => ()) Q s t () ≫ ·) (whiskerRight_eqToHom_self _ _)))

/-- The nil Hecke relation for two strands of the same colour: `x_s` on the left strand before
the crossing minus `x_s` on the right strand after the crossing is the identity,
`x_s E_s ; τ_ss - τ_ss ; E_s x_s = 1`. -/
theorem B1_dot_comp_cross_self (s : I) :
    (B1.dot k Q s ▷ B1.E k Q s) ≫ B1.cross k Q s s -
      B1.cross k Q s s ≫ (B1.E k Q s ◁ B1.dot k Q s) = 𝟙 _ := by
  have h := A1_dot_comp_cross_self k (fun _ : I => ()) Q s ()
  erw [comp_rightUnitor_hom, whiskerRight_eqToHom_self] at h
  exact Quiver.Hom.unmop_inj h

/-- The second nil Hecke relation: `x_s` on the right strand before the crossing minus `x_s`
on the left strand after the crossing is minus the identity,
`E_s x_s ; τ_ss - τ_ss ; x_s E_s = -1`. -/
theorem B1_dot_comp_cross_self' (s : I) :
    (B1.E k Q s ◁ B1.dot k Q s) ≫ B1.cross k Q s s -
      B1.cross k Q s s ≫ (B1.dot k Q s ▷ B1.E k Q s) = -𝟙 _ := by
  have h := A1_dot_comp_cross_self' k (fun _ : I => ()) Q s ()
  erw [comp_rightUnitor_hom, whiskerRight_eqToHom_self
    (A1.E k (fun _ : I => ()) Q s () _ rfl ◁ A1.dot k (fun _ : I => ()) Q s _)] at h
  exact Quiver.Hom.unmop_inj h

/-- The square of the crossing of two strands of the same colour `s` is zero when
`Q s s = 0`. -/
theorem B1_cross_comp_cross_self (s : I) (hQ : Q s s = 0) :
    B1.cross k Q s s ≫ B1.cross k Q s s = 0 :=
  Quiver.Hom.unmop_inj
    ((congrArg (A1.cross k (fun _ : I => ()) Q s s () ≫ ·)
      (Category.id_comp (A1.cross k (fun _ : I => ()) Q s s ()))).symm.trans
      (A1_cross_comp_cross_self k (fun _ : I => ()) Q s hQ ()))

end General

section Braid

variable {I : Type u} (k : Type w) [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- The quadratic relation (1) of `B`, `τ_st ∘ τ_ts = Q_st(E_t x_s, x_t E_s)`: the crossing
`τ_ts` followed by the crossing `τ_st` is the polynomial `Q s t` in the arrow `x_s` on the
second factor of `E_t ⊗ E_s` (first variable) and the arrow `x_t` on its first factor (second
variable). -/
theorem B1_cross_comp_cross (s t : I) :
    B1.cross k Q t s ≫ B1.cross k Q s t =
      ∑ m ∈ (Q s t).support, (Q s t).coeff m •
        (End.of (B1.E k Q t ◁ B1.dot k Q s) ^ m 0 *
          End.of (B1.dot k Q t ▷ B1.E k Q s) ^ m 1) := by
  have h := A1_cross_comp_cross k (fun _ : I => ()) Q t s ()
  erw [whiskerRight_eqToHom_self (A1.cross k (fun _ : I => ()) Q s t ()) rfl] at h
  refine Quiver.Hom.unmop_inj (Eq.trans ?_ (h.trans ?_))
  · exact (congrArg (A1.cross k (fun _ : I => ()) Q t s () ≫ ·) (Category.comp_id _)).symm
  · refine Eq.trans ?_ (unmop_sum _ _).symm
    refine Finset.sum_congr rfl fun m _ => congrArg ((Q s t).coeff m • ·) ?_
    exact ((map_mul (MonoidalOpposite.endMulEquiv _) _ _).trans
      (congrArg₂ (· * ·) (map_pow _ _ _) (map_pow _ _ _))).symm

/-- The cubic braid relation of `B` with its correction, in terms of diagrams: on an object `M`
of `B₁` with the word `E_i E_j E_i`, the arrow of the difference of the two ways of crossing
the three strands, `τ_ij E_i ; E_j τ_ii ; τ_ji E_i - E_i τ_ji ; τ_ii E_j ; E_i τ_ij`, is the arrow
of the polynomial `(Q_ij(x₁, x₂) - Q_ij(x₃, x₂)) / (x₁ - x₃)` in the arrows `x₁`, `x₂`, `x₃` on
the three strands. -/
theorem B1_ofDiagram_braid_sub (i j : I) (M : B1 k Q)
    (hM : B1.word M = [(1, i), (1, j), (1, i)])
    (h : gen k (fun _ : I => ()) () [] (Gen.cross i j) [(1, i)] *
          gen k (fun _ : I => ()) () [(1, j)] (Gen.cross i i) [] *
          gen k (fun _ : I => ()) () [] (Gen.cross j i) [(1, i)] -
        gen k (fun _ : I => ()) () [(1, i)] (Gen.cross j i) [] *
          gen k (fun _ : I => ()) () [] (Gen.cross i i) [(1, j)] *
          gen k (fun _ : I => ()) () [(1, i)] (Gen.cross i j) [] ∈
      cells k _ _ _ _ () (B1.word M) (B1.word M))
    (h' : KLRAlgebra.divDiff (Q i j) 1
        (gen k (fun _ : I => ()) () [] (Gen.dot i) [(1, j), (1, i)])
        (gen k (fun _ : I => ()) () [(1, i)] (Gen.dot j) [(1, i)])
        (gen k (fun _ : I => ()) () [(1, i), (1, j)] (Gen.dot i) []) ∈
      cells k _ _ _ _ () (B1.word M) (B1.word M)) :
    B1.ofDiagram k Q M M _ h = B1.ofDiagram k Q M M _ h' :=
  congrArg (Quiver.Hom.mop (C := EndMonoidal (B1.star k Q)))
    (A1_cell_braid_sub k (fun _ : I => ()) Q i j (MonoidalOpposite.unmop M) hM h h')

/-- The value of the correction for `Q_ij(u, v) = u + v`, the matrix entry of two colours
joined by an edge in the quiver Hecke algebras of Khovanov and Lauda: on an object `M` of `B₁`
with the word `E_i E_j E_i`, the two ways of crossing the three strands differ by the identity,
`τ_ij E_i ; E_j τ_ii ; τ_ji E_i - E_i τ_ji ; τ_ii E_j ; E_i τ_ij = 1`. -/
theorem B1_ofDiagram_braid_sub_eq_id (i j : I)
    (hQ : Q i j = MvPolynomial.X 0 + MvPolynomial.X 1)
    (M : B1 k Q) (hM : B1.word M = [(1, i), (1, j), (1, i)])
    (h : gen k (fun _ : I => ()) () [] (Gen.cross i j) [(1, i)] *
          gen k (fun _ : I => ()) () [(1, j)] (Gen.cross i i) [] *
          gen k (fun _ : I => ()) () [] (Gen.cross j i) [(1, i)] -
        gen k (fun _ : I => ()) () [(1, i)] (Gen.cross j i) [] *
          gen k (fun _ : I => ()) () [] (Gen.cross i i) [(1, j)] *
          gen k (fun _ : I => ()) () [(1, i)] (Gen.cross i j) [] ∈
      cells k _ _ _ _ () (B1.word M) (B1.word M)) :
    B1.ofDiagram k Q M M _ h = 𝟙 M :=
  congrArg (Quiver.Hom.mop (C := EndMonoidal (B1.star k Q)))
    (A1_cell_braid_sub_eq_id k (fun _ : I => ()) Q i j hQ (MonoidalOpposite.unmop M) hM h)

/-- The cubic braid relation with its correction, without naming a diagram: for
`Q_ij(u, v) = u + v` the identity of the object `E_i E_j E_i` of `B₁` is the difference of an
arrow through `E_j E_i E_i` and an arrow through `E_i E_i E_j`, namely of the two ways of
crossing the three strands. So `E_i E_j E_i` is a retract of the direct sum of `E_j E_i E_i`
and `E_i E_i E_j`, as the Serre relation of two colours joined by an edge demands. -/
theorem B1_exists_comp_sub_comp_eq_id (i j : I)
    (hQ : Q i j = MvPolynomial.X 0 + MvPolynomial.X 1) :
    ∃ (p : B1.ofWord k Q [(1, i), (1, j), (1, i)] ⟶ B1.ofWord k Q [(1, j), (1, i), (1, i)])
      (q : B1.ofWord k Q [(1, j), (1, i), (1, i)] ⟶ B1.ofWord k Q [(1, i), (1, j), (1, i)])
      (p' : B1.ofWord k Q [(1, i), (1, j), (1, i)] ⟶ B1.ofWord k Q [(1, i), (1, i), (1, j)])
      (q' : B1.ofWord k Q [(1, i), (1, i), (1, j)] ⟶ B1.ofWord k Q [(1, i), (1, j), (1, i)]),
      p ≫ q - p' ≫ q' = 𝟙 _ := by
  obtain ⟨p, q, p', q', e⟩ :=
    A1_exists_comp_sub_comp_eq_id k (fun _ : I => ()) Q i j hQ () () rfl rfl rfl
  exact ⟨p.mop, q.mop, p'.mop, q'.mop, Quiver.Hom.unmop_inj e⟩

end Braid

section RankOne

/-- The matrix `Q = 0` for one colour over the rational numbers. -/
noncomputable abbrev zeroMatrix : Unit → Unit → MvPolynomial (Fin 2) ℚ := fun _ _ => 0

/-- `B₁` is not zero: for one colour and `Q = 0` over the rational numbers, the identity of
`E` is not zero. Giving every region of a diagram its weight carries the relations of `B₁` to
relations of `A₁` for `sl₂`, where the identity of `E 1_{-1}` is not zero. -/
theorem B1_id_ne_zero : 𝟙 (B1.E ℚ zeroMatrix ()) ≠ 0 := by
  intro h0
  have h0' : 𝟙 (A1.E ℚ (fun _ : Unit => ()) zeroMatrix () () () rfl) = 0 :=
    congrArg Quiver.Hom.unmop h0
  have h1 := cell_eq_zero_iff.1 h0'
  have h2 := lift_atRegion_mem_ideal (α := fun _ : Unit => (2 : ℤ)) (Ex := PEmpty.{1})
    (regEx := PEmpty.elim) (domEx := PEmpty.elim) (codEx := PEmpty.elim)
    (R := fun lam x y => coreRel ℚ (fun _ : Unit => (2 : ℤ)) (fun _ _ => 0) lam x y)
    (fun _ _ _ => subset_rfl) (-1) h1
  rw [map_one] at h2
  exact A1_id_ne_zero (cell_eq_zero_iff.2 h2)

/-- For one colour and `Q = 0` over the rational numbers, the arrow `x` of `B₁` is not a
scalar multiple of the identity of `E`: the dot on `E 1_{-1}` is not one in `A₁` for `sl₂`. -/
theorem B1_dot_ne_smul_id (r : ℚ) : B1.dot ℚ zeroMatrix () ≠ r • 𝟙 _ := by
  intro h0
  have h0' : A1.dot ℚ (fun _ : Unit => ()) zeroMatrix () () =
      r • 𝟙 (A1.E ℚ (fun _ : Unit => ()) zeroMatrix () () () rfl) :=
    congrArg Quiver.Hom.unmop h0
  rw [A1.dot, Presented.dot_eq_cell] at h0'
  have h1 := cell_eq_cell_iff.1 (h0'.trans (cell_smul r (one_mem_cells _ _)).symm)
  have h2 := lift_atRegion_mem_ideal (α := fun _ : Unit => (2 : ℤ)) (Ex := PEmpty.{1})
    (regEx := PEmpty.elim) (domEx := PEmpty.elim) (codEx := PEmpty.elim)
    (R := fun lam x y => coreRel ℚ (fun _ : Unit => (2 : ℤ)) (fun _ _ => 0) lam x y)
    (fun _ _ _ => subset_rfl) (-1) h1
  rw [map_sub, map_smul, map_one, lift_atRegion_gen_dot] at h2
  refine A1_dot_ne_smul_id r ?_
  rw [A1.dot, Presented.dot_eq_cell]
  have h4 : r • 𝟙 (A1.E ℚ (fun _ : Unit => (2 : ℤ)) zeroMatrix () (-1) (-1 + (2 : ℤ)) rfl) =
      cell _ _ (r • 1) (Submodule.smul_mem _ r (one_mem_cells _ _)) := rfl
  rw [h4]
  exact cell_eq_cell_iff.2 h2

/-- For one colour and `Q = 0` over the rational numbers, the coevaluation `η` and the
evaluation `ε` of `B₁` are not zero: they satisfy the relations of the duality, and the
identity of `E` is not zero. -/
theorem B1_unit_ne_zero_and_counit_ne_zero :
    B1.unit ℚ zeroMatrix () ≠ 0 ∧ B1.counit ℚ zeroMatrix () ≠ 0 := by
  have hz := (B1_zigzag ℚ zeroMatrix ()).1
  have hne : (ρ_ (B1.E ℚ zeroMatrix ())).hom ≫ (λ_ _).inv ≠ 0 := by
    intro h
    have h1 := congrArg (fun f => (ρ_ _).inv ≫ f ≫ (λ_ _).hom) h
    simp at h1
    exact B1_id_ne_zero h1
  constructor
  · intro h
    apply hne
    rw [← hz, h, MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp]
  · intro h
    apply hne
    rw [← hz, h, MonoidalPreadditive.zero_whiskerRight, Limits.comp_zero, Limits.comp_zero]

/-- For one colour and `Q = 0` over the rational numbers, the evaluation `ε : E ⊗ F → 1` of
`B₁` has no right inverse, since its lift `ε : E F 1_1 → 1_1` to `A₁` for `sl₂` has none. So
`B₁` is not the category in which `1` is made a direct summand of `E F` along `ε`, as it is in
the 2-Kac–Moody algebra of `sl₂` at the weight `1`. -/
theorem B1_not_exists_comp_counit_eq_id :
    ¬ ∃ θ : 𝟙_ (B1 ℚ zeroMatrix) ⟶ B1.E ℚ zeroMatrix () ⊗ B1.F ℚ zeroMatrix (),
      θ ≫ B1.counit ℚ zeroMatrix () = 𝟙 _ := by
  rintro ⟨θ, hθ⟩
  have hθ' : ∃ θ' : 𝟙 (A1.obj ℚ (fun _ : Unit => ()) zeroMatrix ()) ⟶
      A1.F ℚ (fun _ : Unit => ()) zeroMatrix () () () rfl ≫
        A1.E ℚ (fun _ : Unit => ()) zeroMatrix () () () rfl,
      θ' ≫ A1.counit ℚ (fun _ : Unit => ()) zeroMatrix () () = 𝟙 _ :=
    ⟨θ.unmop, congrArg Quiver.Hom.unmop hθ⟩
  obtain ⟨θ', h0⟩ := hθ'
  obtain ⟨m, hm, rfl⟩ := exists_cell θ'
  have hc : A1.counit ℚ (fun _ : Unit => ()) zeroMatrix () () =
      cell (A1.F ℚ (fun _ : Unit => ()) zeroMatrix () () () rfl ≫
          A1.E ℚ (fun _ : Unit => ()) zeroMatrix () () () rfl)
        (𝟙 _) (gen ℚ (fun _ : Unit => ()) () [] (Gen.counit ()) [])
        (id (gen_counit_mem_cells () [] () [])) :=
    Presented.cellOf_eq_cell _
  rw [hc] at h0
  have h1 := cell_eq_cell_iff.1 h0
  have h2 := lift_atRegion_mem_ideal (α := fun _ : Unit => (2 : ℤ)) (Ex := PEmpty.{1})
    (regEx := PEmpty.elim) (domEx := PEmpty.elim) (codEx := PEmpty.elim)
    (R := fun lam x y => coreRel ℚ (fun _ : Unit => (2 : ℤ)) (fun _ _ => 0) lam x y)
    (fun _ _ _ => subset_rfl) (-1 + 2) h1
  rw [map_sub, map_mul, map_one, lift_atRegion_gen_counit] at h2
  have hc' : ∀ lam : ℤ, A1.counit ℚ (fun _ : Unit => (2 : ℤ)) zeroMatrix () lam =
      cell (A1.F ℚ (fun _ : Unit => (2 : ℤ)) zeroMatrix () lam (lam - 2) rfl ≫
          A1.E ℚ (fun _ : Unit => (2 : ℤ)) zeroMatrix () (lam - 2) lam (sub_add_cancel lam 2))
        (𝟙 _) (gen ℚ (fun _ : Unit => (2 : ℤ)) lam [] (Gen.counit ()) [])
        (id (gen_counit_mem_cells (α := fun _ : Unit => (2 : ℤ)) lam [] () [])) :=
    fun lam => Presented.cellOf_eq_cell _
  refine A1_not_exists_comp_counit_eq_id ⟨cell _ _ _
    (lift_atRegion_mem_cells (α₀ := fun _ : Unit => ()) (α := fun _ : Unit => (2 : ℤ))
    (Ex := PEmpty.{1}) (regEx := PEmpty.elim) (domEx := PEmpty.elim) (codEx := PEmpty.elim)
    (-1 + 2) hm), ?_⟩
  rw [hc' (-1 + 2)]
  exact cell_eq_cell_iff.2 h2

end RankOne

end Sanity

end KacMoody
