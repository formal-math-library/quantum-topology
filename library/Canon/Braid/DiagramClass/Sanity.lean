import Canon.Braid.DiagramClass
import Canon.Lemmas.Braid.DiagramClass

/-!
# Tests for the canonical map from chord diagrams to the graded pieces

The values of the canonical map on the empty diagram, on a chord and on a product of two
chords, its value on the chord diagram of a singular pure braid, which determines it, its
multiplicativity, its inverse through the Magnus expansion, its bijectivity, and the sign and
the order of the chords, which it tells apart.
-/

namespace Braid.diagramClass.Sanity

open ChordDiagram MonoidAlgebra GroupAlgebra SingularBraidMonoid

variable {R : Type*} [CommRing R] {m n : ℕ}

/-! ### Values -/

/-- Value: the empty diagram goes to the class of `1`. -/
theorem one_eq :
    diagramClass R m 0 ⟨1, SetLike.GradedOne.one_mem⟩ =
      Submodule.Quotient.mk ⟨1, one_mem_pow_zero⟩ :=
  diagramClass_ofWord [] rfl

/-- Value: the chord joining the strands `i` and `j` goes to the class of `A i j - 1`. -/
theorem chord_eq (i j : Fin m) (h : i ≠ j) :
    diagramClass R m 1
        ⟨HorizontalAlgebra.chord R i j h, HorizontalAlgebra.chord_mem_gradedPart_one i j h⟩ =
      Submodule.Quotient.mk
        ⟨single (⟨PureBraidGroup.A i j, PureBraidGroup.A_mem i j⟩ : ↥(PureBraidGroup m))
          (1 : R) - 1, single_sub_one_mem_pow_one _⟩ :=
  (diagramClass_eq_mk_iff _ _).2 (canonical_chord i j h)

/-- Value: the diagram with the chord joining `i` and `j` on top of the chord joining `k` and
`l` goes to the class of the product `(A i j - 1) * (A k l - 1)`, in this order. -/
theorem chord_mul_chord_eq (i j k l : Fin m) (hij : i ≠ j) (hkl : k ≠ l) :
    diagramClass R m 2
        ⟨HorizontalAlgebra.chord R i j hij * HorizontalAlgebra.chord R k l hkl,
          chord_mul_chord_mem i j k l hij hkl⟩ =
      Submodule.Quotient.mk
        ⟨(single (⟨PureBraidGroup.A i j, PureBraidGroup.A_mem i j⟩ : ↥(PureBraidGroup m))
            (1 : R) - 1) *
          (single (⟨PureBraidGroup.A k l, PureBraidGroup.A_mem k l⟩ : ↥(PureBraidGroup m))
            (1 : R) - 1), single_sub_one_mul_mem_pow_two _ _⟩ :=
  diagramClass_chord_mul_chord i j k l hij hkl

/-- The canonical map sends the chord diagram of a singular pure braid with `n` double points
to the class of that singular braid: the class of the element of the group algebra of the pure
braid group that its desingularization determines. -/
theorem chordDiagram_eq (s : SingularBraidMonoid m) (hs : SingularBraidMonoid.toPerm m s = 1)
    (hd : s.doublePoints = n) (D : ↥(HorizontalAlgebra.gradedPart R m n))
    (x : ↥((augmentationIdealB R ↥(PureBraidGroup m) ^ n).restrictScalars R))
    (hD : (D : HorizontalAlgebra R m) = chordDiagram R m s)
    (hx : MonoidAlgebra.mapDomain Subtype.val x.val = desingularize R m s) :
    diagramClass R m n D = Submodule.Quotient.mk x :=
  diagramClass_chordDiagram hs hd D x hD hx

/-- The values on the chord diagrams of singular pure braids determine the canonical map: a
linear map that sends the chord diagram of each singular pure braid with `n` double points to
the class of that singular braid is the canonical map. -/
theorem eq_of_forall_chordDiagram
    (c : ↥(HorizontalAlgebra.gradedPart R m n) →ₗ[R]
      ↥((augmentationIdealB R ↥(PureBraidGroup m) ^ n).restrictScalars R) ⧸
        ((augmentationIdealB R ↥(PureBraidGroup m) ^ (n + 1)).restrictScalars R).submoduleOf
          ((augmentationIdealB R ↥(PureBraidGroup m) ^ n).restrictScalars R))
    (hc : ∀ s : SingularBraidMonoid m, SingularBraidMonoid.toPerm m s = 1 →
      s.doublePoints = n → ∀ (D : ↥(HorizontalAlgebra.gradedPart R m n))
        (x : ↥((augmentationIdealB R ↥(PureBraidGroup m) ^ n).restrictScalars R)),
        (D : HorizontalAlgebra R m) = chordDiagram R m s →
        MonoidAlgebra.mapDomain Subtype.val x.val = desingularize R m s →
        c D = Submodule.Quotient.mk x) :
    c = diagramClass R m n :=
  eq_diagramClass_of_forall_chordDiagram c hc

/-! ### Properties -/

/-- The canonical map is multiplicative: stacking the diagram `D₁` on top of `D₂` multiplies
the classes, in the same order. -/
theorem mul_eq {a b : ℕ} (D₁ : ↥(HorizontalAlgebra.gradedPart R m a))
    (D₂ : ↥(HorizontalAlgebra.gradedPart R m b))
    (x₁ : ↥((augmentationIdealB R ↥(PureBraidGroup m) ^ a).restrictScalars R))
    (x₂ : ↥((augmentationIdealB R ↥(PureBraidGroup m) ^ b).restrictScalars R))
    (h₁ : diagramClass R m a D₁ = Submodule.Quotient.mk x₁)
    (h₂ : diagramClass R m b D₂ = Submodule.Quotient.mk x₂) :
    diagramClass R m (a + b)
        ⟨(D₁ : HorizontalAlgebra R m) * D₂, SetLike.mul_mem_graded D₁.2 D₂.2⟩ =
      Submodule.Quotient.mk ⟨(x₁ : MonoidAlgebra R ↥(PureBraidGroup m)) * x₂,
        mul_mem_pow_add x₁ x₂⟩ :=
  diagramClass_mul D₁ D₂ x₁ x₂ h₁ h₂

/-- The term of degree `n` of the Magnus expansion of pure braids is a left inverse of the
canonical map: if the canonical map sends `D` to the class of `x`, then the Magnus expansion of
`x` has the term `D` in degree `n`. -/
theorem component_magnus (D : ↥(HorizontalAlgebra.gradedPart R m n))
    (x : ↥((augmentationIdealB R ↥(PureBraidGroup m) ^ n).restrictScalars R))
    (h : diagramClass R m n D = Submodule.Quotient.mk x) :
    GradedCompletion.component (HorizontalAlgebra.gradedPart R m) n
        (Finsupp.linearCombination R (magnus R m) x.val.coeff) = D :=
  leading_eq_of_diagramClass_eq h

/-- The canonical map identifies the diagrams with `n` chords with `I ^ n / I ^ (n + 1)`: it is
bijective. -/
theorem bijective : Function.Bijective (diagramClass R m n) :=
  ⟨diagramClass_injective, diagramClass_surjective⟩

/-! ### What the canonical map tells apart -/

/-- Non-example: over a nonzero ring the class of a chord is not zero, that is, `A i j - 1` does
not lie in the square of the augmentation ideal. -/
theorem chord_ne_zero [Nontrivial R] (i j : Fin m) (h : i ≠ j) :
    diagramClass R m 1
        ⟨HorizontalAlgebra.chord R i j h, HorizontalAlgebra.chord_mem_gradedPart_one i j h⟩ ≠
      0 :=
  fun h0 => HorizontalAlgebra.ι_ne_zero (k := R) (Chord.mk i j h)
    (congrArg Subtype.val (diagramClass_injective (h0.trans (map_zero _).symm)))

/-- Non-example: over the integers the chord joining the strands `i` and `j` does not go to the
class of the opposite difference `1 - A i j` of the two resolutions of a double point. -/
theorem chord_ne_one_sub (i j : Fin m) (h : i ≠ j)
    (x : ↥((augmentationIdealB ℤ ↥(PureBraidGroup m) ^ 1).restrictScalars ℤ))
    (hx : (x : MonoidAlgebra ℤ ↥(PureBraidGroup m)) =
      1 - single (⟨PureBraidGroup.A i j, PureBraidGroup.A_mem i j⟩ : ↥(PureBraidGroup m)) 1) :
    diagramClass ℤ m 1
        ⟨HorizontalAlgebra.chord ℤ i j h, HorizontalAlgebra.chord_mem_gradedPart_one i j h⟩ ≠
      Submodule.Quotient.mk x := by
  intro hne
  have e : (⟨single (⟨PureBraidGroup.A i j, PureBraidGroup.A_mem i j⟩ : ↥(PureBraidGroup m))
      (1 : ℤ) - 1, single_sub_one_mem_pow_one _⟩ :
      ↥((augmentationIdealB ℤ ↥(PureBraidGroup m) ^ 1).restrictScalars ℤ)) = -x :=
    Subtype.ext (by rw [Submodule.coe_neg, hx, neg_sub])
  have h1 : diagramClass ℤ m 1
      ⟨HorizontalAlgebra.chord ℤ i j h, HorizontalAlgebra.chord_mem_gradedPart_one i j h⟩ =
      Submodule.Quotient.mk (-x) := by
    rw [← e]
    exact (diagramClass_eq_mk_iff _ _).2 (canonical_chord i j h)
  have h2 := leading_eq_of_diagramClass_eq hne
  have h3 := leading_eq_of_diagramClass_eq h1
  rw [Submodule.coe_neg, map_neg, h2] at h3
  have h4 := congrArg (HorizontalAlgebra.liftCommute (k := ℤ) (fun _ : Chord m => (1 : ℤ))
    fun _ _ => Commute.all _ _) h3
  simp only [map_neg, HorizontalAlgebra.chord, HorizontalAlgebra.liftCommute_ι] at h4
  exact absurd h4 (by decide)

/-- The order of the chords matters: over a nonzero ring, for three distinct strands `i`, `j`,
`l` the diagrams `u_il u_jl u_ij` and `u_jl u_ij u_il` have different classes. -/
theorem order_matters [Nontrivial R] (i j l : Fin m) (hij : i ≠ j) (hil : i ≠ l)
    (hjl : j ≠ l) :
    diagramClass R m 3
        ⟨HorizontalAlgebra.chord R i l hil * HorizontalAlgebra.chord R j l hjl *
          HorizontalAlgebra.chord R i j hij,
          chord_mul_chord_mul_chord_mem i l j l i j hil hjl hij⟩ ≠
      diagramClass R m 3
        ⟨HorizontalAlgebra.chord R j l hjl * HorizontalAlgebra.chord R i j hij *
          HorizontalAlgebra.chord R i l hil,
          chord_mul_chord_mul_chord_mem j l i j i l hjl hij hil⟩ :=
  fun h => HorizontalAlgebra.chord_mul_chord_mul_chord_ne i j l hij hil hjl
    (congrArg Subtype.val (diagramClass_injective h))

end Braid.diagramClass.Sanity
