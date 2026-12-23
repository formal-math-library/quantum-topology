import Canon.Braid.DiagramClass
import Canon.ChordDiagram.OfSingularBraid

/-!
# The canonical map from chord diagrams to the graded pieces: lemmas

The canonical map `Braid.diagramClass` is the degree-`n` part of the canonical algebra map
`Braid.canonical` to the associated graded ring (`Braid.diagramClass_eq_mk_iff`). Hence it
sends the diagram of a word to the class of the resolution of the word, the chord diagram of
a singular pure braid to the class of that braid, and the term of degree `n` of the Magnus
expansion is a left inverse of it.
-/

namespace Braid

open ChordDiagram MonoidAlgebra GroupAlgebra SingularBraidMonoid

variable {R : Type*} [CommRing R] {m n : ℕ}

/-- The canonical map sends the diagram of a formal combination of words to its class. -/
theorem diagramClass_wordDiagram (f : {w : List (Chord m) // w.length = n} →₀ R) :
    diagramClass R m n (wordDiagram R m n f) = wordClass R m n f := by
  rw [diagramClass, LinearMap.comp_apply, LinearEquiv.coe_coe]
  have h : ((wordDiagram R m n).quotKerEquivOfSurjective (wordDiagram_surjective R m n)).symm
      (wordDiagram R m n f) = Submodule.Quotient.mk f := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  rw [h, Submodule.liftQ_apply]

/-- An element of the `n`-th power of the augmentation ideal, in either of its two forms. -/
theorem mem_augPow_of_mem_pow
    (x : ↥((augmentationIdealB R ↥(PureBraidGroup m) ^ n).restrictScalars R)) :
    (x : MonoidAlgebra R ↥(PureBraidGroup m)) ∈ augPow R ↥(PureBraidGroup m) n := by
  rw [← augmentationIdeal_pow_restrictScalars]
  exact x.2

/-- The canonical map sends a combination `D` of diagrams with `n` chords to the class of `x`
if and only if the canonical algebra map to the associated graded ring sends `D` to the class
of `x` in degree `n`. -/
theorem diagramClass_eq_mk_iff (D : ↥(HorizontalAlgebra.gradedPart R m n))
    (x : ↥((augmentationIdealB R ↥(PureBraidGroup m) ^ n).restrictScalars R)) :
    diagramClass R m n D = Submodule.Quotient.mk x ↔
      canonical R m (D : HorizontalAlgebra R m) =
        cls R ↥(PureBraidGroup m) n ⟨x, mem_augPow_of_mem_pow x⟩ := by
  obtain ⟨f, rfl⟩ := wordDiagram_surjective R m n D
  rw [diagramClass_wordDiagram, canonical_wordDiagram, cls_eq_cls_iff, wordClass,
    LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  change (_ - x : ↥((augmentationIdealB R ↥(PureBraidGroup m) ^ n).restrictScalars R)).1 ∈
    (augmentationIdealB R ↥(PureBraidGroup m) ^ (n + 1)).restrictScalars R ↔ _
  rw [augmentationIdeal_pow_restrictScalars, Submodule.coe_sub,
    coe_linearCombination_wordResolution]

/-- The canonical map sends the diagram of a word of `n` chords to the class of the product of
the elements `A s t - 1` attached to its chords. -/
theorem diagramClass_ofWord (w : List (Chord m)) (hw : w.length = n) :
    diagramClass R m n ⟨HorizontalAlgebra.ofWord R w, Submodule.subset_span ⟨w, hw, rfl⟩⟩ =
      Submodule.Quotient.mk ⟨wordResolution R w, wordResolution_mem_pow R m n w hw⟩ := by
  rw [diagramClass_eq_mk_iff]
  subst hw
  exact canonical_ofWord w

/-- The canonical map sends the chord diagram of a singular braid with trivial permutation and
`n` double points to the class of the element of the group algebra of the pure braid group
that the desingularization of the singular braid determines. -/
theorem diagramClass_chordDiagram {s : SingularBraidMonoid m}
    (hs : SingularBraidMonoid.toPerm m s = 1) (hd : s.doublePoints = n)
    (D : ↥(HorizontalAlgebra.gradedPart R m n))
    (x : ↥((augmentationIdealB R ↥(PureBraidGroup m) ^ n).restrictScalars R))
    (hD : (D : HorizontalAlgebra R m) = chordDiagram R m s)
    (hx : MonoidAlgebra.mapDomain Subtype.val x.val = desingularize R m s) :
    diagramClass R m n D = Submodule.Quotient.mk x := by
  rw [diagramClass_eq_mk_iff, hD]
  obtain ⟨y, hy, e1, e2⟩ := exists_desingularize_eq_mul (k := R) s n hd
  rw [← e2, cls_eq_cls_iff]
  have hρ : resolve m 1 s ∈ PureBraidGroup m := PureBraidGroup.mem_iff.2 hs
  have hinj : Function.Injective (subgroupIncl R (PureBraidGroup m)) :=
    MonoidAlgebra.mapDomain_injective Subtype.val_injective
  have hxy : x.val = y * single (⟨resolve m 1 s, hρ⟩ : ↥(PureBraidGroup m)) 1 := by
    apply hinj
    rw [map_mul, subgroupIncl_single]
    exact hx.trans e1
  change y - x.val ∈ augPow R ↥(PureBraidGroup m) (n + 1)
  have h1 : y - x.val =
      -(y * (single (⟨resolve m 1 s, hρ⟩ : ↥(PureBraidGroup m)) (1 : R) - 1)) := by
    rw [hxy, mul_sub, mul_one, neg_sub]
  rw [h1]
  exact neg_mem (mul_mem_augPow_add hy
    ((augPow_one R ↥(PureBraidGroup m)).symm ▸ single_sub_one_mem _))

/-- The term of degree `n` of the Magnus expansion is a left inverse of the canonical map: if
the canonical map sends `D` to the class of `x`, then the term of degree `n` of the Magnus
expansion of `x` is `D`. -/
theorem leading_eq_of_diagramClass_eq {D : ↥(HorizontalAlgebra.gradedPart R m n)}
    {x : ↥((augmentationIdealB R ↥(PureBraidGroup m) ^ n).restrictScalars R)}
    (h : diagramClass R m n D = Submodule.Quotient.mk x) :
    leading R m n (x : MonoidAlgebra R ↥(PureBraidGroup m)) = D := by
  rw [diagramClass_eq_mk_iff] at h
  have h1 := grLeading_canonical (k := R) D.2
  rwa [h, grLeading_cls] at h1

/-- A product of three chords is a diagram with three chords. -/
theorem chord_mul_chord_mul_chord_mem (a b c d e f : Fin m) (hab : a ≠ b) (hcd : c ≠ d)
    (hef : e ≠ f) :
    HorizontalAlgebra.chord R a b hab * HorizontalAlgebra.chord R c d hcd *
        HorizontalAlgebra.chord R e f hef ∈ HorizontalAlgebra.gradedPart R m 3 :=
  SetLike.mul_mem_graded (i := 1 + 1) (j := 1)
    (SetLike.mul_mem_graded (i := 1) (j := 1) (HorizontalAlgebra.chord_mem_gradedPart_one a b hab)
      (HorizontalAlgebra.chord_mem_gradedPart_one c d hcd))
    (HorizontalAlgebra.chord_mem_gradedPart_one e f hef)

/-- The element `1` of the group algebra lies in the zeroth power of the augmentation ideal. -/
theorem one_mem_pow_zero :
    (1 : MonoidAlgebra R ↥(PureBraidGroup m)) ∈
      (augmentationIdealB R ↥(PureBraidGroup m) ^ 0).restrictScalars R := by
  rw [augmentationIdeal_pow_restrictScalars]
  exact Submodule.mem_top

/-- For an element `g` of the pure braid group, `g - 1` lies in the first power of the
augmentation ideal. -/
theorem single_sub_one_mem_pow_one (g : ↥(PureBraidGroup m)) :
    single g (1 : R) - 1 ∈ (augmentationIdealB R ↥(PureBraidGroup m) ^ 1).restrictScalars R := by
  rw [augmentationIdeal_pow_restrictScalars, augPow_one]
  exact single_sub_one_mem g

/-- The product of an element of the `a`-th power and an element of the `b`-th power of the
augmentation ideal lies in the `(a + b)`-th power. -/
theorem mul_mem_pow_add {a b : ℕ}
    (x : ↥((augmentationIdealB R ↥(PureBraidGroup m) ^ a).restrictScalars R))
    (y : ↥((augmentationIdealB R ↥(PureBraidGroup m) ^ b).restrictScalars R)) :
    (x : MonoidAlgebra R ↥(PureBraidGroup m)) * y ∈
      (augmentationIdealB R ↥(PureBraidGroup m) ^ (a + b)).restrictScalars R := by
  rw [augmentationIdeal_pow_restrictScalars]
  exact mul_mem_augPow_add (mem_augPow_of_mem_pow x) (mem_augPow_of_mem_pow y)

/-- The canonical map is multiplicative: if it sends `D₁` to the class of `x₁` and `D₂` to the
class of `x₂`, then it sends the product `D₁ * D₂`, in which `D₁` is on top, to the class of
`x₁ * x₂`. -/
theorem diagramClass_mul {a b : ℕ} (D₁ : ↥(HorizontalAlgebra.gradedPart R m a))
    (D₂ : ↥(HorizontalAlgebra.gradedPart R m b))
    (x₁ : ↥((augmentationIdealB R ↥(PureBraidGroup m) ^ a).restrictScalars R))
    (x₂ : ↥((augmentationIdealB R ↥(PureBraidGroup m) ^ b).restrictScalars R))
    (h₁ : diagramClass R m a D₁ = Submodule.Quotient.mk x₁)
    (h₂ : diagramClass R m b D₂ = Submodule.Quotient.mk x₂) :
    diagramClass R m (a + b)
        ⟨(D₁ : HorizontalAlgebra R m) * D₂, SetLike.mul_mem_graded D₁.2 D₂.2⟩ =
      Submodule.Quotient.mk ⟨(x₁ : MonoidAlgebra R ↥(PureBraidGroup m)) * x₂,
        mul_mem_pow_add x₁ x₂⟩ := by
  rw [diagramClass_eq_mk_iff] at h₁ h₂ ⊢
  rw [map_mul, h₁, h₂, cls_mul_cls]

/-- A product of two chords is a diagram with two chords. -/
theorem chord_mul_chord_mem (a b c d : Fin m) (hab : a ≠ b) (hcd : c ≠ d) :
    HorizontalAlgebra.chord R a b hab * HorizontalAlgebra.chord R c d hcd ∈
      HorizontalAlgebra.gradedPart R m 2 :=
  SetLike.mul_mem_graded (i := 1) (j := 1) (HorizontalAlgebra.chord_mem_gradedPart_one a b hab)
    (HorizontalAlgebra.chord_mem_gradedPart_one c d hcd)

/-- For elements `g`, `h` of the pure braid group, `(g - 1) * (h - 1)` lies in the square of
the augmentation ideal. -/
theorem single_sub_one_mul_mem_pow_two (g h : ↥(PureBraidGroup m)) :
    (single g (1 : R) - 1) * (single h (1 : R) - 1) ∈
      (augmentationIdealB R ↥(PureBraidGroup m) ^ 2).restrictScalars R := by
  rw [augmentationIdeal_pow_restrictScalars]
  exact mul_mem_augPow_succ (single_sub_one_mem g)
    ((augPow_one R ↥(PureBraidGroup m)).symm ▸ single_sub_one_mem h)

/-- The canonical map sends the diagram with the chord joining `i` and `j` on top of the chord
joining `k` and `l` to the class of `(A i j - 1) * (A k l - 1)`. -/
theorem diagramClass_chord_mul_chord (i j k l : Fin m) (hij : i ≠ j) (hkl : k ≠ l) :
    diagramClass R m 2
        ⟨HorizontalAlgebra.chord R i j hij * HorizontalAlgebra.chord R k l hkl,
          chord_mul_chord_mem i j k l hij hkl⟩ =
      Submodule.Quotient.mk
        ⟨(single (⟨PureBraidGroup.A i j, PureBraidGroup.A_mem i j⟩ : ↥(PureBraidGroup m))
            (1 : R) - 1) *
          (single (⟨PureBraidGroup.A k l, PureBraidGroup.A_mem k l⟩ : ↥(PureBraidGroup m))
            (1 : R) - 1), single_sub_one_mul_mem_pow_two _ _⟩ := by
  rw [diagramClass_eq_mk_iff, map_mul, canonical_chord, canonical_chord, tau, tau, gen_mul_gen]

/-- The canonical map is injective. -/
theorem diagramClass_injective : Function.Injective (diagramClass R m n) := by
  intro D D' h
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (diagramClass R m n D)
  have h1 := leading_eq_of_diagramClass_eq hx.symm
  have h2 := leading_eq_of_diagramClass_eq (h ▸ hx.symm)
  exact Subtype.ext (h1.symm.trans h2)

/-- The canonical map is surjective. -/
theorem diagramClass_surjective : Function.Surjective (diagramClass R m n) := by
  intro q
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have h : cls R ↥(PureBraidGroup m) n ⟨x, mem_augPow_of_mem_pow x⟩ ∈
      Submodule.map (canonical R m).toLinearMap (HorizontalAlgebra.gradedPart R m n) := by
    rw [map_canonical_gradedPart]
    exact ⟨_, rfl⟩
  obtain ⟨D, hD, e⟩ := h
  exact ⟨⟨D, hD⟩, (diagramClass_eq_mk_iff _ _).2 e⟩

/-!
### Every diagram is the chord diagram of a singular pure braid

For every word of chords there is a singular braid with trivial permutation that has one double
point for each chord of the word and whose chord diagram is the diagram of the word. Hence the
canonical map is the only linear map that sends the chord diagram of each singular pure braid
with `n` double points to the class of that braid.
-/

section Words

open BraidGroup

/-- Two distinct strands are the images of the first two strands under the permutation of some
braid. -/
theorem exists_toPerm_eq_two {i j : Fin m} (hij : i ≠ j) (h : 1 < m) :
    ∃ β : BraidGroup m, BraidGroup.toPerm m β ⟨0, by omega⟩ = i ∧
      BraidGroup.toPerm m β ⟨1, h⟩ = j := by
  have hf : Function.Injective ![(⟨0, by omega⟩ : Fin m), ⟨1, h⟩] := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [Fin.ext_iff]
  have hg : Function.Injective ![i, j] := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [hij, hij.symm]
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair _ _ hf hg
  obtain ⟨β, rfl⟩ := BraidGroup.toPerm_surjective m π
  exact ⟨β, hπ 0, hπ 1⟩

variable (R) in
/-- For every chord there is a singular braid with trivial permutation and one double point
whose chord diagram is that chord: a braid that brings the two strands of the chord to the
first two positions, a double point between them followed by a crossing, and the inverse
braid. -/
theorem exists_singular_chordDiagram_eq_ι (c : Chord m) :
    ∃ s : SingularBraidMonoid m, SingularBraidMonoid.toPerm m s = 1 ∧ s.doublePoints = 1 ∧
      chordDiagram R m s = HorizontalAlgebra.ι R c := by
  obtain ⟨i, j, hij, rfl⟩ := Chord.exists_eq_mk c
  have h1 : 1 < m := by
    by_contra hn
    have : Subsingleton (Fin m) := Fin.subsingleton_iff_le_one.2 (by omega)
    exact hij (Subsingleton.elim i j)
  obtain ⟨β, hi, hj⟩ := exists_toPerm_eq_two hij h1
  have h0 : 0 < m - 1 := by omega
  refine ⟨ofBraid m β * τ ⟨0, h0⟩ * ofBraid m (σ ⟨0, h0⟩ * β⁻¹), ?_, ?_, ?_⟩
  · rw [map_mul, map_mul, toPerm_ofBraid, toPerm_τ, toPerm_ofBraid, ← map_mul, ← map_mul]
    have e : β * σ ⟨0, h0⟩ * (σ ⟨0, h0⟩ * β⁻¹) = β * σ (⟨0, h0⟩ : Fin (m - 1)) ^ 2 * β⁻¹ := by
      rw [pow_two]
      simp only [mul_assoc]
    rw [e, map_mul, map_mul, toPerm_σ_sq, mul_one, ← map_mul, mul_inv_cancel, map_one]
  · rw [doublePoints_mul, doublePoints_mul, doublePoints_ofBraid, doublePoints_τ,
      doublePoints_ofBraid]
  · rw [chordDiagram_mul_ofBraid, chordDiagram_mul_τ, chordDiagram_ofBraid, one_mul]
    simp only [toPerm_ofBraid, hi, hj]
    rfl

variable (R) in
/-- For every word of chords there is a singular braid with trivial permutation that has one
double point for each chord of the word and whose chord diagram is the diagram of the word. -/
theorem exists_singular_chordDiagram_eq_ofWord (w : List (Chord m)) :
    ∃ s : SingularBraidMonoid m, SingularBraidMonoid.toPerm m s = 1 ∧
      s.doublePoints = w.length ∧ chordDiagram R m s = HorizontalAlgebra.ofWord R w := by
  induction w with
  | nil =>
    exact ⟨1, map_one _, doublePoints_one, by
      rw [chordDiagram_one, HorizontalAlgebra.ofWord_nil]⟩
  | cons c w ih =>
    obtain ⟨s, hs, hd, hD⟩ := ih
    obtain ⟨t, ht, htd, htD⟩ := exists_singular_chordDiagram_eq_ι R c
    refine ⟨t * s, by rw [map_mul, ht, hs, one_mul], ?_, ?_⟩
    · rw [doublePoints_mul, htd, hd, List.length_cons, Nat.add_comm]
    · rw [chordDiagram_mul_of_toPerm_eq_one R ht, htD, hD, HorizontalAlgebra.ofWord_cons]

/-- The canonical map is the only linear map that sends the chord diagram of each singular braid
with trivial permutation and `n` double points to the class of that singular braid. -/
theorem eq_diagramClass_of_forall_chordDiagram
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
    c = diagramClass R m n := by
  refine LinearMap.ext fun D => ?_
  obtain ⟨f, rfl⟩ := wordDiagram_surjective R m n D
  have h : c ∘ₗ wordDiagram R m n = diagramClass R m n ∘ₗ wordDiagram R m n := by
    refine Finsupp.lhom_ext fun w a => ?_
    obtain ⟨s, hs, hd, hD⟩ := exists_singular_chordDiagram_eq_ofWord R w.1
    obtain ⟨y, hy, hys⟩ := exists_subgroupIncl_eq_desingularize R hs
    have hy' : y ∈ (augmentationIdealB R ↥(PureBraidGroup m) ^ n).restrictScalars R := by
      rw [augmentationIdeal_pow_restrictScalars, ← w.2, ← hd]
      exact hy
    have hw : wordDiagram R m n (Finsupp.single w a) =
        a • (⟨HorizontalAlgebra.ofWord R w.1, ofWord_mem_gradedPart_of_length R m n w.1 w.2⟩ :
          ↥(HorizontalAlgebra.gradedPart R m n)) := by
      rw [wordDiagram, Finsupp.linearCombination_single]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hw, map_smul, map_smul,
      hc s hs (hd.trans w.2) _ ⟨y, hy'⟩ hD.symm hys.symm,
      diagramClass_chordDiagram hs (hd.trans w.2) _ ⟨y, hy'⟩ hD.symm hys.symm]
  exact LinearMap.congr_fun h f

end Words

end Braid
