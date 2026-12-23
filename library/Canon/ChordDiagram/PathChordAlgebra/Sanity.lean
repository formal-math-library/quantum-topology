/-
Tests for the graded algebra of the horizontal chord diagrams whose chords end on the last
strand.
-/
import Canon.ChordDiagram.PathChordAlgebra
import Canon.Lemmas.ChordDiagram.PathDiagrams

/-!
# Tests for the graded algebra `A'(F_m)`

* Deformations: two neighbouring chords without a common strand may be exchanged; on three
  strands no two chords are of this kind, and different words give different diagrams.
* The diagrams: the diagram with one chord joining a strand to the last strand is one of the
  diagrams of `A'(F_m)`, the chord joining the first two of three strands is not; the diagrams of
  `A'(F_m)` are the words in the `m` diagrams with one chord.
* The algebra is free on these `m` generators, which have degree one; it maps injectively to the
  algebra of horizontal chord diagrams on `m + 1` strands, which has the four-term relations.
* The grading: the class of a diagram with `d` chords has degree `d`, the part of degree `d` is
  spanned by these classes, the unit has degree zero, degrees add under stacking and the algebra
  is the direct sum of the parts; the decomposition sends the class of a diagram to itself, in
  its degree, and the parts carry no other structure of graded algebra.
* What fails: the unit is not of degree one, the sum of the unit and a generator is in no part,
  and the two generators of `A'(F_2)` do not commute. For `m = 0` the algebra is `k`.
-/

namespace ChordDiagram.PathChordAlgebraSanity

open ChordDiagram PathChordAlgebra

/-- Property. A deformation through horizontal diagrams: two neighbouring chords that have no
strand in common may be exchanged. -/
theorem mk_exchange {n : ℕ} (c d : Chord n) (h : ∀ i, i ∈ c.1 → i ∉ d.1) :
    PathChordAlgebra.Diagram.mk (FreeMonoid.of c * FreeMonoid.of d) =
      PathChordAlgebra.Diagram.mk (FreeMonoid.of d * FreeMonoid.of c) :=
  Diagram.mk_exchange h

/-- Property. On three strands any two chords have a strand in common, so that no deformation
changes the order of the chords: different words give different diagrams. -/
theorem mk_injective_three :
    Function.Injective
      (PathChordAlgebra.Diagram.mk : FreeMonoid (Chord 3) → PathChordAlgebra.Diagram 3) := by
  have h : ∀ c d : Chord 3, (∀ i, i ∈ c.1 → i ∉ d.1) →
      FreeMonoid.of c * FreeMonoid.of d = FreeMonoid.of d * FreeMonoid.of c :=
    fun c d h => absurd h (by revert c d; decide)
  have hid : ∀ w : FreeMonoid (Chord 3), FreeMonoid.lift FreeMonoid.of w = w := fun w =>
    DFunLike.congr_fun (FreeMonoid.hom_eq (f := FreeMonoid.lift FreeMonoid.of)
      (g := MonoidHom.id _) fun x => FreeMonoid.lift_eval_of _ x) w
  intro v w hvw
  have h1 := congrArg (Diagram.lift FreeMonoid.of h) hvw
  rwa [Diagram.lift_mk, Diagram.lift_mk, hid, hid] at h1

/-- The diagram with one chord, joining the strand `i` to the last strand. -/
def gen (m : ℕ) (i : Fin m) : PathChordAlgebra.diagrams m :=
  ⟨PathChordAlgebra.Diagram.mk
      (FreeMonoid.of (Chord.mk i.castSucc (Fin.last m) (Fin.castSucc_lt_last i).ne)),
    FreeMonoid.of _, fun c hc => by
      rw [FreeMonoid.toList_of, List.mem_singleton] at hc
      rw [hc]
      exact Sym2.mem_mk_right _ _, rfl⟩

theorem gen_eq (m : ℕ) (i : Fin m) : gen m i = (equivWord m).symm (FreeMonoid.of i) :=
  Subtype.ext (equivWord_symm_of i).symm

/-- Non-example. On three strands the diagram with one chord joining the first two strands is
not one of the diagrams of `A'(F_2)`: its chord has no end on the last strand. -/
theorem mk_chord_zero_one_notMem :
    PathChordAlgebra.Diagram.mk (FreeMonoid.of (Chord.mk (0 : Fin 3) 1 (by decide))) ∉
      PathChordAlgebra.diagrams 2 := by
  rintro ⟨w, hw, h⟩
  have h1 := ofWord_toWord_mk w hw
  have h2 : toWord 2 (Diagram.mk (FreeMonoid.of (Chord.mk (0 : Fin 3) 1 (by decide)))) = 1 := by
    unfold toWord
    rw [Diagram.lift_mk, FreeMonoid.lift_eval_of]
    unfold letter
    rw [dif_neg (by decide)]
  rw [← h, h2, map_one] at h1
  have h3 := congrArg Diagram.numChords h1
  rw [Submonoid.coe_one, map_one, Diagram.numChords_mk, FreeMonoid.toList_of] at h3
  exact absurd h3 (by decide)

/-- Property. The diagrams of `A'(F_m)` are the words in the `m` diagrams with one chord: the
monoid of these diagrams under stacking is free on them. -/
theorem exists_mulEquiv_freeMonoid (m : ℕ) :
    ∃ e : PathChordAlgebra.diagrams m ≃* FreeMonoid (Fin m),
      ∀ i : Fin m, e (gen m i) = FreeMonoid.of i :=
  ⟨equivWord m, fun i => by rw [gen_eq, MulEquiv.apply_symm_apply]⟩

section General

variable (k : Type*) [CommRing k] (m : ℕ)

/-- Property. The algebra is free on the `m` diagrams with one chord: it is isomorphic to the
free algebra on `m` variables, the diagram with one chord joining the strand `i` to the last
strand going to the `i`-th variable. -/
theorem exists_algEquiv_freeAlgebra :
    ∃ e : (PathChordAlgebra k m).carrier ≃ₐ[k] FreeAlgebra k (Fin m),
      ∀ i : Fin m, e (MonoidAlgebra.of k _ (gen m i)) = FreeAlgebra.ι k i :=
  ⟨equivFreeAlgebra k m, fun i => by
    rw [gen_eq, ← equivFreeAlgebra_symm_ι, AlgEquiv.apply_symm_apply]⟩

/-- Property. The generators have degree one. -/
theorem of_gen_mem_one (i : Fin m) :
    MonoidAlgebra.of k _ (gen m i) ∈ (PathChordAlgebra k m).grading 1 := by
  have h := of_mem_degreePart k (gen m i)
  rwa [show degree (gen m i) = 1 from degree_mk (gen m i).2] at h

/-- Property. The degree of a diagram is its number of chords: the class of the diagram given by
a word `w` of chords that end on the last strand is in the part of degree the length of `w`. -/
theorem of_mk_mem (w : FreeMonoid (Chord (m + 1)))
    (hw : PathChordAlgebra.Diagram.mk w ∈ PathChordAlgebra.diagrams m) :
    MonoidAlgebra.of k _ (⟨PathChordAlgebra.Diagram.mk w, hw⟩ : PathChordAlgebra.diagrams m) ∈
      (PathChordAlgebra k m).grading (FreeMonoid.toList w).length := by
  have h := of_mem_degreePart k (⟨Diagram.mk w, hw⟩ : diagrams m)
  rwa [degree_mk hw] at h

/-- Property. The part of degree `d` is spanned by the classes of the diagrams with `d`
chords. -/
theorem eq_span (d : ℕ) :
    (PathChordAlgebra k m).grading d = Submodule.span k {x | ∃ (w : FreeMonoid (Chord (m + 1)))
      (hw : PathChordAlgebra.Diagram.mk w ∈ PathChordAlgebra.diagrams m),
      (FreeMonoid.toList w).length = d ∧ x = MonoidAlgebra.of k _
        (⟨PathChordAlgebra.Diagram.mk w, hw⟩ : PathChordAlgebra.diagrams m)} := by
  change degreePart k m d = _
  rw [degreePart_eq_span]
  congr 1
  ext x
  constructor
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨w, hlen, hDw⟩ := (exists_word_iff D d).2 hD
    exact ⟨w, hDw ▸ D.2, hlen, congrArg _ (Subtype.ext hDw)⟩
  · rintro ⟨w, hw, hlen, rfl⟩
    exact ⟨⟨Diagram.mk w, hw⟩, (degree_mk hw).trans hlen, rfl⟩

/-- Property. The unit has degree zero and the degrees add under the stacking of diagrams. -/
theorem one_mem_and_mul_mem :
    (1 : (PathChordAlgebra k m).carrier) ∈ (PathChordAlgebra k m).grading 0 ∧
      ∀ (d e : ℕ) (x y : (PathChordAlgebra k m).carrier),
        x ∈ (PathChordAlgebra k m).grading d → y ∈ (PathChordAlgebra k m).grading e →
          x * y ∈ (PathChordAlgebra k m).grading (d + e) :=
  ⟨SetLike.GradedOne.one_mem, fun _ _ _ _ hx hy => SetLike.GradedMul.mul_mem hx hy⟩

/-- Property. The algebra is the direct sum of its parts: these form a grading. -/
theorem isInternal : DirectSum.IsInternal (PathChordAlgebra k m).grading :=
  DirectSum.Decomposition.isInternal _

/-- Value. The decomposition of the graded algebra sends the class of a diagram to the same
class, in the degree given by its number of chords. -/
theorem decompose_of_mk (w : FreeMonoid (Chord (m + 1)))
    (hw : PathChordAlgebra.Diagram.mk w ∈ PathChordAlgebra.diagrams m) :
    DirectSum.decompose (PathChordAlgebra k m).grading (MonoidAlgebra.of k _
        (⟨PathChordAlgebra.Diagram.mk w, hw⟩ : PathChordAlgebra.diagrams m)) =
      DirectSum.of (fun d => (PathChordAlgebra k m).grading d) (FreeMonoid.toList w).length
        ⟨MonoidAlgebra.of k _ ⟨PathChordAlgebra.Diagram.mk w, hw⟩, of_mk_mem k m w hw⟩ :=
  DirectSum.decompose_of_mem _ (of_mk_mem k m w hw)

/-- Property. The parts by number of chords carry one structure of graded algebra only: the
decomposition of an element into its homogeneous components is determined by the parts. -/
theorem eq_of_gradedAlgebra (G : GradedAlgebra (PathChordAlgebra k m).grading) :
    G = (PathChordAlgebra k m).gradedAlgebra := by
  have h : G.toDecomposition = (PathChordAlgebra k m).gradedAlgebra.toDecomposition :=
    Subsingleton.elim _ _
  generalize (PathChordAlgebra k m).gradedAlgebra = H at h
  cases G
  cases H
  congr

/-- Property. The algebra `A'(F_m)` maps injectively to the algebra of horizontal chord diagrams
on `m + 1` strands, in which the four-term relations hold: the class of a diagram goes to the
class of the same diagram. -/
theorem exists_algHom_horizontalAlgebra_injective :
    ∃ f : (PathChordAlgebra k m).carrier →ₐ[k] HorizontalAlgebra k (m + 1),
      Function.Injective f ∧ ∀ (w : FreeMonoid (Chord (m + 1)))
        (hw : PathChordAlgebra.Diagram.mk w ∈ PathChordAlgebra.diagrams m),
        f (MonoidAlgebra.of k _ ⟨PathChordAlgebra.Diagram.mk w, hw⟩) =
          HorizontalAlgebra.ofWord k (FreeMonoid.toList w) :=
  ⟨toHorizontal k m, toHorizontal_injective k m, fun _ hw => toHorizontal_of_mk k hw⟩

variable [Nontrivial k]

/-- Non-example. The unit is not of degree one. -/
theorem one_notMem_one :
    (1 : (PathChordAlgebra k m).carrier) ∉ (PathChordAlgebra k m).grading 1 := by
  intro h
  change _ ∈ degreePart k m 1 at h
  rw [degreePart_eq_supported, MonoidAlgebra.mem_supported'] at h
  have h1 := h 1 (by
    show ¬ degree (1 : diagrams m) = 1
    rw [degree_one]
    decide)
  rw [MonoidAlgebra.coeff_one_one] at h1
  exact one_ne_zero h1

/-- Non-example. The sum of the unit and a generator is in no part: it is not homogeneous. -/
theorem one_add_of_gen_notMem (i : Fin m) (d : ℕ) :
    1 + MonoidAlgebra.of k _ (gen m i) ∉ (PathChordAlgebra k m).grading d := by
  intro h
  change _ ∈ degreePart k m d at h
  rw [degreePart_eq_supported, MonoidAlgebra.mem_supported'] at h
  have hne : gen m i ≠ 1 := by
    intro e
    have h1 := congrArg degree e
    rw [show degree (gen m i) = 1 from degree_mk (gen m i).2, degree_one] at h1
    exact one_ne_zero h1
  have h0 : degree (1 : diagrams m) = d := by
    by_contra hd
    have h1 := h 1 hd
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_one_one,
      MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne' hne,
      add_zero] at h1
    exact one_ne_zero h1
  have h1 : degree (gen m i) = d := by
    by_contra hd
    have h1 := h (gen m i) hd
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.one_def,
      MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne, MonoidAlgebra.of_apply,
      MonoidAlgebra.coeff_single, Finsupp.single_eq_same, zero_add] at h1
    exact one_ne_zero h1
  rw [degree_one] at h0
  rw [show degree (gen m i) = 1 from degree_mk (gen m i).2, ← h0] at h1
  exact one_ne_zero h1

/-- Non-example. The two generators of `A'(F_2)` do not commute: the algebra is free, not a
polynomial ring. -/
theorem of_gen_mul_of_gen_ne :
    MonoidAlgebra.of k (PathChordAlgebra.diagrams 2) (gen 2 0) * MonoidAlgebra.of k _ (gen 2 1) ≠
      MonoidAlgebra.of k _ (gen 2 1) * MonoidAlgebra.of k _ (gen 2 0) := by
  intro h
  rw [← map_mul, ← map_mul] at h
  have h1 := congrArg (equivWord 2) (MonoidAlgebra.of_injective h)
  rw [map_mul, map_mul, gen_eq, gen_eq, MulEquiv.apply_symm_apply,
    MulEquiv.apply_symm_apply] at h1
  have h2 := congrArg FreeMonoid.toList h1
  rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul, FreeMonoid.toList_of,
    FreeMonoid.toList_of] at h2
  exact absurd h2 (by decide)

end General

/-- Value. For `m = 0` there is one strand and the only diagram is the empty one: every element
of `A'(F_0)` is a scalar. -/
theorem eq_algebraMap_zero (k : Type*) [CommRing k] (x : (PathChordAlgebra k 0).carrier) :
    ∃ r : k, x = algebraMap k _ r := by
  have hD : ∀ D : diagrams 0, D = 1 := by
    intro D
    apply (equivWord 0).injective
    apply FreeMonoid.toList.injective
    rw [map_one]
    exact List.eq_nil_of_length_eq_zero (by
      cases h : FreeMonoid.toList (equivWord 0 D) with
      | nil => rfl
      | cons a l => exact a.elim0)
  induction x using MonoidAlgebra.induction_on with
  | of D => exact ⟨1, by rw [hD D, map_one, map_one]⟩
  | add x y hx hy =>
    obtain ⟨r, rfl⟩ := hx
    obtain ⟨s, rfl⟩ := hy
    exact ⟨r + s, (map_add _ r s).symm⟩
  | smul r x hx =>
    obtain ⟨s, rfl⟩ := hx
    exact ⟨r * s, by rw [Algebra.smul_def, ← map_mul]⟩

end ChordDiagram.PathChordAlgebraSanity
