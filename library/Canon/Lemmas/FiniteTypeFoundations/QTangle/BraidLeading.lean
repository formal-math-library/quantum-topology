/-
The terms of lowest degree of pure braids in the braid representation of an associator.
-/
import Canon.Lemmas.Braid.Pure
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.BraidClasses
import Canon.Lemmas.GroupTheory.MagnusLie
import Canon.Lemmas.RingTheory.GradedCompletionFiltration
import Canon.Lemmas.StrandChord.BraidRepSymbol
import Canon.Lemmas.StrandChord.CoilIdentity
import Canon.Lemmas.FiniteTypeFoundations.QTangle.TreeChords

/-!
# Lowest terms of pure braids

The braid representation of an associator sends a pure braid to a series in chord diagrams on
its strands. The full twist `A s t` of two strands begins with the chord that joins them, and
the commutator of a braid in the term `a` of the lower central series with a second braid begins
with the commutator of their first terms. So the first term of a braid in the term `a` of the
lower central series is the image of its class under the map of the Drinfeld–Kohno Lie algebra
to chord diagrams, and the class of a tree gives the tree.

## Main definitions

* `FiniteTypeFoundations.strandsValue`: the series of a pure braid, as a homomorphism.
* `FiniteTypeFoundations.chordMap`: the generators sent to the chords.

## Main results

* `FiniteTypeFoundations.component_one_strandsValue_pureA`: the chord of a full twist.
* `FiniteTypeFoundations.component_strandsValue_eq_chordMap`: the lowest term of a deep braid.
* `FiniteTypeFoundations.openVertexPart_chordMap_fromRoot`: the element of a tree is the tree.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord Braid BraidGroup SemidirectProduct
open scoped commutatorElement

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)} {n : ℕ}

/-- The series of a pure braid in the braid representation of an associator. -/
def strandsValue (hΦ : IsAssociator R Φ) (n : ℕ) :
    ↥(PureBraidGroup n) →* (CompletedChordAlgebra R (Fin n))ˣ where
  toFun p := (braidRep hΦ n (p : BraidGroup n)).left
  map_one' := by rw [OneMemClass.coe_one, map_one, one_left]
  map_mul' p q := by
    have hp : (braidRep hΦ n (p : BraidGroup n)).right = 1 :=
      (right_braidRepOfPair hΦ.isBraidingPair n _).trans (PureBraidGroup.mem_iff.mp p.2)
    rw [Subgroup.coe_mul, map_mul, mul_left, hp, map_one, MulAut.one_apply]

theorem strandsValue_apply (hΦ : IsAssociator R Φ) (p : ↥(PureBraidGroup n)) :
    strandsValue hΦ n p = (braidRep hΦ n (p : BraidGroup n)).left := rfl

theorem component_zero_strandsValue (hΦ : IsAssociator R Φ) (p : ↥(PureBraidGroup n)) :
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) 0
      (strandsValue hΦ n p : CompletedChordAlgebra R (Fin n)) = 1 :=
  BraidRep.component_zero_val_left_braidRep hΦ n _

/-- Conjugation by a braid permutes the term of degree one of a pure braid. -/
theorem component_one_val_left_braidRep_conj (hΦ : IsAssociator R Φ) (g : BraidGroup n)
    {p : BraidGroup n} (hp : p ∈ PureBraidGroup n) :
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) 1
        ((braidRep hΦ n (g * p * g⁻¹)).left : CompletedChordAlgebra R (Fin n)) =
      ChordAlgebra.pull R (fun c => some ((toPerm n g).symm c))
        (GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) 1
          ((braidRep hΦ n p).left : CompletedChordAlgebra R (Fin n))) := by
  have hright : ∀ β, (braidRep hΦ n β).right = toPerm n β :=
    right_braidRepOfPair hΦ.isBraidingPair n
  set a := (braidRep hΦ n g).left with ha
  set P := permAut R (Fin n) (toPerm n g) (braidRep hΦ n p).left with hP
  have e : (braidRep hΦ n (g * p * g⁻¹)).left = a * P * a⁻¹ := by
    simp [map_mul, map_inv, hright, PureBraidGroup.mem_iff.mp hp, ha, hP, mul_assoc]
  have hP0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) 0
      (P : CompletedChordAlgebra R (Fin n)) = 1 := by
    show GradedCompletion.component _ 0 (CompletedChordAlgebra.pull R _ _) = 1
    rw [CompletedChordAlgebra.component_pull, BraidRep.component_zero_val_left_braidRep hΦ n p,
      map_one]
  have hsub : ((a * P * a⁻¹ : (CompletedChordAlgebra R (Fin n))ˣ) :
      CompletedChordAlgebra R (Fin n)) - 1 =
        (a : CompletedChordAlgebra R (Fin n)) * ((P : CompletedChordAlgebra R (Fin n)) - 1) *
          (a⁻¹ : (CompletedChordAlgebra R (Fin n))ˣ) := by
    rw [mul_sub, sub_mul, mul_one, Units.mul_inv, Units.val_mul, Units.val_mul]
  have ha0 := BraidRep.component_zero_val_left_braidRep hΦ n g
  have key := congrArg (GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) 1) hsub
  rw [GradedCompletion.component_mul_mul_of_component_zero ha0
    (GradedCompletion.component_zero_of_mul_eq_one (a.mul_inv) ha0)
    (GradedCompletion.sub_one_mem_degreeGE_one hP0), map_sub, map_sub,
    GradedCompletion.component_one, if_neg one_ne_zero, sub_zero, sub_zero] at key
  rw [e, key]
  exact CompletedChordAlgebra.component_pull R (fun c => some ((toPerm n g).symm c)) 1 _

/-- The square of a generator begins with the chord of its two strands. -/
theorem component_one_val_left_braidRep_sq (hΦ : IsAssociator R Φ) (i : Fin (n - 1)) :
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) 1
        ((braidRep hΦ n (σ i ^ 2)).left : CompletedChordAlgebra R (Fin n)) =
      ChordAlgebra.of R (Fin n)
        (Diagram.chord (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩) := by
  have hgen : ∀ b, ((braidRep hΦ n (mk n (FreeGroup.mk [(i, b)]))).left :
      CompletedChordAlgebra R (Fin n)) = BraidRep.letter R Φ n i b := fun b => by
    rw [BraidRep.val_left_braidRep_mk_cons, show (FreeGroup.mk [] : FreeGroup (Fin (n - 1))) = 1
      from FreeGroup.one_eq_mk.symm, map_one, map_one, one_left, Units.val_one]
    simp [CompletedChordAlgebra.permute]
  have hword : ∀ b, ((braidRep hΦ n (mk n (FreeGroup.mk [(i, true), (i, b)]))).left :
      CompletedChordAlgebra R (Fin n)) = BraidRep.letter R Φ n i true *
        CompletedChordAlgebra.permute R (adjSwap n i) (BraidRep.letter R Φ n i b) := fun b => by
    rw [BraidRep.val_left_braidRep_mk_cons, hgen]
  have h2 : mk n (FreeGroup.mk [(i, true), (i, true)]) = σ i ^ 2 := by
    rw [mk_mk_cons_true, mk_mk_cons_true, sq]
    simp [← FreeGroup.one_eq_mk]
  have h0 : mk n (FreeGroup.mk [(i, true), (i, false)]) = (1 : BraidGroup n) := by
    rw [mk_mk_cons_true, mk_mk_cons_false]
    simp [← FreeGroup.one_eq_mk]
  obtain ⟨hd, h1⟩ := BraidRep.letter_sub_letter n hΦ i
  have e : ((braidRep hΦ n (σ i ^ 2)).left : CompletedChordAlgebra R (Fin n)) - 1 =
      BraidRep.letter R Φ n i true * CompletedChordAlgebra.permute R (adjSwap n i)
        (BraidRep.letter R Φ n i true - BraidRep.letter R Φ n i false) * 1 := by
    rw [map_sub, mul_one, mul_sub, ← hword, ← hword, h2, h0, map_one, one_left, Units.val_one]
  have hd' : CompletedChordAlgebra.permute R (adjSwap n i)
      (BraidRep.letter R Φ n i true - BraidRep.letter R Φ n i false) ∈
        GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin n)) 1 := by
    rw [GradedCompletion.mem_degreeGE] at hd ⊢
    intro d hd1
    rw [CompletedChordAlgebra.permute, CompletedChordAlgebra.component_pull, hd d hd1, map_zero]
  have key := congrArg (GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) 1) e
  rw [GradedCompletion.component_mul_mul_of_component_zero
    (BraidRep.component_zero_letter n hΦ i true) GradedCompletion.component_zero_one hd',
    map_sub, GradedCompletion.component_one, if_neg one_ne_zero, sub_zero,
    CompletedChordAlgebra.permute, CompletedChordAlgebra.component_pull, h1,
    ChordAlgebra.pull_perm_of_chord R _ (by simp [Fin.ext_iff]), adjSwap, Equiv.swap_apply_left,
    Equiv.swap_apply_right] at key
  rw [key, Diagram.chord_comm (by simp [Fin.ext_iff])]

/-- **The full twist of two strands begins with their chord.** -/
theorem component_one_val_left_braidRep_A (hΦ : IsAssociator R Φ) {s t : Fin n} (hst : s ≠ t) :
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) 1
        ((braidRep hΦ n (PureBraidGroup.A s t)).left : CompletedChordAlgebra R (Fin n)) =
      ChordAlgebra.of R (Fin n) (Diagram.chord s t) := by
  have key : ∀ d : ℕ, ∀ s t : Fin n, s.val + d + 1 = t.val →
      GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) 1
          ((braidRep hΦ n (PureBraidGroup.A s t)).left : CompletedChordAlgebra R (Fin n)) =
        ChordAlgebra.of R (Fin n) (Diagram.chord s t) := by
    intro d
    induction d with
    | zero =>
      rintro s ⟨v, hv⟩ (h : s.val + 0 + 1 = v)
      subst h
      have h1 := component_one_val_left_braidRep_sq hΦ (⟨s.val, by omega⟩ : Fin (n - 1))
      rw [← PureBraidGroup.A_adjacent] at h1
      exact h1
    | succ d ih =>
      rintro s ⟨v, hv⟩ (h : s.val + (d + 1) + 1 = v)
      subst h
      have hb : s.val + d + 1 < n := by omega
      have hlt : s < (⟨s.val + d + 1, hb⟩ : Fin n) := Fin.mk_lt_mk.mpr (by omega)
      rw [show (⟨s.val + (d + 1) + 1, hv⟩ : Fin n) = ⟨s.val + d + 1 + 1, by omega⟩ from rfl]
      rw [PureBraidGroup.A_succ_right hlt (by simp; omega),
        component_one_val_left_braidRep_conj hΦ _ (PureBraidGroup.A_mem _ _),
        ih s ⟨s.val + d + 1, hb⟩ rfl, toPerm_σ, ChordAlgebra.pull_perm_of_chord R _ hlt.ne]
      congr 2
      · exact Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
          (by simp [Fin.ext_iff]; omega)
      · exact Equiv.swap_apply_left _ _
  rcases lt_or_gt_of_ne hst with h | h
  · exact key (t.val - s.val - 1) s t (by have : s.val < t.val := h; omega)
  · rw [PureBraidGroup.A_symm, Diagram.chord_comm hst]
    exact key (s.val - t.val - 1) t s (by have : t.val < s.val := h; omega)

theorem component_one_strandsValue_pureA (hΦ : IsAssociator R Φ) {s t : Fin n} (hst : s ≠ t) :
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) 1
        (strandsValue hΦ n (pureA s t) : CompletedChordAlgebra R (Fin n)) =
      ChordAlgebra.of R (Fin n) (Diagram.chord s t) :=
  component_one_val_left_braidRep_A hΦ hst

/-- **A commutator begins with the commutator of the first terms.** -/
theorem component_strandsValue_commutator (hΦ : IsAssociator R Φ) {a : ℕ}
    {g : ↥(PureBraidGroup n)}
    (hg : g ∈ (⊤ : Subgroup ↥(PureBraidGroup n)).lowerCentralSeries a)
    (h : ↥(PureBraidGroup n)) :
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) (a + 1 + 1)
        ((strandsValue hΦ n ⁅g, h⁆ : CompletedChordAlgebra R (Fin n)) - 1) =
      GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) (a + 1)
            ((strandsValue hΦ n g : CompletedChordAlgebra R (Fin n)) - 1) *
          GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) 1
            (strandsValue hΦ n h : CompletedChordAlgebra R (Fin n)) -
        GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) 1
            (strandsValue hΦ n h : CompletedChordAlgebra R (Fin n)) *
          GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) (a + 1)
            ((strandsValue hΦ n g : CompletedChordAlgebra R (Fin n)) - 1) := by
  have h0 := component_zero_strandsValue (n := n) hΦ
  have hx := GradedCompletion.sub_one_mem_degreeGE_of_mem_lowerCentralSeries h0 a hg
  have hy := GradedCompletion.sub_one_mem_degreeGE_one (h0 h)
  have hinv : ∀ p : ↥(PureBraidGroup n),
      (strandsValue hΦ n p : CompletedChordAlgebra R (Fin n)) *
      (strandsValue hΦ n p⁻¹ : (CompletedChordAlgebra R (Fin n))ˣ) = 1 := fun p => by
    rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  have hd := Submodule.sub_mem _ (GradedCompletion.mul_mem_degreeGE hx hy)
    (show ((strandsValue hΦ n h : CompletedChordAlgebra R (Fin n)) - 1) *
        ((strandsValue hΦ n g : CompletedChordAlgebra R (Fin n)) - 1) ∈
          GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin n)) (a + 1 + 1) by
      rw [add_comm (a + 1) 1]
      exact GradedCompletion.mul_mem_degreeGE hy hx)
  have hy1 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) 1
      ((strandsValue hΦ n h : CompletedChordAlgebra R (Fin n)) - 1) =
        GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) 1
          (strandsValue hΦ n h : CompletedChordAlgebra R (Fin n)) := by
    rw [map_sub, GradedCompletion.component_one, if_neg one_ne_zero, sub_zero]
  have hxy := GradedCompletion.component_add_mul_of_mem_degreeGE hx hy
  have hyx := GradedCompletion.component_add_mul_of_mem_degreeGE hy hx
  rw [← add_comm (a + 1) 1] at hyx
  rw [commutatorElement_def, map_mul, map_mul, map_mul, Units.val_mul, Units.val_mul,
    Units.val_mul, GradedCompletion.commutator_sub_one_eq (hinv g) (hinv h)]
  generalize hD : ((strandsValue hΦ n g : CompletedChordAlgebra R (Fin n)) - 1) *
    ((strandsValue hΦ n h : CompletedChordAlgebra R (Fin n)) - 1) -
      ((strandsValue hΦ n h : CompletedChordAlgebra R (Fin n)) - 1) *
        ((strandsValue hΦ n g : CompletedChordAlgebra R (Fin n)) - 1) = D at hd ⊢
  rw [← one_mul D, GradedCompletion.component_mul_mul_of_component_zero
      GradedCompletion.component_zero_one
      (by rw [GradedCompletion.component_zero_mul, h0, h0, one_mul]) hd,
    ← hD, map_sub, hxy, hyx, hy1]

section Classes

open ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The chords satisfy the relations of infinitesimal pure braids. -/
theorem exists_lieHom_chord (n : ℕ) :
    ∃ ψ : DrinfeldKohnoLieAlgebra ℚ n →ₗ⁅ℚ⁆ ChordAlgebra ℚ (Fin n),
      ∀ (i j : Fin n) (h : i ≠ j),
        ψ (gen ℚ i j h) = ChordAlgebra.of ℚ (Fin n) (StrandChord.Diagram.chord i j) :=
  exists_lieHom ℚ _
    (fun i j h => by rw [StrandChord.Diagram.chord_comm h])
    (fun i j l m hij hlm hil him hjl hjm => by
      rw [LieRing.of_associative_ring_bracket,
        ChordAlgebra.of_chord_mul_comm hij hlm hil him hjl hjm, sub_self])
    (fun i j l hij hil hjl => by
      rw [LieRing.of_associative_ring_bracket, ChordAlgebra.of_chord_mul_add hij hil hjl,
        sub_self])

/-- The map `t_ij ↦` chord to chord diagrams on strands. -/
def chordMap (n : ℕ) : DrinfeldKohnoLieAlgebra ℚ n →ₗ⁅ℚ⁆ ChordAlgebra ℚ (Fin n) :=
  (exists_lieHom_chord n).choose

theorem chordMap_gen {i j : Fin n} (h : i ≠ j) :
    chordMap n (gen ℚ i j h) = ChordAlgebra.of ℚ (Fin n) (StrandChord.Diagram.chord i j) :=
  (exists_lieHom_chord n).choose_spec i j h

variable {Φ : CompletedChordAlgebra ℚ (Fin 3)}

/-- The term of degree `a + 1` is additive on the term `a` of the lower central series. -/
theorem component_strandsValue_mul (hΦ : IsAssociator ℚ Φ) {a : ℕ} {g h : ↥(PureBraidGroup n)}
    (hg : g ∈ pureLCS n a) (hh : h ∈ pureLCS n a) :
    GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin n)) (a + 1)
        ((strandsValue hΦ n (g * h) : CompletedChordAlgebra ℚ (Fin n)) - 1) =
      GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin n)) (a + 1)
          ((strandsValue hΦ n g : CompletedChordAlgebra ℚ (Fin n)) - 1) +
        GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin n)) (a + 1)
          ((strandsValue hΦ n h : CompletedChordAlgebra ℚ (Fin n)) - 1) := by
  have h0 := component_zero_strandsValue (n := n) hΦ
  have hgh := GradedCompletion.mul_mem_degreeGE
    (GradedCompletion.sub_one_mem_degreeGE_of_mem_lowerCentralSeries h0 a hg)
    (GradedCompletion.sub_one_mem_degreeGE_of_mem_lowerCentralSeries h0 a hh)
  rw [map_mul, Units.val_mul, show ∀ x y : CompletedChordAlgebra ℚ (Fin n),
    x * y - 1 = (x - 1) + (y - 1) + (x - 1) * (y - 1) from fun x y => by
      rw [sub_mul, mul_sub, mul_sub]; simp only [one_mul, mul_one]; abel,
    map_add, map_add, GradedCompletion.mem_degreeGE.mp hgh (a + 1) (by omega), add_zero]

/-- **The lowest term of a deep braid is its class at the chords.** -/
theorem component_strandsValue_eq_chordMap (hΦ : IsAssociator ℚ Φ) :
    ∀ a, ∀ g ∈ pureLCS n a,
      GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin n)) (a + 1)
          ((strandsValue hΦ n g : CompletedChordAlgebra ℚ (Fin n)) - 1) =
        chordMap n (infinitesimalClass ℚ a g) := by
  have hone : ∀ a, GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin n)) (a + 1)
      ((strandsValue hΦ n 1 : CompletedChordAlgebra ℚ (Fin n)) - 1) =
        chordMap n (infinitesimalClass ℚ a (1 : ↥(PureBraidGroup n))) := fun a => by
    rw [map_one, Units.val_one, sub_self, map_zero, infinitesimalClass_eq_zero (one_mem _),
      map_zero]
  have hinv : ∀ a, ∀ g ∈ pureLCS n a,
      GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin n)) (a + 1)
          ((strandsValue hΦ n g : CompletedChordAlgebra ℚ (Fin n)) - 1) =
        chordMap n (infinitesimalClass ℚ a g) →
      GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin n)) (a + 1)
          ((strandsValue hΦ n g⁻¹ : CompletedChordAlgebra ℚ (Fin n)) - 1) =
        chordMap n (infinitesimalClass ℚ a g⁻¹) := fun a g hg hgg => by
    rw [DeepBraid.apply_inv_eq_neg
        (fun x => GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin n)) (a + 1)
          ((strandsValue hΦ n x : CompletedChordAlgebra ℚ (Fin n)) - 1))
        (fun _ hx _ hy => component_strandsValue_mul hΦ hx hy) hg,
      DeepBraid.apply_inv_eq_neg (infinitesimalClass ℚ a)
        (fun _ hx _ hy => infinitesimalClass_mul hx hy) hg, map_neg, hgg]
  have hdeg : ∀ g, GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin n)) (0 + 1)
      ((strandsValue hΦ n g : CompletedChordAlgebra ℚ (Fin n)) - 1) =
        chordMap n (infinitesimalClass ℚ 0 g) := fun g => by
    have hg : g ∈ Subgroup.closure {x | ∃ s t : Fin n, s < t ∧ x = pureA s t} := by
      rw [closure_pureA]
      exact Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨s, t, hst, rfl⟩ := hx
      rw [zero_add, map_sub, GradedCompletion.component_one, if_neg one_ne_zero, sub_zero,
        component_one_strandsValue_pureA hΦ hst.ne, infinitesimalClass_pureA hst.ne,
        chordMap_gen]
    | one => exact hone 0
    | mul x y _ _ hx hy =>
      rw [component_strandsValue_mul hΦ (Subgroup.mem_top _) (Subgroup.mem_top _),
        infinitesimalClass_mul (Subgroup.mem_top _) (Subgroup.mem_top _), map_add, hx, hy]
    | inv x _ hx => exact hinv 0 x (Subgroup.mem_top x) hx
  intro a
  induction a with
  | zero => exact fun g _ => hdeg g
  | succ a ih =>
    intro g hg
    let P : Subgroup ↥(PureBraidGroup n) :=
      { carrier := {g | g ∈ pureLCS n (a + 1) ∧
          GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin n)) (a + 1 + 1)
              ((strandsValue hΦ n g : CompletedChordAlgebra ℚ (Fin n)) - 1) =
            chordMap n (infinitesimalClass ℚ (a + 1) g)}
        one_mem' := ⟨one_mem _, hone _⟩
        mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1, by
          rw [component_strandsValue_mul hΦ hx.1 hy.1, infinitesimalClass_mul hx.1 hy.1, map_add,
            hx.2, hy.2]⟩
        inv_mem' := fun {x} hx => ⟨inv_mem hx.1, hinv _ x hx.1 hx.2⟩ }
    suffices hP : pureLCS n (a + 1) ≤ P from (hP hg).2
    rw [pureLCS, Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
    intro x hx y _
    have hxy : ⁅x, y⁆ ∈ pureLCS n (a + 1) :=
      Subgroup.commutator_mem_commutator hx (Subgroup.mem_top y)
    refine ⟨hxy, ?_⟩
    have h1 := hdeg y
    rw [zero_add, map_sub, GradedCompletion.component_one, if_neg one_ne_zero, sub_zero] at h1
    rw [component_strandsValue_commutator hΦ hx, ih x hx, h1,
      infinitesimalClass_commutator (b := 0) hx (Subgroup.mem_top y) hxy, LieHom.map_lie,
      LieRing.of_associative_ring_bracket]

open Jacobi in
/-- **The element of a tree at the chords has as part with as many vertices as the tree the
tree**, up to sign. -/
theorem openVertexPart_chordMap_fromRoot (D : TangleDiagram (Fin n)) (hD : D.IsTree)
    (hinj : Function.Injective D.site) (l : D.L) :
    openVertexPart (Fin n) (Fintype.card D.V)
        (chordMap n (ChordRoot.fromRoot (genFamily ℚ) (D.site l)
          (D.graph.word ℚ D.site (Sum.inr l)))) =
      ((-1 : ℚ) ^ Fintype.card D.V) • DiagramSpace.of ℚ D.graph D.site := by
  have hr := Jacobi.Diagram.reads_card hD.2 (Sum.inr l : HalfEdge D.V D.L)
  obtain ⟨-, hb⟩ := ChordRoot.bracketing_word (R := ℚ) hD.1 hD.2 hinj _ _ hr
  rw [← openVertexPart_lift_word D hD hinj l]
  refine congrArg _ ?_
  rw [← LieHom.comp_apply,
    show (chordMap n).comp (ChordRoot.fromRoot (genFamily ℚ) (D.site l)) =
      FreeLieAlgebra.lift ℚ (fun p => chordMap n (genFamily ℚ (D.site l) p)) from
      FreeLieAlgebra.hom_ext fun p => by simp]
  refine ChordRoot.lift_congr hb fun p hp => ?_
  have hne : D.site l ≠ p := by
    rintro rfl
    obtain ⟨x, hx, e⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hp)
    exact Jacobi.Diagram.notMem_leaves_inr hD.2 _ l (hinj e ▸ hx)
  rw [genFamily_of_ne ℚ hne, chordMap_gen]

end Classes

end FiniteTypeFoundations
