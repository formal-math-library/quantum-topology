import Canon.ChordDiagram.Horizontal
import Canon.Lemmas.RingTheory.GradedCompletion
import Canon.Lemmas.ChordDiagram.ThreeStrands
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Basic lemmas on the algebra of horizontal chord diagrams

The defining relations of `ChordDiagram.HorizontalAlgebra k n` in terms of the chords, the
algebra maps out of it (`lift`), extensionality and induction principles, the maps that exist
for every commuting family, the grading by the number of chords, the values of the maps
`strandFree k j`, and the maps that delete strands (`restrict`), with a representation by
matrices showing that `u_il * u_jl * u_ij ≠ u_jl * u_ij * u_il` for distinct strands.

The last part shows that the maps `strandFree k j` are injective. For a strand `s`, the algebra
acts on the free algebra on the strands: `u_is` acts as the left multiplication by `x_i`, and a
chord `u_ij` away from `s` acts as the derivation with `x_i ↦ [x_i, x_j]`, `x_j ↦ [x_j, x_i]`
(`strandRep`); the image of a polynomial `a` under `strandFree k s` then sends `1` to `a`. The
derivations of a free algebra with given values at the generators are read off from an algebra
map into upper triangular matrices (`FreeAlgebra.derivation`).
-/

namespace FreeAlgebra

variable {k : Type*} [CommRing k] {X : Type*}

/-- The algebra map from the free algebra to the matrices over it that sends a generator `x` to
the upper triangular matrix with diagonal entries `x` and upper right entry `d x`. -/
noncomputable def derivationMatrix (d : X → FreeAlgebra k X) :
    FreeAlgebra k X →ₐ[k] Matrix (Fin 2) (Fin 2) (FreeAlgebra k X) :=
  FreeAlgebra.lift k fun c => !![ι k c, d c; 0, ι k c]

/-- The matrix of `a` is upper triangular with both diagonal entries equal to `a`. -/
theorem derivationMatrix_apply (d : X → FreeAlgebra k X) (a : FreeAlgebra k X) :
    derivationMatrix d a 0 0 = a ∧ derivationMatrix d a 1 1 = a ∧
      derivationMatrix d a 1 0 = 0 := by
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, Matrix.algebraMap_matrix_apply, Matrix.algebraMap_matrix_apply,
      Matrix.algebraMap_matrix_apply]
    simp
  | grade1 c =>
    rw [derivationMatrix, FreeAlgebra.lift_ι_apply]
    simp
  | add a b ha hb =>
    rw [map_add, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, ha.1, ha.2.1, ha.2.2,
      hb.1, hb.2.1, hb.2.2, add_zero]
    exact ⟨rfl, rfl, rfl⟩
  | mul a b ha hb =>
    rw [map_mul, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two, ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]
    simp

/-- The derivation of the free algebra with the values `d` at the generators. -/
noncomputable def derivation (d : X → FreeAlgebra k X) :
    FreeAlgebra k X →ₗ[k] FreeAlgebra k X where
  toFun a := derivationMatrix d a 0 1
  map_add' a b := by rw [map_add, Matrix.add_apply]
  map_smul' r a := by rw [map_smul, Matrix.smul_apply, RingHom.id_apply]

/-- The derivation takes the prescribed values at the generators. -/
theorem derivation_ι (d : X → FreeAlgebra k X) (c : X) : derivation d (ι k c) = d c := by
  change derivationMatrix d (ι k c) 0 1 = d c
  rw [derivationMatrix, FreeAlgebra.lift_ι_apply]
  simp

/-- The Leibniz rule. -/
theorem derivation_mul (d : X → FreeAlgebra k X) (a b : FreeAlgebra k X) :
    derivation d (a * b) = a * derivation d b + derivation d a * b := by
  change derivationMatrix d (a * b) 0 1 =
    a * derivationMatrix d b 0 1 + derivationMatrix d a 0 1 * b
  rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, (derivationMatrix_apply d a).1,
    (derivationMatrix_apply d b).2.1]


/-- A linear map on the free algebra satisfying the Leibniz rule. -/
def IsLeibniz (E : FreeAlgebra k X →ₗ[k] FreeAlgebra k X) : Prop :=
  ∀ a b, E (a * b) = a * E b + E a * b

/-- The derivation with prescribed values at the generators satisfies the Leibniz rule. -/
theorem isLeibniz_derivation (d : X → FreeAlgebra k X) : IsLeibniz (derivation d) :=
  derivation_mul d

/-- Sums of maps satisfying the Leibniz rule satisfy it. -/
theorem IsLeibniz.add {E F : FreeAlgebra k X →ₗ[k] FreeAlgebra k X} (hE : IsLeibniz E)
    (hF : IsLeibniz F) : IsLeibniz (E + F) := fun a b => by
  rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, hE a b, hF a b, mul_add,
    add_mul]
  abel

/-- The commutator of two maps satisfying the Leibniz rule satisfies it. -/
theorem IsLeibniz.commutator {E F : FreeAlgebra k X →ₗ[k] FreeAlgebra k X} (hE : IsLeibniz E)
    (hF : IsLeibniz F) : IsLeibniz (E ∘ₗ F - F ∘ₗ E) := fun a b => by
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, hE a b, hF a b, map_add, hE _ _, hF _ _,
    mul_sub, sub_mul]
  abel

/-- A map satisfying the Leibniz rule kills `1`. -/
theorem IsLeibniz.map_one {E : FreeAlgebra k X →ₗ[k] FreeAlgebra k X} (hE : IsLeibniz E) :
    E 1 = 0 := by
  have h := hE 1 1
  rw [one_mul, one_mul, mul_one] at h
  exact left_eq_add.mp h

/-- A linear map satisfying the Leibniz rule that kills the generators is zero. -/
theorem IsLeibniz.eq_zero {E : FreeAlgebra k X →ₗ[k] FreeAlgebra k X} (hE : IsLeibniz E)
    (h : ∀ c, E (ι k c) = 0) : E = 0 := by
  have key : ∀ a, E a = 0 := fun a => by
    induction a using FreeAlgebra.induction with
    | grade0 r => rw [Algebra.algebraMap_eq_smul_one, map_smul, hE.map_one, smul_zero]
    | grade1 c => exact h c
    | add a b ha hb => rw [map_add, ha, hb, add_zero]
    | mul a b ha hb => rw [hE a b, ha, hb, mul_zero, zero_mul, add_zero]
  exact LinearMap.ext key

end FreeAlgebra

namespace ChordDiagram

namespace Chord

variable {n : ℕ}

/-- The chord joining `i` and `j` is the chord joining `j` and `i`. -/
theorem mk_comm (i j : Fin n) (h : i ≠ j) : mk i j h = mk j i h.symm :=
  Subtype.ext Sym2.eq_swap

/-- Every chord joins two distinct strands. -/
theorem exists_eq_mk (c : Chord n) : ∃ (i j : Fin n) (h : i ≠ j), c = mk i j h := by
  obtain ⟨s, hs⟩ := c
  induction s using Sym2.ind with
  | _ i j => exact ⟨i, j, fun h => hs (Sym2.mk_isDiag_iff.mpr h), rfl⟩

/-- Two chords are equal exactly when they join the same two strands. -/
theorem mk_eq_mk_iff {i j l m : Fin n} (h : i ≠ j) (h' : l ≠ m) :
    mk i j h = mk l m h' ↔ (i = l ∧ j = m) ∨ (i = m ∧ j = l) := by
  simp [mk, Subtype.ext_iff]

end Chord

namespace HorizontalAlgebra

variable {k : Type*} [CommRing k] {n : ℕ}

variable (k n) in
/-- The quotient map from the free algebra on the chords onto `A_h(n)`. -/
noncomputable def mk : FreeAlgebra k (Chord n) →ₐ[k] HorizontalAlgebra k n :=
  RingQuot.mkAlgHom k (Rel k n)

/-- The quotient map sends a variable to the corresponding chord. -/
@[simp]
theorem mk_ι (c : Chord n) : mk k n (FreeAlgebra.ι k c) = ι k c :=
  rfl

/-- Every element of `A_h(n)` is the class of a noncommutative polynomial in the chords. -/
theorem mk_surjective : Function.Surjective (mk k n) :=
  RingQuot.mkAlgHom_surjective k (Rel k n)

/-- Related polynomials have the same class in `A_h(n)`. -/
theorem mk_eq_of_rel {a b : FreeAlgebra k (Chord n)} (h : Rel k n a b) : mk k n a = mk k n b :=
  RingQuot.mkAlgHom_rel k h

/-- The horizontal four-term relation: `u_ij` commutes with `u_il + u_jl`. -/
theorem ι_mul_add (i j l : Fin n) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ι k (Chord.mk i j hij) * (ι k (Chord.mk i l hil) + ι k (Chord.mk j l hjl)) =
      (ι k (Chord.mk i l hil) + ι k (Chord.mk j l hjl)) * ι k (Chord.mk i j hij) := by
  have h := mk_eq_of_rel (k := k) (Or.inl ⟨i, j, l, hij, hil, hjl, rfl, rfl⟩)
  simpa only [map_mul, map_add, mk_ι] using h

/-- Chords without a common strand commute. -/
theorem ι_mul_ι_of_disjoint (i j l m : Fin n) (hij : i ≠ j) (hlm : l ≠ m) (hil : i ≠ l)
    (him : i ≠ m) (hjl : j ≠ l) (hjm : j ≠ m) :
    ι k (Chord.mk i j hij) * ι k (Chord.mk l m hlm) =
      ι k (Chord.mk l m hlm) * ι k (Chord.mk i j hij) := by
  have h := mk_eq_of_rel (k := k) (Or.inr ⟨i, j, l, m, hij, hlm, hil, him, hjl, hjm, rfl, rfl⟩)
  simpa only [map_mul, mk_ι] using h

variable (k) in
/-- `u_ij = u_ji`. -/
theorem chord_comm (i j : Fin n) (h : i ≠ j) : chord k i j h = chord k j i h.symm := by
  rw [chord, chord, Chord.mk_comm]

/-- The horizontal four-term relation: `[u_ij, u_il + u_jl] = 0`. -/
theorem chord_mul_add (i j l : Fin n) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    chord k i j hij * (chord k i l hil + chord k j l hjl) =
      (chord k i l hil + chord k j l hjl) * chord k i j hij :=
  ι_mul_add i j l hij hil hjl

/-- Chords without a common strand commute: `[u_ij, u_lm] = 0`. -/
theorem chord_mul_chord_of_disjoint (i j l m : Fin n) (hij : i ≠ j) (hlm : l ≠ m) (hil : i ≠ l)
    (him : i ≠ m) (hjl : j ≠ l) (hjm : j ≠ m) :
    chord k i j hij * chord k l m hlm = chord k l m hlm * chord k i j hij :=
  ι_mul_ι_of_disjoint i j l m hij hlm hil him hjl hjm

section lift

variable {B : Type*} [Semiring B] [Algebra k B]

/-- The map `lift f` sends the chord `c` to `f c`. -/
@[simp]
theorem lift_ι (f : Chord n → B) (h4T) (hcomm) (c : Chord n) :
    lift (k := k) f h4T hcomm (ι k c) = f c :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k (FreeAlgebra.lift k f) _ _).trans
    (FreeAlgebra.lift_ι_apply f c)

/-- The map `lift f` sends `u_ij` to the value of `f` at the chord joining `i` and `j`. -/
@[simp]
theorem lift_chord (f : Chord n → B) (h4T) (hcomm) (i j : Fin n) (h : i ≠ j) :
    lift (k := k) f h4T hcomm (chord k i j h) = f (Chord.mk i j h) :=
  lift_ι f h4T hcomm _

/-- Two algebra maps out of `A_h(n)` that agree on the chords are equal. -/
@[ext]
theorem algHom_ext {f g : HorizontalAlgebra k n →ₐ[k] B} (h : ∀ c, f (ι k c) = g (ι k c)) :
    f = g := by
  refine AlgHom.ext fun x => ?_
  obtain ⟨y, rfl⟩ := mk_surjective x
  have : f.comp (mk k n) = g.comp (mk k n) := FreeAlgebra.hom_ext (funext h)
  exact AlgHom.congr_fun this y

/-- The algebra map out of `A_h(n)` given by a family of pairwise commuting elements. -/
noncomputable def liftCommute (f : Chord n → B) (hf : ∀ c c', Commute (f c) (f c')) :
    HorizontalAlgebra k n →ₐ[k] B :=
  lift f (fun _ _ _ _ _ _ => ((hf _ _).add_right (hf _ _)).eq)
    (fun _ _ _ _ _ _ _ _ _ _ => (hf _ _).eq)

/-- The map `liftCommute f` sends the chord `c` to `f c`. -/
@[simp]
theorem liftCommute_ι (f : Chord n → B) (hf) (c : Chord n) :
    liftCommute (k := k) f hf (ι k c) = f c :=
  lift_ι _ _ _ _

/-- The algebra map out of `A_h(n)` that sends each `u_ij` to `f i j`, for a symmetric family
`f` indexed by the pairs of strands that satisfies the two defining relations. -/
noncomputable def liftFamily (f : Fin n → Fin n → B) (hsymm : ∀ i j, f i j = f j i)
    (h4T : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → f i j * (f i l + f j l) = (f i l + f j l) * f i j)
    (hcomm : ∀ i j l m, i ≠ j → l ≠ m → i ≠ l → i ≠ m → j ≠ l → j ≠ m →
      f i j * f l m = f l m * f i j) :
    HorizontalAlgebra k n →ₐ[k] B :=
  lift (fun c => Sym2.lift ⟨f, hsymm⟩ c.1) (fun i j l hij hil hjl => h4T i j l hij hil hjl)
    (fun i j l m hij hlm h1 h2 h3 h4 => hcomm i j l m hij hlm h1 h2 h3 h4)

/-- The map `liftFamily f` sends `u_ij` to `f i j`. -/
@[simp]
theorem liftFamily_chord (f : Fin n → Fin n → B) (hsymm) (h4T) (hcomm) (i j : Fin n)
    (h : i ≠ j) : liftFamily (k := k) f hsymm h4T hcomm (chord k i j h) = f i j :=
  lift_chord _ _ _ i j h

/-- If the images of two algebra maps commute, the sum of the two maps sends commuting elements
to commuting elements. -/
theorem commute_map_add_map {A : Type*} [Semiring A] [Algebra k A] (σ τ : A →ₐ[k] B)
    (h : ∀ x y, Commute (σ x) (τ y)) {x y : A} (hxy : Commute x y) :
    Commute (σ x + τ x) (σ y + τ y) :=
  ((hxy.map σ).add_right (h x y)).add_left (((h y x).symm).add_right (hxy.map τ))

/-- The algebra map out of `A_h(n)` that sends each chord `u` to `σ u + τ u`, for two algebra
maps `σ`, `τ` whose images commute. -/
noncomputable def liftAdd (σ τ : HorizontalAlgebra k n →ₐ[k] B)
    (h : ∀ x y, Commute (σ x) (τ y)) : HorizontalAlgebra k n →ₐ[k] B :=
  lift (fun c => σ (ι k c) + τ (ι k c))
    (fun i j l hij hil hjl => by
      have hc := commute_map_add_map σ τ h (ι_mul_add (k := k) i j l hij hil hjl)
      rw [map_add, map_add, add_add_add_comm] at hc
      exact hc)
    (fun i j l m hij hlm hil him hjl hjm =>
      commute_map_add_map σ τ h (ι_mul_ι_of_disjoint (k := k) i j l m hij hlm hil him hjl hjm))

/-- The map `liftAdd σ τ h` sends a chord `u` to `σ u + τ u`. -/
theorem liftAdd_ι (σ τ : HorizontalAlgebra k n →ₐ[k] B) (h : ∀ x y, Commute (σ x) (τ y))
    (c : Chord n) : liftAdd σ τ h (ι k c) = σ (ι k c) + τ (ι k c) :=
  lift_ι _ _ _ c

end lift

variable (k) in
/-- The chords generate `A_h(n)` as an algebra. -/
theorem adjoin_range_ι : Algebra.adjoin k (Set.range (ι k (n := n))) = ⊤ := by
  refine top_unique fun x _ => ?_
  obtain ⟨y, rfl⟩ := mk_surjective x
  clear * - y
  induction y using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ r
  | grade1 c => exact Algebra.subset_adjoin ⟨c, rfl⟩
  | add a b ha hb =>
    rw [map_add]
    exact Subalgebra.add_mem _ ha hb
  | mul a b ha hb =>
    rw [map_mul]
    exact Subalgebra.mul_mem _ ha hb

/-- Induction principle: a property that holds for scalars and chords and is preserved by
sums and products holds for all of `A_h(n)`. -/
theorem induction_on {C : HorizontalAlgebra k n → Prop} (x : HorizontalAlgebra k n)
    (algebraMap : ∀ r : k, C (algebraMap k _ r)) (ι : ∀ c, C (ι k c))
    (add : ∀ a b, C a → C b → C (a + b)) (mul : ∀ a b, C a → C b → C (a * b)) : C x := by
  have hx : x ∈ Algebra.adjoin k (Set.range (HorizontalAlgebra.ι k (n := n))) := by
    rw [adjoin_range_ι]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨c, rfl⟩ := hx; exact ι c
  | algebraMap r => exact algebraMap r
  | add x y _ _ hx hy => exact add x y hx hy
  | mul x y _ _ hx hy => exact mul x y hx hy

variable (k) in
/-- On at most one strand there are no chords, and `A_h(n)` is the ring of scalars. -/
theorem bijective_algebraMap_of_le_one (n : ℕ) (hn : n ≤ 1) :
    Function.Bijective (algebraMap k (HorizontalAlgebra k n)) := by
  have hempty : IsEmpty (Chord n) := ⟨fun c => by
    obtain ⟨i, j, h, rfl⟩ := Chord.exists_eq_mk c
    have := Fin.subsingleton_iff_le_one.mpr hn
    exact h (Subsingleton.elim i j)⟩
  constructor
  · intro r s hrs
    have h := congrArg (liftCommute (k := k) (fun _ : Chord n => (0 : k))
      fun _ _ => Commute.all _ _) hrs
    rwa [AlgHom.commutes, AlgHom.commutes] at h
  · intro x
    induction x using induction_on with
    | algebraMap r => exact ⟨r, rfl⟩
    | ι c => exact hempty.elim c
    | add a b ha hb =>
      obtain ⟨r, rfl⟩ := ha
      obtain ⟨s, rfl⟩ := hb
      exact ⟨r + s, map_add _ _ _⟩
    | mul a b ha hb =>
      obtain ⟨r, rfl⟩ := ha
      obtain ⟨s, rfl⟩ := hb
      exact ⟨r * s, map_mul _ _ _⟩

variable (k) in
/-- The diagram without chords is the unit. -/
@[simp]
theorem ofWord_nil : ofWord k ([] : List (Chord n)) = 1 :=
  rfl

variable (k) in
/-- Adding a chord on top of a diagram multiplies it on the left by that chord. -/
@[simp]
theorem ofWord_cons (c : Chord n) (w : List (Chord n)) :
    ofWord k (c :: w) = ι k c * ofWord k w := by
  simp [ofWord]

variable (k) in
/-- The diagram with one chord is that chord. -/
@[simp]
theorem ofWord_singleton (c : Chord n) : ofWord k [c] = ι k c := by
  simp [ofWord]

variable (k) in
/-- Stacking a diagram on top of another multiplies their classes, the upper one first. -/
@[simp]
theorem ofWord_append (v w : List (Chord n)) :
    ofWord k (v ++ w) = ofWord k v * ofWord k w := by
  simp [ofWord]

/-- The chords are distinct elements of `A_h(n)`, if the ring of scalars is not zero. -/
theorem ι_injective [Nontrivial k] : Function.Injective (ι k (n := n)) := by
  classical
  intro c c' h
  by_contra hne
  have h1 := congrArg (liftCommute (k := k) (fun x : Chord n => if x = c then (1 : k) else 0)
    fun _ _ => Commute.all _ _) h
  rw [liftCommute_ι, liftCommute_ι, if_pos rfl, if_neg (Ne.symm hne)] at h1
  exact one_ne_zero h1

/-- No chord is zero in `A_h(n)`, if the ring of scalars is not zero. -/
theorem ι_ne_zero [Nontrivial k] (c : Chord n) : ι k c ≠ 0 := by
  intro h
  have h1 := congrArg (liftCommute (k := k) (fun _ : Chord n => (1 : k))
    fun _ _ => Commute.all _ _) h
  rw [liftCommute_ι, map_zero] at h1
  exact one_ne_zero h1

/-- `u_ij = u_lm` only if `{i, j} = {l, m}`, if the ring of scalars is not zero. -/
theorem chord_eq_chord_iff [Nontrivial k] {i j l m : Fin n} (h : i ≠ j) (h' : l ≠ m) :
    chord k i j h = chord k l m h' ↔ (i = l ∧ j = m) ∨ (i = m ∧ j = l) := by
  rw [chord, chord, ι_injective.eq_iff, Chord.mk_eq_mk_iff]

section Grading

/-- A chord is a diagram with one chord. -/
theorem ι_mem_gradedPart_one (c : Chord n) : ι k c ∈ gradedPart k n 1 :=
  Submodule.subset_span ⟨[c], rfl, ofWord_singleton k c⟩

/-- The generator `u_ij` has degree `1`. -/
theorem chord_mem_gradedPart_one (i j : Fin n) (h : i ≠ j) : chord k i j h ∈ gradedPart k n 1 :=
  ι_mem_gradedPart_one _

/-- A diagram with `d` chords has degree `d`. -/
theorem ofWord_mem_gradedPart (w : List (Chord n)) : ofWord k w ∈ gradedPart k n w.length :=
  Submodule.subset_span ⟨w, rfl, rfl⟩

variable (k n) in
/-- The part of degree `0` consists of the multiples of the empty diagram. -/
theorem gradedPart_zero : gradedPart k n 0 = 1 := by
  have h : {w : List (Chord n) | w.length = 0} = {[]} := by
    ext w
    simp
  rw [gradedPart, h, Set.image_singleton, ofWord_nil, Submodule.one_eq_span]

variable (k n) in
/-- The part of degree `1` is spanned by the chords. -/
theorem gradedPart_one : gradedPart k n 1 = Submodule.span k (Set.range (ι k)) := by
  have h : ofWord k '' {w : List (Chord n) | w.length = 1} = Set.range (ι k) := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp hw
      exact ⟨c, (ofWord_singleton k c).symm⟩
    · rintro ⟨c, rfl⟩
      exact ⟨[c], rfl, ofWord_singleton k c⟩
  rw [gradedPart, h]

variable (k n) in
/-- A diagram with `d + 1` chords is a chord on top of a diagram with `d` chords. -/
theorem gradedPart_succ (d : ℕ) :
    gradedPart k n (d + 1) = gradedPart k n 1 * gradedPart k n d := by
  refine le_antisymm ?_ ?_
  · rw [gradedPart, Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    match w, hw with
    | c :: w, hw =>
      rw [ofWord_cons]
      exact Submodule.mul_mem_mul (ι_mem_gradedPart_one c)
        (Submodule.subset_span ⟨w, Nat.succ_injective hw, rfl⟩)
  · rw [Submodule.mul_le]
    intro x hx y hy
    rw [Nat.add_comm]
    exact SetLike.mul_mem_graded hx hy

variable (k n) in
/-- The part of degree `d` is the `d`-th power of the span of the chords. -/
theorem gradedPart_eq_pow (d : ℕ) :
    gradedPart k n d = Submodule.span k (Set.range (ι k)) ^ d := by
  induction d with
  | zero => rw [gradedPart_zero, pow_zero]
  | succ d ih => rw [gradedPart_succ, ih, gradedPart_one, pow_succ']

variable (k n) in
/-- The algebra map that splits an element of `A_h(n)` into its homogeneous parts: a chord goes
to itself, placed in degree `1`. -/
noncomputable def decomposeHom :
    HorizontalAlgebra k n →ₐ[k] DirectSum ℕ fun d => gradedPart k n d :=
  lift (fun c => DirectSum.of (fun d => gradedPart k n d) 1 ⟨ι k c, ι_mem_gradedPart_one c⟩)
    (fun i j l hij hil hjl => by
      rw [← map_add, DirectSum.of_mul_of, DirectSum.of_mul_of]
      exact congrArg _ (Subtype.ext (ι_mul_add i j l hij hil hjl)))
    (fun i j l m hij hlm h1 h2 h3 h4 => by
      rw [DirectSum.of_mul_of, DirectSum.of_mul_of]
      exact congrArg _ (Subtype.ext (ι_mul_ι_of_disjoint i j l m hij hlm h1 h2 h3 h4)))

/-- The splitting into homogeneous parts puts a chord in degree `1`. -/
theorem decomposeHom_ι (c : Chord n) :
    decomposeHom k n (ι k c) =
      DirectSum.of (fun d => gradedPart k n d) 1 ⟨ι k c, ι_mem_gradedPart_one c⟩ :=
  lift_ι _ _ _ c

/-- The splitting into homogeneous parts puts a diagram with `d` chords in degree `d`. -/
theorem decomposeHom_ofWord (w : List (Chord n)) :
    decomposeHom k n (ofWord k w) =
      DirectSum.of (fun d => gradedPart k n d) w.length
        ⟨ofWord k w, ofWord_mem_gradedPart w⟩ := by
  induction w with
  | nil => exact map_one (decomposeHom k n)
  | cons c w ih =>
    have h : decomposeHom k n (ofWord k (c :: w)) =
        DirectSum.of (fun d => gradedPart k n d) 1 ⟨ι k c, ι_mem_gradedPart_one c⟩ *
          DirectSum.of (fun d => gradedPart k n d) w.length
            ⟨ofWord k w, ofWord_mem_gradedPart w⟩ := by
      rw [ofWord_cons, map_mul, ih, decomposeHom_ι]
    rw [h, DirectSum.of_mul_of]
    refine DirectSum.of_eq_of_gradedMonoid_eq ?_
    refine Sigma.subtype_ext (Nat.add_comm 1 w.length) ?_
    exact (ofWord_cons k c w).symm

/-- The splitting into homogeneous parts puts an element of degree `d` in degree `d`. -/
theorem decomposeHom_of_mem {d : ℕ} {x : HorizontalAlgebra k n} (hx : x ∈ gradedPart k n d) :
    decomposeHom k n x = DirectSum.of (fun d => gradedPart k n d) d ⟨x, hx⟩ := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    exact decomposeHom_ofWord w
  | zero => rw [map_zero]; exact (map_zero _).symm
  | add x y hx hy ihx ihy => rw [map_add, ihx, ihy, ← map_add]; rfl
  | smul r x hx ih => rw [map_smul, ih, ← DirectSum.of_smul]; rfl

/-- `A_h(n)` is graded by the number of chords: it is the direct sum of the spans of the
diagrams with `d` chords. -/
noncomputable instance gradedAlgebra : GradedAlgebra (gradedPart k n) :=
  GradedAlgebra.ofAlgHom (gradedPart k n) (decomposeHom k n)
    (algHom_ext fun c => by
      rw [AlgHom.comp_apply, decomposeHom_ι, DirectSum.coeAlgHom_of, AlgHom.id_apply])
    (fun _ x => decomposeHom_of_mem x.2)

end Grading

section StrandFree

variable (k) in
/-- The map `strandFree k j` sends the variable of the strand `i < j` to `u_ij`. -/
@[simp]
theorem strandFree_ι (j : Fin n) (i : Fin j) :
    strandFree k j (FreeAlgebra.ι k i) =
      chord k (Fin.castLE j.isLt.le i) j (Fin.ne_of_lt (Fin.lt_def.mpr i.isLt)) :=
  FreeAlgebra.lift_ι_apply _ _

/-- The extension of `strandFree k j` to the completions acts term by term. -/
@[simp]
theorem component_strandFreeCompletion (j : Fin n) (d : ℕ)
    (x : GradedCompletion (FreeAlgebra.gradedPart k (Fin j))) :
    GradedCompletion.component (gradedPart k n) d (strandFreeCompletion k j x) =
      strandFree k j (GradedCompletion.component (FreeAlgebra.gradedPart k (Fin j)) d x) :=
  GradedCompletion.component_map _ _ _ _

end StrandFree

section Restrict

variable {m : ℕ} {B : Type*} [Semiring B] [Algebra k B]

/-- The family on `n` strands obtained from a family `g` on `m` strands and a map
`φ : Fin m → Fin n`: its value at the strands `φ a`, `φ b` is `g a b`, and it vanishes as soon
as one of the two strands is not in the image of `φ`. -/
noncomputable def pullFamily (φ : Fin m → Fin n) (g : Fin m → Fin m → B) (p q : Fin n) : B :=
  match Function.partialInv φ p, Function.partialInv φ q with
  | some a, some b => g a b
  | _, _ => 0

/-- The value of the transported family at the images of two strands. -/
theorem pullFamily_apply {φ : Fin m → Fin n} (hφ : Function.Injective φ) (g : Fin m → Fin m → B)
    (a b : Fin m) : pullFamily φ g (φ a) (φ b) = g a b := by
  rw [pullFamily, Function.partialInv_left hφ, Function.partialInv_left hφ]

/-- The transported family vanishes if the first strand is not in the image. -/
theorem pullFamily_of_notMem_left {φ : Fin m → Fin n} (g : Fin m → Fin m → B) {p : Fin n}
    (hp : p ∉ Set.range φ) (q : Fin n) : pullFamily φ g p q = 0 := by
  have h : Function.partialInv φ p = none := dif_neg hp
  rw [pullFamily, h]

/-- The transported family vanishes if the second strand is not in the image. -/
theorem pullFamily_of_notMem_right {φ : Fin m → Fin n} (g : Fin m → Fin m → B) (p : Fin n)
    {q : Fin n} (hq : q ∉ Set.range φ) : pullFamily φ g p q = 0 := by
  have h : Function.partialInv φ q = none := dif_neg hq
  rw [pullFamily, h]
  split <;> first | rfl | simp_all

/-- The transported family of a symmetric family is symmetric. -/
theorem pullFamily_comm {φ : Fin m → Fin n} {g : Fin m → Fin m → B} (hg : ∀ a b, g a b = g b a)
    (p q : Fin n) : pullFamily φ g p q = pullFamily φ g q p := by
  unfold pullFamily
  rcases Function.partialInv φ p with _ | a <;> rcases Function.partialInv φ q with _ | b
  · rfl
  · rfl
  · rfl
  · exact hg a b

/-- The four-term relation for a family transported along an injective map of strands. -/
theorem pullFamily_mul_add {φ : Fin m → Fin n} (hφ : Function.Injective φ)
    {g : Fin m → Fin m → B}
    (h4T : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → g a b * (g a c + g b c) = (g a c + g b c) * g a b)
    (p q r : Fin n) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    pullFamily φ g p q * (pullFamily φ g p r + pullFamily φ g q r) =
      (pullFamily φ g p r + pullFamily φ g q r) * pullFamily φ g p q := by
  by_cases hp : p ∈ Set.range φ
  swap
  · rw [pullFamily_of_notMem_left g hp, zero_mul, mul_zero]
  by_cases hq : q ∈ Set.range φ
  swap
  · rw [pullFamily_of_notMem_right g p hq, zero_mul, mul_zero]
  by_cases hr : r ∈ Set.range φ
  swap
  · rw [pullFamily_of_notMem_right g p hr, pullFamily_of_notMem_right g q hr, add_zero,
      zero_mul, mul_zero]
  obtain ⟨a, rfl⟩ := hp
  obtain ⟨b, rfl⟩ := hq
  obtain ⟨c, rfl⟩ := hr
  rw [pullFamily_apply hφ, pullFamily_apply hφ, pullFamily_apply hφ]
  exact h4T a b c (fun h => hpq (congrArg φ h)) (fun h => hpr (congrArg φ h))
    fun h => hqr (congrArg φ h)

/-- The commutation of disjoint pairs for a family transported along an injective map of
strands. -/
theorem pullFamily_mul_comm {φ : Fin m → Fin n} (hφ : Function.Injective φ)
    {g : Fin m → Fin m → B}
    (hcomm : ∀ a b c d, a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      g a b * g c d = g c d * g a b)
    (p q r s : Fin n) (hpq : p ≠ q) (hrs : r ≠ s) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r)
    (hqs : q ≠ s) :
    pullFamily φ g p q * pullFamily φ g r s = pullFamily φ g r s * pullFamily φ g p q := by
  by_cases hp : p ∈ Set.range φ
  swap
  · rw [pullFamily_of_notMem_left g hp, zero_mul, mul_zero]
  by_cases hq : q ∈ Set.range φ
  swap
  · rw [pullFamily_of_notMem_right g p hq, zero_mul, mul_zero]
  by_cases hr : r ∈ Set.range φ
  swap
  · rw [pullFamily_of_notMem_left g hr, zero_mul, mul_zero]
  by_cases hs : s ∈ Set.range φ
  swap
  · rw [pullFamily_of_notMem_right g r hs, zero_mul, mul_zero]
  obtain ⟨a, rfl⟩ := hp
  obtain ⟨b, rfl⟩ := hq
  obtain ⟨c, rfl⟩ := hr
  obtain ⟨d, rfl⟩ := hs
  rw [pullFamily_apply hφ, pullFamily_apply hφ]
  exact hcomm a b c d (fun h => hpq (congrArg φ h)) (fun h => hrs (congrArg φ h))
    (fun h => hpr (congrArg φ h)) (fun h => hps (congrArg φ h)) (fun h => hqr (congrArg φ h))
    fun h => hqs (congrArg φ h)

/-- The algebra map out of `A_h(n)` that sends `u_{φ a, φ b}` to `g a b` and kills the chords
with an end outside the image of `φ`, for an injective map `φ` from `m` strands to `n` strands
and a symmetric family `g` on `m` strands that satisfies the two defining relations. -/
noncomputable def liftInjective (φ : Fin m → Fin n) (hφ : Function.Injective φ)
    (g : Fin m → Fin m → B) (hsymm : ∀ a b, g a b = g b a)
    (h4T : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → g a b * (g a c + g b c) = (g a c + g b c) * g a b)
    (hcomm : ∀ a b c d, a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      g a b * g c d = g c d * g a b) :
    HorizontalAlgebra k n →ₐ[k] B :=
  liftFamily (pullFamily φ g) (pullFamily_comm hsymm) (pullFamily_mul_add hφ h4T)
    (pullFamily_mul_comm hφ hcomm)

/-- The map `liftInjective φ g` sends `u_{φ a, φ b}` to `g a b`. -/
theorem liftInjective_chord (φ : Fin m → Fin n) (hφ : Function.Injective φ)
    (g : Fin m → Fin m → B) (hsymm) (h4T) (hcomm) (a b : Fin m) (h : φ a ≠ φ b) :
    liftInjective (k := k) φ hφ g hsymm h4T hcomm (chord k (φ a) (φ b) h) = g a b :=
  (liftFamily_chord _ _ _ _ _ _ h).trans (pullFamily_apply hφ g a b)

/-- The map `liftInjective φ g` kills the chords with an end outside the image of `φ`. -/
theorem liftInjective_chord_of_notMem (φ : Fin m → Fin n) (hφ : Function.Injective φ)
    (g : Fin m → Fin m → B) (hsymm) (h4T) (hcomm) (p q : Fin n) (h : p ≠ q)
    (hpq : p ∉ Set.range φ ∨ q ∉ Set.range φ) :
    liftInjective (k := k) φ hφ g hsymm h4T hcomm (chord k p q h) = 0 := by
  refine (liftFamily_chord _ _ _ _ _ _ h).trans ?_
  rcases hpq with hp | hq
  · exact pullFamily_of_notMem_left g hp q
  · exact pullFamily_of_notMem_right g p hq

variable (k) in
/-- The algebra map `A_h(n) → A_h(m)` that deletes the strands outside the image of an injective
map `φ` from `m` strands to `n` strands: it sends `u_{φ a, φ b}` to `u_ab` and kills the chords
with an end outside the image of `φ`. -/
noncomputable def restrict (φ : Fin m → Fin n) (hφ : Function.Injective φ) :
    HorizontalAlgebra k n →ₐ[k] HorizontalAlgebra k m :=
  liftInjective φ hφ (fun a b => if h : a = b then 0 else chord k a b h)
    (fun a b => by
      by_cases h : a = b
      · rw [dif_pos h, dif_pos h.symm]
      · rw [dif_neg h, dif_neg (Ne.symm h), chord_comm])
    (fun a b c hab hac hbc => by
      rw [dif_neg hab, dif_neg hac, dif_neg hbc]
      exact chord_mul_add a b c hab hac hbc)
    (fun a b c d hab hcd hac had hbc hbd => by
      rw [dif_neg hab, dif_neg hcd]
      exact chord_mul_chord_of_disjoint a b c d hab hcd hac had hbc hbd)

/-- Deleting strands sends `u_{φ a, φ b}` to `u_ab`. -/
@[simp]
theorem restrict_chord (φ : Fin m → Fin n) (hφ : Function.Injective φ) (a b : Fin m)
    (h : φ a ≠ φ b) :
    restrict k φ hφ (chord k (φ a) (φ b) h) = chord k a b fun e => h (congrArg φ e) :=
  (liftInjective_chord φ hφ _ _ _ _ a b h).trans (dif_neg fun e => h (congrArg φ e))

/-- Deleting strands kills the chords that end on a deleted strand. -/
theorem restrict_chord_of_notMem (φ : Fin m → Fin n) (hφ : Function.Injective φ) (p q : Fin n)
    (h : p ≠ q) (hpq : p ∉ Set.range φ ∨ q ∉ Set.range φ) :
    restrict k φ hφ (chord k p q h) = 0 :=
  liftInjective_chord_of_notMem φ hφ _ _ _ _ p q h hpq

/-- Deleting strands maps diagrams with `d` chords to combinations of diagrams with `d`
chords. -/
theorem restrict_mem_gradedPart (φ : Fin m → Fin n) (hφ : Function.Injective φ) {d : ℕ}
    {x : HorizontalAlgebra k n} (hx : x ∈ gradedPart k n d) :
    restrict k φ hφ x ∈ gradedPart k m d := by
  have h1 : Submodule.map (restrict k φ hφ).toLinearMap (gradedPart k n 1) ≤ gradedPart k m 1 := by
    rw [gradedPart_one, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    obtain ⟨p, q, h, rfl⟩ := Chord.exists_eq_mk c
    change restrict k φ hφ (chord k p q h) ∈ gradedPart k m 1
    by_cases hp : p ∈ Set.range φ
    swap
    · rw [restrict_chord_of_notMem φ hφ p q h (Or.inl hp)]
      exact Submodule.zero_mem _
    by_cases hq : q ∈ Set.range φ
    swap
    · rw [restrict_chord_of_notMem φ hφ p q h (Or.inr hq)]
      exact Submodule.zero_mem _
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    rw [restrict_chord]
    exact chord_mem_gradedPart_one _ _ _
  have h : ∀ e : ℕ, Submodule.map (restrict k φ hφ).toLinearMap (gradedPart k n e) ≤
      gradedPart k m e := by
    intro e
    induction e with
    | zero =>
      rw [gradedPart_zero, Submodule.map_one, gradedPart_zero]
    | succ e ih =>
      rw [gradedPart_succ k n e, Submodule.map_mul, gradedPart_succ k m e]
      exact Submodule.mul_le.mpr fun x hx y hy => Submodule.mul_mem_mul (h1 hx) (ih hy)
  exact h d (Submodule.mem_map_of_mem hx)

/-- For three distinct strands `i`, `j`, `l` the products `u_il * u_jl * u_ij` and
`u_jl * u_ij * u_il` are different, if the ring of scalars is not zero. -/
theorem chord_mul_chord_mul_chord_ne [Nontrivial k] (i j l : Fin n) (hij : i ≠ j) (hil : i ≠ l)
    (hjl : j ≠ l) :
    chord k i l hil * chord k j l hjl * chord k i j hij ≠
      chord k j l hjl * chord k i j hij * chord k i l hil := by
  intro h
  have hφ : Function.Injective ![i, j, l] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab ‹_› | exact absurd hab.symm ‹_›
  let E : Matrix (Fin 2) (Fin 2) k := Matrix.single 0 1 1
  let F : Matrix (Fin 2) (Fin 2) k := Matrix.single 1 0 1
  have hE : Commute E (E + F + (-E - F)) := by
    rw [show E + F + (-E - F) = 0 by abel]
    exact Commute.zero_right E
  have hF : Commute F (E + F + (-E - F)) := by
    rw [show E + F + (-E - F) = 0 by abel]
    exact Commute.zero_right F
  let T : HorizontalAlgebra k n →ₐ[k] Matrix (Fin 2) (Fin 2) k :=
    liftInjective ![i, j, l] hφ (threeStrandFamily E F (-E - F)) (threeStrandFamily_comm _ _ _)
      (threeStrandFamily_mul_add hE hF)
      (fun a b c d hab hcd h1 h2 h3 h4 =>
        (not_four_distinct_fin_three a b c d hab hcd h1 h2 h3 h4).elim)
  have h01 : T (chord k i j hij) = E := liftInjective_chord ![i, j, l] hφ _ _ _ _ 0 1 hij
  have h12 : T (chord k j l hjl) = F := liftInjective_chord ![i, j, l] hφ _ _ _ _ 1 2 hjl
  have h02 : T (chord k i l hil) = -E - F := liftInjective_chord ![i, j, l] hφ _ _ _ _ 0 2 hil
  have h1 := congrArg T h
  rw [map_mul, map_mul, map_mul, map_mul, h01, h12, h02] at h1
  exact single_mul_single_mul_single_ne k h1

end Restrict

section Representation

open FreeAlgebra (derivation derivation_mul derivation_ι IsLeibniz)

/-- The values at the generators of the derivation attached to the strands `p`, `q`: the
commutator `[x_p, x_q]` at `x_p`, the commutator `[x_q, x_p]` at `x_q`, and `0` elsewhere. -/
noncomputable def strandValue (k : Type*) [CommRing k] {n : ℕ} (p q c : Fin n) :
    FreeAlgebra k (Fin n) :=
  if c = p then FreeAlgebra.ι k p * FreeAlgebra.ι k q - FreeAlgebra.ι k q * FreeAlgebra.ι k p
  else if c = q then
    FreeAlgebra.ι k q * FreeAlgebra.ι k p - FreeAlgebra.ι k p * FreeAlgebra.ι k q
  else 0

/-- The value at `x_p`. -/
theorem strandValue_left (p q : Fin n) :
    strandValue k p q p =
      FreeAlgebra.ι k p * FreeAlgebra.ι k q - FreeAlgebra.ι k q * FreeAlgebra.ι k p :=
  if_pos rfl

/-- The value at `x_q`. -/
theorem strandValue_right (p q : Fin n) :
    strandValue k p q q =
      FreeAlgebra.ι k q * FreeAlgebra.ι k p - FreeAlgebra.ι k p * FreeAlgebra.ι k q := by
  by_cases h : q = p
  · subst h
    rw [strandValue_left]
  · rw [strandValue, if_neg h, if_pos rfl]

/-- The value at the variable of another strand. -/
theorem strandValue_of_ne {p q c : Fin n} (hp : c ≠ p) (hq : c ≠ q) : strandValue k p q c = 0 := by
  rw [strandValue, if_neg hp, if_neg hq]

/-- The values do not depend on the order of the two strands. -/
theorem strandValue_comm (p q : Fin n) : strandValue k p q = strandValue k q p := by
  funext c
  by_cases hp : c = p
  · subst hp
    rw [strandValue_left, strandValue_right]
  · by_cases hq : c = q
    · subst hq
      rw [strandValue_left, strandValue_right]
    · rw [strandValue_of_ne hp hq, strandValue_of_ne hq hp]

/-- The derivation of the free algebra attached to the strands `p`, `q`. -/
noncomputable def strandDerivation (k : Type*) [CommRing k] {n : ℕ} (p q : Fin n) :
    FreeAlgebra k (Fin n) →ₗ[k] FreeAlgebra k (Fin n) :=
  derivation (strandValue k p q)

/-- The derivation does not depend on the order of the two strands. -/
theorem strandDerivation_comm (p q : Fin n) : strandDerivation k p q = strandDerivation k q p := by
  rw [strandDerivation, strandDerivation, strandValue_comm]

/-- The Leibniz rule for the derivation attached to two strands. -/
theorem strandDerivation_mul (p q : Fin n) (a b : FreeAlgebra k (Fin n)) :
    strandDerivation k p q (a * b) = a * strandDerivation k p q b + strandDerivation k p q a * b :=
  derivation_mul _ a b

/-- The values of the derivation attached to two strands at the variables. -/
theorem strandDerivation_ι (p q c : Fin n) :
    strandDerivation k p q (FreeAlgebra.ι k c) = strandValue k p q c :=
  derivation_ι _ c

/-- The derivation attached to `p`, `q` commutes with the left multiplication by the variable
of another strand. -/
theorem strandDerivation_ι_mul_of_ne {p q a : Fin n} (hp : a ≠ p) (hq : a ≠ q)
    (w : FreeAlgebra k (Fin n)) :
    strandDerivation k p q (FreeAlgebra.ι k a * w) =
      FreeAlgebra.ι k a * strandDerivation k p q w := by
  rw [strandDerivation_mul, strandDerivation_ι, strandValue_of_ne hp hq, zero_mul, add_zero]

/-- The derivation attached to `p`, `q` commutes with the left multiplication by `x_p + x_q`. -/
theorem strandDerivation_add_mul (p q : Fin n) (w : FreeAlgebra k (Fin n)) :
    strandDerivation k p q ((FreeAlgebra.ι k p + FreeAlgebra.ι k q) * w) =
      (FreeAlgebra.ι k p + FreeAlgebra.ι k q) * strandDerivation k p q w := by
  rw [strandDerivation_mul, map_add, strandDerivation_ι, strandDerivation_ι, strandValue_left,
    strandValue_right]
  noncomm_ring

/-- The left multiplication by `x_p` commutes with the sum of the derivation attached to `p`,
`q` and the left multiplication by `x_q`. -/
theorem ι_mul_strandDerivation_add (p q : Fin n) (w : FreeAlgebra k (Fin n)) :
    FreeAlgebra.ι k p * (strandDerivation k p q w + FreeAlgebra.ι k q * w) =
      strandDerivation k p q (FreeAlgebra.ι k p * w) +
        FreeAlgebra.ι k q * (FreeAlgebra.ι k p * w) := by
  rw [strandDerivation_mul, strandDerivation_ι, strandValue_left]
  noncomm_ring


/-- The derivation attached to `i`, `j` kills the values of the derivation attached to a
disjoint pair of strands. -/
theorem strandDerivation_strandValue_of_ne {i j l m : Fin n} (hli : l ≠ i) (hlj : l ≠ j)
    (hmi : m ≠ i) (hmj : m ≠ j) (c : Fin n) :
    strandDerivation k i j (strandValue k l m c) = 0 := by
  have hl : strandDerivation k i j (FreeAlgebra.ι k l) = 0 := by
    rw [strandDerivation_ι, strandValue_of_ne hli hlj]
  have hm : strandDerivation k i j (FreeAlgebra.ι k m) = 0 := by
    rw [strandDerivation_ι, strandValue_of_ne hmi hmj]
  rw [strandValue]
  split_ifs
  · rw [map_sub, strandDerivation_mul, strandDerivation_mul, hl, hm]
    noncomm_ring
  · rw [map_sub, strandDerivation_mul, strandDerivation_mul, hl, hm]
    noncomm_ring
  · exact map_zero _

/-- The derivations attached to two disjoint pairs of strands commute. -/
theorem strandDerivation_comp_comm {i j l m : Fin n} (hli : l ≠ i) (hlj : l ≠ j)
    (hmi : m ≠ i) (hmj : m ≠ j) (w : FreeAlgebra k (Fin n)) :
    strandDerivation k i j (strandDerivation k l m w) =
      strandDerivation k l m (strandDerivation k i j w) := by
  have h : strandDerivation k i j ∘ₗ strandDerivation k l m -
      strandDerivation k l m ∘ₗ strandDerivation k i j = 0 := by
    refine IsLeibniz.eq_zero ((FreeAlgebra.isLeibniz_derivation _).commutator
      (FreeAlgebra.isLeibniz_derivation _)) fun c => ?_
    rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, strandDerivation_ι,
      strandDerivation_ι, strandDerivation_strandValue_of_ne hli hlj hmi hmj,
      strandDerivation_strandValue_of_ne hli.symm hmi.symm hlj.symm hmj.symm, sub_zero]
  have h' := LinearMap.congr_fun h w
  rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.zero_apply,
    sub_eq_zero] at h'
  exact h'

/-- The infinitesimal braid relation for the derivations attached to three distinct
strands. -/
theorem strandDerivation_comp_add {i j l : Fin n} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (w : FreeAlgebra k (Fin n)) :
    strandDerivation k i j (strandDerivation k i l w + strandDerivation k j l w) =
      strandDerivation k i l (strandDerivation k i j w) +
        strandDerivation k j l (strandDerivation k i j w) := by
  have h : strandDerivation k i j ∘ₗ (strandDerivation k i l + strandDerivation k j l) -
      (strandDerivation k i l + strandDerivation k j l) ∘ₗ strandDerivation k i j = 0 := by
    refine IsLeibniz.eq_zero ((FreeAlgebra.isLeibniz_derivation _).commutator
      ((FreeAlgebra.isLeibniz_derivation _).add (FreeAlgebra.isLeibniz_derivation _)))
      fun c => ?_
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply,
      strandDerivation_ι]
    have hsimp : ∀ c' : Fin n, c' = i ∨ c' = j ∨ c' = l →
        strandDerivation k i j (strandValue k i l c' + strandValue k j l c') -
          (strandDerivation k i l (strandValue k i j c') +
            strandDerivation k j l (strandValue k i j c')) = 0 := by
      rintro c' (rfl | rfl | rfl) <;>
      · simp only [strandValue_left, strandValue_right, strandValue_of_ne hij hil,
          strandValue_of_ne hil.symm hjl.symm, strandValue_of_ne hij.symm hjl, map_sub, map_add,
          map_zero, strandDerivation_mul, strandDerivation_ι]
        noncomm_ring
    by_cases hc : c = i ∨ c = j ∨ c = l
    · exact hsimp c hc
    · rw [not_or, not_or] at hc
      simp only [strandValue_of_ne hc.1 hc.2.2, strandValue_of_ne hc.2.1 hc.2.2,
        strandValue_of_ne hc.1 hc.2.1, add_zero, map_zero, sub_zero]
  have h' := LinearMap.congr_fun h w
  rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.zero_apply,
    LinearMap.add_apply, LinearMap.add_apply, sub_eq_zero] at h'
  exact h'

variable (k) in
/-- The operator on the free algebra attached to the strands `p`, `q`, for a distinguished
strand `s`: the left multiplication by `x_p` if `q = s`, by `x_q` if `p = s`, and otherwise the
derivation attached to `p`, `q`. -/
noncomputable def strandOperator (s p q : Fin n) : Module.End k (FreeAlgebra k (Fin n)) :=
  if q = s then LinearMap.mulLeft k (FreeAlgebra.ι k p)
  else if p = s then LinearMap.mulLeft k (FreeAlgebra.ι k q) else strandDerivation k p q

/-- The operator of a pair ending at the distinguished strand. -/
theorem strandOperator_right (s p : Fin n) :
    strandOperator k s p s = LinearMap.mulLeft k (FreeAlgebra.ι k p) :=
  if_pos rfl

/-- The operator of a pair starting at the distinguished strand. -/
theorem strandOperator_left (s q : Fin n) :
    strandOperator k s s q = LinearMap.mulLeft k (FreeAlgebra.ι k q) := by
  by_cases h : q = s
  · subst h
    rw [strandOperator_right]
  · rw [strandOperator, if_neg h, if_pos rfl]

/-- The operator of a pair away from the distinguished strand. -/
theorem strandOperator_of_ne {s p q : Fin n} (hp : p ≠ s) (hq : q ≠ s) :
    strandOperator k s p q = strandDerivation k p q := by
  rw [strandOperator, if_neg hq, if_neg hp]

/-- The operator does not depend on the order of the two strands. -/
theorem strandOperator_comm (s p q : Fin n) : strandOperator k s p q = strandOperator k s q p := by
  by_cases hq : q = s
  · subst hq
    rw [strandOperator_right, strandOperator_left]
  · by_cases hp : p = s
    · subst hp
      rw [strandOperator_right, strandOperator_left]
    · rw [strandOperator_of_ne hp hq, strandOperator_of_ne hq hp, strandDerivation_comm]

/-- The operators satisfy the horizontal four-term relation. -/
theorem strandOperator_mul_add (s : Fin n) {i j l : Fin n} (hij : i ≠ j) (hil : i ≠ l)
    (hjl : j ≠ l) :
    strandOperator k s i j * (strandOperator k s i l + strandOperator k s j l) =
      (strandOperator k s i l + strandOperator k s j l) * strandOperator k s i j := by
  refine LinearMap.ext fun w => ?_
  simp only [Module.End.mul_apply, LinearMap.add_apply]
  by_cases hl : l = s
  · subst hl
    rw [strandOperator_right, strandOperator_right, strandOperator_of_ne hil hjl]
    simp only [LinearMap.mulLeft_apply]
    rw [← add_mul, ← add_mul, strandDerivation_add_mul]
  · by_cases hj : j = s
    · subst hj
      rw [strandOperator_right, strandOperator_left, strandOperator_of_ne hij hl]
      simp only [LinearMap.mulLeft_apply]
      rw [ι_mul_strandDerivation_add]
    · by_cases hi : i = s
      · subst hi
        rw [strandOperator_left, strandOperator_left, strandOperator_of_ne hj hl]
        simp only [LinearMap.mulLeft_apply]
        rw [add_comm, ι_mul_strandDerivation_add, add_comm]
      · rw [strandOperator_of_ne hi hj, strandOperator_of_ne hi hl, strandOperator_of_ne hj hl]
        exact strandDerivation_comp_add hij hil hjl w

/-- The operators of two disjoint pairs of strands commute. -/
theorem strandOperator_mul_comm (s : Fin n) {i j l m : Fin n} (hil : i ≠ l) (him : i ≠ m)
    (hjl : j ≠ l) (hjm : j ≠ m) :
    strandOperator k s i j * strandOperator k s l m =
      strandOperator k s l m * strandOperator k s i j := by
  refine LinearMap.ext fun w => ?_
  simp only [Module.End.mul_apply]
  by_cases hj : j = s
  · subst hj
    rw [strandOperator_right, strandOperator_of_ne hjl.symm hjm.symm]
    exact (strandDerivation_ι_mul_of_ne hil him w).symm
  by_cases hi : i = s
  · subst hi
    rw [strandOperator_left, strandOperator_of_ne hil.symm him.symm]
    exact (strandDerivation_ι_mul_of_ne hjl hjm w).symm
  by_cases hm : m = s
  · subst hm
    rw [strandOperator_right, strandOperator_of_ne hi hj]
    exact strandDerivation_ι_mul_of_ne hil.symm hjl.symm w
  by_cases hl : l = s
  · subst hl
    rw [strandOperator_left, strandOperator_of_ne hi hj]
    exact strandDerivation_ι_mul_of_ne him.symm hjm.symm w
  rw [strandOperator_of_ne hi hj, strandOperator_of_ne hl hm]
  exact strandDerivation_comp_comm hil.symm hjl.symm him.symm hjm.symm w

variable (k) in
/-- The representation of `A_h(n)` on the free algebra on the strands attached to the strand
`s`: the chord `u_is` acts as the left multiplication by `x_i`, and a chord `u_ij` away from `s`
acts as the derivation with `x_i ↦ [x_i, x_j]`, `x_j ↦ [x_j, x_i]`. -/
noncomputable def strandRep (s : Fin n) :
    HorizontalAlgebra k n →ₐ[k] Module.End k (FreeAlgebra k (Fin n)) :=
  liftFamily (strandOperator k s) (strandOperator_comm s)
    (fun _ _ _ hij hil hjl => strandOperator_mul_add s hij hil hjl)
    (fun _ _ _ _ _ _ hil him hjl hjm => strandOperator_mul_comm s hil him hjl hjm)

/-- The representation sends `u_ij` to the operator of the pair `i`, `j`. -/
theorem strandRep_chord (s i j : Fin n) (h : i ≠ j) :
    strandRep k s (chord k i j h) = strandOperator k s i j :=
  liftFamily_chord _ _ _ _ i j h

variable (k) in
/-- The inclusion of the free algebra on the strands to the left of `j` into the free algebra
on all strands. -/
noncomputable def strandIncl (j : Fin n) : FreeAlgebra k (Fin j) →ₐ[k] FreeAlgebra k (Fin n) :=
  FreeAlgebra.lift k fun i => FreeAlgebra.ι k (Fin.castLE j.isLt.le i)

variable (k) in
/-- The algebra map from the free algebra on all strands to the free algebra on the strands to
the left of `j` that kills the variables of the other strands. -/
noncomputable def strandRetr (j : Fin n) : FreeAlgebra k (Fin n) →ₐ[k] FreeAlgebra k (Fin j) :=
  FreeAlgebra.lift k (Function.extend (Fin.castLE j.isLt.le) (FreeAlgebra.ι k) 0)

/-- Killing the variables of the other strands undoes the inclusion. -/
theorem strandRetr_strandIncl (j : Fin n) (a : FreeAlgebra k (Fin j)) :
    strandRetr k j (strandIncl k j a) = a := by
  have h : (strandRetr k j).comp (strandIncl k j) = AlgHom.id k _ := by
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    change FreeAlgebra.lift k _ (FreeAlgebra.lift k _ (FreeAlgebra.ι k i)) = FreeAlgebra.ι k i
    rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply,
      (Fin.castLE_injective j.isLt.le).extend_apply]
  exact AlgHom.congr_fun h a

/-- Under the representation attached to the strand `j`, the image of a polynomial in the
variables of the lower strands sends `1` to that polynomial. -/
theorem strandRep_strandFree_one (j : Fin n) (a : FreeAlgebra k (Fin j)) :
    strandRep k j (strandFree k j a) 1 = strandIncl k j a := by
  have h : (strandRep k j).comp (strandFree k j) =
      (Algebra.lmul k (FreeAlgebra k (Fin n))).comp (strandIncl k j) := by
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    change strandRep k j (strandFree k j (FreeAlgebra.ι k i)) =
      Algebra.lmul k _ (FreeAlgebra.lift k _ (FreeAlgebra.ι k i))
    rw [strandFree_ι, strandRep_chord, strandOperator_right, FreeAlgebra.lift_ι_apply]
    rfl
  have h' := LinearMap.congr_fun (AlgHom.congr_fun h a) 1
  rw [AlgHom.comp_apply, AlgHom.comp_apply] at h'
  rw [h']
  exact mul_one _

/-- The map `strandFree k j` is injective. -/
theorem strandFree_injective (j : Fin n) : Function.Injective (strandFree k j) := by
  intro a b hab
  have h := strandRep_strandFree_one j a
  rw [hab, strandRep_strandFree_one] at h
  rw [← strandRetr_strandIncl j a, ← strandRetr_strandIncl j b, h]

end Representation

end HorizontalAlgebra

end ChordDiagram
