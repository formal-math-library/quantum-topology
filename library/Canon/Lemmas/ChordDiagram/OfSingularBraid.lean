import Canon.Lemmas.ChordDiagram.Horizontal
import Canon.ChordDiagram.OfSingularBraid
import Canon.Lemmas.Braid.Vassiliev

/-!
# The chord diagram of a singular braid: basic lemmas

* Permuting the strands of horizontal chord diagrams: a permutation `π` of the `n` strands
  moves each chord, the chord joining `i` and `j` becoming the chord joining `π i` and `π j`.
  This is an action of the symmetric group on `A_h(n)` by algebra maps that preserve the number
  of chords (`ChordDiagram.HorizontalAlgebra.permute`).
* The record read along a singular braid, its values on the generators, and the resulting rules
  for the chord diagram `Braid.SingularBraidMonoid.chordDiagram`: it is trivial on braids, it
  is the chord `u_{i,i+1}` on `τ i`, and the diagram of a product `x * y` is the diagram of `x`
  stacked on the diagram of `y` with its strands permuted by the permutation of `x`. In
  particular it is multiplicative on pure singular braids, and the diagram of a singular braid
  with `d` double points has `d` chords.
-/

section

/-! ## Permuting the strands of horizontal chord diagrams -/

namespace ChordDiagram

/-- The chord joining the images under the permutation `π` of the two strands joined by the
chord `c`. -/
def Chord.permute {n : ℕ} (π : Equiv.Perm (Fin n)) (c : Chord n) : Chord n :=
  ⟨c.1.map π, fun h => c.2 ((Sym2.isDiag_map π.injective).1 h)⟩

/-- Permuting the strands by `π` sends the chord joining the strands `i` and `j` to the chord
joining the strands `π i` and `π j`. -/
@[simp]
theorem Chord.permute_mk {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n) (h : i ≠ j) :
    (Chord.mk i j h).permute π = Chord.mk (π i) (π j) fun e => h (π.injective e) :=
  rfl

/-- The identity permutation of the strands fixes every chord. -/
@[simp]
theorem Chord.permute_one {n : ℕ} (c : Chord n) : c.permute 1 = c :=
  Subtype.ext (by simp [Chord.permute])

/-- Permuting the strands by a product `π * ρ` is permuting them by `ρ` and then by `π`. -/
theorem Chord.permute_mul {n : ℕ} (π ρ : Equiv.Perm (Fin n)) (c : Chord n) :
    c.permute (π * ρ) = (c.permute ρ).permute π :=
  Subtype.ext (by simp [Chord.permute, Sym2.map_map, Equiv.Perm.coe_mul])

namespace HorizontalAlgebra

variable (k : Type*) [CommRing k] {n : ℕ}

/-- The algebra map of `A_h(n)` that permutes the strands by `π`: the chord joining `i` and `j`
goes to the chord joining `π i` and `π j`. -/
noncomputable def permute (π : Equiv.Perm (Fin n)) :
    HorizontalAlgebra k n →ₐ[k] HorizontalAlgebra k n :=
  lift (fun c => ι k (c.permute π))
    (fun i j l hij hil hjl => by
      simp only [Chord.permute_mk]
      exact ι_mul_add _ _ _ _ _ _)
    (fun i j l m hij hlm hil him hjl hjm => by
      simp only [Chord.permute_mk]
      exact ι_mul_ι_of_disjoint _ _ _ _ _ _
        (fun e => hil (π.injective e)) (fun e => him (π.injective e))
        (fun e => hjl (π.injective e)) (fun e => hjm (π.injective e)))

/-- Permuting the strands sends a chord to the permuted chord. -/
@[simp]
theorem permute_ι (π : Equiv.Perm (Fin n)) (c : Chord n) :
    permute k π (ι k c) = ι k (c.permute π) :=
  lift_ι _ _ _ c

/-- Permuting the strands by `π` sends `u_ij` to `u_{π i, π j}`. -/
@[simp]
theorem permute_chord (π : Equiv.Perm (Fin n)) (i j : Fin n) (h : i ≠ j) :
    permute k π (chord k i j h) = chord k (π i) (π j) fun e => h (π.injective e) :=
  permute_ι k π _

/-- The identity permutation does not move the diagrams. -/
@[simp]
theorem permute_one : permute k (1 : Equiv.Perm (Fin n)) = AlgHom.id k _ :=
  algHom_ext fun c => by rw [permute_ι, Chord.permute_one, AlgHom.id_apply]

/-- Permuting the strands by a product is permuting by the second factor, then by the first. -/
theorem permute_mul (π ρ : Equiv.Perm (Fin n)) :
    permute k (π * ρ) = (permute k π).comp (permute k ρ) :=
  algHom_ext fun c => by
    rw [permute_ι, AlgHom.comp_apply, permute_ι, permute_ι, Chord.permute_mul]

/-- Permuting the strands by a product, on elements. -/
theorem permute_mul_apply (π ρ : Equiv.Perm (Fin n)) (a : HorizontalAlgebra k n) :
    permute k (π * ρ) a = permute k π (permute k ρ a) := by
  rw [permute_mul, AlgHom.comp_apply]

/-- The identity permutation does not move the diagrams, on elements. -/
@[simp]
theorem permute_one_apply (a : HorizontalAlgebra k n) :
    permute k (1 : Equiv.Perm (Fin n)) a = a := by
  rw [permute_one, AlgHom.id_apply]

/-- Permuting the strands of the diagram with the list `w` of chords permutes each chord. -/
theorem permute_ofWord (π : Equiv.Perm (Fin n)) (w : List (Chord n)) :
    permute k π (ofWord k w) = ofWord k (w.map (Chord.permute π)) := by
  induction w with
  | nil => exact map_one _
  | cons c w ih => rw [List.map_cons, ofWord_cons, ofWord_cons, map_mul, permute_ι, ih]

/-- Permuting the strands preserves the number of chords. -/
theorem permute_mem_gradedPart (π : Equiv.Perm (Fin n)) {d : ℕ} {a : HorizontalAlgebra k n}
    (ha : a ∈ gradedPart k n d) : permute k π a ∈ gradedPart k n d := by
  have h : gradedPart k n d ≤ (gradedPart k n d).comap (permute k π).toLinearMap := by
    rw [gradedPart, Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, permute_ofWord]
    exact Submodule.subset_span ⟨_, by simpa using hw, rfl⟩
  exact h ha

/-- Permuting the strands is invertible: the inverse permutation undoes it. -/
theorem permute_inv_apply (π : Equiv.Perm (Fin n)) (a : HorizontalAlgebra k n) :
    permute k π⁻¹ (permute k π a) = a := by
  rw [← permute_mul_apply, inv_mul_cancel, permute_one_apply]

end HorizontalAlgebra

end ChordDiagram


end

section

/-! ## The chord diagram of a singular braid -/

namespace Braid

namespace SingularBraidMonoid

open ChordDiagram

/-- Induction from the right on singular braids: a property that holds for `1` and is preserved
by right multiplication with braids and with elementary singular braids holds for every
singular braid. -/
theorem induction_on_right {n : ℕ} {C : SingularBraidMonoid n → Prop} (x : SingularBraidMonoid n)
    (one : C 1) (braid : ∀ x b, C x → C (x * ofBraid n b)) (tau : ∀ x i, C x → C (x * τ i)) :
    C x := by
  obtain ⟨y, rfl⟩ := mk_surjective n x
  have key : ∀ x, C x → C (x * mk n y) := by
    induction y using Monoid.Coprod.induction_on with
    | inl b => intro x hx; exact braid x b hx
    | inr w =>
      induction w using FreeMonoid.inductionOn' with
      | one => intro x hx; rwa [map_one, map_one, mul_one]
      | of_mul i w ihw =>
        intro x hx
        rw [map_mul, map_mul, ← mul_assoc]
        exact ihw _ (tau x i hx)
    | mul y z ihy ihz =>
      intro x hx
      rw [map_mul, ← mul_assoc]
      exact ihz _ (ihy x hx)
  simpa using key 1 one

variable (k : Type*) [CommRing k] {n : ℕ}

/-- Reading a braid without double points permutes the strands of the record. -/
@[simp]
theorem chordRecord_ofBraid (b : BraidGroup n)
    (p : HorizontalAlgebra k n × Equiv.Perm (Fin n)) :
    (chordRecord k n (ofBraid n b)).unop p = (p.1, p.2 * BraidGroup.toPerm n b) := by
  rw [chordRecord, lift_ofBraid]
  rfl

/-- Reading the elementary singular braid `τ i` is one step `chordStep k n i`. -/
@[simp]
theorem chordRecord_τ (i : Fin (n - 1)) (p : HorizontalAlgebra k n × Equiv.Perm (Fin n)) :
    (chordRecord k n (τ i)).unop p = chordStep k n i p := by
  rw [chordRecord, lift_τ]
  rfl

/-- Reading a product `x * y` is reading `x`, then `y`. -/
theorem chordRecord_mul (x y : SingularBraidMonoid n)
    (p : HorizontalAlgebra k n × Equiv.Perm (Fin n)) :
    (chordRecord k n (x * y)).unop p = (chordRecord k n y).unop ((chordRecord k n x).unop p) := by
  rw [map_mul]
  rfl

/-- Reading the empty braid does nothing. -/
@[simp]
theorem chordRecord_one (p : HorizontalAlgebra k n × Equiv.Perm (Fin n)) :
    (chordRecord k n (1 : SingularBraidMonoid n)).unop p = p := by
  rw [map_one]
  rfl

/-- The permutation in the record after reading `x` is the initial one times the permutation
of `x`. -/
theorem chordRecord_snd (x : SingularBraidMonoid n)
    (p : HorizontalAlgebra k n × Equiv.Perm (Fin n)) :
    ((chordRecord k n x).unop p).2 = p.2 * toPerm n x := by
  induction x using induction_on generalizing p with
  | one => rw [chordRecord_one, map_one, mul_one]
  | braid b x ih =>
    rw [chordRecord_mul, ih, chordRecord_ofBraid, map_mul, toPerm_ofBraid, mul_assoc]
  | tau i x ih =>
    rw [chordRecord_mul, ih, chordRecord_τ, map_mul, toPerm_τ]
    exact mul_assoc _ _ _

/-- The chord diagram of a singular braid is the diagram in the record read from the empty
record. -/
theorem chordDiagram_eq (x : SingularBraidMonoid n) :
    chordDiagram k n x = ((chordRecord k n x).unop (1, 1)).1 :=
  rfl

/-- The diagram in the record after reading `x` from the record `(a, π)` is `a` stacked on the
chord diagram of `x` with its strands permuted by `π`. -/
theorem chordRecord_fst (x : SingularBraidMonoid n) (a : HorizontalAlgebra k n)
    (π : Equiv.Perm (Fin n)) :
    ((chordRecord k n x).unop (a, π)).1 =
      a * HorizontalAlgebra.permute k π (chordDiagram k n x) := by
  induction x using induction_on generalizing a π with
  | one =>
    rw [chordRecord_one, chordDiagram_eq, chordRecord_one, map_one, mul_one]
  | braid b x ih =>
    have h1 : chordDiagram k n (ofBraid n b * x) =
        HorizontalAlgebra.permute k (BraidGroup.toPerm n b) (chordDiagram k n x) := by
      rw [chordDiagram_eq, chordRecord_mul, chordRecord_ofBraid, ih, one_mul, one_mul]
    rw [chordRecord_mul, chordRecord_ofBraid, ih, h1, ← HorizontalAlgebra.permute_mul_apply]
  | tau i x ih =>
    have h1 : chordDiagram k n (τ i * x) =
        HorizontalAlgebra.chord k (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩
            (by simp [Fin.ext_iff]) *
          HorizontalAlgebra.permute k (BraidGroup.toPerm n (BraidGroup.σ i))
            (chordDiagram k n x) := by
      rw [chordDiagram_eq, chordRecord_mul, chordRecord_τ]
      change ((chordRecord k n x).unop (1 * _, 1 * _)).1 = _
      rw [ih, one_mul, one_mul]
      rfl
    rw [chordRecord_mul, chordRecord_τ]
    change ((chordRecord k n x).unop (a * _, π * _)).1 = _
    rw [ih, h1, map_mul, HorizontalAlgebra.permute_chord, HorizontalAlgebra.permute_mul_apply,
      mul_assoc]

/-- The chord diagram of the empty braid is the empty diagram. -/
@[simp]
theorem chordDiagram_one : chordDiagram k n (1 : SingularBraidMonoid n) = 1 := by
  rw [chordDiagram, chordRecord_one]

/-- The chord diagram of a product `x * y` is the diagram of `x` stacked on the diagram of `y`
with its strands permuted by the permutation of `x`. -/
theorem chordDiagram_mul (x y : SingularBraidMonoid n) :
    chordDiagram k n (x * y) =
      chordDiagram k n x * HorizontalAlgebra.permute k (toPerm n x) (chordDiagram k n y) := by
  have h : (chordRecord k n x).unop (1, 1) = (chordDiagram k n x, toPerm n x) :=
    Prod.ext rfl ((chordRecord_snd k x (1, 1)).trans (one_mul _))
  rw [chordDiagram, chordRecord_mul, h, chordRecord_fst]

/-- A braid without double points has the empty chord diagram. -/
@[simp]
theorem chordDiagram_ofBraid (b : BraidGroup n) : chordDiagram k n (ofBraid n b) = 1 := by
  rw [chordDiagram, chordRecord_ofBraid]

/-- The chord diagram of the elementary singular braid `τ i` is the chord `u_{i,i+1}`. -/
@[simp]
theorem chordDiagram_τ (i : Fin (n - 1)) :
    chordDiagram k n (τ i) =
      HorizontalAlgebra.chord k (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩
        (by simp [Fin.ext_iff]) := by
  rw [chordDiagram, chordRecord_τ]
  change 1 * _ = _
  rw [one_mul]
  rfl

/-- A double point `τ i` after the singular braid `x` adds, below the diagram of `x`, the chord
joining the strands that the permutation of `x` brings to the positions `i` and `i + 1`. -/
theorem chordDiagram_mul_τ (x : SingularBraidMonoid n) (i : Fin (n - 1)) :
    chordDiagram k n (x * τ i) =
      chordDiagram k n x *
        HorizontalAlgebra.chord k (toPerm n x ⟨i.val, by omega⟩)
          (toPerm n x ⟨i.val + 1, by omega⟩)
          (fun h => by simpa [Fin.ext_iff] using (toPerm n x).injective h) := by
  rw [chordDiagram_mul, chordDiagram_τ, HorizontalAlgebra.permute_chord]

/-- Multiplying a singular braid on the right by a braid does not change its chord diagram. -/
@[simp]
theorem chordDiagram_mul_ofBraid (x : SingularBraidMonoid n) (b : BraidGroup n) :
    chordDiagram k n (x * ofBraid n b) = chordDiagram k n x := by
  rw [chordDiagram_mul, chordDiagram_ofBraid, map_one, mul_one]

/-- Multiplying a singular braid on the left by a braid permutes the strands of its chord
diagram by the permutation of the braid. -/
theorem chordDiagram_ofBraid_mul (b : BraidGroup n) (x : SingularBraidMonoid n) :
    chordDiagram k n (ofBraid n b * x) =
      HorizontalAlgebra.permute k (BraidGroup.toPerm n b) (chordDiagram k n x) := by
  rw [chordDiagram_mul, chordDiagram_ofBraid, one_mul, toPerm_ofBraid]

/-- The chord diagram is multiplicative when the first factor is a pure singular braid. -/
theorem chordDiagram_mul_of_toPerm_eq_one {x : SingularBraidMonoid n} (hx : toPerm n x = 1)
    (y : SingularBraidMonoid n) :
    chordDiagram k n (x * y) = chordDiagram k n x * chordDiagram k n y := by
  rw [chordDiagram_mul, hx, HorizontalAlgebra.permute_one_apply]

/-- The chord diagram of a singular braid with `d` double points is a diagram with `d`
chords. -/
theorem chordDiagram_mem_gradedPart (x : SingularBraidMonoid n) :
    chordDiagram k n x ∈ HorizontalAlgebra.gradedPart k n x.doublePoints := by
  induction x using induction_on with
  | one =>
    rw [chordDiagram_one, doublePoints_one]
    exact SetLike.GradedOne.one_mem
  | braid b x ih =>
    rw [chordDiagram_ofBraid_mul, doublePoints_mul, doublePoints_ofBraid, zero_add]
    exact HorizontalAlgebra.permute_mem_gradedPart k _ ih
  | tau i x ih =>
    rw [chordDiagram_mul, chordDiagram_τ, doublePoints_mul, doublePoints_τ]
    exact SetLike.mul_mem_graded (HorizontalAlgebra.chord_mem_gradedPart_one _ _ _)
      (HorizontalAlgebra.permute_mem_gradedPart k _ ih)

end SingularBraidMonoid

end Braid


end
