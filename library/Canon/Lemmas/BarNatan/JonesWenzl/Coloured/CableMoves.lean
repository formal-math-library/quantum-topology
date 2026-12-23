import Canon.Lemmas.BarNatan.JonesWenzl.SlideSound
import Canon.Lemmas.BarNatan.JonesWenzl.FarCommutation
import Canon.Lemmas.Braid.CableRev

/-!
# Moves of cabled crossings, from those of single crossings

The complexes on `N + N` points up to homotopy equivalence form a monoid under stacking.  When the
two kinds of each crossing are inverse to one another in it and adjacent crossings satisfy the
braid relation, the crossings satisfy all the relations of the braid group, hence so do the
crossings of cables of `m` strands: the crossing of two cables is inverse to the crossing of the
other kind, and three cables satisfy the six moves of the third Reidemeister type.

## Main definitions

* `BarNatan.BddTangleComplex`: a complex of tangles on `N + N` points, bounded above.
* `BarNatan.StackClass`: these complexes up to homotopy equivalence, a monoid under stacking.
* `BarNatan.signedLetter`, `BarNatan.signedWord`: the complexes of a letter and of a word in
  crossings of both kinds.
* `BarNatan.cableLetters`: the word of a crossing of two cables.

## Main results

* `BarNatan.LetterMoves.cableUnit_mul_not`, `BarNatan.LetterMoves.cableUnit_braid`: the second
  and the third move for cables.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

open TemperleyLiebB (Diagram)

variable (R : Type) [CommRing R] (N : ℕ)

/-- A complex of tangles on `N + N` points that is bounded above. -/
abbrev BddTangleComplex :=
  {K : CochainComplex (Mat_ (ShiftedDotted R (N + N))) ℤ // boundedAbove K}

instance BddTangleComplex.instSetoid : Setoid (BddTangleComplex R N) where
  r X Y := Nonempty (HomotopyEquiv X.1 Y.1)
  iseqv := ⟨fun X => ⟨HomotopyEquiv.refl X.1⟩, fun ⟨e⟩ => ⟨e.symm⟩,
    fun ⟨e⟩ ⟨e'⟩ => ⟨e.trans e'⟩⟩

/-- The complexes of tangles on `N + N` points bounded above, up to homotopy equivalence. -/
def StackClass := Quotient (BddTangleComplex.instSetoid R N)

variable {R N}

/-- The class of a complex. -/
def StackClass.mk (X : BddTangleComplex R N) : StackClass R N := Quotient.mk _ X

/-- Two classes agree exactly when the complexes are homotopy equivalent. -/
theorem StackClass.mk_eq_mk {X Y : BddTangleComplex R N} :
    StackClass.mk X = StackClass.mk Y ↔ Nonempty (HomotopyEquiv X.1 Y.1) :=
  Quotient.eq

/-- The product of two complexes on `N + N` points, the first on top. -/
def BddTangleComplex.stack (X Y : BddTangleComplex R N) : BddTangleComplex R N :=
  ⟨stackComplex (Or.inl rfl) X.1 Y.1 X.2 Y.2, boundedAbove_stackComplex _ X.2 Y.2⟩

/-- The identity tangle on `N` strands in degree `0`. -/
def BddTangleComplex.id : BddTangleComplex R N :=
  ⟨diagramComplex R _ (Smoothing.ofDiagram (Diagram.id N)), boundedAbove_diagramComplex R _ _⟩

/-- Stacking makes the classes a monoid. -/
instance StackClass.instMonoid : Monoid (StackClass R N) where
  mul := Quotient.map₂ BddTangleComplex.stack fun X X' e Y Y' e' =>
    nonempty_homotopyEquiv_stackComplex (Or.inl rfl) X.2 Y.2 X'.2 Y'.2 e e'
  one := StackClass.mk BddTangleComplex.id
  mul_assoc := by
    rintro ⟨X⟩ ⟨Y⟩ ⟨Z⟩
    obtain ⟨e⟩ := nonempty_stackComplex_assoc (hc := Or.inl rfl) X.2 Y.2 Z.2
    exact StackClass.mk_eq_mk.2 ⟨HomotopyEquiv.ofIso e⟩
  one_mul := by
    rintro ⟨X⟩
    obtain ⟨e⟩ := nonempty_stackComplex_id_left (Or.inl rfl) X.1 BddTangleComplex.id.2 X.2
    exact StackClass.mk_eq_mk.2 ⟨HomotopyEquiv.ofIso e⟩
  mul_one := by
    rintro ⟨X⟩
    obtain ⟨e⟩ := nonempty_stackComplex_id_right (Or.inl rfl) X.1 X.2 BddTangleComplex.id.2
    exact StackClass.mk_eq_mk.2 ⟨HomotopyEquiv.ofIso e⟩

/-- The class of the identity tangle is the unit. -/
theorem StackClass.mk_id : StackClass.mk (BddTangleComplex.id (R := R) (N := N)) = 1 :=
  rfl

/-- The class of a product is the product of the classes. -/
theorem StackClass.mk_stack (X Y : BddTangleComplex R N) :
    StackClass.mk (X.stack Y) = StackClass.mk X * StackClass.mk Y :=
  rfl

variable (R)

/-- The complex of a letter: for the flag `true` the crossing of `BarNatan.crossingComplex`, in
the degrees `-1 → 0` with the shift `-1`, for the flag `false` the other crossing, in the degrees
`0 → 1` without shift, so that the vertical smoothing of either is unshifted in degree `0`. -/
def signedLetter : Fin (N - 1) × Bool → BddTangleComplex R N
  | (i, true) => ⟨signedCrossing R i (by omega) true (-1)
      (show (ComplexShape.up ℤ).Rel (-1) 0 by simp),
      boundedAbove_twoTermOf _ (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)⟩
  | (i, false) => ⟨signedCrossing R i (by omega) false 0
      (show (ComplexShape.up ℤ).Rel 0 1 by simp),
      boundedAbove_twoTermOf _ (show (ComplexShape.up ℤ).Rel 0 1 by simp)⟩

/-- The complex of a word in crossings of both kinds, the first letter on top. -/
def signedWord : List (Fin (N - 1) × Bool) → BddTangleComplex R N
  | [] => BddTangleComplex.id
  | a :: w => (signedLetter R a).stack (signedWord w)

/-- The class of a word is the product of those of its letters. -/
theorem mk_signedWord (w : List (Fin (N - 1) × Bool)) :
    StackClass.mk (signedWord R w) = (w.map fun a => StackClass.mk (signedLetter R a)).prod := by
  induction w with
  | nil => rw [signedWord, StackClass.mk_id, List.map_nil, List.prod_nil]
  | cons a w ih => rw [signedWord, StackClass.mk_stack, ih, List.map_cons, List.prod_cons]

/-- The word of the crossing of the cables `k`, `k + 1` of `m` strands, with the kind `o`. -/
def cableLetters (N m k : ℕ) (o : Bool) : List (Fin (N - 1) × Bool) :=
  (Braid.cableWord m k).filterMap fun x => if h : x < N - 1 then some (⟨x, h⟩, o) else none

variable {R}

/-- Far crossings commute. -/
theorem commute_signedLetter {i j : Fin (N - 1)} (h : (j : ℕ) + 1 < i) :
    Commute (StackClass.mk (signedLetter R (j, true)))
      (StackClass.mk (signedLetter R (i, true))) := by
  obtain ⟨e⟩ := nonempty_stackComplex_far (R := R) (sh := ComplexShape.up ℤ) (Or.inl rfl)
    (show (i : ℕ) + 1 < N by omega) (show (j : ℕ) + 1 < N by omega) (Or.inl h) true true (-1) (-1)
    (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)
    (boundedAbove_twoTermOf _ (by simp)) (boundedAbove_twoTermOf _ (by simp))
  exact StackClass.mk_eq_mk.2 ⟨HomotopyEquiv.ofIso e⟩

/-- The two moves of single crossings from which those of cables follow: the two kinds of a
crossing cancel, and adjacent crossings of the kind `true` satisfy the braid relation. -/
structure LetterMoves (R : Type) [CommRing R] (N : ℕ) : Prop where
  /-- The second move, for both orders of the two kinds. -/
  cancel : ∀ (i : Fin (N - 1)) (o : Bool),
    StackClass.mk (signedLetter R (i, o)) * StackClass.mk (signedLetter R (i, !o)) = 1
  /-- The third move, for one kind. -/
  braid : ∀ i j : Fin (N - 1), (i : ℕ) + 1 = j →
    StackClass.mk (signedLetter R (i, true)) * StackClass.mk (signedLetter R (j, true)) *
        StackClass.mk (signedLetter R (i, true)) =
      StackClass.mk (signedLetter R (j, true)) * StackClass.mk (signedLetter R (i, true)) *
        StackClass.mk (signedLetter R (j, true))

namespace LetterMoves

variable (hL : LetterMoves R N)
include hL

/-- The crossing of the kind `true` as an invertible class, `1` out of range. -/
def unit (i : ℕ) : (StackClass R N)ˣ :=
  if h : i < N - 1 then
    ⟨StackClass.mk (signedLetter R (⟨i, h⟩, true)), StackClass.mk (signedLetter R (⟨i, h⟩, false)),
      hL.cancel ⟨i, h⟩ true, hL.cancel ⟨i, h⟩ false⟩
  else 1

/-- The value of a unit in range. -/
theorem val_unit (i : Fin (N - 1)) :
    (hL.unit i : StackClass R N) = StackClass.mk (signedLetter R (i, true)) := by
  simp [unit]

/-- The value of the inverse of a unit in range. -/
theorem val_inv_unit (i : Fin (N - 1)) :
    (((hL.unit i)⁻¹ : (StackClass R N)ˣ) : StackClass R N) =
      StackClass.mk (signedLetter R (i, false)) := by
  simp [unit]

/-- The crossings satisfy the braid relations. -/
theorem rel : ArtinFamily.Rel hL.unit (N - 1) where
  comm i j hij hj := by
    refine Units.ext ?_
    have := commute_signedLetter (R := R) (i := ⟨j, hj⟩) (j := (⟨i, by omega⟩ : Fin (N - 1)))
      (show i + 1 < j by omega)
    rw [Units.val_mul, Units.val_mul, hL.val_unit ⟨i, by omega⟩, hL.val_unit ⟨j, hj⟩]
    exact this.eq
  braid i hi := by
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul,
      hL.val_unit ⟨i, by omega⟩, hL.val_unit ⟨i + 1, hi⟩]
    exact hL.braid _ _ rfl

/-- The crossing of two cables, of either kind, as an invertible class. -/
def cableUnit (m k : ℕ) (o : Bool) : (StackClass R N)ˣ :=
  bif o then ArtinFamily.cableGen hL.unit m k else (ArtinFamily.cableGen hL.unit m k)⁻¹

/-- The class of the word of a crossing of two cables. -/
theorem mk_signedWord_cableLetters {m k : ℕ} (hk : m * (k + 2) ≤ N) (o : Bool) :
    StackClass.mk (signedWord R (cableLetters N m k o)) = hL.cableUnit m k o := by
  have hM : m * (k + 2) ≤ N - 1 + 1 := by omega
  let u : ℕ → (StackClass R N)ˣ := fun i => bif o then hL.unit i else (hL.unit i)⁻¹
  have hu : ∀ i : Fin (N - 1), StackClass.mk (signedLetter R (i, o)) = (u i : StackClass R N) := by
    intro i
    cases o
    · exact (hL.val_inv_unit i).symm
    · exact (hL.val_unit i).symm
  have hlist : ∀ l : List ℕ, (∀ x ∈ l, x < N - 1) →
      ((l.filterMap fun x => if h : x < N - 1 then some ((⟨x, h⟩ : Fin (N - 1)), o) else none).map
        fun a => StackClass.mk (signedLetter R a)).prod = ((l.map u).prod : (StackClass R N)ˣ) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons x l ih =>
      have hx := hl x (List.mem_cons_self ..)
      rw [List.filterMap_cons_some (dif_pos hx), List.map_cons, List.prod_cons, List.map_cons,
        List.prod_cons, Units.val_mul, hu, ih fun y hy => hl y (List.mem_cons_of_mem _ hy)]
  rw [mk_signedWord, cableLetters,
    hlist _ fun x hx => by have := Braid.le_of_mem_cableWord hx; omega]
  congr 1
  have hprod : ∀ v : ℕ → (StackClass R N)ˣ, ArtinFamily.Rel v (N - 1) →
      ((Braid.cableWord m k).map v).prod = ArtinFamily.cableGen v m k := by
    intro v hv
    have h2 : (((Braid.cableWord m k).map fun i => (v i)⁻¹).reverse).prod =
        ArtinFamily.cableGen (fun i => (v i)⁻¹) m k := by
      rw [Braid.cableWord_eq_map_blockWord, List.map_map, ArtinFamily.prod_reverse_map_blockWord,
        ArtinFamily.cableGen_def]
      refine ArtinFamily.blockProd_congr fun i _ => ?_
      simp [ArtinFamily.shift_apply, Nat.add_comm]
    rw [hv.inv_cableGen hM] at h2
    apply inv_injective
    rw [← h2, List.prod_inv_reverse, List.map_map]
    rfl
  cases o
  · exact (hprod u hL.rel.inv).trans (hL.rel.inv_cableGen hM)
  · exact hprod u hL.rel

/-- A crossing of cables cancels the crossing of the other kind. -/
theorem cableUnit_mul_not (m k : ℕ) (o : Bool) :
    hL.cableUnit m k o * hL.cableUnit m k (!o) = 1 := by
  cases o <;> simp [cableUnit]

/-- Crossings of adjacent cables satisfy the six moves of the third type. -/
theorem cableUnit_braid {m k : ℕ} (hk : m * (k + 3) ≤ N) {a b c : Bool} (h : a = c → b = a) :
    hL.cableUnit m k a * hL.cableUnit m (k + 1) b * hL.cableUnit m k c =
      hL.cableUnit m (k + 1) c * hL.cableUnit m k b * hL.cableUnit m (k + 1) a := by
  have hr := hL.rel.cableGen_braid (m := m) (k := k) (by omega)
  revert h
  simp only [cableUnit]
  generalize ArtinFamily.cableGen hL.unit m k = A at hr ⊢
  generalize ArtinFamily.cableGen hL.unit m (k + 1) = B at hr ⊢
  intro h
  cases a <;> cases b <;> cases c <;> simp only [cond_true, cond_false] <;>
    first
    | exact absurd (h rfl) (by decide)
    | exact hr
    | skip
  · -- `A⁻¹ B⁻¹ A⁻¹ = B⁻¹ A⁻¹ B⁻¹`
    simpa only [mul_inv_rev, mul_assoc] using congrArg (·⁻¹) hr
  · -- `A⁻¹ B⁻¹ A = B A⁻¹ B⁻¹`
    calc A⁻¹ * B⁻¹ * A = A⁻¹ * B⁻¹ * (A * B * A) * A⁻¹ * B⁻¹ := by group
      _ = A⁻¹ * B⁻¹ * (B * A * B) * A⁻¹ * B⁻¹ := by rw [hr]
      _ = B * A⁻¹ * B⁻¹ := by group
  · -- `A⁻¹ B A = B A B⁻¹`
    calc A⁻¹ * B * A = A⁻¹ * (B * A * B) * B⁻¹ := by group
      _ = A⁻¹ * (A * B * A) * B⁻¹ := by rw [hr]
      _ = B * A * B⁻¹ := by group
  · -- `A B⁻¹ A⁻¹ = B⁻¹ A⁻¹ B`
    calc A * B⁻¹ * A⁻¹ = B⁻¹ * A⁻¹ * (A * B * A) * B⁻¹ * A⁻¹ := by group
      _ = B⁻¹ * A⁻¹ * (B * A * B) * B⁻¹ * A⁻¹ := by rw [hr]
      _ = B⁻¹ * A⁻¹ * B := by group
  · -- `A B A⁻¹ = B⁻¹ A B`
    calc A * B * A⁻¹ = B⁻¹ * (B * A * B) * A⁻¹ := by group
      _ = B⁻¹ * (A * B * A) * A⁻¹ := by rw [hr]
      _ = B⁻¹ * A * B := by group

end LetterMoves

end BarNatan

end
