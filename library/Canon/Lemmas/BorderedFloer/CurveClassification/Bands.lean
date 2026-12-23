/-
Glued pieces fall apart into bands along cyclic words: they are type D structures of curves.
-/
import Canon.Lemmas.BorderedFloer.CurveClassification.Pieces
import Canon.Lemmas.BorderedFloer.CurveClassification.Smoothing
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Bands

Following an end of a piece through the square and then through the handle gives a permutation of
the ends.  Each cycle, together with the reversed cycle through the other ends of the same pieces,
is a band: a cyclic word of steps whose local system is the product of the gluing matrices around
it.  Changing the bases of the strands along each band makes all gluing matrices but the last one
trivial.

## Main statements

* `BorderedFloer.CurveClassification.GluedPieces.exists_bandSystem`: every set of glued pieces
  that changes sides is a union of bands.
* `BorderedFloer.CurveClassification.GluedPieces.exists_isTypeDOfCurves`: the type D structure of
  glued pieces is the one of a collection of decorated curves.
-/

noncomputable section

namespace BorderedFloer.CurveClassification

/-! ### Change of basis -/

section BaseChange

variable {G G' : Type*} [Fintype G] [DecidableEq G] [Fintype G'] [DecidableEq G']

/-- A matrix of scalars as a matrix over the torus algebra. -/
def scalarMatrix {m n : Type*} (S : Matrix m n (ZMod 2)) : Matrix m n torusSubalgebra :=
  S.map (algebraMap (ZMod 2) torusSubalgebra)

/-- Scalar matrices multiply as matrices over the field. -/
theorem scalarMatrix_mul {l m n : Type*} [Fintype m] (S : Matrix l m (ZMod 2))
    (T : Matrix m n (ZMod 2)) : scalarMatrix (S * T) = scalarMatrix S * scalarMatrix T :=
  Matrix.map_mul

/-- The scalar matrix of the identity is the identity. -/
theorem scalarMatrix_one {n : Type*} [DecidableEq n] :
    scalarMatrix (1 : Matrix n n (ZMod 2)) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

/-- The two idempotents square to themselves. -/
theorem ι_mul_ι (i : ZMod 2) : TorusAlgebra.ι i * TorusAlgebra.ι i = TorusAlgebra.ι i := by
  refine Subtype.ext (Matrix.ext fun k l => ?_)
  rw [coe_mul_apply]
  simp only [coe_ι_apply, ite_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  split_ifs <;> rfl

/-- A matrix is compatible when the idempotents on both sides fix it. -/
theorem isCompatible_of_diagonal_mul {N : TypeD G} {N' : TypeD G'}
    {f : Matrix G G' torusSubalgebra}
    (h : Matrix.diagonal (fun a => TorusAlgebra.ι (N.idem a)) * f *
      Matrix.diagonal (fun x => TorusAlgebra.ι (N'.idem x)) = f) : N.IsCompatible N' f :=
  fun a x => by
    conv_rhs => rw [← h]
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- A change of basis that respects the idempotents gives a homotopy equivalent structure. -/
theorem exists_typeD_of_baseChange (N : TypeD G) (idem' : G' → ZMod 2)
    (S : Matrix G G' (ZMod 2)) (S' : Matrix G' G (ZMod 2))
    (hS : ∀ a x, S a x ≠ 0 → N.idem a = idem' x) (hS' : ∀ x a, S' x a ≠ 0 → idem' x = N.idem a)
    (h1 : S * S' = 1) (h2 : S' * S = 1) (δ' : Matrix G' G' torusSubalgebra)
    (hδ : scalarMatrix S' * N.δ * scalarMatrix S = δ') :
    ∃ N' : TypeD G', N'.idem = idem' ∧ N'.δ = δ' ∧ N.IsHomotopyEquivalent N' := by
  set D := Matrix.diagonal fun a => TorusAlgebra.ι (N.idem a)
  set D' := Matrix.diagonal fun x => TorusAlgebra.ι (idem' x)
  set A := scalarMatrix S
  set B := scalarMatrix S'
  have hAB : A * B = 1 := by rw [← scalarMatrix_mul, h1, scalarMatrix_one]
  have hBA : B * A = 1 := by rw [← scalarMatrix_mul, h2, scalarMatrix_one]
  have hDA : D * A = A * D' := by
    refine Matrix.ext fun a x => ?_
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : S a x = 0
    · simp [A, scalarMatrix, h]
    · rw [hS a x h]
      exact (Algebra.commutes (R := ZMod 2) (A := torusSubalgebra) _ _).symm
  have hBD : B * D = D' * B := by
    refine Matrix.ext fun x a => ?_
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : S' x a = 0
    · simp [B, scalarMatrix, h]
    · rw [← hS' x a h]
      exact Algebra.commutes (R := ZMod 2) (A := torusSubalgebra) _ _
  have hDD : D * D = D := by
    rw [Matrix.diagonal_mul_diagonal]; simp only [ι_mul_ι, D]
  have hDD' : D' * D' = D' := by
    rw [Matrix.diagonal_mul_diagonal]; simp only [ι_mul_ι, D']
  have hNδ : D * N.δ * D = N.δ := Matrix.ext fun a b => by
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact N.idem_mul_δ_mul_idem a b
  have hDd : D * N.δ = N.δ := by
    conv_lhs => rw [← hNδ]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hDD, hNδ]
  have hdD : N.δ * D = N.δ := by
    conv_lhs => rw [← hNδ]
    rw [Matrix.mul_assoc, hDD, hNδ]
  have hc : D' * δ' * D' = δ' := by
    rw [← hδ]
    calc D' * (B * N.δ * A) * D' = D' * B * N.δ * (A * D') := by simp only [Matrix.mul_assoc]
      _ = B * (D * N.δ * D) * A := by rw [← hBD, ← hDA]; simp only [Matrix.mul_assoc]
      _ = B * N.δ * A := by rw [hNδ]
  let N' : TypeD G' :=
    { idem := idem'
      δ := δ'
      idem_mul_δ_mul_idem := fun x y => by
        conv_rhs => rw [← hc]
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      δ_mul_δ := by
        rw [← hδ]
        calc B * N.δ * A * (B * N.δ * A) = B * (N.δ * (A * B) * N.δ) * A := by
              simp only [Matrix.mul_assoc]
          _ = 0 := by
            rw [hAB, Matrix.mul_one, N.δ_mul_δ, Matrix.mul_zero, Matrix.zero_mul] }
  refine ⟨N', rfl, rfl, D * A, B * D, 0, 0, isCompatible_of_diagonal_mul (N := N) (N' := N') ?_,
    isCompatible_of_diagonal_mul (N := N') (N' := N) ?_, fun a b => by simp, fun x y => by simp,
    ?_, ?_, ?_, ?_⟩
  · show D * (D * A) * D' = D * A
    rw [← Matrix.mul_assoc, hDD, hDA, Matrix.mul_assoc, hDD']
  · show D' * (B * D) * D = B * D
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hDD, hBD, ← Matrix.mul_assoc, hDD']
  · show N.δ * (D * A) + D * A * δ' = 0
    have e : N.δ * (D * A) = D * A * δ' := by
      rw [← hδ]
      calc N.δ * (D * A) = D * N.δ * A := by rw [← Matrix.mul_assoc, hdD, hDd]
        _ = D * (A * B) * N.δ * A := by rw [hAB, Matrix.mul_one]
        _ = D * A * (B * N.δ * A) := by simp only [Matrix.mul_assoc]
    rw [e]
    exact Matrix.ext fun _ _ => Subtype.ext (Matrix.ext fun _ _ => CharTwo.add_self_eq_zero _)
  · show δ' * (B * D) + B * D * N.δ = 0
    have e : δ' * (B * D) = B * D * N.δ := by
      rw [← hδ]
      calc B * N.δ * A * (B * D) = B * (N.δ * (A * B)) * D := by simp only [Matrix.mul_assoc]
        _ = B * D * N.δ := by
          rw [hAB, Matrix.mul_one, Matrix.mul_assoc, Matrix.mul_assoc, hdD, hDd]
    rw [e]
    exact Matrix.ext fun _ _ => Subtype.ext (Matrix.ext fun _ _ => CharTwo.add_self_eq_zero _)
  · show D * A * (B * D) = D + N.δ * 0 + 0 * N.δ
    calc D * A * (B * D) = D * (A * B) * D := by simp only [Matrix.mul_assoc]
      _ = _ := by simp [hAB, hDD]
  · show B * D * (D * A) = D' + δ' * 0 + 0 * δ'
    calc B * D * (D * A) = B * (D * D * A) := by simp only [Matrix.mul_assoc]
      _ = B * A * D' := by rw [hDD, hDA, Matrix.mul_assoc]
      _ = _ := by simp [hBA]

end BaseChange

/-- The outer pair of four sums may be exchanged with the inner one. -/
theorem sum_sum_comm {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (f : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans (Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ =>
      (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm))

/-! ### Ends and cycles -/

namespace GluedPieces

variable (P : GluedPieces)

/-- The same piece with its other end. -/
def flip (e : P.Piece × Bool) : P.Piece × Bool :=
  (e.1, !e.2)

/-- Flipping twice does nothing. -/
theorem flip_flip (e : P.Piece × Bool) : P.flip (P.flip e) = e := by
  simp [flip]

/-- The other end lies on the opposite side. -/
theorem side_flip (e : P.Piece × Bool) : P.side (P.flip e) = P.side e + 2 := by
  obtain ⟨h, b⟩ := e
  have : ∀ z : ZMod 2, (if z = 0 then (if (!b) then 2 else 0) else (if (!b) then 3 else 1) : Fin 4) =
      (if z = 0 then (if b then 2 else 0) else (if b then 3 else 1)) + 2 := by
    cases b <;> decide
  exact this _

/-- Going through the square and then through the handle. -/
def next : Equiv.Perm (P.Piece × Bool) where
  toFun e := P.flip (P.arc e)
  invFun e := P.arc (P.flip e)
  left_inv e := by simp only [flip_flip, P.arc_arc]
  right_inv e := by simp only [P.arc_arc, flip_flip]

/-- Flipping as a permutation. -/
def flipPerm : Equiv.Perm (P.Piece × Bool) :=
  Function.Involutive.toPerm P.flip P.flip_flip

/-- Flipping reverses the direction of travel. -/
theorem flipPerm_mul_next_mul_inv : P.flipPerm * P.next * P.flipPerm⁻¹ = P.next⁻¹ :=
  Equiv.ext fun e => by
    show P.flip (P.next (P.flip e)) = P.arc (P.flip e)
    exact P.flip_flip _

/-- Flipping maps a cycle to a cycle. -/
theorem sameCycle_flip {e e' : P.Piece × Bool} (h : P.next.SameCycle e e') :
    P.next.SameCycle (P.flip e) (P.flip e') := by
  have h' := h.conj (g := P.flipPerm)
  rw [flipPerm_mul_next_mul_inv, Equiv.Perm.sameCycle_inv] at h'
  exact h'

/-- A cycle contains no piece with both its ends. -/
theorem not_sameCycle_flip (hP : P.ChangesSides) (e : P.Piece × Bool) :
    ¬ P.next.SameCycle e (P.flip e) := by
  rintro ⟨n, hn⟩
  have key : ∀ (m : ℤ) (x : P.Piece × Bool),
      P.flip ((P.next ^ m) x) = (P.next ^ (-m)) (P.flip x) := fun m x => by
    have h : P.flipPerm * P.next ^ m * P.flipPerm⁻¹ = P.next ^ (-m) := by
      rw [← conj_zpow, flipPerm_mul_next_mul_inv, inv_zpow, zpow_neg]
    rw [← h]
    show _ = P.flip ((P.next ^ m) (P.flip (P.flip x)))
    rw [P.flip_flip]
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' n
  · have h : P.flip ((P.next ^ m) e) = (P.next ^ m) e := by
      rw [key, ← hn, ← Equiv.Perm.mul_apply, ← zpow_add]
      congr 2; ring
    have := congrArg Prod.snd h
    simp [flip] at this
  · have h : P.flip ((P.next ^ m) e) = P.next ((P.next ^ m) e) := by
      rw [key, ← hn, ← Equiv.Perm.mul_apply, ← zpow_add, ← Equiv.Perm.mul_apply, ← zpow_one_add]
      congr 2; ring
    have h' : P.flip (P.flip ((P.next ^ m) e)) = P.flip (P.flip (P.arc ((P.next ^ m) e))) :=
      congrArg P.flip h
    rw [P.flip_flip, P.flip_flip] at h'
    exact hP ((P.next ^ m) e) (congrArg P.side h').symm

/-- The ends met on the way from a given one. -/
def walk (e : P.Piece × Bool) : ℕ → P.Piece × Bool
  | 0 => e
  | n + 1 => P.flip (P.arc (walk e n))

/-- The ends met are the images under the powers of the permutation. -/
theorem walk_eq_iterate (e : P.Piece × Bool) (n : ℕ) : P.walk e n = P.next^[n] e := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; rfl

/-- Bands: starting ends and lengths, every piece on exactly one band. -/
structure BandSystem where
  /-- The number of bands. -/
  count : ℕ
  /-- One less than the number of steps of a band. -/
  last : Fin count → ℕ
  /-- The first end of a band. -/
  start : Fin count → P.Piece × Bool
  /-- A band closes up. -/
  walk_succ_last : ∀ c, P.walk (start c) (last c + 1) = start c
  /-- Every piece is passed exactly once. -/
  bijective : Function.Bijective
    fun x : (c : Fin count) × Fin (last c + 1) => (P.walk (start x.1) x.2).1

/-- Glued pieces that change sides are a union of bands. -/
theorem exists_bandSystem (hP : P.ChangesSides) : Nonempty P.BandSystem := by
  classical
  let s : Setoid P.Piece :=
    { r := fun h h' => ∃ b, P.next.SameCycle (h, false) (h', b)
      iseqv :=
        { refl := fun h => ⟨false, Equiv.Perm.SameCycle.refl _ _⟩
          symm := by
            rintro h h' ⟨b, hb⟩
            cases b
            · exact ⟨false, hb.symm⟩
            · exact ⟨true, (P.sameCycle_flip hb).symm⟩
          trans := by
            rintro h h' h'' ⟨b, hb⟩ ⟨b', hb'⟩
            cases b
            · exact ⟨b', hb.trans hb'⟩
            · exact ⟨!b', hb.trans (P.sameCycle_flip hb')⟩ } }
  let q : Fin (Fintype.card (Quotient s)) ≃ Quotient s := (Fintype.equivFin _).symm
  let e₀ : Fin (Fintype.card (Quotient s)) → P.Piece × Bool := fun c => ((q c).out, false)
  let m : Fin (Fintype.card (Quotient s)) → ℕ := fun c => Function.minimalPeriod P.next (e₀ c)
  have hm : ∀ c, 0 < m c := fun c => Function.minimalPeriod_pos_of_mem_periodicPts
    (Function.Injective.mem_periodicPts P.next.injective _)
  refine ⟨⟨Fintype.card (Quotient s), fun c => m c - 1, e₀, fun c => ?_, ?_, ?_⟩⟩
  · rw [walk_eq_iterate, show m c - 1 + 1 = m c from by have := hm c; omega]
    exact Function.iterate_minimalPeriod
  · rintro ⟨c, i⟩ ⟨c', i'⟩ h
    simp only [walk_eq_iterate] at h
    have hr : ∀ (c) (n : ℕ), P.next.SameCycle (e₀ c) (P.next^[n] (e₀ c)) := fun c n =>
      ⟨n, by rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]⟩
    have hq : ∀ (c) (n : ℕ), Quotient.mk s (P.next^[n] (e₀ c)).1 = q c := fun c n => by
      refine (Quotient.sound ?_).trans (Quotient.out_eq (q c))
      exact s.iseqv.symm ⟨_, hr c n⟩
    obtain rfl : c = c' := q.injective (by rw [← hq c i, h, hq])
    have hb : P.next^[(i : ℕ)] (e₀ c) = P.next^[(i' : ℕ)] (e₀ c) := by
      refine Prod.ext h ?_
      by_contra hne
      refine P.not_sameCycle_flip hP _ (((hr c i).symm.trans (hr c i')).trans ?_)
      rw [show P.flip (P.next^[(i : ℕ)] (e₀ c)) = P.next^[(i' : ℕ)] (e₀ c) from
        Prod.ext h (by revert hne; simp only [flip];
                       cases (P.next^[(i : ℕ)] (e₀ c)).2 <;>
                         cases (P.next^[(i' : ℕ)] (e₀ c)).2 <;> simp)]
    have hlt : ∀ j : Fin (m c - 1 + 1), (j : ℕ) < m c := fun j => by
      have := hm c; omega
    obtain rfl : i = i' :=
      Fin.ext (Function.iterate_injOn_Iio_minimalPeriod (hlt i) (hlt i') hb)
    rfl
  · intro h
    obtain ⟨b, hb⟩ : ∃ b, P.next.SameCycle (e₀ (q.symm (Quotient.mk s h))) (h, b) := by
      simp only [e₀, Equiv.apply_symm_apply]
      exact Quotient.exact (Quotient.out_eq (Quotient.mk s h))
    obtain ⟨n, hn⟩ := hb.exists_nat_pow_eq
    refine ⟨⟨q.symm (Quotient.mk s h), ⟨n % m (q.symm (Quotient.mk s h)), ?_⟩⟩, ?_⟩
    · have := Nat.mod_lt n (hm (q.symm (Quotient.mk s h)))
      have := hm (q.symm (Quotient.mk s h))
      omega
    · simp only [walk_eq_iterate, m, Function.iterate_mod_minimalPeriod_eq]
      rw [Equiv.Perm.iterate_eq_pow, hn]

/-! ### Gluing matrices -/

/-- The gluing back along the arc of an end, with the columns of that end. -/
def glueBack (e : P.Piece × Bool) :
    Matrix (Fin (P.width (P.arc e).1)) (Fin (P.width e.1)) (ZMod 2) :=
  fun l j => P.glue (P.arc e) l (Fin.cast (by rw [P.arc_arc]) j)

/-- Gluing and gluing back is the identity. -/
theorem glue_mul_glueBack (e : P.Piece × Bool) : P.glue e * P.glueBack e = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  exact P.glue_mul_glue e i j

/-- The gluing matrices of equal ends agree. -/
theorem glue_congr {e e' : P.Piece × Bool} (h : e' = e) (l : Fin (P.width e'.1))
    (j : Fin (P.width (P.arc e').1)) :
    P.glue e' l j = P.glue e (Fin.cast (by rw [h]) l) (Fin.cast (by rw [h]) j) := by
  subst h; rfl

/-- Summing over the strands of the arc of an arc is summing over the strands of the end. -/
theorem sum_glue_arc {M : Type*} [AddCommMonoid M] [Module (ZMod 2) M] (e : P.Piece × Bool)
    (f : ∀ h, Fin (P.width h) → M) (m : Fin (P.width (P.arc e).1)) :
    ∑ l, P.glue (P.arc e) m l • f (P.arc (P.arc e)).1 l =
      ∑ l, P.glueBack e m l • f e.1 l := by
  have hf : ∀ (h h' : P.Piece) (hh : h = h') (l : Fin (P.width h)),
      f h' (Fin.cast (congrArg P.width hh) l) = f h l := by
    rintro h _ rfl l; rfl
  have he : (P.arc (P.arc e)).1 = e.1 := by rw [P.arc_arc]
  refine Fintype.sum_equiv (finCongr (congrArg P.width he)) _ _ fun l => ?_
  simp [glueBack, hf _ _ he]

/-- Gluing back and gluing is the identity. -/
theorem glueBack_mul_glue (e : P.Piece × Bool) : P.glueBack e * P.glue e = 1 := by
  ext i j
  rw [← P.glue_mul_glue (P.arc e) i j, Matrix.mul_apply]
  refine Fintype.sum_equiv (finCongr (by rw [P.arc_arc])) _ _ fun l => ?_
  rw [P.glue_congr (P.arc_arc e)]
  simp [glueBack]

/-- Transport from the first piece of a walk to its `n`-th one. -/
def transport (e : P.Piece × Bool) :
    ∀ n, Matrix (Fin (P.width e.1)) (Fin (P.width (P.walk e n).1)) (ZMod 2)
  | 0 => (1 : Matrix (Fin (P.width e.1)) (Fin (P.width e.1)) (ZMod 2))
  | n + 1 => transport e n * P.glue (P.walk e n)

/-- The inverse transport. -/
def transportInv (e : P.Piece × Bool) :
    ∀ n, Matrix (Fin (P.width (P.walk e n).1)) (Fin (P.width e.1)) (ZMod 2)
  | 0 => (1 : Matrix (Fin (P.width e.1)) (Fin (P.width e.1)) (ZMod 2))
  | n + 1 => P.glueBack (P.walk e n) * transportInv e n

/-- Transport followed by its inverse is the identity. -/
theorem transport_mul_transportInv (e : P.Piece × Bool) (n : ℕ) :
    P.transport e n * P.transportInv e n = 1 := by
  induction n with
  | zero => exact Matrix.one_mul (1 : Matrix (Fin (P.width e.1)) (Fin (P.width e.1)) (ZMod 2))
  | succ n ih =>
    show P.transport e n * P.glue (P.walk e n) * (P.glueBack (P.walk e n) * P.transportInv e n) = 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (P.glue _), glue_mul_glueBack, Matrix.one_mul, ih]

/-- Inverse transport followed by transport is the identity. -/
theorem transportInv_mul_transport (e : P.Piece × Bool) (n : ℕ) :
    P.transportInv e n * P.transport e n = 1 := by
  induction n with
  | zero => exact Matrix.one_mul (1 : Matrix (Fin (P.width e.1)) (Fin (P.width e.1)) (ZMod 2))
  | succ n ih =>
    show P.glueBack (P.walk e n) * P.transportInv e n * (P.transport e n * P.glue (P.walk e n)) = 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (P.transportInv e n), ih, Matrix.one_mul]
    exact glueBack_mul_glue P _

end GluedPieces

namespace GluedPieces.BandSystem

variable {P : GluedPieces} (B : P.BandSystem)

/-- The places on the bands. -/
abbrev Place : Type :=
  (c : Fin B.count) × Fin (B.last c + 1)

/-- The piece at a place. -/
def piece (p : B.Place) : P.Piece :=
  (P.walk (B.start p.1) p.2).1

/-- The basis along the bands: a place with a vector at the start of its band. -/
abbrev Gen : Type :=
  (c : Fin B.count) × (Fin (B.last c + 1) × Fin (P.width (B.start c).1))

/-- The place of a basis element. -/
def place (x : B.Gen) : B.Place :=
  ⟨x.1, x.2.1⟩

/-- The word of a band: the step that enters the square through the side of an end. -/
def word (c : Fin B.count) (i : Fin (B.last c + 1)) : ZMod 4 :=
  ((P.side (P.walk (B.start c) i)).val : ZMod 4) + 1

/-- The next end on a band, counted cyclically. -/
theorem walk_succ (c : Fin B.count) (i : Fin (B.last c + 1)) :
    P.walk (B.start c) ((i + 1 : Fin (B.last c + 1)) : ℕ) = P.walk (B.start c) ((i : ℕ) + 1) := by
  rcases eq_or_ne i (Fin.last _) with rfl | h
  · simp only [Fin.last_add_one, Fin.val_zero, Fin.val_last, B.walk_succ_last]
    rfl
  · rw [Fin.val_add_one, if_neg h]

/-- The side where an arc leaves is opposite to the next side of entry. -/
theorem side_arc (c : Fin B.count) (i : Fin (B.last c + 1)) :
    P.side (P.arc (P.walk (B.start c) i)) = P.side (P.walk (B.start c) (i + 1 : Fin _)) + 2 := by
  rw [B.walk_succ, ← P.side_flip]
  show _ = P.side (P.flip (P.flip _))
  rw [P.flip_flip]

/-- The side of entry is read off the word. -/
theorem word_add_three (c : Fin B.count) (i : Fin (B.last c + 1)) :
    (B.word c i + 3).val = (P.side (P.walk (B.start c) i)).val := by
  unfold word
  generalize P.side _ = k
  revert k; decide

/-- The side of exit is read off the next letter. -/
theorem word_succ_add_one (c : Fin B.count) (i : Fin (B.last c + 1)) :
    (B.word c (i + 1) + 1).val = (P.side (P.arc (P.walk (B.start c) i))).val := by
  rw [side_arc, word]
  generalize P.side _ = k
  revert k; decide

/-- The word of a band is reduced when the arcs change sides. -/
theorem isReducedWord_word (hP : P.ChangesSides) (c : Fin B.count) :
    IsReducedWord (B.word c) := fun i h => by
  refine hP (P.walk (B.start c) i) (Fin.ext ?_)
  rw [← B.word_add_three, ← B.word_succ_add_one, h]
  congr 1
  generalize B.word c i = z
  revert z; decide

/-- The basis change to the strands. -/
def toStrand : Matrix B.Gen P.Strand (ZMod 2) := fun x a =>
  if h : B.piece (B.place x) = a.1 then
    P.transport (B.start x.1) x.2.1 x.2.2 (Fin.cast (congrArg P.width h.symm) a.2)
  else 0

/-- The basis change from the strands. -/
def ofStrand : Matrix P.Strand B.Gen (ZMod 2) := fun a y =>
  if h : B.piece (B.place y) = a.1 then
    P.transportInv (B.start y.1) y.2.1 (Fin.cast (congrArg P.width h.symm) a.2) y.2.2
  else 0

/-- The columns of the identity at a place of a band. -/
def atPlace (c : Fin B.count) (i : Fin (B.last c + 1)) :
    Matrix B.Gen (Fin (P.width (B.start c).1)) (ZMod 2) :=
  fun x u => if x = ⟨c, i, u⟩ then 1 else 0

/-- The rows of the identity at a place of a band. -/
def atPlaceRows (c : Fin B.count) (i : Fin (B.last c + 1)) :
    Matrix (Fin (P.width (B.start c).1)) B.Gen (ZMod 2) :=
  fun u x => if x = ⟨c, i, u⟩ then 1 else 0

/-- A place off the piece has no entry in the basis change. -/
theorem toStrand_eq_zero {x : B.Gen} {a : P.Strand} (h : B.piece (B.place x) ≠ a.1) :
    B.toStrand x a = 0 :=
  dif_neg h

/-- A place off the piece has no entry in the inverse basis change. -/
theorem ofStrand_eq_zero {a : P.Strand} {y : B.Gen} (h : B.piece (B.place y) ≠ a.1) :
    B.ofStrand a y = 0 :=
  dif_neg h

/-- The basis change restricted to the strands of a piece. -/
def intoPiece (h : P.Piece) : Matrix B.Gen (Fin (P.width h)) (ZMod 2) :=
  fun x m => B.toStrand x ⟨h, m⟩

/-- The inverse basis change restricted to the strands of a piece. -/
def outOfPiece (h : P.Piece) : Matrix (Fin (P.width h)) B.Gen (ZMod 2) :=
  fun m y => B.ofStrand ⟨h, m⟩ y

/-- On the strands of a place the basis change is the transport. -/
theorem intoPiece_walk (c : Fin B.count) (i : Fin (B.last c + 1)) :
    B.intoPiece (P.walk (B.start c) i).1 = B.atPlace c i * P.transport (B.start c) i := by
  ext ⟨c', j, v⟩ m
  rw [Matrix.mul_apply]
  by_cases h : (⟨c', j⟩ : B.Place) = ⟨c, i⟩
  · obtain ⟨rfl, hij⟩ := Sigma.mk.inj h
    obtain rfl := eq_of_heq hij
    rw [Finset.sum_eq_single v (fun u _ hu => by simp [atPlace, Ne.symm hu]) (by simp)]
    simp [intoPiece, toStrand, atPlace, place, piece]
  · have hp : B.piece ⟨c', j⟩ ≠ (P.walk (B.start c) i).1 := fun he => h (B.bijective.1 he)
    rw [intoPiece, B.toStrand_eq_zero (x := ⟨c', j, v⟩) (a := ⟨_, m⟩) hp, Finset.sum_eq_zero]
    intro u _
    have hu : (⟨c', j, v⟩ : B.Gen) ≠ ⟨c, i, u⟩ := fun he => h (congrArg B.place he)
    simp [atPlace, hu]

/-- On the strands of a place the inverse basis change is the inverse transport. -/
theorem outOfPiece_walk (c : Fin B.count) (i : Fin (B.last c + 1)) :
    B.outOfPiece (P.walk (B.start c) i).1 =
      P.transportInv (B.start c) i * B.atPlaceRows c i := by
  ext m ⟨c', j, v⟩
  rw [Matrix.mul_apply]
  by_cases h : (⟨c', j⟩ : B.Place) = ⟨c, i⟩
  · obtain ⟨rfl, hij⟩ := Sigma.mk.inj h
    obtain rfl := eq_of_heq hij
    rw [Finset.sum_eq_single v (fun u _ hu => by simp [atPlaceRows, Ne.symm hu]) (by simp)]
    simp [outOfPiece, ofStrand, atPlaceRows, place, piece]
  · have hp : B.piece ⟨c', j⟩ ≠ (P.walk (B.start c) i).1 := fun he => h (B.bijective.1 he)
    rw [outOfPiece, B.ofStrand_eq_zero (y := ⟨c', j, v⟩) (a := ⟨_, m⟩) hp, Finset.sum_eq_zero]
    intro u _
    have hu : (⟨c', j, v⟩ : B.Gen) ≠ ⟨c, i, u⟩ := fun he => h (congrArg B.place he)
    simp [atPlaceRows, hu]

/-- The rows of the basis change at a place. -/
theorem atPlaceRows_mul_intoPiece (c : Fin B.count) (i : Fin (B.last c + 1)) (h : P.Piece) :
    B.atPlaceRows c i * B.intoPiece h =
      Matrix.of fun v m => B.toStrand ⟨c, i, v⟩ ⟨h, m⟩ := by
  ext v m
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨c, i, v⟩
    (fun x _ hx => by simp [atPlaceRows, hx]) (by simp)]
  simp [atPlaceRows, intoPiece]

/-- The basis change followed by its inverse is the identity. -/
theorem toStrand_mul_ofStrand : B.toStrand * B.ofStrand = 1 := by
  have key : ∀ x y, (B.toStrand * B.ofStrand) x y =
      ∑ h, (B.intoPiece h * B.outOfPiece h) x y := fun x y => by
    simp [Matrix.mul_apply, Fintype.sum_sigma, intoPiece, outOfPiece]
  ext x y
  obtain ⟨c, i, v⟩ := x
  rw [key, Finset.sum_eq_single (P.walk (B.start c) i).1 (fun h _ hne => ?_) (by simp)]
  · rw [intoPiece_walk, outOfPiece_walk, Matrix.mul_assoc, ← Matrix.mul_assoc (P.transport _ _),
      P.transport_mul_transportInv, Matrix.one_mul, Matrix.mul_apply,
      Finset.sum_eq_single v (fun u _ hu => by simp [atPlace, Ne.symm hu]) (by simp)]
    simp [atPlace, atPlaceRows, Matrix.one_apply, eq_comm]
  · rw [Matrix.mul_apply, Finset.sum_eq_zero]
    intro m _
    rw [intoPiece, B.toStrand_eq_zero (by simpa [place, piece] using hne.symm), zero_mul]

/-- The inverse basis change followed by the basis change is the identity. -/
theorem ofStrand_mul_toStrand : B.ofStrand * B.toStrand = 1 := by
  ext a b
  obtain ⟨h, l⟩ := a
  obtain ⟨h', m⟩ := b
  obtain ⟨⟨c, i⟩, rfl⟩ := B.bijective.2 h
  have key : (B.outOfPiece (P.walk (B.start c) i).1 * B.intoPiece h') l m =
      (B.ofStrand * B.toStrand) ⟨(P.walk (B.start c) i).1, l⟩ ⟨h', m⟩ := rfl
  rw [← key, outOfPiece_walk, Matrix.mul_assoc, atPlaceRows_mul_intoPiece]
  by_cases hh : (P.walk (B.start c) i).1 = h'
  · subst hh
    have e : (Matrix.of fun v m => B.toStrand ⟨c, i, v⟩ ⟨(P.walk (B.start c) i).1, m⟩ :
        Matrix _ _ (ZMod 2)) = P.transport (B.start c) i := by
      ext v m; simp [toStrand, place, piece]
    rw [e, P.transportInv_mul_transport]
    simp [Matrix.one_apply]
  · rw [Matrix.one_apply_ne (fun he => hh (congrArg Sigma.fst he)), Matrix.mul_apply,
      Finset.sum_eq_zero]
    intro v _
    rw [Matrix.of_apply, B.toStrand_eq_zero (by simpa [place, piece] using hh), mul_zero]

/-- Transport to the end of a band, read at its start: the monodromy. -/
def monodromy (c : Fin B.count) :
    Matrix (Fin (P.width (B.start c).1)) (Fin (P.width (B.start c).1)) (ZMod 2) :=
  (P.transport (B.start c) (B.last c + 1)).submatrix id
    (finCongr (congrArg P.width (congrArg Prod.fst (B.walk_succ_last c).symm)))

/-- The inverse monodromy. -/
def monodromyInv (c : Fin B.count) :
    Matrix (Fin (P.width (B.start c).1)) (Fin (P.width (B.start c).1)) (ZMod 2) :=
  (P.transportInv (B.start c) (B.last c + 1)).submatrix
    (finCongr (congrArg P.width (congrArg Prod.fst (B.walk_succ_last c).symm))) id

/-- The local system of a band, in the convention of `wordArrows`. -/
def localSystem (c : Fin B.count) : GL (Fin (P.width (B.start c).1)) (ZMod 2) where
  val := (B.monodromy c).transpose
  inv := (B.monodromyInv c).transpose
  val_inv := by
    rw [← Matrix.transpose_mul, monodromy, monodromyInv, ← Matrix.submatrix_mul _ _ _ id _
      Function.bijective_id, transportInv_mul_transport, Matrix.submatrix_one_equiv,
      Matrix.transpose_one]
  inv_val := by
    rw [← Matrix.transpose_mul, monodromy, monodromyInv, Matrix.submatrix_mul_equiv,
      transport_mul_transportInv, Matrix.submatrix_one _ Function.injective_id,
      Matrix.transpose_one]

/-- The coefficient of the arc after a place, read forwards. -/
def forwardCoeff (c : Fin B.count) (i : Fin (B.last c + 1)) :
    Matrix (Fin (P.width (B.start c).1)) (Fin (P.width (B.start c).1)) (ZMod 2) :=
  if i = Fin.last _ then B.monodromy c else 1

/-- The coefficient of the arc after a place, read backwards. -/
def backwardCoeff (c : Fin B.count) (i : Fin (B.last c + 1)) :
    Matrix (Fin (P.width (B.start c).1)) (Fin (P.width (B.start c).1)) (ZMod 2) :=
  if i = Fin.last _ then B.monodromyInv c else 1

/-- Restricting to equal pieces gives equal matrices up to renaming the strands. -/
theorem intoPiece_congr {h h' : P.Piece} (e : h = h') :
    B.intoPiece h = (B.intoPiece h').submatrix id (finCongr (congrArg P.width e)) := by
  subst e; rfl

/-- The same for the inverse basis change. -/
theorem outOfPiece_congr {h h' : P.Piece} (e : h = h') :
    B.outOfPiece h = (B.outOfPiece h').submatrix (finCongr (congrArg P.width e)) id := by
  subst e; rfl

/-- At the start of a band the inverse basis change is the identity. -/
theorem outOfPiece_start (c : Fin B.count) :
    B.outOfPiece (B.start c).1 = B.atPlaceRows c 0 :=
  (B.outOfPiece_walk c 0).trans (Matrix.one_mul _)

/-- At the start of a band the basis change is the identity. -/
theorem intoPiece_start (c : Fin B.count) : B.intoPiece (B.start c).1 = B.atPlace c 0 :=
  (B.intoPiece_walk c 0).trans (Matrix.mul_one _)

/-- Transport through an arc, read in the basis of the next place. -/
theorem transport_succ_mul_outOfPiece (c : Fin B.count) (t : Fin (B.last c + 1)) :
    P.transport (B.start c) ((t : ℕ) + 1) * B.outOfPiece (P.walk (B.start c) ((t : ℕ) + 1)).1 =
      B.forwardCoeff c t * B.atPlaceRows c (t + 1) := by
  rcases eq_or_ne t (Fin.last _) with rfl | ht
  · have e : (P.walk (B.start c) (B.last c + 1)).1 = (B.start c).1 :=
      congrArg Prod.fst (B.walk_succ_last c)
    rw [forwardCoeff, if_pos rfl, Fin.last_add_one]
    simp only [Fin.val_last]
    rw [B.outOfPiece_congr e, outOfPiece_start]
    ext v y
    rw [monodromy, Matrix.mul_apply, Matrix.mul_apply]
    exact Fintype.sum_equiv (finCongr (congrArg P.width e)) _ _ fun l => by
      simp [Matrix.submatrix_apply]
  · have hs : ((t + 1 : Fin _) : ℕ) = (t : ℕ) + 1 := by rw [Fin.val_add_one, if_neg ht]
    rw [forwardCoeff, if_neg ht, Matrix.one_mul, ← hs, outOfPiece_walk, ← Matrix.mul_assoc,
      P.transport_mul_transportInv, Matrix.one_mul]

/-- Inverse transport through an arc, read in the basis of the next place. -/
theorem intoPiece_mul_transportInv_succ (c : Fin B.count) (t : Fin (B.last c + 1)) :
    B.intoPiece (P.walk (B.start c) ((t : ℕ) + 1)).1 * P.transportInv (B.start c) ((t : ℕ) + 1) =
      B.atPlace c (t + 1) * B.backwardCoeff c t := by
  rcases eq_or_ne t (Fin.last _) with rfl | ht
  · have e : (P.walk (B.start c) (B.last c + 1)).1 = (B.start c).1 :=
      congrArg Prod.fst (B.walk_succ_last c)
    rw [backwardCoeff, if_pos rfl, Fin.last_add_one]
    simp only [Fin.val_last]
    rw [B.intoPiece_congr e, intoPiece_start]
    ext y v
    rw [monodromyInv, Matrix.mul_apply, Matrix.mul_apply]
    exact Fintype.sum_equiv (finCongr (congrArg P.width e)) _ _ fun l => by
      simp [Matrix.submatrix_apply]
  · have hs : ((t + 1 : Fin _) : ℕ) = (t : ℕ) + 1 := by rw [Fin.val_add_one, if_neg ht]
    rw [backwardCoeff, if_neg ht, Matrix.mul_one, ← hs, intoPiece_walk, Matrix.mul_assoc,
      P.transport_mul_transportInv, Matrix.mul_one]

/-- The entries of a matrix between two places of a band. -/
theorem atPlace_mul_mul_atPlaceRows_apply (c : Fin B.count) (a b : Fin (B.last c + 1))
    (M : Matrix (Fin (P.width (B.start c).1)) (Fin (P.width (B.start c).1)) (ZMod 2))
    (x y : B.Gen) :
    (B.atPlace c a * M * B.atPlaceRows c b) x y =
      ∑ v, ∑ u, if x = ⟨c, a, v⟩ ∧ y = ⟨c, b, u⟩ then M v u else 0 := by
  simp only [Matrix.mul_apply, Finset.sum_mul, atPlace, atPlaceRows]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  by_cases h1 : x = ⟨c, a, v⟩ <;> by_cases h2 : y = ⟨c, b, u⟩ <;>
    simp [h1, h2]

/-- The forward arc of a place. -/
theorem forward_term (c : Fin B.count) (t : Fin (B.last c + 1)) :
    B.intoPiece (P.walk (B.start c) t).1 * P.glue (P.walk (B.start c) t) *
        B.outOfPiece (P.arc (P.walk (B.start c) t)).1 =
      B.atPlace c t * B.forwardCoeff c t * B.atPlaceRows c (t + 1) := by
  have hb : P.transport (B.start c) t * P.glue (P.walk (B.start c) t) *
      B.outOfPiece (P.arc (P.walk (B.start c) t)).1 =
        B.forwardCoeff c t * B.atPlaceRows c (t + 1) := B.transport_succ_mul_outOfPiece c t
  rw [intoPiece_walk, Matrix.mul_assoc (B.atPlace c t), Matrix.mul_assoc (B.atPlace c t), hb,
    Matrix.mul_assoc]

/-- The backward arc of a place. -/
theorem backward_term (c : Fin B.count) (t : Fin (B.last c + 1)) :
    B.intoPiece (P.arc (P.walk (B.start c) t)).1 * P.glue (P.arc (P.walk (B.start c) t)) *
        B.outOfPiece (P.arc (P.arc (P.walk (B.start c) t))).1 =
      B.atPlace c (t + 1) * B.backwardCoeff c t * B.atPlaceRows c t := by
  have hb : B.intoPiece (P.arc (P.walk (B.start c) t)).1 *
      (P.glueBack (P.walk (B.start c) t) * P.transportInv (B.start c) t) =
        B.atPlace c (t + 1) * B.backwardCoeff c t := B.intoPiece_mul_transportInv_succ c t
  rw [← hb, Matrix.mul_assoc, Matrix.mul_assoc (B.intoPiece _) (_ * _),
    Matrix.mul_assoc (P.glueBack _), ← outOfPiece_walk]
  congr 1
  ext m y
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact P.sum_glue_arc (P.walk (B.start c) t) (fun h l => B.outOfPiece h l y) m

/-- The two arcs of every place run through every end once. -/
def endOf (p : B.Place × Bool) : P.Piece × Bool :=
  if p.2 then P.arc (P.walk (B.start p.1.1) p.1.2) else P.walk (B.start p.1.1) p.1.2

/-- Every end starts exactly one arc of a place. -/
theorem bijective_endOf : Function.Bijective B.endOf := by
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun e => ?_, ?_⟩
  · obtain ⟨⟨c, i⟩, h⟩ := B.bijective.2 e.1
    by_cases hb : (P.walk (B.start c) i).2 = e.2
    · exact ⟨(⟨c, i⟩, false), Prod.ext h hb⟩
    · refine ⟨(⟨c, i - 1⟩, true), ?_⟩
      have hw := B.walk_succ c (i - 1)
      rw [sub_add_cancel] at hw
      have he : P.flip (P.walk (B.start c) i) = e :=
        Prod.ext h (by revert hb; simp only [flip]; cases (P.walk (B.start c) i).2 <;>
          cases e.2 <;> simp)
      rw [← he, hw]
      exact (P.flip_flip _).symm
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_of_bijective B.bijective]

/-- An entry of the structure matrix is the sum of the entries at its two pairs of ends. -/
theorem δ_apply_eq_sum {N : TypeD P.Strand} (hN : P.IsDefined N) (a b : P.Strand) (k l : Fin 4) :
    (N.δ a b).1 k l = ∑ b₁, ∑ b₂,
      if P.side (a.1, b₁) = k ∧ P.side (b.1, b₂) = l then P.entry a b₁ b b₂ else 0 := by
  have hex : ∀ (z : ZMod 2) (k : Fin 4), sideIdem k = z →
      ∃ b : Bool, (if z = 0 then (if b then 2 else 0) else (if b then 3 else 1)) = k := by decide
  have hinj : ∀ (z : ZMod 2) (b b' : Bool),
      (if z = 0 then (if b then 2 else 0) else (if b then 3 else 1) : Fin 4) =
        (if z = 0 then (if b' then 2 else 0) else (if b' then 3 else 1)) → b = b' := by decide
  by_cases h : N.idem a = sideIdem k ∧ N.idem b = sideIdem l
  · obtain ⟨b₁, h₁⟩ := hex (P.idem a.1) k (h.1.symm.trans (hN.1 a))
    obtain ⟨b₂, h₂⟩ := hex (P.idem b.1) l (h.2.symm.trans (hN.1 b))
    change P.side (a.1, b₁) = k at h₁
    change P.side (b.1, b₂) = l at h₂
    rw [Finset.sum_eq_single b₁ (fun c _ hc => Finset.sum_eq_zero fun d _ =>
        if_neg fun hh => hc (hinj (P.idem a.1) _ _ (hh.1.trans h₁.symm))) (by simp),
      Finset.sum_eq_single b₂ (fun d _ hd =>
        if_neg fun hh => hd (hinj (P.idem b.1) _ _ (hh.2.trans h₂.symm))) (by simp),
      if_pos ⟨h₁, h₂⟩, ← hN.2, h₁, h₂]
  · rw [coe_apply_eq_zero_of_isCompatible isCompatible_δ h, Finset.sum_eq_zero]
    refine fun c _ => Finset.sum_eq_zero fun d _ => if_neg fun hh => h ⟨?_, ?_⟩
    · rw [hN.1, ← P.sideIdem_side (a.1, c), hh.1]
    · rw [hN.1, ← P.sideIdem_side (b.1, d), hh.2]

/-- The structure matrix in the basis along the bands, as a sum over the arcs. -/
theorem toStrand_δ_ofStrand_apply {N : TypeD P.Strand} (hN : P.IsDefined N) (x y : B.Gen)
    (k l : Fin 4) :
    ∑ a, ∑ b, B.toStrand x a * (N.δ a b).1 k l * B.ofStrand b y =
      ∑ e : P.Piece × Bool, if P.side e = k ∧ P.side (P.arc e) = l ∧ k < l then
        (B.intoPiece e.1 * P.glue e * B.outOfPiece (P.arc e).1) x y else 0 := by
  have h1 : ∀ a b, B.toStrand x a * (N.δ a b).1 k l * B.ofStrand b y = ∑ b₁, ∑ b₂,
      if P.side (a.1, b₁) = k ∧ P.side (b.1, b₂) = l then
        B.toStrand x a * P.entry a b₁ b b₂ * B.ofStrand b y else 0 := fun a b => by
    rw [δ_apply_eq_sum hN, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    split_ifs <;> simp
  simp only [h1]
  let F : P.Piece × Bool → P.Piece × Bool → ZMod 2 := fun e e' => ∑ m, ∑ n,
    if P.side e = k ∧ P.side e' = l then
      B.toStrand x ⟨e.1, m⟩ * P.entry ⟨e.1, m⟩ e.2 ⟨e'.1, n⟩ e'.2 * B.ofStrand ⟨e'.1, n⟩ y else 0
  refine Eq.trans (b := ∑ e, ∑ e', F e e') ?_ ?_
  · simp only [F, Fintype.sum_prod_type, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h' _ => ?_
    exact sum_sum_comm _
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_eq_single (P.arc e) (fun e' _ he' => Finset.sum_eq_zero fun m _ =>
    Finset.sum_eq_zero fun n _ => by simp [GluedPieces.entry, Ne.symm he']) (by simp)]
  simp only [GluedPieces.entry]
  by_cases h : P.side e = k ∧ P.side (P.arc e) = l
  · obtain ⟨rfl, rfl⟩ := h
    by_cases hlt : P.side e < P.side (P.arc e)
    · simp only [and_self, hlt, if_true, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
      simp [intoPiece, outOfPiece]
    · simp [hlt]
  · rw [if_neg (fun hh => h ⟨hh.1, hh.2.1⟩)]
    exact Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun n _ => if_neg h

/-- The entry of a Reeb element of a run of corners. -/
theorem coe_ρ_cornerLabels_apply {a b : Fin 4} (h : a < b) (k l : Fin 4) :
    (TorusAlgebra.ρ (cornerLabels a.val b.val)).1 k l = if a = k ∧ b = l then 1 else 0 := by
  revert h
  fin_cases a <;> fin_cases b <;> fin_cases k <;> fin_cases l <;> decide +kernel

/-- The entries between two places of one band. -/
theorem atPlace_mul_mul_atPlaceRows_same (c : Fin B.count) (a b i j : Fin (B.last c + 1))
    (M : Matrix (Fin (P.width (B.start c).1)) (Fin (P.width (B.start c).1)) (ZMod 2))
    (v u : Fin (P.width (B.start c).1)) :
    (B.atPlace c a * M * B.atPlaceRows c b) ⟨c, i, v⟩ ⟨c, j, u⟩ =
      if i = a ∧ j = b then M v u else 0 := by
  rw [atPlace_mul_mul_atPlaceRows_apply]
  refine (Fintype.sum_eq_single v fun v' hv => Finset.sum_eq_zero fun u' _ => if_neg fun h => hv
    ?_).trans ((Fintype.sum_eq_single u fun u' hu => if_neg fun h => hu ?_).trans ?_)
  · simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at h; exact h.1.2.symm
  · simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at h; exact h.2.2.symm
  · simp

/-- The entries outside a band vanish. -/
theorem atPlace_mul_mul_atPlaceRows_eq_zero (c : Fin B.count) (a b : Fin (B.last c + 1))
    (M : Matrix (Fin (P.width (B.start c).1)) (Fin (P.width (B.start c).1)) (ZMod 2))
    {x y : B.Gen} (h : x.1 ≠ c ∨ y.1 ≠ c) : (B.atPlace c a * M * B.atPlaceRows c b) x y = 0 := by
  rw [atPlace_mul_mul_atPlaceRows_apply]
  refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun u _ => if_neg ?_
  rintro ⟨rfl, rfl⟩
  exact h.elim (fun h => h rfl) (fun h => h rfl)

/-- The arrows of the word of a band, entry by entry. -/
theorem wordArrows_apply (hP : P.ChangesSides) (c : Fin B.count)
    (i j : Fin (B.last c + 1)) (v u : Fin (P.width (B.start c).1)) (k l : Fin 4) :
    (wordArrows (B.word c) (B.localSystem c) (i, v) (j, u)).1 k l =
      ∑ t : Fin (B.last c + 1), ((if P.side (P.walk (B.start c) t) = k ∧ P.side (P.arc (P.walk (B.start c) t)) = l ∧
            k < l then
          (B.atPlace c t * B.forwardCoeff c t * B.atPlaceRows c (t + 1)) ⟨c, i, v⟩ ⟨c, j, u⟩
        else 0) +
        if P.side (P.arc (P.walk (B.start c) t)) = k ∧ P.side (P.walk (B.start c) t) = l ∧
            k < l then
          (B.atPlace c (t + 1) * B.backwardCoeff c t * B.atPlaceRows c t) ⟨c, i, v⟩ ⟨c, j, u⟩
        else 0) := by
  have htwo : ∀ z : ZMod 2, z ≠ 1 → z = 0 := by decide
  have hite : ∀ (p p' q q' r : Prop) [Decidable p] [Decidable p'] [Decidable q] [Decidable q']
      [Decidable r] (z : ZMod 2), (q → q' → r) →
      (if p ∧ p' ∧ z = 1 then (if q ∧ q' then (1 : ZMod 2) else 0) else 0) =
        if q ∧ q' ∧ r then (if p ∧ p' then z else 0) else 0 := by
    intro p p' q q' r _ _ _ _ _ z hr
    by_cases hz : z = 1
    · by_cases hp : p ∧ p' <;> by_cases hq : q ∧ q' <;> simp [hz, hp, hq, hr] ; tauto
    · simp [htwo z hz]
  have hent : ∀ (p : Prop) [Decidable p] (a : torusSubalgebra),
      (if p then a else 0).1 k l = if p then a.1 k l else 0 := fun p _ a => by
    split_ifs <;> rfl
  rw [wordArrows, AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [word_add_three, word_succ_add_one, atPlace_mul_mul_atPlaceRows_same]
  have hf : (if t = Fin.last (B.last c) then (B.localSystem c).val else 1) u v =
      B.forwardCoeff c t v u := by
    rw [forwardCoeff]
    split_ifs
    · rfl
    · simp [Matrix.one_apply, eq_comm]
  have hb : (if t = Fin.last (B.last c) then (↑(B.localSystem c)⁻¹ : Matrix _ _ (ZMod 2)) else 1) u v =
      B.backwardCoeff c t v u := by
    rw [backwardCoeff]
    split_ifs
    · rfl
    · simp [Matrix.one_apply, eq_comm]
  generalize ha : P.side (P.walk (B.start c) t) = a
  generalize hb' : P.side (P.arc (P.walk (B.start c) t)) = b
  have hab : b ≠ a := by rw [← ha, ← hb']; exact hP _
  have hk : ∀ (a b : Fin 4), ¬ a < b → ¬ (a = k ∧ b = l ∧ k < l) := by
    rintro a b h ⟨rfl, rfl, h'⟩; exact h h'
  by_cases hlt : a < b
  · rw [if_pos (show a.val < b.val from hlt), hent, if_neg (hk b a (asymm hlt)), add_zero, hf,
      coe_ρ_cornerLabels_apply hlt]
    exact hite _ _ _ _ _ _ fun h1 h2 => h1 ▸ h2 ▸ hlt
  · have hgt : b < a := lt_of_le_of_ne (not_lt.1 hlt) hab
    rw [if_neg (show ¬ a.val < b.val from hlt), hent, if_neg (hk a b hlt), zero_add, hb,
      coe_ρ_cornerLabels_apply hgt]
    exact hite _ _ _ _ _ _ fun h1 h2 => h1 ▸ h2 ▸ hgt

/-- The structure matrix in the basis along the bands is the one of the words. -/
theorem scalarMatrix_mul_δ_mul_scalarMatrix {N : TypeD P.Strand} (hN : P.IsDefined N)
    (hP : P.ChangesSides) :
    scalarMatrix B.toStrand * N.δ * scalarMatrix B.ofStrand =
      Matrix.blockDiagonal' fun c => wordArrows (B.word c) (B.localSystem c) := by
  have hlhs : ∀ (x y : B.Gen) (k l : Fin 4),
      ((scalarMatrix B.toStrand * N.δ * scalarMatrix B.ofStrand) x y).1 k l =
        ∑ a, ∑ b, B.toStrand x a * (N.δ a b).1 k l * B.ofStrand b y := fun x y k l => by
    simp only [Matrix.mul_apply, AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply,
      scalarMatrix, Matrix.map_apply, ← Algebra.smul_def, ← Algebra.commutes,
      SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  refine Matrix.ext fun x y => Subtype.ext (Matrix.ext fun k l => ?_)
  rw [hlhs, toStrand_δ_ofStrand_apply B hN, ← B.bijective_endOf.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_sigma]
  have hterm : ∀ (c : Fin B.count) (t : Fin (B.last c + 1)),
      (∑ q : Bool, if P.side (B.endOf (⟨c, t⟩, q)) = k ∧
          P.side (P.arc (B.endOf (⟨c, t⟩, q))) = l ∧ k < l then
          (B.intoPiece (B.endOf (⟨c, t⟩, q)).1 * P.glue (B.endOf (⟨c, t⟩, q)) *
            B.outOfPiece (P.arc (B.endOf (⟨c, t⟩, q))).1) x y else 0) =
        (if P.side (P.walk (B.start c) t) = k ∧ P.side (P.arc (P.walk (B.start c) t)) = l ∧
            k < l then
          (B.atPlace c t * B.forwardCoeff c t * B.atPlaceRows c (t + 1)) x y else 0) +
        if P.side (P.arc (P.walk (B.start c) t)) = k ∧ P.side (P.walk (B.start c) t) = l ∧
            k < l then
          (B.atPlace c (t + 1) * B.backwardCoeff c t * B.atPlaceRows c t) x y else 0 :=
    fun c t => by
      rw [Fintype.sum_bool, add_comm, ← B.forward_term, ← B.backward_term]
      refine congrArg₂ (· + ·) rfl (if_congr ?_ rfl rfl)
      show _ ∧ P.side (P.arc (P.arc _)) = l ∧ _ ↔ _
      rw [P.arc_arc]
      rfl
  simp only [hterm]
  obtain ⟨c₁, i, v⟩ := x
  obtain ⟨c₂, j, u⟩ := y
  rw [Finset.sum_eq_single c₁ (fun c _ hc => Finset.sum_eq_zero fun t _ => by
    simp [B.atPlace_mul_mul_atPlaceRows_eq_zero _ _ _ _
      (Or.inl (Ne.symm hc) : (⟨c₁, i, v⟩ : B.Gen).1 ≠ c ∨ (⟨c₂, j, u⟩ : B.Gen).1 ≠ c)]) (by simp)]
  by_cases h : c₁ = c₂
  · subst h
    rw [Matrix.blockDiagonal'_apply_eq, wordArrows_apply B hP]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]
    refine Finset.sum_eq_zero fun t _ => ?_
    simp [B.atPlace_mul_mul_atPlaceRows_eq_zero _ _ _ _
      (Or.inr (Ne.symm h) : (⟨c₁, i, v⟩ : B.Gen).1 ≠ c₁ ∨ (⟨c₂, j, u⟩ : B.Gen).1 ≠ c₁)]

/-- The decorated curve of a band. -/
def curve (hP : P.ChangesSides) (c : Fin B.count) : DecoratedCurve where
  curve := roundedCurve (B.word c)
  rank := P.width (B.start c).1
  monodromy := B.localSystem c
  rank_pos := P.width_pos _
  isImmersed := isImmersedCurve_roundedCurve _ (B.isReducedWord_word hP c)

end GluedPieces.BandSystem

/-- The type D structure of glued pieces that change sides is the one of decorated curves in the
parametrisation of the marked torus. -/
theorem GluedPieces.exists_isTypeDOfCurves {P : GluedPieces} (hP : P.ChangesSides)
    {N : TypeD P.Strand} (hN : P.IsDefined N) :
    ∃ (r : ℕ) (C : Fin r → DecoratedCurve), IsTypeDOfCurves N C (Homeomorph.refl (ℝ × ℝ)) := by
  obtain ⟨B⟩ := P.exists_bandSystem hP
  let idem' : B.Gen → ZMod 2 := fun x => ((B.word x.1 x.2.1).val : ZMod 2) + 1
  have hidem : ∀ (x : B.Gen) (a : P.Strand), B.piece (B.place x) = a.1 → N.idem a = idem' x := by
    intro x a h
    have hk : ∀ k : Fin 4, (((k.val : ZMod 4) + 1).val : ZMod 2) + 1 = sideIdem k := by decide
    have hw : idem' x = P.idem (B.piece (B.place x)) := (hk _).trans (P.sideIdem_side _)
    rw [hN.1, hw, h]
  obtain ⟨N', hi, hd, he⟩ := exists_typeD_of_baseChange N idem' B.ofStrand B.toStrand
    (fun a x hne => by
      by_contra h
      exact hne (B.ofStrand_eq_zero fun h' => h (hidem x a h')))
    (fun x a hne => by
      by_contra h
      exact hne (B.toStrand_eq_zero fun h' => h (hidem x a h').symm))
    B.ofStrand_mul_toStrand B.toStrand_mul_ofStrand _
    (B.scalarMatrix_mul_δ_mul_scalarMatrix hN hP)
  refine ⟨B.count, B.curve hP, ⟨rfl, 1, 0, 0, 1, by norm_num, fun x i j => by simp⟩, B.last,
    B.word, N', fun c => ⟨B.isReducedWord_word hP c, ?_⟩, fun x => congrFun hi x, hd, he⟩
  exact isFreelyHomotopic_roundedCurve _ (B.isReducedWord_word hP c)

end BorderedFloer.CurveClassification
