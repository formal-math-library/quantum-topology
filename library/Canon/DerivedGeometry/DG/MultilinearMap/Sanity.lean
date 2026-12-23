import Canon.DerivedGeometry.DG.MultilinearMap
import Canon.DerivedGeometry.DG.SemifreeModule
import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.Lemmas.DerivedGeometry.DG.SemifreeMultilinear
import Canon.Lemmas.DerivedGeometry.DGExamples.GroundFree
import Canon.Lemmas.DerivedGeometry.DGExamples.OddGenerator

/-!
# Checks of multilinear maps of dg modules

The product of a commutative dg algebra is a bilinear map with the signs of the definition; maps
with one input are the semilinear chain maps and maps with none are cycles of degree zero; moving
an odd scalar past an odd input costs a sign, so that an unsigned pairing is none; the composite
along the exchange of two positions carries the Koszul sign, which turns a product into itself.
Composition has the projections as units on both sides and is associative.  Along the reversal of
three positions the sign counts all three pairs, the outer one included, and a place that gathers
the outer two of three inputs costs the sign of the one pair that it reorders.  The differential
counts the inputs to the left of the one that it is applied to.
-/

namespace DerivedGeometry.MultilinearMapSanity

universe u v

open CategoryTheory Koszul
open DGExamples (oddDual oddEps oddEps_mem)

section General

variable {k : Type v} [CommRing k]

/-- The value of a homogeneous element of an algebra over itself, in the algebra. -/
abbrev value {A : CommDGAlgCat.{u} k} (z : (DGModule.self A.obj).Homog) : A.obj.carrier :=
  z.val

/-- The product of a commutative dg algebra, as a map with two inputs. -/
def product (A : CommDGAlgCat.{u} k) :
    MultilinearMap (𝟙 A.obj) (fun _ : Fin 2 => DGModule.self A.obj) Finset.univ
      (DGModule.self A.obj) where
  toFun x := value (x 0) * value (x 1)
  mem' x := by
    rw [Fin.sum_univ_two]
    exact SetLike.mul_mem_graded (A := A.obj.deg) (x 0).mem (x 1).mem
  congr' h := by rw [h 0 (Finset.mem_univ _), h 1 (Finset.mem_univ _)]
  map_add' {a} _ x n u v hu hv := by
    match a with
    | 0 =>
      simp only [DGModule.slot, Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
        Function.update_of_ne]
      exact add_mul (R := A.obj.carrier) _ _ _
    | 1 =>
      simp only [DGModule.slot, Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
        Function.update_of_ne]
      exact mul_add (R := A.obj.carrier) _ _ _
  map_smul' {a} _ x e r hr := by
    match a with
    | 0 =>
      simp [DGModule.slot, before, Fin.sum_univ_two]
      exact mul_assoc (G := A.obj.carrier) _ _ _
    | 1 =>
      simp [DGModule.slot, before, Fin.sum_univ_two]
      show value (x 0) * (r * value (x 1)) =
        ((e * (x 0).degree).negOnePow : ℤ) • (r * (value (x 0) * value (x 1)))
      rw [← mul_assoc, A.property (x 0).mem hr, ← mul_assoc, smul_mul_assoc, mul_comm e]
  d_apply' x := by
    simp [Fin.sum_univ_two, DGModule.slot, before]
    refine (A.obj.d_mul (value (x 1)) (x 0).mem).trans ?_
    congr 1
    exact (one_smul ℤ _).symm

/-- The value of the product map is the product. -/
theorem product_apply (A : CommDGAlgCat.{u} k) (x : Fin 2 → (DGModule.self A.obj).Homog) :
    (product A).toFun x = value (x 0) * value (x 1) :=
  rfl

variable {A B : DGAlgCat.{u} k} {φ : A ⟶ B}

/-- A map with one input is a chain map. -/
theorem unary_d {M : Fin 1 → DGModule A} {N : DGModule B}
    (f : MultilinearMap φ M Finset.univ N) (x : ∀ a, (M a).Homog) :
    N.d (f.toFun x) = f.toFun (DGModule.slot x 0 (x 0).boundary) := by
  simp [f.d_apply' x, before]

/-- A map with one input is semilinear, with no sign. -/
theorem unary_smul {M : Fin 1 → DGModule A} {N : DGModule B}
    (f : MultilinearMap φ M Finset.univ N) (x : ∀ a, (M a).Homog) {e : ℤ} (r : A.carrier)
    (hr : r ∈ A.deg e) :
    f.toFun (DGModule.slot x 0 ((x 0).smul r hr)) = φ.toAlgHom r • f.toFun x := by
  rw [f.map_smul' (Finset.mem_univ 0) x r hr]
  simp [before]

/-- A semilinear chain map gives a map with one input, with the same values. -/
theorem exists_unary {M : Fin 1 → DGModule A} {N : DGModule B}
    (f : (M 0).carrier →+ N.carrier)
    (hmem : ∀ {n : ℤ} {u : (M 0).carrier}, u ∈ (M 0).deg n → f u ∈ N.deg n)
    (hsmul : ∀ (r : A.carrier) (u : (M 0).carrier), f (r • u) = φ.toAlgHom r • f u)
    (hd : ∀ u, f ((M 0).d u) = N.d (f u)) :
    ∃ g : MultilinearMap φ M Finset.univ N, ∀ x, g.toFun x = f (x 0).val :=
  ⟨MultilinearMap.ofSemilinear φ M 0 (by decide) N f hmem hsmul hd, fun _ => rfl⟩

/-- A map with no inputs is a cycle of degree zero. -/
theorem nullary {p : ℕ} {M : Fin p → DGModule A} {N : DGModule B}
    (f : MultilinearMap φ M ∅ N) (x : ∀ a, (M a).Homog) :
    f.toFun x ∈ N.deg 0 ∧ N.d (f.toFun x) = 0 ∧ ∀ y, f.toFun y = f.toFun x := by
  refine ⟨?_, ?_, fun y => f.congr' fun a ha => absurd ha (by simp)⟩
  · simpa using f.mem' x
  · simpa using f.d_apply' x

end General

section Exchange

variable {k : Type v} [CommRing k]

/-- The exchange of two positions. -/
def exchange : Fin 2 → Option (Fin 2) :=
  fun a => some (Equiv.swap 0 1 a)

theorem fibre_exchange (j : Fin 2) : fibre exchange j = {Equiv.swap 0 1 j} := by
  revert j
  decide

theorem isPreimage_exchange : IsPreimage exchange Finset.univ Finset.univ := by
  intro a
  simp [exchange]

variable (A : CommDGAlgCat.{u} k)

/-- The product after the exchange of its two inputs is the product: the composite puts in the
sign that graded commutativity takes away. -/
theorem comp_exchange_product (x : Fin 2 → (DGModule.self A.obj).Homog) :
    (MultilinearMap.comp
      (fun j => MultilinearMap.proj (fun _ : Fin 2 => DGModule.self A.obj) (Equiv.swap 0 1 j)
        (fibre exchange j) (fibre_exchange j))
      (product A) isPreimage_exchange).toFun x = value (x 0) * value (x 1) := by
  have hc : crossing exchange Finset.univ (fun a => (x a).degree) =
      (x 0).degree * (x 1).degree := by
    simp [crossing, Fin.sum_univ_two, Crosses, exchange]
  rw [MultilinearMap.comp_toFun, hc]
  exact (A.property (x 0).mem (x 1).mem).symm

end Exchange

section Laws

open InfinityCat

variable {k : Type v} [CommRing k] {A B C D : DGAlgCat.{u} k} {p q : ℕ}

/-- The projections are a unit on the left: composing them along the identity of the positions
with a map gives the map. -/
theorem proj_comp {M : Fin p → DGModule A} {ψ : A ⟶ B} {K : DGModule B} {T : Finset (Fin p)}
    (g : MultilinearMap ψ M T K) (h : ∀ j, fibre (fun a : Fin p => some a) j = {j})
    (hT : IsPreimage (fun a : Fin p => some a) T T) (x : ∀ a, (M a).Homog) :
    (MultilinearMap.comp (fun j => MultilinearMap.proj M j _ (h j)) g hT).toFun x = g.toFun x := by
  rw [MultilinearMap.comp_toFun, crossing_eq_zero]
  · simp only [Int.negOnePow_zero, Units.val_one, one_smul]
    refine congrArg g.toFun (funext fun a => DGModule.Homog.ext ?_ rfl)
    change ∑ b ∈ fibre _ a, (x b).degree = _
    rw [h, Finset.sum_singleton]
  · rintro a - b - ⟨hab, i, i', hi, hi', hlt⟩
    obtain rfl : a = i := Option.some_injective _ hi
    obtain rfl : b = i' := Option.some_injective _ hi'
    exact lt_asymm hab hlt

/-- The projections are a unit on the right: the composite of a family with the projection at
`j` is its member at `j`. -/
theorem comp_proj {M : Fin p → DGModule A} {φ : A ⟶ B} {N : Fin q → DGModule B}
    {α : Fin p → Option (Fin q)} (f : ∀ j, MultilinearMap φ M (fibre α j) (N j)) (j : Fin q)
    (h : IsPreimage α {j} (fibre α j)) (x : ∀ a, (M a).Homog) :
    (MultilinearMap.comp f (MultilinearMap.proj N j {j} rfl) h).toFun x = (f j).toFun x := by
  rw [MultilinearMap.comp_toFun, crossing_eq_zero]
  · simp only [Int.negOnePow_zero, Units.val_one, one_smul]
    rfl
  · rintro a ha b hb ⟨-, i, i', hi, hi', hlt⟩
    obtain rfl := Option.some_injective _ (hi.symm.trans (mem_fibre.1 ha))
    obtain rfl := Option.some_injective _ (hi'.symm.trans (mem_fibre.1 hb))
    exact lt_irrefl _ hlt

/-- Composition is associative: regrouping in two steps is regrouping at once. -/
theorem comp_assoc {P Q R : FinPtd.{u}} (α : P ⟶ Q) (β : Q ⟶ R) {φ : A ⟶ B} {ψ : B ⟶ C}
    {χ : C ⟶ D} {L : Fin P.card → DGModule A} {M : Fin Q.card → DGModule B}
    {N : Fin R.card → DGModule C} {K : DGModule D}
    (f : ∀ j, MultilinearMap φ L (fibre α j) (M j))
    (g : ∀ i, MultilinearMap ψ M (fibre β i) (N i))
    {U : Finset (Fin R.card)} {T : Finset (Fin Q.card)} {S : Finset (Fin P.card)}
    (h : MultilinearMap χ N U K) (hT : IsPreimage β U T) (hS : IsPreimage α T S)
    (hU : IsPreimage (α ≫ β : P ⟶ R) U S) (x : ∀ a, (L a).Homog) :
    (MultilinearMap.comp f (MultilinearMap.comp g h hT) hS).toFun x =
      (MultilinearMap.comp (fun i => MultilinearMap.comp f (g i) (isPreimage_fibre α β i)) h
        hU).toFun x := by
  let d : Fin P.card → ℤ := fun a => (x a).degree
  let z : ∀ i, (N i).Homog := fun i => MultilinearMap.values g (MultilinearMap.values f x) i
  have e1 : h.toFun
      (MultilinearMap.values (fun i => MultilinearMap.comp f (g i) (isPreimage_fibre α β i)) x) =
      ((∑ i ∈ U, crossing α (fibre (α ≫ β : P ⟶ R) i) d).negOnePow : ℤ) • h.toFun z :=
    h.map_signs _ z _ fun i _ => ⟨((isPreimage_fibre α β i).sum d).symm, rfl⟩
  rw [MultilinearMap.comp_toFun, MultilinearMap.comp_toFun, MultilinearMap.comp_toFun, e1,
    sign_smul_smul, sign_smul_smul, MultilinearMap.degree_values]
  exact congrArg (fun s : ℤ => s • h.toFun z) (sign_congr (crossing_comp α β hT hS d))

end Laws

section Reversal

variable {k : Type v} [CommRing k]

/-- The reversal of three positions. -/
def reversal : Fin 3 → Option (Fin 3) :=
  fun a => some a.rev

theorem fibre_reversal (j : Fin 3) : fibre reversal j = {j.rev} := by
  revert j
  decide

theorem isPreimage_reversal : IsPreimage reversal Finset.univ Finset.univ := by
  intro a
  simp [reversal]

/-- Under the reversal every pair crosses: also the first and the last position. -/
theorem crossing_reversal (d : Fin 3 → ℤ) :
    crossing reversal Finset.univ d = d 0 * d 1 + d 0 * d 2 + d 1 * d 2 := by
  simp [crossing, Fin.sum_univ_three, Crosses, reversal]

variable (A : CommDGAlgCat.{u} k)

variable {A} in
/-- An odd scalar leaves the middle factor with the sign of the first. -/
theorem smul_middle {m e : ℤ} {a r : A.obj.carrier} (ha : a ∈ A.obj.deg m) (hr : r ∈ A.obj.deg e)
    (b c : A.obj.carrier) :
    a * (r * b) * c = ((e * m).negOnePow : ℤ) • (r * (a * b * c)) := by
  rw [← mul_assoc a, A.property ha hr, smul_mul_assoc, smul_mul_assoc, mul_comm e, mul_assoc r,
    mul_assoc r]

variable {A} in
/-- A scalar leaves the last factor with the sign of the first two. -/
theorem smul_last {m n e : ℤ} {a b r : A.obj.carrier} (ha : a ∈ A.obj.deg m)
    (hb : b ∈ A.obj.deg n) (hr : r ∈ A.obj.deg e) (c : A.obj.carrier) :
    a * b * (r * c) = ((e * (m + n)).negOnePow : ℤ) • (r * (a * b * c)) := by
  rw [← mul_assoc, A.property (SetLike.mul_mem_graded ha hb) hr, smul_mul_assoc, mul_comm e,
    mul_assoc r]

variable {A} in
/-- The differential of a product of three factors. -/
theorem d_triple {m n : ℤ} {a b : A.obj.carrier} (ha : a ∈ A.obj.deg m) (hb : b ∈ A.obj.deg n)
    (c : A.obj.carrier) :
    A.obj.d (a * b * c) = (1 : ℤ) • (A.obj.d a * b * c) +
      (m.negOnePow : ℤ) • (a * A.obj.d b * c) + ((m + n).negOnePow : ℤ) • (a * b * A.obj.d c) := by
  rw [A.obj.d_mul c (SetLike.mul_mem_graded ha hb), A.obj.d_mul b ha, add_mul, one_smul,
    smul_mul_assoc]

variable {A} in
/-- Three factors in the reverse order. -/
theorem mul_reverse {m n l : ℤ} {a b c : A.obj.carrier} (ha : a ∈ A.obj.deg m)
    (hb : b ∈ A.obj.deg n) (hc : c ∈ A.obj.deg l) :
    ((m * n + m * l + n * l).negOnePow : ℤ) • (c * b * a) = a * b * c := by
  rw [A.property (SetLike.mul_mem_graded ha hb) hc, A.property ha hb, mul_smul_comm,
    sign_smul_smul, ← mul_assoc]
  refine congrArg (fun s : ℤ => s • (c * b * a)) (sign_congr ?_)
  push_cast
  ring

/-- The product of three elements, as a map with three inputs. -/
def tripleProduct :
    MultilinearMap (𝟙 A.obj) (fun _ : Fin 3 => DGModule.self A.obj) Finset.univ
      (DGModule.self A.obj) where
  toFun x := value (x 0) * value (x 1) * value (x 2)
  mem' x := by
    rw [Fin.sum_univ_three]
    exact SetLike.mul_mem_graded (A := A.obj.deg)
      (SetLike.mul_mem_graded (x 0).mem (x 1).mem) (x 2).mem
  congr' h := by
    rw [h 0 (Finset.mem_univ _), h 1 (Finset.mem_univ _), h 2 (Finset.mem_univ _)]
  map_add' {a} _ x n u v hu hv := by
    match a with
    | 0 =>
      simp only [DGModule.slot, Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
        Function.update_of_ne]
      exact (congrArg (fun w : A.obj.carrier => w * _) (add_mul (R := A.obj.carrier) _ _ _)).trans
        (add_mul (R := A.obj.carrier) _ _ _)
    | 1 =>
      simp only [DGModule.slot, Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
        Function.update_of_ne]
      exact (congrArg (fun w : A.obj.carrier => w * _) (mul_add (R := A.obj.carrier) _ _ _)).trans
        (add_mul (R := A.obj.carrier) _ _ _)
    | 2 =>
      simp only [DGModule.slot, Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
        Function.update_of_ne]
      exact mul_add (R := A.obj.carrier) _ _ _
  map_smul' {a} _ x e r hr := by
    match a with
    | 0 =>
      simp [DGModule.slot, before]
      show r * value (x 0) * value (x 1) * value (x 2) = r * _
      rw [mul_assoc r, mul_assoc r]
    | 1 =>
      simp [DGModule.slot, before]
      exact smul_middle (x 0).mem hr (value (x 1)) (value (x 2))
    | 2 =>
      simp [DGModule.slot, before, Fin.sum_univ_three]
      exact smul_last (x 0).mem (x 1).mem hr (value (x 2))
  d_apply' x := by
    simp [Fin.sum_univ_three, DGModule.slot, before]
    exact d_triple (x 0).mem (x 1).mem (value (x 2))

/-- The product of three elements after their reversal is their product in the order given. -/
theorem comp_reversal_product (x : Fin 3 → (DGModule.self A.obj).Homog) :
    (MultilinearMap.comp
      (fun j => MultilinearMap.proj (fun _ : Fin 3 => DGModule.self A.obj) j.rev
        (fibre reversal j) (fibre_reversal j))
      (tripleProduct A) isPreimage_reversal).toFun x =
        value (x 0) * value (x 1) * value (x 2) := by
  rw [MultilinearMap.comp_toFun, crossing_reversal]
  show (((x 0).degree * (x 1).degree + (x 0).degree * (x 2).degree +
      (x 1).degree * (x 2).degree).negOnePow : ℤ) •
      (value (x 2) * value (x 1) * value (x 0)) = _
  exact mul_reverse (x 0).mem (x 1).mem (x 2).mem

/-- The free module over the rationals on one generator of degree `n`. -/
noncomputable abbrev rationalLine (n : ℤ) : SemifreeModule (groundAlgebra ℚ).obj :=
  DGExamples.groundFree ℚ fun _ : PUnit.{1} => n

/-- There is a pairing of three odd generators into a generator of degree three, and reversing
the inputs negates it: three pairs cross, where two pairs are adjacent. -/
theorem comp_reversal_odd :
    ∃ g : MultilinearMap (𝟙 (groundAlgebra ℚ).obj)
        (fun _ : Fin 3 => (rationalLine 1).toDGModule) Finset.univ (rationalLine 3).toDGModule,
      g.toFun (fun _ => (rationalLine 1).gen PUnit.unit) =
          ((rationalLine 3).gen PUnit.unit).val ∧
        (MultilinearMap.comp
          (fun j => MultilinearMap.proj (fun _ : Fin 3 => (rationalLine 1).toDGModule) j.rev
            (fibre reversal j) (fibre_reversal j))
          g isPreimage_reversal).toFun (fun _ => (rationalLine 1).gen PUnit.unit) =
          -((rationalLine 3).gen PUnit.unit).val ∧
        -((rationalLine 3).gen PUnit.unit).val ≠ ((rationalLine 3).gen PUnit.unit).val := by
  obtain ⟨g, hg⟩ := exists_multilinearMap (A := groundAlgebra ℚ) (B := groundAlgebra ℚ)
    (M := fun _ : Fin 3 => rationalLine 1) (𝟙 _) Finset.univ (rationalLine 3).toDGModule
    (fun _ => ((rationalLine 3).gen PUnit.unit).val)
    (fun _ => by
      simpa [rationalLine, DGExamples.groundFree, SemifreeModule.free, SemifreeModule.gen]
        using ((rationalLine 3).gen PUnit.unit).mem)
    (fun f hf _ i => by
      rw [DGExamples.groundFree_d]
      refine (Finset.sum_eq_zero fun a ha => ?_).symm
      have h0 : (genTuple i a).boundary = ⟨(genTuple i a).degree - 1, 0, zero_mem _⟩ :=
        DGModule.Homog.ext rfl (DGExamples.groundFree_d ℚ _ _)
      have hz := hf.map_add ha (genTuple i) (n := (genTuple i a).degree - 1) 0 0 (zero_mem _)
        (zero_mem _)
      simp only [add_zero, left_eq_add] at hz
      rw [h0, hz, smul_zero])
  have hgen := hg fun _ => PUnit.unit
  refine ⟨g, ?_, ?_, fun h => ?_⟩
  · refine Eq.trans (g.congr' fun a _ => ?_) hgen
    simp [genTuple]
  · rw [MultilinearMap.comp_toFun, crossing_reversal]
    change (((1 : ℤ) * 1 + 1 * 1 + 1 * 1).negOnePow : ℤ) • g.toFun _ = _
    rw [show ((1 : ℤ) * 1 + 1 * 1 + 1 * 1).negOnePow = -1 by decide, Units.val_neg, Units.val_one,
      neg_one_smul]
    refine congrArg Neg.neg (Eq.trans (g.congr' fun a _ => DGModule.Homog.ext ?_ ?_) hgen)
    · simp [MultilinearMap.values, MultilinearMap.value, fibre_reversal, genTuple]
    · simp [MultilinearMap.values, MultilinearMap.value, MultilinearMap.proj, genTuple]
  · let e : PUnit.{1} →₀ ℚ := Finsupp.single PUnit.unit 1
    have h' : -e = e := h
    have := DFunLike.congr_fun h' PUnit.unit
    norm_num [e] at this

end Reversal

section Interleaving

variable {k : Type v} [CommRing k]

/-- The outer positions to the first place, the middle one to the second. -/
def interleave : Fin 3 → Option (Fin 2) :=
  fun a => some (if a = 1 then 1 else 0)

/-- The outer positions in their order, the middle one dropped. -/
def outer : Fin 3 → Option (Fin 2) :=
  fun a => if a = 1 then none else some (if a = 0 then 0 else 1)

theorem fibre_outer (i : Fin 2) : fibre outer i = {if i = 0 then 0 else 2} := by
  revert i
  decide

theorem isPreimage_outer : IsPreimage outer Finset.univ (fibre interleave 0) := by
  intro a
  fin_cases a <;> simp [outer, interleave]

theorem fibre_interleave_one : fibre interleave 1 = {1} := by
  decide

theorem isPreimage_interleave : IsPreimage interleave Finset.univ Finset.univ := by
  intro a
  simp [interleave]

variable (A : CommDGAlgCat.{u} k)

/-- The product of the outer inputs and, at the second place, the middle input. -/
def outerProduct (j : Fin 2) :
    MultilinearMap (𝟙 A.obj) (fun _ : Fin 3 => DGModule.self A.obj) (fibre interleave j)
      (DGModule.self A.obj) :=
  match j with
  | 0 => MultilinearMap.comp
      (fun i => MultilinearMap.proj (fun _ : Fin 3 => DGModule.self A.obj)
        (if i = 0 then 0 else 2) (fibre outer i) (fibre_outer i))
      (product A) isPreimage_outer
  | 1 => MultilinearMap.proj (fun _ : Fin 3 => DGModule.self A.obj) 1 _ fibre_interleave_one

/-- A place may gather inputs with another between them: the product of the outer two times the
middle one is, with the sign of the composite, the product in the order given. -/
theorem comp_interleave_product (x : Fin 3 → (DGModule.self A.obj).Homog) :
    (MultilinearMap.comp (outerProduct A) (product A) isPreimage_interleave).toFun x =
      value (x 0) * value (x 1) * value (x 2) := by
  have hc : crossing interleave Finset.univ (fun a => (x a).degree) =
      (x 1).degree * (x 2).degree := by
    simp [crossing, Fin.sum_univ_three, Crosses, interleave]
  have ho : crossing outer (fibre interleave 0) (fun a => (x a).degree) = 0 :=
    crossing_eq_zero _ (by decide)
  rw [MultilinearMap.comp_toFun, hc]
  show (((x 1).degree * (x 2).degree).negOnePow : ℤ) •
    ((((crossing outer (fibre interleave 0) fun a => (x a).degree).negOnePow : ℤ) •
      (value (x 0) * value (x 2))) * value (x 1)) = _
  rw [ho, Int.negOnePow_zero, Units.val_one, one_smul, mul_assoc (value (x 0)),
    mul_assoc (value (x 0)), A.property (x 1).mem (x 2).mem, mul_smul_comm]

end Interleaving

section Signs

/-- The free module over the dual numbers on one generator of degree `n`. -/
noncomputable abbrev line (n : ℤ) : SemifreeModule oddDual.obj :=
  SemifreeModule.free oddDual.obj fun _ : PUnit.{1} => n

/-- The generator in both inputs. -/
noncomputable def generators : Fin 2 → ((line 1).toDGModule).Homog :=
  fun _ => (line 1).gen PUnit.unit

/-- A pairing of two odd generators cannot move the odd scalar `ε` out of the second input
without a sign. -/
theorem no_unsigned_pairing :
    ¬ ∃ f : MultilinearMap (𝟙 oddDual.obj) (fun _ : Fin 2 => (line 1).toDGModule) Finset.univ
        (line 2).toDGModule,
      f.toFun generators = ((line 2).gen PUnit.unit).val ∧
        f.toFun (DGModule.slot generators 1 ((generators 1).smul oddEps oddEps_mem)) =
          oddEps • ((line 2).gen PUnit.unit).val := by
  rintro ⟨f, h1, h2⟩
  rw [f.map_smul' (Finset.mem_univ 1) generators oddEps oddEps_mem, h1] at h2
  have hb : before Finset.univ 1 (fun b => (generators b).degree) = 1 := by
    simp [before, generators, SemifreeModule.gen, Fin.sum_univ_two]
  rw [hb, one_mul, Int.negOnePow_one] at h2
  rw [Units.val_neg, Units.val_one, neg_one_smul] at h2
  let e : PUnit.{1} →₀ oddDual.obj.carrier := Finsupp.single PUnit.unit 1
  have h4 : -(oddEps • e) = oddEps • e := h2
  have h3 : -oddEps = oddEps := by simpa [e] using DFunLike.congr_fun h4 PUnit.unit
  have h5 : -(1 : ℚ) = 1 := congrArg TrivSqZeroExt.snd h3
  norm_num at h5

end Signs

section Cone

/-- A generator of degree `n + 1` going to one of degree `n`. -/
noncomputable abbrev cone (n : ℤ) : SemifreeModule (groundAlgebra ℚ).obj where
  basis := Fin 2
  degree i := n + i.val
  rank i := i.val
  differential i := if i = 1 then Finsupp.single 0 1 else 0
  differential_mem i j := by
    fin_cases i
    · simp
    · fin_cases j
      · simp
        exact SetLike.one_mem_graded _
      · simp
  rank_lt i j h := by
    fin_cases i
    · simp at h
    · fin_cases j
      · simp
      · simp at h
  differential_sq i := by
    fin_cases i
    · simp
    · simp only [Fin.mk_one, ↓reduceIte]
      refine (SemifreeModule.extendD_single _ 0 1).trans ?_
      simp

/-- The upper generator goes to the lower one, which is a cycle. -/
theorem cone_d_gen (n : ℤ) (i : Fin 2) :
    (cone n).toDGModule.d ((cone n).gen i).val =
      if i = 1 then ((cone n).gen (0 : Fin 2)).val else 0 := by
  refine (SemifreeModule.extendD_single _ i 1).trans ?_
  rw [show (groundAlgebra ℚ).obj.d (1 : (groundAlgebra ℚ).obj.carrier) = 0 from rfl,
    Finsupp.single_zero, zero_add, Twist.twist_apply (SetLike.one_mem_graded _)]
  fin_cases i <;> simp <;> rfl

/-- Two generators of degree one in the two inputs, each going to one of degree zero, can pair to
an element whose boundary is the value with the first input replaced by its boundary: there the
differential passes no input, so this value keeps its sign. -/
theorem differential_sees_earlier_inputs :
    ∃ (M N : DGModule.{0} (groundAlgebra ℚ).obj) (x₁ x₀ : M.Homog) (y₁ y₀ : N.carrier),
      x₁.degree = 1 ∧ x₁.boundary = x₀ ∧ N.d y₁ = y₀ ∧ -y₀ ≠ y₀ ∧
      ∃ f : MultilinearMap (𝟙 (groundAlgebra ℚ).obj) (fun _ : Fin 2 => M) Finset.univ N,
        f.toFun (fun _ => x₁) = y₁ ∧ f.toFun (DGModule.slot (fun _ : Fin 2 => x₁) 0 x₀) = y₀ ∧
          f.toFun (DGModule.slot (fun _ : Fin 2 => x₁) 1 x₀) = 0 := by
  let G : Gens (fun _ : Fin 2 => cone 0) Finset.univ → (cone 1).toDGModule.carrier :=
    fun i =>
      if i ⟨1, Finset.mem_univ _⟩ = (1 : Fin 2) then
        ((cone 1).gen (i ⟨0, Finset.mem_univ _⟩)).val else 0
  have hb1 : ((cone 0).gen (1 : Fin 2)).boundary = (cone 0).gen (0 : Fin 2) :=
    DGModule.Homog.ext (by simp [SemifreeModule.gen]) ((cone_d_gen 0 1).trans (if_pos rfl))
  have hb0 : ∀ i : Fin 2, i ≠ 1 → ((cone 0).gen i).boundary =
      ⟨((cone 0).gen i).degree - 1, 0, zero_mem _⟩ := fun i hi =>
    DGModule.Homog.ext rfl ((cone_d_gen 0 i).trans (if_neg hi))
  obtain ⟨g, hg⟩ := exists_multilinearMap (A := groundAlgebra ℚ) (B := groundAlgebra ℚ)
    (M := fun _ : Fin 2 => cone 0) (𝟙 _) Finset.univ (cone 1).toDGModule G
    (fun i => by
      simp only [G]
      split_ifs with h
      · have hd : ((cone 1).gen (i ⟨0, Finset.mem_univ _⟩)).degree =
            ∑ a : (Finset.univ : Finset (Fin 2)), (cone 0).degree (i a) := by
          refine Eq.trans ?_ (sum_degree_genTuple i)
          rw [Fin.sum_univ_two, genTuple_of_mem _ (Finset.mem_univ _),
            genTuple_of_mem _ (Finset.mem_univ _), h]
          simp [SemifreeModule.gen]
          ring
        exact hd ▸ ((cone 1).gen (i ⟨0, Finset.mem_univ _⟩)).mem
      · exact zero_mem _)
    (fun f hf hfi i => by
      have hzero : ∀ (a : Fin 2) (n : ℤ), f (DGModule.slot (genTuple i) a ⟨n, 0, zero_mem _⟩) = 0 :=
        fun a n => by
          have hz := hf.map_add (Finset.mem_univ a) (genTuple i) (n := n) 0 0 (zero_mem _)
            (zero_mem _)
          simpa only [add_zero, left_eq_add] using hz
      have hset : ∀ a : Fin 2,
          f (DGModule.slot (genTuple i) a (genTuple i a).boundary) =
            if i ⟨a, Finset.mem_univ _⟩ = (1 : Fin 2) then
              G (Function.update i ⟨a, Finset.mem_univ _⟩ (0 : Fin 2)) else 0 := fun a => by
        rw [genTuple_of_mem i (Finset.mem_univ a)]
        by_cases h : i ⟨a, Finset.mem_univ _⟩ = (1 : Fin 2)
        · rw [if_pos h, h, hb1, ← hfi]
          refine congrArg f (funext fun b => ?_)
          rw [genTuple_of_mem _ (Finset.mem_univ b)]
          rcases eq_or_ne b a with rfl | hb
          · simp
          · simp [hb, genTuple_of_mem _ (Finset.mem_univ b)]
        · rw [if_neg h, hb0 _ h, hzero]
      rw [Fin.sum_univ_two, hset, hset]
      have hbef : before Finset.univ (0 : Fin 2) (fun b => (genTuple i b).degree) = 0 ∧
          before Finset.univ (1 : Fin 2) (fun b => (genTuple i b).degree) =
            ((i ⟨0, Finset.mem_univ _⟩ : Fin 2) : ℕ) := by
        simp [before, genTuple_of_mem, SemifreeModule.gen]
      rw [hbef.1, hbef.2]
      rcases Fin.exists_fin_two.1 ⟨_, (rfl : i ⟨0, Finset.mem_univ _⟩ = _)⟩ with h₀ | h₀ <;>
        rcases Fin.exists_fin_two.1 ⟨_, (rfl : i ⟨1, Finset.mem_univ _⟩ = _)⟩ with h₁ | h₁ <;>
        simp [G, h₀, h₁, cone_d_gen, map_zero])
  let t : Fin 2 → Gens (fun _ : Fin 2 => cone 0) Finset.univ := fun c a =>
    if a.1 = c then (0 : Fin 2) else (1 : Fin 2)
  refine ⟨_, _, (cone 0).gen (1 : Fin 2), _, ((cone 1).gen (1 : Fin 2)).val, _, ?_, hb1,
    (cone_d_gen 1 1).trans (if_pos rfl), fun h => ?_, g, ?_, ?_, ?_⟩
  · rfl
  · have h' : -(Finsupp.single (0 : Fin 2) (1 : ℚ)) = Finsupp.single (0 : Fin 2) 1 := h
    have := DFunLike.congr_fun h' 0
    norm_num at this
  · refine ((g.congr' fun a _ => ?_).trans (hg fun _ => (1 : Fin 2))).trans (if_pos rfl)
    simp [genTuple]
  · refine ((g.congr' fun a _ => ?_).trans (hg (t 0))).trans (if_pos rfl)
    fin_cases a <;> simp [genTuple, t]
  · refine ((g.congr' fun a _ => ?_).trans (hg (t 1))).trans (if_neg (by decide))
    fin_cases a <;> simp [genTuple, t]

end Cone

end DerivedGeometry.MultilinearMapSanity
