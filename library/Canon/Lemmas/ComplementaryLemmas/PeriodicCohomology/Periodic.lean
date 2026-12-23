/-
The periodic cohomology theory made of a multiplicative theory without negative degrees.
-/
import Canon.AlgebraicTopology.GeneralizedCohomology.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# Periodic cohomology theories from theories without negative degrees

Let `T` be a multiplicative cohomology theory whose groups vanish in negative degrees, such as
singular cohomology, and let every group be split into parts of weights `j ∈ ℤ`, compatibly with
all structure.  Then the groups `Aⁿ(X, Y)` of the families `(x_a)`, `a = 0, 1, 2, …`, where `x_a`
is an element of `Tᵃ(X, Y)` of weight `(a - n) / 2` if `a - n` is even and zero otherwise, form a
multiplicative cohomology theory.  When all elements have all weights, this is the two-periodic
theory `Aⁿ(X, Y) = ∏ Tⁿ⁺²ᵏ(X, Y)`; in general it is `∏ Tⁿ⁺²ᵏ(X, Y)_k`, where the index is the
weight.
-/

universe u

open CategoryTheory Opposite TopPair

noncomputable section

namespace ComplementaryLemmas.PeriodicCohomology

/-- A splitting of a multiplicative cohomology theory by weights: additive idempotent maps on its
groups, one for every weight `j`, that commute with induced maps and connecting homomorphisms.
The product of an element of weight `i` and an element of weight `j` has weight `i + j`, and `1`
has weight `0`.  The parts of different weights need not be independent. -/
structure Weights (T : MultiplicativeCohomologyTheory.{u}) where
  /-- The part of weight `j` of an element of degree `a`. -/
  part (j : ℤ) (a : ℕ) (P : TopPair.{u}) : (T.A a).obj (op P) →+ (T.A a).obj (op P)
  part_part (j : ℤ) (a : ℕ) (P : TopPair.{u}) (x) : part j a P (part j a P x) = part j a P x
  map_part (j : ℤ) (a : ℕ) {P Q : TopPair.{u}} (f : P ⟶ Q) (x) :
    ((T.A a).map f.op).hom (part j a Q x) = part j a P (((T.A a).map f.op).hom x)
  δ_part (j : ℤ) (a : ℕ) (P : TopPair.{u}) (x) :
    ((T.δ a).app (op P)).hom (part j a (incl.obj P.snd) x) =
      part j (a + 1) P (((T.δ a).app (op P)).hom x)
  part_mul (i j : ℤ) {a b c : ℕ} (h : (a : ℤ) + b = c) (S : TopCat.{u})
    (x : (T.A a).obj (op (incl.obj S))) (y : (T.A b).obj (op (incl.obj S))) :
    part (i + j) c (incl.obj S) (T.mul S h (part i a _ x) (part j b _ y)) =
      T.mul S h (part i a _ x) (part j b _ y)
  part_one (S : TopCat.{u}) : part 0 0 (incl.obj S) (T.one S) = T.one S

namespace Weights

/-- The splitting in which every element has every weight. -/
def trivial (T : MultiplicativeCohomologyTheory.{u}) : Weights T where
  part _ _ _ := AddMonoidHom.id _
  part_part _ _ _ _ := rfl
  map_part _ _ _ _ _ _ := rfl
  δ_part _ _ _ _ := rfl
  part_mul _ _ _ _ _ _ _ _ _ := rfl
  part_one _ := rfl

variable {T : MultiplicativeCohomologyTheory.{u}} (W : Weights T)

/-- The part of weight `d / 2` if `d` is even, and zero otherwise. -/
def half (d : ℤ) (a : ℕ) (P : TopPair.{u}) : (T.A a).obj (op P) →+ (T.A a).obj (op P) :=
  if Even d then W.part (d / 2) a P else 0

/-- Taking the part twice is taking it once. -/
theorem half_half (d : ℤ) (a : ℕ) (P : TopPair.{u}) (x) :
    W.half d a P (W.half d a P x) = W.half d a P x := by
  unfold half
  split_ifs
  · exact W.part_part _ _ _ _
  · rfl

/-- The parts commute with induced maps. -/
theorem map_half (d : ℤ) (a : ℕ) {P Q : TopPair.{u}} (f : P ⟶ Q) (x) :
    ((T.A a).map f.op).hom (W.half d a Q x) = W.half d a P (((T.A a).map f.op).hom x) := by
  unfold half
  split_ifs
  · exact W.map_part _ _ _ _
  · exact map_zero _

/-- The parts commute with connecting homomorphisms. -/
theorem δ_half (d : ℤ) (a : ℕ) (P : TopPair.{u}) (x) :
    ((T.δ a).app (op P)).hom (W.half d a (incl.obj P.snd) x) =
      W.half d (a + 1) P (((T.δ a).app (op P)).hom x) := by
  unfold half
  split_ifs
  · exact W.δ_part _ _ _ _
  · exact map_zero _

/-- The product of elements of weights `d / 2` and `e / 2` has weight `(d + e) / 2`. -/
theorem half_mul (d e : ℤ) {a b c : ℕ} (h : (a : ℤ) + b = c) (S : TopCat.{u})
    (x : (T.A a).obj (op (incl.obj S))) (y : (T.A b).obj (op (incl.obj S)))
    (hx : W.half d a _ x = x) (hy : W.half e b _ y = y) :
    W.half (d + e) c (incl.obj S) (T.mul S h x y) = T.mul S h x y := by
  unfold half at hx hy ⊢
  by_cases hd : Even d
  · by_cases he : Even e
    · rw [if_pos hd] at hx
      rw [if_pos he] at hy
      rw [if_pos (hd.add he), ← hx, ← hy]
      obtain ⟨i, rfl⟩ := hd
      obtain ⟨j, rfl⟩ := he
      rw [show (i + i + (j + j)) / 2 = (i + i) / 2 + (j + j) / 2 by omega]
      exact W.part_mul _ _ h S x y
    · rw [if_neg he] at hy
      rw [← hy]
      simp
  · rw [if_neg hd] at hx
    rw [← hx]
    simp

/-- The group `Aⁿ(P)` of the periodic theory. -/
def group (n : ℤ) (P : TopPair.{u}) : AddSubgroup (∀ a : ℕ, (T.A a).obj (op P)) where
  carrier := {x | ∀ a : ℕ, W.half (a - n) a P (x a) = x a}
  zero_mem' _ := map_zero _
  add_mem' hx hy a := (map_add _ _ _).trans (congrArg₂ (· + ·) (hx a) (hy a))
  neg_mem' hx a := (map_neg _ _).trans (congrArg (- ·) (hx a))

/-- The map of groups induced by a map of pairs. -/
def groupMap (n : ℤ) {P Q : TopPair.{u}} (f : P ⟶ Q) : W.group n Q →+ W.group n P where
  toFun x := ⟨fun a => ((T.A a).map f.op).hom (x.1 a), fun a =>
    (W.map_half _ a f _).symm.trans (congrArg ((T.A a).map f.op).hom (x.2 a))⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)

/-- The functor `Aⁿ` of the periodic theory. -/
def functor (n : ℤ) : TopPair.{u}ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj P := AddCommGrpCat.of (W.group n P.unop)
  map f := AddCommGrpCat.ofHom (W.groupMap n f.unop)
  map_id P := by
    ext x a
    exact congrArg (fun g => g.hom (x.1 a)) ((T.A a).map_id P)
  map_comp f g := by
    ext x a
    exact congrArg (fun g => g.hom (x.1 a)) ((T.A a).map_comp f g)

/-- The element of degree `a` of a family. -/
def coord {n : ℤ} {P : TopPair.{u}} (x : (W.functor n).obj (op P)) (a : ℕ) :
    (T.A a).obj (op P) :=
  (show W.group n P from x).1 a

/-- Two families with the same elements are equal. -/
theorem functor_ext {n : ℤ} {P : TopPair.{u}} {x y : (W.functor n).obj (op P)}
    (h : ∀ a, W.coord x a = W.coord y a) : x = y :=
  Subtype.ext (funext h)

/-- Induced maps act on every element of a family. -/
theorem coord_map {n : ℤ} {P Q : TopPair.{u}} (f : P ⟶ Q) (x : (W.functor n).obj (op Q)) (a : ℕ) :
    W.coord (((W.functor n).map f.op).hom x) a = ((T.A a).map f.op).hom (W.coord x a) :=
  rfl

/-- The element of degree `a` of a family in `Aⁿ` has weight `(a - n) / 2`. -/
theorem half_coord {n : ℤ} {P : TopPair.{u}} (x : (W.functor n).obj (op P)) (a : ℕ) :
    W.half (a - n) a P (W.coord x a) = W.coord x a :=
  (show W.group n P from x).2 a

/-- The family with given elements. -/
def family (n : ℤ) (P : TopPair.{u}) (x : ∀ a : ℕ, (T.A a).obj (op P))
    (h : ∀ a : ℕ, W.half (a - n) a P (x a) = x a) : (W.functor n).obj (op P) :=
  (⟨x, h⟩ : W.group n P)

/-- The connecting homomorphism of the periodic theory. -/
def connecting (n : ℤ) : proj₂.op ⋙ incl.op ⋙ W.functor n ⟶ W.functor (n + 1) where
  app P := AddCommGrpCat.ofHom
    { toFun := fun x => W.family (n + 1) P.unop
        (fun a => match a with
          | 0 => 0
          | a + 1 => ((T.δ a).app P).hom (W.coord x a))
        fun a => match a with
          | 0 => map_zero _
          | a + 1 => by
            rw [show ((a + 1 : ℕ) : ℤ) - (n + 1) = a - n by push_cast; ring]
            exact (W.δ_half (a - n) a P.unop (W.coord x a)).symm.trans
              (congrArg ((T.δ a).app P).hom (W.half_coord x a))
      map_zero' := W.functor_ext fun a => match a with
          | 0 => rfl
          | _ + 1 => map_zero _
      map_add' := fun x y => W.functor_ext fun a => match a with
          | 0 => (add_zero (0 : (T.A (0 : ℕ)).obj P)).symm
          | _ + 1 => map_add _ _ _ }
  naturality P Q f := by
    ext x
    refine W.functor_ext fun a => ?_
    match a with
    | 0 => exact (map_zero ((T.A (0 : ℕ)).map f).hom).symm
    | a + 1 => exact congrArg (fun g => g.hom (W.coord x a)) ((T.δ a).naturality f)

/-- A map of pairs that induces bijections in the given theory induces bijections in the periodic
theory. -/
theorem isIso_map (n : ℤ) {P Q : TopPair.{u}} (f : P ⟶ Q)
    (h : ∀ a : ℕ, IsIso ((T.A a).map f.op)) : IsIso ((W.functor n).map f.op) := by
  have hb (a : ℕ) : Function.Bijective ((T.A a).map f.op).hom :=
    (ConcreteCategory.isIso_iff_bijective _).1 (h a)
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun x y hxy => ?_, fun y => ?_⟩
  · exact W.functor_ext fun a => (hb a).1 (congrArg (fun z => W.coord z a) hxy)
  · choose x hx using fun a => (hb a).2 (W.coord y a)
    refine ⟨W.family n Q x fun a => (hb a).1 ?_, W.functor_ext hx⟩
    rw [W.map_half, hx, W.half_coord]

/-- The periodic theory, without its products. -/
def theory (hT : ∀ n < 0, ∀ S : TopCat.{u}, Subsingleton ((T.A n).obj (op (incl.obj S)))) :
    CohomologyTheory.{u} where
  A := W.functor
  δ := W.connecting
  homotopy n P Q f g h := by
    ext x
    exact W.functor_ext fun a => congrArg (fun k => k.hom (W.coord x a)) (T.homotopy a h)
  exact_left n P x := by
    constructor
    · intro hx
      have h (a : ℕ) := (T.exact_left a P (W.coord x a)).1 (congrArg (fun z => W.coord z a) hx)
      choose y hy using h
      refine ⟨W.family n P (fun a => W.half (a - n) a P (y a)) fun a => W.half_half _ _ _ _,
        W.functor_ext fun a => ?_⟩
      exact (W.map_half _ a _ (y a)).trans ((congrArg _ (hy a)).trans (W.half_coord x a))
    · rintro ⟨y, rfl⟩
      exact W.functor_ext fun a => (T.exact_left a P _).2 ⟨W.coord y a, rfl⟩
  exact_mid n P x := by
    constructor
    · intro hx
      have h (a : ℕ) := (T.exact_mid a P (W.coord x a)).1
        (congrArg (fun z => W.coord z (a + 1)) hx)
      choose y hy using h
      refine ⟨W.family n _ (fun a => W.half (a - n) a _ (y a)) fun a => W.half_half _ _ _ _,
        W.functor_ext fun a => ?_⟩
      exact (W.map_half _ a _ (y a)).trans ((congrArg _ (hy a)).trans (W.half_coord x a))
    · rintro ⟨y, rfl⟩
      refine W.functor_ext fun a => ?_
      match a with
      | 0 => rfl
      | a + 1 => exact (T.exact_mid a P _).2 ⟨W.coord y a, rfl⟩
  exact_right n P x := by
    constructor
    · intro hx
      have h (a : ℕ) := (T.exact_right a P (W.coord x (a + 1))).1
        (congrArg (fun z => W.coord z (a + 1)) hx)
      choose y hy using h
      refine ⟨W.family n _ (fun a => W.half (a - n) a _ (y a)) fun a => W.half_half _ _ _ _,
        W.functor_ext fun a => ?_⟩
      match a with
      | 0 =>
        have h₀ := congrArg (fun z => W.coord z 0) hx
        obtain ⟨z, hz⟩ := (T.exact_right (-1) P (show (T.A (-1 + 1)).obj (op P) from
          W.coord x 0)).1 h₀
        have : Subsingleton ((proj₂.op ⋙ incl.op ⋙ T.A (-1)).obj (op P)) :=
          hT (-1) (by norm_num) P.snd
        rw [Subsingleton.elim z 0, map_zero] at hz
        exact hz
      | a + 1 =>
        refine (W.δ_half (a - n) a P (y a)).trans ((congrArg _ (hy a)).trans ?_)
        rw [show (a : ℤ) - n = ((a + 1 : ℕ) : ℤ) - (n + 1) by push_cast; ring]
        exact W.half_coord x (a + 1)
    · rintro ⟨y, rfl⟩
      refine W.functor_ext fun a => ?_
      match a with
      | 0 => exact map_zero ((T.A (0 : ℕ)).map (TopPair.j P).op).hom
      | a + 1 => exact (T.exact_right a P _).2 ⟨W.coord y a, rfl⟩
  weakEquiv n S S' f hf := W.isIso_map n _ fun a => T.weakEquiv a f hf
  excision n S B U h := W.isIso_map n _ fun a => T.excision a S B U h
  additive n ι S := by
    constructor
    · intro x y hxy
      refine W.functor_ext fun a => (T.additive a ι S).1 (funext fun i => ?_)
      exact congrArg (fun z => W.coord (z i) a) hxy
    · intro y
      choose x hx using fun a : ℕ => (T.additive a ι S).2 fun i => W.coord (y i) a
      refine ⟨W.family n _ x fun a => (T.additive a ι S).1 (funext fun i => ?_),
        funext fun i => W.functor_ext fun a => congrFun (hx a) i⟩
      exact (W.map_half _ a _ _).trans ((congrArg _ (congrFun (hx a) i)).trans
        ((W.half_coord (y i) a).trans (congrFun (hx a) i).symm))

/-! ### Products -/

section Products

variable (T) (S : TopCat.{u})

/-- The product of elements of degrees `a` and `b` in degree `c`: zero unless `a + b = c`. -/
def mulAt (a b c : ℕ) : (T.A a).obj (op (incl.obj S)) →+ (T.A b).obj (op (incl.obj S)) →+
    (T.A c).obj (op (incl.obj S)) :=
  if h : (a : ℤ) + b = c then T.mul S h else 0

variable {T S}

/-- The product in the degree `a + b`. -/
theorem mulAt_eq {a b c : ℕ} (h : (a : ℤ) + b = c) : mulAt T S a b c = T.mul S h :=
  dif_pos h

/-- The product of elements of weights `d / 2` and `e / 2` has weight `(d + e) / 2`. -/
theorem half_mulAt (d e : ℤ) (a b c : ℕ) (x : (T.A a).obj (op (incl.obj S)))
    (y : (T.A b).obj (op (incl.obj S))) (hx : W.half d a _ x = x) (hy : W.half e b _ y = y) :
    W.half (d + e) c (incl.obj S) (mulAt T S a b c x y) = mulAt T S a b c x y := by
  unfold mulAt
  split_ifs with h
  · exact W.half_mul d e h S x y hx hy
  · exact map_zero _

/-- Induced maps respect the products. -/
theorem map_mulAt {S' : TopCat.{u}} (f : S' ⟶ S) (a b c : ℕ)
    (x : (T.A a).obj (op (incl.obj S))) (y : (T.A b).obj (op (incl.obj S))) :
    ((T.A c).map (incl.map f).op).hom (mulAt T S a b c x y) =
      mulAt T S' a b c (((T.A a).map (incl.map f).op).hom x)
        (((T.A b).map (incl.map f).op).hom y) := by
  unfold mulAt
  split_ifs with h
  · exact T.map_mul f h x y
  · exact map_zero _

/-- The product of two families. -/
def mulFamily (x y : ∀ a : ℕ, (T.A a).obj (op (incl.obj S))) (c : ℕ) :
    (T.A c).obj (op (incl.obj S)) :=
  ∑ p ∈ Finset.antidiagonal c, mulAt T S p.1 p.2 c (x p.1) (y p.2)

/-- The element of degree zero of a product. -/
theorem mulFamily_zero (x y : ∀ a : ℕ, (T.A a).obj (op (incl.obj S))) :
    mulFamily x y 0 = mulAt T S 0 0 0 (x 0) (y 0) := by
  rw [mulFamily, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]

/-- The product is additive on the right. -/
theorem mulFamily_add (x y z : ∀ a : ℕ, (T.A a).obj (op (incl.obj S))) (c : ℕ) :
    mulFamily x (fun a => y a + z a) c = mulFamily x y c + mulFamily x z c := by
  simp only [mulFamily, map_add, Finset.sum_add_distrib]

/-- The product is additive on the left. -/
theorem add_mulFamily (x y z : ∀ a : ℕ, (T.A a).obj (op (incl.obj S))) (c : ℕ) :
    mulFamily (fun a => x a + y a) z c = mulFamily x z c + mulFamily y z c := by
  simp only [mulFamily, map_add, AddMonoidHom.add_apply, Finset.sum_add_distrib]

/-- Induced maps respect the products of families. -/
theorem map_mulFamily {S' : TopCat.{u}} (f : S' ⟶ S)
    (x y : ∀ a : ℕ, (T.A a).obj (op (incl.obj S))) (c : ℕ) :
    ((T.A c).map (incl.map f).op).hom (mulFamily x y c) =
      mulFamily (fun a => ((T.A a).map (incl.map f).op).hom (x a))
        (fun a => ((T.A a).map (incl.map f).op).hom (y a)) c := by
  simp only [mulFamily, map_sum, map_mulAt]

/-- The product of families is associative. -/
theorem mulFamily_assoc (x y z : ∀ a : ℕ, (T.A a).obj (op (incl.obj S))) (c : ℕ) :
    mulFamily (mulFamily x y) z c = mulFamily x (mulFamily y z) c := by
  simp only [mulFamily, map_sum, AddMonoidHom.finsetSum_apply]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p => ⟨(p.2.1, p.2.2 + p.1.2), (p.2.2, p.1.2)⟩)
    (fun p => ⟨(p.1.1 + p.2.1, p.2.2), (p.1.1, p.2.1)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨d, l⟩, ⟨a, b⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, and_true]
    omega
  · rintro ⟨⟨a, e⟩, ⟨b, l⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, and_true]
    omega
  · rintro ⟨⟨d, l⟩, ⟨a, b⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h ⊢
    obtain ⟨h₁, h₂⟩ := h
    subst h₂
    rfl
  · rintro ⟨⟨a, e⟩, ⟨b, l⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h ⊢
    obtain ⟨h₁, h₂⟩ := h
    subst h₂
    rfl
  · rintro ⟨⟨d, l⟩, ⟨a, b⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h ⊢
    obtain ⟨h₁, h₂⟩ := h
    subst h₂
    subst h₁
    rw [mulAt_eq (show ((a : ℕ) : ℤ) + b = ((a + b : ℕ) : ℤ) by push_cast; ring),
      mulAt_eq (show ((a + b : ℕ) : ℤ) + l = ((a + b + l : ℕ) : ℤ) by push_cast; ring),
      mulAt_eq (show ((b : ℕ) : ℤ) + l = ((b + l : ℕ) : ℤ) by push_cast; ring),
      mulAt_eq (show ((a : ℕ) : ℤ) + ((b + l : ℕ) : ℤ) = ((a + b + l : ℕ) : ℤ) by
        push_cast; ring)]
    exact T.mul_assoc S _ _ _ _ _ _ _

/-- The products of the periodic theory. -/
def mul (S : TopCat.{u}) {n m k : ℤ} (h : n + m = k) :
    (W.functor n).obj (op (incl.obj S)) →+ (W.functor m).obj (op (incl.obj S)) →+
      (W.functor k).obj (op (incl.obj S)) :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
      (fun y => W.family k _ (mulFamily (W.coord x) (W.coord y)) fun c => by
        unfold mulFamily
        rw [map_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [← Finset.mem_antidiagonal.1 hp, ← h,
          show ((p.1 + p.2 : ℕ) : ℤ) - (n + m) = (p.1 - n) + (p.2 - m) by push_cast; ring]
        exact W.half_mulAt _ _ _ _ _ _ _ (W.half_coord x _) (W.half_coord y _))
      fun y z => W.functor_ext fun c => mulFamily_add (W.coord x) (W.coord y) (W.coord z) c)
    fun x z => AddMonoidHom.ext fun y => W.functor_ext fun c =>
      add_mulFamily (W.coord x) (W.coord z) (W.coord y) c

/-- The elements of a product. -/
theorem coord_mul {n m k : ℤ} (h : n + m = k) (x : (W.functor n).obj (op (incl.obj S)))
    (y : (W.functor m).obj (op (incl.obj S))) (c : ℕ) :
    W.coord (W.mul S h x y) c = mulFamily (W.coord x) (W.coord y) c :=
  rfl

/-- The family of the unit. -/
def oneFamily (T : MultiplicativeCohomologyTheory.{u}) (S : TopCat.{u}) :
    ∀ a : ℕ, (T.A a).obj (op (incl.obj S))
  | 0 => T.one S
  | _ + 1 => 0

/-- The unit of the periodic theory. -/
def one (S : TopCat.{u}) : (W.functor 0).obj (op (incl.obj S)) :=
  W.family 0 _ (oneFamily T S) fun a => match a with
    | 0 => W.part_one S
    | _ + 1 => map_zero _

/-- The unit is neutral on the left. -/
theorem oneFamily_mul (x : ∀ a : ℕ, (T.A a).obj (op (incl.obj S))) (c : ℕ) :
    mulFamily (oneFamily T S) x c = x c := by
  unfold mulFamily
  rw [Finset.sum_eq_single (0, c)]
  · rw [mulAt_eq (show ((0 : ℕ) : ℤ) + c = c by simp)]
    exact T.one_mul S _ _
  · rintro ⟨a, b⟩ h h'
    match a with
    | 0 => exact absurd (by simpa using h) (fun hb => h' (by rw [← hb]))
    | a + 1 => exact congrArg (fun g => g (x b)) (map_zero (mulAt T S (a + 1) b c))
  · simp

/-- The unit is neutral on the right. -/
theorem mul_oneFamily (x : ∀ a : ℕ, (T.A a).obj (op (incl.obj S))) (c : ℕ) :
    mulFamily x (oneFamily T S) c = x c := by
  unfold mulFamily
  rw [Finset.sum_eq_single (c, 0)]
  · rw [mulAt_eq (show (c : ℤ) + ((0 : ℕ) : ℤ) = c by simp)]
    exact T.mul_one S _ _
  · rintro ⟨a, b⟩ h h'
    match b with
    | 0 => exact absurd (by simpa using h) (fun hb => h' (by rw [← hb]))
    | b + 1 => exact map_zero (mulAt T S a (b + 1) c (x a))
  · simp

/-- A family in `Aⁿ` has no elements in the degrees of the other parity. -/
theorem coord_eq_zero {n : ℤ} {P : TopPair.{u}} (x : (W.functor n).obj (op P)) (a : ℕ)
    (h : ¬Even ((a : ℤ) - n)) : W.coord x a = 0 := by
  have h' := W.half_coord x a
  rw [half, if_neg h] at h'
  exact h'.symm

/-- The product is graded commutative. -/
theorem mul_comm {n m k : ℤ} (h : n + m = k) (h' : m + n = k)
    (x : (W.functor n).obj (op (incl.obj S))) (y : (W.functor m).obj (op (incl.obj S))) :
    W.mul S h x y = ((n * m).negOnePow : ℤ) • W.mul S h' y x := by
  refine W.functor_ext fun c => ?_
  change mulFamily (W.coord x) (W.coord y) c =
    ((n * m).negOnePow : ℤ) • mulFamily (W.coord y) (W.coord x) c
  unfold mulFamily
  rw [Finset.smul_sum, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := Finset.mem_antidiagonal.1 hp
  by_cases hx : Even ((p.2 : ℤ) - n)
  · by_cases hy : Even ((p.1 : ℤ) - m)
    · have e : ((p.2 : ℤ) * p.1).negOnePow = (n * m).negOnePow := by
        rw [Int.negOnePow_eq_iff]
        obtain ⟨i, hi⟩ := hx
        obtain ⟨j, hj⟩ := hy
        exact ⟨i * p.1 + n * j, by linear_combination (p.1 : ℤ) * hi + n * hj⟩
      rw [← e, mulAt_eq (show (p.1 : ℤ) + p.2 = c by exact_mod_cast hp'),
        Prod.fst_swap, Prod.snd_swap,
        mulAt_eq (show (p.2 : ℤ) + p.1 = c by rw [_root_.add_comm]; exact_mod_cast hp')]
      exact T.mul_comm S _ _ _ _
    · rw [W.coord_eq_zero y p.1 hy]
      simp only [Prod.fst_swap, Prod.snd_swap, W.coord_eq_zero y p.1 hy, map_zero,
        AddMonoidHom.zero_apply, smul_zero]
  · simp only [Prod.fst_swap, Prod.snd_swap, W.coord_eq_zero x p.2 hx, map_zero,
      AddMonoidHom.zero_apply, smul_zero]

/-- If a map of pairs pulls a class back to zero, the class has products with the classes of the space
that are pulled back to zero. -/
theorem exists_mul_of_map_eq_zero {P Q : TopPair.{u}} (f : P ⟶ Q) {n m k : ℤ} (h : n + m = k)
    (y : (incl.op ⋙ T.A m).obj (op Q.fst)) (z : (T.A n).obj (op Q))
    (hz : ((T.A n).map f.op).hom z = 0) : ∃ w : (T.A k).obj (op Q),
      ((T.A k).map f.op).hom w = 0 ∧
        ((T.A k).map (j Q).op).hom w = T.mul Q.fst h (((T.A n).map (j Q).op).hom z) y := by
  obtain ⟨n, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by ring⟩
  obtain ⟨k, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by ring⟩
  obtain ⟨w, hw, hw'⟩ := T.δ_mul f (by omega) h 0 y z (hz.trans (map_zero _).symm)
  refine ⟨w, hw.trans ?_, hw'⟩
  rw [map_zero]
  exact map_zero _

/-- The connecting homomorphisms are compatible with the products of families. -/
theorem exists_connecting_mul {P Q : TopPair.{u}} (f : P ⟶ Q) {n m k : ℤ} (h : n + m = k)
    (h' : n + 1 + m = k + 1) (x : (W.functor n).obj (op (incl.obj P.snd)))
    (y : (W.functor m).obj (op (incl.obj Q.fst))) (z : (W.functor (n + 1)).obj (op Q))
    (hz : ((W.functor (n + 1)).map f.op).hom z = ((W.connecting n).app (op P)).hom x) :
    ∃ w : (W.functor (k + 1)).obj (op Q),
      ((W.functor (k + 1)).map f.op).hom w = ((W.connecting k).app (op P)).hom
        (W.mul P.snd h x (((W.functor m).map (incl.map (P.map ≫ Hom.fst f)).op).hom y)) ∧
      ((W.functor (k + 1)).map (j Q).op).hom w =
        W.mul Q.fst h' (((W.functor (n + 1)).map (j Q).op).hom z) y := by
  let y' := ((W.functor m).map (incl.map (P.map ≫ Hom.fst f)).op).hom y
  let z' := ((W.functor (n + 1)).map (j Q).op).hom z
  let v : ∀ (c : ℕ), ℕ × ℕ → (T.A c).obj (op P)
    | c + 1, (a + 1, b) =>
      ((T.δ c).app (op P)).hom (mulAt T P.snd a b c (W.coord x a) (W.coord y' b))
    | _, _ => 0
  have key (c : ℕ) (p : ℕ × ℕ) : ∃ w : (T.A c).obj (op Q), ((T.A c).map f.op).hom w = v c p ∧
      ((T.A c).map (j Q).op).hom w =
        mulAt T Q.fst p.1 p.2 c (W.coord z' p.1) (W.coord y p.2) := by
    obtain ⟨a, b⟩ := p
    by_cases hc : (a : ℤ) + b = c
    · rw [mulAt_eq hc]
      match c, a with
      | c, 0 =>
        have hv : v c (0, b) = 0 := by cases c <;> rfl
        rw [hv]
        exact exists_mul_of_map_eq_zero f hc _ _ (congrArg (fun q => W.coord q 0) hz)
      | 0, a + 1 => exact absurd hc (by omega)
      | c + 1, a + 1 =>
        have hc' : (a : ℤ) + b = c := by push_cast at hc; omega
        refine (T.δ_mul f hc' hc (W.coord x a) (W.coord y b) (W.coord z (a + 1))
          (congrArg (fun q => W.coord q (a + 1)) hz)).imp fun w hw => ⟨hw.1.trans ?_, hw.2⟩
        change _ = ((T.δ c).app (op P)).hom (mulAt T P.snd a b c _ _)
        rw [mulAt_eq hc']
        rfl
    · refine ⟨0, (map_zero _).trans ?_, (map_zero _).trans ?_⟩
      · match c, a with
        | 0, _ => rfl
        | _ + 1, 0 => rfl
        | c + 1, a + 1 =>
          change 0 = ((T.δ c).app (op P)).hom (mulAt T P.snd a b c _ _)
          rw [mulAt, dif_neg fun h => hc (by push_cast; omega)]
          exact (map_zero _).symm
      · rw [mulAt, dif_neg hc]
        rfl
  choose w hw hw' using key
  refine ⟨W.family (k + 1) Q (fun c => W.half (c - (k + 1 : ℤ)) c Q
    (∑ p ∈ Finset.antidiagonal c, w c p)) fun c => W.half_half _ _ _ _,
    W.functor_ext fun c => ?_, W.functor_ext fun c => ?_⟩
  · refine (W.map_half _ c f _).trans ((congrArg _ ?_).trans (W.half_coord _ c))
    rw [map_sum, Finset.sum_congr rfl fun p _ => hw c p]
    match c with
    | 0 => exact Finset.sum_eq_zero fun _ _ => rfl
    | c + 1 =>
      rw [Finset.Nat.sum_antidiagonal_succ]
      exact (zero_add _).trans (map_sum _ _ _).symm
  · refine (W.map_half _ c (j Q) _).trans ((congrArg _ ?_).trans (W.half_coord _ c))
    rw [map_sum, Finset.sum_congr rfl fun p _ => hw' c p]
    rfl

end Products

/-- The periodic theory. -/
def periodic (hT : ∀ n < 0, ∀ S : TopCat.{u}, Subsingleton ((T.A n).obj (op (incl.obj S)))) :
    MultiplicativeCohomologyTheory.{u} where
  toCohomologyTheory := W.theory hT
  mul S _ _ _ h := W.mul S h
  one S := W.one S
  one_mul _ _ _ _ := W.functor_ext fun c => oneFamily_mul _ c
  mul_one _ _ _ _ := W.functor_ext fun c => mul_oneFamily _ c
  mul_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ := W.functor_ext fun c => mulFamily_assoc _ _ _ c
  mul_comm _ _ _ _ h h' x y := W.mul_comm h h' x y
  map_mul f _ _ _ _ x y := W.functor_ext fun c => map_mulFamily f (W.coord x) (W.coord y) c
  map_one f := W.functor_ext fun a => match a with
    | 0 => T.map_one f
    | _ + 1 => map_zero _
  δ_mul f _ _ _ h h' x y z hz := W.exists_connecting_mul f h h' x y z hz

end Weights

end ComplementaryLemmas.PeriodicCohomology
