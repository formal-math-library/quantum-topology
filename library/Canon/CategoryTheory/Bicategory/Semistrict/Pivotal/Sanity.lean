import Canon.CategoryTheory.Bicategory.Semistrict.Pivotal
import Canon.Lemmas.Bicategory.ActionDeloopTwist
import Canon.Lemmas.Bicategory.CodiscreteWords
import Canon.Lemmas.Bicategory.CongruenceGray
import Canon.Lemmas.Bicategory.ParityDeloop
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for pivotal structures on monoidal planar pivotal 2-categories

The tests use the semistrict monoidal 2-categories `ActionDeloop.monoidal (trivialData Q ℤ ℚ)`
of a group `Q`: the objects are the elements of `Q`, with the multiplication of `Q` as tensor
product, the 1-morphisms from an object to itself are the integers, composed by addition, the
2-morphisms from a 1-morphism to itself are the rational numbers, composed by multiplication,
tensoring with an object keeps the elements, and the interchange 2-isomorphisms are identities.

A monoidal planar pivotal structure there chooses the adjoint `-a` of `a` and a unit `η(a)`,
a non-zero rational number multiplicative in `a`.  A pivotal structure chooses the dual object
`x⁻¹` of `x`, two folds `i_x` and `e_x`, which are integers, and two cusps `C_x` and `D_x`,
which are non-zero rational numbers.  The tests show that the folds are `0`, that `C` is
multiplicative with `D_x = C_{x⁻¹}` and `D_x * C_x = 1`, and that `η(a) ^ 4 = 1`.

With units `2 ^ a` there is no pivotal structure, and the right-over twist of `1` is `1 / 4`,
which shows the unit and the counit among its factors.

A last model, `ActionDeloop.parityData`, has the integers modulo two as 1-morphisms and the
interchange 2-isomorphism `(-1) ^ (a * b)`.  There the folds of the object `n` are the parity of
`n`, the interchangers of folds enter the swallowtail equation, the cusps of tensor products and
the twist, and the cusps `C_n = 2 ^ n * (-1) ^ (n * (n - 1) / 2)` and `D_n = C_{-n}` are a pivotal
structure, with the right-over twist `4 ^ (-n) * (-1) ^ f` of a 1-morphism `f` at `n`.

In these models a snake is an identity and the two mates of a 1-morphism are equal.  They are not
in `CodiscreteGray.monoidal`, where the objects and the 1-morphisms are words and any two parallel
1-morphisms are isomorphic.  There too is a pivotal structure, so every composite of 2-morphisms in
the conditions is formed of 2-morphisms that follow each other on the nose, without relations
between the folds.
-/

namespace CategoryTheory.Bicategory.SemistrictPivotalSanity

section Words

open SemistrictMonoidal Supplements.CodiscreteGray

/-- The pivotal structure on the words in two letters: the dual object of a word is the dual word,
the folds are the reversed word and the dual word, and the cusps `C` and `D` are the number of the
word and its inverse. -/
def wordPivotal : Pivotal (planarPivotal (FreeMonoid Bool) (FreeMonoid Bool) ℚ) where
  dualObj := dualObject
  coev := wordCoev
  ev := wordEv
  cuspC x := isoOfUnit _ _ (weight x.as)
  cuspD x := isoOfUnit _ _ (weight x.as)⁻¹
  swallowtail_ev x :=
    ⟨hom_ext (by simp), hom_ext (by simp [mul_assoc]), hom_ext (by simp [mul_assoc]),
      hom_ext (by simp), elt_injective (by simp)⟩
  swallowtail_coev x :=
    ⟨hom_ext (by simp), hom_ext (by simp), hom_ext (by simp), hom_ext (by simp),
      elt_injective (by simp)⟩
  dualObj_unit := Obj.ext (by simp)
  dualObj_tensorObj x y := Obj.ext (by simp)
  coev_unit := hom_ext (by simp)
  ev_unit := hom_ext (by simp)
  coev_tensorObj x y := hom_ext (by simp)
  ev_tensorObj x y := hom_ext (by simp)
  cuspC_unit := ⟨hom_ext (by simp), elt_injective (by simp)⟩
  cuspD_unit := ⟨hom_ext (by simp), elt_injective (by simp)⟩
  cuspC_tensorObj x y :=
    ⟨hom_ext (by simp [mul_assoc]), hom_ext (by simp [mul_assoc]), hom_ext (by simp),
      elt_injective (by simp [mul_comm])⟩
  cuspD_tensorObj x y :=
    ⟨hom_ext (by simp), hom_ext (by simp [mul_assoc]), hom_ext (by simp [mul_assoc]),
      elt_injective (by simp)⟩
  dualObj_dualObj x := Obj.ext (by simp)
  dual_ev x := hom_ext (by simp)
  mate_cuspD x :=
    ⟨hom_ext (by simp), hom_ext (by simp), elt_injective (by simp)⟩
  twist_eq {x y} f :=
    ⟨cell _ _ (((weight x.as)⁻¹ * (weight y.as)⁻¹ : ℚˣ) : ℚ),
      cell _ _ (((weight x.as)⁻¹ * (weight y.as)⁻¹ : ℚˣ) : ℚ), hom_ext (by simp [mul_assoc]),
      hom_ext (by simp [mul_assoc]),
      ⟨hom_ext (by simp), hom_ext (by simp), hom_ext (by simp), hom_ext (by simp [mul_assoc]),
        hom_ext (by simp [mul_assoc]), hom_ext (by simp [mul_assoc]), hom_ext (by simp),
        elt_injective (by simp [mul_comm])⟩,
      ⟨hom_ext (by simp), hom_ext (by simp), hom_ext (by simp), hom_ext (by simp [mul_assoc]),
        hom_ext (by simp [mul_assoc]), hom_ext (by simp [mul_assoc]), hom_ext (by simp),
        elt_injective (by simp [mul_comm])⟩,
      elt_injective (by simp)⟩
-- inhabitant: Pivotal wordPivotal

/-- **Words.**  There is a pivotal structure on the words in two letters in which the fold `i` of a
word is the reversed word, and the fold `e` is the dual word. -/
theorem exists_pivotal_words :
    ∃ S : Pivotal (planarPivotal (FreeMonoid Bool) (FreeMonoid Bool) ℚ), ∀ x,
      S.dualObj x = dualObject x ∧ Hom.elt (S.coev x) = star x.as ∧
        Hom.elt (S.ev x) = dualWord x.as :=
  ⟨wordPivotal, fun _ => ⟨rfl, rfl, rfl⟩⟩

/-- In the pivotal structure on words the left mate of `w` at the letter `true` is the word
`false w true`, and the right mate is `true w false`. -/
theorem wordPivotal_mates (w : FreeMonoid Bool) :
    Hom.elt (leftMate _ wordPivotal.dualObj wordPivotal.coev wordPivotal.ev
        wordPivotal.dualObj_dualObj (hom (⟨.of true⟩ : WordObj) ⟨.of true⟩ w)) =
      .of false * (w * .of true) ∧
    Hom.elt (rightMate _ wordPivotal.dualObj wordPivotal.coev wordPivotal.ev
        (hom (⟨.of true⟩ : WordObj) ⟨.of true⟩ w)) = .of true * (w * .of false) :=
  ⟨leftMate_elt _ _ _ _ _, rightMate_elt _ _ _ _⟩

/-- In the pivotal structure on words neither snake of the letter `true` is an identity, and the
snake of its dual object is another word than its dual snake. -/
theorem wordPivotal_snakes :
    Hom.elt (snake _ wordPivotal.dualObj wordPivotal.coev wordPivotal.ev (⟨.of true⟩ : WordObj)) =
        .of true * .of false ∧
      Hom.elt (dualSnake _ wordPivotal.dualObj wordPivotal.coev wordPivotal.ev
        (⟨.of true⟩ : WordObj)) = .of true * .of false ∧
      Hom.elt (snake _ wordPivotal.dualObj wordPivotal.coev wordPivotal.ev
        (wordPivotal.dualObj (⟨.of true⟩ : WordObj))) = .of false * .of true :=
  ⟨snake_elt _ _ _ _, dualSnake_elt _ _ _ _, snake_elt _ _ _ _⟩

end Words

section Congruence

open SemistrictMonoidal FurtherNotions.CongruenceGray

/-- Let the objects be the elements of a monoid, with one 1-morphism between congruent elements and
trivial interchangers. Then the cusps `C` of an object and of its dual object are inverse to each
other: the swallowtail equation (C1) makes the cusp `D` the inverse of the first, and by (C6) it is
the second. -/
theorem elt_cuspC_mul_elt_cuspC_dualObj {Q : Type} [Monoid Q] {r : Con Q} {K : Type}
    [CommMonoid K] (S : Pivotal (planarPivotal r K)) (x : Obj r K) :
    elt (S.cuspC x).hom * elt (S.cuspC (S.dualObj x)).hom = 1 := by
  obtain ⟨_, _, _, _, h⟩ := S.swallowtail_ev x
  obtain ⟨_, _, h'⟩ := S.mate_cuspD x
  have h := congrArg elt h
  have h' := congrArg elt h'
  simp only [elt_comp, elt_eqToHom, elt_whiskerLeft, elt_whiskerRight, elt_conjugateEquiv,
    elt_monoidal_tensorLeft_map, elt_monoidal_tensorRight_map, elt_monoidal_interchange_hom,
    elt_planarPivotal_adj_unit, elt_planarPivotal_adj_counit, elt_id, one_mul, mul_one] at h h'
  rw [← h', mul_comm, h]

end Congruence

open ActionDeloop SemistrictMonoidal

section General

variable {Q : Type} [Group Q] {P : (monoidal (trivialData Q ℤ ℚ)).PlanarPivotal} (S : Pivotal P)

/-- The dual object of `x` is `x⁻¹`. -/
theorem dualObj_as (x : Obj Q ℤ ℚ) : (S.dualObj x).as = x.as⁻¹ := by
  have h : (1 : Q) = (S.dualObj x).as * x.as := Hom.eq (S.coev x)
  exact eq_inv_of_mul_eq_one_left h.symm

/-- The cusp `C_x` exists only if the folds of `x` add up to `0`. -/
theorem coev_elt_add_ev_elt (x : Obj Q ℤ ℚ) : Hom.elt (S.coev x) + Hom.elt (S.ev x) = 0 := by
  simpa using elt₁_eq_of_hom₂ (S.cuspC x).hom

/-- (C3) The fold `i` of a tensor product is the sum of the folds. -/
theorem coev_elt_tensorObj (x y : Obj Q ℤ ℚ) :
    Hom.elt (S.coev ((monoidal (trivialData Q ℤ ℚ)).tensorObj x y)) =
      Hom.elt (S.coev y) + Hom.elt (S.coev x) := by
  simpa using congrArg Hom.elt (S.coev_tensorObj x y)

/-- (C5) The fold `e_x` is the negative of the fold `i` of the dual object. -/
theorem ev_elt (x : Obj Q ℤ ℚ) : Hom.elt (S.ev x) = -Hom.elt (S.coev (S.dualObj x)) := by
  have h := congrArg Hom.elt (S.dual_ev x)
  rw [dual_elt] at h
  simpa [neg_eq_iff_eq_neg] using h

/-- The fold `i` of the unit object is `0`. -/
theorem coev_elt_unit :
    Hom.elt (S.coev (monoidal (trivialData Q ℤ ℚ)).tensorUnit) = 0 := by
  rw [S.coev_unit, eqToHom_elt₁]

/-- (C3) and (C5) together: the folds `i_x` are `0`. -/
theorem coev_elt (x : Obj Q ℤ ℚ) : Hom.elt (S.coev x) = 0 := by
  have h₁ := coev_elt_tensorObj S x (S.dualObj x)
  have h₂ : (monoidal (trivialData Q ℤ ℚ)).tensorObj x (S.dualObj x) =
      (monoidal (trivialData Q ℤ ℚ)).tensorUnit := Obj.ext (by simp [dualObj_as])
  rw [h₂, coev_elt_unit] at h₁
  have h₃ := coev_elt_add_ev_elt S x
  rw [ev_elt] at h₃
  omega

/-- The folds `e_x` are `0`. -/
theorem ev_elt_eq_zero (x : Obj Q ℤ ℚ) : Hom.elt (S.ev x) = 0 := by
  rw [ev_elt, coev_elt, neg_zero]

/-- (C4) The cusp `C` of a tensor product is the product of the cusps. -/
theorem cuspC_elt_tensorObj (x y : Obj Q ℤ ℚ) :
    Hom₂.elt (S.cuspC ((monoidal (trivialData Q ℤ ℚ)).tensorObj x y)).hom =
      Hom₂.elt (S.cuspC y).hom * Hom₂.elt (S.cuspC x).hom := by
  obtain ⟨h₁, h₂, h₃, e⟩ := S.cuspC_tensorObj x y
  simpa using congrArg Hom₂.elt e

/-- (C1) The swallowtail equation: the cusps `D_x` and `C_x` are inverse to each other. -/
theorem cuspD_elt_mul_cuspC_elt (x : Obj Q ℤ ℚ) :
    Hom₂.elt (S.cuspD x).hom * Hom₂.elt (S.cuspC x).hom = 1 := by
  obtain ⟨h₁, h₂, h₃, h₄, e⟩ := S.swallowtail_ev x
  simpa using congrArg Hom₂.elt e

/-- (C6) The cusp `D_x` is the cusp `C` of the dual object. -/
theorem cuspD_elt (x : Obj Q ℤ ℚ) :
    Hom₂.elt (S.cuspD x).hom = Hom₂.elt (S.cuspC (S.dualObj x)).hom := by
  obtain ⟨h₁, h₂, e⟩ := S.mate_cuspD x
  have h := congrArg Hom₂.elt e
  have h₃ : Hom₂.elt (P.adj (dualSnake (monoidal (trivialData Q ℤ ℚ)) S.dualObj S.coev S.ev
      x)).counit = 1 := by
    rw [← adj_counit_elt_id P.toPlanarPivotal (S.dualObj x)]
    exact adj_counit_elt_congr P.toPlanarPivotal rfl rfl (by simp [coev_elt, ev_elt_eq_zero])
  simpa [h₃, adj_unit_elt_id P.toPlanarPivotal] using h

/-- The chosen units and counits of a monoidal planar pivotal structure are given by a function
`U` of the element of the 1-morphism, with `U a * U (-a) = 1`. -/
theorem exists_adj_unit_elt_eq (P : (monoidal (trivialData Q ℤ ℚ)).PlanarPivotal) :
    ∃ U : ℤ → ℚ, (∀ a, U a * U (-a) = 1) ∧ ∀ {w w' : Obj Q ℤ ℚ} (g : w ⟶ w'),
      Hom₂.elt (P.adj g).unit = U (Hom.elt g) ∧ Hom₂.elt (P.adj g).counit = U (-Hom.elt g) := by
  have hU : ∀ a : ℤ, Hom₂.elt (P.adj (hom (⟨1⟩ : Obj Q ℤ ℚ) a)).unit *
      Hom₂.elt (P.adj (hom (⟨1⟩ : Obj Q ℤ ℚ) (-a))).unit = 1 := fun a => by
    rw [← adj_unit_elt_comp P.toPlanarPivotal, ← adj_unit_elt_id P.toPlanarPivotal ⟨1⟩]
    exact adj_unit_elt_congr P.toPlanarPivotal rfl rfl (by simp)
  have hg : ∀ {w w' : Obj Q ℤ ℚ} (g : w ⟶ w'), Hom₂.elt (P.adj g).unit =
      Hom₂.elt (P.adj (hom (⟨1⟩ : Obj Q ℤ ℚ) (Hom.elt g))).unit := fun g => by
    simpa using adj_unit_elt_eq_twist P g
  refine ⟨fun a => Hom₂.elt (P.adj (hom (⟨1⟩ : Obj Q ℤ ℚ) a)).unit, hU, fun g => ⟨hg g, ?_⟩⟩
  have h₁ := adj_unit_elt_mul_adj_counit_elt P.toPlanarPivotal g
  rw [hg g] at h₁
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h₁) (h₁.trans (hU _).symm)

include S in
/-- (C8) The chosen unit of a 1-morphism has fourth power `1`. -/
theorem adj_unit_elt_pow_four {x y : Obj Q ℤ ℚ} (f : x ⟶ y) :
    Hom₂.elt (P.adj f).unit ^ 4 = 1 := by
  obtain rfl : x = y := eq_of_hom f
  obtain ⟨θ, θ', h₁, h₂, hθ, hθ', e⟩ := S.twist_eq f
  have h := congrArg Hom₂.elt e
  rw [comp_elt, comp_elt, eqToHom_elt, eqToHom_elt, one_mul, mul_one, conjugateEquiv_elt,
    elt_eq_of_isRightOverTwist _ _ _ _ _ _ _ _ _ _ hθ,
    elt_eq_of_isRightOverTwist _ _ _ _ _ _ _ _ _ _ hθ'] at h
  obtain ⟨U, hU, hP⟩ := exists_adj_unit_elt_eq P
  simp only [hP, leftMate_elt, rightMate_elt, dual_elt, coev_elt, ev_elt_eq_zero, trivialData_act,
    trivialData_twist, trivialData_c, inv_one, Units.val_one, mul_one, add_zero, zero_add,
    neg_neg] at h
  have hD := hom_elt_mul_inv_elt (S.cuspD x)
  have hC := hom_elt_mul_inv_elt (S.cuspC x)
  have key : Hom₂.elt (S.cuspD x).hom * Hom₂.elt (S.cuspD x).inv *
      (Hom₂.elt (S.cuspC x).hom * Hom₂.elt (S.cuspC x).inv) *
        (U (Hom.elt f) * U (-Hom.elt f)) ^ 2 =
      Hom₂.elt (S.cuspD x).hom * Hom₂.elt (S.cuspD x).inv *
        (Hom₂.elt (S.cuspC x).hom * Hom₂.elt (S.cuspC x).inv) *
        (U (Hom.elt f) * U (-Hom.elt f)) * U (Hom.elt f) ^ 4 := by
    linear_combination
      (Hom₂.elt (S.cuspD x).inv * Hom₂.elt (S.cuspC x).hom * U (Hom.elt f) ^ 2) * h
  rw [hD, hC, hU] at key
  rw [(hP f).1]
  simpa using key.symm

end General

section Example

variable {Q : Type} [Group Q]

/-- The unit `(-1) ^ a` of an integer `a`, as a non-zero rational number. -/
def negOnePow (a : ℤ) : ℚˣ :=
  Units.map (Int.castRingHom ℚ : ℤ →* ℚ) a.negOnePow

/-- The units `(-1) ^ a` are multiplicative. -/
theorem negOnePow_add (a b : ℤ) : negOnePow (a + b) = negOnePow a * negOnePow b := by
  simp [negOnePow, Int.negOnePow_add]

/-- The unit `(-1) ^ 0` is `1`. -/
@[simp]
theorem negOnePow_zero : negOnePow 0 = 1 := by
  simp [negOnePow]

/-- The unit `(-1) ^ a` has square `1`. -/
@[simp]
theorem negOnePow_mul_self (a : ℤ) : negOnePow a * negOnePow a = 1 := by
  rw [negOnePow, ← map_mul, Int.units_mul_self, map_one]

/-- The unit `(-1) ^ a` has square `1`, as a rational number. -/
@[simp]
theorem negOnePow_val_mul_self (a : ℤ) : (negOnePow a : ℚ) * (negOnePow a : ℚ) = 1 := by
  rw [← Units.val_mul, negOnePow_mul_self, Units.val_one]

/-- The unit `(-1) ^ a` is its own inverse. -/
@[simp]
theorem negOnePow_inv (a : ℤ) : (negOnePow a)⁻¹ = negOnePow a :=
  inv_eq_of_mul_eq_one_right (negOnePow_mul_self a)

/-- The unit `(-1) ^ (-a)` is `(-1) ^ a`. -/
@[simp]
theorem negOnePow_neg (a : ℤ) : negOnePow (-a) = negOnePow a := by
  rw [negOnePow, Int.negOnePow_neg, negOnePow]

/-- The pivotal structure of a homomorphism `C` from `Q` to the non-zero rational numbers, on
the monoidal planar pivotal structure with the chosen units `(-1) ^ a`: the dual object of `x`
is `x⁻¹`, the folds are `0`, and the cusps are `C_x = C x` and `D_x = (C x)⁻¹`. -/
def homPivotal (C : Q →* ℚˣ) : Pivotal (trivialPlanar Q negOnePow negOnePow_add) where
  dualObj := ActionDeloop.inv
  coev x := coevHom (trivialData Q ℤ ℚ) x 0
  ev x := evHom (trivialData Q ℤ ℚ) x 0
  cuspC x := cuspCOfUnit (trivialData Q ℤ ℚ) (fun _ => 0) (fun _ => 0) (act_zero_add_zero _) x
    (C x.as)
  cuspD x := cuspDOfUnit (trivialData Q ℤ ℚ) (fun _ => 0) (fun _ => 0) (act_zero_add_zero _) x
    (C x.as)⁻¹
  swallowtail_ev x :=
    ⟨hom_ext (by simp), hom_ext (by simp), hom_ext (by simp), hom_ext (by simp),
      elt_injective (by simp)⟩
  swallowtail_coev x :=
    ⟨hom_ext (by simp), hom_ext (by simp), hom_ext (by simp), hom_ext (by simp),
      elt_injective (by simp)⟩
  dualObj_unit := Obj.ext (by simp)
  dualObj_tensorObj x y := Obj.ext (by simp)
  coev_unit := hom_ext (by simp)
  ev_unit := hom_ext (by simp)
  coev_tensorObj x y := hom_ext (by simp)
  ev_tensorObj x y := hom_ext (by simp)
  cuspC_unit := ⟨hom_ext (by simp), elt_injective (by simp)⟩
  cuspD_unit := ⟨hom_ext (by simp), elt_injective (by simp)⟩
  cuspC_tensorObj x y :=
    ⟨hom_ext (by simp), hom_ext (by simp), hom_ext (by simp),
      elt_injective (by simp [mul_comm])⟩
  cuspD_tensorObj x y :=
    ⟨hom_ext (by simp), hom_ext (by simp), hom_ext (by simp),
      elt_injective (by simp)⟩
  dualObj_dualObj x := Obj.ext (by simp)
  dual_ev x := hom_ext (by simp)
  mate_cuspD x :=
    ⟨hom_ext (by simp), hom_ext (by simp), elt_injective (by simp)⟩
  twist_eq {x y} f := by
    obtain rfl : x = y := eq_of_hom f
    obtain ⟨θ, hθ⟩ := exists_isRightOverTwist (trivialData Q ℤ ℚ) ActionDeloop.inv
      (fun x => coevHom (trivialData Q ℤ ℚ) x 0) (fun x => evHom (trivialData Q ℤ ℚ) x 0)
      (fun x => Obj.ext (by simp)) (trivialPlanar Q negOnePow negOnePow_add)
      (fun x => cuspCOfUnit (trivialData Q ℤ ℚ) (fun _ => 0) (fun _ => 0) (act_zero_add_zero _) x
        (C x.as))
      (fun x => cuspDOfUnit (trivialData Q ℤ ℚ) (fun _ => 0) (fun _ => 0) (act_zero_add_zero _) x
        (C x.as)⁻¹) f (by simp) (by simp)
    obtain ⟨θ', hθ'⟩ := exists_isRightOverTwist (trivialData Q ℤ ℚ) ActionDeloop.inv
      (fun x => coevHom (trivialData Q ℤ ℚ) x 0) (fun x => evHom (trivialData Q ℤ ℚ) x 0)
      (fun x => Obj.ext (by simp)) (trivialPlanar Q negOnePow negOnePow_add)
      (fun x => cuspCOfUnit (trivialData Q ℤ ℚ) (fun _ => 0) (fun _ => 0) (act_zero_add_zero _) x
        (C x.as))
      (fun x => cuspDOfUnit (trivialData Q ℤ ℚ) (fun _ => 0) (fun _ => 0) (act_zero_add_zero _) x
        (C x.as)⁻¹) ((trivialPlanar Q negOnePow negOnePow_add).dual f) (by simp) (by simp)
    refine ⟨θ, θ', hom_ext (by simp), hom_ext (by simp), hθ, hθ', elt_injective ?_⟩
    rw [comp_elt, comp_elt, eqToHom_elt, eqToHom_elt, one_mul, mul_one, conjugateEquiv_elt,
      elt_eq_of_isRightOverTwist _ _ _ _ _ _ _ _ _ _ hθ,
      elt_eq_of_isRightOverTwist _ _ _ _ _ _ _ _ _ _ hθ']
    simp only [cuspDOfUnit_hom_elt, cuspCOfUnit_inv_elt, trivialPlanar_adj_unit_elt,
      trivialPlanar_adj_counit_elt, trivialPlanar_dual_elt, leftMate_elt, rightMate_elt,
      coevHom_elt, evHom_elt, trivialData_act, trivialData_twist, trivialData_c, negOnePow_neg,
      negOnePow_inv, inv_one, Units.val_one, mul_one, add_zero, zero_add]
    linear_combination (-(((C x.as)⁻¹ : ℚˣ) * ((C x.as)⁻¹ : ℚˣ) * negOnePow (Hom.elt f) *
      negOnePow (Hom.elt f) : ℚ)) * negOnePow_val_mul_self (Hom.elt f)
-- inhabitant: Pivotal homPivotal

/-- The dual object of `x` in `homPivotal C` is `x⁻¹`. -/
theorem homPivotal_dualObj_as (C : Q →* ℚˣ) (x : Obj Q ℤ ℚ) :
    ((homPivotal C).dualObj x).as = x.as⁻¹ :=
  rfl

/-- The cusp `C_x` of `homPivotal C` is `C x`. -/
theorem homPivotal_cuspC_elt (C : Q →* ℚˣ) (x : Obj Q ℤ ℚ) :
    Hom₂.elt ((homPivotal C).cuspC x).hom = C x.as :=
  rfl

/-- The cusp `D_x` of `homPivotal C` is `(C x)⁻¹`. -/
theorem homPivotal_cuspD_elt (C : Q →* ℚˣ) (x : Obj Q ℤ ℚ) :
    Hom₂.elt ((homPivotal C).cuspD x).hom = ((C x.as)⁻¹ : ℚˣ) :=
  rfl

/-- On the two signs, the pivotal structure of the inclusion of the signs into the rational
numbers has the cusp `-1` at the object `-1`: a cusp need not be an identity. -/
theorem homPivotal_cuspC_elt_neg_one :
    Hom₂.elt ((homPivotal (Units.map (Int.castRingHom ℚ : ℤ →* ℚ))).cuspC ⟨-1⟩).hom = -1 := by
  rw [homPivotal_cuspC_elt]
  simp

/-- Some pivotal structure on the two signs has a cusp `C` at the object `-1` which is not an
identity. -/
theorem exists_cuspC_elt_ne_one :
    ∃ (P : (monoidal (trivialData ℤˣ ℤ ℚ)).PlanarPivotal) (S : Pivotal P),
      Hom₂.elt (S.cuspC ⟨-1⟩).hom ≠ 1 :=
  ⟨_, homPivotal (Units.map (Int.castRingHom ℚ : ℤ →* ℚ)), by
    rw [homPivotal_cuspC_elt_neg_one]
    norm_num⟩

/-- A nonabelian group has a pivotal structure: the dual object of a product of two permutations
is the product of their duals in the opposite order. -/
theorem nonempty_pivotal_perm :
    Nonempty (Pivotal (trivialPlanar (Equiv.Perm (Fin 3)) negOnePow negOnePow_add)) :=
  ⟨homPivotal 1⟩

/-- With the folds `i_n = n` and `e_n = 0` on the integers, the left mate of a 1-morphism `a` at
`n` has the element `a - n` and the right mate `a + n`: the left mate uses the folds of the dual
objects. -/
theorem leftMate_rightMate_elt (n : Multiplicative ℤ) (a : ℤ) :
    Hom.elt (leftMate (monoidal (trivialData (Multiplicative ℤ) ℤ ℚ)) ActionDeloop.inv
        (fun x => coevHom (trivialData (Multiplicative ℤ) ℤ ℚ) x x.as.toAdd)
        (fun x => evHom (trivialData (Multiplicative ℤ) ℤ ℚ) x 0)
        (fun x => Obj.ext (inv_inv x.as))
        (hom (⟨n⟩ : Obj (Multiplicative ℤ) ℤ ℚ) a)) = a - n.toAdd ∧
      Hom.elt (rightMate (monoidal (trivialData (Multiplicative ℤ) ℤ ℚ)) ActionDeloop.inv
        (fun x => coevHom (trivialData (Multiplicative ℤ) ℤ ℚ) x x.as.toAdd)
        (fun x => evHom (trivialData (Multiplicative ℤ) ℤ ℚ) x 0)
        (hom (⟨n⟩ : Obj (Multiplicative ℤ) ℤ ℚ) a)) = a + n.toAdd := by
  constructor <;> simp <;> ring

end Example

section NonExample

/-- A monoidal planar pivotal 2-category with an object which has no inverse for the tensor
product has no pivotal structure: on the natural numbers under addition, the object `1` has no
dual object. -/
theorem isEmpty_pivotal_of_nat (P : (monoidal (trivialData (Multiplicative ℕ) ℤ ℚ)).PlanarPivotal) :
    IsEmpty (Pivotal P) := by
  refine ⟨fun S => ?_⟩
  have h : (1 : Multiplicative ℕ) =
      (S.dualObj ⟨Multiplicative.ofAdd 1⟩).as * Multiplicative.ofAdd 1 :=
    Hom.eq (S.coev ⟨Multiplicative.ofAdd 1⟩)
  have h' := congrArg Multiplicative.toAdd h
  simp at h'

/-- The unit `2 ^ a` of an integer `a`, as a non-zero rational number. -/
def twoPow (a : ℤ) : ℚˣ :=
  Units.mk0 (2 : ℚ) (by norm_num) ^ a

/-- The units `2 ^ a` are multiplicative. -/
theorem twoPow_add (a b : ℤ) : twoPow (a + b) = twoPow a * twoPow b :=
  zpow_add _ _ _

/-- The monoidal planar pivotal structure with the chosen units `2 ^ a` has no pivotal
structure: the fourth power of the unit `2` of the 1-morphism `1` is not `1`. -/
theorem isEmpty_pivotal_twoPow (Q : Type) [Group Q] :
    IsEmpty (Pivotal (trivialPlanar Q twoPow twoPow_add)) := by
  refine ⟨fun S => ?_⟩
  have h := adj_unit_elt_pow_four S (hom (⟨1⟩ : Obj Q ℤ ℚ) 1)
  rw [trivialPlanar_adj_unit_elt, hom_elt] at h
  norm_num [twoPow] at h

/-- With the chosen units `2 ^ a`, the folds `0` and identity cusps, the right-over twist of the
1-morphism `1` of the unit object is `1 / 4`: the unit of its adjoint and the counit of its left
mate give `1 / 2` each. -/
theorem twist_elt_twoPow
    (θ : leftMate (monoidal (trivialData ℤˣ ℤ ℚ)) ActionDeloop.inv
        (fun x => coevHom (trivialData ℤˣ ℤ ℚ) x 0) (fun x => evHom (trivialData ℤˣ ℤ ℚ) x 0)
        (fun x => Obj.ext (inv_inv x.as)) (hom (⟨1⟩ : Obj ℤˣ ℤ ℚ) 1) ⟶
      rightMate (monoidal (trivialData ℤˣ ℤ ℚ)) ActionDeloop.inv
        (fun x => coevHom (trivialData ℤˣ ℤ ℚ) x 0) (fun x => evHom (trivialData ℤˣ ℤ ℚ) x 0)
        (hom (⟨1⟩ : Obj ℤˣ ℤ ℚ) 1))
    (hθ : IsRightOverTwist (monoidal (trivialData ℤˣ ℤ ℚ)) ActionDeloop.inv
      (fun x => coevHom (trivialData ℤˣ ℤ ℚ) x 0) (fun x => evHom (trivialData ℤˣ ℤ ℚ) x 0)
      (fun x => Obj.ext (inv_inv x.as)) (trivialPlanar ℤˣ twoPow twoPow_add)
      (fun x => cuspCOfUnit (trivialData ℤˣ ℤ ℚ) (fun _ => 0) (fun _ => 0) (act_zero_add_zero _)
        x 1)
      (fun x => cuspDOfUnit (trivialData ℤˣ ℤ ℚ) (fun _ => 0) (fun _ => 0) (act_zero_add_zero _)
        x 1)
      (hom (⟨1⟩ : Obj ℤˣ ℤ ℚ) 1) θ) :
    Hom₂.elt θ = 1 / 4 := by
  rw [elt_eq_of_isRightOverTwist _ _ _ _ _ _ _ _ _ _ hθ]
  simp [twoPow]
  norm_num

/-- The units `2 ^ a` give the twist of `1` the value `1 / 4`, and no pivotal structure has
them as its chosen units. -/
theorem twist_elt_twoPow_and_isEmpty_pivotal :
    (∀
        (θ : leftMate (monoidal (trivialData ℤˣ ℤ ℚ)) ActionDeloop.inv
            (fun x => coevHom (trivialData ℤˣ ℤ ℚ) x 0) (fun x => evHom (trivialData ℤˣ ℤ ℚ) x 0)
            (fun x => Obj.ext (inv_inv x.as)) (hom (⟨1⟩ : Obj ℤˣ ℤ ℚ) 1) ⟶
          rightMate (monoidal (trivialData ℤˣ ℤ ℚ)) ActionDeloop.inv
            (fun x => coevHom (trivialData ℤˣ ℤ ℚ) x 0) (fun x => evHom (trivialData ℤˣ ℤ ℚ) x 0)
            (hom (⟨1⟩ : Obj ℤˣ ℤ ℚ) 1))
        (_hθ : IsRightOverTwist (monoidal (trivialData ℤˣ ℤ ℚ)) ActionDeloop.inv
          (fun x => coevHom (trivialData ℤˣ ℤ ℚ) x 0) (fun x => evHom (trivialData ℤˣ ℤ ℚ) x 0)
          (fun x => Obj.ext (inv_inv x.as)) (trivialPlanar ℤˣ twoPow twoPow_add)
          (fun x => cuspCOfUnit (trivialData ℤˣ ℤ ℚ) (fun _ => 0) (fun _ => 0) (act_zero_add_zero _)
            x 1)
          (fun x => cuspDOfUnit (trivialData ℤˣ ℤ ℚ) (fun _ => 0) (fun _ => 0) (act_zero_add_zero _)
            x 1)
          (hom (⟨1⟩ : Obj ℤˣ ℤ ℚ) 1) θ),
        Hom₂.elt θ = 1 / 4) ∧
      IsEmpty (Pivotal (trivialPlanar ℤˣ twoPow twoPow_add)) :=
  ⟨fun θ hθ => twist_elt_twoPow θ hθ, isEmpty_pivotal_twoPow ℤˣ⟩

end NonExample

section OddFolds

/-- The number `2 ^ n * (-1) ^ (n * (n - 1) / 2)`, as a non-zero rational number. -/
def oddCusp (x : Multiplicative ℤ) : ℚˣ :=
  twoPow x.toAdd * paritySign ((x.toAdd * (x.toAdd - 1) / 2 : ℤ) : ZMod 2)

/-- The numbers `oddCusp` turn a product into the product of the numbers and of the sign of the
product of the parities. -/
theorem oddCusp_mul (x y : Multiplicative ℤ) :
    oddCusp (x * y) = oddCusp y * oddCusp x * paritySign (parityFold x * parityFold y) := by
  obtain ⟨k, hk⟩ := Int.even_mul_pred_self x.toAdd
  obtain ⟨l, hl⟩ := Int.even_mul_pred_self y.toAdd
  have h : (x.toAdd + y.toAdd) * (x.toAdd + y.toAdd - 1) / 2 =
      k + l + x.toAdd * y.toAdd := by
    rw [show (x.toAdd + y.toAdd) * (x.toAdd + y.toAdd - 1) =
      2 * (k + l + x.toAdd * y.toAdd) by linear_combination hk + hl]
    omega
  rw [oddCusp, oddCusp, oddCusp, toAdd_mul, h, show x.toAdd * (x.toAdd - 1) / 2 = k by omega,
    show y.toAdd * (y.toAdd - 1) / 2 = l by omega, twoPow_add, Int.cast_add, Int.cast_add,
    Int.cast_mul, paritySign_add, paritySign_add, parityFold, parityFold]
  ac_rfl

/-- The number `oddCusp 1` is `1`. -/
theorem oddCusp_one : oddCusp 1 = 1 := by
  simp [oddCusp, twoPow, paritySign]

/-- The swallowtail identity for `oddCusp`: the two cusps and the interchanger of a fold with
itself multiply to `1`. -/
theorem oddCusp_inv_mul (x : Multiplicative ℤ) :
    (oddCusp x⁻¹ : ℚ) * oddCusp x * paritySign (parityFold x * parityFold x) = 1 := by
  have h := oddCusp_mul x x⁻¹
  rw [mul_inv_cancel, oddCusp_one, parityFold_inv] at h
  exact (congrArg Units.val h).symm

/-- The pivotal structure on `parityData` with the parity of `n` as both folds of the object
`n`, the cusp `C_n = oddCusp n` and `D_n = oddCusp (-n)`. -/
def oddPivotal : Pivotal (onePlanar parityData) where
  dualObj := ActionDeloop.inv
  coev x := coevHom parityData x (parityFold x.as)
  ev x := evHom parityData x (parityFold x.as)
  cuspC x := cuspCOfUnit parityData parityFold parityFold parityFold_add_self x (oddCusp x.as)
  cuspD x := cuspDOfUnit parityData parityFold parityFold parityFold_add_self x (oddCusp x.as⁻¹)
  swallowtail_ev x :=
    ⟨hom_ext (by simp), hom_ext (by simp [add_assoc]), hom_ext (by simp [add_assoc]),
      hom_ext (by simp),
      elt_injective (by simpa [mul_assoc, mul_comm, mul_left_comm] using oddCusp_inv_mul x.as)⟩
  swallowtail_coev x :=
    ⟨hom_ext (by simp), hom_ext (by simp), hom_ext (by simp), hom_ext (by simp),
      elt_injective (by simpa [mul_assoc, mul_comm, mul_left_comm] using oddCusp_inv_mul x.as)⟩
  dualObj_unit := Obj.ext (by simp)
  dualObj_tensorObj x y := Obj.ext (by simp)
  coev_unit := hom_ext (by simp)
  ev_unit := hom_ext (by simp)
  coev_tensorObj x y := hom_ext (by simp [add_comm])
  ev_tensorObj x y := hom_ext (by simp [add_comm])
  cuspC_unit := ⟨hom_ext (by simp), elt_injective (by simp [oddCusp_one])⟩
  cuspD_unit := ⟨hom_ext (by simp), elt_injective (by simp [oddCusp_one])⟩
  cuspC_tensorObj x y :=
    ⟨hom_ext (by simp; abel), hom_ext (by simp; abel), hom_ext (by simp),
      elt_injective (by simp [oddCusp_mul, mul_comm, mul_left_comm])⟩
  cuspD_tensorObj x y :=
    ⟨hom_ext (by simp), hom_ext (by simp; abel), hom_ext (by simp; abel),
      elt_injective (by simp [oddCusp_mul, mul_assoc, mul_comm])⟩
  dualObj_dualObj x := Obj.ext (by simp)
  dual_ev x := hom_ext (by simp)
  mate_cuspD x :=
    ⟨hom_ext (by simp), hom_ext (by simp), elt_injective (by simp)⟩
  twist_eq {x y} f := by
    obtain rfl : x = y := eq_of_hom f
    obtain ⟨θ, hθ⟩ := exists_isRightOverTwist parityData ActionDeloop.inv
      (fun x => coevHom parityData x (parityFold x.as))
      (fun x => evHom parityData x (parityFold x.as))
      (fun x => Obj.ext (by simp)) (onePlanar parityData)
      (fun x => cuspCOfUnit parityData parityFold parityFold parityFold_add_self x (oddCusp x.as))
      (fun x =>
        cuspDOfUnit parityData parityFold parityFold parityFold_add_self x (oddCusp x.as⁻¹))
      f (by simp [CharTwo.add_self_eq_zero]) (by simp)
    obtain ⟨θ', hθ'⟩ := exists_isRightOverTwist parityData ActionDeloop.inv
      (fun x => coevHom parityData x (parityFold x.as))
      (fun x => evHom parityData x (parityFold x.as))
      (fun x => Obj.ext (by simp)) (onePlanar parityData)
      (fun x => cuspCOfUnit parityData parityFold parityFold parityFold_add_self x (oddCusp x.as))
      (fun x =>
        cuspDOfUnit parityData parityFold parityFold parityFold_add_self x (oddCusp x.as⁻¹))
      ((onePlanar parityData).dual f) (by simp [CharTwo.add_self_eq_zero])
      (by simp)
    refine ⟨θ, θ', hom_ext (by simp [add_assoc]),
      hom_ext (by simp [add_assoc]), hθ, hθ', elt_injective ?_⟩
    rw [comp_elt, comp_elt, eqToHom_elt, eqToHom_elt, one_mul, mul_one, conjugateEquiv_elt,
      elt_eq_of_isRightOverTwist _ _ _ _ _ _ _ _ _ _ hθ,
      elt_eq_of_isRightOverTwist _ _ _ _ _ _ _ _ _ _ hθ']
    simp
-- inhabitant: Pivotal oddPivotal

/-- Some pivotal structure has a fold which is not an identity: on `parityData` the fold `i_1`
can be odd, the cusp `C_1` being `2`. -/
theorem exists_coev_elt_one_cuspC_elt_two :
    ∃ (P : (monoidal parityData).PlanarPivotal) (S : Pivotal P),
      Hom.elt (S.coev ⟨Multiplicative.ofAdd 1⟩) = 1 ∧
        Hom₂.elt (S.cuspC ⟨Multiplicative.ofAdd 1⟩).hom = 2 :=
  ⟨_, oddPivotal, by simp [oddPivotal, parityFold],
    by simp [oddPivotal, oddCusp, twoPow, paritySign]⟩

/-- In `oddPivotal` the cusp `D_1` is `C_{-1} = -1 / 2`, neither the cusp `C_1` nor its
inverse. -/
theorem oddPivotal_cuspD_elt :
    Hom₂.elt (oddPivotal.cuspD ⟨Multiplicative.ofAdd 1⟩).hom = -1 / 2 := by
  simp [oddPivotal, oddCusp, twoPow, paritySign]
  norm_num

/-- The right-over twist of a 1-morphism `a` at the object `1` in `oddPivotal` is
`(-1) ^ a / 4`: the cusps give `-1 / 4` and the two interchangers of the composite the sign
`(-1) ^ (a + 1)`. -/
theorem oddPivotal_twist_elt (a : ZMod 2)
    (θ : leftMate (monoidal parityData) oddPivotal.dualObj oddPivotal.coev oddPivotal.ev
        oddPivotal.dualObj_dualObj
        (hom (⟨Multiplicative.ofAdd 1⟩ : Obj (Multiplicative ℤ) (ZMod 2) ℚ) a) ⟶
      rightMate (monoidal parityData) oddPivotal.dualObj oddPivotal.coev oddPivotal.ev
        (hom (⟨Multiplicative.ofAdd 1⟩ : Obj (Multiplicative ℤ) (ZMod 2) ℚ) a))
    (hθ : IsRightOverTwist (monoidal parityData) oddPivotal.dualObj oddPivotal.coev oddPivotal.ev
      oddPivotal.dualObj_dualObj (onePlanar parityData) oddPivotal.cuspC oddPivotal.cuspD
      (hom (⟨Multiplicative.ofAdd 1⟩ : Obj (Multiplicative ℤ) (ZMod 2) ℚ) a) θ) :
    Hom₂.elt θ = paritySign a / 4 := by
  have hd : ∀ x, (oddPivotal.dualObj x).as = x.as⁻¹ := fun _ => rfl
  have hi : ∀ x, Hom.elt (oddPivotal.coev x) = parityFold x.as := fun _ => rfl
  have he : ∀ x, Hom.elt (oddPivotal.ev x) = parityFold x.as := fun _ => rfl
  have hC : ∀ x, Hom₂.elt (oddPivotal.cuspC x).inv = ((oddCusp x.as)⁻¹ : ℚˣ) := fun _ => rfl
  have hD : ∀ x, Hom₂.elt (oddPivotal.cuspD x).hom = oddCusp x.as⁻¹ := fun _ => rfl
  rw [elt_eq_of_isRightOverTwist _ _ _ _ _ _ _ _ _ _ hθ]
  simp only [hC, hD, hi, he, hd, leftMate_elt, onePlanar_adj_unit_elt, onePlanar_adj_counit_elt,
    onePlanar_dual_elt, hom_elt, parityData_act, parityData_twist, parityData_c, parityFold_inv]
  obtain rfl | rfl : a = 0 ∨ a = 1 := (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) a
  · simp [parityFold, oddCusp, twoPow, paritySign, CharTwo.add_self_eq_zero]
    norm_num
  · simp [parityFold, oddCusp, twoPow, paritySign, CharTwo.add_self_eq_zero]
    norm_num

/-- With the parity of `n` as both folds of the object `n` and the cusps `C = 2` and `D = 3`, the
right-over twist of the 1-morphism `a` at `n` is `3 / 2 * (-1) ^ (n + a)`: the cusp `D` enters as
it is, `C` inverted, the first interchanger gives the sign for odd `n` and the second for even
`n`. -/
theorem twist_elt_parity (n : Multiplicative ℤ) (a : ZMod 2)
    (θ : leftMate (monoidal parityData) ActionDeloop.inv
        (fun x => coevHom parityData x (parityFold x.as))
        (fun x => evHom parityData x (parityFold x.as)) (fun x => Obj.ext (inv_inv x.as))
        (hom (⟨n⟩ : Obj (Multiplicative ℤ) (ZMod 2) ℚ) a) ⟶
      rightMate (monoidal parityData) ActionDeloop.inv
        (fun x => coevHom parityData x (parityFold x.as))
        (fun x => evHom parityData x (parityFold x.as))
        (hom (⟨n⟩ : Obj (Multiplicative ℤ) (ZMod 2) ℚ) a))
    (hθ : IsRightOverTwist (monoidal parityData) ActionDeloop.inv
      (fun x => coevHom parityData x (parityFold x.as))
      (fun x => evHom parityData x (parityFold x.as)) (fun x => Obj.ext (inv_inv x.as))
      (onePlanar parityData)
      (fun x => cuspCOfUnit parityData parityFold parityFold parityFold_add_self x
        (Units.mk0 2 two_ne_zero))
      (fun x => cuspDOfUnit parityData parityFold parityFold parityFold_add_self x
        (Units.mk0 3 three_ne_zero))
      (hom (⟨n⟩ : Obj (Multiplicative ℤ) (ZMod 2) ℚ) a) θ) :
    Hom₂.elt θ = 3 / 2 * paritySign (parityFold n + a) := by
  rw [elt_eq_of_isRightOverTwist _ _ _ _ _ _ _ _ _ _ hθ]
  have key : ∀ t b : ZMod 2, ((paritySign ((t + b) * t))⁻¹ : ℚˣ) * paritySign (b * (b + t)) =
      paritySign (t + b) := by
    intro t b
    fin_cases t <;> fin_cases b <;> simp [paritySign] <;> rfl
  simp only [inv_as, leftMate_elt, coevHom_elt, evHom_elt, cuspCOfUnit_inv_elt,
    cuspDOfUnit_hom_elt, onePlanar_adj_unit_elt, onePlanar_adj_counit_elt, onePlanar_dual_elt,
    hom_elt, parityData_act, parityData_twist, parityData_c, parityFold_inv, mul_one]
  rw [mul_assoc, ← Units.val_mul, show parityFold n + (a + parityFold n) = a by
    rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero], ← key (parityFold n) a]
  simp [div_eq_mul_inv]

/-- With the parity of `n` as both folds of the object `n`, the right-over twist for the cusps
`C = 2` and `D = 3` is `3 / 2 * (-1) ^ (n + a)`, and these folds are those of a pivotal
structure. -/
theorem twist_elt_parity_and_exists_pivotal :
    (∀ (n : Multiplicative ℤ) (a : ZMod 2)
        (θ : leftMate (monoidal parityData) ActionDeloop.inv
            (fun x => coevHom parityData x (parityFold x.as))
            (fun x => evHom parityData x (parityFold x.as)) (fun x => Obj.ext (inv_inv x.as))
            (hom (⟨n⟩ : Obj (Multiplicative ℤ) (ZMod 2) ℚ) a) ⟶
          rightMate (monoidal parityData) ActionDeloop.inv
            (fun x => coevHom parityData x (parityFold x.as))
            (fun x => evHom parityData x (parityFold x.as))
            (hom (⟨n⟩ : Obj (Multiplicative ℤ) (ZMod 2) ℚ) a))
        (_hθ : IsRightOverTwist (monoidal parityData) ActionDeloop.inv
          (fun x => coevHom parityData x (parityFold x.as))
          (fun x => evHom parityData x (parityFold x.as)) (fun x => Obj.ext (inv_inv x.as))
          (onePlanar parityData)
          (fun x => cuspCOfUnit parityData parityFold parityFold parityFold_add_self x
            (Units.mk0 2 two_ne_zero))
          (fun x => cuspDOfUnit parityData parityFold parityFold parityFold_add_self x
            (Units.mk0 3 three_ne_zero))
          (hom (⟨n⟩ : Obj (Multiplicative ℤ) (ZMod 2) ℚ) a) θ),
        Hom₂.elt θ = 3 / 2 * paritySign (parityFold n + a)) ∧
      ∃ S : Pivotal (onePlanar parityData), ∀ x : Obj (Multiplicative ℤ) (ZMod 2) ℚ,
        Hom.elt (S.coev x) = parityFold x.as ∧ Hom.elt (S.ev x) = parityFold x.as :=
  ⟨fun n a θ hθ => twist_elt_parity n a θ hθ, oddPivotal, fun _ => ⟨rfl, rfl⟩⟩

end OddFolds

end CategoryTheory.Bicategory.SemistrictPivotalSanity
