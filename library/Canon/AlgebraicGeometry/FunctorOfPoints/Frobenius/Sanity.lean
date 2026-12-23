import Canon.AlgebraicGeometry.FunctorOfPoints.Frobenius
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.CategoryTheory.Limits.Types.Filtered

noncomputable section

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.FunctorOfPoints

section General

variable {R : Type u} [CommRing R] (p : ℕ) [Fact p.Prime] (hp : (p : R) = 0)

/-- The additive group `𝔾_a : A ↦ (A, +)` as a functor to abelian groups. -/
def Ga : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u} where
  obj A := AddCommGrpCat.of A
  map f := AddCommGrpCat.ofHom f.hom.toRingHom.toAddMonoidHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Every element of `X^{(p^∞)}(A)` comes from some `X^{(p^m)}(A)`. -/
theorem exists_ι_app_eq (X : CommAlgCat.{u} R ⥤ Type u) (A : CommAlgCat.{u} R)
    (y : (frobeniusColimit p hp X).obj A) :
    ∃ (m : ℕ) (x : ((frobeniusLadder p hp X).obj m).obj A),
      (colimit.ι (frobeniusLadder p hp X) m).app A x = y := by
  obtain ⟨m, x, hx⟩ := Types.jointly_surjective'
    ((colimitObjIsoColimitCompEvaluation (frobeniusLadder p hp X) A).hom y)
  refine ⟨m, x,
    (colimitObjIsoColimitCompEvaluation (frobeniusLadder p hp X) A).toEquiv.injective ?_⟩
  rw [Iso.toEquiv_fun, ← hx]
  exact (types_comp_apply _ _ x).symm.trans (ConcreteCategory.congr_hom
    (colimitObjIsoColimitCompEvaluation_ι_app_hom (frobeniusLadder p hp X) m A) x)

/-- An element of `A` as an element of `𝔸¹^{(p^m)}(A) = A^{1/p^m}` (the same set). -/
abbrev toStage (m : ℕ) (A : CommAlgCat.{u} R) (a : A) :
    ((frobeniusLadder p hp (forget (CommAlgCat.{u} R))).obj m).obj A := a

/-- Every element of `𝔸¹^{(p^∞)}(A)` is some `a ∈ A` at some stage `m`. -/
theorem exists_ι_app_toStage_eq (A : CommAlgCat.{u} R)
    (y : (frobeniusColimit p hp (forget (CommAlgCat.{u} R))).obj A) :
    ∃ (m : ℕ) (a : A),
      (colimit.ι (frobeniusLadder p hp (forget (CommAlgCat.{u} R))) m).app A
        (toStage p hp m A a) = y := by
  obtain ⟨m, x, hx⟩ := exists_ι_app_eq p hp _ A y
  exact ⟨m, x, hx⟩

/-- On the affine line, the ladder map `𝔸¹^{(p^m)} → 𝔸¹^{(p^(m+d))}` is `a ↦ a ^ p ^ d`. -/
theorem ladder_map_app (A : CommAlgCat.{u} R) (m d : ℕ) (a : A) :
    ((frobeniusLadder p hp (forget (CommAlgCat.{u} R))).map
      (homOfLE (Nat.le_add_right m d))).app A (toStage p hp m A a) =
        toStage p hp (m + d) A (a ^ p ^ d) := by
  induction d with
  | zero =>
    rw [show homOfLE (Nat.le_add_right m 0) = 𝟙 m from Subsingleton.elim _ _,
      CategoryTheory.Functor.map_id]
    change a = a ^ p ^ 0
    rw [pow_zero, pow_one]
  | succ d ih =>
    rw [show homOfLE (Nat.le_add_right m (d + 1)) =
      homOfLE (Nat.le_add_right m d) ≫ homOfLE (Nat.le_add_right (m + d) 1) from
        Subsingleton.elim _ _, Functor.map_comp, NatTrans.comp_app, types_comp_apply, ih]
    rw [show (frobeniusLadder p hp (forget (CommAlgCat.{u} R))).map
        (homOfLE (Nat.le_add_right (m + d) 1)) =
          Functor.whiskerRight (CommAlgCat.frobeniusTwistSucc p hp (m + d)) _ from
      Functor.ofSequence_map_homOfLE_succ (X := fun n => frobeniusPullback p hp n _) _ (m + d)]
    change (a ^ p ^ d) ^ p ^ 1 = a ^ p ^ (d + 1)
    rw [← pow_mul, ← pow_add]

/-- In `𝔸¹^{(p^∞)}(A)`, `a` at stage `m` equals `a ^ p ^ d` at stage `m + d`. -/
theorem ι_app_eq_ι_app_pow (A : CommAlgCat.{u} R) (m d : ℕ) (a : A) :
    (colimit.ι (frobeniusLadder p hp (forget (CommAlgCat.{u} R))) m).app A
      (toStage p hp m A a) =
    (colimit.ι (frobeniusLadder p hp (forget (CommAlgCat.{u} R))) (m + d)).app A
      (toStage p hp (m + d) A (a ^ p ^ d)) := by
  rw [← colimit.w (frobeniusLadder p hp (forget (CommAlgCat.{u} R)))
    (homOfLE (Nat.le_add_right m d)), NatTrans.comp_app, types_comp_apply, ladder_map_app]

/-- Two elements of `𝔸¹(A)` at the same stage agree in `𝔸¹^{(p^∞)}(A)` only if some
`p ^ d`-th powers agree. -/
theorem exists_pow_eq_of_ι_app_eq (A : CommAlgCat.{u} R) (m : ℕ) (a b : A)
    (h : (colimit.ι (frobeniusLadder p hp (forget (CommAlgCat.{u} R))) m).app A
        (toStage p hp m A a) =
      (colimit.ι (frobeniusLadder p hp (forget (CommAlgCat.{u} R))) m).app A
        (toStage p hp m A b)) :
    ∃ d : ℕ, a ^ p ^ d = b ^ p ^ d := by
  set F := frobeniusLadder p hp (forget (CommAlgCat.{u} R))
  have e : ∀ x : (F.obj m).obj A, (colimitObjIsoColimitCompEvaluation F A).hom
      ((colimit.ι F m).app A x) = colimit.ι (F ⋙ (evaluation _ _).obj A) m x := fun x =>
    (types_comp_apply _ _ x).symm.trans (ConcreteCategory.congr_hom
      (colimitObjIsoColimitCompEvaluation_ι_app_hom F m A) x)
  have h' := (e _).symm.trans
    ((congrArg (fun y => (colimitObjIsoColimitCompEvaluation F A).hom y) h).trans (e _))
  obtain ⟨k, f, g, hfg⟩ := (Types.FilteredColimit.colimit_eq_iff _).1 h'
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (leOfHom f)
  obtain rfl : f = homOfLE (Nat.le_add_right m d) := Subsingleton.elim _ _
  obtain rfl : g = homOfLE (Nat.le_add_right m d) := Subsingleton.elim _ _
  change (F.map _).app A (toStage p hp m A a) = (F.map _).app A (toStage p hp m A b) at hfg
  rw [ladder_map_app, ladder_map_app] at hfg
  exact ⟨d, hfg⟩

/-- For `n = 0` the Frobenius twist does not change the `R`-algebra structure:
`algebraMap R A^{1/p^0} = algebraMap R A`. -/
theorem _root_.CommAlgCat.algebraMap_frobeniusTwist_zero (A : CommAlgCat.{u} R) (r : R) :
    (algebraMap R ((CommAlgCat.frobeniusTwist p hp 0).obj A) r : A) = algebraMap R A r := by
  change algebraMap R A (r ^ p ^ 0) = _
  rw [pow_zero, pow_one]

/-- The helper `iterateFrobeniusOfCastEqZero` is Mathlib's `iterateFrobenius` when `A` has
exponential characteristic `p`. -/
theorem iterateFrobeniusOfCastEqZero_eq_iterateFrobenius (A : Type u) [CommRing A] [ExpChar A p]
    (hA : (p : A) = 0) (n : ℕ) :
    iterateFrobeniusOfCastEqZero A p hA n = iterateFrobenius A p n := by
  ext x
  rfl

/-- The relative Frobenius of the affine line `𝔸¹ = forget` is `a ↦ a ^ p ^ n`. -/
theorem relativeFrobenius_forget_app (n : ℕ) (A : CommAlgCat.{u} R) (a : A) :
    ((relativeFrobenius p hp n (forget (CommAlgCat.{u} R))).app A a : A) = a ^ p ^ n :=
  rfl

/-- In `𝔸¹^{(p^∞)}(A)` an element `a` at stage `0` is identified with `a ^ p` at stage `1`: the
transition maps are the Frobenius, not the identity. -/
theorem frobeniusColimit_forget_ι_zero (A : CommAlgCat.{u} R) (a : A) :
    (colimit.ι (frobeniusLadder p hp (forget (CommAlgCat.{u} R))) 0).app A
      (toStage p hp 0 A a) =
    (colimit.ι (frobeniusLadder p hp (forget (CommAlgCat.{u} R))) 1).app A
      (toStage p hp 1 A (a ^ p)) := by
  rw [ι_app_eq_ι_app_pow p hp A 0 1 a, pow_one]

/-- Degenerate case: the Frobenius colimit of the empty functor is empty at every `A`. -/
theorem isEmpty_frobeniusColimit_const_pEmpty (A : CommAlgCat.{u} R) :
    IsEmpty ((frobeniusColimit p hp ((Functor.const (CommAlgCat.{u} R)).obj PEmpty.{u + 1})).obj
      A) := by
  refine ⟨fun y => ?_⟩
  obtain ⟨m, x, -⟩ := Types.jointly_surjective'
    ((colimitObjIsoColimitCompEvaluation (frobeniusLadder p hp _) A).hom y)
  exact x.elim

/-- The Frobenius colimit of the affine line is nil-invariant: `𝔸¹^{(p^∞)}(A) → 𝔸¹^{(p^∞)}(A_red)`
is a bijection for every `R`-algebra `A`. -/
theorem frobeniusColimit_forget_bijective_toReduced (A : CommAlgCat.{u} R) :
    Function.Bijective
      ((frobeniusColimit p hp (forget (CommAlgCat.{u} R))).map A.toReduced) := by
  set F := frobeniusLadder p hp (forget (CommAlgCat.{u} R))
  have hA : (p : A) = 0 := by rw [← map_natCast (algebraMap R A), hp, map_zero]
  have hnat : ∀ (m : ℕ) (a : A),
      (frobeniusColimit p hp (forget (CommAlgCat.{u} R))).map A.toReduced
        ((colimit.ι F m).app A (toStage p hp m A a)) =
      (colimit.ι F m).app _ (toStage p hp m _ (Ideal.Quotient.mk (nilradical A) a)) :=
    fun m a => (NatTrans.naturality_apply (colimit.ι F m) A.toReduced (toStage p hp m A a)).symm
  constructor
  · intro u v huv
    obtain ⟨m, a, rfl⟩ := exists_ι_app_toStage_eq p hp A u
    obtain ⟨k, b, rfl⟩ := exists_ι_app_toStage_eq p hp A v
    rw [ι_app_eq_ι_app_pow p hp A m k a, ι_app_eq_ι_app_pow p hp A k m b, Nat.add_comm k m]
      at huv ⊢
    rw [hnat, hnat] at huv
    obtain ⟨d, hd⟩ := exists_pow_eq_of_ι_app_eq p hp _ (m + k) _ _ huv
    have hd' : Ideal.Quotient.mk (nilradical A) ((a ^ p ^ k) ^ p ^ d) =
        Ideal.Quotient.mk (nilradical A) ((b ^ p ^ m) ^ p ^ d) := by
      rw [map_pow, map_pow]
      exact hd
    obtain ⟨N, hN⟩ := mem_nilradical.1 (Ideal.Quotient.eq.1 hd')
    have hz : ((a ^ p ^ k) ^ p ^ d - (b ^ p ^ m) ^ p ^ d) ^ p ^ N = 0 :=
      pow_eq_zero_of_le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le hN
    have hxy : ((a ^ p ^ k) ^ p ^ d) ^ p ^ N = ((b ^ p ^ m) ^ p ^ d) ^ p ^ N :=
      sub_eq_zero.1 ((map_sub (iterateFrobeniusOfCastEqZero A p hA N) _ _).symm.trans hz)
    have key : (a ^ p ^ k) ^ p ^ (d + N) = (b ^ p ^ m) ^ p ^ (d + N) := by
      rw [pow_add, pow_mul, pow_mul]
      exact hxy
    rw [ι_app_eq_ι_app_pow p hp A (m + k) (d + N), ι_app_eq_ι_app_pow p hp A (m + k) (d + N), key]
  · intro v
    obtain ⟨m, w, rfl⟩ := exists_ι_app_toStage_eq p hp _ v
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := nilradical A) w
    exact ⟨_, hnat m a⟩

/-- The Frobenius kernel of the additive group: `𝔾_a[F^n](A) = {a ∈ A | a ^ p ^ n = 0}`. -/
theorem exists_frobeniusKernel_Ga_iff (n : ℕ) (A : CommAlgCat.{u} R) (a : A) :
    (∃ x : (frobeniusKernel p hp n Ga).obj A, (Subtype.val x : A) = a) ↔ a ^ p ^ n = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact AddMonoidHom.mem_ker.1 (Subtype.property x)
  · intro h
    exact ⟨(⟨a, AddMonoidHom.mem_ker.2 h⟩ : ((relativeFrobenius p hp n Ga).app A).hom.ker), rfl⟩

/-- `G[F^0] = 0` for every functor `G` to abelian groups: `ϕ^0_{G/R} = G(x ↦ x ^ 1)` is
injective. -/
theorem frobeniusKernel_zero_val_eq_zero (G : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u})
    (A : CommAlgCat.{u} R) (x : (frobeniusKernel p hp 0 G).obj A) :
    (Subtype.val x : G.obj A) = 0 := by
  let inv : (CommAlgCat.frobeniusTwist p hp 0).obj A ⟶ A :=
    CommAlgCat.ofHom (X := (CommAlgCat.frobeniusTwist p hp 0).obj A) (Y := A)
      { RingHom.id A with
        commutes' r := by
          change algebraMap R A (r ^ p ^ 0) = algebraMap R A r
          rw [pow_zero, pow_one] }
  have hcomp : (CommAlgCat.frobeniusTwistι p hp 0).app A ≫ inv = 𝟙 A := by
    ext a
    change a ^ p ^ 0 = a
    rw [pow_zero, pow_one]
  have h0 : ((relativeFrobenius p hp 0 G).app A).hom (Subtype.val x) = 0 :=
    AddMonoidHom.mem_ker.1 (Subtype.property x)
  have h1 : (G.map inv).hom
      ((G.map ((CommAlgCat.frobeniusTwistι p hp 0).app A)).hom (Subtype.val x)) =
        Subtype.val x :=
    ConcreteCategory.congr_hom
      ((G.map_comp _ _).symm.trans ((congrArg G.map hcomp).trans (G.map_id A))) (Subtype.val x)
  exact h1.symm.trans ((congrArg (G.map inv).hom h0).trans (map_zero _))

/-- The inclusion of the Frobenius kernel is killed by the relative Frobenius:
`G[F^n] ⟶ G ⟶ G^{(p^n)}` is zero. -/
theorem frobeniusKernel.ι_comp_relativeFrobenius (n : ℕ)
    (G : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u}) :
    frobeniusKernel.ι p hp n G ≫ relativeFrobenius p hp n G = 0 := by
  ext A x
  exact x.2

end General

section Concrete

variable (p : ℕ) [Fact p.Prime]

/-- `p = 0` in `𝔽_p[t]`. -/
theorem natCast_polynomial_zmod : (p : Polynomial (ZMod p)) = 0 :=
  CharP.cast_eq_zero _ p

/-- Over `R = 𝔽_p[t]`, in the twist `R^{1/p}` of `R` over itself, `t • 1 = t ^ p`. -/
theorem _root_.CommAlgCat.algebraMap_frobeniusTwist_one_X :
    (algebraMap (Polynomial (ZMod p)) ((CommAlgCat.frobeniusTwist p (natCast_polynomial_zmod p)
      1).obj (CommAlgCat.of _ (Polynomial (ZMod p)))) Polynomial.X : Polynomial (ZMod p)) =
      Polynomial.X ^ p := by
  change (Polynomial.X : Polynomial (ZMod p)) ^ p ^ 1 = _
  rw [pow_one]

/-- Non-instance: the Frobenius twist is not the identity: in `R^{1/p}` for `R = 𝔽_p[t]`,
`t • 1 ≠ t`. -/
theorem _root_.CommAlgCat.algebraMap_frobeniusTwist_one_X_ne :
    (algebraMap (Polynomial (ZMod p)) ((CommAlgCat.frobeniusTwist p (natCast_polynomial_zmod p)
      1).obj (CommAlgCat.of _ (Polynomial (ZMod p)))) Polynomial.X : Polynomial (ZMod p)) ≠
      Polynomial.X := by
  rw [CommAlgCat.algebraMap_frobeniusTwist_one_X]
  intro h
  have := congrArg Polynomial.natDegree h
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at this
  exact (Fact.out : p.Prime).ne_one this

/-- Non-instance: the relative Frobenius `ϕ¹` of the affine line is not surjective on
`𝔸¹(𝔽_p[t])`: `t` is not a `p`-th power. -/
theorem not_surjective_relativeFrobenius_forget :
    ¬ Function.Surjective ((relativeFrobenius p (natCast_polynomial_zmod p) 1
      (forget (CommAlgCat.{0} (Polynomial (ZMod p))))).app
        (CommAlgCat.of _ (Polynomial (ZMod p)))) := by
  intro hs
  obtain ⟨q, hq⟩ := hs (Polynomial.X : Polynomial (ZMod p))
  have h : (q : Polynomial (ZMod p)) ^ (_ : ℕ) = Polynomial.X := hq
  have := congrArg Polynomial.natDegree h
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X] at this
  have h1 := Nat.eq_one_of_mul_eq_one_right this
  simp only [pow_one, (Fact.out : p.Prime).ne_one] at h1

end Concrete

end AlgebraicGeometry.FunctorOfPoints
