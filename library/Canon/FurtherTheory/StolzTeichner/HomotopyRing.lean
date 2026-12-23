import Canon.FurtherTheory.StolzTeichner.HomotopyRing.Graded
import Mathlib.Algebra.Category.Ring.Basic

/-!
# The homotopy ring in degree zero

The homotopy group `π₀A = colim π_n(A_n)` of a commutative orthogonal ring spectrum `A` is a
commutative ring, the part of degree zero of the homotopy ring `⨁ k, π_kA`: the product of the
classes of loops `p : Iⁿ → A_n` and `q : Iᵐ → A_m` is the class of the loop `(s, t) ↦ p(s) q(t)` in
`A_{n+m}`.

## Main definitions

* `FurtherNotions.homotopyRing`: the functor `A ↦ π₀A` to commutative rings.
-/

open CategoryTheory DirectSum FurtherNotions

noncomputable section

namespace FurtherTheory

open HomotopyPiece StableConjugation

/-- The homotopy group `π₀A` of the spectrum underlying `A`, written additively. -/
def HomotopyRing (A : CommutativeRingSpectrum) : Type :=
  Additive ((underlyingSpectrum.obj A).homotopyGroup 0)

namespace HomotopyRing

variable {A B : CommutativeRingSpectrum}

instance : AddCommGroup (HomotopyRing A) :=
  inferInstanceAs (AddCommGroup (Additive _))

/-- The class in `π₀A` of a loop `Iᵈ → A_n`, where `d = n ≥ 2`. -/
def ofLoop {d n : ℕ} (h : d = n) (hn : 2 ≤ n) (p : GenLoop (Fin d) (A.obj.X n) (A.obj.base n)) :
    HomotopyRing A :=
  Additive.ofMul ((underlyingSpectrum.obj A).homotopyGroupOf 0 (n - 2) (cast (by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    subst h
    rw [Nat.add_sub_cancel_left]
    rfl) (⟦p⟧ : HomotopyGroup (Fin d) (A.obj.X n) (A.obj.base n))))

theorem ofLoop_eq (j : ℕ) (p : GenLoop (Fin (2 + j)) (A.obj.X (2 + j)) (A.obj.base (2 + j))) :
    ofLoop rfl (Nat.le_add_right 2 j) p =
      Additive.ofMul ((underlyingSpectrum.obj A).homotopyGroupOf 0 j ⟦p⟧) := by
  have key : ∀ (i : ℕ) (_ : i = j) (x : (underlyingSpectrum.obj A).Stage 0 2 i)
      (y : (underlyingSpectrum.obj A).Stage 0 2 j), HEq x y →
      (underlyingSpectrum.obj A).homotopyGroupOf 0 i x =
        (underlyingSpectrum.obj A).homotopyGroupOf 0 j y := by
    rintro i rfl x y h
    rw [eq_of_heq h]
  exact congrArg Additive.ofMul (key _ (Nat.add_sub_cancel_left 2 j) _ _ (cast_heq _ _))

theorem homotopyGroupEquiv_ofLoop {n : ℕ} (hn : 2 ≤ n)
    (p : GenLoop (Fin n) (A.obj.X n) (A.obj.base n)) :
    homotopyGroupEquiv A 0 (ofLoop rfl hn p) =
      loopClass (X := A.obj.toMatrixGroupSpectrum) hn p := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact (congrArg (homotopyGroupEquiv A 0) (ofLoop_eq j p)).trans (homotopyGroupEquiv_zero A j p)

variable (A) in
/-- The loops `Iⁿ → A_n`, with `n ≥ 2`. -/
abbrev Loop : Type :=
  Σ n : {n : ℕ // 2 ≤ n}, GenLoop (Fin n) (A.obj.X n) (A.obj.base n)

/-- The class in `π₀A` of a loop `Iⁿ → A_n`. -/
def mk (p : Loop A) : HomotopyRing A :=
  ofLoop rfl p.1.2 p.2

/-- The product `(s, t) ↦ p(s) q(t)` of two loops. -/
def Loop.mul (p q : Loop A) : Loop A :=
  ⟨⟨p.1 + q.1, p.1.2.trans (Nat.le_add_right _ _)⟩, A.obj.mulLoop p.2 q.2⟩

/-- The inclusion of `π₀A` into the ring `⨁ k, π_kA`. -/
def incl : HomotopyRing A →+ ⨁ k, HomotopyPiece A.obj k :=
  (of (HomotopyPiece A.obj) 0).comp (homotopyGroupEquiv A 0).toAddMonoidHom

theorem incl_injective : Function.Injective (incl (A := A)) :=
  (of_injective 0).comp (homotopyGroupEquiv A 0).injective

theorem incl_mk (p : Loop A) : incl (mk p) = of (HomotopyPiece A.obj) 0
    (HomotopyPiece.ofLoop (zero_add _).symm p.1.2 p.2) :=
  congrArg (of (HomotopyPiece A.obj) 0) (homotopyGroupEquiv_ofLoop p.1.2 p.2)

theorem mk_surjective : Function.Surjective (mk (A := A)) := fun x => by
  obtain ⟨n, hn, p, h⟩ := exists_loopClass (X := A.obj.toMatrixGroupSpectrum)
    (homotopyGroupEquiv A 0 x)
  exact ⟨⟨⟨n, hn⟩, p⟩, (homotopyGroupEquiv A 0).injective
    ((homotopyGroupEquiv_ofLoop hn p).trans h)⟩

/-- The product of two classes is the class of the product of representing loops. -/
instance : Mul (HomotopyRing A) where
  mul x y := mk ((Function.surjInv mk_surjective x).mul (Function.surjInv mk_surjective y))

/-- The unit is the class of the unit map `S² → A₂`. -/
instance : One (HomotopyRing A) where
  one := mk ⟨⟨2, le_rfl⟩, stabilize A.obj.toMatrixGroupSpectrum
    (stabilize A.obj.toMatrixGroupSpectrum (unitLoop A.obj))⟩

theorem incl_one : incl (1 : HomotopyRing A) = 1 :=
  incl_mk _

theorem incl_mk_mul (p q : Loop A) : incl (mk (p.mul q)) = incl (mk p) * incl (mk q) := by
  rw [incl_mk, incl_mk, incl_mk]
  refine Eq.symm ((of_mul_of (A := HomotopyPiece A.obj) _ _).trans (of_eq_of_gradedMonoid_eq ?_))
  refine (congrArg (GradedMonoid.mk _) (pairing_ofLoop _ _ _ _ p.2 q.2)).trans ?_
  rw [mul_zero, Int.negOnePow_zero, one_smul]
  exact mk_ofLoop (zero_add 0) _ _ _

theorem incl_mul (x y : HomotopyRing A) : incl (x * y) = incl x * incl y :=
  (incl_mk_mul _ _).trans (congrArg₂ (fun x y => incl x * incl y)
    (Function.surjInv_eq mk_surjective x) (Function.surjInv_eq mk_surjective y))

/-- The product does not depend on the representing loops. -/
theorem mk_mul (p q : Loop A) : mk p * mk q = mk (p.mul q) :=
  incl_injective ((incl_mul _ _).trans (incl_mk_mul p q).symm)

/-- The ring `π₀A` is commutative. -/
instance : CommRing (HomotopyRing A) where
  __ := (inferInstance : AddCommGroup (HomotopyRing A))
  mul_comm x y := incl_injective (by
    rw [incl_mul, incl_mul]
    refine (of_mul_of (A := HomotopyPiece A.obj) _ _).trans (Eq.trans ?_
      (of_mul_of (A := HomotopyPiece A.obj) _ _).symm)
    refine (of_eq_of_gradedMonoid_eq (mul_comm' A.property _ _)).trans ?_
    rw [zero_mul, Int.negOnePow_zero, one_smul]
    rfl)
  mul_assoc x y z := incl_injective (by simp only [incl_mul, mul_assoc])
  one_mul x := incl_injective (by rw [incl_mul, incl_one, one_mul])
  mul_one x := incl_injective (by rw [incl_mul, incl_one, mul_one])
  left_distrib x y z := incl_injective (by simp only [incl_mul, map_add, mul_add])
  right_distrib x y z := incl_injective (by simp only [incl_mul, map_add, add_mul])
  zero_mul x := incl_injective (by rw [incl_mul, map_zero, zero_mul])
  mul_zero x := incl_injective (by rw [incl_mul, map_zero, mul_zero])

/-- The image of a loop under a map of ring spectra. -/
def Loop.map (φ : A ⟶ B) (p : Loop A) : Loop B :=
  ⟨p.1, (underlyingSpectrum.map φ).mapLoop p.1 p.2⟩

/-- The homomorphism `π₀A → π₀B` of groups induced by a map of ring spectra. -/
def mapHom (φ : A ⟶ B) : HomotopyRing A →+ HomotopyRing B :=
  ((underlyingSpectrum.map φ).homotopyGroupMap 0).toAdditive

theorem mapHom_mk (φ : A ⟶ B) (p : Loop A) : mapHom φ (mk p) = mk (p.map φ) := by
  obtain ⟨⟨n, hn⟩, p⟩ := p
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact (congrArg (mapHom φ) (ofLoop_eq j p)).trans (ofLoop_eq j _).symm

/-- The ring homomorphism `π₀A → π₀B` induced by a map of ring spectra. -/
def map (φ : A ⟶ B) : HomotopyRing A →+* HomotopyRing B where
  __ := mapHom φ
  map_one' := by
    refine (mapHom_mk φ _).trans (congrArg (fun p => mk ⟨⟨2, le_rfl⟩, p⟩) ?_)
    refine (mapLoop_stabilize φ.hom.toHom _).trans (congrArg (stabilize _)
      ((mapLoop_stabilize φ.hom.toHom _).trans (congrArg (stabilize _) ?_)))
    exact GenLoop.ext _ _ fun _ => φ.hom.f_ι
  map_mul' x y := by
    obtain ⟨p, rfl⟩ := mk_surjective x
    obtain ⟨q, rfl⟩ := mk_surjective y
    refine (congrArg (mapHom φ) (mk_mul p q)).trans ((mapHom_mk φ _).trans ?_)
    refine Eq.trans ?_ (congrArg₂ (· * ·) (mapHom_mk φ p) (mapHom_mk φ q)).symm
    refine Eq.trans ?_ (mk_mul _ _).symm
    exact congrArg (fun r => mk ⟨_, r⟩) (GenLoop.ext _ _ fun _ => φ.hom.f_μ _ _ _ rfl _ _)

end HomotopyRing

end FurtherTheory

open FurtherTheory

/-- The functor that sends a commutative ring spectrum `A` to the commutative ring `π₀A`, the part
of degree zero of the graded ring of its homotopy groups.

See more: lurie-ha p.1200, lurie-elliptic-survey p.12, lurie-elliptic-survey p.13
Convention: this is the ring `π₀A` alone, the graded ring in all degrees being `FurtherTheory.homotopyRing`; `E_∞`-rings are commutative orthogonal ring spectra. -/
def FurtherNotions.homotopyRing : CommutativeRingSpectrum ⥤ CommRingCat.{0} where
  obj A := CommRingCat.of (HomotopyRing A)
  map φ := CommRingCat.ofHom (HomotopyRing.map φ)
  map_id A := by
    ext x
    exact homotopyGroupMap_id 0 _
  map_comp φ ψ := by
    ext x
    exact (homotopyGroupMap_comp (underlyingSpectrum.map φ) (underlyingSpectrum.map ψ) 0 _).symm
