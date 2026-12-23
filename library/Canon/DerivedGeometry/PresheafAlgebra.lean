import Canon.Lemmas.DerivedGeometry.AnimatedDG.AlgebraPresheaves
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Data.Fin.VecNotation

/-!
# The algebra of a product-preserving presheaf of sets on polynomial algebras

A product-preserving presheaf of sets on polynomial algebras is the presheaf of points of some
commutative algebra (`AlgebraPresheaf.exists_points_iso`). Here that algebra is given on the value
at one variable, so that it is a functor of the presheaf: every polynomial acts as an operation.

## Main definitions

* `DerivedGeometry.AlgebraPresheaf.toAlgebra k`: the functor to commutative `k`-algebras.
-/

universe u

open CategoryTheory MvPolynomial Opposite

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace AlgebraPresheaf

/-- The map from the polynomial algebra in one variable that sends the variable to `p`. -/
noncomputable def element {n : ℕ} (p : MvPolynomial (Fin n) k) :
    (⟨1⟩ : PolynomialAlgebraCat k) ⟶ ⟨n⟩ :=
  (aeval fun _ => p : MvPolynomial (Fin 1) k →ₐ[k] MvPolynomial (Fin n) k)

/-- The map of polynomial rings underlying a morphism of polynomial algebras. -/
def ringMap {R S : PolynomialAlgebraCat k} (f : R ⟶ S) : R.Ring →ₐ[k] S.Ring := f

theorem element_comp {n m : ℕ} (p : MvPolynomial (Fin n) k)
    (f : (⟨n⟩ : PolynomialAlgebraCat k) ⟶ ⟨m⟩) :
    element p ≫ f = element (ringMap f p) :=
  show (ringMap f).comp (ringMap (element p)) = ringMap (element (ringMap f p)) from
    MvPolynomial.algHom_ext fun i =>
      ((AlgHom.comp_apply _ _ _).trans (congrArg (ringMap f) (aeval_X (fun _ => p) i))).trans
        (aeval_X (fun _ => ringMap f p) i).symm

variable (F : (IsProductPreserving k).FullSubcategory)

/-- The underlying set of the algebra of a product-preserving presheaf: its value at one
variable. -/
def Carrier : Type u := F.obj.obj (op ⟨1⟩)

/-- The coordinates of a value at `n` variables: its restrictions along the variables. -/
noncomputable def coords (n : ℕ) (x : F.obj.obj (op ⟨n⟩)) (i : Fin n) : Carrier F :=
  F.obj.map (element (X i)).op x

theorem coords_bijective (n : ℕ) : Function.Bijective (coords F n) :=
  F.property.bijective_pick n

/-- The value at `n` variables with prescribed coordinates. -/
noncomputable def combine {n : ℕ} (a : Fin n → (Carrier F)) : F.obj.obj (op ⟨n⟩) :=
  (Equiv.ofBijective _ ((coords_bijective F) n)).symm a

theorem coords_combine {n : ℕ} (a : Fin n → (Carrier F)) : (coords F) n ((combine F) a) = a :=
  (Equiv.ofBijective _ ((coords_bijective F) n)).apply_symm_apply a

/-- The operation of a polynomial on the value at one variable. -/
noncomputable def eval {n : ℕ} (p : MvPolynomial (Fin n) k) (a : Fin n → (Carrier F)) : Carrier F :=
  F.obj.map (element p).op ((combine F) a)

theorem eval_X {n : ℕ} (a : Fin n → (Carrier F)) (i : Fin n) : (eval F) (X i) a = a i :=
  congrFun ((coords_combine F) a) i

theorem eval_aeval {n m : ℕ} (q : Fin n → MvPolynomial (Fin m) k) (p : MvPolynomial (Fin n) k)
    (a : Fin m → (Carrier F)) : (eval F) (aeval q p) a = (eval F) p fun i => (eval F) (q i) a := by
  let f : (⟨n⟩ : PolynomialAlgebraCat k) ⟶ ⟨m⟩ :=
    (aeval q : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin m) k)
  have h : F.obj.map f.op ((combine F) a) = (combine F) fun i => (eval F) (q i) a := by
    refine ((coords_bijective F) n).1 ((funext fun i => ?_).trans ((coords_combine F) _).symm)
    refine (Functor.map_comp_apply F.obj _ _ _).symm.trans ?_
    rw [← op_comp, element_comp]
    exact congrArg (fun p : MvPolynomial (Fin m) k => F.obj.map (element p).op ((combine F) a))
      (aeval_X q i)
  change F.obj.map (element ((aeval q) p)).op _ = F.obj.map (element p).op _
  rw [← h, ← Functor.map_comp_apply, ← op_comp, element_comp p f]
  rfl

theorem eval_two {m : ℕ} (p : MvPolynomial (Fin 2) k) (q q' : MvPolynomial (Fin m) k)
    (a : Fin m → (Carrier F)) :
    (eval F) p ![(eval F) q a, (eval F) q' a] = (eval F) (aeval ![q, q'] p) a := by
  rw [eval_aeval]
  exact congrArg _ (funext fun i => by fin_cases i <;> rfl)

noncomputable instance : Add (Carrier F) := ⟨fun a b => (eval F) (X 0 + X 1) ![a, b]⟩
noncomputable instance : Mul (Carrier F) := ⟨fun a b => (eval F) (X 0 * X 1) ![a, b]⟩
noncomputable instance : Neg (Carrier F) := ⟨fun a => (eval F) (-X 0) ![a]⟩
noncomputable instance : Zero (Carrier F) := ⟨(eval F) 0 ![]⟩
noncomputable instance : One (Carrier F) := ⟨(eval F) 1 ![]⟩

theorem eval_add {m : ℕ} (a : Fin m → (Carrier F)) (p q : MvPolynomial (Fin m) k) :
    (eval F) (p + q) a = (eval F) p a + (eval F) q a := by
  change _ = (eval F) (X 0 + X 1) ![_, _]
  rw [eval_two]
  simp

theorem eval_mul {m : ℕ} (a : Fin m → (Carrier F)) (p q : MvPolynomial (Fin m) k) :
    (eval F) (p * q) a = (eval F) p a * (eval F) q a := by
  change _ = (eval F) (X 0 * X 1) ![_, _]
  rw [eval_two]
  simp

theorem eval_neg {m : ℕ} (a : Fin m → (Carrier F)) (p : MvPolynomial (Fin m) k) :
    (eval F) (-p) a = -(eval F) p a := by
  change _ = (eval F) (-X 0) ![_]
  have h : (![(eval F) p a] : Fin 1 → (Carrier F)) = fun i => (eval F) (![p] i) a :=
    funext fun i => by fin_cases i; rfl
  rw [h, ← eval_aeval]
  simp

theorem eval_C {m : ℕ} (a : Fin m → (Carrier F)) (c : k) :
    (eval F) (C c) a = (eval F) (C c) ![] := by
  have h := (eval_aeval F) (![] : Fin 0 → MvPolynomial (Fin m) k) (C c) a
  rw [aeval_C, MvPolynomial.algebraMap_eq] at h
  rw [h]
  exact congrArg _ (funext fun i => i.elim0)

theorem eval_zero {m : ℕ} (a : Fin m → (Carrier F)) : (eval F) 0 a = 0 := by
  have h := (eval_C F) a 0
  simp only [map_zero] at h
  exact h

theorem eval_one {m : ℕ} (a : Fin m → (Carrier F)) : (eval F) 1 a = 1 := by
  have h := (eval_C F) a 1
  simp only [map_one] at h
  exact h

noncomputable instance : CommRing (Carrier F) :=
  CommRing.ofMinimalAxioms
    (fun a b c => by
      suffices ∀ v : Fin 3 → (Carrier F), v 0 + v 1 + v 2 = v 0 + (v 1 + v 2) from this ![a, b, c]
      intro v
      rw [← (eval_X F) v 0, ← (eval_X F) v 1, ← (eval_X F) v 2]
      simp only [← eval_add, add_assoc])
    (fun a => by
      suffices ∀ v : Fin 1 → (Carrier F), 0 + v 0 = v 0 from this ![a]
      intro v
      rw [← (eval_X F) v 0, ← (eval_zero F) v, ← eval_add, zero_add])
    (fun a => by
      suffices ∀ v : Fin 1 → (Carrier F), -v 0 + v 0 = 0 from this ![a]
      intro v
      rw [← (eval_X F) v 0, ← eval_neg, ← eval_add, neg_add_cancel, eval_zero])
    (fun a b c => by
      suffices ∀ v : Fin 3 → (Carrier F), v 0 * v 1 * v 2 = v 0 * (v 1 * v 2) from this ![a, b, c]
      intro v
      rw [← (eval_X F) v 0, ← (eval_X F) v 1, ← (eval_X F) v 2]
      simp only [← eval_mul, mul_assoc])
    (fun a b => by
      suffices ∀ v : Fin 2 → (Carrier F), v 0 * v 1 = v 1 * v 0 from this ![a, b]
      intro v
      rw [← (eval_X F) v 0, ← (eval_X F) v 1]
      simp only [← eval_mul, mul_comm])
    (fun a => by
      suffices ∀ v : Fin 1 → (Carrier F), 1 * v 0 = v 0 from this ![a]
      intro v
      rw [← (eval_X F) v 0, ← (eval_one F) v, ← eval_mul, one_mul])
    (fun a b c => by
      suffices ∀ v : Fin 3 → (Carrier F), v 0 * (v 1 + v 2) = v 0 * v 1 + v 0 * v 2 from
        this ![a, b, c]
      intro v
      rw [← (eval_X F) v 0, ← (eval_X F) v 1, ← (eval_X F) v 2]
      simp only [← eval_mul, ← eval_add, left_distrib])

/-- The constants act as operations. -/
noncomputable def scalars : k →+* (Carrier F) where
  toFun c := (eval F) (C c) ![]
  map_one' := by simp only [map_one]; exact (eval_one F) _
  map_zero' := by simp only [map_zero]; exact (eval_zero F) _
  map_add' a b := by simp only [map_add]; exact (eval_add F) _ _ _
  map_mul' a b := by simp only [map_mul]; exact (eval_mul F) _ _ _

noncomputable instance : Algebra k (Carrier F) := (scalars F).toAlgebra

variable {F} {G : (IsProductPreserving k).FullSubcategory} (α : F ⟶ G)

/-- The map of values at one variable of a natural transformation. -/
noncomputable def mapFun (a : (Carrier F)) : (Carrier G) := α.hom.app (op ⟨1⟩) a

theorem mapFun_eval {n : ℕ} (p : MvPolynomial (Fin n) k) (a : Fin n → (Carrier F)) :
    mapFun α ((eval F) p a) = (eval G) p fun i => mapFun α (a i) := by
  have h : α.hom.app (op ⟨n⟩) ((combine F) a) = (combine G) fun i => mapFun α (a i) := by
    refine ((coords_bijective G) n).1 ((funext fun i => ?_).trans ((coords_combine G) _).symm)
    exact (NatTrans.naturality_apply α.hom _ _).symm.trans
      (congrArg (mapFun α) (congrFun ((coords_combine F) a) i))
  exact (NatTrans.naturality_apply α.hom _ _).trans (congrArg (G.obj.map (element p).op) h)

theorem mapFun_eval_two (p : MvPolynomial (Fin 2) k) (a b : (Carrier F)) :
    mapFun α ((eval F) p ![a, b]) = (eval G) p ![mapFun α a, mapFun α b] :=
  (mapFun_eval α p _).trans (congrArg _ (funext fun i => by fin_cases i <;> rfl))

theorem mapFun_eval_none (p : MvPolynomial (Fin 0) k) :
    mapFun α ((eval F) p ![]) = (eval G) p ![] :=
  (mapFun_eval α p _).trans (congrArg _ (funext fun i => i.elim0))

/-- The map of algebras of a natural transformation of models. -/
noncomputable def mapHom : (Carrier F) →ₐ[k] (Carrier G) where
  toFun := mapFun α
  map_one' := mapFun_eval_none α _
  map_mul' := mapFun_eval_two α _
  map_zero' := mapFun_eval_none α _
  map_add' := mapFun_eval_two α _
  commutes' c := mapFun_eval_none α (C c)

variable (k) in
/-- The commutative algebra of a product-preserving functor to sets on the opposite of the
category of polynomial algebras: its value at one variable, on which every polynomial acts as an
operation; a natural transformation acts by its component at one variable.
 -/
noncomputable def toAlgebra : (IsProductPreserving k).FullSubcategory ⥤ CommAlgCat.{u} k where
  obj F := CommAlgCat.of k (Carrier F)
  map α := CommAlgCat.ofHom (mapHom α)

end AlgebraPresheaf

end DerivedGeometry
