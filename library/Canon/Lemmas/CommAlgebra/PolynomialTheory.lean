import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Limits.Yoneda

/-!
# The algebraic theory of commutative algebras

Let `k` be a commutative ring and let `P` be a class of commutative `k`-algebras that contains
every polynomial algebra on finitely many variables and has no other objects up to isomorphism.
A presheaf of sets `F` on `P` is *productive* if it sends the polynomial algebra on `n`
variables to the `n`-th power of its value on the algebra on one variable, by way of the `n`
variables.

* `CommAlgCat.PolynomialTheory.Carrier`: the value of a productive presheaf on one variable is a
  commutative `k`-algebra, the polynomials acting as operations.
* `CommAlgCat.PolynomialTheory.restrictedYoneda_isEquivalence`: commutative `k`-algebras are
  equivalent to productive presheaves on `P`, by `A ↦ Hom(-, A)`.
-/

universe u

open CategoryTheory Limits Opposite MvPolynomial

noncomputable section

namespace CommAlgCat

namespace PolynomialTheory

variable {k : Type u} [CommRing k]

variable (k) in
/-- The polynomial algebra on `n` variables as an object of `CommAlgCat k`. -/
abbrev poly (n : ℕ) : CommAlgCat.{u} k := CommAlgCat.of k (MvPolynomial (Fin n) k)

/-- The map out of a polynomial algebra with prescribed values on the variables. -/
def polyMap {n : ℕ} {B : CommAlgCat.{u} k} (b : Fin n → B) : poly k n ⟶ B :=
  CommAlgCat.ofHom (aeval b)

@[simp] lemma polyMap_X {n : ℕ} {B : CommAlgCat.{u} k} (b : Fin n → B) (i : Fin n) :
    (polyMap b).hom (X i) = b i :=
  aeval_X b i

lemma polyMap_apply {n : ℕ} {B : CommAlgCat.{u} k} (b : Fin n → B) (p : MvPolynomial (Fin n) k) :
    (polyMap b).hom p = aeval b p := by
  simp only [polyMap, CommAlgCat.hom_ofHom]

/-- A map out of a polynomial algebra is determined by its values on the variables. -/
lemma poly_hom_ext {n : ℕ} {B : CommAlgCat.{u} k} {f g : poly k n ⟶ B}
    (h : ∀ i, f.hom (X i) = g.hom (X i)) : f = g :=
  CommAlgCat.hom_ext (MvPolynomial.algHom_ext h)

lemma polyMap_comp {n : ℕ} {B C : CommAlgCat.{u} k} (b : Fin n → B) (f : B ⟶ C) :
    polyMap b ≫ f = polyMap fun i => f.hom (b i) :=
  poly_hom_ext fun i => by
    rw [polyMap_X, CommAlgCat.hom_comp]
    exact congrArg f.hom (polyMap_X b i)

/-- The map from the polynomial algebra on one variable picking an element. -/
abbrev point {B : CommAlgCat.{u} k} (b : B) : poly k 1 ⟶ B := polyMap fun _ => b

lemma point_comp {B C : CommAlgCat.{u} k} (b : B) (f : B ⟶ C) :
    point b ≫ f = point (f.hom b) :=
  polyMap_comp _ f

variable (P : ObjectProperty (CommAlgCat.{u} k))

/-- The class `P` contains every polynomial algebra on finitely many variables and has no other
objects up to isomorphism. -/
structure IsPolynomialClass : Prop where
  /-- Every polynomial algebra on finitely many variables belongs to `P`. -/
  poly_mem (n : ℕ) : P (poly k n)
  /-- Every object of `P` is isomorphic to such an algebra. -/
  exists_iso {B : CommAlgCat.{u} k} : P B → ∃ n : ℕ, Nonempty (poly k n ≅ B)

variable {P} (hP : IsPolynomialClass P)

/-- The polynomial algebra on `n` variables as an object of `P`. -/
abbrev polyObj (n : ℕ) : P.FullSubcategory := ⟨poly k n, hP.poly_mem n⟩

/-- The map of `P` out of a polynomial algebra with prescribed values on the variables. -/
abbrev polyHom {n : ℕ} {B : P.FullSubcategory} (b : Fin n → B.obj) : polyObj hP n ⟶ B :=
  ObjectProperty.homMk (polyMap b)

/-- The map of `P` from the polynomial algebra on one variable picking an element. -/
abbrev pointHom {B : P.FullSubcategory} (b : B.obj) : polyObj hP 1 ⟶ B :=
  polyHom hP fun _ => b

lemma polyHom_comp {n : ℕ} {B C : P.FullSubcategory} (b : Fin n → B.obj) (f : B ⟶ C) :
    polyHom hP b ≫ f = polyHom hP fun i => f.hom.hom (b i) :=
  ObjectProperty.hom_ext _ (polyMap_comp b f.hom)

lemma pointHom_comp {B C : P.FullSubcategory} (b : B.obj) (f : B ⟶ C) :
    pointHom hP b ≫ f = pointHom hP (f.hom.hom b) :=
  polyHom_comp hP _ f

lemma polyHom_X (n : ℕ) :
    polyHom hP (B := polyObj hP n) (fun i => X i) = 𝟙 (polyObj hP n) :=
  ObjectProperty.hom_ext _ (poly_hom_ext fun i => polyMap_X _ i)

variable (F : P.FullSubcategoryᵒᵖ ⥤ Type u)

/-- The element of `F (k[x])` cut out of `x ∈ F B` by an element `b` of the algebra `B`. -/
def coord {B : P.FullSubcategory} (x : F.obj (op B)) (b : B.obj) :
    F.obj (op (polyObj hP 1)) :=
  F.map (pointHom hP b).op x

lemma coord_map {B C : P.FullSubcategory} (f : B ⟶ C) (x : F.obj (op C)) (b : B.obj) :
    coord hP F (F.map f.op x) b = coord hP F x (f.hom.hom b) := by
  rw [coord, coord, ← pointHom_comp, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]

/-- A presheaf of sets on `P` is productive if the `n` variables identify its value on
`k[x_1, …, x_n]` with the `n`-th power of its value on `k[x]`. -/
def IsProductive : Prop :=
  ∀ n, Function.Bijective fun (x : F.obj (op (polyObj hP n))) (i : Fin n) => coord hP F x (X i)

/-- The underlying set of the algebra of a productive presheaf: its value on `k[x]`. -/
def Carrier (_ : IsProductive hP F) : Type u := F.obj (op (polyObj hP 1))

variable {F} (hF : IsProductive hP F)

/-- The element of the algebra of `F` cut out of `x ∈ F B` by an element `b` of `B`. -/
def value {B : P.FullSubcategory} (x : F.obj (op B)) (b : B.obj) : Carrier hP F hF :=
  coord hP F x b

lemma value_map {B C : P.FullSubcategory} (f : B ⟶ C) (x : F.obj (op C)) (b : B.obj) :
    value hP hF (F.map f.op x) b = value hP hF x (f.hom.hom b) :=
  coord_map hP F f x b

/-- The element of `F (k[x_1, …, x_n])` with prescribed coordinates. -/
def combine {n : ℕ} (a : Fin n → Carrier hP F hF) : F.obj (op (polyObj hP n)) :=
  (Equiv.ofBijective _ (hF n)).symm a

lemma coord_combine {n : ℕ} (a : Fin n → Carrier hP F hF) (i : Fin n) :
    coord hP F (combine hP hF a) (X i) = a i :=
  congrFun ((Equiv.ofBijective _ (hF n)).apply_symm_apply a) i

lemma combine_coord {n : ℕ} (x : F.obj (op (polyObj hP n))) :
    combine hP hF (fun i => coord hP F x (X i)) = x :=
  (Equiv.ofBijective _ (hF n)).symm_apply_apply x

/-- The operation of a polynomial on the value of a productive presheaf on `k[x]`. -/
def operate {n : ℕ} (p : MvPolynomial (Fin n) k) (a : Fin n → Carrier hP F hF) :
    Carrier hP F hF :=
  coord hP F (combine hP hF a) p

lemma operate_X {n : ℕ} (a : Fin n → Carrier hP F hF) (i : Fin n) :
    operate hP hF (X i) a = a i :=
  coord_combine hP hF a i

/-- The operations act on coordinates by evaluation of polynomials. -/
lemma coord_aeval {n : ℕ} {B : P.FullSubcategory} (x : F.obj (op B)) (b : Fin n → B.obj)
    (p : MvPolynomial (Fin n) k) :
    operate hP hF p (fun i => value hP hF x (b i)) = value hP hF x (aeval b p) := by
  have h : combine hP hF (fun i => value hP hF x (b i)) = F.map (polyHom hP b).op x := by
    rw [← combine_coord hP hF (F.map (polyHom hP b).op x)]
    congr 1
    funext i
    exact (congrArg (coord hP F x) (aeval_X b i).symm).trans
      (coord_map hP F (polyHom hP b) x (X i)).symm
  have h₁ : coord hP F (combine hP hF fun i => value hP hF x (b i)) p =
      coord hP F (F.map (polyHom hP b).op x) p := by
    rw [h]
  have h₂ : coord hP F (F.map (polyHom hP b).op x) p = coord hP F x ((polyMap b).hom p) :=
    coord_map hP F (polyHom hP b) x p
  have h₃ : coord hP F x ((polyMap b).hom p) = coord hP F x (aeval b p) :=
    congrArg (coord hP F x) (polyMap_apply b p)
  exact h₁.trans (h₂.trans h₃)

/-- Substitution of polynomials composes operations. -/
lemma operate_aeval {n m : ℕ} (q : Fin n → MvPolynomial (Fin m) k) (p : MvPolynomial (Fin n) k)
    (a : Fin m → Carrier hP F hF) :
    operate hP hF (aeval q p) a = operate hP hF p fun j => operate hP hF (q j) a :=
  (coord_aeval hP hF (B := polyObj hP m) (combine hP hF a) q p).symm

lemma operate_two {m : ℕ} (p : MvPolynomial (Fin 2) k) (q₁ q₂ : MvPolynomial (Fin m) k)
    (a : Fin m → Carrier hP F hF) :
    operate hP hF p ![operate hP hF q₁ a, operate hP hF q₂ a] =
      operate hP hF (aeval ![q₁, q₂] p) a := by
  rw [operate_aeval]
  congr 1
  funext j
  fin_cases j <;> rfl

instance : Add (Carrier hP F hF) := ⟨fun a b => operate hP hF (X 0 + X 1) ![a, b]⟩
instance : Mul (Carrier hP F hF) := ⟨fun a b => operate hP hF (X 0 * X 1) ![a, b]⟩
instance : Neg (Carrier hP F hF) := ⟨fun a => operate hP hF (-X 0) ![a]⟩
instance : Zero (Carrier hP F hF) := ⟨operate hP hF 0 ![]⟩
instance : One (Carrier hP F hF) := ⟨operate hP hF 1 ![]⟩

section

variable {m : ℕ} (a : Fin m → Carrier hP F hF) (p q : MvPolynomial (Fin m) k)

lemma operate_add : operate hP hF (p + q) a = operate hP hF p a + operate hP hF q a := by
  show _ = operate hP hF (X 0 + X 1) ![_, _]
  rw [operate_two]
  simp

lemma operate_mul : operate hP hF (p * q) a = operate hP hF p a * operate hP hF q a := by
  show _ = operate hP hF (X 0 * X 1) ![_, _]
  rw [operate_two]
  simp

lemma operate_neg : operate hP hF (-p) a = -operate hP hF p a := by
  show _ = operate hP hF (-X 0) ![_]
  have h : (![operate hP hF p a] : Fin 1 → Carrier hP F hF) =
      fun j => operate hP hF (![p] j) a := by
    funext j
    fin_cases j
    rfl
  rw [h, ← operate_aeval]
  simp

lemma operate_C (c : k) : operate hP hF (C c) a = operate hP hF (C c) ![] := by
  have h := operate_aeval hP hF (![] : Fin 0 → MvPolynomial (Fin m) k) (C c) a
  rw [aeval_C, MvPolynomial.algebraMap_eq] at h
  rw [h]
  congr 1
  funext j
  exact j.elim0

lemma operate_zero : operate hP hF 0 a = 0 := by
  have h := operate_C hP hF a 0
  simp only [map_zero] at h
  exact h

lemma operate_one : operate hP hF 1 a = 1 := by
  have h := operate_C hP hF a 1
  simp only [map_one] at h
  exact h

end

instance : CommRing (Carrier hP F hF) :=
  CommRing.ofMinimalAxioms
    (fun a b c => by
      suffices ∀ v : Fin 3 → Carrier hP F hF, v 0 + v 1 + v 2 = v 0 + (v 1 + v 2) from
        this ![a, b, c]
      intro v
      rw [← operate_X hP hF v 0, ← operate_X hP hF v 1, ← operate_X hP hF v 2]
      simp only [← operate_add]
      rw [add_assoc])
    (fun a => by
      suffices ∀ v : Fin 1 → Carrier hP F hF, 0 + v 0 = v 0 from this ![a]
      intro v
      rw [← operate_X hP hF v 0, ← operate_zero hP hF v, ← operate_add, zero_add])
    (fun a => by
      suffices ∀ v : Fin 1 → Carrier hP F hF, -v 0 + v 0 = 0 from this ![a]
      intro v
      rw [← operate_X hP hF v 0, ← operate_neg, ← operate_add, neg_add_cancel, operate_zero])
    (fun a b c => by
      suffices ∀ v : Fin 3 → Carrier hP F hF, v 0 * v 1 * v 2 = v 0 * (v 1 * v 2) from
        this ![a, b, c]
      intro v
      rw [← operate_X hP hF v 0, ← operate_X hP hF v 1, ← operate_X hP hF v 2]
      simp only [← operate_mul]
      rw [mul_assoc])
    (fun a b => by
      suffices ∀ v : Fin 2 → Carrier hP F hF, v 0 * v 1 = v 1 * v 0 from this ![a, b]
      intro v
      rw [← operate_X hP hF v 0, ← operate_X hP hF v 1]
      simp only [← operate_mul]
      rw [mul_comm])
    (fun a => by
      suffices ∀ v : Fin 1 → Carrier hP F hF, 1 * v 0 = v 0 from this ![a]
      intro v
      rw [← operate_X hP hF v 0, ← operate_one hP hF v, ← operate_mul, one_mul])
    (fun a b c => by
      suffices ∀ v : Fin 3 → Carrier hP F hF, v 0 * (v 1 + v 2) = v 0 * v 1 + v 0 * v 2 from
        this ![a, b, c]
      intro v
      rw [← operate_X hP hF v 0, ← operate_X hP hF v 1, ← operate_X hP hF v 2]
      simp only [← operate_mul, ← operate_add]
      rw [left_distrib])

/-- The structure map of the algebra of a productive presheaf: constants act as operations. -/
def scalars : k →+* Carrier hP F hF where
  toFun c := operate hP hF (C c) ![]
  map_one' := by simp only [map_one]; exact operate_one hP hF _
  map_zero' := by simp only [map_zero]; exact operate_zero hP hF _
  map_add' a b := by simp only [map_add]; exact operate_add hP hF _ _ _
  map_mul' a b := by simp only [map_mul]; exact operate_mul hP hF _ _ _

instance : Algebra k (Carrier hP F hF) := (scalars hP hF).toAlgebra

lemma operate_C_eq_algebraMap {m : ℕ} (a : Fin m → Carrier hP F hF) (c : k) :
    operate hP hF (C c) a = algebraMap k (Carrier hP F hF) c :=
  operate_C hP hF a c

/-- The commutative algebra of a productive presheaf. -/
abbrev algebraOf : CommAlgCat.{u} k := CommAlgCat.of k (Carrier hP F hF)

variable {B : P.FullSubcategory}

/-- The map of algebras out of `B` given by an element of `F B`. -/
def toHom (x : F.obj (op B)) : B.obj ⟶ algebraOf hP hF :=
  CommAlgCat.ofHom (X := B.obj) (Y := Carrier hP F hF)
    { toFun := fun b => value hP hF x b
      map_one' := by
        have h := coord_aeval hP hF x ![] (1 : MvPolynomial (Fin 0) k)
        rw [map_one, operate_one] at h
        exact h.symm
      map_mul' := fun b c => by
        have h := coord_aeval hP hF x ![b, c] (X 0 * X 1)
        rw [map_mul, aeval_X, aeval_X, operate_mul, operate_X, operate_X] at h
        exact h.symm
      map_zero' := by
        have h := coord_aeval hP hF x ![] (0 : MvPolynomial (Fin 0) k)
        rw [map_zero, operate_zero] at h
        exact h.symm
      map_add' := fun b c => by
        have h := coord_aeval hP hF x ![b, c] (X 0 + X 1)
        rw [map_add, aeval_X, aeval_X, operate_add, operate_X, operate_X] at h
        exact h.symm
      commutes' := fun c => by
        have h := coord_aeval hP hF x ![] (C c : MvPolynomial (Fin 0) k)
        rw [aeval_C, operate_C_eq_algebraMap] at h
        exact h.symm }

@[simp] lemma toHom_apply (x : F.obj (op B)) (b : B.obj) :
    (toHom hP hF x).hom b = value hP hF x b := rfl

lemma toHom_map {C : P.FullSubcategory} (f : B ⟶ C) (x : F.obj (op C)) :
    toHom hP hF (F.map f.op x) = f.hom ≫ toHom hP hF x := by
  ext b
  exact value_map hP hF f x b

lemma toHom_bijective_poly (n : ℕ) :
    Function.Bijective (toHom hP hF (B := polyObj hP n)) := by
  refine ⟨fun x y h => ?_, fun f => ⟨combine hP hF fun i => f.hom (X i), ?_⟩⟩
  · refine (hF n).1 (funext fun i => ?_)
    exact congrArg (fun g : poly k n ⟶ algebraOf hP hF => g.hom (X i)) h
  · exact poly_hom_ext fun i => coord_combine hP hF _ i

lemma toHom_bijective : Function.Bijective (toHom hP hF (B := B)) := by
  obtain ⟨n, ⟨e⟩⟩ := hP.exists_iso B.property
  let e' : polyObj hP n ≅ B := P.isoMk e
  have h₁ : ∀ x : F.obj (op B),
      toHom hP hF x = e.inv ≫ toHom hP hF (B := polyObj hP n) (F.map e'.hom.op x) := fun x => by
    rw [toHom_map]
    exact (e.inv_hom_id_assoc _).symm
  refine ⟨fun x y h => ?_, fun f => ?_⟩
  · rw [h₁, h₁, cancel_epi] at h
    exact (F.mapIso e'.op).toEquiv.injective ((toHom_bijective_poly hP hF n).1 h)
  · obtain ⟨z, hz⟩ := (toHom_bijective_poly hP hF n).2 (e.hom ≫ f)
    refine ⟨F.map e'.inv.op z, ?_⟩
    rw [toHom_map, hz]
    exact e.inv_hom_id_assoc f

variable (P)

/-- The presheaf of maps out of the objects of `P` into a commutative algebra. -/
abbrev restrictedYoneda : CommAlgCat.{u} k ⥤ P.FullSubcategoryᵒᵖ ⥤ Type u :=
  yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj P.ι.op

variable {P}

lemma isProductive_restrictedYoneda (A : CommAlgCat.{u} k) :
    IsProductive hP ((restrictedYoneda P).obj A) := by
  refine fun n => ⟨fun x y h => ?_, fun a => ⟨polyMap fun i => (a i).hom (X 0), ?_⟩⟩
  · refine poly_hom_ext fun i => ?_
    have e := congrArg (fun g : poly k 1 ⟶ A => g.hom (X 0)) (congrFun h i)
    change (point (X i) ≫ x).hom (X 0) = (point (X i) ≫ y).hom (X 0) at e
    rwa [point_comp, point_comp, polyMap_X, polyMap_X] at e
  · funext i
    refine poly_hom_ext fun j => ?_
    rw [Subsingleton.elim j 0]
    show (point (X i) ≫ polyMap fun i => (a i).hom (X 0)).hom (X 0) = _
    rw [point_comp, polyMap_X, polyMap_X]

/-- The productive presheaf `F` is the presheaf of maps into its algebra. -/
def isoRestrictedYoneda : F ≅ (restrictedYoneda P).obj (algebraOf hP hF) :=
  NatIso.ofComponents (fun B => (Equiv.ofBijective _ (toHom_bijective hP hF (B := B.unop))).toIso)
    fun f => by
      ext x
      exact toHom_map hP hF f.unop x

include hP in
/-- Maps of commutative algebras are the natural maps of their presheaves on `P`. -/
lemma restrictedYoneda_faithful : (restrictedYoneda P).Faithful where
  map_injective {A A'} f g h := by
    ext x
    have e : point x ≫ f = point x ≫ g :=
      ConcreteCategory.congr_hom (NatTrans.congr_app h (op (polyObj hP 1))) (point x)
    rw [point_comp, point_comp] at e
    have e' := congrArg (fun t : poly k 1 ⟶ A' => t.hom (X 0)) e
    simp only at e'
    rwa [polyMap_X, polyMap_X] at e'

section

variable {A A' : CommAlgCat.{u} k}
  (α : (restrictedYoneda P).obj A ⟶ (restrictedYoneda P).obj A')

/-- The function on algebras underlying a natural map of their presheaves on `P`. -/
def transferFun (x : A) : A' :=
  (show poly k 1 ⟶ A' from α.app (op (polyObj hP 1)) (point x)).hom (X 0)

lemma transferFun_apply {B : P.FullSubcategory} (f : B.obj ⟶ A) (b : B.obj) :
    transferFun hP α (f.hom b) = (show B.obj ⟶ A' from α.app (op B) f).hom b := by
  have e : (show poly k 1 ⟶ A' from α.app (op (polyObj hP 1)) (point b ≫ f)) =
      point b ≫ (show B.obj ⟶ A' from α.app (op B) f) :=
    ConcreteCategory.congr_hom (α.naturality (pointHom hP b).op) f
  rw [transferFun, ← point_comp, e, point_comp, polyMap_X]

lemma transferFun_aeval {n : ℕ} (x : Fin n → A) (p : MvPolynomial (Fin n) k) :
    transferFun hP α (aeval x p) = aeval (fun i => transferFun hP α (x i)) p := by
  have h := transferFun_apply hP α (B := polyObj hP n) (polyMap x)
  refine (h p).trans ?_
  have e : (show poly k n ⟶ A' from α.app (op (polyObj hP n)) (polyMap x)) =
      polyMap fun i => transferFun hP α (x i) :=
    poly_hom_ext fun i => by
      rw [polyMap_X, ← polyMap_X x i]
      exact (h (X i)).symm
  exact congrArg (fun g : poly k n ⟶ A' => g.hom p) e

lemma transferFun_add (v : Fin 2 → A) :
    transferFun hP α (v 0 + v 1) = transferFun hP α (v 0) + transferFun hP α (v 1) := by
  have h := transferFun_aeval hP α v (X 0 + X 1)
  rw [map_add, map_add, aeval_X, aeval_X, aeval_X, aeval_X] at h
  exact h

lemma transferFun_mul (v : Fin 2 → A) :
    transferFun hP α (v 0 * v 1) = transferFun hP α (v 0) * transferFun hP α (v 1) := by
  have h := transferFun_aeval hP α v (X 0 * X 1)
  rw [map_mul, map_mul, aeval_X, aeval_X, aeval_X, aeval_X] at h
  exact h

lemma transferFun_algebraMap (c : k) :
    transferFun hP α (algebraMap k A c) = algebraMap k A' c := by
  have h := transferFun_aeval hP α (n := 0) (fun i => i.elim0) (C c)
  rw [aeval_C, aeval_C] at h
  exact h

/-- The map of algebras underlying a natural map of their presheaves on `P`. -/
def transferHom : A →ₐ[k] A' where
  toFun := transferFun hP α
  map_one' := by
    rw [← map_one (algebraMap k A), transferFun_algebraMap, map_one]
  map_zero' := by
    rw [← map_zero (algebraMap k A), transferFun_algebraMap, map_zero]
  map_mul' x y := transferFun_mul hP α ![x, y]
  map_add' x y := transferFun_add hP α ![x, y]
  commutes' c := transferFun_algebraMap hP α c

end

include hP in
/-- Every natural map of presheaves on `P` comes from a map of algebras. -/
lemma restrictedYoneda_full : (restrictedYoneda P).Full where
  map_surjective {A A'} α := by
    refine ⟨CommAlgCat.ofHom (X := A) (Y := A') (transferHom hP α), ?_⟩
    ext B f
    exact CommAlgCat.hom_ext (AlgHom.ext fun b => transferFun_apply hP α (B := B.unop) f b)

/-- The productive presheaves of sets on `P`. -/
abbrev productive : ObjectProperty (P.FullSubcategoryᵒᵖ ⥤ Type u) := IsProductive hP

/-- Commutative algebras, as productive presheaves on `P`. -/
abbrev toProductive : CommAlgCat.{u} k ⥤ (productive hP).FullSubcategory :=
  (productive hP).lift (restrictedYoneda P) (isProductive_restrictedYoneda hP)

/-- Commutative algebras are equivalent to productive presheaves of sets on `P`. -/
lemma restrictedYoneda_isEquivalence : (toProductive hP).IsEquivalence where
  faithful := by
    have := restrictedYoneda_faithful hP
    infer_instance
  full := by
    have := restrictedYoneda_full hP
    infer_instance
  essSurj :=
    ⟨fun G => ⟨algebraOf hP G.property,
      ⟨(productive hP).isoMk (isoRestrictedYoneda hP G.property).symm⟩⟩⟩

end PolynomialTheory

end CommAlgCat
