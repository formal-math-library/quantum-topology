import Canon.DerivedGeometry.DifferentialOperatorSheaf
import Canon.ClassicalLanglands.DModule.Dimension
import Mathlib.LinearAlgebra.Alternating.Basic

/-!
# Top forms on a smooth scheme

For a scheme `X` over a field the vector fields on an open are the differential operators which
act on every smaller open as derivations. On the open where `X` is smooth of relative dimension
`n` a top form is an alternating `n`-linear form on vector fields; a vector field acts on forms by
the Lie derivative.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

attribute [local instance] sectionsAlgebra

/-- The vector fields on an open `U`: the differential operators on `U` which satisfy the Leibniz
rule on every smaller open.
See more: standard textbooks -/
def vectorFields (U : X.left.Opens) : AddSubgroup (differentialOperatorsOn X U) where
  carrier := {P | ∀ (W : {V : X.left.Opens // V ≤ U}) (a b : Γ(X.left, W.1)),
    P.1 W (a * b) = a * P.1 W b + b * P.1 W a}
  add_mem' {P Q} hP hQ W a b := by
    change P.1 W (a * b) + Q.1 W (a * b) =
      a * (P.1 W b + Q.1 W b) + b * (P.1 W a + Q.1 W a)
    rw [hP, hQ]; ring
  zero_mem' W a b := by simp
  neg_mem' {P} hP W a b := by
    change -P.1 W (a * b) = a * (-P.1 W b) + b * (-P.1 W a)
    rw [hP]; ring

variable {X}

lemma mulOn_mul_mem_vectorFields {U : X.left.Opens} (a : Γ(X.left, U))
    {P : differentialOperatorsOn X U} (hP : P ∈ vectorFields X U) :
    mulOn X U a * P ∈ vectorFields X U := fun W b c => by
  change restrictSections X W.2 a * P.1 W (b * c) =
    b * (restrictSections X W.2 a * P.1 W c) + c * (restrictSections X W.2 a * P.1 W b)
  rw [hP]; ring

/-- The product of a function and a vector field. -/
instance vectorFieldsSMul (U : X.left.Opens) : SMul Γ(X.left, U) (vectorFields X U) :=
  ⟨fun a P => ⟨mulOn X U a * P.1, mulOn_mul_mem_vectorFields a P.2⟩⟩

/-- The module of vector fields over functions. -/
instance vectorFieldsModule (U : X.left.Opens) : Module Γ(X.left, U) (vectorFields X U) where
  one_smul P := Subtype.ext ((congrArg (· * P.1) (map_one (mulOn X U))).trans (one_mul P.1))
  mul_smul a b P := Subtype.ext (by
    change mulOn X U (a * b) * P.1 = mulOn X U a * (mulOn X U b * P.1)
    rw [map_mul, mul_assoc])
  smul_zero a := Subtype.ext (mul_zero _)
  smul_add a P Q := Subtype.ext (mul_add _ _ _)
  add_smul a b P := Subtype.ext (by
    change mulOn X U (a + b) * P.1 = mulOn X U a * P.1 + mulOn X U b * P.1
    rw [map_add, add_mul])
  zero_smul P := Subtype.ext ((congrArg (· * P.1) (map_zero (mulOn X U))).trans (zero_mul P.1))

lemma coe_smul_vectorFields {U : X.left.Opens} (a : Γ(X.left, U)) (P : vectorFields X U) :
    ((a • P : vectorFields X U) : differentialOperatorsOn X U) = mulOn X U a * P.1 := rfl

lemma leibniz_commutator {A : Type*} [CommRing A] {R : Type*} [CommRing R] [Module R A]
    (p q : Module.End R A) (hp : ∀ a b, p (a * b) = a * p b + b * p a)
    (hq : ∀ a b, q (a * b) = a * q b + b * q a) (a b : A) :
    (p * q - q * p) (a * b) = a * (p * q - q * p) b + b * (p * q - q * p) a := by
  simp only [LinearMap.sub_apply, Module.End.mul_apply, hp, hq, map_add]
  ring

lemma vectorFields_leibniz {U : X.left.Opens} (P : vectorFields X U)
    (W : {V : X.left.Opens // V ≤ U}) (a b : Γ(X.left, W.1)) :
    P.1.1 W (a * b) = a * P.1.1 W b + b * P.1.1 W a := P.2 W a b

lemma bracket_mem_vectorFields {U : X.left.Opens} (P Q : vectorFields X U) :
    P.1 * Q.1 - Q.1 * P.1 ∈ vectorFields X U := fun W a b =>
  leibniz_commutator (P.1.1 W) (Q.1.1 W) (vectorFields_leibniz P W) (vectorFields_leibniz Q W) a b

/-- The commutator of vector fields. -/
def vectorFieldBracket {U : X.left.Opens} (P Q : vectorFields X U) : vectorFields X U :=
  ⟨P.1 * Q.1 - Q.1 * P.1, bracket_mem_vectorFields P Q⟩

/-- Restriction of vector fields. -/
def restrictVectorField {U U' : X.left.Opens} (h : U' ≤ U) (P : vectorFields X U) :
    vectorFields X U' :=
  ⟨restrictOperators X h P.1, fun W a b => P.2 ⟨W.1, W.2.trans h⟩ a b⟩

variable (X)

/-- The opens of dimension `n` inside `U`. -/
abbrev FormIndex (U : X.left.Opens) : Type u :=
  Σ n : ℕ, {W : X.left.Opens // W ≤ U ⊓ dimensionLocus X n}

/-- The compatible families of alternating forms of top degree. -/
def topForms (U : X.left.Opens) : AddSubgroup
    (∀ i : FormIndex X U, vectorFields X i.2.1 [⋀^Fin i.1]→ₗ[Γ(X.left, i.2.1)] Γ(X.left, i.2.1))
    where
  carrier := {η | ∀ (n : ℕ) (W W' : {W : X.left.Opens // W ≤ U ⊓ dimensionLocus X n})
    (h : W'.1 ≤ W.1) (v : Fin n → vectorFields X W.1),
      restrictSections X h (η ⟨n, W⟩ v) = η ⟨n, W'⟩ fun j => restrictVectorField h (v j)}
  add_mem' {η θ} hη hθ n W W' h v := by
    simp only [Pi.add_apply, AlternatingMap.add_apply, map_add, hη n W W' h, hθ n W W' h]
  zero_mem' n W W' h v := by simp
  neg_mem' {η} hη n W W' h v := by
    simp only [Pi.neg_apply, AlternatingMap.neg_apply, map_neg, hη n W W' h]

/-- The module of sections over `U` of the canonical bundle `ω_X` of a smooth scheme over a field:
on the part of dimension `n`, the compatible families of alternating `n`-linear forms on vector
fields with values in functions. These are the families of sections of the `n`-th exterior powers of
the Kähler differentials over the parts of dimension `n`, as modules and compatibly with
restriction: `ClassicalLanglands.exists_topForm_equiv_kaehler`.
See more: standard textbooks
Convention: on the open where `X` is smooth of no dimension, forms are zero. -/
def TopForm (U : X.left.Opens) : Type u := topForms X U

/-- The abelian group of forms. -/
instance topFormAddCommGroup (U : X.left.Opens) : AddCommGroup (TopForm X U) :=
  inferInstanceAs (AddCommGroup (topForms X U))

variable {X} {U : X.left.Opens}

/-- The value of a form on an open of dimension `n`. -/
def TopForm.eval (η : TopForm X U) (n : ℕ) (W : {W : X.left.Opens // W ≤ U ⊓ dimensionLocus X n}) :
    vectorFields X W.1 [⋀^Fin n]→ₗ[Γ(X.left, W.1)] Γ(X.left, W.1) := η.1 ⟨n, W⟩

lemma TopForm.restrict_eval (η : TopForm X U) {n : ℕ}
    {W W' : {W : X.left.Opens // W ≤ U ⊓ dimensionLocus X n}} (h : W'.1 ≤ W.1)
    (v : Fin n → vectorFields X W.1) :
    restrictSections X h (η.eval n W v) = η.eval n W' fun j => restrictVectorField h (v j) :=
  η.2 n W W' h v

@[ext]
lemma TopForm.ext {η θ : TopForm X U} (h : ∀ n W v, η.eval n W v = θ.eval n W v) : η = θ :=
  Subtype.ext (funext fun i => AlternatingMap.ext fun v => h i.1 i.2 v)

/-- The product of a function and a form. -/
def formSMul (a : Γ(X.left, U)) (η : TopForm X U) : TopForm X U :=
  ⟨fun i => restrictSections X (i.2.2.trans inf_le_left) a • η.1 i, fun n W W' h v => by
    simp only [AlternatingMap.smul_apply, smul_eq_mul, map_mul,
      restrictSections_restrictSections, η.2 n W W' h]⟩

lemma eval_formSMul (a : Γ(X.left, U)) (η : TopForm X U) (n : ℕ)
    (W : {W : X.left.Opens // W ≤ U ⊓ dimensionLocus X n}) (v : Fin n → vectorFields X W.1) :
    (formSMul a η).eval n W v = restrictSections X (W.2.trans inf_le_left) a * η.eval n W v := rfl

lemma eval_add (η θ : TopForm X U) (n : ℕ)
    (W : {W : X.left.Opens // W ≤ U ⊓ dimensionLocus X n}) (v : Fin n → vectorFields X W.1) :
    (η + θ).eval n W v = η.eval n W v + θ.eval n W v := rfl

lemma eval_zero (n : ℕ)
    (W : {W : X.left.Opens // W ≤ U ⊓ dimensionLocus X n}) (v : Fin n → vectorFields X W.1) :
    (0 : TopForm X U).eval n W v = 0 := rfl

/-- Functions act on forms pointwise. -/
instance topFormModule (U : X.left.Opens) : Module Γ(X.left, U) (TopForm X U) where
  smul := formSMul
  one_smul η := TopForm.ext fun n W v => (eval_formSMul 1 η n W v).trans (by
    simp only [map_one, one_mul])
  mul_smul a b η := TopForm.ext fun n W v => (eval_formSMul _ η n W v).trans (by
    refine Eq.trans ?_ (eval_formSMul a (formSMul b η) n W v).symm
    simp only [eval_formSMul, map_mul, mul_assoc])
  smul_zero a := TopForm.ext fun n W v => (eval_formSMul a 0 n W v).trans (by
    simp only [eval_zero, mul_zero])
  smul_add a η θ := TopForm.ext fun n W v => (eval_formSMul a _ n W v).trans (by
    refine Eq.trans ?_ (eval_add (formSMul a η) (formSMul a θ) n W v).symm
    simp only [eval_formSMul, eval_add, mul_add])
  add_smul a b η := TopForm.ext fun n W v => (eval_formSMul _ η n W v).trans (by
    refine Eq.trans ?_ (eval_add (formSMul a η) (formSMul b η) n W v).symm
    simp only [eval_formSMul, map_add, add_mul])
  zero_smul η := TopForm.ext fun n W v => (eval_formSMul _ η n W v).trans (by
    simp only [eval_zero, map_zero, zero_mul])

/-- Restriction of forms. -/
def TopForm.restrict {U' : X.left.Opens} (h : U' ≤ U) : TopForm X U →+ TopForm X U' where
  toFun η := ⟨fun i => η.1 ⟨i.1, i.2.1, i.2.2.trans (inf_le_inf_right _ h)⟩,
    fun n W W' hW v => η.2 n ⟨W.1, W.2.trans (inf_le_inf_right _ h)⟩
      ⟨W'.1, W'.2.trans (inf_le_inf_right _ h)⟩ hW v⟩
  map_zero' := rfl
  map_add' _ _ := rfl

section Lie

variable {W : X.left.Opens} {n : ℕ}

/-- A vector field applied to a function on its open. -/
def vectorFieldApply (θ : vectorFields X W) : Module.End k Γ(X.left, W) := θ.1.1 ⟨W, le_rfl⟩

lemma vectorFieldApply_mul (θ : vectorFields X W) (a b : Γ(X.left, W)) :
    vectorFieldApply θ (a * b) = a * vectorFieldApply θ b + b * vectorFieldApply θ a :=
  θ.2 ⟨W, le_rfl⟩ a b

lemma vectorFieldBracket_add (θ v w : vectorFields X W) :
    vectorFieldBracket θ (v + w) = vectorFieldBracket θ v + vectorFieldBracket θ w :=
  Subtype.ext (by
    simp only [vectorFieldBracket, AddSubgroup.coe_add, mul_add, add_mul]; abel)

lemma vectorFieldBracket_smul (θ v : vectorFields X W) (a : Γ(X.left, W)) :
    vectorFieldBracket θ (a • v) =
      a • vectorFieldBracket θ v + vectorFieldApply θ a • v := by
  refine Subtype.ext (Subtype.ext (funext fun V => LinearMap.ext fun s => ?_))
  change θ.1.1 V (restrictSections X V.2 a * v.1.1 V s) -
      restrictSections X V.2 a * v.1.1 V (θ.1.1 V s) =
    restrictSections X V.2 a * (θ.1.1 V (v.1.1 V s) - v.1.1 V (θ.1.1 V s)) +
      restrictSections X V.2 (vectorFieldApply θ a) * v.1.1 V s
  rw [θ.2, vectorFieldApply, θ.1.2.1 ⟨W, le_rfl⟩ V V.2 a]
  ring

/-- `v ↦ D (ω v) - ∑ j, ω (v₁, …, b v_j, …)` for a derivation `D` of a ring `A` and an additive
map `b` of an `A`-module with `b (a • v) = a • b v + D a • v`. -/
def alternatingDerivative {A : Type*} [CommRing A] {V : Type*} [AddCommGroup V] [Module A V]
    {m : ℕ} (D : A →+ A) (hD : ∀ a c, D (a * c) = a * D c + c * D a) (b : V →+ V)
    (hb : ∀ (a : A) v, b (a • v) = a • b v + D a • v) (ω : V [⋀^Fin m]→ₗ[A] A) :
    V [⋀^Fin m]→ₗ[A] A :=
  let L : (Fin m → V) → A := fun v => D (ω v) - ∑ j, ω (Function.update v j (b (v j)))
  have split : ∀ (u : Fin m → V) (j : Fin m) (v : V),
      L (Function.update u j v) = D (ω (Function.update u j v)) - ω (Function.update u j (b v)) -
        ∑ i ∈ Finset.univ.erase j, ω (Function.update (Function.update u i (b (u i))) j v) := by
    intro u j v
    simp only [L]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self,
      Function.update_idem, sub_add_eq_sub_sub]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi),
      Function.update_comm (Finset.ne_of_mem_erase hi).symm]
  { toFun := L
    map_update_add' := fun u j x y => by
      obtain rfl : ‹DecidableEq (Fin m)› = instDecidableEqFin m := Subsingleton.elim _ _
      simp only [split, AlternatingMap.map_update_add, map_add, Finset.sum_add_distrib]
      abel
    map_update_smul' := fun u j c x => by
      obtain rfl : ‹DecidableEq (Fin m)› = instDecidableEqFin m := Subsingleton.elim _ _
      simp only [split, AlternatingMap.map_update_smul, hb, AlternatingMap.map_update_add,
        smul_eq_mul, hD, mul_sub, Finset.mul_sum]
      ring
    map_eq_zero_of_eq' := fun v i j hv hij => by
      have hswap : ∀ w, Function.update v j w = Function.update v i w ∘ Equiv.swap i j := by
        intro w
        rw [Function.update_comp_equiv, Equiv.symm_swap, Equiv.swap_apply_left]
        congr 1
        funext l
        rw [Function.comp_apply, Equiv.swap_apply_def]
        split_ifs with h1 h2
        · rw [h1, hv]
        · rw [h2, hv]
        · rfl
      simp only [L]
      rw [ω.map_eq_zero_of_eq v hv hij, map_zero, zero_sub, neg_eq_zero,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩),
        Finset.sum_eq_zero fun l hl => ω.map_eq_zero_of_eq _ (i := i) (j := j)
          (by rw [Function.update_of_ne
              (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)).symm,
            Function.update_of_ne (Finset.ne_of_mem_erase hl).symm, hv]) hij,
        hswap, ω.map_swap _ hij, hv, add_zero, add_neg_cancel] }

lemma alternatingDerivative_apply {A : Type*} [CommRing A] {V : Type*} [AddCommGroup V]
    [Module A V] {m : ℕ} (D : A →+ A) (hD) (b : V →+ V) (hb) (ω : V [⋀^Fin m]→ₗ[A] A)
    (v : Fin m → V) :
    alternatingDerivative D hD b hb ω v =
      D (ω v) - ∑ j, ω (Function.update v j (b (v j))) := rfl

/-- The Lie derivative `v ↦ θ (ω v) - ∑ j, ω (v₁, …, [θ, v_j], …)` of an alternating form. -/
def lieForm (θ : vectorFields X W)
    (ω : vectorFields X W [⋀^Fin n]→ₗ[Γ(X.left, W)] Γ(X.left, W)) :
    vectorFields X W [⋀^Fin n]→ₗ[Γ(X.left, W)] Γ(X.left, W) :=
  alternatingDerivative (vectorFieldApply θ).toAddMonoidHom (vectorFieldApply_mul θ)
    (AddMonoidHom.mk' (vectorFieldBracket θ) (vectorFieldBracket_add θ))
    (fun a v => vectorFieldBracket_smul θ v a) ω

lemma lieForm_apply (θ : vectorFields X W)
    (ω : vectorFields X W [⋀^Fin n]→ₗ[Γ(X.left, W)] Γ(X.left, W))
    (v : Fin n → vectorFields X W) :
    lieForm θ ω v = vectorFieldApply θ (ω v) -
      ∑ j, ω (Function.update v j (vectorFieldBracket θ (v j))) :=
  alternatingDerivative_apply _ _ _ _ ω v

end Lie

lemma restrictVectorField_bracket {W W' : X.left.Opens} (h : W' ≤ W) (θ v : vectorFields X W) :
    restrictVectorField h (vectorFieldBracket θ v) =
      vectorFieldBracket (restrictVectorField h θ) (restrictVectorField h v) :=
  Subtype.ext (Subtype.ext (funext fun _ => rfl))

lemma restrictSections_vectorFieldApply {W W' : X.left.Opens} (h : W' ≤ W)
    (θ : vectorFields X W) (a : Γ(X.left, W)) :
    restrictSections X h (vectorFieldApply θ a) =
      vectorFieldApply (restrictVectorField h θ) (restrictSections X h a) :=
  θ.1.2.1 ⟨W, le_rfl⟩ ⟨W', h⟩ h a

lemma restrictVectorField_trans {W W' W'' : X.left.Opens} (h : W' ≤ W) (h' : W'' ≤ W')
    (θ : vectorFields X W) :
    restrictVectorField h' (restrictVectorField h θ) = restrictVectorField (h'.trans h) θ := rfl

lemma map_alternatingDerivative {A A' : Type*} [CommRing A] [CommRing A'] {V V' : Type*}
    [AddCommGroup V] [Module A V] [AddCommGroup V'] [Module A' V'] {m : ℕ}
    (D : A →+ A) (hD) (b : V →+ V) (hb) (ω : V [⋀^Fin m]→ₗ[A] A)
    (D' : A' →+ A') (hD') (b' : V' →+ V') (hb') (ω' : V' [⋀^Fin m]→ₗ[A'] A')
    (r : A →+ A') (g : V → V') (hrD : ∀ a, r (D a) = D' (r a)) (hgb : ∀ v, g (b v) = b' (g v))
    (hω : ∀ v, r (ω v) = ω' fun j => g (v j)) (v : Fin m → V) :
    r (alternatingDerivative D hD b hb ω v) =
      alternatingDerivative D' hD' b' hb' ω' fun j => g (v j) := by
  rw [alternatingDerivative_apply, alternatingDerivative_apply, map_sub, map_sum, hrD, hω]
  refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
  rw [hω]
  refine congrArg ω' (funext fun l => ?_)
  rcases eq_or_ne l j with rfl | hl
  · rw [Function.update_self, Function.update_self, hgb]
  · rw [Function.update_of_ne hl, Function.update_of_ne hl]

lemma restrictSections_lieForm {W W' : X.left.Opens} (h : W' ≤ W) {n : ℕ}
    (θ : vectorFields X W) (ω : vectorFields X W [⋀^Fin n]→ₗ[Γ(X.left, W)] Γ(X.left, W))
    (ω' : vectorFields X W' [⋀^Fin n]→ₗ[Γ(X.left, W')] Γ(X.left, W'))
    (hω : ∀ v, restrictSections X h (ω v) = ω' fun j => restrictVectorField h (v j))
    (v : Fin n → vectorFields X W) :
    restrictSections X h (lieForm θ ω v) =
      lieForm (restrictVectorField h θ) ω' fun j => restrictVectorField h (v j) :=
  map_alternatingDerivative _ _ _ _ ω _ _ _ _ ω'
    (restrictSections X h).toRingHom.toAddMonoidHom (restrictVectorField h)
    (restrictSections_vectorFieldApply h θ) (restrictVectorField_bracket h θ) hω v

/-- The restriction of a vector field on `U` to an open of dimension `n` inside `U`. -/
abbrev restrictToPart (θ : vectorFields X U) {n : ℕ}
    (W : {W : X.left.Opens // W ≤ U ⊓ dimensionLocus X n}) : vectorFields X W.1 :=
  restrictVectorField (W.2.trans inf_le_left) θ

lemma lieForm_mem (θ : vectorFields X U) (η : TopForm X U) :
    (fun i : FormIndex X U => lieForm (restrictToPart θ i.2) (η.1 i)) ∈ topForms X U :=
  fun n W W' h v => (restrictSections_lieForm h (restrictToPart θ W) (η.1 ⟨n, W⟩) (η.1 ⟨n, W'⟩)
    (η.2 n W W' h) v).trans
      (congrArg (fun t => lieForm t (η.1 ⟨n, W'⟩) fun j => restrictVectorField h (v j))
        (restrictVectorField_trans (W.2.trans inf_le_left) h θ))

/-- The Lie derivative of a top form along a vector field.
Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Mustaţă, D-modules and singularities, Definition 3.55 and Remark 3.56; Robbin–Salamon,
Introduction to Differential Topology, Definition 5.3.1; Freed, Differential geometry -/
def TopForm.lieDerivative (θ : vectorFields X U) (η : TopForm X U) : TopForm X U :=
  ⟨fun i => lieForm (restrictToPart θ i.2) (η.1 i), lieForm_mem θ η⟩

end ClassicalLanglands
