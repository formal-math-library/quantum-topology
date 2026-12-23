import Canon.CategoryTheory.Monoidal.BimoduleStructure
import Canon.Lemmas.Monoidal.ModuleMonObj
import Canon.Lemmas.Monoidal.TypesMonObj
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Data.Int.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Tests for bimodule structures over two monoid objects

The link with Mathlib: a bimodule structure on an object is the same thing as a bundled bimodule
object `Bimod`.  Examples in any monoidal category: a monoid object over itself, and the product
`R ⊗ R'`.  Properties: the unit object acts through the unitors, so that an `(R, 𝟙)`-bimodule
structure is a left `R`-module structure and every object has exactly one `(𝟙, 𝟙)`-bimodule
structure.  In the category of sets the notion is evaluated: for monoids `A` and `B` a bimodule
structure on a set is a pair of commuting left and right monoid actions, equivalently one left
action of the monoid `A × Bᵐᵒᵖ`; the maps `T → S` form a bimodule over the self-maps of `S` and
of `T`; left multiplication on both sides is a bimodule structure only for a commutative monoid;
maps that break the unit law or the associativity of one of the two actions are not the actions
of a bimodule structure.  In the category of modules over a commutative ring `k` the notion is
evaluated as well: for `k`-algebras `A` and `B` a bimodule structure on a `k`-module is a pair of
commuting `k`-bilinear left and right actions, equivalently one left action of the algebra
`A ⊗[k] Bᵐᵒᵖ`; rectangular matrices form a bimodule over the square matrices of the two sizes;
the zero map is not an action on a nonzero module.
-/

namespace CategoryTheory.BimoduleStructure

universe v u

open MonoidalCategory MonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-! ### The link with Mathlib's bimodule objects -/

/-- The bundled bimodule object of a bimodule structure. -/
def toBimod {R R' M : C} [MonObj R] [MonObj R'] (s : BimoduleStructure R R' M) :
    Bimod (Mon.mk R) (Mon.mk R') where
  X := M
  actLeft := s.actLeft
  one_actLeft := s.one_actLeft
  left_assoc := s.mul_actLeft
  actRight := s.actRight
  actRight_one := s.actRight_one
  right_assoc := s.actRight_mul
  middle_assoc := s.actLeft_actRight

/-- The bimodule structure on the underlying object of a bundled bimodule object. -/
def ofBimod {A B : Mon C} (P : Bimod A B) : BimoduleStructure A.X B.X P.X where
  actLeft := P.actLeft
  actRight := P.actRight
  one_actLeft := P.one_actLeft
  mul_actLeft := P.left_assoc
  actRight_one := P.actRight_one
  actRight_mul := P.right_assoc
  actLeft_actRight := P.middle_assoc

/-- An object with an `(R, R')`-bimodule structure is the same thing as a bimodule object of
Mathlib over the monoid objects `R` and `R'`. -/
def sigmaEquivBimod (R R' : C) [MonObj R] [MonObj R'] :
    (Σ M : C, BimoduleStructure R R' M) ≃ Bimod (Mon.mk R) (Mon.mk R') where
  toFun p := p.2.toBimod
  invFun P := ⟨P.X, ofBimod P⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### Examples in any monoidal category -/

/-- A monoid object is a bimodule over itself, through its multiplication on both sides. -/
def regular (R : C) [MonObj R] : BimoduleStructure R R R where
  actLeft := μ[R]
  actRight := μ[R]
  one_actLeft := MonObj.one_mul R
  mul_actLeft := MonObj.mul_assoc R
  actRight_one := MonObj.mul_one R
  actRight_mul := by simp
  actLeft_actRight := MonObj.mul_assoc R

/-- The regular bimodule structure is the regular bimodule object of Mathlib. -/
theorem toBimod_regular (R : C) [MonObj R] : (regular R).toBimod = Bimod.regular (Mon.mk R) :=
  rfl

/-- The product `R ⊗ R'` is an `(R, R')`-bimodule, `R` multiplying the first factor on the left
and `R'` the second factor on the right. -/
def tensor (R R' : C) [MonObj R] [MonObj R'] : BimoduleStructure R R' (R ⊗ R') where
  actLeft := (α_ R R R').inv ≫ μ[R] ▷ R'
  actRight := (α_ R R' R').hom ≫ R ◁ μ[R']
  one_actLeft := by
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.one_mul]
    simp
  mul_actLeft := by
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.mul_assoc]
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    rw [associator_inv_naturality_middle_assoc]
    monoidal
  actRight_one := by
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp, MonObj.mul_one]
    simp
  actRight_mul := by
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp, MonObj.mul_assoc_flip]
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    rw [associator_naturality_middle_assoc]
    monoidal
  actLeft_actRight := by
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    rw [associator_naturality_left_assoc, ← whisker_exchange, associator_inv_naturality_right_assoc]
    monoidal

/-! ### The unit object acts through the unitors -/

/-- In a bimodule over the unit object on the right, the right action is the right unitor. -/
theorem actRight_eq_rightUnitor {R M : C} [MonObj R] (s : BimoduleStructure R (𝟙_ C) M) :
    s.actRight = (ρ_ M).hom := by
  simpa using s.actRight_one

/-- In a bimodule over the unit object on the left, the left action is the left unitor. -/
theorem actLeft_eq_leftUnitor {R' M : C} [MonObj R'] (s : BimoduleStructure (𝟙_ C) R' M) :
    s.actLeft = (λ_ M).hom := by
  simpa using s.one_actLeft

/-- A left module structure, with the right unitor as right action, is a bimodule structure over
the unit object on the right. -/
def ofLeftAction {R M : C} [MonObj R] (l : R ⊗ M ⟶ M) (h₁ : η[R] ▷ M ≫ l = (λ_ M).hom)
    (h₂ : μ[R] ▷ M ≫ l = (α_ R R M).hom ≫ R ◁ l ≫ l) : BimoduleStructure R (𝟙_ C) M where
  actLeft := l
  actRight := (ρ_ M).hom
  one_actLeft := h₁
  mul_actLeft := h₂
  actRight_one := by simp
  actRight_mul := by
    simp only [MonObj.mul_def, whiskerRight_id, Iso.hom_inv_id, Category.comp_id]
    monoidal
  actLeft_actRight := by simp

/-- An `(R, 𝟙)`-bimodule structure is a left `R`-module structure: a map `R ⊗ M ⟶ M` is the left
action of such a structure, which is then unique, exactly when it is unital and associative. -/
theorem existsUnique_actLeft_eq_iff {R M : C} [MonObj R] (l : R ⊗ M ⟶ M) :
    (∃! s : BimoduleStructure R (𝟙_ C) M, s.actLeft = l) ↔
      η[R] ▷ M ≫ l = (λ_ M).hom ∧ μ[R] ▷ M ≫ l = (α_ R R M).hom ≫ R ◁ l ≫ l := by
  constructor
  · rintro ⟨s, rfl, -⟩
    exact ⟨s.one_actLeft, s.mul_actLeft⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨ofLeftAction l h₁ h₂, rfl, fun s hs => ?_⟩
    have hr := actRight_eq_rightUnitor s
    cases s
    subst hs hr
    rfl

/-- Every object has exactly one bimodule structure over the unit object on both sides, with the
two unitors as actions. -/
theorem nonempty_unique_unit (M : C) :
    Nonempty (Unique (BimoduleStructure (𝟙_ C) (𝟙_ C) M)) := by
  refine ⟨⟨⟨ofLeftAction (λ_ M).hom (by simp) (by simp [MonObj.mul_def])⟩, fun s => ?_⟩⟩
  have hl := actLeft_eq_leftUnitor s
  have hr := actRight_eq_rightUnitor s
  cases s
  subst hl hr
  rfl

/-! ### Bimodules in the category of sets -/

section Types

attribute [local instance] typeMonObj

variable {A B X : Type u} [Monoid A] [Monoid B]

/-- In the category of sets, for monoids `A` and `B`, two maps `A × X → X` and `X × B → X` are
the actions of a bimodule structure on `X` exactly when the first is a left monoid action, the
second a right monoid action, and the two commute. -/
theorem exists_types_iff (l : A × X → X) (r : X × B → X) :
    (∃ s : BimoduleStructure A B X, s.actLeft = ↾l ∧ s.actRight = ↾r) ↔
      (∀ x, l (1, x) = x) ∧ (∀ a a' x, l (a * a', x) = l (a, l (a', x))) ∧
      (∀ x, r (x, 1) = x) ∧ (∀ x b b', r (x, b * b') = r (r (x, b), b')) ∧
      ∀ a x b, r (l (a, x), b) = l (a, r (x, b)) := by
  constructor
  · rintro ⟨s, hl, hr⟩
    refine ⟨fun x => ?_, fun a a' x => ?_, fun x => ?_, fun x b b' => ?_, fun a x b => ?_⟩
    · have h := types_congr_hom s.one_actLeft (PUnit.unit, x)
      rw [hl] at h
      simpa [types_tensorObj_def, types_tensorUnit_def, typeMonObj_one] using h
    · have h := types_congr_hom s.mul_actLeft ((a, a'), x)
      rw [hl] at h
      simpa [types_tensorObj_def, types_tensorUnit_def, typeMonObj_mul] using h
    · have h := types_congr_hom s.actRight_one (x, PUnit.unit)
      rw [hr] at h
      simpa [types_tensorObj_def, types_tensorUnit_def, typeMonObj_one] using h
    · have h := types_congr_hom s.actRight_mul (x, (b, b'))
      rw [hr] at h
      simpa [types_tensorObj_def, types_tensorUnit_def, typeMonObj_mul] using h
    · have h := types_congr_hom s.actLeft_actRight ((a, x), b)
      rw [hl, hr] at h
      simpa [types_tensorObj_def, types_tensorUnit_def] using h
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    refine ⟨{ actLeft := ↾l, actRight := ↾r, one_actLeft := ?_, mul_actLeft := ?_,
              actRight_one := ?_, actRight_mul := ?_, actLeft_actRight := ?_ }, rfl, rfl⟩
    · ext ⟨u, x⟩
      simpa [types_tensorObj_def, types_tensorUnit_def, typeMonObj_one] using h₁ x
    · ext ⟨⟨a, a'⟩, x⟩
      simpa [types_tensorObj_def, types_tensorUnit_def, typeMonObj_mul] using h₂ a a' x
    · ext ⟨x, u⟩
      simpa [types_tensorObj_def, types_tensorUnit_def, typeMonObj_one] using h₃ x
    · ext ⟨x, b, b'⟩
      simpa [types_tensorObj_def, types_tensorUnit_def, typeMonObj_mul] using h₄ x b b'
    · ext ⟨⟨a, x⟩, b⟩
      simpa [types_tensorObj_def, types_tensorUnit_def] using h₅ a x b

/-- In the category of sets, giving an `(A, B)`-bimodule structure on `X` amounts to giving a left
action of the monoid `A × Bᵐᵒᵖ` on `X`, that is, a monoid homomorphism from `A × Bᵐᵒᵖ` to the
self-maps of `X`: the two actions are its restrictions to the two factors. -/
theorem exists_types_iff_exists_monoidHom (l : A × X → X) (r : X × B → X) :
    (∃ s : BimoduleStructure A B X, s.actLeft = ↾l ∧ s.actRight = ↾r) ↔
      ∃ φ : A × Bᵐᵒᵖ →* Function.End X,
        (∀ a x, φ (a, 1) x = l (a, x)) ∧ ∀ b x, φ (1, MulOpposite.op b) x = r (x, b) := by
  rw [exists_types_iff]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    refine ⟨{ toFun := fun p x => l (p.1, r (x, p.2.unop)), map_one' := ?_, map_mul' := ?_ },
      fun a x => ?_, fun b x => ?_⟩
    · funext x
      change l ((1 : A × Bᵐᵒᵖ).1, r (x, (1 : A × Bᵐᵒᵖ).2.unop)) = x
      simp [h₁, h₃]
    · intro p q
      funext x
      change l ((p * q).1, r (x, (p * q).2.unop)) = l (p.1, r (l (q.1, r (x, q.2.unop)), p.2.unop))
      rw [h₅, Prod.fst_mul, Prod.snd_mul, MulOpposite.unop_mul, h₂, h₄]
    · change l (a, r (x, (1 : Bᵐᵒᵖ).unop)) = l (a, x)
      simp [h₃]
    · change l (1, r (x, (MulOpposite.op b).unop)) = r (x, b)
      simp [h₁]
  · rintro ⟨φ, hl, hr⟩
    have hone : ∀ x, φ 1 x = x := fun x => by rw [map_one]; rfl
    have hmul : ∀ p q x, φ (p * q) x = φ p (φ q x) := fun p q x => by rw [map_mul]; rfl
    refine ⟨fun x => ?_, fun a a' x => ?_, fun x => ?_, fun x b b' => ?_, fun a x b => ?_⟩
    · rw [← hl]
      exact hone x
    · rw [← hl, ← hl, ← hl, ← hmul]
      simp
    · rw [← hr]
      exact hone x
    · rw [← hr, ← hr, ← hr, ← hmul]
      simp
    · rw [← hl, ← hr, ← hr, ← hl, ← hmul, ← hmul]
      simp

/-- An example in sets: the maps `T → S` form a bimodule over the self-maps of `S`, composed
after a map, and the self-maps of `T`, composed before it. -/
theorem exists_types_comp (S T : Type u) :
    ∃ s : BimoduleStructure (Function.End S) (Function.End T) (T → S),
      s.actLeft = ↾(fun p : Function.End S × (T → S) => p.1 ∘ p.2) ∧
      s.actRight = ↾(fun p : (T → S) × Function.End T => p.1 ∘ p.2) :=
  (exists_types_iff _ _).2 ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ => rfl⟩

/-- Left multiplication by `A`, taken as the left action and, through the opposite monoid, as the
right action, is a bimodule structure on `A` exactly when `A` is commutative: only then do the
two actions commute. -/
theorem exists_types_mul_unop_iff (A : Type u) [Monoid A] :
    (∃ s : BimoduleStructure A Aᵐᵒᵖ A, s.actLeft = ↾(fun p : A × A => p.1 * p.2) ∧
      s.actRight = ↾(fun p : A × Aᵐᵒᵖ => p.2.unop * p.1)) ↔ ∀ a b : A, a * b = b * a := by
  rw [exists_types_iff]
  constructor
  · rintro ⟨-, -, -, -, h⟩ a b
    simpa using (h a 1 (MulOpposite.op b)).symm
  · intro h
    refine ⟨fun x => _root_.one_mul x, fun a a' x => _root_.mul_assoc a a' x, fun x => by simp,
      fun x b b' => by simp [_root_.mul_assoc], fun a x b => ?_⟩
    simp only
    rw [← _root_.mul_assoc, h b.unop a, _root_.mul_assoc]

/-- A non-example: on the permutations of three points, left multiplication on both sides is not
a bimodule structure, since two transpositions do not commute. -/
theorem not_exists_types_perm :
    ¬ ∃ s : BimoduleStructure (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3))ᵐᵒᵖ (Equiv.Perm (Fin 3)),
      s.actLeft = ↾(fun p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) => p.1 * p.2) ∧
      s.actRight = ↾(fun p : Equiv.Perm (Fin 3) × (Equiv.Perm (Fin 3))ᵐᵒᵖ => p.2.unop * p.1) := by
  rw [exists_types_mul_unop_iff]
  intro h
  exact absurd (h (Equiv.swap 0 1) (Equiv.swap 1 2)) (by decide)

/-- A non-example: a constant map is not the right action of a bimodule structure on the two
truth values, since the unit of `B` would not act as the identity. -/
theorem not_exists_types_const_right (A B : Type) [Monoid A] [Monoid B] :
    ¬ ∃ s : BimoduleStructure A B Bool, s.actLeft = ↾(fun p : A × Bool => p.2) ∧
      s.actRight = ↾(fun _ : Bool × B => false) := by
  rw [exists_types_iff]
  rintro ⟨-, -, h, -⟩
  exact absurd (h true) (by decide)

/-- A non-example: a constant map is not the left action of a bimodule structure on the two
truth values, since the unit of `A` would not act as the identity. -/
theorem not_exists_types_const_left (A B : Type) [Monoid A] [Monoid B] :
    ¬ ∃ s : BimoduleStructure A B Bool, s.actLeft = ↾(fun _ : A × Bool => false) ∧
      s.actRight = ↾(fun p : Bool × B => p.1) := by
  rw [exists_types_iff]
  rintro ⟨h, -⟩
  exact absurd (h true) (by decide)

/-- A non-example: for the integers under multiplication, the map `(a, x) ↦ a + x - 1` fixes
every `x` at `a = 1`, but is not the left action of a bimodule structure on the integers, since
acting by `2 * 2` differs from acting by `2` twice. -/
theorem not_exists_types_add_sub_one_left (B : Type) [Monoid B] :
    ¬ ∃ s : BimoduleStructure ℤ B ℤ, s.actLeft = ↾(fun p : ℤ × ℤ => p.1 + p.2 - 1) ∧
      s.actRight = ↾(fun p : ℤ × B => p.1) := by
  rw [exists_types_iff]
  rintro ⟨-, h, -⟩
  exact absurd (h 2 2 0) (by decide)

/-- A non-example: in the same way the map `(x, b) ↦ x + b - 1` is not the right action of a
bimodule structure on the integers over the integers under multiplication. -/
theorem not_exists_types_add_sub_one_right (A : Type) [Monoid A] :
    ¬ ∃ s : BimoduleStructure A ℤ ℤ, s.actLeft = ↾(fun p : A × ℤ => p.2) ∧
      s.actRight = ↾(fun p : ℤ × ℤ => p.1 + p.2 - 1) := by
  rw [exists_types_iff]
  rintro ⟨-, -, -, h, -⟩
  exact absurd (h 0 2 2) (by decide)

end Types

/-! ### Bimodules over algebras in the category of modules -/

section Module

open scoped TensorProduct

attribute [local instance] moduleMonObj

variable (k : Type u) [CommRing k] (A B : Type u) [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  (N : Type u) [AddCommGroup N] [Module k N]

open ModuleCat.MonoidalCategory in
/-- Modules over a commutative ring `k`: for `k`-algebras `A` and `B`, bilinear maps `l` and `r`
are the actions of a bimodule structure on a `k`-module exactly when `l` is a left action of `A`,
`r` is a right action of `B`, and the two commute. -/
theorem exists_moduleCat_iff (l : A →ₗ[k] N →ₗ[k] N) (r : N →ₗ[k] B →ₗ[k] N) :
    (∃ s : BimoduleStructure (ModuleCat.of k A) (ModuleCat.of k B) (ModuleCat.of k N),
      s.actLeft = ModuleCat.ofHom (TensorProduct.lift l) ∧
        s.actRight = ModuleCat.ofHom (TensorProduct.lift r)) ↔
    (∀ n, l 1 n = n) ∧ (∀ a b n, l (a * b) n = l a (l b n)) ∧ (∀ n, r n 1 = n) ∧
      (∀ n b c, r n (b * c) = r (r n b) c) ∧ ∀ a n b, r (l a n) b = l a (r n b) := by
  constructor
  · rintro ⟨⟨_, _, h1, h2, h3, h4, h5⟩, rfl, rfl⟩
    refine ⟨fun n => ?_, fun a b n => ?_, fun n => ?_, fun n b c => ?_, fun a n b => ?_⟩
    · have h : l (algebraMap k A 1) n = (1 : k) • n :=
        congrArg (fun f => f.hom ((1 : k) ⊗ₜ[k] n)) h1
      simpa using h
    · exact congrArg (fun f => f.hom ((a ⊗ₜ[k] b) ⊗ₜ[k] n)) h2
    · have h : r n (algebraMap k B 1) = (1 : k) • n :=
        congrArg (fun f => f.hom (n ⊗ₜ[k] (1 : k))) h3
      simpa using h
    · exact congrArg (fun f => f.hom (n ⊗ₜ[k] (b ⊗ₜ[k] c))) h4
    · exact congrArg (fun f => f.hom ((a ⊗ₜ[k] n) ⊗ₜ[k] b)) h5
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨{ actLeft := ModuleCat.ofHom (TensorProduct.lift l)
              actRight := ModuleCat.ofHom (TensorProduct.lift r)
              one_actLeft := ?_
              mul_actLeft := ?_
              actRight_one := ?_
              actRight_mul := ?_
              actLeft_actRight := ?_ }, rfl, rfl⟩
    · refine tensor_ext fun c n => ?_
      change l (algebraMap k A c) n = c • n
      simp [Algebra.algebraMap_eq_smul_one, h1]
    · exact tensor_ext₃' fun a b n => h2 a b n
    · refine tensor_ext fun n c => ?_
      change r n (algebraMap k B c) = c • n
      simp [Algebra.algebraMap_eq_smul_one, h3]
    · exact tensor_ext₃ fun n b c => h4 n b c
    · exact tensor_ext₃' fun a n b => h5 a n b

/-- Modules over a commutative ring `k`: giving an `(A, B)`-bimodule structure on a `k`-module
amounts to giving a left action of the `k`-algebra `A ⊗[k] Bᵐᵒᵖ` on it, that is, a homomorphism
of `k`-algebras from `A ⊗[k] Bᵐᵒᵖ` to the `k`-linear endomorphisms: the two actions are its
restrictions to the two factors. -/
theorem exists_moduleCat_iff_exists_algHom (l : A →ₗ[k] N →ₗ[k] N) (r : N →ₗ[k] B →ₗ[k] N) :
    (∃ s : BimoduleStructure (ModuleCat.of k A) (ModuleCat.of k B) (ModuleCat.of k N),
      s.actLeft = ModuleCat.ofHom (TensorProduct.lift l) ∧
        s.actRight = ModuleCat.ofHom (TensorProduct.lift r)) ↔
    ∃ φ : A ⊗[k] Bᵐᵒᵖ →ₐ[k] Module.End k N,
      (∀ a n, φ (a ⊗ₜ[k] 1) n = l a n) ∧ ∀ b n, φ (1 ⊗ₜ[k] MulOpposite.op b) n = r n b := by
  rw [exists_moduleCat_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    let f : A →ₐ[k] Module.End k N :=
      AlgHom.ofLinearMap l (LinearMap.ext h1) fun a b => LinearMap.ext (h2 a b)
    let g : Bᵐᵒᵖ →ₐ[k] Module.End k N :=
      AlgHom.ofLinearMap (r.flip ∘ₗ (MulOpposite.opLinearEquiv k).symm.toLinearMap)
        (LinearMap.ext h3) fun b c => LinearMap.ext fun n => h4 n c.unop b.unop
    have hfg : ∀ a b, Commute (f a) (g b) := fun a b =>
      show f a * g b = g b * f a from LinearMap.ext fun n => (h5 a n b.unop).symm
    refine ⟨Algebra.TensorProduct.lift f g hfg, fun a n => ?_, fun b n => ?_⟩
    · rw [Algebra.TensorProduct.lift_tmul, map_one, _root_.mul_one]
      rfl
    · rw [Algebra.TensorProduct.lift_tmul, map_one, _root_.one_mul]
      rfl
  · rintro ⟨φ, hl, hr⟩
    have hmul : ∀ x y n, φ (x * y) n = φ x (φ y n) := fun x y n => by rw [map_mul]; rfl
    refine ⟨fun n => ?_, fun a b n => ?_, fun n => ?_, fun n b c => ?_, fun a n b => ?_⟩
    · rw [← hl, ← Algebra.TensorProduct.one_def, map_one]
      rfl
    · rw [← hl, ← hl, ← hl, ← hmul, Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one]
    · rw [← hr, MulOpposite.op_one, ← Algebra.TensorProduct.one_def, map_one]
      rfl
    · rw [← hr, ← hr, ← hr, ← hmul, Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one,
        MulOpposite.op_mul]
    · rw [← hl, ← hr, ← hr, ← hl, ← hmul, ← hmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, _root_.one_mul, _root_.mul_one, _root_.one_mul, _root_.mul_one]

/-- Rectangular matrices: the `p × q` matrices over `k` carry a bimodule structure over the
`p × p` matrices on the left and the `q × q` matrices on the right, both acting by matrix
multiplication. -/
theorem exists_moduleCat_matrix (p q : ℕ) :
    ∃ s : BimoduleStructure (ModuleCat.of k (Matrix (Fin p) (Fin p) k))
        (ModuleCat.of k (Matrix (Fin q) (Fin q) k)) (ModuleCat.of k (Matrix (Fin p) (Fin q) k)),
      (∀ (a : Matrix (Fin p) (Fin p) k) (x : Matrix (Fin p) (Fin q) k),
          s.actLeft.hom (a ⊗ₜ[k] x) = a * x) ∧
        ∀ (x : Matrix (Fin p) (Fin q) k) (b : Matrix (Fin q) (Fin q) k),
          s.actRight.hom (x ⊗ₜ[k] b) = x * b := by
  obtain ⟨s, hl, hr⟩ := (exists_moduleCat_iff k (Matrix (Fin p) (Fin p) k)
    (Matrix (Fin q) (Fin q) k) (Matrix (Fin p) (Fin q) k)
    (LinearMap.mk₂ k (fun a x => a * x) Matrix.add_mul (fun c a x => Matrix.smul_mul c a x)
      Matrix.mul_add fun c a x => Matrix.mul_smul a c x)
    (LinearMap.mk₂ k (fun x b => x * b) Matrix.add_mul (fun c x b => Matrix.smul_mul c x b)
      Matrix.mul_add fun c x b => Matrix.mul_smul x c b)).2
    ⟨Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_one, fun x b c => (Matrix.mul_assoc x b c).symm,
      fun a x b => Matrix.mul_assoc a x b⟩
  exact ⟨s, fun a x => by rw [hl]; rfl, fun x b => by rw [hr]; rfl⟩

/-- The zero map is not the left action of a bimodule structure on a nonzero module. -/
theorem not_exists_moduleCat_actLeft_eq_zero [Nontrivial N] :
    ¬∃ s : BimoduleStructure (ModuleCat.of k A) (ModuleCat.of k B) (ModuleCat.of k N),
      s.actLeft = 0 := by
  rintro ⟨⟨_, _, h1, -, -, -, -⟩, rfl⟩
  obtain ⟨n, hn⟩ := exists_ne (0 : N)
  have h : (0 : N) = (1 : k) • n := congrArg (fun f => f.hom ((1 : k) ⊗ₜ[k] n)) h1
  exact hn (by simpa using h.symm)

end Module

end CategoryTheory.BimoduleStructure
