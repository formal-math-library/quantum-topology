/-
The split Grothendieck ring of a graded additive 2-category.
-/
import Canon.Bicategory.Preadditive
import Canon.CategoryTheory.Preadditive.GradedSplitGrothendieck
import Canon.Lemmas.CategoryTheory.GradedSplitGrothendieck
import Mathlib.Algebra.DirectSum.Module
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# The split Grothendieck ring of a graded additive 2-category

Let `B` be a bicategory whose hom categories `a ⟶ b` are additive and carry grading shifts
`f ↦ f{s}`, `s ∈ ℤ`, such that composition of 1-morphisms is additive in each variable and
commutes with the shifts up to isomorphism: in the source, the graded additive 2-category `U̇`
that categorifies the idempotented quantum group.  Each hom category has its split Grothendieck
group `K₀(a ⟶ b)`, a module over the Laurent polynomials `ℤ[q, q⁻¹]`
(`CategoryTheory.GradedSplitGrothendieckGroup`).  The split Grothendieck ring of `B` is the
direct sum of these modules over all pairs of objects, with the multiplication induced by the
composition of 1-morphisms: `[f] [g] = [f ∘ g]` when `f ∘ g` is defined and `[f] [g] = 0`
otherwise.

## Main definitions

* `CategoryTheory.Bicategory.CompCommShift B`: composition commutes with the grading shifts up
  to isomorphism.
* `CategoryTheory.Bicategory.GradedSplitGrothendieckRing B`: the direct sum of the modules
  `K₀(a ⟶ b)`.
* `CategoryTheory.Bicategory.GradedSplitGrothendieckRing.of f`: the class `[f]` of a
  1-morphism.
* `CategoryTheory.Bicategory.GradedSplitGrothendieckRing.nonUnitalRing B`: the ring structure.
  The ring has no unit when `B` has infinitely many objects with non-zero identity classes.
-/

namespace CategoryTheory.Bicategory

open Limits LaurentPolynomial

universe w v u

/-- Composition of 1-morphisms of the bicategory `B` commutes with the grading shifts of its hom
categories up to isomorphism: `f{s} ≫ g ≅ (f ≫ g){s} ≅ f ≫ g{s}`.  Only the existence of the
isomorphisms is asked. -/
def CompCommShift (B : Type u) [Bicategory.{w, v} B] [∀ a b : B, HasShift (a ⟶ b) ℤ] : Prop :=
  ∀ ⦃a b c : B⦄ (f : a ⟶ b) (g : b ⟶ c) (s : ℤ),
    Nonempty (f⟦s⟧ ≫ g ≅ (f ≫ g)⟦s⟧) ∧ Nonempty (f ≫ g⟦s⟧ ≅ (f ≫ g)⟦s⟧)

variable (B : Type u) [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, HasBinaryBiproducts (a ⟶ b)] [∀ a b : B, HasShift (a ⟶ b) ℤ]

/-- The module under the split Grothendieck ring of the bicategory `B`: the direct sum, over all
pairs `(a, b)` of objects of `B`, of the split Grothendieck groups `K₀(a ⟶ b)` of the hom
categories, which are modules over the Laurent polynomials `ℤ[q, q⁻¹]`. -/
def GradedSplitGrothendieckRing : Type (max u v) :=
  DirectSum (B × B) fun p => GradedSplitGrothendieckGroup (p.1 ⟶ p.2)

namespace GradedSplitGrothendieckRing

noncomputable instance : AddCommGroup (GradedSplitGrothendieckRing B) :=
  inferInstanceAs (AddCommGroup (DirectSum (B × B) fun p =>
    GradedSplitGrothendieckGroup (p.1 ⟶ p.2)))

noncomputable instance : Module ℤ[T;T⁻¹] (GradedSplitGrothendieckRing B) :=
  inferInstanceAs (Module ℤ[T;T⁻¹] (DirectSum (B × B) fun p =>
    GradedSplitGrothendieckGroup (p.1 ⟶ p.2)))

variable {B}

open Classical in
/-- The inclusion of the summand `K₀(a ⟶ b)` into the direct sum. -/
noncomputable def ι (a b : B) :
    GradedSplitGrothendieckGroup (a ⟶ b) →ₗ[ℤ[T;T⁻¹]] GradedSplitGrothendieckRing B :=
  DirectSum.lof ℤ[T;T⁻¹] (B × B) (fun p => GradedSplitGrothendieckGroup (p.1 ⟶ p.2)) (a, b)

/-- The class `[f]` of a 1-morphism `f : a ⟶ b` in the split Grothendieck ring: its class in
`K₀(a ⟶ b)`, in the summand of the pair `(a, b)`. -/
noncomputable def of {a b : B} (f : a ⟶ b) : GradedSplitGrothendieckRing B :=
  ι a b (GradedSplitGrothendieckGroup.of f)

section Composition

variable [LocallyPreadditive B] [Fact (CompCommShift B)] {a b c : B}

omit [Fact (CompCommShift B)] in
/-- The class of `f ≫ g` is additive in `g`. -/
theorem of_comp_eq_add_of_iso_right (f : a ⟶ b) {g g₁ g₂ : b ⟶ c} (e : g ≅ g₁ ⊞ g₂) :
    GradedSplitGrothendieckGroup.of (f ≫ g) =
      GradedSplitGrothendieckGroup.of (f ≫ g₁) + GradedSplitGrothendieckGroup.of (f ≫ g₂) := by
  have : (precomp c f).Additive := ⟨LocallyPreadditive.whiskerLeft_add f _ _⟩
  have := preservesBinaryBiproducts_of_preservesBiproducts (precomp c f)
  exact GradedSplitGrothendieckGroup.of_eq_add_of_iso
    (whiskerLeftIso f e ≪≫ (precomp c f).mapBiprod g₁ g₂)

omit [Fact (CompCommShift B)] in
/-- The class of `f ≫ g` is additive in `f`. -/
theorem of_comp_eq_add_of_iso_left {f f₁ f₂ : a ⟶ b} (e : f ≅ f₁ ⊞ f₂) (g : b ⟶ c) :
    GradedSplitGrothendieckGroup.of (f ≫ g) =
      GradedSplitGrothendieckGroup.of (f₁ ≫ g) + GradedSplitGrothendieckGroup.of (f₂ ≫ g) := by
  have : (postcomp a g).Additive := ⟨fun {_ _} {_ _} => LocallyPreadditive.add_whiskerRight _ _ g⟩
  have := preservesBinaryBiproducts_of_preservesBiproducts (postcomp a g)
  exact GradedSplitGrothendieckGroup.of_eq_add_of_iso
    (whiskerRightIso e g ≪≫ (postcomp a g).mapBiprod f₁ f₂)

omit [LocallyPreadditive B] in
/-- The class of `f ≫ g{s}` is `qˢ` times the class of `f ≫ g`. -/
theorem of_comp_shift (f : a ⟶ b) (g : b ⟶ c) (s : ℤ) :
    GradedSplitGrothendieckGroup.of (f ≫ g⟦s⟧) =
      (T s : ℤ[T;T⁻¹]) • GradedSplitGrothendieckGroup.of (f ≫ g) := by
  obtain ⟨e⟩ := ((Fact.out : CompCommShift B) f g s).2
  rw [GradedSplitGrothendieckGroup.of_eq_of_iso e, GradedSplitGrothendieckGroup.of_shift]

omit [LocallyPreadditive B] in
/-- The class of `f{s} ≫ g` is `qˢ` times the class of `f ≫ g`. -/
theorem of_shift_comp (f : a ⟶ b) (g : b ⟶ c) (s : ℤ) :
    GradedSplitGrothendieckGroup.of (f⟦s⟧ ≫ g) =
      (T s : ℤ[T;T⁻¹]) • GradedSplitGrothendieckGroup.of (f ≫ g) := by
  obtain ⟨e⟩ := ((Fact.out : CompCommShift B) f g s).1
  rw [GradedSplitGrothendieckGroup.of_eq_of_iso e, GradedSplitGrothendieckGroup.of_shift]

/-- Composition with a 1-morphism `f : a ⟶ b` on classes: the linear map
`K₀(b ⟶ c) → K₀(a ⟶ c)` with `[g] ↦ [f ≫ g]`. -/
noncomputable def compLeft (f : a ⟶ b) (c : B) :
    GradedSplitGrothendieckGroup (b ⟶ c) →ₗ[ℤ[T;T⁻¹]] GradedSplitGrothendieckGroup (a ⟶ c) :=
  GradedSplitGrothendieckGroup.lift (fun g => GradedSplitGrothendieckGroup.of (f ≫ g))
    (fun _ _ _ e => of_comp_eq_add_of_iso_right f e) (of_comp_shift f)

/-- The value of `compLeft` on a class. -/
theorem compLeft_of (f : a ⟶ b) (g : b ⟶ c) :
    compLeft f c (GradedSplitGrothendieckGroup.of g) = GradedSplitGrothendieckGroup.of (f ≫ g) :=
  GradedSplitGrothendieckGroup.lift_of _ _ _ g

/-- `compLeft f` is additive in `f`. -/
theorem compLeft_eq_add_of_iso {f f₁ f₂ : a ⟶ b} (e : f ≅ f₁ ⊞ f₂) (c : B) :
    compLeft f c = compLeft f₁ c + compLeft f₂ c :=
  GradedSplitGrothendieckGroup.linearMap_ext fun g => by
    rw [LinearMap.add_apply, compLeft_of, compLeft_of, compLeft_of,
      of_comp_eq_add_of_iso_left e g]

/-- `compLeft (f{s})` is `qˢ` times `compLeft f`. -/
theorem compLeft_shift (f : a ⟶ b) (s : ℤ) (c : B) :
    compLeft (f⟦s⟧) c = (T s : ℤ[T;T⁻¹]) • compLeft f c :=
  GradedSplitGrothendieckGroup.linearMap_ext fun g => by
    rw [LinearMap.smul_apply, compLeft_of, compLeft_of, of_shift_comp]

variable (a b c) in
/-- Composition of 1-morphisms on classes: the bilinear map
`K₀(a ⟶ b) × K₀(b ⟶ c) → K₀(a ⟶ c)` with `([f], [g]) ↦ [f ≫ g]`. -/
noncomputable def comp : GradedSplitGrothendieckGroup (a ⟶ b) →ₗ[ℤ[T;T⁻¹]]
    GradedSplitGrothendieckGroup (b ⟶ c) →ₗ[ℤ[T;T⁻¹]] GradedSplitGrothendieckGroup (a ⟶ c) :=
  GradedSplitGrothendieckGroup.lift (fun f => compLeft f c)
    (fun _ _ _ e => compLeft_eq_add_of_iso e c) (fun f s => compLeft_shift f s c)

/-- The composite of two classes is the class of the composite. -/
theorem comp_of_of (f : a ⟶ b) (g : b ⟶ c) :
    comp a b c (GradedSplitGrothendieckGroup.of f) (GradedSplitGrothendieckGroup.of g) =
      GradedSplitGrothendieckGroup.of (f ≫ g) := by
  rw [comp, GradedSplitGrothendieckGroup.lift_of, compLeft_of]

/-- Composition of classes is associative. -/
theorem comp_assoc {d : B} (x : GradedSplitGrothendieckGroup (a ⟶ b))
    (y : GradedSplitGrothendieckGroup (b ⟶ c)) (z : GradedSplitGrothendieckGroup (c ⟶ d)) :
    comp a c d (comp a b c x y) z = comp a b d x (comp b c d y z) := by
  induction x using GradedSplitGrothendieckGroup.induction_on with
  | zero => simp
  | add x x' hx hx' => simp [hx, hx']
  | smul r x hx => simp [hx]
  | of f =>
    induction y using GradedSplitGrothendieckGroup.induction_on with
    | zero => simp
    | add y y' hy hy' => simp [hy, hy']
    | smul r y hy => simp [hy]
    | of g =>
      induction z using GradedSplitGrothendieckGroup.induction_on with
      | zero => simp
      | add z z' hz hz' => simp [hz, hz']
      | smul r z hz => simp [hz]
      | of h =>
        rw [comp_of_of, comp_of_of, comp_of_of, comp_of_of]
        exact GradedSplitGrothendieckGroup.of_eq_of_iso (α_ f g h)

open Classical in
/-- The product of a class `x` of 1-morphisms `c ⟶ d` and a class `y` of 1-morphisms `a ⟶ b`:
when `b = c` it is the composite class of `y` followed by `x`, in the summand of the pair
`(a, d)`; otherwise it is zero. -/
noncomputable def mulComponent (a b c d : B) : GradedSplitGrothendieckGroup (c ⟶ d) →ₗ[ℤ[T;T⁻¹]]
    GradedSplitGrothendieckGroup (a ⟶ b) →ₗ[ℤ[T;T⁻¹]] GradedSplitGrothendieckRing B :=
  if h : b = c then h ▸ (comp a b d).flip.compr₂ (ι a d) else 0

/-- The product of composable classes. -/
theorem mulComponent_self {d : B} (x : GradedSplitGrothendieckGroup (b ⟶ d))
    (y : GradedSplitGrothendieckGroup (a ⟶ b)) :
    mulComponent a b b d x y = ι a d (comp a b d y x) := by
  rw [mulComponent, dif_pos rfl]
  rfl

/-- The product of classes that are not composable is zero. -/
theorem mulComponent_of_ne {d : B} (h : b ≠ c) (x : GradedSplitGrothendieckGroup (c ⟶ d))
    (y : GradedSplitGrothendieckGroup (a ⟶ b)) : mulComponent a b c d x y = 0 := by
  rw [mulComponent, dif_neg h]
  rfl

variable (B) in
open Classical in
/-- The multiplication of the split Grothendieck ring, as a bilinear map over `ℤ[q, q⁻¹]`: on
the summands of the pairs `p` and `q` it is `mulComponent q.1 q.2 p.1 p.2`. -/
noncomputable def mulHom : GradedSplitGrothendieckRing B →ₗ[ℤ[T;T⁻¹]]
    GradedSplitGrothendieckRing B →ₗ[ℤ[T;T⁻¹]] GradedSplitGrothendieckRing B :=
  DirectSum.toModule ℤ[T;T⁻¹] (B × B) _ fun p =>
    (DirectSum.toModule ℤ[T;T⁻¹] (B × B) _ fun q => (mulComponent q.1 q.2 p.1 p.2).flip).flip

open Classical in
/-- The product of two elements of summands. -/
theorem mulHom_ι_ι {d : B} (x : GradedSplitGrothendieckGroup (c ⟶ d))
    (y : GradedSplitGrothendieckGroup (a ⟶ b)) :
    mulHom B (ι c d x) (ι a b y) = mulComponent a b c d x y := by
  have h₁ : mulHom B (ι c d x) = (DirectSum.toModule ℤ[T;T⁻¹] (B × B)
      (GradedSplitGrothendieckGroup (c ⟶ d) →ₗ[ℤ[T;T⁻¹]] GradedSplitGrothendieckRing B)
      fun q => (mulComponent q.1 q.2 c d).flip).flip x :=
    DirectSum.toModule_lof ℤ[T;T⁻¹]
      (M := fun p : B × B => GradedSplitGrothendieckGroup (p.1 ⟶ p.2)) (c, d) x
  have h₂ : (DirectSum.toModule ℤ[T;T⁻¹] (B × B)
      (GradedSplitGrothendieckGroup (c ⟶ d) →ₗ[ℤ[T;T⁻¹]] GradedSplitGrothendieckRing B)
      fun q => (mulComponent q.1 q.2 c d).flip) (ι a b y) = (mulComponent a b c d).flip y :=
    DirectSum.toModule_lof ℤ[T;T⁻¹]
      (M := fun p : B × B => GradedSplitGrothendieckGroup (p.1 ⟶ p.2)) (a, b) y
  exact (DFunLike.congr_fun h₁ (ι a b y)).trans (DFunLike.congr_fun h₂ x)

end Composition

open Classical in
/-- An induction principle for the direct sum: a property that holds for `0` and for the
elements of the summands and is preserved by sums holds for every element. -/
theorem induction_on {motive : GradedSplitGrothendieckRing B → Prop}
    (x : GradedSplitGrothendieckRing B) (zero : motive 0)
    (ι : ∀ (a b : B) (y : GradedSplitGrothendieckGroup (a ⟶ b)), motive (ι a b y))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x :=
  DirectSum.induction_on (motive := motive) x zero (fun p y => ι p.1 p.2 y) add

variable [LocallyPreadditive B] [Fact (CompCommShift B)]

/-- The multiplication of the split Grothendieck ring is associative. -/
theorem mulHom_assoc (x y z : GradedSplitGrothendieckRing B) :
    mulHom B (mulHom B x y) z = mulHom B x (mulHom B y z) := by
  induction x using induction_on with
  | zero => simp
  | add x x' hx hx' => simp [hx, hx']
  | ι c d x =>
    induction y using induction_on with
    | zero => simp
    | add y y' hy hy' => simp [hy, hy']
    | ι b' c' y =>
      induction z using induction_on with
      | zero => simp
      | add z z' hz hz' => simp [hz, hz']
      | ι a b z =>
        rw [mulHom_ι_ι, mulHom_ι_ι]
        by_cases h₁ : c' = c
        · subst h₁
          by_cases h₂ : b = b'
          · subst h₂
            rw [mulComponent_self, mulComponent_self, mulHom_ι_ι, mulHom_ι_ι, mulComponent_self,
              mulComponent_self, comp_assoc]
          · rw [mulComponent_self, mulComponent_of_ne h₂, mulHom_ι_ι, mulComponent_of_ne h₂,
              map_zero]
        · rw [mulComponent_of_ne h₁, map_zero, LinearMap.zero_apply]
          by_cases h₂ : b = b'
          · subst h₂
            rw [mulComponent_self, mulHom_ι_ι, mulComponent_of_ne h₁]
          · rw [mulComponent_of_ne h₂, map_zero]

variable (B) in
/-- The split Grothendieck ring `K₀(B)` of a graded additive 2-category `B`: the ring structure
on the direct sum `⊕ K₀(a ⟶ b)`, over all pairs of objects, of the split Grothendieck groups of
the hom categories of `B`, which are modules over `ℤ[q, q⁻¹]` with one generator `[f]` for each
1-morphism and the relations `[f] = [f₁] + [f₂]` whenever `f ≅ f₁ ⊕ f₂` and `[f{s}] = qˢ [f]`.
The multiplication comes from the composition of 1-morphisms: `[f] [g] = [f ∘ g]` when the
target of `g` is the source of `f`, and `[f] [g] = 0` otherwise; it is bilinear over
`ℤ[q, q⁻¹]`.  Here `B` is a bicategory whose hom categories are additive and carry grading
shifts, and whose composition is additive in each variable and commutes with the shifts up to
isomorphism; the source's `U̇` is one.  The ring need not have a unit.

See more: lauda-categorification-quantum-sl2 p.80
See more: lauda-categorification-quantum-sl2 p.81
See more: lauda-categorification-quantum-sl2 p.81
Convention: stated for every bicategory with additive hom categories, grading shifts, and composition additive in each variable and commuting with the shifts up to isomorphism, as the source's U̇ is; f ∘ g is g ≫ f in the order of Mathlib, so the class of g ≫ f is the product; q is the variable T 1, qˢ = T s. -/
@[instance_reducible]
noncomputable def nonUnitalRing : NonUnitalRing (GradedSplitGrothendieckRing B) where
  mul x y := mulHom B x y
  left_distrib x y z := map_add (mulHom B x) y z
  right_distrib x y z := LinearMap.map_add₂ (mulHom B) x y z
  zero_mul x := LinearMap.map_zero₂ (mulHom B) x
  mul_zero x := map_zero (mulHom B x)
  mul_assoc := mulHom_assoc

noncomputable instance nonUnitalRing.instNonUnitalRing :
    NonUnitalRing (GradedSplitGrothendieckRing B) :=
  nonUnitalRing B

/-- A Laurent polynomial moves out of the first factor of a product. -/
theorem nonUnitalRing.smul_mul (r : ℤ[T;T⁻¹]) (x y : GradedSplitGrothendieckRing B) :
    (r • x) * y = r • (x * y) :=
  LinearMap.map_smul₂ (mulHom B) r x y

/-- A Laurent polynomial moves out of the second factor of a product. -/
theorem nonUnitalRing.mul_smul (r : ℤ[T;T⁻¹]) (x y : GradedSplitGrothendieckRing B) :
    x * (r • y) = r • (x * y) :=
  map_smul (mulHom B x) r y

instance nonUnitalRing.instIsScalarTower : IsScalarTower ℤ[T;T⁻¹]
    (GradedSplitGrothendieckRing B) (GradedSplitGrothendieckRing B) :=
  ⟨nonUnitalRing.smul_mul⟩

instance nonUnitalRing.instSMulCommClass : SMulCommClass ℤ[T;T⁻¹]
    (GradedSplitGrothendieckRing B) (GradedSplitGrothendieckRing B) :=
  ⟨fun r x y => (nonUnitalRing.mul_smul r x y).symm⟩

end GradedSplitGrothendieckRing

end CategoryTheory.Bicategory
