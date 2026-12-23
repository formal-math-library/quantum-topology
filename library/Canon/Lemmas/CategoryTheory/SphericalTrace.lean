/-
The traces of a pivotal abelian category are additive, and dimensions decide sphericity.
-/
import Canon.CategoryTheory.Monoidal.Spherical.Basic
import Canon.CategoryTheory.Monoidal.Spherical.Isotopy.PivotUnit
import Canon.Lemmas.CategoryTheory.LeftDualExact
import Canon.Lemmas.CategoryTheory.ShortExactAdditive
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Field

/-!
# Additivity of the traces of a pivotal category on short exact sequences

In an abelian pivotal category with an additive tensor product, let `0 ⟶ A ⟶ V ⟶ B ⟶ 0` be short
exact and let endomorphisms of the three objects commute with its two morphisms. Then each of the
two traces of the middle one is the sum of those of the outer two.

If moreover the category is linear over an algebraically closed field and the endomorphism spaces
are finite dimensional, every endomorphism `f` is killed by a product of factors `f - c`, and
splitting off the kernel of one factor at a time shows: the category is spherical as soon as the
left and the right dimension of every object agree. No object is assumed semisimple.

## Main results

* `CategoryTheory.PivotalCategory.leftTrace_shortExact`,
  `CategoryTheory.PivotalCategory.rightTrace_shortExact`: additivity.
* `CategoryTheory.PivotalCategory.isSpherical_of_forall_leftDim_eq_rightDim`: dimensions decide
  sphericity.
-/

noncomputable section

namespace CategoryTheory

open Limits MonoidalCategory

universe w v u

variable {C : Type u} [Category.{v} C]

/-- A morphism `φ` out of the middle of a square of two short exact rows, evaluated at a morphism
`e` into it that restricts to `eA` and `eB` on the two corners, is the sum of its values on the
corners. Here `E` maps by `u` to `AV` and by `w` to `VB`, `AA` is the kernel of `r`, `BB` the
kernel of `r'`, and `VA` the kernel of `w`. -/
theorem comp_eq_add_of_square [Abelian C] {Z W E AV VB AB AA BB VA BV : C}
    {u : E ⟶ AV} {w : E ⟶ VB} {r : AV ⟶ AB} {r' : VB ⟶ AB} {j : AA ⟶ AV} {l : BB ⟶ VB}
    {g₁ : VA ⟶ E} {g₂ : BV ⟶ E} {t : VA ⟶ AA} {s : BV ⟶ BB}
    (sq : u ≫ r = w ≫ r') [Mono j] {hj : j ≫ r = 0} (hjE : (ShortComplex.mk j r hj).Exact)
    [Mono l] {hl : l ≫ r' = 0} (hlE : (ShortComplex.mk l r' hl).Exact)
    [Mono g₁] {hg : g₁ ≫ w = 0} (hgE : (ShortComplex.mk g₁ w hg).Exact) [Epi s]
    (h1u : g₁ ≫ u = t ≫ j) (h2u : g₂ ≫ u = 0) (h2w : g₂ ≫ w = s ≫ l)
    {e : Z ⟶ E} {eA : Z ⟶ AA} {eB : Z ⟶ BB} (heu : e ≫ u = eA ≫ j) (hew : e ≫ w = eB ≫ l)
    {φ : E ⟶ W} {φA : AA ⟶ W} {φB : BB ⟶ W} (h1 : g₁ ≫ φ = t ≫ φA)
    (h2 : g₂ ≫ φ = s ≫ φB) :
    e ≫ φ = eA ≫ φA + eB ≫ φB := by
  have he : e ≫ u ≫ r = 0 := by rw [reassoc_of% heu, hj, comp_zero]
  let k := kernel.ι (u ≫ r)
  have hk : k ≫ u ≫ r = 0 := kernel.condition _
  have hku : (k ≫ u) ≫ (ShortComplex.mk j r hj).g = 0 := by rw [Category.assoc]; exact hk
  have hkw : (k ≫ w) ≫ (ShortComplex.mk l r' hl).g = 0 := by
    rw [Category.assoc, ← sq]; exact hk
  let u₁ : kernel (u ≫ r) ⟶ AA := hjE.lift (k ≫ u) hku
  let w₁ : kernel (u ≫ r) ⟶ BB := hlE.lift (k ≫ w) hkw
  have hu₁ : u₁ ≫ j = k ≫ u := hjE.lift_f _ _
  have hw₁ : w₁ ≫ l = k ≫ w := hlE.lift_f _ _
  let G₁ : VA ⟶ kernel (u ≫ r) :=
    kernel.lift _ g₁ (by rw [reassoc_of% h1u, hj, comp_zero])
  let G₂ : BV ⟶ kernel (u ≫ r) := kernel.lift _ g₂ (by rw [reassoc_of% h2u, zero_comp])
  have hG₁ : G₁ ≫ k = g₁ := kernel.lift_ι _ _ _
  have hG₂ : G₂ ≫ k = g₂ := kernel.lift_ι _ _ _
  have hG₁u : G₁ ≫ u₁ = t := by
    rw [← cancel_mono j, Category.assoc, hu₁, reassoc_of% hG₁, h1u]
  have hG₁w : G₁ ≫ w₁ = 0 := by
    rw [← cancel_mono l, Category.assoc, hw₁, reassoc_of% hG₁, hg, zero_comp]
  have hG₂u : G₂ ≫ u₁ = 0 := by
    rw [← cancel_mono j, Category.assoc, hu₁, reassoc_of% hG₂, h2u, zero_comp]
  have hG₂w : G₂ ≫ w₁ = s := by
    rw [← cancel_mono l, Category.assoc, hw₁, reassoc_of% hG₂, h2w]
  have hepi : Epi w₁ := epi_of_epi_fac hG₂w
  let d := k ≫ φ - (u₁ ≫ φA + w₁ ≫ φB)
  have hd₁ : G₁ ≫ d = 0 := by
    simp only [d, Preadditive.comp_sub, Preadditive.comp_add]
    rw [reassoc_of% hG₁, reassoc_of% hG₁u, reassoc_of% hG₁w, zero_comp, add_zero, h1, sub_self]
  have hd₂ : G₂ ≫ d = 0 := by
    simp only [d, Preadditive.comp_sub, Preadditive.comp_add]
    rw [reassoc_of% hG₂, reassoc_of% hG₂u, reassoc_of% hG₂w, zero_comp, zero_add, h2, sub_self]
  have hker : kernel.ι w₁ ≫ d = 0 := by
    have h0 : (kernel.ι w₁ ≫ k) ≫ (ShortComplex.mk g₁ w hg).g = 0 := by
      rw [Category.assoc]
      change kernel.ι w₁ ≫ k ≫ w = 0
      rw [← hw₁, kernel.condition_assoc, zero_comp]
    have hy : kernel.ι w₁ = hgE.lift (kernel.ι w₁ ≫ k) h0 ≫ G₁ := by
      rw [← cancel_mono k, Category.assoc, hG₁]
      exact (hgE.lift_f _ _).symm
    rw [hy, Category.assoc, hd₁, comp_zero]
  let S := ShortComplex.mk (kernel.ι w₁) w₁ (kernel.condition w₁)
  have hS : S.Exact := S.exact_of_f_is_kernel (kernelIsKernel w₁)
  have : Epi S.g := hepi
  have hd : d = 0 := by
    have hfac : w₁ ≫ hS.desc d hker = d := hS.g_desc _ _
    have h3 : s ≫ hS.desc d hker = 0 := by rw [← hG₂w, Category.assoc, hfac, hd₂]
    rw [← hfac, zero_of_epi_comp s h3, comp_zero]
  let e₁ : Z ⟶ kernel (u ≫ r) := kernel.lift _ e he
  have he₁ : e₁ ≫ k = e := kernel.lift_ι _ _ _
  have heA : e₁ ≫ u₁ = eA := by rw [← cancel_mono j, Category.assoc, hu₁, reassoc_of% he₁, heu]
  have heB : e₁ ≫ w₁ = eB := by rw [← cancel_mono l, Category.assoc, hw₁, reassoc_of% he₁, hew]
  have hsum : k ≫ φ = u₁ ≫ φA + w₁ ≫ φB := sub_eq_zero.1 hd
  rw [← he₁, Category.assoc, hsum, Preadditive.comp_add, reassoc_of% heA, reassoc_of% heB]

namespace PivotalCategory

variable [MonoidalCategory C] [LeftRigidCategory C] [PivotalCategory C]

/-- The pivot makes the left dual of an object a right dual of it. -/
@[instance_reducible]
def pivotalHasRightDual (X : C) : HasRightDual X where
  rightDual := ᘁX
  exact := @exactPairingCongrLeft C _ _ X (ᘁ(ᘁX) : C) (ᘁX : C) _ (pivot X)

variable [Abelian C] [MonoidalPreadditive C]

/-- Tensoring on the left with any object is exact. -/
theorem shortExact_whiskerLeft {S : ShortComplex C} (hS : S.ShortExact) (X : C) :
    (S.map (tensorLeft X)).ShortExact := by
  let _ := pivotalHasRightDual X
  have := preservesFiniteLimits_tensorLeft_of_hasRightDual X
  have := preservesFiniteColimits_tensorLeft_of_hasLeftDual X
  exact hS.map_of_exact (tensorLeft X)

/-- Tensoring on the right with any object is exact. -/
theorem shortExact_whiskerRight {S : ShortComplex C} (hS : S.ShortExact) (X : C) :
    (S.map (tensorRight X)).ShortExact := by
  let _ := pivotalHasRightDual X
  have := preservesFiniteLimits_tensorRight_of_hasLeftDual X
  have := preservesFiniteColimits_tensorRight_of_hasRightDual X
  exact hS.map_of_exact (tensorRight X)

omit [Abelian C] [MonoidalPreadditive C] in
/-- The coevaluation `𝟙 ⟶ X ⊗ ᘁX` that the pivot gives is dinatural. -/
theorem coevaluation_pivot_dinatural {A V : C} (i : A ⟶ V) :
    η_ (ᘁ(ᘁA) : C) (ᘁA : C) ≫ ((pivot A).inv ≫ i) ▷ (ᘁA : C) =
      η_ (ᘁ(ᘁV) : C) (ᘁV : C) ≫ (pivot V).inv ▷ (ᘁV : C) ≫ V ◁ (ᘁi) := by
  have hi : (pivot A).inv ≫ i = (ᘁ(ᘁi)) ≫ (pivot V).inv := by
    rw [Iso.eq_comp_inv, Category.assoc, pivot_naturality, Iso.inv_hom_id_assoc]
  rw [hi, comp_whiskerRight, ← whisker_exchange]
  rw [← Category.assoc, coevaluation_comp_leftAdjointMate, Category.assoc]

/-- The left trace is additive on short exact sequences. -/
theorem leftTrace_shortExact {S : ShortComplex C} (hS : S.ShortExact) {fA : S.X₁ ⟶ S.X₁}
    {f : S.X₂ ⟶ S.X₂} {fB : S.X₃ ⟶ S.X₃} (hA : fA ≫ S.f = S.f ≫ f)
    (hB : f ≫ S.g = S.g ≫ fB) :
    leftTrace f = leftTrace fA + leftTrace fB := by
  have : ∀ Z : C, PreservesFiniteColimits (tensorRight Z) := fun Z => by
    let _ := pivotalHasRightDual Z
    exact preservesFiniteColimits_tensorRight_of_hasRightDual Z
  obtain ⟨hdual, hmono⟩ := hS.exact_leftAdjointMate this
  have hA' := shortExact_whiskerLeft hS (ᘁS.X₁ : C)
  have hV' := shortExact_whiskerLeft hS (ᘁS.X₂ : C)
  have hB' := shortExact_whiskerLeft hS (ᘁS.X₃ : C)
  let _ := pivotalHasRightDual S.X₃
  have := preservesFiniteLimits_tensorRight_of_hasLeftDual S.X₃
  have := preservesFiniteColimits_tensorRight_of_hasRightDual S.X₃
  have hl := hdual.map (tensorRight S.X₃)
  have hlm : Mono ((ᘁS.g) ▷ S.X₃) := (tensorRight S.X₃).map_mono (ᘁS.g)
  have : Mono ((ᘁS.X₁ : C) ◁ S.f) := hA'.mono_f
  have : Mono ((ᘁS.X₂ : C) ◁ S.f) := hV'.mono_f
  have : Epi ((ᘁS.X₃ : C) ◁ S.g) := hB'.epi_g
  have hfg : (ᘁS.g) ≫ (ᘁS.f) = 0 := by
    rw [← comp_leftAdjointMate, S.zero, leftAdjointMate_zero]
  have key := comp_eq_add_of_square (C := C)
    (u := (ᘁS.f) ▷ S.X₂) (w := (ᘁS.X₂ : C) ◁ S.g) (r := (ᘁS.X₁ : C) ◁ S.g)
    (r' := (ᘁS.f) ▷ S.X₃) (g₂ := (ᘁS.g) ▷ S.X₂) (t := (ᘁS.f) ▷ S.X₁)
    (s := (ᘁS.X₃ : C) ◁ S.g) (j := (ᘁS.X₁ : C) ◁ S.f) (l := (ᘁS.g) ▷ S.X₃)
    (g₁ := (ᘁS.X₂ : C) ◁ S.f)
    (whisker_exchange _ _).symm hA'.exact hl hV'.exact
    (whisker_exchange _ _) (by rw [← comp_whiskerRight, hfg, MonoidalPreadditive.zero_whiskerRight])
    (whisker_exchange _ _).symm
    (e := η_ (ᘁS.X₂ : C) S.X₂) (eA := η_ (ᘁS.X₁ : C) S.X₁) (eB := η_ (ᘁS.X₃ : C) S.X₃)
    (coevaluation_comp_leftAdjointMate S.f) (coevaluation_comp_leftAdjointMate S.g).symm
    (φ := (ᘁS.X₂ : C) ◁ f ≫ PivotalUnit.pe S.X₂)
    (φA := (ᘁS.X₁ : C) ◁ fA ≫ PivotalUnit.pe S.X₁)
    (φB := (ᘁS.X₃ : C) ◁ fB ≫ PivotalUnit.pe S.X₃)
    (by rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← hA,
      MonoidalCategory.whiskerLeft_comp_assoc, PivotalUnit.pe_dinat, whisker_exchange_assoc])
    (by rw [← whisker_exchange_assoc, ← PivotalUnit.pe_dinat,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hB, MonoidalCategory.whiskerLeft_comp_assoc])
  simpa only [leftTrace, PivotalUnit.pe, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    using key

/-- The right trace is additive on short exact sequences. -/
theorem rightTrace_shortExact {S : ShortComplex C} (hS : S.ShortExact) {fA : S.X₁ ⟶ S.X₁}
    {f : S.X₂ ⟶ S.X₂} {fB : S.X₃ ⟶ S.X₃} (hA : fA ≫ S.f = S.f ≫ f)
    (hB : f ≫ S.g = S.g ≫ fB) :
    rightTrace f = rightTrace fA + rightTrace fB := by
  have : ∀ Z : C, PreservesFiniteColimits (tensorRight Z) := fun Z => by
    let _ := pivotalHasRightDual Z
    exact preservesFiniteColimits_tensorRight_of_hasRightDual Z
  obtain ⟨hdual, hmono⟩ := hS.exact_leftAdjointMate this
  have hA' := shortExact_whiskerRight hS (ᘁS.X₁ : C)
  have hV' := shortExact_whiskerRight hS (ᘁS.X₂ : C)
  have hB' := shortExact_whiskerRight hS (ᘁS.X₃ : C)
  let _ := pivotalHasRightDual S.X₃
  have := preservesFiniteLimits_tensorLeft_of_hasRightDual S.X₃
  have := preservesFiniteColimits_tensorLeft_of_hasLeftDual S.X₃
  have hl := hdual.map (tensorLeft S.X₃)
  have hlm : Mono (S.X₃ ◁ (ᘁS.g)) := (tensorLeft S.X₃).map_mono (ᘁS.g)
  have : Mono (S.f ▷ (ᘁS.X₁ : C)) := hA'.mono_f
  have : Mono (S.f ▷ (ᘁS.X₂ : C)) := hV'.mono_f
  have : Epi (S.g ▷ (ᘁS.X₃ : C)) := hB'.epi_g
  have hfg : (ᘁS.g) ≫ (ᘁS.f) = 0 := by
    rw [← comp_leftAdjointMate, S.zero, leftAdjointMate_zero]
  have key := comp_eq_add_of_square (C := C)
    (u := S.X₂ ◁ (ᘁS.f)) (w := S.g ▷ (ᘁS.X₂ : C)) (r := S.g ▷ (ᘁS.X₁ : C))
    (r' := S.X₃ ◁ (ᘁS.f)) (g₂ := S.X₂ ◁ (ᘁS.g)) (t := S.X₁ ◁ (ᘁS.f))
    (s := S.g ▷ (ᘁS.X₃ : C)) (j := S.f ▷ (ᘁS.X₁ : C)) (l := S.X₃ ◁ (ᘁS.g))
    (g₁ := S.f ▷ (ᘁS.X₂ : C))
    (whisker_exchange _ _) hA'.exact hl hV'.exact
    (whisker_exchange _ _).symm
    (by rw [← MonoidalCategory.whiskerLeft_comp, hfg, MonoidalPreadditive.whiskerLeft_zero])
    (whisker_exchange _ _)
    (e := η_ (ᘁ(ᘁS.X₂) : C) (ᘁS.X₂ : C) ≫ (pivot S.X₂).inv ▷ _)
    (eA := η_ (ᘁ(ᘁS.X₁) : C) (ᘁS.X₁ : C) ≫ (pivot S.X₁).inv ▷ _)
    (eB := η_ (ᘁ(ᘁS.X₃) : C) (ᘁS.X₃ : C) ≫ (pivot S.X₃).inv ▷ _)
    (by rw [Category.assoc, ← coevaluation_pivot_dinatural, comp_whiskerRight, Category.assoc])
    (by
      rw [Category.assoc, Category.assoc, ← coevaluation_pivot_dinatural, comp_whiskerRight])
    (φ := f ▷ (ᘁS.X₂ : C) ≫ ε_ (ᘁS.X₂ : C) S.X₂)
    (φA := fA ▷ (ᘁS.X₁ : C) ≫ ε_ (ᘁS.X₁ : C) S.X₁)
    (φB := fB ▷ (ᘁS.X₃ : C) ≫ ε_ (ᘁS.X₃ : C) S.X₃)
    (by rw [← comp_whiskerRight_assoc, ← hA, comp_whiskerRight_assoc,
      ← leftAdjointMate_comp_evaluation, whisker_exchange_assoc])
    (by rw [whisker_exchange_assoc, leftAdjointMate_comp_evaluation, ← comp_whiskerRight_assoc,
      hB, comp_whiskerRight_assoc])
  simpa only [rightTrace, comp_whiskerRight, Category.assoc] using key

section Linear

variable (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C]

/-- The endomorphism `(f - c₁) ⋯ (f - cₙ)` of a list of scalars. -/
private def factors {V : C} (f : V ⟶ V) : List k → (V ⟶ V)
  | [] => 𝟙 V
  | c :: L => factors f L ≫ (f - c • 𝟙 V)

omit [MonoidalCategory C] [LeftRigidCategory C] [PivotalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] in
/-- A morphism that commutes with two endomorphisms commutes with their products of factors. -/
private theorem factors_comp {V W : C} {f : V ⟶ V} {g : W ⟶ W} {p : V ⟶ W} (h : f ≫ p = p ≫ g) :
    ∀ L : List k, factors k f L ≫ p = p ≫ factors k g L
  | [] => by simp [factors]
  | c :: L => by
    simp only [factors, Category.assoc, Preadditive.sub_comp, Linear.smul_comp, Category.id_comp,
      h]
    rw [← reassoc_of% factors_comp h L, Preadditive.comp_sub (f := p), Linear.comp_smul,
      Category.comp_id]

/-- If the dimensions of every object agree, so do the traces of an endomorphism that a product
of linear factors kills: the kernel of one factor is split off at a time. -/
private theorem leftTrace_eq_rightTrace_of_factors
    (hdim : ∀ X : C, leftDim X = rightDim X) :
    ∀ (L : List k) {V : C} (f : V ⟶ V), factors k f L = 0 → leftTrace f = rightTrace f
  | [], V, f, h => by
    have hf : f = 0 := by rw [← Category.id_comp f, show 𝟙 V = 0 from h, zero_comp]
    simp [hf, leftTrace, rightTrace]
  | c :: L, V, f, h => by
    let n := f - c • 𝟙 V
    let S := ShortComplex.mk (kernel.ι n) (cokernel.π (kernel.ι n)) (cokernel.condition _)
    have hS : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _)
      inferInstance inferInstance
    have hι : kernel.ι n ≫ f = c • kernel.ι n := by
      have h0 := kernel.condition n
      simp only [n, Preadditive.comp_sub, Linear.comp_smul, Category.comp_id, sub_eq_zero] at h0
      exact h0
    have hfac : kernel.ι n ≫ f ≫ cokernel.π (kernel.ι n) = 0 := by
      rw [reassoc_of% hι, Linear.smul_comp, cokernel.condition, smul_zero]
    let fB : S.X₃ ⟶ S.X₃ := cokernel.desc _ (f ≫ cokernel.π (kernel.ι n)) hfac
    have hB : f ≫ S.g = S.g ≫ fB := (cokernel.π_desc _ _ hfac).symm
    have hA : (c • 𝟙 S.X₁) ≫ S.f = S.f ≫ f := by
      rw [Linear.smul_comp, Category.id_comp]
      exact hι.symm
    have hL : factors k fB L = 0 := by
      rw [← cancel_epi S.g, comp_zero, ← factors_comp k hB L,
        ← kernel.lift_ι n (factors k f L) h, Category.assoc]
      change _ ≫ kernel.ι n ≫ cokernel.π (kernel.ι n) = 0
      rw [cokernel.condition, comp_zero]
    rw [leftTrace_shortExact hS hA hB, rightTrace_shortExact hS hA hB,
      leftTrace_eq_rightTrace_of_factors hdim L fB hL]
    congr 1
    have hd : leftTrace (𝟙 S.X₁) = rightTrace (𝟙 S.X₁) := hdim S.X₁
    simp only [leftTrace, rightTrace, Category.id_comp, Category.comp_id] at hd ⊢
    simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id,
      MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, hd]

open Polynomial in
/-- In an abelian pivotal category, linear over an algebraically closed field with finite
dimensional endomorphism spaces, the category is spherical if the left and the right dimension
of every object agree. -/
theorem isSpherical_of_forall_leftDim_eq_rightDim [IsAlgClosed k]
    (hfin : ∀ V : C, FiniteDimensional k (V ⟶ V)) (hdim : ∀ X : C, leftDim X = rightDim X) :
    IsSpherical C := by
  refine ⟨fun {V} f => ?_⟩
  have : FiniteDimensional k (End V) := hfin V
  let p := minpoly k (End.of f)
  have hp : p.Monic := minpoly.monic (IsIntegral.of_finite k _)
  have h0 : aeval (End.of f) ((p.roots.toList.map fun c => X - Polynomial.C c).prod) = 0 := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList,
      ← (IsAlgClosed.splits p).eq_prod_roots_of_monic hp]
    exact minpoly.aeval k _
  refine leftTrace_eq_rightTrace_of_factors k hdim p.roots.toList f ?_
  have key : ∀ L : List k,
      aeval (End.of f) ((L.map fun c => X - Polynomial.C c).prod) = End.of (factors k f L) := by
    intro L
    induction L with
    | nil => simp [factors]
    | cons c L ih =>
      rw [List.map_cons, List.prod_cons, map_mul, ih, map_sub, aeval_X, aeval_C,
        Algebra.algebraMap_eq_smul_one]
      rfl
  rw [key] at h0
  exact h0

end Linear

end PivotalCategory

end CategoryTheory
