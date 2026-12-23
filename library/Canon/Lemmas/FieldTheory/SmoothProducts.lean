/-
Products of smooth families of elements of a prefactorization algebra.
-/
import Canon.FieldTheory.TranslationAction
import Canon.Lemmas.FieldTheory.SmoothFamilies

/-!
# Products of smooth families

In a prefactorization algebra with convenient values and bounded products, the products of smooth
families of elements are smooth, and their derivatives obey the product rule.

## Main results

* `PrefactorizationAlgebra.HasBoundedProducts.contDiff_prod`: products of smooth families.
* `PrefactorizationAlgebra.HasBoundedProducts.hasDerivAt_prod`: the derivative in one factor.
-/

universe v u w

open TopologicalSpace Set
open scoped ContDiff

noncomputable section

namespace PrefactorizationAlgebra

/-- The values are convenient and the products bounded, for the given linear forms. -/
structure HasBoundedProducts {R : Type u} [CommRing R] [Algebra ℝ R] {X : Type w}
    [TopologicalSpace X] (F : PrefactorizationAlgebra.{v} R X)
    (probe : ∀ (U : Opens X) (p : ℤ), Set ((F.obj U).X p → ℝ)) : Prop where
  isConvenientOn (U : Opens X) (p : ℤ) :
    letI := Module.compHom ((F.obj U).X p) (algebraMap ℝ R)
    IsConvenientOn (fun φ : probe U p => φ.1) univ
  isScalarlyBounded_mul {U V W : Opens X} (hU : U ≤ W) (hV : V ≤ W)
    (hd : Disjoint U V) {p q r : ℤ} (hr : p + q = r) (A : Set ((F.obj U).X p))
    (B : Set ((F.obj V).X q)) (_ : IsScalarlyBounded (fun φ : probe U p => φ.1) A)
    (_ : IsScalarlyBounded (fun φ : probe V q => φ.1) B) :
    IsScalarlyBounded (fun φ : probe W r => φ.1)
      (image2 (fun a b => F.mul hU hV hd hr a b) A B)

variable {R : Type u} [CommRing R] [Algebra ℝ R] {X : Type w} [TopologicalSpace X]
  {F : PrefactorizationAlgebra.{v} R X}
  {probe : ∀ (U : Opens X) (p : ℤ), Set ((F.obj U).X p → ℝ)} (h : F.HasBoundedProducts probe)
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
include h

omit h in
/-- The linear forms on the values are linear on products. -/
theorem HasBoundedProducts.map_mul (h : F.HasBoundedProducts probe) {U V W : Opens X} (hU : U ≤ W)
    (hV : V ≤ W) (hd : Disjoint U V) {p q r : ℤ} (hr : p + q = r) {φ : (F.obj W).X r → ℝ}
    (hφ : φ ∈ probe W r) (c : ℝ) :
    (∀ a a' b, φ (F.mul hU hV hd hr (algebraMap ℝ R c • a + a') b) =
      c * φ (F.mul hU hV hd hr a b) + φ (F.mul hU hV hd hr a' b)) ∧
    ∀ a b b', φ (F.mul hU hV hd hr a (algebraMap ℝ R c • b + b')) =
      c * φ (F.mul hU hV hd hr a b) + φ (F.mul hU hV hd hr a b') := by
  let _ := Module.compHom ((F.obj W).X r) (algebraMap ℝ R)
  have hW := h.isConvenientOn W r
  have key : ∀ x y : (F.obj W).X r, φ (algebraMap ℝ R c • x + y) = c * φ x + φ y := fun x y =>
    (hW.map_add ⟨φ, hφ⟩ _ trivial _ trivial).trans
      (congrArg (· + φ y) (hW.map_smul ⟨φ, hφ⟩ c x trivial))
  exact ⟨fun a a' b => by
      rw [_root_.map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, key],
    fun a b b' => by rw [_root_.map_add, map_smul, key]⟩

omit h in
/-- The linear forms vanish at zero. -/
theorem HasBoundedProducts.map_zero (h : F.HasBoundedProducts probe) {U : Opens X} {p : ℤ}
    {φ : (F.obj U).X p → ℝ} (hφ : φ ∈ probe U p) : φ 0 = 0 := by
  let _ := Module.compHom ((F.obj U).X p) (algebraMap ℝ R)
  have h0 := (h.isConvenientOn U p).map_add ⟨φ, hφ⟩ 0 trivial 0 trivial
  rw [add_zero] at h0
  exact left_eq_add.1 h0

/-- **Products of two smooth families are smooth.** -/
theorem HasBoundedProducts.contDiff_mul {U V W : Opens X} (hU : U ≤ W) (hV : V ≤ W)
    (hd : Disjoint U V) {p q r : ℤ} (hr : p + q = r) {u : P → (F.obj U).X p} {v : P → (F.obj V).X q}
    (hu : ∀ φ ∈ probe U p, ContDiff ℝ ∞ fun t => φ (u t))
    (hv : ∀ φ ∈ probe V q, ContDiff ℝ ∞ fun t => φ (v t)) {φ : (F.obj W).X r → ℝ}
    (hφ : φ ∈ probe W r) : ContDiff ℝ ∞ fun t => φ (F.mul hU hV hd hr (u t) (v t)) := by
  let _ := Module.compHom ((F.obj U).X p) (algebraMap ℝ R)
  let _ := Module.compHom ((F.obj V).X q) (algebraMap ℝ R)
  have key := (ConvenientCurves.forall_image2_iff_contDiff (h.isConvenientOn U p)
    (h.isConvenientOn V q) (ζ := fun φ : probe W r => φ.1)
    (m := fun a b => F.mul hU hV hd hr a b)
    (fun ψ c a _ a' _ b _ => (h.map_mul hU hV hd hr ψ.2 c).1 a a' b)
    (fun ψ c a _ b _ b' _ => (h.map_mul hU hV hd hr ψ.2 c).2 a b b')).1 (fun A _ hA B _ hB =>
      h.isScalarlyBounded_mul hU hV hd hr A B hA hB) (Module.finrank ℝ P)
      (fun t => u (toEuclidean.symm t)) (fun t => v (toEuclidean.symm t)) (fun _ => trivial)
      (fun ψ => (hu ψ.1 ψ.2).comp toEuclidean.symm.contDiff) (fun _ => trivial)
      (fun ψ => (hv ψ.1 ψ.2).comp toEuclidean.symm.contDiff) ⟨φ, hφ⟩
  simpa [Function.comp_def] using key.comp (toEuclidean (E := P)).contDiff

/-- **Products of smooth families are smooth.** -/
theorem HasBoundedProducts.contDiff_prod {k : ℕ} (U : Fin k → Opens X) {W : Opens X}
    (hU : ∀ i, U i ≤ W) (hd : Pairwise fun i j => Disjoint (U i) (U j)) {p : Fin k → ℤ} {r : ℤ}
    (hr : ∑ i, p i = r) {u : ∀ i, P → (F.obj (U i)).X (p i)}
    (hu : ∀ i, ∀ φ ∈ probe (U i) (p i), ContDiff ℝ ∞ fun t => φ (u i t)) {φ : (F.obj W).X r → ℝ}
    (hφ : φ ∈ probe W r) : ContDiff ℝ ∞ fun t => φ (F.prod U hU hd hr fun i => u i t) := by
  induction k generalizing W r with
  | zero =>
    simp only [PrefactorizationAlgebra.prod]
    exact contDiff_const
  | succ k ih =>
    exact h.contDiff_mul _ _ _ _ (hu 0) (fun ψ hψ => ih _ _ _ _ (fun i => hu i.succ) hψ) hφ

/-- The derivative of a product of two smooth curves. -/
theorem HasBoundedProducts.hasDerivAt_mul {U V W : Opens X} (hU : U ≤ W) (hV : V ≤ W)
    (hd : Disjoint U V) {p q r : ℤ} (hr : p + q = r) {u : ℝ → (F.obj U).X p} {v : ℝ → (F.obj V).X q}
    (hu : ∀ φ ∈ probe U p, ContDiff ℝ ∞ fun t => φ (u t))
    (hv : ∀ φ ∈ probe V q, ContDiff ℝ ∞ fun t => φ (v t)) {t : ℝ} {u' : (F.obj U).X p}
    {v' : (F.obj V).X q} (hu' : ∀ φ ∈ probe U p, HasDerivAt (fun t => φ (u t)) (φ u') t)
    (hv' : ∀ φ ∈ probe V q, HasDerivAt (fun t => φ (v t)) (φ v') t) {φ : (F.obj W).X r → ℝ}
    (hφ : φ ∈ probe W r) : HasDerivAt (fun t => φ (F.mul hU hV hd hr (u t) (v t)))
      (φ (F.mul hU hV hd hr u' (v t)) + φ (F.mul hU hV hd hr (u t) v')) t := by
  let _ := Module.compHom ((F.obj U).X p) (algebraMap ℝ R)
  let _ := Module.compHom ((F.obj V).X q) (algebraMap ℝ R)
  exact ConvenientCurves.hasDerivAt_bilinear (h.isConvenientOn U p) (h.isConvenientOn V q)
    (b := fun a b => φ (F.mul hU hV hd hr a b))
    (fun c a _ a' _ b _ => (h.map_mul hU hV hd hr hφ c).1 a a' b)
    (fun c a _ b _ b' _ => (h.map_mul hU hV hd hr hφ c).2 a b b') (fun A _ hA B _ hB => by
      obtain ⟨C, hC⟩ := h.isScalarlyBounded_mul hU hV hd hr A B hA hB ⟨φ, hφ⟩
      exact ⟨C, fun x hx y hy => hC _ ⟨x, hx, y, hy, rfl⟩⟩) (fun _ => trivial) (fun _ => trivial)
    (fun ψ => hu ψ.1 ψ.2) (fun ψ => hv ψ.1 ψ.2) trivial (fun ψ => (hu' ψ.1 ψ.2).deriv.symm) trivial
    fun ψ => (hv' ψ.1 ψ.2).deriv.symm

/-- **The derivative of a product in one factor.** -/
theorem HasBoundedProducts.hasDerivAt_prod {k : ℕ} (U : Fin k → Opens X) {W : Opens X}
    (hU : ∀ i, U i ≤ W) (hd : Pairwise fun i j => Disjoint (U i) (U j)) {p : Fin k → ℤ} {r : ℤ}
    (hr : ∑ i, p i = r) (a : ∀ i, (F.obj (U i)).X (p i)) (j : Fin k) {u : ℝ → (F.obj (U j)).X (p j)}
    (hu : ∀ φ ∈ probe (U j) (p j), ContDiff ℝ ∞ fun t => φ (u t)) {t : ℝ}
    {u' : (F.obj (U j)).X (p j)}
    (hu' : ∀ φ ∈ probe (U j) (p j), HasDerivAt (fun t => φ (u t)) (φ u') t)
    {φ : (F.obj W).X r → ℝ} (hφ : φ ∈ probe W r) :
    HasDerivAt (fun t => φ (F.prod U hU hd hr (Function.update a j (u t))))
      (φ (F.prod U hU hd hr (Function.update a j u'))) t := by
  induction k generalizing W r with
  | zero => exact j.elim0
  | succ k ih =>
    simp only [PrefactorizationAlgebra.prod]
    cases j using Fin.cases with
    | zero =>
      have h1 := h.hasDerivAt_mul (hU 0) (iSup_le fun i => hU i.succ)
        (disjoint_iSup_iff.2 fun i => hd (Fin.succ_ne_zero i).symm)
        ((Fin.sum_univ_succ p).symm.trans hr) hu (fun ψ _ => contDiff_const) hu'
        (v := fun _ => F.prod (fun i => U i.succ) (fun i => le_iSup (fun j => U j.succ) i)
          (fun _ _ hij => hd fun e => hij (Fin.succ_injective _ e)) rfl fun i => a i.succ) (v' := 0)
        (fun ψ hψ => (hasDerivAt_const t _).congr_deriv (h.map_zero hψ).symm) hφ
      rw [_root_.map_zero, h.map_zero hφ, add_zero] at h1
      simpa [Function.update_self, Function.update_of_ne] using h1
    | succ j =>
      have hsucc : ∀ x : (F.obj (U j.succ)).X (p j.succ), (fun i : Fin k =>
          Function.update a j.succ x i.succ) = Function.update (fun i => a i.succ) j x := by
        intro x
        funext i
        obtain rfl | hij := eq_or_ne i j
        · rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hij,
            Function.update_of_ne fun e => hij (Fin.succ_injective _ e)]
      have hsmooth : ∀ ψ ∈ probe (⨆ i : Fin k, U i.succ) (∑ i : Fin k, p i.succ),
          ContDiff ℝ ∞ fun t => ψ (F.prod (fun i => U i.succ)
            (fun i => le_iSup (fun j => U j.succ) i)
            (fun _ _ hij => hd fun e => hij (Fin.succ_injective _ e)) rfl
            (Function.update (fun i => a i.succ) j (u t))) := fun ψ hψ => by
        refine h.contDiff_prod (fun i => U i.succ) _ _ _
          (u := fun i t => Function.update (fun i => a i.succ) j (u t) i) (fun i χ hχ => ?_) hψ
        obtain rfl | hij := eq_or_ne i j
        · simpa [Function.update_self] using hu χ hχ
        · simp only [Function.update_of_ne hij]
          exact contDiff_const
      have h1 := h.hasDerivAt_mul (hU 0) (iSup_le fun i => hU i.succ)
        (disjoint_iSup_iff.2 fun i => hd (Fin.succ_ne_zero i).symm)
        ((Fin.sum_univ_succ p).symm.trans hr) (u := fun _ => a 0) (fun ψ _ => contDiff_const)
        hsmooth (u' := 0) (fun ψ hψ => (hasDerivAt_const t _).congr_deriv (h.map_zero hψ).symm)
        (fun ψ hψ => ih (fun i => U i.succ) _ _ rfl (fun i => a i.succ) j hu hu' hψ) hφ
      rw [_root_.map_zero, LinearMap.zero_apply, h.map_zero hφ, zero_add] at h1
      simpa only [hsucc, Function.update_of_ne (Fin.succ_ne_zero j).symm] using h1

end PrefactorizationAlgebra
