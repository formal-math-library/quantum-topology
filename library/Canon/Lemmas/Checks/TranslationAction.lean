/-
Translation actions on a point, and their effect on cohomology.
-/
import Canon.FieldTheory.TranslationAction
import Canon.Lemmas.FurtherNotions.ConvenientIntegral
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Translation actions on a point, and on cohomology

A space of dimension zero has no translations, so every prefactorization algebra on it has exactly
one translation action. The infinitesimal translations commute with the translations after
extension to the whole space. In a topological theory the translations act trivially on the
cohomology of the value of the whole space.
-/

universe v u

namespace Checks.TranslationAction

open CategoryTheory TopologicalSpace PrefactorizationAlgebra
open scoped ContDiff

section Point

variable {R : Type u} [CommRing R] [Algebra ℝ R]

/-- On a space of dimension zero every open is its own translate. -/
theorem eq_of_translateOpens_eq {x : EuclideanSpace ℝ (Fin 0)}
    {U V : Opens (EuclideanSpace ℝ (Fin 0))} (h : translateOpens x U = V) : U = V := by
  rw [← h]
  ext y
  change y ∈ U ↔ y - x ∈ U
  rw [Subsingleton.elim (y - x) y]

/-- On a space of dimension zero every prefactorization algebra with values in convenient vector
spaces and bounded structure maps has exactly one translation action. -/
theorem nonempty_unique_translationAction
    (F : PrefactorizationAlgebra.{v} R (EuclideanSpace ℝ (Fin 0)))
    (P : ∀ (U : Opens (EuclideanSpace ℝ (Fin 0))) (p : ℤ), Set ((F.obj U).X p → ℝ))
    (hP : ∀ U p, letI := Module.compHom ((F.obj U).X p) (algebraMap ℝ R)
      IsConvenientOn (fun φ : P U p => φ.1) Set.univ)
    (hd : ∀ U p q, IsScalarlyBoundedMap (fun φ : P U p => φ.1) (fun φ : P U q => φ.1) Set.univ
      ((F.obj U).d p q))
    (hm : ∀ {U V W : Opens (EuclideanSpace ℝ (Fin 0))} (hU : U ≤ W) (hV : V ≤ W)
      (hd : Disjoint U V) {p q r : ℤ} (hr : p + q = r) A B,
      IsScalarlyBounded (fun φ : P U p => φ.1) A → IsScalarlyBounded (fun φ : P V q => φ.1) B →
        IsScalarlyBounded (fun φ : P W r => φ.1)
          (Set.image2 (fun a b => F.mul hU hV hd hr a b) A B)) :
    Nonempty (Unique (F.TranslationAction P)) := by
  classical
  have smooth {k : ℕ} (g : (Fin k → EuclideanSpace ℝ (Fin 0)) → ℝ) (s) : ContDiffOn ℝ ∞ g s := by
    rw [show g = fun _ => g 0 from funext fun x => congrArg g (Subsingleton.elim x 0)]
    exact contDiffOn_const
  have he {U V : Opens (EuclideanSpace ℝ (Fin 0))} (h : U ≤ V) (p : ℤ) :
      IsScalarlyBoundedMap (fun φ : P U p => φ.1) (fun φ : P V p => φ.1) Set.univ
        ((F.extend h).f p) := fun B _ hB => by
    have := hm bot_le h disjoint_bot_left (zero_add p) {F.one} B
      (fun φ => ⟨|φ.1 F.one|, by simp⟩) hB
    rwa [Set.image2_singleton_left, funext (F.one_mul h)] at this
  refine ⟨⟨⟨{
    isConvenientOn := hP
    isScalarlyBoundedMap_d := hd
    isScalarlyBounded_mul := hm
    isScalarlyBoundedMap_translate := fun h p => he _ p
    isScalarlyBoundedMap_deriv := fun i => i.elim0
    translate := fun h => F.extend (eq_of_translateOpens_eq h).le
    translate_zero := fun h => F.extend_refl _
    translate_add := fun h h' h'' => F.extend_trans _ _
    translate_extend := fun h h' hU hV => by rw [F.extend_trans, F.extend_trans]
    translate_mul := fun hx hy hz hU hV hd hU' hV' hd' p q r hr a b => by
      rw [F.extend_mul, F.mul_extend]
    translate_one := fun h => by rw [F.extend_refl]; rfl
    deriv := Fin.elim0
    deriv_d := fun i => i.elim0
    deriv_comm := fun i => i.elim0
    smooth := fun U W p r hr a φ hφ => ⟨fun x =>
        if hx : x ∈ translationDomain U W then φ (F.prod _ hx.1 hx.2 hr fun j =>
          (F.extend (eq_of_translateOpens_eq rfl).le).f (p j) (a j)) else 0,
      fun x hx => dif_pos hx, smooth _ _, fun x hx j i => i.elim0⟩ }⟩,
    fun τ => ?_⟩⟩
  have key : ∀ {x : EuclideanSpace ℝ (Fin 0)} {U V : Opens (EuclideanSpace ℝ (Fin 0))}
      (h : translateOpens x U = V), τ.translate h = F.extend (eq_of_translateOpens_eq h).le := by
    intro x U V h
    obtain rfl := eq_of_translateOpens_eq h
    obtain rfl : x = 0 := Subsingleton.elim _ _
    rw [τ.translate_zero, F.extend_refl]
  cases τ
  congr
  · funext x U V h
    exact key h
  · exact Subsingleton.elim _ _

end Point

section Cohomology

variable {n : ℕ}

/-- The product of a family of one element is its extension. -/
theorem prod_single {R : Type u} [CommRing R] {X : Type*} [TopologicalSpace X]
    (F : PrefactorizationAlgebra.{v} R X) (U : Fin 1 → Opens X) {W : Opens X}
    (hU : ∀ i, U i ≤ W) (h : Pairwise fun i j => Disjoint (U i) (U j)) {p : ℤ}
    (hp : ∑ _i : Fin 1, p = p) (a : ∀ i, (F.obj (U i)).X p) :
    F.prod U hU h (p := fun _ => p) hp a = (F.extend (hU 0)).f p (a 0) := by
  simp only [PrefactorizationAlgebra.prod]
  have key : ∀ (q : ℤ) (hq : 0 = q) (hq' : p + q = p) (V : Opens X) (hV : V ≤ W)
      (hd : Disjoint (U 0) V),
      F.mul (hU 0) hV hd hq' (a 0) ((F.extend (bot_le : ⊥ ≤ V)).f q
        (((F.obj ⊥).XIsoOfEq hq).hom F.one)) = (F.extend (hU 0)).f p (a 0) := by
    intro q hq hq' V hV hd
    subst hq
    rw [F.mul_comm, mul_zero, Int.negOnePow_zero, one_smul]
    have h₁ := F.mul_extend (U' := ⊥) (V' := U 0) bot_le le_rfl hV (hU 0) hd.symm (zero_add p)
      F.one (a 0)
    rw [F.extend_refl] at h₁
    exact h₁.trans (F.one_mul (hU 0) (a 0))
  exact key _ (by simp) _ _ _ _

variable {R : Type u} [CommRing R] [Algebra ℝ R]
  {F : PrefactorizationAlgebra.{v} R (EuclideanSpace ℝ (Fin n))}
  {P : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F.obj U).X p → ℝ)}

/-- The translate of an element by `x`, extended to the whole space. -/
noncomputable def spread (τ : F.TranslationAction P) {U : Opens (EuclideanSpace ℝ (Fin n))} {p : ℤ}
    (a : (F.obj U).X p) (x : EuclideanSpace ℝ (Fin n)) : (F.obj ⊤).X p :=
  (F.extend le_top).f p ((τ.translate (x := x) (U := U) rfl).f p a)

/-- The extended translates of an element are smooth in the translation, and the partial derivative
is the extended translate of the infinitesimal translation. -/
theorem contDiff_spread (τ : F.TranslationAction P) {U : Opens (EuclideanSpace ℝ (Fin n))} {p : ℤ}
    (a : (F.obj U).X p) {φ : (F.obj ⊤).X p → ℝ} (hφ : φ ∈ P ⊤ p) :
    ContDiff ℝ ∞ (fun x => φ (spread τ a x)) ∧
      ∀ x i, fderiv ℝ (fun x => φ (spread τ a x)) x (EuclideanSpace.single i 1) =
        φ (spread τ ((τ.deriv i).app U (add_zero p) a) x) := by
  obtain ⟨g, hg, hg₁, hg₂⟩ := τ.smooth (k := 1) (fun _ => U) ⊤ (p := fun _ => p) (r := p)
    (by simp) (fun _ => a) φ hφ
  have hD : translationDomain (fun _ : Fin 1 => U) ⊤ = Set.univ :=
    Set.eq_univ_of_forall fun _ =>
      ⟨fun _ => le_top, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  have hi : ∀ x, x ∈ interior (translationDomain (fun _ : Fin 1 => U) ⊤) :=
    fun x => by rw [hD, interior_univ]; trivial
  rw [hD, interior_univ, contDiffOn_univ] at hg₁
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin 1 → EuclideanSpace ℝ (Fin n)) :=
    ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ _
  have hG : (fun x => φ (spread τ a x)) = g ∘ L := funext fun x => by
    rw [Function.comp_apply, hg _ (interior_subset (hi _)), prod_single]
    rfl
  refine ⟨hG ▸ hg₁.comp L.contDiff, fun x i => ?_⟩
  have hL : L (EuclideanSpace.single i 1) =
      Pi.single (0 : Fin 1) (EuclideanSpace.single i (1 : ℝ)) := by
    funext j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp [L]
  rw [hG, fderiv_comp _ (hg₁.differentiable (by simp) _) L.differentiableAt,
    ContinuousLinearMap.comp_apply, L.fderiv, hL, hg₂ _ (hi _) 0 i, prod_single]
  simp only [Function.update_self]
  rfl

/-- The extended translate may be computed through any name of the translated open. -/
theorem extend_translate (τ : F.TranslationAction P) {U V : Opens (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (h : translateOpens x U = V) {p : ℤ} (a : (F.obj U).X p) :
    (F.extend le_top).f p ((τ.translate h).f p a) = spread τ a x := by
  subst h
  rfl

/-- The extended translate by zero is the extension. -/
theorem spread_zero (τ : F.TranslationAction P) {U : Opens (EuclideanSpace ℝ (Fin n))} {p : ℤ}
    (a : (F.obj U).X p) : spread τ a 0 = (F.extend le_top).f p a := by
  rw [← extend_translate τ (show translateOpens 0 U = U by ext z; simp [translateOpens]),
    τ.translate_zero]
  rfl

/-- Translating twice is translating by the sum. -/
theorem spread_translate (τ : F.TranslationAction P) {U V : Opens (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (h : translateOpens x U = V) {p : ℤ} (a : (F.obj U).X p)
    (y : EuclideanSpace ℝ (Fin n)) :
    spread τ ((τ.translate h).f p a) y = spread τ a (x + y) := by
  have h' : translateOpens (x + y) U = translateOpens y V := by
    subst h
    ext z
    change z - (x + y) ∈ U ↔ z - y - x ∈ U
    rw [sub_sub, add_comm]
  rw [← extend_translate τ h', ← τ.translate_add h rfl h']
  rfl

/-- The infinitesimal translations commute with the translations, after extension to the whole
space. -/
theorem extend_deriv_translate (τ : F.TranslationAction P)
    {U V : Opens (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (h : translateOpens x U = V) {p : ℤ} (a : (F.obj U).X p) (i : Fin n) :
    (F.extend le_top).f p ((τ.deriv i).app V (add_zero p) ((τ.translate h).f p a)) =
      (F.extend le_top).f p ((τ.translate h).f p ((τ.deriv i).app U (add_zero p) a)) := by
  refine τ.separating _ _ _ _ fun φ hφ => ?_
  rw [extend_translate, ← spread_zero τ, ← (contDiff_spread τ _ hφ).2, ← (contDiff_spread τ _ hφ).2]
  simp only [spread_translate]
  rw [fderiv_comp_add_left (f := fun y => φ (spread τ a y)), add_zero]

/-- The differential of the whole space and extended translates. -/
theorem d_spread (τ : F.TranslationAction P) {U : Opens (EuclideanSpace ℝ (Fin n))} {p q : ℤ}
    (a : (F.obj U).X p) (x : EuclideanSpace ℝ (Fin n)) :
    (F.obj ⊤).d p q (spread τ a x) = spread τ ((F.obj U).d p q a) x :=
  ConcreteCategory.congr_hom ((τ.translate (x := x) (U := U) rfl ≫ F.extend le_top).comm p q) a

/-- Extended translates along a line are differentiable under the linear forms. -/
theorem hasDerivAt_spread (τ : F.TranslationAction P) {U : Opens (EuclideanSpace ℝ (Fin n))} {p : ℤ}
    (a : (F.obj U).X p) {φ : (F.obj ⊤).X p → ℝ} (hφ : φ ∈ P ⊤ p) (x : EuclideanSpace ℝ (Fin n))
    (t : ℝ) : HasDerivAt (fun t : ℝ => φ (spread τ a (t • x)))
      (φ (spread τ (∑ i, algebraMap ℝ R (x i) • (τ.deriv i).app U (add_zero p) a) (t • x))) t := by
  obtain ⟨hc, hd⟩ := contDiff_spread τ a hφ
  have hsum : ∀ (s : Finset (Fin n)) (b : Fin n → (F.obj ⊤).X p),
      φ (∑ i ∈ s, algebraMap ℝ R (x i) • b i) = ∑ i ∈ s, x i * φ (b i) := fun s b => by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using τ.probe_add ⊤ p φ hφ 1 0 0
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, τ.probe_add _ _ _ hφ, ih]
  have key (y : EuclideanSpace ℝ (Fin n)) : fderiv ℝ (fun x => φ (spread τ a x)) y x =
      φ (spread τ (∑ i, algebraMap ℝ R (x i) • (τ.deriv i).app U (add_zero p) a) y) := by
    have hx := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr x
    simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] at hx
    conv_lhs => rw [← hx]
    simp only [spread, map_sum, map_smul, smul_eq_mul, hsum]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (hd y i)
  rw [← key]
  simpa [Function.comp_def] using
    (hc.differentiable (by simp) (t • x)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).smul_const x)

/-- **Translations act trivially on cohomology in a topological theory**: a closed element and its
translates differ in the value of the whole space by a boundary, that of the integral of the
translates of its images under the homotopies. -/
theorem exists_d_eq_spread_sub (τ : F.TranslationAction P) (H : τ.TrivialisingHomotopy)
    {U : Opens (EuclideanSpace ℝ (Fin n))} {p q r : ℤ} (hq : p + -1 = q) (hr : r + -1 = p)
    (a : (F.obj U).X p) (ha : (F.obj U).d p r a = 0) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ b, (F.obj ⊤).d q p b = spread τ a x - (F.extend le_top).f p a := by
  let _ := Module.compHom ((F.obj ⊤).X q) (algebraMap ℝ R)
  let m : (F.obj U).X q := ∑ i, algebraMap ℝ R (x i) • (H.η i).app U hq a
  have hm : (F.obj U).d q p m = ∑ i, algebraMap ℝ R (x i) • (τ.deriv i).app U (add_zero p) a := by
    simp only [m, map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← H.η_d i U hq hr a, ha, map_zero, add_zero]
  obtain ⟨b, hb⟩ := FurtherNotions.ConvenientIntegral.exists_integral (τ.isConvenientOn ⊤ q)
    (c := fun t => spread τ m (t • x)) fun φ =>
      ((contDiff_spread τ m φ.2).1.comp
        (ContinuousLinearMap.toSpanSingleton ℝ x).contDiff).of_le (by simp)
  refine ⟨b, τ.separating _ _ _ _ fun φ hφ => ?_⟩
  have h0 : φ 0 = 0 := by simpa using τ.probe_add ⊤ p φ hφ 1 0 0
  have h := hb
    { toFun := fun b => φ ((F.obj ⊤).d q p b)
      map_add' := fun b b' => by
        rw [map_add]
        simpa using τ.probe_add ⊤ p φ hφ 1 ((F.obj ⊤).d q p b) ((F.obj ⊤).d q p b')
      map_smul' := fun c b => by
        change φ ((F.obj ⊤).d q p (algebraMap ℝ R c • b)) = c * φ ((F.obj ⊤).d q p b)
        rw [map_smul]
        simpa [h0] using τ.probe_add ⊤ p φ hφ c ((F.obj ⊤).d q p b) 0 }
    (fun B hB => (τ.isScalarlyBoundedMap_d ⊤ q p B (Set.subset_univ _) hB ⟨φ, hφ⟩).imp
      fun C hC b hb => hC _ ⟨b, hb, rfl⟩)
    (fun t => φ (spread τ a (t • x))) fun t => by
      change HasDerivAt _ (φ ((F.obj ⊤).d q p (spread τ m (t • x)))) t
      rw [d_spread, hm]
      exact hasDerivAt_spread τ a hφ x t
  refine h.trans ?_
  have e := τ.probe_add ⊤ p φ hφ (-1) ((F.extend le_top).f p a) (spread τ a x)
  rw [map_neg, map_one, neg_one_smul, neg_add_eq_sub] at e
  rw [e, one_smul, zero_smul, spread_zero]
  ring

end Cohomology

end Checks.TranslationAction
