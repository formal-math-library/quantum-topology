/-
Positivity of a graded category from positive evaluations and a contravariant symmetry.
-/
import Canon.Lemmas.RingTheory.Graded.PositiveUpToShift
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.Linarith

/-!
# Positivity from evaluations

Let the morphisms of a linear category be graded, let a family of evaluations into graded
algebras that are positive up to shifts be full, and let it be eventually faithful up to
morphisms of lower degree. If a contravariant symmetry of degree zero fixes two shifted
local idempotents up to isomorphism, the morphisms between these vanish in negative degrees,
are scalars on one of them in degree zero and invertible between two.

* `GradedPieces.IsLocalIdem`: an idempotent of degree zero with local endomorphisms of degree
  zero.
* `GradedPieces.Evaluations`: the data.
* `GradedPieces.Evaluations.eq_zero_of_neg`, `GradedPieces.Evaluations.exists_smul`,
  `GradedPieces.Evaluations.exists_inverse`: the three conclusions.
-/

namespace GradedPieces

open CategoryTheory Filter

universe u v w

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  (deg : ∀ f g : C, ℤ → Submodule k (f ⟶ g))

/-- An idempotent of degree zero whose endomorphisms of degree zero form a local ring: each of
them or its difference from the idempotent is invertible. -/
def IsLocalIdem {f : C} (e : f ⟶ f) : Prop :=
  e ∈ deg f f 0 ∧ e ≫ e = e ∧ e ≠ 0 ∧ ∀ x ∈ deg f f 0, e ≫ x ≫ e = x →
    (∃ y ∈ deg f f 0, e ≫ y ≫ e = y ∧ x ≫ y = e ∧ y ≫ x = e) ∨
      ∃ y ∈ deg f f 0, e ≫ y ≫ e = y ∧ (e - x) ≫ y = e ∧ y ≫ (e - x) = e

/-- Evaluations of a graded linear category into graded algebras. -/
structure Evaluations (κ : Type*) (l : Filter κ) (A : κ → Type*) [∀ m, Ring (A m)]
    [∀ m, Algebra k (A m)] (𝒜 : ∀ m, ℤ → Submodule k (A m)) where
  /-- The value of a morphism. -/
  ev : ∀ (m : κ) {f g : C}, (f ⟶ g) →ₗ[k] A m
  ev_comp : ∀ (m : κ) {f g h : C} (x : f ⟶ g) (y : g ⟶ h), ev m (x ≫ y) = ev m x * ev m y
  /-- The shift of an object. -/
  shift : κ → C → ℤ
  ev_mem : ∀ (m : κ) {f g : C} {n : ℤ}, ∀ x ∈ deg f g n,
    ev m x ∈ 𝒜 m (n + shift m g - shift m f)
  full : ∀ (m : κ) {f g : C} (n : ℤ), ∀ a ∈ 𝒜 m (n + shift m g - shift m f),
    ev m (𝟙 f) * a * ev m (𝟙 g) = a → ∃ x ∈ deg f g n, ev m x = a
  positive : ∀ m, IsPositiveUpToShift (𝒜 m)
  faithful : ∀ (f g : C) (n : ℤ), ∀ᶠ m in l, ∀ x ∈ deg f g n, ev m x = 0 →
    ∀ (e : f ⟶ f) (e' : g ⟶ g), e ∈ deg f f 0 → e' ∈ deg g g 0 →
      (∀ m' < n, ∀ y ∈ deg f g m', e ≫ y ≫ e' = 0) → e ≫ x ≫ e' = 0
  bounded : ∀ f g : C, ∃ N : ℤ, ∀ n < N, deg f g n = ⊥
  comp_mem : ∀ {f g h : C} {m n : ℤ} {x : f ⟶ g} {y : g ⟶ h},
    x ∈ deg f g m → y ∈ deg g h n → x ≫ y ∈ deg f h (m + n)
  /-- The symmetry. -/
  dual : ∀ {f g : C}, (f ⟶ g) →+ (g ⟶ f)
  dual_comp : ∀ {f g h : C} (x : f ⟶ g) (y : g ⟶ h), dual (x ≫ y) = dual y ≫ dual x
  dual_dual : ∀ {f g : C} (x : f ⟶ g), dual (dual x) = x
  dual_mem : ∀ {f g : C} {n : ℤ}, ∀ x ∈ deg f g n, dual x ∈ deg g f n

/-- An idempotent whose shift by `s` is isomorphic to its image under the symmetry: there are
inverse morphisms of degrees `2 s` and `-2 s` between them. -/
def IsSelfDual {f : C} (dual : (f ⟶ f) →+ (f ⟶ f)) (e : f ⟶ f) (s : ℤ) : Prop :=
  ∃ u ∈ deg f f (2 * s), ∃ v ∈ deg f f (-(2 * s)), u ≫ v = e ∧ v ≫ u = dual e

namespace Evaluations

variable {k deg} {κ : Type*} {l : Filter κ} {A : κ → Type*} [∀ m, Ring (A m)]
  [∀ m, Algebra k (A m)] {𝒜 : ∀ m, ℤ → Submodule k (A m)}
  (E : Evaluations k deg κ l A 𝒜) {f g : C} {e : f ⟶ f} {e' : g ⟶ g}

include E in
/-- The value of a morphism cut out by idempotents is cut out by their values. -/
theorem ev_cut (m : κ) {x : f ⟶ g} (hx : e ≫ x ≫ e' = x) :
    E.ev m e * E.ev m x * E.ev m e' = E.ev m x := by
  conv_rhs => rw [← hx, E.ev_comp, E.ev_comp, ← mul_assoc]

/-- A nonzero value of a local idempotent is primitive. -/
theorem isPrimitiveIn (he : IsLocalIdem k deg e) (m : κ) (h0 : E.ev m e ≠ 0) :
    IsPrimitiveIn (𝒜 m 0) (E.ev m e) := by
  obtain ⟨hd, hi, -, hloc⟩ := he
  have hmem : ∀ x ∈ deg f f 0, E.ev m x ∈ 𝒜 m 0 := fun x hx => by
    simpa using E.ev_mem m x hx
  have hid : IsIdempotentElem (E.ev m e) := by
    show _ * _ = _
    rw [← E.ev_comp, hi]
  refine ⟨hmem e hd, hid, h0, fun a ha hai hea => ?_⟩
  have h1 : E.ev m (𝟙 f) * E.ev m e = E.ev m e := by rw [← E.ev_comp, Category.id_comp]
  have h2 : E.ev m e * E.ev m (𝟙 f) = E.ev m e := by rw [← E.ev_comp, Category.comp_id]
  obtain ⟨x, hx, hxa⟩ := E.full m (f := f) (g := f) 0 a (by simpa using ha) (by
    conv_rhs => rw [← hea]
    conv_lhs => rw [← hea]
    simp only [← mul_assoc, h1]
    simp only [mul_assoc, h2])
  have hx' : E.ev m (e ≫ x ≫ e) = a := by rw [E.ev_comp, E.ev_comp, hxa, ← mul_assoc, hea]
  have hxd : e ≫ x ≫ e ∈ deg f f 0 := by simpa using E.comp_mem hd (E.comp_mem hx hd)
  rcases hloc _ hxd (by simp [reassoc_of% hi, hi]) with ⟨y, -, -, hy, -⟩ | ⟨y, -, -, hy, -⟩
  · right
    have hy' : a * E.ev m y = E.ev m e := by rw [← hx', ← E.ev_comp, hy]
    have hae : a * E.ev m e = a := by
      conv_lhs => rw [← hea, mul_assoc, hid.eq]
      exact hea
    rw [← hae, ← hy', ← mul_assoc, hai.eq]
  · left
    have hy' : (E.ev m e - a) * E.ev m y = E.ev m e := by
      rw [← hx', ← map_sub, ← E.ev_comp, hy]
    have hea' : a * E.ev m e = a := by
      conv_lhs => rw [← hea, mul_assoc, hid.eq]
      exact hea
    calc a = a * E.ev m e := hea'.symm
      _ = (a * E.ev m e - a * a) * E.ev m y := by
        rw [← mul_sub, mul_assoc, hy']
      _ = 0 := by rw [hea', hai.eq, sub_self, zero_mul]

/-- A morphism through self-dual local idempotents gives one in the other direction. -/
theorem exists_reverse (he : IsLocalIdem k deg e) (he' : IsLocalIdem k deg e')
    {s s' : ℤ} (hs : IsSelfDual k deg E.dual e s) (hs' : IsSelfDual k deg E.dual e' s') {n : ℤ}
    {x : f ⟶ g} (hx : x ∈ deg f g n) (hxe : e ≫ x ≫ e' = x) (hx0 : x ≠ 0) :
    ∃ y ∈ deg g f (n + 2 * (s' - s)), e' ≫ y ≫ e = y ∧ y ≠ 0 := by
  obtain ⟨u, hu, v, hv, huv, hvu⟩ := hs
  obtain ⟨u', hu', v', hv', huv', hvu'⟩ := hs'
  have hi := he.2.1
  have hi' := he'.2.1
  have hd : E.dual e' ≫ E.dual x ≫ E.dual e = E.dual x := by
    rw [← Category.assoc, ← E.dual_comp, ← E.dual_comp, hxe]
  refine ⟨e' ≫ (u' ≫ E.dual x ≫ v) ≫ e, ?_, by simp [reassoc_of% hi', hi], fun h => hx0 ?_⟩
  · have h1 := E.comp_mem he'.1
      (E.comp_mem (E.comp_mem hu' (E.comp_mem (E.dual_mem x hx) hv)) he.1)
    rwa [show 0 + (2 * s' + (n + -(2 * s)) + 0) = n + 2 * (s' - s) by ring] at h1
  have h' : v' ≫ (e' ≫ (u' ≫ E.dual x ≫ v) ≫ e) ≫ u = 0 := by
    rw [h, Limits.zero_comp, Limits.comp_zero]
  have hd2 : E.dual e ≫ E.dual e = E.dual e := by rw [← E.dual_comp, hi]
  have hd2' : E.dual e' ≫ E.dual e' = E.dual e' := by rw [← E.dual_comp, hi']
  have hd' : E.dual e' ≫ E.dual x = E.dual x := by
    rw [← E.dual_comp, ← hxe]
    simp [hi']
  have hzero : E.dual x = 0 := by
    rw [← h', ← huv, ← huv']
    simp only [Category.assoc, reassoc_of% hvu', hvu, reassoc_of% hvu,
      hd2, hd, hd']
  rw [← E.dual_dual x, hzero, map_zero]

variable [l.NeBot]

/-- No morphisms of negative degree between self-dual local idempotents. -/
theorem eq_zero_of_neg (he : IsLocalIdem k deg e) (he' : IsLocalIdem k deg e') {s s' : ℤ}
    (hs : IsSelfDual k deg E.dual e s) (hs' : IsSelfDual k deg E.dual e' s') {n : ℤ}
    (hn : n + s' - s < 0)
    {x : f ⟶ g} (hx : x ∈ deg f g n) (hxe : e ≫ x ≫ e' = x) : x = 0 := by
  by_contra hx0
  obtain ⟨N, hN⟩ := E.bounded f g
  obtain ⟨d, ⟨z, hz, hze, hz0⟩, hmin⟩ := Int.exists_least_of_bdd
    (P := fun d => ∃ z ∈ deg f g d, e ≫ z ≫ e' = z ∧ z ≠ 0)
    ⟨N, fun d ⟨z, hz, _, hz0⟩ => not_lt.1 fun hd => hz0 (by simpa [hN d hd] using hz)⟩
    ⟨n, x, hx, hxe, hx0⟩
  have hd : d + s' - s < 0 := by linarith [hmin n ⟨x, hx, hxe, hx0⟩]
  obtain ⟨w, hw, hwe, hw0⟩ := E.exists_reverse he he' hs hs' hz hze hz0
  have hcut : ∀ {f g : C} {e : f ⟶ f} {e' : g ⟶ g}, e ≫ e = e → e' ≫ e' = e' →
      ∀ y : f ⟶ g, e ≫ (e ≫ y ≫ e') ≫ e' = e ≫ y ≫ e' := fun h h' y => by
    simp [reassoc_of% h, h']
  have hlow : ∀ d' < d, ∀ y ∈ deg f g d', e ≫ y ≫ e' = 0 := fun d' hd' y hy => by
    by_contra h0
    exact (hmin d' ⟨_, by simpa using E.comp_mem he.1 (E.comp_mem hy he'.1),
      hcut he.2.1 he'.2.1 y, h0⟩).not_gt hd'
  have hlow' : ∀ d' < d + 2 * (s' - s), ∀ y ∈ deg g f d', e' ≫ y ≫ e = 0 := fun d' hd' y hy => by
    by_contra h0
    obtain ⟨y', hy', hye', hy0'⟩ := E.exists_reverse he' he hs' hs
      (by simpa using E.comp_mem he'.1 (E.comp_mem hy he.1)) (hcut he'.2.1 he.2.1 y) h0
    exact (hmin _ ⟨y', hy', hye', hy0'⟩).not_gt (by linarith)
  obtain ⟨m, hm, hm'⟩ := ((E.faithful f g d).and (E.faithful g f (d + 2 * (s' - s)))).exists
  have hz' : E.ev m z ≠ 0 := fun h0 => hz0 (hze ▸ hm z hz h0 e e' he.1 he'.1 hlow)
  have hw' : E.ev m w ≠ 0 := fun h0 => hw0 (hwe ▸ hm' w hw h0 e' e he'.1 he.1 hlow')
  have he0 : E.ev m e ≠ 0 := fun h0 => hz' (by rw [← E.ev_cut m hze, h0, zero_mul, zero_mul])
  have he0' : E.ev m e' ≠ 0 := fun h0 => hz' (by rw [← E.ev_cut m hze, h0, mul_zero])
  obtain ⟨t, ht⟩ := (E.positive m).2
  have h1 := (ht _ _ (E.isPrimitiveIn he m he0) (E.isPrimitiveIn he' m he0') _ _
    (E.ev_mem m z hz) (E.ev_cut m hze) hz').1
  have h2 := (ht _ _ (E.isPrimitiveIn he' m he0') (E.isPrimitiveIn he m he0) _ _
    (E.ev_mem m w hw) (E.ev_cut m hwe) hw').1
  linarith

/-- The endomorphisms of degree zero of a self-dual local idempotent are scalars. -/
theorem exists_smul (he : IsLocalIdem k deg e) {s : ℤ} (hs : IsSelfDual k deg E.dual e s) {x : f ⟶ f}
    (hx : x ∈ deg f f 0) (hxe : e ≫ x ≫ e = x) : ∃ r : k, x = r • e := by
  obtain ⟨hd, hi, hne, hloc⟩ := he
  have hlow : ∀ d < (0 : ℤ), ∀ y ∈ deg f f d, e ≫ y ≫ e = 0 := fun d hd' y hy =>
    E.eq_zero_of_neg ⟨hd, hi, hne, hloc⟩ ⟨hd, hi, hne, hloc⟩ hs hs (by linarith)
      (by simpa using E.comp_mem hd (E.comp_mem hy hd)) (by simp [reassoc_of% hi, hi])
  have hev : ∀ᶠ m in l, ∀ y ∈ deg f f 0, e ≫ y ≫ e = y → E.ev m y = 0 → y = 0 :=
    (E.faithful f f 0).mono fun m hm y hy hye h0 => hye ▸ hm y hy h0 e e hd hd hlow
  obtain ⟨m, hm⟩ := hev.exists
  have he0 : E.ev m e ≠ 0 := fun h => hne (hm e hd (by rw [hi, hi]) h)
  obtain ⟨r, hr⟩ := (E.positive m).1 _ (E.isPrimitiveIn ⟨hd, hi, hne, hloc⟩ m he0) (E.ev m x)
    (by simpa using E.ev_mem m x hx) (E.ev_cut m hxe)
  refine ⟨r, sub_eq_zero.1 (hm _ (sub_mem hx ((deg f f 0).smul_mem r hd)) ?_ ?_)⟩
  · simp [hxe, hi]
  · rw [map_sub, map_smul, ← hr, sub_self]

/-- A nonzero morphism of degree zero between the self-dual shifts of two local idempotents is
invertible. -/
theorem exists_inverse (he : IsLocalIdem k deg e) (he' : IsLocalIdem k deg e')
    {s s' : ℤ} (hs : IsSelfDual k deg E.dual e s) (hs' : IsSelfDual k deg E.dual e' s')
    {x : f ⟶ g} (hx : x ∈ deg f g (s - s')) (hxe : e ≫ x ≫ e' = x) (hx0 : x ≠ 0) :
    ∃ y ∈ deg g f (s' - s), e' ≫ y ≫ e = y ∧ x ≫ y = e ∧ y ≫ x = e' := by
  have hi := he.2.1
  have hi' := he'.2.1
  obtain ⟨w, hw, hwe, hw0⟩ := E.exists_reverse he he' hs hs' hx hxe hx0
  rw [show s - s' + 2 * (s' - s) = s' - s by ring] at hw
  have hlow : ∀ {a b : C} (p : a ⟶ a) (q : b ⟶ b) {sp sq : ℤ}, IsLocalIdem k deg p →
      IsLocalIdem k deg q → IsSelfDual k deg E.dual p sp → IsSelfDual k deg E.dual q sq →
      ∀ d < sp - sq, ∀ y ∈ deg a b d, p ≫ y ≫ q = 0 := fun p q _ _ hp hq hsp hsq d hd y hy =>
    E.eq_zero_of_neg (n := d) hp hq hsp hsq (by linarith)
      (by simpa using E.comp_mem hp.1 (E.comp_mem hy hq.1))
      (by simp [reassoc_of% hp.2.1, hq.2.1])
  obtain ⟨m, hm, hm'⟩ := ((E.faithful f g (s - s')).and (E.faithful g f (s' - s))).exists
  have hx' : E.ev m x ≠ 0 := fun h =>
    hx0 (hxe ▸ hm x hx h e e' he.1 he'.1 (hlow e e' he he' hs hs'))
  have hw' : E.ev m w ≠ 0 := fun h =>
    hw0 (hwe ▸ hm' w hw h e' e he'.1 he.1 (hlow e' e he' he hs' hs))
  have he0 : E.ev m e ≠ 0 := fun h => hx' (by rw [← E.ev_cut m hxe, h, zero_mul, zero_mul])
  have he0' : E.ev m e' ≠ 0 := fun h => hx' (by rw [← E.ev_cut m hxe, h, mul_zero])
  obtain ⟨t, ht⟩ := (E.positive m).2
  obtain ⟨h1, hinv⟩ := ht _ _ (E.isPrimitiveIn he m he0) (E.isPrimitiveIn he' m he0') _ _
    (E.ev_mem m x hx) (E.ev_cut m hxe) hx'
  have h2 := (ht _ _ (E.isPrimitiveIn he' m he0') (E.isPrimitiveIn he m he0) _ _
    (E.ev_mem m w hw) (E.ev_cut m hwe) hw').1
  obtain ⟨a, ha, hae, hxa, hax⟩ := hinv (by linarith)
  have hg1 : E.ev m (𝟙 g) * E.ev m e' = E.ev m e' := by rw [← E.ev_comp, Category.id_comp]
  have hf1 : E.ev m e * E.ev m (𝟙 f) = E.ev m e := by rw [← E.ev_comp, Category.comp_id]
  obtain ⟨y, hy, hya⟩ := E.full m (f := g) (g := f) (s' - s) a
    (by convert ha using 2; ring) (by
      rw [← hae]
      simp only [← mul_assoc, hg1]
      simp only [mul_assoc, hf1])
  set z := e' ≫ y ≫ e with hzdef
  have hz : z ∈ deg g f (s' - s) := by simpa using E.comp_mem he'.1 (E.comp_mem hy he.1)
  have hzv : E.ev m z = a := by rw [E.ev_comp, E.ev_comp, hya, ← mul_assoc, hae]
  have hze : e' ≫ z ≫ e = z := by simp [z, reassoc_of% hi', hi]
  have hxr : x ≫ e' = x := by rw [← hxe]; simp [hi']
  have hxl : e ≫ x = x := by rw [← hxe]; simp [reassoc_of% hi]
  have hzr : z ≫ e = z := by simp [z, hi]
  have hzl : e' ≫ z = z := by simp [z, reassoc_of% hi']
  -- an endomorphism of degree zero with the value of the idempotent is the idempotent
  have hone : ∀ {a : C} (p : a ⟶ a) (q : a ⟶ a) {sp : ℤ}, IsLocalIdem k deg p →
      IsSelfDual k deg E.dual p sp → q ∈ deg a a 0 → p ≫ q ≫ p = q → E.ev m q = E.ev m p →
      E.ev m p ≠ 0 → q = p := by
    intro a p q sp hp hsp hq hqe hqv hp0
    obtain ⟨r, rfl⟩ := E.exists_smul hp hsp hq hqe
    rw [map_smul] at hqv
    have hr : (r - 1) • E.ev m p = 0 := by rw [sub_smul, one_smul, hqv, sub_self]
    rw [sub_eq_zero.1 ((smul_eq_zero.1 hr).resolve_right hp0), one_smul]
  refine ⟨z, hz, hze, ?_, ?_⟩
  · exact hone e _ he hs (by simpa using E.comp_mem hx hz)
      (by rw [Category.assoc, hzr, ← Category.assoc, hxl])
      (by rw [E.ev_comp, hzv, hxa]) he0
  · exact hone e' _ he' hs' (by simpa using E.comp_mem hz hx)
      (by rw [Category.assoc, hxr, ← Category.assoc, hzl])
      (by rw [E.ev_comp, hzv, hax]) he0'

end Evaluations

end GradedPieces
