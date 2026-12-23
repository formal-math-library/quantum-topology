import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Two-sided fractions

Let a map of rings, commutative or not, invert an element `a` of its source, and let all elements of
its target be fractions with powers of `a` as denominators, on the left and on the right.  Modules
over the source have modules of fractions, with the usual universal property.  So injective modules
over the target are injective over the source, and extensions by modules over the target are
extensions of the module of fractions.

## Main definitions

* `RingHom.IsFractionsAt`: the target is the ring of fractions on both sides.
* `LinearMap.IsFractionsAt`: over such a map of rings, the target is the module of fractions.

## Main results

* `RingHom.IsFractionsAt.of_left`: right fractions from left fractions.
* `LinearMap.IsFractionsAt.exists_lift`: the universal property.
* `RingHom.IsFractionsAt.injective_restrictScalars`: injective modules.
* `RingHom.IsFractionsAt.subsingleton_ext_restrictScalars`: extensions.
-/

open CategoryTheory Abelian Limits

universe u

noncomputable section

/-- A map of rings inverts an element, and its target consists of left and of right fractions with
powers of the element as denominators. -/
structure RingHom.IsFractionsAt {D E : Type*} [Ring D] [Ring E] (ε : D →+* E) (a : D) : Prop where
  isUnit : IsUnit (ε a)
  left (y : E) : ∃ (n : ℕ) (z : D), ε (a ^ n) * y = ε z
  left_zero (z : D) : ε z = 0 → ∃ n : ℕ, a ^ n * z = 0
  right (y : E) : ∃ (n : ℕ) (z : D), y * ε (a ^ n) = ε z
  right_zero (z : D) : ε z = 0 → ∃ n : ℕ, z * a ^ n = 0

/-- The target of a semilinear map consists of fractions of elements of its source, with powers of
an element of the ring as denominators.  It is the module of fractions if the map of rings inverts
this element, as `RingHom.IsFractionsAt` says; this is not part of the definition. -/
structure LinearMap.IsFractionsAt {D E L N : Type*} [Ring D] [Ring E] {ε : D →+* E}
    [AddCommGroup L] [Module D L] [AddCommGroup N] [Module E N] (v : L →ₛₗ[ε] N) (a : D) :
    Prop where
  zero (m : L) : v m = 0 → ∃ n : ℕ, a ^ n • m = 0
  surj (y : N) : ∃ (n : ℕ) (m : L), ε (a ^ n) • y = v m

/-- **Right fractions from left fractions**, for an element whose commutators allow induction. -/
theorem RingHom.IsFractionsAt.of_left {D E : Type*} [Ring D] [Ring E] {ε : D →+* E} {a : D}
    (isUnit : IsUnit (ε a)) (left : ∀ y, ∃ (n : ℕ) (z : D), ε (a ^ n) * y = ε z)
    (left_zero : ∀ z, ε z = 0 → ∃ n : ℕ, a ^ n * z = 0)
    (hD : ∀ p : D → Prop, p 0 → (∀ z, p (z * a - a * z) → p z) → ∀ z, p z)
    (hE : ∀ p : E → Prop, p 0 → (∀ y, p (y * ε a - ε a * y) → p y) → ∀ y, p y) :
    ε.IsFractionsAt a := by
  refine ⟨isUnit, left, left_zero, hE _ ⟨0, 0, by simp⟩ fun y ⟨n, z, hz⟩ => ?_,
    hD _ (fun _ => ⟨0, by simp⟩) fun z h hz => ?_⟩
  · obtain ⟨l, w, hw⟩ := left (y * ε (a ^ n))
    have key (j : ℕ) : ∃ v, y * ε (a ^ n) * ε (a ^ j) = ε (a ^ j) * (y * ε (a ^ n)) + ε v := by
      induction j with
      | zero => exact ⟨0, by simp⟩
      | succ j ih =>
        obtain ⟨v, hv⟩ := ih
        refine ⟨a ^ j * z + v * a, ?_⟩
        have h1 : y * ε (a ^ n) * ε a = ε a * (y * ε (a ^ n)) + ε z := by
          rw [← hz, sub_mul, map_pow]
          simp only [mul_assoc, ← pow_succ, ← pow_succ']
          abel
        rw [pow_succ, map_mul, ← mul_assoc, hv, add_mul, mul_assoc, h1, mul_add, ← mul_assoc,
          ← map_mul, ← map_mul, ← map_mul, add_assoc, ← map_add]
    obtain ⟨v, hv⟩ := key l
    exact ⟨n + l, w + v, by rw [pow_add, map_mul, ← mul_assoc, hv, hw, map_add]⟩
  · obtain ⟨n, hn⟩ := h (by rw [map_sub, map_mul, map_mul, hz, zero_mul, mul_zero, sub_zero])
    obtain ⟨l, hl⟩ := left_zero (z * a ^ n) (by rw [map_mul, hz, zero_mul])
    have hc : Commute a (z * a ^ n) := by
      rw [sub_mul, sub_eq_zero] at hn
      rw [Commute, SemiconjBy, ← mul_assoc, ← hn, mul_assoc, mul_assoc, ← pow_succ, ← pow_succ']
    exact ⟨n + l, by rw [pow_add, ← mul_assoc, ← (hc.pow_left l).eq, hl]⟩

variable {D E : Type u} [Ring D] [Ring E] {ε : D →+* E} {a : D} (hε : ε.IsFractionsAt a)

include hε in
/-- **The universal property** of the module of fractions. -/
theorem LinearMap.IsFractionsAt.exists_lift {L N P : Type*} [AddCommGroup L] [Module D L]
    [AddCommGroup N] [Module E N] [AddCommGroup P] [Module E P] {v : L →ₛₗ[ε] N}
    (hv : v.IsFractionsAt a) (w : L →ₛₗ[ε] P) : ∃ W : N →ₗ[E] P, ∀ m, W (v m) = w m := by
  obtain ⟨u, hu'⟩ := hε.isUnit
  have hu (n : ℕ) (x : P) : ε (a ^ n) • x = u ^ n • x := by
    rw [map_pow, ← hu', ← Units.val_pow_eq_pow_val]
    rfl
  have key (y : N) : ∃ z : P, ∀ n m, ε (a ^ n) • y = v m → ε (a ^ n) • z = w m := by
    obtain ⟨n, m, h⟩ := hv.surj y
    refine ⟨(u ^ n)⁻¹ • w m, fun n' m' h' => ?_⟩
    obtain ⟨l, hl⟩ := hv.zero (a ^ n' • m - a ^ n • m') (by
      rw [map_sub, map_smulₛₗ, map_smulₛₗ, ← h, ← h', smul_smul, smul_smul, ← map_mul, ← map_mul,
        ← pow_add, ← pow_add, add_comm, sub_self])
    have h2 := congrArg w hl
    rw [map_smulₛₗ, map_sub, map_smulₛₗ, map_smulₛₗ, map_zero, hu, smul_eq_zero_iff_eq, sub_eq_zero,
      hu, hu] at h2
    rw [hu, ← smul_left_cancel_iff (u ^ n), ← h2, smul_smul, smul_smul, ← pow_add, add_comm,
      pow_add, mul_assoc, mul_inv_cancel, mul_one]
  choose W hW using key
  have hW' {y : N} {n : ℕ} {m : L} (h : ε (a ^ n) • y = v m) {z : P} (hz : ε (a ^ n) • z = w m) :
      W y = z := by
    have := (hW y n m h).trans hz.symm
    rwa [hu, hu, smul_left_cancel_iff] at this
  refine ⟨{ toFun := W, map_add' := fun y y' => ?_, map_smul' := fun c y => ?_ }, fun m =>
    hW' (n := 0) (m := m) (by simp) (by simp)⟩
  · obtain ⟨n, m, h⟩ := hv.surj y
    obtain ⟨n', m', h'⟩ := hv.surj y'
    refine hW' (n := n' + n) (m := a ^ n' • m + a ^ n • m') ?_ ?_
    · rw [smul_add, map_add, map_smulₛₗ, map_smulₛₗ, ← h, ← h', smul_smul, smul_smul, ← map_mul,
        ← map_mul, ← pow_add, ← pow_add, add_comm n]
    · rw [smul_add, map_add, map_smulₛₗ, map_smulₛₗ, ← hW y n m h, ← hW y' n' m' h', smul_smul,
        smul_smul, ← map_mul, ← map_mul, ← pow_add, ← pow_add, add_comm n]
  · obtain ⟨n, m, h⟩ := hv.surj y
    obtain ⟨l, x, hx⟩ := hε.left (c * ↑(u ^ n)⁻¹)
    have hc : ε (a ^ l) * c = ε x * ε (a ^ n) := by
      rw [← hx, map_pow ε a n, ← hu', ← Units.val_pow_eq_pow_val, mul_assoc, mul_assoc,
        Units.inv_mul, mul_one]
    refine hW' (n := l) (m := x • m) ?_ ?_
    · rw [smul_smul, hc, mul_smul, h, map_smulₛₗ]
    · rw [RingHom.id_apply, smul_smul, hc, mul_smul, hW y n m h, map_smulₛₗ]

namespace RingHom.IsFractionsAt

variable (hL : ∀ L : ModuleCat.{u} D, ∃ (N : ModuleCat.{u} E) (v : L →ₛₗ[ε] N), v.IsFractionsAt a)

include hε hL

/-- Injective modules over a ring of fractions are injective over the ring. -/
theorem injective_restrictScalars (J : ModuleCat.{u} E) [Injective J] :
    Injective ((ModuleCat.restrictScalars ε).obj J) := by
  refine ⟨fun {A B} f i _ => ?_⟩
  obtain ⟨A', v, hv⟩ := hL A
  obtain ⟨B', v', hv'⟩ := hL B
  obtain ⟨I, hI⟩ := hv.exists_lift hε (v'.comp i.hom)
  obtain ⟨F, hF⟩ := hv.exists_lift hε ((ModuleCat.semilinearMapAddEquiv ε A J).symm f)
  have hi : Function.Injective i.hom := (ModuleCat.mono_iff_injective i).1 inferInstance
  have hI' : Mono (ModuleCat.ofHom I) := (ModuleCat.mono_iff_injective _).2 <|
    (injective_iff_map_eq_zero I).2 fun y hy => by
      obtain ⟨n, x, hx⟩ := hv.surj y
      obtain ⟨l, hl⟩ := hv'.zero (i.hom x)
        ((hI x).symm.trans (by rw [← hx, map_smul, hy, smul_zero]))
      have h0 : ε (a ^ l) • ε (a ^ n) • y = 0 := by
        rw [hx, ← map_smulₛₗ, hi ((map_smul i.hom _ _).trans (hl.trans (map_zero _).symm)),
          map_zero]
      rwa [map_pow, map_pow, (hε.isUnit.pow l).smul_eq_zero, (hε.isUnit.pow n).smul_eq_zero] at h0
  let J' := Injective.factorThru (ModuleCat.ofHom F) (ModuleCat.ofHom I)
  refine ⟨ModuleCat.semilinearMapAddEquiv ε B J (J'.hom.comp v'),
    ModuleCat.hom_ext (LinearMap.ext fun x => ?_)⟩
  exact (congrArg J'.hom (hI x).symm).trans ((LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (Injective.comp_factorThru (ModuleCat.ofHom F) (ModuleCat.ofHom I))) (v x)).trans (hF x))

/-- **Extensions by modules over a ring of fractions** vanish if those of the module of fractions
do. -/
theorem subsingleton_ext_restrictScalars {M : ModuleCat.{u} D} {M' : ModuleCat.{u} E}
    {v : M →ₛₗ[ε] M'} (hv : v.IsFractionsAt a) (n : ℕ) (N : ModuleCat.{u} E)
    (hN : Subsingleton (Ext.{u} M' N (n + 1))) :
    Subsingleton (Ext.{u} M ((ModuleCat.restrictScalars ε).obj N) (n + 1)) := by
  let T (N : ModuleCat.{u} E) := ShortComplex.mk _ _ (cokernel.condition (Injective.ι N))
  have hT (N : ModuleCat.{u} E) : (T N).ShortExact := { exact := ShortComplex.exact_cokernel _ }
  have hS (N : ModuleCat.{u} E) : ((T N).map (ModuleCat.restrictScalars ε)).ShortExact :=
    { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
        ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (T N)).1 (hT N).exact)
      mono_f := (ModuleCat.mono_iff_injective _).2
        ((ModuleCat.mono_iff_injective (T N).f).1 (hT N).mono_f)
      epi_g := (ModuleCat.epi_iff_surjective _).2
        ((ModuleCat.epi_iff_surjective (T N).g).1 (hT N).epi_g) }
  have hI (N : ModuleCat.{u} E) : Injective ((T N).map (ModuleCat.restrictScalars ε)).X₂ :=
    injective_restrictScalars hε hL (Injective.under N)
  induction n generalizing N with
  | zero =>
    refine subsingleton_of_forall_eq 0 fun z => ?_
    obtain ⟨c, rfl⟩ := Ext.covariant_sequence_exact₁ _ (hS N) z (Ext.eq_zero_of_injective _)
      (zero_add 1)
    obtain ⟨c, rfl⟩ := Ext.homEquiv₀.symm.surjective c
    obtain ⟨W, hW⟩ := hv.exists_lift hε ((ModuleCat.semilinearMapAddEquiv ε M (T N).X₃).symm c)
    obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₃ _ (hT N) (Ext.mk₀ (ModuleCat.ofHom W))
      (zero_add 1) (hN.elim _ _)
    obtain ⟨b, rfl⟩ := Ext.homEquiv₀.symm.surjective b
    have hb : b ≫ (T N).g = ModuleCat.ofHom W := Ext.homEquiv₀.symm.injective (by simpa using hb)
    let b' : M ⟶ ((T N).map (ModuleCat.restrictScalars ε)).X₂ :=
      ModuleCat.semilinearMapAddEquiv ε M M' v ≫ (ModuleCat.restrictScalars ε).map b
    have hc : b' ≫ ((T N).map (ModuleCat.restrictScalars ε)).g = c :=
      ModuleCat.hom_ext (LinearMap.ext fun m =>
        (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hb) (v m)).trans (hW m))
    rw [← hc, Ext.homEquiv₀_symm_apply, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
      (hS N).comp_extClass]
    exact Ext.comp_zero ..
  | succ n ih =>
    refine subsingleton_of_forall_eq 0 fun z => ?_
    obtain ⟨c, rfl⟩ := Ext.covariant_sequence_exact₁ _ (hS N) z (Ext.eq_zero_of_injective _) rfl
    have h := ih (T N).X₃ <| subsingleton_of_forall_eq 0 fun x => by
      obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₃ _ (hT N) x rfl (hN.elim _ _)
      rw [y.eq_zero_of_injective (I := Injective.under N), Ext.zero_comp]
    exact (congrArg (Ext.comp · _ _) (h.elim c 0)).trans (Ext.zero_comp ..)

end RingHom.IsFractionsAt

end
