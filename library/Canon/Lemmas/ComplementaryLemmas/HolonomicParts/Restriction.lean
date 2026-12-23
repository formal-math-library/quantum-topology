import Canon.Lemmas.ComplementaryLemmas.DirectImage.Identity
import Canon.Lemmas.ComplementaryLemmas.HolonomicParts.Clopen
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Retract

/-!
# Restricting holonomic D-modules to an open and closed part

If `M` is a holonomic D-module on a scheme of pure dimension, then so is its restriction to every
open and closed part of pure dimension (`IsClopen.isHolonomicDModule_inverseImage`).  For the
restriction is a direct summand of `M` (`IsClopen.nonempty_retract`), and the extensions by the
differential operators on the part are computed over the differential operators on the whole
(`subsingleton_ext`).
-/

universe u

noncomputable section

namespace ComplementaryLemmas.HolonomicParts

open CategoryTheory Algebra MulOpposite TensorProduct DirectImage

theorem subsingleton_ext_of_retract {C : Type*} [Category C] [Abelian C] [HasExt.{u} C]
    {X Y X' Y' : C} (r : Retract X X') (s : Retract Y Y') (n : ℕ)
    [h : Subsingleton (Abelian.Ext.{u} X' Y' n)] : Subsingleton (Abelian.Ext.{u} X Y n) := by
  have key (x : Abelian.Ext.{u} X Y n) : x = 0 := by
    have h1 : ((Abelian.Ext.mk₀ r.r).comp x (zero_add n)).comp (Abelian.Ext.mk₀ s.i) (add_zero n) =
        0 := Subsingleton.elim _ _
    have h2 : x = (Abelian.Ext.mk₀ r.i).comp ((((Abelian.Ext.mk₀ r.r).comp x (zero_add n)).comp
        (Abelian.Ext.mk₀ s.i) (add_zero n)).comp (Abelian.Ext.mk₀ s.r) (add_zero n))
          (zero_add n) := by
      simp
    rw [h2, h1]
    simp
  exact ⟨fun x y => (key x).trans (key y).symm⟩

theorem subsingleton_ext_of_isZero {C : Type*} [Category C] [Abelian C] [HasExt.{u} C]
    {X : C} (h : Limits.IsZero X) (Y : C) (n : ℕ) : Subsingleton (Abelian.Ext.{u} X Y n) := by
  have key (x : Abelian.Ext.{u} X Y n) : x = 0 := by
    have h1 : x = (Abelian.Ext.mk₀ (𝟙 X)).comp x (zero_add n) := by simp
    rw [h1, h.eq_of_src (𝟙 X) 0]
    simp
  exact ⟨fun x y => (key x).trans (key y).symm⟩

section Rings

variable {R S : Type u} [Ring R] [Ring S] {π : R →+* S}

theorem restrictScalars_exact : Limits.PreservesFiniteLimits (ModuleCat.restrictScalars.{u} π) ∧
    Limits.PreservesFiniteColimits (ModuleCat.restrictScalars.{u} π) := by
  refine ((Functor.exact_tfae (ModuleCat.restrictScalars.{u} π)).out 1 3).1 fun T hT => ?_
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hT ⊢
  exact hT

variable (π) in
theorem finite_of_restrictScalars {N : ModuleCat.{u} S}
    (h : Module.Finite R ((ModuleCat.restrictScalars.{u} π).obj N)) : Module.Finite S N := by
  let : Module R N := Module.compHom N π
  let : SMul R S := ⟨fun r s => π r * s⟩
  have : IsScalarTower R S N := ⟨fun r s n => mul_smul (π r) s n⟩
  have : Module.Finite R N := h
  exact .of_restrictScalars_finite R S N

theorem finite_of_retract {N : ModuleCat.{u} S} {M : ModuleCat.{u} R}
    (r : Retract ((ModuleCat.restrictScalars.{u} π).obj N) M) [Module.Finite R M] :
    Module.Finite S N :=
  finite_of_restrictScalars π (.of_surjective r.r.hom fun x =>
    ⟨r.i.hom x, congr(($(r.retract)).hom x)⟩)

theorem restrictScalars_full (hπ : Function.Surjective π) :
    (ModuleCat.restrictScalars.{u} π).Full where
  map_surjective {M N} g := ⟨ModuleCat.ofHom
    { toFun m := g.hom m
      map_add' := map_add g.hom
      map_smul' s m := by
        obtain ⟨r, rfl⟩ := hπ s
        exact g.hom.map_smul r m }, rfl⟩

theorem projective_compHom (j : S →+ R) (hj : ∀ r s, j (π r * s) = r * j s)
    (hjπ : ∀ s, π (j s) = s) (P : Type u) [AddCommGroup P] [Module S P]
    [h : Module.Projective S P] :
    letI := Module.compHom P π
    Module.Projective R P := by
  let := Module.compHom P π
  obtain ⟨t, ht⟩ := h.out
  refine ⟨{ toFun p := (t p).mapRange j j.map_zero
            map_add' p q := ?_
            map_smul' r p := ?_ }, fun p => ?_⟩
  · rw [map_add]
    exact Finsupp.mapRange_add (map_add j) _ _
  · ext q
    change j (t (π r • p) q) = r * j (t p q)
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, hj]
  · refine Eq.trans ?_ (ht p)
    change ((t p).mapRange j j.map_zero).sum (fun q r => π r • q) = (t p).sum fun q s => s • q
    rw [Finsupp.sum_mapRange_index fun q => by rw [map_zero, zero_smul]]
    simp only [hjπ]

/-- If the quotient `S` of `R` is a direct summand of `R` as a left module, restriction of scalars
preserves projective modules. -/
theorem preservesProjectiveObjects (j : S →+ R) (hj : ∀ r s, j (π r * s) = r * j s)
    (hjπ : ∀ s, π (j s) = s) :
    (ModuleCat.restrictScalars.{u} π).PreservesProjectiveObjects where
  projective_obj {P} hP :=
    have : Module.Projective S P := (IsProjective.iff_projective (R := S) P).2 hP
    (IsProjective.iff_projective (R := R) ((ModuleCat.restrictScalars.{u} π).obj P)).1
      (projective_compHom j hj hjπ P)

/-- If the quotient `S` of `R` is a direct summand of `R` as a left module, then an `S`-module that
is a summand of an `R`-module `M` has no extensions by `S` in a degree in which `M` has none by
`R`. -/
theorem subsingleton_ext (j : S →+ R) (hj : ∀ r s, j (π r * s) = r * j s)
    (hjπ : ∀ s, π (j s) = s) {N : ModuleCat.{u} S} {M : ModuleCat.{u} R}
    (r : Retract ((ModuleCat.restrictScalars.{u} π).obj N) M) (n : ℕ)
    [Subsingleton (Abelian.Ext.{u} M (ModuleCat.of R R) n)] :
    Subsingleton (Abelian.Ext.{u} N (ModuleCat.of S S) n) := by
  have := restrictScalars_full fun s => ⟨j s, hjπ s⟩
  have := preservesProjectiveObjects j hj hjπ
  obtain ⟨_, _⟩ := restrictScalars_exact (π := π)
  let s : Retract ((ModuleCat.restrictScalars.{u} π).obj (ModuleCat.of S S)) (ModuleCat.of R R) :=
    { i := ModuleCat.ofHom (X := (ModuleCat.restrictScalars.{u} π).obj (ModuleCat.of S S))
        { toFun := j, map_add' := map_add j, map_smul' := hj }
      r := ModuleCat.ofHom (Y := (ModuleCat.restrictScalars.{u} π).obj (ModuleCat.of S S))
        { toFun := π, map_add' := map_add π, map_smul' := map_mul π }
      retract := ModuleCat.hom_ext (LinearMap.ext hjπ) }
  have := subsingleton_ext_of_retract r s n
  exact ((ModuleCat.restrictScalars.{u} π).mapExt_bijective_of_preservesProjectiveObjects N
    (ModuleCat.of S S) n).injective.subsingleton

end Rings

section Balanced

variable {D E : Type u} [Ring D] [Ring E] {T : Type u} [AddCommGroup T] [Module E T]
  [Module Dᵐᵒᵖ T] {M : ModuleCat.{u} D}

/-- A balanced biadditive map defines an additive map on the balanced tensor product. -/
def balancedAddLift [SMulCommClass E Dᵐᵒᵖ T] {P : Type u} [AddCommGroup P] (f : T →+ M →+ P)
    (h : ∀ (d : D) t m, f (op d • t) m = f t (d • m)) :
    (ModuleCat.balancedTensor (D := D) (E := E) T).obj M →+ P :=
  let F : T ⊗[ℤ] M →+ P := TensorProduct.liftAddHom f fun _ _ _ => by simp
  QuotientAddGroup.lift (ModuleCat.balancedRel (D := D) (E := E) T M).toAddSubgroup F fun z hz => by
    have key : ∀ Q : E, F (Q • z) = 0 := by
      refine Submodule.span_induction (p := fun z _ => ∀ Q : E, F (Q • z) = 0) ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨⟨d, t, m⟩, rfl⟩ Q
        rw [smul_sub, map_sub, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_comm]
        exact sub_eq_zero.2 (h d (Q • t) m)
      · intro Q
        rw [smul_zero, map_zero]
      · intro x y _ _ hx hy Q
        rw [smul_add, map_add, hx, hy, add_zero]
      · intro Q' x _ hx Q
        rw [← mul_smul, hx]
    have := key 1
    rwa [one_smul] at this

variable (M) in
/-- If the bimodule `T` is generated by `t₀`, with `ρ t` the coefficient of `t`, then `T ⊗_D M` is a
direct summand of `M`. -/
def balancedRetract [SMulCommClass E Dᵐᵒᵖ T] (π : D →+* E) (t₀ : T) (ρ : T →+ D)
    (h₁ : ∀ d : D, op d • t₀ = π d • t₀) (h₂ : ∀ t, op (ρ t) • t₀ = t)
    (h₃ : ∀ (d : D) t, ρ (op d • t) = ρ t * d) (h₄ : ∀ (d : D) t, ρ (π d • t) = d * ρ t) :
    Retract ((ModuleCat.restrictScalars.{u} π).obj
      ((ModuleCat.balancedTensor (D := D) (E := E) T).obj M)) M :=
  let F : (ModuleCat.balancedTensor (D := D) (E := E) T).obj M →+ M :=
    balancedAddLift ((AddMonoidHom.smul (R := D) (M := M)).comp ρ) fun d t m =>
      (congrArg (· • m) (h₃ d t)).trans (mul_smul _ _ _)
  have hF (t : T) (m : M) : F (balancedMk t m) = ρ t • m := rfl
  have h₅ (d : D) (x) : F (π d • x) = d • F x := by
    induction x using balanced_induction with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | mk t m => rw [smul_balancedMk, hF, hF, h₄, mul_smul]
    | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
  have h₆ (x) : balancedMk (E := E) t₀ (F x) = x := by
    induction x using balanced_induction with
    | zero => rw [map_zero, balancedMk_zero]
    | mk t m => rw [hF, balancedMk_smul, h₂]
    | add x y hx hy => rw [map_add, balancedMk_add, hx, hy]
  { i := ModuleCat.ofHom (X := (ModuleCat.restrictScalars.{u} π).obj
        ((ModuleCat.balancedTensor (D := D) (E := E) T).obj M)) { F with map_smul' := h₅ }
    r := ModuleCat.ofHom (Y := (ModuleCat.restrictScalars.{u} π).obj
        ((ModuleCat.balancedTensor (D := D) (E := E) T).obj M))
      { toFun := balancedMk (E := E) t₀
        map_add' := balancedMk_add t₀
        map_smul' d m := (balancedMk_smul d t₀ m).trans (congrArg (balancedMk · m) (h₁ d)) }
    retract := ModuleCat.hom_ext (LinearMap.ext h₆) }

end Balanced

namespace IsClopen

variable {k A B : Type u} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  {φ : A →ₐ[k] B} {e : A} (h : IsClopen φ e) (M : ModuleCat.{u} (diffOp k A))

/-- The restriction of a D-module to an open and closed part is a direct summand of it. -/
theorem nonempty_retract : Nonempty
    (Retract ((ModuleCat.restrictScalars.{u} h.restrict).obj ((inverseImage φ).obj M)) M) := by
  have r := balancedRetract (D := diffOp k A) (E := diffOp k B) (T := diffOpAlong φ) M h.restrict
    (diffOpAlongUnit φ) h.extendOp (by exact h.op_smul_unit) (by exact h.op_extendOp_smul_unit)
    (by exact fun _ _ => rfl) (by exact h.extendOp_restrict_smul)
  exact ⟨r⟩

variable {M} in
include h in
/-- A D-module without extensions by the operators in a degree has none after restriction to an open
and closed part. -/
theorem subsingleton_ext (n : ℕ)
    [Subsingleton (Abelian.Ext.{u} M (ModuleCat.of (diffOp k A) (diffOp k A)) n)] :
    Subsingleton (Abelian.Ext.{u} ((inverseImage φ).obj M)
      (ModuleCat.of (diffOp k B) (diffOp k B)) n) := by
  obtain ⟨r⟩ := h.nonempty_retract M
  exact HolonomicParts.subsingleton_ext h.inclusion h.inclusion_restrict_mul h.restrict_inclusion r
    n

include h in
/-- A minimal prime of an open and closed part is one of the whole. -/
theorem comap_mem_minimalPrimes {p : Ideal B} (hp : p ∈ minimalPrimes B) :
    p.comap φ.toRingHom ∈ minimalPrimes A := by
  have := hp.1.1
  refine ⟨⟨inferInstance, bot_le⟩, fun q hq hqp => ?_⟩
  have := hq.1
  have he : e ∈ q := by
    refine (hq.1.mem_or_mem (x := e) (y := 1 - e) ?_).resolve_right fun h1 => ?_
    · rw [mul_sub, mul_one, h.idem.eq, sub_self]
      exact zero_mem q
    · refine (Ideal.ne_top_iff_one p).1 hp.1.1.ne_top ?_
      have h2 : φ (1 - e) ∈ p := hqp h1
      rwa [map_sub, map_one, h.map_eq_zero, sub_zero] at h2
  have hk : RingHom.ker φ.toRingHom ≤ q := by
    refine le_trans (le_of_eq h.ker_eq) ?_
    rwa [Ideal.span_singleton_le_iff_mem]
  have hq' := Ideal.map_isPrime_of_surjective (f := φ.toRingHom) h.surjective hk
  have h3 := hp.2 ⟨hq', bot_le⟩ (Ideal.map_le_iff_le_comap.2 hqp)
  refine (Ideal.comap_mono h3).trans ?_
  rw [Ideal.comap_map_of_surjective φ.toRingHom h.surjective]
  exact sup_le le_rfl hk

include h in
/-- An open and closed part of pure dimension of a scheme of pure dimension has its dimension. -/
theorem ringKrullDim_eq [Nontrivial B]
    (hA : ∀ p ∈ minimalPrimes A, ringKrullDim (A ⧸ p) = ringKrullDim A)
    (hB : ∀ p ∈ minimalPrimes B, ringKrullDim (B ⧸ p) = ringKrullDim B) :
    ringKrullDim A = ringKrullDim B := by
  obtain ⟨p, hp⟩ := Ideal.nonempty_minimalPrimes (bot_ne_top (α := Ideal B))
  rw [← hA _ (h.comap_mem_minimalPrimes hp), ← hB _ hp]
  exact ringKrullDim_eq_of_ringEquiv (RingEquiv.ofBijective (Ideal.quotientMap p φ.toRingHom le_rfl)
    ⟨Ideal.quotientMap_injective, Ideal.quotientMap_surjective h.surjective⟩)

include h in
/-- **Restricting a holonomic D-module** to an open and closed part gives a holonomic D-module. -/
theorem isHolonomicDModule_inverseImage
    (hA : ∀ p ∈ minimalPrimes A, ringKrullDim (A ⧸ p) = ringKrullDim A)
    (hB : ∀ p ∈ minimalPrimes B, ringKrullDim (B ⧸ p) = ringKrullDim B)
    (hM : IsHolonomicDModule k A hA M) :
    IsHolonomicDModule k B hB ((inverseImage φ).obj M) := by
  refine ⟨?_, fun j hj => ?_⟩
  · have := hM.1
    obtain ⟨r⟩ := h.nonempty_retract M
    exact finite_of_retract r
  · rcases subsingleton_or_nontrivial B with hB' | hB'
    · have : Subsingleton (diffOp k B) :=
        ⟨fun P Q => Subtype.ext (LinearMap.ext fun b => Subsingleton.elim _ _)⟩
      have := Module.subsingleton (diffOp k B) ((inverseImage φ).obj M)
      exact subsingleton_ext_of_isZero (ModuleCat.isZero_of_subsingleton _) _ j
    · have := hM.2 j (h.ringKrullDim_eq hA hB ▸ hj)
      exact h.subsingleton_ext j

end IsClopen

end ComplementaryLemmas.HolonomicParts
