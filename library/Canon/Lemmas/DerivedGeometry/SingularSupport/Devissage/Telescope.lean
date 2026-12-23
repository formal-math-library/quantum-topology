import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.LocalizedModule.Basic

/-!
# Classes of modules closed under two out of three and countable direct sums

A class of modules containing zero is a dévissage class if, for every short exact sequence, it
contains each
term as soon as it contains the other two, and if it is closed under countable direct sums and
isomorphisms. The modules whose images in a stable category lie in a given localising subcategory
form such a class. It contains the colimit of a sequence of its members, being the cokernel of
`1 - shift` on their direct sum; so it is stable under inverting one element.

## Main results

* `CategoryTheory.ObjectProperty.IsDevissageClass`: the closure conditions.
* `CategoryTheory.ObjectProperty.IsDevissageClass.of_sequence`: sequential colimits.
* `CategoryTheory.ObjectProperty.IsDevissageClass.of_isLocalizedModule`: localisation away from
  an element.
-/

universe u

open DirectSum

namespace CategoryTheory.ObjectProperty

variable {R : Type u} [CommRing R]

/-- Containing zero, closed under two out of three in short exact sequences, countable direct sums
and isomorphisms. -/
structure IsDevissageClass (P : ObjectProperty (ModuleCat.{u} R)) : Prop where
  /-- The class contains the zero modules. -/
  of_subsingleton : ∀ (M : ModuleCat.{u} R) [Subsingleton M], P M
  /-- The class is closed under isomorphisms. -/
  of_iso : ∀ {M N : ModuleCat.{u} R}, (M ≅ N) → P M → P N
  /-- A first term lies in the class with the other two. -/
  obj₁ : ∀ {S : ShortComplex (ModuleCat.{u} R)}, S.ShortExact → P S.X₂ → P S.X₃ → P S.X₁
  /-- A middle term lies in the class with the other two. -/
  obj₂ : ∀ {S : ShortComplex (ModuleCat.{u} R)}, S.ShortExact → P S.X₁ → P S.X₃ → P S.X₂
  /-- A last term lies in the class with the other two. -/
  obj₃ : ∀ {S : ShortComplex (ModuleCat.{u} R)}, S.ShortExact → P S.X₁ → P S.X₂ → P S.X₃
  /-- The class is closed under countable direct sums. -/
  directSum : ∀ X : ℕ → ModuleCat.{u} R, (∀ n, P (X n)) →
    P (ModuleCat.of R (⨁ n, X n))

/-- Composite of `k` consecutive maps of a sequence, starting at the term `n`. -/
def sequencePush {X : ℕ → Type u} [∀ n, AddCommGroup (X n)] [∀ n, Module R (X n)]
    (s : ∀ n, X n →ₗ[R] X (n + 1)) : ∀ (k n : ℕ), X n →ₗ[R] X (n + k)
  | 0, _ => LinearMap.id
  | k + 1, n => s (n + k) ∘ₗ sequencePush s k n

namespace IsDevissageClass

variable {P : ObjectProperty (ModuleCat.{u} R)} (hP : P.IsDevissageClass)
include hP

/-- A module linearly equivalent to a member is a member. -/
theorem of_linearEquiv {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (h : P (ModuleCat.of R M)) : P (ModuleCat.of R N) :=
  hP.of_iso e.toModuleIso h

/-- A first term lies in the class with the other two, for linear maps. -/
theorem of_exact₁ {A B C : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hf : Function.Injective f)
    (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (hB : P (ModuleCat.of R B)) (hC : P (ModuleCat.of R C)) : P (ModuleCat.of R A) :=
  hP.obj₁ (ModuleCat.shortComplex_shortExact
    (ModuleCat.shortComplexOfCompEqZero f g hfg.linearMap_comp_eq_zero) hfg hf hg) hB hC

/-- A middle term lies in the class with the other two, for linear maps. -/
theorem of_exact₂ {A B C : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hf : Function.Injective f)
    (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (hA : P (ModuleCat.of R A)) (hC : P (ModuleCat.of R C)) : P (ModuleCat.of R B) :=
  hP.obj₂ (ModuleCat.shortComplex_shortExact
    (ModuleCat.shortComplexOfCompEqZero f g hfg.linearMap_comp_eq_zero) hfg hf hg) hA hC

/-- A last term lies in the class with the other two, for linear maps. -/
theorem of_exact₃ {A B C : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hf : Function.Injective f)
    (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (hA : P (ModuleCat.of R A)) (hB : P (ModuleCat.of R B)) : P (ModuleCat.of R C) :=
  hP.obj₃ (ModuleCat.shortComplex_shortExact
    (ModuleCat.shortComplexOfCompEqZero f g hfg.linearMap_comp_eq_zero) hfg hf hg) hA hB

/-- A module whose every element comes from a term of a sequence of members, and in which a term
dies only if it dies further along the sequence, is a member. -/
theorem of_sequence {X : ℕ → Type u} [∀ n, AddCommGroup (X n)] [∀ n, Module R (X n)]
    {Y : Type u} [AddCommGroup Y] [Module R Y] (s : ∀ n, X n →ₗ[R] X (n + 1))
    (ι : ∀ n, X n →ₗ[R] Y) (hι : ∀ n, ι (n + 1) ∘ₗ s n = ι n)
    (hsurj : ∀ y : Y, ∃ n x, ι n x = y)
    (hker : ∀ n x, ι n x = 0 → ∃ k, sequencePush s k n x = 0)
    (hX : ∀ n, P (ModuleCat.of R (X n))) : P (ModuleCat.of R Y) := by
  classical
  let S : (⨁ n, X n) →ₗ[R] ⨁ n, X n :=
    toModule R ℕ _ fun n => lof R ℕ X (n + 1) ∘ₗ s n
  let d : (⨁ n, X n) →ₗ[R] ⨁ n, X n := LinearMap.id - S
  let q : (⨁ n, X n) →ₗ[R] Y := toModule R ℕ Y ι
  have hsum : P (ModuleCat.of R (⨁ n, X n)) := hP.directSum (fun n => ModuleCat.of R (X n)) hX
  have hd : ∀ n x, d (lof R ℕ X n x) = lof R ℕ X n x - lof R ℕ X (n + 1) (s n x) := by
    intro n x
    simp [d, S]
  have hS : ∀ v, component R ℕ X 0 (S v) = 0 ∧
      ∀ i, component R ℕ X (i + 1) (S v) = s i (component R ℕ X i v) := by
    intro v
    induction v using DirectSum.induction_on with
    | zero => simp
    | of n x =>
      rw [← lof_eq_of R, toModule_lof, LinearMap.comp_apply]
      refine ⟨by simp [component.of], fun i => ?_⟩
      obtain rfl | h := eq_or_ne n i
      · simp
      · simp [component.of, h]
    | add v w hv hw => simp [map_add, hv.1, hw.1, fun i => hv.2 i, fun i => hw.2 i]
  have hinj : Function.Injective d := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hc : ∀ i, component R ℕ X i v = component R ℕ X i (S v) := fun i =>
      congrArg (component R ℕ X i) (sub_eq_zero.1 hv)
    refine ext_component R fun i => ?_
    rw [map_zero]
    induction i with
    | zero => rw [hc, (hS v).1]
    | succ i ih => rw [hc, (hS v).2, ih, map_zero]
  have hpush : ∀ k n x, lof R ℕ X n x - lof R ℕ X (n + k) (sequencePush s k n x) ∈
      LinearMap.range d := by
    intro k n x
    induction k with
    | zero => simp [sequencePush]
    | succ k ih =>
      have := (LinearMap.range d).add_mem ih ⟨_, hd (n + k) (sequencePush s k n x)⟩
      rw [sub_add_sub_cancel] at this
      exact this
  have hlast : ∀ v, ∀ N, (∀ i, N < i → component R ℕ X i v = 0) →
      ∃ z : X N, v - lof R ℕ X N z ∈ LinearMap.range d := by
    intro v N
    induction N generalizing v with
    | zero =>
      intro hv
      refine ⟨component R ℕ X 0 v, ?_⟩
      convert (LinearMap.range d).zero_mem
      refine sub_eq_zero.2 (ext_component R fun i => ?_)
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp
      · simp [component.of, hv i hi, hi.ne]
    | succ N ih =>
      intro hv
      obtain ⟨z, hz⟩ := ih (v - lof R ℕ X (N + 1) (component R ℕ X (N + 1) v)) fun i hi => by
        rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hi) with h | h
        · simp [component.of, hv i h, h.ne]
        · subst h; simp
      refine ⟨component R ℕ X (N + 1) v + s N z, ?_⟩
      have := (LinearMap.range d).add_mem hz ⟨_, hd N z⟩
      rw [map_add]
      convert this using 1
      abel
  have hqd : ∀ v, q (d v) = 0 := by
    intro v
    induction v using DirectSum.induction_on with
    | zero => simp
    | of n x =>
      rw [← lof_eq_of R, hd, map_sub, toModule_lof, toModule_lof, sub_eq_zero]
      exact (LinearMap.congr_fun (hι n) x).symm
    | add v w hv hw => simp [map_add, hv, hw]
  refine hP.of_exact₃ d q hinj (fun y => ?_) (fun v => ⟨fun hv => ?_, ?_⟩) hsum hsum
  · obtain ⟨n, x, rfl⟩ := hsurj y
    exact ⟨lof R ℕ X n x, toModule_lof R n x⟩
  · obtain ⟨N, hN⟩ : ∃ N, ∀ i, N < i → component R ℕ X i v = 0 :=
      ⟨(DFinsupp.support v).sup id, fun i hi => DFinsupp.notMem_support_iff.1 fun h =>
        (Finset.le_sup (f := id) h).not_gt hi⟩
    obtain ⟨z, hz⟩ := hlast v N hN
    have hz₀ : ι N z = 0 := by
      obtain ⟨w, hw⟩ := hz
      have := hqd w
      rw [hw, map_sub, hv, zero_sub, neg_eq_zero, toModule_lof] at this
      exact this
    obtain ⟨k, hk⟩ := hker N z hz₀
    have := (LinearMap.range d).add_mem hz (hpush k N z)
    rw [hk, map_zero, sub_zero, sub_add_cancel] at this
    exact this
  · rintro ⟨w, rfl⟩
    exact hqd w

/-- The localisation of a member away from an element is a member. -/
theorem of_isLocalizedModule {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (f : R) (l : M →ₗ[R] N) [IsLocalizedModule (.powers f) l]
    (hM : P (ModuleCat.of R M)) : P (ModuleCat.of R N) := by
  let μ : ∀ n : ℕ, Submonoid.powers f := fun n => ⟨f ^ n, n, rfl⟩
  let ι : ℕ → M →ₗ[R] N := fun n =>
    { toFun := fun x => IsLocalizedModule.mk' l x (μ n)
      map_add' := fun x y => IsLocalizedModule.mk'_add l x y (μ n)
      map_smul' := fun r x => IsLocalizedModule.mk'_smul l r x (μ n) }
  let s : ℕ → M →ₗ[R] M := fun _ => f • LinearMap.id
  have hpush : ∀ k n x, sequencePush s k n x = f ^ k • x := by
    intro k n x
    induction k with
    | zero => simp [sequencePush]
    | succ k ih =>
      change f • sequencePush s k n x = _
      rw [ih, smul_smul, pow_succ']
  refine hP.of_sequence (X := fun _ => M) s ι (fun n => LinearMap.ext fun x => ?_) (fun y => ?_)
    (fun n x hx => ?_) fun _ => hM
  · change IsLocalizedModule.mk' l (f • x) (μ (n + 1)) = IsLocalizedModule.mk' l x (μ n)
    rw [show μ (n + 1) = (⟨f, 1, pow_one f⟩ : Submonoid.powers f) * μ n from
      Subtype.ext (pow_succ' f n)]
    exact IsLocalizedModule.mk'_cancel_left (f := l) x (⟨f, 1, pow_one f⟩ : Submonoid.powers f) (μ n)
  · obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, hx⟩ := IsLocalizedModule.surj (.powers f) l y
    exact ⟨n, x, IsLocalizedModule.mk'_eq_iff.2 hx.symm⟩
  · obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalizedModule.mk'_eq_zero' l (μ n)).1 hx
    exact ⟨k, (hpush k n x).trans hk⟩

end IsDevissageClass

end CategoryTheory.ObjectProperty
