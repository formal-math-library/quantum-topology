import Canon.AlgebraicTopology.Localization.NilpotentSpace
import Canon.AlgebraicTopology.Localization.Bousfield
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Finiteness.Prod

section NilpotentSpaceSanity

universe u u' v w

open scoped Topology

/-- Degenerate case: a space whose homotopy groups `πₙ`, `n ≥ 1`, are all trivial (the empty
space, a point) is A-nilpotent for every `A`, even the empty collection. -/
theorem isANilpotentSpace_of_subsingleton (A : ∀ (M : Type v) [CommGroup M], Prop) (X : Type u)
    [TopologicalSpace X] (h : ∀ (x : X) (n : ℕ), Subsingleton (π_ (n + 1) X x)) :
    IsANilpotentSpace A X := by
  intro x n
  have := h x n
  refine ⟨fun _ ↦ ⊤, 0, ⟨⟨rfl, Subgroup.eq_bot_of_subsingleton _,
    fun j hj ↦ absurd hj (Nat.not_lt_zero j), fun j hj ↦ absurd hj (Nat.not_lt_zero j),
    fun _ _ _ _ _ ↦ Subgroup.mem_top _, fun j hj ↦ absurd hj (Nat.not_lt_zero j),
    fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩, fun _ _ _ _ _ _ _ ↦ Subgroup.mem_top _,
    fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩⟩

/-- Agreement: an A-nilpotent space is nilpotent in the sense of `NilpotentSpace`
(ht-def-nilpotent-space-2, the case `A = Ab`). -/
theorem IsANilpotentSpace.nilpotentSpace {A : ∀ (M : Type v) [CommGroup M], Prop} {X : Type u}
    [TopologicalSpace X] (hX : IsANilpotentSpace A X) : NilpotentSpace X := by
  refine ⟨fun x n ↦ ?_⟩
  obtain ⟨H, q, hH⟩ := hX x n
  have hS := hH.isACentralSeries
  have act : ∀ (γ : Path x x) (a b : π_ (n + 1) X x), HomotopyGroup.PathAction γ a b →
      HomotopyGroup.SMulRel (FundamentalGroup.Concat.mk γ) a b := by
    rintro γ a b ⟨f, g, hf, hg, K, hK⟩
    exact ⟨f, g, hf, hg, K, γ, rfl, hK⟩
  refine ⟨fun i ↦ H (min i q), by simpa using hS.zero_eq_top,
    ⟨q, by simpa using hS.length_eq_bot⟩, fun i ↦ ?_⟩
  rcases lt_or_ge i q with hi | hi
  · simp only [Nat.min_eq_left hi.le, Nat.min_eq_left (show i + 1 ≤ q from hi)]
    refine ⟨hS.succ_le i hi, fun a _ b hb ↦ ?_, fun a ha b _ ↦ hS.commutator_mem i hi a ha b,
      fun γ a b hab ha ↦ ⟨hH.act_mem i hi.le _ a b (act γ a b hab) ha,
        hH.act_mul_inv_mem i hi _ a b (act γ a b hab) ha⟩⟩
    have := hS.smul_mem (i + 1) hi (ConjAct.toConjAct a) b hb
    rwa [ConjAct.toConjAct_smul] at this
  · simp only [Nat.min_eq_right hi, Nat.min_eq_right (show q ≤ i + 1 by omega)]
    exact ⟨le_rfl, fun a ha b hb ↦ mul_mem (mul_mem ha hb) (inv_mem ha),
      fun a ha b hb ↦ mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb),
      fun γ a b hab ha ↦ ⟨hH.act_mem q le_rfl _ a b (act γ a b hab) ha,
        mul_mem (hH.act_mem q le_rfl _ a b (act γ a b hab) ha) (inv_mem ha)⟩⟩

/-- If `A` contains only trivial groups, the homotopy groups of an A-nilpotent space vanish. -/
theorem IsANilpotentSpace.subsingleton {A : ∀ (M : Type v) [CommGroup M], Prop}
    (hA : ∀ (M : Type v) [CommGroup M], A M → Subsingleton M) {X : Type u} [TopologicalSpace X]
    (hX : IsANilpotentSpace A X) (x : X) (n : ℕ) : Subsingleton (π_ (n + 1) X x) := by
  obtain ⟨H, q, hH⟩ := hX x n
  have hS := hH.isACentralSeries
  have step : ∀ j < q, H (j + 1) = ⊥ → H j = ⊥ := by
    intro j hj hbot
    obtain ⟨M, _, p, hAM, -, hker⟩ := hS.quotient_mem j hj
    have := hA M hAM
    refine (Subgroup.eq_bot_iff_forall _).2 fun g hg ↦ ?_
    have hmem : (⟨g, hg⟩ : H j) ∈ (H (j + 1)).subgroupOf (H j) := by
      rw [← hker]
      exact (MonoidHom.mem_ker).2 (Subsingleton.elim _ _)
    rw [Subgroup.mem_subgroupOf, hbot] at hmem
    exact (Subgroup.mem_bot).1 hmem
  have key : ∀ k ≤ q, H (q - k) = ⊥ := by
    intro k
    induction k with
    | zero => intro _; simpa using hS.length_eq_bot
    | succ k ih =>
      intro hk
      refine step (q - (k + 1)) (by omega) ?_
      rw [show q - (k + 1) + 1 = q - k by omega]
      exact ih (by omega)
  have h0 : (⊤ : Subgroup (π_ (n + 1) X x)) = ⊥ := by
    rw [← hS.zero_eq_top]
    simpa using key q le_rfl
  refine ⟨fun a b ↦ ?_⟩
  have ha : a ∈ (⊥ : Subgroup (π_ (n + 1) X x)) := h0 ▸ Subgroup.mem_top a
  have hb : b ∈ (⊥ : Subgroup (π_ (n + 1) X x)) := h0 ▸ Subgroup.mem_top b
  rw [Subgroup.mem_bot] at ha hb
  rw [ha, hb]

/-- The homotopy groups `πₙ`, `n ≥ 1`, of an A-nilpotent space are nilpotent groups; for `n = 1`
this is the source's ⸢`π₁(X)` is A-nilpotent⸣. -/
theorem IsANilpotentSpace.isNilpotent {A : ∀ (M : Type v) [CommGroup M], Prop} {X : Type u}
    [TopologicalSpace X] (hX : IsANilpotentSpace A X) (x : X) (n : ℕ) :
    Group.IsNilpotent (π_ (n + 1) X x) := by
  obtain ⟨H, q, hH⟩ := hX x n
  have hS := hH.isACentralSeries
  refine (Subgroup.nilpotent_iff_finite_descending_central_series _).2 ⟨q, fun i ↦ H (min i q),
    ⟨by simpa using hS.zero_eq_top, fun g i hg y ↦ ?_⟩, by simpa using hS.length_eq_bot⟩
  rcases lt_or_ge i q with hi | hi
  · simp only [Nat.min_eq_left hi.le, Nat.min_eq_left (show i + 1 ≤ q from hi)] at hg ⊢
    rw [commutatorElement_def]
    exact hS.commutator_mem i hi g hg y
  · simp only [Nat.min_eq_right hi, Nat.min_eq_right (show q ≤ i + 1 by omega)] at hg ⊢
    rw [hS.length_eq_bot, Subgroup.mem_bot] at hg ⊢
    rw [hg]
    exact commutatorElement_one_left y

/-- `f_*` of the identity map is the identity of `πₙ(X, x)`. -/
theorem HomotopyGroup.map_id_apply {X : Type u} [TopologicalSpace X] (x : X) (n : ℕ)
    (c : π_ (n + 1) X x) : HomotopyGroup.map (ContinuousMap.id X) x n c = c :=
  Quotient.inductionOn c fun _ ↦ rfl

/-- Auxiliary: the identity map induces the identity of `π₁(X, x)`. -/
theorem FundamentalGroup.Concat.map_id_apply {X : Type u} [TopologicalSpace X] {x : X}
    (α : FundamentalGroup.Concat X x) :
    FundamentalGroup.Concat.map (ContinuousMap.id X) rfl α = α := by
  obtain ⟨β⟩ := α
  show MulOpposite.op (FundamentalGroup.mapOfEq (ContinuousMap.id X) rfl β) = MulOpposite.op β
  rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
  rcases β with ⟨p⟩
  rfl

/-- The identity map of an A-nilpotent space is an A-map, for the same A-central series with
the same quotients on both sides. -/
theorem ContinuousMap.isAMap_id (A : CommGroupSubcategory.{v, w}) {X : Type u} [TopologicalSpace X]
    {H : ∀ (x : X) (n : ℕ), ℕ → Subgroup (π_ (n + 1) X x)} {q : X → ℕ → ℕ}
    (hH : ∀ x n, Subgroup.IsACentralRelSeries A.Obj
      (HomotopyGroup.SMulRel (N := Fin (n + 1)) (y := x)) (H x n) (q x n))
    (S : ∀ x n, ComplementaryLemmas.SeriesQuotients A (H x n) (q x n)) :
    (ContinuousMap.id X).IsAMap A S S := by
  intro x n
  replace hH := hH x n
  have hrel : ∀ α (c d : π_ (n + 1) X x), HomotopyGroup.SMulRel
      (FundamentalGroup.Concat.map (ContinuousMap.id X) rfl α) c d →
      HomotopyGroup.SMulRel α c d := by
    intro α c d h
    rwa [FundamentalGroup.Concat.map_id_apply] at h
  have hK : Subgroup.IsACentralRelSeries A.Obj (fun α ↦ HomotopyGroup.SMulRel (N := Fin (n + 1))
      (FundamentalGroup.Concat.map (ContinuousMap.id X) rfl α)) (H x n) (q x n) :=
    ⟨hH.isACentralSeries, fun j hj σ g h hgh ↦ hH.act_mem j hj σ g h (hrel σ g h hgh),
      fun j hj σ g h hgh ↦ hH.act_mul_inv_mem j hj σ g h (hrel σ g h hgh)⟩
  refine ⟨fun σ g h hgh ↦ ?_, hH, hK, fun j _ ↦ ?_, fun j ↦
    ⟨MonoidHom.id _, A.id_mem _, fun g k hgk ↦ ?_⟩⟩
  · beta_reduce
    rw [FundamentalGroup.Concat.map_id_apply, HomotopyGroup.map_id_apply,
      HomotopyGroup.map_id_apply]
    exact hgh
  · rintro _ ⟨g, hg, rfl⟩
    rw [HomotopyGroup.map_id_apply]
    exact hg
  · rw [HomotopyGroup.map_id_apply] at hgk
    rw [Subtype.ext hgk]
    rfl

/-- If every morphism of `A` is injective, an A-map induces injections on all `πₙ`, `n ≥ 1`. -/
theorem ContinuousMap.IsAMap.injective {A : CommGroupSubcategory.{v, w}}
    (hA : ∀ {M N : Type v} [CommGroup M] [CommGroup N] (s : A.Str M) (t : A.Str N) (φ : M →* N),
      A.Hom s t φ → Function.Injective φ)
    {X : Type u} {Y : Type u'} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)}
    {HX : ∀ (x : X) (n : ℕ), ℕ → Subgroup (π_ (n + 1) X x)}
    {HY : ∀ (x : X) (n : ℕ), ℕ → Subgroup (π_ (n + 1) Y (f x))} {q : X → ℕ → ℕ}
    {S : ∀ x n, ComplementaryLemmas.SeriesQuotients A (HX x n) (q x n)}
    {T : ∀ x n, ComplementaryLemmas.SeriesQuotients A (HY x n) (q x n)}
    (hf : f.IsAMap A S T) (x : X) (n : ℕ) : Function.Injective (HomotopyGroup.map f x n) := by
  obtain ⟨-, hG, -, -, hq⟩ := hf x n
  have step : ∀ j < q x n, (∀ g ∈ HX x n (j + 1), HomotopyGroup.map f x n g = 1 → g = 1) →
      ∀ g ∈ HX x n j, HomotopyGroup.map f x n g = 1 → g = 1 := by
    intro j hj ih g hg hfg
    obtain ⟨φ, hφ, hcomp⟩ := hq ⟨j, hj⟩
    have h1 : φ ((S x n).proj ⟨j, hj⟩ ⟨g, hg⟩) = (T x n).proj ⟨j, hj⟩ 1 := hcomp ⟨g, hg⟩ 1 hfg
    have h2 : (S x n).proj ⟨j, hj⟩ ⟨g, hg⟩ = 1 :=
      hA _ _ φ hφ (h1.trans ((map_one _).trans (map_one φ).symm))
    have h3 : (⟨g, hg⟩ : HX x n j) ∈ (HX x n (j + 1)).subgroupOf (HX x n j) := by
      rw [← (S x n).ker_proj ⟨j, hj⟩]
      exact (MonoidHom.mem_ker).2 h2
    exact ih g (Subgroup.mem_subgroupOf.1 h3) hfg
  have key : ∀ k ≤ q x n, ∀ g ∈ HX x n (q x n - k), HomotopyGroup.map f x n g = 1 → g = 1 := by
    intro k
    induction k with
    | zero =>
      intro _ g hg _
      simpa [hG.isACentralSeries.length_eq_bot] using hg
    | succ k ih =>
      intro hk
      refine step (q x n - (k + 1)) (by omega) ?_
      rw [show q x n - (k + 1) + 1 = q x n - k by omega]
      exact ih (by omega)
  intro a b hab
  have h := key (q x n) le_rfl (a * b⁻¹) (by simp [hG.isACentralSeries.zero_eq_top])
    (by rw [map_mul, map_inv, hab, mul_inv_cancel])
  exact mul_inv_eq_one.1 h

/-- An A-map is `π₁(X)`-equivariant: `f_*(α · c) = f_*(α) · f_*(c)`. -/
theorem ContinuousMap.IsAMap.smulRel {A : CommGroupSubcategory.{v, w}} {X : Type u} {Y : Type u'}
    [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)}
    {HX : ∀ (x : X) (n : ℕ), ℕ → Subgroup (π_ (n + 1) X x)}
    {HY : ∀ (x : X) (n : ℕ), ℕ → Subgroup (π_ (n + 1) Y (f x))} {q : X → ℕ → ℕ}
    {S : ∀ x n, ComplementaryLemmas.SeriesQuotients A (HX x n) (q x n)}
    {T : ∀ x n, ComplementaryLemmas.SeriesQuotients A (HY x n) (q x n)} (hf : f.IsAMap A S T) {x : X}
    {n : ℕ} {α : FundamentalGroup.Concat X x} {c d : π_ (n + 1) X x}
    (h : HomotopyGroup.SMulRel α c d) :
    HomotopyGroup.SMulRel (FundamentalGroup.Concat.map f rfl α) (HomotopyGroup.map f x n c)
      (HomotopyGroup.map f x n d) :=
  (hf x n).1 α c d h

namespace ComplementaryLemmas

/-- Agreement: the maps of `A_R` between `R`-modules `M` and `N` are the `R`-linear maps `M → N`. -/
theorem modules_hom_iff (R : Type w) [CommRing R] {M N : Type v} [AddCommGroup M] [AddCommGroup N]
    [s : Module R M] [t : Module R N] (f : M →+ N) :
    (CommGroupSubcategory.modules R).Hom (M := Multiplicative M) (N := Multiplicative N)
      ⟨s, trivial⟩ ⟨t, trivial⟩ (AddMonoidHom.toMultiplicative f) ↔
      ∃ g : M →ₗ[R] N, g.toAddMonoidHom = f :=
  ⟨fun h ↦ ⟨⟨f.toAddHom, IsLinearMap.map_smul (f := f) h⟩, rfl⟩, by
    rintro ⟨g, rfl⟩
    exact g.isLinear⟩

/-- Agreement: the maps of `fA_R` between finitely generated `R`-modules `M` and `N` are the
`R`-linear maps `M → N`. -/
theorem finiteModules_hom_iff (R : Type w) [CommRing R] {M N : Type v} [AddCommGroup M]
    [AddCommGroup N] [s : Module R M] [t : Module R N] (hM : Module.Finite R M)
    (hN : Module.Finite R N) (f : M →+ N) :
    (CommGroupSubcategory.finiteModules R).Hom (M := Multiplicative M) (N := Multiplicative N)
      ⟨s, hM⟩ ⟨t, hN⟩ (AddMonoidHom.toMultiplicative f) ↔
      ∃ g : M →ₗ[R] N, g.toAddMonoidHom = f :=
  modules_hom_iff R f

/-- The projection `R × R → R` is a map of `fA_R`, although the abelian group `R × R` may
carry other `R`-module structures, as it does for the complex numbers. -/
theorem finiteModules_hom_fst (R : Type v) [CommRing R] :
    (CommGroupSubcategory.finiteModules R).Hom (M := Multiplicative (R × R))
      (N := Multiplicative R) ⟨inferInstanceAs (Module R (R × R)),
        inferInstanceAs (Module.Finite R (R × R))⟩
      ⟨inferInstanceAs (Module R R), inferInstanceAs (Module.Finite R R)⟩
      (AddMonoidHom.toMultiplicative (AddMonoidHom.fst R R)) :=
  (LinearMap.fst R R R).isLinear

/-- Agreement: every abelian group is an object of `A_ℤ` in exactly one way. -/
theorem subsingleton_modules_int (M : Type v) [CommGroup M] :
    Nonempty (Unique ((CommGroupSubcategory.modules ℤ).Str M)) :=
  ⟨⟨⟨⟨AddCommGroup.toIntModule _, trivial⟩⟩, fun _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩⟩

/-- The sum `ℤ × ℤ → ℤ`, `(a, b) ↦ a + b`. -/
abbrev sumInt : Multiplicative (ℤ × ℤ) →* Multiplicative ℤ :=
  AddMonoidHom.toMultiplicative ((AddMonoidHom.id ℤ).coprod (AddMonoidHom.id ℤ))

/-- `(a, b) ↦ a + b` is a map of `A_{ℤ × ℤ}` from `ℤ × ℤ` to `ℤ` when the ring `ℤ × ℤ` acts on
both groups through its first factor: it only has to be linear for the structures that its source
and target carry, and it is not for the componentwise structure of `ℤ × ℤ`
(`CommGroupSubcategory.not_modules_hom_coprod`). -/
theorem modules_hom_coprod : (CommGroupSubcategory.modules (ℤ × ℤ)).Hom
    ⟨Module.compHom (Additive (Multiplicative (ℤ × ℤ))) (RingHom.fst ℤ ℤ), trivial⟩
    ⟨Module.compHom (Additive (Multiplicative ℤ)) (RingHom.fst ℤ ℤ), trivial⟩ sumInt :=
  @IsLinearMap.mk _ _ _ _ _ _ (_) (_) _ (map_add (MonoidHom.toAdditive sumInt)) fun r m ↦
    map_zsmul (MonoidHom.toAdditive sumInt) r.1 m

end ComplementaryLemmas

/-- Agreement: `A_ℤ` is all of `Ab`: every homomorphism of abelian groups is a map of `A_ℤ` (a
homomorphism between `ℤ`-modules is automatically `ℤ`-linear). -/
theorem CommGroupSubcategory.modules_int_hom {M N : Type v} [CommGroup M] [CommGroup N]
    (s : (CommGroupSubcategory.modules ℤ).Str M) (t : (CommGroupSubcategory.modules ℤ).Str N)
    (φ : M →* N) : (CommGroupSubcategory.modules ℤ).Hom s t φ := by
  obtain rfl : s = ⟨AddCommGroup.toIntModule _, trivial⟩ := Subtype.ext (Subsingleton.elim _ _)
  obtain rfl : t = ⟨AddCommGroup.toIntModule _, trivial⟩ := Subtype.ext (Subsingleton.elim _ _)
  exact ⟨map_add (MonoidHom.toAdditive φ), map_zsmul (MonoidHom.toAdditive φ)⟩

/-- Non-instance: `(a, b) ↦ a + b` from `ℤ × ℤ`, with the componentwise action of the ring `ℤ × ℤ`, to
`ℤ` is not a map of `A_{ℤ × ℤ}` for any `ℤ × ℤ`-module structure on `ℤ`, as
`1 = (1, 0) • 2 = 2 ((1, 0) • 1)` is impossible. -/
theorem CommGroupSubcategory.not_modules_hom_coprod
    (t : (CommGroupSubcategory.modules (ℤ × ℤ)).Str (Multiplicative ℤ)) :
    ¬ (CommGroupSubcategory.modules (ℤ × ℤ)).Hom
      ⟨inferInstanceAs (Module (ℤ × ℤ) (ℤ × ℤ)), trivial⟩ t ComplementaryLemmas.sumInt := by
  intro h
  let sM : Module (ℤ × ℤ) (Additive (Multiplicative (ℤ × ℤ))) :=
    inferInstanceAs (Module (ℤ × ℤ) (ℤ × ℤ))
  let sN : Module (ℤ × ℤ) (Additive (Multiplicative ℤ)) := t.1
  have h1 := IsLinearMap.map_smul h (1, 0) (Additive.ofMul (Multiplicative.ofAdd (1, 1)))
  have h2 : (Additive.ofMul (Multiplicative.ofAdd (1 : ℤ)) : Additive (Multiplicative ℤ)) =
      ((1, 0) : ℤ × ℤ) • Additive.ofMul (Multiplicative.ofAdd (1 : ℤ)) +
        ((1, 0) : ℤ × ℤ) • Additive.ofMul (Multiplicative.ofAdd (1 : ℤ)) := by
    rw [← smul_add]
    exact h1
  have h3 : (1 : ℤ) =
      Multiplicative.toAdd (Additive.toMul
        (((1, 0) : ℤ × ℤ) • Additive.ofMul (Multiplicative.ofAdd (1 : ℤ)))) +
      Multiplicative.toAdd (Additive.toMul
        (((1, 0) : ℤ × ℤ) • Additive.ofMul (Multiplicative.ofAdd (1 : ℤ)))) :=
    congrArg (fun z : Additive (Multiplicative ℤ) ↦ Multiplicative.toAdd (Additive.toMul z)) h2
  omega

/-- Agreement: `fA_ℤ` consists of the finitely generated abelian groups. -/
theorem CommGroupSubcategory.finiteModules_int_obj_iff (M : Type v) [CommGroup M] :
    (CommGroupSubcategory.finiteModules ℤ).Obj M ↔ AddGroup.FG (Additive M) := by
  constructor
  · rintro ⟨s, hs⟩
    obtain rfl : s = AddCommGroup.toIntModule _ := Subsingleton.elim _ _
    exact Module.Finite.iff_addGroup_fg.1 hs
  · intro h
    exact ⟨AddCommGroup.toIntModule _, Module.Finite.iff_addGroup_fg.2 h⟩

/-- Non-instance: the `ℤ/2`-vector space `(ℤ/2)^ℕ` is not in `fA_{ℤ/2}` (a finitely generated
module over a finite ring is finite). -/
theorem CommGroupSubcategory.not_finiteModules_obj_pi :
    ¬ (CommGroupSubcategory.finiteModules (ZMod 2)).Obj (Multiplicative (ℕ → ZMod 2)) := by
  rintro ⟨s, hs⟩
  have : Fact (1 < 2) := ⟨Nat.one_lt_two⟩
  have hfin : Finite (Additive (Multiplicative (ℕ → ZMod 2))) := Module.finite_of_finite (ZMod 2)
  exact @not_finite (ℕ → ZMod 2) _ hfin

/-- The cyclic group `ℤ/4`, written multiplicatively. -/
abbrev C4 := Multiplicative (ZMod 4)

/-- The graph of the sign action of `ℤˣ = {±1}` on `ℤ/4`: `u · g = g ^ u`. -/
def signActC4 (u : ℤˣ) (g h : C4) : Prop := h = g ^ (u : ℤ)

/-- The subgroup `{0, 2} = 2ℤ/4` of `ℤ/4`. -/
def twoC4 : Subgroup C4 where
  carrier := {x | Multiplicative.toAdd x = 0 ∨ Multiplicative.toAdd x = 2}
  mul_mem' {a b} ha hb :=
    (by decide : ∀ a b : ZMod 4, (a = 0 ∨ a = 2) → (b = 0 ∨ b = 2) →
      (a + b = 0 ∨ a + b = 2)) _ _ ha hb
  one_mem' := Or.inl rfl
  inv_mem' {a} ha :=
    (by decide : ∀ a : ZMod 4, (a = 0 ∨ a = 2) → (-a = 0 ∨ -a = 2)) _ ha

/-- The series `ℤ/4 ⊇ 2ℤ/4 ⊇ 0 ⊇ 0 ⊇ ⋯`. -/
def c4Series : ℕ → Subgroup C4
  | 0 => ⊤
  | 1 => twoC4
  | _ + 2 => ⊥

/-- `2ℤ/4 → ℤ/2`, `0 ↦ 0`, `2 ↦ 1` (an isomorphism). -/
def halfC4 : twoC4 →* Multiplicative (ZMod 2) where
  toFun g := Multiplicative.ofAdd (if Multiplicative.toAdd g.1 = 0 then 0 else 1)
  map_one' := rfl
  map_mul' := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    exact congrArg Multiplicative.ofAdd <| (by decide : ∀ a b : ZMod 4, (a = 0 ∨ a = 2) →
      (b = 0 ∨ b = 2) → (if a + b = 0 then (0 : ZMod 2) else 1) =
        (if a = 0 then 0 else 1) + (if b = 0 then 0 else 1)) _ _ ha hb

/-- The reduction `ℤ/4 → ℤ/2`, with kernel `2ℤ/4`. -/
def modTwoC4 : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

/-- `c • g = c g c⁻¹` for `c : ConjAct (ℤ/4)` is trivial (`ℤ/4` is abelian). -/
theorem conjAct_smul_c4 (c : ConjAct C4) (g : C4) : c • g = g := by
  rw [ConjAct.smul_def, mul_comm, inv_mul_cancel_left]

/-- `u · g` is `g` or `g⁻¹`. -/
theorem signActC4_cases {u : ℤˣ} {g h : C4} (hu : signActC4 u g h) : h = g ∨ h = g⁻¹ := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact Or.inl (hu.trans (zpow_one g))
  · exact Or.inr (hu.trans (zpow_neg_one g))

/-- Inhabitant: `ℤ/4` with `{±1}` acting by `g ↦ g^{±1}` (as `π₁(ℝP²)` acts on
`π₂(ℝP²) ⊗ ℤ/4`) is an fA_{ℤ/2}-nilpotent π-group: `ℤ/4 ⊇ 2ℤ/4 ⊇ 0` is an A-central π-series of
length `2` with both quotients `ℤ/2`, on which `-1` acts trivially although it moves `1 ∈ ℤ/4`
to `3`. -/
example : Subgroup.IsACentralRelSeries (CommGroupSubcategory.finiteModules.{0} (ZMod 2)).Obj
    signActC4 c4Series 2 where
  isACentralSeries :=
    { zero_eq_top := rfl
      length_eq_bot := rfl
      succ_le j hj := by
        match j, hj with
        | 0, _ => exact le_top
        | 1, _ => exact bot_le
      commutator_mem j _ g _ x := by
        rw [mul_comm g x, mul_inv_cancel_right, mul_inv_cancel]
        exact one_mem _
      smul_mem j _ c g hg := by rwa [conjAct_smul_c4]
      smul_mul_inv_mem j _ c g _ := by
        rw [conjAct_smul_c4, mul_inv_cancel]
        exact one_mem _
      quotient_mem j hj := by
        have hA : (CommGroupSubcategory.finiteModules.{0} (ZMod 2)).Obj
            (Multiplicative (ZMod 2)) :=
          ⟨inferInstanceAs (Module (ZMod 2) (ZMod 2)),
            inferInstanceAs (Module.Finite (ZMod 2) (ZMod 2))⟩
        match j, hj with
        | 0, _ =>
          refine ⟨Multiplicative (ZMod 2), inferInstance,
            (AddMonoidHom.toMultiplicative modTwoC4.toAddMonoidHom).comp
              (⊤ : Subgroup C4).subtype, hA, fun c ↦ ⟨⟨Multiplicative.ofAdd
                ((Multiplicative.toAdd c).val : ZMod 4), Subgroup.mem_top _⟩, ?_⟩, ?_⟩
          · exact congrArg Multiplicative.ofAdd
              ((by decide : ∀ c : ZMod 2, modTwoC4 ((c.val : ℕ) : ZMod 4) = c)
                (Multiplicative.toAdd c))
          · ext ⟨g, _⟩
            rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
            exact (by decide : ∀ g : ZMod 4, modTwoC4 g = 0 ↔ (g = 0 ∨ g = 2))
              (Multiplicative.toAdd g)
        | 1, _ =>
          refine ⟨Multiplicative (ZMod 2), inferInstance, halfC4, hA,
            fun c ↦ ⟨⟨Multiplicative.ofAdd (2 * ((Multiplicative.toAdd c).val : ZMod 4)), ?_⟩,
              ?_⟩, ?_⟩
          · exact (by decide : ∀ c : ZMod 2, (2 * ((c.val : ℕ) : ZMod 4) = 0 ∨
              2 * ((c.val : ℕ) : ZMod 4) = 2)) (Multiplicative.toAdd c)
          · exact congrArg Multiplicative.ofAdd ((by decide : ∀ c : ZMod 2,
              (if 2 * ((c.val : ℕ) : ZMod 4) = 0 then (0 : ZMod 2) else 1) = c)
                (Multiplicative.toAdd c))
          · ext ⟨g, hg⟩
            change (if Multiplicative.toAdd g = 0 then (0 : ZMod 2) else 1) = 0 ↔
              Multiplicative.toAdd g = 0
            exact (by decide : ∀ g : ZMod 4, (g = 0 ∨ g = 2) →
              ((if g = 0 then (0 : ZMod 2) else 1) = 0 ↔ g = 0)) (Multiplicative.toAdd g) hg }
  act_mem j hj u g h hu hg := by
    rcases signActC4_cases hu with rfl | rfl
    · exact hg
    · exact inv_mem hg
  act_mul_inv_mem j hj u g h hu hg := by
    rcases signActC4_cases hu with rfl | rfl
    · rw [mul_inv_cancel]
      exact one_mem _
    · match j, hj with
      | 0, _ =>
        exact (by decide : ∀ a : ZMod 4, (-a + -a = 0 ∨ -a + -a = 2)) (Multiplicative.toAdd g)
      | 1, _ =>
        exact (by decide : ∀ a : ZMod 4, (a = 0 ∨ a = 2) → -a + -a = 0)
          (Multiplicative.toAdd g) hg

/-- Non-degeneracy of the inhabitant above: `-1` acts nontrivially on `ℤ/4` (`1 ↦ 3`), and the
series has a nontrivial middle term (`2 ∈ 2ℤ/4`, `1 ∉ 2ℤ/4`). -/
example : signActC4 (-1) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 3) ∧
    (Multiplicative.ofAdd 3 : C4) ≠ Multiplicative.ofAdd 1 ∧
    (Multiplicative.ofAdd 2 : C4) ∈ c4Series 1 ∧ (Multiplicative.ofAdd 1 : C4) ∉ c4Series 1 :=
  ⟨by unfold signActC4; decide, by decide, Or.inr rfl,
    show ¬ ((1 : ZMod 4) = 0 ∨ (1 : ZMod 4) = 2) by decide⟩

/-- Inhabitant: `ℤ/4 ⊇ 2ℤ/4 ⊇ 0` is an fA_{ℤ/2}-central `{±1}`-series of length `2` for the sign
action `g ↦ g^{±1}` on `ℤ/4` (as `π₁(ℝP²)` acts on `π₂(ℝP²) ⊗ ℤ/4`): both quotients are `ℤ/2`,
on which `-1` acts trivially although it moves `1 ∈ ℤ/4` to `3`. The named form of the
`example` above.
Catalogue: ht-def-nilpotent-space. -/
theorem signC4_isACentralRelSeries_prepWitness :
    Subgroup.IsACentralRelSeries (CommGroupSubcategory.finiteModules.{0} (ZMod 2)).Obj
      signActC4 c4Series 2 where
  isACentralSeries :=
    { zero_eq_top := rfl
      length_eq_bot := rfl
      succ_le j hj := by
        match j, hj with
        | 0, _ => exact le_top
        | 1, _ => exact bot_le
      commutator_mem j _ g _ x := by
        rw [mul_comm g x, mul_inv_cancel_right, mul_inv_cancel]
        exact one_mem _
      smul_mem j _ c g hg := by rwa [conjAct_smul_c4]
      smul_mul_inv_mem j _ c g _ := by
        rw [conjAct_smul_c4, mul_inv_cancel]
        exact one_mem _
      quotient_mem j hj := by
        have hA : (CommGroupSubcategory.finiteModules.{0} (ZMod 2)).Obj
            (Multiplicative (ZMod 2)) :=
          ⟨inferInstanceAs (Module (ZMod 2) (ZMod 2)),
            inferInstanceAs (Module.Finite (ZMod 2) (ZMod 2))⟩
        match j, hj with
        | 0, _ =>
          refine ⟨Multiplicative (ZMod 2), inferInstance,
            (AddMonoidHom.toMultiplicative modTwoC4.toAddMonoidHom).comp
              (⊤ : Subgroup C4).subtype, hA, fun c ↦ ⟨⟨Multiplicative.ofAdd
                ((Multiplicative.toAdd c).val : ZMod 4), Subgroup.mem_top _⟩, ?_⟩, ?_⟩
          · exact congrArg Multiplicative.ofAdd
              ((by decide : ∀ c : ZMod 2, modTwoC4 ((c.val : ℕ) : ZMod 4) = c)
                (Multiplicative.toAdd c))
          · ext ⟨g, _⟩
            rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
            exact (by decide : ∀ g : ZMod 4, modTwoC4 g = 0 ↔ (g = 0 ∨ g = 2))
              (Multiplicative.toAdd g)
        | 1, _ =>
          refine ⟨Multiplicative (ZMod 2), inferInstance, halfC4, hA,
            fun c ↦ ⟨⟨Multiplicative.ofAdd (2 * ((Multiplicative.toAdd c).val : ZMod 4)), ?_⟩,
              ?_⟩, ?_⟩
          · exact (by decide : ∀ c : ZMod 2, (2 * ((c.val : ℕ) : ZMod 4) = 0 ∨
              2 * ((c.val : ℕ) : ZMod 4) = 2)) (Multiplicative.toAdd c)
          · exact congrArg Multiplicative.ofAdd ((by decide : ∀ c : ZMod 2,
              (if 2 * ((c.val : ℕ) : ZMod 4) = 0 then (0 : ZMod 2) else 1) = c)
                (Multiplicative.toAdd c))
          · ext ⟨g, hg⟩
            change (if Multiplicative.toAdd g = 0 then (0 : ZMod 2) else 1) = 0 ↔
              Multiplicative.toAdd g = 0
            exact (by decide : ∀ g : ZMod 4, (g = 0 ∨ g = 2) →
              ((if g = 0 then (0 : ZMod 2) else 1) = 0 ↔ g = 0)) (Multiplicative.toAdd g) hg }
  act_mem j hj u g h hu hg := by
    rcases signActC4_cases hu with rfl | rfl
    · exact hg
    · exact inv_mem hg
  act_mul_inv_mem j hj u g h hu hg := by
    rcases signActC4_cases hu with rfl | rfl
    · rw [mul_inv_cancel]
      exact one_mem _
    · match j, hj with
      | 0, _ =>
        exact (by decide : ∀ a : ZMod 4, (-a + -a = 0 ∨ -a + -a = 2)) (Multiplicative.toAdd g)
      | 1, _ =>
        exact (by decide : ∀ a : ZMod 4, (a = 0 ∨ a = 2) → -a + -a = 0)
          (Multiplicative.toAdd g) hg

end NilpotentSpaceSanity
