import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.Additive
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Comparison of complexes of free modules through a quasi-isomorphism

A map of chain complexes `g : C → S` which is bijective on homology is written in elements
(`ChainComplex.InjectiveOnHomology`, `ChainComplex.SurjectiveOnHomology`).  For a complex `P` of
free modules every chain map `P → S` lifts to `C` up to homotopy, and the lift is unique up to
homotopy.  So two complexes of free modules with quasi-isomorphisms to the same complex are
homotopy equivalent.
-/

open CategoryTheory

universe v w

namespace ChainComplex

variable {A : Type v} [Ring A] {P C S : ChainComplex (ModuleCat.{w} A) ℕ}

/-- An element of degree `0`, or one killed by the differential: a cycle, in elements. -/
def IsChainCycle (K : ChainComplex (ModuleCat.{w} A) ℕ) : ∀ n, K.X n → Prop
  | 0, _ => True
  | n + 1, x => (K.d (n + 1) n).hom x = 0

/-- A chain map is injective on homology. -/
def InjectiveOnHomology (g : C ⟶ S) : Prop :=
  ∀ n (c : C.X n), IsChainCycle C n c →
    (∃ w, (g.f n).hom c = (S.d (n + 1) n).hom w) → ∃ v, c = (C.d (n + 1) n).hom v

/-- A chain map is surjective on homology. -/
def SurjectiveOnHomology (g : C ⟶ S) : Prop :=
  ∀ n (r : S.X n), IsChainCycle S n r →
    ∃ c w, IsChainCycle C n c ∧ r = (g.f n).hom c + (S.d (n + 1) n).hom w

theorem d_d_apply (K : ChainComplex (ModuleCat.{w} A) ℕ) (n : ℕ) (x : K.X (n + 2)) :
    (K.d (n + 1) n).hom ((K.d (n + 2) (n + 1)).hom x) = 0 := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, K.d_comp_d]
  rfl

theorem map_d_apply (g : C ⟶ S) (n : ℕ) (x : C.X (n + 1)) :
    (g.f n).hom ((C.d (n + 1) n).hom x) = (S.d (n + 1) n).hom ((g.f (n + 1)).hom x) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← ModuleCat.hom_comp,
    g.comm]

theorem isChainCycle_d (K : ChainComplex (ModuleCat.{w} A) ℕ) :
    ∀ n (x : K.X (n + 1)), IsChainCycle K n ((K.d (n + 1) n).hom x)
  | 0, _ => trivial
  | n + 1, x => d_d_apply K n x

/-- The image of a cycle is a cycle. -/
theorem IsChainCycle.map (g : C ⟶ S) {n : ℕ} {x : C.X n} (hx : IsChainCycle C n x) :
    IsChainCycle S n ((g.f n).hom x) := by
  cases n with
  | zero => trivial
  | succ n =>
    show (S.d (n + 1) n).hom _ = 0
    rw [← map_d_apply g, show (C.d (n + 1) n).hom x = 0 from hx, map_zero]

/-- Composites of maps injective on homology are injective on homology. -/
theorem InjectiveOnHomology.comp {g : P ⟶ C} {g' : C ⟶ S} (hg : InjectiveOnHomology g)
    (hg' : InjectiveOnHomology g') : InjectiveOnHomology (g ≫ g') := fun n c hc h =>
  hg n c hc (hg' n _ (hc.map g) h)

/-- Composites of maps surjective on homology are surjective on homology. -/
theorem SurjectiveOnHomology.comp {g : P ⟶ C} {g' : C ⟶ S} (hg : SurjectiveOnHomology g)
    (hg' : SurjectiveOnHomology g') : SurjectiveOnHomology (g ≫ g') := fun n r hr => by
  obtain ⟨c, w, hc, rfl⟩ := hg' n r hr
  obtain ⟨q, t, hq, rfl⟩ := hg n c hc
  refine ⟨q, (g'.f (n + 1)).hom t + w, hq, ?_⟩
  rw [map_add, map_add, map_d_apply g', ← add_assoc]
  rfl

variable {ι : ℕ → Type*} (b : ∀ n, Module.Basis (ι n) A (P.X n))
include b

/-- **Lifting through a quasi-isomorphism**: a chain map from a complex of free modules lifts up
to homotopy. -/
theorem exists_lift_homotopy {g : C ⟶ S} (hi : InjectiveOnHomology g)
    (hs : SurjectiveOnHomology g) (f : P ⟶ S) :
    ∃ (h : P ⟶ C) (s : ∀ n, P.X n →ₗ[A] S.X (n + 1)),
      (∀ x, (f.f 0).hom x = (g.f 0).hom ((h.f 0).hom x) + (S.d 1 0).hom (s 0 x)) ∧
      ∀ n x, (f.f (n + 1)).hom x = (g.f (n + 1)).hom ((h.f (n + 1)).hom x) +
        (S.d (n + 2) (n + 1)).hom (s (n + 1) x) + s n ((P.d (n + 1) n).hom x) := by
  classical
  let Good : ∀ n, (P.X n →ₗ[A] C.X n) × (P.X n →ₗ[A] S.X (n + 1)) → Prop := fun n p =>
    ∀ y, IsChainCycle P n y → IsChainCycle C n (p.1 y) ∧
      (f.f n).hom y = (g.f n).hom (p.1 y) + (S.d (n + 1) n).hom (p.2 y)
  have base : ∃ p : (P.X 0 →ₗ[A] C.X 0) × (P.X 0 →ₗ[A] S.X 1),
      ∀ x, (f.f 0).hom x = (g.f 0).hom (p.1 x) + (S.d 1 0).hom (p.2 x) := by
    have h1 : ∀ i, ∃ q : C.X 0 × S.X 1,
        (f.f 0).hom (b 0 i) = (g.f 0).hom q.1 + (S.d 1 0).hom q.2 := fun i => by
      obtain ⟨c, w, -, h⟩ := hs 0 ((f.f 0).hom (b 0 i)) trivial
      exact ⟨(c, w), h⟩
    choose q hq using h1
    refine ⟨((b 0).constr ℕ fun i => (q i).1, (b 0).constr ℕ fun i => (q i).2), fun x => ?_⟩
    refine LinearMap.congr_fun (f := (f.f 0).hom) (g := (g.f 0).hom ∘ₗ _ + (S.d 1 0).hom ∘ₗ _)
      ((b 0).ext fun i => ?_) x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, Module.Basis.constr_basis, hq]
  have step : ∀ n (p : { p // Good n p }),
      ∃ p' : (P.X (n + 1) →ₗ[A] C.X (n + 1)) × (P.X (n + 1) →ₗ[A] S.X (n + 2)), ∀ x,
        (C.d (n + 1) n).hom (p'.1 x) = p.1.1 ((P.d (n + 1) n).hom x) ∧
        (f.f (n + 1)).hom x = (g.f (n + 1)).hom (p'.1 x) +
          (S.d (n + 2) (n + 1)).hom (p'.2 x) + p.1.2 ((P.d (n + 1) n).hom x) := by
    rintro n ⟨⟨h, s⟩, hp⟩
    have h1 : ∀ i, ∃ q : C.X (n + 1) × S.X (n + 2),
        (C.d (n + 1) n).hom q.1 = h ((P.d (n + 1) n).hom (b (n + 1) i)) ∧
        (f.f (n + 1)).hom (b (n + 1) i) = (g.f (n + 1)).hom q.1 +
          (S.d (n + 2) (n + 1)).hom q.2 + s ((P.d (n + 1) n).hom (b (n + 1) i)) := by
      intro i
      set x := b (n + 1) i
      obtain ⟨hcyc, heq⟩ := hp _ (isChainCycle_d P n x)
      rw [map_d_apply] at heq
      obtain ⟨c₀, hc₀⟩ := hi n _ hcyc
        ⟨(f.f (n + 1)).hom x - s ((P.d (n + 1) n).hom x), by
          rw [map_sub, heq, add_sub_cancel_right]⟩
      obtain ⟨c₁, w, hc₁, hr⟩ := hs (n + 1)
        ((f.f (n + 1)).hom x - s ((P.d (n + 1) n).hom x) - (g.f (n + 1)).hom c₀) (by
          show (S.d (n + 1) n).hom _ = 0
          rw [map_sub, map_sub, ← map_d_apply g, ← hc₀, heq, add_sub_cancel_right, sub_self])
      refine ⟨(c₀ + c₁, w), ?_, ?_⟩
      · rw [map_add, show (C.d (n + 1) n).hom c₁ = 0 from hc₁, add_zero, ← hc₀]
      · rw [map_add, ← sub_add_cancel ((f.f (n + 1)).hom x) (s ((P.d (n + 1) n).hom x)),
          ← sub_add_cancel ((f.f (n + 1)).hom x - s ((P.d (n + 1) n).hom x))
            ((g.f (n + 1)).hom c₀), hr]
        abel
    choose q hq hq' using h1
    refine ⟨((b (n + 1)).constr ℕ fun i => (q i).1, (b (n + 1)).constr ℕ fun i => (q i).2),
      fun x => ⟨?_, ?_⟩⟩
    · refine LinearMap.congr_fun (f := (C.d (n + 1) n).hom ∘ₗ _)
        (g := h ∘ₗ (P.d (n + 1) n).hom) ((b (n + 1)).ext fun i => ?_) x
      simp only [LinearMap.comp_apply, Module.Basis.constr_basis, hq]
    · refine LinearMap.congr_fun (f := (f.f (n + 1)).hom) (g := (g.f (n + 1)).hom ∘ₗ _ +
        (S.d (n + 2) (n + 1)).hom ∘ₗ _ + s ∘ₗ (P.d (n + 1) n).hom)
        ((b (n + 1)).ext fun i => ?_) x
      simp only [LinearMap.add_apply, LinearMap.comp_apply, Module.Basis.constr_basis, hq']
  have good_succ : ∀ n (p : { p // Good n p }), Good (n + 1) (step n p).choose := by
    intro n p y hy
    obtain ⟨h1, h2⟩ := (step n p).choose_spec y
    rw [show (P.d (n + 1) n).hom y = 0 from hy, map_zero] at h1 h2
    exact ⟨h1, by rwa [add_zero] at h2⟩
  let seq : ∀ n, { p // Good n p } :=
    Nat.rec ⟨base.choose, fun y _ => ⟨trivial, base.choose_spec y⟩⟩
      fun n p => ⟨(step n p).choose, good_succ n p⟩
  refine ⟨{ f := fun n => ModuleCat.ofHom (seq n).1.1, comm' := ?_ }, fun n => (seq n).1.2,
    base.choose_spec, fun n x => ((step n (seq n)).choose_spec x).2⟩
  intro i j hij
  obtain rfl : j + 1 = i := hij
  exact ModuleCat.hom_ext (LinearMap.ext fun x => ((step j (seq j)).choose_spec x).1)

/-- **Uniqueness of lifts**: a chain map from a complex of free modules which becomes
null-homotopic after a quasi-isomorphism is null-homotopic. -/
theorem exists_null_homotopy {g : C ⟶ S} (hi : InjectiveOnHomology g)
    (hs : SurjectiveOnHomology g) (k : P ⟶ C) (s : ∀ n, P.X n →ₗ[A] S.X (n + 1))
    (h₀ : ∀ x, (g.f 0).hom ((k.f 0).hom x) = (S.d 1 0).hom (s 0 x))
    (h : ∀ n x, (g.f (n + 1)).hom ((k.f (n + 1)).hom x) =
      (S.d (n + 2) (n + 1)).hom (s (n + 1) x) + s n ((P.d (n + 1) n).hom x)) :
    ∃ t : ∀ n, P.X n →ₗ[A] C.X (n + 1),
      (∀ x, (k.f 0).hom x = (C.d 1 0).hom (t 0 x)) ∧
      ∀ n x, (k.f (n + 1)).hom x =
        (C.d (n + 2) (n + 1)).hom (t (n + 1) x) + t n ((P.d (n + 1) n).hom x) := by
  classical
  let Good : ∀ n, (P.X n →ₗ[A] C.X (n + 1)) × (P.X n →ₗ[A] S.X (n + 2)) → Prop := fun n p =>
    ∀ y, IsChainCycle P n y → (k.f n).hom y = (C.d (n + 1) n).hom (p.1 y) ∧
      s n y = (g.f (n + 1)).hom (p.1 y) + (S.d (n + 2) (n + 1)).hom (p.2 y)
  -- a chain whose image bounds `u` bounds a chain with image `u` up to a boundary
  have fill : ∀ n (z : C.X n) (u : S.X (n + 1)), IsChainCycle C n z →
      (g.f n).hom z = (S.d (n + 1) n).hom u → ∃ q : C.X (n + 1) × S.X (n + 2),
        z = (C.d (n + 1) n).hom q.1 ∧
          u = (g.f (n + 1)).hom q.1 + (S.d (n + 2) (n + 1)).hom q.2 := by
    intro n z u hz hu
    obtain ⟨t₀, ht₀⟩ := hi n z hz ⟨u, hu⟩
    obtain ⟨t₁, w, ht₁, hr⟩ := hs (n + 1) (u - (g.f (n + 1)).hom t₀) (by
      show (S.d (n + 1) n).hom _ = 0
      rw [map_sub, ← map_d_apply g, ← ht₀, hu, sub_self])
    refine ⟨(t₀ + t₁, w), ?_, ?_⟩
    · rw [map_add, show (C.d (n + 1) n).hom t₁ = 0 from ht₁, add_zero, ← ht₀]
    · rw [map_add, ← sub_add_cancel u ((g.f (n + 1)).hom t₀), hr]
      abel
  have base : ∃ p : (P.X 0 →ₗ[A] C.X 1) × (P.X 0 →ₗ[A] S.X 2), ∀ x,
      (k.f 0).hom x = (C.d 1 0).hom (p.1 x) ∧
      s 0 x = (g.f 1).hom (p.1 x) + (S.d 2 1).hom (p.2 x) := by
    choose q hq hq' using fun i => fill 0 ((k.f 0).hom (b 0 i)) (s 0 (b 0 i)) trivial (h₀ _)
    refine ⟨((b 0).constr ℕ fun i => (q i).1, (b 0).constr ℕ fun i => (q i).2),
      fun x => ⟨?_, ?_⟩⟩
    · refine LinearMap.congr_fun (f := (k.f 0).hom) (g := (C.d 1 0).hom ∘ₗ _)
        ((b 0).ext fun i => ?_) x
      simp only [LinearMap.comp_apply, Module.Basis.constr_basis, hq]
    · refine LinearMap.congr_fun (f := s 0) (g := (g.f 1).hom ∘ₗ _ + (S.d 2 1).hom ∘ₗ _)
        ((b 0).ext fun i => ?_) x
      simp only [LinearMap.add_apply, LinearMap.comp_apply, Module.Basis.constr_basis, hq']
  have step : ∀ n (p : { p // Good n p }),
      ∃ p' : (P.X (n + 1) →ₗ[A] C.X (n + 2)) × (P.X (n + 1) →ₗ[A] S.X (n + 3)), ∀ x,
        (k.f (n + 1)).hom x =
          (C.d (n + 2) (n + 1)).hom (p'.1 x) + p.1.1 ((P.d (n + 1) n).hom x) ∧
        s (n + 1) x + p.1.2 ((P.d (n + 1) n).hom x) =
          (g.f (n + 2)).hom (p'.1 x) + (S.d (n + 3) (n + 2)).hom (p'.2 x) := by
    rintro n ⟨⟨t, σ⟩, hp⟩
    have h1 : ∀ i, ∃ q : C.X (n + 2) × S.X (n + 3),
        (k.f (n + 1)).hom (b (n + 1) i) =
          (C.d (n + 2) (n + 1)).hom q.1 + t ((P.d (n + 1) n).hom (b (n + 1) i)) ∧
        s (n + 1) (b (n + 1) i) + σ ((P.d (n + 1) n).hom (b (n + 1) i)) =
          (g.f (n + 2)).hom q.1 + (S.d (n + 3) (n + 2)).hom q.2 := by
      intro i
      set x := b (n + 1) i
      obtain ⟨hk, hsy⟩ := hp _ (isChainCycle_d P n x)
      obtain ⟨q, hq, hq'⟩ := fill (n + 1) ((k.f (n + 1)).hom x - t ((P.d (n + 1) n).hom x))
        (s (n + 1) x + σ ((P.d (n + 1) n).hom x))
        (show (C.d (n + 1) n).hom _ = 0 by rw [map_sub, ← map_d_apply k, hk, sub_self])
        (by
          rw [map_sub, h, hsy, map_add]
          abel)
      exact ⟨q, by rw [← hq, sub_add_cancel], hq'⟩
    choose q hq hq' using h1
    refine ⟨((b (n + 1)).constr ℕ fun i => (q i).1, (b (n + 1)).constr ℕ fun i => (q i).2),
      fun x => ⟨?_, ?_⟩⟩
    · refine LinearMap.congr_fun (f := (k.f (n + 1)).hom)
        (g := (C.d (n + 2) (n + 1)).hom ∘ₗ _ + t ∘ₗ (P.d (n + 1) n).hom)
        ((b (n + 1)).ext fun i => ?_) x
      simp only [LinearMap.add_apply, LinearMap.comp_apply, Module.Basis.constr_basis, hq]
    · refine LinearMap.congr_fun (f := s (n + 1) + σ ∘ₗ (P.d (n + 1) n).hom)
        (g := (g.f (n + 2)).hom ∘ₗ _ + (S.d (n + 3) (n + 2)).hom ∘ₗ _)
        ((b (n + 1)).ext fun i => ?_) x
      simp only [LinearMap.add_apply, LinearMap.comp_apply, Module.Basis.constr_basis, hq']
  have good_succ : ∀ n (p : { p // Good n p }), Good (n + 1) (step n p).choose := by
    intro n p y hy
    obtain ⟨h1, h2⟩ := (step n p).choose_spec y
    rw [show (P.d (n + 1) n).hom y = 0 from hy, map_zero, add_zero] at h1 h2
    exact ⟨h1, h2⟩
  let seq : ∀ n, { p // Good n p } :=
    Nat.rec ⟨base.choose, fun y _ => base.choose_spec y⟩
      fun n p => ⟨(step n p).choose, good_succ n p⟩
  exact ⟨fun n => (seq n).1.1, fun x => (base.choose_spec x).1,
    fun n x => ((step n (seq n)).choose_spec x).1⟩

omit b

/-- **Two free resolutions of one complex are homotopy equivalent.** -/
theorem exists_homotopy_inverse {κ : ℕ → Type*} (c : ∀ n, Module.Basis (κ n) A (C.X n))
    (b : ∀ n, Module.Basis (ι n) A (P.X n)) {f : P ⟶ S} (hfi : InjectiveOnHomology f)
    (hfs : SurjectiveOnHomology f) {g : C ⟶ S} (hgi : InjectiveOnHomology g)
    (hgs : SurjectiveOnHomology g) :
    ∃ (h : P ⟶ C) (h' : C ⟶ P) (t : ∀ n, P.X n →ₗ[A] P.X (n + 1))
      (t' : ∀ n, C.X n →ₗ[A] C.X (n + 1)),
      (∀ x, (h'.f 0).hom ((h.f 0).hom x) = x + (P.d 1 0).hom (t 0 x)) ∧
      (∀ n x, (h'.f (n + 1)).hom ((h.f (n + 1)).hom x) =
        x + (P.d (n + 2) (n + 1)).hom (t (n + 1) x) + t n ((P.d (n + 1) n).hom x)) ∧
      (∀ x, (h.f 0).hom ((h'.f 0).hom x) = x + (C.d 1 0).hom (t' 0 x)) ∧
      ∀ n x, (h.f (n + 1)).hom ((h'.f (n + 1)).hom x) =
        x + (C.d (n + 2) (n + 1)).hom (t' (n + 1) x) + t' n ((C.d (n + 1) n).hom x) := by
  obtain ⟨h, s, hs₀, hs⟩ := exists_lift_homotopy b hgi hgs f
  obtain ⟨h', s', hs₀', hs'⟩ := exists_lift_homotopy c hfi hfs g
  -- the difference of the round trip and the identity, as a chain map
  have key : ∀ {K L : ChainComplex (ModuleCat.{w} A) ℕ} (u : K ⟶ L) (v : L ⟶ K) n (x : K.X n),
      ((u ≫ v - 𝟙 K).f n).hom x = (v.f n).hom ((u.f n).hom x) - x := fun u v n x => by
    simp
  obtain ⟨t, ht₀, ht⟩ := exists_null_homotopy b hfi hfs (h ≫ h' - 𝟙 P)
    (fun n => -(s' n ∘ₗ (h.f n).hom) - s n)
    (fun x => by
      simp only [key, map_sub, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.comp_apply,
        map_neg, hs₀ x, hs₀' ((h.f 0).hom x)]
      abel)
    (fun n x => by
      simp only [key, map_sub, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.comp_apply,
        map_neg, hs n x, hs' n ((h.f (n + 1)).hom x), map_d_apply h]
      abel)
  obtain ⟨t', ht₀', ht'⟩ := exists_null_homotopy c hgi hgs (h' ≫ h - 𝟙 C)
    (fun n => -(s n ∘ₗ (h'.f n).hom) - s' n)
    (fun x => by
      simp only [key, map_sub, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.comp_apply,
        map_neg, hs₀' x, hs₀ ((h'.f 0).hom x)]
      abel)
    (fun n x => by
      simp only [key, map_sub, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.comp_apply,
        map_neg, hs' n x, hs n ((h'.f (n + 1)).hom x), map_d_apply h']
      abel)
  refine ⟨h, h', t, t', fun x => ?_, fun n x => ?_, fun x => ?_, fun n x => ?_⟩
  · exact eq_add_of_sub_eq' ((key h h' 0 x).symm.trans (ht₀ x))
  · rw [add_assoc]
    exact eq_add_of_sub_eq' ((key h h' (n + 1) x).symm.trans (ht n x))
  · exact eq_add_of_sub_eq' ((key h' h 0 x).symm.trans (ht₀' x))
  · rw [add_assoc]
    exact eq_add_of_sub_eq' ((key h' h (n + 1) x).symm.trans (ht' n x))

end ChainComplex
