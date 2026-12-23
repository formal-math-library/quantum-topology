/-
A coalgebra is simple exactly when it is finite-dimensional with simple dual algebra.
-/
import Canon.Lemmas.HandleCalculus.Cosemisimple
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.SimpleRing.Basic

/-!
# Simple coalgebras and simple algebras

A coalgebra over a field without proper nonzero subcoalgebras is the dual of a simple algebra of
finite dimension, and conversely.

* `Checks.SimpleCoalgebra.exists_finiteDimensional_isSubcoalgebra`: every element lies in a
  subcoalgebra of finite dimension.
* `Checks.SimpleCoalgebra.isSimple_iff`: a coalgebra is simple exactly when it is finite-dimensional
  and its dual algebra is simple.
-/

open TensorProduct Coalgebra HandleCalculus.Coalg

namespace Checks.SimpleCoalgebra

variable {k C : Type*} [Field k] [AddCommGroup C] [Module k C]

/-- The contractions of the first factor of a tensor lie in a subspace of finite dimension. -/
theorem exists_forall_rTensor_mem (t : C ⊗[k] C) :
    ∃ W : Submodule k C, FiniteDimensional k W ∧
      ∀ f : C →ₗ[k] k, TensorProduct.lid k C (f.rTensor C t) ∈ W := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨⊥, inferInstance, fun f => by simp⟩
  | tmul x y =>
    exact ⟨k ∙ y, inferInstance, fun f => by
      simpa using Submodule.smul_mem _ (f x) (Submodule.mem_span_singleton_self y)⟩
  | add s t hs ht =>
    obtain ⟨V, hV, h⟩ := hs
    obtain ⟨W, hW, h'⟩ := ht
    exact ⟨V ⊔ W, inferInstance, fun f => by
      rw [map_add, map_add]
      exact add_mem (Submodule.mem_sup_left (h f)) (Submodule.mem_sup_right (h' f))⟩

/-- The contractions of the second factor of a tensor lie in a subspace of finite dimension. -/
theorem exists_forall_lTensor_mem (t : C ⊗[k] C) :
    ∃ W : Submodule k C, FiniteDimensional k W ∧
      ∀ f : C →ₗ[k] k, TensorProduct.rid k C (f.lTensor C t) ∈ W := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨⊥, inferInstance, fun f => by simp⟩
  | tmul x y =>
    exact ⟨k ∙ x, inferInstance, fun f => by
      simpa using Submodule.smul_mem _ (f y) (Submodule.mem_span_singleton_self x)⟩
  | add s t hs ht =>
    obtain ⟨V, hV, h⟩ := hs
    obtain ⟨W, hW, h'⟩ := ht
    exact ⟨V ⊔ W, inferInstance, fun f => by
      rw [map_add, map_add]
      exact add_mem (Submodule.mem_sup_left (h f)) (Submodule.mem_sup_right (h' f))⟩

variable [Coalgebra k C]

/-- Two actions from the right follow each other as the product acts. -/
theorem hitR_hitR (f g : Hopf.Dual k C) (x : C) : hitR f (hitR g x) = hitR (g * f) x :=
  eq_of_apply_eq fun a => by rw [apply_hitR, apply_hitR, apply_hitR, mul_assoc]

/-- The counit acts trivially from the right. -/
theorem hitR_one (x : C) : hitR (1 : Hopf.Dual k C) x = x :=
  eq_of_apply_eq fun a => by rw [apply_hitR, one_mul]

/-- **Coalgebras are locally finite.** Every element lies in a subcoalgebra of finite dimension. -/
theorem exists_finiteDimensional_isSubcoalgebra (x : C) :
    ∃ D : Submodule k C, D.IsSubcoalgebra ∧ FiniteDimensional k D ∧ x ∈ D := by
  obtain ⟨V, hV, hx⟩ := exists_forall_lTensor_mem (comul (R := k) x)
  choose W hW h using fun y : C => exists_forall_rTensor_mem (comul (R := k) y)
  obtain ⟨s, hs⟩ := Module.Finite.iff_fg.1 hV
  let D : Submodule k C := Submodule.span k
    {y | ∃ f g : Hopf.Dual k C, y = hitR g (hitL f x)}
  have hD : D ≤ s.sup W := Submodule.span_le.2 (by
    rintro - ⟨f, g, rfl⟩
    have h1 : V ≤ (s.sup W).comap (hitR g) := by
      rw [← hs, Submodule.span_le]
      exact fun y hy => (Finset.le_sup (f := W) hy) (h y _)
    exact h1 (hx _))
  have := Submodule.finiteDimensional_finset_sup s W
  refine ⟨D, isSubcoalgebra_of_isStable fun f y hy => ?_,
    Submodule.finiteDimensional_of_le hD, Submodule.subset_span ⟨1, 1, ?_⟩⟩
  · constructor
    · refine (Submodule.span_le (p := D.comap (hitL f))).2 ?_ hy
      rintro - ⟨a, b, rfl⟩
      exact Submodule.subset_span ⟨f * a, b, by rw [← hitR_hitL, hitL_mul]⟩
    · refine (Submodule.span_le (p := D.comap (hitR f))).2 ?_ hy
      rintro - ⟨a, b, rfl⟩
      exact Submodule.subset_span ⟨a, b * f, hitR_hitR f b _⟩
  · rw [hitL_one, hitR_one]

/-- The elements that all members of a two-sided ideal of the dual algebra kill. -/
def killed (I : TwoSidedIdeal (Hopf.Dual k C)) : Submodule k C where
  carrier := {x | ∀ f ∈ I, f x = 0}
  zero_mem' f _ := map_zero f
  add_mem' hx hy f hf := by rw [map_add, hx f hf, hy f hf, add_zero]
  smul_mem' c x hx f hf := by rw [map_smul, hx f hf, smul_zero]

/-- They form a subcoalgebra. -/
theorem isSubcoalgebra_killed (I : TwoSidedIdeal (Hopf.Dual k C)) : (killed I).IsSubcoalgebra :=
  isSubcoalgebra_of_isStable fun f x hx =>
    ⟨fun g hg => (apply_hitL f g x).trans (hx _ (I.mul_mem_right _ _ hg)),
      fun g hg => (apply_hitR f g x).trans (hx _ (I.mul_mem_left _ _ hg))⟩

/-- The linear forms that vanish on a subcoalgebra, a two-sided ideal of the dual algebra. -/
noncomputable def annihilator {D : Submodule k C} (h : D.IsSubcoalgebra) :
    TwoSidedIdeal (Hopf.Dual k C) :=
  .mk' {f | ∀ x ∈ D, f x = 0} (fun _ _ => rfl)
    (fun hf hg x hx => by rw [Hopf.Dual.add_apply, hf x hx, hg x hx, add_zero])
    (fun {f} hf x hx => by rw [← neg_one_smul k f, Hopf.Dual.smul_apply, hf x hx, mul_zero])
    (fun {f g} hg x hx =>
      (apply_hitR f g x).symm.trans (hg _ (isStable_of_isSubcoalgebra h f x hx).2))
    (fun {f g} hf x hx =>
      (apply_hitL g f x).symm.trans (hf _ (isStable_of_isSubcoalgebra h g x hx).1))

/-- A linear form lies in the annihilator when it vanishes on the subcoalgebra. -/
theorem mem_annihilator {D : Submodule k C} (h : D.IsSubcoalgebra) {f : Hopf.Dual k C} :
    f ∈ annihilator h ↔ ∀ x ∈ D, f x = 0 :=
  TwoSidedIdeal.mem_mk' ..

/-- In finite dimension an ideal that kills nothing is the whole dual algebra. -/
theorem eq_top_of_killed_eq_bot [FiniteDimensional k C] {I : TwoSidedIdeal (Hopf.Dual k C)}
    (h : killed I = ⊥) : I = ⊤ := by
  let W : Submodule k (Module.Dual k C) :=
    { carrier := {φ | (Hopf.Dual.linearEquiv k C).symm φ ∈ I}
      zero_mem' := by simp
      add_mem' := fun {f g} hf hg => by
        change (Hopf.Dual.linearEquiv k C).symm (f + g) ∈ I
        rw [map_add]
        exact I.add_mem hf hg
      smul_mem' := fun c f hf => by
        change (Hopf.Dual.linearEquiv k C).symm (c • f) ∈ I
        rw [map_smul, ← smul_one_mul]
        exact I.mul_mem_left _ _ hf }
  have hW : W.dualCoannihilator = ⊥ := eq_bot_iff.2 fun x hx => h ▸ fun f hf =>
    (Submodule.mem_dualCoannihilator x).1 hx (Hopf.Dual.linearEquiv k C f) (by
      change (Hopf.Dual.linearEquiv k C).symm _ ∈ I
      rwa [LinearEquiv.symm_apply_apply])
  have hW' : W = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), hW,
      Submodule.dualAnnihilator_bot]
  refine eq_top_iff.2 fun f _ => ?_
  have := hW'.ge (Submodule.mem_top (x := Hopf.Dual.linearEquiv k C f))
  rwa [← (Hopf.Dual.linearEquiv k C).symm_apply_apply f]

/-- **Simple coalgebras.** A coalgebra is not zero and has no subcoalgebra but zero and itself,
exactly when it has finite dimension and its dual algebra is simple. -/
theorem isSimple_iff :
    Coalgebra.IsSimple k C ↔ FiniteDimensional k C ∧ IsSimpleRing (Hopf.Dual k C) := by
  constructor
  · intro h
    obtain ⟨x, -, hx⟩ := (Submodule.ne_bot_iff _).1 h.ne_bot
    obtain ⟨D, hD, hfin, hxD⟩ := exists_finiteDimensional_isSubcoalgebra (k := k) x
    obtain rfl : D = ⊤ := (h.eq_bot_or_eq D le_top hD).resolve_left fun h0 =>
      hx ((Submodule.mem_bot k).1 (h0 ▸ hxD))
    have hfin' : FiniteDimensional k C := Module.Finite.equiv (Submodule.topEquiv (R := k) (M := C))
    have : Nontrivial (Hopf.Dual k C) := not_subsingleton_iff_nontrivial.1 fun _ =>
      hx (eq_of_apply_eq (k := k) fun g => by
        rw [Subsingleton.elim g 0, Hopf.Dual.zero_apply, Hopf.Dual.zero_apply])
    refine ⟨hfin', .of_eq_bot_or_eq_top fun I => ?_⟩
    refine (h.eq_bot_or_eq _ le_top (isSubcoalgebra_killed I)).symm.imp (fun h1 => ?_)
      eq_top_of_killed_eq_bot
    exact eq_bot_iff.2 fun f hf => (TwoSidedIdeal.mem_bot _).2
      (Hopf.Dual.ext fun x => h1.ge (Submodule.mem_top (x := x)) f hf)
  · rintro ⟨hfin, hs⟩
    refine ⟨isSubcoalgebra_of_isStable fun _ _ _ => ⟨trivial, trivial⟩, fun h => ?_,
      fun E _ hE => ?_⟩
    · obtain ⟨f, g, hfg⟩ := exists_pair_ne (Hopf.Dual k C)
      refine hfg (Hopf.Dual.ext fun x => ?_)
      rw [(Submodule.mem_bot k).1 (h.le (Submodule.mem_top (x := x))), map_zero, map_zero]
    · refine (eq_bot_or_eq_top (annihilator hE)).symm.imp (fun h => ?_) fun h => ?_
      · refine eq_bot_iff.2 fun x hx =>
          (Submodule.mem_bot k).2 (eq_of_apply_eq (k := k) fun f => ?_)
        rw [(mem_annihilator hE).1 (h ▸ TwoSidedIdeal.mem_top _) x hx, map_zero]
      · by_contra hne
        obtain ⟨x, hx⟩ := not_forall.1 (mt (Submodule.eq_top_iff').2 hne)
        obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_notMem hx
        have h1 : (Hopf.Dual.linearEquiv k C).symm φ ∈ annihilator hE :=
          (mem_annihilator hE).2 fun y hy => hle hy
        rw [h, TwoSidedIdeal.mem_bot, LinearEquiv.map_eq_zero_iff] at h1
        exact hφ (h1 ▸ rfl)

end Checks.SimpleCoalgebra
