import Canon.CobordismProgram.Stabilisation.Proofs.PathClass
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.BaseChange
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Loops of a weak equivalence of spaces of families

An operation on members which gives a weak equivalence of spaces of families gives one of the
spaces of their iterated loops: one loop is the fibre of the end point of paths, and a loop of
loops is a loop with one more coordinate.

## Main results

* `CobordismProgram.Submanifolds.FamilyClass.isWeakEquivalence_loopsHom`
* `CobordismProgram.Submanifolds.FamilyClass.isWeakEquivalence_suspendHom`
-/

open CategoryTheory Limits Simplicial Opposite Set HomotopicalAlgebra
open scoped unitInterval SSet.modelCategoryQuillen Topology.Homotopy
open Canon (TopologicalSimplex)

noncomputable section

namespace CobordismProgram.Submanifolds.FamilyClass

variable {M N : Type} (F : FamilyClass M) {G : FamilyClass N}

/-- The class of families of paths from the base member back to it. -/
def loop (e : M) : FamilyClass (I → M) :=
  (F.paths e).sub fun γ ↦ γ 1 = e

/-- The loops of a member are the fibre of the end point of paths. -/
theorem isPullback_loop (e : M) :
    IsPullback (inclHom (F := F.loop e) (G := F.paths e) fun _ hv ↦ hv.1)
      ((F.loop e).pushHom (F.sub fun m ↦ m = e) (fun γ ↦ γ 1)
        fun _ hv ↦ ⟨F.comp hv.1.1 ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)), hv.2⟩)
      (F.endHom e) (inclHom (F := F.sub fun m ↦ m = e) (G := F) fun _ hv ↦ hv.1) := by
  refine IsPullback.of_forall_isPullback_app fun L ↦ ?_
  rw [Types.isPullback_iff]
  refine ⟨rfl, fun x y h ↦ Subtype.ext (congrArg (fun z ↦ z.1) h.1), fun γ z h ↦ ?_⟩
  have h' : ∀ s, γ.1 s 1 = e := fun s ↦ (congrFun (congrArg Subtype.val h) s).trans (z.2.2 s)
  exact ⟨⟨γ.1, γ.2, h'⟩, Subtype.ext rfl, Subtype.ext (funext fun s ↦
    (h' s).trans (z.2.2 s).symm)⟩

variable {F}

/-- An operation on members which fixes the base member acts on families of loops of members. -/
def loopHom {e : M} {e' : N} (f : M → N) (he : f e = e')
    (hf : ∀ {P : Type} [TopologicalSpace P] (v : P → M), F.IsMember v → G.IsMember (f ∘ v)) :
    (F.loop e).space ⟶ (G.loop e').space :=
  (F.loop e).pushHom (G.loop e') (fun γ ↦ f ∘ γ) fun _ hv ↦
    ⟨⟨hf _ hv.1.1, fun x ↦ (congrArg f (hv.1.2 x)).trans he⟩,
      fun x ↦ (congrArg f (hv.2 x)).trans he⟩

/-- A weak equivalence of spaces of families gives one of the spaces of loops. -/
theorem isWeakEquivalence_loopHom {e : M} {e' : N} (f : M → N) (he : f e = e')
    (hf : ∀ {P : Type} [TopologicalSpace P] (v : P → M), F.IsMember v → G.IsMember (f ∘ v))
    (hbase : F.IsMember fun _ : Unit ↦ e) (h : Canon.IsWeakEquivalence (F.pushHom G f hf)) :
    Canon.IsWeakEquivalence (loopHom f he hf) := by
  have := F.fibration_endHom e
  have := G.fibration_endHom e'
  have := F.kanComplex_space
  have := G.kanComplex_space
  have := (F.sub fun m ↦ m = e).kanComplex_space
  have := (G.sub fun m ↦ m = e').kanComplex_space
  let b : (F.sub fun m ↦ m = e).space ⟶ (G.sub fun m ↦ m = e').space :=
    (F.sub fun m ↦ m = e).pushHom (G.sub fun m ↦ m = e') f fun _ hv ↦
      ⟨hf _ hv.1, fun x ↦ (congrArg f (hv.2 x)).trans he⟩
  have hb : Canon.IsWeakEquivalence b := by
    have : IsIso b := isIso_pushHom f (fun _ ↦ e) _
      (fun _ _ ↦ ⟨isMember_const hbase _, fun _ ↦ rfl⟩) (fun _ hv x ↦ (hv.2 x).symm)
      (fun _ hv x ↦ he.trans (hv.2 x).symm)
    exact .of_isIso b
  have hm := Canon.IsWeakEquivalence.pullback_map
    (f := F.endHom e) (f' := G.endHom e')
    (g := inclHom (F := F.sub fun m ↦ m = e) (G := F) fun _ hv ↦ hv.1)
    (g' := inclHom (F := G.sub fun m ↦ m = e') (G := G) fun _ hv ↦ hv.1)
    (a := pathsHom f he hf) (b := b) rfl rfl
    (isWeakEquivalence_pathsHom f he hf hbase) hb h
  refine (Canon.IsWeakEquivalence.comp_iff_left
    (.of_isIso (G.isPullback_loop e').isoPullback.hom)).1 ?_
  convert ((Canon.IsWeakEquivalence.of_isIso (F.isPullback_loop e).isoPullback.hom).comp hm)
    using 1
  apply pullback.hom_ext <;>
    simp only [pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_snd,
      IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_snd,
      IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc] <;>
    rfl

/-- Members are loops without coordinates. -/
theorem isIso_pushHom_loops_zero (e : M) :
    IsIso ((F.loops 0 e).pushHom F (fun γ ↦ γ default) fun _ hv ↦
      F.comp hv.1 ((ContinuousMap.id _).prodMk (ContinuousMap.const _ default))) :=
  isIso_pushHom _ (fun m _ ↦ m) _
    (fun _ hv ↦ ⟨F.comp hv ContinuousMap.fst, fun _ _ ht ↦ ht.choose.elim0⟩)
    (fun v _ x ↦ funext fun t ↦ congrArg (v x) (Subsingleton.elim _ t)) (fun _ _ _ ↦ rfl)

/-- The loop of a loop of members, as a loop with one more coordinate. -/
def flatten {q : ℕ} (γ : I → (Fin q → I) → M) : (Fin (q + 1) → I) → M :=
  fun y ↦ γ (y 0) fun i ↦ y i.succ

/-- Flattening carries iterated loops to loops of the next order. -/
theorem isMember_flatten {q : ℕ} {e : M} {P : Type} [TopologicalSpace P]
    (v : P → I → (Fin q → I) → M) (hv : ((F.loops q e).loop fun _ ↦ e).IsMember v) :
    (F.loops (q + 1) e).IsMember (flatten ∘ v) := by
  refine ⟨F.comp hv.1.1.1 (⟨fun p ↦ ((p.1, p.2 0), fun i ↦ p.2 i.succ), by fun_prop⟩ :
    C(P × (Fin (q + 1) → I), (P × I) × (Fin q → I))), fun x y hy ↦ ?_⟩
  obtain ⟨i, hi⟩ := hy
  show v x (y 0) (fun i ↦ y i.succ) = e
  induction i using Fin.cases with
  | zero =>
    rcases hi with h | h <;> rw [h]
    exacts [congrFun (hv.1.2 x) _, congrFun (hv.2 x) _]
  | succ j => exact hv.1.1.2 (x, y 0) _ ⟨j, hi⟩

/-- A loop with one more coordinate, as a loop of loops. -/
def unflatten {q : ℕ} (γ : (Fin (q + 1) → I) → M) : I → (Fin q → I) → M :=
  fun t z ↦ γ (Fin.cons t z)

/-- Unflattening carries loops to iterated loops. -/
theorem isMember_unflatten {q : ℕ} {e : M} {P : Type} [TopologicalSpace P]
    (v : P → (Fin (q + 1) → I) → M) (hv : (F.loops (q + 1) e).IsMember v) :
    ((F.loops q e).loop fun _ ↦ e).IsMember (unflatten ∘ v) := by
  let φ : C((P × I) × (Fin q → I), P × (Fin (q + 1) → I)) :=
    ⟨fun p ↦ (p.1.1, Fin.cons p.1.2 p.2), (continuous_fst.comp continuous_fst).prodMk
      (Continuous.finCons (A := fun _ ↦ I) (continuous_snd.comp continuous_fst) continuous_snd)⟩
  exact ⟨⟨⟨F.comp hv.1 φ, fun p z ⟨i, hi⟩ ↦ hv.2 p.1 (Fin.cons p.2 z) ⟨i.succ, by simpa using hi⟩⟩,
    fun x ↦ funext fun z ↦ hv.2 x (Fin.cons 0 z) ⟨0, Or.inl (Fin.cons_zero _ _)⟩⟩,
    fun x ↦ funext fun z ↦ hv.2 x (Fin.cons 1 z) ⟨0, Or.inr (Fin.cons_zero _ _)⟩⟩

/-- Loops of loops are loops with one more coordinate. -/
theorem isIso_pushHom_flatten (q : ℕ) (e : M) :
    IsIso (((F.loops q e).loop fun _ ↦ e).pushHom (F.loops (q + 1) e) flatten
      fun v hv ↦ isMember_flatten v hv) :=
  isIso_pushHom _ unflatten _ (fun v hv ↦ isMember_unflatten v hv)
    (fun v _ x ↦ funext fun t ↦ funext fun z ↦ by
      simp only [flatten, unflatten, Fin.cons_zero, Fin.cons_succ])
    (fun v _ x ↦ funext fun y ↦ congrArg (v x) (Fin.cons_self_tail y))

/-- A weak equivalence of spaces of families gives one of the spaces of iterated loops. -/
theorem isWeakEquivalence_loopsHom {e : M} {e' : N} (f : M → N) (he : f e = e')
    (hf : ∀ {P : Type} [TopologicalSpace P] (v : P → M), F.IsMember v → G.IsMember (f ∘ v))
    (hbase : F.IsMember fun _ : Unit ↦ e) (h : Canon.IsWeakEquivalence (F.pushHom G f hf))
    (q : ℕ) : Canon.IsWeakEquivalence (loopsHom q f he hf) := by
  induction q with
  | zero =>
    have := F.isIso_pushHom_loops_zero e
    have := G.isIso_pushHom_loops_zero e'
    let i := (G.loops 0 e').pushHom G (fun γ ↦ γ default) fun _ hv ↦
      G.comp hv.1 ((ContinuousMap.id _).prodMk (ContinuousMap.const _ default))
    let j := (F.loops 0 e).pushHom F (fun γ ↦ γ default) fun _ hv ↦
      F.comp hv.1 ((ContinuousMap.id _).prodMk (ContinuousMap.const _ default))
    have hsq : loopsHom 0 f he hf ≫ i = j ≫ F.pushHom G f hf := by
      ext L v
      exact Subtype.ext (funext fun _ ↦ rfl)
    refine (Canon.IsWeakEquivalence.comp_iff_left (.of_isIso i)).1 ?_
    rw [hsq]
    exact (Canon.IsWeakEquivalence.of_isIso j).comp h
  | succ q ih =>
    have := F.isIso_pushHom_flatten q e
    have := G.isIso_pushHom_flatten q e'
    have hstep := isWeakEquivalence_loopHom (F := F.loops q e) (G := G.loops q e')
      (fun γ ↦ f ∘ γ) (funext fun _ ↦ he)
      (fun _ hv ↦ ⟨hf _ hv.1, fun x t ht ↦ (congrArg f (hv.2 x t ht)).trans he⟩)
      ⟨isMember_const hbase _, fun _ _ _ ↦ rfl⟩ ih
    let i := ((F.loops q e).loop fun _ ↦ e).pushHom (F.loops (q + 1) e) flatten
      fun v hv ↦ isMember_flatten v hv
    let j := ((G.loops q e').loop fun _ ↦ e').pushHom (G.loops (q + 1) e') flatten
      fun v hv ↦ isMember_flatten v hv
    refine (Canon.IsWeakEquivalence.comp_iff_right (.of_isIso i)).1 ?_
    convert hstep.comp (.of_isIso j) using 1
    ext L v
    exact Subtype.ext (funext fun _ ↦ rfl)

/-- Loops of members of the class of loops are loops with one more coordinate, the first. -/
theorem isIso_pushHom_swap (q : ℕ) (e : M) :
    IsIso (((F.loop e).loops q fun _ ↦ e).pushHom (F.loops (q + 1) e) (fun γ ↦ suspend
      (fun t m ↦ m t) γ) fun {P} _ v hv ↦ by
        refine ⟨F.comp hv.1.1.1 (⟨fun p ↦ ((p.1, fun i ↦ p.2 i.succ), p.2 0), by fun_prop⟩ :
          C(P × (Fin (q + 1) → I), (P × (Fin q → I)) × I)), fun x y hy ↦ ?_⟩
        obtain ⟨i, hi⟩ := hy
        show v x (fun i ↦ y i.succ) (y 0) = e
        induction i using Fin.cases with
        | zero =>
          rcases hi with h | h <;> rw [h]
          exacts [hv.1.1.2 (x, _), hv.1.2 (x, _)]
        | succ j => exact congrFun (hv.2 x _ ⟨j, hi⟩) _) :=
  isIso_pushHom _ (fun (γ : (Fin (q + 1) → I) → M) (z : Fin q → I) t ↦ γ (Fin.cons t z)) _
    (fun {P} _ v hv ↦ by
      let φ : C((P × (Fin q → I)) × I, P × (Fin (q + 1) → I)) :=
        ⟨fun p ↦ (p.1.1, Fin.cons p.2 p.1.2), (continuous_fst.comp continuous_fst).prodMk
          (Continuous.finCons (A := fun _ ↦ I) continuous_snd
            (continuous_snd.comp continuous_fst))⟩
      exact ⟨⟨⟨F.comp hv.1 φ,
        fun p ↦ hv.2 p.1 (Fin.cons 0 p.2) ⟨0, Or.inl (Fin.cons_zero _ _)⟩⟩,
        fun p ↦ hv.2 p.1 (Fin.cons 1 p.2) ⟨0, Or.inr (Fin.cons_zero _ _)⟩⟩,
        fun x z ⟨i, hi⟩ ↦ funext fun t ↦ hv.2 x (Fin.cons t z) ⟨i.succ, by simpa using hi⟩⟩)
    (fun v _ x ↦ funext fun z ↦ funext fun t ↦ by
      simp only [suspend, Fin.cons_zero, Fin.cons_succ])
    (fun v _ x ↦ funext fun y ↦ by exact congrArg (v x) (Fin.cons_self_tail y))

/-- If moving members along an interval is a weak equivalence onto the space of loops, the
suspension of iterated loops is a weak equivalence. -/
theorem isWeakEquivalence_suspendHom (q : ℕ) {e : M} {e' : N} (s : I → M → N)
    (hs : ∀ {P : Type} [TopologicalSpace P] (v : P → M), F.IsMember v →
      G.IsMember fun p : P × I ↦ s p.2 (v p.1))
    (h₀ : ∀ m, s 0 m = e') (h₁ : ∀ m, s 1 m = e') (he : ∀ t, s t e = e')
    (hbase : F.IsMember fun _ : Unit ↦ e)
    (h : Canon.IsWeakEquivalence (F.pushHom (G.loop e') (fun m t ↦ s t m)
      fun _ hv ↦ ⟨⟨hs _ hv, fun _ ↦ h₀ _⟩, fun _ ↦ h₁ _⟩)) :
    Canon.IsWeakEquivalence (suspendHom (F := F) q s hs h₀ h₁ he) := by
  have hl := isWeakEquivalence_loopsHom (G := G.loop e') (fun m t ↦ s t m) (funext he) _ hbase h q
  have := G.isIso_pushHom_swap q e'
  convert hl.comp (.of_isIso (((G.loop e').loops q fun _ ↦ e').pushHom (G.loops (q + 1) e')
    (fun γ ↦ suspend (fun t m ↦ m t) γ) _)) using 1
  ext L v
  exact Subtype.ext (funext fun _ ↦ rfl)

end CobordismProgram.Submanifolds.FamilyClass
