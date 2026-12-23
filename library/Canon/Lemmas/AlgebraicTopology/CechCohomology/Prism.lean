/-
The prism between two maps of index sets, and refinements of covers.
-/
import Canon.AlgebraicTopology.CechCohomology
import Mathlib.Tactic.Abel

/-!
# Refinements act trivially on Čech cohomology

Two maps `f, g : Y → X` of index sets pull cochains back to cochains that differ by the coboundary
of a prism, up to the prism of the coboundary.

## Main results

* `CechCohomology.coboundary_prism`: the homotopy formula of the prism.
* `CechCohomology.exists_mk_comp_eq`: the pull-backs of a cocycle on a cover along two refinements
  have the same class.
-/

open Filter TopologicalSpace Topology Finset

namespace CechCohomology

section Prism

variable {X Y M : Type*} [AddCommGroup M] {n : ℕ}

theorem coboundary_apply (c : (Fin n → X) → M) (s : Fin (n + 1) → X) :
    coboundary c s = ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • c (i.removeNth s) := rfl

theorem coboundary_cons (c : (Fin (n + 1) → X) → M) (b : X) (s : Fin (n + 1) → X) :
    coboundary c (Fin.cons b s) = c s - coboundary (fun t => c (Fin.cons b t)) s := by
  rw [coboundary_apply, Fin.sum_univ_succ, coboundary_apply, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · simp
  · refine sum_congr rfl fun i _ => ?_
    have h : i.succ.removeNth (Fin.cons b s : Fin (n + 2) → X) = Fin.cons b (i.removeNth s) := by
      funext j
      refine Fin.cases ?_ (fun k => ?_) j <;> simp [Fin.removeNth]
    rw [h, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]

theorem coboundary_zero (c : (Fin 0 → X) → M) (s : Fin 1 → X) : coboundary c s = c ![] := by
  simp [coboundary_apply, Subsingleton.elim (Fin.removeNth (0 : Fin 1) s) ![]]

/-- The prism between two maps: a cochain of length `n + 1` on `X` gives one of length `n` on `Y`.
-/
def prism (f g : Y → X) : (n : ℕ) → ((Fin (n + 1) → X) → M) → (Fin n → Y) → M
  | 0, _, _ => 0
  | n + 1, c, s =>
    c (Fin.cons (f (s 0)) (Fin.cons (g (s 0)) (g ∘ Fin.tail s))) -
      prism f g n (fun t => c (Fin.cons (f (s 0)) t)) (Fin.tail s)

theorem prism_cons (f g : Y → X) (c : (Fin (n + 2) → X) → M) (b : Y) (s : Fin n → Y) :
    prism f g (n + 1) c (Fin.cons b s) =
      c (Fin.cons (f b) (Fin.cons (g b) (g ∘ s))) -
        prism f g n (fun t => c (Fin.cons (f b) t)) s := by
  simp [prism]

theorem prism_sub (f g : Y → X) (c e : (Fin (n + 1) → X) → M) :
    prism f g n (c - e) = prism f g n c - prism f g n e := by
  induction n with
  | zero => funext a; simp [prism]
  | succ n ih =>
    funext a
    simp only [prism, Pi.sub_apply]
    rw [show (fun t => c (Fin.cons (f (a 0)) t) - e (Fin.cons (f (a 0)) t)) =
      (fun t => c (Fin.cons (f (a 0)) t)) - fun t => e (Fin.cons (f (a 0)) t) from rfl, ih,
      Pi.sub_apply]
    abel

/-- The prism only sees the tuples in the two images of a tuple. -/
theorem prism_mem (f g : Y → X) (S : AddSubgroup M) {c : (Fin (n + 1) → X) → M} {s : Fin n → Y}
    (h : ∀ v : Fin (n + 1) → X, (∀ i, ∃ j, v i = f (s j) ∨ v i = g (s j)) → c v ∈ S) :
    prism f g n c s ∈ S := by
  induction n with
  | zero => exact S.zero_mem
  | succ n ih =>
    refine S.sub_mem (h _ fun i => ?_) (ih fun v hv => h _ fun i => ?_)
    · refine Fin.cases ⟨0, .inl (by simp)⟩ (fun k => ?_) i
      refine Fin.cases ⟨0, .inr (by simp)⟩ (fun l => ?_) k
      exact ⟨l.succ, .inr (by simp [Fin.tail])⟩
    · refine Fin.cases ⟨0, .inl (by simp)⟩ (fun k => ?_) i
      obtain ⟨j, hj⟩ := hv k
      exact ⟨j.succ, by simpa [Fin.tail] using hj⟩

/-- **The homotopy formula of the prism**: `δ h + h δ = g^* - f^*`. -/
theorem coboundary_prism (f g : Y → X) (c : (Fin (n + 1) → X) → M) (s : Fin (n + 1) → Y) :
    coboundary (prism f g n c) s + prism f g (n + 1) (coboundary c) s = c (g ∘ s) - c (f ∘ s) := by
  induction n with
  | zero =>
    obtain ⟨b, t, rfl⟩ : ∃ b t, Fin.cons b t = s := ⟨s 0, Fin.tail s, Fin.cons_self_tail s⟩
    rw [coboundary_zero, prism_cons, coboundary_cons]
    simp only [prism, coboundary_zero, sub_zero, zero_add, Fin.comp_cons]
    simp [Subsingleton.elim (f ∘ t) ![]]
  | succ n ih =>
    obtain ⟨b, t, rfl⟩ : ∃ b t, Fin.cons b t = s := ⟨s 0, Fin.tail s, Fin.cons_self_tail s⟩
    rw [coboundary_cons, prism_cons]
    have h1 : coboundary (fun s => prism f g (n + 1) c (Fin.cons b s)) t =
        coboundary (fun s => c (Fin.cons (f b) (Fin.cons (g b) (g ∘ s)))) t -
          coboundary (prism f g n fun s => c (Fin.cons (f b) s)) t := by
      rw [show (fun s => prism f g (n + 1) c (Fin.cons b s)) =
        (fun s => c (Fin.cons (f b) (Fin.cons (g b) (g ∘ s)))) -
          prism f g n (fun s => c (Fin.cons (f b) s)) from funext fun s => prism_cons f g c b s,
        map_sub, Pi.sub_apply]
    have h2 : (fun s => coboundary c (Fin.cons (f b) s)) =
        c - coboundary (fun s => c (Fin.cons (f b) s)) :=
      funext fun s => coboundary_cons c (f b) s
    have h3 : coboundary (fun s => c (Fin.cons (f b) (Fin.cons (g b) (g ∘ s)))) t =
        coboundary (fun u => c (Fin.cons (f b) (Fin.cons (g b) u))) (g ∘ t) := rfl
    have h4 := ih (fun s => c (Fin.cons (f b) s)) t
    rw [h1, h3, coboundary_cons, coboundary_cons, h2, prism_sub, Pi.sub_apply, Fin.comp_cons,
      Fin.comp_cons]
    rw [← sub_eq_zero, ← sub_eq_zero.2 h4]
    abel

end Prism

variable {X A : Type*} [TopologicalSpace X] [AddCommGroup A] [TopologicalSpace A]
  [IsTopologicalAddGroup A] {n : ℕ}

variable (A) in
/-- The functions that are continuous at a point. -/
def continuousAtSubgroup (x : X) : AddSubgroup (X → A) where
  carrier := {φ | ContinuousAt φ x}
  zero_mem' := continuousAt_const
  add_mem' := .add
  neg_mem' := .neg

theorem continuousAt_coboundary {k : ℕ} {V : (x : X) → OpenNhdsOf x} {b : (Fin k → X) → X → A}
    (hb : ∀ s x, (∀ i, x ∈ V (s i)) → ContinuousAt (b s) x) (s : Fin (k + 1) → X) (x : X)
    (hx : ∀ i, x ∈ V (s i)) : ContinuousAt (coboundary b s) x := by
  have h : coboundary b s ∈ continuousAtSubgroup A x := by
    rw [coboundary_apply]
    exact sum_mem fun i _ => zsmul_mem (hb _ x fun j => hx (i.succAbove j)) _
  exact h

/-- **Refinements act trivially**: let `c` be a cocycle on an open cover `U`, and let `r` and `r'`
choose for each point a member of the cover that contains it.  The pull-backs of `c` along `r` and
`r'` are cocycles of one class. -/
theorem exists_mk_comp_eq {ι : Type*} {U : ι → Set X} (hU : ∀ i, IsOpen (U i))
    {c : (Fin (n + 1) → ι) → X → A} (hc : ∀ s x, (∀ i, x ∈ U (s i)) → ContinuousAt (c s) x)
    (hc' : ∀ s x, (∀ i, x ∈ U (s i)) → coboundary c s x = 0) {r r' : X → ι} (hr : ∀ x, x ∈ U (r x))
    (hr' : ∀ x, x ∈ U (r' x)) :
    ∃ (h : (fun s => c (r ∘ s)) ∈ cocycles X A n) (h' : (fun s => c (r' ∘ s)) ∈ cocycles X A n),
      (QuotientAddGroup.mk ⟨_, h'⟩ : CechCohomology X A n) = QuotientAddGroup.mk ⟨_, h⟩ := by
  let W (x : X) : OpenNhdsOf x :=
    ⟨⟨U (r x) ∩ U (r' x), (hU _).inter (hU _)⟩, hr x, hr' x⟩
  have hW {m : ℕ} {s : Fin m → X} {x : X} (hx : ∀ i, x ∈ W (s i)) (v : Fin (m + 1) → ι)
      (hv : ∀ i, ∃ j, v i = r (s j) ∨ v i = r' (s j)) (i : Fin (m + 1)) : x ∈ U (v i) := by
    obtain ⟨j, hj | hj⟩ := hv i
    · exact hj ▸ (hx j).1
    · exact hj ▸ (hx j).2
  refine ⟨⟨eventually_overlaps.2 ⟨W, fun s x hx => hc _ x fun i => (hx i).1⟩,
      eventually_overlaps.2 ⟨W, fun s x hx => hc' (r ∘ s) x fun i => (hx i).1⟩⟩,
    ⟨eventually_overlaps.2 ⟨W, fun s x hx => hc _ x fun i => (hx i).2⟩,
      eventually_overlaps.2 ⟨W, fun s x hx => hc' (r' ∘ s) x fun i => (hx i).2⟩⟩, ?_⟩
  rw [QuotientAddGroup.eq_iff_sub_mem]
  refine ⟨prism r r' n c, ?_, eventually_overlaps.2 ⟨W, fun s x hx => ?_⟩,
    eventually_overlaps.2 ⟨W, fun s x hx => ?_⟩⟩
  · rintro rfl
    rfl
  · exact prism_mem r r' (continuousAtSubgroup A x) fun v hv => hc v x (hW hx v hv)
  · have h : prism r r' (n + 1) (coboundary c) s x = 0 :=
      prism_mem r r' (Pi.evalAddMonoidHom (fun _ : X => A) x).ker fun v hv => hc' v x (hW hx v hv)
    have h' := congrFun (coboundary_prism r r' c s) x
    rw [Pi.add_apply, h, add_zero] at h'
    exact h'.symm

end CechCohomology
