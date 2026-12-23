/-
Propagation of tangent directions along orbits of analytic flows.
-/
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Propagation along orbits of analytic flows

Let finitely or infinitely many families `φ i` of maps of a finite-dimensional space, analytic in
time and point, satisfy `φ i (-t) ∘ φ i t = id`, and let `X i` be vector fields.  A word `w` moves
a point `x` to `w.foldr (fun q y => φ q.1 q.2 y) x`.  The vectors `X i` at the moved points,
brought back to `x`, span a space `L x` that is carried along by the words: what the flows reach
somewhere on an orbit they reach at every point of it.  By the identity theorem an analytic
function that is not zero somewhere on an orbit is non-zero densely on it.

## Main results

* `Goldman.CompactErgodicity.Orbit.fderiv_mem_span`
* `Goldman.CompactErgodicity.Orbit.mem_closure_setOf_ne_zero`,
  `Goldman.CompactErgodicity.Orbit.mem_closure_setOf_forall_ne_zero`
* `Goldman.CompactErgodicity.Orbit.mapsTo_closure_orbit`
-/

open Filter Set
open scoped Topology

noncomputable section

namespace Goldman.CompactErgodicity.Orbit

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type*} {φ : ι → ℝ → V → V}

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- A word followed by its inverse word moves nothing. -/
theorem move_back_move (hinv : ∀ i t x, φ i (-t) (φ i t x) = x) (w : List (ι × ℝ)) (x : V) :
    (w.reverse.map fun q => (q.1, -q.2)).foldr (fun q y => φ q.1 q.2 y)
      (w.foldr (fun q y => φ q.1 q.2 y) x) = x := by
  induction w with
  | nil => rfl
  | cons q w ih => simpa [List.foldr_append, hinv] using ih

/-- The moves of a word are analytic in times and point. -/
theorem analyticOnNhd_move
    (hφ : ∀ i, AnalyticOnNhd ℝ (fun q : ℝ × V => φ i q.1 q.2) univ) :
    ∀ (n : ℕ) (l : Fin n → ι),
      AnalyticOnNhd ℝ (fun q : (Fin n → ℝ) × V =>
        (List.ofFn fun k => (l k, q.1 k)).foldr (fun q y => φ q.1 q.2 y) q.2) univ
  | 0, l => fun q _ => by simpa using analyticAt_snd
  | n + 1, l => fun q _ => by
    have h₁ : AnalyticAt ℝ (fun q : (Fin (n + 1) → ℝ) × V =>
        (fun k : Fin n => q.1 k.succ, q.2)) q :=
      (AnalyticAt.pi fun k : Fin n =>
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) k.succ).comp
        (ContinuousLinearMap.fst ℝ (Fin (n + 1) → ℝ) V)).analyticAt _).prod analyticAt_snd
    have h₂ := (analyticOnNhd_move hφ n (fun k => l k.succ) _ (mem_univ _)).comp h₁
    have h₀ : AnalyticAt ℝ (fun q : (Fin (n + 1) → ℝ) × V => q.1 0) q :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) 0).comp
        (ContinuousLinearMap.fst ℝ (Fin (n + 1) → ℝ) V)).analyticAt _
    simpa [List.ofFn_succ, Function.comp_def] using
      (hφ (l 0) _ (mem_univ _)).comp₂ h₀ h₂

/-- An analytic function that is not zero somewhere on an orbit is non-zero densely on it. -/
theorem mem_closure_setOf_ne_zero
    (hφ : ∀ i, AnalyticOnNhd ℝ (fun q : ℝ × V => φ i q.1 q.2) univ)
    (h0 : ∀ i x, φ i 0 x = x) (hinv : ∀ i t x, φ i (-t) (φ i t x) = x)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {c : V → W} (hc : AnalyticOnNhd ℝ c univ)
    {p : V} {u : List (ι × ℝ)} (hne : c (u.foldr (fun q y => φ q.1 q.2 y) p) ≠ 0)
    (w : List (ι × ℝ)) :
    w.foldr (fun q y => φ q.1 q.2 y) p ∈
      closure {z | (∃ w' : List (ι × ℝ), z = w'.foldr (fun q y => φ q.1 q.2 y) p) ∧ c z ≠ 0} := by
  set v := u ++ w.reverse.map fun q => (q.1, -q.2)
  let l : Fin v.length → ι := fun k => (v.get k).1
  let Ψ : (Fin v.length → ℝ) → V := fun s =>
    (List.ofFn fun k => (l k, s k)).foldr (fun q y => φ q.1 q.2 y)
      (w.foldr (fun q y => φ q.1 q.2 y) p)
  have hΨ : AnalyticOnNhd ℝ Ψ univ := fun s _ =>
    (analyticOnNhd_move hφ _ l _ (mem_univ _)).comp₂ analyticAt_id analyticAt_const
  have hv : Ψ (fun k => (v.get k).2) = u.foldr (fun q y => φ q.1 q.2 y) p := by
    change (List.ofFn fun k => v.get k).foldr (fun q y => φ q.1 q.2 y)
      (w.foldr (fun q y => φ q.1 q.2 y) p) = _
    rw [List.ofFn_get]
    simp only [v, List.foldr_append]
    exact congrArg (fun x => u.foldr (fun q y => φ q.1 q.2 y) x) (move_back_move hinv w p)
  have hzero : Ψ 0 = w.foldr (fun q y => φ q.1 q.2 y) p := by
    have : ∀ (m : List ι) (x : V),
        (m.map fun i => (i, (0 : ℝ))).foldr (fun q y => φ q.1 q.2 y) x = x := by
      intro m x
      induction m with
      | nil => rfl
      | cons i m ih => simp only [List.map_cons, List.foldr_cons] at ih ⊢; rw [ih, h0]
    simpa [Ψ, List.map_ofFn, Function.comp_def] using this (List.ofFn l)
      (w.foldr (fun q y => φ q.1 q.2 y) p)
  have hcΨ : AnalyticOnNhd ℝ (c ∘ Ψ) univ := fun s _ => (hc _ (mem_univ _)).comp (hΨ s (mem_univ _))
  have hf : ∃ᶠ s in 𝓝 0, c (Ψ s) ≠ 0 := fun h => by
    refine hne ?_
    rw [← hv]
    exact hcΨ.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ 0)
      (h.mono fun s hs => not_not.1 hs) (mem_univ _)
  rw [mem_closure_iff_frequently]
  refine (hΨ 0 (mem_univ _)).continuousAt.tendsto.frequently (hf.mono fun s hs => ?_) |>
    fun h => hzero ▸ h
  exact ⟨⟨List.ofFn (fun k => (l k, s k)) ++ w, by simp [Ψ, List.foldr_append]⟩, hs⟩

/-- The spanned spaces are carried along by the words. -/
theorem fderiv_mem_span (hφ : ∀ i, AnalyticOnNhd ℝ (fun q : ℝ × V => φ i q.1 q.2) univ)
    (hinv : ∀ i t x, φ i (-t) (φ i t x) = x) (X : ι → V → V) (u : List (ι × ℝ)) (x : V) {v : V}
    (hv : v ∈ Submodule.span ℝ (range fun q : List (ι × ℝ) × ι =>
      fderiv ℝ (fun z => (q.1.reverse.map fun a => (a.1, -a.2)).foldr (fun q y => φ q.1 q.2 y) z)
        (q.1.foldr (fun q y => φ q.1 q.2 y) (u.foldr (fun q y => φ q.1 q.2 y) x))
        (X q.2 (q.1.foldr (fun q y => φ q.1 q.2 y) (u.foldr (fun q y => φ q.1 q.2 y) x))))) :
    fderiv ℝ (fun z => (u.reverse.map fun a => (a.1, -a.2)).foldr (fun q y => φ q.1 q.2 y) z)
        (u.foldr (fun q y => φ q.1 q.2 y) x) v ∈
      Submodule.span ℝ (range fun q : List (ι × ℝ) × ι =>
        fderiv ℝ (fun z => (q.1.reverse.map fun a => (a.1, -a.2)).foldr (fun q y => φ q.1 q.2 y) z)
          (q.1.foldr (fun q y => φ q.1 q.2 y) x)
          (X q.2 (q.1.foldr (fun q y => φ q.1 q.2 y) x))) := by
  have hd : ∀ (m : List (ι × ℝ)) (y : V),
      DifferentiableAt ℝ (fun z => m.foldr (fun q y => φ q.1 q.2 y) z) y := fun m y => by
    induction m with
    | nil => exact differentiableAt_id
    | cons q m ih =>
      exact ((hφ q.1 _ (mem_univ _)).comp₂ analyticAt_const
        analyticAt_id).differentiableAt.comp y ih
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨⟨w, i⟩, rfl⟩ := hv
    refine Submodule.subset_span ⟨(w ++ u, i), ?_⟩
    have hcomp :
        (fun z => ((w ++ u).reverse.map fun a => (a.1, -a.2)).foldr (fun q y => φ q.1 q.2 y) z) =
          (fun z => (u.reverse.map fun a => (a.1, -a.2)).foldr (fun q y => φ q.1 q.2 y) z) ∘
            (fun z => (w.reverse.map fun a => (a.1, -a.2)).foldr (fun q y => φ q.1 q.2 y) z) := by
      ext y; simp [List.foldr_append]
    have hwu : (w ++ u).foldr (fun q y => φ q.1 q.2 y) x =
        w.foldr (fun q y => φ q.1 q.2 y) (u.foldr (fun q y => φ q.1 q.2 y) x) :=
      List.foldr_append ..
    simp only [hcomp, hwu]
    rw [fderiv_comp _ (hd _ _) (hd _ _), ContinuousLinearMap.comp_apply]
    exact congrArg
      (fun y => fderiv ℝ
        (fun z => (u.reverse.map fun a => (a.1, -a.2)).foldr (fun q y => φ q.1 q.2 y) z) y _)
      (move_back_move hinv w (u.foldr (fun q y => φ q.1 q.2 y) x))
  | zero => simp
  | add a b _ _ ha hb => simpa using add_mem ha hb
  | smul t a _ ha => simpa using Submodule.smul_mem _ t ha

/-- A continuous map that keeps the points of an orbit where an analytic function is non-zero in
the orbit maps the closure of the orbit to itself, if the function is non-zero somewhere on it. -/
theorem mapsTo_closure_orbit
    (hφ : ∀ i, AnalyticOnNhd ℝ (fun q : ℝ × V => φ i q.1 q.2) univ)
    (h0 : ∀ i x, φ i 0 x = x) (hinv : ∀ i t x, φ i (-t) (φ i t x) = x)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {c : V → W} (hc : AnalyticOnNhd ℝ c univ)
    {p : V} {u : List (ι × ℝ)} (hne : c (u.foldr (fun q y => φ q.1 q.2 y) p) ≠ 0)
    {T : V → V} (hT : Continuous T)
    (hTm : ∀ x ∈ range (fun w : List (ι × ℝ) => w.foldr (fun q y => φ q.1 q.2 y) p), c x ≠ 0 →
      T x ∈ closure (range (fun w : List (ι × ℝ) => w.foldr (fun q y => φ q.1 q.2 y) p))) :
    MapsTo T (closure (range (fun w : List (ι × ℝ) => w.foldr (fun q y => φ q.1 q.2 y) p)))
      (closure (range (fun w : List (ι × ℝ) => w.foldr (fun q y => φ q.1 q.2 y) p))) := by
  intro z hz
  have h : closure (range (fun w : List (ι × ℝ) => w.foldr (fun q y => φ q.1 q.2 y) p)) ⊆
      closure {y | (∃ w' : List (ι × ℝ), y = w'.foldr (fun q y => φ q.1 q.2 y) p) ∧ c y ≠ 0} :=
    closure_minimal
    (by rintro _ ⟨w, rfl⟩; exact mem_closure_setOf_ne_zero hφ h0 hinv hc hne w) isClosed_closure
  refine closure_minimal ?_ (isClosed_closure.preimage hT) (h hz)
  rintro y ⟨⟨w, rfl⟩, hy⟩
  exact hTm _ ⟨w, rfl⟩ hy

/-- Finitely many analytic conditions, each met somewhere on an orbit, are met together at points
arbitrarily near every point of it. -/
theorem mem_closure_setOf_forall_ne_zero
    (hφ : ∀ i, AnalyticOnNhd ℝ (fun q : ℝ × V => φ i q.1 q.2) univ)
    (h0 : ∀ i x, φ i 0 x = x) (hinv : ∀ i t x, φ i (-t) (φ i t x) = x)
    {κ : Type*} (t : Finset κ) {c : κ → V → ℝ} (hc : ∀ k ∈ t, AnalyticOnNhd ℝ (c k) univ)
    {p : V} (hne : ∀ k ∈ t, ∃ u : List (ι × ℝ), c k (u.foldr (fun q y => φ q.1 q.2 y) p) ≠ 0)
    (w : List (ι × ℝ)) :
    w.foldr (fun q y => φ q.1 q.2 y) p ∈ closure
      {z | (∃ w' : List (ι × ℝ), z = w'.foldr (fun q y => φ q.1 q.2 y) p) ∧
        ∀ k ∈ t, c k z ≠ 0} := by
  suffices h : ∃ u : List (ι × ℝ), ∏ k ∈ t, c k (u.foldr (fun q y => φ q.1 q.2 y) p) ≠ 0 by
    obtain ⟨u, hu⟩ := h
    have ha : AnalyticOnNhd ℝ (fun z => ∏ k ∈ t, c k z) univ := fun z _ =>
      Finset.analyticAt_fun_prod t fun k hk => hc k hk z (mem_univ z)
    refine closure_mono ?_ (mem_closure_setOf_ne_zero hφ h0 hinv ha hu w)
    exact fun z hz => ⟨hz.1, Finset.prod_ne_zero_iff.1 hz.2⟩
  clear w
  induction t using Finset.cons_induction with
  | empty => exact ⟨[], by simp⟩
  | cons a t ha ih =>
    obtain ⟨u, hu⟩ := ih (fun k hk => hc k (Finset.mem_cons_of_mem hk))
      fun k hk => hne k (Finset.mem_cons_of_mem hk)
    obtain ⟨v, hv⟩ := hne a (Finset.mem_cons_self a t)
    have hq := mem_closure_setOf_ne_zero hφ h0 hinv (hc a (Finset.mem_cons_self a t)) hv u
    have hnb : ∀ᶠ z in 𝓝 (u.foldr (fun q y => φ q.1 q.2 y) p), ∏ k ∈ t, c k z ≠ 0 :=
      ((Finset.analyticAt_fun_prod t fun k hk => hc k (Finset.mem_cons_of_mem hk)
        (u.foldr (fun q y => φ q.1 q.2 y) p)
        (mem_univ _)).continuousAt).eventually_ne hu
    obtain ⟨z, hz, ⟨w', rfl⟩, hz'⟩ := mem_closure_iff_nhds.1 hq _ hnb
    exact ⟨w', by rw [Finset.prod_cons]; exact mul_ne_zero hz' hz⟩

end Goldman.CompactErgodicity.Orbit
