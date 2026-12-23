/-
Relative signs of borders of a summand, joined with a border that does not see the summand.
-/
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.BlockBorder
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAlgebra

/-!
# Relative signs in a summand

A linear map `E` restricts to `D` on a summand, and the border `c` vanishes there.  Two framings
of `D`, both joined with `c`, then have the relative sign that they have for `D`; if `c` comes
last, up to moving the places that are added to bring them to one level past `c`.

## Main results

* `FarFloer.Signs.relSign_carryBorder_append`: the border `c` comes last.
* `FarFloer.Signs.relSign_append_carryBorder`: it comes first.
-/

open Set SingularInstanton FloerAnalysis.Orientation

noncomputable section

namespace FarFloer.Signs

variable {U T V W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

section

variable (j : T →ₗ[ℝ] W) (r : V → U) (b : Border U T)

omit [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] in
/-- The vectors of a carried border at a larger level. -/
theorem padψ_carryBorder (μ : ℕ) : (carryBorder j r b).padψ μ = fun k => j (b.padψ μ k) := by
  funext k
  show (if h : (k : ℕ) < b.m then j (b.ψ ⟨k, h⟩) else 0) =
    j (if h : (k : ℕ) < b.m then b.ψ ⟨k, h⟩ else 0)
  split_ifs
  exacts [rfl, (map_zero j).symm]

end

variable {D : U → T} {E : V → W} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {V0 : Submodule ℝ V}
  {W0 : Submodule ℝ W} {Q0 : Set (U → ℝ)} {R0 : Set (V → ℝ)} {i : U → V} {r : V → U}
  {j : T →ₗ[ℝ] W} {c : Border V W} {μ ν : ℕ} {ψ ψ' : Fin μ → T} {Q Q' : U → Fin ν → ℝ}
  {M M' : Matrix (Fin ν) (Fin μ) ℝ}

/-- The solution for a right-hand side of the summand is the one there. -/
theorem solve_carryBorder_append (hi : ∀ u ∈ U0, i u ∈ V0) (hE : ∀ u ∈ U0, E (i u) = j (D u))
    (hr : ∀ u ∈ U0, r (i u) = u) (hc : ∀ u ∈ U0, c.Q (i u) = 0)
    (hg : Border.IsFraming (⟨μ, ν, ψ, Q, M⟩ : Border U T) D U0 T0 Q0)
    (hG : Border.IsFraming ((carryBorder j r (⟨μ, ν, ψ, Q, M⟩ : Border U T)).append c) E V0 W0 R0)
    (hj : ∀ w ∈ T0, j w ∈ W0) {w : T} (hw : w ∈ T0) (y : Fin ν → ℝ) :
    let g : Border V W := (carryBorder j r (⟨μ, ν, ψ, Q, M⟩ : Border U T)).append c
    Border.solve E (V0 : Set V) g.ψ g.Q g.M (j w, Fin.append y 0) =
      (i (Border.solve D (U0 : Set U) ψ Q M (w, y)).1,
        Fin.append (Border.solve D (U0 : Set U) ψ Q M (w, y)).2 0) := by
  intro g
  have hs := Border.solve_spec (hg.2.2.2.2 w hw y).exists
  set x := Border.solve D (U0 : Set U) ψ Q M (w, y)
  have hx : x.1 ∈ U0 := hs.1
  refine Border.solve_eq (hG.2.2.2.2 _ (hj w hw) _) ⟨hi _ hx, ?_⟩
  have h1 : D x.1 + ∑ k, x.2 k • ψ k = w := congrArg Prod.fst hs.2
  have h2 : Q x.1 + M.mulVec x.2 = y := congrArg Prod.snd hs.2
  have h3 := hc _ hx
  obtain ⟨m', n', φ, R, N⟩ := c
  change R (i x.1) = 0 at h3
  refine Prod.ext ?_ ?_
  · show E (i x.1) + ∑ k : Fin (μ + m'), (Fin.append x.2 0 : Fin (μ + m') → ℝ) k •
      (Fin.append (fun k => j (ψ k)) φ : Fin (μ + m') → W) k = j w
    rw [Fin.sum_univ_add, hE _ hx, ← h1]
    simp
  · show (Fin.append (Q (r (i x.1))) (R (i x.1)) : Fin (ν + n') → ℝ) +
      (Matrix.of fun a b => Fin.addCases (fun a₁ => Fin.addCases (M a₁) 0 b)
        (fun a₂ => Fin.addCases 0 (N a₂) b) a).mulVec (Fin.append x.2 0 : Fin (μ + m') → ℝ) =
      (Fin.append y 0 : Fin (ν + n') → ℝ)
    rw [hr _ hx, h3, ← h2]
    funext k
    induction k using Fin.addCases <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add]

/-- The minor of the summand is the comparison matrix there. -/
theorem appendMinor_carryBorder (hi : ∀ u ∈ U0, i u ∈ V0) (hE : ∀ u ∈ U0, E (i u) = j (D u))
    (hr : ∀ u ∈ U0, r (i u) = u) (hc : ∀ u ∈ U0, c.Q (i u) = 0) (hj : ∀ w ∈ T0, j w ∈ W0)
    (hψ : ∀ k, ψ k ∈ T0)
    (hg : Border.IsFraming (⟨μ, ν, ψ', Q', M'⟩ : Border U T) D U0 T0 Q0)
    (hG : Border.IsFraming ((carryBorder j r (⟨μ, ν, ψ', Q', M'⟩ : Border U T)).append c) E V0 W0
      R0) :
    appendMinor E (V0 : Set V) (fun k => j (ψ k)) (fun k => j (ψ' k)) (fun v => Q (r v))
        (fun v => Q' (r v)) M M' c =
      Border.compMatrix D (U0 : Set U) ψ ψ' Q Q' M M' := by
  have key : ∀ w ∈ T0, ∀ y : Fin ν → ℝ,
      let g : Border V W := (carryBorder j r (⟨μ, ν, ψ', Q', M'⟩ : Border U T)).append c
      let x' := Border.solve E (V0 : Set V) g.ψ g.Q g.M (j w, Fin.append y 0)
      let p : Fin μ → ℝ := fun k => x'.2 (Fin.castAdd c.m k)
      let x := Border.solve D (U0 : Set U) ψ' Q' M' (w, y)
      Sum.elim p (Q (r x'.1) - Q' (r x'.1) + (M - M').mulVec p) =
        Sum.elim x.2 (Q x.1 - Q' x.1 + (M - M').mulVec x.2) := fun w hw y => by
    intro g x' p x
    have hx : x.1 ∈ U0 := (Border.solve_spec (hg.2.2.2.2 w hw y).exists).1
    have h : x' = (i x.1, Fin.append x.2 0) :=
      solve_carryBorder_append hi hE hr hc hg hG hj hw y
    have hp : p = x.2 := funext fun k => by
      show x'.2 _ = _
      rw [h]
      exact Fin.append_left x.2 0 k
    rw [hp, show r x'.1 = x.1 by rw [h]; exact hr _ hx]
  ext l k
  refine congrArg (fun z : ℝ => (1 : Matrix (Fin μ ⊕ Fin ν) (Fin μ ⊕ Fin ν) ℝ) l k + z) ?_
  rcases k with a | a
  · have h := congrFun (key (ψ a - ψ' a) (T0.sub_mem (hψ a) (hg.1 a)) 0) l
    rw [map_sub, show (Fin.append 0 0 : Fin (ν + c.n) → ℝ) = 0 from funext fun k => by
      induction k using Fin.addCases <;> simp] at h
    exact h
  · have h := congrFun (key 0 T0.zero_mem (Pi.single a 1)) l
    rw [map_zero] at h
    exact h

/-- A framing stays one when more forms are admitted. -/
theorem isFraming_univ {b : Border U T} (hb : b.IsFraming D U0 T0 Q0) :
    b.IsFraming D U0 T0 univ :=
  ⟨hb.1, fun _ => mem_univ _, hb.2.2⟩

/-- The relative sign of two framings does not depend on the admitted forms. -/
theorem relSign_univ (hD : IsLinearMap ℝ fun u : U0 => D u) {f g : Border U T}
    (hf : f.IsFraming D U0 T0 Q0) (hg : g.IsFraming D U0 T0 Q0) :
    relSign D (U0 : Set U) T0 univ f g = relSign D (U0 : Set U) T0 Q0 f g := by
  have h := hf.index_eq hD hg
  rw [relSign, relSign, if_pos ⟨isFraming_univ hf, isFraming_univ hg, h⟩, if_pos ⟨hf, hg, h⟩]

variable {f g : Border U T}

/-- Both minors of the summand are the comparison matrix there. -/
theorem appendMinor_pad (hi : ∀ u ∈ U0, i u ∈ V0) (hE : ∀ u ∈ U0, E (i u) = j (D u))
    (hr : ∀ u ∈ U0, r (i u) = u) (hc : ∀ u ∈ U0, c.Q (i u) = 0) (hj : ∀ w ∈ T0, j w ∈ W0)
    (hf : f.IsFraming D U0 T0 univ) (hg : g.IsFraming D U0 T0 univ)
    (hG : ((carryBorder j r g).append c).IsFraming E V0 W0 univ) (h : f.n + g.m = g.n + f.m) :
    appendMinor E (V0 : Set V) ((carryBorder j r f).padψ (f.m + g.m))
        ((carryBorder j r g).padψ (f.m + g.m)) ((carryBorder j r f).padQ (f.n + g.m))
        ((carryBorder j r g).padQ (f.n + g.m)) ((carryBorder j r f).padM (f.m + g.m) (f.n + g.m))
        ((carryBorder j r g).padM (f.m + g.m) (f.n + g.m)) c =
      Border.compMatrix D (U0 : Set U) (f.padψ (f.m + g.m)) (g.padψ (f.m + g.m))
        (f.padQ (f.n + g.m)) (g.padQ (f.n + g.m)) (f.padM (f.m + g.m) (f.n + g.m))
        (g.padM (f.m + g.m) (f.n + g.m)) := by
  have hm : f.m + g.m = g.m + f.m := add_comm _ _
  have hsf := isFraming_stabilise (mem_univ _) hf g.m
  have hsg := isFraming_stabilise (mem_univ _) hg f.m
  have hsG := isFraming_stabilise_append (mem_univ _) hG f.m
  rw [stabilise_eq_pad' f rfl rfl] at hsf
  rw [stabilise_eq_pad' g hm h] at hsg
  rw [stabilise_eq_pad' (carryBorder j r g) hm h] at hsG
  have e : ∀ b : Border U T, (carryBorder j r b).padQ (f.n + g.m) =
      (fun v => b.padQ (f.n + g.m) (r v)) ∧
        (carryBorder j r b).padM (f.m + g.m) (f.n + g.m) = b.padM (f.m + g.m) (f.n + g.m) :=
    fun b => ⟨rfl, rfl⟩
  rw [padψ_carryBorder, (e g).1, (e g).2] at hsG
  rw [padψ_carryBorder, padψ_carryBorder, (e f).1, (e f).2, (e g).1, (e g).2]
  exact appendMinor_carryBorder (ψ := f.padψ (f.m + g.m)) (ψ' := g.padψ (f.m + g.m))
    (Q := f.padQ (f.n + g.m)) (Q' := g.padQ (f.n + g.m)) (M := f.padM (f.m + g.m) (f.n + g.m))
    (M' := g.padM (f.m + g.m) (f.n + g.m)) hi hE hr hc hj hsf.1 hsg hsG

/-- **Relative signs in a summand**, with a border behind that vanishes there. -/
theorem relSign_carryBorder_append (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hE' : IsLinearMap ℝ fun v : V0 => E v) (hi : ∀ u ∈ U0, i u ∈ V0)
    (hE : ∀ u ∈ U0, E (i u) = j (D u)) (hr : ∀ u ∈ U0, r (i u) = u)
    (hc : ∀ u ∈ U0, c.Q (i u) = 0) (hj : ∀ w ∈ T0, j w ∈ W0) (hf : f.IsFraming D U0 T0 Q0)
    (hg : g.IsFraming D U0 T0 Q0) (hF : ((carryBorder j r f).append c).IsFraming E V0 W0 R0)
    (hG : ((carryBorder j r g).append c).IsFraming E V0 W0 R0) :
    relSign E (V0 : Set V) W0 R0 ((carryBorder j r f).append c) ((carryBorder j r g).append c) =
      (-1) ^ ((f.m + g.m) * (c.m + c.n)) * relSign D (U0 : Set U) T0 Q0 f g := by
  have h := hf.index_eq hD hg
  have hm : f.m + g.m = g.m + f.m := add_comm _ _
  rw [← relSign_univ hE' hF hG, relSign_append_eq_minor hE' (mem_univ _) (isFraming_univ hF)
    (isFraming_univ hG) (μ := f.m + g.m) (ν := f.n + g.m) (a := g.m) (b := f.m) rfl rfl hm h,
    appendMinor_pad hi hE hr hc hj (isFraming_univ hf) (isFraming_univ hg) (isFraming_univ hG) h,
    ← relSign_eq hD hf hg (μ := f.m + g.m) (ν := f.n + g.m) rfl rfl hm h, ← hm]

/-- **Relative signs in a summand**, with a border in front that vanishes there. -/
theorem relSign_append_carryBorder (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hE' : IsLinearMap ℝ fun v : V0 => E v) (hi : ∀ u ∈ U0, i u ∈ V0)
    (hE : ∀ u ∈ U0, E (i u) = j (D u)) (hr : ∀ u ∈ U0, r (i u) = u)
    (hc : ∀ u ∈ U0, c.Q (i u) = 0) (hj : ∀ w ∈ T0, j w ∈ W0) (hf : f.IsFraming D U0 T0 Q0)
    (hg : g.IsFraming D U0 T0 Q0) (hF : (c.append (carryBorder j r f)).IsFraming E V0 W0 R0)
    (hG : (c.append (carryBorder j r g)).IsFraming E V0 W0 R0) :
    relSign E (V0 : Set V) W0 R0 (c.append (carryBorder j r f)) (c.append (carryBorder j r g)) =
      relSign D (U0 : Set U) T0 Q0 f g := by
  have h := hf.index_eq hD hg
  have hm : f.m + g.m = g.m + f.m := add_comm _ _
  rw [← relSign_univ hE' hF hG, relSign_append_left_eq_minor hE' (mem_univ _) (isFraming_univ hF)
    (isFraming_univ hG) (μ := f.m + g.m) (ν := f.n + g.m) (a := g.m) (b := f.m) rfl rfl hm h,
    appendMinor_pad hi hE hr hc hj (isFraming_univ hf) (isFraming_univ hg)
      (relSign_append_comm hE' (isFraming_univ hG)).1 h,
    ← relSign_eq hD hf hg (μ := f.m + g.m) (ν := f.n + g.m) rfl rfl hm h]

end FarFloer.Signs

end
