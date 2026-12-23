import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.Lemmas.AdditionalLemmas.FramedCurves.Tuple

/-!
# Strands

A framed curve that does not turn back over the whole box is a trivial bordism: moving the second
interval to the first one joins it by a path to a degenerate edge.
-/

open CategoryTheory Opposite Simplicial Bundle HigherBord HigherCat

noncomputable section

namespace AdditionalLemmas.FramedCurves

variable {r : ℕ} {I : IntSimplex 1 0} {h : ℝ × (Fin (0 + 1) → ℝ) → ℝ} {U : Set ℝ}

/-- The two intervals `I`, while the second one moves to the first one. -/
def closing (I : IntSimplex 1 0) : IntSimplex 1 1 :=
  IntSimplex.conv ![0, 1] (I.spatial fun _ => 0)
    ((I.reindex (OrderHom.const _ 0)).spatial fun _ => 0)

theorem closing_spatial_zero (I : IntSimplex 1 0) :
    (closing I).spatial (fun _ : Fin 1 => 0) = I := by
  rw [closing, IntSimplex.conv_spatial, IntSimplex.conv_eq_left (c := ![0, 1] ∘ fun _ => 0)
    (fun _ => rfl), ← IntSimplex.spatial_comp]
  exact (congrArg (I.spatial ·) (funext fun i => (Fin.fin_one_eq_zero i).symm)).trans I.spatial_id

theorem closing_spatial_one (I : IntSimplex 1 0) :
    (closing I).spatial (fun _ : Fin 1 => 1) = I.reindex (OrderHom.const _ 0) := by
  rw [closing, IntSimplex.conv_spatial, IntSimplex.conv_eq_right (c := ![0, 1] ∘ fun _ => 1)
    (fun _ => rfl), ← IntSimplex.spatial_comp]
  exact (congrArg ((I.reindex _).spatial ·) (funext fun i => (Fin.fin_one_eq_zero i).symm)).trans
    (IntSimplex.spatial_id _)

theorem le_closing_a (I : IntSimplex 1 0) (j : Fin 2) (s : ExtSimplex 1) :
    I.a 0 (ExtSimplex.map (fun _ => 0) s) ≤ (closing I).a j s := by
  have h0 := Real.smoothTransition.nonneg (ExtSimplex.affine ![0, 1] s)
  have h1 := Real.smoothTransition.le_one (ExtSimplex.affine ![0, 1] s)
  have h2 := I.a_mono 0 j (Fin.zero_le _) (ExtSimplex.map (fun _ => 0) s)
  show _ ≤ (1 - Real.smoothTransition (ExtSimplex.affine ![0, 1] s)) * I.a j _ +
    Real.smoothTransition (ExtSimplex.affine ![0, 1] s) * I.a 0 _
  nlinarith

theorem closing_b_le (I : IntSimplex 1 0) (j : Fin 2) (s : ExtSimplex 1) :
    (closing I).b j s ≤ I.b 1 (ExtSimplex.map (fun _ => 0) s) := by
  have h0 := Real.smoothTransition.nonneg (ExtSimplex.affine ![0, 1] s)
  have h1 := Real.smoothTransition.le_one (ExtSimplex.affine ![0, 1] s)
  have h2 := I.b_mono j 1 (Fin.le_last _) (ExtSimplex.map (fun _ => 0) s)
  have h3 := I.b_mono 0 1 (Fin.le_last _) (ExtSimplex.map (fun _ => 0) s)
  show (1 - Real.smoothTransition (ExtSimplex.affine ![0, 1] s)) * I.b j _ +
    Real.smoothTransition (ExtSimplex.affine ![0, 1] s) * I.b 0 _ ≤ _
  nlinarith

/-- While the intervals of a curve that does not turn back move together, it is cut
transversally. -/
theorem IsCut.closing (hc : IsCut I h U) (hm : ∀ x ∈ U, ∀ s : ExtSimplex 0, I.a 0 s ≤ h (x, s.1) →
      h (x, s.1) ≤ I.b 1 s → deriv (fun y => h (y, s.1)) x ≠ 0) :
    IsCut (closing I) (fun p => h (p.1, ExtSimplex.pushforward (fun _ => 0) p.2)) U := by
  have h0 := hc.spatial (fun _ : Fin (1 + 1) => 0)
  have hb : ∀ q ∈ boxFamily (fun _ : Fin 1 => FramedCurves.closing I),
      q ∈ boxFamily (fun _ : Fin 1 => I.spatial fun _ : Fin (1 + 1) => 0) := fun q hq i =>
    ⟨(le_closing_a I 0 q.2).trans_lt (hq i).1, (hq i).2.trans_le (closing_b_le I 1 q.2)⟩
  exact {
    contDiff := h0.contDiff
    isOpen := h0.isOpen
    bounded := h0.bounded.imp fun _ hR x hx s hs => hR x hx s (hb _ hs)
    mem_of_mem_closure := fun x hx s hs => h0.mem_of_mem_closure x hx s (hb _ hs)
    deriv_ne_zero := fun j x hx s h1 h2 => hm x hx (ExtSimplex.map (fun _ => 0) s)
      ((le_closing_a I j s).trans h1) (h2.trans (closing_b_le I j s)) }

/-- **Strands are trivial.**  A curve that does not turn back over the box is joined by a path to
a degenerate edge. -/
theorem IsCut.component_eq_degenerate (hc : IsCut I h U) (hm : ∀ x ∈ U, ∀ s : ExtSimplex 0,
      I.a 0 s ≤ h (x, s.1) → h (x, s.1) ≤ I.b 1 s → deriv (fun y => h (y, s.1)) x ≠ 0)
    {ι : Type*} [Finite ι] {p : ι → Fin r → ℝ} {f : ι → ℝ} (hp : Function.Injective p)
    (hf : ∀ i, f i ≠ 0) :
    component hc hp hf = component (hc.reindex (OrderHom.const (Fin (1 + 1)) 0)) hp hf := by
  have hs (i : Fin (1 + 1)) (y : ℝ) (s : ExtSimplex 0) : h (y, ExtSimplex.pushforward (fun _ => 0)
      (ExtSimplex.pushforward (fun _ : Fin (0 + 1) => i) s.1)) = h (y, s.1) :=
    congrArg (fun s : ExtSimplex 0 => h (y, s.1))
      (Subsingleton.elim (ExtSimplex.map (fun _ => 0) (ExtSimplex.map (fun _ => i) s)) s)
  have h1 := component_spatial (hc.closing hm) hp hf
  refine Eq.trans ?_ (h1.trans ?_)
  · exact component_eq (closing_spatial_zero I).symm (isPart_of_eq fun y s => (hs 0 y s).symm)
      (isPart_of_eq (hs 0))
  · exact component_eq (closing_spatial_one I) (isPart_of_eq (hs 1))
      (isPart_of_eq fun y s => (hs 1 y s).symm)

end AdditionalLemmas.FramedCurves
