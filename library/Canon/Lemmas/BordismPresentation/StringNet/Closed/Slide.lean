import Canon.Lemmas.BordismPresentation.StringNet.Closed.LoopWindows
import Canon.Lemmas.BordismPresentation.StringNet.Closed.SlideAlgebra
import Canon.Lemmas.BordismPresentation.StringNet.Closed.WindowClass

/-!
# A strand slides over the weighted loop

With a weighted small loop round a puncture a strand that passes it on the right gives a local
function the value of the one that passes it on the left: with a loop of either colour both are
the same sum of windows, over the colours of their two vertical strands and dual bases of their
two values.

## Main results

* `BordismPresentation.StringNets.IsLocalIn.sum_roundValue_eq_of_slide`: the slide.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set TensorCat TensorNetwork StateSum
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] {S : Type s} [TopologicalSpace S] [T2Space S]
  [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {U Q : Set S} {p : S} {h : ℂ → S} {M : Type*} [AddCommGroup M] [Module k M]
  {f : ColouredGraph C σ U → M}

omit [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  [IsSpherical C] [MonoidalPreadditive C] [Preadditive C] [PivotalCategoryB C] in
/-- A strand seen in the disc turned half way round. -/
theorem IsStrand.halfTurn {G : GraphData C S} {e₁ e₂ n : ℂ} {X : C}
    (H : IsStrand G h unitSquare e₁ n e₂ X) :
    IsStrand G (fun z => h ⟨1 - z.re, 1 - z.im⟩) unitSquare ⟨1 - e₁.re, 1 - e₁.im⟩
      ⟨1 - n.re, 1 - n.im⟩ ⟨1 - e₂.re, 1 - e₂.im⟩ X := by
  obtain ⟨E, -, happ, himg⟩ := exists_halfTurn
  have hinv : ∀ z, E (E z) = z := fun z => by simp [happ]
  have hE : E '' unitSquare = unitSquare := by simp [unitSquare, himg]
  have hfr : ∀ {z}, z ∈ frontier unitSquare → E z ∈ frontier unitSquare := fun {z} hz => by
    rw [← hE, (affineEquiv_frontier E unitSquare).1]
    exact mem_image_of_mem _ hz
  obtain ⟨e, φ, χ, hX, h0, h1, h2, h3, h4, h5, h6, hon⟩ := H.exists_edge
  have hh : (fun z : ℂ => h ⟨1 - z.re, 1 - z.im⟩) = h ∘ E := funext fun z => by simp [happ]
  rw [hh, ← happ, ← happ, ← happ]
  have key : ∀ (t : ℝ) (x y : ℂ), (h ∘ E) ((1 - t : ℝ) * E x + (t : ℝ) * E y) =
      h ((1 - t : ℝ) * x + (t : ℝ) * y) := fun t x y => by
    rw [Function.comp_apply, affineEquiv_combination, hinv]
  refine ⟨?_, hfr H.start_mem, hfr H.stop_mem, ⟨e, φ, χ, hX, h0, h1, h2, h3, h4, h5, h6,
    fun t ht => ⟨(hon t ht).1.trans (key _ _ _).symm, (hon t ht).2.trans (key _ _ _).symm⟩⟩,
    ?_, by rw [image_comp, hE]; exact H.disjoint_vertex⟩
  · rw [← hE, (affineEquiv_frontier E unitSquare).2]
    exact mem_image_of_mem _ H.mem_interior
  · rw [image_comp, hE]
    refine H.support_subset.trans fun x ⟨z, hz, hzx⟩ => ⟨E z, ?_, by simp [hinv, hzx]⟩
    rcases hz with hz | hz <;> [left; right] <;>
      exact (image_segment ℝ E.toAffineMap _ _) ▸ mem_image_of_mem E.toAffineMap hz

/-- **The slide over the weighted loop**: two graphs that agree outside a disc round a puncture
and run in it along one strand, on the right of the puncture in one and on the left in the other,
have one value with a weighted small loop added. -/
theorem IsLocalIn.sum_roundValue_eq_of_slide [hF : IsFusion k C] [Fintype (SimpleClass C)]
    (hf : IsLocalIn k Qᶜ f) (hC : IsUnitCentral C) (hU : IsOpen U) (hQ : Q.Finite) (hQU : Qᶜ ⊆ U)
    (hd : IsEmbeddedDisc σ univ h) (hc : h squareCentre = p) (hhQ : h '' unitSquare ∩ Q = {p})
    {G G' : ColouredGraph C σ U} (hag : G.AgreeOutside G'.toGraphData (h '' unitSquare))
    {a : C × Bool}
    (hs : IsStrand G.toGraphData h unitSquare (cond a.2 ⟨1 / 2, 0⟩ ⟨1 / 2, 1⟩) ⟨7 / 8, 1 / 2⟩
      (cond a.2 ⟨1 / 2, 1⟩ ⟨1 / 2, 0⟩) a.1)
    (hs' : IsStrand G'.toGraphData h unitSquare (cond a.2 ⟨1 / 2, 0⟩ ⟨1 / 2, 1⟩) ⟨1 / 8, 1 / 2⟩
      (cond a.2 ⟨1 / 2, 1⟩ ⟨1 / 2, 0⟩) a.1) :
    ∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out • roundValue f Q p i.out G =
      ∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out • roundValue f Q p i.out G' := by
  classical
  obtain ⟨hd', himg⟩ := exists_halfTurnDisc hd
  set h' : ℂ → S := fun z => h ⟨1 - z.re, 1 - z.im⟩ with hh'
  have hc' : h' squareCentre = h squareCentre :=
    congrArg h (by apply Complex.ext <;> norm_num [squareCentre])
  have hst : IsStrand G'.toGraphData h' unitSquare
      (cond (opposite a).2 ⟨1 / 2, 0⟩ ⟨1 / 2, 1⟩) ⟨7 / 8, 1 / 2⟩
      (cond (opposite a).2 ⟨1 / 2, 1⟩ ⟨1 / 2, 0⟩) (opposite a).1 := by
    obtain ⟨X, _ | _⟩ := a <;>
    · have := hs'.halfTurn
      norm_num at this
      simpa [opposite, hh'] using this
  choose x y hxy using fun (j r : SimpleClass C) =>
    exists_isDualPair_scalarTraceForm k hF (lineObj [a, (j.out, true)]) (lineObj [(r.out, true)])
  choose x' y' hxy' using fun (j r : SimpleClass C) =>
    exists_isDualPair_scalarTraceForm k hF (lineObj [opposite a, (j.out, true)])
      (lineObj [(r.out, true)])
  choose Γ hΓ hval using fun j : SimpleClass C => hf.exists_loop_windows hC hU hQ hQU hd hc hhQ G
    hs j.out (x j) (y j) fun r => _root_.StringNet.isDualPair_tracePairing_symm k (hxy j r)
  choose Γ' hΓ' hval' using fun j : SimpleClass C => hf.exists_loop_windows hC hU hQ hQU hd'
    (hc'.trans hc) (by rw [himg, hhQ]) G' hst j.out (x' j) (y' j) fun r =>
      _root_.StringNet.isDualPair_tracePairing_symm k (hxy' j r)
  choose F hF' using fun i r : SimpleClass C =>
    hf.exists_windowForm hQU hd (hhQ.subset.trans (by rw [hc])) G a (opposite a) i.out r.out
  have hleft : ∀ j r t, f (Γ j r t) = F j r (linePairing.unbend (y j r t))
      (linePairing.unbend (x j r t) ≫ castLine (by simp [revFlip, opposite])) := fun j r t =>
    hF' j r _ _ _ (hΓ j r t).1 (hΓ j r t).2
  have hright : ∀ j r t, f (Γ' j r t) = F r j
      (linePairing.unbend (x' j r t) ≫ castLine (by simp [revFlip, opposite]))
      (linePairing.unbend (y' j r t)) := by
    intro j r t
    refine hF' r j _ _ _ (AgreeOutside.trans hag (himg ▸ (hΓ' j r t).1)) ?_
    have := (hΓ' j r t).2.halfTurn
    rw [show (fun z : ℂ => h' ⟨1 - z.re, 1 - z.im⟩) = h from funext fun z => by simp [hh']] at this
    obtain ⟨X, _ | _⟩ := a <;> exact this
  simp only [hval, hval', hleft, hright, Finset.smul_sum, smul_smul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.smul_sum, ← Finset.smul_sum, mul_comm (PivotalCategoryB.scalarDim k r.out)]
  exact congrArg _ (sum_resolution_eq k hF a i.out r.out (F i r) (x i r) (y i r)
    (_root_.StringNet.isDualPair_tracePairing_symm k (hxy i r)) (x' r i) (y' r i)
    (_root_.StringNet.isDualPair_tracePairing_symm k (hxy' r i)))

end BordismPresentation.StringNets
