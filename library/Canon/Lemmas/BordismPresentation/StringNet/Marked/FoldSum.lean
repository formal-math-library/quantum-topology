import Canon.Lemmas.BordismPresentation.StringNet.Closed.LoopWindows
import Canon.Lemmas.BordismPresentation.StringNet.Marked.FoldGlue

/-!
# Two crossings with the edge from a marked point, resolved

Local functions resolve two strands that cross the edge from a marked point one above the other into
crossings of one strand with vertices on both sides.

## Main result

* `BordismPresentation.StringNets.IsLocalIn.eq_sum_joinedCrossing`: the resolution.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set TensorCat TensorNetwork StateSum
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U Q : Set S} {M : Type*}
  [AddCommGroup M] [Module k M] {f : ColouredGraph C σ U → M} {κ : ℂ → S} {β : ℝ}

/-- **Two crossings resolved** by local functions. -/
theorem IsLocalIn.eq_sum_joinedCrossing [IsFusion k C] [Fintype (SimpleClass C)]
    (hf : IsLocalIn k Q f) {E : ℂ ≃ᵃ[ℝ] ℂ} (hE : 0 < LinearMap.det (E.linear : ℂ →ₗ[ℝ] ℂ))
    (hd : IsEmbeddedDisc σ Q (κ ∘ E)) {G : ColouredGraph C σ U} {y : Center C} {a : C × Bool}
    {r : C}
    (hv : HasValue G.toGraphData κ (E '' unitSquare) (foldLegs β y.1 (r, false) a)
      (doubleCrossing y (r, false) a))
    {ι : SimpleClass C → Type*} [∀ i, Fintype (ι i)]
    (x : ∀ i, ι i → (lineObj [a, (i.out, true)] ⟶ lineObj [(r, true)]))
    (x' : ∀ i, ι i → (lineObj [(r, true)] ⟶ lineObj [a, (i.out, true)]))
    (hx : ∀ i, IsDualPair (tracePairing (scalarTraceForm k) (lineObj [(r, true)])
      (lineObj [a, (i.out, true)])) (x' i) (x i)) {Γ : ∀ i, ι i → ColouredGraph C σ U}
    (hΓ : ∀ i t, G.AgreeOutside (Γ i t).toGraphData (κ '' (E '' unitSquare)))
    (hΓv : ∀ i t, HasValue (Γ i t).toGraphData κ (E '' unitSquare) (foldLegs β y.1 (r, false) a)
      (joinedCrossing y i.out (a := (r, false)) (b := a) (c := opposite a) (d := (r, true))
        (linePairing.unbend (x' i t))
        (linePairing.unbend (x i t) ≫ castLine (by simp [revFlip, opposite])))) :
    f G = ∑ i, PivotalCategoryB.scalarDim k i.out • ∑ t, f (Γ i t) := by
  let e := (Fintype.equivFin (Option (Σ i, ι i))).symm
  let b : Option (Σ i, ι i) → k := fun o =>
    o.elim (-1) fun q => PivotalCategoryB.scalarDim k q.1.out
  let N : Option (Σ i, ι i) → ColouredGraph C σ U := fun o => o.elim G fun q => Γ q.1 q.2
  let c : Option (Σ i, ι i) → (𝟙_ C ⟶ legsObj (foldLegs β y.1 (r, false) a)) := fun o =>
    o.elim (doubleCrossing y (r, false) a) fun q =>
      joinedCrossing y q.1.out (a := (r, false)) (b := a) (c := opposite a) (d := (r, true))
        (linePairing.unbend (x' q.1 q.2))
        (linePairing.unbend (x q.1 q.2) ≫ castLine (by simp [revFlip, opposite]))
  have hN : ∀ o, G.AgreeOutside (N o).toGraphData ((κ ∘ E) '' unitSquare) := by
    rw [image_comp]
    rintro (- | ⟨i, t⟩)
    exacts [agreeOutside_self G _, hΓ i t]
  have h0 : ∑ o, b o • c o = 0 := by
    rw [Fintype.sum_option, Fintype.sum_sigma]
    simp only [b, c, Option.elim, ← Finset.smul_sum]
    rw [neg_one_smul, neg_add_eq_zero]
    exact (sum_crossing_eq k y a r x x' hx).symm
  have key := hf.sum_smul_eq_zero hd (fun i => b (e i)) (fun i => N (e i))
    (L := (foldLegs β y.1 (r, false) a).map (moveLeg E.symm))
    (fun i => c (e i) ≫ castLine (map_colour_moveLeg E.symm _).symm)
    (fun i => (hasValue_comp_affine_iff E hE).2 (by
      rcases e i with - | ⟨i, t⟩
      exacts [hv, hΓv i t]))
    (fun i l => AgreeOutside.trans ⟨(hN _).2, (hN _).1⟩ (hN _)) (by
      simp only [← Linear.smul_comp, ← Preadditive.sum_comp]
      rw [e.sum_comp fun o => b o • c o, h0, Limits.zero_comp])
  rw [e.sum_comp fun o => b o • f (N o), Fintype.sum_option, Fintype.sum_sigma] at key
  simp only [b, N, Option.elim, neg_one_smul, ← Finset.smul_sum] at key
  exact neg_add_eq_zero.1 key

end BordismPresentation.StringNets
