import Canon.Lemmas.DerivedGeometry.DG.UnaryPart

/-!
# Quasi-isomorphisms at a position with one input cancel

A map of tuples is a quasi-isomorphism at a position with one input when its semilinear map there
is one, and so when a composite with a quasi-isomorphism is one.

## Main results

* `DerivedGeometry.ModuleTuple.isQuasiIsoAt_of_comp`: the cancellation.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry.Koszul

noncomputable section

namespace DerivedGeometry.ModuleTuple

variable {k : Type u} [CommRing k] {X Y Z : ModuleTuple.{u} k} {s : X ⟶ Y} {q : Y ⟶ Z}
  {a : Fin X.index.card} {j : Fin Y.index.card} {l : Fin Z.index.card}

/-- **Cancellation of quasi-isomorphisms at a position.** If the composite and the second map are
quasi-isomorphisms there, so is the first. -/
theorem isQuasiIsoAt_of_comp (hs : fibre s.indexHom j = {a}) (hq : fibre q.indexHom l = {j})
    (hl : fibre (s ≫ q).indexHom l = {a}) (hc : ((s ≫ q).maps l).IsQuasiIsoAt a)
    (hq' : (q.maps l).IsQuasiIsoAt j) : (s.maps j).IsQuasiIsoAt a := by
  let g := unaryPart s (φ := s.algHom) rfl hs
  let qg := unaryPart q (φ := q.algHom) rfl hq
  let cg := unaryPart (s ≫ q) (φ := (s ≫ q).algHom) rfl hl
  have hc₀ : DGModule.quasiIsomorphisms X.alg.obj cg := quasiIsomorphisms_unaryPart _ rfl hl hc
  have hq₀ : DGModule.quasiIsomorphisms Y.alg.obj qg := quasiIsomorphisms_unaryPart _ rfl hq hq'
  have e : ∀ v, cg.toLinearMap v = qg.toLinearMap (g.toLinearMap v) := fun v =>
    unaryPart_comp s rfl hs q rfl hq rfl hl v
  intro n
  refine ⟨fun y hy => ?_, fun x hx hb => ?_⟩
  · obtain ⟨x, hx, hxy⟩ := (hc₀ n).1 (qg.toLinearMap y) (DGModule.map_mem_cycles qg hy)
    refine ⟨x, hx, ?_⟩
    rw [← unaryPart_homog s (φ := s.algHom) rfl hs x hx.1]
    refine (hq₀ n).2 _ (sub_mem (DGModule.map_mem_cycles g hx) hy) ?_
    rw [e] at hxy
    erw [map_sub]
    exact hxy
  · rw [← unaryPart_homog s (φ := s.algHom) rfl hs x hx.1] at hb
    exact (hc₀ n).2 x hx (e x ▸ DGModule.map_mem_boundaries qg hb)

end DerivedGeometry.ModuleTuple

end
