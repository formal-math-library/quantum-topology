/-
Triangulations of cylinders.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.Product
import Canon.Lemmas.DefectTQFT.SmoothBord.Triangulation

/-!
# Triangulations of cylinders

The cylinder on a complex triangulates the cylinder on every labelled stratified manifold that the
complex triangulates, also when its outgoing end is renumbered.

## Main results

* `DefectTQFT.Prebordism.exists_isTriangulation_cylinder`
* `DefectTQFT.Prebordism.exists_isTriangulation_renumber`
-/

open OrientedStratified

universe u v

namespace DefectTQFT.Prebordism

open StratifiedComplex

variable {n m : ℕ} {D : DefectData.{v} n} {M N : DefectObj D}
  {X Y : LabelledClosed.{u} (Σ i, D.Label i) m} {a : M.complex.Space ≃ₜ X.carrier}

/-- The cylinder on a triangulated manifold is triangulated by the cylinder on its complex. -/
theorem exists_isTriangulation_cylinder
    (ha : IsLabelledTriangulation M.complex X.strat X.label a) :
    ∃ h, (cylinder M).IsTriangulation (.cylinder X) a a h := by
  obtain ⟨φ, hφ, h0, h1⟩ := (isProduct_prism one_pos).exists_isLabelledTriangulation ha
  refine ⟨φ, hφ, fun x => ?_, fun x => ?_⟩
  · exact (congrArg (fun y => (φ.symm y).1) (Cylinder.collarMap_zero X.toMfd false (a x))).trans
      (h0 x)
  · exact (congrArg (fun y => (φ.symm y).1) (Cylinder.collarMap_zero X.toMfd true (a x))).trans
      (h1 x)

/-- So is the cylinder of an isomorphism that renumbers the vertices. -/
theorem exists_isTriangulation_renumber
    (ha : IsLabelledTriangulation M.complex X.strat X.label a) {b : N.complex.Space ≃ₜ Y.carrier}
    {f : ℕ → ℕ} (hf : Set.InjOn f M.complex.vertices) (hN : N.complex = M.complex.map f)
    {e : X.carrier ≃ₜ Y.carrier} (he : LabelledClosed.IsIso X Y e)
    (hb : ∀ x, (b.symm (e (a x))).1 = markPoint f M.complex.vertexFinset x.1) :
    ∃ h, (renumber M N f).IsTriangulation (.ofHomeo e he) a b h := by
  obtain ⟨φ, hφ, h0, h1⟩ := (isProduct_prism one_pos).exists_isLabelledTriangulation ha
  refine ⟨φ, hφ, fun x => ?_, fun y => ?_⟩
  · exact (congrArg (fun y => (φ.symm y).1) (Cylinder.collarMap_zero X.toMfd false (a x))).trans
      (h0 x)
  · obtain ⟨x, rfl⟩ := (a.trans (e.trans b.symm)).surjective y
    have h2 : e.symm (b (b.symm (e (a x)))) = a x := by simp
    refine (congrArg (fun y => (φ.symm (Cylinder.collarMap X.toMfd true (y, halfLineZero))).1)
      h2).trans ((congrArg (fun y => (φ.symm y).1)
        (Cylinder.collarMap_zero X.toMfd true (a x))).trans ((h1 x).trans ?_))
    refine Eq.trans ?_ (congrArg (markPoint _ _) (hb x)).symm
    rw [markPoint_markPoint fun v hv _ => by
      rw [hN, vertexFinset_map hf]
      exact Finset.mem_image_of_mem f hv]
    exact markPoint_congr (fun v hv => by
      simp [renumber, hf.leftInvOn_invFunOn (mem_vertexFinset.1 hv)]) _

end DefectTQFT.Prebordism
