import Canon.Lemmas.FurtherTheory.Ptolemy.TruncatedManifold
import Canon.Topology.Triangulation.OrderedGluing

/-!
# The space of an ordered gluing and its truncated tetrahedra

Let a 3-manifold with boundary be glued from the tetrahedra of an ordered gluing, cut off at all
their corners, by the same maps. Then the space of the ordered gluing is this manifold with each
component of its boundary collapsed to a point, and the collapsed components are the vertices.
-/

open Set

namespace Checks.OrderedGluingSpace

/-- The gluing `g` has the pairing of the ordered gluing `K` and its maps, which keep the order of
the vertices. -/
def HasPairing (K : OrderedGluing) {ι : Type} (g : TetrahedralGluing ι)
    (e : Fin K.numTet ≃ ι) : Prop :=
  ∀ (t : Fin K.numTet) (i : Fin 4),
    g.partner (e t, i) = (e (K.partner (t, i)).1, (K.partner (t, i)).2) ∧
      ∀ k : Fin 3, g.vertexMap (e t, i) (i.succAbove k) = (K.partner (t, i)).2.succAbove k

variable {K : OrderedGluing} {ι : Type} {g : TetrahedralGluing ι} {e : Fin K.numTet ≃ ι}

/-- The two gluings identify the same points. -/
theorem glueStep_iff (h : HasPairing K g e) (a b : Fin K.numTet × stdSimplex ℝ (Fin 4)) :
    K.GlueStep a b ↔ g.Glued ⟨e a.1, a.2⟩ ⟨e b.1, b.2⟩ := by
  constructor
  · rintro ⟨i, hi, hb, hk⟩
    refine ⟨i, hi, by rw [(h a.1 i).1, ← hb], fun c => ?_⟩
    rcases eq_or_ne c i with rfl | hc
    · have ha' := a.2.2.2
      have hb' := b.2.2.2
      rw [Fin.sum_univ_succAbove _ c] at ha'
      rw [Fin.sum_univ_succAbove _ (K.partner (a.1, c)).2] at hb'
      simp only [hk] at hb'
      rw [show g.vertexMap (e a.1, c) c = (K.partner (a.1, c)).2 by
        rw [g.vertexMap_self (e a.1, c), (h a.1 c).1]]
      show b.2.1 _ = a.2.1 c
      linarith
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hc
      rw [(h a.1 i).2]
      exact hk k
  · rintro ⟨i, hi, hb, hc⟩
    rw [(h a.1 i).1] at hb
    exact ⟨i, hi, (e.injective hb).symm, fun k => ((h a.1 i).2 k) ▸ hc _⟩

/-- The space of the ordered gluing is the space of the gluing with the same pairing. -/
def spaceHomeomorph (h : HasPairing K g e) : K.Space ≃ₜ g.space where
  toFun := Quot.lift (fun a => Quot.mk _ ⟨e a.1, a.2⟩) fun a b hab =>
    Quot.sound ((glueStep_iff h a b).1 hab)
  invFun := Quot.lift (fun x => Quot.mk _ (e.symm x.1, x.2)) fun x y hxy =>
    Quot.sound ((glueStep_iff h _ _).2 (by simpa using hxy))
  left_inv := by
    rintro ⟨a⟩
    exact congrArg (Quot.mk _) (Prod.ext (e.symm_apply_apply a.1) rfl)
  right_inv := by rintro ⟨x⟩; simp
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp
    (continuous_prod_of_discrete_left.2 fun t =>
      continuous_sigmaMk (σ := fun _ : ι => stdSimplex ℝ (Fin 4)) (i := e t)))
  continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp
    (continuous_sigma fun t => (continuous_const (y := e.symm t)).prodMk continuous_id))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- Let `M` be glued from the tetrahedra of an ordered gluing `K`, cut off at all corners, with the
truncation triangles as boundary. The space of `K` is `M` with each component of the boundary
collapsed to a point, and its vertices are the points so obtained. -/
theorem exists_homeomorph_boundaryCollapse (T : PartiallyIdealTriangulation M)
    (hT : ∀ a k, T.gluing.truncated a k) (e : Fin K.numTet ≃ T.gluing.ι)
    (h : HasPairing K T.gluing.toTetrahedralGluing e) :
    ∃ f : K.Space ≃ₜ BoundaryCollapse M,
      f '' range (fun a : Fin K.numTet × Fin 4 => K.toSpace a.1 (stdSimplex.vertex a.2)) =
        BoundaryCollapse.conePoints M := by
  obtain ⟨f, hf, -⟩ := FurtherTheory.exists_isotopy_complementMap T hT
  refine ⟨(spaceHomeomorph h).trans f, ?_⟩
  rw [← hf, ← range_comp, TetrahedralGluing.idealVertices, ← range_comp]
  exact (e.prodCongr (Equiv.refl (Fin 4))).surjective.range_comp
    (f ∘ fun p => T.gluing.toTetrahedralGluing.vertex p.1 p.2)

end Checks.OrderedGluingSpace
