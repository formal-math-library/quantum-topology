/-
The triangulated point and the chain of the interval between its two end points.
-/
import Canon.Bordism.Ends
import Canon.Lemmas.Bordism.IntervalBordism
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.SingularCohomology.Simplex
import Canon.Lemmas.Triangulation.Point
import Canon.StateSum.ManifoldInvariant

/-!
# The triangulated point and the chain of the interval

The point `ℝ⁰` is triangulated by one vertex, and a sign of the vertex is an orientation of this
triangulation in dimension zero.  The interval `[0, 1]` is a bordism from the point to the
point; its two ends are included as the end points `0` and `1`, and the path from `0` to `1`
is a singular chain whose boundary is the end point `1` minus the end point `0`.

## Main definitions

* `TriangulationB.Orientation.ofVertexSigns`: the orientation of dimension zero given by signs
  of the vertices.
* `BordismB.pointTriangulation`, `BordismB.pointOrientation ε`: the triangulation of the point by
  one vertex, and its orientation in which the vertex has the sign `ε`.
* `BordismB.intervalChain`: the path from `0` to `1`, as a singular chain of the interval.

## Main statements

* `BordismB.singularChain_pointOrientation`: the chain of the triangulated point with sign `ε`
  is the point with coefficient `ε`.
* `BordismB.mapDomain_interval_inEnd`, `BordismB.mapDomain_interval_outEnd`,
  `BordismB.mapDomain_interval_ends`: the images in the interval of the chains of its two ends.
* `BordismB.singularChainBoundary_intervalChain`: the boundary of the path is the end point `1`
  minus the end point `0`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology

namespace TriangulationB

/-- Any choice of signs of the vertices is an orientation of dimension zero: a vertex has no
faces, so there is no condition. -/
def Orientation.ofVertexSigns {X : Type*} [TopologicalSpace X] {T : TriangulationB X}
    (ε : T.Simplex 0 → ℤˣ) : T.Orientation 0 where
  sign := ε
  boundary_eq_zero t ht := by
    refine finsum_eq_zero_of_forall_eq_zero fun s => Finset.sum_eq_zero fun i _ => if_neg ?_
    intro h
    have hne := (T.complex.isRelLowerSet_faces ht).1
    have hc : (s.1.erase (s.vertex i)).card = 0 :=
      (Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem s.1 s.2.2 i)).trans (by rw [s.2.2])
    rw [h] at hc
    exact hne.ne_empty (Finset.card_eq_zero.1 hc)

end TriangulationB

namespace BordismB

noncomputable section

/-- The triangulation of the point `ℝ⁰` by one vertex. -/
def pointTriangulation : TriangulationB point.carrier :=
  (TriangulationB.ofHomeomorph (⊤ : AbstractSimplicialComplex (Fin 1))
    (Homeomorph.homeomorphOfUnique _ _) : TriangulationB (EuclideanSpace ℝ (Fin 0)))

/-- The orientation of the triangulated point in which the vertex has the sign `ε`. -/
def pointOrientation (ε : ℤˣ) : pointTriangulation.Orientation 0 :=
  TriangulationB.Orientation.ofVertexSigns fun _ => ε

/-- The triangulated point has one simplex of dimension zero, its vertex. -/
theorem existsUnique_pointTriangulation_simplex :
    ∃! _s : pointTriangulation.Simplex 0, True := by
  refine ⟨⟨({0} : Finset (Fin 1)), (⊤ : AbstractSimplicialComplex (Fin 1)).singleton_mem 0,
    Finset.card_singleton _⟩, trivial, fun s _ => Subtype.ext ?_⟩
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1 s.2.2
  rw [hv]
  exact congrArg (fun w : Fin 1 => ({w} : Finset (Fin 1))) (Subsingleton.elim (α := Fin 1) v 0)

/-- The chain of the triangulated point with sign `ε` is the point with coefficient `ε`. -/
theorem singularChain_pointOrientation (ε : ℤˣ)
    (p : (TopCat.toSSet.obj (TopCat.of point.carrier)) _⦋0⦌) :
    (pointOrientation ε).singularChain = Finsupp.single p ((ε : ℤˣ) : ℤ) := by
  obtain ⟨s₀, -, h₀⟩ := existsUnique_pointTriangulation_simplex
  rw [TriangulationB.Orientation.singularChain, Fintype.sum_eq_single s₀
    (fun s hs => absurd (h₀ s trivial) hs)]
  refine congrArg (fun q => Finsupp.single q ((ε : ℤˣ) : ℤ)) (SingularSimplex.ext_toMap fun t => ?_)
  exact Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _

/-- The incoming end of the interval is its end point `0`. -/
theorem interval_inEnd (x : point.carrier) : interval.inEnd x = (0 : unitInterval) := by
  refine Subtype.ext ?_
  have h := coe_intervalInCollar (Manifold.halfLineMk 0, x)
  rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl, collarProfile_zero] at h
  exact h

/-- The outgoing end of the interval is its end point `1`. -/
theorem interval_outEnd (x : point.carrier) : interval.outEnd x = (1 : unitInterval) := by
  refine Subtype.ext ?_
  have h := coe_intervalOutCollar (Manifold.halfLineMk 0, x)
  rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl, collarProfile_zero, sub_zero] at h
  exact h

/-- The image in the interval of the chain of the triangulated point at its incoming end: the
end point `0` with the sign of the point. -/
theorem mapDomain_interval_inEnd (ε : ℤˣ) :
    Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom interval.inEnd)).app (op ⦋0⦌))
        (pointOrientation ε).singularChain =
      Finsupp.single (SingularSimplex.vertexAt (0 : unitInterval)) ((ε : ℤˣ) : ℤ) := by
  have p : (TopCat.toSSet.obj (TopCat.of point.carrier)) _⦋0⦌ :=
    SingularSimplex.vertexAt (0 : EuclideanSpace ℝ (Fin 0))
  have h0 : (TopCat.toSSet.map (TopCat.ofHom interval.inEnd)).app (op ⦋0⦌) p =
      SingularSimplex.vertexAt (0 : unitInterval) :=
    SingularSimplex.ext_toMap fun t => interval_inEnd _
  rw [singularChain_pointOrientation ε p, Finsupp.mapDomain_single, h0]
  rfl

/-- The image in the interval of the chain of the triangulated point at its outgoing end: the
end point `1` with the sign of the point. -/
theorem mapDomain_interval_outEnd (ε : ℤˣ) :
    Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom interval.outEnd)).app (op ⦋0⦌))
        (pointOrientation ε).singularChain =
      Finsupp.single (SingularSimplex.vertexAt (1 : unitInterval)) ((ε : ℤˣ) : ℤ) := by
  have p : (TopCat.toSSet.obj (TopCat.of point.carrier)) _⦋0⦌ :=
    SingularSimplex.vertexAt (0 : EuclideanSpace ℝ (Fin 0))
  have h1 : (TopCat.toSSet.map (TopCat.ofHom interval.outEnd)).app (op ⦋0⦌) p =
      SingularSimplex.vertexAt (1 : unitInterval) :=
    SingularSimplex.ext_toMap fun t => interval_outEnd _
  rw [singularChain_pointOrientation ε p, Finsupp.mapDomain_single, h1]
  rfl

/-- The images in the interval of the chains of the triangulated points at its two ends: the
end point `1` with the sign of the outgoing end, minus the end point `0` with the sign of the
incoming end. -/
theorem mapDomain_interval_ends (ε₀ ε₁ : ℤˣ) :
    Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom interval.outEnd)).app (op ⦋0⦌))
        (pointOrientation ε₁).singularChain -
      Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom interval.inEnd)).app (op ⦋0⦌))
        (pointOrientation ε₀).singularChain =
      Finsupp.single (SingularSimplex.vertexAt (1 : unitInterval)) ((ε₁ : ℤˣ) : ℤ) -
        Finsupp.single (SingularSimplex.vertexAt (0 : unitInterval)) ((ε₀ : ℤˣ) : ℤ) := by
  rw [mapDomain_interval_inEnd, mapDomain_interval_outEnd]
  rfl

/-- The path from `0` to `1`, with coefficient `1`, as a singular chain of the interval. -/
def intervalChain : singularChain interval.carrier (0 + 1) :=
  Finsupp.single (SingularSimplex.ofPath
    (⟨ContinuousMap.id unitInterval, rfl, rfl⟩ : Path (0 : unitInterval) 1)) 1

/-- The boundary of the path from `0` to `1` is the end point `1` minus the end point `0`. -/
theorem singularChainBoundary_intervalChain :
    singularChainBoundary interval.carrier (0 + 1) intervalChain =
      Finsupp.single (SingularSimplex.vertexAt (1 : unitInterval)) 1 -
        Finsupp.single (SingularSimplex.vertexAt (0 : unitInterval)) 1 := by
  have h : singularChainBoundary unitInterval 1 (Finsupp.single (SingularSimplex.ofPath
      (⟨ContinuousMap.id unitInterval, rfl, rfl⟩ : Path (0 : unitInterval) 1)) 1) =
      Finsupp.single (SingularSimplex.vertexAt (1 : unitInterval)) 1 -
        Finsupp.single (SingularSimplex.vertexAt (0 : unitInterval)) 1 := by
    simp only [singularChainBoundary, LinearMap.sum_apply, LinearMap.smul_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rw [Fin.sum_univ_two, SingularSimplex.δ_zero_ofPath, SingularSimplex.δ_one_ofPath]
    simp [sub_eq_add_neg]
  exact h

/-- The end point `1` minus the end point `0` is not the end point `0` minus the end point
`1`, as chains of the unit interval. -/
theorem single_vertexAt_one_sub_ne :
    (Finsupp.single (SingularSimplex.vertexAt (1 : unitInterval)) 1 -
        Finsupp.single (SingularSimplex.vertexAt (0 : unitInterval)) 1 :
      singularChain unitInterval 0) ≠
      Finsupp.single (SingularSimplex.vertexAt (0 : unitInterval)) 1 -
        Finsupp.single (SingularSimplex.vertexAt (1 : unitInterval)) 1 := fun h => by
  have hne : SingularSimplex.vertexAt (0 : unitInterval) ≠ SingularSimplex.vertexAt 1 :=
    fun h => zero_ne_one (SingularSimplex.vertexAt_injective h)
  have h1 := congrArg (fun c : singularChain unitInterval 0 =>
    c (SingularSimplex.vertexAt (1 : unitInterval))) h
  simp [hne] at h1

/-- The end point `1` minus the end point `0` is not zero, as a chain of the unit interval. -/
theorem single_vertexAt_one_sub_ne_zero :
    (Finsupp.single (SingularSimplex.vertexAt (1 : unitInterval)) 1 -
        Finsupp.single (SingularSimplex.vertexAt (0 : unitInterval)) 1 :
      singularChain unitInterval 0) ≠ 0 := fun h => by
  have hne : SingularSimplex.vertexAt (0 : unitInterval) ≠ SingularSimplex.vertexAt 1 :=
    fun h => zero_ne_one (SingularSimplex.vertexAt_injective h)
  have h1 := congrArg (fun c : singularChain unitInterval 0 =>
    c (SingularSimplex.vertexAt (1 : unitInterval))) h
  simp [hne] at h1

/-- A multiple of the end point `1` minus the end point `0`. -/
theorem smul_single_vertexAt_one_sub (c : ℤ) :
    c • (Finsupp.single (SingularSimplex.vertexAt (1 : unitInterval)) 1 -
        Finsupp.single (SingularSimplex.vertexAt (0 : unitInterval)) 1 :
      singularChain unitInterval 0) =
      Finsupp.single (SingularSimplex.vertexAt (1 : unitInterval)) c -
        Finsupp.single (SingularSimplex.vertexAt (0 : unitInterval)) c := by
  rw [smul_sub, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one]

end

end BordismB
