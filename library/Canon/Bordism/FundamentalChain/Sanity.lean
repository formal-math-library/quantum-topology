/-
Tests for oriented triangulations of oriented manifolds and for the fundamental chains of a
bordism.
-/
import Canon.Bordism.Cylinder
import Canon.Bordism.FundamentalChain
import Canon.Bordism.Witnesses.IntervalChain
import Canon.Lemmas.Bordism.FundamentalCycle
import Canon.Lemmas.Bordism.FundamentalCycleGluing
import Canon.Lemmas.Bordism.FundamentalCycleRel
import Canon.Lemmas.Bordism.FundamentalCycleUnique
import Canon.Lemmas.Bordism.SphereChain
import Canon.Lemmas.Manifold.OrientationAlong
import Canon.Lemmas.Triangulation.CycleNotBoundary
import Canon.Lemmas.Triangulation.FundamentalOrientation
import Canon.Lemmas.Triangulation.SingularChainValue
import Canon.Lemmas.Triangulation.TopSimplices
import Canon.Triangulation.Basic.Sanity

/-!
# Tests for fundamental chains of triangulated manifolds and of bordisms

* `TriangulationB.Orientation.IsFundamental`: on a manifold without boundary signs agree with
  the orientation exactly when the signed sum of the simplices is a fundamental cycle; in
  coordinates that are affine on a simplex and differentiable at an inner point, the sign is `1`
  exactly when the frame of edges at the first vertex is positive; the boundary of the
  `(n + 1)`-simplex, with the signs `(-1) ^ a`, as a triangulation of the sphere `Sⁿ`, agrees
  with the standard orientation of the sphere, and for `n ≥ 1` no other signs do; the
  triangulated point whose vertex has the sign `ε` agrees with the positive orientation of the
  point exactly for `ε = 1` and with the negative one exactly for `ε = -1`; changing all signs
  corresponds to reversing the orientation of the manifold; the signs agreeing with an
  orientation are unique; no signs of positive dimension on the triangulated point agree with an
  orientation; on the empty manifold there is no condition beyond the dimension; two oriented
  triangulations of a compact manifold without boundary which agree with the same orientation
  are joined by a chain, unique up to a boundary; on a `C¹` triangulated manifold without
  boundary any signs that agree with an orientation simplex by simplex form an orientation of
  the triangulation, so this condition is no restriction; the unit interval, a manifold with
  boundary, has a triangulation with no orientation.
* `BordismB.FundamentalChain`: the path from `0` to `1` is a fundamental chain of the interval,
  a bordism from the positive point to itself, and the boundary of every fundamental chain of
  the interval is the end point `1` minus the end point `0`; minus this path is a fundamental
  chain of the interval run backwards, whose incoming end is the end point `1`, but not of the
  interval; for a bordism with empty ends the fundamental chains are the fundamental cycles of
  the closed manifold that are cycles; the sphere, a bordism with points between empty
  manifolds, has the cycle of the boundary of the simplex as a fundamental chain.  In every
  dimension a bordism has a fundamental chain between any fundamental cycles of its two ends,
  and two of them differ by a boundary; for fundamental chains `z`, `z'` between different
  cycles of the ends and chains `c₀`, `c₁` of the ends which join these cycles, the chain
  `z + c₀ - z' - c₁` is a boundary; a fundamental chain of the sphere is not a boundary,
  so it is not the zero chain, which has the same boundary; the fundamental chains are the
  fundamental cycles of the bordism with the prescribed boundary, and every fundamental cycle
  of the bordism is the chain of a fundamental chain between some fundamental cycles of the
  ends; for oriented triangulations of the ends which induce their orientations they are
  chains between the cycles of the triangulations; minus a fundamental chain is a fundamental
  chain of the reversed bordism; fundamental chains add under gluing; the boundary of a
  fundamental chain is not zero when the cycle of the outgoing end is not zero; the cylinder
  `[0, 1] × Sⁿ`, for `n = 1` an annulus with two boundary circles, has a fundamental chain for
  the boundary of the simplex at both ends.
-/

namespace TriangulationB

section General

open CategoryTheory Simplicial Opposite AlgebraicTopology
open scoped Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {T : TriangulationB M} {d : ℕ}

/-- **Fundamental cycles.** On a manifold without boundary the signs agree with the orientation
exactly when the signed sum of the simplices is a fundamental cycle of the manifold. -/
theorem Orientation.isFundamental_iff_isFundamentalCycle [FiniteDimensional ℝ E]
    [BoundarylessManifold I M] (o : T.Orientation d) (or : Manifold.Orientation I M) :
    o.IsFundamental or ↔ Manifold.IsFundamentalCycle or o.singularChain :=
  o.isFundamentalCycle_singularChain_iff.symm

/-- **The sphere.** The boundary of the `(n + 1)`-simplex, as a triangulation of the sphere
`Sⁿ` in which the simplex opposite the vertex `a` has the sign `(-1) ^ a`, agrees with the
standard orientation of the sphere, for every `n`. -/
theorem Orientation.isFundamental_sphereTriangulationOrientation (n : ℕ) :
    (Manifold.sphereTriangulationOrientation n).IsFundamental (Manifold.sphereOrientation n) :=
  (isFundamental_iff_isFundamentalCycle _ _).2 (Manifold.isFundamentalCycle_sphereTriangulation n)

/-- **Tangent frames.** Let coordinates `g` be affine on a simplex and differentiable at an inner
point, with invertible derivative `L` there.  If the signs agree with the orientation, the sign
of the simplex is `1` exactly when `L` carries the edges from the first vertex to the others,
in increasing order, to a positive frame. -/
theorem Orientation.IsFundamental.sign_eq_one_iff_frame [FiniteDimensional ℝ E]
    [BoundarylessManifold I M] {o : T.Orientation (d + 1)} {or : Manifold.Orientation I M} (h : o.IsFundamental or)
    (s : T.Simplex (d + 1)) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {D : Set F}
    {g : F → M} (hg : ContinuousOn g D) (a : Fin (d + 1 + 1) → F)
    (ha : ∀ t : stdSimplex ℝ (Fin (d + 1 + 1)), SingularSimplex.affine a t ∈ D)
    (hga : ∀ t, g (SingularSimplex.affine a t) = s.toSingular t)
    (t₀ : stdSimplex ℝ (Fin (d + 1 + 1))) (ht₀ : ∀ i, 0 < t₀ i)
    (hx : I.IsInteriorPoint (s.toSingular t₀)) (hD : D ∈ nhds (SingularSimplex.affine a t₀))
    (hinj : ∀ q ∈ D, g q = s.toSingular t₀ → q = SingularSimplex.affine a t₀)
    (L : F ≃L[ℝ] E)
    (hL : HasFDerivAt (fun q => extChartAt I (s.toSingular t₀) (g q)) (L : F →L[ℝ] E)
      (SingularSimplex.affine a t₀))
    (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I (s.toSingular t₀)))
    (he : ∀ (i : Fin (Module.finrank ℝ E)) (k : Fin (d + 1 + 1)), (k : ℕ) = i + 1 →
      e i = L (a k - a 0)) :
    o.sign s = 1 ↔ e.orientation = or.toFun (s.toSingular t₀) := by
  have : T2Space M := T.toHomeomorph.t2Space
  have hτ : affineSimplexOn hg a ha = s.toSSet :=
    SingularSimplex.ext_toMap fun t => by
      rw [affineSimplexOn, SingularSimplex.toMap_ofMap, Simplex.toMap_toSSet]
      exact hga t
  have : FiniteDimensional ℝ (TangentSpace I (s.toSingular t₀)) :=
    inferInstanceAs (FiniteDimensional ℝ E)
  obtain ⟨c, hc⟩ : ∃ c : ℤˣ, e.orientation = or.toFun (s.toSingular t₀) ∧ c = 1 ∨
      e.orientation = -or.toFun (s.toSingular t₀) ∧ c = -1 :=
    (e.orientation.eq_or_eq_neg (or.toFun (s.toSingular t₀)) (Fintype.card_fin _)).elim
      (fun h => ⟨1, Or.inl ⟨h, rfl⟩⟩) fun h => ⟨-1, Or.inr ⟨h, rfl⟩⟩
  have hloc := Manifold.isLocalCycleAt_single_affineSimplexOn_of_eq (o := or) h.1 hg hD
    (hga t₀) hx hinj L hL a ha t₀ ht₀ rfl e he (c : ℤ)
    (hc.imp (fun h => ⟨h.1, by rw [h.2]; rfl⟩) fun h => ⟨h.1, by rw [h.2]; rfl⟩)
  rw [hτ] at hloc
  have hcs : o.sign s = c := by
    by_contra hne
    have hneg : (c : ℤ) = -((o.sign s : ℤˣ) : ℤ) := by
      rcases Int.units_eq_one_or (o.sign s) with e₁ | e₁ <;>
        rcases Int.units_eq_one_or c with e₂ | e₂ <;> simp_all
    obtain ⟨w, u, hu, hw⟩ := Manifold.IsLocalCycleAt.homologousRel h.1 hx (h.2 s t₀ ht₀) hloc
    refine Manifold.IsLocalCycleAt.zsmul_not_homologousRel_zero h.1 hx (h.2 s t₀ ht₀) (N := 2)
      (by norm_num) ⟨w, u, hu, ?_⟩
    rw [hw, hneg, Finsupp.single_neg]
    module
  rcases hc with ⟨he', rfl⟩ | ⟨he', rfl⟩
  · exact ⟨fun _ => he', fun _ => hcs⟩
  · exact ⟨fun h1 => absurd (h1.symm.trans hcs) (by decide),
      fun h1 => absurd (h1.symm.trans he') (Module.Ray.ne_neg_self _)⟩

/-- Dimension. Signs agree with an orientation only in the dimension of the manifold. -/
theorem Orientation.IsFundamental.finrank_eq [BoundarylessManifold I M] {o : T.Orientation d}
    {or : Manifold.Orientation I M} (h : o.IsFundamental or) : Module.finrank ℝ E = d :=
  h.1

/-- Reversal. Changing the sign of every simplex corresponds to reversing the orientation of
the manifold. -/
theorem Orientation.isFundamental_neg_iff [BoundarylessManifold I M] {o o' : T.Orientation d}
    (h : ∀ s, o'.sign s = -o.sign s) (or : Manifold.Orientation I M) :
    o'.IsFundamental (-or) ↔ o.IsFundamental or := by
  have hc : ∀ s, Finsupp.single s.toSSet ((o'.sign s : ℤˣ) : ℤ) =
      -Finsupp.single s.toSSet ((o.sign s : ℤˣ) : ℤ) := fun s => by
    rw [h, Units.val_neg, Finsupp.single_neg]
  refine and_congr Iff.rfl (forall_congr' fun s => forall₂_congr fun b _ => ?_)
  rw [hc]
  refine ⟨fun h' => ?_, fun h' => h'.neg_of_toFun_eq_neg rfl⟩
  have := h'.neg_of_toFun_eq_neg (o' := or) (neg_neg (or.toFun _)).symm
  rwa [neg_neg] at this

/-- **The signs are a cycle.**  On a `C¹` triangulated manifold without boundary, every choice of
signs under which each simplex represents the orientation at its inner points is the sign
function of an orientation of the triangulation that agrees with the orientation. -/
theorem Orientation.exists_isFundamental_sign_eq [FiniteDimensional ℝ E]
    [BoundarylessManifold I M] (hT : T.IsOfClass I 1) (or : Manifold.Orientation I M)
    (hd : Module.finrank ℝ E = d + 1) (σ : T.Simplex (d + 1) → ℤˣ)
    (hσ : ∀ (s : T.Simplex (d + 1)) (b : stdSimplex ℝ (Fin (d + 1 + 1))), (∀ i, 0 < b i) →
      Manifold.IsLocalCycleAt or (Finsupp.single s.toSSet ((σ s : ℤˣ) : ℤ)) (s.toSingular b)) :
    ∃ o : T.Orientation (d + 1), o.sign = σ ∧ o.IsFundamental or := by
  have : T2Space M := T.toHomeomorph.t2Space
  obtain ⟨o, ho⟩ := hT.exists_orientation_isFundamental or hd
  refine ⟨o, funext fun s => ?_, ho⟩
  by_contra hne
  have hneg : ((σ s : ℤˣ) : ℤ) = -((o.sign s : ℤˣ) : ℤ) := by
    rcases Int.units_eq_one_or (o.sign s) with e₁ | e₁ <;>
      rcases Int.units_eq_one_or (σ s) with e₂ | e₂ <;> simp_all
  have hb : ∀ i, 0 < (stdSimplex.barycenter : stdSimplex ℝ (Fin (d + 1 + 1))) i := fun i =>
    inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  have hx : I.IsInteriorPoint (s.toSingular stdSimplex.barycenter) :=
    BoundarylessManifold.isInteriorPoint
  obtain ⟨w, u, hu, hw⟩ := Manifold.IsLocalCycleAt.homologousRel hd hx (ho.2 s _ hb) (hσ s _ hb)
  refine Manifold.IsLocalCycleAt.zsmul_not_homologousRel_zero hd hx (ho.2 s _ hb) (N := 2)
    (by norm_num) ⟨w, u, hu, ?_⟩
  rw [hw, hneg, Finsupp.single_neg]
  module

/-- Non-example. The unit interval, a manifold with boundary, is triangulated by one edge, and
this triangulation has no orientation, so no signs of it agree with any orientation. -/
theorem exists_unitInterval_isEmpty_orientation :
    ∃ T : TriangulationB unitInterval, IsEmpty (T.Orientation 1) := by
  obtain ⟨T, hn, hT⟩ := TriangulationSanity.exists_triangulation_unitInterval
  let s₀ : T.Simplex 1 := ⟨Finset.univ, hT _ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩,
    by rw [Finset.card_univ, Fintype.card_fin, hn]⟩
  have honly : ∀ s : T.Simplex 1, s = s₀ := fun s => Subtype.ext
    (Finset.eq_univ_of_card _ (by rw [s.2.2, Fintype.card_fin, hn]))
  refine ⟨T, ⟨fun o => ?_⟩⟩
  have h : _ = (0 : ℤ) := o.boundary_eq_zero (s₀.1.erase (s₀.vertex 0)) (s₀.face 0).2.1
  rw [finsum_eq_single _ s₀ fun s hs => absurd (honly s) hs] at h
  have hne : s₀.1.erase (s₀.vertex (Fin.succ 0)) ≠ s₀.1.erase (s₀.vertex 0) := fun e =>
    Fin.succ_ne_zero 0 (s₀.vertex.injective ((Finset.erase_inj s₀.1
      (Finset.orderEmbOfFin_mem _ _ _)).1 e))
  rw [Fin.sum_univ_succ, Fin.sum_univ_one, if_pos rfl, if_neg hne] at h
  simp at h

/-- Uniqueness. At most one choice of signs agrees with a given orientation of a manifold
without boundary of positive dimension. -/
theorem Orientation.IsFundamental.unique [FiniteDimensional ℝ E] [BoundarylessManifold I M]
    {o o' : T.Orientation (d + 1)} {or : Manifold.Orientation I M} (h : o.IsFundamental or)
    (h' : o'.IsFundamental or) : o = o' := by
  have : T2Space M := T.toHomeomorph.t2Space
  exact Orientation.eq_of_isFundamentalCycle o o'
    ((isFundamental_iff_isFundamentalCycle o or).1 h)
    ((isFundamental_iff_isFundamentalCycle o' or).1 h')

/-- **Only the standard signs.** On the boundary of the simplex, as a triangulation of the
sphere of positive dimension, signs agree with the standard orientation exactly when the simplex
opposite the vertex `a` has the sign `(-1) ^ a`, for every `a`. -/
theorem Orientation.isFundamental_sphere_iff (n : ℕ)
    (o : (Manifold.sphereTriangulation (n + 1)).Orientation (n + 1)) :
    o.IsFundamental (Manifold.sphereOrientation (n + 1)) ↔
      ∀ a : Fin (n + 1 + 2),
        o.sign (simplexBoundaryB.facet a) = (-1) ^ (a : ℕ) := by
  refine ⟨fun h a => ?_, fun h => ?_⟩
  · rw [h.unique (isFundamental_sphereTriangulationOrientation (n + 1))]
    exact simplexBoundaryB.orientation_sign_facet a
  · have hs : o.sign = (Manifold.sphereTriangulationOrientation (n + 1)).sign := funext fun s => by
      obtain ⟨a, rfl⟩ := (simplexBoundaryB.facetEquiv (n + 1)).surjective s
      rw [simplexBoundaryB.facetEquiv_apply]
      exact (h a).trans (simplexBoundaryB.orientation_sign_facet a).symm
    have ho : o = Manifold.sphereTriangulationOrientation (n + 1) := by
      cases o
      simp only at hs
      subst hs
      rfl
    rw [ho]
    exact isFundamental_sphereTriangulationOrientation (n + 1)

/-- The empty manifold. An oriented triangulation of an empty manifold agrees with each of its
orientations, in the dimension of the manifold: there is no point to test. -/
theorem Orientation.isFundamental_iff_of_isEmpty [IsEmpty M] (o : T.Orientation d)
    (or : Manifold.Orientation I M) : o.IsFundamental or ↔ Module.finrank ℝ E = d :=
  ⟨fun h => h.1, fun h => ⟨h, fun s b _ => isEmptyElim (s.toSingular b)⟩⟩

end General

section ClosedManifold

open CategoryTheory Simplicial Opposite AlgebraicTopology
open scoped Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
  {T T' : TriangulationB M} {d : ℕ} {o : T.Orientation d} {o' : T'.Orientation d}
  {or : Manifold.Orientation I M}

/-- **Two oriented triangulations of a closed manifold.** Two oriented triangulations of a
compact manifold without boundary which induce the same orientation are joined by a chain: a
singular chain of the manifold whose boundary is the cycle of the second minus the cycle of
the first. -/
theorem Orientation.IsFundamental.nonempty_chainBetween (h : o.IsFundamental or)
    (h' : o'.IsFundamental or) :
    Nonempty (ChainBetween (o.cycle (ContinuousMap.id M)) (o'.cycle (ContinuousMap.id M))) := by
  obtain ⟨a, ha⟩ := Manifold.IsFundamentalCycle.exists_boundary_eq_sub
    (o.isFundamentalCycle_singularChain_iff.2 h) (o'.isFundamentalCycle_singularChain_iff.2 h')
  have hid : ∀ c : AlgebraicTopology.singularChain M d,
      Finsupp.mapDomain ((TopCat.toSSet.map (𝟙 (TopCat.of M))).app (op ⦋d⦌)) c = c := fun c => by
    rw [CategoryTheory.Functor.map_id]
    exact Finsupp.mapDomain_id
  exact ⟨⟨a, ha.trans (congrArg₂ (fun x y : AlgebraicTopology.singularChain M d => x - y)
    (hid o'.singularChain) (hid o.singularChain)).symm⟩⟩

/-- The chain between two oriented triangulations of a compact manifold without boundary, of
the dimension of the manifold, is unique up to a boundary. -/
theorem Orientation.IsFundamental.exists_boundary_eq_sub (h : o.IsFundamental or)
    (z z' : ChainBetween (o.cycle (ContinuousMap.id M)) (o'.cycle (ContinuousMap.id M))) :
    ∃ b : AlgebraicTopology.singularChain M (d + 2),
      singularChainBoundary M (d + 2) b = z'.chain - z.chain := by
  refine Manifold.exists_boundary_eq_of_finrank_lt (I := I) (by rw [h.finrank_eq]; omega) ?_
  rw [map_sub, z.boundary_eq, z'.boundary_eq, sub_self]

end ClosedManifold

end TriangulationB

namespace BordismB

open CategoryTheory Simplicial Opposite AlgebraicTopology
open scoped Manifold

section Point

/-- **The positive point.** The triangulated point whose vertex has the sign `ε` induces the
orientation of the positive point exactly when `ε = 1`. -/
theorem isFundamental_pointOrientation_iff (ε : ℤˣ) :
    (pointOrientation ε).IsFundamental point.orientation ↔ ε = 1 := by
  have p : (TopCat.toSSet.obj (TopCat.of point.carrier)) _⦋0⦌ :=
    SingularSimplex.vertexAt (0 : EuclideanSpace ℝ (Fin 0))
  rw [TriangulationB.Orientation.isFundamental_iff_isFundamentalCycle,
    singularChain_pointOrientation ε p, isFundamentalCycle_point_iff p, (Finsupp.single_injective p).eq_iff, Units.val_eq_one]

/-- **The negative point.** The triangulated point whose vertex has the sign `ε` induces the
opposite orientation of the point, that of the negative point `BordismB.negPoint`, exactly when
`ε = -1`. -/
theorem isFundamental_pointOrientation_neg_iff (ε : ℤˣ) :
    (pointOrientation ε).IsFundamental (-point.orientation) ↔ ε = -1 := by
  rw [← neg_eq_iff_eq_neg, ← isFundamental_pointOrientation_iff]
  exact TriangulationB.Orientation.isFundamental_neg_iff (o := pointOrientation (-ε))
    (o' := pointOrientation ε) (fun _ => (neg_neg ε).symm) point.orientation

/-- Non-example. No orientation of positive dimension of the triangulated point induces an
orientation of the point. -/
theorem not_isFundamental_pointTriangulation_succ (d : ℕ)
    (o : pointTriangulation.Orientation (d + 1))
    (or : Manifold.Orientation (𝓡 0) point.carrier) : ¬ o.IsFundamental or := fun h => by
  have := h.finrank_eq
  rw [finrank_euclideanSpace_fin] at this
  omega

end Point

section Interval

/-- **The interval.** The path from `0` to `1` is the chain of a fundamental chain of the
interval, as a bordism from the positive point to the positive point: its boundary is the end
point `1`, the outgoing end, minus the end point `0`, the incoming end. -/
theorem exists_interval_fundamentalChain (y₀ y₁ : FundamentalCycle point) :
    ∃ z : interval.FundamentalChain y₀ y₁, z.chain = intervalChain := by
  have p : (TopCat.toSSet.obj (TopCat.of point.carrier)) _⦋0⦌ :=
    SingularSimplex.vertexAt (0 : EuclideanSpace ℝ (Fin 0))
  have hp := singularChain_pointOrientation 1 p
  rw [Units.val_one] at hp
  have h₀ := ((isFundamentalCycle_point_iff p _).1 y₀.isFundamentalCycle).trans hp.symm
  have h₁ := ((isFundamentalCycle_point_iff p _).1 y₁.isFundamentalCycle).trans hp.symm
  refine ⟨⟨⟨intervalChain, ?_⟩, isFundamentalCycle_intervalChain⟩, rfl⟩
  unfold FundamentalCycle.push
  rw [h₀, h₁, mapDomain_interval_ends, Units.val_one]
  exact singularChainBoundary_intervalChain

/-- **The boundary orientation.** The boundary of every fundamental chain of the interval is
the end point `1`, the outgoing end, minus the end point `0`, the incoming end. -/
theorem FundamentalChain.singularChainBoundary_interval {y₀ y₁ : FundamentalCycle point}
    (z : interval.FundamentalChain y₀ y₁) :
    singularChainBoundary interval.carrier (0 + 1) z.chain =
      Finsupp.single (SingularSimplex.vertexAt (1 : unitInterval)) 1 -
        Finsupp.single (SingularSimplex.vertexAt (0 : unitInterval)) 1 := by
  have p : (TopCat.toSSet.obj (TopCat.of point.carrier)) _⦋0⦌ :=
    SingularSimplex.vertexAt (0 : EuclideanSpace ℝ (Fin 0))
  have hp := singularChain_pointOrientation 1 p
  rw [Units.val_one] at hp
  have h₀ := ((isFundamentalCycle_point_iff p _).1 y₀.isFundamentalCycle).trans hp.symm
  have h₁ := ((isFundamentalCycle_point_iff p _).1 y₁.isFundamentalCycle).trans hp.symm
  rw [z.boundary_eq]
  unfold FundamentalCycle.push
  rw [h₀, h₁, mapDomain_interval_ends, Units.val_one]
  rfl

/-- **The interval run backwards.** Minus the path from `0` to `1` is the chain of a
fundamental chain of the interval with the opposite orientation, whose incoming end is the end
point `1` and whose outgoing end is the end point `0`. -/
theorem exists_flippedInterval_fundamentalChain (y₀ y₁ : FundamentalCycle point) :
    ∃ z : flippedInterval.FundamentalChain y₀ y₁, z.chain = flippedIntervalChain := by
  have p : (TopCat.toSSet.obj (TopCat.of point.carrier)) _⦋0⦌ :=
    SingularSimplex.vertexAt (0 : EuclideanSpace ℝ (Fin 0))
  have hp := singularChain_pointOrientation 1 p
  rw [Units.val_one] at hp
  have h₀ := ((isFundamentalCycle_point_iff p _).1 y₀.isFundamentalCycle).trans hp.symm
  have h₁ := ((isFundamentalCycle_point_iff p _).1 y₁.isFundamentalCycle).trans hp.symm
  refine ⟨⟨⟨flippedIntervalChain, ?_⟩, isFundamentalCycle_flippedIntervalChain⟩, rfl⟩
  unfold FundamentalCycle.push
  rw [h₀, h₁, mapDomain_flippedInterval_ends, Units.val_one]
  exact singularChainBoundary_flippedIntervalChain

/-- Non-example. Minus the path from `0` to `1` is not the chain of a fundamental chain of
the interval: its boundary is the incoming end minus the outgoing end. -/
theorem interval_fundamentalChain_chain_ne {y₀ y₁ : FundamentalCycle point}
    (z : interval.FundamentalChain y₀ y₁) : z.chain ≠ flippedIntervalChain := fun h => by
  have hb := z.singularChainBoundary_interval
  rw [h] at hb
  exact single_vertexAt_one_sub_ne (hb.symm.trans singularChainBoundary_flippedIntervalChain)

end Interval

section Closed

variable {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N}
  {y₀ : FundamentalCycle M} {y₁ : FundamentalCycle N}

/-- **Closed manifolds.** For a bordism with empty ends, a closed manifold, the fundamental
chains are the fundamental cycles that are cycles: a chain is the chain of a fundamental chain
exactly when it is a fundamental cycle with zero boundary. -/
theorem exists_fundamentalChain_chain_eq_iff_of_isEmpty [IsEmpty M.carrier] [IsEmpty N.carrier]
    (c : singularChain W.carrier (m + 1)) :
    (∃ z : W.FundamentalChain y₀ y₁, z.chain = c) ↔
      Manifold.IsFundamentalCycle W.orientation c ∧
        singularChainBoundary W.carrier (m + 1) c = 0 := by
  have := isEmpty_singularSimplex (X := M.carrier) m
  have := isEmpty_singularSimplex (X := N.carrier) m
  have e₀ : y₀.push W.inEnd = 0 := by
    unfold FundamentalCycle.push
    rw [Subsingleton.elim y₀.chain 0, Finsupp.mapDomain_zero]
  have e₁ : y₁.push W.outEnd = 0 := by
    unfold FundamentalCycle.push
    rw [Subsingleton.elim y₁.chain 0, Finsupp.mapDomain_zero]
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨z.isFundamentalCycle, ?_⟩
    rw [z.boundary_eq, e₀, e₁, sub_zero]
  · rintro ⟨h1, h2⟩
    refine ⟨⟨⟨c, ?_⟩, h1⟩, rfl⟩
    rw [h2, e₀, e₁, sub_zero]

/-- **The sphere.**  The sphere `S^(m + 1)`, a bordism with points between empty manifolds, has
a fundamental chain: the cycle of the boundary of the `(m + 2)`-simplex with the signs
`(-1) ^ a`, which is not the zero chain. -/
theorem exists_sphere_fundamentalChain (m : ℕ)
    (y₀ y₁ : FundamentalCycle (ClosedOrientedManifold.empty m)) :
    ∃ z : (sphere m).FundamentalChain y₀ y₁,
      z.chain = (sphere.triangulationOrientation m).singularChain ∧ z.chain ≠ 0 :=
  ⟨sphere.fundamentalChain y₀ y₁, rfl,
    (sphere.triangulationOrientation m).singularChain_ne_zero
      (TriangulationB.simplexBoundaryB.facet 0)⟩

end Closed

section Ends

variable {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N}
  {y₀ : FundamentalCycle M} {y₁ : FundamentalCycle N}

/-- **Existence.** Every bordism, of every dimension, has a fundamental chain between any
fundamental cycles of its two ends. -/
theorem nonempty_fundamentalChain (W : BordismB M N) (y₀ : FundamentalCycle M)
    (y₁ : FundamentalCycle N) : Nonempty (W.FundamentalChain y₀ y₁) := by
  obtain ⟨w, hw, hb⟩ :=
    W.exists_isFundamentalCycle_boundary_eq y₀.isFundamentalCycle y₁.isFundamentalCycle
  exact ⟨⟨⟨w, hb⟩, hw⟩⟩

/-- **Uniqueness.** Two fundamental chains of a bordism between the same fundamental cycles of
its ends differ by a boundary. -/
theorem FundamentalChain.exists_boundary_eq_sub (z z' : W.FundamentalChain y₀ y₁) :
    ∃ b : singularChain W.carrier (m + 2),
      singularChainBoundary W.carrier (m + 2) b = z'.chain - z.chain :=
  W.exists_boundary_eq_sub z.isFundamentalCycle z'.isFundamentalCycle
    (z.boundary_eq.trans z'.boundary_eq.symm)

/-- **Independence of the cycles of the ends.** Let `z` and `z'` be fundamental chains of a
bordism between any fundamental cycles `y₀`, `y₁` and `y₀'`, `y₁'` of its ends, and let `c₀`,
`c₁` be chains of the two ends with the boundaries `y₀ - y₀'` and `y₁ - y₁'`.  Then the chain
`z + c₀ - z' - c₁` of the bordism is a boundary. -/
theorem FundamentalChain.exists_boundary_eq_add_sub_sub {y₀' : FundamentalCycle M}
    {y₁' : FundamentalCycle N} (z : W.FundamentalChain y₀ y₁) (z' : W.FundamentalChain y₀' y₁')
    {c₀ : singularChain M.carrier (m + 1)} {c₁ : singularChain N.carrier (m + 1)}
    (h₀ : singularChainBoundary M.carrier (m + 1) c₀ = y₀.chain - y₀'.chain)
    (h₁ : singularChainBoundary N.carrier (m + 1) c₁ = y₁.chain - y₁'.chain) :
    ∃ b : singularChain W.carrier (m + 2),
      singularChainBoundary W.carrier (m + 2) b =
        z.chain + singularChainPush (m + 1) W.inEnd c₀ - z'.chain -
          singularChainPush (m + 1) W.outEnd c₁ := by
  have hin : Set.range W.inEnd = W.inCollar '' {p | p.1.1 0 = 0} := W.image_inCollar_zero.symm
  have hout : Set.range W.outEnd = W.outCollar '' {p | p.1.1 0 = 0} :=
    W.image_outCollar_zero.symm
  have hbd : (𝓡∂ (m + 1)).boundary W.carrier = Set.range W.inEnd ∪ Set.range W.outEnd := by
    rw [W.boundary_eq, hin, hout]
  have hw : Manifold.IsFundamentalCycle W.orientation
      (z'.chain + (singularChainPush (m + 1) W.outEnd c₁ -
        singularChainPush (m + 1) W.inEnd c₀)) :=
    z'.isFundamentalCycle.add_of_mem_boundary (Submodule.sub_mem _
      (singularChainPush_mem_singularChainsIn_of_forall (m + 1) W.outEnd
        (fun x => hbd ▸ Or.inr ⟨x, rfl⟩) c₁)
      (singularChainPush_mem_singularChainsIn_of_forall (m + 1) W.inEnd
        (fun x => hbd ▸ Or.inl ⟨x, rfl⟩) c₀))
  obtain ⟨b, hb⟩ := W.exists_boundary_eq_sub hw z.isFundamentalCycle (by
    have e₁ := singularChainBoundary_singularChainPush (m + 1) W.outEnd c₁
    have e₀ := singularChainBoundary_singularChainPush (m + 1) W.inEnd c₀
    rw [map_add, map_sub, e₁, e₀, z.boundary_eq, z'.boundary_eq]
    change _ + (singularChainPush m W.outEnd (singularChainBoundary N.carrier (m + 1) c₁) -
      singularChainPush m W.inEnd (singularChainBoundary M.carrier (m + 1) c₀)) = _
    rw [h₀, h₁, map_sub, map_sub]
    change singularChainPush m W.outEnd y₁'.chain - singularChainPush m W.inEnd y₀'.chain + _ =
      singularChainPush m W.outEnd y₁.chain - singularChainPush m W.inEnd y₀.chain
    rw [sub_sub_sub_comm, add_sub_cancel])
  exact ⟨b, by rw [hb, sub_add_eq_sub_sub, sub_sub_eq_add_sub, sub_add_eq_add_sub]⟩

/-- **The fundamental class of the sphere is not zero.**  A fundamental chain of the sphere
`S^(m + 1)`, a bordism between empty manifolds, is not a boundary; in particular it is not the
zero chain, although the zero chain has the boundary asked for. -/
theorem FundamentalChain.singularChainBoundary_ne_chain_sphere {m : ℕ}
    {y₀ y₁ : FundamentalCycle (ClosedOrientedManifold.empty m)}
    (z : (sphere m).FundamentalChain y₀ y₁) (b : singularChain (sphere m).carrier (m + 2)) :
    singularChainBoundary (sphere m).carrier (m + 2) b ≠ z.chain := fun hb => by
  obtain ⟨a, ha⟩ := z.exists_boundary_eq_sub (sphere.fundamentalChain y₀ y₁)
  refine (sphere.triangulationOrientation m).singularChainBoundary_ne_singularChain
    (TriangulationB.simplexBoundaryB.facet 0)
    (fun (t : Finset (Fin (m + 1 + 2))) (ht : t.Nonempty ∧ t ≠ Finset.univ)
      (hst : Finset.univ.erase 0 ⊆ t) => ?_) (a + b) ?_
  · have h0 : (0 : Fin (m + 1 + 2)) ∉ t := fun h0 =>
      ht.2 (Finset.eq_univ_iff_forall.2 fun x => by
        by_cases hx : x = 0
        · exact hx ▸ h0
        · exact hst (Finset.mem_erase.2 ⟨hx, Finset.mem_univ x⟩))
    exact Finset.Subset.antisymm
      (fun x hx => Finset.mem_erase.2 ⟨fun h => h0 (h ▸ hx), Finset.mem_univ x⟩) hst
  · rw [map_add, ha, hb]
    exact sub_add_cancel _ _

/-- **Every fundamental cycle with the right boundary.** A chain of the bordism is the chain of
a fundamental chain exactly when it is a fundamental cycle of the bordism whose boundary is the
fundamental cycle of the outgoing end minus that of the incoming end, both carried into the
bordism. -/
theorem exists_fundamentalChain_chain_eq_iff (c : singularChain W.carrier (m + 1)) :
    (∃ z : W.FundamentalChain y₀ y₁, z.chain = c) ↔
      Manifold.IsFundamentalCycle W.orientation c ∧
        singularChainBoundary W.carrier (m + 1) c =
          singularChainPush m W.outEnd y₁.chain - singularChainPush m W.inEnd y₀.chain :=
  ⟨fun ⟨z, hz⟩ => hz ▸ ⟨z.isFundamentalCycle, z.boundary_eq⟩,
    fun ⟨h1, h2⟩ => ⟨⟨⟨c, h2⟩, h1⟩, rfl⟩⟩

/-- **The boundary of a fundamental cycle.** Every fundamental cycle of a bordism, a chain which
represents its fundamental class relative to the boundary, is the chain of a fundamental chain
between some fundamental cycles of the two ends: its boundary is a fundamental cycle of the
outgoing end minus a fundamental cycle of the incoming end. -/
theorem exists_fundamentalChain_chain_eq_of_isFundamentalCycle
    {c : singularChain W.carrier (m + 1)} (hc : Manifold.IsFundamentalCycle W.orientation c) :
    ∃ (y₀ : FundamentalCycle M) (y₁ : FundamentalCycle N) (z : W.FundamentalChain y₀ y₁),
      z.chain = c := by
  obtain ⟨y, y', hy, hy', hb⟩ := W.exists_isFundamentalCycle_ends hc
  exact ⟨⟨y, hy⟩, ⟨y', hy'⟩, ⟨⟨c, hb⟩, hc⟩, rfl⟩

/-- **Reversal.** Minus a fundamental chain of a bordism is a fundamental chain of the bordism
with the opposite orientation, whose incoming end is the outgoing end of the bordism. -/
theorem FundamentalChain.exists_reverse (z : W.FundamentalChain y₀ y₁) :
    ∃ z' : W.reverse.FundamentalChain y₁ y₀, z'.chain = -z.chain := by
  have hf : Manifold.IsFundamentalCycle (-W.orientation) (-z.chain) :=
    Manifold.isFundamentalCycle_neg_iff.2 (by rw [neg_neg]; exact z.isFundamentalCycle)
  refine ⟨⟨⟨-z.chain, ?_⟩, hf⟩, rfl⟩
  have h := congrArg Neg.neg z.boundary_eq
  rw [neg_sub, ← map_neg] at h
  exact h

/-- **Oriented triangulations.** For oriented triangulations of the two ends which induce the
orientations of the ends, a fundamental chain between their chains is a chain from the cycle
of the first, carried into the bordism, to the cycle of the second. -/
theorem FundamentalChain.exists_chainBetween_cycle {T₀ : TriangulationB M.carrier}
    {o₀ : T₀.Orientation m} {T₁ : TriangulationB N.carrier} {o₁ : T₁.Orientation m}
    (h₀ : o₀.IsFundamental M.orientation) (h₁ : o₁.IsFundamental N.orientation)
    (z : W.FundamentalChain ⟨o₀.singularChain, o₀.isFundamentalCycle_singularChain_iff.2 h₀⟩
      ⟨o₁.singularChain, o₁.isFundamentalCycle_singularChain_iff.2 h₁⟩) :
    ∃ a : ChainBetween (o₀.cycle W.inEnd) (o₁.cycle W.outEnd), a.chain = z.chain :=
  ⟨z.toChainBetween, rfl⟩

/-- **The boundary is not zero.** The boundary of a fundamental chain of a bordism is not zero
when the fundamental cycle of the outgoing end is not zero: such a chain is not a cycle, and
not the zero chain. -/
theorem FundamentalChain.singularChainBoundary_ne_zero (z : W.FundamentalChain y₀ y₁)
    (hy₁ : y₁.chain ≠ 0) : singularChainBoundary W.carrier (m + 1) z.chain ≠ 0 := fun h0 => by
  have hb : singularChainBoundary W.carrier (m + 1) z.chain =
      singularChainPush m W.outEnd y₁.chain - singularChainPush m W.inEnd y₀.chain :=
    z.boundary_eq
  rw [h0] at hb
  have heq : singularChainPush m W.outEnd y₁.chain = singularChainPush m W.inEnd y₀.chain :=
    (sub_eq_zero.1 hb.symm)
  have h1 : singularChainPush m W.outEnd y₁.chain ∈
      singularChainsIn W.carrier (Set.range W.outCollar) m :=
    singularChainPush_mem_singularChainsIn_of_forall m W.outEnd
      (fun x => Set.mem_range_self (f := W.outCollar) (Manifold.halfLineMk 0, x)) _
  have h2 : singularChainPush m W.outEnd y₁.chain ∈
      singularChainsIn W.carrier (Set.range W.inCollar) m := by
    rw [heq]
    exact singularChainPush_mem_singularChainsIn_of_forall m W.inEnd
      (fun x => Set.mem_range_self (f := W.inCollar) (Manifold.halfLineMk 0, x)) _
  have h3 := eq_zero_of_mem_singularChainsIn_of_disjoint W.disjoint_range.symm h1 h2
  have hinj : Function.Injective W.outEnd := fun x y hxy =>
    (Prod.ext_iff.1 (W.injective_outCollar hxy)).2
  exact hy₁ (singularChainPush_injective m hinj (h3.trans (map_zero _).symm))

/-- **Gluing.** In a gluing of two bordisms, the images of a fundamental chain of the first and
of a fundamental chain of the second, for the same fundamental cycle of the common end, add up
to a fundamental chain of the gluing. -/
theorem IsGluing.exists_fundamentalChain {P : ClosedOrientedManifold m}
    {y₂ : FundamentalCycle P} {W₁ : BordismB M N}
    {W₂ : BordismB N P} {X : BordismB M P} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂)
    (z₁ : W₁.FundamentalChain y₀ y₁) (z₂ : W₂.FundamentalChain y₁ y₂) :
    ∃ z : X.FundamentalChain y₀ y₂,
      z.chain = singularChainPush (m + 1) ⟨j₁, h.continuous_left⟩ z₁.chain +
        singularChainPush (m + 1) ⟨j₂, h.continuous_right⟩ z₂.chain := by
  obtain ⟨hf, hb⟩ := h.isFundamentalCycle z₁.isFundamentalCycle z₂.isFundamentalCycle
    z₁.boundary_eq z₂.boundary_eq
  exact ⟨⟨⟨_, hb⟩, hf⟩, rfl⟩

end Ends

section Sphere

/-- **The cylinder over a sphere.** The cylinder `[0, 1] × Sⁿ`, for `n = 1` the annulus with
two boundary circles, has a fundamental chain between the cycles of the boundary of the
`(n + 1)`-simplex with the signs `(-1) ^ a`, a fundamental cycle of the sphere, at its two
ends, and the boundary of this chain is not zero. -/
theorem exists_cylinder_unitSphere_fundamentalChain (n : ℕ) :
    ∃ (y : FundamentalCycle (unitSphere n))
      (z : (cylinder (unitSphere n)).FundamentalChain y y),
      y.chain = (Manifold.sphereTriangulationOrientation n).singularChain ∧
        singularChainBoundary (cylinder (unitSphere n)).carrier (n + 1) z.chain ≠ 0 := by
  obtain ⟨z⟩ := nonempty_fundamentalChain (cylinder (unitSphere n))
    ⟨_, Manifold.isFundamentalCycle_sphereTriangulation n⟩
    ⟨_, Manifold.isFundamentalCycle_sphereTriangulation n⟩
  exact ⟨_, z, rfl, z.singularChainBoundary_ne_zero
    ((Manifold.sphereTriangulationOrientation n).singularChain_ne_zero
      (TriangulationB.simplexBoundaryB.facet 0))⟩

end Sphere

end BordismB
