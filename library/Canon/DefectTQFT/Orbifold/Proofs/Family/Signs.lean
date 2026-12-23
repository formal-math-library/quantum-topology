import Canon.DefectTQFT.Orbifold.Proofs.Family.States
import Canon.DefectTQFT.Orbifold.Proofs.Family.SumVertices
import Canon.Lemmas.AlgebraicTopology.ChainSupport
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# The signs of ordered triangulations under maps and disjoint unions

An injective orientation preserving map of closed manifolds which carries a top simplex to a top
simplex, with the order of its vertices, keeps its sign, in dimension zero as in positive
dimension.

## Main definitions

* `DefectTQFT.OrderedTriangulation.sum`: the disjoint union, the first part first.

## Main results

* `DefectTQFT.sign_eq_of_preservesAt_zero`, `DefectTQFT.OrderedTriangulation.sign_eq_of_injective`
-/

open Module Function AbstractSimplicialComplex AlgebraicTopology Simplicial Opposite
open CategoryTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT

section Zero

variable {M M' : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M]
  [IsManifold (𝓡 0) 1 M] [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M']
  [IsManifold (𝓡 0) 1 M']

/-- The two faces of a singular edge of a discrete space are equal. -/
theorem delta_eq_of_discrete {Z : Type} [TopologicalSpace Z] [DiscreteTopology Z] :
    ⇑((TopCat.toSSet.obj (TopCat.of Z)).δ (n := 0) 1) =
      ⇑((TopCat.toSSet.obj (TopCat.of Z)).δ (n := 0) 0) := by
  funext σ
  apply (TopCat.toSSetObjEquiv _ _).injective
  ext t
  have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  exact PreconnectedSpace.constant this (TopCat.toSSetObjEquiv (TopCat.of Z) _ σ).continuous

/-- In dimension zero fundamental signs give a vertex the sign of the orientation at its point,
read on the basis without vectors. -/
theorem sign_eq_orientation_zero {o : Manifold.Orientation (𝓡 0) M} {T : TriangulationB M}
    {ε : T.Simplex 0 → ℤˣ} (hε : Manifold.IsFundamentalCycle o (T.signedChain ε))
    (e : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ (EuclideanSpace ℝ (Fin 0)))
    (s : T.Simplex 0) (p : stdSimplex ℝ (Fin 1)) :
    (ε s = 1 ↔ e.orientation = o.toFun (s.toSingular p)) := by
  classical
  have : DiscreteTopology M := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) M
  have : IsEmpty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) :=
    ⟨fun i => (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 0)) i).elim0⟩
  have hp : ∀ i, p i ≠ 0 := fun i => by
    have h := p.2.2
    rw [Fin.sum_univ_one, ← Fin.fin_one_eq_zero i] at h
    exact fun h0 => zero_ne_one (h0.symm.trans h)
  obtain ⟨a, b, t₀, τ, w, u, c, -, hc, -, -, hτ, hu, hw⟩ :=
    hε.2.2 (s.toSingular p) BoundarylessManifold.isInteriorPoint
  have hτs : τ = s.toSSet := by
    apply (TopCat.toSSetObjEquiv _ _).injective
    ext t
    rw [(hτ t).2, Subsingleton.elim (∑ k, _) (extChartAt (𝓡 0) (s.toSingular p) (s.toSingular p)),
      extChartAt_to_inv]
    exact (congrArg s.toSingular (Subsingleton.elim p t)).trans
      (DFunLike.congr_fun s.toMap_toSSet t).symm
  have hu0 : u τ = 0 := Finsupp.notMem_support_iff.1 fun h => by
    have := (mem_singularChainsIn_iff u).1 hu τ h p
    rw [hτs, TriangulationB.Simplex.toMap_toSSet] at this
    exact this rfl
  have hw0 : singularChainBoundary M 1 w = 0 := by
    simp [singularChainBoundary, Fin.sum_univ_two, delta_eq_of_discrete]
  have hz : T.signedChain ε s.toSSet = (ε s : ℤ) := by
    rw [TriangulationB.signedChain, Finsupp.finsetSum_apply,
      Finset.sum_eq_single s (fun t _ hts => Finsupp.single_eq_of_ne fun h => hts ?_)
        (fun h => absurd (Finset.mem_univ s) h), Finsupp.single_eq_same]
    exact TriangulationB.Simplex.eq_of_toSingular_eq hp
      ((DFunLike.congr_fun t.toMap_toSSet p).symm.trans
        ((congrArg (fun σ => SingularSimplex.toMap σ p) h.symm).trans
          (DFunLike.congr_fun s.toMap_toSSet p)))
  have hεc : (ε s : ℤ) = c := by
    rw [hw0] at hw
    have h := congrArg (fun z => z τ) hw
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_sub, Pi.sub_apply,
      Finsupp.single_eq_same, hu0, sub_zero] at h
    rw [← hz, ← hτs]
    exact (sub_eq_zero.1 h.symm)
  have hb : e.orientation = b.orientation :=
    (Basis.orientation_isEmpty e).trans (Basis.orientation_isEmpty b).symm
  rcases hc with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact iff_of_true (Units.ext hεc) (hb.trans h)
  · refine iff_of_false (fun h' => ?_) fun h' =>
      Module.Ray.ne_neg_self _ ((h'.symm.trans hb).trans h)
    rw [h'] at hεc
    exact absurd hεc (by decide)

/-- In dimension zero a map preserving orientation at a vertex keeps its sign. -/
theorem sign_eq_of_preservesAt_zero {o : Manifold.Orientation (𝓡 0) M}
    {o' : Manifold.Orientation (𝓡 0) M'} {T : TriangulationB M} {T' : TriangulationB M'}
    {ε : T.Simplex 0 → ℤˣ} (hε : Manifold.IsFundamentalCycle o (T.signedChain ε))
    {ε' : T'.Simplex 0 → ℤˣ} (hε' : Manifold.IsFundamentalCycle o' (T'.signedChain ε'))
    {f : M → M'} (ho : ∀ x, o.PreservesAt o' f x) {s : T.Simplex 0} {s' : T'.Simplex 0}
    (hs : ∀ y, s'.toSingular y = f (s.toSingular y)) : ε' s' = ε s := by
  let e : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ (EuclideanSpace ℝ (Fin 0)) :=
    (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 0)).symm)
  let p : stdSimplex ℝ (Fin 1) := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
  have h := sign_eq_orientation_zero hε e s p
  have h' := sign_eq_orientation_zero hε' e s' p
  rw [hs] at h'
  have heq := Manifold.Orientation.toFun_eq_of_preservesAt_of_finrank_eq_zero
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 0)) (ho (s.toSingular p))
  have hiff : ε' s' = 1 ↔ ε s = 1 :=
    h'.trans ((iff_of_eq (congrArg (e.orientation = ·) heq.symm)).trans h.symm)
  rcases Int.units_eq_one_or (ε s) with h1 | h1 <;>
    rcases Int.units_eq_one_or (ε' s') with h2 | h2 <;> rw [h1, h2] at hiff ⊢ <;> simp_all

end Zero

namespace OrderedTriangulation

variable {m : ℕ} {X X' : BordismB.ClosedOrientedManifold m}

/-- An injective orientation preserving map which carries a top simplex to a top simplex, in the
order of the vertices, keeps its sign. -/
theorem sign_eq_of_injective (τ : OrderedTriangulation X) (τ' : OrderedTriangulation X')
    {f : X.carrier → X'.carrier} (hf : ContMDiff (𝓡 m) (𝓡 m) 1 f) (hinj : Injective f)
    (ho : ∀ x, X.orientation.PreservesAt X'.orientation f x)
    {s : τ.toTriangulation.Simplex m} {s' : τ'.toTriangulation.Simplex m}
    (hs : ∀ y, s'.toSingular y = f (s.toSingular y)) : τ'.sign s' = τ.sign s := by
  cases m with
  | zero => exact sign_eq_of_preservesAt_zero τ.isFundamentalCycle τ'.isFundamentalCycle ho hs
  | succ d =>
    exact τ.isOfClass.sign_eq_of_injective τ'.isOfClass τ.isFundamentalCycle τ'.isFundamentalCycle
      hf hinj (fun x _ => ho x) hs

variable {Y : BordismB.ClosedOrientedManifold m} (τ₁ : OrderedTriangulation X)
  (τ₂ : OrderedTriangulation Y)

/-- The disjoint union of two ordered triangulations, the vertices of the first part first. -/
def sum : OrderedTriangulation (X.sum Y) :=
  ⟨τ₁.toTriangulation.sum τ₂.toTriangulation, isOfClass_sum τ₁.isOfClass τ₂.isOfClass,
    (exists_sign (X := X.sum Y) _ (isOfClass_sum τ₁.isOfClass τ₂.isOfClass)).choose,
    (exists_sign (X := X.sum Y) _ (isOfClass_sum τ₁.isOfClass τ₂.isOfClass)).choose_spec⟩

end OrderedTriangulation

end DefectTQFT

end
