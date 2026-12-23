/-
Classes compatible with one graph in one bordism, after Remark 3.4 of Blanchet, Costantino, Geer
and Patureau-Mirand.
-/
import Canon.CGP.DecoratedCobordism
import Canon.Lemmas.AlgebraicTopology.RelativeForget
import Canon.Lemmas.AlgebraicTopology.RelativeMap
import Canon.Lemmas.CGP.ClosedGraph
import Canon.Lemmas.CGP.DegreeShift
import Canon.Lemmas.CGP.GraphMeridian
import Canon.Lemmas.CGP.SphereUnknot
import Canon.Lemmas.SingularCohomology.EvalLoop

/-!
# Classes compatible with one graph

Let a bordism between two decorated surfaces contain a ribbon graph.  A class of the bordism
relative to its boundary restricts to a class of the complement of the graph which vanishes on
the meridians and on the two ends, so adding it to a compatible class gives a compatible class;
conversely the difference of two compatible classes vanishes there, when no colour is a zero
module.  In the 3-sphere, whose first cohomology vanishes, the compatible class of the unknot is
unique.

* `QuantumGroup.UnrolledSl2.WeightModuleB.eq_of_hasDegree`: a module with a weight has one
  degree.
* `AlgebraicTopology.relativeCohomology.eq_zero_of_eq_univ`: a class relative to all
  points is zero.
* `CGP.CobordismGraph.boundarySet`, `CGP.CobordismGraph.restrictClass`: the restriction of a
  class of the bordism relative to its boundary.
* `CGP.DecoratedCobordism.addBoundaryClass`: adding such a class.
* `CGP.SphereUnknot.eq_of_evalLoop_meridian`: a class of the complement of the unknot is
  determined by its value on a meridian.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB Set Filter

noncomputable section

/-- A weight module with an eigenvalue of `H` is homogeneous of at most one degree. -/
theorem QuantumGroup.UnrolledSl2.WeightModuleB.eq_of_hasDegree {r : ℕ} {X : WeightModuleB r}
    (hX : ∃ μ : ℂ, Module.End.HasEigenvalue (X.obj.ρ H) μ)
    {g g' : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} (h : WeightModuleB.hasDegree r g X)
    (h' : WeightModuleB.hasDegree r g' X) : g = g' := by
  obtain ⟨μ, hμ⟩ := hX
  exact (h μ hμ).symm.trans (h' μ hμ)

/-- A class of a space relative to all its points vanishes. -/
theorem AlgebraicTopology.relativeCohomology.eq_zero_of_eq_univ {X A : Type*} [TopologicalSpace X]
    [AddCommGroup A] {U : Set X} (hU : U = univ) (c : relativeCohomology ℤ X A U 1) : c = 0 := by
  induction c using Submodule.Quotient.induction_on with
  | H φ =>
    have h0 : (φ : singularCochain X A 1) = 0 := by
      have h : (φ : singularCochain X A 1) ∈ relativeCochains ℤ X A U 1 := φ.2.1
      simp only [relativeCochains, LinearMap.mem_ker] at h
      rw [singularCochainMap_restrict_eq_zero_iff] at h
      funext σ
      exact h σ fun s => hU ▸ mem_univ _
    obtain rfl : φ = 0 := Subtype.ext h0
    exact Submodule.Quotient.mk_zero _

namespace CGP

variable {r : ℕ} [NeZero r] {S S' : DecoratedSurface r}

namespace CobordismGraph

variable {W : BordismB S.surface S'.surface} (T : CobordismGraph (S := S) (S' := S') W)

/-- The points of the two ends of the bordism, its boundary. -/
def boundarySet (_T : CobordismGraph (S := S) (S' := S') W) : Set W.carrier :=
  range W.inEnd ∪ range W.outEnd

/-- The inclusion of the complement of the graph in the bordism. -/
def complIncl : C(↥(T.support)ᶜ, W.carrier) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The base points lie in the boundary. -/
theorem mapsTo_complIncl : MapsTo T.complIncl T.basePoints T.boundarySet := by
  rintro x (⟨y, -, hy⟩ | ⟨y, -, hy⟩)
  · exact Or.inl ⟨y, hy⟩
  · exact Or.inr ⟨y, hy⟩

variable {A : Type*} [AddCommGroup A]

/-- The restriction to the complement of the graph of a class of the bordism relative to its
boundary. -/
def restrictClass (e : relativeCohomology ℤ W.carrier A T.boundarySet 1) :
    relativeCohomology ℤ ↥(T.support)ᶜ A T.basePoints 1 :=
  relativeCohomology.map ℤ A 1 T.complIncl T.mapsTo_complIncl e

/-- The restriction vanishes on the boundary of every disc of the bordism: on the image of a
circle of the domain of the embedding whose flat disc lies in the domain. -/
theorem evalLoop_restrictClass_of_isCircleImage
    (e : relativeCohomology ℤ W.carrier A T.boundarySet 1) {h : T.nhd.Nonempty}
    {p u v : ℝ × ℝ × ℝ} (hn : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → p + a • u + b • v ∈ T.nhd)
    {y : ↥(T.support)ᶜ} {γ : Path y y} (hγ : T.IsCircleImage h p u v γ) :
    relativeCohomology.evalLoop ℤ A T.basePoints γ (T.restrictClass e) = 0 := by
  rw [restrictClass, relativeCohomology.evalLoop_map]
  have hm : ∀ q : unitInterval × unitInterval,
      p + ((1 - (q.1 : ℝ)) * Real.cos (2 * Real.pi * q.2)) • u +
        ((1 - (q.1 : ℝ)) * Real.sin (2 * Real.pi * q.2)) • v ∈ T.nhd := fun q => by
    refine hn _ _ ?_
    have h1 : (1 - (q.1 : ℝ)) ^ 2 ≤ 1 := by nlinarith [q.1.2.1, q.1.2.2]
    calc _ = (1 - (q.1 : ℝ)) ^ 2 *
          (Real.cos (2 * Real.pi * q.2) ^ 2 + Real.sin (2 * Real.pi * q.2) ^ 2) := by ring
      _ ≤ 1 := by rw [Real.cos_sq_add_sin_sq, mul_one]; exact h1
  let K : C(unitInterval × unitInterval, W.carrier) :=
    ⟨fun q => T.chart h (p + ((1 - (q.1 : ℝ)) * Real.cos (2 * Real.pi * q.2)) • u +
        ((1 - (q.1 : ℝ)) * Real.sin (2 * Real.pi * q.2)) • v),
      (T.contMDiffOn_chart h).continuousOn.comp_continuous (by fun_prop) hm⟩
  rw [relativeCohomology.evalLoop_eq_of_freeHomotopy T.boundarySet K
    (fun τ => by simp [K]) (γ.map T.complIncl.continuous) (Path.refl (T.chart h p))
    (fun t => (hγ t).trans (by simp [K])) (fun t => by simp [K]) e,
    relativeCohomology.evalLoop_refl]

/-- The restriction vanishes on the incoming end. -/
theorem map_restrictClass_inEnd (e : relativeCohomology ℤ W.carrier A T.boundarySet 1)
    {P : Set S.surface.carrier} {B₀ : Set ↥Pᶜ} (ι : C(↥Pᶜ, ↥(T.support)ᶜ))
    (hι : MapsTo ι B₀ T.basePoints) (h : ∀ x, (ι x : W.carrier) = W.inEnd x) :
    relativeCohomology.map ℤ A 1 ι hι (T.restrictClass e) = 0 := by
  have hU : MapsTo (T.complIncl.comp ι) univ T.boundarySet :=
    fun x _ => Or.inl ⟨x, (h x).symm⟩
  have h0 : relativeCohomology.map ℤ A 1 (T.complIncl.comp ι) hU e = 0 :=
    relativeCohomology.eq_zero_of_eq_univ rfl _
  have e2 := relativeCohomology.map_map (R := ℤ) (A := A) 1 (T.complIncl.comp ι)
    (ContinuousMap.id ↥Pᶜ) hU (fun x (_ : x ∈ B₀) => mem_univ x) e
  rw [h0, map_zero] at e2
  rw [restrictClass, relativeCohomology.map_map]
  exact (e2 fun x hx => hU (mem_univ x)).symm

/-- The restriction vanishes on the outgoing end. -/
theorem map_restrictClass_outEnd (e : relativeCohomology ℤ W.carrier A T.boundarySet 1)
    {P : Set S'.surface.carrier} {B₀ : Set ↥Pᶜ} (ι : C(↥Pᶜ, ↥(T.support)ᶜ))
    (hι : MapsTo ι B₀ T.basePoints) (h : ∀ x, (ι x : W.carrier) = W.outEnd x) :
    relativeCohomology.map ℤ A 1 ι hι (T.restrictClass e) = 0 := by
  have hU : MapsTo (T.complIncl.comp ι) univ T.boundarySet :=
    fun x _ => Or.inr ⟨x, (h x).symm⟩
  have h0 : relativeCohomology.map ℤ A 1 (T.complIncl.comp ι) hU e = 0 :=
    relativeCohomology.eq_zero_of_eq_univ rfl _
  have e2 := relativeCohomology.map_map (R := ℤ) (A := A) 1 (T.complIncl.comp ι)
    (ContinuousMap.id ↥Pᶜ) hU (fun x (_ : x ∈ B₀) => mem_univ x) e
  rw [h0, map_zero] at e2
  rw [restrictClass, relativeCohomology.map_map]
  exact (e2 fun x hx => hU (mem_univ x)).symm

end CobordismGraph

namespace DecoratedCobordism

/-- A decorated cobordism with its class changed by the restriction of a class of the manifold
relative to its boundary, when every component meets the incoming end, so that admissibility
asks nothing. -/
def addBoundaryClass (M : DecoratedCobordism S S')
    (hcomp : ∀ x : M.toBordismB.carrier,
      ¬ Disjoint (connectedComponent x) (range M.toBordismB.inEnd))
    (e : relativeCohomology ℤ M.toBordismB.carrier (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      M.graph.boundarySet 1) : DecoratedCobordism S S' where
  toBordismB := M.toBordismB
  graph := M.graph
  cohomologyClass := M.cohomologyClass + M.graph.restrictClass e
  restrict_in := by
    obtain ⟨ι, hι, hιf, hc⟩ := M.restrict_in
    exact ⟨ι, hι, hιf, by rw [map_add, hc, M.graph.map_restrictClass_inEnd e ι hι hιf, add_zero]⟩
  restrict_out := by
    obtain ⟨ι, hι, hιf, hc⟩ := M.restrict_out
    exact ⟨ι, hι, hιf, by rw [map_add, hc, M.graph.map_restrictClass_outEnd e ι hι hιf, add_zero]⟩
  compatible := fun ρ => by
    obtain ⟨h, p, u, v, y, γ, hd, hn, hγ, hdeg⟩ := M.compatible ρ
    exact ⟨h, p, u, v, y, γ, hd, hn, hγ, by
      rwa [map_add, M.graph.evalLoop_restrictClass_of_isCircleImage e hn hγ, add_zero]⟩
  weight := M.weight
  admissible := fun x hx => absurd hx (hcomp x)

end DecoratedCobordism

namespace SphereUnknot

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A : Type*} [AddCommGroup A]

/-- A class of the complement of the round annulus which vanishes on a meridian vanishes on every
loop: the class of a meridian generates the fundamental group. -/
theorem evalLoop_eq_zero_of_meridian (X : C) (d : Bool)
    (w : singularCohomologyB ℤ ↥((roundGraph X d).support)ᶜ A 1)
    {edge : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {μ : C(Circle, ↥((roundGraph X d).support)ᶜ)} (hμ : (roundGraph X d).IsMeridian edge μ)
    (h : singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop μ) w = 0)
    {z : ↥((roundGraph X d).support)ᶜ} (δ : Path z z) :
    singularCohomologyB.evalLoop ℤ A δ w = 0 := by
  have := pathConnectedSpace_compl_roundGraph X d
  rw [singularCohomologyB.evalLoop_eq_equivHom (μ 1) w (FundamentalGroup.circleLoop μ)
    (Path.refl (μ 1))] at h
  rw [singularCohomologyB.evalLoop_eq_equivHom (μ 1) w δ (PathConnectedSpace.somePath z (μ 1))]
  generalize hm : FundamentalGroup.fundamentalGroupMulEquivOfPath (Path.refl (μ 1))
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop μ))) = m
    at h
  generalize FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath z (μ 1))
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) = g
  set Φ := Sphere3.groupEquivOfEq (roundGraph_support X d) (μ 1)
  have hm' : Φ m = Multiplicative.ofAdd (roundSign d) := by
    rw [← hm, Sphere3.groupEquivOfEq_transport]
    exact groupEquivOfEq_circleLoop_of_isMeridian X d edge μ hμ
  have hg : g = m ^ (roundSign d * Multiplicative.toAdd (Φ g)) := by
    refine Φ.injective ?_
    rw [map_zpow, hm', ← ofAdd_zsmul, smul_eq_mul]
    refine (congrArg Multiplicative.ofAdd (?_ : Multiplicative.toAdd (Φ g) = _))
    cases d <;> simp [roundSign]
  rw [hg, ofMul_zpow, map_zsmul, h, smul_zero]

/-- **The cohomology of the complement of the unknot is given by a meridian**: two classes of the
complement of the great circle relative to no point with the same value on one meridian loop are
equal. -/
theorem eq_of_evalLoop_meridian (X : C) (d : Bool) {P : Set Carrier} (hP : P = circle)
    {B₀ : Set ↥Pᶜ} (hB : B₀ = ∅) {c c' : relativeCohomology ℤ ↥Pᶜ A B₀ 1} {y : ↥Pᶜ}
    {γ : Path y y} (hγ : IsMeridianLoop X d γ)
    (h : relativeCohomology.evalLoop ℤ A B₀ γ c = relativeCohomology.evalLoop ℤ A B₀ γ c') :
    c = c' := by
  obtain ⟨_, μ, hμ, hγμ⟩ := hγ.exists_isMeridian hP
  have hmaps : MapsTo (toCompl hP X d) (∅ : Set ↥((roundGraph X d).support)ᶜ) B₀ :=
    fun _ hx => (notMem_empty _ hx).elim
  refine relativeCohomology.eq_of_evalLoop_eq ℤ A B₀
    (by rw [hB]; exact fun x hx => (notMem_empty x hx).elim) c c' fun x δ => ?_
  have key : ∀ {z : ↥((roundGraph X d).support)ᶜ} (q : Path z z) {z' : ↥Pᶜ} (q' : Path z' z'),
      (∀ t, q' t = toCompl hP X d (q t)) → relativeCohomology.evalLoop ℤ A B₀ q' (c - c') =
        singularCohomologyB.evalLoop ℤ A q (relativeCohomology.forget ℤ _ A ∅ 1
          (relativeCohomology.map ℤ A 1 (toCompl hP X d) hmaps (c - c'))) := by
    intro z q z' q' hq
    rw [singularCohomologyB.evalLoop_forget, relativeCohomology.evalLoop_map]
    exact relativeCohomology.evalLoop_congr B₀ q' _ hq _
  have h0 : singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop μ)
      (relativeCohomology.forget ℤ _ A ∅ 1
        (relativeCohomology.map ℤ A 1 (toCompl hP X d) hmaps (c - c'))) = 0 := by
    rw [← key _ γ hγμ, map_sub, h, sub_self]
  have hδ := key (δ.map (ofCompl hP X d).continuous) δ fun t =>
    (Subtype.ext (toHalf.apply_symm_apply (δ t).1)).symm
  rw [evalLoop_eq_zero_of_meridian X d _ hμ h0, map_sub, sub_eq_zero] at hδ
  exact hδ

end SphereUnknot

end CGP
