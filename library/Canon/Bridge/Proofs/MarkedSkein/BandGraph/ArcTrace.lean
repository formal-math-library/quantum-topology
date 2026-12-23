/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.ArcTrace.FlipChain
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.EdgeIsotopy
import Canon.Lemmas.Cluster.Farey.TaggedVariable
import Canon.Lemmas.MarkedSurface.SnakeGraph.RealisationChart
import Canon.Other.Proofs.Lemmas.Skein.MarkedSpecialization

/-!
# The values of arcs in a smooth model are lengths of pairs of cusps

Let a smooth model of a surface contain the edges of a triangulation, and let a ring homomorphism
of the classical skein algebra of the model give these edges the values of a function of pairs of
cusps with the Ptolemy relation.  Then it gives every simple arc of the model the value at its
pair of cusps.  For the variables of a cusp model without coefficients these are the lambda
lengths.

## Main results

* `Canon.IdealTriangulation.isArcModel_of_image_eq`: the model of the given triangulation.
* `Canon.IdealTriangulation.image_edge_eq_closure`: closed edges from open ones.
* `Canon.MarkedSurface.apply_mk_eq_of_hasCuspPair`: the values of arcs.
* `Cluster.Farey.CuspModel.isPtolemyFunction_pairVar`: the variables satisfy the Ptolemy relation.
* `Canon.MarkedSurface.apply_mk_eq_clusterVar`: the values of arcs are lambda lengths.
* `Cluster.Farey.exists_evaluation_coefficientFree`: the evaluation without coefficients.
-/

noncomputable section

open Set Filter FareySet FareySet.IdealTriangulation
open scoped Topology Manifold

namespace Canon

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [T2Space S] [CompactSpace S] {M : Finset S}
  {G C E ι : Type*} [Group G] [CircularOrder C] [MulAction G C] [TopologicalSpace E]
  [MulAction G E] [SimplyConnectedSpace E] {p : E → {x : S // x ∉ (↑M : Set S)}}
  {cusp : C → Filter E} {X : MarkedSurface} {h : X.carrier ≃ₜ S} {K : Type*} [Field K]
  {lam : Sym2 C → K}

omit [T2Space S] [CompactSpace S] in
/-- A homeomorphism carries exactly the boundary points to boundary points. -/
lemma apply_mem_boundary_iff (h : X.carrier ≃ₜ S) (x : X.carrier) :
    h x ∈ (𝓡∂ 2).boundary S ↔ x ∈ X.boundary := by
  rw [← TopManifold.boundary_eq_modelBoundary, MarkedSurface.boundary,
    ← TopManifold.boundary_eq_modelBoundary]
  exact TopManifold.mem_boundary_iff_of_isOpenEmbedding h.isOpenEmbedding x

namespace IdealTriangulation

open Canon.MarkedSurface

omit [T2Space S] [CompactSpace S] [CircularOrder C] [SimplyConnectedSpace E] in
/-- An interior edge of a model has a pair of cusps in the universal cover. -/
lemma hasCuspPair_edge (hM : h '' (X.marked : Set X.carrier) = ↑M) {U : IdealTriangulation X}
    {k : Fin U.numEdges} (hk : (U.edge k).IsInterior) {u : Ioo (0 : ℝ) 1 → E} {a b : C}
    (hu : IsLiftedArc p cusp (fun t : unitInterval => h (U.edge k t)) u a b) :
    _root_.MarkedSurface.HasCuspPair p cusp (h '' (U.edge k).image) s(a, b) := by
  have hin : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → (t : ℝ) ∈ Ioo (0 : ℝ) 1 := fun t h0 h1 =>
    ⟨lt_of_le_of_ne t.2.1 fun q => h0 (Subtype.ext q.symm),
      lt_of_le_of_ne t.2.2 fun q => h1 (Subtype.ext q)⟩
  have hno : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → U.edge k t ∉ X.marked := fun t h0 h1 =>
    (U.edge k).notMem_marked _ (hin t h0 h1)
  refine ⟨_, h.continuous.comp (continuousOn_iff_continuous_domRestrict.1 (U.edge k).continuousOn),
    ?_, (apply_mem_iff_of_image_marked hM _).2 (U.edge k).zero_mem,
    (apply_mem_iff_of_image_marked hM _).2 (U.edge k).one_mem, fun x y q => ?_,
    fun t h0 h1 => ⟨fun hm => hno t h0 h1 ((apply_mem_iff_of_image_marked hM _).1 hm),
      fun hbd => ?_⟩, u, a, b, hu, rfl⟩
  · rw [IdealArc.image, image_image, image_eq_range]
    rfl
  · have q' : U.edge k x = U.edge k y := h.injective q
    by_cases x0 : x = 0
    · subst x0
      by_cases y0 : y = 0
      · exact .inl y0.symm
      by_cases y1 : y = 1
      · exact .inr (.inl ⟨rfl, y1⟩)
      exact absurd ((congrArg (· ∈ X.marked) q').mp (U.edge k).zero_mem) (hno y y0 y1)
    by_cases x1 : x = 1
    · subst x1
      by_cases y0 : y = 0
      · exact .inr (.inr ⟨rfl, y0⟩)
      by_cases y1 : y = 1
      · exact .inl y1.symm
      exact absurd ((congrArg (· ∈ X.marked) q').mp (U.edge k).one_mem) (hno y y0 y1)
    by_cases y0 : y = 0
    · subst y0
      exact absurd ((congrArg (· ∈ X.marked) q').mpr (U.edge k).zero_mem) (hno x x0 x1)
    by_cases y1 : y = 1
    · subst y1
      exact absurd ((congrArg (· ∈ X.marked) q').mpr (U.edge k).one_mem) (hno x x0 x1)
    exact .inl (Subtype.ext ((U.edge k).injOn (hin x x0 x1) (hin y y0 y1) q'))
  · exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (hk (mem_image_of_mem _ (hin t h0 h1))) ((apply_mem_boundary_iff h _).1 hbd)

omit [ChartedSpace (EuclideanHalfSpace 2) S] [CompactSpace S] [T2Space S] in
/-- A homeomorphism that carries an open edge onto a set carries the edge onto its closure. -/
lemma image_edge_eq_closure {U : IdealTriangulation X} {k : Fin U.numEdges} {A : Set S}
    (hA : h '' (U.edge k).inner = A) : h '' (U.edge k).image = closure A := by
  rw [← hA, ← h.image_closure, IdealArc.image, IdealArc.inner,
    image_Icc_eq_closure_image_Ioo (U.edge k).continuousOn]

/-- **The model of the given triangulation.**  A triangulation of the model whose edges go onto
the edges of the triangulation beneath one on the Farey set has its pairs of cusps and, if it has
its values, is a model of it. -/
theorem isArcModel_of_image_eq (hM : h '' (X.marked : Set X.carrier) = ↑M)
    {L : FareySet.IdealTriangulation G p cusp ι} {n : ℕ}
    {T₀ : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} (Fin n) ι}
    {π : C × C × C → Fin n × Fin 3} (hπ : IsCornerMap G L.label T₀.side π)
    (hL : HasFaceLifts p cusp L.label T₀ π) {U : IdealTriangulation X}
    (σ : ι ≃ Fin U.numEdges)
    (hσ : ∀ e, h '' (U.edge (σ e)).image = closure (Subtype.val '' T₀.edgeSet e))
    {Θ : MullerAlgebra X ℤ 1 →+* K}
    (hval : ∀ e D, U.IsEdgeLink (σ e) D → ∀ s, L.label s = some e →
      Θ (MullerAlgebra.mk ℤ 1 D) = lam s) :
    IsArcModel h Θ lam L U σ := by
  intro e
  obtain ⟨f, k, rfl⟩ := T₀.side_surjective e
  obtain ⟨v, x, y, hc, hvx⟩ := hπ.surj (f, k)
  obtain ⟨γ, hγ, hr, h0, h1, hinj, hγu⟩ := T₀.exists_path_closure_edgeArc M.finite_toSet f k
  refine ⟨fun hi => (U.edge _).isInterior_or_isBoundary.resolve_right fun hbd => ?_, ?_⟩
  · -- an inner edge is not on the boundary
    have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    obtain ⟨t, ht⟩ : h (U.edge (σ (T₀.side f k)) (1 / 2 : ℝ)) ∈ range γ := by
      rw [hr, ← hσ]
      exact mem_image_of_mem h (mem_image_of_mem _ (Ioo_subset_Icc_self hhalf))
    have hnot : γ t ∉ M := fun hm => (U.edge _).notMem_marked _ hhalf
      ((apply_mem_iff_of_image_marked hM _).1 (ht ▸ hm))
    have n0 : t ≠ 0 := fun q => hnot (q ▸ h0)
    have n1 : t ≠ 1 := fun q => hnot (q ▸ h1)
    have hnb : γ t ∉ (𝓡∂ 2).boundary S := by
      rw [hγu t n0 n1]
      exact T₀.notMem_boundary_of_mem_edgeSet M.finite_toSet
        (fun hb => (_root_.MarkedSurface.isBoundaryEdge_iff_not_isInnerEdge L hπ _).1 hb hi)
        (range_edgeArc T₀ f k ▸ mem_range_self _)
    rw [ht, apply_mem_boundary_iff] at hnb
    exact hnb (hbd (mem_image_of_mem _ hhalf))
  · obtain ⟨u₀, hu₀c, hu₀p, hu₀0, hu₀1⟩ := L.exists_lift_edgeArc hL hc
    rw [hvx] at hu₀p
    have hu₀ : IsLiftedArc p cusp γ u₀ v x :=
      ⟨hu₀c, fun t => by
        rw [hu₀p, hγu _ (toUnitInterval_ne_zero t) (toUnitInterval_ne_one t)]
        rfl, hu₀0, hu₀1⟩
    set e' := U.edge (σ (T₀.side f k))
    have hmem : ∀ {z}, z ∈ X.marked → h z ∈ M := fun hz =>
      (apply_mem_iff_of_image_marked hM _).2 hz
    have hint : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → h (e' t) ∉ M := fun t n0 n1 hm => by
      obtain ⟨s, rfl⟩ := exists_toUnitInterval_eq n0 n1
      exact e'.notMem_marked _ s.2 ((apply_mem_iff_of_image_marked hM _).1 hm)
    let t₀ : Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    obtain ⟨z, hz⟩ := L.isQuotientCoveringMap.surjective
      ⟨h (e' (toUnitInterval t₀)), hint _ (toUnitInterval_ne_zero t₀) (toUnitInterval_ne_one t₀)⟩
    have hc' : Continuous fun t : unitInterval => h (e' t) :=
      h.continuous.comp (continuousOn_iff_continuous_domRestrict.1 e'.continuousOn)
    obtain ⟨u, a, b, -, hu⟩ := L.exists_isLiftedArc (γ := fun t : unitInterval => h (e' t)) hc'
      (hmem e'.zero_mem) (hmem e'.one_mem) hint t₀ z (congrArg Subtype.val hz)
    obtain ⟨g, hg⟩ := L.exists_smul_eq_of_range_eq M.finite_toSet hγ hc' h0 h1 (hmem e'.zero_mem)
      (hmem e'.one_mem) (_root_.MarkedSurface.eq_of_apply_toUnitInterval_eq hinj)
      (fun s t q => Subtype.ext (e'.injOn s.2 t.2 (h.injective q)))
      (by
        rw [hr, ← hσ, IdealArc.image, image_image, image_eq_range]) hu₀ hu
    have hlab : L.label s(a, b) = some (T₀.side f k) := by
      rw [← hg, L.label_smul_mk, hπ.label_eq v x y hc, hvx]
    exact ⟨u, a, b, hu, hlab, fun D hD => hval _ D hD _ hlab⟩

end IdealTriangulation

namespace MarkedSurface

open IdealTriangulation

/-- **The values of arcs.**  A ring homomorphism with the values of a function with the Ptolemy
relation on the edges of a triangulation of the model has the value at the pair of cusps on every
simple arc. -/
theorem apply_mk_eq_of_hasCuspPair (hb : X.BoundaryMarked)
    (hM : h '' (X.marked : Set X.carrier) = ↑M) {L : FareySet.IdealTriangulation G p cusp ι}
    (hlam : IsPtolemyFunction G lam) (Θ : ClassicalSkeinAlgebra X →+* K)
    {U : IdealTriangulation X} {τ : ι ≃ Fin U.numEdges}
    (hU : ∀ (ψ : MullerAlgebra X ℤ 1 →+* ClassicalSkeinAlgebra X),
      (∀ D, ψ (MullerAlgebra.mk ℤ 1 D) = ClassicalSkeinAlgebra.mk D.toCurveDiagram) →
      IsArcModel h (Θ.comp ψ) lam L U τ)
    {D : CurveDiagram X} (hn : D.numCurves = 1) (harc : ∀ j, D.isArc j = true)
    (hD : D.IsCrossingless) {s : Sym2 C}
    (hs : _root_.MarkedSurface.HasCuspPair p cusp (h '' D.image) s) (hin : IsInnerPair s)
    (hsim : IsSimplePair G s) :
    Θ (ClassicalSkeinAlgebra.mk D) = lam s := by
  obtain ⟨ψ, -, hψ⟩ := MullerAlgebra.exists_forget X (1 : ℤˣ) (RingHom.id ℤ) rfl
  induction s using Sym2.ind with
  | _ a b =>
  have := L.isFareyAction
  have hab : a ≠ b := fun q => hsim.1 (Sym2.mk_isDiag_iff.2 q)
  obtain ⟨V, hV, hedge, -⟩ := L.exists_reflTransGen_isEdge hab fun g => hsim.2 g
  obtain ⟨U', τ', hU'⟩ := (hU ψ hψ).exists_of_reflTransGen hlam hb hM hV
  obtain ⟨j, hj⟩ := V.isEdge_iff_exists.1 hedge
  have hji : V.IsInnerEdge j := (V.isInnerPair_iff hj).1 hin
  obtain ⟨hint, u, a', b', hu, hlab, hval⟩ := hU' j
  obtain ⟨g, hg⟩ := V.exists_smul_eq _ _ j hlab hj
  obtain ⟨n, T₁, π, hπ, hL₁⟩ := _root_.MarkedSurface.exists_surface_hasFaceLifts V
  -- the arc is isotopic to the edge
  have hiso : _root_.MarkedSurface.AmbientIsotopic (↑M) (h '' D.image)
      (h '' (U'.edge (τ' j)).image) :=
    _root_.MarkedSurface.exists_isotopy_trans
      (_root_.MarkedSurface.ambientIsotopic_closure_edgeSet V hπ hL₁ hs hj hji)
      (_root_.MarkedSurface.exists_isotopy_symm
        (_root_.MarkedSurface.ambientIsotopic_closure_edgeSet V hπ hL₁
          (hasCuspPair_edge hM (hint hji) hu) hlab hji))
  have hlink : U'.IsEdgeLink (τ' j) hD.flatLink :=
    isEdgeLink_flatLink_of_ambientIsotopic hM hn harc hD hiso
  have := hval _ hlink
  rw [RingHom.comp_apply, hψ] at this
  rw [← hg]
  exact this.trans (hlam.map_smul g fun hd => by
    rw [V.label_eq_none_of_isDiag _ hd] at hlab
    exact Option.some_ne_none j hlab.symm).symm

end MarkedSurface

end Canon

namespace Cluster.Farey

open ClusterAlgebra Cluster.Farey

variable {D L : Type*} [Field L] [Finite D] {H : Chart D L} {G C ι : Type*} [Group G]
  [CircularOrder C] [MulAction G C] {label : Sym2 C → Option ι} {π : C × C × C → D}
  {P F : Type*} [CoefficientSemifield P] [Field F]

/-- **The variables of plain pairs satisfy the Ptolemy relation** when all coefficients are
one. -/
theorem CuspModel.isPtolemyFunction_pairVar (M : CuspModel H G label π) (E : H.Evaluation P F)
    (hP : ∀ a : P, a = 1) :
    Canon.MarkedSurface.IsPtolemyFunction G (M.pairVar E (∅ : Set (CuspOrbit C G))) := by
  have hmark : ∀ c : C, mark (∅ : Set (CuspOrbit C G)) c = (c, false) := fun c => by simp [mark]
  refine ⟨fun g s hs => (M.pairVar_eq_of_mk_eq E ∅ hs (Quotient.sound ⟨g, rfl⟩)).symm,
    fun {s} hs => ?_, fun {a b c d} h1 h2 => ?_⟩
  · induction s using Sym2.ind with
    | _ x y =>
      rw [M.pairVar_mk, hmark, hmark]
      exact div_ne_zero (E.toF_ne_zero (H.length_mem
        (M.apart (p := (x, false)) (q := (y, false)) (by simpa using hs)))) (E.coeff_ne_zero _)
  · simp only [M.pairVar_mk, hmark]
    rw [M.clusterVar_mul_clusterVar E (p := (a, false)) (q := (b, false)) (r := (c, false))
        (s := (d, false)) h1 h2, hP (M.coefficient E _ _ _ _), hP (1 + 1), map_one, one_mul,
      div_one]

open Classical in
/-- **The evaluation without coefficients.**  For a family that is algebraically independent over
the integers, the chart of a triangulation with a label on every edge has an evaluation over the
semifield on no generators with these values. -/
theorem exists_evaluation_coefficientFree {Fc κ : Type*} [Finite Fc] {side : Fc → Fin 3 → κ}
    (hs : Surface.SideLeTwo side) {w : κ → F} (hw : AlgebraicIndependent ℤ w) :
    ∃ E : (sideChart hs (some : κ → Option κ)).Evaluation (TropicalSemifield Empty) F,
      (∀ d, E.normalized ((sideChart hs (some : κ → Option κ)).x d) = w (side d.1 d.2)) ∧
        ∀ d, E.toP ((sideChart hs (some : κ → Option κ)).y d) = 1 := by
  let φ : MonoidAlgebra ℤ (TropicalSemifield Empty) ≃+* ℤ :=
    MonoidAlgebra.uniqueRingEquiv (TropicalSemifield Empty)
  let := ((Int.castRingHom F).comp φ.toRingHom).toAlgebra
  have hx : AlgebraicIndependent (MonoidAlgebra ℤ (TropicalSemifield Empty)) w := by
    rw [algebraicIndependent_iff_injective_aeval] at hw ⊢
    have key : ∀ q, MvPolynomial.aeval w q =
        MvPolynomial.aeval (R := ℤ) w (MvPolynomial.map φ.toRingHom q) := fun q => by
      rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
      congr 1
    exact fun q r hqr => MvPolynomial.map_injective φ.toRingHom φ.injective
      (hw ((key q).symm.trans (hqr.trans (key r))))
  refine ⟨Chart.Evaluation.ofCluster FareySet.Development.next (partner side)
    FareySet.Development.next_next_next (partner_partner hs) (fun a => some (side a.1 a.2))
    (fun a => congrArg some (side_partner a)) (fun _ => 1) hx, fun d => ?_, fun d => ?_⟩
  · exact Chart.Evaluation.normalized_x_ofCluster _ _ _ _ _ _ _ _ rfl
  · exact Chart.Evaluation.toP_y_ofCluster _ _ _ _ _ _ _ _ d

end Cluster.Farey

namespace Canon.MarkedSurface

open Cluster.Farey ClusterAlgebra

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [T2Space S] [CompactSpace S] {M : Finset S}
  {G C E ι : Type*} [Group G] [CircularOrder C] [MulAction G C] [TopologicalSpace E]
  [MulAction G E] [SimplyConnectedSpace E] {p : E → {x : S // x ∉ (↑M : Set S)}}
  {cusp : C → Filter E} {X : MarkedSurface} {K P : Type*} [Field K] [CoefficientSemifield P]

/-- **The values of arcs are lambda lengths.**  Let the edges of a triangulation of the model go
onto those of a triangulation `T₀` with a lift, and let a ring homomorphism of the classical
skein algebra of the model give them the values `w`.  Then it gives every arc the lambda length
of its pair of cusps in the variables `w`, with trivial coefficients. -/
theorem apply_mk_eq_clusterVar (hb : X.BoundaryMarked) {h : X.carrier ≃ₜ S}
    (hM : h '' (X.marked : Set X.carrier) = ↑M) (L : FareySet.IdealTriangulation G p cusp ι)
    {n : ℕ} {T₀ : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} (Fin n) ι}
    {π : C × C × C → Fin n × Fin 3} (hπ : IsCornerMap G L.label T₀.side π)
    (hL : HasFaceLifts p cusp L.label T₀ π) {U : Canon.IdealTriangulation X}
    (σ : ι ≃ Fin U.numEdges)
    (hσ : ∀ e, h '' (U.edge (σ e)).image = closure (Subtype.val '' T₀.edgeSet e))
    (Θ : ClassicalSkeinAlgebra X →+* K) {w : ι → K}
    (hw : ∀ e D, U.IsEdgeLink (σ e) D → Θ (ClassicalSkeinAlgebra.mk D.toCurveDiagram) = w e)
    (Mod : CuspModel (sideChart T₀.side_le_two (some : ι → Option ι)) G L.label π)
    (Ev : (sideChart T₀.side_le_two (some : ι → Option ι)).Evaluation P K)
    (hP : ∀ a : P, a = 1)
    (hx : ∀ d, Ev.normalized ((sideChart T₀.side_le_two (some : ι → Option ι)).x d) =
      w (T₀.side d.1 d.2))
    {D : CurveDiagram X} (hn : D.numCurves = 1) (harc : ∀ j, D.isArc j = true)
    (hD : D.IsCrossingless) {γ : _root_.MarkedSurface.Arc (𝓡∂ 2) M}
    (hγ : γ.IsRepresentative (h '' D.image)) {a b : C} {hin : IsInnerPair s(a, b)}
    {hsim : IsSimplePair G s(a, b)}
    (horb : _root_.MarkedSurface.arcOrbit L γ = ArcOrbit.mk s(a, b) hin hsim) :
    Θ (ClassicalSkeinAlgebra.mk D) = Mod.clusterVar Ev (a, false) (b, false) := by
  have hlam := Mod.isPtolemyFunction_pairVar Ev hP
  have hT : IsLabelling G L.label := ⟨L.label_smul, L.exists_smul_eq, L.label_eq_none_of_isDiag,
    L.not_crosses, L.finite_crosses, L.exists_crosses, L.exists_three⟩
  have hmark : ∀ c : C, mark (∅ : Set (CuspOrbit C G)) c = (c, false) := fun c => by simp [mark]
  have hcorner : ∀ {v x y : C}, IsCorner L.label v x y → ∀ {j}, L.label s(v, x) = some j →
      Mod.clusterVar Ev (v, false) (x, false) = w j := fun {v x y} hc {j} hj => by
    rw [Mod.clusterVar_side Ev hc, hx]
    exact congrArg w (Option.some_injective _ ((hπ.label_eq v x y hc).symm.trans hj))
  obtain ⟨hX, -⟩ := id hγ
  obtain ⟨t, ht, -, -⟩ := _root_.MarkedSurface.exists_hasCuspPair_of_isSimpleArcCurve L hX
  obtain ⟨hti, hts, hta⟩ := _root_.MarkedSurface.arcOrbit_eq_mk L hγ ht
  obtain ⟨g, hg⟩ := ArcOrbit.mk_eq_mk_iff.1 (hta.symm.trans horb)
  have := apply_mk_eq_of_hasCuspPair hb hM hlam Θ (τ := σ)
    (fun ψ hψ => IdealTriangulation.isArcModel_of_image_eq hM hπ hL σ hσ fun e D hD' s hs => by
      rw [RingHom.comp_apply, hψ, hw e D hD']
      induction s using Sym2.ind with
      | _ v x =>
        rw [Mod.pairVar_mk, hmark, hmark]
        obtain ⟨z, hz | hz⟩ := hT.exists_isCorner_of_isSome (a := v) (b := x) (by rw [hs]; rfl)
        · exact (hcorner hz hs).symm
        · rw [← Mod.clusterVar_comm Ev]
          exact (hcorner hz (by rwa [Sym2.eq_swap])).symm)
    hn harc hD (hg ▸ ht.map L g) hin hsim
  rwa [Mod.pairVar_mk, hmark, hmark] at this

end Canon.MarkedSurface

end
