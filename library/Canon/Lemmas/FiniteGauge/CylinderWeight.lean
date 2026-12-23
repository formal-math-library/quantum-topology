/-
The weight of a principal bundle on an oriented triangulated cylinder as a ratio of
transgression phases.
-/
import Canon.FiniteGauge.Cylinder
import Canon.Lemmas.FiniteGauge.CharClassNaturality
import Canon.Lemmas.FiniteGauge.SectionsColouring
import Canon.Lemmas.Triangulation.HomologyVanishing

/-!
# The weight of a bundle on a triangulated cylinder

Let `T` be a triangulation of a space `X` without simplices of dimension greater than `2`,
oriented by `o`, let `C` be a triangulated cylinder over `T` with an orientation `ε`, and let
`ω` be a `3`-cocycle of a group `Γ` with values in the circle.  A principal `Γ`-bundle `Q` over
the cylinder `X × [0, 1]` with points over the vertices of `C` has a flat colouring, and the
weight of this colouring in the state sum of the cylinder is the transgression phase between
the points over the bottom end and the points over the top end, when `Q` is the pull-back of a
bundle `P` over `X`.

The weight is the value of the cochain of `Q` on the chain `∑ ε(Δ) • Δ` of the cylinder.  This
cochain is the pull-back of the cochain of `P` plus the coboundary of a prism cochain.  The
pull-back gives nothing: the chain of the cylinder projects to a `3`-cycle of `X`, which is a
boundary since the homology of `X` vanishes above the dimension of `T`.  By Stokes' formula the
coboundary gives the values of the prism cochain on the top end minus those on the bottom end,
and these are the transgression phases.

## Main results

* `TriangulationB.Cylinder.Orientation.sum_zsmul_sum_face`: Stokes' formula on an oriented
  triangulated cylinder, for functions on the simplices.
* `TriangulationB.Cylinder.Orientation.sum_zsmul_singularCoboundary`: the same for singular
  cochains.
* `TriangulationB.Cylinder.Orientation.sum_zsmul_cocycle_map_fst`: a singular cocycle of the base
  vanishes on the projection of the chain of the cylinder.
* `TriangulationB.Cylinder.Orientation.weight_colouring_mul_transgressionPhase`: the weight of
  the flat colouring of a bundle on the cylinder, times the transgression phase from a choice of
  points to the points over the bottom end, is the transgression phase from that choice to the
  points over the top end.
-/

universe u v w

open CategoryTheory Simplicial Opposite AlgebraicTopology

namespace TriangulationB

namespace Cylinder

variable {X : Type u} [TopologicalSpace X] {T : TriangulationB X} {d : ℕ}

/-- The projection of the cylinder to its base carries the top copy of a simplex of the base,
as a singular simplex, to the simplex. -/
theorem map_fst_toSSet_top (C : T.Cylinder) (s : T.Simplex d) :
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.fst : C(X × unitInterval, X)))).app
      (op ⦋d⦌) (s.map C.top C.top_mem).toSSet = s.toSSet := by
  refine SingularSimplex.ext_toMap fun z => ?_
  rw [SingularSimplex.toMap_map]
  change (SingularSimplex.toMap (SingularSimplex.ofMap (s.map C.top C.top_mem).toSingular) z).1 =
    SingularSimplex.toMap (SingularSimplex.ofMap s.toSingular) z
  rw [SingularSimplex.toMap_ofMap, SingularSimplex.toMap_ofMap, C.toSingular_top]

/-- The projection of the cylinder to its base carries the bottom copy of a simplex of the
base, as a singular simplex, to the simplex. -/
theorem map_fst_toSSet_bottom (C : T.Cylinder) (s : T.Simplex d) :
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.fst : C(X × unitInterval, X)))).app
      (op ⦋d⦌) (s.map C.bottom C.bottom_mem).toSSet = s.toSSet := by
  refine SingularSimplex.ext_toMap fun z => ?_
  rw [SingularSimplex.toMap_map]
  change (SingularSimplex.toMap
    (SingularSimplex.ofMap (s.map C.bottom C.bottom_mem).toSingular) z).1 =
    SingularSimplex.toMap (SingularSimplex.ofMap s.toSingular) z
  rw [SingularSimplex.toMap_ofMap, SingularSimplex.toMap_ofMap, C.toSingular_bottom]

/-- **Stokes' formula on an oriented triangulated cylinder**, in combinatorial form: for a
function `ψ` on the `d`-simplices of the cylinder with values in a commutative group, the sum
over the `(d + 1)`-simplices, with their signs, of the alternating sums of `ψ` over the faces is
the sum over the `d`-simplices of the base, with their signs, of the value of `ψ` on the top
copy minus the value on the bottom copy. -/
theorem Orientation.sum_zsmul_sum_face {C : T.Cylinder} {o : T.Orientation d}
    (ε : C.Orientation o) {A : Type w} [AddCommGroup A] (ψ : C.toTriangulationB.Simplex d → A) :
    ∑ Δ : C.toTriangulationB.Simplex (d + 1), ((ε.sign Δ : ℤˣ) : ℤ) •
        ∑ i : Fin (d + 2), ((-1 : ℤ) ^ (i : ℕ)) • ψ (Δ.face i) =
      ∑ s : T.Simplex d, ((o.sign s : ℤˣ) : ℤ) •
        (ψ (s.map C.top C.top_mem) - ψ (s.map C.bottom C.bottom_mem)) := by
  classical
  have key : ∀ Δ : C.toTriangulationB.Simplex (d + 1), ((ε.sign Δ : ℤˣ) : ℤ) •
        ∑ i : Fin (d + 2), ((-1 : ℤ) ^ (i : ℕ)) • ψ (Δ.face i) =
      ∑ t : C.toTriangulationB.Simplex d, (∑ i : Fin (d + 2),
        (if Δ.1.erase (Δ.vertex i) = t.1 then (-1) ^ (i : ℕ) * ((ε.sign Δ : ℤˣ) : ℤ)
          else 0)) • ψ t := by
    intro Δ
    simp_rw [Finset.sum_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (Δ.face i)]
    · rw [if_pos (show Δ.1.erase (Δ.vertex i) = (Δ.face i).1 from rfl), smul_smul, mul_comm]
    · intro t _ ht
      rw [if_neg (fun h => ht (Subtype.ext h.symm)), zero_smul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun Δ _ => key Δ, Finset.sum_comm]
  have key2 : ∀ t : C.toTriangulationB.Simplex d,
      ∑ Δ : C.toTriangulationB.Simplex (d + 1), (∑ i : Fin (d + 2),
        (if Δ.1.erase (Δ.vertex i) = t.1 then (-1) ^ (i : ℕ) * ((ε.sign Δ : ℤˣ) : ℤ)
          else 0)) • ψ t =
      ∑ s : T.Simplex d,
        ((if s.1.map C.top.toEmbedding = t.1 then ((o.sign s : ℤˣ) : ℤ) else 0) -
          (if s.1.map C.bottom.toEmbedding = t.1 then ((o.sign s : ℤˣ) : ℤ) else 0)) • ψ t := by
    intro t
    rw [← Finset.sum_smul, ← Finset.sum_smul]
    have h := ε.boundary_eq t.1 t.2.1
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at h
    rw [h]
  rw [Finset.sum_congr rfl fun t _ => key2 t, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp_rw [sub_smul]
  rw [Finset.sum_sub_distrib, smul_sub]
  congr 1
  · rw [Finset.sum_eq_single (s.map C.top C.top_mem)]
    · rw [if_pos (show s.1.map C.top.toEmbedding = (s.map C.top C.top_mem).1 from rfl)]
    · intro t _ ht
      rw [if_neg (fun h => ht (Subtype.ext h.symm)), zero_smul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_single (s.map C.bottom C.bottom_mem)]
    · rw [if_pos (show s.1.map C.bottom.toEmbedding = (s.map C.bottom C.bottom_mem).1 from rfl)]
    · intro t _ ht
      rw [if_neg (fun h => ht (Subtype.ext h.symm)), zero_smul]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- **Stokes' formula for singular cochains on an oriented triangulated cylinder**: the values
of the coboundary of a cochain `e` on the simplices of the cylinder, with their signs, add up to
the sum over the simplices of the base, with their signs, of the value of `e` on the top copy
minus the value on the bottom copy. -/
theorem Orientation.sum_zsmul_singularCoboundary {C : T.Cylinder} {o : T.Orientation d}
    (ε : C.Orientation o) {A : Type w} [AddCommGroup A]
    (e : singularCochain (X × unitInterval) A d) :
    ∑ Δ : C.toTriangulationB.Simplex (d + 1), ((ε.sign Δ : ℤˣ) : ℤ) •
        (singularCoboundary ℤ (X × unitInterval) A d e) Δ.toSSet =
      ∑ s : T.Simplex d, ((o.sign s : ℤˣ) : ℤ) •
        (e (s.map C.top C.top_mem).toSSet - e (s.map C.bottom C.bottom_mem).toSSet) := by
  rw [← ε.sum_zsmul_sum_face (fun t => e t.toSSet)]
  refine Finset.sum_congr rfl fun Δ _ => ?_
  rw [singularCoboundary_apply_eq_sum]
  simp_rw [Simplex.toSSet_δ]

/-- The projection to the base of the signed sum of the simplices of an oriented triangulated
cylinder is a cycle of the base; when every simplex of the base has at most `d + 1` vertices
this cycle is a boundary, and a singular cocycle of the base vanishes on it: the values of the
cocycle on the projections of the `(d + 1)`-simplices of the cylinder, with their signs, add up
to zero. -/
theorem Orientation.sum_zsmul_cocycle_map_fst {C : T.Cylinder} {o : T.Orientation d}
    (ε : C.Orientation o) (hT : ∀ s ∈ T.faces, s.card ≤ d + 1) {A : Type w} [AddCommGroup A]
    (φ : singularCocyclesB ℤ X A (d + 1)) :
    ∑ Δ : C.toTriangulationB.Simplex (d + 1), ((ε.sign Δ : ℤˣ) : ℤ) •
      (φ : singularCochain X A (d + 1))
        ((TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.fst : C(X × unitInterval, X)))).app
          (op ⦋d + 1⦌) Δ.toSSet) = 0 := by
  have hδ : ∀ (Δ : C.toTriangulationB.Simplex (d + 1)) (i : Fin (d + 2)),
      (TopCat.toSSet.obj (TopCat.of X)).δ i
        ((TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.fst : C(X × unitInterval, X)))).app
          (op ⦋d + 1⦌) Δ.toSSet) =
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.fst : C(X × unitInterval, X)))).app
        (op ⦋d⦌) (Δ.face i).toSSet := by
    intro Δ i
    rw [← Simplex.toSSet_δ]
    rfl
  have hz : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d (d + 1) d).hom
      (∑ Δ : C.toTriangulationB.Simplex (d + 1), ((ε.sign Δ : ℤˣ) : ℤ) •
        singularSimplexChain ℤ
          ((TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.fst : C(X × unitInterval, X)))).app
            (op ⦋d + 1⦌) Δ.toSSet)) = 0 := by
    rw [map_sum]
    simp_rw [map_zsmul, d_singularSimplexChain, hδ]
    rw [ε.sum_zsmul_sum_face (fun t => singularSimplexChain ℤ
      ((TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.fst : C(X × unitInterval, X)))).app
        (op ⦋d⦌) t.toSSet))]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [C.map_fst_toSSet_top, C.map_fst_toSSet_bottom, sub_self]
    exact zsmul_zero _
  obtain ⟨c, hc⟩ := exists_iCycles_eq_of_d_eq_zero ℤ _ hz
  have hsub : Subsingleton (singularHomology ℤ (d + 1) X) :=
    T.subsingleton_singularHomology_of_card_le hT (Nat.lt_succ_self d)
  have h0 : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ (d + 1)).hom c = 0 :=
    @Subsingleton.elim _ hsub _ _
  have h1 := singularChainEval_iCycles_eq_zero ℤ φ c h0
  rw [hc, map_sum] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun Δ _ => ?_
  rw [map_zsmul, singularChainEval_singularSimplexChain]

end Cylinder

end TriangulationB

namespace PathTransport

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {G : Type v} [Group G]
  {A : Type w} [CommGroup A]

/-- The prism cochain of the pull-back of a path transport along a continuous map `f`, for a
gauge transformation that agrees at the vertices of a singular simplex with the pull-back of a
gauge transformation `g` of the target, takes on the simplex the value of the prism cochain of
the transport and `g` on the image simplex. -/
theorem prism₃_comap (τ : PathTransport X G) (f : C(Y, X)) (ω : G → G → G → A) (h : Y → G)
    (g : X → G) (σ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋2⦌)
    (hk : ∀ k : Fin 3, h (SingularSimplex.toMap σ (stdSimplex.vertex k)) =
      g (f (SingularSimplex.toMap σ (stdSimplex.vertex k)))) :
    (τ.comap f).prism₃ ω h σ =
      τ.prism₃ ω g ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋2⦌) σ) := by
  unfold prism₃
  rw [hk 0, hk 1, hk 2]
  rfl

end PathTransport

namespace FiniteGauge

namespace PrincipalBundleB

variable {Γ : Type v} [Group Γ] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- A map `F` of principal bundles over a map `f` of the bases that commutes with the group
preserves differences of points: if `F` carries the points `S' y` and `S₂ y` over a point `y`
to the points `S (f y)` and `S₁ (f y)`, then `S₂` differs from `S'` over `y` by the group
element by which `S₁` differs from `S` over `f y`. -/
theorem gaugeDiff_eq_of_map (P : PrincipalBundleB Γ X) (Q : PrincipalBundleB Γ Y) (f : Y → X)
    {F : Q.TotalSpace → P.TotalSpace}
    (hFΓ : ∀ (g : Γᵐᵒᵖ) (e : Q.TotalSpace), F (g • e) = g • F e)
    (S S₁ : ∀ x, P.proj ⁻¹' {x}) (S' S₂ : ∀ y, Q.proj ⁻¹' {y}) (y : Y)
    (hS : F (S' y) = S (f y)) (h : F (S₂ y) = S₁ (f y)) :
    Q.gaugeDiff S' S₂ y = P.gaugeDiff S S₁ (f y) := by
  symm
  rw [gaugeDiff_eq_iff, ← hS, ← hFΓ, Q.op_gaugeDiff_smul, h]

end PrincipalBundleB

end FiniteGauge

namespace TriangulationB

namespace Cylinder

open FiniteGauge

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X] {T : TriangulationB X}
  {o : T.Orientation 2}

/-- **The weight of a bundle on a triangulated cylinder is a ratio of transgression phases.**
Let `T` be a triangulation without simplices of dimension greater than `2`, oriented by `o`, let
`C` be a triangulated cylinder over `T` with an orientation `ε`, and let `ω` be a `3`-cocycle.
Let `Q` be a principal bundle over the cylinder with points `t` over the vertices of `C`, and
let `F` be a continuous map from `Q` to a principal bundle `P` over the base that commutes with
the group and covers the projection, so that `Q` is the pull-back of `P`.  If `S₀` and `S₁` are
choices of a point in every fibre of `P` that are, over the vertices of `T`, the images of the
points of `t` over the bottom and over the top vertices, then for every choice `S` the weight of
the flat colouring of `(Q, t)` times the transgression phase between `S` and `S₀` is the
transgression phase between `S` and `S₁`. -/
theorem Orientation.weight_colouring_mul_transgressionPhase
    (hT : ∀ s ∈ T.faces, s.card ≤ 3) {C : T.Cylinder} (ε : C.Orientation o)
    {ω : Γ → Γ → Γ → Circle} (hω : groupCohomology.IsMulCocycle₃B ω)
    (Q : PrincipalBundleB Γ (X × unitInterval))
    (t : ∀ i, Q.proj ⁻¹'
      {C.toTriangulationB.toHomeomorph (C.toTriangulationB.complex.vertex i)})
    (P : PrincipalBundleB Γ X) (F : Q.TotalSpace → P.TotalSpace) (hF : Continuous F)
    (hFΓ : ∀ (g : Γᵐᵒᵖ) (e : Q.TotalSpace), F (g • e) = g • F e)
    (hFp : ∀ e, P.proj (F e) = (Q.proj e).1)
    (S S₀ S₁ : ∀ x, P.proj ⁻¹' {x})
    (h₀ : ∀ i, (S₀ (T.toHomeomorph (T.complex.vertex i)) : P.TotalSpace) = F (t (C.bottom i)))
    (h₁ : ∀ i, (S₁ (T.toHomeomorph (T.complex.vertex i)) : P.TotalSpace) = F (t (C.top i))) :
    ε.weight ω (Q.colouring C.toTriangulationB t) * P.transgressionPhase ω o S S₀ =
      P.transgressionPhase ω o S S₁ := by
  classical
  obtain ⟨SQ, hSQ, hval⟩ := Q.exists_section_edgeValue_eq_colouring C.toTriangulationB t
  obtain ⟨S', hS'⟩ := PrincipalBundleB.exists_section_map P Q
    (ContinuousMap.fst : C(X × unitInterval, X)) hFΓ hFp S
  have hτ : Q.toPathTransport S' = (P.toPathTransport S).comap
      (ContinuousMap.fst : C(X × unitInterval, X)) :=
    PrincipalBundleB.toPathTransport_eq_comap P Q _ hF hFΓ hFp S S' hS'
  have hQ : Q.toPathTransport SQ = ((P.toPathTransport S).comap
      (ContinuousMap.fst : C(X × unitInterval, X))).gauge (Q.gaugeDiff S' SQ) := by
    rw [← hτ]
    exact Q.toPathTransport_eq_gauge S' SQ
  have hw : ε.weight ω (Q.colouring C.toTriangulationB t) =
      Additive.toMul (∑ Δ : C.toTriangulationB.Simplex 3, ((ε.sign Δ : ℤˣ) : ℤ) •
        (Q.toPathTransport SQ).cochain₃ ω Δ.toSSet) := by
    rw [Orientation.weight, finprod_eq_prod_of_fintype, toMul_sum]
    refine Finset.prod_congr rfl fun Δ _ => ?_
    rw [toMul_zsmul, ← hval Δ 0 1 (by decide), ← hval Δ 1 2 (by decide),
      ← hval Δ 2 3 (by decide)]
    rfl
  have hend : ∀ (φ : Fin T.numVertices ↪o Fin C.toTriangulationB.numVertices)
      (hφ : ∀ s ∈ T.faces, s.map φ.toEmbedding ∈ C.toTriangulationB.faces)
      (S₂ : ∀ x, P.proj ⁻¹' {x})
      (_ : ∀ i, (S₂ (T.toHomeomorph (T.complex.vertex i)) : P.TotalSpace) = F (t (φ i)))
      (s : T.Simplex 2)
      (_ : (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.fst : C(X × unitInterval, X)))).app
        (op ⦋2⦌) (s.map φ hφ).toSSet = s.toSSet),
      ((P.toPathTransport S).comap (ContinuousMap.fst : C(X × unitInterval, X))).prism₃ ω
          (Q.gaugeDiff S' SQ) (s.map φ hφ).toSSet =
        (P.toPathTransport S).prism₃ ω (P.gaugeDiff S S₂) s.toSSet := by
    intro φ hφ S₂ h₂ s hs
    rw [PathTransport.prism₃_comap (P.toPathTransport S) _ ω _ (P.gaugeDiff S S₂), hs]
    intro k
    refine PrincipalBundleB.gaugeDiff_eq_of_map P Q Prod.fst hFΓ S S₂ S' SQ _ (hS' _) ?_
    have hy : SingularSimplex.toMap (s.map φ hφ).toSSet (stdSimplex.vertex k) =
        C.toTriangulationB.toHomeomorph (C.toTriangulationB.complex.vertex (φ (s.vertex k))) := by
      rw [PrincipalBundleB.toMap_toSSet_vertex, Simplex.map_vertex]
    have hx : (SingularSimplex.toMap (s.map φ hφ).toSSet (stdSimplex.vertex k)).1 =
        T.toHomeomorph (T.complex.vertex (s.vertex k)) := by
      rw [← PrincipalBundleB.toMap_toSSet_vertex, ← hs]
      rfl
    rw [congrArg (fun z => (S₂ z : P.TotalSpace)) hx, h₂,
      congrArg (fun z => (SQ z : Q.TotalSpace)) hy, hSQ]
  rw [hw, P.transgressionPhase_eq, P.transgressionPhase_eq, ← toMul_add]
  congr 1
  rw [hQ, PathTransport.cochain₃_gauge _ hω]
  simp_rw [Pi.add_apply, smul_add]
  rw [Finset.sum_add_distrib, ε.sum_zsmul_singularCoboundary]
  have hzero : ∑ Δ : C.toTriangulationB.Simplex 3, ((ε.sign Δ : ℤˣ) : ℤ) •
      ((P.toPathTransport S).comap (ContinuousMap.fst : C(X × unitInterval, X))).cochain₃ ω
        Δ.toSSet = 0 :=
    ε.sum_zsmul_cocycle_map_fst hT
      ⟨(P.toPathTransport S).cochain₃ ω, (P.toPathTransport S).cochain₃_mem_singularCocycles hω⟩
  rw [hzero, zero_add]
  simp_rw [hend C.top C.top_mem S₁ h₁ _ (C.map_fst_toSSet_top _),
    hend C.bottom C.bottom_mem S₀ h₀ _ (C.map_fst_toSSet_bottom _), smul_sub]
  rw [Finset.sum_sub_distrib, sub_add_cancel]

end Cylinder

end TriangulationB
