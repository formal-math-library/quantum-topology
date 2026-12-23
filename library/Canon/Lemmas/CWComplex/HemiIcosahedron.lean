/-
The six-vertex triangulation of the real projective plane and its cellular chains.
-/
import Canon.Lemmas.CWComplex.RelativeCellular
import Canon.Lemmas.Homology.TopDegreeModule
import Canon.Lemmas.Triangulation.FacetComplex
import Canon.Lemmas.Triangulation.SimplicialBasis
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Homology.Additive
import Mathlib.Data.ZMod.Basic

/-!
# The six-vertex projective plane and its cellular chains

The hemi-icosahedron is the triangulation of the real projective plane with six vertices,
fifteen edges and ten triangles: the quotient of the boundary of the icosahedron by the
antipodal map.  Every edge lies in exactly two triangles, and the triangles cannot be oriented
coherently.

This file gives the table of its triangles, the CW structure of its realisation whose cells are
the simplices, and the part of its cellular chain complex in degrees `3`, `2`, `1`:

* there is no cell of dimension `3` or more;
* the differential `C_2 ⟶ C_1` is injective, so `H_2` vanishes with integer coefficients;
* the sum of the ten triangles has boundary twice a `1`-chain, so it is a cycle with
  coefficients in `ℤ / 2`: the second homology of `C_* ⊗ ℤ / 2` does not vanish.

The last two statements are given for the cellular chain complex and for the relative cellular
chain complex modulo the empty subcomplex.
-/

open CategoryTheory Limits MonoidalCategory Set Topology Topology.RelCWComplex AlgebraicTopology
open Topology.CWComplex.Subcomplex

open scoped TensorProduct

namespace HemiIcosahedron

/-! ### The table of triangles -/

/-- The ten triangles of the six-vertex triangulation of the real projective plane, on the
vertices `0, …, 5`, each listed with increasing vertices. -/
def facet : Fin 10 → Fin 3 → Fin 6 :=
  ![![0, 1, 2], ![0, 1, 5], ![0, 2, 3], ![0, 3, 4], ![0, 4, 5],
    ![1, 2, 4], ![1, 3, 4], ![1, 3, 5], ![2, 3, 5], ![2, 4, 5]]

/-- The rows of the table are increasing. -/
theorem facet_strictMono (i : Fin 10) : StrictMono (facet i) := by
  have h : ∀ i, ∀ a b : Fin 3, a < b → facet i a < facet i b := by decide +kernel
  exact fun a b hab => h i a b hab

/-- Every vertex lies in a triangle of the table. -/
theorem exists_facet_eq : ∀ v : Fin 6, ∃ i j, facet i j = v := by
  decide +kernel

/-- The rows of the table are pairwise distinct. -/
theorem facet_injective : ∀ i j, (∀ k, facet i k = facet j k) → i = j := by
  decide +kernel

/-- The signed number of times the pair of vertices `f`, listed in increasing order, occurs as a
face of the `k`-th triangle: the sum of the signs `(-1)ⁱ` over the positions `i` such that
omitting the `i`-th vertex of the triangle leaves `f`. -/
def incidence (k : Fin 10) (f : Fin 2 → Fin 6) : ℤ :=
  ∑ i : Fin 3, if facet k ∘ i.succAbove = f then (-1 : ℤ) ^ (i : ℕ) else 0

/-- Integers `certificate j k₀ i₀` such that the combination of the boundary equations of the
edges `facet k₀ ∘ i₀.succAbove` with these coefficients is twice the `j`-th coordinate. -/
def certificate : Fin 10 → Fin 10 → Fin 3 → ℤ :=
  ![![![1, 0, 1], ![0, 1, 0], ![0, 0, 0], ![0, 0, 0], ![1, 0, 0], ![-1, 0, 0], ![0, 0, 0],
      ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![-1, 0, 1], ![0, -1, 0], ![0, 0, 0], ![0, 0, 0], ![-1, 0, 0], ![1, 0, 0], ![0, 0, 0],
      ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![1, 2, 1], ![0, 1, 0], ![0, 0, 0], ![0, 0, 0], ![1, 0, 0], ![-1, 0, 0], ![0, 0, 0],
      ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![1, 2, 1], ![0, 1, 0], ![0, 2, 0], ![0, 0, 0], ![1, 0, 0], ![-1, 0, 0], ![0, 0, 0],
      ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![1, 0, -1], ![0, -1, 0], ![0, 0, 0], ![0, 0, 0], ![1, 0, 0], ![-1, 0, 0], ![0, 0, 0],
      ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![1, 0, -1], ![0, -1, 0], ![0, 0, 0], ![0, 0, 0], ![-1, 0, 0], ![1, 0, 0], ![0, 0, 0],
      ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![-1, -2, -1], ![0, -1, 0], ![0, -2, 0], ![2, 0, 0], ![-1, 0, 0], ![1, 0, 0], ![0, 0, 0],
      ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![-1, 0, 1], ![-2, -1, 0], ![0, 0, 0], ![0, 0, 0], ![-1, 0, 0], ![1, 0, 0], ![0, 0, 0],
      ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![-1, -2, -1], ![0, -1, 0], ![2, 0, 0], ![0, 0, 0], ![-1, 0, 0], ![1, 0, 0], ![0, 0, 0],
      ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![-1, 0, 1], ![0, 1, 0], ![0, 0, 0], ![0, 0, 0], ![1, 0, 0], ![1, 0, 0], ![0, 0, 0],
      ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]]

/-- The combination of the columns of the boundary matrix with the coefficients
`certificate j` is twice the `j`-th unit vector. -/
theorem sum_certificate_mul_incidence : ∀ j k : Fin 10,
    ∑ k₀, ∑ i₀, certificate j k₀ i₀ * incidence k (facet k₀ ∘ i₀.succAbove) =
      if k = j then 2 else 0 := by
  decide +kernel

/-- Every pair of vertices is a face of an even number of triangles, counted with signs. -/
theorem sum_incidence_emod_two (u v : Fin 6) : (∑ k, incidence k ![u, v]) % 2 = 0 := by
  revert u v
  decide +kernel

/-- **The boundary matrix of the triangles is injective over the integers.**  A family of
integers on the ten triangles whose signed sums over the triangles around each edge vanish is
zero: the triangles cannot be oriented coherently. -/
theorem eq_zero_of_sum_incidence (a : Fin 10 → ℤ)
    (h : ∀ (k₀ : Fin 10) (i₀ : Fin 3), ∑ k, a k * incidence k (facet k₀ ∘ i₀.succAbove) = 0) :
    a = 0 := by
  funext j
  have h1 : (2 : ℤ) * a j =
      ∑ k₀, ∑ i₀, certificate j k₀ i₀ * ∑ k, a k * incidence k (facet k₀ ∘ i₀.succAbove) :=
    calc (2 : ℤ) * a j = ∑ k, a k * (if k = j then 2 else 0) := by
          rw [Finset.sum_eq_single j (fun k _ hk => by rw [if_neg hk, mul_zero])
            (fun hj => absurd (Finset.mem_univ j) hj), if_pos rfl, mul_comm]
      _ = ∑ k, a k * ∑ k₀, ∑ i₀, certificate j k₀ i₀ * incidence k (facet k₀ ∘ i₀.succAbove) :=
          Finset.sum_congr rfl fun k _ => by rw [sum_certificate_mul_incidence]
      _ = ∑ k₀, ∑ i₀, certificate j k₀ i₀ *
            ∑ k, a k * incidence k (facet k₀ ∘ i₀.succAbove) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k₀ _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i₀ _ => Finset.sum_congr rfl fun k _ => by ring
  simp only [h, mul_zero, Finset.sum_const_zero] at h1
  exact (mul_eq_zero.1 h1).resolve_left two_ne_zero

/-! ### The space and its cells -/

/-- The realisation of the six-vertex triangulation of the real projective plane: the union, in
`ℝ^6`, of the ten triangles of the table spanned by the unit vectors. -/
abbrev Space : Type :=
  (AbstractSimplicialComplex.ofFacets facet exists_facet_eq).stdRealization

/-- The triangulation of the realisation by the identity map. -/
noncomputable abbrev triangulation : TriangulationB Space :=
  TriangulationB.ofFacets facet exists_facet_eq

/-- The CW structure of the six-vertex projective plane whose cells are the simplices: six
vertices, fifteen edges and ten triangles.  It is a definition and not an instance: declare
`attribute [local instance] HemiIcosahedron.cwComplex` where it is used. -/
@[reducible] noncomputable def cwComplex : Topology.CWComplex (univ : Set Space) :=
  triangulation.cwComplex

attribute [local instance] cwComplex

/-- The `k`-th triangle of the table, as a simplex of the triangulation. -/
noncomputable abbrev triangle (k : Fin 10) : triangulation.Simplex 2 :=
  TriangulationB.ofFacets.facet (hV := exists_facet_eq) facet_strictMono k

/-- The `i`-th face of the `k`-th triangle is the edge `e` exactly when omitting the `i`-th
vertex of the triangle leaves the vertices of `e`. -/
theorem face_triangle_eq_iff (k : Fin 10) (i : Fin 3) (e : triangulation.Simplex 1) :
    (triangle k).face i = e ↔ facet k ∘ i.succAbove = ⇑e.vertex := by
  have h1 : ((triangle k).face i).1 = Finset.univ.image (facet k ∘ i.succAbove) :=
    TriangulationB.ofFacets.facet_erase facet_strictMono k i
  have h2 : e.1 = Finset.univ.image ⇑e.vertex :=
    (Finset.map_orderEmbOfFin_univ e.1 e.2.2).symm.trans (Finset.map_eq_image _ _)
  rw [← TriangulationB.ofFacets.image_eq_image_iff
    ((facet_strictMono k).comp (Fin.strictMono_succAbove i)) e.vertex.strictMono, ← h1, ← h2]
  exact Subtype.ext_iff

/-- The triangulation has no simplex of dimension `3` or more. -/
theorem isEmpty_simplex_add_three (n : ℕ) : IsEmpty (triangulation.Simplex (n + 3)) :=
  ⟨fun s => by
    obtain ⟨i, hi⟩ := s.2.1.2
    have hsub : s.1 ⊆ Finset.univ.image (facet i) := fun v hv => by
      obtain ⟨j, hj⟩ := hi v hv
      exact Finset.mem_image.2 ⟨j, Finset.mem_univ j, hj⟩
    have h := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [s.2.2, Finset.card_univ, Fintype.card_fin] at h
    omega⟩

/-- The CW structure of the six-vertex projective plane has no cell of dimension `3` or more. -/
theorem isEmpty_cell_add_three (n : ℕ) : IsEmpty (cell (univ : Set Space) (n + 3)) :=
  ⟨fun s => (isEmpty_simplex_add_three n).false s.down⟩

/-! ### The cellular chains -/

/-- The cellular chain complex of the six-vertex projective plane over the integers. -/
noncomputable abbrev chains : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  cellularChainComplexB ℤ (id : Space → Space) (univ : Set Space)

/-- The cellular `3`-chains of the six-vertex projective plane vanish. -/
theorem isZero_chains_three : IsZero (chains.X 3) := by
  obtain ⟨b, -⟩ := exists_basis_cellularChainComplex_id ℤ (univ : Set Space) 3
  have hempty : IsEmpty (cell (univ : Set Space) 3) := isEmpty_cell_add_three 0
  have hsub : Subsingleton (chains.X 3) := b.repr.toEquiv.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

/-- Bases of the cellular chains of degrees `2` and `1` of the six-vertex projective plane,
indexed by the rows of the table and by the edges, in which the differential sends a triangle
to the alternating sum of its three faces. -/
theorem exists_bases :
    ∃ (c : Module.Basis (Fin 10) ℤ (chains.X 2))
      (b : Module.Basis (triangulation.Simplex 1) ℤ (chains.X 1)),
      ∀ k, (chains.d 2 1).hom (c k) =
        ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) • b ((triangle k).face i) := by
  obtain ⟨b₂, b₁, h⟩ := TriangulationB.exists_basis_cellularChainComplexB_d ℤ triangulation 1
  refine ⟨b₂.reindex
    (TriangulationB.ofFacets.facetEquiv (hV := exists_facet_eq) facet_strictMono
      facet_injective).symm, b₁, fun k => ?_⟩
  rw [Module.Basis.reindex_apply, Equiv.symm_symm, TriangulationB.ofFacets.facetEquiv_apply]
  exact h _

/-- The coordinates of the boundary of a `2`-chain: the coordinate at an edge `e` is the sum of
the coordinates of the chain at the triangles, weighted by their incidence with `e`. -/
theorem repr_d {c : Module.Basis (Fin 10) ℤ (chains.X 2)}
    {b : Module.Basis (triangulation.Simplex 1) ℤ (chains.X 1)}
    (h : ∀ k, (chains.d 2 1).hom (c k) =
      ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) • b ((triangle k).face i))
    (x : chains.X 2) (e : triangulation.Simplex 1) :
    b.repr ((chains.d 2 1).hom x) e = ∑ k, c.repr x k * incidence k ⇑e.vertex := by
  classical
  have hx := (c.sum_repr x).symm
  conv_lhs => rw [hx]
  rw [map_sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.map_smul, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul, h k, map_sum,
    Finsupp.finsetSum_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases hf : (triangle k).face i = e
  · rw [if_pos hf, if_pos ((face_triangle_eq_iff k i e).1 hf), smul_eq_mul, mul_one]
  · rw [if_neg hf, if_neg fun h' => hf ((face_triangle_eq_iff k i e).2 h'), smul_zero]

/-- **The differential from the triangles to the edges is injective.** -/
theorem d_two_injective : Function.Injective (chains.d 2 1).hom := by
  obtain ⟨c, b, h⟩ := exists_bases
  rw [injective_iff_map_eq_zero]
  intro x hx
  have ha : (fun k => c.repr x k) = 0 := eq_zero_of_sum_incidence _ fun k₀ i₀ => by
    have h1 := repr_d h x ((triangle k₀).face i₀)
    rw [hx, map_zero, Finsupp.zero_apply, ← (face_triangle_eq_iff k₀ i₀ _).1 rfl] at h1
    exact h1.symm
  have hrepr : c.repr x = 0 := Finsupp.ext fun k => congrFun ha k
  exact c.repr.map_eq_zero_iff.1 hrepr

/-- The second homology of the cellular chain complex of the six-vertex projective plane
vanishes over the integers. -/
theorem isZero_homology_chains_two : IsZero (chains.homology 2) :=
  ChainComplex.isZero_homology_succ_of_injective chains 1 isZero_chains_three d_two_injective

/-- The boundary of the sum of the ten triangles is twice a `1`-chain. -/
theorem exists_d_sum_eq_add_self :
    ∃ (c : Module.Basis (Fin 10) ℤ (chains.X 2)) (y : chains.X 1),
      (chains.d 2 1).hom (∑ k, c k) = y + y := by
  classical
  obtain ⟨c, b, h⟩ := exists_bases
  have hcoord : ∀ e : triangulation.Simplex 1,
      b.repr ((chains.d 2 1).hom (∑ k, c k)) e = ∑ k, incidence k ⇑e.vertex := fun e => by
    rw [repr_d h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_sum, Finsupp.finsetSum_apply]
    simp only [Module.Basis.repr_self, Finsupp.single_apply]
    rw [Finset.sum_ite_eq' Finset.univ k, if_pos (Finset.mem_univ k), one_mul]
  have heven : ∀ e : triangulation.Simplex 1,
      b.repr ((chains.d 2 1).hom (∑ k, c k)) e % 2 = 0 := fun e => by
    have hv : ⇑e.vertex = ![e.vertex 0, e.vertex 1] := by
      funext j
      fin_cases j <;> rfl
    rw [hcoord, hv]
    exact sum_incidence_emod_two _ _
  refine ⟨c, b.repr.symm ((b.repr ((chains.d 2 1).hom (∑ k, c k))).mapRange (· / 2)
    (Int.zero_ediv 2)), ?_⟩
  rw [← map_add]
  refine (b.repr.symm_apply_apply _).symm.trans (congrArg b.repr.symm (Finsupp.ext fun e => ?_))
  rw [Finsupp.add_apply, Finsupp.mapRange_apply]
  have h2 := heven e
  omega

/-- **The sum of the triangles is a cycle modulo two.**  The second homology of the cellular
chain complex of the six-vertex projective plane tensored with `ℤ / 2` does not vanish. -/
theorem not_isZero_homology_tensorRight_chains_two :
    ¬ IsZero ((((tensorRight (ModuleCat.of ℤ (ZMod 2))).mapHomologicalComplex _).obj
      chains).homology 2) := by
  classical
  obtain ⟨c, y, hy⟩ := exists_d_sum_eq_add_self
  refine ChainComplex.not_isZero_homology_succ_of_cycle _ 1
    ((tensorRight (ModuleCat.of ℤ (ZMod 2))).map_isZero isZero_chains_three)
    ((∑ k, c k) ⊗ₜ[ℤ] (1 : ZMod 2)) ?_ ?_
  · have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    show (chains.d 2 1 ▷ ModuleCat.of ℤ (ZMod 2)).hom ((∑ k, c k) ⊗ₜ[ℤ] (1 : ZMod 2)) = 0
    rw [ModuleCat.MonoidalCategory.whiskerRight_apply, hy, TensorProduct.add_tmul,
      ← TensorProduct.tmul_add, h2, TensorProduct.tmul_zero]
  · intro hz
    have h1 := congrArg (fun t => TensorProduct.lid ℤ (ZMod 2)
      (LinearMap.rTensor (ZMod 2) (c.coord 0) t)) hz
    simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_sum,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply] at h1
    rw [Finset.sum_ite_eq' Finset.univ (0 : Fin 10), if_pos (Finset.mem_univ _), one_smul] at h1
    exact one_ne_zero h1

/-! ### The relative chains modulo the empty subcomplex -/

/-- The second homology of the relative cellular chain complex of the six-vertex projective
plane modulo the empty subcomplex vanishes over the integers. -/
theorem isZero_homology_relativeCellularChainComplex_two :
    IsZero ((relativeCellularChainComplex ℤ (skeletonLT (univ : Set Space) 0)).homology 2) := by
  obtain ⟨e, -⟩ :=
    exists_iso_relativeCellularChainComplex_skeletonLT_zero ℤ (C := (univ : Set Space))
  exact isZero_homology_chains_two.of_iso
    ((HomologicalComplex.homologyFunctor _ _ 2).mapIso e.symm)

/-- The second homology of the relative cellular chain complex of the six-vertex projective
plane modulo the empty subcomplex, tensored with `ℤ / 2`, does not vanish. -/
theorem not_isZero_homology_tensorRight_relativeCellularChainComplex_two :
    ¬ IsZero ((((tensorRight (ModuleCat.of ℤ (ZMod 2))).mapHomologicalComplex _).obj
      (relativeCellularChainComplex ℤ (skeletonLT (univ : Set Space) 0))).homology 2) := by
  obtain ⟨e, -⟩ :=
    exists_iso_relativeCellularChainComplex_skeletonLT_zero ℤ (C := (univ : Set Space))
  intro h
  exact not_isZero_homology_tensorRight_chains_two (h.of_iso
    (((tensorRight (ModuleCat.of ℤ (ZMod 2))).mapHomologicalComplex _ ⋙
      HomologicalComplex.homologyFunctor _ _ 2).mapIso e))

end HemiIcosahedron
