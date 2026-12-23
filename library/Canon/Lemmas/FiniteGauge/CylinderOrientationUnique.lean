/-
A triangulated cylinder over an oriented triangulation has at most one orientation.
-/
import Canon.Lemmas.FiniteGauge.CylinderWeight

/-!
# Uniqueness of the orientation of a triangulated cylinder

Let `T` be a triangulation of a space `X`, oriented in dimension `d`, without simplices of
dimension greater than `d`, and let `C` be a triangulated cylinder over `T` without simplices of
dimension greater than `d + 1`.  Two orientations of `C` have the same boundary, so their
difference is a cycle of `(d + 1)`-simplices of the cylinder.  A cycle `∑ a(Δ) • Δ` of simplices
of the top dimension of a triangulated space is determined by its homology class: at an interior
point of a simplex `s` the class becomes `a(s)` times a generator of the local homology.  Since
the homology of `X × [0, 1]` is that of `X`, which vanishes in degree `d + 1`, the difference is
zero.  So a triangulated cylinder has at most one orientation, and the state sum of an oriented
triangulated cylinder does not depend on a choice of signs.

## Main results

* `TriangulationB.fromAbsolute_cycleClass_sum`: the local class of a cycle of simplices at an
  interior point of a simplex.
* `TriangulationB.eq_zero_of_isCycle_sum`: a cycle of top-dimensional simplices of a triangulated
  space whose homology vanishes in that degree is zero.
* `TriangulationB.subsingleton_homology_prod_unitInterval`: the homology of the cylinder over a
  triangulated space vanishes above the dimension of the triangulation.
* `TriangulationB.Cylinder.Orientation.eq_of_card_le`,
  `TriangulationB.Cylinder.Orientation.subsingleton_of_card_le`: a triangulated cylinder has at
  most one orientation.
-/

universe u

open CategoryTheory AlgebraicTopology Topology

namespace TriangulationB

variable {X : Type u} [TopologicalSpace X] {T : TriangulationB X} {d : ℕ}

/-- **The local class of a cycle of top-dimensional simplices.**  Let `∑ a(Δ) • Δ` be a cycle of
`(d + 1)`-simplices of a triangulation, and `p` a point of a simplex `s` none of whose
barycentric coordinates vanishes.  In the relative homology of the space modulo the complement
of `p`, the class of the cycle is `a(s)` times the class of the singular simplex `s`. -/
theorem fromAbsolute_cycleClass_sum (a : T.Simplex (d + 1) → ℤ)
    (hc : IsCycle ℤ (singularChainComplexB ℤ X) (d + 1)
      (∑ s : T.Simplex (d + 1), a s • singularChainComplexB.ofSimplex ℤ (d + 1) s.toSingular))
    (s : T.Simplex (d + 1)) (b : stdSimplex ℝ (Fin (d + 2))) (hb : ∀ i, b i ≠ 0) :
    (relativeHomology.fromAbsolute ℤ Set.univ {s.toSingular b}ᶜ (Set.subset_univ _) (d + 1)).hom
        ((HomologicalComplex.homologyMap (singularChainMap ℤ
          (corestrict (ContinuousMap.id X) Set.univ fun _ => Set.mem_univ _)) (d + 1)).hom
            (cycleClass ℤ (singularChainComplexB ℤ X) (d + 1)
              (∑ s : T.Simplex (d + 1),
                a s • singularChainComplexB.ofSimplex ℤ (d + 1) s.toSingular))) =
      a s •
        relativeHomology.ofSimplex ℤ Set.univ {s.toSingular b}ᶜ (Set.subset_univ _) (d + 1)
          s.toSingular := by
  classical
  have hcyc := isCycle_toRelativeChainComplex_ofSimplex ℤ Set.univ {s.toSingular b}ᶜ
    (Set.subset_univ _) d s.toSingular (fun _ => Set.mem_univ _)
    fun i x => s.toSingular_stdFace_ne hb i x
  rw [homologyMap_cycleClass ℤ _ _ _ hc,
    relativeHomology.fromAbsolute_cycleClass ℤ _ _ _ _ _ (isCycle_map ℤ _ _ _ hc),
    relativeHomology.ofSimplex_of_mem ℤ _ _ _ _ s.toSingular (fun _ => Set.mem_univ _)]
  refine Eq.trans ?_ ((cycleClass_smul ℤ _ _ _ hcyc).trans (int_smul_eq_zsmul _ _ _))
  congr 1
  rw [map_sum, map_sum, Finset.sum_eq_single s]
  · rw [map_zsmul, map_zsmul, singularChainComplexB.map_ofSimplex]
    exact (int_smul_eq_zsmul _ _ _).symm
  · intro s' _ hs'
    have hmem : ∀ y, s'.toSingular y ∈ ({s.toSingular b}ᶜ : Set X) := fun y hy =>
      hs' (Simplex.eq_of_toSingular_eq hb hy)
    rw [map_zsmul, map_zsmul, singularChainComplexB.map_ofSimplex]
    have h2 := toRelativeChainComplex_inclusionChainMap_apply ℤ Set.univ {s.toSingular b}ᶜ
      (Set.subset_univ _) (d + 1)
      (singularChainComplexB.ofSimplex ℤ (d + 1) (corestrict s'.toSingular _ hmem))
    rw [inclusionChainMap_ofSimplex ℤ Set.univ {s.toSingular b}ᶜ (Set.subset_univ _)
      (d + 1) s'.toSingular hmem] at h2
    have h3 : ((toRelativeChainComplex ℤ Set.univ {s.toSingular b}ᶜ (Set.subset_univ _)).f
        (d + 1)).hom (singularChainComplexB.ofSimplex ℤ (d + 1)
          ((corestrict (ContinuousMap.id X) Set.univ fun _ => Set.mem_univ _).comp
            s'.toSingular)) = 0 := h2
    rw [h3, zsmul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **A triangulated space has no cycles of top-dimensional simplices when its homology
vanishes.**  If no simplex of a triangulation of `X` has more than `d + 2` vertices and
`H_{d+1}(X)` vanishes, then a cycle `∑ a(Δ) • Δ` of `(d + 1)`-simplices has all its coefficients
zero. -/
theorem eq_zero_of_isCycle_sum (hT : ∀ s ∈ T.faces, s.card ≤ d + 2)
    (hH : Subsingleton ((singularChainComplexB ℤ X).homology (d + 1)))
    (a : T.Simplex (d + 1) → ℤ)
    (hc : IsCycle ℤ (singularChainComplexB ℤ X) (d + 1)
      (∑ s : T.Simplex (d + 1), a s • singularChainComplexB.ofSimplex ℤ (d + 1) s.toSingular))
    (s : T.Simplex (d + 1)) : a s = 0 := by
  obtain ⟨b, hb, hbij⟩ := Simplex.exists_bijective_smul_ofSimplex.{u} d
  have hs : ∀ t ∈ T.complex.faces, s.1 ⊆ t → t = s.1 := fun t ht hst =>
    (Finset.eq_of_subset_of_card_le hst (by rw [s.2.2]; exact hT t ht)).symm
  have h := fromAbsolute_cycleClass_sum a hc s b hb
  rw [Subsingleton.elim (cycleClass ℤ (singularChainComplexB ℤ X) (d + 1) _) 0, map_zero,
    map_zero] at h
  exact (hbij T s hs).1 (by
    change a s • _ = (0 : ℤ) • _
    rw [← h, zero_smul])

/-- The homology of the cylinder over a triangulated space vanishes above the dimension of the
triangulation: if every simplex of a triangulation of `X` has at most `d + 1` vertices, then
`H_k(X × [0, 1]) = 0` for `k > d`. -/
theorem subsingleton_homology_prod_unitInterval (T : TriangulationB X) {k : ℕ}
    (hT : ∀ s ∈ T.faces, s.card ≤ d + 1) (hk : d < k) :
    Subsingleton ((singularChainComplexB ℤ (X × unitInterval)).homology k) := by
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, unitInterval.zero_mem⟩
  obtain ⟨e₀⟩ := ContractibleSpace.hequiv unitInterval PUnit.{u + 1}
  have hq := quasiIso_singularChainMap_of_homotopyEquiv ℤ
    (ContinuousMap.fst : C(X × unitInterval, X))
    (((ContinuousMap.HomotopyEquiv.refl X).prodCongr e₀).trans
      (Homeomorph.prodPUnit X).toHomotopyEquiv) (fun _ => rfl)
  have hiso : IsIso (HomologicalComplex.homologyMap
      (singularChainMap ℤ (ContinuousMap.fst : C(X × unitInterval, X))) k) := inferInstance
  have hsub := subsingleton_homology_of_card_le ℤ T hT hk
  exact (ConcreteCategory.bijective_of_isIso (HomologicalComplex.homologyMap
    (singularChainMap ℤ (ContinuousMap.fst : C(X × unitInterval, X))) k)).1.subsingleton

namespace Cylinder

/-- The difference of two orientations of a triangulated cylinder is a cycle: both have the top
copy of the cycle of the base minus its bottom copy as boundary. -/
theorem Orientation.isCycle_sum_sub {C : T.Cylinder} {o : T.Orientation d}
    (ε ε' : C.Orientation o) :
    IsCycle ℤ (singularChainComplexB ℤ (X × unitInterval)) (d + 1)
      (∑ Δ : C.toTriangulationB.Simplex (d + 1),
        (((ε.sign Δ : ℤˣ) : ℤ) - ((ε'.sign Δ : ℤˣ) : ℤ)) •
          singularChainComplexB.ofSimplex ℤ (d + 1) Δ.toSingular) := by
  have key : ∀ (Δ : C.toTriangulationB.Simplex (d + 1)) (i : Fin (d + 2)),
      singularChainComplexB.ofSimplex ℤ d (Δ.toSingular.comp (stdFace i)) =
        singularChainComplexB.ofSimplex ℤ d (Δ.face i).toSingular := fun Δ i =>
    congrArg (singularChainComplexB.ofSimplex ℤ d) (ContinuousMap.ext (Δ.toSingular_stdFace i))
  have hterm : ∀ Δ : C.toTriangulationB.Simplex (d + 1),
      ((singularChainComplexB ℤ (X × unitInterval)).d (d + 1) d).hom
          ((((ε.sign Δ : ℤˣ) : ℤ) - ((ε'.sign Δ : ℤˣ) : ℤ)) •
            singularChainComplexB.ofSimplex ℤ (d + 1) Δ.toSingular) =
        ((ε.sign Δ : ℤˣ) : ℤ) • ∑ i : Fin (d + 2), (-1 : ℤ) ^ (i : ℕ) •
            singularChainComplexB.ofSimplex ℤ d (Δ.face i).toSingular -
          ((ε'.sign Δ : ℤˣ) : ℤ) • ∑ i : Fin (d + 2), (-1 : ℤ) ^ (i : ℕ) •
            singularChainComplexB.ofSimplex ℤ d (Δ.face i).toSingular := by
    intro Δ
    rw [map_zsmul, singularChainComplexB.d_ofSimplex, sub_zsmul]
    simp_rw [key]
    exact (sub_eq_add_neg _ _).symm
  rw [isCycle_succ_iff, map_sum, Finset.sum_congr rfl fun Δ _ => hterm Δ,
    Finset.sum_sub_distrib, sub_eq_zero]
  exact (ε.sum_zsmul_sum_face fun t => singularChainComplexB.ofSimplex ℤ d t.toSingular).trans
    (ε'.sum_zsmul_sum_face fun t => singularChainComplexB.ofSimplex ℤ d t.toSingular).symm

/-- **A triangulated cylinder has at most one orientation.**  Let `T` be a triangulation
oriented in dimension `d` without `(d + 1)`-simplices, and `C` a triangulated cylinder over `T`
without `(d + 2)`-simplices.  Two orientations of `C` that induce the orientation of `T` on the
top end and its opposite on the bottom end are equal: their difference is a cycle of
`(d + 1)`-simplices, and the cylinder has no such cycles since its homology in degree `d + 1`
is that of the base, which vanishes. -/
theorem Orientation.eq_of_card_le {C : T.Cylinder} {o : T.Orientation d}
    (ε ε' : C.Orientation o) (hT : ∀ s ∈ T.faces, s.card ≤ d + 1)
    (hC : ∀ s ∈ C.toTriangulationB.faces, s.card ≤ d + 2) : ε = ε' := by
  have h : ε.sign = ε'.sign := funext fun Δ => Units.ext (sub_eq_zero.1
    (eq_zero_of_isCycle_sum hC (T.subsingleton_homology_prod_unitInterval hT (Nat.lt_succ_self d))
      (fun Δ => ((ε.sign Δ : ℤˣ) : ℤ) - ((ε'.sign Δ : ℤˣ) : ℤ)) (ε.isCycle_sum_sub ε') Δ))
  cases ε
  cases ε'
  cases h
  rfl

/-- A triangulated cylinder without `(d + 2)`-simplices over a triangulation oriented in
dimension `d` without `(d + 1)`-simplices has at most one orientation. -/
theorem Orientation.subsingleton_of_card_le (C : T.Cylinder) (o : T.Orientation d)
    (hT : ∀ s ∈ T.faces, s.card ≤ d + 1)
    (hC : ∀ s ∈ C.toTriangulationB.faces, s.card ≤ d + 2) : Subsingleton (C.Orientation o) :=
  ⟨fun ε ε' => ε.eq_of_card_le ε' hT hC⟩

end Cylinder

end TriangulationB
