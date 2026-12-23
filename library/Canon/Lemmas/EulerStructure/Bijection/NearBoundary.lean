/-
Relative vector fields and singular chains near the boundary of a manifold.
-/
import Canon.Lemmas.EulerStructure.Bijection.CarriedBoundaries
import Canon.Lemmas.EulerStructure.Correspondence.HomologousTrace
import Canon.Lemmas.EulerStructure.Correspondence.SmallChains
import Canon.Lemmas.Manifold.InteriorSubset

/-!
# Relative vector fields near the boundary

A relative vector field on a compact manifold is deformed along segments into a smooth one with
given values near the boundary, and a one-chain of interior points which bounds in the manifold
bounds in the interior.  So relative vector fields are compared in the interior.

## Main results

* `VectorFieldTrace.exists_contMDiff_segment`: the deformation of a field.
* `VectorFieldTrace.mem_carriedBoundaries_interior`: the chains.
-/

universe u

open CategoryTheory Set Filter Bundle AlgebraicTopology SmoothEulerStructure
open scoped Manifold Topology ContDiff

noncomputable section

namespace AlgebraicTopology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Homotopic maps send a one-cycle to chains which differ by a boundary. -/
theorem mapChains_sub_mem_range_of_homotopic {f g : C(X, Y)} (h : f.Homotopic g)
    {c : (intChains X).X 1} (hc : ((intChains X).d 1 0).hom c = 0) :
    mapChains f 1 c - mapChains g 1 c ∈ LinearMap.range ((intChains Y).d 2 1).hom := by
  obtain ⟨z, rfl⟩ := Torsion.exists_cycle_of_d_eq_zero _ 0 c hc
  let F : ∀ f : C(X, Y), intChains X ⟶ intChains Y := fun f =>
    ((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f)
  have h1 : HomologicalComplex.homologyMap (F f) 1 = HomologicalComplex.homologyMap (F g) 1 :=
    singularHomologyFunctor_map_eq_of_homotopic (f := TopCat.ofHom f) (g := TopCat.ofHom g) _ 1 h
  have h2 : ∀ f : C(X, Y), ((intChains Y).homologyπ 1).hom
      ((HomologicalComplex.cyclesMap (F f) 1).hom z) =
        (HomologicalComplex.homologyMap (F f) 1).hom (((intChains X).homologyπ 1).hom z) :=
    fun f => (congrArg (fun φ => φ.hom z) (HomologicalComplex.homologyπ_naturality (F f) 1)).symm
  have h3 : ((intChains Y).homologyπ 1).hom ((HomologicalComplex.cyclesMap (F f) 1).hom z -
      (HomologicalComplex.cyclesMap (F g) 1).hom z) = 0 := by
    rw [map_sub, h2, h2, h1, sub_self]
  rw [Torsion.homologyπ_eq_zero_iff, map_sub] at h3
  have h4 : ∀ f : C(X, Y), ((intChains Y).iCycles 1).hom
      ((HomologicalComplex.cyclesMap (F f) 1).hom z) =
        mapChains f 1 (((intChains X).iCycles 1).hom z) :=
    fun f => congrArg (fun φ => φ.hom z) (HomologicalComplex.cyclesMap_i (F f) 1)
  rwa [h4, h4] at h3

/-- A cycle carried by a subset `A` which bounds in `X` bounds in `A`, if the identity of `X` is
homotopic to a map into `A` by a homotopy which keeps `A`. -/
theorem mem_carriedBoundaries_of_push {A : Set X} {φ : unitInterval × X → X} (hφ : Continuous φ)
    (h0 : ∀ x, φ (0, x) = x) (h1 : ∀ x, φ (1, x) ∈ A) (hA : ∀ t, ∀ x ∈ A, φ (t, x) ∈ A)
    {c : (intChains X).X 1} (hcA : c ∈ carriedChains A 1)
    (hc : c ∈ LinearMap.range ((intChains X).d 2 1).hom) : c ∈ carriedBoundaries A := by
  let ι : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let p : C(X, A) := ⟨fun x => ⟨φ (1, x), h1 x⟩, by fun_prop⟩
  obtain ⟨a, rfl⟩ := hcA
  obtain ⟨s, hs⟩ := hc
  have ha : ((intChains A).d 1 0).hom a = 0 := by
    refine carriedChains_map_injective A 0 ?_
    rw [map_zero]
    refine (d_mapChains ι a).symm.trans ?_
    have h2 := congrArg (fun f => f.hom s) ((intChains X).d_comp_d 2 1 0)
    exact (congrArg ((intChains X).d 1 0).hom hs.symm).trans h2
  have hh : (p.comp ι).Homotopic (ContinuousMap.id A) := ContinuousMap.Homotopic.symm
    ⟨{ toFun := fun z => ⟨φ (z.1, z.2), hA z.1 z.2 z.2.2⟩
       continuous_toFun := by fun_prop
       map_zero_left := fun x => Subtype.ext (h0 x)
       map_one_left := fun _ => rfl }⟩
  obtain ⟨b, hb⟩ := mapChains_sub_mem_range_of_homotopic hh ha
  refine ⟨mapChains ι 2 (mapChains p 2 s - b), ⟨_, rfl⟩, ?_⟩
  rw [d_mapChains, map_sub, d_mapChains, hs, hb, mapChains_id, mapChains_comp]
  change mapChains ι 1 (mapChains p 1 (mapChains ι 1 a) - _) = mapChains ι 1 a
  rw [sub_sub_cancel]

end AlgebraicTopology

namespace VectorFieldTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

/-- **A relative field is made smooth, with given values near the boundary.**  The segments between
the old and the new values do not meet zero. -/
theorem exists_contMDiff_segment {u w : ∀ x : M, TangentSpace I x} (hu : IsRelativeVectorField I u)
    (hw : ContMDiff I I.tangent ∞ fun x => (⟨x, w x⟩ : TangentBundle I M))
    (hwb : ∀ x ∈ I.boundary M, IsOutward I x (w x)) :
    ∃ v : ∀ x : M, TangentSpace I x, IsRelativeVectorField I v ∧
      ContMDiff I I.tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle I M)) ∧
      (∀ᶠ x in 𝓝ˢ (I.boundary M), v x = w x) ∧
      ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • u x + t • v x ≠ 0 := by
  obtain ⟨n, e, hes, -, hinj⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  have he : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 e := hes.of_le (by simp)
  have hbd : IsClosed (I.boundary M) := I.isClosed_boundary (n := 1) one_ne_zero
  -- the points where the fields are not opposite
  have hN : IsOpen {x | ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • u x + t • w x ≠ 0} :=
    isOpen_setOf_forall_ne_zero isCompact_Icc (Manifold.continuous_tangent_smul_add_smul
      (p := Prod.snd) (hu.1.comp continuous_snd) (hw.continuous.comp continuous_snd)
      (by fun_prop) (by fun_prop))
  have hNb : I.boundary M ⊆ {x | ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • u x + t • w x ≠ 0} :=
    fun x hx t ht => IsOutward.ne_zero hx (convex_setOf_isOutward x (hu.2.2 x hx) (hwb x hx)
      (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel _ _))
  obtain ⟨ψ, hψ0, hψ1, hψI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I (n := ⊤)
    hN.isClosed_compl hbd (disjoint_left.2 fun x hx hx' => hx (hNb hx'))
  let g : ∀ x : M, TangentSpace I x := fun x => (1 - ψ x) • u x + ψ x • w x
  have hg : Continuous fun x => (⟨x, g x⟩ : TangentBundle I M) :=
    Manifold.continuous_tangent_smul_add_smul (p := id) hu.1 hw.continuous
      (continuous_const.sub ψ.contMDiff.continuous) ψ.contMDiff.continuous
  have hug : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • u x + t • g x ≠ 0 := fun x t ht => by
    have h1 : (1 - t) • u x + t • g x = (1 - t * ψ x) • u x + (t * ψ x) • w x := by
      simp only [g]
      module
    rw [h1]
    by_cases hx : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • u x + t • w x ≠ 0
    · exact hx _ ⟨mul_nonneg ht.1 (hψI x).1, mul_le_one₀ ht.2 (hψI x).1 (hψI x).2⟩
    · have : ψ x = 0 := hψ0.self_of_nhdsSet x hx
      simpa [this] using hu.2.1 x
  obtain ⟨N₁, hN₁, hbN₁, hN₁ψ⟩ := mem_nhdsSet_iff_exists.1 hψ1
  obtain ⟨V₁, hV₁, hbV₁, hV₁N⟩ := normal_exists_closure_subset hbd hN₁ hbN₁
  have hgw : ∀ x ∈ N₁, g x = w x := fun x hx => by simp [g, show ψ x = 1 from hN₁ψ hx]
  obtain ⟨ε, hε, hεpos⟩ := ((eventually_le_norm_push he hinj hu.1 hg isClosed_univ
    fun x _ => hug x).and self_mem_nhdsWithin).exists
  obtain ⟨v, hv, -, hvg, hvε⟩ := exists_contMDiff_approx he hg (fun x hx =>
    convex_setOf_isOutward x (hu.2.2 x hx) (hwb x hx) (sub_nonneg.2 (hψI x).2) (hψI x).1
      (sub_add_cancel _ _)) isClosed_closure hN₁ hV₁N
    (hw.contMDiffOn.congr fun x hx => by simp only [hgw x hx]) hεpos
  have hseg : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • u x + t • v x ≠ 0 := fun x t ht h0 => by
    have h1 := hε x (mem_univ x) t ht
    have h2 : push I e x ((1 - t) • u x + t • g x) =
        -(t • (push I e x (v x) - push I e x (g x))) := by
      have h3 := congrArg (push I e x) h0
      rw [map_zero, map_add, map_smul, map_smul] at h3
      rw [map_add, map_smul, map_smul, smul_sub, neg_sub, ← sub_eq_zero, ← h3]
      abel
    rw [h2, norm_neg, norm_smul, Real.norm_of_nonneg ht.1] at h1
    have h4 := hvε x
    nlinarith [ht.2, norm_nonneg (push I e x (v x) - push I e x (g x))]
  have hvb : ∀ x ∈ V₁, v x = w x := fun x hx => by
    rw [hvg x (subset_closure hx), hgw x (hV₁N (subset_closure hx))]
  refine ⟨v, ⟨hv.continuous, fun x => by simpa using hseg x 1 (by simp), fun x hx => ?_⟩, hv,
    mem_nhdsSet_iff_exists.2 ⟨V₁, hV₁, hbV₁, hvb⟩, hseg⟩
  rw [hvb x (hbV₁ hx)]
  exact hwb x hx

omit [IsManifold I 1 M] in
/-- **One-chains of interior points** which bound in a compact manifold bound in its interior. -/
theorem mem_carriedBoundaries_interior {c : (intChains M).X 1}
    (hci : c ∈ carriedChains (I.interior M) 1)
    (hc : c ∈ LinearMap.range ((intChains M).d 2 1).hom) :
    c ∈ carriedBoundaries (I.interior M) := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := Manifold.exists_push_subset (J := I) (subset_refl (I.interior M))
  exact mem_carriedBoundaries_of_push h1 h2 h3 h4 hci hc

end VectorFieldTrace
