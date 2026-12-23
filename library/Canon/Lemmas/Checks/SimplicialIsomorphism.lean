/-
A simplicial isomorphism in the form of the source: a simplicial map between the polyhedra that is
a homeomorphism.
-/
import Canon.Lemmas.SimplicialComplex.Barycentric
import Canon.Topology.PiecewiseLinear.Triangulated

/-!
# Simplicial isomorphisms as homeomorphisms

The source calls a simplicial map between simplicial complexes an isomorphism when it is a
homeomorphism, and remarks that its inverse is then simplicial.  The library's isomorphisms are
bijections between the vertex sets that carry the simplices of one complex exactly onto those of
the other.  Both say the same, and the remark holds.

## Main definitions

* `Checks.SimplicialIsomorphism.IsSimplicialMap`: simplicial maps between polyhedra.

## Main results

* `Checks.SimplicialIsomorphism.isIsomorphic_iff_exists_homeomorph`: two complexes are isomorphic
  exactly when some simplicial map between their polyhedra is a homeomorphism.
* `Checks.SimplicialIsomorphism.IsSimplicialMap.symm`: the inverse of such a map is simplicial.
-/

open Geometry.SimplicialComplex

namespace Checks.SimplicialIsomorphism

section Vertices

variable {V W : Type*} {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}

/-- The bijection `e` between the vertices carries the simplices of `K` onto those of `L`. -/
def CarriesSimplices (e : K.vertices ≃ L.vertices) : Prop :=
  ∀ s : Finset K.vertices, s.map (Function.Embedding.subtype _) ∈ K.faces ↔
    s.map (e.toEmbedding.trans (Function.Embedding.subtype _)) ∈ L.faces

/-- The inverse bijection carries the simplices back. -/
theorem CarriesSimplices.symm {e : K.vertices ≃ L.vertices} (he : CarriesSimplices e) :
    CarriesSimplices e.symm := fun t => by
  have h := he (t.map e.symm.toEmbedding)
  rw [Finset.map_map, Finset.map_map] at h
  have h' : e.symm.toEmbedding.trans (e.toEmbedding.trans (Function.Embedding.subtype _)) =
      Function.Embedding.subtype (· ∈ L.vertices) := by
    ext
    simp
  rw [h'] at h
  exact h.symm

/-- The vertices of a simplex are vertices of the complex. -/
theorem mem_vertices {s : Finset V} (hs : s ∈ K.faces) {v : V} (hv : v ∈ s) : v ∈ K.vertices :=
  (K.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)

end Vertices

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- The polyhedron of a complex, as a space. -/
def Polyhedron (K : PreAbstractSimplicialComplex V) : Type _ := K.realization.space

/-- A polyhedron has the topology of its coordinates, which is the usual one for finite
complexes. -/
instance (K : PreAbstractSimplicialComplex V) : TopologicalSpace (Polyhedron K) :=
  .induced (fun x v => x.1 v) inferInstance

variable {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}

/-- A map between polyhedra is simplicial when it takes every simplex linearly onto a simplex. -/
def IsSimplicialMap (f : Polyhedron K → Polyhedron L) : Prop :=
  ∀ s ∈ K.faces, ∃ φ : V → W, s.image φ ∈ L.faces ∧
    ∀ x : Polyhedron K, x.1.support ⊆ s → (f x).1 = x.1.mapDomain φ

/-- The support of a point of a polyhedron is a simplex. -/
theorem support_mem (x : Polyhedron K) : x.1.support ∈ K.faces :=
  ((mem_space_onFinsupp_iff_support K x.1).1 x.2).2.2

/-- Points of a polyhedron vanish off the vertices. -/
theorem apply_eq_zero (x : Polyhedron K) {v : V} (hv : v ∉ K.vertices) : x.1 v = 0 := by
  by_contra h
  exact hv (mem_vertices (support_mem x) (Finsupp.mem_support_iff.2 h))

/-- Two points of a polyhedron are equal when they agree at the vertices. -/
theorem polyhedron_ext {x y : Polyhedron K} (h : ∀ v : K.vertices, x.1 v = y.1 v) : x = y := by
  refine Subtype.ext (Finsupp.ext fun v => ?_)
  by_cases hv : v ∈ K.vertices
  · exact h ⟨v, hv⟩
  · rw [apply_eq_zero x hv, apply_eq_zero y hv]

/-- Every simplex has a point in its interior. -/
theorem exists_support_eq {s : Finset V} (hs : s ∈ K.faces) :
    ∃ x : Polyhedron K, x.1.support = s := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (K.isRelLowerSet_faces hs).1.card_ne_zero
  let y : V →₀ ℝ := Finsupp.indicator s fun _ _ => (s.card : ℝ)⁻¹
  have hy : ∀ v ∈ s, y v = (s.card : ℝ)⁻¹ := fun v hv => Finsupp.indicator_of_mem hv _
  have hy' : ∀ v ∉ s, y v = 0 := fun v hv => Finsupp.indicator_of_notMem hv _
  refine ⟨⟨y, (mem_space_onFinsupp K y).2 ⟨s, hs, fun v => ?_, ?_, hy'⟩⟩, ?_⟩
  · by_cases hv : v ∈ s
    · rw [hy v hv]
      positivity
    · rw [hy' v hv]
  · rw [Finset.sum_congr rfl hy, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard]
  · ext v
    rw [Finsupp.mem_support_iff]
    refine ⟨fun h => by_contra fun hv => h (hy' v hv), fun hv => ?_⟩
    rw [show y v = _ from hy v hv]
    exact inv_ne_zero hcard

/-- A map that carries the coordinates along a bijection of simplices is simplicial. -/
theorem isSimplicialMap_of_carries {e : K.vertices ≃ L.vertices} (he : CarriesSimplices e)
    {f : Polyhedron K → Polyhedron L} (hf : ∀ x v, (f x).1 (e v) = x.1 v) :
    IsSimplicialMap f := by
  intro s hs
  obtain ⟨v₀, hv₀⟩ := (K.isRelLowerSet_faces hs).1
  classical
  let φ : V → W := fun v => if hv : v ∈ K.vertices then e ⟨v, hv⟩ else e ⟨v₀, mem_vertices hs hv₀⟩
  have hφ : ∀ v : K.vertices, φ v = e v := fun v => dif_pos v.2
  refine ⟨φ, ?_, fun x hx => ?_⟩
  · have h := (he (s.subtype (· ∈ K.vertices))).1
      (by rwa [Finset.subtype_map_of_mem fun v hv => mem_vertices hs hv])
    convert h using 1
    ext w
    simp only [Finset.mem_image, Finset.mem_map, Finset.mem_subtype]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, mem_vertices hs hv⟩, hv, (hφ ⟨v, mem_vertices hs hv⟩).symm⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hv, hφ v⟩
  · ext w
    rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
    by_cases hw : w ∈ L.vertices
    · obtain ⟨v, hv⟩ := e.surjective ⟨w, hw⟩
      have hvw : (e v : W) = w := congrArg Subtype.val hv
      rw [← hvw, hf x v, Finset.sum_eq_single (v : V)]
      · rw [hφ v, Finsupp.single_eq_same]
      · intro u hu huv
        have hu' := mem_vertices (support_mem x) hu
        refine Finsupp.single_eq_of_ne fun h => huv ?_
        exact congrArg Subtype.val (e.injective (Subtype.ext (h.trans (hφ ⟨u, hu'⟩)))).symm
      · intro hv'
        rw [Finsupp.notMem_support_iff.1 hv', Finsupp.single_zero, Finsupp.zero_apply]
    · rw [apply_eq_zero _ hw, Finset.sum_eq_zero]
      intro u hu
      have hu' := mem_vertices (support_mem x) hu
      refine Finsupp.single_eq_of_ne fun h => hw ?_
      rw [h, hφ ⟨u, hu'⟩]
      exact (e ⟨u, hu'⟩).2

/-- The coordinates of a point can be carried along a bijection of simplices. -/
theorem exists_carried {e : K.vertices ≃ L.vertices} (he : CarriesSimplices e)
    (x : Polyhedron K) : ∃ y : Polyhedron L, ∀ v, y.1 (e v) = x.1 v := by
  let i : K.vertices ↪ W := e.toEmbedding.trans (.subtype _)
  let y : W →₀ ℝ := (x.1.subtypeDomain (· ∈ K.vertices)).embDomain i
  have hy : ∀ v, y (e v) = x.1 v := fun v => Finsupp.embDomain_apply_self i _ v
  have hy' : ∀ w ∉ L.vertices, y w = 0 := fun w hw => Finsupp.embDomain_of_notMem_range _ _ _ <| by
    rintro ⟨v, rfl⟩
    exact hw (e v).2
  classical
  let s := x.1.support.subtype (· ∈ K.vertices)
  have hs : s.map (Function.Embedding.subtype _) = x.1.support :=
    Finset.subtype_map_of_mem fun v hv => mem_vertices (support_mem x) hv
  obtain ⟨h0, h1, -⟩ := (mem_space_onFinsupp_iff_support K x.1).1 x.2
  refine ⟨⟨y, (mem_space_onFinsupp L y).2 ⟨_, (he s).1 (hs ▸ support_mem x), fun w => ?_, ?_,
    fun w hw => ?_⟩⟩, hy⟩
  · by_cases hw : w ∈ L.vertices
    · obtain ⟨v, hv⟩ := e.surjective ⟨w, hw⟩
      rw [← show (e v : W) = w from congrArg Subtype.val hv, hy]
      exact h0 v
    · rw [hy' w hw]
  · rw [Finset.sum_map]
    refine (Finset.sum_congr rfl fun v _ => hy v).trans ?_
    rw [← h1, coordSum_eq_sum (s := x.1.support) fun v hv => Finsupp.notMem_support_iff.1 hv, ← hs,
      Finset.sum_map]
    rfl
  · by_cases hw' : w ∈ L.vertices
    · obtain ⟨v, hv⟩ := e.surjective ⟨w, hw'⟩
      have hvw : (e v : W) = w := congrArg Subtype.val hv
      rw [← hvw, hy]
      by_contra h
      exact hw (Finset.mem_map.2 ⟨v, Finset.mem_subtype.2 (Finsupp.mem_support_iff.2 h), hvw⟩)
    · exact hy' w hw'

/-- A map that carries the coordinates along a bijection of the vertices is continuous. -/
theorem continuous_of_carries {e : K.vertices ≃ L.vertices} {f : Polyhedron K → Polyhedron L}
    (hf : ∀ x v, (f x).1 (e v) = x.1 v) : Continuous f := by
  refine continuous_induced_rng.2 (continuous_pi fun w => ?_)
  by_cases hw : w ∈ L.vertices
  · obtain ⟨v, hv⟩ := e.surjective ⟨w, hw⟩
    have hvw : (e v : W) = w := congrArg Subtype.val hv
    have : (fun x => (f x).1 w) = fun x => x.1 v := funext fun x => hvw ▸ hf x v
    exact this ▸ (continuous_apply (v : V)).comp continuous_induced_dom
  · exact (funext fun x => apply_eq_zero (f x) hw : (fun x => (f x).1 w) = fun _ => 0) ▸
      continuous_const

/-- A bijection of simplices is given by a homeomorphism of the polyhedra. -/
theorem exists_homeomorph_of_carries {e : K.vertices ≃ L.vertices} (he : CarriesSimplices e) :
    ∃ h : Polyhedron K ≃ₜ Polyhedron L, ∀ x v, (h x).1 (e v) = x.1 v := by
  choose f hf using exists_carried he
  choose g hg using exists_carried he.symm
  refine ⟨⟨⟨f, g, fun x => polyhedron_ext fun v => ?_, fun y => polyhedron_ext fun w => ?_⟩,
    continuous_of_carries hf, continuous_of_carries hg⟩, hf⟩
  · rw [← hf x v, ← hg (f x) (e v), e.symm_apply_apply]
  · rw [← hg y w, ← hf (g y) (e.symm w), e.apply_symm_apply]

/-- A bijective simplicial map is given by a bijection of simplices. -/
theorem exists_carries {f : Polyhedron K → Polyhedron L} (hf : IsSimplicialMap f)
    (hbij : f.Bijective) :
    ∃ e : K.vertices ≃ L.vertices, CarriesSimplices e ∧ ∀ x v, (f x).1 (e v) = x.1 v := by
  have hpt : ∀ v : K.vertices, ∃ x : Polyhedron K, x.1 = Finsupp.single (v : V) 1 := fun v => by
    refine ⟨⟨_, (mem_space_onFinsupp K _).2 ⟨{(v : V)}, v.2, fun i => ?_, ?_, fun i hi => ?_⟩⟩, rfl⟩
    · exact Finsupp.single_nonneg.2 zero_le_one i
    · exact (Finset.sum_singleton _ _).trans Finsupp.single_eq_same
    · exact Finsupp.single_eq_of_ne fun h => hi (Finset.mem_singleton.2 h)
  choose p hp using hpt
  have hψ : ∀ v : K.vertices, ∃ w : L.vertices, (f (p v)).1 = Finsupp.single (w : W) 1 := by
    intro v
    obtain ⟨φ, hφ, hx⟩ := hf {(v : V)} v.2
    rw [Finset.image_singleton] at hφ
    refine ⟨⟨φ v, hφ⟩, ?_⟩
    rw [hx (p v) (hp v ▸ Finsupp.support_single_subset), hp, Finsupp.mapDomain_single]
  choose ψ hψ using hψ
  have hinj : ψ.Injective := fun v v' h => by
    have h1 : p v = p v' := hbij.1 (Subtype.ext (by rw [hψ, hψ, h]))
    have h2 : Finsupp.single (v : V) (1 : ℝ) = Finsupp.single (v' : V) 1 := by
      rw [← hp, ← hp, h1]
    exact Subtype.ext (Finsupp.single_left_injective one_ne_zero h2)
  -- on a simplex the map is the linear one given by the images of the vertices
  have hface : ∀ s ∈ K.faces, ∃ φ : V → W, s.image φ ∈ L.faces ∧
      (∀ v : K.vertices, (v : V) ∈ s → φ v = ψ v) ∧
      ∀ x : Polyhedron K, x.1.support ⊆ s → (f x).1 = x.1.mapDomain φ := fun s hs => by
    obtain ⟨φ, hφ, hx⟩ := hf s hs
    refine ⟨φ, hφ, fun v hv => ?_, hx⟩
    have h := hx (p v) (by
      rw [hp]
      exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hv))
    rw [hψ, hp, Finsupp.mapDomain_single] at h
    exact (Finsupp.single_left_injective one_ne_zero h).symm
  have hcoord : ∀ x v, (f x).1 (ψ v) = x.1 v := fun x v => by
    obtain ⟨φ, -, hφ, hx⟩ := hface _ (support_mem x)
    rw [hx x subset_rfl, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum,
      Finset.sum_eq_single (v : V)]
    · by_cases hv : (v : V) ∈ x.1.support
      · rw [hφ v hv, Finsupp.single_eq_same]
      · rw [Finsupp.notMem_support_iff.1 hv, Finsupp.single_zero, Finsupp.zero_apply]
    · intro u hu huv
      have hu' := mem_vertices (support_mem x) hu
      refine Finsupp.single_eq_of_ne fun h => huv ?_
      exact congrArg Subtype.val (hinj (Subtype.ext (h.trans (hφ ⟨u, hu'⟩ hu)))).symm
    · intro hv
      rw [Finsupp.notMem_support_iff.1 hv, Finsupp.single_zero, Finsupp.zero_apply]
  have hrange : ∀ x, ∀ w ∈ (f x).1.support, ∃ v, (ψ v : W) = w := fun x w hw => by
    obtain ⟨φ, -, hφ, hx⟩ := hface _ (support_mem x)
    rw [hx x subset_rfl] at hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hw)
    exact ⟨⟨u, mem_vertices (support_mem x) hu⟩, (hφ ⟨u, _⟩ hu).symm⟩
  have hsurj : ψ.Surjective := fun w => by
    obtain ⟨y, hy⟩ := exists_support_eq w.2
    obtain ⟨x, rfl⟩ := hbij.2 y
    obtain ⟨v, hv⟩ := hrange x w (hy ▸ Finset.mem_singleton_self _)
    exact ⟨v, Subtype.ext hv⟩
  refine ⟨Equiv.ofBijective ψ ⟨hinj, hsurj⟩, fun s => ⟨fun hs => ?_, fun hs => ?_⟩, hcoord⟩
  · obtain ⟨φ, hφ, hφψ, -⟩ := hface _ hs
    convert hφ using 1
    rw [Finset.map_eq_image, Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun v hv => (hφψ v (Finset.mem_map_of_mem _ hv)).symm
  · obtain ⟨y, hy⟩ := exists_support_eq hs
    obtain ⟨x, rfl⟩ := hbij.2 y
    refine (K.isRelLowerSet_faces (support_mem x)).2 (fun v hv => ?_)
      (Finset.map_nonempty.2 (Finset.map_nonempty.1 (L.isRelLowerSet_faces hs).1))
    obtain ⟨v, hvs, rfl⟩ := Finset.mem_map.1 hv
    rw [Finsupp.mem_support_iff]
    show x.1 (v : V) ≠ 0
    rw [← hcoord, ← Finsupp.mem_support_iff, hy]
    exact Finset.mem_map_of_mem _ hvs

/-- Two complexes are isomorphic exactly when some simplicial map between their polyhedra is a
homeomorphism. -/
theorem isIsomorphic_iff_exists_homeomorph :
    K.IsIsomorphic L ↔ ∃ h : Polyhedron K ≃ₜ Polyhedron L, IsSimplicialMap h := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨h, hh⟩ := exists_homeomorph_of_carries he
    exact ⟨h, isSimplicialMap_of_carries he hh⟩
  · rintro ⟨h, hh⟩
    obtain ⟨e, he, -⟩ := exists_carries hh h.bijective
    exact ⟨e, he⟩

/-- A simplicial map that is a homeomorphism has a simplicial inverse. -/
theorem IsSimplicialMap.symm {h : Polyhedron K ≃ₜ Polyhedron L} (hh : IsSimplicialMap h) :
    IsSimplicialMap h.symm := by
  obtain ⟨e, he, hcoord⟩ := exists_carries hh h.bijective
  refine isSimplicialMap_of_carries he.symm fun y w => ?_
  have := hcoord (h.symm y) (e.symm w)
  rw [h.apply_symm_apply, e.apply_symm_apply] at this
  exact this.symm

end Checks.SimplicialIsomorphism
