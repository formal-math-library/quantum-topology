import Canon.FactorizationHomology.SurfaceDisks
import Canon.FactorizationHomology.Surface.Sanity
import Canon.Lemmas.FactorizationHomology.DiskUnit
import Canon.Lemmas.FactorizationHomology.PlaneCoordinates
import Canon.Lemmas.FactorizationHomology.SurfaceEmbedding
import Canon.Lemmas.FactorizationHomology.SurfaceUnion
import Canon.Lemmas.InfinityCat.OperadicNerveFactor
import Canon.Lemmas.InfinityCat.OperadicNerveInvariant
import Canon.Lemmas.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Tests for the disks among surfaces and for disk algebras

## Disjoint unions of model disks

* a model disk of the kind `b` is a disjoint union of one disk (`Surface.isDiskUnion_disk`), an
  empty surface is a disjoint union of no disks (`Surface.isDiskUnion_of_isEmpty`), and a
  disjoint union of copies of the plane is one of model disks with corners
  (`Surface.IsDiskUnion.corner`);
* value: a disjoint union of model disks is homeomorphic to the topological disjoint union of
  the subsets `{y | y i ≥ 0 for i ∈ σ a}` of the plane (`Surface.IsDiskUnion.exists_homeomorph`),
  and a disjoint union of copies of the plane to `Fin k × ℝ²`
  (`Surface.IsDiskUnion.exists_homeomorph_plain`);
* non-examples: a compact surface with a point, such as the torus
  (`Surface.not_isDiskUnion_of_compactSpace`, `Surface.not_isDiskUnion_torus`); a surface with
  a boundary point, such as the half-plane, is not a disjoint union of copies of the plane
  (`Surface.IsDiskUnion.not_isBoundaryPoint`, `Surface.not_isDiskUnion_plain_halfPlane`).
* value: a disjoint union of model disks has finitely many connected components, one for each
  disk and no more (`Surface.IsDiskUnion.finite_connectedComponents`);
* non-example: an infinite disjoint union of disks, the plane without the vertical lines at the
  integers, which has infinitely many components
  (`Surface.infinite_connectedComponents_restrict_strips`,
  `Surface.exists_opens_plane_not_isDiskUnion`);
* value: a strict morphism from a model disk to the framed plane is a translation
  (`Surface.exists_eq_add_of_isStrict`);
* non-example: the open unit disc and the half-plane `y < 0` of the framed plane, on which the
  second coordinate is bounded above (`Surface.not_isDiskUnion_restrict_of_bddAbove`).

## The simplicial sets of disks

* a vertex of `(Mfld2Op s).1` lies in `Disk2Op s b` exactly when every member of its family is a
  disjoint union of model disks (`mem_disk2Op_vertex_iff`, `vertex_mem_disk2Op_iff`,
  `pt_mem_disk2Op_iff`), and a simplex lies in it exactly when its vertices do
  (`mem_disk2Op_iff_forall_vertex`); so an edge between two families of disks is an edge of
  `Disk2Op s b` (`edge_mem_disk2Op_iff`);
* examples: the model disks, the empty surface, the disjoint union of two planes
  (`exists_pt_mem_disk2Op_two_planes`), the empty family; the disks without boundary are
  among the disks with corners (`disk2Op_plain_le_corner`);
* non-examples: the torus, a family with a member that is not a disjoint union of disks, and,
  for the disks without boundary, the half-plane.
* non-example: the plane without the vertical lines at the integers, an infinite disjoint union
  of open strips, is not a disk of either kind (`exists_opens_plane_pt_not_mem_disk2Op`).

## The symmetric monoidal ∞-category of disks

* the disks, with disjoint union, are a symmetric monoidal ∞-category
  (`isSymmetricMonoidal_disk2Op`);
* the unit is the empty surface: the edge from the empty family to an empty surface is
  coCartesian (`isCoCartesianEdge_edge_ofEmpty`), and the edge to the plane is not;
* the tensor product is the disjoint union: two disjoint unions of disks `A` and `B` embed in
  a disjoint union of disks `S` with disjoint images that cover `S` such that the edge of the
  two embeddings, from the family `(A, B)` to `S`, is coCartesian
  (`exists_isCoCartesianEdge_edge_ofPair`); a coCartesian edge covers its target
  (`exists_nonempty_of_isCoCartesianEdge`).

## Disk algebras

* a disk algebra sends a family of `k` disks to an object over `⟨k⟩`
  (`IsDiskAlgebra.comp_eq`), so a disk to an object of the underlying ∞-category
  (`IsDiskAlgebra.app_pt`);
* a disk algebra sends the empty surface to a unit object (`IsDiskAlgebra.exists_unit_edge`)
  and a disjoint union of two disjoint unions of disks to a tensor product of its values
  (`IsDiskAlgebra.exists_tensor_edge`);
* examples: the identity of the disks, a disk algebra in the disks themselves
  (`isDiskAlgebra_id`); the structure map of the disks, the terminal algebra
  (`isDiskAlgebra_proj`); the composite of a disk algebra with a symmetric monoidal functor
  (`IsDiskAlgebra.comp`); in truth values, where the tensor product is the disjunction, the
  invariants "false" and "non-empty" (`isDiskAlgebra_false`, `isDiskAlgebra_nonempty`);
* non-examples: a constant map (`not_isDiskAlgebra_const`); the invariant "true", a map over
  the nerve of pointed finite sets that does not send the unit to the unit
  (`not_isDiskAlgebra_true`).
-/

namespace FactorizationHomology

universe u

open CategoryTheory Simplicial Opposite Set
open scoped Manifold

variable {s : Bool} {b : Bool}

namespace Surface

/-! ### Disjoint unions of model disks -/

/-- Example. A model disk of the kind `b` is a disjoint union of model disks: of itself. -/
theorem isDiskUnion_disk {σ : Finset (Fin 2)} (hσ : σ ∈ Surface.diskModels b) :
    IsDiskUnion b (disk.{u} s σ) :=
  ⟨1, fun _ => σ, fun _ => 𝟙 _, fun _ => hσ, fun _ => Hom.isStrict_id _,
    fun a a' h => absurd (Subsingleton.elim a a') h,
    iUnion_eq_univ_iff.2 fun x => ⟨0, x, by rw [Hom.toContinuousMap_id]; rfl⟩⟩

/-- Example. The plane is a disjoint union of copies of the plane, and of model disks with
corners. -/
theorem isDiskUnion_plane (b : Bool) : IsDiskUnion b (plane.{u} s) :=
  isDiskUnion_disk (by cases b <;> decide)

/-- Example. An empty surface is the disjoint union of no disks. -/
theorem isDiskUnion_of_isEmpty (b : Bool) (M : Surface.{u} s) [IsEmpty M] :
    IsDiskUnion b M :=
  ⟨0, Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0,
    eq_univ_of_forall fun x => isEmptyElim x⟩

/-- A disjoint union of copies of the plane is a disjoint union of model disks with corners. -/
theorem IsDiskUnion.corner {M : Surface.{u} s} (h : IsDiskUnion false M) :
    IsDiskUnion true M := by
  obtain ⟨k, σ, φ, hσ, hφ, hdisj, hcover⟩ := h
  refine ⟨k, σ, φ, fun a => ?_, hφ, hdisj, hcover⟩
  have h1 : σ a = ∅ := Finset.mem_singleton.1 (hσ a)
  rw [h1]
  decide

/-- Value. A disjoint union of model disks is homeomorphic to the topological disjoint union of
the corresponding subsets of the plane, those where the coordinates in `σ a` are nonnegative. -/
theorem IsDiskUnion.exists_homeomorph {M : Surface.{u} s} (h : IsDiskUnion b M) :
    ∃ (k : ℕ) (σ : Fin k → Finset (Fin 2)), (∀ a, σ a ∈ Surface.diskModels b) ∧
      Nonempty (M ≃ₜ Σ a : Fin k, {y : EuclideanSpace ℝ (Fin 2) // ∀ i ∈ σ a, 0 ≤ y i}) := by
  obtain ⟨k, σ, φ, hσ, -, hdisj, hcover⟩ := h
  refine ⟨k, σ, hσ, ?_⟩
  let g : (Σ a : Fin k, {y : EuclideanSpace ℝ (Fin 2) // ∀ i ∈ σ a, 0 ≤ y i}) → M :=
    fun p => Hom.toContinuousMap (φ p.1) ((diskHomeomorph s (σ p.1)).symm p.2)
  have hcont : Continuous g :=
    continuous_sigma fun a => (Hom.toContinuousMap (φ a)).continuous.comp
      (diskHomeomorph s (σ a)).symm.continuous
  have hopen : IsOpenMap g :=
    isOpenMap_sigma.2 fun a => (Hom.isOpenEmbedding (φ a)).isOpenMap.comp
      (diskHomeomorph s (σ a)).symm.isOpenMap
  have hinj : Function.Injective g := by
    rintro ⟨a, x⟩ ⟨a', x'⟩ hxx'
    by_cases haa' : a = a'
    · subst haa'
      obtain rfl : x = x' := (diskHomeomorph s (σ a)).symm.injective (Hom.injective (φ a) hxx')
      rfl
    · exact absurd hxx' fun hxx' => Set.disjoint_left.1 (hdisj haa') ⟨_, rfl⟩ ⟨_, hxx'.symm⟩
  have hsurj : Function.Surjective g := fun m => by
    obtain ⟨a, x, rfl⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ m)
    exact ⟨⟨a, diskHomeomorph s (σ a) x⟩, by simp [g]⟩
  exact ⟨((Equiv.ofBijective g ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hcont hopen).symm⟩

/-- Value. A disjoint union of copies of the plane is homeomorphic to `Fin k × ℝ²`. -/
theorem IsDiskUnion.exists_homeomorph_plain {M : Surface.{u} s} (h : IsDiskUnion false M) :
    ∃ k : ℕ, Nonempty (M ≃ₜ Fin k × EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨k, σ, hσ, ⟨e⟩⟩ := h.exists_homeomorph
  have hσ' : ∀ a, σ a = ∅ := fun a => Finset.mem_singleton.1 (hσ a)
  have hc : ∀ a : Fin k, Continuous fun y : EuclideanSpace ℝ (Fin 2) =>
      (⟨a, ⟨y, fun i hi => absurd hi (by rw [hσ' a]; exact Finset.notMem_empty i)⟩⟩ :
        Σ a : Fin k, {y : EuclideanSpace ℝ (Fin 2) // ∀ i ∈ σ a, 0 ≤ y i}) := fun a =>
    continuous_sigmaMk.comp (Continuous.subtype_mk continuous_id _)
  let e' : (Σ a : Fin k, {y : EuclideanSpace ℝ (Fin 2) // ∀ i ∈ σ a, 0 ≤ y i}) ≃ₜ
      Fin k × EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun p => (p.1, p.2.1)
      invFun := fun p => ⟨p.1, ⟨p.2, fun i hi =>
        absurd hi (by rw [hσ' p.1]; exact Finset.notMem_empty i)⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_sigma fun a =>
        continuous_const.prodMk continuous_subtype_val
      continuous_invFun := continuous_prod_of_discrete_left.2 hc }
  exact ⟨k, ⟨e.trans e'⟩⟩

/-- A model disk is not compact. -/
theorem not_compactSpace_disk (s : Bool) (σ : Finset (Fin 2)) :
    ¬ CompactSpace (disk.{u} s σ) := by
  intro h
  have h1 : CompactSpace {y : EuclideanSpace ℝ (Fin 2) // ∀ i ∈ σ, 0 ≤ y i} :=
    (diskHomeomorph s σ).compactSpace
  have h2 : IsCompact ({y | ∀ i ∈ σ, 0 ≤ y i} : Set (EuclideanSpace ℝ (Fin 2))) :=
    isCompact_iff_compactSpace.2 h1
  obtain ⟨B, hB⟩ := (h2.image (EuclideanSpace.proj (0 : Fin 2)).continuous).bddAbove
  let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ => max B 0 + 1
  have hd : d ∈ ({y | ∀ i ∈ σ, 0 ≤ y i} : Set (EuclideanSpace ℝ (Fin 2))) := fun i _ => by
    change 0 ≤ max B 0 + 1
    positivity
  have h3 : max B 0 + 1 ≤ B := hB ⟨d, hd, rfl⟩
  linarith [le_max_left B 0]

/-- Non-example. A compact surface with a point is not a disjoint union of model disks: each
of the disks would be open and closed in it, hence compact. -/
theorem not_isDiskUnion_of_compactSpace (b : Bool) (M : Surface.{u} s) [CompactSpace M]
    [Nonempty M] : ¬ IsDiskUnion b M := by
  rintro ⟨k, σ, φ, -, -, hdisj, hcover⟩
  obtain ⟨m⟩ := ‹Nonempty M›
  obtain ⟨a, ha⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ m)
  have hcompl : (range (Hom.toContinuousMap (φ a)))ᶜ =
      ⋃ a' ∈ ({a}ᶜ : Set (Fin k)), range (Hom.toContinuousMap (φ a')) := by
    ext x
    simp only [mem_compl_iff, mem_iUnion, mem_singleton_iff, exists_prop]
    constructor
    · intro hx
      obtain ⟨a', ha'⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ x)
      exact ⟨a', fun h => hx (h ▸ ha'), ha'⟩
    · rintro ⟨a', hne, ha'⟩ hx
      exact Set.disjoint_left.1 (hdisj hne) ha' hx
  have hclosed : IsClosed (range (Hom.toContinuousMap (φ a))) := by
    rw [← isOpen_compl_iff, hcompl]
    exact isOpen_biUnion fun a' _ => (Hom.isOpenEmbedding (φ a')).isOpen_range
  have hcompact : CompactSpace (disk.{u} s (σ a)) := by
    rw [← isCompact_univ_iff, (Hom.isOpenEmbedding (φ a)).isEmbedding.isCompact_iff, image_univ]
    exact hclosed.isCompact
  exact not_compactSpace_disk s (σ a) hcompact

/-- Non-example. The torus is not a disjoint union of model disks. -/
theorem not_isDiskUnion_torus (b : Bool) (s : Bool) :
    ¬ IsDiskUnion b (torus s) := by
  have h1 := compactSpace_torus s
  have h2 : Nonempty (torus s) := by
    rw [coe_torus]
    exact ⟨0⟩
  exact not_isDiskUnion_of_compactSpace b (torus s)

/-- Non-example. The half-plane is not a disjoint union of copies of the plane: the origin is a
boundary point. -/
theorem not_isDiskUnion_plain_halfPlane (s : Bool) :
    ¬ IsDiskUnion false (disk.{u} s {1}) := fun h =>
  h.not_isBoundaryPoint ((diskHomeomorph s {1}).symm ⟨0, fun i _ => le_rfl⟩) (by
    rw [isBoundaryPoint_disk_iff]
    exact ⟨1, Finset.mem_singleton_self 1, by simp⟩)

/-- A model disk is connected. -/
theorem connectedSpace_disk (s : Bool) (σ : Finset (Fin 2)) : ConnectedSpace (disk.{u} s σ) := by
  have hconv : Convex ℝ ({y | ∀ i ∈ σ, 0 ≤ y i} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro x hx y hy t r ht hr _ i hi
    have h1 := hx i hi
    have h2 := hy i hi
    change 0 ≤ t * x i + r * y i
    positivity
  have hne : ({y | ∀ i ∈ σ, 0 ≤ y i} : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
    ⟨0, fun i _ => le_rfl⟩
  have h1 : ConnectedSpace {y : EuclideanSpace ℝ (Fin 2) // ∀ i ∈ σ, 0 ≤ y i} :=
    isConnected_iff_connectedSpace.1 ⟨hne, hconv.isPreconnected⟩
  exact (diskHomeomorph s σ).symm.surjective.connectedSpace (diskHomeomorph s σ).symm.continuous

/-- Value. A disjoint union of model disks has finitely many connected components: it is
covered by the images of finitely many disks, each of which is connected.  So a surface with
infinitely many components is not a disjoint union of disks. -/
theorem IsDiskUnion.finite_connectedComponents {M : Surface.{u} s} (h : IsDiskUnion b M) :
    Finite (ConnectedComponents M) := by
  obtain ⟨k, σ, φ, -, -, -, hcover⟩ := h
  have hconn : ∀ a, ConnectedSpace (disk.{u} s (σ a)) := fun a => connectedSpace_disk s (σ a)
  let f : Fin k → ConnectedComponents M := fun a =>
    ConnectedComponents.mk (Hom.toContinuousMap (φ a) (Classical.arbitrary _))
  refine Finite.of_surjective f fun c => ?_
  obtain ⟨m, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨a, x, rfl⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ m)
  refine ⟨a, ConnectedComponents.coe_eq_coe'.2 ?_⟩
  exact (isPreconnected_range (Hom.toContinuousMap (φ a)).continuous).subset_connectedComponent
    ⟨x, rfl⟩ ⟨_, rfl⟩

/-- Value. The plane without the vertical lines whose first coordinate is an integer, the
disjoint union of the open strips between consecutive lines, has infinitely many connected
components: the points `(n + 1/2, 0)` lie in different ones. -/
theorem infinite_connectedComponents_restrict_strips (s : Bool)
    (U : TopologicalSpace.Opens (plane.{u} s))
    (hU : ∀ p, p ∈ U ↔ ∀ n : ℤ, (diskHomeomorph s ∅ p).1 0 ≠ n) :
    Infinite (ConnectedComponents ((plane.{u} s).restrict U)) := by
  let c : (plane.{u} s).restrict U → ℝ := fun p => (diskHomeomorph s ∅ p.1).1 0
  have hc : Continuous c :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp ((diskHomeomorph s ∅).continuous.comp continuous_subtype_val))
  have hmem : ∀ k : ℕ, (diskHomeomorph s ∅).symm
      ⟨WithLp.toLp 2 fun _ => (k : ℝ) + 1 / 2, fun i hi => absurd hi (Finset.notMem_empty i)⟩ ∈
        U := by
    intro k
    refine (hU _).2 fun z hz => ?_
    rw [Homeomorph.apply_symm_apply] at hz
    change (k : ℝ) + 1 / 2 = (z : ℝ) at hz
    have h2 : ((2 * z : ℤ) : ℝ) = ((2 * k + 1 : ℤ) : ℝ) := by push_cast; linarith
    have h3 : 2 * z = 2 * (k : ℤ) + 1 := by exact_mod_cast h2
    omega
  let q : ℕ → (plane.{u} s).restrict U := fun k => ⟨_, hmem k⟩
  have hq : ∀ k, c (q k) = (k : ℝ) + 1 / 2 := fun k => by
    change ((diskHomeomorph s ∅) ((diskHomeomorph s ∅).symm _)).1 0 = _
    rw [Homeomorph.apply_symm_apply]
  have hclopen : ∀ m : ℕ, IsClopen (c ⁻¹' Iio (m : ℝ)) := by
    intro m
    refine ⟨?_, isOpen_Iio.preimage hc⟩
    have h1 : (c ⁻¹' Iio (m : ℝ))ᶜ = c ⁻¹' Ioi (m : ℝ) := by
      ext p
      simp only [mem_compl_iff, mem_preimage, mem_Iio, mem_Ioi, not_lt]
      refine ⟨fun h => lt_of_le_of_ne h fun h' => (hU p.1).1 p.2 m ?_, le_of_lt⟩
      rw [Int.cast_natCast]
      exact h'.symm
    rw [← isOpen_compl_iff, h1]
    exact isOpen_Ioi.preimage hc
  have hlt : ∀ k m : ℕ, k < m → ConnectedComponents.mk (q k) ≠ ConnectedComponents.mk (q m) := by
    intro k m hkm h
    have h1 : q m ∈ connectedComponent (q k) := ConnectedComponents.coe_eq_coe'.1 h.symm
    have h2 : c (q k) < m := by
      rw [hq]
      have : (k : ℝ) + 1 ≤ m := by exact_mod_cast hkm
      linarith
    have h3 : c (q m) < m := (hclopen m).connectedComponent_subset h2 h1
    rw [hq] at h3
    linarith
  refine Infinite.of_injective (fun k => ConnectedComponents.mk (q k)) fun k m h => ?_
  by_contra hne
  rcases lt_or_gt_of_ne hne with h' | h'
  · exact hlt k m h' h
  · exact hlt m k h' h.symm

/-- Non-example. The plane without the vertical lines at the integers, an open subset of the
plane with the restricted framing or orientation, is not a disjoint union of model disks: it
is the union of infinitely many disjoint open strips, and a disjoint union of disks is a
finite one. -/
theorem exists_opens_plane_not_isDiskUnion (s b : Bool) :
    ∃ U : TopologicalSpace.Opens (plane.{u} s),
      (∀ p, p ∈ U ↔ ∀ n : ℤ, (diskHomeomorph s ∅ p).1 0 ≠ n) ∧
        ¬ IsDiskUnion b ((plane.{u} s).restrict U) := by
  have hopen : IsOpen ((fun p : plane.{u} s => (diskHomeomorph s ∅ p).1 0) ⁻¹'
      (range ((↑) : ℤ → ℝ))ᶜ) :=
    Int.isClosedEmbedding_coe_real.isClosed_range.isOpen_compl.preimage
      ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp (diskHomeomorph s ∅).continuous))
  have hmem : ∀ p : plane.{u} s, p ∈ (⟨_, hopen⟩ : TopologicalSpace.Opens (plane.{u} s)) ↔
      ∀ n : ℤ, (diskHomeomorph s ∅ p).1 0 ≠ n := fun p =>
    ⟨fun h n hn => h ⟨n, hn.symm⟩, fun h ⟨n, hn⟩ => h n hn.symm⟩
  refine ⟨⟨_, hopen⟩, hmem, fun h => ?_⟩
  have := infinite_connectedComponents_restrict_strips.{u} s ⟨_, hopen⟩ hmem
  exact not_finite_iff_infinite.2 inferInstance h.finite_connectedComponents

/-- Value. A strict morphism from a model disk to the framed plane is a translation: its
differential carries the coordinate vector fields to the coordinate vector fields. -/
theorem exists_eq_add_of_isStrict (σ : Finset (Fin 2)) (g : disk.{u} true σ ⟶ plane.{u} true)
    (hg : Hom.IsStrict g) :
    ∃ c : EuclideanSpace ℝ (Fin 2), ∀ p,
      (diskHomeomorph true ∅ (Hom.toContinuousMap g p)).1 = (diskHomeomorph true σ p).1 + c := by
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y =>
    orthantCorners ∅ (ModelDisk.down (Hom.toContinuousMap g
      (ModelDisk.up ((orthantCorners σ).symm y))))
  have hF : ∀ y ∈ range (orthantCorners σ), HasFDerivWithinAt F
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) (range (orthantCorners σ)) y := by
    rintro _ ⟨x, rfl⟩
    have h2 : (show EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderiv (disk.{u} true σ).corners (plane.{u} true).corners (Hom.toContinuousMap g)
          (ModelDisk.up x)) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
      refine ContinuousLinearMap.ext fun v => ?_
      have h3 := FramedEmbedding.homotopy_zero g (ModelDisk.up x) v
      rw [show FramedEmbedding.homotopy g (ModelDisk.up x, 0) = 1 from hg _] at h3
      exact h3.symm
    exact HasFDerivWithinAt.congr_fderiv
      ((Hom.isEmbedding g).mdifferentiableAt (ModelDisk.up x)).hasMFDerivAt.2 h2
  have hconv : Convex ℝ (range (orthantCorners σ)) := by
    rw [range_orthantCorners]
    exact Orthant.convex σ
  have hc : ∀ y ∈ range (orthantCorners σ), ∀ z ∈ range (orthantCorners σ),
      F z - z = F y - y := by
    intro y hy z hz
    have h4 := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun y => F y - y)
      (f' := fun _ => 0) (C := 0) (fun w hw => by
        have h5 := (hF w hw).sub (hasFDerivWithinAt_id w _)
        rwa [sub_self] at h5) (fun w _ => by simp) hy hz
    rw [zero_mul] at h4
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h4)
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ range (orthantCorners σ) := by
    rw [range_orthantCorners]
    exact fun i _ => le_rfl
  refine ⟨F 0, fun p => ?_⟩
  have h6 := hc _ h0 _ (mem_range_self (ModelDisk.down p))
  have h7 : F (orthantCorners σ (ModelDisk.down p)) =
      Orthant.val (ModelDisk.down (Hom.toContinuousMap g p)) := by
    simp only [F, ModelWithCorners.left_inv]
    rfl
  rw [h7, sub_zero, sub_eq_iff_eq_add'] at h6
  exact h6

/-- Non-example. A non-empty open subset of the framed plane on which the second coordinate is
bounded above, such as the open unit disc or the half-plane `y < 0`, is not a disjoint union of
model disks: these carry their standard framings, so that a model disk in it would be a
translate of the plane, of a half-plane or of the quadrant. -/
theorem not_isDiskUnion_restrict_of_bddAbove (b : Bool)
    (U : TopologicalSpace.Opens (plane.{u} true)) (hne : (U : Set (plane.{u} true)).Nonempty)
    (hU : BddAbove ((fun x => (planeHomeo.{u} true x).2) '' (U : Set (plane.{u} true)))) :
    ¬ IsDiskUnion b ((plane.{u} true).restrict U) := by
  rintro ⟨k, σ, φ, -, hφ, -, hcover⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨B, hB⟩ := hU
  obtain ⟨a, -⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ (⟨x, hx⟩ : (plane.{u} true).restrict U))
  obtain ⟨c, hc⟩ := exists_eq_add_of_isStrict (σ a) (φ a ≫ (plane.{u} true).ofRestrict U)
    ((hφ a).comp (isStrict_ofRestrict _ U))
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ => max (B - c 1) 0 + 1
  have hy : ∀ i ∈ σ a, 0 ≤ y i := fun i _ => by
    change 0 ≤ max (B - c 1) 0 + 1
    positivity
  have h1 : Orthant.val (ModelDisk.down (Hom.toContinuousMap (φ a) (ModelDisk.up ⟨y, hy⟩)).1) =
      y + c := hc (ModelDisk.up ⟨y, hy⟩)
  have h2 : Orthant.val (ModelDisk.down
      (Hom.toContinuousMap (φ a) (ModelDisk.up ⟨y, hy⟩)).1) 1 ≤ B :=
    hB (mem_image_of_mem _ (Hom.toContinuousMap (φ a) (ModelDisk.up ⟨y, hy⟩)).2)
  rw [h1] at h2
  change max (B - c 1) 0 + 1 + c 1 ≤ B at h2
  linarith [le_max_left (B - c 1) 0]

end Surface

open InfinityCat

/-! ### The simplicial sets of disks -/

/-- A vertex of `(Mfld2Op s).1` lies in `Disk2Op s b` exactly when every member of the family it
stands for is a disjoint union of model disks of the kind `b`. -/
theorem mem_disk2Op_vertex_iff (S : (Mfld2Op.{u} s).1 _⦋0⦌) :
    S ∈ (Disk2Op s b).obj (op ⦋0⦌) ↔
      ∀ i, Surface.IsDiskUnion b ((OperadicNerve.family S).2 i) :=
  vertex_mem_fullSubcomplex_iff S

/-- The vertex of a family of surfaces lies in `Disk2Op s b` exactly when every member is a
disjoint union of model disks. -/
theorem vertex_mem_disk2Op_iff
    (X : OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s)) :
    (OperadicNerve.vertex X : (Mfld2Op.{u} s).1 _⦋0⦌) ∈ (Disk2Op s b).obj (op ⦋0⦌) ↔
      ∀ i, Surface.IsDiskUnion b (X.2 i) :=
  mem_disk2Op_vertex_iff _

/-- The vertex of a surface `M` lies in `Disk2Op s b` exactly when `M` is a disjoint union of
model disks. -/
theorem pt_mem_disk2Op_iff (M : Surface.{u} s) :
    Mfld2Op.pt M ∈ (Disk2Op s b).obj (op ⦋0⦌) ↔ Surface.IsDiskUnion b M :=
  (mem_disk2Op_vertex_iff _).trans ⟨fun h => h (0 : Fin 1), fun h _ => h⟩

/-- `Disk2Op s b` is a full simplicial subset of `(Mfld2Op s).1`: a simplex lies in it as soon as
all of its vertices do. -/
theorem mem_disk2Op_iff_forall_vertex {Δ : SimplexCategoryᵒᵖ} (x : (Mfld2Op.{u} s).1.obj Δ) :
    x ∈ (Disk2Op s b).obj Δ ↔
      ∀ v : ⦋0⦌ ⟶ Δ.unop, (Mfld2Op.{u} s).1.map v.op x ∈ (Disk2Op s b).obj (op ⦋0⦌) :=
  forall_congr' fun _ => (vertex_mem_fullSubcomplex_iff _).symm

/-- The edge of a morphism of families of surfaces lies in `Disk2Op s b` exactly when its
source and its target are families of disjoint unions of model disks. -/
theorem edge_mem_disk2Op_iff
    {X Y : OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s)}
    (F : X ⟶ Y) :
    (OperadicNerve.edge F : (Mfld2Op.{u} s).1 _⦋1⦌) ∈ (Disk2Op s b).obj (op ⦋1⦌) ↔
      (OperadicNerve.vertex X : (Mfld2Op.{u} s).1 _⦋0⦌) ∈ (Disk2Op s b).obj (op ⦋0⦌) ∧
        (OperadicNerve.vertex Y : (Mfld2Op.{u} s).1 _⦋0⦌) ∈ (Disk2Op s b).obj (op ⦋0⦌) := by
  have h1 : (Mfld2Op.{u} s).1.map (SimplexCategory.δ 1).op (OperadicNerve.edge F) =
      OperadicNerve.vertex X := OperadicNerve.δ_one_edge F
  have h0 : (Mfld2Op.{u} s).1.map (SimplexCategory.δ 0).op (OperadicNerve.edge F) =
      OperadicNerve.vertex Y := OperadicNerve.δ_zero_edge F
  refine (mem_disk2Op_iff_forall_vertex (s := s) (b := b) (Δ := op ⦋1⦌)
    (OperadicNerve.edge F)).trans ?_
  constructor
  · intro h
    exact ⟨h1 ▸ h (SimplexCategory.δ 1), h0 ▸ h (SimplexCategory.δ 0)⟩
  · rintro ⟨hX, hY⟩ v
    obtain rfl | rfl : v = SimplexCategory.δ 1 ∨ v = SimplexCategory.δ 0 := by
      have h := SimplexCategory.eq_const_of_zero v
      have h1 := SimplexCategory.eq_const_of_zero (SimplexCategory.δ (1 : Fin 2))
      have h0 := SimplexCategory.eq_const_of_zero (SimplexCategory.δ (0 : Fin 2))
      generalize v.toOrderHom 0 = i at h
      subst h
      rw [h1, h0]
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rw [h1]
      exact hX
    · rw [h0]
      exact hY

/-- The disks are a full simplicial subset: an edge of the simplicial set of surfaces between
two vertices of `Disk2Op s b` is an edge of `Disk2Op s b`. -/
theorem mem_disk2Op_of_δ_mem (x : (Mfld2Op.{u} s).1 _⦋1⦌)
    (h₁ : (Mfld2Op.{u} s).1.δ 1 x ∈ (Disk2Op s b).obj (op ⦋0⦌))
    (h₀ : (Mfld2Op.{u} s).1.δ 0 x ∈ (Disk2Op s b).obj (op ⦋0⦌)) :
    x ∈ (Disk2Op s b).obj (op ⦋1⦌) := by
  obtain ⟨X, Y, F, rfl⟩ := OperadicNerve.exists_edge_eq x
  exact (edge_mem_disk2Op_iff F).2
    ⟨(OperadicNerve.δ_one_edge F) ▸ h₁, (OperadicNerve.δ_zero_edge F) ▸ h₀⟩

/-- Example. The vertex of a model disk of the kind `b` lies in `Disk2Op s b`. -/
theorem pt_disk_mem_disk2Op {σ : Finset (Fin 2)} (hσ : σ ∈ Surface.diskModels b) :
    Mfld2Op.pt (Surface.disk.{u} s σ) ∈ (Disk2Op s b).obj (op ⦋0⦌) :=
  (pt_mem_disk2Op_iff _).2 (Surface.isDiskUnion_disk hσ)

/-- Example. The plane is a disk of both kinds. -/
theorem pt_plane_mem_disk2Op (s : Bool) (b : Bool) :
    Mfld2Op.pt (Surface.plane.{u} s) ∈ (Disk2Op s b).obj (op ⦋0⦌) :=
  (pt_mem_disk2Op_iff _).2 (Surface.isDiskUnion_plane b)

/-- Example. The half-plane `ℝ × ℝ≥0` is a disk with corners. -/
theorem pt_halfPlane_mem_disk2Op_corner (s : Bool) :
    Mfld2Op.pt (Surface.disk.{u} s {1}) ∈ (Disk2Op s true).obj (op ⦋0⦌) :=
  pt_disk_mem_disk2Op (by decide)

/-- Example. The quadrant `ℝ≥0 × ℝ≥0` is a disk with corners. -/
theorem pt_quadrant_mem_disk2Op_corner (s : Bool) :
    Mfld2Op.pt (Surface.disk.{u} s {0, 1}) ∈ (Disk2Op s true).obj (op ⦋0⦌) :=
  pt_disk_mem_disk2Op (by decide)

/-- Example. The empty surface, the empty open subset of any surface, is a disjoint union of
no disks. -/
theorem pt_restrict_bot_mem_disk2Op (b : Bool) (M : Surface.{u} s) :
    Mfld2Op.pt (M.restrict ⊥) ∈ (Disk2Op s b).obj (op ⦋0⦌) :=
  have : IsEmpty (M.restrict ⊥) := ⟨fun x => x.2⟩
  (pt_mem_disk2Op_iff _).2 (Surface.isDiskUnion_of_isEmpty b _)

/-- Example. The disjoint union of two planes is a disk of both kinds: there is a surface `S`
covered by the disjoint images of two morphisms from the plane whose object lies in
`Disk2Op s b`.  So the disks are not only the model disks and the empty surface. -/
theorem exists_pt_mem_disk2Op_two_planes (s b : Bool) :
    ∃ (S : Surface.{u} s) (inl inr : Surface.plane.{u} s ⟶ S),
      Mfld2Op.pt S ∈ (Disk2Op s b).obj (op ⦋0⦌) ∧
        Disjoint (range (Surface.Hom.toContinuousMap inl))
          (range (Surface.Hom.toContinuousMap inr)) ∧
        range (Surface.Hom.toContinuousMap inl) ∪ range (Surface.Hom.toContinuousMap inr) =
          univ := by
  obtain ⟨S, inl, inr, hS, h⟩ := Surface.exists_sum_of_isDiskUnion _ _
    (Surface.isDiskUnion_plane (s := s) b) (Surface.isDiskUnion_plane (s := s) b)
  exact ⟨S, inl, inr, (pt_mem_disk2Op_iff S).2 hS, h.2.1, h.2.2.1⟩

/-- Example. The vertex of the empty family lies in `Disk2Op s b`. -/
theorem vertex_mem_disk2Op_of_eq_zero (b : Bool)
    (X : OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s))
    (h : X.1 = 0) :
    (OperadicNerve.vertex X : (Mfld2Op.{u} s).1 _⦋0⦌) ∈ (Disk2Op s b).obj (op ⦋0⦌) :=
  (vertex_mem_disk2Op_iff X).2 fun i => (Nat.not_lt_zero _ (lt_of_lt_of_eq i.2 h)).elim

/-- The disks without boundary are among the disks with corners. -/
theorem disk2Op_plain_le_corner (s : Bool) :
    Disk2Op.{u} s false ≤ Disk2Op s true := by
  intro Δ x hx
  rw [mem_disk2Op_iff_forall_vertex] at hx ⊢
  intro v
  rw [mem_disk2Op_vertex_iff]
  exact fun i => ((mem_disk2Op_vertex_iff _).1 (hx v) i).corner

/-- Non-example. A vertex one of whose members is not a disjoint union of model disks does
not lie in `Disk2Op s b`. -/
theorem not_mem_disk2Op_of_not_isDiskUnion (S : (Mfld2Op.{u} s).1 _⦋0⦌)
    (i : Fin (OperadicNerve.family S).1)
    (h : ¬ Surface.IsDiskUnion b ((OperadicNerve.family S).2 i)) :
    S ∉ (Disk2Op s b).obj (op ⦋0⦌) :=
  fun hS => h ((mem_disk2Op_vertex_iff S).1 hS i)

/-- Non-example. The torus is not a disk of either kind. -/
theorem pt_torus_not_mem_disk2Op (s : Bool) (b : Bool) :
    Mfld2Op.pt (Surface.torus s) ∉ (Disk2Op s b).obj (op ⦋0⦌) :=
  fun h => Surface.not_isDiskUnion_torus b s ((pt_mem_disk2Op_iff _).1 h)

/-- Non-example. The half-plane is not a disk without boundary. -/
theorem pt_halfPlane_not_mem_disk2Op_plain (s : Bool) :
    Mfld2Op.pt (Surface.disk.{u} s {1}) ∉ (Disk2Op s false).obj (op ⦋0⦌) :=
  fun h => Surface.not_isDiskUnion_plain_halfPlane s ((pt_mem_disk2Op_iff _).1 h)

/-- Non-example. The family of the plane and the half-plane is not a family of disks without
boundary, although its first member is one: every member of a family of disks is a disjoint
union of model disks. -/
theorem vertex_pair_plane_halfPlane_not_mem_disk2Op_plain (s : Bool) :
    (OperadicNerve.vertex (OperadicNerve.Fam.pair (Surface.forget.{u} s)
      (Surface.continuous_comp.{u} s) (Surface.plane s) (Surface.disk s {1})) :
        (Mfld2Op.{u} s).1 _⦋0⦌) ∉ (Disk2Op s false).obj (op ⦋0⦌) :=
  fun h => Surface.not_isDiskUnion_plain_halfPlane s ((vertex_mem_disk2Op_iff _).1 h 1)

/-- Non-example. The plane without the vertical lines at the integers, an infinite disjoint
union of open strips, is not a disk of either kind: the disks are the finite disjoint unions of
model disks. -/
theorem exists_opens_plane_pt_not_mem_disk2Op (s b : Bool) :
    ∃ U : TopologicalSpace.Opens (Surface.plane.{u} s),
      (∀ p, p ∈ U ↔ ∀ n : ℤ, (Surface.diskHomeomorph s ∅ p).1 0 ≠ n) ∧
        Mfld2Op.pt ((Surface.plane.{u} s).restrict U) ∉ (Disk2Op s b).obj (op ⦋0⦌) := by
  obtain ⟨U, hU, h⟩ := Surface.exists_opens_plane_not_isDiskUnion.{u} s b
  exact ⟨U, hU, fun h' => h ((pt_mem_disk2Op_iff _).1 h')⟩

/-- The structure map of the disks sends a disk to the pointed set `⟨1⟩`. -/
theorem ι_comp_proj_app_pt (M : Surface.{u} s)
    (hM : Mfld2Op.pt M ∈ (Disk2Op s b).obj (op ⦋0⦌)) :
    ((Disk2Op.{u} s b).ι ≫ (Mfld2Op s).2).app _ ⟨Mfld2Op.pt M, hM⟩ = NFin.pt 1 :=
  Mfld2Op.proj_pt M

/-! ### The symmetric monoidal ∞-category of disks -/

/-- The disks, with disjoint union, are a symmetric monoidal ∞-category: their structure map
is a coCartesian fibration that satisfies the Segal condition. -/
theorem isSymmetricMonoidal_disk2Op (s b : Bool) :
    IsSymmetricMonoidal ((Disk2Op.{u} s b).ι ≫ (Mfld2Op s).2) :=
  OperadicNerve.isSymmetricMonoidal_memberSubcomplex _ _ (Surface.IsDiskUnion b)
    (Surface.exists_empty s b) fun A B hA hB => Surface.exists_sum_of_isDiskUnion A B hA hB

/-- The unit of the disks is the empty surface: the edge from the empty family to an empty
surface is a coCartesian edge of the disks. -/
theorem isCoCartesianEdge_edge_ofEmpty (b : Bool) (E : Surface.{u} s) [IsEmpty E] :
    IsCoCartesianEdge ((Disk2Op.{u} s b).ι ≫ (Mfld2Op.{u} s).2)
      ⟨OperadicNerve.edge (OperadicNerve.Fam.Hom.ofEmpty (OperadicNerve.Fam.singleObj
        (Surface.forget.{u} s) (Surface.continuous_comp.{u} s) E)),
        edge_ofEmpty_mem_disk2Op b E⟩ :=
  isCoCartesianEdge_disk2Op_edge_ofEmpty b E

/-- A coCartesian edge of the disks, such as the edge from a pair of disks to their disjoint
union, covers its target: a non-empty member of the target receives a non-empty member of the
source. -/
theorem exists_nonempty_of_isCoCartesianEdge
    {X Y : OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s)}
    (F : X ⟶ Y) (hF : OperadicNerve.edge F ∈ (Disk2Op.{u} s b).obj (op ⦋1⦌))
    (he : IsCoCartesianEdge ((Disk2Op.{u} s b).ι ≫ (Mfld2Op.{u} s).2)
      ⟨OperadicNerve.edge F, hF⟩) (j : Fin Y.1) (hj : Nonempty (Y.2 j)) :
    ∃ i, OperadicNerve.Fam.Hom.index F i = some j ∧ Nonempty (X.2 i) :=
  OperadicNerve.exists_index_eq_some_of_isCoCartesianEdge (Disk2Op.{u} s b) F hF he
    ((Surface.plane.{u} s).restrict ⊥) ⟨fun x => x.2⟩
    (fun M hM =>
      have : IsEmpty M := hM
      (Surface.nonempty_unique_hom_of_isEmpty M _).map fun u => u.default)
    (fun G => (edge_mem_disk2Op_iff G).2
      ⟨((edge_mem_disk2Op_iff F).1 hF).1, pt_restrict_bot_mem_disk2Op b _⟩) j hj

/-- Non-example. The plane is not a unit of the disks: the edge from the empty family to the
plane is not coCartesian. -/
theorem not_isCoCartesianEdge_edge_ofEmpty_plane (b : Bool)
    (h : OperadicNerve.edge (OperadicNerve.Fam.Hom.ofEmpty (OperadicNerve.Fam.singleObj
      (Surface.forget.{u} s) (Surface.continuous_comp.{u} s) (Surface.plane s))) ∈
        (Disk2Op.{u} s b).obj (op ⦋1⦌)) :
    ¬ IsCoCartesianEdge ((Disk2Op.{u} s b).ι ≫ (Mfld2Op.{u} s).2) ⟨_, h⟩ := fun he => by
  obtain ⟨i, -⟩ := exists_nonempty_of_isCoCartesianEdge _ h he (0 : Fin 1)
    (Surface.nonempty_disk ∅)
  exact i.elim0

/-- The tensor product of the disks is the disjoint union: two disjoint unions of model disks
`A` and `B` have morphisms to a disjoint union of model disks `S` whose images are disjoint
and cover `S`, such that the edge of the morphism of families from `(A, B)` to `S` with these
two components is a coCartesian edge of the disks. -/
theorem exists_isCoCartesianEdge_edge_ofPair (A B : Surface.{u} s) (hA : A.IsDiskUnion b)
    (hB : B.IsDiskUnion b) :
    ∃ (S : Surface.{u} s) (inl : A ⟶ S) (inr : B ⟶ S)
      (e : OperadicNerve.Fam.pair (Surface.forget.{u} s) (Surface.continuous_comp.{u} s) A B ⟶
        OperadicNerve.Fam.singleObj _ _ S)
      (he : OperadicNerve.edge e ∈ (Disk2Op.{u} s b).obj (op ⦋1⦌)),
      e.1 0 = Sum.inr ⟨0, inl⟩ ∧ e.1 1 = Sum.inr ⟨0, inr⟩ ∧
        Disjoint (range (Surface.Hom.toContinuousMap inl))
          (range (Surface.Hom.toContinuousMap inr)) ∧
        range (Surface.Hom.toContinuousMap inl) ∪ range (Surface.Hom.toContinuousMap inr) =
          univ ∧
        IsCoCartesianEdge ((Disk2Op.{u} s b).ι ≫ (Mfld2Op.{u} s).2)
          ⟨OperadicNerve.edge e, he⟩ := by
  obtain ⟨S, inl, inr, hS, h⟩ := Surface.exists_sum_of_isDiskUnion A B hA hB
  have he : OperadicNerve.edge (OperadicNerve.Fam.Hom.ofPair inl inr h.1.1 h.1.2 h.2.1) ∈
      (Disk2Op.{u} s b).obj (op ⦋1⦌) :=
    edge_mem_disk2Op _ (fun i => by fin_cases i; exacts [hA, hB]) fun _ => hS
  exact ⟨S, inl, inr, _, he, rfl, rfl, h.2.1, h.2.2.1,
    OperadicNerve.isCoCartesianEdge_memberSubcomplex (Surface.IsDiskUnion b) ⟨_, he⟩
      (OperadicNerve.isCoCartesianEdge_edge_ofPair h)⟩

/-! ### Disk algebras -/

variable {V W : SSet.{u + 1}}

/-- A disk algebra lies over the nerve of pointed finite sets: it sends a family of `k` disks
to an object over `⟨k⟩`. -/
theorem IsDiskAlgebra.comp_eq {q : V ⟶ NFin.{u + 1}}
    {A : (Disk2Op.{u} s b : SSet.{u + 1}) ⟶ V} (h : IsDiskAlgebra s b q A) :
    A ≫ q = (Disk2Op.{u} s b).ι ≫ (Mfld2Op s).2 :=
  h.2.1

/-- A disk algebra takes its values in a symmetric monoidal ∞-category. -/
theorem IsDiskAlgebra.isSymmetricMonoidal {q : V ⟶ NFin.{u + 1}}
    {A : (Disk2Op.{u} s b : SSet.{u + 1}) ⟶ V} (h : IsDiskAlgebra s b q A) :
    IsSymmetricMonoidal q :=
  h.1

/-- A disk algebra sends a disk to an object of the underlying ∞-category, an object over the
pointed set `⟨1⟩`. -/
theorem IsDiskAlgebra.app_pt {q : V ⟶ NFin.{u + 1}}
    {A : (Disk2Op.{u} s b : SSet.{u + 1}) ⟶ V} (h : IsDiskAlgebra s b q A) (M : Surface.{u} s)
    (hM : Mfld2Op.pt M ∈ (Disk2Op s b).obj (op ⦋0⦌)) :
    q.app _ (A.app _ ⟨Mfld2Op.pt M, hM⟩) = NFin.pt 1 := by
  have h1 := congrArg (fun φ : (Disk2Op.{u} s b : SSet.{u + 1}) ⟶ NFin.{u + 1} =>
    φ.app (op ⦋0⦌) ⟨Mfld2Op.pt M, hM⟩) h.2.1
  exact h1.trans (Mfld2Op.proj_pt M)

/-- A disk algebra sends coCartesian edges of the disks, such as the edge from a pair of disks
to their disjoint union, to coCartesian edges. -/
theorem IsDiskAlgebra.isCoCartesianEdge_app {q : V ⟶ NFin.{u + 1}}
    {A : (Disk2Op.{u} s b : SSet.{u + 1}) ⟶ V} (h : IsDiskAlgebra s b q A)
    (e : (Disk2Op.{u} s b : SSet.{u + 1}) _⦋1⦌)
    (he : IsCoCartesianEdge ((Disk2Op.{u} s b).ι ≫ (Mfld2Op s).2) e) :
    IsCoCartesianEdge q (A.app _ e) :=
  h.2.2 e he

/-- A disk algebra sends the empty surface to a unit object: its value at an empty surface is
the target of a coCartesian edge over the map `⟨0⟩ → ⟨1⟩`. -/
theorem IsDiskAlgebra.exists_unit_edge {q : V ⟶ NFin.{u + 1}}
    {A : (Disk2Op.{u} s b : SSet.{u + 1}) ⟶ V} (h : IsDiskAlgebra s b q A) (E : Surface.{u} s)
    [IsEmpty E] :
    ∃ e : V _⦋1⦌, q.app _ e = (NFin.fold 0).edge ∧ IsCoCartesianEdge q e ∧
      V.δ 0 e = A.app _ ⟨Mfld2Op.pt E,
        (pt_mem_disk2Op_iff E).2 (Surface.isDiskUnion_of_isEmpty b E)⟩ := by
  refine ⟨A.app _ ⟨_, edge_ofEmpty_mem_disk2Op b E⟩, ?_,
    h.2.2 _ (isCoCartesianEdge_disk2Op_edge_ofEmpty b E), ?_⟩
  · have h1 := congrArg (fun φ : (Disk2Op.{u} s b : SSet.{u + 1}) ⟶ NFin.{u + 1} =>
      φ.app (op ⦋1⦌) ⟨_, edge_ofEmpty_mem_disk2Op b E⟩) h.2.1
    exact h1.trans (OperadicNerve.proj_app_edge_ofEmpty E)
  · refine (SSet.δ_naturality_apply A 0 _).symm.trans (congrArg _ (Subtype.ext ?_))
    exact OperadicNerve.δ_zero_edge _

/-- A disk algebra sends disjoint unions to tensor products: for two disjoint unions of model
disks `D₁` and `D₂` there is a disjoint union of model disks `S`, covered by the disjoint
images of `D₁` and `D₂`, such that the value of the algebra at `S` is the target of a
coCartesian edge over the map `⟨2⟩ → ⟨1⟩` from its value at the family `(D₁, D₂)`. -/
theorem IsDiskAlgebra.exists_tensor_edge {q : V ⟶ NFin.{u + 1}}
    {A : (Disk2Op.{u} s b : SSet.{u + 1}) ⟶ V} (h : IsDiskAlgebra s b q A)
    (D₁ D₂ : Surface.{u} s)
    (hD : OperadicNerve.vertex (OperadicNerve.Fam.pair (Surface.forget.{u} s)
      (Surface.continuous_comp.{u} s) D₁ D₂) ∈ (Disk2Op.{u} s b).obj (op ⦋0⦌)) :
    ∃ (S : Surface.{u} s) (hS : Mfld2Op.pt S ∈ (Disk2Op.{u} s b).obj (op ⦋0⦌)) (inl : D₁ ⟶ S)
      (inr : D₂ ⟶ S) (e : V _⦋1⦌),
      Disjoint (range (Surface.Hom.toContinuousMap inl))
          (range (Surface.Hom.toContinuousMap inr)) ∧
        range (Surface.Hom.toContinuousMap inl) ∪ range (Surface.Hom.toContinuousMap inr) =
          univ ∧
        q.app _ e = (NFin.fold 2).edge ∧ IsCoCartesianEdge q e ∧
        V.δ 1 e = A.app _ ⟨_, hD⟩ ∧ V.δ 0 e = A.app _ ⟨Mfld2Op.pt S, hS⟩ := by
  have hD' := (vertex_mem_disk2Op_iff _).1 hD
  obtain ⟨S, inl, inr, e, he, h₀, h₁, hdisj, hcover, hcc⟩ :=
    exists_isCoCartesianEdge_edge_ofPair D₁ D₂ (hD' 0) (hD' 1)
  have hS := ((edge_mem_disk2Op_iff e).1 he).2
  refine ⟨S, hS, inl, inr, A.app _ ⟨_, he⟩, hdisj, hcover, ?_, h.2.2 _ hcc, ?_, ?_⟩
  · have h1 := congrArg (fun φ : (Disk2Op.{u} s b : SSet.{u + 1}) ⟶ NFin.{u + 1} =>
      φ.app (op ⦋1⦌) ⟨_, he⟩) h.2.1
    refine h1.trans ((OperadicNerve.proj_app_edge e).trans ?_)
    refine congrArg ComposableArrows.mk₁ (funext fun i => ?_)
    fin_cases i
    · exact OperadicNerve.Fam.Hom.index_of_eq_inr e h₀
    · exact OperadicNerve.Fam.Hom.index_of_eq_inr e h₁
  · refine (SSet.δ_naturality_apply A 1 _).symm.trans (congrArg _ (Subtype.ext ?_))
    exact OperadicNerve.δ_one_edge e
  · refine (SSet.δ_naturality_apply A 0 _).symm.trans (congrArg _ (Subtype.ext ?_))
    exact OperadicNerve.δ_zero_edge e

/-- Example. The identity of the disks is a disk algebra in the disks themselves. -/
theorem isDiskAlgebra_id (s : Bool) (b : Bool) :
    IsDiskAlgebra s b ((Disk2Op.{u} s b).ι ≫ (Mfld2Op s).2) (𝟙 _) :=
  ⟨isSymmetricMonoidal_disk2Op s b, Category.id_comp _, fun _ he => he⟩

/-- The composite of a disk algebra with a symmetric monoidal functor is a disk algebra. -/
theorem IsDiskAlgebra.comp {q : V ⟶ NFin.{u + 1}} {q' : W ⟶ NFin.{u + 1}}
    {A : (Disk2Op.{u} s b : SSet.{u + 1}) ⟶ V} {G : V ⟶ W} (h : IsDiskAlgebra s b q A)
    (hq' : IsSymmetricMonoidal q') (hG : IsSymMonFunctor q q' G) :
    IsDiskAlgebra s b q' (A ≫ G) :=
  ⟨hq', by rw [Category.assoc, hG.1, h.2.1], fun e he => hG.2 _ (h.2.2 e he)⟩

/-- Example. The structure map of the disks is a disk algebra in the trivial symmetric monoidal
∞-category, the nerve of pointed finite sets over itself, whose underlying ∞-category is a
point: the terminal algebra. -/
theorem isDiskAlgebra_proj (s b : Bool) :
    IsDiskAlgebra s b (𝟙 NFin.{u + 1}) ((Disk2Op.{u} s b).ι ≫ (Mfld2Op s).2) :=
  ⟨isSymmetricMonoidal_id, Category.comp_id _, fun _ _ => isCoCartesianEdge_id _⟩

/-- Non-example. A constant map to the nerve of pointed finite sets is not a disk algebra
there: it does not send the plane to an object over `⟨1⟩` unless its value is `⟨1⟩`, and it
does not send the empty family to an object over `⟨0⟩` unless its value is `⟨0⟩`. -/
theorem not_isDiskAlgebra_const (s : Bool) (b : Bool) (k : ℕ) :
    ¬ IsDiskAlgebra s b (𝟙 NFin.{u + 1})
      (SSet.const (NFin.pt k) : (Disk2Op.{u} s b : SSet.{u + 1}) ⟶ NFin.{u + 1}) := by
  intro h
  have h1 : (SSet.const (NFin.pt k) : (Disk2Op.{u} s b : SSet.{u + 1}) ⟶ NFin.{u + 1}).app _
      ⟨Mfld2Op.pt (Surface.plane.{u} s), pt_plane_mem_disk2Op s b⟩ = NFin.pt 1 :=
    h.app_pt (Surface.plane.{u} s) (pt_plane_mem_disk2Op s b)
  have h2 : NFin.pt.{u + 1} k = NFin.pt 1 :=
    (const_app_zero (X := (Disk2Op.{u} s b : SSet.{u + 1})) (NFin.pt k) _).symm.trans h1
  obtain rfl : k = 1 := NFin.pt_injective h2
  let X : OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s) :=
    ⟨0, Fin.elim0⟩
  have hX := vertex_mem_disk2Op_of_eq_zero b X rfl
  have h3 : (SSet.const (NFin.pt 1) : (Disk2Op.{u} s b : SSet.{u + 1}) ⟶ NFin.{u + 1}).app _
      ⟨OperadicNerve.vertex X, hX⟩ = NFin.pt 0 :=
    (congrArg (fun φ : (Disk2Op.{u} s b : SSet.{u + 1}) ⟶ NFin.{u + 1} =>
      φ.app (op ⦋0⦌) ⟨OperadicNerve.vertex X, hX⟩) h.2.1).trans
        (OperadicNerve.proj_app_vertex X)
  have h4 : NFin.pt.{u + 1} 1 = NFin.pt 0 :=
    (const_app_zero (X := (Disk2Op.{u} s b : SSet.{u + 1})) (NFin.pt 1) _).symm.trans h3
  exact absurd (NFin.pt_injective h4) (by decide)

/-- Example. The invariant that no surface has restricts to a disk algebra in truth values, the
zero algebra. -/
theorem isDiskAlgebra_false (s b : Bool) :
    IsDiskAlgebra s b PropFam.proj.{u + 1}
      ((Disk2Op s b).ι ≫ Mfld2Op.ofInvariant (fun _ : Surface.{u} s => False) fun _ _ _ h => h) :=
  isDiskAlgebra_ofInvariant_false s b

/-- Example. The invariant "non-empty" restricts to a disk algebra in truth values: a disjoint
union of disks is non-empty exactly when one of the disks is, and the empty surface, the
unit, is sent to "false", the unit of the disjunction. -/
theorem isDiskAlgebra_nonempty (s b : Bool) :
    IsDiskAlgebra s b PropFam.proj.{u + 1}
      ((Disk2Op s b).ι ≫ Mfld2Op.ofInvariant (fun M : Surface.{u} s => Nonempty M)
        fun _ _ g h => h.map (Surface.Hom.toContinuousMap g)) :=
  isDiskAlgebra_ofInvariant _ _ b fun F hF he j hj =>
    exists_nonempty_of_isCoCartesianEdge F hF he j hj

/-- Non-example. The invariant that every surface has is a map over the nerve of pointed
finite sets (`Mfld2Op.ofInvariant_comp_proj`) whose restriction to the disks is not a disk
algebra in truth values: it sends the empty surface, the unit of the disks, to the truth value
"true", and the unit of the disjunction is "false".  So a disk algebra is more than a map over
the nerve of pointed finite sets. -/
theorem not_isDiskAlgebra_true (s b : Bool) :
    ¬ IsDiskAlgebra s b PropFam.proj.{u + 1}
      ((Disk2Op s b).ι ≫ Mfld2Op.ofInvariant (fun _ : Surface.{u} s => True) fun _ _ _ h => h) :=
  not_isDiskAlgebra_ofInvariant_true s b

end FactorizationHomology
