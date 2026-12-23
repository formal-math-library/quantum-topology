/-
Tests for finitary manifolds with boundary and for the finitary surfaces.
-/
import Canon.FactorizationHomology.SurfaceFinitary
import Canon.FactorizationHomology.Manifold.Sanity
import Canon.FactorizationHomology.SurfaceDisks.Sanity
import Canon.Lemmas.FactorizationHomology.CorneredHalfPlane
import Canon.Lemmas.FactorizationHomology.DiskNeighbourhood
import Canon.Lemmas.FactorizationHomology.DiskPieces
import Canon.Lemmas.FactorizationHomology.FinitaryExamples
import Canon.Lemmas.FactorizationHomology.GoodCover
import Canon.Lemmas.FactorizationHomology.Lenses
import Canon.Lemmas.FactorizationHomology.OrthantModels
import Canon.Lemmas.FactorizationHomology.Strips
import Canon.Lemmas.FactorizationHomology.SurfaceFinitary
import Canon.Lemmas.TopManifold.ProdSlice

/-!
# Tests for finitary surfaces

## Finitary manifolds with boundary

* examples: a finitary manifold without boundary, so `ℝ^n` and the disjoint union of finitely
  many copies of it; the closed half-space; a Hausdorff space with a finite cover by pairwise
  disjoint open copies of `ℝ^n` and of the half-space;
* examples whose covers overlap: the closed interval `[0, 1]`, covered by the half-lines
  `[0, 1)` and `(0, 1]`, which meet in a line (`isFinitaryManifoldWithBoundary_Icc`), and the
  circle, covered by three arcs; the closed interval has no cover by pairwise disjoint lines
  and half-lines (`not_exists_disjoint_cover_Icc`), and it is not a finitary manifold;
* the product of the closed half-line with a finitary manifold of dimension `1`, such as the
  half-open annulus `ℝ≥0 × S¹`, whose boundary is a circle: the three half-planes over the
  arcs of the circle cover it and overlap in half-planes, along the boundary
  (`isFinitaryManifoldWithBoundary_nnreal_prod`,
  `isFinitaryManifoldWithBoundary_nnreal_prod_addCircle`);
* in every dimension, the product of the closed half-line with a finitary manifold of
  dimension `k` is a finitary manifold with boundary of dimension `1 + k`
  (`isFinitaryManifoldWithBoundary_nnreal_prod_of_isFinitaryManifold`);
* the disjoint union of two finitary manifolds with boundary is one
  (`IsFinitaryManifoldWithBoundary.sum`);
* the notion is wider than that of a finitary manifold: the half-line is a finitary manifold
  with boundary of dimension `1` and not a finitary manifold
  (`not_isFinitaryManifold_euclideanHalfSpace_one`);
* invariance under homeomorphism;
* properties: Hausdorff; second countable; every point has an open neighbourhood homeomorphic
  to `ℝ^n` or to the half-space; a continuous map to a discrete space takes finitely many
  values, so that there are finitely many components
  (`IsFinitaryManifoldWithBoundary.finite_range`);
* a finite subset has an open neighbourhood that is a disjoint union of finitely many copies
  of `ℝ^n` and of the half-space, one around each of its points
  (`IsFinitaryManifoldWithBoundary.exists_pairwiseDisjoint_disks`);
* non-examples: the discrete space `ℕ`, the disjoint union of countably many copies of `ℝ^n`,
  and a non-empty finite space, such as a point; the union of the upper half-plane and the region
  below the graph of the sine, two planes whose union is the plane less infinitely many lenses,
  connected and with no finite good cover (`not_isFinitaryManifoldWithBoundary_lensCompl`).

## Finitary surfaces with corners

* examples: the disks (`isFinitary_disk`); the plane without the origin, an open annulus covered
  by four half-planes that overlap (`isFinitary_puncturedPlane`); the quadrant without a boundary
  point, connected, with a corner and three boundary lines (`isFinitary_puncturedQuadrant`); the
  plane without a line, which is not connected (`isFinitary_slitPlane`); the empty surface;
* invariance under diffeomorphism (`Surface.IsFinitary.of_diffeomorph`), closure under finite
  disjoint unions (`isFinitary_of_disjoint_images`);
* a finitary surface is a finitary manifold with boundary, has finitely many components and
  finitely many corners (`Surface.IsFinitary.finite_setOf_isCornerPoint`);
* without corners the notion is that of the source for manifolds with boundary: the pieces are
  planes and half-planes (`Surface.IsFinitary.exists_cover_halfPlane`);
* non-examples: the half-plane with a corner at every integer multiple of `π`, which is
  homeomorphic to a half-plane, so that its space is a finitary manifold with boundary, and is
  not finitary (`not_isFinitary_wavy`); a surface with infinitely many components
  (`not_isFinitary_strips`); the plane less infinitely many lenses, a union of two planes whose
  intersection is not a plane (`not_isFinitary_lenses`).

## The finitary surfaces

* a vertex of `(Mfld2Op s).1` lies in `Mfld2Op.finitary s` exactly when every member of its family
  is finitary, and a simplex exactly when its vertices do;
* examples: the disks with or without corners (`disk2Op_le_finitary`), so the plane, the
  half-plane and the quadrant; the empty family;
* a disjoint union of two finitary surfaces is finitary, and the finitary surfaces are a
  symmetric monoidal ∞-category under disjoint union (`isSymmetricMonoidal_finitary`);
* non-examples: the complement in the plane of the lines `x = k`, `k` an integer, a surface with
  infinitely many components (`pt_restrict_strips_not_mem_finitary`), and the half-plane with
  infinitely many corners (`pt_wavy_not_mem_finitary`).
-/

namespace FactorizationHomology

namespace SurfaceFinitarySanity

universe u v

open TopologicalSpace Topology Set CategoryTheory Simplicial Opposite InfinityCat

/-! ### Finitary manifolds with boundary -/

section Predicate

variable {n : ℕ} [NeZero n] {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]

/-- A finitary manifold is a finitary manifold with boundary: no member of its cover is a
half-space. -/
theorem isFinitaryManifoldWithBoundary_of_isFinitaryManifold (h : IsFinitaryManifold n M) :
    IsFinitaryManifoldWithBoundary n M := by
  obtain ⟨hT, m, U, hU, hint⟩ := h
  exact ⟨hT, m, U, hU, fun t ht hne => Or.inl (hint t ht hne)⟩

/-- Example. Euclidean space `ℝ^n` is a finitary manifold with boundary. -/
theorem isFinitaryManifoldWithBoundary_euclidean :
    IsFinitaryManifoldWithBoundary n (EuclideanSpace ℝ (Fin n)) :=
  isFinitaryManifoldWithBoundary_of_isFinitaryManifold (isFinitaryManifold_euclidean n)

/-- Example. The disjoint union of `m` copies of `ℝ^n` is a finitary manifold with boundary. -/
theorem isFinitaryManifoldWithBoundary_fin_prod_euclidean (m : ℕ) :
    IsFinitaryManifoldWithBoundary n (Fin m × EuclideanSpace ℝ (Fin n)) :=
  isFinitaryManifoldWithBoundary_of_isFinitaryManifold (isFinitaryManifold_fin_prod_euclidean m n)

/-- Example. The closed half-space is a finitary manifold with boundary: it is covered by
itself. -/
theorem isFinitaryManifoldWithBoundary_euclideanHalfSpace :
    IsFinitaryManifoldWithBoundary n (EuclideanHalfSpace n) := by
  refine ⟨inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin n) // 0 ≤ x 0}), 1, fun _ => ⊤, ?_,
    fun t _ _ => Or.inr ?_⟩
  · exact top_unique (le_iSup (fun _ : Fin 1 => (⊤ : Opens (EuclideanHalfSpace n))) 0)
  · have h : (⋂ i ∈ t,
        (((⊤ : Opens (EuclideanHalfSpace n))) : Set (EuclideanHalfSpace n))) = univ := by
      simp
    exact ⟨(Homeomorph.setCongr h).trans (Homeomorph.Set.univ _)⟩

/-- The half-line is not a finitary manifold of dimension `1`: no neighbourhood of its end
point is homeomorphic to the line.  So a finitary manifold with boundary need not be a
finitary manifold. -/
theorem not_isFinitaryManifold_euclideanHalfSpace_one :
    ¬ IsFinitaryManifold 1 (EuclideanHalfSpace 1) := by
  rintro ⟨-, m, U, hU, hint⟩
  have h0 : (0 : EuclideanHalfSpace 1) ∈ (⨆ i, U i : Opens (EuclideanHalfSpace 1)) :=
    hU ▸ Opens.mem_top _
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 h0
  have hset : (⋂ j ∈ ({i} : Finset (Fin m)), (U j : Set (EuclideanHalfSpace 1))) = U i := by
    simp
  have hmem : (0 : EuclideanHalfSpace 1) ∈
      ⋂ j ∈ ({i} : Finset (Fin m)), (U j : Set (EuclideanHalfSpace 1)) := by
    rw [hset]
    exact hi
  obtain ⟨e⟩ := hint {i} (Finset.singleton_nonempty i) ⟨0, hmem⟩
  exact (isEmpty_homeomorph_euclidean_one_of_zero_mem _ hmem).false e

/-- A space homeomorphic to a finitary manifold with boundary is one. -/
theorem IsFinitaryManifoldWithBoundary.of_homeomorph (h : IsFinitaryManifoldWithBoundary n M)
    (e : M ≃ₜ N) : IsFinitaryManifoldWithBoundary n N := by
  obtain ⟨hT, m, U, hU, hint⟩ := h
  refine ⟨e.symm.isEmbedding.t2Space, m, fun i => (U i).comap ⟨e.symm, e.symm.continuous⟩, ?_,
    fun t ht hne => ?_⟩
  · ext y
    have hy : e.symm y ∈ (⨆ i, U i : Opens M) := hU ▸ Opens.mem_top _
    simpa [Opens.mem_iSup] using hy
  · have hset : (⋂ i ∈ t, (((U i).comap ⟨e.symm, e.symm.continuous⟩ : Opens N) : Set N)) =
        e.symm ⁻¹' (⋂ i ∈ t, (U i : Set M)) := by
      ext y
      simp
    have hne' : (⋂ i ∈ t, (U i : Set M)).Nonempty := by
      obtain ⟨y, hy⟩ := hne
      rw [hset] at hy
      exact ⟨e.symm y, hy⟩
    exact (hint t ht hne').imp
      (fun ⟨φ⟩ => ⟨(Homeomorph.setCongr hset).trans ((e.symm.sets rfl).trans φ)⟩)
      (fun ⟨φ⟩ => ⟨(Homeomorph.setCongr hset).trans ((e.symm.sets rfl).trans φ)⟩)

/-- A Hausdorff space with a finite cover by pairwise disjoint open subsets, each homeomorphic
to `ℝ^n` or to the closed half-space, is a finitary manifold with boundary. -/
theorem isFinitaryManifoldWithBoundary_of_disjoint_cover [T2Space M] {m : ℕ}
    (W : Fin m → Opens M) (hWd : Pairwise (Function.onFun Disjoint fun i => (W i : Set M)))
    (hWc : (⨆ i, W i) = ⊤)
    (hW : ∀ i, Nonempty (W i ≃ₜ EuclideanSpace ℝ (Fin n)) ∨
      Nonempty (W i ≃ₜ EuclideanHalfSpace n)) :
    IsFinitaryManifoldWithBoundary n M := by
  refine ⟨inferInstance, m, W, hWc, fun t ht hne => ?_⟩
  obtain ⟨i, hi⟩ := ht
  obtain ⟨x, hx⟩ := hne
  have hall : ∀ j ∈ t, j = i := fun j hj => by
    by_contra hji
    exact Set.disjoint_left.1 (hWd hji) (mem_iInter₂.1 hx j hj) (mem_iInter₂.1 hx i hi)
  have hset : (⋂ j ∈ t, (W j : Set M)) = W i :=
    Subset.antisymm (fun y hy => mem_iInter₂.1 hy i hi)
      fun y hy => mem_iInter₂.2 fun j hj => (hall j hj) ▸ hy
  exact (hW i).imp (fun ⟨φ⟩ => ⟨(Homeomorph.setCongr hset).trans φ⟩)
    (fun ⟨φ⟩ => ⟨(Homeomorph.setCongr hset).trans φ⟩)

/-- A Hausdorff space with a cover by open sets indexed by any finite type, all of whose
non-empty finite intersections are homeomorphic to `ℝ^n` or to the closed half-space, is a
finitary manifold with boundary. -/
theorem isFinitaryManifoldWithBoundary_of_finite_cover [T2Space M] {κ : Type*} [Finite κ]
    (U : κ → Opens M) (hU : (⨆ k, U k) = ⊤)
    (hint : ∀ t : Finset κ, t.Nonempty → (⋂ k ∈ t, (U k : Set M)).Nonempty →
      Nonempty ((⋂ k ∈ t, (U k : Set M) : Set M) ≃ₜ EuclideanSpace ℝ (Fin n)) ∨
        Nonempty ((⋂ k ∈ t, (U k : Set M) : Set M) ≃ₜ EuclideanHalfSpace n)) :
    IsFinitaryManifoldWithBoundary n M := by
  classical
  let e : κ ≃ Fin (Nat.card κ) := Finite.equivFin κ
  refine ⟨inferInstance, Nat.card κ, fun i => U (e.symm i), ?_, fun t ht hne => ?_⟩
  · rw [← hU]
    exact e.symm.iSup_comp (g := U)
  · have hset : (⋂ i ∈ t, (U (e.symm i) : Set M)) = ⋂ k ∈ t.image e.symm, (U k : Set M) :=
      (Finset.set_biInter_finset_image (f := e.symm) (g := fun k => (U k : Set M))).symm
    rw [hset] at hne
    exact (hint (t.image e.symm) (ht.image _) hne).imp
      (fun ⟨φ⟩ => ⟨(Homeomorph.setCongr hset).trans φ⟩)
      (fun ⟨φ⟩ => ⟨(Homeomorph.setCongr hset).trans φ⟩)

/-- A Hausdorff space with a finite cover by pairwise disjoint open subsets, each of which is a
finitary manifold with boundary, is a finitary manifold with boundary. -/
theorem isFinitaryManifoldWithBoundary_of_disjoint_union [T2Space M] {ι : Type*} [Finite ι]
    (V : ι → Set M) (hVo : ∀ i, IsOpen (V i)) (hVd : Pairwise (Function.onFun Disjoint V))
    (hVc : ⋃ i, V i = univ) (hV : ∀ i, IsFinitaryManifoldWithBoundary n (V i)) :
    IsFinitaryManifoldWithBoundary n M := by
  classical
  choose _ m U hU hint using hV
  refine isFinitaryManifoldWithBoundary_of_finite_cover (κ := Σ i, Fin (m i))
    (fun k => ⟨Subtype.val '' (U k.1 k.2 : Set (V k.1)),
      (hVo k.1).isOpenMap_subtype_val _ (U k.1 k.2).isOpen⟩) ?_ ?_
  · refine top_unique fun x _ => ?_
    have hx : x ∈ ⋃ i, V i := hVc ▸ mem_univ x
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    have hx' : (⟨x, hi⟩ : V i) ∈ (⨆ a, U i a : Opens (V i)) := hU i ▸ Opens.mem_top _
    obtain ⟨a, ha⟩ := Opens.mem_iSup.1 hx'
    exact Opens.mem_iSup.2 ⟨⟨i, a⟩, ⟨x, hi⟩, ha, rfl⟩
  · intro t ht hne
    obtain ⟨x, hx⟩ := hne
    obtain ⟨k₀, hk₀⟩ := ht
    have hxk : ∀ k ∈ t, x ∈ V k.1 := fun k hk => by
      obtain ⟨z, -, rfl⟩ := mem_iInter₂.1 hx k hk
      exact z.2
    have hall : ∀ k ∈ t, k.1 = k₀.1 := fun k hk => by
      by_contra hne
      exact Set.disjoint_left.1 (hVd hne) (hxk k hk) (hxk k₀ hk₀)
    let t' : Finset (Fin (m k₀.1)) := Finset.univ.filter fun a => (⟨k₀.1, a⟩ : Σ i, Fin (m i)) ∈ t
    have ht' : t'.Nonempty := ⟨k₀.2, by simpa [t'] using hk₀⟩
    have hset : (⋂ k ∈ t, Subtype.val '' (U k.1 k.2 : Set (V k.1))) =
        Subtype.val '' (⋂ a ∈ t', (U k₀.1 a : Set (V k₀.1))) := by
      ext y
      constructor
      · intro hy
        obtain ⟨z, -, rfl⟩ := mem_iInter₂.1 hy k₀ hk₀
        refine ⟨z, mem_iInter₂.2 fun a ha => ?_, rfl⟩
        have ha' : (⟨k₀.1, a⟩ : Σ i, Fin (m i)) ∈ t := by simpa [t'] using ha
        obtain ⟨z', hz', hzz'⟩ := mem_iInter₂.1 hy _ ha'
        rwa [Subtype.ext hzz'] at hz'
      · rintro ⟨z, hz, rfl⟩
        refine mem_iInter₂.2 fun k hk => ?_
        obtain ⟨j, a⟩ := k
        obtain rfl : j = k₀.1 := hall _ hk
        exact ⟨z, mem_iInter₂.1 hz a (by simpa [t'] using hk), rfl⟩
    have hne' : (⋂ a ∈ t', (U k₀.1 a : Set (V k₀.1))).Nonempty := by
      obtain ⟨z, hz, -⟩ := (Set.ext_iff.1 hset x).1 hx
      exact ⟨z, hz⟩
    exact (hint k₀.1 t' ht' hne').imp
      (fun ⟨φ⟩ => ⟨(Homeomorph.setCongr hset).trans
        ((IsEmbedding.subtypeVal.homeomorphImage _).symm.trans φ)⟩)
      (fun ⟨φ⟩ => ⟨(Homeomorph.setCongr hset).trans
        ((IsEmbedding.subtypeVal.homeomorphImage _).symm.trans φ)⟩)

/-- The disjoint union of two finitary manifolds with boundary of dimension `n` is one: the
finitary surfaces are closed under the disjoint union, the tensor product of surfaces. -/
theorem IsFinitaryManifoldWithBoundary.sum (hM : IsFinitaryManifoldWithBoundary n M)
    (hN : IsFinitaryManifoldWithBoundary n N) : IsFinitaryManifoldWithBoundary n (M ⊕ N) := by
  have := hM.1
  have := hN.1
  refine isFinitaryManifoldWithBoundary_of_disjoint_union
    (fun b : Bool => cond b (range (Sum.inl : M → M ⊕ N)) (range Sum.inr)) ?_ ?_ ?_ ?_
  · rintro (_ | _)
    · exact isOpen_range_inr
    · exact isOpen_range_inl
  · rintro (_ | _) (_ | _) hne
    · exact absurd rfl hne
    · exact Set.disjoint_left.2 fun x ⟨a, ha⟩ ⟨b, hb⟩ => Sum.inl_ne_inr (hb.trans ha.symm)
    · exact Set.disjoint_left.2 fun x ⟨a, ha⟩ ⟨b, hb⟩ => Sum.inl_ne_inr (ha.trans hb.symm)
    · exact absurd rfl hne
  · refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    rcases x with a | b
    · exact ⟨true, a, rfl⟩
    · exact ⟨false, b, rfl⟩
  · rintro (_ | _)
    · exact IsFinitaryManifoldWithBoundary.of_homeomorph hN IsEmbedding.inr.toHomeomorph
    · exact IsFinitaryManifoldWithBoundary.of_homeomorph hM IsEmbedding.inl.toHomeomorph

/-- The half-open interval `[0, 1)` is homeomorphic to the half-line: `x ↦ x / (1 - x)`. -/
theorem nonempty_homeomorph_Ico : Nonempty (Ico (0 : ℝ) 1 ≃ₜ EuclideanHalfSpace 1) := by
  let e : Ico (0 : ℝ) 1 ≃ₜ {y : ℝ // 0 ≤ y} :=
    { toFun := fun x => ⟨x.1 / (1 - x.1), div_nonneg x.2.1 (by linarith [x.2.2])⟩
      invFun := fun y => ⟨y.1 / (1 + y.1),
        div_nonneg y.2 (by linarith [y.2]), (div_lt_one (by linarith [y.2])).2 (by linarith)⟩
      left_inv := fun x => by
        have h : (1 - x.1 : ℝ) ≠ 0 := by linarith [x.2.2]
        refine Subtype.ext ?_
        simp only
        field_simp
        ring
      right_inv := fun y => by
        have h : (1 + y.1 : ℝ) ≠ 0 := by linarith [y.2]
        refine Subtype.ext ?_
        simp only
        field_simp
        ring
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_subtype_val.div
          (continuous_const.sub continuous_subtype_val :
            Continuous fun x : Ico (0 : ℝ) 1 => 1 - x.1) fun x => ?_) _
        have h : (0 : ℝ) < 1 - x.1 := by linarith [x.2.2]
        exact h.ne'
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_subtype_val.div
          (continuous_const.add continuous_subtype_val :
            Continuous fun y : {y : ℝ // 0 ≤ y} => 1 + y.1) fun y => ?_) _
        have h : (0 : ℝ) < 1 + y.1 := by linarith [y.2]
        exact h.ne' }
  exact ⟨e.trans (Homeomorph.subtype ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
    (Homeomorph.funUnique (Fin 1) ℝ)) fun _ => Iff.rfl).symm⟩

/-- The half-open interval `(0, 1]` is homeomorphic to the half-line: it is the mirror image
of `[0, 1)`. -/
theorem nonempty_homeomorph_Ioc : Nonempty (Ioc (0 : ℝ) 1 ≃ₜ EuclideanHalfSpace 1) := by
  obtain ⟨e⟩ := nonempty_homeomorph_Ico
  refine ⟨(Homeomorph.subtype (Homeomorph.subLeft (1 : ℝ)) fun x => ?_).trans e⟩
  change x ∈ Ioc (0 : ℝ) 1 ↔ 1 - x ∈ Ico (0 : ℝ) 1
  simp only [mem_Ioc, mem_Ico]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Example. The closed interval `[0, 1]` is a finitary manifold with boundary of dimension
`1`: it is covered by `[0, 1)` and `(0, 1]`, two half-lines, which meet in the open interval
`(0, 1)`, a line.  The members of this cover overlap, and no cover of `[0, 1]` by pairwise
disjoint open lines and half-lines exists, since `[0, 1]` is connected and compact.  It is not
a finitary manifold (`not_isFinitaryManifold_one_Icc`). -/
theorem isFinitaryManifoldWithBoundary_Icc :
    IsFinitaryManifoldWithBoundary 1 (Icc (0 : ℝ) 1) := by
  have hopen : ∀ (p : Prop) (A : Set (Icc (0 : ℝ) 1)), IsOpen A → IsOpen {x | p → x ∈ A} := by
    intro p A hA
    by_cases hp : p
    · simpa [hp] using hA
    · simp [hp]
  let U : Fin 2 → Opens (Icc (0 : ℝ) 1) := fun i =>
    ⟨{x | (i = 0 → x.1 < 1) ∧ (i = 1 → 0 < x.1)},
      (hopen _ _ (isOpen_lt continuous_subtype_val continuous_const)).inter
        (hopen _ _ (isOpen_lt continuous_const continuous_subtype_val))⟩
  refine ⟨inferInstance, 2, U, top_unique fun x _ => ?_, fun t ht hne => ?_⟩
  · rcases lt_or_ge x.1 1 with h | h
    · exact Opens.mem_iSup.2 ⟨0, fun _ => h, fun h01 => absurd h01 (by decide)⟩
    · exact Opens.mem_iSup.2 ⟨1, fun h10 => absurd h10 (by decide), fun _ => by linarith⟩
  · have hval : ∀ B : Set ℝ, (∀ x : Icc (0 : ℝ) 1,
        x ∈ (⋂ i ∈ t, (U i : Set (Icc (0 : ℝ) 1))) ↔ x.1 ∈ B) → B ⊆ Icc 0 1 →
        ∀ {Z : Type} [TopologicalSpace Z], Nonempty (B ≃ₜ Z) →
          Nonempty ((⋂ i ∈ t, (U i : Set (Icc (0 : ℝ) 1)) : Set (Icc (0 : ℝ) 1)) ≃ₜ Z) := by
      intro B hB hB' Z _ ⟨e⟩
      have himg : Subtype.val '' (⋂ i ∈ t, (U i : Set (Icc (0 : ℝ) 1))) = B := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact (hB x).1 hx
        · intro hy
          exact ⟨⟨y, hB' hy⟩, (hB _).2 hy, rfl⟩
      exact ⟨(IsEmbedding.subtypeVal.homeomorphImage _).trans ((Homeomorph.setCongr himg).trans e)⟩
    have hmem : ∀ x : Icc (0 : ℝ) 1, x ∈ (⋂ i ∈ t, (U i : Set (Icc (0 : ℝ) 1))) ↔
        ((0 : Fin 2) ∈ t → x.1 < 1) ∧ ((1 : Fin 2) ∈ t → 0 < x.1) := by
      intro x
      simp only [mem_iInter, SetLike.mem_coe]
      constructor
      · intro h
        exact ⟨fun h0 => (h 0 h0).1 rfl, fun h1 => (h 1 h1).2 rfl⟩
      · rintro ⟨h0, h1⟩ i hi
        exact ⟨fun hi0 => h0 (hi0 ▸ hi), fun hi1 => h1 (hi1 ▸ hi)⟩
    by_cases h0 : (0 : Fin 2) ∈ t <;> by_cases h1 : (1 : Fin 2) ∈ t
    · refine Or.inl (hval (Ioo 0 1) (fun x => ?_) Ioo_subset_Icc_self ?_)
      · rw [hmem]
        exact ⟨fun h => ⟨h.2 h1, h.1 h0⟩, fun h => ⟨fun _ => h.2, fun _ => h.1⟩⟩
      · obtain ⟨e⟩ := nonempty_homeomorph_Ioo (zero_lt_one' ℝ)
        exact nonempty_homeomorph_euclidean_one e
    · refine Or.inr (hval (Ico 0 1) (fun x => ?_) Ico_subset_Icc_self nonempty_homeomorph_Ico)
      rw [hmem]
      exact ⟨fun h => ⟨x.2.1, h.1 h0⟩, fun h => ⟨fun _ => h.2, fun h' => absurd h' h1⟩⟩
    · refine Or.inr (hval (Ioc 0 1) (fun x => ?_) Ioc_subset_Icc_self nonempty_homeomorph_Ioc)
      rw [hmem]
      exact ⟨fun h => ⟨h.2 h1, x.2.2⟩, fun h => ⟨fun h' => absurd h' h0, fun _ => h.1⟩⟩
    · obtain ⟨i, hi⟩ := ht
      fin_cases i
      · exact absurd hi h0
      · exact absurd hi h1

/-- The closed interval `[0, 1]` has no cover by pairwise disjoint open subsets each of which
is homeomorphic to the line or to the half-line: it is connected, so that such a cover would
have a member that is the whole interval, and it is compact, while the line and the half-line
are not.  So the closed interval is not among the spaces of
`isFinitaryManifoldWithBoundary_of_disjoint_cover`, the finite disjoint unions of lines and
half-lines: the members of a cover of a finitary manifold with boundary must be allowed to
overlap. -/
theorem not_exists_disjoint_cover_Icc :
    ¬ ∃ (m : ℕ) (W : Fin m → Opens (Icc (0 : ℝ) 1)),
      Pairwise (Function.onFun Disjoint fun i => (W i : Set (Icc (0 : ℝ) 1))) ∧
        (⨆ i, W i) = ⊤ ∧
        ∀ i, Nonempty (W i ≃ₜ EuclideanSpace ℝ (Fin 1)) ∨
          Nonempty (W i ≃ₜ EuclideanHalfSpace 1) := by
  rintro ⟨m, W, hd, hc, hW⟩
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, left_mem_Icc.2 zero_le_one⟩⟩
  obtain ⟨i, hi⟩ := exists_eq_univ_of_disjoint_cover W hd hc
  exact not_compactSpace_of_homeomorph_line_or_halfLine (hW i)
    ((Homeomorph.setCongr hi).trans (Homeomorph.Set.univ _)).symm.compactSpace

/-- Example. The circle is a finitary manifold with boundary of dimension `1`, with empty
boundary: it is covered by three open arcs, each two of which overlap in an arc. -/
theorem isFinitaryManifoldWithBoundary_addCircle :
    IsFinitaryManifoldWithBoundary 1 (AddCircle (1 : ℝ)) :=
  isFinitaryManifoldWithBoundary_of_isFinitaryManifold isFinitaryManifold_addCircle

/-- Example (the objects of Proposition 2.16 of Ayala and Francis in dimension `2`).  The
product `ℝ≥0 × M` of the closed half-line with a finitary manifold `M` of dimension `1` is a
finitary manifold with boundary of dimension `2`: the products of the half-line with the
members of a good cover of `M` cover it, and every non-empty intersection of them is the
product of the half-line with a line, a closed half-plane. -/
theorem isFinitaryManifoldWithBoundary_nnreal_prod (h : IsFinitaryManifold 1 M) :
    IsFinitaryManifoldWithBoundary 2 (NNReal × M) := by
  obtain ⟨hT, m, U, hU, hint⟩ := h
  refine ⟨inferInstance, m, fun i => (U i).comap ⟨Prod.snd, continuous_snd⟩, ?_,
    fun t ht hne => Or.inr ?_⟩
  · ext y
    have hy : y.2 ∈ (⨆ i, U i : Opens M) := hU ▸ Opens.mem_top _
    simpa [Opens.mem_iSup] using hy
  · have hset : (⋂ i ∈ t, (((U i).comap ⟨Prod.snd, continuous_snd⟩ : Opens (NNReal × M)) :
        Set (NNReal × M))) = (univ : Set NNReal) ×ˢ (⋂ i ∈ t, (U i : Set M)) := by
      ext y
      simp
    have hne' : (⋂ i ∈ t, (U i : Set M)).Nonempty := by
      obtain ⟨y, hy⟩ := hne
      rw [hset] at hy
      exact ⟨y.2, hy.2⟩
    obtain ⟨φ⟩ := hint t ht hne'
    exact ⟨(Homeomorph.setCongr hset).trans ((Homeomorph.Set.prod _ _).trans
      (((Homeomorph.Set.univ NNReal).prodCongr (φ.trans
        ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
          (Homeomorph.funUnique (Fin 1) ℝ)))).trans
        (halfPlaneHomeo.symm.trans euclideanHalfSpaceTwoHomeo.symm)))⟩

/-- Example. The half-open annulus `ℝ≥0 × S¹`, the product of the closed half-line with the
circle `ℝ/ℤ`, is a finitary manifold with boundary of dimension `2`: the three half-planes
over the arcs of a good cover of the circle cover it, and any two of them meet in the
half-plane over an arc, which contains points of the boundary circle `{0} × S¹`. -/
theorem isFinitaryManifoldWithBoundary_nnreal_prod_addCircle :
    IsFinitaryManifoldWithBoundary 2 (NNReal × AddCircle (1 : ℝ)) :=
  isFinitaryManifoldWithBoundary_nnreal_prod isFinitaryManifold_addCircle

/-- The product of the closed half-line with a finitary manifold `M` of any dimension `k` is a
finitary manifold with boundary of dimension `1 + k`: the products of the half-line with the
members of a good cover of `M` cover it, and every non-empty intersection of them is the
product of the half-line with a copy of `ℝ^k`, a closed half-space. -/
theorem isFinitaryManifoldWithBoundary_nnreal_prod_of_isFinitaryManifold {k : ℕ}
    (h : IsFinitaryManifold k M) : IsFinitaryManifoldWithBoundary (1 + k) (NNReal × M) := by
  obtain ⟨hT, m, U, hU, hint⟩ := h
  refine ⟨inferInstance, m, fun i => (U i).comap ⟨Prod.snd, continuous_snd⟩, ?_,
    fun t ht hne => Or.inr ?_⟩
  · ext y
    have hy : y.2 ∈ (⨆ i, U i : Opens M) := hU ▸ Opens.mem_top _
    simpa [Opens.mem_iSup] using hy
  · have hset : (⋂ i ∈ t, (((U i).comap ⟨Prod.snd, continuous_snd⟩ : Opens (NNReal × M)) :
        Set (NNReal × M))) = (univ : Set NNReal) ×ˢ (⋂ i ∈ t, (U i : Set M)) := by
      ext y
      simp
    have hne' : (⋂ i ∈ t, (U i : Set M)).Nonempty := by
      obtain ⟨y, hy⟩ := hne
      rw [hset] at hy
      exact ⟨y.2, hy.2⟩
    obtain ⟨φ⟩ := hint t ht hne'
    let e : NNReal ≃ₜ EuclideanHalfSpace 1 :=
      (Homeomorph.subtype ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
        (Homeomorph.funUnique (Fin 1) ℝ)) fun _ => Iff.rfl).symm
    exact ⟨(Homeomorph.setCongr hset).trans ((Homeomorph.Set.prod _ _).trans
      (((Homeomorph.Set.univ NNReal).prodCongr φ).trans
        ((e.prodCongr (Homeomorph.refl _)).trans (TopManifold.halfSpaceAppend 1 k))))⟩

/-- A finitary manifold with boundary is Hausdorff. -/
theorem IsFinitaryManifoldWithBoundary.t2Space (h : IsFinitaryManifoldWithBoundary n M) :
    T2Space M :=
  h.1

/-- A finitary manifold with boundary is locally Euclidean with boundary: every point has an
open neighbourhood homeomorphic to `ℝ^n` or to the closed half-space. -/
theorem IsFinitaryManifoldWithBoundary.exists_chart (h : IsFinitaryManifoldWithBoundary n M)
    (x : M) : ∃ U : Opens M, x ∈ U ∧ (Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin n)) ∨
      Nonempty (U ≃ₜ EuclideanHalfSpace n)) := by
  obtain ⟨-, m, U, hU, hint⟩ := h
  have hx : x ∈ (⨆ i, U i : Opens M) := hU ▸ Opens.mem_top _
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx
  have hset : (⋂ j ∈ ({i} : Finset (Fin m)), (U j : Set M)) = U i := by simp
  have hne : (⋂ j ∈ ({i} : Finset (Fin m)), (U j : Set M)).Nonempty := by
    rw [hset]
    exact ⟨x, hi⟩
  exact ⟨U i, hi, (hint {i} (Finset.singleton_nonempty i) hne).imp
    (fun ⟨φ⟩ => ⟨(Homeomorph.setCongr hset.symm).trans φ⟩)
    (fun ⟨φ⟩ => ⟨(Homeomorph.setCongr hset.symm).trans φ⟩)⟩

/-- A finite subset `S` of a finitary manifold with boundary has an open neighbourhood that is a
disjoint union of finitely many copies of `ℝ^n` and of the closed half-space: the points `x`
have open neighbourhoods `D x`, each homeomorphic to `ℝ^n` or to the half-space, that are
pairwise disjoint for the points of `S`. -/
theorem IsFinitaryManifoldWithBoundary.exists_pairwiseDisjoint_disks
    (h : IsFinitaryManifoldWithBoundary n M) {S : Set M} (hS : S.Finite) :
    ∃ D : M → Opens M, (∀ x, x ∈ D x) ∧ S.PairwiseDisjoint D ∧
      ∀ x, Nonempty (D x ≃ₜ EuclideanSpace ℝ (Fin n)) ∨
        Nonempty (D x ≃ₜ EuclideanHalfSpace n) :=
  haveI := IsFinitaryManifoldWithBoundary.t2Space h
  FactorizationHomology.exists_pairwiseDisjoint_disks
    (IsFinitaryManifoldWithBoundary.exists_chart h) hS

/-- A finitary manifold with boundary is second countable: it is a finite union of open copies
of `ℝ^n` and of the half-space. -/
theorem IsFinitaryManifoldWithBoundary.secondCountableTopology
    (h : IsFinitaryManifoldWithBoundary n M) : SecondCountableTopology M := by
  obtain ⟨-, m, U, hU, hint⟩ := h
  have hsc : ∀ i, SecondCountableTopology (U i : Set M) := fun i => by
    rcases (U i : Set M).eq_empty_or_nonempty with hi | hi
    · have : IsEmpty (U i : Set M) := isEmpty_coe_sort.2 hi
      infer_instance
    · have hset : (⋂ j ∈ ({i} : Finset (Fin m)), (U j : Set M)) = U i := by simp
      have hne : (⋂ j ∈ ({i} : Finset (Fin m)), (U j : Set M)).Nonempty := by
        rw [hset]
        exact hi
      rcases hint {i} (Finset.singleton_nonempty i) hne with ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩
      · exact ((Homeomorph.setCongr hset.symm).trans φ).secondCountableTopology
      · have : SecondCountableTopology (EuclideanHalfSpace n) :=
          inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin n) // 0 ≤ x 0})
        exact ((Homeomorph.setCongr hset.symm).trans φ).secondCountableTopology
  refine secondCountableTopology_of_countable_cover (fun i => (U i).isOpen)
    (eq_univ_of_forall fun x => ?_)
  have hx : x ∈ (⨆ i, U i : Opens M) := hU ▸ Opens.mem_top _
  exact mem_iUnion.2 (Opens.mem_iSup.1 hx)

/-- On a finitary manifold with boundary a continuous map to a discrete space takes finitely
many values: the members of a good cover are connected, so the manifold has finitely many
components. -/
theorem IsFinitaryManifoldWithBoundary.finite_range (h : IsFinitaryManifoldWithBoundary n M)
    {D : Type*} [TopologicalSpace D] [DiscreteTopology D] (f : M → D) (hf : Continuous f) :
    (range f).Finite := by
  obtain ⟨-, m, U, hU, hint⟩ := h
  exact finite_range_of_good_cover U hU hint f hf

/-- Non-example. The discrete space `ℕ` is not a finitary manifold with boundary. -/
theorem not_isFinitaryManifoldWithBoundary_nat : ¬ IsFinitaryManifoldWithBoundary n ℕ := by
  intro h
  have h1 := IsFinitaryManifoldWithBoundary.finite_range h (id : ℕ → ℕ) continuous_id
  rw [range_id] at h1
  exact Set.infinite_univ h1

/-- Non-example. The disjoint union of countably many copies of `ℝ^n`, a manifold with
infinitely many components, is not a finitary manifold with boundary. -/
theorem not_isFinitaryManifoldWithBoundary_nat_prod_euclidean :
    ¬ IsFinitaryManifoldWithBoundary n (ℕ × EuclideanSpace ℝ (Fin n)) := by
  intro h
  have h1 := IsFinitaryManifoldWithBoundary.finite_range h
    (Prod.fst : ℕ × EuclideanSpace ℝ (Fin n) → ℕ) continuous_fst
  rw [Prod.fst_surjective.range_eq] at h1
  exact Set.infinite_univ h1

/-- Non-example. A non-empty finite space, such as a point, is not a finitary manifold with
boundary: the dimension is at least `1`, so `ℝ^n` and the half-space are infinite. -/
theorem not_isFinitaryManifoldWithBoundary_of_finite [Finite M] [Nonempty M] :
    ¬ IsFinitaryManifoldWithBoundary n M := by
  rintro ⟨-, m, U, hU, hint⟩
  obtain ⟨x⟩ := ‹Nonempty M›
  have hx : x ∈ (⨆ i, U i : Opens M) := hU ▸ Opens.mem_top _
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx
  have hset : (⋂ j ∈ ({i} : Finset (Fin m)), (U j : Set M)) = U i := by simp
  have hne : (⋂ j ∈ ({i} : Finset (Fin m)), (U j : Set M)).Nonempty := by
    rw [hset]
    exact ⟨x, hi⟩
  have hE : Infinite (EuclideanSpace ℝ (Fin n)) :=
    Infinite.of_injective (fun k : ℕ => EuclideanSpace.single (0 : Fin n) (k : ℝ)) fun a b hab => by
      have h1 := congrArg (fun y : EuclideanSpace ℝ (Fin n) => y 0) hab
      simpa using h1
  have hH : Infinite (EuclideanHalfSpace n) :=
    Infinite.of_injective (fun k : ℕ => (⟨EuclideanSpace.single (0 : Fin n) (k : ℝ), by simp⟩ :
      EuclideanHalfSpace n)) fun a b hab => by
      have h1 := congrArg (fun y : EuclideanHalfSpace n => y.1 0) hab
      simpa using h1
  rcases hint {i} (Finset.singleton_nonempty i) hne with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · have : Finite (EuclideanSpace ℝ (Fin n)) := Finite.of_injective _ e.symm.injective
    exact _root_.not_finite (EuclideanSpace ℝ (Fin n))
  · have : Finite (EuclideanHalfSpace n) := Finite.of_injective _ e.symm.injective
    exact _root_.not_finite (EuclideanHalfSpace n)

/-- Non-example. A point is not a finitary manifold with boundary. -/
theorem not_isFinitaryManifoldWithBoundary_punit :
    ¬ IsFinitaryManifoldWithBoundary n PUnit.{u + 1} :=
  not_isFinitaryManifoldWithBoundary_of_finite

/-- Non-example. The union of the open upper half-plane and the region below the graph of the sine
is covered by two planes and is not finitary: finitely many planes and half-planes do not suffice,
their intersections must be planes or half-planes too. -/
theorem not_isFinitaryManifoldWithBoundary_lensCompl :
    ¬ IsFinitaryManifoldWithBoundary 2 lensCompl :=
  fun h => not_exists_finite_good_cover_lensCompl h.2

end Predicate

/-! ### Finitary surfaces with corners -/

section WithCorners

open scoped Manifold ContDiff

variable {s : Bool}

/-- A surface with a cover by open subsets indexed by any finite type, all of whose non-empty
finite intersections are diffeomorphic to model disks, is finitary. -/
theorem isFinitary_of_finite_cover {M : Surface.{u} s} {κ : Type*} [Finite κ] (U : κ → Opens M)
    (hU : ∀ x, ∃ k, x ∈ U k)
    (hint : ∀ t : Finset κ, t.Nonempty → ((t.inf U : Opens M) : Set M).Nonempty →
      ∃ σ : Finset (Fin 2), Nonempty
        ((t.inf U : Opens M) ≃ₘ^∞⟮M.corners, (Surface.disk.{u} s σ).corners⟯
          Surface.disk.{u} s σ)) :
    M.IsFinitary := by
  classical
  let e : κ ≃ Fin (Nat.card κ) := Finite.equivFin κ
  refine ⟨Nat.card κ, U ∘ e.symm, top_unique fun x _ => ?_, fun t ht hne => ?_⟩
  · obtain ⟨k, hk⟩ := hU x
    exact Opens.mem_iSup.2 ⟨e k, by simpa using hk⟩
  · rw [← Finset.inf_image] at hne ⊢
    exact hint _ (ht.image _) hne

/-- A disjoint union of finitely many finitary surfaces is finitary: `M` is covered by the
pairwise disjoint images of injective local diffeomorphisms from them. -/
theorem isFinitary_of_disjoint_images {M : Surface.{u} s} {ι : Type*} [Finite ι]
    (N : ι → Surface.{u} s) (f : ∀ a, N a → M)
    (hf : ∀ a, IsLocalDiffeomorph (N a).corners M.corners ∞ (f a))
    (hinj : ∀ a, Function.Injective (f a))
    (hd : Pairwise (Function.onFun Disjoint fun a => range (f a)))
    (hc : ⋃ a, range (f a) = univ) (hN : ∀ a, (N a).IsFinitary) : M.IsFinitary := by
  classical
  choose m U hU hint using hN
  let W : (Σ a, Fin (m a)) → Opens M := fun k =>
    ⟨f k.1 '' (U k.1 k.2 : Set (N k.1)), (hf k.1).isOpenMap _ (U k.1 k.2).isOpen⟩
  refine isFinitary_of_finite_cover W (fun x => ?_) fun t ht hne => ?_
  · obtain ⟨a, y, rfl⟩ := mem_iUnion.1 (hc ▸ mem_univ x)
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hU a ▸ Opens.mem_top y : y ∈ ⨆ i, U a i)
    exact ⟨⟨a, i⟩, y, hi, rfl⟩
  obtain ⟨x, hx⟩ := hne
  have hx' : ∀ k ∈ t, x ∈ W k := fun k hk => Finset.inf_le (f := W) hk hx
  obtain ⟨⟨a, i⟩, hai⟩ := ht
  have hall : ∀ k ∈ t, k.1 = a := fun k hk => by
    by_contra hne
    obtain ⟨y, -, hy⟩ := hx' k hk
    obtain ⟨z, -, hz⟩ := hx' _ hai
    exact Set.disjoint_left.1 (hd hne) ⟨y, hy⟩ ⟨z, hz⟩
  let t' : Finset (Fin (m a)) := Finset.univ.filter fun j => (⟨a, j⟩ : Σ a, Fin (m a)) ∈ t
  have ht' : t'.Nonempty := ⟨i, by simpa [t'] using hai⟩
  obtain ⟨V, hV, ⟨Ψ⟩⟩ := Surface.exists_diffeomorph_image (hf a) (hinj a) (t'.inf (U a))
  have hVt : t.inf W = V := by
    refine SetLike.ext fun y => ?_
    have hmem : ∀ z, z ∈ t.inf W ↔ ∀ k ∈ t, z ∈ W k := fun z => by
      rw [← SetLike.mem_coe, Opens.coe_finset_inf]
      simp
    have hmem' : ∀ z, z ∈ t'.inf (U a) ↔ ∀ j ∈ t', z ∈ U a j := fun z => by
      rw [← SetLike.mem_coe, Opens.coe_finset_inf]
      simp
    rw [hmem, ← SetLike.mem_coe, hV]
    constructor
    · intro hy
      obtain ⟨z, -, rfl⟩ := hy _ hai
      refine ⟨z, (hmem' z).2 fun j hj => ?_, rfl⟩
      obtain ⟨w, hw, hwz⟩ := hy ⟨a, j⟩ (by simpa [t'] using hj)
      exact hinj a hwz ▸ hw
    · rintro ⟨z, hz, rfl⟩ ⟨b, j⟩ hk
      obtain rfl : b = a := hall _ hk
      exact ⟨z, (hmem' z).1 hz j (by simpa [t'] using hk), rfl⟩
  have hne' : ((t'.inf (U a) : Opens (N a)) : Set (N a)).Nonempty := by
    have hxV : x ∈ (V : Set M) := hVt ▸ hx
    obtain ⟨z, hz, -⟩ := hV ▸ hxV
    exact ⟨z, hz⟩
  obtain ⟨σ, ⟨Φ⟩⟩ := hint a t' ht' hne'
  exact ⟨σ, hVt.symm ▸ ⟨Ψ.symm.trans Φ⟩⟩

/-- A surface diffeomorphic to a finitary surface is finitary. -/
theorem Surface.IsFinitary.of_diffeomorph {M N : Surface.{u} s} (h : M.IsFinitary)
    (e : M ≃ₘ^∞⟮M.corners, N.corners⟯ N) : N.IsFinitary :=
  isFinitary_of_disjoint_images (fun _ : Unit => M) (fun _ => e) (fun _ => e.isLocalDiffeomorph)
    (fun _ => e.injective) (fun a b hab => absurd (Subsingleton.elim a b) hab)
    (iUnion_eq_univ_iff.2 fun y => ⟨(), e.surjective y⟩) fun _ => h

/-- Example. The empty surface is finitary, with the empty cover. -/
theorem isFinitary_of_isEmpty (M : Surface.{u} s) [IsEmpty M] : M.IsFinitary :=
  ⟨0, Fin.elim0, top_unique fun x _ => isEmptyElim x,
    fun _ ht => (ht.choose).elim0⟩

/-- An open subset of a model disk that is a finite union of products of lines and rays is
finitary when the intersections of the products are such products. -/
theorem isFinitary_restrict_of_products {σ : Finset (Fin 2)}
    (W : Opens (Surface.disk.{u} s σ)) {κ : Type} [Finite κ] (A : κ → Fin 2 → Set ℝ)
    (hA : ∀ k i, IsOpen (A k i))
    (hW : ∀ p, p ∈ W ↔ ∃ k, ∀ i, (ModelDisk.down p).val i ∈ A k i)
    (hray : ∀ t : Finset κ, t.Nonempty → (∀ i, ∃ x, ∀ k ∈ t, x ∈ A k i) →
      ∀ i, Surface.IsRayLike (i ∈ σ) (⋂ k ∈ t, A k i)) :
    ((Surface.disk.{u} s σ).restrict W).IsFinitary := by
  let D := Surface.disk.{u} s σ
  let U : κ → Opens (D.restrict W) := fun k =>
    ⟨⋂ i, (fun p : W => (ModelDisk.down p.1).val i) ⁻¹' A k i,
      isOpen_iInter_of_finite fun i => (hA k i).preimage ((EuclideanSpace.proj i).continuous.comp
        (Orthant.continuous_val.comp (ModelDisk.continuous_down.comp continuous_subtype_val)))⟩
  refine isFinitary_of_finite_cover U
    (fun p => ((hW p.1).1 p.2).imp fun k hk => mem_iInter.2 hk) fun t ht hne => ?_
  have hmem : ∀ p : D.restrict W, p ∈ t.inf U ↔
      ∀ k ∈ t, ∀ i, (ModelDisk.down p.1).val i ∈ A k i := fun p => by
    rw [← SetLike.mem_coe, Opens.coe_finset_inf]
    simp only [Finset.inf_eq_iInf, Function.comp_apply, iInf_eq_iInter, mem_iInter]
    exact forall₂_congr fun _ _ => mem_iInter
  obtain ⟨p, hp⟩ := hne
  have hr := hray t ht fun i => ⟨_, fun k hk => (hmem p).1 hp k hk i⟩
  obtain ⟨V, hV, ⟨Ψ⟩⟩ := Surface.exists_diffeomorph_image (M := D) (N := D.restrict W)
    (isLocalDiffeomorph_opens_val (I := D.corners) W) Subtype.val_injective (t.inf U)
  have hV' : ∀ q, q ∈ V ↔ ∀ i, (ModelDisk.down q).val i ∈ ⋂ k ∈ t, A k i := by
    intro q
    rw [← SetLike.mem_coe, hV]
    constructor
    · rintro ⟨z, hz, rfl⟩ i
      exact mem_iInter₂.2 fun k hk => (hmem z).1 hz k hk i
    · intro hq
      obtain ⟨k, hk⟩ := ht
      have hqW : q ∈ W := (hW q).2 ⟨k, fun i => mem_iInter₂.1 (hq i) k hk⟩
      exact ⟨⟨q, hqW⟩, (hmem _).2 fun l hl i => mem_iInter₂.1 (hq i) l hl, rfl⟩
  obtain ⟨σ', ⟨Φ⟩⟩ := Surface.exists_diffeomorph_disk_of_product (t := s) V _ hV' hr
  exact ⟨σ', ⟨Ψ.trans Φ⟩⟩

/-- Example. A model disk, so the plane, the half-plane and the quadrant, is finitary. -/
theorem isFinitary_disk (σ : Finset (Fin 2)) : (Surface.disk.{u} s σ).IsFinitary := by
  have h : ((Surface.disk.{u} s σ).restrict ⊤).IsFinitary :=
    isFinitary_restrict_of_products ⊤ (fun _ : Unit => fun _ => univ) (fun _ _ => isOpen_univ)
      (fun p => ⟨fun _ => ⟨(), fun _ => mem_univ _⟩, fun _ => Opens.mem_top p⟩)
      fun t _ _ i => Or.inl (by simp)
  exact isFinitary_of_disjoint_images (fun _ : Unit => (Surface.disk.{u} s σ).restrict ⊤)
    (fun _ => Subtype.val)
    (fun _ => isLocalDiffeomorph_opens_val (I := (Surface.disk.{u} s σ).corners) ⊤)
    (fun _ => Subtype.val_injective) (fun a b hab => absurd (Subsingleton.elim a b) hab)
    (iUnion_eq_univ_iff.2 fun y => ⟨(), ⟨y, Opens.mem_top y⟩, rfl⟩) fun _ => h

/-- Example. A finite disjoint union of model disks is finitary. -/
theorem isFinitary_of_isDiskUnion {b : Bool} {M : Surface.{u} s} (h : Surface.IsDiskUnion b M) :
    M.IsFinitary := by
  obtain ⟨k, σ, φ, -, -, hd, hc⟩ := h
  exact isFinitary_of_disjoint_images (fun a => Surface.disk s (σ a))
    (fun a => Surface.Hom.toContinuousMap (φ a)) (fun a => (Surface.Hom.isEmbedding (φ a)).2)
    (fun a => (Surface.Hom.isEmbedding (φ a)).1) hd hc fun a => isFinitary_disk (σ a)

/-- Example. The plane without the origin is finitary: it is covered by the four open half-planes
`x > 0`, `x < 0`, `y > 0` and `y < 0`, two of which meet in a quarter plane unless they are
opposite. -/
theorem isFinitary_puncturedPlane : (Surface.puncturedPlane.{u} s).IsFinitary := by
  refine isFinitary_restrict_of_products (σ := ∅) _
    (fun (k : Fin 2 × Bool) i => {x | i = k.1 → if k.2 then (0 : ℝ) < x else x < 0})
    (fun k i => ?_) (fun p => ?_) fun t _ hne i => ?_
  · by_cases hi : i = k.1
    · rcases hk : k.2 with _ | _ <;> simp [hi]
      · exact isOpen_Iio
      · exact isOpen_Ioi
    · simp [hi]
  · change (ModelDisk.down p).val ≠ 0 ↔ _
    constructor
    · intro hp
      obtain ⟨j, hj⟩ : ∃ j, (ModelDisk.down p).val j ≠ 0 := not_forall.1 fun h =>
        hp (PiLp.ext h)
      rcases hj.lt_or_gt with h | h
      · exact ⟨(j, false), fun i hi => by subst hi; simpa using h⟩
      · exact ⟨(j, true), fun i hi => by subst hi; simpa using h⟩
    · rintro ⟨⟨j, b⟩, hk⟩ h0
      have := hk j rfl
      rcases b with _ | _ <;> simp [h0] at this
  · obtain ⟨x, hx⟩ := hne i
    by_cases h1 : (i, true) ∈ t <;> by_cases h2 : (i, false) ∈ t
    · exact absurd (hx _ h1 rfl) (by simpa using (hx _ h2 rfl : _).le)
    · refine Or.inr (Or.inl ⟨0, Subset.antisymm (fun y hy => mem_iInter₂.1 hy _ h1 rfl)
        (fun y hy => mem_iInter₂.2 fun ⟨j, b⟩ hk hij => ?_), fun _ => le_rfl⟩)
      obtain rfl : i = j := hij
      obtain rfl : b = true := by
        rcases b with _ | _
        · exact absurd hk h2
        · rfl
      simpa using hy
    · refine Or.inr (Or.inr ⟨0, Subset.antisymm (fun y hy => mem_iInter₂.1 hy _ h2 rfl)
        (fun y hy => mem_iInter₂.2 fun ⟨j, b⟩ hk hij => ?_),
          fun h => absurd h (Finset.notMem_empty i)⟩)
      obtain rfl : i = j := hij
      obtain rfl : b = false := by
        rcases b with _ | _
        · rfl
        · exact absurd hk h1
      simpa using hy
    · refine Or.inl (eq_univ_of_forall fun y => mem_iInter₂.2 fun ⟨j, b⟩ hk hij => ?_)
      obtain rfl : i = j := hij
      rcases b with _ | _
      · exact absurd hk h2
      · exact absurd hk h1

/-- Example. The quadrant without the boundary point `(1, 0)` is finitary: it is covered by
`x < 1`, a quadrant, `x > 1`, a half-plane, and `y > 0`, which meets each of them in a
half-plane or a plane. -/
theorem isFinitary_puncturedQuadrant : (Surface.puncturedQuadrant.{u} s).IsFinitary := by
  refine isFinitary_restrict_of_products (σ := Finset.univ) _
    (fun (k : Fin 3) => ![![Iio 1, univ], ![Ioi 1, univ], ![univ, Ioi 0]] k)
    (fun k i => by fin_cases k <;> fin_cases i <;> simp [isOpen_Iio, isOpen_Ioi])
    (fun p => ?_) fun t _ hne i => ?_
  · change (ModelDisk.down p).val ≠ !₂[1, 0] ↔ _
    constructor
    · intro hp
      rcases lt_trichotomy ((ModelDisk.down p).val 0) 1 with h | h | h
      · exact ⟨0, Fin.forall_fin_two.2 ⟨h, mem_univ _⟩⟩
      · refine ⟨2, Fin.forall_fin_two.2 ⟨mem_univ _, ?_⟩⟩
        refine ((ModelDisk.down p).2 1 (Finset.mem_univ _)).lt_of_ne fun h' => hp ?_
        refine PiLp.ext fun j => ?_
        fin_cases j
        · exact h
        · exact h'.symm
      · exact ⟨1, Fin.forall_fin_two.2 ⟨h, mem_univ _⟩⟩
    · rintro ⟨k, hk⟩ hp
      have h0 := hk 0
      have h1 := hk 1
      fin_cases k <;> simp [hp] at h0 h1
  · have hsplit : ∀ B : Set ℝ, (⋂ k ∈ t, ![![Iio (1 : ℝ), univ], ![Ioi 1, univ], ![univ, Ioi 0]]
        k i) = B ↔ ∀ y, (∀ k ∈ t, y ∈ ![![Iio (1 : ℝ), univ], ![Ioi 1, univ], ![univ, Ioi 0]]
          k i) ↔ y ∈ B := fun B => by simp [Set.ext_iff]
    fin_cases i
    · obtain ⟨x, hx⟩ := hne 0
      by_cases h0 : (0 : Fin 3) ∈ t
      · have h1 : (1 : Fin 3) ∉ t := fun h1 => lt_asymm (show x < 1 from hx 0 h0) (show 1 < x from hx 1 h1)
        refine Or.inr (Or.inr ⟨1, (hsplit _).2 fun y => ⟨fun hy => hy 0 h0, fun hy k hk => ?_⟩,
          fun _ => one_pos⟩)
        fin_cases k
        · exact hy
        · exact absurd hk h1
        · exact mem_univ y
      · by_cases h1 : (1 : Fin 3) ∈ t
        · refine Or.inr (Or.inl ⟨1, (hsplit _).2 fun y => ⟨fun hy => hy 1 h1, fun hy k hk => ?_⟩,
            fun _ => zero_le_one⟩)
          fin_cases k
          · exact absurd hk h0
          · exact hy
          · exact mem_univ y
        · refine Or.inl ((hsplit _).2 fun y => ⟨fun _ => mem_univ y, fun _ k hk => ?_⟩)
          fin_cases k
          · exact absurd hk h0
          · exact absurd hk h1
          · exact mem_univ y
    · by_cases h2 : (2 : Fin 3) ∈ t
      · refine Or.inr (Or.inl ⟨0, (hsplit _).2 fun y => ⟨fun hy => hy 2 h2, fun hy k hk => ?_⟩,
          fun _ => le_rfl⟩)
        fin_cases k
        · exact mem_univ y
        · exact mem_univ y
        · exact hy
      · refine Or.inl ((hsplit _).2 fun y => ⟨fun _ => mem_univ y, fun _ k hk => ?_⟩)
        fin_cases k
        · exact mem_univ y
        · exact mem_univ y
        · exact absurd hk h2

/-- Example. The plane without the axis `x = 0` is finitary: a surface need not be connected. -/
theorem isFinitary_slitPlane : (Surface.slitPlane.{u} s).IsFinitary := by
  refine isFinitary_restrict_of_products (σ := ∅) _
    (fun (k : Bool) => ![if k then Ioi 0 else Iio 0, univ])
    (fun k i => by fin_cases i <;> cases k <;> simp [isOpen_Iio, isOpen_Ioi])
    (fun p => ?_) fun t ht hne i => ?_
  · change (ModelDisk.down p).val 0 ≠ 0 ↔ _
    simp [Fin.forall_fin_two, or_comm, lt_or_lt_iff_ne, ne_comm]
  · fin_cases i
    · obtain ⟨k, hk⟩ := ht
      obtain ⟨x, hx⟩ := hne 0
      have hall : ∀ l ∈ t, l = k := fun l hl => by
        have a := hx l hl
        have b := hx k hk
        rcases l with _ | _ <;> rcases k with _ | _ <;>
          first | rfl | (simp at a b; linarith)
      have hset : (⋂ l ∈ t, ![if l then Ioi (0 : ℝ) else Iio 0, univ] (0 : Fin 2)) =
          if k then Ioi 0 else Iio 0 := by
        refine Subset.antisymm (fun y hy => mem_iInter₂.1 hy k hk) fun y hy => ?_
        exact mem_iInter₂.2 fun l hl => by rw [hall l hl]; exact hy
      rcases k with _ | _
      · exact Or.inr (Or.inr ⟨0, hset, fun h => absurd h (Finset.notMem_empty _)⟩)
      · exact Or.inr (Or.inl ⟨0, hset, fun _ => le_rfl⟩)
    · exact Or.inl (by simp)

/-- A finitary surface has finitely many corners: each member of a good cover has at most
one. -/
theorem Surface.IsFinitary.finite_setOf_isCornerPoint {M : Surface.{u} s} (h : M.IsFinitary) :
    {x | M.IsCornerPoint x}.Finite := by
  obtain ⟨m, U, hU, hint⟩ := h
  refine Surface.finite_setOf_isCornerPoint_of_cover (t := s) M U
    (fun x => Opens.mem_iSup.1 (hU ▸ Opens.mem_top x : x ∈ ⨆ i, U i)) fun i hi => ?_
  have h1 := hint {i} (Finset.singleton_nonempty i)
  rw [Finset.inf_singleton] at h1
  exact h1 hi

/-- For a surface without corners the notion is that of Ayala and Francis for manifolds with
boundary: the intersections in a good cover are diffeomorphic to the plane or to a half-plane. -/
theorem Surface.IsFinitary.exists_cover_halfPlane {M : Surface.{u} s} (h : M.IsFinitary)
    (hM : ∀ x, ¬ M.IsCornerPoint x) :
    ∃ (m : ℕ) (U : Fin m → Opens M), (⨆ i, U i) = ⊤ ∧
      ∀ t : Finset (Fin m), t.Nonempty → ((t.inf U : Opens M) : Set M).Nonempty →
        ∃ σ : Finset (Fin 2), σ.card ≤ 1 ∧ Nonempty
          ((t.inf U : Opens M) ≃ₘ^∞⟮M.corners, (Surface.disk.{u} s σ).corners⟯
            Surface.disk.{u} s σ) := by
  obtain ⟨m, U, hU, hint⟩ := h
  refine ⟨m, U, hU, fun t ht hne => ?_⟩
  obtain ⟨σ, ⟨Φ⟩⟩ := hint t ht hne
  refine ⟨σ, ?_, ⟨Φ⟩⟩
  by_contra hcard
  obtain rfl : σ = Finset.univ := Finset.eq_univ_of_card σ
    (le_antisymm (Finset.card_le_univ σ) ((Fintype.card_fin 2).le.trans (not_le.1 hcard)))
  obtain ⟨x, hx⟩ := Φ.surjective (ModelDisk.up (⟨0, fun _ _ => le_rfl⟩ : Orthant Finset.univ))
  have h0 : (Surface.disk.{u} s Finset.univ).IsCornerPoint (Φ x) :=
    hx.symm ▸ Surface.isCornerPoint_disk_zero
  have h1 : (M.restrict (t.inf U)).IsCornerPoint x :=
    Surface.IsCornerPoint.of_isLocalDiffeomorphAt (N := M.restrict (t.inf U)) h0
      (Φ.isLocalDiffeomorph x)
  exact hM x.1 (Surface.IsCornerPoint.of_restrict h1)

/-- Non-example. The region above the graph of `x ↦ |sin x|`, a half-plane with infinitely many
corners, is not finitary. -/
theorem not_isFinitary_wavy : ¬ (Surface.wavy.{u} s).IsFinitary := fun h =>
  Surface.infinite_setOf_isCornerPoint_wavy s (Surface.IsFinitary.finite_setOf_isCornerPoint h)

/-- The space of that surface is nevertheless a finitary manifold with boundary: finitary is not
a condition on the space of a surface. -/
theorem isFinitaryManifoldWithBoundary_wavy :
    IsFinitaryManifoldWithBoundary 2 (Surface.wavy.{u} s) :=
  IsFinitaryManifoldWithBoundary.of_homeomorph isFinitaryManifoldWithBoundary_euclideanHalfSpace
    (Surface.nonempty_homeomorph_wavy.{u} s).some.symm

/-- Non-example. The complement in the plane of the lines `x = k`, `k` an integer, is not
finitary: it has infinitely many components. -/
theorem not_isFinitary_strips :
    ¬ ((Surface.plane.{u} s).restrict (Surface.strips s)).IsFinitary := fun h => by
  have h2 := IsFinitaryManifoldWithBoundary.finite_range
    (Surface.IsFinitary.isFinitaryManifoldWithBoundary h) _ (Surface.continuous_floor_strips s)
  exact Set.infinite_univ ((Surface.range_floor_strips.{u} s) ▸ h2)

/-- Non-example. The plane less infinitely many lenses is not finitary, although it is the union
of two open subsets that are planes. -/
theorem not_isFinitary_lenses :
    ¬ ((Surface.plane.{u} s).restrict (Surface.lenses s)).IsFinitary := fun h =>
  not_isFinitaryManifoldWithBoundary_lensCompl
    (IsFinitaryManifoldWithBoundary.of_homeomorph
      (Surface.IsFinitary.isFinitaryManifoldWithBoundary h)
      (Surface.nonempty_homeomorph_lenses.{u} s).some)

end WithCorners

/-! ### The finitary surfaces -/

section Subcomplex

variable {s : Bool}

/-- A vertex of `(Mfld2Op s).1` lies in `Mfld2Op.finitary s` exactly when every member of the family
it stands for is a finitary surface. -/
theorem mem_finitary_vertex_iff (S : (Mfld2Op.{u} s).1 _⦋0⦌) :
    S ∈ (Mfld2Op.finitary s).obj (op ⦋0⦌) ↔
      ∀ i, Surface.IsFinitary ((OperadicNerve.family S).2 i) :=
  vertex_mem_fullSubcomplex_iff S

/-- The vertex of a family of surfaces lies in `Mfld2Op.finitary s` exactly when every member
is finitary. -/
theorem vertex_mem_finitary_iff
    (X : OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s)) :
    (OperadicNerve.vertex X : (Mfld2Op.{u} s).1 _⦋0⦌) ∈ (Mfld2Op.finitary s).obj (op ⦋0⦌) ↔
      ∀ i, Surface.IsFinitary (X.2 i) :=
  mem_finitary_vertex_iff _

/-- The vertex of a surface `M` lies in `Mfld2Op.finitary s` exactly when `M` is finitary. -/
theorem pt_mem_finitary_iff (M : Surface.{u} s) :
    Mfld2Op.pt M ∈ (Mfld2Op.finitary s).obj (op ⦋0⦌) ↔ M.IsFinitary :=
  (mem_finitary_vertex_iff _).trans ⟨fun h => h (0 : Fin 1), fun h _ => h⟩

/-- `Mfld2Op.finitary s` is a full simplicial subset of `(Mfld2Op s).1`: a simplex lies in it
exactly when all of its vertices do, so that all the embeddings between finitary surfaces, and
all their isotopies, are kept. -/
theorem mem_finitary_iff_forall_vertex {Δ : SimplexCategoryᵒᵖ} (x : (Mfld2Op.{u} s).1.obj Δ) :
    x ∈ (Mfld2Op.finitary s).obj Δ ↔
      ∀ v : ⦋0⦌ ⟶ Δ.unop, (Mfld2Op.{u} s).1.map v.op x ∈ (Mfld2Op.finitary s).obj (op ⦋0⦌) :=
  forall_congr' fun _ => (vertex_mem_fullSubcomplex_iff _).symm

/-- A disjoint union of model disks, with or without corners, is a finitary manifold with
boundary. -/
theorem isFinitaryManifoldWithBoundary_of_isDiskUnion {b : Bool} {M : Surface.{u} s}
    (h : Surface.IsDiskUnion b M) : IsFinitaryManifoldWithBoundary 2 M :=
  Surface.IsFinitary.isFinitaryManifoldWithBoundary (isFinitary_of_isDiskUnion h)

/-- Example. The disks, with or without corners, are finitary surfaces: the simplicial set of
disks of either kind lies in `Mfld2Op.finitary s`. -/
theorem disk2Op_le_finitary (s : Bool) (b : Bool) :
    Disk2Op.{u} s b ≤ Mfld2Op.finitary s := by
  intro Δ x hx
  rw [mem_disk2Op_iff_forall_vertex] at hx
  rw [mem_finitary_iff_forall_vertex]
  intro v
  rw [mem_finitary_vertex_iff]
  exact fun i => isFinitary_of_isDiskUnion ((mem_disk2Op_vertex_iff _).1 (hx v) i)

/-- Example. The plane is a finitary surface. -/
theorem pt_plane_mem_finitary (s : Bool) :
    Mfld2Op.pt (Surface.plane.{u} s) ∈ (Mfld2Op.finitary s).obj (op ⦋0⦌) :=
  disk2Op_le_finitary s false _ (pt_plane_mem_disk2Op s false)

/-- Example. The half-plane `ℝ × ℝ≥0`, a surface with boundary, is a finitary surface. -/
theorem pt_halfPlane_mem_finitary (s : Bool) :
    Mfld2Op.pt (Surface.disk.{u} s {1}) ∈ (Mfld2Op.finitary s).obj (op ⦋0⦌) :=
  disk2Op_le_finitary s true _ (pt_halfPlane_mem_disk2Op_corner s)

/-- Example. The quadrant `ℝ≥0 × ℝ≥0`, a surface with a corner, is a finitary surface. -/
theorem pt_quadrant_mem_finitary (s : Bool) :
    Mfld2Op.pt (Surface.disk.{u} s {0, 1}) ∈ (Mfld2Op.finitary s).obj (op ⦋0⦌) :=
  disk2Op_le_finitary s true _ (pt_quadrant_mem_disk2Op_corner s)

/-- Example. The vertex of the empty family, the unit of the disjoint union, lies in
`Mfld2Op.finitary s`. -/
theorem vertex_mem_finitary_of_eq_zero
    (X : OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s))
    (h : X.1 = 0) :
    (OperadicNerve.vertex X : (Mfld2Op.{u} s).1 _⦋0⦌) ∈ (Mfld2Op.finitary s).obj (op ⦋0⦌) :=
  (vertex_mem_finitary_iff X).2 fun i => (Nat.not_lt_zero _ (lt_of_lt_of_eq i.2 h)).elim

/-- Non-example. The complement in the plane of the lines `x = k`, `k` an integer, is a surface
that is not finitary: it has infinitely many components, one strip for every integer. -/
theorem pt_restrict_strips_not_mem_finitary (s : Bool) :
    Mfld2Op.pt ((Surface.plane.{u} s).restrict (Surface.strips s)) ∉
      (Mfld2Op.finitary s).obj (op ⦋0⦌) := by
  intro h
  exact not_isFinitary_strips ((pt_mem_finitary_iff _).1 h)

/-- Non-example. The half-plane with infinitely many corners does not lie in
`Mfld2Op.finitary s`, although its space is a finitary manifold with boundary. -/
theorem pt_wavy_not_mem_finitary (s : Bool) :
    Mfld2Op.pt (Surface.wavy.{u} s) ∉ (Mfld2Op.finitary s).obj (op ⦋0⦌) := fun h =>
  not_isFinitary_wavy ((pt_mem_finitary_iff _).1 h)

/-- A disjoint union of two finitary surfaces is finitary: it is covered by the disjoint open
images of the two surfaces. -/
theorem isFinitary_of_isBinaryDisjointUnion {A B S : Surface.{u} s}
    {inl : A ⟶ S} {inr : B ⟶ S} (hA : A.IsFinitary) (hB : B.IsFinitary)
    (h : InfinityCat.IsBinaryDisjointUnion (Surface.forget s) A B S inl inr) :
    S.IsFinitary := by
  obtain ⟨-, hlr, hS, -, -⟩ := h
  let f : ∀ c : Bool, Surface.carrier (cond c A B) → S :=
    fun c => match c with
      | true => Surface.Hom.toContinuousMap inl
      | false => Surface.Hom.toContinuousMap inr
  refine isFinitary_of_disjoint_images (fun c : Bool => cond c A B) f ?_ ?_ ?_ ?_ ?_
  · rintro (_ | _)
    · exact (Surface.Hom.isEmbedding inr).2
    · exact (Surface.Hom.isEmbedding inl).2
  · rintro (_ | _)
    · exact Surface.Hom.injective inr
    · exact Surface.Hom.injective inl
  · rintro (_ | _) (_ | _) hne
    · exact absurd rfl hne
    · exact hlr.symm
    · exact hlr
    · exact absurd rfl hne
  · refine eq_univ_of_forall fun x => ?_
    have hx : x ∈ range (Surface.Hom.toContinuousMap inl) ∪
        range (Surface.Hom.toContinuousMap inr) := hS ▸ mem_univ x
    rcases hx with hx | hx
    · exact mem_iUnion.2 ⟨true, hx⟩
    · exact mem_iUnion.2 ⟨false, hx⟩
  · rintro (_ | _)
    · exact hB
    · exact hA

/-- The finitary surfaces, with disjoint union, are a symmetric monoidal ∞-category: the
restriction of the structure map of the surfaces is a coCartesian fibration that satisfies
the Segal condition. -/
theorem isSymmetricMonoidal_finitary (s : Bool) :
    IsSymmetricMonoidal ((Mfld2Op.finitary.{u} s).ι ≫ (Mfld2Op s).2) :=
  OperadicNerve.isSymmetricMonoidal_memberSubcomplex _ _
    (fun M : Surface.{u} s => M.IsFinitary)
    ((Surface.exists_empty.{u} s false).imp fun _ h => ⟨isFinitary_of_isDiskUnion h.1, h.2⟩)
    fun A B hA hB =>
      let ⟨S, inl, inr, _, _, h⟩ := Surface.exists_isBinaryDisjointUnion A B
      ⟨S, inl, inr, isFinitary_of_isBinaryDisjointUnion hA hB h, h⟩

end Subcomplex

end SurfaceFinitarySanity

end FactorizationHomology
