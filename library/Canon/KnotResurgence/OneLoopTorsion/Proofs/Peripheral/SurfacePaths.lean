/-
Paths on the truncation surface up to homotopy in the space.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.TetPaths
import Canon.Lemmas.FurtherTheory.KnotResurgence.Peripheral.Collar
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Subpath

/-!
# Paths on the truncation surface

A point of the truncation surface has finitely many preimages in the triangles, and near it the
surface contracts along straight segments of the triangles.  So every path on the surface is
homotopic in the space to a chain of segments of triangles, and what segments preserve, paths on
the surface preserve.

## Main results

* `SpineCalculus.Peripheral.triangleClass`: the class of a segment of a triangle.
* `SpineCalculus.Peripheral.surface_path_induction`: transport along paths on the surface.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra SpineCalculus.OneLoop
open Finset Equiv Set Topology
open scoped unitInterval

namespace SpineCalculus.Peripheral

/-- A convex combination with the weight in the unit interval. -/
def segmentVec (r : I) (x y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  (1 - (r : ℝ)) • x + (r : ℝ) • y

/-- A combination of two points of a triangle is in it. -/
theorem segmentVec_mem {a : Fin 4} {x y : Fin 4 → ℝ} (hx : x ∈ trianglePoints a)
    (hy : y ∈ trianglePoints a) (r : I) : segmentVec r x y ∈ trianglePoints a :=
  convex_trianglePoints a hx hy (sub_nonneg.2 r.2.2) r.2.1 (sub_add_cancel _ _)

/-- Combinations commute with renumbering. -/
theorem segmentVec_comp (g : Perm (Fin 4)) (r : I) (x y : Fin 4 → ℝ) :
    segmentVec r (x ∘ g) (y ∘ g) = segmentVec r x y ∘ g :=
  rfl

/-- A combination vanishes where both points do. -/
theorem segmentVec_eq_zero {r : I} {x y : Fin 4 → ℝ} {c : Fin 4} (hx : x c = 0) (hy : y c = 0) :
    segmentVec r x y c = 0 := by
  simp [segmentVec, hx, hy]

/-- Renumbering the coordinates is an isometry. -/
theorem dist_comp_perm (g : Perm (Fin 4)) (x y : Fin 4 → ℝ) :
    dist (x ∘ g) (y ∘ g) = dist x y := by
  refine le_antisymm ((dist_pi_le_iff dist_nonneg).2 fun a => dist_le_pi_dist x y (g a))
    ((dist_pi_le_iff dist_nonneg).2 fun a => ?_)
  have := dist_le_pi_dist (x ∘ g) (y ∘ g) (g.symm a)
  simpa using this

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- A point of a triangle as a point of its truncated tetrahedron. -/
def toTetPoint (p : SurfacePoint T) : TuraevViro.truncatedTetrahedron (T.ideal p.1.1) :=
  ⟨p.2.1, trianglePoints_subset_truncated _ _ p.2.2⟩

/-- The surface map through the truncated tetrahedron. -/
theorem tetMap_toTetPoint (p : SurfacePoint T) :
    OneLoop.tetMap T p.1.1 (toTetPoint p) = surfaceMap T p :=
  rfl

variable (T)

/-- The class of the segment between two points of one triangle. -/
def triangleClass (z : T.Tet × Fin 4) (x x' : trianglePoints z.2) :
    Path.Homotopic.Quotient (surfaceMap T ⟨z, x⟩) (surfaceMap T ⟨z, x'⟩) :=
  tetSeg T z.1 (toTetPoint ⟨z, x⟩) (toTetPoint ⟨z, x'⟩)

/-- The reverse of the class of a segment. -/
theorem triangleClass_symm (z : T.Tet × Fin 4) (x x' : trianglePoints z.2) :
    (triangleClass T z x x').symm = triangleClass T z x' x := by
  refine Eq.trans ?_ (map_eq_tetSeg T
    (straightPath (toTetPoint (T := T) ⟨z, x⟩) (toTetPoint ⟨z, x'⟩)).symm)
  rw [triangleClass, tetSeg, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
    ← Path.map_symm]
  rfl

/-- The preimages of a point of the surface are finitely many. -/
theorem finite_fibre (y : M) : {p : SurfacePoint T | surfaceMap T p = y}.Finite := by
  rcases Set.eq_empty_or_nonempty {p : SurfacePoint T | surfaceMap T p = y} with h | ⟨p₀, hp₀⟩
  · rw [h]
    exact Set.finite_empty
  let F : SurfacePoint T → Set (Fin 4 → ℝ) := fun p =>
    Set.range fun g : Perm (Fin 4) => p.2.1 ∘ g
  have hF : ∀ p, surfaceMap T p = y → p.2.1 ∈ F p₀ := fun p hp => by
    have e : F p₀ = F p := by
      refine eq_of_surfaceMap_eq F (fun f a x w _ _ hw => ?_) (hp₀.trans hp.symm)
      ext v
      simp only [F, Set.mem_range, hw]
      exact ⟨fun ⟨g, hg⟩ => ⟨T.perm f * g, by rw [← hg]; funext c; simp⟩,
        fun ⟨g, hg⟩ => ⟨(T.perm f)⁻¹ * g, by rw [← hg]; funext c; simp⟩⟩
    rw [e]
    exact ⟨1, rfl⟩
  refine Set.Finite.of_injOn (f := fun p : SurfacePoint T => (p.1, p.2.1))
    (t := Set.univ ×ˢ F p₀) (fun p hp => ⟨Set.mem_univ _, hF p hp⟩) ?_
    (Set.finite_univ.prod (Set.finite_range _))
  rintro ⟨z, x⟩ - ⟨z', x'⟩ - h
  obtain ⟨rfl, h'⟩ : z = z' ∧ x.1 = x'.1 := Prod.mk.injEq _ _ _ _ ▸ h
  rw [Subtype.ext h']

/-- **A radius of separation** at a point of the surface: its preimages in one triangle are
further apart, and so are their non-zero coordinates from zero. -/
theorem exists_radius (y : M) : ∃ ε > 0,
    (∀ z (x x' : trianglePoints z.2), surfaceMap T ⟨z, x⟩ = y → surfaceMap T ⟨z, x'⟩ = y →
      dist x.1 x'.1 < 2 * ε → x = x') ∧
    ∀ p : SurfacePoint T, surfaceMap T p = y → ∀ c, p.2.1 c < ε → p.2.1 c = 0 := by
  have hfin := finite_fibre T y
  let S : Set ℝ := {r | 0 < r} ∩ ((fun q : SurfacePoint T × SurfacePoint T =>
      dist q.1.2.1 q.2.2.1 / 2) '' ({p | surfaceMap T p = y} ×ˢ {p | surfaceMap T p = y}) ∪
    (fun q : SurfacePoint T × Fin 4 => q.1.2.1 q.2) '' ({p | surfaceMap T p = y} ×ˢ Set.univ))
  have hS : S.Finite := Set.Finite.inter_of_right
    (((hfin.prod hfin).image _).union ((hfin.prod Set.finite_univ).image _)) _
  obtain ⟨ε, hε, hle⟩ : ∃ ε > 0, ∀ r ∈ S, ε ≤ r := by
    rcases S.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨r, hr, hmin⟩ := Set.exists_min_image S id hS h
      exact ⟨r, hr.1, hmin⟩
  refine ⟨ε, hε, fun z x x' hx hx' hd => ?_, fun p hp c hc => ?_⟩
  · refine Subtype.ext (dist_le_zero.1 (le_of_not_gt fun h => ?_))
    have := hle (dist x.1 x'.1 / 2)
      ⟨half_pos h, Or.inl ⟨(⟨z, x⟩, ⟨z, x'⟩), ⟨hx, hx'⟩, rfl⟩⟩
    linarith
  · refine le_antisymm (le_of_not_gt fun h => ?_) (p.2.2.1.1 c)
    have := hle (p.2.1 c) ⟨h, Or.inr ⟨(p, c), ⟨hp, Set.mem_univ _⟩, rfl⟩⟩
    linarith

/-- The radius chosen at a point. -/
def radius (y : M) : ℝ :=
  (exists_radius T y).choose

/-- The radius is positive. -/
theorem radius_pos (y : M) : 0 < radius T y :=
  (exists_radius T y).choose_spec.1

/-- The point of a triangle is within the radius of a preimage of `y` in the same triangle. -/
def IsNear (y : M) (z : T.Tet × Fin 4) (x : trianglePoints z.2) : Prop :=
  ∃ x' : trianglePoints z.2, surfaceMap T ⟨z, x'⟩ = y ∧ dist x.1 x'.1 < radius T y

/-- The points all whose preimages are near preimages of `y`. -/
def starSet (y : M) : Set M :=
  (surfaceMap T '' {p | ¬IsNear T y p.1 p.2})ᶜ

/-- The star of a point is open. -/
theorem isOpen_starSet (y : M) : IsOpen (starSet T y) := by
  have := t2Space T
  refine (isClosedMap_surfaceMap _ ?_).isOpen_compl
  refine isClosed_sigma_iff.2 fun z => isOpen_compl_iff.1 ?_
  have : (Sigma.mk z ⁻¹' {p : SurfacePoint T | ¬IsNear T y p.1 p.2})ᶜ =
      ⋃ x' ∈ {x' : trianglePoints z.2 | surfaceMap T ⟨z, x'⟩ = y},
        {x : trianglePoints z.2 | dist x.1 x'.1 < radius T y} := by
    ext x
    simp [IsNear]
  rw [this]
  exact isOpen_biUnion fun x' _ => isOpen_lt (continuous_subtype_val.dist continuous_const)
    continuous_const

/-- A point is in its star. -/
theorem mem_starSet_self (y : M) : y ∈ starSet T y := by
  rintro ⟨⟨z, x⟩, hx, h⟩
  exact hx ⟨x, h, by simpa using radius_pos T y⟩

open Classical in
/-- The preimage of `y` nearest to a point of a triangle near one, and the point itself
otherwise. -/
def nearPoint (y : M) (z : T.Tet × Fin 4) (x : trianglePoints z.2) : trianglePoints z.2 :=
  if h : IsNear T y z x then h.choose else x

/-- The near preimage is the only preimage within the radius. -/
theorem nearPoint_eq {y : M} {z : T.Tet × Fin 4} {x x' : trianglePoints z.2}
    (h : surfaceMap T ⟨z, x'⟩ = y) (hd : dist x.1 x'.1 < radius T y) :
    nearPoint T y z x = x' := by
  have hn : IsNear T y z x := ⟨x', h, hd⟩
  rw [nearPoint, dif_pos hn]
  refine (exists_radius T y).choose_spec.2.1 z _ _ hn.choose_spec.1 h ?_
  calc dist hn.choose.1 x'.1 ≤ dist hn.choose.1 x.1 + dist x.1 x'.1 := dist_triangle _ _ _
    _ < radius T y + radius T y :=
      add_lt_add (by rw [dist_comm]; exact hn.choose_spec.2) hd
    _ = 2 * (exists_radius T y).choose := (two_mul _).symm

/-- The near preimage maps to `y`. -/
theorem surfaceMap_nearPoint {y : M} {z : T.Tet × Fin 4} {x : trianglePoints z.2}
    (h : IsNear T y z x) : surfaceMap T ⟨z, nearPoint T y z x⟩ = y := by
  rw [nearPoint, dif_pos h]
  exact h.choose_spec.1

/-- Moving a point of a triangle towards the near preimage of `y`. -/
def contractPoint (y : M) (r : I) (p : SurfacePoint T) : SurfacePoint T :=
  ⟨p.1, segmentVec r p.2.1 (nearPoint T y p.1 p.2).1,
    segmentVec_mem p.2.2 (nearPoint T y p.1 p.2).2 r⟩

open Classical in
/-- The contraction of the star, on the triangles. -/
def contractValue (y : M) (r : I) (p : SurfacePoint T) : M :=
  if surfaceMap T p ∈ starSet T y then surfaceMap T (contractPoint T y r p) else surfaceMap T p

/-- The contraction descends to the surface. -/
theorem contractValue_eq_of_surfaceMap_eq {y : M} (r : I) {p q : SurfacePoint T}
    (h : surfaceMap T p = surfaceMap T q) : contractValue T y r p = contractValue T y r q := by
  refine eq_of_surfaceMap_eq (contractValue T y r) (fun f a x w ha h0 hw => ?_) h
  have hg := surfaceMap_glue f a x w h0 hw
  rw [contractValue, contractValue, ← hg]
  split_ifs with hU
  · obtain ⟨x', hx', hd⟩ : IsNear T y ((T.side (f, false)).1, a) x := by
      by_contra hc
      exact hU ⟨⟨((T.side (f, false)).1, a), x⟩, hc, rfl⟩
    have h0' : x'.1 (T.side (f, false)).2 = 0 := by
      refine (exists_radius T y).choose_spec.2.2 ⟨_, x'⟩ hx' _ ?_
      have := dist_le_pi_dist x.1 x'.1 (T.side (f, false)).2
      rw [h0, Real.dist_eq, zero_sub, abs_neg] at this
      exact ((le_abs_self _).trans this).trans_lt hd
    let w' : trianglePoints (T.perm f a) := ⟨x'.1 ∘ (T.perm f).symm, by
      refine ⟨⟨fun c => x'.2.1.1 _, ?_⟩, by simpa using x'.2.2⟩
      rw [show (∑ c, (x'.1 ∘ (T.perm f).symm) c) = _ from Equiv.sum_comp (T.perm f).symm x'.1]
      exact x'.2.1.2⟩
    have hN := nearPoint_eq T hx' hd
    have hN' : nearPoint T y ((T.side (f, true)).1, T.perm f a) w = w' := by
      refine nearPoint_eq T ((surfaceMap_glue f a x' w' h0' rfl).symm.trans hx') ?_
      show dist w.1 (x'.1 ∘ (T.perm f).symm) < _
      rw [hw, dist_comp_perm]
      exact hd
    refine surfaceMap_glue f a
      ⟨_, segmentVec_mem x.2 (nearPoint T y ((T.side (f, false)).1, a) x).2 r⟩
      ⟨_, segmentVec_mem w.2 (nearPoint T y ((T.side (f, true)).1, T.perm f a) w).2 r⟩ ?_ ?_
    · exact segmentVec_eq_zero h0 (by rw [hN]; exact h0')
    · dsimp only
      rw [hN', hN, hw]
      exact segmentVec_comp _ r x.1 x'.1
  · rfl

/-- The contraction begins at the point. -/
theorem contractPoint_zero (y : M) (p : SurfacePoint T) : contractPoint T y 0 p = p := by
  obtain ⟨z, x⟩ := p
  exact congrArg (Sigma.mk z) (Subtype.ext (by simp [segmentVec]))

/-- The contraction ends at the near preimage. -/
theorem contractPoint_one (y : M) (p : SurfacePoint T) :
    contractPoint T y 1 p = ⟨p.1, nearPoint T y p.1 p.2⟩ := by
  obtain ⟨z, x⟩ := p
  exact congrArg (Sigma.mk z) (Subtype.ext (by simp [segmentVec]))

/-- A triangle in its truncated tetrahedron. -/
def triangleToTet (z : T.Tet × Fin 4) : C(trianglePoints z.2, TuraevViro.truncatedTetrahedron
    (T.ideal z.1)) :=
  ⟨fun u => ⟨u.1, trianglePoints_subset_truncated _ _ u.2⟩,
    continuous_subtype_val.subtype_mk _⟩

variable {T}

/-- Paths in a triangle have the class of the triangle. -/
theorem map_surfaceMap_triangle (z : T.Tet × Fin 4) {x x' : trianglePoints z.2}
    (p : Path x x') {Z : Type*} [TopologicalSpace Z] {a b : Z} (q : Path a b) (g : C(Z, M))
    (hg : ∀ s, g (q s) = surfaceMap T ⟨z, p s⟩) :
    (Path.Homotopic.Quotient.mk q).map g = (triangleClass T z x x').cast
      (by simpa using hg 0) (by simpa using hg 1) := by
  have e : triangleClass T z x x' = Path.Homotopic.Quotient.mk
      (p.map (f := fun u => surfaceMap T ⟨z, u⟩)
        ((surfaceMap T).continuous.comp continuous_sigmaMk)) :=
    (map_eq_tetSeg T (p.map (triangleToTet T z).continuous)).symm
  rw [e, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s => ?_))
  exact hg s

/-- A statement about a point and a class of paths to it moves along an equality. -/
theorem motive_cast {x₀ y y' : M} (Q : ∀ y, Path.Homotopic.Quotient x₀ y → Prop)
    {c : Path.Homotopic.Quotient x₀ y} (hy : y' = y) (h : Q y c) : Q y' (c.cast rfl hy) := by
  subst hy
  simpa using h

/-- A statement that segments preserve is preserved by a segment with renamed ends. -/
theorem motive_triangle {x₀ y y' : M} (Q : ∀ y, Path.Homotopic.Quotient x₀ y → Prop)
    (hQ : ∀ z (x x' : trianglePoints z.2) c, Q (surfaceMap T ⟨z, x⟩) c →
      Q (surfaceMap T ⟨z, x'⟩) (c.trans (triangleClass T z x x')))
    {z : T.Tet × Fin 4} {x x' : trianglePoints z.2} (hy : y = surfaceMap T ⟨z, x⟩)
    (hy' : y' = surfaceMap T ⟨z, x'⟩) {c : Path.Homotopic.Quotient x₀ y} (h : Q y c) :
    Q y' (c.trans ((triangleClass T z x x').cast hy hy')) := by
  subst hy hy'
  simpa using hQ z x x' c h

/-- The side of a square opposite to a constant one is the composite of the two others. -/
theorem eq_trans_of_square {A B C D a b y p p' q q' : M} {u : Path.Homotopic.Quotient a b}
    {l : Path.Homotopic.Quotient p q} {r : Path.Homotopic.Quotient p' q'} {hA : A = a}
    {hB : B = b} {hC : C = y} {hD : D = y} {hA' : A = p} {hC' : C = q} {hB' : B = p'}
    {hD' : D = q'} (hq : y = q) (hq' : y = q') (hp : a = p) (hp' : b = p')
    (h : u.cast hA hB =
      ((l.cast hA' hC').trans ((Path.Homotopic.Quotient.refl y).cast hC hD)).trans
        (r.cast hB' hD').symm) :
    u = (l.cast hp hq).trans (r.symm.cast hq' hp') := by
  subst hA hB hC hp hq hp' hq'
  subst hD
  simpa [Path.Homotopic.Quotient.trans_refl] using h

variable (hI : ∀ t a, T.ideal t a)

include hI in
/-- **One piece**: a path that stays in a star is homotopic to two segments through its centre,
so it preserves what segments preserve. -/
theorem motive_starPiece {x₀ y y₀ y₁ : M} (Q : ∀ y, Path.Homotopic.Quotient x₀ y → Prop)
    (hQ : ∀ z (x x' : trianglePoints z.2) c, Q (surfaceMap T ⟨z, x⟩) c →
      Q (surfaceMap T ⟨z, x'⟩) (c.trans (triangleClass T z x x')))
    (η : Path y₀ y₁) (hη : ∀ s, η s ∈ T.truncationSurface ∩ starSet T y)
    {c : Path.Homotopic.Quotient x₀ y₀} (h : Q y₀ c) :
    Q y₁ (c.trans (Path.Homotopic.Quotient.mk η)) := by
  classical
  have := t2Space T
  let D := Σ z : T.Tet × Fin 4,
    {w : trianglePoints z.2 × (I × I) // surfaceMap T ⟨z, w.1⟩ = η w.2.1}
  have : ∀ z : T.Tet × Fin 4,
      CompactSpace {w : trianglePoints z.2 × (I × I) // surfaceMap T ⟨z, w.1⟩ = η w.2.1} :=
    fun z => isCompact_iff_compactSpace.1 (IsClosed.isCompact (isClosed_eq
      ((surfaceMap T).continuous.comp (continuous_sigmaMk.comp continuous_fst))
      (η.continuous.comp (continuous_fst.comp continuous_snd))))
  let π : D → I × I := fun d => d.2.1.2
  have hπ : Continuous π := continuous_sigma fun z => continuous_snd.comp continuous_subtype_val
  have hsurj : Function.Surjective π := fun u => by
    obtain ⟨p, hp⟩ := (range_surfaceMap hI).symm.subset (hη u.1).1
    exact ⟨⟨p.1, (p.2, u), hp⟩, rfl⟩
  have hquot : IsQuotientMap π := hπ.isClosedMap.isQuotientMap hπ hsurj
  have hnear : ∀ {z} {x : trianglePoints z.2} {s : I}, surfaceMap T ⟨z, x⟩ = η s →
      IsNear T y z x := fun {z x s} e => by
    by_contra hc
    exact (hη s).2 ⟨⟨z, x⟩, hc, e⟩
  let G : D → M := fun d => contractValue T y d.2.1.2.2 ⟨d.1, d.2.1.1⟩
  have hGd : ∀ d : D, G d = surfaceMap T (contractPoint T y d.2.1.2.2 ⟨d.1, d.2.1.1⟩) := fun d =>
    if_pos (d.2.2 ▸ (hη _).2)
  have hG : Continuous G := by
    refine continuous_sigma fun z => ?_
    rw [show (fun w => G ⟨z, w⟩) = fun w => surfaceMap T (contractPoint T y w.1.2.2 ⟨z, w.1.1⟩)
      from funext fun w => hGd ⟨z, w⟩]
    suffices hc : Continuous fun w : {w : trianglePoints z.2 × (I × I) //
        surfaceMap T ⟨z, w.1⟩ = η w.2.1} => segmentVec w.1.2.2 w.1.1.1 (nearPoint T y z w.1.1).1 by
      exact (surfaceMap T).continuous.comp ((@continuous_sigmaMk _
        (fun z : T.Tet × Fin 4 => trianglePoints z.2) _ z).comp
        (hc.subtype_mk fun w => segmentVec_mem w.1.1.2 (nearPoint T y z w.1.1).2 _))
    have hN : Continuous fun w : {w : trianglePoints z.2 × (I × I) //
        surfaceMap T ⟨z, w.1⟩ = η w.2.1} => (nearPoint T y z w.1.1).1 := by
      refine continuous_iff_continuousAt.2 fun w => ?_
      obtain ⟨x', hx', hd⟩ := hnear w.2
      refine ContinuousAt.congr continuousAt_const (f := fun _ => x'.1) ?_
      filter_upwards [(isOpen_lt ((continuous_subtype_val.comp
        (continuous_fst.comp continuous_subtype_val)).dist continuous_const)
        continuous_const).mem_nhds hd] with w' hw'
      exact (congrArg Subtype.val (nearPoint_eq T hx' hw')).symm
    have hr : Continuous fun w : {w : trianglePoints z.2 × (I × I) //
        surfaceMap T ⟨z, w.1⟩ = η w.2.1} => ((w.1.2.2 : I) : ℝ) := by fun_prop
    exact ((continuous_const.sub hr).smul (continuous_subtype_val.comp
      (continuous_fst.comp continuous_subtype_val))).add (hr.smul hN)
  have hfac : ∀ d d' : D, π d = π d' → G d = G d' := fun d d' e => by
    show contractValue T y _ _ = contractValue T y _ _
    rw [show d.2.1.2.2 = d'.2.1.2.2 from congrArg Prod.snd e]
    refine contractValue_eq_of_surfaceMap_eq T _ ?_
    rw [d.2.2, d'.2.2, show d.2.1.2.1 = d'.2.1.2.1 from congrArg Prod.fst e]
  let K : I × I → M := fun u => G (Function.surjInv hsurj u)
  have hK : ∀ d, K (π d) = G d := fun d => hfac _ _ (Function.surjInv_eq hsurj _)
  have hKc : Continuous K := hquot.continuous_iff.2 (by
    rw [show K ∘ π = G from funext hK]
    exact hG)
  -- the square: the path below, the centre above, segments on the two sides
  obtain ⟨p₀, hp₀⟩ := (range_surfaceMap hI).symm.subset (hη 0).1
  obtain ⟨p₁, hp₁⟩ := (range_surfaceMap hI).symm.subset (hη 1).1
  have hq : ∀ {p : SurfacePoint T} {s : I}, surfaceMap T p = η s →
      surfaceMap T ⟨p.1, nearPoint T y p.1 p.2⟩ = y := fun e => surfaceMap_nearPoint T (hnear e)
  have hbottom : ∀ s, K (s, 0) = η s := fun s => by
    obtain ⟨p, hp⟩ := (range_surfaceMap hI).symm.subset (hη s).1
    rw [show (s, (0 : I)) = π ⟨p.1, (p.2, (s, 0)), hp⟩ from rfl, hK, hGd]
    exact (congrArg (surfaceMap T) (contractPoint_zero T y p)).trans hp
  have htop : ∀ s, K (s, 1) = y := fun s => by
    obtain ⟨p, hp⟩ := (range_surfaceMap hI).symm.subset (hη s).1
    rw [show (s, (1 : I)) = π ⟨p.1, (p.2, (s, 1)), hp⟩ from rfl, hK, hGd]
    exact (congrArg (surfaceMap T) (contractPoint_one T y p)).trans (hq hp)
  let seg : ∀ p : SurfacePoint T, Path p.2 (nearPoint T y p.1 p.2) := fun p =>
    { toFun := fun r => ⟨segmentVec r p.2.1 (nearPoint T y p.1 p.2).1,
        segmentVec_mem p.2.2 (nearPoint T y p.1 p.2).2 r⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        simp only [segmentVec]
        fun_prop
      source' := Subtype.ext (by simp [segmentVec])
      target' := Subtype.ext (by simp [segmentVec]) }
  let side : ∀ s : I, Path ((s, 0) : I × I) (s, 1) := fun s =>
    { toFun := fun r => (s, r)
      continuous_toFun := by fun_prop
      source' := rfl
      target' := rfl }
  let row : ∀ r : I, Path ((0, r) : I × I) (1, r) := fun r =>
    { toFun := fun s => (s, r)
      continuous_toFun := by fun_prop
      source' := rfl
      target' := rfl }
  let K' : C(I × I, M) := ⟨K, hKc⟩
  have hside : ∀ (p : SurfacePoint T) (s : I) (r : I), surfaceMap T p = η s →
      K' (side s r) = surfaceMap T ⟨p.1, seg p r⟩ := fun p s r hp => by
    show K (s, r) = _
    rw [show (s, r) = π ⟨p.1, (p.2, (s, r)), hp⟩ from rfl, hK, hGd]
    rfl
  have : ContractibleSpace (Set.Icc (0 : ℝ) 1) :=
    (convex_Icc 0 1).contractibleSpace ⟨0, by simp⟩
  have hsquare : (Path.Homotopic.Quotient.mk (row 0)).map K' =
      (((Path.Homotopic.Quotient.mk (side 0)).map K').trans
        ((Path.Homotopic.Quotient.mk (row 1)).map K')).trans
        ((Path.Homotopic.Quotient.mk (side 1)).map K').symm := by
    have e := congrArg (fun q => Path.Homotopic.Quotient.map q K')
      (Subsingleton.elim (Path.Homotopic.Quotient.mk (row 0))
        (Path.Homotopic.Quotient.mk (((side 0).trans (row 1)).trans (side 1).symm)))
    rw [e, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
      Path.map_trans, Path.map_trans, ← Path.map_symm]
    rfl
  have e0 := map_surfaceMap_triangle p₀.1 (seg p₀) (side 0) K' fun r => hside p₀ 0 r hp₀
  have e1 := map_surfaceMap_triangle p₁.1 (seg p₁) (side 1) K' fun r => hside p₁ 1 r hp₁
  have eb : (Path.Homotopic.Quotient.mk (row 0)).map K' =
      (Path.Homotopic.Quotient.mk η).cast ((hbottom 0).trans η.source)
        ((hbottom 1).trans η.target) := by
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s => hbottom s))
  have et : (Path.Homotopic.Quotient.mk (row 1)).map K' = (Path.Homotopic.Quotient.refl y).cast
      (htop 0) (htop 1) := by
    rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s => htop s))
  have hmid := motive_triangle Q hQ (η.source.symm.trans hp₀.symm) (hq hp₀).symm
    (x' := nearPoint T y p₀.1 p₀.2) h
  have hfin := motive_triangle Q hQ (hq hp₁).symm (η.target.symm.trans hp₁.symm)
    (x' := p₁.2) hmid
  rw [eb, e0, e1, et] at hsquare
  rw [eq_trans_of_square (hq hp₀).symm (hq hp₁).symm (η.source.symm.trans hp₀.symm)
    (η.target.symm.trans hp₁.symm) hsquare, ← Path.Homotopic.Quotient.trans_assoc]
  rw [triangleClass_symm]
  exact hfin

/-- Composition of classes with renamed ends. -/
theorem cast_trans_cast {x₀ a b a' b' : M} (c : Path.Homotopic.Quotient x₀ a)
    (q : Path.Homotopic.Quotient a b) (ha : a' = a) (hb : b' = b) :
    (c.cast rfl ha).trans (q.cast ha hb) = (c.trans q).cast rfl hb := by
  subst ha hb
  simp

include hI in
/-- **Transport along the surface**: what the segments of triangles preserve, every path on the
truncation surface preserves. -/
theorem surface_path_induction {x₀ y y' : M} (Q : ∀ y, Path.Homotopic.Quotient x₀ y → Prop)
    (hQ : ∀ z (x x' : trianglePoints z.2) c, Q (surfaceMap T ⟨z, x⟩) c →
      Q (surfaceMap T ⟨z, x'⟩) (c.trans (triangleClass T z x x')))
    (η : Path y y') (hη : ∀ s, η s ∈ T.truncationSurface) {c : Path.Homotopic.Quotient x₀ y}
    (h : Q y c) : Q y' (c.trans (Path.Homotopic.Quotient.mk η)) := by
  obtain ⟨t, ht0, hmono, ⟨m, hm⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun z : M => η ⁻¹' starSet T z) (fun z => (isOpen_starSet T z).preimage η.continuous)
    (fun s _ => Set.mem_iUnion.2 ⟨η s, mem_starSet_self T (η s)⟩)
  have key : ∀ n, Q (η (t n))
      ((c.cast rfl η.source).trans (Path.Homotopic.Quotient.mk (η.subpath 0 (t n)))) := by
    intro n
    induction n with
    | zero =>
      have ey : η (t 0) = y := (congrArg η ht0).trans η.source
      have e : (Path.Homotopic.Quotient.mk (η.subpath 0 (t 0))) =
          (Path.Homotopic.Quotient.refl y).cast η.source ey := by
        rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_cast]
        refine congrArg _ (Path.ext (funext fun s => ?_))
        simp [ht0, Path.subpath]
      rw [e, cast_trans_cast, Path.Homotopic.Quotient.trans_refl]
      exact motive_cast Q ey h
    | succ n ih =>
      obtain ⟨z, hz⟩ := hsub n
      have hle := hmono n.le_succ
      have step := motive_starPiece hI Q hQ (η.subpath (t n) (t (n + 1))) (y := z)
        (fun s => ?_) ih
      · rwa [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans,
          Path.Homotopic.Quotient.eq.2
            ⟨Path.Homotopy.subpathTransSubpath η 0 (t n) (t (n + 1))⟩] at step
      · have hmem : η.subpath (t n) (t (n + 1)) s ∈ Set.range (η.subpath (t n) (t (n + 1))) :=
          ⟨s, rfl⟩
        rw [Path.range_subpath_of_le η _ _ hle] at hmem
        obtain ⟨u, hu, hu'⟩ := hmem
        exact ⟨hu' ▸ hη u, hu' ▸ hz hu⟩
  have e1 := key m
  rw [hm m le_rfl] at e1
  rw [Path.subpath_zero_one, Path.Homotopic.Quotient.mk_cast, cast_trans_cast] at e1
  simpa using motive_cast Q η.target.symm e1

end SpineCalculus.Peripheral

end
